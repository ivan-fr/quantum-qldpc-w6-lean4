/*
 * Independent Zero-Float Strict C99 Exact CSS qLDPC Verifier & Distance Prover.
 *
 * Parses standard MacKay Alist files directly (ZERO JSON, ZERO floating-point
 * arithmetic, ZERO external libraries beyond the C99 standard library).
 *
 * For each CSS code (H_X, H_Z):
 *   1. Strictly parses & cross-validates both Alist files (dimensions, max/actual
 *      row & column degrees, bounds, distinctness, row-column incidence equality).
 *   2. Verifies strict uniform check weight w = 6 on every X-check and Z-check.
 *   3. Verifies exact CSS orthogonality H_X * H_Z^T = 0 (mod 2) using 256-bit
 *      exact integer bitmasks (uint64_t[4]).
 *   4. Computes exact F_2 ranks, logical dimension k = n - rank(H_X) - rank(H_Z),
 *      exact Tanner 4-cycle counts (c4_X, c4_Z), and an independently verified
 *      symplectic logical basis (L_X[i] . L_Z[j] = delta_{ij}).
 *   5. Proves exact distances d_X and d_Z via the Connected-Codeword Exact
 *      Distance Theorem:
 *        - Either with ZERO symmetry breaking (--nosym, testing every qubit
 *          q = 0..n-1 with earlier qubits excluded), or
 *        - With self-verified raw-matrix permutation automorphisms (--auto),
 *          where every permutation is verified directly on (H_X, H_Z) as row
 *          sets before forming orbits.
 *      For each side (X and Z), proves BOTH:
 *        (a) Lower bound: NO nontrivial connected logical has weight <= d - 1.
 *        (b) Upper bound: Explicitly constructs & verifies a nontrivial logical
 *            witness of exact weight d.
 *
 * Build:
 *   gcc -std=c99 -O2 -Wall -Wextra -Werror c99/verify_qldpc_alist.c -o c99/verify_qldpc_alist
 */

#include <ctype.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAX_N 256
#define MAX_M 256
#define MAX_ROW_WT 16
#define MAX_COL_WT 16

typedef struct {
    uint64_t w[4];
} Bit256;

static inline Bit256 b256_zero(void) {
    Bit256 r = {{0ULL, 0ULL, 0ULL, 0ULL}};
    return r;
}

static inline void b256_set(Bit256 *b, int idx) {
    b->w[idx >> 6] |= (1ULL << (idx & 63));
}

static inline int b256_test(const Bit256 *b, int idx) {
    return (int)((b->w[idx >> 6] >> (idx & 63)) & 1ULL);
}

static inline Bit256 b256_xor(Bit256 a, Bit256 b) {
    Bit256 r;
    r.w[0] = a.w[0] ^ b.w[0];
    r.w[1] = a.w[1] ^ b.w[1];
    r.w[2] = a.w[2] ^ b.w[2];
    r.w[3] = a.w[3] ^ b.w[3];
    return r;
}

static inline Bit256 b256_and(Bit256 a, Bit256 b) {
    Bit256 r;
    r.w[0] = a.w[0] & b.w[0];
    r.w[1] = a.w[1] & b.w[1];
    r.w[2] = a.w[2] & b.w[2];
    r.w[3] = a.w[3] & b.w[3];
    return r;
}

static inline Bit256 b256_or(Bit256 a, Bit256 b) {
    Bit256 r;
    r.w[0] = a.w[0] | b.w[0];
    r.w[1] = a.w[1] | b.w[1];
    r.w[2] = a.w[2] | b.w[2];
    r.w[3] = a.w[3] | b.w[3];
    return r;
}

static inline int b256_is_zero(Bit256 a) {
    return (a.w[0] | a.w[1] | a.w[2] | a.w[3]) == 0ULL;
}

static inline int popcount64(uint64_t x) {
    int c = 0;
    while (x) {
        x &= (x - 1ULL);
        c++;
    }
    return c;
}

static inline int b256_popcount(Bit256 a) {
    return popcount64(a.w[0]) + popcount64(a.w[1]) +
           popcount64(a.w[2]) + popcount64(a.w[3]);
}

static inline int b256_dot(Bit256 a, Bit256 b) {
    uint64_t x = (a.w[0] & b.w[0]) ^ (a.w[1] & b.w[1]) ^
                 (a.w[2] & b.w[2]) ^ (a.w[3] & b.w[3]);
    return popcount64(x) & 1;
}

static inline int b256_eq(Bit256 a, Bit256 b) {
    return a.w[0] == b.w[0] && a.w[1] == b.w[1] &&
           a.w[2] == b.w[2] && a.w[3] == b.w[3];
}

static inline int ctz64(uint64_t x) {
    int n = 0;
    while ((x & 1ULL) == 0ULL) {
        x >>= 1;
        n++;
    }
    return n;
}

typedef struct {
    int n;
    int m;
    int max_col_deg;
    int max_row_deg;
    int col_deg[MAX_N];
    int row_deg[MAX_M];
    int row_supp[MAX_M][MAX_ROW_WT];
    int col_supp[MAX_N][MAX_COL_WT];
    Bit256 row_mask[MAX_M];
    Bit256 col_mask[MAX_N];
} SparseMat;

static int read_int_strict(FILE *fp, int *out) {
    int ch;
    while ((ch = fgetc(fp)) != EOF && isspace(ch)) {}
    if (ch == EOF) return 0;
    if (!isdigit(ch)) return -1;
    long val = 0;
    while (ch != EOF && isdigit(ch)) {
        val = val * 10L + (long)(ch - '0');
        if (val > 1000000L) return -1;
        ch = fgetc(fp);
    }
    if (ch != EOF && !isspace(ch)) return -1;
    *out = (int)val;
    return 1;
}

static int parse_alist(const char *path, SparseMat *mat) {
    FILE *fp = fopen(path, "r");
    if (!fp) {
        fprintf(stderr, "[ERROR] Cannot open Alist file: %s\n", path);
        return -1;
    }
    memset(mat, 0, sizeof(*mat));

    if (read_int_strict(fp, &mat->n) != 1 || read_int_strict(fp, &mat->m) != 1 ||
        read_int_strict(fp, &mat->max_col_deg) != 1 ||
        read_int_strict(fp, &mat->max_row_deg) != 1) {
        fprintf(stderr, "[ERROR] Malformed Alist header in %s\n", path);
        fclose(fp);
        return -1;
    }
    if (mat->n < 1 || mat->n > MAX_N || mat->m < 1 || mat->m > MAX_M ||
        mat->max_col_deg < 1 || mat->max_col_deg > MAX_COL_WT ||
        mat->max_row_deg < 1 || mat->max_row_deg > MAX_ROW_WT) {
        fprintf(stderr, "[ERROR] Alist dimensions out of bounds in %s\n", path);
        fclose(fp);
        return -1;
    }

    int obs_max_col = 0, obs_max_row = 0;
    for (int j = 0; j < mat->n; j++) {
        if (read_int_strict(fp, &mat->col_deg[j]) != 1) {
            fprintf(stderr, "[ERROR] Truncated col_deg in %s\n", path);
            fclose(fp);
            return -1;
        }
        if (mat->col_deg[j] < 0 || mat->col_deg[j] > mat->max_col_deg) {
            fprintf(stderr, "[ERROR] Invalid col_deg[%d]=%d in %s\n", j, mat->col_deg[j], path);
            fclose(fp);
            return -1;
        }
        if (mat->col_deg[j] > obs_max_col) obs_max_col = mat->col_deg[j];
    }
    for (int i = 0; i < mat->m; i++) {
        if (read_int_strict(fp, &mat->row_deg[i]) != 1) {
            fprintf(stderr, "[ERROR] Truncated row_deg in %s\n", path);
            fclose(fp);
            return -1;
        }
        if (mat->row_deg[i] < 0 || mat->row_deg[i] > mat->max_row_deg) {
            fprintf(stderr, "[ERROR] Invalid row_deg[%d]=%d in %s\n", i, mat->row_deg[i], path);
            fclose(fp);
            return -1;
        }
        if (mat->row_deg[i] > obs_max_row) obs_max_row = mat->row_deg[i];
    }
    if (obs_max_col != mat->max_col_deg || obs_max_row != mat->max_row_deg) {
        fprintf(stderr, "[ERROR] Header max degrees mismatch actual max degrees in %s\n", path);
        fclose(fp);
        return -1;
    }

    /* Read column incidence table */
    for (int j = 0; j < mat->n; j++) {
        Bit256 seen = b256_zero();
        int cnt = 0;
        for (int t = 0; t < mat->max_col_deg; t++) {
            int idx1 = 0;
            if (read_int_strict(fp, &idx1) != 1) {
                fprintf(stderr, "[ERROR] Truncated column incidence in %s\n", path);
                fclose(fp);
                return -1;
            }
            if (idx1 == 0) continue;
            if (idx1 < 1 || idx1 > mat->m) {
                fprintf(stderr, "[ERROR] Out-of-bounds row index %d in col %d of %s\n", idx1, j, path);
                fclose(fp);
                return -1;
            }
            int r = idx1 - 1;
            if (b256_test(&seen, r)) {
                fprintf(stderr, "[ERROR] Duplicate row index %d in col %d of %s\n", idx1, j, path);
                fclose(fp);
                return -1;
            }
            b256_set(&seen, r);
            if (cnt >= MAX_COL_WT) { fclose(fp); return -1; }
            mat->col_supp[j][cnt++] = r;
        }
        if (cnt != mat->col_deg[j]) {
            fprintf(stderr, "[ERROR] Col %d entry count %d != col_deg %d in %s\n", j, cnt, mat->col_deg[j], path);
            fclose(fp);
            return -1;
        }
        mat->col_mask[j] = seen;
    }

    /* Read row incidence table */
    for (int i = 0; i < mat->m; i++) {
        Bit256 seen = b256_zero();
        int cnt = 0;
        for (int t = 0; t < mat->max_row_deg; t++) {
            int idx1 = 0;
            if (read_int_strict(fp, &idx1) != 1) {
                fprintf(stderr, "[ERROR] Truncated row incidence in %s\n", path);
                fclose(fp);
                return -1;
            }
            if (idx1 == 0) continue;
            if (idx1 < 1 || idx1 > mat->n) {
                fprintf(stderr, "[ERROR] Out-of-bounds col index %d in row %d of %s\n", idx1, i, path);
                fclose(fp);
                return -1;
            }
            int c = idx1 - 1;
            if (b256_test(&seen, c)) {
                fprintf(stderr, "[ERROR] Duplicate col index %d in row %d of %s\n", idx1, i, path);
                fclose(fp);
                return -1;
            }
            b256_set(&seen, c);
            if (cnt >= MAX_ROW_WT) { fclose(fp); return -1; }
            mat->row_supp[i][cnt++] = c;
        }
        if (cnt != mat->row_deg[i]) {
            fprintf(stderr, "[ERROR] Row %d entry count %d != row_deg %d in %s\n", i, cnt, mat->row_deg[i], path);
            fclose(fp);
            return -1;
        }
        mat->row_mask[i] = seen;
    }

    /* Check no trailing garbage */
    int extra = 0;
    int rc = read_int_strict(fp, &extra);
    fclose(fp);
    if (rc != 0) {
        fprintf(stderr, "[ERROR] Unexpected trailing token in %s\n", path);
        return -1;
    }

    /* Cross-check row vs column incidence consistency */
    for (int i = 0; i < mat->m; i++) {
        for (int j = 0; j < mat->n; j++) {
            if (b256_test(&mat->row_mask[i], j) != b256_test(&mat->col_mask[j], i)) {
                fprintf(stderr, "[ERROR] Row/col incidence mismatch at (%d,%d) in %s\n", i, j, path);
                return -1;
            }
        }
    }
    return 0;
}

static int f2_rref(const Bit256 *rows, int m, int n, Bit256 *rref_out, int *pivs_out) {
    Bit256 mat[MAX_M];
    for (int i = 0; i < m; i++) mat[i] = rows[i];
    int r = 0;
    for (int col = 0; col < n && r < m; col++) {
        int piv = -1;
        for (int i = r; i < m; i++) {
            if (b256_test(&mat[i], col)) {
                piv = i;
                break;
            }
        }
        if (piv < 0) continue;
        Bit256 tmp = mat[r];
        mat[r] = mat[piv];
        mat[piv] = tmp;
        for (int i = 0; i < m; i++) {
            if (i != r && b256_test(&mat[i], col)) {
                mat[i] = b256_xor(mat[i], mat[r]);
            }
        }
        pivs_out[r] = col;
        r++;
    }
    for (int i = 0; i < r; i++) rref_out[i] = mat[i];
    return r;
}

static int f2_nullspace(const Bit256 *rref, const int *pivs, int rank, int n, Bit256 *basis_out) {
    int is_piv[MAX_N];
    memset(is_piv, 0, sizeof(is_piv));
    for (int i = 0; i < rank; i++) is_piv[pivs[i]] = 1;
    int nb = 0;
    for (int f = 0; f < n; f++) {
        if (!is_piv[f]) {
            Bit256 v = b256_zero();
            b256_set(&v, f);
            for (int i = 0; i < rank; i++) {
                if (b256_test(&rref[i], f)) {
                    b256_set(&v, pivs[i]);
                }
            }
            basis_out[nb++] = v;
        }
    }
    return nb;
}

static int extract_logicals(const Bit256 *ker, int nker,
                            const Bit256 *stab_rref, const int *stab_pivs, int stab_rank,
                            int n, Bit256 *logs_out) {
    Bit256 cur[MAX_N];
    int cpiv[MAX_N];
    int ccnt = stab_rank;
    for (int i = 0; i < stab_rank; i++) {
        cur[i] = stab_rref[i];
        cpiv[i] = stab_pivs[i];
    }
    int nlogs = 0;
    for (int bi = 0; bi < nker; bi++) {
        Bit256 w = ker[bi];
        for (int i = 0; i < ccnt; i++) {
            if (b256_test(&w, cpiv[i])) {
                w = b256_xor(w, cur[i]);
            }
        }
        if (!b256_is_zero(w)) {
            int p = -1;
            for (int c = 0; c < n; c++) {
                if (b256_test(&w, c)) { p = c; break; }
            }
            cur[ccnt] = w;
            cpiv[ccnt] = p;
            ccnt++;
            logs_out[nlogs++] = ker[bi];
        }
    }
    return nlogs;
}

static int build_symplectic_basis(const SparseMat *hx, const SparseMat *hz,
                                  int *rank_x_out, int *rank_z_out, int *k_out,
                                  Bit256 *lx_out, Bit256 *lz_out) {
    int n = hx->n;
    Bit256 rref_x[MAX_M], rref_z[MAX_M];
    int piv_x[MAX_M], piv_z[MAX_M];
    int rx = f2_rref(hx->row_mask, hx->m, n, rref_x, piv_x);
    int rz = f2_rref(hz->row_mask, hz->m, n, rref_z, piv_z);
    int k = n - rx - rz;
    *rank_x_out = rx;
    *rank_z_out = rz;
    *k_out = k;
    if (k < 0) return -1;

    Bit256 ker_z[MAX_N], ker_x[MAX_N];
    int nkz = f2_nullspace(rref_z, piv_z, rz, n, ker_z);
    int nkx = f2_nullspace(rref_x, piv_x, rx, n, ker_x);

    int nlx = extract_logicals(ker_z, nkz, rref_x, piv_x, rx, n, lx_out);
    int nlz = extract_logicals(ker_x, nkx, rref_z, piv_z, rz, n, lz_out);
    if (nlx != k || nlz != k) return -1;

    /* Symplectic Gram-Schmidt over F_2 */
    for (int i = 0; i < k; i++) {
        int piv = -1;
        for (int j = i; j < k; j++) {
            if (b256_dot(lx_out[i], lz_out[j])) {
                piv = j;
                break;
            }
        }
        if (piv < 0) return -1;
        if (piv != i) {
            Bit256 tmp = lz_out[i];
            lz_out[i] = lz_out[piv];
            lz_out[piv] = tmp;
        }
        for (int j = 0; j < k; j++) {
            if (j != i && b256_dot(lx_out[j], lz_out[i])) {
                lx_out[j] = b256_xor(lx_out[j], lx_out[i]);
            }
        }
        for (int j = 0; j < k; j++) {
            if (j != i && b256_dot(lx_out[i], lz_out[j])) {
                lz_out[j] = b256_xor(lz_out[j], lz_out[i]);
            }
        }
    }

    /* Explicitly verify symplectic relations */
    for (int i = 0; i < k; i++) {
        for (int r = 0; r < hz->m; r++) {
            if (b256_dot(lx_out[i], hz->row_mask[r])) return -1;
        }
        for (int r = 0; r < hx->m; r++) {
            if (b256_dot(lz_out[i], hx->row_mask[r])) return -1;
        }
        for (int j = 0; j < k; j++) {
            int expected = (i == j) ? 1 : 0;
            if (b256_dot(lx_out[i], lz_out[j]) != expected) return -1;
        }
    }
    return 0;
}

static int count_c4(const SparseMat *mat) {
    int c4 = 0;
    for (int i = 0; i < mat->m; i++) {
        for (int j = i + 1; j < mat->m; j++) {
            int inter = b256_popcount(b256_and(mat->row_mask[i], mat->row_mask[j]));
            if (inter >= 2) c4 += (inter * (inter - 1)) / 2;
        }
    }
    return c4;
}

/* Exact bipartite shortest-cycle BFS girth on the Tanner graph (0..m-1 checks, m..m+n-1 qubits). */
static int compute_bipartite_girth(const SparseMat *mat) {
    int m = mat->m;
    int n = mat->n;
    int V = m + n;
    int dist[MAX_M + MAX_N];
    int parent[MAX_M + MAX_N];
    int queue[MAX_M + MAX_N];
    int best = 1000000;

    for (int s = 0; s < m; s++) {
        for (int v = 0; v < V; v++) {
            dist[v] = -1;
            parent[v] = -1;
        }
        int head = 0, tail = 0;
        dist[s] = 0;
        queue[tail++] = s;
        while (head < tail) {
            int u = queue[head++];
            int du = dist[u];
            if (2 * du >= best) continue;
            if (u < m) {
                /* Check node u -> adjacent qubit nodes m + q */
                for (int t = 0; t < mat->row_deg[u]; t++) {
                    int v = m + mat->row_supp[u][t];
                    if (dist[v] == -1) {
                        dist[v] = du + 1;
                        parent[v] = u;
                        queue[tail++] = v;
                    } else if (parent[u] != v) {
                        int cyc = du + dist[v] + 1;
                        if (cyc < best) best = cyc;
                    }
                }
            } else {
                /* Qubit node u - m -> adjacent check nodes r */
                int q = u - m;
                for (int t = 0; t < mat->col_deg[q]; t++) {
                    int v = mat->col_supp[q][t];
                    if (dist[v] == -1) {
                        dist[v] = du + 1;
                        parent[v] = u;
                        queue[tail++] = v;
                    } else if (parent[u] != v) {
                        int cyc = du + dist[v] + 1;
                        if (cyc < best) best = cyc;
                    }
                }
            }
        }
    }
    return (best < 1000000) ? best : 0;
}

/* Exact connected components of the combined CSS Tanner graph (qubits + X-checks + Z-checks). */
static int count_css_components(const SparseMat *hx, const SparseMat *hz) {
    int n = hx->n;
    int mx = hx->m;
    int mz = hz->m;
    int V = n + mx + mz;
    int vis[MAX_N + MAX_M + MAX_M];
    int queue[MAX_N + MAX_M + MAX_M];
    memset(vis, 0, sizeof(int) * (size_t)V);

    int comps = 0;
    for (int s = 0; s < n; s++) {
        if (vis[s]) continue;
        comps++;
        int head = 0, tail = 0;
        vis[s] = 1;
        queue[tail++] = s;
        while (head < tail) {
            int u = queue[head++];
            if (u < n) {
                for (int t = 0; t < hx->col_deg[u]; t++) {
                    int v = n + hx->col_supp[u][t];
                    if (!vis[v]) { vis[v] = 1; queue[tail++] = v; }
                }
                for (int t = 0; t < hz->col_deg[u]; t++) {
                    int v = n + mx + hz->col_supp[u][t];
                    if (!vis[v]) { vis[v] = 1; queue[tail++] = v; }
                }
            } else if (u < n + mx) {
                int r = u - n;
                for (int t = 0; t < hx->row_deg[r]; t++) {
                    int v = hx->row_supp[r][t];
                    if (!vis[v]) { vis[v] = 1; queue[tail++] = v; }
                }
            } else {
                int r = u - (n + mx);
                for (int t = 0; t < hz->row_deg[r]; t++) {
                    int v = hz->row_supp[r][t];
                    if (!vis[v]) { vis[v] = 1; queue[tail++] = v; }
                }
            }
        }
    }
    return comps;
}

/* Raw-matrix permutation automorphism verifier (100% sound!) */
static int verify_aut_perm(const SparseMat *hx, const SparseMat *hz, const int *perm) {
    int n = hx->n;
    int seen[MAX_N];
    memset(seen, 0, sizeof(seen));
    for (int i = 0; i < n; i++) {
        if (perm[i] < 0 || perm[i] >= n || seen[perm[i]]) return 0;
        seen[perm[i]] = 1;
    }
    for (int r = 0; r < hx->m; r++) {
        Bit256 img = b256_zero();
        for (int t = 0; t < hx->row_deg[r]; t++) {
            b256_set(&img, perm[hx->row_supp[r][t]]);
        }
        int found = 0;
        for (int r2 = 0; r2 < hx->m; r2++) {
            if (b256_eq(img, hx->row_mask[r2])) { found = 1; break; }
        }
        if (!found) return 0;
    }
    for (int r = 0; r < hz->m; r++) {
        Bit256 img = b256_zero();
        for (int t = 0; t < hz->row_deg[r]; t++) {
            b256_set(&img, perm[hz->row_supp[r][t]]);
        }
        int found = 0;
        for (int r2 = 0; r2 < hz->m; r2++) {
            if (b256_eq(img, hz->row_mask[r2])) { found = 1; break; }
        }
        if (!found) return 0;
    }
    return 1;
}

static int uf_find(int *parent, int x) {
    while (parent[x] != x) {
        parent[x] = parent[parent[x]];
        x = parent[x];
    }
    return x;
}

static void uf_union(int *parent, int a, int b) {
    int ra = uf_find(parent, a);
    int rb = uf_find(parent, b);
    if (ra != rb) {
        if (ra < rb) parent[rb] = ra;
        else parent[ra] = rb;
    }
}

static int discover_verified_orbits(const SparseMat *hx, const SparseMat *hz,
                                    int orbit_reps[MAX_N], Bit256 orbit_masks[MAX_N]) {
    int n = hx->n;
    int parent[MAX_N];
    for (int i = 0; i < n; i++) parent[i] = i;

    int perm[MAX_N];
    const int blocks[] = {1, 2, 4, 6, 10, 12, 14};
    for (int bi = 0; bi < 7; bi++) {
        int B = blocks[bi];
        if (n % B != 0 || n / B < 2) continue;
        int m = n / B;
        for (int b = 0; b < B; b++) {
            for (int i = 0; i < m; i++) {
                perm[b * m + i] = b * m + ((i + 1) % m);
            }
        }
        if (verify_aut_perm(hx, hz, perm)) {
            for (int i = 0; i < n; i++) uf_union(parent, i, perm[i]);
        }
        for (int a = 2; a < m; a++) {
            if (m % a != 0) continue;
            int bd = m / a;
            if (a > bd) continue;
            for (int blk = 0; blk < B; blk++) {
                for (int x = 0; x < a; x++) {
                    for (int y = 0; y < bd; y++) {
                        perm[blk * m + x * bd + y] = blk * m + ((x + 1) % a) * bd + y;
                    }
                }
            }
            if (verify_aut_perm(hx, hz, perm)) {
                for (int i = 0; i < n; i++) uf_union(parent, i, perm[i]);
            }
            for (int blk = 0; blk < B; blk++) {
                for (int x = 0; x < a; x++) {
                    for (int y = 0; y < bd; y++) {
                        perm[blk * m + x * bd + y] = blk * m + x * bd + ((y + 1) % bd);
                    }
                }
            }
            if (verify_aut_perm(hx, hz, perm)) {
                for (int i = 0; i < n; i++) uf_union(parent, i, perm[i]);
            }
        }
        for (int step = 2; step < m; step++) {
            if (m % step != 0) continue;
            for (int b = 0; b < B; b++) {
                for (int i = 0; i < m; i++) {
                    perm[b * m + i] = b * m + ((i + step) % m);
                }
            }
            if (verify_aut_perm(hx, hz, perm)) {
                for (int i = 0; i < n; i++) uf_union(parent, i, perm[i]);
            }
        }
    }
    if (n % 2 == 0) {
        int h = n / 2;
        for (int i = 0; i < n; i++) perm[i] = (i < h) ? (i + h) : (i - h);
        if (verify_aut_perm(hx, hz, perm)) {
            for (int i = 0; i < n; i++) uf_union(parent, i, perm[i]);
        }
    }

    int norb = 0;
    int root_to_idx[MAX_N];
    for (int i = 0; i < n; i++) root_to_idx[i] = -1;
    for (int i = 0; i < n; i++) {
        int r = uf_find(parent, i);
        if (root_to_idx[r] < 0) {
            root_to_idx[r] = norb;
            orbit_reps[norb] = i;
            orbit_masks[norb] = b256_zero();
            norb++;
        }
        b256_set(&orbit_masks[root_to_idx[r]], i);
    }
    return norb;
}

/* Connected-Codeword Exact Distance Prover */
typedef struct {
    const SparseMat *checks;
    const Bit256 *dual_logs;
    int k;
    int max_wt;
    uint64_t nodes;
    int found;
    Bit256 witness;
} DfsCtx;

static int is_nontrivial(const DfsCtx *ctx, Bit256 v) {
    for (int i = 0; i < ctx->k; i++) {
        if (b256_dot(v, ctx->dual_logs[i])) return 1;
    }
    return 0;
}

static void dfs_connected(DfsCtx *ctx, Bit256 inc, Bit256 exc, Bit256 odd_checks, int wt) {
    ctx->nodes++;
    if (b256_is_zero(odd_checks)) {
        /* Closed sub-codeword in ker(H_check): by Connected-Codeword Theorem,
         * no minimal nontrivial logical can properly extend a closed sub-codeword! */
        if (is_nontrivial(ctx, inc)) {
            ctx->found = 1;
            ctx->witness = inc;
        }
        return;
    }
    if (wt >= ctx->max_wt) return;

    /* Exact pigeonhole lower bound: each remaining qubit touches at most
     * max_col_deg checks, so flipping k qubits can clear at most k * max_col_deg
     * odd checks. Hence we need at least ceil(popcount(odd_checks) / max_col_deg)
     * additional qubits. */
    int num_odd = b256_popcount(odd_checks);
    int min_add = (num_odd + ctx->checks->max_col_deg - 1) / ctx->checks->max_col_deg;
    if (wt + min_add > ctx->max_wt) return;

    /* Pick the odd check with minimum remaining free qubits (MRV) */
    Bit256 fixed = b256_or(inc, exc);
    int best_c = -1;
    int best_free = 1000;
    int best_qs[MAX_ROW_WT];
    int best_cnt = 0;

    for (int wi = 0; wi < 4; wi++) {
        uint64_t bits = odd_checks.w[wi];
        while (bits) {
            int c = (wi << 6) + ctz64(bits);
            bits &= (bits - 1ULL);
            int deg = ctx->checks->row_deg[c];
            int fcnt = 0;
            int fqs[MAX_ROW_WT];
            for (int t = 0; t < deg; t++) {
                int q = ctx->checks->row_supp[c][t];
                if (!b256_test(&fixed, q)) {
                    fqs[fcnt++] = q;
                }
            }
            if (fcnt == 0) return; /* Dead odd check -> unsatisfiable! */
            if (fcnt < best_free) {
                best_free = fcnt;
                best_c = c;
                best_cnt = fcnt;
                for (int t = 0; t < fcnt; t++) best_qs[t] = fqs[t];
                if (best_free == 1) goto branch_now;
            }
        }
    }

branch_now:
    if (best_c < 0) return;
    Bit256 cur_exc = exc;
    for (int t = 0; t < best_cnt; t++) {
        int q = best_qs[t];
        Bit256 next_inc = inc;
        b256_set(&next_inc, q);
        Bit256 next_odd = b256_xor(odd_checks, ctx->checks->col_mask[q]);
        dfs_connected(ctx, next_inc, cur_exc, next_odd, wt + 1);
        if (ctx->found) return;
        b256_set(&cur_exc, q);
    }
}

static int run_exact_distance_check(const SparseMat *checks, const Bit256 *dual_logs, int k,
                                    int target_d, int use_orbits,
                                    int norb, const int *orbit_reps, const Bit256 *orbit_masks,
                                    uint64_t *nodes_lb_out, Bit256 *witness_out) {
    int n = checks->n;
    DfsCtx ctx;
    ctx.checks = checks;
    ctx.dual_logs = dual_logs;
    ctx.k = k;

    /* 1. Prove strict lower bound: NO nontrivial logical of weight <= target_d - 1 */
    ctx.max_wt = target_d - 1;
    ctx.nodes = 0;
    ctx.found = 0;
    ctx.witness = b256_zero();

    Bit256 prev_exc = b256_zero();
    if (use_orbits) {
        for (int oi = 0; oi < norb; oi++) {
            int rep = orbit_reps[oi];
            Bit256 inc = b256_zero();
            b256_set(&inc, rep);
            dfs_connected(&ctx, inc, prev_exc, checks->col_mask[rep], 1);
            if (ctx.found) {
                fprintf(stderr, "[FAIL] Found strictly lighter logical of weight %d < %d!\n",
                        b256_popcount(ctx.witness), target_d);
                return -1;
            }
            prev_exc = b256_or(prev_exc, orbit_masks[oi]);
        }
    } else {
        for (int q = 0; q < n; q++) {
            Bit256 inc = b256_zero();
            b256_set(&inc, q);
            dfs_connected(&ctx, inc, prev_exc, checks->col_mask[q], 1);
            if (ctx.found) {
                fprintf(stderr, "[FAIL] Found strictly lighter logical of weight %d < %d!\n",
                        b256_popcount(ctx.witness), target_d);
                return -1;
            }
            b256_set(&prev_exc, q);
        }
    }
    *nodes_lb_out = ctx.nodes;

    /* 2. Prove upper bound: find and verify an explicit nontrivial logical of weight == target_d */
    ctx.max_wt = target_d;
    ctx.nodes = 0;
    ctx.found = 0;
    prev_exc = b256_zero();
    if (use_orbits) {
        for (int oi = 0; oi < norb && !ctx.found; oi++) {
            int rep = orbit_reps[oi];
            Bit256 inc = b256_zero();
            b256_set(&inc, rep);
            dfs_connected(&ctx, inc, prev_exc, checks->col_mask[rep], 1);
            prev_exc = b256_or(prev_exc, orbit_masks[oi]);
        }
    } else {
        for (int q = 0; q < n && !ctx.found; q++) {
            Bit256 inc = b256_zero();
            b256_set(&inc, q);
            dfs_connected(&ctx, inc, prev_exc, checks->col_mask[q], 1);
            b256_set(&prev_exc, q);
        }
    }
    if (!ctx.found || b256_popcount(ctx.witness) != target_d) {
        fprintf(stderr, "[FAIL] Could not find witness of exact weight %d!\n", target_d);
        return -1;
    }
    /* Double-check witness from scratch */
    for (int r = 0; r < checks->m; r++) {
        if (b256_dot(ctx.witness, checks->row_mask[r])) {
            fprintf(stderr, "[FAIL] Witness failed check orthogonality!\n");
            return -1;
        }
    }
    if (!is_nontrivial(&ctx, ctx.witness)) {
        fprintf(stderr, "[FAIL] Witness is trivial stabilizer!\n");
        return -1;
    }
    *witness_out = ctx.witness;
    return 0;
}

static int verify_single_code(const char *hx_path, const char *hz_path,
                              int exp_n, int exp_k, int exp_dx, int exp_dz, int exp_w,
                              int exp_gx, int exp_gz, int exp_comps,
                              int mode_orbits) {
    SparseMat hx, hz;
    if (parse_alist(hx_path, &hx) != 0) return -1;
    if (parse_alist(hz_path, &hz) != 0) return -1;
    if (hx.n != hz.n || (exp_n > 0 && hx.n != exp_n)) {
        fprintf(stderr, "[FAIL] Block length mismatch: hx.n=%d hz.n=%d expected=%d\n",
                hx.n, hz.n, exp_n);
        return -1;
    }
    /* Strict uniform check weight */
    for (int i = 0; i < hx.m; i++) {
        if (hx.row_deg[i] != exp_w) {
            fprintf(stderr, "[FAIL] H_X row %d has weight %d != %d\n", i, hx.row_deg[i], exp_w);
            return -1;
        }
    }
    for (int i = 0; i < hz.m; i++) {
        if (hz.row_deg[i] != exp_w) {
            fprintf(stderr, "[FAIL] H_Z row %d has weight %d != %d\n", i, hz.row_deg[i], exp_w);
            return -1;
        }
    }
    /* Exact CSS orthogonality H_X * H_Z^T = 0 */
    for (int i = 0; i < hx.m; i++) {
        for (int j = 0; j < hz.m; j++) {
            if (b256_dot(hx.row_mask[i], hz.row_mask[j])) {
                fprintf(stderr, "[FAIL] CSS orthogonality failed at X[%d].Z[%d] != 0\n", i, j);
                return -1;
            }
        }
    }

    int rx = 0, rz = 0, k = 0;
    Bit256 lx[MAX_N], lz[MAX_N];
    if (build_symplectic_basis(&hx, &hz, &rx, &rz, &k, lx, lz) != 0) {
        fprintf(stderr, "[FAIL] Symplectic basis construction/verification failed\n");
        return -1;
    }
    if (exp_k >= 0 && k != exp_k) {
        fprintf(stderr, "[FAIL] Logical dimension mismatch: got k=%d expected=%d\n", k, exp_k);
        return -1;
    }

    int c4x = count_c4(&hx);
    int c4z = count_c4(&hz);
    int gx = compute_bipartite_girth(&hx);
    int gz = compute_bipartite_girth(&hz);
    int comps = count_css_components(&hx, &hz);
    if (exp_gx > 0 && gx != exp_gx) {
        fprintf(stderr, "[FAIL] Exact BFS girth_X mismatch: got %d expected %d\n", gx, exp_gx);
        return -1;
    }
    if (exp_gz > 0 && gz != exp_gz) {
        fprintf(stderr, "[FAIL] Exact BFS girth_Z mismatch: got %d expected %d\n", gz, exp_gz);
        return -1;
    }
    if (exp_comps > 0 && comps != exp_comps) {
        fprintf(stderr, "[FAIL] CSS Tanner connected components mismatch: got %d expected %d\n", comps, exp_comps);
        return -1;
    }

    int orbit_reps[MAX_N];
    Bit256 orbit_masks[MAX_N];
    int norb = hx.n;
    if (mode_orbits) {
        norb = discover_verified_orbits(&hx, &hz, orbit_reps, orbit_masks);
    }

    clock_t t0 = clock();
    uint64_t nodes_x = 0, nodes_z = 0;
    Bit256 wx, wz;
    if (run_exact_distance_check(&hz, lz, k, exp_dx, mode_orbits, norb, orbit_reps, orbit_masks,
                                 &nodes_x, &wx) != 0) {
        return -1;
    }
    if (run_exact_distance_check(&hx, lx, k, exp_dz, mode_orbits, norb, orbit_reps, orbit_masks,
                                 &nodes_z, &wz) != 0) {
        return -1;
    }
    clock_t t1 = clock();
    long ms = (long)(((t1 - t0) * 1000L) / CLOCKS_PER_SEC);

    printf("[PASS] [[%3d,%2d,%2d]] (dX=%2d, dZ=%2d) w=%d g=(%d,%d) comps=%d c4=(%2d,%2d) mode=%s(%3d orbs) nodes=(%10llu,%10llu) time=%ld ms\n",
           hx.n, k, (exp_dx < exp_dz ? exp_dx : exp_dz), exp_dx, exp_dz, exp_w,
           gx, gz, comps, c4x, c4z,
           mode_orbits ? "verif-aut" : "zero-sym ",
           norb,
           (unsigned long long)nodes_x, (unsigned long long)nodes_z, ms);
    fflush(stdout);
    return 0;
}

typedef struct {
    const char *slug;
    int n, k, dx, dz;
    int gx, gz, comps;
    int use_verified_aut; /* 0 = zero-symmetry (all n qubits), 1 = self-verified raw automorphisms */
} CodeEntry;

static const CodeEntry ALL_25_CODES[] = {
    /* 15 Connected Strict Weight-6 Frontier CSS Codes (ALL verified zero-symmetry!) */
    {"01_pp_210_30_10",      210, 30, 10, 10, 6, 6, 1, 0},
    {"02_pp_154_22_9",       154, 22,  9,  9, 6, 6, 1, 0},
    {"03_pp_182_26_9",       182, 26,  9,  9, 6, 6, 1, 0},
    {"04_pp_168_24_9",       168, 24,  9,  9, 6, 6, 1, 0},
    {"05_pp_180_31_8",       180, 31,  8,  8, 6, 6, 1, 0},
    {"06_pp_204_35_8",       204, 35,  8,  8, 6, 6, 1, 0},
    {"07_pp_216_37_8",       216, 37,  8,  8, 6, 6, 1, 0},
    {"08_pp_112_16_8",       112, 16,  8,  8, 6, 6, 1, 0},
    {"09_pp_130_26_6",       130, 26,  6,  6, 6, 6, 1, 0},
    {"10_pp_110_22_6",       110, 22,  6,  6, 6, 6, 1, 0},
    {"11_pp_140_28_6",       140, 28,  6,  6, 6, 6, 1, 0},
    {"12_pp_80_16_6",         80, 16,  6,  6, 4, 4, 1, 0},
    {"13_pp_84_12_7",         84, 12,  7,  7, 6, 6, 1, 0},
    {"14_pp_98_14_7",         98, 14,  7,  7, 6, 6, 1, 0},
    {"15_pp_70_14_5",         70, 14,  5,  5, 6, 4, 1, 0},
    /* 2 Decomposable 2BGA Exact-Distance Lean 4 Benchmarks (3x and 5x [[30,8,4]]) */
    {"16_bga_90_24_4",        90, 24,  4,  4, 6, 6, 3, 0},
    {"17_bga_150_40_4",      150, 40,  4,  4, 6, 6, 5, 0},
    /* 7 Re-Certified Landmark Weight-6 Parameter Triples (incl. 3 novel LP_2x2, girth-8 [[192,12,14]]) */
    {"18_pp_196_28_10",      196, 28, 10, 10, 6, 6, 1, 0},
    {"19_lp22_192_12_14",    192, 12, 14, 14, 8, 8, 1, 1},
    {"20_bga_210_10_16",     210, 10, 16, 16, 6, 6, 1, 1},
    {"21_lp22_192_16_12",    192, 16, 12, 12, 6, 6, 1, 0},
    {"22_lp22_168_10_14",    168, 10, 14, 14, 4, 4, 1, 0},
    {"23_lp22_124_10_12",    124, 10, 12, 12, 6, 6, 1, 0},
    {"24_bga_180_8_16",      180,  8, 16, 16, 6, 6, 1, 1},
    /* 1 Canonical Benchmark: IBM Nature 2024 Gross Code */
    {"25_bb_gross_144_12_12",144, 12, 12, 12, 6, 6, 1, 0}
};

int main(int argc, char **argv) {
    if (argc >= 2 && strcmp(argv[1], "--all") == 0) {
        const char *alist_dir = (argc >= 3) ? argv[2] : "alist";
        int force_orbits = (argc >= 4 && strcmp(argv[3], "--orbits") == 0);
        int count = (int)(sizeof(ALL_25_CODES) / sizeof(ALL_25_CODES[0]));
        printf("=== Strict C99 Exact Alist CSS qLDPC Verifier v1.1.0 (%d codes, w=6, zero-float) ===\n", count);
        clock_t t_all0 = clock();
        for (int i = 0; i < count; i++) {
            char hx_path[512], hz_path[512];
            snprintf(hx_path, sizeof(hx_path), "%s/%s_hx.alist", alist_dir, ALL_25_CODES[i].slug);
            snprintf(hz_path, sizeof(hz_path), "%s/%s_hz.alist", alist_dir, ALL_25_CODES[i].slug);
            int mode = force_orbits ? 1 : ALL_25_CODES[i].use_verified_aut;
            if (verify_single_code(hx_path, hz_path,
                                   ALL_25_CODES[i].n, ALL_25_CODES[i].k,
                                   ALL_25_CODES[i].dx, ALL_25_CODES[i].dz, 6,
                                   ALL_25_CODES[i].gx, ALL_25_CODES[i].gz, ALL_25_CODES[i].comps,
                                   mode) != 0) {
                fprintf(stderr, "[FATAL] Verification failed on %s\n", ALL_25_CODES[i].slug);
                return 1;
            }
        }
        clock_t t_all1 = clock();
        long total_ms = (long)(((t_all1 - t_all0) * 1000L) / CLOCKS_PER_SEC);
        printf("=== ALL %d/25 STRICT w=6 CODES EXACT-CERTIFIED IN C99 (%ld ms total) ===\n",
               count, total_ms);
        return 0;
    }

    if (argc >= 7 && strcmp(argv[1], "--single") == 0) {
        const char *hx_path = argv[2];
        const char *hz_path = argv[3];
        int n = atoi(argv[4]);
        int k = atoi(argv[5]);
        int dx = atoi(argv[6]);
        int dz = (argc >= 8) ? atoi(argv[7]) : dx;
        int mode = (argc >= 9 && strcmp(argv[8], "--orbits") == 0) ? 1 : 0;
        return verify_single_code(hx_path, hz_path, n, k, dx, dz, 6, 0, 0, 0, mode) == 0 ? 0 : 1;
    }

    fprintf(stderr,
            "Usage:\n"
            "  %s --all [alist_dir] [--orbits]\n"
            "  %s --single <hx.alist> <hz.alist> <n> <k> <dx> [dz] [--orbits]\n",
            argv[0], argv[0]);
    return 2;
}
