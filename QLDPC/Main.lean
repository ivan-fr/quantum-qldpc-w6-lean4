/-
  QLDPC.Main
  Top-level aggregation of all 25 strict weight-6 CSS qLDPC codes and
  all 13 pure-kernel exact minimum-distance proofs.
-/

import QLDPC.CSSCore
import QLDPC.ConnectedDistance
import QLDPC.Records.Code_01_210_30_10
import QLDPC.Records.Code_02_154_22_9
import QLDPC.Records.Code_03_182_26_9
import QLDPC.Records.Code_04_168_24_9
import QLDPC.Records.Code_05_180_31_8
import QLDPC.Records.Code_06_204_35_8
import QLDPC.Records.Code_07_216_37_8
import QLDPC.Records.Code_08_112_16_8
import QLDPC.Records.Code_09_130_26_6
import QLDPC.Records.Code_10_110_22_6
import QLDPC.Records.Code_11_140_28_6
import QLDPC.Records.Code_12_80_16_6
import QLDPC.Records.Code_13_84_12_7
import QLDPC.Records.Code_14_98_14_7
import QLDPC.Records.Code_15_70_14_5
import QLDPC.Records.Code_16_90_24_4
import QLDPC.Records.Code_17_150_40_4
import QLDPC.Records.Code_18_196_28_10
import QLDPC.Records.Code_19_192_12_14
import QLDPC.Records.Code_20_210_10_16
import QLDPC.Records.Code_21_192_16_12
import QLDPC.Records.Code_22_168_10_14
import QLDPC.Records.Code_23_124_10_12
import QLDPC.Records.Code_24_180_8_16
import QLDPC.Records.Code_25_144_12_12
import QLDPC.ExactProofs.Exact_05_180_31_8
import QLDPC.ExactProofs.Exact_06_204_35_8
import QLDPC.ExactProofs.Exact_07_216_37_8
import QLDPC.ExactProofs.Exact_08_112_16_8
import QLDPC.ExactProofs.Exact_09_130_26_6
import QLDPC.ExactProofs.Exact_10_110_22_6
import QLDPC.ExactProofs.Exact_11_140_28_6
import QLDPC.ExactProofs.Exact_12_80_16_6
import QLDPC.ExactProofs.Exact_13_84_12_7
import QLDPC.ExactProofs.Exact_14_98_14_7
import QLDPC.ExactProofs.Exact_15_70_14_5
import QLDPC.ExactProofs.Exact_16_90_24_4
import QLDPC.ExactProofs.Exact_17_150_40_4

namespace QLDPC.Main

/-- Total number of strict weight-6 CSS qLDPC codes certified in this library. -/
def totalCertifiedCodes : Nat := 25

/-- Total number of strict weight-6 codes with pure-kernel exact distance proofs (11 connected frontier codes + 2 decomposable benchmarks). -/
def totalPureKernelExactDistanceProofs : Nat := 13

/-- All 25 strict weight-6 CSS codes simultaneously satisfy `H_X * H_Z^T = 0` and uniform check weight `w = 6`. -/
theorem all_25_codes_css_weight_6 :
    ((∀ rx ∈ QLDPC.Records.Code_01_210_30_10.hx, ∀ rz ∈ QLDPC.Records.Code_01_210_30_10.hz, QLDPC.dotF2 QLDPC.Records.Code_01_210_30_10.n rx rz = false) ∧ (∀ r ∈ QLDPC.Records.Code_01_210_30_10.hx, QLDPC.popcount QLDPC.Records.Code_01_210_30_10.n r = 6) ∧ (∀ r ∈ QLDPC.Records.Code_01_210_30_10.hz, QLDPC.popcount QLDPC.Records.Code_01_210_30_10.n r = 6)) ∧
    ((∀ rx ∈ QLDPC.Records.Code_02_154_22_9.hx, ∀ rz ∈ QLDPC.Records.Code_02_154_22_9.hz, QLDPC.dotF2 QLDPC.Records.Code_02_154_22_9.n rx rz = false) ∧ (∀ r ∈ QLDPC.Records.Code_02_154_22_9.hx, QLDPC.popcount QLDPC.Records.Code_02_154_22_9.n r = 6) ∧ (∀ r ∈ QLDPC.Records.Code_02_154_22_9.hz, QLDPC.popcount QLDPC.Records.Code_02_154_22_9.n r = 6)) ∧
    ((∀ rx ∈ QLDPC.Records.Code_03_182_26_9.hx, ∀ rz ∈ QLDPC.Records.Code_03_182_26_9.hz, QLDPC.dotF2 QLDPC.Records.Code_03_182_26_9.n rx rz = false) ∧ (∀ r ∈ QLDPC.Records.Code_03_182_26_9.hx, QLDPC.popcount QLDPC.Records.Code_03_182_26_9.n r = 6) ∧ (∀ r ∈ QLDPC.Records.Code_03_182_26_9.hz, QLDPC.popcount QLDPC.Records.Code_03_182_26_9.n r = 6)) ∧
    ((∀ rx ∈ QLDPC.Records.Code_04_168_24_9.hx, ∀ rz ∈ QLDPC.Records.Code_04_168_24_9.hz, QLDPC.dotF2 QLDPC.Records.Code_04_168_24_9.n rx rz = false) ∧ (∀ r ∈ QLDPC.Records.Code_04_168_24_9.hx, QLDPC.popcount QLDPC.Records.Code_04_168_24_9.n r = 6) ∧ (∀ r ∈ QLDPC.Records.Code_04_168_24_9.hz, QLDPC.popcount QLDPC.Records.Code_04_168_24_9.n r = 6)) ∧
    ((∀ rx ∈ QLDPC.Records.Code_05_180_31_8.hx, ∀ rz ∈ QLDPC.Records.Code_05_180_31_8.hz, QLDPC.dotF2 QLDPC.Records.Code_05_180_31_8.n rx rz = false) ∧ (∀ r ∈ QLDPC.Records.Code_05_180_31_8.hx, QLDPC.popcount QLDPC.Records.Code_05_180_31_8.n r = 6) ∧ (∀ r ∈ QLDPC.Records.Code_05_180_31_8.hz, QLDPC.popcount QLDPC.Records.Code_05_180_31_8.n r = 6)) ∧
    ((∀ rx ∈ QLDPC.Records.Code_06_204_35_8.hx, ∀ rz ∈ QLDPC.Records.Code_06_204_35_8.hz, QLDPC.dotF2 QLDPC.Records.Code_06_204_35_8.n rx rz = false) ∧ (∀ r ∈ QLDPC.Records.Code_06_204_35_8.hx, QLDPC.popcount QLDPC.Records.Code_06_204_35_8.n r = 6) ∧ (∀ r ∈ QLDPC.Records.Code_06_204_35_8.hz, QLDPC.popcount QLDPC.Records.Code_06_204_35_8.n r = 6)) ∧
    ((∀ rx ∈ QLDPC.Records.Code_07_216_37_8.hx, ∀ rz ∈ QLDPC.Records.Code_07_216_37_8.hz, QLDPC.dotF2 QLDPC.Records.Code_07_216_37_8.n rx rz = false) ∧ (∀ r ∈ QLDPC.Records.Code_07_216_37_8.hx, QLDPC.popcount QLDPC.Records.Code_07_216_37_8.n r = 6) ∧ (∀ r ∈ QLDPC.Records.Code_07_216_37_8.hz, QLDPC.popcount QLDPC.Records.Code_07_216_37_8.n r = 6)) ∧
    ((∀ rx ∈ QLDPC.Records.Code_08_112_16_8.hx, ∀ rz ∈ QLDPC.Records.Code_08_112_16_8.hz, QLDPC.dotF2 QLDPC.Records.Code_08_112_16_8.n rx rz = false) ∧ (∀ r ∈ QLDPC.Records.Code_08_112_16_8.hx, QLDPC.popcount QLDPC.Records.Code_08_112_16_8.n r = 6) ∧ (∀ r ∈ QLDPC.Records.Code_08_112_16_8.hz, QLDPC.popcount QLDPC.Records.Code_08_112_16_8.n r = 6)) ∧
    ((∀ rx ∈ QLDPC.Records.Code_09_130_26_6.hx, ∀ rz ∈ QLDPC.Records.Code_09_130_26_6.hz, QLDPC.dotF2 QLDPC.Records.Code_09_130_26_6.n rx rz = false) ∧ (∀ r ∈ QLDPC.Records.Code_09_130_26_6.hx, QLDPC.popcount QLDPC.Records.Code_09_130_26_6.n r = 6) ∧ (∀ r ∈ QLDPC.Records.Code_09_130_26_6.hz, QLDPC.popcount QLDPC.Records.Code_09_130_26_6.n r = 6)) ∧
    ((∀ rx ∈ QLDPC.Records.Code_10_110_22_6.hx, ∀ rz ∈ QLDPC.Records.Code_10_110_22_6.hz, QLDPC.dotF2 QLDPC.Records.Code_10_110_22_6.n rx rz = false) ∧ (∀ r ∈ QLDPC.Records.Code_10_110_22_6.hx, QLDPC.popcount QLDPC.Records.Code_10_110_22_6.n r = 6) ∧ (∀ r ∈ QLDPC.Records.Code_10_110_22_6.hz, QLDPC.popcount QLDPC.Records.Code_10_110_22_6.n r = 6)) ∧
    ((∀ rx ∈ QLDPC.Records.Code_11_140_28_6.hx, ∀ rz ∈ QLDPC.Records.Code_11_140_28_6.hz, QLDPC.dotF2 QLDPC.Records.Code_11_140_28_6.n rx rz = false) ∧ (∀ r ∈ QLDPC.Records.Code_11_140_28_6.hx, QLDPC.popcount QLDPC.Records.Code_11_140_28_6.n r = 6) ∧ (∀ r ∈ QLDPC.Records.Code_11_140_28_6.hz, QLDPC.popcount QLDPC.Records.Code_11_140_28_6.n r = 6)) ∧
    ((∀ rx ∈ QLDPC.Records.Code_12_80_16_6.hx, ∀ rz ∈ QLDPC.Records.Code_12_80_16_6.hz, QLDPC.dotF2 QLDPC.Records.Code_12_80_16_6.n rx rz = false) ∧ (∀ r ∈ QLDPC.Records.Code_12_80_16_6.hx, QLDPC.popcount QLDPC.Records.Code_12_80_16_6.n r = 6) ∧ (∀ r ∈ QLDPC.Records.Code_12_80_16_6.hz, QLDPC.popcount QLDPC.Records.Code_12_80_16_6.n r = 6)) ∧
    ((∀ rx ∈ QLDPC.Records.Code_13_84_12_7.hx, ∀ rz ∈ QLDPC.Records.Code_13_84_12_7.hz, QLDPC.dotF2 QLDPC.Records.Code_13_84_12_7.n rx rz = false) ∧ (∀ r ∈ QLDPC.Records.Code_13_84_12_7.hx, QLDPC.popcount QLDPC.Records.Code_13_84_12_7.n r = 6) ∧ (∀ r ∈ QLDPC.Records.Code_13_84_12_7.hz, QLDPC.popcount QLDPC.Records.Code_13_84_12_7.n r = 6)) ∧
    ((∀ rx ∈ QLDPC.Records.Code_14_98_14_7.hx, ∀ rz ∈ QLDPC.Records.Code_14_98_14_7.hz, QLDPC.dotF2 QLDPC.Records.Code_14_98_14_7.n rx rz = false) ∧ (∀ r ∈ QLDPC.Records.Code_14_98_14_7.hx, QLDPC.popcount QLDPC.Records.Code_14_98_14_7.n r = 6) ∧ (∀ r ∈ QLDPC.Records.Code_14_98_14_7.hz, QLDPC.popcount QLDPC.Records.Code_14_98_14_7.n r = 6)) ∧
    ((∀ rx ∈ QLDPC.Records.Code_15_70_14_5.hx, ∀ rz ∈ QLDPC.Records.Code_15_70_14_5.hz, QLDPC.dotF2 QLDPC.Records.Code_15_70_14_5.n rx rz = false) ∧ (∀ r ∈ QLDPC.Records.Code_15_70_14_5.hx, QLDPC.popcount QLDPC.Records.Code_15_70_14_5.n r = 6) ∧ (∀ r ∈ QLDPC.Records.Code_15_70_14_5.hz, QLDPC.popcount QLDPC.Records.Code_15_70_14_5.n r = 6)) ∧
    ((∀ rx ∈ QLDPC.Records.Code_16_90_24_4.hx, ∀ rz ∈ QLDPC.Records.Code_16_90_24_4.hz, QLDPC.dotF2 QLDPC.Records.Code_16_90_24_4.n rx rz = false) ∧ (∀ r ∈ QLDPC.Records.Code_16_90_24_4.hx, QLDPC.popcount QLDPC.Records.Code_16_90_24_4.n r = 6) ∧ (∀ r ∈ QLDPC.Records.Code_16_90_24_4.hz, QLDPC.popcount QLDPC.Records.Code_16_90_24_4.n r = 6)) ∧
    ((∀ rx ∈ QLDPC.Records.Code_17_150_40_4.hx, ∀ rz ∈ QLDPC.Records.Code_17_150_40_4.hz, QLDPC.dotF2 QLDPC.Records.Code_17_150_40_4.n rx rz = false) ∧ (∀ r ∈ QLDPC.Records.Code_17_150_40_4.hx, QLDPC.popcount QLDPC.Records.Code_17_150_40_4.n r = 6) ∧ (∀ r ∈ QLDPC.Records.Code_17_150_40_4.hz, QLDPC.popcount QLDPC.Records.Code_17_150_40_4.n r = 6)) ∧
    ((∀ rx ∈ QLDPC.Records.Code_18_196_28_10.hx, ∀ rz ∈ QLDPC.Records.Code_18_196_28_10.hz, QLDPC.dotF2 QLDPC.Records.Code_18_196_28_10.n rx rz = false) ∧ (∀ r ∈ QLDPC.Records.Code_18_196_28_10.hx, QLDPC.popcount QLDPC.Records.Code_18_196_28_10.n r = 6) ∧ (∀ r ∈ QLDPC.Records.Code_18_196_28_10.hz, QLDPC.popcount QLDPC.Records.Code_18_196_28_10.n r = 6)) ∧
    ((∀ rx ∈ QLDPC.Records.Code_19_192_12_14.hx, ∀ rz ∈ QLDPC.Records.Code_19_192_12_14.hz, QLDPC.dotF2 QLDPC.Records.Code_19_192_12_14.n rx rz = false) ∧ (∀ r ∈ QLDPC.Records.Code_19_192_12_14.hx, QLDPC.popcount QLDPC.Records.Code_19_192_12_14.n r = 6) ∧ (∀ r ∈ QLDPC.Records.Code_19_192_12_14.hz, QLDPC.popcount QLDPC.Records.Code_19_192_12_14.n r = 6)) ∧
    ((∀ rx ∈ QLDPC.Records.Code_20_210_10_16.hx, ∀ rz ∈ QLDPC.Records.Code_20_210_10_16.hz, QLDPC.dotF2 QLDPC.Records.Code_20_210_10_16.n rx rz = false) ∧ (∀ r ∈ QLDPC.Records.Code_20_210_10_16.hx, QLDPC.popcount QLDPC.Records.Code_20_210_10_16.n r = 6) ∧ (∀ r ∈ QLDPC.Records.Code_20_210_10_16.hz, QLDPC.popcount QLDPC.Records.Code_20_210_10_16.n r = 6)) ∧
    ((∀ rx ∈ QLDPC.Records.Code_21_192_16_12.hx, ∀ rz ∈ QLDPC.Records.Code_21_192_16_12.hz, QLDPC.dotF2 QLDPC.Records.Code_21_192_16_12.n rx rz = false) ∧ (∀ r ∈ QLDPC.Records.Code_21_192_16_12.hx, QLDPC.popcount QLDPC.Records.Code_21_192_16_12.n r = 6) ∧ (∀ r ∈ QLDPC.Records.Code_21_192_16_12.hz, QLDPC.popcount QLDPC.Records.Code_21_192_16_12.n r = 6)) ∧
    ((∀ rx ∈ QLDPC.Records.Code_22_168_10_14.hx, ∀ rz ∈ QLDPC.Records.Code_22_168_10_14.hz, QLDPC.dotF2 QLDPC.Records.Code_22_168_10_14.n rx rz = false) ∧ (∀ r ∈ QLDPC.Records.Code_22_168_10_14.hx, QLDPC.popcount QLDPC.Records.Code_22_168_10_14.n r = 6) ∧ (∀ r ∈ QLDPC.Records.Code_22_168_10_14.hz, QLDPC.popcount QLDPC.Records.Code_22_168_10_14.n r = 6)) ∧
    ((∀ rx ∈ QLDPC.Records.Code_23_124_10_12.hx, ∀ rz ∈ QLDPC.Records.Code_23_124_10_12.hz, QLDPC.dotF2 QLDPC.Records.Code_23_124_10_12.n rx rz = false) ∧ (∀ r ∈ QLDPC.Records.Code_23_124_10_12.hx, QLDPC.popcount QLDPC.Records.Code_23_124_10_12.n r = 6) ∧ (∀ r ∈ QLDPC.Records.Code_23_124_10_12.hz, QLDPC.popcount QLDPC.Records.Code_23_124_10_12.n r = 6)) ∧
    ((∀ rx ∈ QLDPC.Records.Code_24_180_8_16.hx, ∀ rz ∈ QLDPC.Records.Code_24_180_8_16.hz, QLDPC.dotF2 QLDPC.Records.Code_24_180_8_16.n rx rz = false) ∧ (∀ r ∈ QLDPC.Records.Code_24_180_8_16.hx, QLDPC.popcount QLDPC.Records.Code_24_180_8_16.n r = 6) ∧ (∀ r ∈ QLDPC.Records.Code_24_180_8_16.hz, QLDPC.popcount QLDPC.Records.Code_24_180_8_16.n r = 6)) ∧
    ((∀ rx ∈ QLDPC.Records.Code_25_144_12_12.hx, ∀ rz ∈ QLDPC.Records.Code_25_144_12_12.hz, QLDPC.dotF2 QLDPC.Records.Code_25_144_12_12.n rx rz = false) ∧ (∀ r ∈ QLDPC.Records.Code_25_144_12_12.hx, QLDPC.popcount QLDPC.Records.Code_25_144_12_12.n r = 6) ∧ (∀ r ∈ QLDPC.Records.Code_25_144_12_12.hz, QLDPC.popcount QLDPC.Records.Code_25_144_12_12.n r = 6)) :=
  ⟨⟨QLDPC.Records.Code_01_210_30_10.css_orthogonal, QLDPC.Records.Code_01_210_30_10.uniform_weight_6⟩, ⟨⟨QLDPC.Records.Code_02_154_22_9.css_orthogonal, QLDPC.Records.Code_02_154_22_9.uniform_weight_6⟩, ⟨⟨QLDPC.Records.Code_03_182_26_9.css_orthogonal, QLDPC.Records.Code_03_182_26_9.uniform_weight_6⟩, ⟨⟨QLDPC.Records.Code_04_168_24_9.css_orthogonal, QLDPC.Records.Code_04_168_24_9.uniform_weight_6⟩, ⟨⟨QLDPC.Records.Code_05_180_31_8.css_orthogonal, QLDPC.Records.Code_05_180_31_8.uniform_weight_6⟩, ⟨⟨QLDPC.Records.Code_06_204_35_8.css_orthogonal, QLDPC.Records.Code_06_204_35_8.uniform_weight_6⟩, ⟨⟨QLDPC.Records.Code_07_216_37_8.css_orthogonal, QLDPC.Records.Code_07_216_37_8.uniform_weight_6⟩, ⟨⟨QLDPC.Records.Code_08_112_16_8.css_orthogonal, QLDPC.Records.Code_08_112_16_8.uniform_weight_6⟩, ⟨⟨QLDPC.Records.Code_09_130_26_6.css_orthogonal, QLDPC.Records.Code_09_130_26_6.uniform_weight_6⟩, ⟨⟨QLDPC.Records.Code_10_110_22_6.css_orthogonal, QLDPC.Records.Code_10_110_22_6.uniform_weight_6⟩, ⟨⟨QLDPC.Records.Code_11_140_28_6.css_orthogonal, QLDPC.Records.Code_11_140_28_6.uniform_weight_6⟩, ⟨⟨QLDPC.Records.Code_12_80_16_6.css_orthogonal, QLDPC.Records.Code_12_80_16_6.uniform_weight_6⟩, ⟨⟨QLDPC.Records.Code_13_84_12_7.css_orthogonal, QLDPC.Records.Code_13_84_12_7.uniform_weight_6⟩, ⟨⟨QLDPC.Records.Code_14_98_14_7.css_orthogonal, QLDPC.Records.Code_14_98_14_7.uniform_weight_6⟩, ⟨⟨QLDPC.Records.Code_15_70_14_5.css_orthogonal, QLDPC.Records.Code_15_70_14_5.uniform_weight_6⟩, ⟨⟨QLDPC.Records.Code_16_90_24_4.css_orthogonal, QLDPC.Records.Code_16_90_24_4.uniform_weight_6⟩, ⟨⟨QLDPC.Records.Code_17_150_40_4.css_orthogonal, QLDPC.Records.Code_17_150_40_4.uniform_weight_6⟩, ⟨⟨QLDPC.Records.Code_18_196_28_10.css_orthogonal, QLDPC.Records.Code_18_196_28_10.uniform_weight_6⟩, ⟨⟨QLDPC.Records.Code_19_192_12_14.css_orthogonal, QLDPC.Records.Code_19_192_12_14.uniform_weight_6⟩, ⟨⟨QLDPC.Records.Code_20_210_10_16.css_orthogonal, QLDPC.Records.Code_20_210_10_16.uniform_weight_6⟩, ⟨⟨QLDPC.Records.Code_21_192_16_12.css_orthogonal, QLDPC.Records.Code_21_192_16_12.uniform_weight_6⟩, ⟨⟨QLDPC.Records.Code_22_168_10_14.css_orthogonal, QLDPC.Records.Code_22_168_10_14.uniform_weight_6⟩, ⟨⟨QLDPC.Records.Code_23_124_10_12.css_orthogonal, QLDPC.Records.Code_23_124_10_12.uniform_weight_6⟩, ⟨⟨QLDPC.Records.Code_24_180_8_16.css_orthogonal, QLDPC.Records.Code_24_180_8_16.uniform_weight_6⟩, ⟨QLDPC.Records.Code_25_144_12_12.css_orthogonal, QLDPC.Records.Code_25_144_12_12.uniform_weight_6⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- Exact Tanner girth equality `g_X = g_Z = 8` for our non-abelian `LP_2x2` `[[192, 12, 14]]` code. -/
theorem code_19_exact_girth_8 :
    QLDPC.GirthEq8 QLDPC.Records.Code_19_192_12_14.n QLDPC.Records.Code_19_192_12_14.hxSupps ∧
    QLDPC.GirthEq8 QLDPC.Records.Code_19_192_12_14.n QLDPC.Records.Code_19_192_12_14.hzSupps :=
  ⟨QLDPC.Records.Code_19_192_12_14.girth_X_eq_8, QLDPC.Records.Code_19_192_12_14.girth_Z_eq_8⟩

end QLDPC.Main
