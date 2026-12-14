import Conjectures.Tfc.Route255.CertData
import Conjectures.Tfc.Route255.Galerkin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory Real Set Filter Topology
open scoped ENNReal BigOperators

namespace Route255Cert

open Route255Helpers Route255Banach Route255CertData

/-! ### Section 1: Real-Valued Sequences and Bridge Lemmas from CertData -/

noncomputable abbrev b0Seq : ℕ → ℝ := ofU Ab0 Db
noncomputable abbrev y2Seq : ℕ → ℝ := ofU Ay2 Db
noncomputable abbrev y3Seq : ℕ → ℝ := ofU Ay3 Db
noncomputable abbrev y4Seq : ℕ → ℝ := ofU Ay4 Db
noncomputable abbrev y5Seq : ℕ → ℝ := ofU Ay5 Db
noncomputable abbrev vSeq : ℕ → ℝ := ofU Av 4
noncomputable abbrev v4Seq : ℕ → ℝ := ofU Av4 256
noncomputable abbrev multApSeq : ℕ → ℝ := ofU Amult Dm
noncomputable abbrev qApSeq : ℕ → ℝ := ofU Aq Dm
noncomputable abbrev gSeq : ℕ → ℝ := ofU Ag Dg
noncomputable abbrev mgApSeq : ℕ → ℝ := ofU Amg Dm
noncomputable abbrev qgApSeq : ℕ → ℝ := ofU Aqg Dm
noncomputable abbrev phSeq : ℕ → ℝ := ofU Aph Dp
noncomputable abbrev shSeq : ℕ → ℝ := ofU ASh DSh

lemma l1Norm_vSeq' : l1Norm vSeq = 1 := l1Norm_vSeq
lemma l1Norm_v4Seq' : l1Norm v4Seq = 1 := l1Norm_v4Seq
lemma evalB_vSeq' (t : ISet) : evalB vSeq t = vFun t := evalB_vSeq t

private lemma len_y2Ex : y2Ex.length = 119 := by rw [y2Ex, length_umulList Ab0 Ab0 (by decide) (by decide)]; decide
private lemma len_y3Ex : y3Ex.length = 123 := by rw [y3Ex, length_umulList Ab0 Ay2 (by decide) (by decide)]; decide
private lemma len_y4Ex : y4Ex.length = 127 := by rw [y4Ex, length_umulList Ay2 Ay2 (by decide) (by decide)]; decide
private lemma len_y5Ex : y5Ex.length = 123 := by rw [y5Ex, length_umulList Ab0 Ay4 (by decide) (by decide)]; decide
private lemma len_P0Ex : P0Ex.length = 68 := by rw [P0Ex, length_umulList Av4 Ay5 (by decide) (by decide)]; decide
private lemma len_Q0Ex : Q0Ex.length = 65 := by rw [Q0Ex, length_umulList Av Ay3 (by decide) (by decide)]; decide
private lemma len_v4y4Ex : v4y4Ex.length = 68 := by rw [v4y4Ex, length_umulList Av4 Ay4 (by decide) (by decide)]; decide
private lemma len_vy2Ex : vy2Ex.length = 65 := by rw [vy2Ex, length_umulList Av Ay2 (by decide) (by decide)]; decide
private lemma len_mgEx : mgEx.length = 67 := by rw [mgEx, length_umulList Amult Ag (by decide) (by decide)]; decide
private lemma len_qgEx : qgEx.length = 67 := by rw [qgEx, length_umulList Aq Ag (by decide) (by decide)]; decide

lemma l1Norm_ofU_le_of_int {A : List Int} {D : ℕ} {B : Int}
    (hD : 0 < D) (hlen : A.length ≤ 1048576) (h : l1Int A ≤ B) :
    l1Norm (ofU A D) ≤ (B : ℝ) / (D : ℝ) := by
  rw [l1Norm_ofU A hD hlen]
  have hB : (l1Int A : ℝ) ≤ (B : ℝ) := by exact_mod_cast h
  exact div_le_div_of_nonneg_right hB (by positivity)

lemma l1Norm_sub_ofU_eq (A B : List Int) {D₁ D₂ sA sB : ℕ}
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hsA : 0 < sA) (hbal : sA * D₁ = sB * D₂)
    (hlen : max A.length B.length ≤ 1048576) :
    l1Norm (fun k => ofU A D₁ k - ofU B D₂ k) =
      (l1DiffInt A B (sA : Int) (sB : Int) : ℝ) / ((sA * D₁ : ℕ) : ℝ) := by
  set M := max A.length B.length
  have hsupp : ∀ k, M ≤ k → ofU A D₁ k - ofU B D₂ k = 0 := fun k hk => by
    rw [ofU_eq_zero_of_ge A D₁ (le_trans (le_max_left _ _) hk),
      ofU_eq_zero_of_ge B D₂ (le_trans (le_max_right _ _) hk), sub_self]
  rw [l1Norm_eq_finset_sum M hsupp]
  dsimp only [l1DiffInt]
  rw [sumTree_eq_finset_sum _ 0 M hlen]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [zero_add]
  dsimp only [ofU]
  have hD1ne : (D₁ : ℝ) ≠ 0 := by positivity
  have hD2ne : (D₂ : ℝ) ≠ 0 := by positivity
  have hsAne : (sA : ℝ) ≠ 0 := by positivity
  have hbalR : (sA : ℝ) * (D₁ : ℝ) = (sB : ℝ) * (D₂ : ℝ) := by exact_mod_cast hbal
  have heq : ((k : ℝ) + 1) * (getListI A k : ℝ) / (D₁ : ℝ) -
      ((k : ℝ) + 1) * (getListI B k : ℝ) / (D₂ : ℝ) =
      ((k : ℝ) + 1) * ((sA : ℝ) * (getListI A k : ℝ) - (sB : ℝ) * (getListI B k : ℝ)) /
        ((sA : ℝ) * (D₁ : ℝ)) := by
    rw [div_sub_div _ _ hD1ne hD2ne, div_eq_div_iff (mul_ne_zero hD1ne hD2ne) (mul_ne_zero hsAne hD1ne)]
    linear_combination -((k : ℝ) + 1) * (getListI B k : ℝ) * (D₁ : ℝ) * hbalR
  rw [heq, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1),
    abs_of_pos (by positivity : (0 : ℝ) < (sA : ℝ) * (D₁ : ℝ))]

lemma l1Norm_sub_ofU_le (A B : List Int) (D₁ D₂ sA sB : ℕ) {bound : Int}
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hsA : 0 < sA) (hbal : sA * D₁ = sB * D₂)
    (hlen : max A.length B.length ≤ 1048576) (h : l1DiffInt A B (sA : Int) (sB : Int) ≤ bound) :
    l1Norm (fun k => ofU A D₁ k - ofU B D₂ k) ≤ (bound : ℝ) / ((sA * D₁ : ℕ) : ℝ) := by
  rw [l1Norm_sub_ofU_eq A B hD₁ hD₂ hsA hbal hlen]
  have hb : (l1DiffInt A B (sA : Int) (sB : Int) : ℝ) ≤ (bound : ℝ) := by exact_mod_cast h
  exact div_le_div_of_nonneg_right hb (by positivity)

lemma b0_norm_le : l1Norm b0Seq ≤ 13 / 10 :=
  le_trans (l1Norm_ofU_le_of_int (by decide : 0 < Db) (by decide) cert_b0_norm) (by dsimp only [Db]; norm_num)

lemma y2_norm_le : l1Norm y2Seq ≤ 17 / 10 :=
  le_trans (l1Norm_ofU_le_of_int (by decide : 0 < Db) (by decide) cert_y2_norm) (by dsimp only [Db]; norm_num)

lemma g_norm_le : l1Norm gSeq ≤ 242 / 100 :=
  le_trans (l1Norm_ofU_le_of_int (by decide : 0 < Dg) (by decide) cert_g_norm) (by dsimp only [Dg]; norm_num)

lemma ph_norm_le : l1Norm phSeq ≤ 11 :=
  le_trans (l1Norm_ofU_le_of_int (by decide : 0 < Dp) (by decide) cert_ph_norm) (by dsimp only [Dp]; norm_num)

lemma bpow2_eq (a : ℕ → ℝ) (ha : IsL1 a) : bpow a 2 = bmul a a := by
  rw [bpow, bpow, bpow, bmul_one_right ha]

lemma bpow3_eq (a : ℕ → ℝ) (_ha : IsL1 a) : bpow a 3 = bmul a (bpow a 2) := rfl
lemma bpow4_eq (a : ℕ → ℝ) (ha : IsL1 a) : bpow a 4 = bmul (bpow a 2) (bpow a 2) := by
  rw [bpow, bpow, ← bmul_assoc ha ha (isL1_bpow ha 2), bpow2_eq a ha]
lemma bpow5_eq (a : ℕ → ℝ) (_ha : IsL1 a) : bpow a 5 = bmul a (bpow a 4) := rfl

lemma y2_err : l1Norm (fun k => bpow b0Seq 2 k - y2Seq k) ≤ 2 / 100000000 := by
  have hrew : bpow b0Seq 2 = ofU y2Ex (Db * Db) := by
    rw [bpow2_eq _ (isL1_ofU _ _)]; exact bmul_ofU Ab0 Ab0 (by decide) (by decide)
  rw [hrew]
  exact le_trans (l1Norm_sub_ofU_le y2Ex Ay2 (Db * Db) Db 1 Db (by decide) (by decide) (by decide)
    (by decide) (by rw [len_y2Ex]; decide) cert_y2_err) (by dsimp only [Db]; norm_num)

lemma y3_err : l1Norm (fun k => bpow b0Seq 3 k - y3Seq k) ≤ 6 / 100000000 := by
  have hstep : l1Norm (fun k => bmul b0Seq y2Seq k - y3Seq k) ≤ 3 / 100000000 := by
    have hrew : bmul b0Seq y2Seq = ofU y3Ex (Db * Db) := bmul_ofU Ab0 Ay2 (by decide) (by decide)
    rw [hrew]
    exact le_trans (l1Norm_sub_ofU_le y3Ex Ay3 (Db * Db) Db 1 Db (by decide) (by decide) (by decide)
      (by decide) (by rw [len_y3Ex]; decide) cert_y3_err) (by dsimp only [Db]; norm_num)
  have hsplit : (fun k => bpow b0Seq 3 k - y3Seq k) =
      fun k => bmul b0Seq (fun j => bpow b0Seq 2 j - y2Seq j) k + (bmul b0Seq y2Seq k - y3Seq k) := by
    ext k; rw [bpow3_eq _ (isL1_ofU _ _),
      bmul_sub_right (isL1_ofU _ _) (isL1_bpow (isL1_ofU _ _) 2) (isL1_ofU _ _)]; ring
  rw [hsplit]
  have h1 := l1Norm_add_le
    (isL1_bmul (isL1_ofU Ab0 Db) (isL1_sub (isL1_bpow (isL1_ofU Ab0 Db) 2) (isL1_ofU Ay2 Db)))
    (isL1_sub (isL1_bmul (isL1_ofU Ab0 Db) (isL1_ofU Ay2 Db)) (isL1_ofU Ay3 Db))
  have h2 := l1Norm_bmul_le (isL1_ofU Ab0 Db) (isL1_sub (isL1_bpow (isL1_ofU Ab0 Db) 2) (isL1_ofU Ay2 Db))
  have h3 := b0_norm_le
  have h4 := y2_err
  nlinarith [l1Norm_nonneg b0Seq, l1Norm_nonneg (fun j => bpow b0Seq 2 j - y2Seq j)]

lemma y4_err : l1Norm (fun k => bpow b0Seq 4 k - y4Seq k) ≤ 11 / 100000000 := by
  have hstep : l1Norm (fun k => bmul y2Seq y2Seq k - y4Seq k) ≤ 4 / 100000000 := by
    have hrew : bmul y2Seq y2Seq = ofU y4Ex (Db * Db) := bmul_ofU Ay2 Ay2 (by decide) (by decide)
    rw [hrew]
    exact le_trans (l1Norm_sub_ofU_le y4Ex Ay4 (Db * Db) Db 1 Db (by decide) (by decide) (by decide)
      (by decide) (by rw [len_y4Ex]; decide) cert_y4_err) (by dsimp only [Db]; norm_num)
  have hb02_norm : l1Norm (bpow b0Seq 2) ≤ 169 / 100 := by
    have h1 := l1Norm_bpow_le (isL1_ofU Ab0 Db) 2
    have h2 := b0_norm_le
    nlinarith [l1Norm_nonneg b0Seq]
  have hsplit : (fun k => bpow b0Seq 4 k - y4Seq k) =
      fun k => (bmul (fun j => bpow b0Seq 2 j + y2Seq j) (fun j => bpow b0Seq 2 j - y2Seq j) k) +
        (bmul y2Seq y2Seq k - y4Seq k) := by
    have heq : bmul (fun j => bpow b0Seq 2 j + y2Seq j) (fun j => bpow b0Seq 2 j - y2Seq j) =
        fun k => bpow b0Seq 4 k - bmul y2Seq y2Seq k := by
      refine eq_of_evalB_eq
        (isL1_bmul (isL1_add (isL1_bpow (isL1_ofU _ _) 2) (isL1_ofU _ _))
          (isL1_sub (isL1_bpow (isL1_ofU _ _) 2) (isL1_ofU _ _)))
        (isL1_sub (isL1_bpow (isL1_ofU _ _) 4) (isL1_bmul (isL1_ofU _ _) (isL1_ofU _ _))) fun t => ?_
      rw [evalB_bmul (isL1_add (isL1_bpow (isL1_ofU _ _) 2) (isL1_ofU _ _))
          (isL1_sub (isL1_bpow (isL1_ofU _ _) 2) (isL1_ofU _ _)),
        evalB_add (isL1_bpow (isL1_ofU _ _) 2) (isL1_ofU _ _),
        evalB_sub (isL1_bpow (isL1_ofU _ _) 2) (isL1_ofU _ _),
        evalB_sub (isL1_bpow (isL1_ofU _ _) 4) (isL1_bmul (isL1_ofU _ _) (isL1_ofU _ _)),
        evalB_bmul (isL1_ofU _ _) (isL1_ofU _ _),
        evalB_bpow (isL1_ofU _ _) t 2, evalB_bpow (isL1_ofU _ _) t 4]
      ring
    ext k; rw [heq]; ring
  rw [hsplit]
  have h1 := l1Norm_add_le
    (isL1_bmul (isL1_add (isL1_bpow (isL1_ofU Ab0 Db) 2) (isL1_ofU Ay2 Db))
      (isL1_sub (isL1_bpow (isL1_ofU Ab0 Db) 2) (isL1_ofU Ay2 Db)))
    (isL1_sub (isL1_bmul (isL1_ofU Ay2 Db) (isL1_ofU Ay2 Db)) (isL1_ofU Ay4 Db))
  have h2 := l1Norm_bmul_le (isL1_add (isL1_bpow (isL1_ofU Ab0 Db) 2) (isL1_ofU Ay2 Db))
    (isL1_sub (isL1_bpow (isL1_ofU Ab0 Db) 2) (isL1_ofU Ay2 Db))
  have hsum_le : l1Norm (fun j => bpow b0Seq 2 j + y2Seq j) ≤ 34 / 10 := by
    have := l1Norm_add_le (isL1_bpow (isL1_ofU Ab0 Db) 2) (isL1_ofU Ay2 Db)
    linarith [hb02_norm, y2_norm_le]
  nlinarith [y2_err, l1Norm_nonneg (fun j => bpow b0Seq 2 j - y2Seq j),
    l1Norm_nonneg (fun j => bpow b0Seq 2 j + y2Seq j)]

lemma y5_err : l1Norm (fun k => bpow b0Seq 5 k - y5Seq k) ≤ 18 / 100000000 := by
  have hstep : l1Norm (fun k => bmul b0Seq y4Seq k - y5Seq k) ≤ 3 / 100000000 := by
    have hrew : bmul b0Seq y4Seq = ofU y5Ex (Db * Db) := bmul_ofU Ab0 Ay4 (by decide) (by decide)
    rw [hrew]
    exact le_trans (l1Norm_sub_ofU_le y5Ex Ay5 (Db * Db) Db 1 Db (by decide) (by decide) (by decide)
      (by decide) (by rw [len_y5Ex]; decide) cert_y5_err) (by dsimp only [Db]; norm_num)
  have hsplit : (fun k => bpow b0Seq 5 k - y5Seq k) =
      fun k => bmul b0Seq (fun j => bpow b0Seq 4 j - y4Seq j) k + (bmul b0Seq y4Seq k - y5Seq k) := by
    ext k; rw [bpow5_eq _ (isL1_ofU _ _),
      bmul_sub_right (isL1_ofU _ _) (isL1_bpow (isL1_ofU _ _) 4) (isL1_ofU _ _)]; ring
  rw [hsplit]
  have h1 := l1Norm_add_le
    (isL1_bmul (isL1_ofU Ab0 Db) (isL1_sub (isL1_bpow (isL1_ofU Ab0 Db) 4) (isL1_ofU Ay4 Db)))
    (isL1_sub (isL1_bmul (isL1_ofU Ab0 Db) (isL1_ofU Ay4 Db)) (isL1_ofU Ay5 Db))
  have h2 := l1Norm_bmul_le (isL1_ofU Ab0 Db) (isL1_sub (isL1_bpow (isL1_ofU Ab0 Db) 4) (isL1_ofU Ay4 Db))
  nlinarith [b0_norm_le, y4_err, l1Norm_nonneg b0Seq, l1Norm_nonneg (fun j => bpow b0Seq 4 j - y4Seq j)]

noncomputable def F_op (b : ℕ → ℝ) (k : ℕ) : ℝ :=
  b k + bmul v4Seq (bpow b 5) k - S_op (fun j => 5 * bmul vSeq (bpow b 3) j) k

lemma isL1_F_op {b : ℕ → ℝ} (hb : IsL1 b) : IsL1 (F_op b) :=
  isL1_sub (isL1_add hb (isL1_bmul (isL1_ofU _ _) (isL1_bpow hb 5)))
    (isL1_S_op (isL1_smul 5 (isL1_bmul (isL1_ofU _ _) (isL1_bpow hb 3))))

lemma F0_norm_le : l1Norm (F_op b0Seq) ≤ 7 / 10000000 := by
  let Fap : ℕ → ℝ := fun k => b0Seq k + bmul v4Seq y5Seq k - S_op (fun j => 5 * bmul vSeq y3Seq j) k
  have hFap_norm : l1Norm Fap ≤ 2 / 10000000 := by
    have hP : bmul v4Seq y5Seq = ofU P0Ex (256 * Db) := bmul_ofU Av4 Ay5 (by decide) (by decide)
    have hQ : bmul vSeq y3Seq = ofU Q0Ex (4 * Db) := bmul_ofU Av Ay3 (by decide) (by decide)
    have hsupp : ∀ k, 70 ≤ k → Fap k = 0 := fun k hk => by
      dsimp only [Fap, S_op, b0Seq]; rw [hP, hQ]
      rw [ofU_eq_zero_of_ge Ab0 Db (by have : Ab0.length = 60 := (by decide); omega),
        ofU_eq_zero_of_ge P0Ex (256 * Db) (by rw [len_P0Ex]; omega),
        ofU_eq_zero_of_ge Q0Ex (4 * Db) (by rw [len_Q0Ex]; omega)]
      ring
    rw [l1Norm_eq_finset_sum 70 hsupp]
    have hsum_eq : ∑ k ∈ Finset.range 70, |Fap k| = (F0IntSum : ℝ) / ((256 * Db : ℕ) : ℝ) := by
      dsimp only [F0IntSum]
      rw [sumTree_eq_finset_sum _ 0 70 (by decide)]
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [zero_add]
      dsimp only [Fap, S_op]; rw [hP, hQ]
      dsimp only [b0Seq, ofU]
      have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hDb : (Db : ℝ) ≠ 0 := by dsimp only [Db]; norm_num
      have heq : ((k : ℝ) + 1) * (getListI Ab0 k : ℝ) / (Db : ℝ) +
          ((k : ℝ) + 1) * (getListI P0Ex k : ℝ) / ((256 * Db : ℕ) : ℝ) -
          5 * (((k : ℝ) + 1) * (getListI Q0Ex k : ℝ) / ((4 * Db : ℕ) : ℝ)) / ((k : ℝ) + 1) =
          (((k : ℝ) + 1) * (256 * (getListI Ab0 k : ℝ) + (getListI P0Ex k : ℝ)) -
            320 * (getListI Q0Ex k : ℝ)) / ((256 : ℝ) * (Db : ℝ)) := by
        push_cast; field_simp [hk1, hDb]; ring
      have hpos256 : (0 : ℝ) < (256 : ℝ) * (Db : ℝ) := by dsimp only [Db]; positivity
      rw [heq, abs_div, abs_of_pos hpos256]
    rw [hsum_eq]
    have hcert : (F0IntSum : ℝ) ≤ 5000000 := by exact_mod_cast cert_F0_ap
    have hdiv := div_le_div_of_nonneg_right hcert (by dsimp only [Db]; positivity : (0 : ℝ) ≤ ((256 * Db : ℕ) : ℝ))
    exact le_trans hdiv (by dsimp only [Db]; norm_num)
  have hdiff : (fun k => F_op b0Seq k - Fap k) =
      fun k => bmul v4Seq (fun j => bpow b0Seq 5 j - y5Seq j) k -
        S_op (fun j => 5 * bmul vSeq (fun m => bpow b0Seq 3 m - y3Seq m) j) k := by
    ext k; dsimp only [F_op, Fap, S_op]
    rw [bmul_sub_right (isL1_ofU _ _) (isL1_bpow (isL1_ofU _ _) 5) (isL1_ofU _ _),
      bmul_sub_right (isL1_ofU _ _) (isL1_bpow (isL1_ofU _ _) 3) (isL1_ofU _ _)]
    ring
  have hsplit : F_op b0Seq = fun k => Fap k + (F_op b0Seq k - Fap k) := by ext k; ring
  have hFap_l1 : IsL1 Fap :=
    isL1_sub (isL1_add (isL1_ofU _ _) (isL1_bmul (isL1_ofU _ _) (isL1_ofU _ _)))
      (isL1_S_op (isL1_smul 5 (isL1_bmul (isL1_ofU _ _) (isL1_ofU _ _))))
  rw [hsplit]
  have htri := l1Norm_add_le hFap_l1 (isL1_sub (isL1_F_op (isL1_ofU Ab0 Db)) hFap_l1)
  rw [hdiff] at htri
  have hsub := l1Norm_sub_le
    (isL1_bmul (isL1_ofU Av4 256) (isL1_sub (isL1_bpow (isL1_ofU Ab0 Db) 5) (isL1_ofU Ay5 Db)))
    (isL1_S_op (isL1_smul 5 (isL1_bmul (isL1_ofU Av 4) (isL1_sub (isL1_bpow (isL1_ofU Ab0 Db) 3) (isL1_ofU Ay3 Db)))))
  have h1 := l1Norm_bmul_le (isL1_ofU Av4 256) (isL1_sub (isL1_bpow (isL1_ofU Ab0 Db) 5) (isL1_ofU Ay5 Db))
  rw [l1Norm_v4Seq', one_mul] at h1
  have h2 : l1Norm (S_op (fun j => 5 * bmul vSeq (fun m => bpow b0Seq 3 m - y3Seq m) j)) ≤
      5 * l1Norm (fun m => bpow b0Seq 3 m - y3Seq m) := by
    refine le_trans (l1Norm_S_op_le (isL1_smul 5 (isL1_bmul (isL1_ofU Av 4)
      (isL1_sub (isL1_bpow (isL1_ofU Ab0 Db) 3) (isL1_ofU Ay3 Db))))) ?_
    rw [l1Norm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
    have := l1Norm_bmul_le (isL1_ofU Av 4) (isL1_sub (isL1_bpow (isL1_ofU Ab0 Db) 3) (isL1_ofU Ay3 Db))
    rw [l1Norm_vSeq', one_mul] at this; linarith
  linarith [htri, hsub, h1, h2, hFap_norm, y5_err, y3_err]

noncomputable def multTrueSeq : ℕ → ℝ := fun k => oneSeq k + 5 * bmul v4Seq (bpow b0Seq 4) k
noncomputable def qTrueSeq : ℕ → ℝ := fun k => 15 * bmul vSeq (bpow b0Seq 2) k

lemma isL1_multTrue : IsL1 multTrueSeq :=
  isL1_add isL1_oneSeq (isL1_smul 5 (isL1_bmul (isL1_ofU _ _) (isL1_bpow (isL1_ofU _ _) 4)))

lemma isL1_qTrue : IsL1 qTrueSeq :=
  isL1_smul 15 (isL1_bmul (isL1_ofU _ _) (isL1_bpow (isL1_ofU _ _) 2))

lemma mult_err : l1Norm (fun k => multTrueSeq k - multApSeq k) ≤ 2 / 100000 := by
  let multMid : ℕ → ℝ := fun k => oneSeq k + 5 * bmul v4Seq y4Seq k
  have h1 : l1Norm (fun k => multMid k - multApSeq k) ≤ 12 / 1000000 := by
    have hv4y4 : bmul v4Seq y4Seq = ofU v4y4Ex (256 * Db) := bmul_ofU Av4 Ay4 (by decide) (by decide)
    have hsupp : ∀ k, 70 ≤ k → multMid k - multApSeq k = 0 := fun k hk => by
      dsimp only [multMid, multApSeq, oneSeq]; rw [hv4y4]
      rw [if_neg (by omega), ofU_eq_zero_of_ge v4y4Ex (256 * Db) (by rw [len_v4y4Ex]; omega),
        ofU_eq_zero_of_ge Amult Dm (by have : Amult.length = 48 := (by decide); omega)]
      ring
    rw [l1Norm_eq_finset_sum 70 hsupp]
    have hsum_eq : ∑ k ∈ Finset.range 70, |multMid k - multApSeq k| =
        (multDiffInt : ℝ) / ((256 * Db : ℕ) : ℝ) := by
      dsimp only [multDiffInt]
      rw [sumTree_eq_finset_sum _ 0 70 (by decide)]
      push_cast; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [zero_add]
      dsimp only [multMid, multApSeq]; rw [hv4y4]; dsimp only [ofU, oneSeq]
      have hDb : (Db : ℝ) ≠ 0 := by dsimp only [Db]; norm_num
      have hDm : (Dm : ℝ) ≠ 0 := by dsimp only [Dm]; norm_num
      have heq : (if k = 0 then (1 : ℝ) else 0) +
          5 * (((k : ℝ) + 1) * (getListI v4y4Ex k : ℝ) / ((256 * Db : ℕ) : ℝ)) -
          ((k : ℝ) + 1) * (getListI Amult k : ℝ) / (Dm : ℝ) =
          ((k : ℝ) + 1) * (((if k == 0 then ((256 : ℝ) * (Db : ℝ)) else 0) +
            5 * (getListI v4y4Ex k : ℝ)) - 256000 * (getListI Amult k : ℝ)) /
            ((256 : ℝ) * (Db : ℝ)) := by
        by_cases hk0 : k = 0
        · subst hk0; dsimp only [Db, Dm]; norm_num; ring
        · have hb : (k == 0) = false := beq_false_of_ne hk0
          rw [if_neg hk0, hb]; simp only [Bool.false_eq_true, ↓reduceIte]
          have hrel : (Db : ℝ) = 1000 * (Dm : ℝ) := by dsimp only [Db, Dm]; norm_num
          push_cast; field_simp [hDb, hDm]; rw [hrel]; ring
      have hpos256 : (0 : ℝ) < (256 : ℝ) * (Db : ℝ) := by dsimp only [Db]; positivity
      rw [heq, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1),
        abs_of_pos hpos256]
    rw [hsum_eq]
    have hc : (multDiffInt : ℝ) ≤ 300000000 := by exact_mod_cast cert_mult_diff
    have hdiv := div_le_div_of_nonneg_right hc (by dsimp only [Db]; positivity : (0 : ℝ) ≤ ((256 * Db : ℕ) : ℝ))
    exact le_trans hdiv (by dsimp only [Db]; norm_num)
  have h2 : l1Norm (fun k => multTrueSeq k - multMid k) ≤ 55 / 100000000 := by
    have hrew : (fun k => multTrueSeq k - multMid k) =
        fun k => 5 * bmul v4Seq (fun j => bpow b0Seq 4 j - y4Seq j) k := by
      ext k; dsimp only [multTrueSeq, multMid]
      rw [bmul_sub_right (isL1_ofU _ _) (isL1_bpow (isL1_ofU _ _) 4) (isL1_ofU _ _)]; ring
    rw [hrew, l1Norm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
    have hb := l1Norm_bmul_le (isL1_ofU Av4 256) (isL1_sub (isL1_bpow (isL1_ofU Ab0 Db) 4) (isL1_ofU Ay4 Db))
    rw [l1Norm_v4Seq', one_mul] at hb
    linarith [hb, y4_err]
  have hsplit : (fun k => multTrueSeq k - multApSeq k) =
      fun k => (multTrueSeq k - multMid k) + (multMid k - multApSeq k) := by ext k; ring
  have hMid_l1 : IsL1 multMid := isL1_add isL1_oneSeq (isL1_smul 5 (isL1_bmul (isL1_ofU _ _) (isL1_ofU _ _)))
  rw [hsplit]
  have htri := l1Norm_add_le (isL1_sub isL1_multTrue hMid_l1) (isL1_sub hMid_l1 (isL1_ofU Amult Dm))
  linarith

lemma q_err : l1Norm (fun k => qTrueSeq k - qApSeq k) ≤ 6 / 100000 := by
  let qMid : ℕ → ℝ := fun k => 15 * bmul vSeq y2Seq k
  have h1 : l1Norm (fun k => qMid k - qApSeq k) ≤ 5 / 100000 := by
    have hvy2 : bmul vSeq y2Seq = ofU vy2Ex (4 * Db) := bmul_ofU Av Ay2 (by decide) (by decide)
    have hsupp : ∀ k, 70 ≤ k → qMid k - qApSeq k = 0 := fun k hk => by
      dsimp only [qMid, qApSeq]; rw [hvy2]
      rw [ofU_eq_zero_of_ge vy2Ex (4 * Db) (by rw [len_vy2Ex]; omega),
        ofU_eq_zero_of_ge Aq Dm (by have : Aq.length = 48 := (by decide); omega)]
      ring
    rw [l1Norm_eq_finset_sum 70 hsupp]
    have hsum_eq : ∑ k ∈ Finset.range 70, |qMid k - qApSeq k| =
        (qDiffInt : ℝ) / ((4 * Db : ℕ) : ℝ) := by
      dsimp only [qDiffInt]
      rw [sumTree_eq_finset_sum _ 0 70 (by decide)]
      push_cast; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [zero_add]
      dsimp only [qMid, qApSeq]; rw [hvy2]; dsimp only [ofU]
      have hDb : (Db : ℝ) ≠ 0 := by dsimp only [Db]; norm_num
      have hDm : (Dm : ℝ) ≠ 0 := by dsimp only [Dm]; norm_num
      have heq : 15 * (((k : ℝ) + 1) * (getListI vy2Ex k : ℝ) / ((4 * Db : ℕ) : ℝ)) -
          ((k : ℝ) + 1) * (getListI Aq k : ℝ) / (Dm : ℝ) =
          ((k : ℝ) + 1) * (15 * (getListI vy2Ex k : ℝ) - 4000 * (getListI Aq k : ℝ)) /
            ((4 : ℝ) * (Db : ℝ)) := by
        have hrel : (Db : ℝ) = 1000 * (Dm : ℝ) := by dsimp only [Db, Dm]; norm_num
        push_cast; field_simp [hDb, hDm]; rw [hrel]; ring
      have hpos4 : (0 : ℝ) < (4 : ℝ) * (Db : ℝ) := by dsimp only [Db]; positivity
      rw [heq, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1),
        abs_of_pos hpos4]
    rw [hsum_eq]
    have hc : (qDiffInt : ℝ) ≤ 20000000 := by exact_mod_cast cert_q_diff
    have hdiv := div_le_div_of_nonneg_right hc (by dsimp only [Db]; positivity : (0 : ℝ) ≤ ((4 * Db : ℕ) : ℝ))
    exact le_trans hdiv (by dsimp only [Db]; norm_num)
  have h2 : l1Norm (fun k => qTrueSeq k - qMid k) ≤ 30 / 100000000 := by
    have hrew : (fun k => qTrueSeq k - qMid k) =
        fun k => 15 * bmul vSeq (fun j => bpow b0Seq 2 j - y2Seq j) k := by
      ext k; dsimp only [qTrueSeq, qMid]
      rw [bmul_sub_right (isL1_ofU _ _) (isL1_bpow (isL1_ofU _ _) 2) (isL1_ofU _ _)]; ring
    rw [hrew, l1Norm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 15)]
    have hb := l1Norm_bmul_le (isL1_ofU Av 4) (isL1_sub (isL1_bpow (isL1_ofU Ab0 Db) 2) (isL1_ofU Ay2 Db))
    rw [l1Norm_vSeq', one_mul] at hb
    linarith [hb, y2_err]
  have hsplit : (fun k => qTrueSeq k - qApSeq k) =
      fun k => (qTrueSeq k - qMid k) + (qMid k - qApSeq k) := by ext k; ring
  have hMid_l1 : IsL1 qMid := isL1_smul 15 (isL1_bmul (isL1_ofU _ _) (isL1_ofU _ _))
  rw [hsplit]
  have htri := l1Norm_add_le (isL1_sub isL1_qTrue hMid_l1) (isL1_sub hMid_l1 (isL1_ofU Aq Dm))
  linarith

lemma mg_ap_err : l1Norm (fun k => bmul multTrueSeq gSeq k - mgApSeq k) ≤ 2 / 1000 := by
  have h1 : l1Norm (fun k => bmul multApSeq gSeq k - mgApSeq k) ≤ 1 / 1000 := by
    have hrew : bmul multApSeq gSeq = ofU mgEx (Dm * Dg) := bmul_ofU Amult Ag (by decide) (by decide)
    rw [hrew]
    exact le_trans (l1Norm_sub_ofU_le mgEx Amg (Dm * Dg) Dm 1 Dg (by decide) (by decide) (by decide)
      (by decide) (by rw [len_mgEx]; decide) cert_mg_ap) (by dsimp only [Dm, Dg]; norm_num)
  have hsplit : (fun k => bmul multTrueSeq gSeq k - mgApSeq k) =
      fun k => bmul (fun j => multTrueSeq j - multApSeq j) gSeq k + (bmul multApSeq gSeq k - mgApSeq k) := by
    ext k; rw [bmul_sub_left isL1_multTrue (isL1_ofU _ _) (isL1_ofU _ _)]; ring
  rw [hsplit]
  have htri := l1Norm_add_le
    (isL1_bmul (isL1_sub isL1_multTrue (isL1_ofU Amult Dm)) (isL1_ofU Ag Dg))
    (isL1_sub (isL1_bmul (isL1_ofU Amult Dm) (isL1_ofU Ag Dg)) (isL1_ofU Amg Dm))
  have hb := l1Norm_bmul_le (isL1_sub isL1_multTrue (isL1_ofU Amult Dm)) (isL1_ofU Ag Dg)
  nlinarith [htri, hb, h1, mult_err, g_norm_le, l1Norm_nonneg gSeq,
    l1Norm_nonneg (fun j => multTrueSeq j - multApSeq j)]

lemma mg_m1_err : l1Norm (fun k => bmul multTrueSeq gSeq k - oneSeq k) ≤ 5 / 100 := by
  have h1 : l1Norm (fun k => bmul multApSeq gSeq k - oneSeq k) ≤ 48 / 1000 := by
    have hrew : bmul multApSeq gSeq = ofU mgEx (Dm * Dg) := bmul_ofU Amult Ag (by decide) (by decide)
    rw [hrew, ← ofU_one]
    exact le_trans (l1Norm_sub_ofU_le mgEx [1] (Dm * Dg) 1 1 (Dm * Dg) (by decide) (by decide) (by decide)
      (by decide) (by rw [len_mgEx]; decide) cert_mg_m1) (by dsimp only [Dm, Dg]; norm_num)
  have hsplit : (fun k => bmul multTrueSeq gSeq k - oneSeq k) =
      fun k => bmul (fun j => multTrueSeq j - multApSeq j) gSeq k + (bmul multApSeq gSeq k - oneSeq k) := by
    ext k; rw [bmul_sub_left isL1_multTrue (isL1_ofU _ _) (isL1_ofU _ _)]; ring
  rw [hsplit]
  have htri := l1Norm_add_le
    (isL1_bmul (isL1_sub isL1_multTrue (isL1_ofU Amult Dm)) (isL1_ofU Ag Dg))
    (isL1_sub (isL1_bmul (isL1_ofU Amult Dm) (isL1_ofU Ag Dg)) isL1_oneSeq)
  have hb := l1Norm_bmul_le (isL1_sub isL1_multTrue (isL1_ofU Amult Dm)) (isL1_ofU Ag Dg)
  nlinarith [htri, hb, h1, mult_err, g_norm_le, l1Norm_nonneg gSeq,
    l1Norm_nonneg (fun j => multTrueSeq j - multApSeq j)]

lemma qg_ap_err : l1Norm (fun k => bmul qTrueSeq gSeq k - qgApSeq k) ≤ 5 / 1000 := by
  have h1 : l1Norm (fun k => bmul qApSeq gSeq k - qgApSeq k) ≤ 4 / 1000 := by
    have hrew : bmul qApSeq gSeq = ofU qgEx (Dm * Dg) := bmul_ofU Aq Ag (by decide) (by decide)
    rw [hrew]
    exact le_trans (l1Norm_sub_ofU_le qgEx Aqg (Dm * Dg) Dm 1 Dg (by decide) (by decide) (by decide)
      (by decide) (by rw [len_qgEx]; decide) cert_qg_ap) (by dsimp only [Dm, Dg]; norm_num)
  have hsplit : (fun k => bmul qTrueSeq gSeq k - qgApSeq k) =
      fun k => bmul (fun j => qTrueSeq j - qApSeq j) gSeq k + (bmul qApSeq gSeq k - qgApSeq k) := by
    ext k; rw [bmul_sub_left isL1_qTrue (isL1_ofU _ _) (isL1_ofU _ _)]; ring
  rw [hsplit]
  have htri := l1Norm_add_le
    (isL1_bmul (isL1_sub isL1_qTrue (isL1_ofU Aq Dm)) (isL1_ofU Ag Dg))
    (isL1_sub (isL1_bmul (isL1_ofU Aq Dm) (isL1_ofU Ag Dg)) (isL1_ofU Aqg Dm))
  have hb := l1Norm_bmul_le (isL1_sub isL1_qTrue (isL1_ofU Aq Dm)) (isL1_ofU Ag Dg)
  nlinarith [htri, hb, h1, q_err, g_norm_le, l1Norm_nonneg gSeq,
    l1Norm_nonneg (fun j => qTrueSeq j - qApSeq j)]

lemma qg_norm_le : l1Norm (bmul qTrueSeq gSeq) ≤ 109 / 10 := by
  have h1 : l1Norm (bmul qApSeq gSeq) ≤ 108 / 10 := by
    have hrew : bmul qApSeq gSeq = ofU qgEx (Dm * Dg) := bmul_ofU Aq Ag (by decide) (by decide)
    rw [hrew]
    exact le_trans (l1Norm_ofU_le_of_int (by decide : 0 < Dm * Dg) (by rw [len_qgEx]; decide) cert_qg_norm)
      (by dsimp only [Dm, Dg]; norm_num)
  have hsplit : bmul qTrueSeq gSeq =
      fun k => bmul (fun j => qTrueSeq j - qApSeq j) gSeq k + bmul qApSeq gSeq k := by
    ext k; rw [bmul_sub_left isL1_qTrue (isL1_ofU _ _) (isL1_ofU _ _)]; ring
  rw [hsplit]
  have htri := l1Norm_add_le (isL1_bmul (isL1_sub isL1_qTrue (isL1_ofU Aq Dm)) (isL1_ofU Ag Dg))
    (isL1_bmul (isL1_ofU Aq Dm) (isL1_ofU Ag Dg))
  have hb := l1Norm_bmul_le (isL1_sub isL1_qTrue (isL1_ofU Aq Dm)) (isL1_ofU Ag Dg)
  nlinarith [htri, hb, h1, q_err, g_norm_le, l1Norm_nonneg gSeq,
    l1Norm_nonneg (fun j => qTrueSeq j - qApSeq j)]

/-! ### Section 2: Preconditioned Operator A_op and Newton-Kantorovich Contraction -/

noncomputable def A_fin (u : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j : Fin 24, u j.val * ofU (AfinCols j) Da k

noncomputable def A_op (u : ℕ → ℝ) (k : ℕ) : ℝ :=
  A_fin u k + if 24 ≤ k then u k else 0

lemma l1Norm_AfinCols_le (j : Fin 24) : l1Norm (ofU (AfinCols j) Da) ≤ 565 / 100 := by
  have hlen : (AfinCols j).length ≤ 1048576 := by rw [cert_Afin_len j]; omega
  have h := l1Norm_ofU_le_of_int (by decide : 0 < Da) hlen (cert_Afin_norm j)
  dsimp only [Da] at h ⊢; norm_num at h ⊢; linarith

lemma isL1_A_fin (u : ℕ → ℝ) : IsL1 (A_fin u) := by
  refine isL1_of_fin_supp 24 fun k hk => ?_
  dsimp only [A_fin]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [ofU_eq_zero_of_ge (AfinCols j) Da (by rw [cert_Afin_len j]; exact hk), mul_zero]

lemma isL1_tail {u : ℕ → ℝ} (hu : IsL1 u) (N : ℕ) : IsL1 (fun k => if N ≤ k then u k else 0) :=
  (l1Norm_mono hu fun k => by split_ifs <;> simp).1

lemma isL1_A_op {u : ℕ → ℝ} (hu : IsL1 u) : IsL1 (A_op u) :=
  isL1_add (isL1_A_fin u) (isL1_tail hu 24)

lemma l1Norm_split_24 {u : ℕ → ℝ} (hu : IsL1 u) :
    (∑ j : Fin 24, |u j.val|) + l1Norm (fun k => if 24 ≤ k then u k else 0) = l1Norm u := by
  have hlo_l1 : IsL1 (fun k => if k < 24 then u k else 0) :=
    isL1_of_fin_supp 24 (fun k hk => by rw [if_neg (not_lt.mpr hk)])
  have h1 : l1Norm (fun k => if k < 24 then u k else 0) = ∑ j : Fin 24, |u j.val| := by
    rw [l1Norm_eq_finset_sum 24 (fun k hk => by rw [if_neg (not_lt.mpr hk)])]
    rw [← Fin.sum_univ_eq_sum_range (fun k => |if k < 24 then u k else 0|) 24]
    refine Finset.sum_congr rfl fun j _ => by rw [if_pos j.isLt]
  rw [← h1]
  dsimp only [l1Norm]
  rw [← hlo_l1.tsum_add (isL1_tail hu 24)]
  refine tsum_congr fun k => ?_
  dsimp only
  by_cases hk : k < 24
  · rw [if_pos hk, if_neg (not_le.mpr hk), abs_zero, add_zero]
  · rw [if_neg hk, if_pos (not_lt.mp hk), abs_zero, zero_add]

lemma l1Norm_A_fin_le (u : ℕ → ℝ) :
    l1Norm (A_fin u) ≤ (565 / 100 : ℝ) * ∑ j : Fin 24, |u j.val| := by
  have hsupp : ∀ k, 24 ≤ k → A_fin u k = 0 := fun k hk => by
    dsimp only [A_fin]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [ofU_eq_zero_of_ge (AfinCols j) Da (by rw [cert_Afin_len j]; exact hk), mul_zero]
  rw [l1Norm_eq_finset_sum 24 hsupp]
  calc
    ∑ k ∈ Finset.range 24, |∑ j : Fin 24, u j.val * ofU (AfinCols j) Da k|
      ≤ ∑ k ∈ Finset.range 24, ∑ j : Fin 24, |u j.val| * |ofU (AfinCols j) Da k| := by
          refine Finset.sum_le_sum fun k _ => ?_
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => by rw [abs_mul])
    _ = ∑ j : Fin 24, |u j.val| * ∑ k ∈ Finset.range 24, |ofU (AfinCols j) Da k| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ j : Fin 24, |u j.val| * l1Norm (ofU (AfinCols j) Da) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [l1Norm_eq_finset_sum 24 (fun k hk => ofU_eq_zero_of_ge (AfinCols j) Da (by rw [cert_Afin_len j]; exact hk))]
    _ ≤ ∑ j : Fin 24, |u j.val| * (565 / 100 : ℝ) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (l1Norm_AfinCols_le j) (abs_nonneg _)
    _ = (565 / 100 : ℝ) * ∑ j : Fin 24, |u j.val| := by rw [← Finset.sum_mul, mul_comm]

lemma l1Norm_A_op_le {u : ℕ → ℝ} (hu : IsL1 u) :
    l1Norm (A_op u) ≤ (565 / 100 : ℝ) * l1Norm u := by
  have htri := l1Norm_add_le (isL1_A_fin u) (isL1_tail hu 24)
  have h1 := l1Norm_A_fin_le u
  have hsp := l1Norm_split_24 hu
  have htail_nn : 0 ≤ l1Norm (fun k => if 24 ≤ k then u k else 0) := l1Norm_nonneg _
  change l1Norm (fun k => A_fin u k + if 24 ≤ k then u k else 0) ≤ _
  nlinarith

lemma A_op_zero : A_op (fun _ => 0) = fun _ => 0 := by
  ext k; simp [A_op, A_fin]

lemma A_op_sub (u₁ u₂ : ℕ → ℝ) :
    A_op (fun k => u₁ k - u₂ k) = fun k => A_op u₁ k - A_op u₂ k := by
  ext k
  dsimp only [A_op, A_fin]
  have hsum : ∑ j : Fin 24, (u₁ j.val - u₂ j.val) * ofU (AfinCols j) Da k =
      (∑ j : Fin 24, u₁ j.val * ofU (AfinCols j) Da k) -
      ∑ j : Fin 24, u₂ j.val * ofU (AfinCols j) Da k := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]
  split_ifs <;> ring

lemma fin_col_err (j : Fin 24) :
    l1Norm (fun k => (if k = j.val then (1 : ℝ) else 0) -
      (bmul (bmul multTrueSeq gSeq) (ofU (AfinCols j) Da) k -
       S_op (bmul (bmul qTrueSeq gSeq) (ofU (AfinCols j) Da)) k)) ≤ 18 / 100 := by
  let aj := ofU (AfinCols j) Da
  let rAp : ℕ → ℝ := fun k => (if k = j.val then (1 : ℝ) else 0) -
    (bmul mgApSeq aj k - S_op (bmul qgApSeq aj) k)
  have hrAp_le : l1Norm rAp ≤ 12 / 100 := by
    have hc1 : bmul mgApSeq aj = ofU (umulList Amg (AfinCols j)) (Dm * Da) :=
      bmul_ofU Amg (AfinCols j) (by decide) (by decide)
    have hc2 : bmul qgApSeq aj = ofU (umulList Aqg (AfinCols j)) (Dm * Da) :=
      bmul_ofU Aqg (AfinCols j) (by decide) (by decide)
    have hlen1 : (umulList Amg (AfinCols j)).length ≤ 60 := by
      have hne1 : Amg ≠ [] := by decide
      have hne2 : AfinCols j ≠ [] := List.ne_nil_of_length_pos (by rw [cert_Afin_len j]; omega)
      rw [length_umulList Amg (AfinCols j) hne1 hne2, cert_Afin_len j]
      have : Amg.length = 32 := by decide
      omega
    have hlen2 : (umulList Aqg (AfinCols j)).length ≤ 60 := by
      have hne1 : Aqg ≠ [] := by decide
      have hne2 : AfinCols j ≠ [] := List.ne_nil_of_length_pos (by rw [cert_Afin_len j]; omega)
      rw [length_umulList Aqg (AfinCols j) hne1 hne2, cert_Afin_len j]
      have : Aqg.length = 32 := by decide
      omega
    have hsupp : ∀ k, 60 ≤ k → rAp k = 0 := fun k hk => by
      dsimp only [rAp, S_op]; rw [hc1, hc2]
      rw [if_neg (by omega), ofU_eq_zero_of_ge _ _ (le_trans hlen1 hk),
        ofU_eq_zero_of_ge _ _ (le_trans hlen2 hk)]
      ring
    rw [l1Norm_eq_finset_sum 60 hsupp]
    have hsum_eq : ∑ k ∈ Finset.range 60, |rAp k| = (AfinResInt j : ℝ) / ((Dm * Da : ℕ) : ℝ) := by
      dsimp only [AfinResInt]
      rw [sumTree_eq_finset_sum _ 0 60 (by decide)]
      push_cast; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [zero_add]
      dsimp only [rAp, S_op]; rw [hc1, hc2]; dsimp only [ofU]
      have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hDm : (Dm : ℝ) ≠ 0 := by dsimp only [Dm]; norm_num
      have hDa : (Da : ℝ) ≠ 0 := by dsimp only [Da]; norm_num
      have heq : (if k = j.val then (1 : ℝ) else 0) -
          (((k : ℝ) + 1) * (getListI (umulList Amg (AfinCols j)) k : ℝ) / ((Dm * Da : ℕ) : ℝ) -
           ((k : ℝ) + 1) * (getListI (umulList Aqg (AfinCols j)) k : ℝ) / ((Dm * Da : ℕ) : ℝ) / ((k : ℝ) + 1)) =
          ((if k == j.val then ((Dm : ℝ) * (Da : ℝ)) else 0) -
           (((k : ℝ) + 1) * (getListI (umulList Amg (AfinCols j)) k : ℝ) -
            (getListI (umulList Aqg (AfinCols j)) k : ℝ))) / ((Dm : ℝ) * (Da : ℝ)) := by
        by_cases hkj : k = j.val
        · subst hkj; simp only [↓reduceIte, beq_self_eq_true]; push_cast; field_simp [hk1, hDm, hDa]
        · have hb : (k == j.val) = false := beq_false_of_ne hkj
          rw [if_neg hkj, hb]; simp only [Bool.false_eq_true, ↓reduceIte]
          push_cast; field_simp [hk1, hDm, hDa]; ring
      have hposDD : (0 : ℝ) < (Dm : ℝ) * (Da : ℝ) := by dsimp only [Dm, Da]; positivity
      rw [heq, abs_div, abs_of_pos hposDD]
    rw [hsum_eq]
    have hc : (AfinResInt j : ℝ) ≤ 1200000000000 := by exact_mod_cast cert_Afin_res j
    have hdiv := div_le_div_of_nonneg_right hc (by dsimp only [Dm, Da]; positivity : (0 : ℝ) ≤ ((Dm * Da : ℕ) : ℝ))
    exact le_trans hdiv (by dsimp only [Dm, Da]; norm_num)
  have hsplit : (fun k => (if k = j.val then (1 : ℝ) else 0) -
        (bmul (bmul multTrueSeq gSeq) aj k - S_op (bmul (bmul qTrueSeq gSeq) aj) k)) =
      fun k => rAp k + (S_op (bmul (fun m => bmul qTrueSeq gSeq m - qgApSeq m) aj) k -
        bmul (fun m => bmul multTrueSeq gSeq m - mgApSeq m) aj k) := by
    ext k; dsimp only [rAp, S_op]
    rw [bmul_sub_left (isL1_bmul isL1_qTrue (isL1_ofU _ _)) (isL1_ofU _ _) (isL1_ofU _ _),
      bmul_sub_left (isL1_bmul isL1_multTrue (isL1_ofU _ _)) (isL1_ofU _ _) (isL1_ofU _ _)]
    ring
  rw [hsplit]
  have hrAp_l1 : IsL1 rAp := isL1_sub
    (isL1_of_fin_supp 24 (fun k hk => by rw [if_neg (by omega)]))
    (isL1_sub (isL1_bmul (isL1_ofU _ _) (isL1_ofU _ _)) (isL1_S_op (isL1_bmul (isL1_ofU _ _) (isL1_ofU _ _))))
  have hqdiff_l1 : IsL1 (S_op (bmul (fun m => bmul qTrueSeq gSeq m - qgApSeq m) aj)) :=
    isL1_S_op (isL1_bmul (isL1_sub (isL1_bmul isL1_qTrue (isL1_ofU _ _)) (isL1_ofU _ _)) (isL1_ofU _ _))
  have hmdiff_l1 : IsL1 (bmul (fun m => bmul multTrueSeq gSeq m - mgApSeq m) aj) :=
    isL1_bmul (isL1_sub (isL1_bmul isL1_multTrue (isL1_ofU _ _)) (isL1_ofU _ _)) (isL1_ofU _ _)
  have htri := l1Norm_add_le hrAp_l1 (isL1_sub hqdiff_l1 hmdiff_l1)
  have hsub := l1Norm_sub_le hqdiff_l1 hmdiff_l1
  have hq1 := le_trans (l1Norm_S_op_le (isL1_bmul (isL1_sub (isL1_bmul isL1_qTrue (isL1_ofU Ag Dg)) (isL1_ofU Aqg Dm)) (isL1_ofU (AfinCols j) Da)))
    (l1Norm_bmul_le (isL1_sub (isL1_bmul isL1_qTrue (isL1_ofU Ag Dg)) (isL1_ofU Aqg Dm)) (isL1_ofU (AfinCols j) Da))
  have hm1 := l1Norm_bmul_le (isL1_sub (isL1_bmul isL1_multTrue (isL1_ofU Ag Dg)) (isL1_ofU Amg Dm)) (isL1_ofU (AfinCols j) Da)
  have haj := l1Norm_AfinCols_le j
  nlinarith [htri, hsub, hrAp_le, hq1, hm1, qg_ap_err, mg_ap_err, haj,
    l1Norm_nonneg aj, l1Norm_nonneg (fun m => bmul qTrueSeq gSeq m - qgApSeq m),
    l1Norm_nonneg (fun m => bmul multTrueSeq gSeq m - mgApSeq m)]

lemma isL1_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, IsL1 (f i)) : IsL1 (fun k => ∑ i ∈ s, f i k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isL1_zero
  | insert i s his ih =>
    have hrew : (fun k => ∑ j ∈ insert i s, f j k) = fun k => f i k + ∑ j ∈ s, f j k := by
      ext k; exact Finset.sum_insert his
    rw [hrew]
    exact isL1_add (hf i (Finset.mem_insert_self _ _))
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

lemma bmul_finset_sum_right {ι : Type*} (s : Finset ι) (a : ℕ → ℝ) (f : ι → ℕ → ℝ)
    (ha : IsL1 a) (hf : ∀ i ∈ s, IsL1 (f i)) :
    bmul a (fun k => ∑ i ∈ s, f i k) = fun k => ∑ i ∈ s, bmul a (f i) k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext k; simp only [Finset.sum_empty]; dsimp only [bmul]; simp
  | insert i s his ih =>
    have hfs : ∀ j ∈ s, IsL1 (f j) := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hsum_l1 : IsL1 (fun k => ∑ j ∈ s, f j k) := isL1_finset_sum s f hfs
    have hrew : (fun k => ∑ j ∈ insert i s, f j k) = fun k => f i k + ∑ j ∈ s, f j k := by
      ext k; exact Finset.sum_insert his
    rw [hrew, bmul_add_right ha (hf i (Finset.mem_insert_self _ _)) hsum_l1, ih hfs]
    ext k; exact (Finset.sum_insert his).symm

lemma l1Norm_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, IsL1 (f i)) :
    l1Norm (fun k => ∑ i ∈ s, f i k) ≤ ∑ i ∈ s, l1Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l1Norm_zero]
  | insert i s his ih =>
    have hfs : ∀ j ∈ s, IsL1 (f j) := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hsum_l1 : IsL1 (fun k => ∑ j ∈ s, f j k) := isL1_finset_sum s f hfs
    have hrew : (fun k => ∑ j ∈ insert i s, f j k) = fun k => f i k + ∑ j ∈ s, f j k := by
      ext k; exact Finset.sum_insert his
    rw [hrew, Finset.sum_insert his]
    exact le_trans (l1Norm_add_le (hf i (Finset.mem_insert_self _ _)) hsum_l1) (add_le_add le_rfl (ih hfs))

lemma lin_err_le {u : ℕ → ℝ} (hu : IsL1 u) :
    l1Norm (fun k => u k -
      (bmul multTrueSeq (bmul gSeq (A_op u)) k - S_op (bmul qTrueSeq (bmul gSeq (A_op u))) k)) ≤
      (49 / 100 : ℝ) * l1Norm u := by
  let uLow : ℕ → ℝ := fun k => if k < 24 then u k else 0
  let uHi : ℕ → ℝ := fun k => if 24 ≤ k then u k else 0
  have huHi_l1 : IsL1 uHi := isL1_tail hu 24
  have hlow_err : l1Norm (fun k => uLow k -
      (bmul multTrueSeq (bmul gSeq (A_fin u)) k - S_op (bmul qTrueSeq (bmul gSeq (A_fin u))) k)) ≤
      (18 / 100 : ℝ) * ∑ j : Fin 24, |u j.val| := by
    let colErr : Fin 24 → ℕ → ℝ := fun j k =>
      (if k = j.val then (1 : ℝ) else 0) -
      (bmul (bmul multTrueSeq gSeq) (ofU (AfinCols j) Da) k -
       S_op (bmul (bmul qTrueSeq gSeq) (ofU (AfinCols j) Da)) k)
    have hcol_l1 : ∀ j : Fin 24, IsL1 (colErr j) := fun j =>
      isL1_sub (isL1_of_fin_supp 24 (fun k hk => by rw [if_neg (by omega)]))
        (isL1_sub (isL1_bmul (isL1_bmul isL1_multTrue (isL1_ofU _ _)) (isL1_ofU _ _))
          (isL1_S_op (isL1_bmul (isL1_bmul isL1_qTrue (isL1_ofU _ _)) (isL1_ofU _ _))))
    have hrew : (fun k => uLow k -
        (bmul multTrueSeq (bmul gSeq (A_fin u)) k - S_op (bmul qTrueSeq (bmul gSeq (A_fin u))) k)) =
        fun k => ∑ j : Fin 24, u j.val * colErr j k := by
      have h1 : bmul multTrueSeq (bmul gSeq (A_fin u)) =
          bmul (bmul multTrueSeq gSeq) (A_fin u) :=
        (bmul_assoc isL1_multTrue (isL1_ofU _ _) (isL1_A_fin u)).symm
      have h2 : bmul qTrueSeq (bmul gSeq (A_fin u)) =
          bmul (bmul qTrueSeq gSeq) (A_fin u) :=
        (bmul_assoc isL1_qTrue (isL1_ofU _ _) (isL1_A_fin u)).symm
      rw [h1, h2]
      have hf_l1 : ∀ j ∈ (Finset.univ : Finset (Fin 24)), IsL1 (fun k => u j.val * ofU (AfinCols j) Da k) :=
        fun j _ => isL1_smul (u j.val) (isL1_ofU _ _)
      have h3 := bmul_finset_sum_right Finset.univ (bmul multTrueSeq gSeq)
        (fun j k => u j.val * ofU (AfinCols j) Da k) (isL1_bmul isL1_multTrue (isL1_ofU _ _)) hf_l1
      have h4 := bmul_finset_sum_right Finset.univ (bmul qTrueSeq gSeq)
        (fun j k => u j.val * ofU (AfinCols j) Da k) (isL1_bmul isL1_qTrue (isL1_ofU _ _)) hf_l1
      have hsm1 : ∀ j : Fin 24, bmul (bmul multTrueSeq gSeq) (fun k => u j.val * ofU (AfinCols j) Da k) =
          fun k => u j.val * bmul (bmul multTrueSeq gSeq) (ofU (AfinCols j) Da) k :=
        fun j => bmul_smul_right (u j.val) (isL1_bmul isL1_multTrue (isL1_ofU _ _)) (isL1_ofU _ _)
      have hsm2 : ∀ j : Fin 24, bmul (bmul qTrueSeq gSeq) (fun k => u j.val * ofU (AfinCols j) Da k) =
          fun k => u j.val * bmul (bmul qTrueSeq gSeq) (ofU (AfinCols j) Da) k :=
        fun j => bmul_smul_right (u j.val) (isL1_bmul isL1_qTrue (isL1_ofU _ _)) (isL1_ofU _ _)
      have hAfin_eq : A_fin u = fun k => ∑ j : Fin 24, u j.val * ofU (AfinCols j) Da k := rfl
      ext k
      rw [hAfin_eq, h3, h4]
      simp_rw [hsm1, hsm2]
      have huLow_eq : uLow k = ∑ j : Fin 24, u j.val * (if k = j.val then (1 : ℝ) else 0) := by
        dsimp only [uLow]
        by_cases hk : k < 24
        · rw [if_pos hk]
          rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin 24)]
          · simp
          · intro j _ hne; have : k ≠ j.val := fun heq => hne (Fin.ext heq.symm); simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [if_neg hk]
          symm; refine Finset.sum_eq_zero fun j _ => by rw [if_neg (by omega), mul_zero]
      rw [huLow_eq]
      dsimp only [S_op, colErr]
      rw [Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hrew]
    calc
      l1Norm (fun k => ∑ j : Fin 24, u j.val * colErr j k)
        ≤ ∑ j : Fin 24, l1Norm (fun k => u j.val * colErr j k) :=
          l1Norm_finset_sum_le Finset.univ (fun j k => u j.val * colErr j k) (fun j _ => isL1_smul _ (hcol_l1 j))
      _ = ∑ j : Fin 24, |u j.val| * l1Norm (colErr j) := by
          refine Finset.sum_congr rfl fun j _ => l1Norm_smul _ _
      _ ≤ ∑ j : Fin 24, |u j.val| * (18 / 100 : ℝ) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (fin_col_err j) (abs_nonneg _)
      _ = (18 / 100 : ℝ) * ∑ j : Fin 24, |u j.val| := by rw [← Finset.sum_mul, mul_comm]
  have hhi_err : l1Norm (fun k => uHi k -
      (bmul multTrueSeq (bmul gSeq uHi) k - S_op (bmul qTrueSeq (bmul gSeq uHi)) k)) ≤
      (49 / 100 : ℝ) * l1Norm uHi := by
    have hrew : (fun k => uHi k -
        (bmul multTrueSeq (bmul gSeq uHi) k - S_op (bmul qTrueSeq (bmul gSeq uHi)) k)) =
        fun k => bmul (fun m => oneSeq m - bmul multTrueSeq gSeq m) uHi k +
          S_op (bmul (bmul qTrueSeq gSeq) uHi) k := by
      have h1 : bmul multTrueSeq (bmul gSeq uHi) = bmul (bmul multTrueSeq gSeq) uHi :=
        (bmul_assoc isL1_multTrue (isL1_ofU _ _) huHi_l1).symm
      have h2 : bmul qTrueSeq (bmul gSeq uHi) = bmul (bmul qTrueSeq gSeq) uHi :=
        (bmul_assoc isL1_qTrue (isL1_ofU _ _) huHi_l1).symm
      rw [h1, h2, bmul_sub_left isL1_oneSeq (isL1_bmul isL1_multTrue (isL1_ofU _ _)) huHi_l1,
        bmul_one_left huHi_l1]
      ext k; ring
    rw [hrew]
    have htri := l1Norm_add_le
      (isL1_bmul (isL1_sub isL1_oneSeq (isL1_bmul isL1_multTrue (isL1_ofU Ag Dg))) huHi_l1)
      (isL1_S_op (isL1_bmul (isL1_bmul isL1_qTrue (isL1_ofU Ag Dg)) huHi_l1))
    have h1 := l1Norm_bmul_le (isL1_sub isL1_oneSeq (isL1_bmul isL1_multTrue (isL1_ofU Ag Dg))) huHi_l1
    have h1neg : l1Norm (fun m => oneSeq m - bmul multTrueSeq gSeq m) =
        l1Norm (fun m => bmul multTrueSeq gSeq m - oneSeq m) := by
      rw [← l1Norm_neg]; congr 1; ext m; ring
    rw [h1neg] at h1
    have h2 := l1Norm_S_op_bmul_tail (isL1_bmul isL1_qTrue (isL1_ofU Ag Dg)) huHi_l1 24
      (fun n hn => by dsimp only [uHi]; rw [if_neg (not_le.mpr hn)])
    have h2' : l1Norm (bmul qTrueSeq gSeq) / ((24 : ℝ) + 1) ≤ 436 / 1000 := by
      have := qg_norm_le; linarith
    have h1' := mg_m1_err
    nlinarith [htri, h1, h2, h1', h2', l1Norm_nonneg uHi]
  have hsplit : (fun k => u k -
      (bmul multTrueSeq (bmul gSeq (A_op u)) k - S_op (bmul qTrueSeq (bmul gSeq (A_op u))) k)) =
      fun k => (uLow k - (bmul multTrueSeq (bmul gSeq (A_fin u)) k - S_op (bmul qTrueSeq (bmul gSeq (A_fin u))) k)) +
        (uHi k - (bmul multTrueSeq (bmul gSeq uHi) k - S_op (bmul qTrueSeq (bmul gSeq uHi)) k)) := by
    have hga : bmul gSeq (A_op u) = fun k => bmul gSeq (A_fin u) k + bmul gSeq uHi k :=
      bmul_add_right (isL1_ofU _ _) (isL1_A_fin u) huHi_l1
    have hm : bmul multTrueSeq (bmul gSeq (A_op u)) =
        fun k => bmul multTrueSeq (bmul gSeq (A_fin u)) k + bmul multTrueSeq (bmul gSeq uHi) k := by
      rw [hga]; exact bmul_add_right isL1_multTrue (isL1_bmul (isL1_ofU _ _) (isL1_A_fin u)) (isL1_bmul (isL1_ofU _ _) huHi_l1)
    have hq : bmul qTrueSeq (bmul gSeq (A_op u)) =
        fun k => bmul qTrueSeq (bmul gSeq (A_fin u)) k + bmul qTrueSeq (bmul gSeq uHi) k := by
      rw [hga]; exact bmul_add_right isL1_qTrue (isL1_bmul (isL1_ofU _ _) (isL1_A_fin u)) (isL1_bmul (isL1_ofU _ _) huHi_l1)
    rw [hm, hq, S_op_add]
    ext k; dsimp only [uLow, uHi]
    by_cases hk : k < 24
    · rw [if_pos hk, if_neg (not_le.mpr hk)]; ring
    · rw [if_neg hk, if_pos (not_lt.mp hk)]; ring
  rw [hsplit]
  have hl1_low : IsL1 (fun k => uLow k -
      (bmul multTrueSeq (bmul gSeq (A_fin u)) k - S_op (bmul qTrueSeq (bmul gSeq (A_fin u))) k)) :=
    isL1_sub (isL1_of_fin_supp 24 (fun k hk => by dsimp only [uLow]; rw [if_neg (not_lt.mpr hk)]))
      (isL1_sub (isL1_bmul isL1_multTrue (isL1_bmul (isL1_ofU _ _) (isL1_A_fin u)))
        (isL1_S_op (isL1_bmul isL1_qTrue (isL1_bmul (isL1_ofU _ _) (isL1_A_fin u)))))
  have hl1_hi : IsL1 (fun k => uHi k -
      (bmul multTrueSeq (bmul gSeq uHi) k - S_op (bmul qTrueSeq (bmul gSeq uHi)) k)) :=
    isL1_sub huHi_l1
      (isL1_sub (isL1_bmul isL1_multTrue (isL1_bmul (isL1_ofU _ _) huHi_l1))
        (isL1_S_op (isL1_bmul isL1_qTrue (isL1_bmul (isL1_ofU _ _) huHi_l1))))
  have htri := l1Norm_add_le hl1_low hl1_hi
  have hsp := l1Norm_split_24 hu
  have hsum_nn : 0 ≤ ∑ j : Fin 24, |u j.val| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  linarith [htri, hlow_err, hhi_err, hsp, hsum_nn]

noncomputable def T_op (z : ℕ → ℝ) (k : ℕ) : ℝ :=
  z k - F_op (fun j => b0Seq j + bmul gSeq (A_op z) j) k

lemma isL1_T_op {z : ℕ → ℝ} (hz : IsL1 z) : IsL1 (T_op z) :=
  isL1_sub hz (isL1_F_op (isL1_add (isL1_ofU _ _) (isL1_bmul (isL1_ofU _ _) (isL1_A_op hz))))

lemma rem3_lip {a h₁ h₂ : ℕ → ℝ} (ha : IsL1 a) (hh₁ : IsL1 h₁) (hh₂ : IsL1 h₂)
    {M hr : ℝ} (hM : l1Norm a ≤ M) (hr1 : l1Norm h₁ ≤ hr) (hr2 : l1Norm h₂ ≤ hr) :
    l1Norm (fun k => bpow (fun j => a j + h₁ j) 3 k - bpow (fun j => a j + h₂ j) 3 k -
      3 * bmul (bpow a 2) (fun j => h₁ j - h₂ j) k) ≤
      (6 * M * hr + 3 * hr ^ 2) * l1Norm (fun j => h₁ j - h₂ j) := by
  let fac : ℕ → ℝ := fun k =>
    3 * bmul a (fun j => h₁ j + h₂ j) k + (bmul h₁ h₁ k + bmul h₁ h₂ k + bmul h₂ h₂ k)
  have hfac_l1 : IsL1 fac :=
    isL1_add (isL1_smul 3 (isL1_bmul ha (isL1_add hh₁ hh₂)))
      (isL1_add (isL1_add (isL1_bmul hh₁ hh₁) (isL1_bmul hh₁ hh₂)) (isL1_bmul hh₂ hh₂))
  have hrew : (fun k => bpow (fun j => a j + h₁ j) 3 k - bpow (fun j => a j + h₂ j) 3 k -
        3 * bmul (bpow a 2) (fun j => h₁ j - h₂ j) k) =
      bmul fac (fun j => h₁ j - h₂ j) := by
    refine eq_of_evalB_eq
      (isL1_sub (isL1_sub (isL1_bpow (isL1_add ha hh₁) 3) (isL1_bpow (isL1_add ha hh₂) 3))
        (isL1_smul 3 (isL1_bmul (isL1_bpow ha 2) (isL1_sub hh₁ hh₂))))
      (isL1_bmul hfac_l1 (isL1_sub hh₁ hh₂)) fun t => ?_
    rw [evalB_sub (isL1_sub (isL1_bpow (isL1_add ha hh₁) 3) (isL1_bpow (isL1_add ha hh₂) 3))
        (isL1_smul 3 (isL1_bmul (isL1_bpow ha 2) (isL1_sub hh₁ hh₂))),
      evalB_sub (isL1_bpow (isL1_add ha hh₁) 3) (isL1_bpow (isL1_add ha hh₂) 3),
      evalB_smul, evalB_bmul (isL1_bpow ha 2) (isL1_sub hh₁ hh₂),
      evalB_bpow (isL1_add ha hh₁) t 3, evalB_bpow (isL1_add ha hh₂) t 3,
      evalB_bpow ha t 2, evalB_add ha hh₁, evalB_add ha hh₂, evalB_sub hh₁ hh₂,
      evalB_bmul hfac_l1 (isL1_sub hh₁ hh₂), evalB_sub hh₁ hh₂]
    dsimp only [fac]
    rw [evalB_add (isL1_smul 3 (isL1_bmul ha (isL1_add hh₁ hh₂)))
        (isL1_add (isL1_add (isL1_bmul hh₁ hh₁) (isL1_bmul hh₁ hh₂)) (isL1_bmul hh₂ hh₂)),
      evalB_smul, evalB_bmul ha (isL1_add hh₁ hh₂), evalB_add hh₁ hh₂,
      evalB_add (isL1_add (isL1_bmul hh₁ hh₁) (isL1_bmul hh₁ hh₂)) (isL1_bmul hh₂ hh₂),
      evalB_add (isL1_bmul hh₁ hh₁) (isL1_bmul hh₁ hh₂),
      evalB_bmul hh₁ hh₁, evalB_bmul hh₁ hh₂, evalB_bmul hh₂ hh₂]
    ring
  rw [hrew]
  have h1 := l1Norm_bmul_le hfac_l1 (isL1_sub hh₁ hh₂)
  have hfac_le : l1Norm fac ≤ 6 * M * hr + 3 * hr ^ 2 := by
    have ha1 := l1Norm_add_le (isL1_smul 3 (isL1_bmul ha (isL1_add hh₁ hh₂)))
      (isL1_add (isL1_add (isL1_bmul hh₁ hh₁) (isL1_bmul hh₁ hh₂)) (isL1_bmul hh₂ hh₂))
    have ha2 := l1Norm_add_le (isL1_add (isL1_bmul hh₁ hh₁) (isL1_bmul hh₁ hh₂)) (isL1_bmul hh₂ hh₂)
    have ha3 := l1Norm_add_le (isL1_bmul hh₁ hh₁) (isL1_bmul hh₁ hh₂)
    have ht0 : l1Norm (fun k => 3 * bmul a (fun j => h₁ j + h₂ j) k) ≤ 6 * M * hr := by
      rw [l1Norm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      have hm := l1Norm_bmul_le ha (isL1_add hh₁ hh₂)
      have hs := l1Norm_add_le hh₁ hh₂
      nlinarith [l1Norm_nonneg a, l1Norm_nonneg h₁, l1Norm_nonneg h₂,
        l1Norm_nonneg (fun j => h₁ j + h₂ j)]
    have ht1 := l1Norm_bmul_le hh₁ hh₁
    have ht2 := l1Norm_bmul_le hh₁ hh₂
    have ht3 := l1Norm_bmul_le hh₂ hh₂
    nlinarith [l1Norm_nonneg h₁, l1Norm_nonneg h₂]
  exact le_trans h1 (mul_le_mul_of_nonneg_right hfac_le (l1Norm_nonneg _))

set_option maxHeartbeats 600000 in
lemma rem5_lip {a h₁ h₂ : ℕ → ℝ} (ha : IsL1 a) (hh₁ : IsL1 h₁) (hh₂ : IsL1 h₂)
    {M hr : ℝ} (hM : l1Norm a ≤ M) (hr1 : l1Norm h₁ ≤ hr) (hr2 : l1Norm h₂ ≤ hr) :
    l1Norm (fun k => bpow (fun j => a j + h₁ j) 5 k - bpow (fun j => a j + h₂ j) 5 k -
      5 * bmul (bpow a 4) (fun j => h₁ j - h₂ j) k) ≤
      (20 * M ^ 3 * hr + 30 * M ^ 2 * hr ^ 2 + 20 * M * hr ^ 3 + 5 * hr ^ 4) *
        l1Norm (fun j => h₁ j - h₂ j) := by
  let x₁ : ℕ → ℝ := fun j => a j + h₁ j
  let x₂ : ℕ → ℝ := fun j => a j + h₂ j
  have hx₁ : IsL1 x₁ := isL1_add ha hh₁
  have hx₂ : IsL1 x₂ := isL1_add ha hh₂
  have hx1_le : l1Norm x₁ ≤ M + hr := le_trans (l1Norm_add_le ha hh₁) (add_le_add hM hr1)
  have hx2_le : l1Norm x₂ ≤ M + hr := le_trans (l1Norm_add_le ha hh₂) (add_le_add hM hr2)
  have hM0 : 0 ≤ M := le_trans (l1Norm_nonneg a) hM
  have hhr0 : 0 ≤ hr := le_trans (l1Norm_nonneg h₁) hr1
  -- Telescope each x₁^p x₂^q - a^4 (p + q = 4):
  -- For any u, v with ||u - a|| <= hr, ||v - a|| <= hr:
  -- In fact (x₁^5 - x₂^5) - 5 a^4 (x₁ - x₂) = (x₁ - x₂) * ((x₁^4 - a^4) + (x₁^3 x₂ - a^4) + (x₁^2 x₂^2 - a^4) + (x₁ x₂^3 - a^4) + (x₂^4 - a^4))
  -- And ||x₁^p x₂^q - a^4|| <= (M + hr)^4 - M^4 = 4 M^3 hr + 6 M^2 hr^2 + 4 M hr^3 + hr^4!!
  -- WAIT: 5 * ((M + hr)^4 - M^4) = 20 M^3 hr + 30 M^2 hr^2 + 20 M hr^3 + 5 hr^4!!
  have hpow4_diff : ∀ (u₁ u₂ u₃ u₄ : ℕ → ℝ),
      IsL1 u₁ → IsL1 u₂ → IsL1 u₃ → IsL1 u₄ →
      l1Norm (fun j => u₁ j - a j) ≤ hr → l1Norm (fun j => u₂ j - a j) ≤ hr →
      l1Norm (fun j => u₃ j - a j) ≤ hr → l1Norm (fun j => u₄ j - a j) ≤ hr →
      l1Norm (fun k => bmul (bmul u₁ u₂) (bmul u₃ u₄) k - bpow a 4 k) ≤
        4 * M ^ 3 * hr + 6 * M ^ 2 * hr ^ 2 + 4 * M * hr ^ 3 + hr ^ 4 := by
    intro u₁ u₂ u₃ u₄ hu₁ hu₂ hu₃ hu₄ hd₁ hd₂ hd₃ hd₄
    have hle_u : ∀ u, IsL1 u → l1Norm (fun j => u j - a j) ≤ hr → l1Norm u ≤ M + hr := fun u hu hd => by
      have : u = fun j => a j + (u j - a j) := by ext j; ring
      rw [this]
      exact le_trans (l1Norm_add_le ha (isL1_sub hu ha)) (add_le_add hM hd)
    have hn1 := hle_u u₁ hu₁ hd₁
    have hn2 := hle_u u₂ hu₂ hd₂
    have hn3 := hle_u u₃ hu₃ hd₃
    have hn4 := hle_u u₄ hu₄ hd₄
    -- Step-by-step telescope: u1 u2 u3 u4 - a^4 = (u1-a) u2 u3 u4 + a (u2-a) u3 u4 + a^2 (u3-a) u4 + a^3 (u4-a)
    let t1 := bmul (fun j => u₁ j - a j) (bmul u₂ (bmul u₃ u₄))
    let t2 := bmul a (bmul (fun j => u₂ j - a j) (bmul u₃ u₄))
    let t3 := bmul (bpow a 2) (bmul (fun j => u₃ j - a j) u₄)
    let t4 := bmul (bpow a 3) (fun j => u₄ j - a j)
    have ht1 : IsL1 t1 := isL1_bmul (isL1_sub hu₁ ha) (isL1_bmul hu₂ (isL1_bmul hu₃ hu₄))
    have ht2 : IsL1 t2 := isL1_bmul ha (isL1_bmul (isL1_sub hu₂ ha) (isL1_bmul hu₃ hu₄))
    have ht3 : IsL1 t3 := isL1_bmul (isL1_bpow ha 2) (isL1_bmul (isL1_sub hu₃ ha) hu₄)
    have ht4 : IsL1 t4 := isL1_bmul (isL1_bpow ha 3) (isL1_sub hu₄ ha)
    have hrew : (fun k => bmul (bmul u₁ u₂) (bmul u₃ u₄) k - bpow a 4 k) =
        fun k => ((t1 k + t2 k) + t3 k) + t4 k := by
      refine eq_of_evalB_eq
        (isL1_sub (isL1_bmul (isL1_bmul hu₁ hu₂) (isL1_bmul hu₃ hu₄)) (isL1_bpow ha 4))
        (isL1_add (isL1_add (isL1_add ht1 ht2) ht3) ht4) fun t => ?_
      rw [evalB_sub (isL1_bmul (isL1_bmul hu₁ hu₂) (isL1_bmul hu₃ hu₄)) (isL1_bpow ha 4),
        evalB_bmul (isL1_bmul hu₁ hu₂) (isL1_bmul hu₃ hu₄), evalB_bmul hu₁ hu₂, evalB_bmul hu₃ hu₄,
        evalB_bpow ha t 4,
        evalB_add (isL1_add (isL1_add ht1 ht2) ht3) ht4,
        evalB_add (isL1_add ht1 ht2) ht3, evalB_add ht1 ht2]
      dsimp only [t1, t2, t3, t4]
      rw [evalB_bmul (isL1_sub hu₁ ha) (isL1_bmul hu₂ (isL1_bmul hu₃ hu₄)), evalB_sub hu₁ ha,
        evalB_bmul hu₂ (isL1_bmul hu₃ hu₄), evalB_bmul hu₃ hu₄,
        evalB_bmul ha (isL1_bmul (isL1_sub hu₂ ha) (isL1_bmul hu₃ hu₄)),
        evalB_bmul (isL1_sub hu₂ ha) (isL1_bmul hu₃ hu₄), evalB_sub hu₂ ha, evalB_bmul hu₃ hu₄,
        evalB_bmul (isL1_bpow ha 2) (isL1_bmul (isL1_sub hu₃ ha) hu₄), evalB_bpow ha t 2,
        evalB_bmul (isL1_sub hu₃ ha) hu₄, evalB_sub hu₃ ha,
        evalB_bmul (isL1_bpow ha 3) (isL1_sub hu₄ ha), evalB_bpow ha t 3, evalB_sub hu₄ ha]
      ring
    rw [hrew]
    have htri1 := l1Norm_add_le ht1 ht2
    have htri2 := l1Norm_add_le (isL1_add ht1 ht2) ht3
    have htri3 := l1Norm_add_le (isL1_add (isL1_add ht1 ht2) ht3) ht4
    have htri : l1Norm (fun k => ((t1 k + t2 k) + t3 k) + t4 k) ≤
        l1Norm t1 + l1Norm t2 + l1Norm t3 + l1Norm t4 := by linarith
    have hb1 : l1Norm t1 ≤ hr * (M + hr) ^ 3 := by
      have c1 := l1Norm_bmul_le (isL1_sub hu₁ ha) (isL1_bmul hu₂ (isL1_bmul hu₃ hu₄))
      have c2 := l1Norm_bmul_le hu₂ (isL1_bmul hu₃ hu₄)
      have c3 := l1Norm_bmul_le hu₃ hu₄
      have c4 : l1Norm (bmul u₃ u₄) ≤ (M + hr) ^ 2 := by
        calc l1Norm (bmul u₃ u₄) ≤ l1Norm u₃ * l1Norm u₄ := c3
          _ ≤ (M + hr) * (M + hr) := mul_le_mul hn3 hn4 (l1Norm_nonneg _) (by positivity)
          _ = (M + hr) ^ 2 := by ring
      have c5 : l1Norm (bmul u₂ (bmul u₃ u₄)) ≤ (M + hr) ^ 3 := by
        calc l1Norm (bmul u₂ (bmul u₃ u₄)) ≤ l1Norm u₂ * l1Norm (bmul u₃ u₄) := c2
          _ ≤ (M + hr) * (M + hr) ^ 2 := mul_le_mul hn2 c4 (l1Norm_nonneg _) (by positivity)
          _ = (M + hr) ^ 3 := by ring
      exact le_trans c1 (mul_le_mul hd₁ c5 (l1Norm_nonneg _) hhr0)
    have hb2 : l1Norm t2 ≤ M * hr * (M + hr) ^ 2 := by
      have c1 := l1Norm_bmul_le ha (isL1_bmul (isL1_sub hu₂ ha) (isL1_bmul hu₃ hu₄))
      have c2 := l1Norm_bmul_le (isL1_sub hu₂ ha) (isL1_bmul hu₃ hu₄)
      have c3 := l1Norm_bmul_le hu₃ hu₄
      have c4 : l1Norm (bmul u₃ u₄) ≤ (M + hr) ^ 2 := by
        calc l1Norm (bmul u₃ u₄) ≤ l1Norm u₃ * l1Norm u₄ := c3
          _ ≤ (M + hr) * (M + hr) := mul_le_mul hn3 hn4 (l1Norm_nonneg _) (by positivity)
          _ = (M + hr) ^ 2 := by ring
      have c5 : l1Norm (bmul (fun j => u₂ j - a j) (bmul u₃ u₄)) ≤ hr * (M + hr) ^ 2 :=
        le_trans c2 (mul_le_mul hd₂ c4 (l1Norm_nonneg _) hhr0)
      calc l1Norm t2 ≤ l1Norm a * l1Norm (bmul (fun j => u₂ j - a j) (bmul u₃ u₄)) := c1
        _ ≤ M * (hr * (M + hr) ^ 2) := mul_le_mul hM c5 (l1Norm_nonneg _) hM0
        _ = M * hr * (M + hr) ^ 2 := by ring
    have hb3 : l1Norm t3 ≤ M ^ 2 * hr * (M + hr) := by
      have c1 := l1Norm_bmul_le (isL1_bpow ha 2) (isL1_bmul (isL1_sub hu₃ ha) hu₄)
      have c2 := l1Norm_bmul_le (isL1_sub hu₃ ha) hu₄
      have c3 : l1Norm (bpow a 2) ≤ M ^ 2 := le_trans (l1Norm_bpow_le ha 2) (pow_le_pow_left₀ (l1Norm_nonneg _) hM 2)
      have c4 : l1Norm (bmul (fun j => u₃ j - a j) u₄) ≤ hr * (M + hr) :=
        le_trans c2 (mul_le_mul hd₃ hn4 (l1Norm_nonneg _) hhr0)
      calc l1Norm t3 ≤ l1Norm (bpow a 2) * l1Norm (bmul (fun j => u₃ j - a j) u₄) := c1
        _ ≤ M ^ 2 * (hr * (M + hr)) := mul_le_mul c3 c4 (l1Norm_nonneg _) (by positivity)
        _ = M ^ 2 * hr * (M + hr) := by ring
    have hb4 : l1Norm t4 ≤ M ^ 3 * hr := by
      have c1 := l1Norm_bmul_le (isL1_bpow ha 3) (isL1_sub hu₄ ha)
      have c2 : l1Norm (bpow a 3) ≤ M ^ 3 := le_trans (l1Norm_bpow_le ha 3) (pow_le_pow_left₀ (l1Norm_nonneg _) hM 3)
      exact le_trans c1 (mul_le_mul c2 hd₄ (l1Norm_nonneg _) (by positivity))
    have hid : hr * (M + hr) ^ 3 + M * hr * (M + hr) ^ 2 + M ^ 2 * hr * (M + hr) + M ^ 3 * hr =
        4 * M ^ 3 * hr + 6 * M ^ 2 * hr ^ 2 + 4 * M * hr ^ 3 + hr ^ 4 := by ring
    linarith
  let d0 := fun k => bmul (bmul x₁ x₁) (bmul x₁ x₁) k - bpow a 4 k
  let d1 := fun k => bmul (bmul x₁ x₁) (bmul x₁ x₂) k - bpow a 4 k
  let d2 := fun k => bmul (bmul x₁ x₁) (bmul x₂ x₂) k - bpow a 4 k
  let d3 := fun k => bmul (bmul x₁ x₂) (bmul x₂ x₂) k - bpow a 4 k
  let d4 := fun k => bmul (bmul x₂ x₂) (bmul x₂ x₂) k - bpow a 4 k
  have hd0_l1 : IsL1 d0 := isL1_sub (isL1_bmul (isL1_bmul hx₁ hx₁) (isL1_bmul hx₁ hx₁)) (isL1_bpow ha 4)
  have hd1_l1 : IsL1 d1 := isL1_sub (isL1_bmul (isL1_bmul hx₁ hx₁) (isL1_bmul hx₁ hx₂)) (isL1_bpow ha 4)
  have hd2_l1 : IsL1 d2 := isL1_sub (isL1_bmul (isL1_bmul hx₁ hx₁) (isL1_bmul hx₂ hx₂)) (isL1_bpow ha 4)
  have hd3_l1 : IsL1 d3 := isL1_sub (isL1_bmul (isL1_bmul hx₁ hx₂) (isL1_bmul hx₂ hx₂)) (isL1_bpow ha 4)
  have hd4_l1 : IsL1 d4 := isL1_sub (isL1_bmul (isL1_bmul hx₂ hx₂) (isL1_bmul hx₂ hx₂)) (isL1_bpow ha 4)
  let fac : ℕ → ℝ := fun k => (((d0 k + d1 k) + d2 k) + d3 k) + d4 k
  have hfac_l1 : IsL1 fac := isL1_add (isL1_add (isL1_add (isL1_add hd0_l1 hd1_l1) hd2_l1) hd3_l1) hd4_l1
  have hrew : (fun k => bpow x₁ 5 k - bpow x₂ 5 k - 5 * bmul (bpow a 4) (fun j => h₁ j - h₂ j) k) =
      bmul fac (fun j => h₁ j - h₂ j) := by
    refine eq_of_evalB_eq
      (isL1_sub (isL1_sub (isL1_bpow hx₁ 5) (isL1_bpow hx₂ 5)) (isL1_smul 5 (isL1_bmul (isL1_bpow ha 4) (isL1_sub hh₁ hh₂))))
      (isL1_bmul hfac_l1 (isL1_sub hh₁ hh₂)) fun t => ?_
    rw [evalB_sub (isL1_sub (isL1_bpow hx₁ 5) (isL1_bpow hx₂ 5)) (isL1_smul 5 (isL1_bmul (isL1_bpow ha 4) (isL1_sub hh₁ hh₂))),
      evalB_sub (isL1_bpow hx₁ 5) (isL1_bpow hx₂ 5), evalB_smul, evalB_bmul (isL1_bpow ha 4) (isL1_sub hh₁ hh₂),
      evalB_bpow hx₁ t 5, evalB_bpow hx₂ t 5, evalB_bpow ha t 4, evalB_sub hh₁ hh₂,
      evalB_bmul hfac_l1 (isL1_sub hh₁ hh₂), evalB_sub hh₁ hh₂]
    dsimp only [fac]
    rw [evalB_add (isL1_add (isL1_add (isL1_add hd0_l1 hd1_l1) hd2_l1) hd3_l1) hd4_l1,
      evalB_add (isL1_add (isL1_add hd0_l1 hd1_l1) hd2_l1) hd3_l1,
      evalB_add (isL1_add hd0_l1 hd1_l1) hd2_l1, evalB_add hd0_l1 hd1_l1]
    dsimp only [d0, d1, d2, d3, d4]
    rw [evalB_sub (isL1_bmul (isL1_bmul hx₁ hx₁) (isL1_bmul hx₁ hx₁)) (isL1_bpow ha 4),
      evalB_sub (isL1_bmul (isL1_bmul hx₁ hx₁) (isL1_bmul hx₁ hx₂)) (isL1_bpow ha 4),
      evalB_sub (isL1_bmul (isL1_bmul hx₁ hx₁) (isL1_bmul hx₂ hx₂)) (isL1_bpow ha 4),
      evalB_sub (isL1_bmul (isL1_bmul hx₁ hx₂) (isL1_bmul hx₂ hx₂)) (isL1_bpow ha 4),
      evalB_sub (isL1_bmul (isL1_bmul hx₂ hx₂) (isL1_bmul hx₂ hx₂)) (isL1_bpow ha 4),
      evalB_bmul (isL1_bmul hx₁ hx₁) (isL1_bmul hx₁ hx₁), evalB_bmul (isL1_bmul hx₁ hx₁) (isL1_bmul hx₁ hx₂),
      evalB_bmul (isL1_bmul hx₁ hx₁) (isL1_bmul hx₂ hx₂), evalB_bmul (isL1_bmul hx₁ hx₂) (isL1_bmul hx₂ hx₂),
      evalB_bmul (isL1_bmul hx₂ hx₂) (isL1_bmul hx₂ hx₂),
      evalB_bmul hx₁ hx₁, evalB_bmul hx₁ hx₂, evalB_bmul hx₂ hx₂, evalB_bpow ha t 4]
    dsimp only [x₁, x₂]
    rw [evalB_add ha hh₁, evalB_add ha hh₂]
    ring
  rw [hrew]
  have hx1d : l1Norm (fun j => x₁ j - a j) ≤ hr := by
    have : (fun j => x₁ j - a j) = h₁ := by ext j; dsimp only [x₁]; ring
    rw [this]; exact hr1
  have hx2d : l1Norm (fun j => x₂ j - a j) ≤ hr := by
    have : (fun j => x₂ j - a j) = h₂ := by ext j; dsimp only [x₂]; ring
    rw [this]; exact hr2
  have hfac_le : l1Norm fac ≤ 20 * M ^ 3 * hr + 30 * M ^ 2 * hr ^ 2 + 20 * M * hr ^ 3 + 5 * hr ^ 4 := by
    have ht1 := l1Norm_add_le hd0_l1 hd1_l1
    have ht2 := l1Norm_add_le (isL1_add hd0_l1 hd1_l1) hd2_l1
    have ht3 := l1Norm_add_le (isL1_add (isL1_add hd0_l1 hd1_l1) hd2_l1) hd3_l1
    have ht4 := l1Norm_add_le (isL1_add (isL1_add (isL1_add hd0_l1 hd1_l1) hd2_l1) hd3_l1) hd4_l1
    have htri : l1Norm fac ≤ l1Norm d0 + l1Norm d1 + l1Norm d2 + l1Norm d3 + l1Norm d4 := by
      change l1Norm (fun k => (((d0 k + d1 k) + d2 k) + d3 k) + d4 k) ≤ _; linarith
    have b0 := hpow4_diff x₁ x₁ x₁ x₁ hx₁ hx₁ hx₁ hx₁ hx1d hx1d hx1d hx1d
    have b1 := hpow4_diff x₁ x₁ x₁ x₂ hx₁ hx₁ hx₁ hx₂ hx1d hx1d hx1d hx2d
    have b2 := hpow4_diff x₁ x₁ x₂ x₂ hx₁ hx₁ hx₂ hx₂ hx1d hx1d hx2d hx2d
    have b3 := hpow4_diff x₁ x₂ x₂ x₂ hx₁ hx₂ hx₂ hx₂ hx1d hx2d hx2d hx2d
    have b4 := hpow4_diff x₂ x₂ x₂ x₂ hx₂ hx₂ hx₂ hx₂ hx2d hx2d hx2d hx2d
    linarith
  exact le_trans (l1Norm_bmul_le hfac_l1 (isL1_sub hh₁ hh₂))
    (mul_le_mul_of_nonneg_right hfac_le (l1Norm_nonneg _))

set_option maxHeartbeats 600000 in
lemma T_op_lip {z₁ z₂ : ℕ → ℝ} (hz₁ : IsL1 z₁) (hr₁ : l1Norm z₁ ≤ 2 / 1000000)
    (hz₂ : IsL1 z₂) (hr₂ : l1Norm z₂ ≤ 2 / 1000000) :
    l1Norm (fun k => T_op z₁ k - T_op z₂ k) ≤ (55 / 100 : ℝ) * l1Norm (fun k => z₁ k - z₂ k) := by
  let u : ℕ → ℝ := fun k => z₁ k - z₂ k
  have hu : IsL1 u := isL1_sub hz₁ hz₂
  let h₁ : ℕ → ℝ := bmul gSeq (A_op z₁)
  let h₂ : ℕ → ℝ := bmul gSeq (A_op z₂)
  have hh₁ : IsL1 h₁ := isL1_bmul (isL1_ofU _ _) (isL1_A_op hz₁)
  have hh₂ : IsL1 h₂ := isL1_bmul (isL1_ofU _ _) (isL1_A_op hz₂)
  have hdiff_h : (fun k => h₁ k - h₂ k) = bmul gSeq (A_op u) := by
    dsimp only [h₁, h₂, u]
    rw [A_op_sub, bmul_sub_right (isL1_ofU _ _) (isL1_A_op hz₁) (isL1_A_op hz₂)]
  have hnorm_h1 : l1Norm h₁ ≤ 3 / 100000 := by
    have c1 := l1Norm_bmul_le (isL1_ofU Ag Dg) (isL1_A_op hz₁)
    have c2 := l1Norm_A_op_le hz₁
    have c3 := g_norm_le
    nlinarith [l1Norm_nonneg gSeq, l1Norm_nonneg (A_op z₁), l1Norm_nonneg z₁]
  have hnorm_h2 : l1Norm h₂ ≤ 3 / 100000 := by
    have c1 := l1Norm_bmul_le (isL1_ofU Ag Dg) (isL1_A_op hz₂)
    have c2 := l1Norm_A_op_le hz₂
    have c3 := g_norm_le
    nlinarith [l1Norm_nonneg gSeq, l1Norm_nonneg (A_op z₂), l1Norm_nonneg z₂]
  have hnorm_dh : l1Norm (fun k => h₁ k - h₂ k) ≤ (14 : ℝ) * l1Norm u := by
    rw [hdiff_h]
    have c1 := l1Norm_bmul_le (isL1_ofU Ag Dg) (isL1_A_op hu)
    have c2 := l1Norm_A_op_le hu
    have c3 := g_norm_le
    nlinarith [l1Norm_nonneg gSeq, l1Norm_nonneg (A_op u), l1Norm_nonneg u]
  let linPart : ℕ → ℝ := fun k => u k -
    (bmul multTrueSeq (bmul gSeq (A_op u)) k - S_op (bmul qTrueSeq (bmul gSeq (A_op u))) k)
  let r5Part : ℕ → ℝ := bmul v4Seq (fun k => bpow (fun j => b0Seq j + h₁ j) 5 k -
    bpow (fun j => b0Seq j + h₂ j) 5 k - 5 * bmul (bpow b0Seq 4) (fun j => h₁ j - h₂ j) k)
  let r3Part : ℕ → ℝ := S_op (fun k => 5 * bmul vSeq (fun m => bpow (fun j => b0Seq j + h₁ j) 3 m -
    bpow (fun j => b0Seq j + h₂ j) 3 m - 3 * bmul (bpow b0Seq 2) (fun j => h₁ j - h₂ j) m) k)
  have hsplit : (fun k => T_op z₁ k - T_op z₂ k) = fun k => (linPart k - r5Part k) + r3Part k := by
    have h1 : bmul multTrueSeq (bmul gSeq (A_op u)) =
        fun k => bmul gSeq (A_op u) k + 5 * bmul v4Seq (bmul (bpow b0Seq 4) (bmul gSeq (A_op u))) k := by
      have hm_eq : multTrueSeq = fun k => oneSeq k + 5 * bmul v4Seq (bpow b0Seq 4) k := rfl
      rw [hm_eq, bmul_add_left isL1_oneSeq (isL1_smul 5 (isL1_bmul (isL1_ofU _ _) (isL1_bpow (isL1_ofU _ _) 4)))
          (isL1_bmul (isL1_ofU _ _) (isL1_A_op hu)),
        bmul_one_left (isL1_bmul (isL1_ofU _ _) (isL1_A_op hu)),
        bmul_smul_left 5 (isL1_bmul (isL1_ofU _ _) (isL1_bpow (isL1_ofU _ _) 4)) (isL1_bmul (isL1_ofU _ _) (isL1_A_op hu)),
        bmul_assoc (isL1_ofU _ _) (isL1_bpow (isL1_ofU _ _) 4) (isL1_bmul (isL1_ofU _ _) (isL1_A_op hu))]
    have h2 : bmul qTrueSeq (bmul gSeq (A_op u)) =
        fun k => 15 * bmul vSeq (bmul (bpow b0Seq 2) (bmul gSeq (A_op u))) k := by
      have hq_eq : qTrueSeq = fun k => 15 * bmul vSeq (bpow b0Seq 2) k := rfl
      rw [hq_eq, bmul_smul_left 15 (isL1_bmul (isL1_ofU _ _) (isL1_bpow (isL1_ofU _ _) 2)) (isL1_bmul (isL1_ofU _ _) (isL1_A_op hu)),
        bmul_assoc (isL1_ofU _ _) (isL1_bpow (isL1_ofU _ _) 2) (isL1_bmul (isL1_ofU _ _) (isL1_A_op hu))]
    have hr5 : r5Part = fun k => bmul v4Seq (bpow (fun j => b0Seq j + h₁ j) 5) k -
        bmul v4Seq (bpow (fun j => b0Seq j + h₂ j) 5) k -
        5 * bmul v4Seq (bmul (bpow b0Seq 4) (bmul gSeq (A_op u))) k := by
      dsimp only [r5Part]
      rw [hdiff_h, bmul_sub_right (isL1_ofU _ _)
          (isL1_sub (isL1_bpow (isL1_add (isL1_ofU _ _) hh₁) 5) (isL1_bpow (isL1_add (isL1_ofU _ _) hh₂) 5))
          (isL1_smul 5 (isL1_bmul (isL1_bpow (isL1_ofU _ _) 4) (isL1_bmul (isL1_ofU _ _) (isL1_A_op hu)))),
        bmul_sub_right (isL1_ofU _ _) (isL1_bpow (isL1_add (isL1_ofU _ _) hh₁) 5) (isL1_bpow (isL1_add (isL1_ofU _ _) hh₂) 5),
        bmul_smul_right 5 (isL1_ofU _ _) (isL1_bmul (isL1_bpow (isL1_ofU _ _) 4) (isL1_bmul (isL1_ofU _ _) (isL1_A_op hu)))]
    have hr3 : r3Part = fun k => S_op (fun m => 5 * bmul vSeq (bpow (fun j => b0Seq j + h₁ j) 3) m) k -
        S_op (fun m => 5 * bmul vSeq (bpow (fun j => b0Seq j + h₂ j) 3) m) k -
        S_op (fun m => 15 * bmul vSeq (bmul (bpow b0Seq 2) (bmul gSeq (A_op u))) m) k := by
      dsimp only [r3Part]
      rw [hdiff_h, bmul_sub_right (isL1_ofU _ _)
          (isL1_sub (isL1_bpow (isL1_add (isL1_ofU _ _) hh₁) 3) (isL1_bpow (isL1_add (isL1_ofU _ _) hh₂) 3))
          (isL1_smul 3 (isL1_bmul (isL1_bpow (isL1_ofU _ _) 2) (isL1_bmul (isL1_ofU _ _) (isL1_A_op hu)))),
        bmul_sub_right (isL1_ofU _ _) (isL1_bpow (isL1_add (isL1_ofU _ _) hh₁) 3) (isL1_bpow (isL1_add (isL1_ofU _ _) hh₂) 3),
        bmul_smul_right 3 (isL1_ofU _ _) (isL1_bmul (isL1_bpow (isL1_ofU _ _) 2) (isL1_bmul (isL1_ofU _ _) (isL1_A_op hu)))]
      ext k; dsimp only [S_op]; ring
    ext k
    dsimp only [T_op, F_op, linPart]
    rw [h1, h2, hr5, hr3]
    have hdhk : h₁ k - h₂ k = bmul gSeq (A_op u) k := congr_fun hdiff_h k
    dsimp only [u, h₁, h₂] at hdhk ⊢
    linarith
  rw [hsplit]
  have hlin_l1 : IsL1 linPart := isL1_sub hu (isL1_sub
    (isL1_bmul isL1_multTrue (isL1_bmul (isL1_ofU _ _) (isL1_A_op hu)))
    (isL1_S_op (isL1_bmul isL1_qTrue (isL1_bmul (isL1_ofU _ _) (isL1_A_op hu)))))
  have hr5_l1 : IsL1 r5Part := isL1_bmul (isL1_ofU _ _) (isL1_sub
    (isL1_sub (isL1_bpow (isL1_add (isL1_ofU _ _) hh₁) 5) (isL1_bpow (isL1_add (isL1_ofU _ _) hh₂) 5))
    (isL1_smul 5 (isL1_bmul (isL1_bpow (isL1_ofU _ _) 4) (isL1_sub hh₁ hh₂))))
  have hr3_l1 : IsL1 r3Part := isL1_S_op (isL1_smul 5 (isL1_bmul (isL1_ofU _ _) (isL1_sub
    (isL1_sub (isL1_bpow (isL1_add (isL1_ofU _ _) hh₁) 3) (isL1_bpow (isL1_add (isL1_ofU _ _) hh₂) 3))
    (isL1_smul 3 (isL1_bmul (isL1_bpow (isL1_ofU _ _) 2) (isL1_sub hh₁ hh₂))))))
  have htri1 := l1Norm_add_le (isL1_sub hlin_l1 hr5_l1) hr3_l1
  have htri2 := l1Norm_sub_le hlin_l1 hr5_l1
  have htri : l1Norm (fun k => (linPart k - r5Part k) + r3Part k) ≤
      l1Norm linPart + l1Norm r5Part + l1Norm r3Part := by linarith
  have hb_lin := lin_err_le hu
  have hb_r5 : l1Norm r5Part ≤ (3 / 100 : ℝ) * l1Norm u := by
    have c1 := l1Norm_bmul_le (isL1_ofU Av4 256) (isL1_sub
      (isL1_sub (isL1_bpow (isL1_add (isL1_ofU Ab0 Db) hh₁) 5) (isL1_bpow (isL1_add (isL1_ofU Ab0 Db) hh₂) 5))
      (isL1_smul 5 (isL1_bmul (isL1_bpow (isL1_ofU Ab0 Db) 4) (isL1_sub hh₁ hh₂))))
    rw [l1Norm_v4Seq', one_mul] at c1
    have c2 := rem5_lip (isL1_ofU Ab0 Db) hh₁ hh₂ b0_norm_le hnorm_h1 hnorm_h2
    have hconst : 20 * (13 / 10 : ℝ) ^ 3 * (3 / 100000) + 30 * (13 / 10) ^ 2 * (3 / 100000) ^ 2 +
        20 * (13 / 10) * (3 / 100000) ^ 3 + 5 * (3 / 100000) ^ 4 ≤ 1 / 500 := by norm_num
    have hnn := l1Norm_nonneg (fun j => h₁ j - h₂ j)
    dsimp only [r5Part, v4Seq, b0Seq]
    nlinarith [c1, c2, hconst, hnorm_dh, hnn]
  have hb_r3 : l1Norm r3Part ≤ (2 / 100 : ℝ) * l1Norm u := by
    have c0 := l1Norm_S_op_le (isL1_smul 5 (isL1_bmul (isL1_ofU Av 4) (isL1_sub
      (isL1_sub (isL1_bpow (isL1_add (isL1_ofU Ab0 Db) hh₁) 3) (isL1_bpow (isL1_add (isL1_ofU Ab0 Db) hh₂) 3))
      (isL1_smul 3 (isL1_bmul (isL1_bpow (isL1_ofU Ab0 Db) 2) (isL1_sub hh₁ hh₂))))))
    rw [l1Norm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 5)] at c0
    have c1 := l1Norm_bmul_le (isL1_ofU Av 4) (isL1_sub
      (isL1_sub (isL1_bpow (isL1_add (isL1_ofU Ab0 Db) hh₁) 3) (isL1_bpow (isL1_add (isL1_ofU Ab0 Db) hh₂) 3))
      (isL1_smul 3 (isL1_bmul (isL1_bpow (isL1_ofU Ab0 Db) 2) (isL1_sub hh₁ hh₂))))
    rw [l1Norm_vSeq', one_mul] at c1
    have c2 := rem3_lip (isL1_ofU Ab0 Db) hh₁ hh₂ b0_norm_le hnorm_h1 hnorm_h2
    have hconst : 6 * (13 / 10 : ℝ) * (3 / 100000) + 3 * (3 / 100000) ^ 2 ≤ 1 / 4000 := by norm_num
    have hnn := l1Norm_nonneg (fun j => h₁ j - h₂ j)
    dsimp only [r3Part, vSeq, b0Seq]
    nlinarith [c0, c1, c2, hconst, hnorm_dh, hnn]
  linarith [htri, hb_lin, hb_r5, hb_r3, l1Norm_nonneg u]

lemma exists_zStar : ∃ z : ℕ → ℝ, IsL1 z ∧ l1Norm z ≤ 2 / 1000000 ∧ T_op z = z := by
  refine banach_fixed_point_l1 T_op (r := 2 / 1000000) (κ := 55 / 100)
    (by norm_num) (by norm_num) (by norm_num) (fun x hx _ => isL1_T_op hx) ?_
    (fun x y hx hxr hy hyr => T_op_lip hx hxr hy hyr)
  have hT0 : T_op (fun _ => 0) = fun k => -F_op b0Seq k := by
    ext k; dsimp only [T_op]
    have h0 : bmul gSeq (A_op (fun _ => 0)) = fun _ => 0 := by
      rw [A_op_zero]; ext m; dsimp only [bmul]; simp
    rw [h0]
    have hadd : (fun j => b0Seq j + 0) = b0Seq := by ext j; ring
    rw [hadd]; ring
  rw [hT0, l1Norm_neg]
  linarith [F0_norm_le]

noncomputable def zStar : ℕ → ℝ := Classical.choose exists_zStar

lemma zStar_spec : IsL1 zStar ∧ l1Norm zStar ≤ 2 / 1000000 ∧ T_op zStar = zStar :=
  Classical.choose_spec exists_zStar

noncomputable def bStar : ℕ → ℝ := fun k => b0Seq k + bmul gSeq (A_op zStar) k

lemma isL1_bStar : IsL1 bStar :=
  isL1_add (isL1_ofU _ _) (isL1_bmul (isL1_ofU _ _) (isL1_A_op zStar_spec.1))

lemma bStar_sub_b0_le : l1Norm (fun k => bStar k - b0Seq k) ≤ 3 / 100000 := by
  have hrew : (fun k => bStar k - b0Seq k) = bmul gSeq (A_op zStar) := by
    ext k; dsimp only [bStar]; ring
  rw [hrew]
  have c1 := l1Norm_bmul_le (isL1_ofU Ag Dg) (isL1_A_op zStar_spec.1)
  have c2 := l1Norm_A_op_le zStar_spec.1
  nlinarith [c1, c2, g_norm_le, zStar_spec.2.1, l1Norm_nonneg gSeq,
    l1Norm_nonneg (A_op zStar), l1Norm_nonneg zStar]

lemma F_op_bStar : F_op bStar = fun _ => 0 := by
  have h := zStar_spec.2.2
  ext k
  have hk := congr_fun h k
  dsimp only [T_op] at hk
  change zStar k - F_op bStar k = zStar k at hk
  linarith

noncomputable def yStarField : FieldT := evalBField isL1_bStar

noncomputable def WStarSeq : ℕ → ℝ := fun k => bStar k + bmul v4Seq (bpow bStar 5) k

lemma isL1_WStarSeq : IsL1 WStarSeq :=
  isL1_add isL1_bStar (isL1_bmul (isL1_ofU _ _) (isL1_bpow isL1_bStar 5))

noncomputable def WStarField : FieldT := evalBField isL1_WStarSeq

noncomputable def cStar : Fin 5 → ℝ := fun i => cfFun WStarField i

lemma yStar_eq_tsum (t : ISet) :
    yStarField t = ∑' j : ℕ, bStar j * UFun j t / ((j : ℝ) + 1) := by
  change evalB bStar t = _
  dsimp only [evalB, eFun]
  congr 1; ext j; ring

lemma WStar_eq (t : ISet) :
    WStarField t = yStarField t + (vFun t) ^ 4 * (yStarField t) ^ 5 := by
  have hWS : WStarSeq = fun k => bStar k + bmul v4Seq (bpow bStar 5) k := rfl
  change evalB WStarSeq t = evalB bStar t + (vFun t) ^ 4 * (evalB bStar t) ^ 5
  rw [hWS, evalB_add isL1_bStar (isL1_bmul (isL1_ofU _ _) (isL1_bpow isL1_bStar 5)),
    evalB_bmul (isL1_ofU _ _) (isL1_bpow isL1_bStar 5),
    evalB_bpow isL1_bStar t 5]
  have hv4 : evalB v4Seq t = (vFun t) ^ 4 := by
    have hv4_eq : v4Seq = ofU [42, 48, 27, 8, 1] 256 := rfl
    rw [hv4_eq, ← bpow_vSeq_four, evalB_bpow (isL1_ofU _ _) t 4, evalB_vSeq]
  rw [hv4]

lemma WStar_eq_cf (l : ℕ) :
    ((l : ℝ) + 1) * cfFun WStarField l = cfFun (fun t => 5 * vFun t * (yStarField t) ^ 3) l := by
  have hW : cfFun WStarField l = WStarSeq l / ((l : ℝ) + 1) := cf_evalB isL1_WStarSeq l
  let RSeq : ℕ → ℝ := fun k => 5 * bmul vSeq (bpow bStar 3) k
  have hR_l1 : IsL1 RSeq := isL1_smul 5 (isL1_bmul (isL1_ofU _ _) (isL1_bpow isL1_bStar 3))
  have hR_eval : (fun t : ISet => 5 * vFun t * (yStarField t) ^ 3) = evalB RSeq := by
    ext t
    change 5 * vFun t * (evalB bStar t) ^ 3 = evalB RSeq t
    dsimp only [RSeq]
    rw [evalB_smul, evalB_bmul (isL1_ofU _ _) (isL1_bpow isL1_bStar 3),
      evalB_vSeq', evalB_bpow isL1_bStar t 3]
    ring
  rw [hW, hR_eval, cf_evalB hR_l1 l]
  have hl1 : ((l : ℝ) + 1) ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ hl1]
  have hf0 := congr_fun F_op_bStar l
  dsimp only [F_op, S_op] at hf0
  change WStarSeq l - RSeq l / ((l : ℝ) + 1) = 0 at hf0
  linarith

/-! ### Section 3: Bernstein Positivity, Box Bounds, field5, residual5, cStar, and center -/

lemma U_rec_succ (n : ℕ) (t : ISet) :
    UFun (n + 2) t = 2 * t.val * UFun (n + 1) t - UFun n t := by
  dsimp only [UFun]
  have h := Polynomial.Chebyshev.U_add_two ℝ (n : ℤ)
  have h1 : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by omega
  have h2 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
  rw [h1, h2, h]
  simp [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]

lemma UFun_poly_table (t : ISet) :
    let s := vFun t
    UFun 0 t = 1 ∧
    UFun 1 t = 4 * s - 2 ∧
    UFun 2 t = 16 * s ^ 2 - 16 * s + 3 ∧
    UFun 3 t = 64 * s ^ 3 - 96 * s ^ 2 + 40 * s - 4 ∧
    UFun 4 t = 256 * s ^ 4 - 512 * s ^ 3 + 336 * s ^ 2 - 80 * s + 5 ∧
    UFun 5 t = 1024 * s ^ 5 - 2560 * s ^ 4 + 2304 * s ^ 3 - 896 * s ^ 2 + 140 * s - 6 ∧
    UFun 6 t = 4096 * s ^ 6 - 12288 * s ^ 5 + 14080 * s ^ 4 - 7680 * s ^ 3 + 2016 * s ^ 2 - 224 * s + 7 ∧
    UFun 7 t = 16384 * s ^ 7 - 57344 * s ^ 6 + 79872 * s ^ 5 - 56320 * s ^ 4 + 21120 * s ^ 3 - 4032 * s ^ 2 + 336 * s - 8 ∧
    UFun 8 t = 65536 * s ^ 8 - 262144 * s ^ 7 + 430080 * s ^ 6 - 372736 * s ^ 5 + 183040 * s ^ 4 - 50688 * s ^ 3 + 7392 * s ^ 2 - 480 * s + 9 ∧
    UFun 9 t = 262144 * s ^ 9 - 1179648 * s ^ 8 + 2228224 * s ^ 7 - 2293760 * s ^ 6 + 1397760 * s ^ 5 - 512512 * s ^ 4 + 109824 * s ^ 3 - 12672 * s ^ 2 + 660 * s - 10 ∧
    UFun 10 t = 1048576 * s ^ 10 - 5242880 * s ^ 9 + 11206656 * s ^ 8 - 13369344 * s ^ 7 + 9748480 * s ^ 6 - 4472832 * s ^ 5 + 1281280 * s ^ 4 - 219648 * s ^ 3 + 20592 * s ^ 2 - 880 * s + 11 ∧
    UFun 11 t = 4194304 * s ^ 11 - 23068672 * s ^ 10 + 55050240 * s ^ 9 - 74711040 * s ^ 8 + 63504384 * s ^ 7 - 35094528 * s ^ 6 + 12673024 * s ^ 5 - 2928640 * s ^ 4 + 411840 * s ^ 3 - 32032 * s ^ 2 + 1144 * s - 12 := by
  intro s
  have ht : t.val = 2 * s - 1 := by dsimp only [s, vFun]; ring
  have h0 : UFun 0 t = 1 := by simp [UFun]
  have h1 : UFun 1 t = 4 * s - 2 := by simp [UFun]; linarith
  have h2 : UFun 2 t = 16 * s ^ 2 - 16 * s + 3 := by rw [U_rec_succ 0, h1, h0, ht]; ring
  have h3 : UFun 3 t = 64 * s ^ 3 - 96 * s ^ 2 + 40 * s - 4 := by rw [U_rec_succ 1, h2, h1, ht]; ring
  have h4 : UFun 4 t = 256 * s ^ 4 - 512 * s ^ 3 + 336 * s ^ 2 - 80 * s + 5 := by rw [U_rec_succ 2, h3, h2, ht]; ring
  have h5 : UFun 5 t = 1024 * s ^ 5 - 2560 * s ^ 4 + 2304 * s ^ 3 - 896 * s ^ 2 + 140 * s - 6 := by rw [U_rec_succ 3, h4, h3, ht]; ring
  have h6 : UFun 6 t = 4096 * s ^ 6 - 12288 * s ^ 5 + 14080 * s ^ 4 - 7680 * s ^ 3 + 2016 * s ^ 2 - 224 * s + 7 := by rw [U_rec_succ 4, h5, h4, ht]; ring
  have h7 : UFun 7 t = 16384 * s ^ 7 - 57344 * s ^ 6 + 79872 * s ^ 5 - 56320 * s ^ 4 + 21120 * s ^ 3 - 4032 * s ^ 2 + 336 * s - 8 := by rw [U_rec_succ 5, h6, h5, ht]; ring
  have h8 : UFun 8 t = 65536 * s ^ 8 - 262144 * s ^ 7 + 430080 * s ^ 6 - 372736 * s ^ 5 + 183040 * s ^ 4 - 50688 * s ^ 3 + 7392 * s ^ 2 - 480 * s + 9 := by rw [U_rec_succ 6, h7, h6, ht]; ring
  have h9 : UFun 9 t = 262144 * s ^ 9 - 1179648 * s ^ 8 + 2228224 * s ^ 7 - 2293760 * s ^ 6 + 1397760 * s ^ 5 - 512512 * s ^ 4 + 109824 * s ^ 3 - 12672 * s ^ 2 + 660 * s - 10 := by rw [U_rec_succ 7, h8, h7, ht]; ring
  have h10 : UFun 10 t = 1048576 * s ^ 10 - 5242880 * s ^ 9 + 11206656 * s ^ 8 - 13369344 * s ^ 7 + 9748480 * s ^ 6 - 4472832 * s ^ 5 + 1281280 * s ^ 4 - 219648 * s ^ 3 + 20592 * s ^ 2 - 880 * s + 11 := by rw [U_rec_succ 8, h9, h8, ht]; ring
  have h11 : UFun 11 t = 4194304 * s ^ 11 - 23068672 * s ^ 10 + 55050240 * s ^ 9 - 74711040 * s ^ 8 + 63504384 * s ^ 7 - 35094528 * s ^ 6 + 12673024 * s ^ 5 - 2928640 * s ^ 4 + 411840 * s ^ 3 - 32032 * s ^ 2 + 1144 * s - 12 := by rw [U_rec_succ 9, h10, h9, ht]; ring
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

lemma bernstein_sh_bounds (t : ISet) :
    8 / 100 ≤ evalB shSeq t ∧ evalB shSeq t ≤ 95 / 100 ∧ (1 - vFun t) * evalB shSeq t ≤ 15 / 100 := by
  set s := vFun t
  have hs0 : 0 ≤ s := by dsimp only [s, vFun]; linarith [t.property.1]
  have hs1 : 0 ≤ 1 - s := by dsimp only [s, vFun]; linarith [t.property.2]
  have hsh_eq : 10000 * evalB shSeq t =
      (2710 : ℝ) * UFun 0 t + 1821 * UFun 1 t + 938 * UFun 2 t + 304 * UFun 3 t +
      (-27) * UFun 4 t + (-123) * UFun 5 t + (-93) * UFun 6 t + (-32) * UFun 7 t +
      10 * UFun 8 t + 23 * UFun 9 t + 16 * UFun 10 t + 4 * UFun 11 t := by
    rw [evalB_ofU]
    have hlen : ASh.length = 12 := rfl
    rw [hlen]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, DSh]
    dsimp only [ASh, getListI]
    norm_num; ring
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := UFun_poly_table t
  change UFun 0 t = 1 at h0
  have hvs : vFun t = s := rfl
  rw [hvs] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11] at hsh_eq
  have hlo : 10000 * evalB shSeq t - 800 =
    (62 : ℝ) * s ^ 0 * (1 - s) ^ 20 +
    (1572 : ℝ) * s ^ 1 * (1 - s) ^ 19 +
    (30392 : ℝ) * s ^ 2 * (1 - s) ^ 18 +
    (289276 : ℝ) * s ^ 3 * (1 - s) ^ 17 +
    (1119906 : ℝ) * s ^ 4 * (1 - s) ^ 16 +
    (4253840 : ℝ) * s ^ 5 * (1 - s) ^ 15 +
    (17599104 : ℝ) * s ^ 6 * (1 - s) ^ 14 +
    (49169584 : ℝ) * s ^ 7 * (1 - s) ^ 13 +
    (86182796 : ℝ) * s ^ 8 * (1 - s) ^ 12 +
    (111355704 : ℝ) * s ^ 9 * (1 - s) ^ 11 +
    (142932784 : ℝ) * s ^ 10 * (1 - s) ^ 10 +
    (190720328 : ℝ) * s ^ 11 * (1 - s) ^ 9 +
    (202541476 : ℝ) * s ^ 12 * (1 - s) ^ 8 +
    (146060880 : ℝ) * s ^ 13 * (1 - s) ^ 7 +
    (72609344 : ℝ) * s ^ 14 * (1 - s) ^ 6 +
    (32099952 : ℝ) * s ^ 15 * (1 - s) ^ 5 +
    (16444246 : ℝ) * s ^ 16 * (1 - s) ^ 4 +
    (6969284 : ℝ) * s ^ 17 * (1 - s) ^ 3 +
    (1596760 : ℝ) * s ^ 18 * (1 - s) ^ 2 +
    (144796 : ℝ) * s ^ 19 * (1 - s) ^ 1 +
    (8346 : ℝ) * s ^ 20 * (1 - s) ^ 0 := by rw [hsh_eq]; ring
  have hhi : 9500 - 10000 * evalB shSeq t =
    (8638 : ℝ) * s ^ 0 * (1 - s) ^ 20 +
    (172428 : ℝ) * s ^ 1 * (1 - s) ^ 19 +
    (1622608 : ℝ) * s ^ 2 * (1 - s) ^ 18 +
    (9628724 : ℝ) * s ^ 3 * (1 - s) ^ 17 +
    (41031594 : ℝ) * s ^ 4 * (1 - s) ^ 16 +
    (130630960 : ℝ) * s ^ 5 * (1 - s) ^ 15 +
    (319612896 : ℝ) * s ^ 6 * (1 - s) ^ 14 +
    (625254416 : ℝ) * s ^ 7 * (1 - s) ^ 13 +
    (1009756204 : ℝ) * s ^ 8 * (1 - s) ^ 12 +
    (1349896296 : ℝ) * s ^ 9 * (1 - s) ^ 11 +
    (1464444416 : ℝ) * s ^ 10 * (1 - s) ^ 10 +
    (1270531672 : ℝ) * s ^ 11 * (1 - s) ^ 9 +
    (893397524 : ℝ) * s ^ 12 * (1 - s) ^ 8 +
    (528363120 : ℝ) * s ^ 13 * (1 - s) ^ 7 +
    (264602656 : ℝ) * s ^ 14 * (1 - s) ^ 6 +
    (102784848 : ℝ) * s ^ 15 * (1 - s) ^ 5 +
    (25707254 : ℝ) * s ^ 16 * (1 - s) ^ 4 +
    (2948716 : ℝ) * s ^ 17 * (1 - s) ^ 3 +
    (56240 : ℝ) * s ^ 18 * (1 - s) ^ 2 +
    (29204 : ℝ) * s ^ 19 * (1 - s) ^ 1 +
    (354 : ℝ) * s ^ 20 * (1 - s) ^ 0 := by rw [hsh_eq]; ring
  have hom : 1500 - (1 - s) * (10000 * evalB shSeq t) =
    (638 : ℝ) * s ^ 0 * (1 - s) ^ 20 +
    (13290 : ℝ) * s ^ 1 * (1 - s) ^ 19 +
    (119318 : ℝ) * s ^ 2 * (1 - s) ^ 18 +
    (674406 : ℝ) * s ^ 3 * (1 - s) ^ 17 +
    (3307188 : ℝ) * s ^ 4 * (1 - s) ^ 16 +
    (10559272 : ℝ) * s ^ 5 * (1 - s) ^ 15 +
    (22229624 : ℝ) * s ^ 6 * (1 - s) ^ 14 +
    (41004792 : ℝ) * s ^ 7 * (1 - s) ^ 13 +
    (77271412 : ℝ) * s ^ 8 * (1 - s) ^ 12 +
    (117899884 : ℝ) * s ^ 9 * (1 - s) ^ 11 +
    (120436532 : ℝ) * s ^ 10 * (1 - s) ^ 10 +
    (83549140 : ℝ) * s ^ 11 * (1 - s) ^ 9 +
    (54028384 : ℝ) * s ^ 12 * (1 - s) ^ 8 +
    (43129736 : ℝ) * s ^ 13 * (1 - s) ^ 7 +
    (27672920 : ℝ) * s ^ 14 * (1 - s) ^ 6 +
    (9219928 : ℝ) * s ^ 15 * (1 - s) ^ 5 +
    (983326 : ℝ) * s ^ 16 * (1 - s) ^ 4 +
    (112890 : ℝ) * s ^ 17 * (1 - s) ^ 3 +
    (133350 : ℝ) * s ^ 18 * (1 - s) ^ 2 +
    (20854 : ℝ) * s ^ 19 * (1 - s) ^ 1 +
    (1500 : ℝ) * s ^ 20 * (1 - s) ^ 0 := by rw [hsh_eq]; ring
  have hlo_nn : 0 ≤ 10000 * evalB shSeq t - 800 := by rw [hlo]; positivity
  have hhi_nn : 0 ≤ 9500 - 10000 * evalB shSeq t := by rw [hhi]; positivity
  have hom_nn : 0 ≤ 1500 - (1 - s) * (10000 * evalB shSeq t) := by rw [hom]; positivity
  exact ⟨by linarith, by linarith, by linarith⟩

lemma b0_sub_sh_le : l1Norm (fun k => b0Seq k - shSeq k) ≤ 29 / 1000 :=
  le_trans (l1Norm_sub_ofU_le Ab0 ASh Db DSh 1 10000000 (by decide) (by decide) (by decide)
    (by decide) (by decide) cert_sh_diff) (by dsimp only [Db]; norm_num)

lemma yStar_sub_sh_le (t : ISet) : |yStarField t - evalB shSeq t| ≤ 3 / 100 := by
  have heq : yStarField t - evalB shSeq t =
      evalB (fun k => (bStar k - b0Seq k) + (b0Seq k - shSeq k)) t := by
    change evalB bStar t - evalB shSeq t = _
    rw [evalB_add (isL1_sub isL1_bStar (isL1_ofU Ab0 Db)) (isL1_sub (isL1_ofU Ab0 Db) (isL1_ofU ASh DSh)),
      evalB_sub isL1_bStar (isL1_ofU Ab0 Db), evalB_sub (isL1_ofU Ab0 Db) (isL1_ofU ASh DSh)]
    ring
  rw [heq]
  have h1 := abs_evalB_le (isL1_add (isL1_sub isL1_bStar (isL1_ofU Ab0 Db))
    (isL1_sub (isL1_ofU Ab0 Db) (isL1_ofU ASh DSh))) t
  have h2 := l1Norm_add_le (isL1_sub isL1_bStar (isL1_ofU Ab0 Db))
    (isL1_sub (isL1_ofU Ab0 Db) (isL1_ofU ASh DSh))
  linarith [h1, h2, bStar_sub_b0_le, b0_sub_sh_le]

lemma yStar_bounds (t : ISet) : 5 / 100 ≤ yStarField t ∧ yStarField t ≤ 98 / 100 := by
  have hdiff := yStar_sub_sh_le t
  have hsh := bernstein_sh_bounds t
  rw [abs_le] at hdiff
  exact ⟨by linarith, by linarith⟩

lemma yStar_pos (t : ISet) : 0 < yStarField t := by
  linarith [(yStar_bounds t).1]

lemma WStar_box (t : ISet) :
    |vFun t * WStarField t| < 2 ∧ |(1 - vFun t) * WStarField t| < 119 / 250 := by
  set s := vFun t
  have hs0 : 0 ≤ s := by dsimp only [s, vFun]; linarith [t.property.1]
  have hs1 : s ≤ 1 := by dsimp only [s, vFun]; linarith [t.property.2]
  obtain ⟨hyl, hyu⟩ := yStar_bounds t
  have hy0 : 0 ≤ yStarField t := by linarith
  have hW_eq := WStar_eq t
  have hW_nn : 0 ≤ WStarField t := by rw [hW_eq]; positivity
  have hy5 : (yStarField t) ^ 5 ≤ (98 / 100 : ℝ) ^ 5 := pow_le_pow_left₀ hy0 hyu 5
  have hs4 : s ^ 4 ≤ 1 := by
    have : s ^ 4 ≤ 1 ^ 4 := pow_le_pow_left₀ hs0 hs1 4
    simpa using this
  constructor
  · rw [abs_of_nonneg (mul_nonneg hs0 hW_nn), hW_eq]
    have h1 : s * yStarField t ≤ 98 / 100 := by nlinarith
    have h2 : s ^ 5 * (yStarField t) ^ 5 ≤ (98 / 100 : ℝ) ^ 5 := by
      have hs5 : s ^ 5 ≤ 1 := by simpa using pow_le_pow_left₀ hs0 hs1 5
      nlinarith [pow_nonneg hy0 5]
    have hnum : (98 / 100 : ℝ) + (98 / 100 : ℝ) ^ 5 < 2 := by norm_num
    linarith [show s * (yStarField t + s ^ 4 * yStarField t ^ 5) =
      s * yStarField t + s ^ 5 * yStarField t ^ 5 by ring]
  · rw [abs_of_nonneg (mul_nonneg (by linarith : 0 ≤ 1 - s) hW_nn), hW_eq]
    have hdiff_sh := yStar_sub_sh_le t
    have h1y : (1 - s) * yStarField t ≤ 18 / 100 := by
      have hsh := (bernstein_sh_bounds t).2.2
      rw [abs_le] at hdiff_sh
      nlinarith
    -- (1 - s) * s^4 <= 256 / 3125 via exact positive factorization!
    have hs4om : (1 - s) * s ^ 4 ≤ 256 / 3125 := by
      have hid : (256 / 3125 : ℝ) - (1 - s) * s ^ 4 =
          (s - 4 / 5) ^ 2 * (s ^ 3 + 3 / 5 * s ^ 2 + 8 / 25 * s + 16 / 125) := by ring
      have hnn : 0 ≤ (s - 4 / 5) ^ 2 * (s ^ 3 + 3 / 5 * s ^ 2 + 8 / 25 * s + 16 / 125) := by positivity
      linarith
    have h2y : (1 - s) * s ^ 4 * (yStarField t) ^ 5 ≤ (256 / 3125 : ℝ) * (98 / 100 : ℝ) ^ 5 :=
      mul_le_mul hs4om hy5 (pow_nonneg hy0 5) (by norm_num)
    have hnum : (18 / 100 : ℝ) + (256 / 3125 : ℝ) * (98 / 100 : ℝ) ^ 5 < 119 / 250 := by norm_num
    linarith [show (1 - s) * (yStarField t + s ^ 4 * yStarField t ^ 5) =
      (1 - s) * yStarField t + (1 - s) * s ^ 4 * yStarField t ^ 5 by ring]

lemma srcFun_untrimmed (t : ISet) (s : ℝ)
    (h1 : |vFun t * s| ≤ 3) (h2 : |(1 - vFun t) * s| ≤ 12 / 25) :
    srcFun t s = if vFun t = 0 then 0 else 5 / (vFun t) ^ 2 * (wFun (vFun t * s)) ^ 3 := by
  dsimp only [srcFun]
  by_cases hv0 : vFun t = 0
  · simp [hv0]
  · rw [if_neg hv0, if_neg hv0]
    have hv_pos : 0 < vFun t := by
      have hge : 0 ≤ vFun t := by dsimp only [vFun]; linarith [t.property.1]
      exact lt_of_le_of_ne hge (Ne.symm hv0)
    have hv_le : vFun t ≤ 1 := by dsimp only [vFun]; linarith [t.property.2]
    have hzb : |vFun t * s| ≤ bOfV (vFun t) := by
      dsimp only [bOfV]
      by_cases hv1 : vFun t = 1
      · rw [if_pos hv1]; exact h1
      · rw [if_neg hv1]
        refine le_min h1 ?_
        have h1m : 0 < 1 - vFun t := by linarith [lt_of_le_of_ne hv_le hv1]
        rw [le_div_iff₀ h1m]
        have hmul : |vFun t * s| * (1 - vFun t) = vFun t * |(1 - vFun t) * s| := by
          rw [abs_mul, abs_mul, abs_of_pos hv_pos, abs_of_pos h1m]; ring
        rw [hmul]
        nlinarith
    have hcl : max (-bOfV (vFun t)) (min (bOfV (vFun t)) (vFun t * s)) = vFun t * s := by
      rw [abs_le] at hzb
      rw [min_eq_right hzb.2, max_eq_right hzb.1]
    rw [hcl, sub_self, mul_zero, add_zero]

lemma nsFun_WStar (t : ISet) : nsFun WStarField t = 5 * vFun t * (yStarField t) ^ 3 := by
  dsimp only [nsFun]
  obtain ⟨h1, h2⟩ := WStar_box t
  rw [srcFun_untrimmed t (WStarField t) (by linarith) (by linarith)]
  by_cases hv0 : vFun t = 0
  · simp [hv0]
  · rw [if_neg hv0]
    have hw : wFun (vFun t * WStarField t) = vFun t * yStarField t := by
      have heq : vFun t * WStarField t = (vFun t * yStarField t) + (vFun t * yStarField t) ^ 5 := by
        rw [WStar_eq t]; ring
      rw [heq]; exact w_g (vFun t * yStarField t)
    rw [hw]
    field_simp [hv0]

lemma graph5_WStar : graph5 cStar WStarField := by
  refine ⟨fun i => rfl, fun j _ => ?_⟩
  rw [WStar_eq_cf j]
  dsimp only [cfFun]
  congr 1; ext t; rw [nsFun_WStar t]

lemma field5_cStar : field5 cStar = WStarField :=
  field5_eq_of_graph5 graph5_WStar

lemma residual5_cStar : residual5 cStar = 0 := by
  ext i
  dsimp only [residual5]
  rw [field5_cStar]
  have h1 : cfFun (nsFun WStarField) i = ((i : ℝ) + 1) * cfFun WStarField i := by
    rw [WStar_eq_cf i]
    dsimp only [cfFun]; congr 1; ext t; rw [nsFun_WStar t]
  rw [h1]
  have hi : ((i : ℝ) + 1) ≠ 0 := by positivity
  rw [mul_div_cancel_left₀ _ hi]
  change cStar i - cStar i = 0
  ring

lemma WStar_sub_W0_le :
    l1Norm (fun k => WStarSeq k - (b0Seq k + bmul v4Seq y5Seq k)) ≤ 1 / 1000 := by
  have hrew : (fun k => WStarSeq k - (b0Seq k + bmul v4Seq y5Seq k)) =
      fun k => (bStar k - b0Seq k) +
        (bmul v4Seq (fun j => bpow bStar 5 j - bpow b0Seq 5 j) k +
         bmul v4Seq (fun j => bpow b0Seq 5 j - y5Seq j) k) := by
    ext k; dsimp only [WStarSeq]
    rw [bmul_sub_right (isL1_ofU _ _) (isL1_bpow isL1_bStar 5) (isL1_bpow (isL1_ofU _ _) 5),
      bmul_sub_right (isL1_ofU _ _) (isL1_bpow (isL1_ofU _ _) 5) (isL1_ofU _ _)]
    ring
  rw [hrew]
  have hsub_l1 : IsL1 (fun j => bpow bStar 5 j - bpow b0Seq 5 j) :=
    isL1_sub (isL1_bpow isL1_bStar 5) (isL1_bpow (isL1_ofU Ab0 Db) 5)
  have htri1 := l1Norm_add_le (isL1_sub isL1_bStar (isL1_ofU Ab0 Db))
    (isL1_add (isL1_bmul (isL1_ofU Av4 256) hsub_l1)
      (isL1_bmul (isL1_ofU Av4 256) (isL1_sub (isL1_bpow (isL1_ofU Ab0 Db) 5) (isL1_ofU Ay5 Db))))
  have htri2 := l1Norm_add_le (isL1_bmul (isL1_ofU Av4 256) hsub_l1)
    (isL1_bmul (isL1_ofU Av4 256) (isL1_sub (isL1_bpow (isL1_ofU Ab0 Db) 5) (isL1_ofU Ay5 Db)))
  have h1 := l1Norm_bmul_le (isL1_ofU Av4 256) hsub_l1
  rw [l1Norm_v4Seq', one_mul] at h1
  have h2 := l1Norm_bmul_le (isL1_ofU Av4 256) (isL1_sub (isL1_bpow (isL1_ofU Ab0 Db) 5) (isL1_ofU Ay5 Db))
  rw [l1Norm_v4Seq', one_mul] at h2
  -- Bound ||bStar^5 - b0^5||_1 via rem5_lip + 5 * ||b0^4|| * ||bStar - b0||
  have hbStar_eq : bStar = fun j => b0Seq j + (bStar j - b0Seq j) := by ext j; ring
  have h5_lip : l1Norm (fun j => bpow bStar 5 j - bpow b0Seq 5 j) ≤ 6 / 10000 := by
    have hsplit5 : (fun j => bpow bStar 5 j - bpow b0Seq 5 j) =
        fun j => (bpow (fun m => b0Seq m + (bStar m - b0Seq m)) 5 j -
          bpow (fun m => b0Seq m + 0) 5 j -
          5 * bmul (bpow b0Seq 4) (fun m => (bStar m - b0Seq m) - 0) j) +
          5 * bmul (bpow b0Seq 4) (fun m => bStar m - b0Seq m) j := by
      have h0 : (fun m => b0Seq m + 0) = b0Seq := by ext m; ring
      have h1' : (fun m => (bStar m - b0Seq m) - 0) = fun m => bStar m - b0Seq m := by ext m; ring
      rw [← hbStar_eq, h0, h1']; ext j; ring
    rw [hsplit5]
    have hr := rem5_lip (isL1_ofU Ab0 Db) (isL1_sub isL1_bStar (isL1_ofU Ab0 Db)) isL1_zero
      b0_norm_le bStar_sub_b0_le (by rw [l1Norm_zero]; norm_num)
    have h0sub : (fun m => (bStar m - b0Seq m) - 0) = fun m => bStar m - b0Seq m := by ext m; ring
    rw [h0sub] at hr
    have hlin5 : l1Norm (fun j => 5 * bmul (bpow b0Seq 4) (fun m => bStar m - b0Seq m) j) ≤ 5 / 10000 := by
      rw [l1Norm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
      have hm := l1Norm_bmul_le (isL1_bpow (isL1_ofU Ab0 Db) 4) (isL1_sub isL1_bStar (isL1_ofU Ab0 Db))
      have hp4 : l1Norm (bpow b0Seq 4) ≤ (13 / 10 : ℝ) ^ 4 :=
        le_trans (l1Norm_bpow_le (isL1_ofU Ab0 Db) 4) (pow_le_pow_left₀ (l1Norm_nonneg _) b0_norm_le 4)
      have hconst : 5 * (13 / 10 : ℝ) ^ 4 * (3 / 100000) ≤ 5 / 10000 := by norm_num
      nlinarith [hm, hp4, bStar_sub_b0_le, l1Norm_nonneg (bpow b0Seq 4),
        l1Norm_nonneg (fun m => bStar m - b0Seq m)]
    have htri5 := l1Norm_add_le
      (isL1_sub (isL1_sub (isL1_bpow (isL1_add (isL1_ofU Ab0 Db) (isL1_sub isL1_bStar (isL1_ofU Ab0 Db))) 5)
        (isL1_bpow (isL1_add (isL1_ofU Ab0 Db) isL1_zero) 5))
        (isL1_smul 5 (isL1_bmul (isL1_bpow (isL1_ofU Ab0 Db) 4) (isL1_sub (isL1_sub isL1_bStar (isL1_ofU Ab0 Db)) isL1_zero))))
      (isL1_smul 5 (isL1_bmul (isL1_bpow (isL1_ofU Ab0 Db) 4) (isL1_sub isL1_bStar (isL1_ofU Ab0 Db))))
    rw [h0sub] at htri5
    rw [h0sub]
    have hconst2 : (20 * (13 / 10 : ℝ) ^ 3 * (3 / 100000) + 30 * (13 / 10) ^ 2 * (3 / 100000) ^ 2 +
        20 * (13 / 10) * (3 / 100000) ^ 3 + 5 * (3 / 100000) ^ 4) * (3 / 100000) ≤ 1 / 10000 := by norm_num
    nlinarith [htri5, hr, hlin5, hconst2, bStar_sub_b0_le, l1Norm_nonneg (fun m => bStar m - b0Seq m)]
  linarith [htri1, htri2, h1, h2, h5_lip, bStar_sub_b0_le, y5_err]

lemma cStar_approx (i : Fin 5) :
    |cStar i - ((256 * getListI Ab0 i.val + getListI P0Ex i.val : Int) : ℝ) / ((256 * Db : ℕ) : ℝ)| ≤
      1 / 1000 := by
  have hP0 : bmul v4Seq y5Seq = ofU P0Ex (256 * Db) := bmul_ofU Av4 Ay5 (by decide) (by decide)
  have hci : cStar i = WStarSeq i.val / ((i.val : ℝ) + 1) := cf_evalB isL1_WStarSeq i.val
  have hW0i : (b0Seq i.val + bmul v4Seq y5Seq i.val) / ((i.val : ℝ) + 1) =
      ((256 * getListI Ab0 i.val + getListI P0Ex i.val : Int) : ℝ) / ((256 * Db : ℕ) : ℝ) := by
    rw [hP0]; dsimp only [b0Seq, ofU]
    have hi : ((i.val : ℝ) + 1) ≠ 0 := by positivity
    have hDb : (Db : ℝ) ≠ 0 := by dsimp only [Db]; norm_num
    push_cast; field_simp [hi, hDb]
  rw [hci, ← hW0i, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (i.val : ℝ) + 1)]
  have h1 := abs_le_l1Norm (isL1_sub isL1_WStarSeq
    (isL1_add (isL1_ofU Ab0 Db) (isL1_bmul (isL1_ofU Av4 256) (isL1_ofU Ay5 Db)))) i.val
  have h2 := WStar_sub_W0_le
  have hdiv : |WStarSeq i.val - (b0Seq i.val + bmul v4Seq y5Seq i.val)| / ((i.val : ℝ) + 1) ≤
      |WStarSeq i.val - (b0Seq i.val + bmul v4Seq y5Seq i.val)| :=
    div_le_self (abs_nonneg _) (by linarith)
  linarith

lemma cStar_ne_zero : cStar ≠ 0 := by
  intro h0
  have h00 : cStar 0 = 0 := congr_fun h0 0
  have ha := cStar_approx 0
  rw [h00, zero_sub, abs_neg] at ha
  simp only [Fin.val_zero] at ha
  have hge : ((256 * getListI Ab0 0 + getListI P0Ex 0 : Int) : ℝ) / ((256 * Db : ℕ) : ℝ) ≥ 7400000000000 / ((256 * Db : ℕ) : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ (by dsimp only [Db]; positivity)
    exact_mod_cast cert_c0_0_ge
  have hge' : (37 / 128 : ℝ) ≤ ((256 * getListI Ab0 0 + getListI P0Ex 0 : Int) : ℝ) / ((256 * Db : ℕ) : ℝ) :=
    le_trans (by dsimp only [Db]; norm_num) hge
  rw [abs_of_nonneg (by linarith)] at ha
  linarith

lemma cStar_norm_sq_lt : (∑ i : Fin 5, (cStar i) ^ 2) < (62 / 25 : ℝ) ^ 2 := by
  let c0 : Fin 5 → ℝ := fun i =>
    ((256 * getListI Ab0 i.val + getListI P0Ex i.val : Int) : ℝ) / ((256 * Db : ℕ) : ℝ)
  have hc0_sq : ∑ i : Fin 5, (c0 i) ^ 2 ≤ 1 := by
    have hsum : ∑ i : Fin 5, (c0 i) ^ 2 =
        (sumTree (fun i => let v := 256 * getListI Ab0 i + getListI P0Ex i; v * v) 0 5 : ℝ) /
        (((256 * Db : ℕ) : ℝ) ^ 2) := by
      rw [sumTree_eq_finset_sum _ 0 5 (by decide)]
      push_cast; rw [Finset.sum_div, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [c0]; simp only [zero_add, sq]; push_cast; ring
    rw [hsum]
    have hc : (sumTree (fun i => let v := 256 * getListI Ab0 i + getListI P0Ex i; v * v) 0 5 : ℝ) ≤
        (25600000000000 : ℝ) * (25600000000000 : ℝ) := by exact_mod_cast cert_c0_sq
    rw [div_le_one (by dsimp only [Db]; positivity)]
    dsimp only [Db] at hc ⊢; norm_num at hc ⊢; linarith
  have hstep : ∀ i : Fin 5, (cStar i) ^ 2 ≤ 2 * (c0 i) ^ 2 + 2 * (1 / 1000 : ℝ) ^ 2 := fun i => by
    have ha := cStar_approx i
    have hsq : (cStar i - c0 i) ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
    nlinarith [sq_nonneg (cStar i - 2 * c0 i)]
  have htot : ∑ i : Fin 5, (cStar i) ^ 2 ≤ 2 * (∑ i : Fin 5, (c0 i) ^ 2) + 10 * (1 / 1000 : ℝ) ^ 2 := by
    calc ∑ i : Fin 5, (cStar i) ^ 2
        ≤ ∑ i : Fin 5, (2 * (c0 i) ^ 2 + 2 * (1 / 1000 : ℝ) ^ 2) := Finset.sum_le_sum (fun i _ => hstep i)
      _ = 2 * (∑ i : Fin 5, (c0 i) ^ 2) + 10 * (1 / 1000 : ℝ) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; norm_num
  linarith [htot, hc0_sq, show (2 : ℝ) + 10 * (1 / 1000 : ℝ) ^ 2 < (62 / 25 : ℝ) ^ 2 by norm_num]

lemma checkCenterAll_sound : ∀ (k : ℕ) (ps qs : List Int),
    ps.length = qs.length →
    checkCenterAll k ps qs = true →
    ∀ j < ps.length,
      (((k + j + 1 : Int) * getListI Ab0 (k + j) * getListI qs j - getListI ps j * (Db : Int)).natAbs : Int) * 1000000 ≤
        (Db : Int) * getListI qs j := by
  intro k ps
  induction ps generalizing k with
  | nil => intro _ _ _ j hj; simp at hj
  | cons p ps ih =>
    intro qs hlen hchk j hj
    cases qs with
    | nil => simp at hlen
    | cons q qs =>
      dsimp only [checkCenterAll] at hchk
      rw [Bool.and_eq_true] at hchk
      cases j with
      | zero =>
        simpa [getListI] using hchk.1
      | succ j =>
        have h1 := ih (k + 1) qs (by simpa using hlen) hchk.2 j (by simpa using hj)
        have hrew : k + (j + 1) = k + 1 + j := by omega
        have hrew2 : ((k : Int) + ((j + 1 : ℕ) : Int) + 1) = ((k + 1 : ℕ) : Int) + (j : Int) + 1 := by omega
        rw [hrew, hrew2]
        simpa [getListI] using h1

set_option maxRecDepth 2048 in
lemma bStar_center_dist (center : List ℝ)
    (hlen : center.length = 128)
    (hcent : ∀ j : Fin 128, center[j.val]?.getD 0 =
      (getListI centerNum j.val : ℝ) / (getListI centerDen j.val : ℝ))
    (hden_pos : ∀ j : Fin 128, (0 : Int) < getListI centerDen j.val) :
    (∑' j : ℕ, |bStar j - center[j]?.getD 0|) ≤ 1 / 100 := by
  let cSeq : ℕ → ℝ := fun j => center[j]?.getD 0
  have hc_l1 : IsL1 cSeq := isL1_of_fin_supp 128 fun j hj => by
    dsimp only [cSeq]; rw [List.getElem?_eq_none (by omega)]; rfl
  have hlen_num : centerNum.length = 128 := by decide
  have hlen_eq : centerNum.length = centerDen.length := by decide
  have hb0_c : l1Norm (fun j => b0Seq j - cSeq j) ≤ 128 / 1000000 := by
    have hsupp : ∀ j, 128 ≤ j → b0Seq j - cSeq j = 0 := fun j hj => by
      dsimp only [b0Seq, cSeq]
      rw [ofU_eq_zero_of_ge Ab0 Db (by have : Ab0.length = 60 := (by decide); omega),
        List.getElem?_eq_none (by omega)]; simp
    rw [l1Norm_eq_finset_sum 128 hsupp, ← Fin.sum_univ_eq_sum_range]
    have hpt : ∀ j : Fin 128, |b0Seq j.val - cSeq j.val| ≤ 1 / 1000000 := fun j => by
      have hchk := checkCenterAll_sound 0 centerNum centerDen hlen_eq cert_center_all j.val
        (by rw [hlen_num]; exact j.isLt)
      simp only [zero_add] at hchk
      have hq_pos : (0 : ℝ) < (getListI centerDen j.val : ℝ) := by exact_mod_cast hden_pos j
      have hDb_pos : (0 : ℝ) < (Db : ℝ) := by dsimp only [Db]; norm_num
      dsimp only [b0Seq, ofU, cSeq]
      rw [hcent j]
      have heq : ((j.val : ℝ) + 1) * (getListI Ab0 j.val : ℝ) / (Db : ℝ) -
          (getListI centerNum j.val : ℝ) / (getListI centerDen j.val : ℝ) =
          (((j.val : ℝ) + 1) * (getListI Ab0 j.val : ℝ) * (getListI centerDen j.val : ℝ) -
            (getListI centerNum j.val : ℝ) * (Db : ℝ)) / ((Db : ℝ) * (getListI centerDen j.val : ℝ)) := by
        field_simp [hDb_pos.ne', hq_pos.ne']
      rw [heq, abs_div, abs_of_pos (mul_pos hDb_pos hq_pos), div_le_iff₀ (mul_pos hDb_pos hq_pos)]
      have hchkR := (Int.cast_le (R := ℝ)).mpr hchk
      push_cast at hchkR
      simp only [zero_add] at hchkR
      linarith
    calc ∑ j : Fin 128, |b0Seq j.val - cSeq j.val|
        ≤ ∑ _j : Fin 128, (1 / 1000000 : ℝ) := Finset.sum_le_sum (fun j _ => hpt j)
      _ = 128 / 1000000 := by simp; ring
  have hsplit : (fun j => bStar j - cSeq j) = fun j => (bStar j - b0Seq j) + (b0Seq j - cSeq j) := by
    ext j; ring
  change l1Norm (fun j => bStar j - cSeq j) ≤ 1 / 100
  rw [hsplit]
  have htri := l1Norm_add_le (isL1_sub isL1_bStar (isL1_ofU Ab0 Db)) (isL1_sub (isL1_ofU Ab0 Db) hc_l1)
  linarith [htri, bStar_sub_b0_le, hb0_c]

end Route255Cert
