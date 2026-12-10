import Mathlib
import Conjectures.Goldbach.KcOmegaSatheShift.Spec
import Conjectures.Goldbach.KcOmegaSatheShift.Prop1110W
import Conjectures.Goldbach.KcOmegaSatheShift.Prop1110A1
import Conjectures.Goldbach.KcOmegaSatheShift.Prop1110A2U
import Conjectures.Goldbach.KcOmegaSatheShift.Prop1110A2LAux
import Conjectures.Goldbach.KcOmegaSatheShift.Prop1110A2L
import Conjectures.Goldbach.KcOmegaSatheShift.TailTyp
import Conjectures.Goldbach.KcOmegaSatheShift.Euler
import Conjectures.Goldbach.KcOmegaWeightTail
import Conjectures.Goldbach.KcOmegaMertensSmooth
import Conjectures.Goldbach.KcOmegaBeyondPbClt.SliceMainPeakCore

/-!
# Main-peak slice lower bound (`slice_A2L`) and `WSlice` asymptotic (`slice_W_asymp`)

Proves Step 3 (`slice_A2L`) by combining the greedy-chain good-part lower bound,
the generic fibre estimate on `Xtop = ceil(2 x / P^h)`, the generalized weight-tail
and Mertens-smooth estimates for `b' = b * P`, and the square-marked tail bound.
Then removes the `log p` factor via `step6_core` to obtain `slice_W_asymp`.
-/

namespace KcBeyondPbClt.MainPeak

noncomputable section

open Finset Filter KcSatheShift KcSatheShift.KOA2U KcSatheShift.KOA2L KcSatheShift.KOA2LFull
  KcSatheShift.Tail
open scoped BigOperators Classical

/-! ### 1. Slice `M_lower` and `good_part` -/

lemma M_lower_slice (lam η : ℝ) {b : ℤ} (hb : b ≠ 0) (hbe : Even b) {x k h i : ℕ}
    (hh : 1 ≤ h) (hlam0 : 0 ≤ lam0Of x) (hP_lam0 : (Pb b : ℝ) ≤ Real.exp (lam0Of x))
    (E : Finset ℕ)
    (hE : ∀ e ∈ E, 1 ≤ e ∧ Pb b ^ h * e ≤ x + Int.natAbs b ∧ ¬ (Pb b ∣ e))
    (hw : ∀ e ∈ E, (∑ J ∈ chains k (BOf x),
      ∑ a ∈ (AJ (lam0Of x) (b * (Pb b : ℤ)) J).filter (fun a => a ∣ e),
        cStar false (lam0Of x) (b * (Pb b : ℤ)) (BOf x) k i J (e / a)) = 1) :
    (∑ e ∈ E, Sbe (b * (Pb b : ℤ)) e * (piLam lam η b x (Pb b ^ h * e) : ℝ)) ≤
      MSlice lam η b x k h i := by
  set P : ℕ := Pb b
  set b' : ℤ := b * (P : ℤ)
  set lam0 := lam0Of x
  set B := BOf x
  have hPpr := (Pb_spec hb).1
  have hPhpos : 0 < P ^ h := pow_pos hPpr.pos h
  have hT0 : ∀ J a d, 0 ≤ cSlice b lam0 B k h i J d * Sbe b (a * d) * (piLam lam η b x (a * d) : ℝ) :=
    fun J a d => mul_nonneg (mul_nonneg (cSlice_nonneg _ _ _ _ _ _ _ _) (Sbe_nonneg _ _))
      (Nat.cast_nonneg _)
  have step1 : ∀ J, ∀ a ∈ AJ lam0 b' J,
      (∑ e ∈ E.filter (fun e => a ∣ e),
        cStar false lam0 b' B k i J (e / a) * Sbe b' e * (piLam lam η b x (P ^ h * e) : ℝ)) ≤
      ∑ d ∈ Finset.Icc 1 (x + Int.natAbs b),
        cSlice b lam0 B k h i J d * Sbe b (a * d) * (piLam lam η b x (a * d) : ℝ) := by
    intro J a ha
    have ha1 : 1 ≤ a := AJ_pos ha
    let g : ℕ → ℕ := fun e => P ^ h * (e / a)
    have hrw : ∀ e ∈ E.filter (fun e => a ∣ e),
        cStar false lam0 b' B k i J (e / a) * Sbe b' e * (piLam lam η b x (P ^ h * e) : ℝ) =
        cSlice b lam0 B k h i J (g e) * Sbe b (a * g e) * (piLam lam η b x (a * g e) : ℝ) := by
      intro e he
      have he' := Finset.mem_filter.mp he
      have heE := hE e he'.1
      have hndvd_ea : ¬ (P ∣ e / a) := fun hP_ea =>
        heE.2.2 (hP_ea.trans (Nat.div_dvd_of_dvd he'.2))
      have hmul : a * g e = P ^ h * e := by
        show a * (P ^ h * (e / a)) = P ^ h * e
        calc a * (P ^ h * (e / a)) = P ^ h * (a * (e / a)) := by ring
          _ = P ^ h * e := by rw [Nat.mul_div_cancel' he'.2]
      rw [hmul, cSlice_mul_pow_eq hb hlam0 hP_lam0 B k h i J hndvd_ea,
        Sbe_mul_pow_eq hb hbe hh heE.2.2]
    rw [Finset.sum_congr rfl hrw]
    rw [← Finset.sum_image
      (f := fun d => cSlice b lam0 B k h i J d * Sbe b (a * d) * (piLam lam η b x (a * d) : ℝ))
      (g := g)]
    · apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro d hd
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
        have he' := Finset.mem_filter.mp he
        have heE := hE e he'.1
        rw [Finset.mem_Icc]
        have hea1 : 1 ≤ e / a := Nat.div_pos (Nat.le_of_dvd (by omega) he'.2) ha1
        have hle : P ^ h * (e / a) ≤ P ^ h * e := Nat.mul_le_mul_left _ (Nat.div_le_self _ _)
        exact ⟨Nat.mul_pos hPhpos hea1, hle.trans heE.2.1⟩
      · intro d _ _; exact hT0 J a d
    · intro u hu v hv huv
      have hu' := (Finset.mem_filter.mp hu).2
      have hv' := (Finset.mem_filter.mp hv).2
      have hdiv : u / a = v / a := Nat.eq_of_mul_eq_mul_left hPhpos huv
      rw [← Nat.mul_div_cancel' hu', ← Nat.mul_div_cancel' hv', hdiv]
  have hM : MSlice lam η b x k h i = ∑ J ∈ chains k B, ∑ a ∈ AJ lam0 b' J,
      ∑ d ∈ Finset.Icc 1 (x + Int.natAbs b),
        cSlice b lam0 B k h i J d * Sbe b (a * d) * (piLam lam η b x (a * d) : ℝ) := by
    unfold MSlice rhs118
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [AJ_eq_mul_Pb hb hlam0 hP_lam0 J]
  rw [hM]
  calc (∑ e ∈ E, Sbe b' e * (piLam lam η b x (P ^ h * e) : ℝ))
      = ∑ e ∈ E, ∑ J ∈ chains k B, ∑ a ∈ (AJ lam0 b' J).filter (fun a => a ∣ e),
          cStar false lam0 b' B k i J (e / a) * Sbe b' e * (piLam lam η b x (P ^ h * e) : ℝ) := by
        refine Finset.sum_congr rfl fun e he => ?_
        rw [← one_mul (Sbe b' e * (piLam lam η b x (P ^ h * e) : ℝ)), ← hw e he, Finset.sum_mul]
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => by ring
    _ = ∑ J ∈ chains k B, ∑ a ∈ AJ lam0 b' J, ∑ e ∈ E.filter (fun e => a ∣ e),
          cStar false lam0 b' B k i J (e / a) * Sbe b' e * (piLam lam η b x (P ^ h * e) : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun J _ => ?_
        simp only [Finset.sum_filter]
        rw [Finset.sum_comm]
    _ ≤ _ := Finset.sum_le_sum fun J _ => Finset.sum_le_sum fun a ha => step1 J a ha

lemma Pplus_mul_pow_le {P h d q : ℕ} (hP : P.Prime) (hd : d ≠ 0)
    (hPq : P ≤ q) (hdq : Pplus d ≤ q) :
    Pplus (P ^ h * d) ≤ q := by
  have hPh0 : P ^ h ≠ 0 := pow_ne_zero h hP.ne_zero
  unfold Pplus
  split_ifs with hne
  · rw [Finset.max'_le_iff]
    intro p hp
    rw [Nat.primeFactors_mul hPh0 hd, Finset.mem_union] at hp
    rcases hp with h1 | h2
    · by_cases hh : h = 0
      · subst hh; simp at h1
      · rw [Nat.primeFactors_pow P hh, hP.primeFactors, Finset.mem_singleton] at h1
        omega
    · exact (le_Pplus d p h2).trans hdq
  · have h1 : 1 ≤ q := le_trans hP.one_lt.le hPq
    omega

lemma good_part_slice (lam η : ℝ) {b : ℤ} (hb : b ≠ 0) (hbe : Even b) {x k h i : ℕ}
    (hh : 1 ≤ h) (hi : 1 ≤ i) (hk : 1 ≤ k) (h4kB : 4 * k ≤ BOf x) (hlam0 : 1 ≤ lam0Of x)
    (hP_lam0 : (Pb b : ℝ) ≤ Real.exp (lam0Of x)) (hP_xlam : (Pb b : ℝ) < (x : ℝ) ^ lam)
    (hxlam : 4 ≤ (x : ℝ) ^ lam) :
    (∑ m ∈ sliceMset η b x h i,
        if GoodA lam (lam0Of x) (b * (Pb b : ℤ)) (BOf x) k x m then Sbe (b * (Pb b : ℤ)) m else 0) ≤
      MSlice lam η b x k h i +
        2 * ((x : ℝ) ^ lam)⁻¹ * ∑ m ∈ sliceMset η b x h i, Sbe (b * (Pb b : ℤ)) (m / Pplus m) := by
  set P : ℕ := Pb b
  set b' : ℤ := b * (P : ℤ)
  have hb' : b' ≠ 0 := mul_Pb_ne_zero hb
  have hPpr := (Pb_spec hb).1
  have hPhpos : 0 < P ^ h := pow_pos hPpr.pos h
  set lam0 := lam0Of x
  set B := BOf x
  set e : ℕ → ℕ := fun m => m / Pplus m with he
  set S := sliceMset η b x h i with hSdef
  set T' := S.filter (fun m => GoodA lam lam0 b' B k x m ∧ Sbe b' m ≠ 0) with hT'
  have hxpos : (0 : ℝ) < (x : ℝ) ^ lam := by linarith
  have hi2 : 2 ≤ i + 1 := by omega
  have hb_ge : -(Int.natAbs b : ℝ) ≤ (b : ℝ) := by
    have := neg_abs_le (b : ℝ)
    rwa [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at this
  have hmemS : ∀ m ∈ S, m ≤ x + Int.natAbs b ∧
      η * (x : ℝ) ≤ ((P ^ h * m : ℕ) : ℝ) + (b : ℝ) ∧
      ((P ^ h * m : ℕ) : ℝ) + (b : ℝ) ≤ (x : ℝ) ∧
      ArithmeticFunction.cardFactors m = i + 1 := by
    intro m hm
    have h1 := Finset.mem_filter.mp hm
    exact ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp h1.1), h1.2⟩
  have hPhm_le : ∀ m ∈ S, P ^ h * m ≤ x + Int.natAbs b := by
    intro m hm
    have hS := hmemS m hm
    have hS2 : (P : ℝ) ^ h * (m : ℝ) + (b : ℝ) ≤ (x : ℝ) := by
      simpa only [Nat.cast_mul, Nat.cast_pow] using hS.2.2.1
    have h1 : ((P ^ h * m : ℕ) : ℝ) ≤ ((x + Int.natAbs b : ℕ) : ℝ) := by
      push_cast; linarith only [hS2, hb_ge]
    exact_mod_cast h1
  have hpt : ∀ m ∈ T', Sbe b' m ≤ Sbe b' (e m) + 2 * ((x : ℝ) ^ lam)⁻¹ * Sbe b' (e m) := by
    intro m hm
    have hm' := Finset.mem_filter.mp hm
    obtain ⟨hq, hmul, he1, -, -, hq2⟩ := decomp m (i + 1) hi2 (hmemS m hm'.1).2.2.2
    have h1 := rSel_mul_le false b' (e m) (Pplus m) (by simp only [he]; omega) hq hq2
    unfold rSel at h1
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
    rw [show e m * Pplus m = m from hmul] at h1
    have hgt : (x : ℝ) ^ lam < (Pplus m : ℝ) := hm'.2.1.1
    have hq4 : 4 ≤ Pplus m := by
      have : (4 : ℝ) < (Pplus m : ℝ) := by linarith
      exact_mod_cast this.le
    have h2 := facQ_le hq4
    have h3 : 2 / (Pplus m : ℝ) ≤ 2 * ((x : ℝ) ^ lam)⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hxpos hgt.le) (by norm_num)
    have h5 := Sbe_nonneg b' (e m)
    calc Sbe b' m ≤ facQ (Pplus m) * Sbe b' (e m) := h1
      _ ≤ (1 + 2 * ((x : ℝ) ^ lam)⁻¹) * Sbe b' (e m) :=
          mul_le_mul_of_nonneg_right (by linarith) h5
      _ = _ := by ring
  set E := T'.image e with hE
  have hsuit : ∀ d ∈ E, (1 ≤ d ∧ P ^ h * d ≤ x + Int.natAbs b ∧ ¬ (P ∣ d)) ∧
      (∑ J ∈ chains k B, ∑ a ∈ (AJ lam0 b' J).filter (fun a => a ∣ d),
        cStar false lam0 b' B k i J (d / a)) = 1 := by
    intro d hd
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hd
    have hm' := Finset.mem_filter.mp hm
    have hS := hmemS m hm'.1
    obtain ⟨hq, hmul, he1, hΩe, -, -⟩ := decomp m (i + 1) hi2 hS.2.2.2
    have hΩe' : ArithmeticFunction.cardFactors (e m) = i := by simp only [he]; omega
    have hcop_m : Nat.Coprime m (Int.natAbs b') := by
      by_contra hnc
      apply hm'.2.2
      unfold Sbe
      rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h' => hnc h'.1))]
    have hcope : Nat.Coprime (e m) (Int.natAbs b') :=
      Nat.Coprime.coprime_dvd_left ⟨Pplus m, hmul.symm⟩ hcop_m
    have hndvd_P : ¬ (P ∣ e m) := by
      have hcop_P : Nat.Coprime (e m) P := by
        rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.coprime_mul_iff_right] at hcope
        exact hcope.2
      exact hPpr.coprime_iff_not_dvd.mp hcop_P.symm
    have hPhd_le : P ^ h * e m ≤ x + Int.natAbs b :=
      (Nat.mul_le_mul_left _ (Nat.div_le_self _ _)).trans (hPhm_le m hm'.1)
    refine ⟨⟨he1, hPhd_le, hndvd_P⟩, ?_⟩
    have hgood := hm'.2.1
    have hns : ∀ p : ℕ, (∃ t, 1 ≤ t ∧ t ≤ B ∧ p ∈ markP lam0 b' t) → ¬ (p ^ 2 ∣ e m) := by
      intro p ⟨t, ht1, htB, hpt'⟩ hp2
      exact hgood.2.2 ⟨t, ht1, htB, p, hpt', hp2⟩
    exact w_eq_one false lam0 hlam0 b' hb' B k i (e m) hk h4kB he1 hΩe' hcope
      (fun h => by cases h) hns hgood.2.1
  have hML := M_lower_slice lam η hb hbe hh (by linarith) hP_lam0 E
    (fun d hd => (hsuit d hd).1) (fun d hd => (hsuit d hd).2)
  have hfib : ∀ d ∈ E, (((T'.filter (fun m => e m = d)).card : ℝ)) ≤
      (piLam lam η b x (P ^ h * d) : ℝ) := by
    intro d hd
    have : (T'.filter (fun m => e m = d)).card ≤ piLam lam η b x (P ^ h * d) := by
      unfold piLam
      apply Finset.card_le_card_of_injOn Pplus
      · intro m hm
        have hm' := Finset.mem_filter.mp (Finset.mem_coe.mp hm)
        have hm'' := Finset.mem_filter.mp hm'.1
        have hS := hmemS m hm''.1
        obtain ⟨hq, hmul, he1, -, hPe, -⟩ := decomp m (i + 1) hi2 hS.2.2.2
        have hdm : d * Pplus m = m := by rw [← hm'.2]; exact hmul
        have hPn : Pplus m ≤ m := by
          have hd1 : 0 < d := by rw [← hm'.2]; exact he1
          calc Pplus m ≤ d * Pplus m := Nat.le_mul_of_pos_left _ hd1
            _ = m := hdm
        have hPq : P ≤ Pplus m := by
          have : (P : ℝ) < (Pplus m : ℝ) := lt_trans hP_xlam hm''.2.1.1
          exact_mod_cast this.le
        have hd0 : d ≠ 0 := by rw [← hm'.2]; exact Nat.pos_iff_ne_zero.mp he1
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
        refine ⟨by have := hS.1; omega, hq, ?_, ?_, hm''.2.1.1, ?_⟩
        · rw [mul_assoc, hdm]; exact hS.2.1
        · rw [mul_assoc, hdm]; exact hS.2.2.1
        · exact Pplus_mul_pow_le hPpr hd0 hPq (by rw [← hm'.2]; exact hPe)
      · intro u hu v hv huv
        have hu' := Finset.mem_filter.mp (Finset.mem_coe.mp hu)
        have hv' := Finset.mem_filter.mp (Finset.mem_coe.mp hv)
        obtain ⟨-, hmu, -, -, -, -⟩ := decomp u (i + 1) hi2 (hmemS u (Finset.mem_filter.mp hu'.1).1).2.2.2
        obtain ⟨-, hmv, -, -, -, -⟩ := decomp v (i + 1) hi2 (hmemS v (Finset.mem_filter.mp hv'.1).1).2.2.2
        have eu : e u = d := hu'.2
        have ev : e v = d := hv'.2
        rw [← hmu, ← hmv]
        simp only [he] at eu ev ⊢
        rw [eu, ev, huv]
    exact_mod_cast this
  have hsplitT : (∑ m ∈ S, if GoodA lam lam0 b' B k x m then Sbe b' m else 0) =
      ∑ m ∈ T', Sbe b' m := by
    rw [hT', Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases h1 : GoodA lam lam0 b' B k x m
    · by_cases h2 : Sbe b' m = 0 <;> simp [h1, h2]
    · simp [h1]
  rw [hsplitT]
  calc (∑ m ∈ T', Sbe b' m)
      ≤ ∑ m ∈ T', (Sbe b' (e m) + 2 * ((x : ℝ) ^ lam)⁻¹ * Sbe b' (e m)) := Finset.sum_le_sum hpt
    _ = (∑ m ∈ T', Sbe b' (e m)) + 2 * ((x : ℝ) ^ lam)⁻¹ * ∑ m ∈ T', Sbe b' (e m) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ MSlice lam η b x k h i + 2 * ((x : ℝ) ^ lam)⁻¹ * ∑ m ∈ S, Sbe b' (e m) := by
        apply add_le_add
        · calc (∑ m ∈ T', Sbe b' (e m))
              = ∑ d ∈ E, ∑ m ∈ T'.filter (fun m => e m = d), Sbe b' (e m) :=
                (Finset.sum_fiberwise_of_maps_to (fun m hm => Finset.mem_image_of_mem e hm) _).symm
            _ = ∑ d ∈ E, ((T'.filter (fun m => e m = d)).card : ℝ) * Sbe b' d := by
                refine Finset.sum_congr rfl fun d _ => ?_
                rw [Finset.sum_congr rfl (fun m hm => by rw [(Finset.mem_filter.mp hm).2]),
                  Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ d ∈ E, Sbe b' d * (piLam lam η b x (P ^ h * d) : ℝ) := by
                refine Finset.sum_le_sum fun d hd => ?_
                rw [mul_comm]
                exact mul_le_mul_of_nonneg_left (hfib d hd) (Sbe_nonneg b' d)
            _ ≤ MSlice lam η b x k h i := hML
        · exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun m _ _ => Sbe_nonneg b' (e m))) (by positivity)

/-! ### 2. Generalized `ysum_bounds_gen` for `b' = b * P` and `Xtop ∈ [x^(1/2), 3 x]` -/

lemma ysum_bounds_gen (b : ℤ) (hb : b ≠ 0) (hbe : Even b) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ γR : ℝ, 0 < γR ∧ ∃ x₀ : ℕ,
    ∀ x : ℕ, x₀ ≤ x →
    ∀ Xtop : ℕ, (x : ℝ) ^ (1 / 2 : ℝ) ≤ (Xtop : ℝ) → (Xtop : ℝ) ≤ 3 * (x : ℝ) →
    ∀ i : ℕ, 1 ≤ i → (i : ℝ) ≤ R_of b * Real.log (Real.log (x : ℝ)) →
      (∀ u0 : ℝ, 2 ≤ u0 → u0 ≤ Real.log (x : ℝ) ^ ((1 : ℝ) / 2) →
        Ysum false (b * (Pb b : ℤ)) Xtop i (fun _ => True) u0 ≤ K * u0 * Real.exp (-u0) *
          (Sb (b * (Pb b : ℤ)) * (mb (b * (Pb b : ℤ)) x ^ i / (Nat.factorial i : ℝ)))) ∧
      (∀ γ : ℝ, 0 < γ → γ ≤ γR → ∀ V : Finset ℕ,
        (∀ p ∈ V, p.Prime ∧ Odd p ∧ (p : ℝ) ≤ (x : ℝ) ∧ ¬ ((p : ℤ) ∣ b * (Pb b : ℤ))) →
        γ * (mb (b * (Pb b : ℤ)) x + 2) ≤ ∑ p ∈ V, tpb (b * (Pb b : ℤ)) p →
        ∀ u0 : ℝ, 2 ≤ u0 → u0 ≤ Real.log (x : ℝ) ^ ((1 : ℝ) / 2) →
        Ysum false (b * (Pb b : ℤ)) Xtop i (fun d => ∀ p ∈ V, ¬ p ∣ d) 1 ≤
          K * u0 * (Real.exp (-γ * (i : ℝ)) + Real.exp (-u0)) *
            (Sb (b * (Pb b : ℤ)) * (mb (b * (Pb b : ℤ)) x ^ i / (Nat.factorial i : ℝ)))) := by
  set P : ℕ := Pb b
  set b' : ℤ := b * (P : ℤ)
  have hb' : b' ≠ 0 := mul_Pb_ne_zero hb
  have hbe' : Even b' := mul_Pb_even hbe
  set R : ℝ := R_of b with hRdef
  have hR : 0 < R := R_of_pos b
  have hRC : RCond false b' R := RCond_mul_Pb hb hbe
  have hpR := lt_pR R
  set R' : ℝ := (R + (pR R : ℝ)) / 2 with hR'def
  have hRR' : R < R' := by linarith
  have hR'0 : 0 < R' := by linarith
  obtain ⟨K4, hK4, x0, hW⟩ := Conjectures.Goldbach.KcOmegaWeightTail R' hR'0
  obtain ⟨K3, hK3, x3, hM⟩ := Conjectures.Goldbach.KcOmegaMertensSmooth R' hR'0
  have hpR' := lt_pR R'
  set Rp' : ℝ := (R' + (pR R' : ℝ)) / 2 with hRp'def
  have hRp' : R' < Rp' := by linarith
  set γR : ℝ := min (1 / 2) (1 - R' / Rp') with hγRdef
  have hγR : 0 < γR := lt_min (by norm_num) (by
    have : R' / Rp' < 1 := (div_lt_one (by linarith)).mpr hRp'
    linarith)
  set τ : ℝ := 1 - R / R' with hτdef
  have hτ0 : 0 < τ := by
    have : R / R' < 1 := (div_lt_one hR'0).mpr hRR'
    linarith
  obtain ⟨x1, hx1⟩ := sb_small b' τ hτ0
  have htx : Tendsto (fun x : ℕ => (x : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨x2, hx2⟩ := eventually_atTop.mp
    (htx.eventually (eventually_ge_atTop (max (max 1 (Int.natAbs b' : ℝ)) (max x0 x3))))
  refine ⟨K3 + K4, by linarith, γR, hγR, max x1 x2, ?_⟩
  intro x hx Xtop hXlo hXhi i hi1 hiR
  obtain ⟨hL21, hsτ⟩ := hx1 x (le_trans (le_max_left _ _) hx)
  have hxx : max (max 1 (Int.natAbs b' : ℝ)) (max x0 x3) ≤ (x : ℝ) :=
    hx2 x (le_trans (le_max_right _ _) hx)
  have hx1r : (1 : ℝ) ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hxx
  have hbx : (Int.natAbs b' : ℝ) ≤ (x : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hxx
  have hx0' : x0 ≤ (x : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxx
  have hx3' : x3 ≤ (x : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hxx
  have hx1' : 1 ≤ x := by exact_mod_cast hx1r
  have hmb : mb b' x = Real.log (Real.log (x : ℝ)) - KcSatheShift.sb b' := rfl
  have hrm : (i : ℝ) ≤ R' * mb b' x := by
    rw [hmb]
    have h1 : R' * ((1 - τ) * Real.log (Real.log (x : ℝ))) ≤
        R' * (Real.log (Real.log (x : ℝ)) - KcSatheShift.sb b') :=
      mul_le_mul_of_nonneg_left (by linarith) hR'0.le
    have h2 : R' * ((1 - τ) * Real.log (Real.log (x : ℝ))) = R * Real.log (Real.log (x : ℝ)) := by
      rw [hτdef]; field_simp; ring
    linarith
  have hdivR' : ∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ R' → (p : ℤ) ∣ b' := RCond_dvd_mid hRC
  have hS0 := Sb_nonneg b'
  have hm0 : 0 ≤ mb b' x := by
    have hτ1 : τ < 1 := by rw [hτdef]; have := div_pos hR hR'0; linarith
    rw [hmb]; nlinarith
  have hT0 : 0 ≤ mb b' x ^ i / (Nat.factorial i : ℝ) := by positivity
  have hY1 : ∀ u0 : ℝ, 2 ≤ u0 → u0 ≤ Real.log (x : ℝ) ^ ((1 : ℝ) / 2) →
      YlS false b' Xtop i (fun _ => True) u0 ≤
        K4 * u0 * Real.exp (-u0) * (mb b' x ^ i / (Nat.factorial i : ℝ)) := by
    intro u0 hu2 hu
    obtain ⟨_, hW2⟩ := hW (x : ℝ) hx0' b' hb' hbx i hrm (Xtop : ℝ) u0
      hXlo hXhi hu2 hu (fun _ => True) 1 (Or.inl rfl)
    simp only [Nat.floor_natCast, pow_one, hbe', ↓reduceIte, add_zero] at hW2
    simpa only [YlS, wF, wT, mb, KcSatheShift.sb, Bool.false_eq_true, ↓reduceIte] using (hW2 hdivR').1
  have hY2 : ∀ (S : ℕ → Prop) (u0 : ℝ), 2 ≤ u0 → u0 ≤ Real.log (x : ℝ) ^ ((1 : ℝ) / 2) →
      YlS false b' Xtop i S 1 ≤ u0 * MxS false b' x i S +
        K4 * u0 * Real.exp (-u0) * (mb b' x ^ i / (Nat.factorial i : ℝ)) := by
    intro S u0 hu2 hu
    obtain ⟨_, hW2⟩ := hW (x : ℝ) hx0' b' hb' hbx i hrm (Xtop : ℝ) u0
      hXlo hXhi hu2 hu S 1 (Or.inl rfl)
    simp only [Nat.floor_natCast, pow_one, hbe', ↓reduceIte, add_zero] at hW2
    simpa only [YlS, MxS, wF, wT, mb, KcSatheShift.sb, Bool.false_eq_true, ↓reduceIte] using
      (hW2 hdivR').2
  have hM3 : ∀ γ : ℝ, 0 < γ → γ ≤ γR → ∀ V : Finset ℕ,
      (∀ p ∈ V, p.Prime ∧ Odd p ∧ (p : ℝ) ≤ (x : ℝ) ∧ ¬ ((p : ℤ) ∣ b')) →
      γ * (mb b' x + 2) ≤ ∑ p ∈ V, tpb b' p →
      MrD3 false b' x i V ≤ K3 * Real.exp (-γ * (i : ℝ)) *
        (mb b' x ^ i / (Nat.factorial i : ℝ)) := by
    intro γ hγ hγR' V hV hsum
    obtain ⟨_, _, _, hd⟩ := hM (x : ℝ) hx3' b' hb' hbx i hrm
    simp only [hbe', ↓reduceIte, add_zero] at hd
    simpa only [MrD3, wF, wT, mb, KcSatheShift.sb, tpb, Bool.false_eq_true, ↓reduceIte] using
      (hd hdivR').2.2 γ hγ (hγR'.trans (min_le_right _ _)) V hV hsum
  refine ⟨?_, ?_⟩
  · intro u0 hu2 hu
    rw [Ysum_eq false b' Xtop i hi1]
    have h := hY1 u0 hu2 hu
    have h2 := mul_le_mul_of_nonneg_left h hS0
    have h3 : Sb b' * (K4 * u0 * Real.exp (-u0) * (mb b' x ^ i / (Nat.factorial i : ℝ))) ≤
        (K3 + K4) * u0 * Real.exp (-u0) * (Sb b' * (mb b' x ^ i / (Nat.factorial i : ℝ))) := by
      have e1 : Sb b' * (K4 * u0 * Real.exp (-u0) * (mb b' x ^ i / (Nat.factorial i : ℝ))) =
          K4 * (u0 * Real.exp (-u0) * (Sb b' * (mb b' x ^ i / (Nat.factorial i : ℝ)))) := by ring
      have e2 : (K3 + K4) * u0 * Real.exp (-u0) * (Sb b' * (mb b' x ^ i / (Nat.factorial i : ℝ))) =
          (K3 + K4) * (u0 * Real.exp (-u0) * (Sb b' * (mb b' x ^ i / (Nat.factorial i : ℝ)))) := by
        ring
      rw [e1, e2]
      have hu0 : 0 ≤ u0 := by linarith only [hu2]
      exact mul_le_mul_of_nonneg_right (by linarith only [hK3]) (by positivity)
    linarith
  · intro γ hγ hγR' V hV hsum u0 hu2 hu
    rw [Ysum_eq false b' Xtop i hi1]
    have h1 := hY2 (fun d => ∀ p ∈ V, ¬ p ∣ d) u0 hu2 hu
    have h2 := Mx_le false b' x i hx1' V
    have h3 := hM3 γ hγ hγR' V hV hsum
    set T := mb b' x ^ i / (Nat.factorial i : ℝ) with hT
    have hu0 : 0 ≤ u0 := by linarith
    have h4 : YlS false b' Xtop i (fun d => ∀ p ∈ V, ¬ p ∣ d) 1 ≤
        u0 * (K3 * Real.exp (-γ * (i : ℝ)) * T) + K4 * u0 * Real.exp (-u0) * T := by
      have := mul_le_mul_of_nonneg_left (h2.trans h3) hu0
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 hS0
    have hX : 0 ≤ u0 * (Sb b' * T) := by positivity
    have he1 : 0 ≤ Real.exp (-γ * (i : ℝ)) := (Real.exp_pos _).le
    have he2 : 0 ≤ Real.exp (-u0) := (Real.exp_pos _).le
    have e1 : Sb b' * (u0 * (K3 * Real.exp (-γ * (i : ℝ)) * T) + K4 * u0 * Real.exp (-u0) * T) =
        K3 * Real.exp (-γ * (i : ℝ)) * (u0 * (Sb b' * T)) +
          K4 * Real.exp (-u0) * (u0 * (Sb b' * T)) := by ring
    have e2 : (K3 + K4) * u0 * (Real.exp (-γ * (i : ℝ)) + Real.exp (-u0)) * (Sb b' * T) =
        (K3 + K4) * Real.exp (-γ * (i : ℝ)) * (u0 * (Sb b' * T)) +
          (K3 + K4) * Real.exp (-u0) * (u0 * (Sb b' * T)) := by ring
    have h6 : K3 * Real.exp (-γ * (i : ℝ)) * (u0 * (Sb b' * T)) ≤
        (K3 + K4) * Real.exp (-γ * (i : ℝ)) * (u0 * (Sb b' * T)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) he1) hX
    have h7 : K4 * Real.exp (-u0) * (u0 * (Sb b' * T)) ≤
        (K3 + K4) * Real.exp (-u0) * (u0 * (Sb b' * T)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) he2) hX
    rw [e1] at h5
    rw [e2]
    linarith

/-! ### 3. Step 3 (`slice_A2L`): lower bound for `MSlice` -/

lemma vfun_slice_ge_one {Xtop m i : ℕ} (hi : 1 ≤ i) (hm : m ≤ Xtop)
    (hΩ : ArithmeticFunction.cardFactors m = i + 1) :
    1 ≤ vfun Xtop (m / Pplus m) := by
  obtain ⟨hq, hmul, he1, -, -, -⟩ := decomp m (i + 1) (by omega) hΩ
  have he1R : (1 : ℝ) ≤ ((m / Pplus m : ℕ) : ℝ) := by exact_mod_cast he1
  have hq2 : (2 : ℝ) ≤ (Pplus m : ℝ) := by exact_mod_cast hq.two_le
  have hmulR : ((m / Pplus m : ℕ) : ℝ) * (Pplus m : ℝ) = (m : ℝ) := by exact_mod_cast hmul
  have hmX : (m : ℝ) ≤ (Xtop : ℝ) := by exact_mod_cast hm
  have h2 : (2 : ℝ) ≤ (Xtop : ℝ) / ((m / Pplus m : ℕ) : ℝ) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  have hpos : 0 < Real.log ((Xtop : ℝ) / ((m / Pplus m : ℕ) : ℝ)) := Real.log_pos (by linarith)
  unfold vfun
  rw [le_div_iff₀ hpos, one_mul]
  apply Real.log_le_log (by linarith)
  exact div_le_self (by positivity) he1R

lemma vfun_slice_ge_small {lam η : ℝ} (hlam : 0 < lam) (hη : 0 < η) {b : ℤ} (hb : b ≠ 0)
    {x h i Xtop m : ℕ} (hi : 1 ≤ i) (hm : m ∈ sliceMset η b x h i)
    (hmX : m ≤ Xtop) (hXhi : (Xtop : ℝ) ≤ 3 * ((x : ℝ) / (Pb b : ℝ) ^ h))
    (hXlog : (3 / 4 : ℝ) * Real.log (x : ℝ) ≤ Real.log (Xtop : ℝ))
    (hbη : 2 * (Int.natAbs b : ℝ) ≤ η * (x : ℝ))
    (hLeta : Real.log (6 / η) ≤ (lam / 2) * Real.log (x : ℝ))
    (hq : ¬ ((x : ℝ) ^ lam < (Pplus m : ℝ))) :
    1 / (3 * lam) ≤ vfun Xtop (m / Pplus m) := by
  set P : ℕ := Pb b
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (Pb_spec hb).1.pos
  have hPhpos : (0 : ℝ) < (P : ℝ) ^ h := pow_pos hPpos h
  have hS := (Finset.mem_filter.mp hm).2
  obtain ⟨hq', hmul, he1, -, -, -⟩ := decomp m (i + 1) (by omega) hS.2.2
  set e : ℝ := ((m / Pplus m : ℕ) : ℝ)
  have he1R : (1 : ℝ) ≤ e := Nat.one_le_cast.mpr he1
  have he0 : (0 : ℝ) < e := by linarith
  have hmulR : e * (Pplus m : ℝ) = (m : ℝ) := by
    show ((m / Pplus m : ℕ) : ℝ) * (Pplus m : ℝ) = (m : ℝ)
    exact_mod_cast hmul
  have hb_le : (b : ℝ) ≤ (Int.natAbs b : ℝ) := by
    have := le_abs_self (b : ℝ)
    rwa [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at this
  have hPhm_lo : η * (x : ℝ) / 2 ≤ (P : ℝ) ^ h * (m : ℝ) := by
    have h1 : η * (x : ℝ) ≤ (P : ℝ) ^ h * (m : ℝ) + (b : ℝ) := by
      simpa only [Nat.cast_mul, Nat.cast_pow] using hS.1
    linarith
  have hm_lo : (η / 2) * ((x : ℝ) / (P : ℝ) ^ h) ≤ (m : ℝ) := by
    rw [show (η / 2) * ((x : ℝ) / (P : ℝ) ^ h) = (η * (x : ℝ) / 2) / (P : ℝ) ^ h by ring,
      div_le_iff₀ hPhpos]
    linarith
  have hq2 : (2 : ℝ) ≤ (Pplus m : ℝ) := by exact_mod_cast hq'.two_le
  have hqle : (Pplus m : ℝ) ≤ (x : ℝ) ^ lam := not_lt.mp hq
  have hxpos : (0 : ℝ) < (x : ℝ) := by
    have hbpos : (0 : ℝ) < (Int.natAbs b : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hb
    nlinarith only [hbη, hbpos, hη]
  have hXe2 : (2 : ℝ) ≤ (Xtop : ℝ) / e := by
    rw [le_div_iff₀ he0]
    have hmX' : (m : ℝ) ≤ (Xtop : ℝ) := by exact_mod_cast hmX
    nlinarith
  have hpos : 0 < Real.log ((Xtop : ℝ) / e) := Real.log_pos (by linarith)
  have hXe : (Xtop : ℝ) / e ≤ (6 / η) * (x : ℝ) ^ lam := by
    rw [div_le_iff₀ he0]
    have hxP_pos : 0 < (x : ℝ) / (P : ℝ) ^ h := div_pos hxpos hPhpos
    calc (Xtop : ℝ) ≤ 3 * ((x : ℝ) / (P : ℝ) ^ h) := hXhi
      _ = (6 / η) * ((η / 2) * ((x : ℝ) / (P : ℝ) ^ h)) := by field_simp; ring
      _ ≤ (6 / η) * (m : ℝ) := mul_le_mul_of_nonneg_left hm_lo (by positivity)
      _ = (6 / η) * (e * (Pplus m : ℝ)) := by rw [hmulR]
      _ ≤ (6 / η) * (e * (x : ℝ) ^ lam) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqle he0.le) (by positivity)
      _ = (6 / η) * (x : ℝ) ^ lam * e := by ring
  have hlog_le : Real.log ((Xtop : ℝ) / e) ≤ (3 / 2) * lam * Real.log (x : ℝ) := by
    have h1 := Real.log_le_log (by linarith) hXe
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hxpos] at h1
    linarith
  have hL0 : 0 ≤ Real.log (x : ℝ) := Real.log_natCast_nonneg x
  unfold vfun
  rw [div_le_div_iff₀ (by positivity) hpos]
  nlinarith

lemma flawed_bound_slice (b : ℤ) (hb : b ≠ 0) (_hbe : Even b) (Hc : ℝ) (hHc : 0 ≤ Hc)
    (η : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
    ∀ h i : ℕ, InSliceBox b Hc x h i →
      (∑ m ∈ sliceMset η b x h i,
        if ∃ t : ℕ, 1 ≤ t ∧ t ≤ BOf x ∧ ∃ p ∈ markP (lam0Of x) (b * (Pb b : ℤ)) t,
          p ^ 2 ∣ m / Pplus m
        then Sbe (b * (Pb b : ℤ)) m else 0) ≤
        ε * (HL (b * (Pb b : ℤ)) x i / (Pb b : ℝ) ^ h) := by
  set P : ℕ := Pb b
  set b' : ℤ := b * (P : ℤ)
  have hP1 : 1 ≤ P := (Pb_spec hb).1.one_le
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP1
  set R : ℝ := R_of b
  have hR : 0 < R := R_of_pos b
  set κ : ℝ := R * Real.log (2 * R + 1) with hκ
  have hκ0 : 0 ≤ κ := mul_nonneg hR.le (Real.log_nonneg (by linarith))
  obtain ⟨x1, hx1⟩ := sb_small b' (1 / 2) (by norm_num)
  obtain ⟨x2, hx2⟩ := rho_le_log
  obtain ⟨x3, hx3⟩ := ev_exp_lam0_ge (κ + 2) (6 / ε) (by positivity) (by positivity)
  obtain ⟨x4, hx4⟩ := ev_Ph_le_rpow P hP1 Hc 1 hHc one_pos
  have hlog_le_x : ∃ x5 : ℕ, ∀ x : ℕ, x5 ≤ x → Real.log (x : ℝ) ≤ (x : ℝ) := by
    refine ⟨1, fun x hx => ?_⟩
    have hx0 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
    linarith [Real.log_le_sub_one_of_pos hx0]
  obtain ⟨x5, hx5⟩ := hlog_le_x
  refine ⟨max (max (max x1 x2) (max x3 x4)) (max x5 (max (Int.natAbs b) 1)), ?_⟩
  intro x hx h i hbox
  have hx1' : x1 ≤ x := by omega
  have hx2' : x2 ≤ x := by omega
  have hx3' : x3 ≤ x := by omega
  have hx4' : x4 ≤ x := by omega
  have hx5' : x5 ≤ x := by omega
  have hbx : Int.natAbs b ≤ x := by omega
  have hxone : 1 ≤ x := by omega
  obtain ⟨hL2one, hsb⟩ := hx1 x hx1'
  obtain ⟨hL1, hlam04, hexp_ge⟩ := hx3 x hx3'
  obtain ⟨_, hPh_fn⟩ := hx4 x hx4'
  have hL0 : 0 < Real.log (x : ℝ) := by linarith
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hxone
  have hPhpos : (0 : ℝ) < (P : ℝ) ^ h := pow_pos hPpos h
  have hPhL : (P : ℝ) ^ h ≤ Real.log (x : ℝ) := by
    have h1 := hPh_fn h hbox.2.2.1; rwa [Real.rpow_one] at h1
  have hPh_le_x : (P : ℝ) ^ h ≤ (x : ℝ) := hPhL.trans (hx5 x hx5')
  have hm : Real.log (Real.log (x : ℝ)) / 2 ≤ mb b' x := by unfold mb; linarith
  have hHL := HL_lower b' R hR x i hL0 hL2one hbox.2.1 hbox.2.2.2.2 hm
  have hS0 := Sb_nonneg b'
  set Xtop : ℕ := Nat.floor (2 * (x : ℝ) / (P : ℝ) ^ h) + 1 with hXtop
  have hXtop_le : (Xtop : ℝ) ≤ 3 * ((x : ℝ) / (P : ℝ) ^ h) := by
    have h1 : (Nat.floor (2 * (x : ℝ) / (P : ℝ) ^ h) : ℝ) ≤ 2 * (x : ℝ) / (P : ℝ) ^ h :=
      Nat.floor_le (by positivity)
    have h2 : (1 : ℝ) ≤ (x : ℝ) / (P : ℝ) ^ h := (one_le_div hPhpos).mpr hPh_le_x
    have h2x : 2 * (x : ℝ) / (P : ℝ) ^ h = 2 * ((x : ℝ) / (P : ℝ) ^ h) := by ring
    rw [hXtop]; push_cast; linarith only [h1, h2, h2x]
  set Y : ℕ := Nat.floor (Real.exp (lam0Of x)) with hYdef
  have hexp1 : 2 ≤ Real.exp (lam0Of x) := by
    have := Real.add_one_le_exp (lam0Of x); linarith
  have hY1 : 1 ≤ Y := Nat.le_floor (by push_cast; linarith)
  have hYge : Real.exp (lam0Of x) / 2 ≤ (Y : ℝ) := by
    have := Nat.sub_one_lt_floor (Real.exp (lam0Of x)); linarith
  set C := (Finset.range (Xtop + 1)).filter (fun m => m ≠ 0 ∧
      ∃ l : ℕ, Nat.Prime l ∧ Y < l ∧ l ^ 2 ∣ m) with hC
  have hb_ge : -(Int.natAbs b : ℝ) ≤ (b : ℝ) := by
    have := neg_abs_le (b : ℝ)
    rwa [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at this
  have hS_le_Xtop : ∀ m ∈ sliceMset η b x h i, m ≤ Xtop := by
    intro m hm
    have h1 := (Finset.mem_filter.mp hm).2.2.1
    have h2 : (P : ℝ) ^ h * (m : ℝ) ≤ 2 * (x : ℝ) := by
      have hbxR : (Int.natAbs b : ℝ) ≤ (x : ℝ) := by exact_mod_cast hbx
      have h1' : (P : ℝ) ^ h * (m : ℝ) + (b : ℝ) ≤ (x : ℝ) := by
        simpa only [Nat.cast_mul, Nat.cast_pow] using h1
      linarith
    have h3 : (m : ℝ) ≤ 2 * (x : ℝ) / (P : ℝ) ^ h := (le_div_iff₀ hPhpos).mpr (by linarith)
    have h4 : m ≤ Nat.floor (2 * (x : ℝ) / (P : ℝ) ^ h) := Nat.le_floor h3
    omega
  have hpt : ∀ m ∈ sliceMset η b x h i,
      (if ∃ t : ℕ, 1 ≤ t ∧ t ≤ BOf x ∧ ∃ p ∈ markP (lam0Of x) b' t, p ^ 2 ∣ m / Pplus m
        then Sbe b' m else 0) ≤
      (if m ∈ C then Sb b' * Real.log (x : ℝ) else 0) := by
    intro m hm
    have hm_le := hS_le_Xtop m hm
    have hΩ := (Finset.mem_filter.mp hm).2.2.2
    have hm0 : m ≠ 0 := by rintro rfl; simp at hΩ
    have hm2x : m ≤ 2 * x := by
      have h1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)
      omega
    split_ifs with h1 h2
    · refine le_trans (Sbe_le_rho b' m) ?_
      exact mul_le_mul_of_nonneg_left (hx2 x hx2' m (by omega) hm2x) hS0
    · exfalso
      apply h2
      obtain ⟨t, _, _, p, hp, hp2⟩ := h1
      have hpm := (mem_markP _ _ _ _).mp hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm0, p, hpm.1, ?_,
        dvd_trans hp2 (Nat.div_dvd_of_dvd (Pplus_dvd_self m))⟩
      have h3 : Real.exp (lam0Of x) ≤ Real.exp (((2 : ℕ) ^ (t - 1) : ℝ) * lam0Of x) :=
        exp_le_mark (lam0Of x) (by linarith) (t - 1)
      have hYle : (Y : ℝ) ≤ Real.exp (lam0Of x) := Nat.floor_le (Real.exp_pos _).le
      have : (Y : ℝ) < (p : ℝ) := by linarith [hpm.2.1]
      exact_mod_cast this
    · exact mul_nonneg hS0 hL0.le
    · exact le_refl _
  have hsum : (∑ m ∈ sliceMset η b x h i,
        if ∃ t : ℕ, 1 ≤ t ∧ t ≤ BOf x ∧ ∃ p ∈ markP (lam0Of x) b' t, p ^ 2 ∣ m / Pplus m
        then Sbe b' m else 0) ≤ Sb b' * Real.log (x : ℝ) * (C.card : ℝ) := by
    refine le_trans (Finset.sum_le_sum hpt) ?_
    have hsub : sliceMset η b x h i ⊆ Finset.range (Xtop + 1) :=
      fun m hm => Finset.mem_range.mpr (Nat.lt_succ_of_le (hS_le_Xtop m hm))
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => by
      split_ifs; exact mul_nonneg hS0 hL0.le; exact le_rfl) ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hfc : (Finset.range (Xtop + 1)).filter (fun m => m ∈ C) = C :=
      Finset.ext fun m => by
        simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_filter.mp h).1, h⟩⟩
    rw [hfc, mul_comm]
  have hcnt := bad_count Xtop Y hY1
  set Qp : ℝ := Real.log (x : ℝ) ^ (-κ) with hQp
  have hLpow : Real.log (x : ℝ) ^ (κ + 2) * Qp = Real.log (x : ℝ) ^ 2 := by
    rw [hQp, ← Real.rpow_add hL0, show κ + 2 + -κ = ((2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  have htail : Sb b' * Real.log (x : ℝ) * ((Xtop : ℝ) / (Y : ℝ)) ≤
      ε * ((Sb b' * (x : ℝ) * Qp / Real.log (x : ℝ)) / (P : ℝ) ^ h) := by
    have h1 : (Xtop : ℝ) / (Y : ℝ) ≤ 6 * ((x : ℝ) / (P : ℝ) ^ h) / Real.exp (lam0Of x) := by
      calc (Xtop : ℝ) / (Y : ℝ)
          ≤ (3 * ((x : ℝ) / (P : ℝ) ^ h)) / (Real.exp (lam0Of x) / 2) :=
            div_le_div₀ (by positivity) hXtop_le (by positivity) hYge
        _ = 6 * ((x : ℝ) / (P : ℝ) ^ h) / Real.exp (lam0Of x) := by ring
    have h2 : 6 * ((x : ℝ) / (P : ℝ) ^ h) / Real.exp (lam0Of x) ≤
        ε * ((x : ℝ) / (P : ℝ) ^ h) / Real.log (x : ℝ) ^ (κ + 2) := by
      calc 6 * ((x : ℝ) / (P : ℝ) ^ h) / Real.exp (lam0Of x)
          ≤ 6 * ((x : ℝ) / (P : ℝ) ^ h) / (6 / ε * Real.log (x : ℝ) ^ (κ + 2)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hexp_ge
        _ = ε * ((x : ℝ) / (P : ℝ) ^ h) / Real.log (x : ℝ) ^ (κ + 2) := by field_simp
    have h3 : Sb b' * Real.log (x : ℝ) *
          (ε * ((x : ℝ) / (P : ℝ) ^ h) / Real.log (x : ℝ) ^ (κ + 2)) =
        ε * ((Sb b' * (x : ℝ) * Qp / Real.log (x : ℝ)) / (P : ℝ) ^ h) := by
      have hne1 : Real.log (x : ℝ) ^ (κ + 2) ≠ 0 := (Real.rpow_pos_of_pos hL0 _).ne'
      have hne2 : Real.log (x : ℝ) ≠ 0 := hL0.ne'
      have hne3 : (P : ℝ) ^ h ≠ 0 := hPhpos.ne'
      have hQeq : Qp = Real.log (x : ℝ) ^ 2 / Real.log (x : ℝ) ^ (κ + 2) := by
        rw [eq_div_iff hne1, mul_comm]; exact hLpow
      rw [hQeq]; field_simp
    have hmul := mul_le_mul_of_nonneg_left (h1.trans h2) (mul_nonneg hS0 hL0.le)
    linarith
  have hmul_cnt := mul_le_mul_of_nonneg_left hcnt (mul_nonneg hS0 hL0.le)
  have h3 : ε * ((Sb b' * (x : ℝ) * Qp / Real.log (x : ℝ)) / (P : ℝ) ^ h) ≤
      ε * (HL b' x i / (P : ℝ) ^ h) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hHL hPhpos.le) hε.le
  linarith

set_option maxHeartbeats 1000000 in
theorem slice_A2L (b : ℤ) (hb : b ≠ 0) (hbe : Even b) (k : ℕ) (hk : 1 ≤ k) :
    ∃ K : ℝ, 1 ≤ K ∧
    ∀ Hc : ℝ, 0 ≤ Hc →
    ∀ η : ℝ, 0 < η → η ≤ 1 / 4 →
    ∀ lam : ℝ, 0 < lam → lam ≤ 1 / 8 →
    ∀ ε : ℝ, 0 < ε →
    ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
    ∀ h i : ℕ, InSliceBox b Hc x h i →
      SSlice η b x h i ≤ MSlice lam η b x k h i +
        (K * lam⁻¹ * Real.exp (-1 / (3 * lam)) + ε) *
          (HL (b * (Pb b : ℤ)) x i / (Pb b : ℝ) ^ h) := by
  set P : ℕ := Pb b with hPdef
  set b' : ℤ := b * (P : ℤ) with hb'def
  have hb' : b' ≠ 0 := mul_Pb_ne_zero hb
  have hbe' : Even b' := mul_Pb_even hbe
  have hP1 : 1 ≤ P := (Pb_spec hb).1.one_le
  have hP3 : 3 ≤ P := Pb_ge_three hb hbe
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP1
  set R : ℝ := R_of b with hRdef
  have hR : 0 < R := R_of_pos b
  obtain ⟨Ky, hKy, γR, hγR, xy, hY⟩ := ysum_bounds_gen b hb hbe
  set γ0 : ℝ := 1 / (40 * (k : ℝ)) with hγ0def
  have hγ0_pos : 0 < γ0 := by positivity
  set γ : ℝ := min γR γ0 with hγdef
  have hγ_pos : 0 < γ := lt_min hγR hγ0_pos
  have hγ_le_R : γ ≤ γR := min_le_left _ _
  have hγ_le_0 : γ ≤ γ0 := min_le_right _ _
  set Cπ : ℝ := 2 * Real.log 4 + 10 with hCπdef
  have hCπ1 : 1 ≤ Cπ := by have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num); linarith
  set K : ℝ := max 1 (48 * Cπ * Ky * (k : ℝ)) with hKdef
  have hK1 : 1 ≤ K := le_max_left _ _
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨K, hK1, ?_⟩
  intro Hc hHc η hη _ lam hlam hlam8 ε hε
  obtain ⟨x_fl, hx_fl⟩ := flawed_bound_slice b hb hbe Hc hHc η (ε / 3) (by positivity)
  obtain ⟨x_V, hx_V⟩ := Vblk_tp_lower b' hb' k hk
  obtain ⟨x_rho, hx_rho⟩ := rho_le_log
  obtain ⟨x_sb, hx_sb⟩ := sb_small b' (1 / 2) (by norm_num)
  obtain ⟨x_lam, hx_lam⟩ := ev_rpow_ge (max 4 ((P : ℝ) + 1)) lam hlam
  obtain ⟨x_eta, hx_eta⟩ := ev_log_ge
    (max (max 2 ((1 / lam + 1) ^ 2)) (2 * Real.log (6 / η) / lam))
  obtain ⟨x_u1, hx_u1⟩ := ev_sqrt_log_ge (1 / (3 * lam))
  obtain ⟨x_u2, hx_u2⟩ := ev_log_log_le_sqrt_log (γ * R)
  set κ : ℝ := R * Real.log (2 * R + 1) with hκdef
  obtain ⟨x_err, hx_err⟩ := ev_log_pow_le_rpow κ lam (2 * ε / 3) hlam (by positivity)
  obtain ⟨x_P, hx_P⟩ := ev_Ph_le_rpow P hP1 Hc 1 hHc one_pos
  -- `Real.log x ≤ x ^ (1/4)` eventually so `P^h ≤ L ≤ x^(1/4)` and `Xtop ≥ x^(3/4) ≥ x^(1/2)`
  have hL_rpow : ∃ x_Lr : ℕ, ∀ x : ℕ, x_Lr ≤ x → Real.log (x : ℝ) ≤ (x : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).bound one_pos
    obtain ⟨x_Lr, hx_Lr⟩ := eventually_atTop.mp ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (h1.and (eventually_ge_atTop (3 : ℝ))))
    refine ⟨x_Lr, fun x hx => ?_⟩
    obtain ⟨ho, hx3⟩ := hx_Lr x hx
    have hL0 : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by linarith only [hx3])
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hL0,
      abs_of_nonneg (Real.rpow_nonneg (by linarith only [hx3]) _), one_mul] at ho
    exact ho
  obtain ⟨x_Lr, hx_Lr⟩ := hL_rpow
  -- Eventual `P ≤ exp(lam0Of x)` and `K * exp(-γ * L2 / 3) ≤ ε / 3`
  obtain ⟨x_lam0P, hx_lam0P⟩ := ev_exp_lam0_ge 0 ((P : ℝ) + 1) le_rfl (by positivity)
  obtain ⟨x_g, hx_g⟩ := ev_log2_ge (max 1 ((3 / γ) * Real.log (3 * K / ε + 1)))
  set xA : ℕ := max (max xy x_fl) (max x_V x_rho)
  set xB : ℕ := max (max x_sb x_lam) (max x_eta x_u1)
  set xC : ℕ := max (max x_u2 x_err) (max x_P x_Lr)
  set xD : ℕ := max (max x_lam0P x_g) (max (Nat.ceil (2 * (Int.natAbs b : ℝ) / η) + 1)
    (max (Int.natAbs b) 16))
  refine ⟨max (max xA xB) (max xC xD), ?_⟩
  intro x hx h i hbox
  have hxA : xA ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxB : xB ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxC : xC ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxD : xD ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hxy' : xy ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hxA
  have hxfl' : x_fl ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hxA
  have hxV' : x_V ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxA
  have hxrho' : x_rho ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hxA
  have hxsb' : x_sb ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hxB
  have hxlam' : x_lam ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hxB
  have hxeta' : x_eta ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxB
  have hxu1' : x_u1 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hxB
  have hxu2' : x_u2 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hxC
  have hxerr' : x_err ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hxC
  have hxP' : x_P ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxC
  have hxLr' : x_Lr ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hxC
  have hxlam0P' : x_lam0P ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hxD
  have hxg' : x_g ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hxD
  have hxbη_nat : Nat.ceil (2 * (Int.natAbs b : ℝ) / η) + 1 ≤ x :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxD
  have hbx : Int.natAbs b ≤ x :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hxD
  have hx16 : 16 ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hxD
  have hx1 : 1 ≤ x := by omega
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx1
  have hPhpos : (0 : ℝ) < (P : ℝ) ^ h := pow_pos hPpos h
  have hPh1 : (1 : ℝ) ≤ (P : ℝ) ^ h := one_le_pow₀ (by exact_mod_cast hP1)
  have hbη : 2 * (Int.natAbs b : ℝ) ≤ η * (x : ℝ) := by
    have h1 : 2 * (Int.natAbs b : ℝ) / η ≤ (x : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (show Nat.ceil (2 * (Int.natAbs b : ℝ) / η) ≤ x by omega))
    rw [div_le_iff₀ hη] at h1; linarith only [h1]
  set L : ℝ := Real.log (x : ℝ) with hLdef
  set L2 : ℝ := Real.log L with hL2def
  have hLbig := hx_eta x hxeta'
  have hL2 : 2 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLbig
  have hLlam : (1 / lam + 1) ^ 2 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hLbig
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hLeta : Real.log (6 / η) ≤ (lam / 2) * L := by
    have h1 : 2 * Real.log (6 / η) / lam ≤ L := le_trans (le_max_right _ _) hLbig
    rw [div_le_iff₀ hlam] at h1; linarith
  obtain ⟨hlam4, h4kB, hVtp⟩ := hx_V x hxV'
  obtain ⟨hL2one, hsb⟩ := hx_sb x hxsb'
  obtain ⟨_, hPh_fn⟩ := hx_P x hxP'
  have hPhL : (P : ℝ) ^ h ≤ L := by
    have h1 := hPh_fn h hbox.2.2.1; rwa [Real.rpow_one] at h1
  have hL_x4 : L ≤ (x : ℝ) ^ (1 / 4 : ℝ) := hx_Lr x hxLr'
  have hPh_x4 : (P : ℝ) ^ h ≤ (x : ℝ) ^ (1 / 4 : ℝ) := hPhL.trans hL_x4
  have hx4_le_x : (x : ℝ) ^ (1 / 4 : ℝ) ≤ (x : ℝ) := by
    calc (x : ℝ) ^ (1 / 4 : ℝ) ≤ (x : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx1) (by norm_num)
      _ = (x : ℝ) := Real.rpow_one _
  have hPh_le_x : (P : ℝ) ^ h ≤ (x : ℝ) := hPh_x4.trans hx4_le_x
  set Xtop : ℕ := Nat.floor (2 * (x : ℝ) / (P : ℝ) ^ h) + 1 with hXtop
  have hXtop_ge_x34 : (x : ℝ) ^ (3 / 4 : ℝ) ≤ (Xtop : ℝ) := by
    have h1 : (x : ℝ) ^ (3 / 4 : ℝ) * (x : ℝ) ^ (1 / 4 : ℝ) = (x : ℝ) := by
      rw [← Real.rpow_add hxpos]; norm_num
    have h2 : (x : ℝ) ^ (3 / 4 : ℝ) ≤ (x : ℝ) / (P : ℝ) ^ h := by
      rw [le_div_iff₀ hPhpos]
      calc (x : ℝ) ^ (3 / 4 : ℝ) * (P : ℝ) ^ h
          ≤ (x : ℝ) ^ (3 / 4 : ℝ) * (x : ℝ) ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_left hPh_x4 (Real.rpow_nonneg hxpos.le _)
        _ = (x : ℝ) := h1
    have h3 : 2 * (x : ℝ) / (P : ℝ) ^ h ≤ (Xtop : ℝ) := by
      rw [hXtop]; push_cast; linarith only [Nat.lt_floor_add_one (2 * (x : ℝ) / (P : ℝ) ^ h)]
    have h2x : (x : ℝ) / (P : ℝ) ^ h ≤ 2 * (x : ℝ) / (P : ℝ) ^ h :=
      div_le_div_of_nonneg_right (by linarith only [hxpos]) hPhpos.le
    linarith only [h2, h2x, h3]
  have hXtop_lo : (x : ℝ) ^ (1 / 2 : ℝ) ≤ (Xtop : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx1) (by norm_num)).trans hXtop_ge_x34
  have hXtop_le3 : (Xtop : ℝ) ≤ 3 * ((x : ℝ) / (P : ℝ) ^ h) := by
    have h1 : (Nat.floor (2 * (x : ℝ) / (P : ℝ) ^ h) : ℝ) ≤ 2 * (x : ℝ) / (P : ℝ) ^ h :=
      Nat.floor_le (by positivity)
    have h2 : (1 : ℝ) ≤ (x : ℝ) / (P : ℝ) ^ h := (one_le_div hPhpos).mpr hPh_le_x
    have h2x : 2 * (x : ℝ) / (P : ℝ) ^ h = 2 * ((x : ℝ) / (P : ℝ) ^ h) := by ring
    rw [hXtop]; push_cast; linarith only [h1, h2, h2x]
  have hXtop_hi : (Xtop : ℝ) ≤ 3 * (x : ℝ) := by
    have : (x : ℝ) / (P : ℝ) ^ h ≤ (x : ℝ) := div_le_self hxpos.le hPh1
    linarith
  have hXtop2 : 2 ≤ Xtop := by
    have h1 : (2 : ℝ) ≤ (x : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      calc (2 : ℝ) = Real.sqrt 4 := by norm_num
        _ ≤ Real.sqrt (x : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast (show 4 ≤ x by omega))
    have : (2 : ℝ) ≤ (Xtop : ℝ) := h1.trans hXtop_lo
    exact_mod_cast this
  have hXlog : (3 / 4 : ℝ) * L ≤ Real.log (Xtop : ℝ) := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hxpos _) hXtop_ge_x34
    rwa [Real.log_rpow hxpos] at h1
  have hXlog_pos : 0 < Real.log (Xtop : ℝ) := by linarith
  have hXtop_div : (Xtop : ℝ) / Real.log (Xtop : ℝ) ≤ 4 * (((x : ℝ) / L) / (P : ℝ) ^ h) := by
    calc (Xtop : ℝ) / Real.log (Xtop : ℝ)
        ≤ (3 * ((x : ℝ) / (P : ℝ) ^ h)) / ((3 / 4 : ℝ) * L) :=
          div_le_div₀ (by positivity) hXtop_le3 (by positivity) hXlog
      _ = 4 * (((x : ℝ) / L) / (P : ℝ) ^ h) := by field_simp
  have hP_lam0 : (P : ℝ) ≤ Real.exp (lam0Of x) := by
    obtain ⟨_, _, hexp⟩ := hx_lam0P x hxlam0P'
    rw [Real.rpow_zero, mul_one] at hexp
    linarith
  have hxlam_big := hx_lam x hxlam'
  have hxlam4 : 4 ≤ (x : ℝ) ^ lam := le_trans (le_max_left _ _) hxlam_big
  have hP_xlam : (P : ℝ) < (x : ℝ) ^ lam := lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) hxlam_big)
  obtain ⟨hY1, hY2⟩ := hY x hxy' Xtop hXtop_lo hXtop_hi i hbox.2.1 hbox.2.2.2.2
  have hm : L2 / 2 ≤ mb b' x := by unfold mb; linarith
  have hHL_id : (((x : ℝ) / L) / (P : ℝ) ^ h) *
      (Sb b' * (mb b' x ^ i / (Nat.factorial i : ℝ))) = HL b' x i / (P : ℝ) ^ h := by
    unfold HL Hstar
    rw [← hLdef]
    have hLne : L ≠ 0 := hL0.ne'
    have hPhne : (P : ℝ) ^ h ≠ 0 := hPhpos.ne'
    field_simp
  have hHL0 : 0 ≤ HL b' x i / (P : ℝ) ^ h := by
    rw [← hHL_id]
    have hS0 := Sb_nonneg b'
    have hm0 : 0 ≤ mb b' x := by
      have : 0 ≤ L2 := Real.log_nonneg (by linarith)
      linarith
    positivity
  set S := sliceMset η b x h i with hSdef
  set lam0 := lam0Of x with hlam0def
  set B := BOf x with hBdef
  have hM : MarksBelow lam lam0 x B := marks_below lam x hL1 hxpos (small_pow5 lam L hlam hL1 hLlam)
  have hxlam_le_x : (x : ℝ) ^ lam ≤ (x : ℝ) := by
    calc (x : ℝ) ^ lam ≤ (x : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx1) (by linarith)
      _ = (x : ℝ) := Real.rpow_one _
  have hVelem : ∀ t, t < k → ∀ p ∈ Vblk lam0 b' B k t,
      p.Prime ∧ Odd p ∧ (p : ℝ) ≤ (x : ℝ) ∧ ¬ ((p : ℤ) ∣ b') := by
    intro t ht p hp
    obtain ⟨u, h1, h2, hpu⟩ := mem_Vblk lam0 b' B k t p hp
    obtain ⟨_, hp2, hpp, hpb⟩ := mark_gt lam0 (by linarith) b' u p hpu
    have hu1 : 1 ≤ u := le_trans (by unfold blkA; omega) h1
    have huB : u ≤ B := le_trans h2 (blk_le B k t hk ht)
    have hple : (p : ℝ) ≤ Real.exp (((2 : ℕ) ^ u : ℝ) * lam0) := (Finset.mem_filter.mp hpu).2.2.2.1
    exact ⟨hpp, hpp.odd_of_ne_two (by omega), le_trans (le_trans hple (hM u hu1 huB).le) hxlam_le_x, hpb⟩
  have hb_ge : -(Int.natAbs b : ℝ) ≤ (b : ℝ) := by
    have := neg_abs_le (b : ℝ)
    rwa [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at this
  have hST : ∀ m ∈ S, 1 ≤ m ∧ m ≤ Xtop ∧ ArithmeticFunction.cardFactors m = i + 1 := by
    intro m hm'
    have h1 := (Finset.mem_filter.mp hm').2
    have hm0 : m ≠ 0 := by rintro rfl; simp at h1
    have h2 : (P : ℝ) ^ h * (m : ℝ) ≤ 2 * (x : ℝ) := by
      have hbxR : (Int.natAbs b : ℝ) ≤ (x : ℝ) := by exact_mod_cast hbx
      have h1' : (P : ℝ) ^ h * (m : ℝ) + (b : ℝ) ≤ (x : ℝ) := by
        simpa only [Nat.cast_mul, Nat.cast_pow] using h1.2.1
      linarith
    have h3 : m ≤ Nat.floor (2 * (x : ℝ) / (P : ℝ) ^ h) :=
      Nat.le_floor ((le_div_iff₀ hPhpos).mpr (by linarith))
    exact ⟨Nat.one_le_iff_ne_zero.mpr hm0, by omega, h1.2.2⟩
  -- 1. Pointwise split of `SSlice`
  have hpt : ∀ m ∈ S, Sbe b' m ≤
      (if GoodA lam lam0 b' B k x m then Sbe b' m else 0) +
      (if ¬ ((x : ℝ) ^ lam < (Pplus m : ℝ)) then Sbe b' m else 0) +
      (∑ t ∈ Finset.range k, if ∀ p ∈ Vblk lam0 b' B k t, ¬ p ∣ m / Pplus m then Sbe b' m else 0) +
      (if ∃ u : ℕ, 1 ≤ u ∧ u ≤ B ∧ ∃ p ∈ markP lam0 b' u, p ^ 2 ∣ m / Pplus m
        then Sbe b' m else 0) := by
    intro m _
    have hr0 := Sbe_nonneg b' m
    have ht1 : 0 ≤ if GoodA lam lam0 b' B k x m then Sbe b' m else 0 := by split_ifs <;> linarith
    have ht2 : 0 ≤ if ¬ ((x : ℝ) ^ lam < (Pplus m : ℝ)) then Sbe b' m else 0 := by
      split_ifs <;> linarith
    have ht3 : 0 ≤ ∑ t ∈ Finset.range k,
        if ∀ p ∈ Vblk lam0 b' B k t, ¬ p ∣ m / Pplus m then Sbe b' m else 0 :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith
    have ht4 : 0 ≤ if ∃ u : ℕ, 1 ≤ u ∧ u ≤ B ∧ ∃ p ∈ markP lam0 b' u, p ^ 2 ∣ m / Pplus m
        then Sbe b' m else 0 := by split_ifs <;> linarith
    by_cases hG : GoodA lam lam0 b' B k x m
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hG)]; linarith
    · unfold GoodA at hG
      by_cases hq : (x : ℝ) ^ lam < (Pplus m : ℝ)
      · by_cases hVall : ∀ t, t < k → ∃ p ∈ Vblk lam0 b' B k t, p ∣ m / Pplus m
        · have hfl : ∃ u : ℕ, 1 ≤ u ∧ u ≤ B ∧ ∃ p ∈ markP lam0 b' u, p ^ 2 ∣ m / Pplus m := by
            by_contra hc; exact hG ⟨hq, hVall, hc⟩
          rw [ite_eq_left_of_eq_true _ _ (eq_true hfl)]; linarith
        · push Not at hVall
          obtain ⟨t0, ht0k, hno⟩ := hVall
          have hle3 : Sbe b' m ≤ ∑ t ∈ Finset.range k,
              if ∀ p ∈ Vblk lam0 b' B k t, ¬ p ∣ m / Pplus m then Sbe b' m else 0 := by
            have h1 := Finset.single_le_sum
              (f := fun t => if ∀ p ∈ Vblk lam0 b' B k t, ¬ p ∣ m / Pplus m then Sbe b' m else 0)
              (fun _ _ => by split_ifs <;> linarith) (Finset.mem_range.mpr ht0k)
            rwa [ite_eq_left_of_eq_true _ _ (eq_true hno)] at h1
          linarith
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hq)]; linarith
  have hsum_split : SSlice η b x h i ≤
      (∑ m ∈ S, if GoodA lam lam0 b' B k x m then Sbe b' m else 0) +
      (∑ m ∈ S, if ¬ ((x : ℝ) ^ lam < (Pplus m : ℝ)) then Sbe b' m else 0) +
      (∑ t ∈ Finset.range k,
        ∑ m ∈ S, if ∀ p ∈ Vblk lam0 b' B k t, ¬ p ∣ m / Pplus m then Sbe b' m else 0) +
      (∑ m ∈ S, if ∃ u : ℕ, 1 ≤ u ∧ u ≤ B ∧ ∃ p ∈ markP lam0 b' u, p ^ 2 ∣ m / Pplus m
        then Sbe b' m else 0) := by
    unfold SSlice
    calc ∑ m ∈ S, Sbe b' m
        ≤ ∑ m ∈ S, ((if GoodA lam lam0 b' B k x m then Sbe b' m else 0) +
          (if ¬ ((x : ℝ) ^ lam < (Pplus m : ℝ)) then Sbe b' m else 0) +
          (∑ t ∈ Finset.range k,
            if ∀ p ∈ Vblk lam0 b' B k t, ¬ p ∣ m / Pplus m then Sbe b' m else 0) +
          (if ∃ u : ℕ, 1 ≤ u ∧ u ≤ B ∧ ∃ p ∈ markP lam0 b' u, p ^ 2 ∣ m / Pplus m
            then Sbe b' m else 0)) := Finset.sum_le_sum hpt
      _ = _ := by simp only [Finset.sum_add_distrib]; rw [Finset.sum_comm]
  -- 2. Term 1 (good part)
  have hT1 : (∑ m ∈ S, if GoodA lam lam0 b' B k x m then Sbe b' m else 0) ≤
      MSlice lam η b x k h i + (ε / 3) * (HL b' x i / (P : ℝ) ^ h) := by
    have hg := good_part_slice lam η hb hbe hbox.1 hbox.2.1 hk h4kB (by linarith) hP_lam0 hP_xlam hxlam4
    have hS0 := Sb_nonneg b'
    have hsbe : (∑ m ∈ S, Sbe b' (m / Pplus m)) ≤ 3 * ((x : ℝ) / (P : ℝ) ^ h) * (Sb b' * L) := by
      have hpt' : ∀ m ∈ S, Sbe b' (m / Pplus m) ≤ Sb b' * L := by
        intro m hm'
        obtain ⟨hm1, hmX, hΩ⟩ := hST m hm'
        obtain ⟨-, -, he1, -, -, -⟩ := decomp m (i + 1) (Nat.succ_le_succ hbox.2.1) hΩ
        have he2x : m / Pplus m ≤ 2 * x := by
          have h1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm').1)
          exact (Nat.div_le_self _ _).trans (by omega)
        exact (Sbe_le_rho b' _).trans (mul_le_mul_of_nonneg_left (hx_rho x hxrho' _ he1 he2x) hS0)
      have hsub : S ⊆ Finset.Icc 1 Xtop := fun m hm' =>
        Finset.mem_Icc.mpr ⟨(hST m hm').1, (hST m hm').2.1⟩
      have hcard : (S.card : ℝ) ≤ 3 * ((x : ℝ) / (P : ℝ) ^ h) := by
        have h1 : S.card ≤ Xtop := (Finset.card_le_card hsub).trans (by simp)
        exact le_trans (by exact_mod_cast h1) hXtop_le3
      calc (∑ m ∈ S, Sbe b' (m / Pplus m))
          ≤ ∑ _m ∈ S, Sb b' * L := Finset.sum_le_sum hpt'
        _ = (S.card : ℝ) * (Sb b' * L) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 3 * ((x : ℝ) / (P : ℝ) ^ h) * (Sb b' * L) :=
            mul_le_mul_of_nonneg_right hcard (mul_nonneg hS0 hL0.le)
    have hHLlow := HL_lower b' R hR x i hL0 hL2one hbox.2.1 hbox.2.2.2.2 hm
    have hxpow_pos : 0 < (x : ℝ) ^ lam := Real.rpow_pos_of_pos hxpos lam
    have herr_step : 2 * ((x : ℝ) ^ lam)⁻¹ * (3 * ((x : ℝ) / (P : ℝ) ^ h) * (Sb b' * L)) ≤
        (ε / 3) * ((Sb b' * (x : ℝ) * L ^ (-κ) / L) / (P : ℝ) ^ h) := by
      have hpow_eq : L ^ (κ + 2) * L ^ (-κ) / L = L := by
        rw [← Real.rpow_add hL0, show κ + 2 + -κ = ((2 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast, sq, mul_div_cancel_right₀ _ hL0.ne']
      have hdec := hx_err x hxerr'
      have h1 : 6 * L ≤ (ε / 3) * (x : ℝ) ^ lam * (L ^ (-κ) / L) := by
        have hpos : 0 < L ^ (-κ) / L := div_pos (Real.rpow_pos_of_pos hL0 _) hL0
        have hm1 := mul_le_mul_of_nonneg_right hdec hpos.le
        have hlhs : 6 * L ^ (κ + 2) * (L ^ (-κ) / L) = 6 * L := by rw [mul_assoc, mul_div_assoc', hpow_eq]
        rw [hlhs] at hm1
        have h23 : (2 * ε / 3) / 2 = ε / 3 := by ring
        rw [h23] at hm1
        linarith
      have h2 : 6 * ((x : ℝ) ^ lam)⁻¹ * L ≤ (ε / 3) * (L ^ (-κ) / L) := by
        rw [show 6 * ((x : ℝ) ^ lam)⁻¹ * L = (6 * L) / (x : ℝ) ^ lam by ring, div_le_iff₀ hxpow_pos]
        linarith
      calc 2 * ((x : ℝ) ^ lam)⁻¹ * (3 * ((x : ℝ) / (P : ℝ) ^ h) * (Sb b' * L))
          = (6 * ((x : ℝ) ^ lam)⁻¹ * L) * (Sb b' * ((x : ℝ) / (P : ℝ) ^ h)) := by ring
        _ ≤ ((ε / 3) * (L ^ (-κ) / L)) * (Sb b' * ((x : ℝ) / (P : ℝ) ^ h)) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = (ε / 3) * ((Sb b' * (x : ℝ) * L ^ (-κ) / L) / (P : ℝ) ^ h) := by ring
    have hmul_sbe := mul_le_mul_of_nonneg_left hsbe (show 0 ≤ 2 * ((x : ℝ) ^ lam)⁻¹ by positivity)
    have hmul_HL := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hHLlow hPhpos.le)
      (show 0 ≤ ε / 3 by positivity)
    linarith
  -- 3. Term 2 (small `Pplus m ≤ x^lam`)
  have hT2 : (∑ m ∈ S, if ¬ ((x : ℝ) ^ lam < (Pplus m : ℝ)) then Sbe b' m else 0) ≤
      K * lam⁻¹ * Real.exp (-1 / (3 * lam)) * (HL b' x i / (P : ℝ) ^ h) := by
    set u1 : ℝ := 1 / (3 * lam) with hu1def
    have hu1_2 : 2 ≤ u1 := by rw [hu1def, le_div_iff₀ (by positivity)]; linarith
    have hu1_sq : u1 ≤ L ^ ((1 : ℝ) / 2) := hx_u1 x hxu1'
    have hsig := sigma_generic false b' Xtop (i + 1) (Nat.succ_le_succ hbox.2.1) hXtop2 Cπ hCπ1 chebyshev_pi_le S hST
      (fun m => ¬ ((x : ℝ) ^ lam < (Pplus m : ℝ))) (fun _ => True) u1 (by linarith only [hu1_2])
      (fun m hm' hq => ⟨trivial,
        vfun_slice_ge_small hlam hη hb hbox.2.1 hm' (hST m hm').2.1 hXtop_le3 hXlog hbη hLeta hq⟩)
    rw [Nat.add_sub_cancel] at hsig
    have hsig' : (∑ m ∈ S, if ¬ ((x : ℝ) ^ lam < (Pplus m : ℝ)) then Sbe b' m else 0) ≤
        2 * Cπ * ((Xtop : ℝ) / Real.log (Xtop : ℝ)) * Ysum false b' Xtop i (fun _ => True) u1 := by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_)) hsig
      split_ifs <;> rfl
    have hy := hY1 u1 hu1_2 hu1_sq
    have hYnn : 0 ≤ Ysum false b' Xtop i (fun _ => True) u1 := by
      unfold Ysum
      refine Finset.sum_nonneg fun d _ => ?_
      split_ifs with h'
      · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast h'.1
        exact div_nonneg (mul_nonneg (rSel_nonneg _ _ _) (by linarith only [hu1_2, h'.2.2.2.2]))
          (by linarith only [hd1])
      · exact le_rfl
    have hsig2 : 2 * Cπ * ((Xtop : ℝ) / Real.log (Xtop : ℝ)) * Ysum false b' Xtop i (fun _ => True) u1 ≤
        8 * Cπ * (((x : ℝ) / L) / (P : ℝ) ^ h) * Ysum false b' Xtop i (fun _ => True) u1 := by
      have := mul_le_mul_of_nonneg_left hXtop_div (show 0 ≤ 2 * Cπ by positivity)
      have h' := mul_le_mul_of_nonneg_right this hYnn
      linarith only [h']
    have hmul : 8 * Cπ * (((x : ℝ) / L) / (P : ℝ) ^ h) * Ysum false b' Xtop i (fun _ => True) u1 ≤
        (8 * Cπ * Ky / 3) * lam⁻¹ * Real.exp (-1 / (3 * lam)) * (HL b' x i / (P : ℝ) ^ h) := by
      have h1 := mul_le_mul_of_nonneg_left hy (show 0 ≤ 8 * Cπ * (((x : ℝ) / L) / (P : ℝ) ^ h) by positivity)
      have h2 : 8 * Cπ * (((x : ℝ) / L) / (P : ℝ) ^ h) *
          (Ky * u1 * Real.exp (-u1) * (Sb b' * (mb b' x ^ i / (Nat.factorial i : ℝ)))) =
          (8 * Cπ * Ky / 3) * lam⁻¹ * Real.exp (-1 / (3 * lam)) *
            ((((x : ℝ) / L) / (P : ℝ) ^ h) * (Sb b' * (mb b' x ^ i / (Nat.factorial i : ℝ)))) := by
        rw [hu1def, neg_div]; ring
      rw [h2, hHL_id] at h1
      exact h1
    have hK_ge : 8 * Cπ * Ky / 3 ≤ K := by
      have h1 : 8 * Cπ * Ky / 3 ≤ 48 * Cπ * Ky * (k : ℝ) := by
        have hnn : 0 ≤ Cπ * Ky := by positivity
        nlinarith only [hnn, hkR]
      exact h1.trans (le_max_right _ _)
    have h3 : (8 * Cπ * Ky / 3) * lam⁻¹ * Real.exp (-1 / (3 * lam)) * (HL b' x i / (P : ℝ) ^ h) ≤
        K * lam⁻¹ * Real.exp (-1 / (3 * lam)) * (HL b' x i / (P : ℝ) ^ h) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hK_ge (by positivity)) (Real.exp_pos _).le) hHL0
    exact le_trans hsig' (le_trans hsig2 (le_trans hmul h3))
  -- 4. Term 3 (missing some `Vblk`, absorbed into `ε / 3` using `i ≥ (P/2) * L2`)
  have hT3 : (∑ t ∈ Finset.range k,
        ∑ m ∈ S, if ∀ p ∈ Vblk lam0 b' B k t, ¬ p ∣ m / Pplus m then Sbe b' m else 0) ≤
      (ε / 3) * (HL b' x i / (P : ℝ) ^ h) := by
    set u2 : ℝ := γ * (i : ℝ) + 2 with hu2def
    have hu2_2 : 2 ≤ u2 := by
      have hnn : 0 ≤ γ * (i : ℝ) := by positivity
      linarith only [hu2def, hnn]
    have hu2_sq : u2 ≤ L ^ ((1 : ℝ) / 2) := by
      have h1 : γ * (i : ℝ) ≤ γ * R * L2 := by
        have := mul_le_mul_of_nonneg_left hbox.2.2.2.2 hγ_pos.le
        linarith only [this]
      linarith only [hu2def, h1, hx_u2 x hxu2']
    have hper_t : ∀ t ∈ Finset.range k,
        (∑ m ∈ S, if ∀ p ∈ Vblk lam0 b' B k t, ¬ p ∣ m / Pplus m then Sbe b' m else 0) ≤
          32 * Cπ * Ky * Real.exp (-γ * (i : ℝ) / 3) * (HL b' x i / (P : ℝ) ^ h) := by
      intro t ht
      have htk : t < k := Finset.mem_range.mp ht
      have hsig := sigma_generic false b' Xtop (i + 1) (Nat.succ_le_succ hbox.2.1) hXtop2 Cπ hCπ1 chebyshev_pi_le S hST
        (fun m => ∀ p ∈ Vblk lam0 b' B k t, ¬ p ∣ m / Pplus m)
        (fun d => ∀ p ∈ Vblk lam0 b' B k t, ¬ p ∣ d) 1 (by norm_num)
        (fun m hm' hcl => ⟨hcl, vfun_slice_ge_one hbox.2.1 (hST m hm').2.1 (hST m hm').2.2⟩)
      rw [Nat.add_sub_cancel] at hsig
      have hsig' : (∑ m ∈ S, if ∀ p ∈ Vblk lam0 b' B k t, ¬ p ∣ m / Pplus m then Sbe b' m else 0) ≤
          2 * Cπ * ((Xtop : ℝ) / Real.log (Xtop : ℝ)) *
            Ysum false b' Xtop i (fun d => ∀ p ∈ Vblk lam0 b' B k t, ¬ p ∣ d) 1 := by
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_)) hsig
        split_ifs <;> rfl
      have hYnn : 0 ≤ Ysum false b' Xtop i (fun d => ∀ p ∈ Vblk lam0 b' B k t, ¬ p ∣ d) 1 := by
        unfold Ysum
        refine Finset.sum_nonneg fun d _ => ?_
        split_ifs with h'
        · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast h'.1
          exact div_nonneg (mul_nonneg (rSel_nonneg _ _ _) (by linarith only [h'.2.2.2.2]))
            (by linarith only [hd1])
        · exact le_rfl
      have hsig2 : 2 * Cπ * ((Xtop : ℝ) / Real.log (Xtop : ℝ)) *
            Ysum false b' Xtop i (fun d => ∀ p ∈ Vblk lam0 b' B k t, ¬ p ∣ d) 1 ≤
          8 * Cπ * (((x : ℝ) / L) / (P : ℝ) ^ h) *
            Ysum false b' Xtop i (fun d => ∀ p ∈ Vblk lam0 b' B k t, ¬ p ∣ d) 1 := by
        have := mul_le_mul_of_nonneg_left hXtop_div (show 0 ≤ 2 * Cπ by positivity)
        have h' := mul_le_mul_of_nonneg_right this hYnn
        linarith only [h']
      have hsum_t : γ * (mb b' x + 2) ≤ ∑ p ∈ Vblk lam0 b' B k t, tpb b' p := by
        have hm2 : 0 ≤ mb b' x + 2 := by
          have hL20 : 0 ≤ L2 := Real.log_nonneg (by linarith only [hL1])
          linarith only [hm, hL20]
        exact le_trans (mul_le_mul_of_nonneg_right hγ_le_0 hm2) (hVtp t htk)
      have hy := hY2 γ hγ_pos hγ_le_R (Vblk lam0 b' B k t) (hVelem t htk) hsum_t u2 hu2_2 hu2_sq
      have hexp := exp_third_bound (show 0 ≤ γ * (i : ℝ) by positivity)
      have h1 := mul_le_mul_of_nonneg_left hy (show 0 ≤ 8 * Cπ * (((x : ℝ) / L) / (P : ℝ) ^ h) by positivity)
      have h2 : 8 * Cπ * (((x : ℝ) / L) / (P : ℝ) ^ h) *
          (Ky * u2 * (Real.exp (-γ * (i : ℝ)) + Real.exp (-u2)) *
            (Sb b' * (mb b' x ^ i / (Nat.factorial i : ℝ)))) =
          8 * Cπ * Ky * (u2 * (Real.exp (-(γ * (i : ℝ))) + Real.exp (-(γ * (i : ℝ) + 2)))) *
            ((((x : ℝ) / L) / (P : ℝ) ^ h) * (Sb b' * (mb b' x ^ i / (Nat.factorial i : ℝ)))) := by
        rw [hu2def, show -γ * (i : ℝ) = -(γ * (i : ℝ)) by ring]; ring
      rw [h2, hHL_id] at h1
      have h3 : 8 * Cπ * Ky *
            (u2 * (Real.exp (-(γ * (i : ℝ))) + Real.exp (-(γ * (i : ℝ) + 2)))) *
            (HL b' x i / (P : ℝ) ^ h) ≤
          32 * Cπ * Ky * Real.exp (-γ * (i : ℝ) / 3) * (HL b' x i / (P : ℝ) ^ h) := by
        rw [show -γ * (i : ℝ) / 3 = -(γ * (i : ℝ)) / 3 by ring]
        have ha : 8 * Cπ * Ky *
              (u2 * (Real.exp (-(γ * (i : ℝ))) + Real.exp (-(γ * (i : ℝ) + 2)))) ≤
            8 * Cπ * Ky * (4 * Real.exp (-(γ * (i : ℝ)) / 3)) :=
          mul_le_mul_of_nonneg_left (by rw [hu2def]; exact hexp) (by positivity)
        have hb'' : 8 * Cπ * Ky * (4 * Real.exp (-(γ * (i : ℝ)) / 3)) =
            32 * Cπ * Ky * Real.exp (-(γ * (i : ℝ)) / 3) := by ring
        rw [hb''] at ha
        exact mul_le_mul_of_nonneg_right ha hHL0
      exact le_trans hsig' (le_trans hsig2 (le_trans h1 h3))
    have hsum_t_le : (∑ t ∈ Finset.range k,
          ∑ m ∈ S, if ∀ p ∈ Vblk lam0 b' B k t, ¬ p ∣ m / Pplus m then Sbe b' m else 0) ≤
        K * Real.exp (-γ * (i : ℝ) / 3) * (HL b' x i / (P : ℝ) ^ h) := by
      have h1 := Finset.sum_le_sum hper_t
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
      have hmul_k : (k : ℝ) * (32 * Cπ * Ky * Real.exp (-γ * (i : ℝ) / 3) * (HL b' x i / (P : ℝ) ^ h)) =
          (32 * Cπ * Ky * (k : ℝ)) * Real.exp (-γ * (i : ℝ) / 3) * (HL b' x i / (P : ℝ) ^ h) := by ring
      rw [hmul_k] at h1
      refine le_trans h1 ?_
      have h32K : 32 * Cπ * Ky * (k : ℝ) ≤ K := by
        have hnn : 0 ≤ Cπ * Ky * (k : ℝ) := by positivity
        exact le_trans (by linarith only [hnn]) (le_max_right _ _)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h32K (Real.exp_pos _).le) hHL0
    have hKexp : K * Real.exp (-γ * (i : ℝ) / 3) ≤ ε / 3 := by
      have hL2g : (3 / γ) * Real.log (3 * K / ε + 1) ≤ L2 :=
        le_trans (le_max_right _ _) (hx_g x hxg')
      have hi_ge_L2 : L2 ≤ (i : ℝ) := by
        have hP3R : (3 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP3
        have hL20 : 0 ≤ L2 := by linarith [le_trans (le_max_left _ _) (hx_g x hxg')]
        nlinarith [hbox.2.2.2.1]
      have hlog_le : Real.log (3 * K / ε + 1) ≤ γ * (i : ℝ) / 3 := by
        have h1 : (3 / γ) * Real.log (3 * K / ε + 1) ≤ (i : ℝ) := hL2g.trans hi_ge_L2
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ γ / 3 by positivity)
        have e : γ / 3 * (3 / γ * Real.log (3 * K / ε + 1)) = Real.log (3 * K / ε + 1) := by
          field_simp
        rw [e] at h2
        linarith
      have hexp_le : Real.exp (-γ * (i : ℝ) / 3) ≤ (3 * K / ε + 1)⁻¹ := by
        rw [show -γ * (i : ℝ) / 3 = -(γ * (i : ℝ) / 3) by ring, Real.exp_neg]
        refine inv_anti₀ (by positivity) ?_
        calc 3 * K / ε + 1 = Real.exp (Real.log (3 * K / ε + 1)) :=
              (Real.exp_log (by positivity)).symm
          _ ≤ Real.exp (γ * (i : ℝ) / 3) := Real.exp_le_exp.mpr hlog_le
      have hinv_le : (3 * K / ε + 1)⁻¹ ≤ ε / (3 * K) := by
        rw [show ε / (3 * K) = (3 * K / ε)⁻¹ by field_simp]
        exact inv_anti₀ (by positivity) (by linarith)
      calc K * Real.exp (-γ * (i : ℝ) / 3)
          ≤ K * (ε / (3 * K)) := mul_le_mul_of_nonneg_left (hexp_le.trans hinv_le) (by linarith)
        _ = ε / 3 := by field_simp
    exact hsum_t_le.trans (mul_le_mul_of_nonneg_right hKexp hHL0)
  -- 5. Term 4 (flawed `e_m`)
  have hT4 := hx_fl x hxfl' h i hbox
  have h1234 := add_le_add (add_le_add (add_le_add hT1 hT2) hT3) hT4
  have hgoal : MSlice lam η b x k h i +
      (K * lam⁻¹ * Real.exp (-1 / (3 * lam)) + ε) * (HL b' x i / (P : ℝ) ^ h) =
      MSlice lam η b x k h i + (ε / 3) * (HL b' x i / (P : ℝ) ^ h) +
        K * lam⁻¹ * Real.exp (-1 / (3 * lam)) * (HL b' x i / (P : ℝ) ^ h) +
        (ε / 3) * (HL b' x i / (P : ℝ) ^ h) + (ε / 3) * (HL b' x i / (P : ℝ) ^ h) := by ring
  linarith

/-! ### 4. Step 5 (`slice_W_asymp`): removing `log p` via `step6_core` -/

set_option maxHeartbeats 1500000 in
theorem slice_W_asymp (b : ℤ) (hb : b ≠ 0) (hbe : Even b) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ K : ℝ, 1 ≤ K ∧
    ∀ Hc : ℝ, 0 ≤ Hc →
    ∀ η : ℝ, 0 < η → η ≤ 1 / 4 →
    ∀ lam : ℝ, 0 < lam → lam ≤ 1 / 8 →
    ∀ ε : ℝ, 0 < ε →
    ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
    ∀ h i : ℕ, InSliceBox b Hc x h i →
      |(∑ p ∈ primesI η x, WSlice lam (lam0Of x) b (BOf x) k h i x (shiftNat b p)) -
        (1 - η) * Afun false (b * (Pb b : ℤ)) ((i : ℝ) / mb (b * (Pb b : ℤ)) x) *
          (Hstar (b * (Pb b : ℤ)) x i / (Pb b : ℝ) ^ h)| ≤
        (K * lam⁻¹ * Real.exp (-1 / (3 * lam)) + ε) *
          (Hstar (b * (Pb b : ℤ)) x i / (Pb b : ℝ) ^ h) := by
  set P : ℕ := Pb b with hPdef
  set b' : ℤ := b * (P : ℤ) with hb'def
  have hb' : b' ≠ 0 := mul_Pb_ne_zero hb
  have hP1 : 1 ≤ P := (Pb_spec hb).1.one_le
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP1
  set R : ℝ := R_of b with hRdef
  have hR : 0 < R := R_of_pos b
  have hRC : RCond false b' R := RCond_mul_Pb hb hbe
  obtain ⟨k, hk, hA1⟩ := slice_A1 b hb hbe
  obtain ⟨K, hK, hA2L⟩ := slice_A2L b hb hbe k hk
  obtain ⟨K1, hK1, hE'⟩ := KcSatheShift.blkEuler_proof R hR
  refine ⟨k, hk, K, hK, ?_⟩
  intro Hc hHc η hη hη4 lam hl hl8 ε hε
  set ε0 : ℝ := min ε 1 with hε0
  have hε0p : 0 < ε0 := lt_min hε one_pos
  have hε01 : ε0 ≤ 1 := min_le_right _ _
  have hε0e : ε0 ≤ ε := min_le_left _ _
  set ε' : ℝ := ε0 / 6 with hε'
  have hε'p : 0 < ε' := by positivity
  obtain ⟨x1, hx1⟩ := hA1 Hc hHc η hη hη4 lam hl hl8 ε' hε'p
  obtain ⟨x3, hx3⟩ := hA2L Hc hHc η hη hη4 lam hl hl8 ε' hε'p
  obtain ⟨x5, hx5⟩ := slice_A5 b hb hbe Hc hHc η hη hη4 ε' hε'p
  obtain ⟨x6, hx6⟩ := sb_small b' ((Qr R - R) / Qr R) (by
    have := R_lt_Qr R; exact div_pos (by linarith) (by linarith))
  obtain ⟨x7, hx7⟩ := ev_log_ge ((K1 + 1) * (-Real.log η) / (ε0 / 2) - Real.log η)
  obtain ⟨x8, hx8⟩ := ev_log_ge (max (max (1 - Real.log η) 1) ((1 / lam + 1) ^ 2))
  obtain ⟨x9, hx9⟩ := ev_exp_lam0_ge 0 ((P : ℝ) + 1) le_rfl (by positivity)
  obtain ⟨x10, hx10⟩ := ev_rpow_ge ((Int.natAbs b' : ℝ) + 1) lam hl
  refine ⟨max (max (max x1 x3) (max x5 x6)) (max (max x7 x8) (max x9 (max x10 4))), ?_⟩
  intro x hx h i hbox
  have hx1' : x1 ≤ x := by omega
  have hx3' : x3 ≤ x := by omega
  have hx5' : x5 ≤ x := by omega
  have hx6' : x6 ≤ x := by omega
  have hx7' : x7 ≤ x := by omega
  have hx8' : x8 ≤ x := by omega
  have hx9' : x9 ≤ x := by omega
  have hx10' : x10 ≤ x := by omega
  have hx4 : 4 ≤ x := by omega
  have e1 := hx1 x hx1' h i hbox
  have e3 := hx3 x hx3' h i hbox
  have e5 := hx5 x hx5' h i hbox
  obtain ⟨hL2, hsb⟩ := hx6 x hx6'
  have hLbig := hx8 x hx8'
  have hL1 : 1 ≤ Real.log (x : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hLbig
  have hLlam : (1 / lam + 1) ^ 2 ≤ Real.log (x : ℝ) := le_trans (le_max_right _ _) hLbig
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  obtain ⟨_, hlam04, hexpP⟩ := hx9 x hx9'
  have hP_lam0 : (P : ℝ) ≤ Real.exp (lam0Of x) := by
    rw [Real.rpow_zero, mul_one] at hexpP; linarith
  have hb'_xlam : (Int.natAbs b' : ℝ) < (x : ℝ) ^ lam := lt_of_lt_of_le (by linarith) (hx10 x hx10')
  have hx1_lam : 1 ≤ (x : ℝ) ^ lam := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ x by omega)) hl.le
  have hM : MarksBelow lam (lam0Of x) x (BOf x) :=
    marks_below lam x hL1 hxpos (small_pow5 lam (Real.log (x : ℝ)) hl hL1 hLlam)
  have e2 : MSlice lam η b x k h i ≤ SSlice η b x h i :=
    slice_A2U hb hbe hk hbox.1 (by linarith) hP_lam0 hb'_xlam hx1_lam hM
  obtain ⟨hm, hαR⟩ := alpha_le_Rq b' R hR false hL2 hsb hbox.2.2.2.2
  have hα0 : 0 ≤ (i : ℝ) / mb b' x := div_nonneg (Nat.cast_nonneg _) hm.le
  obtain ⟨hEb, -⟩ := hE' false b' hb' hRC
  obtain ⟨-, hA0, hA1'⟩ := hEb ((i : ℝ) / mb b' x) hα0 hαR
  set A := Afun false b' ((i : ℝ) / mb b' x) with hAdef
  have hApos : 0 ≤ A := le_trans (by positivity) hA0
  have hT0K : (1 - η) * A ≤ K1 := by
    have : (1 - η) * A ≤ 1 * A := mul_le_mul_of_nonneg_right (by linarith) hApos
    linarith
  set L := Real.log (x : ℝ) with hLdef
  set c := L + Real.log η with hcdef
  have hc1 : 1 ≤ c := by
    have h1 : 1 - Real.log η ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLbig
    linarith
  have hc0 : 0 < c := by linarith
  have hlogη : Real.log η ≤ 0 := Real.log_nonpos hη.le (by linarith)
  have hcL : c ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hsmall : (K1 + 1) * (L - c) ≤ ε0 / 2 * c := by
    have hLc : L - c = -Real.log η := by rw [hcdef]; ring
    rw [hLc]
    have h7 : (K1 + 1) * (-Real.log η) / (ε0 / 2) ≤ c := by
      have := hx7 x hx7'; linarith
    have := (div_le_iff₀ (show 0 < ε0 / 2 by positivity)).mp h7
    linarith
  have hPhpos : 0 < (P : ℝ) ^ h := pow_pos hPpos h
  set H := Hstar b' x i / (P : ℝ) ^ h with hHdef
  have hH0 : 0 ≤ H := by
    rw [hHdef]
    refine div_nonneg ?_ hPhpos.le
    unfold Hstar
    exact div_nonneg (mul_nonneg (mul_nonneg (Sb_nonneg b') hxpos.le) (pow_nonneg hm.le i))
      (by positivity)
  have hHL_eq : HL b' x i / (P : ℝ) ^ h = H * L := by
    unfold HL; rw [hHdef, hLdef]; ring
  rw [hHL_eq] at e1 e3 e5
  set W := WSlice lam (lam0Of x) b (BOf x) k h i x with hWdef
  set X := ∑ p ∈ primesI η x, Real.log (p : ℝ) * W (shiftNat b p) with hXdef
  set Y := ∑ p ∈ primesI η x, W (shiftNat b p) with hYdef
  have hYL : X ≤ L * Y := by
    rw [hXdef, hYdef, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    exact mul_le_mul_of_nonneg_right (log_primesI η hη x p hp).2 (WSlice_nonneg _ _ _ _ _ _ _ _ _)
  have hYc : c * Y ≤ X := by
    rw [hXdef, hYdef, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    exact mul_le_mul_of_nonneg_right (log_primesI η hη x p hp).1 (WSlice_nonneg _ _ _ _ _ _ _ _ _)
  set T0 := (1 - η) * A with hT0def
  set e := K * lam⁻¹ * Real.exp (-1 / (3 * lam)) with hedef
  have he0 : 0 ≤ e := by positivity
  have h1' := abs_le.mp e1
  have h5' := abs_le.mp e5
  have hHLpos : 0 ≤ H * L := mul_nonneg hH0 hL0.le
  have hXu : X ≤ (T0 + ε0 / 2) * (H * L) := by
    have h1 : X ≤ MSlice lam η b x k h i + ε' * (H * L) := by linarith [h1'.2]
    have h2 : SSlice η b x h i ≤ T0 * (H * L) + ε' * (H * L) := by linarith [h5'.2]
    have h3 : 2 * ε' ≤ ε0 / 2 := by rw [hε']; linarith
    have h4 : 2 * ε' * (H * L) ≤ (ε0 / 2) * (H * L) := mul_le_mul_of_nonneg_right h3 hHLpos
    linarith
  have hXl : (T0 - e - ε0 / 2) * (H * L) ≤ X := by
    have h1 : MSlice lam η b x k h i - ε' * (H * L) ≤ X := by linarith only [h1'.1]
    have h2 : T0 * (H * L) - ε' * (H * L) ≤ SSlice η b x h i := by linarith only [h5'.1]
    have h3 : SSlice η b x h i ≤ MSlice lam η b x k h i + (e + ε') * (H * L) := e3
    have h4 : (T0 - e - ε0 / 2) * (H * L) = T0 * (H * L) - (e + ε') * (H * L) - 2 * ε' * (H * L) := by
      rw [hε']; ring
    linarith only [h1, h2, h3, h4]
  have hcore := step6_core hL0 hc0 hcL hH0 hT0K he0 hε0p hsmall hYL hYc hXu hXl hε01
  have hrew1 : H * T0 = T0 * H := mul_comm H T0
  rw [hrew1] at hcore
  exact hcore.trans (mul_le_mul_of_nonneg_right (by linarith) hH0)

end

end KcBeyondPbClt.MainPeak
