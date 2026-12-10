import Mathlib
import Conjectures.Goldbach.KcOmegaSlicePoissonTv.Sources.SatheShiftEuler
import Conjectures.Goldbach.KcOmegaSlicePoissonTv.Sources.SatheShiftProp1110A1
import Conjectures.Goldbach.KcOmegaSlicePoissonTv.Sources.SatheShiftProp1110A2U
import Conjectures.Goldbach.KcOmegaSlicePoissonTv.Sources.SatheShiftProp1110A2L
import Conjectures.Goldbach.KcOmegaSlicePoissonTv.Sources.SatheShiftTailTyp
import Conjectures.Goldbach.KcOmegaSlicePoissonTv.Sources.WeightTail
import Conjectures.Goldbach.KcOmegaSlicePoissonTv.Sources.MertensSmooth
import Conjectures.Goldbach.KcOmegaSlicePoissonTv.Sources.BeyondPbCltSliceMainPeakCore

-- Source: KcOmegaBeyondPbClt.SliceMainPeakLower by whyself.
section
namespace KcBeyondPbClt.MainPeak

noncomputable section

open Finset Filter KcSatheShift KcSatheShift.KOA2U KcSatheShift.KOA2L KcSatheShift.KOA2LFull
  KcSatheShift.Tail
open scoped BigOperators Classical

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

end

end KcBeyondPbClt.MainPeak

end
