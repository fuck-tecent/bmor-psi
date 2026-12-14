import Mathlib
import Conjectures.Goldbach.AgfHighdegShanksSevenMitsuiTpTernaryTheorem.ShiftedBox
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.Vaughan
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.SliceSpacing
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.MinorReduction
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.IdealMoments

/-! Minor-arc estimate `minor_estimateA` for any totally-positive shifted box `boxA a X`
(`∀ v, geoConst K7 + 1 ≤ realVal a v`) via Vaughan's identity, Type I shifted differences,
and Type II bilinear slicing. -/

open NumberField Filter CMGold
open scoped Classical

noncomputable section

namespace Shanks7

/-! ### Vaughan decomposition on `boxA a X` -/

private def quotientBoxA (a : 𝓞 K7) (X : ℕ) (I : Ideal (𝓞 K7)) : Finset (𝓞 K7) :=
  if h : I ≠ 0 then (boxA a X).preimage (fun y => gen I * y)
    (mul_right_injective₀ (gen_ne_zero h)).injOn else ∅

private lemma mem_quotientBoxA {a : 𝓞 K7} {X : ℕ} {I : Ideal (𝓞 K7)} {y : 𝓞 K7} (hI : I ≠ 0) :
    y ∈ quotientBoxA a X I ↔ gen I * y ∈ boxA a X := by
  rw [quotientBoxA, dite_eq_left hI, Finset.mem_preimage]

private def vaughanTypeIaA (U : ℕ) (a : 𝓞 K7) (X : ℕ) (t : Fr K7) : ℂ :=
  ∑ I ∈ idealBall K7 U, (idealMu I : ℂ) *
    ∑ y ∈ quotientBoxA a X I, (Real.log (nrm y : ℝ) : ℂ) *
      (bumpA a X (gen I * y) : ℂ) * wave t (gen I * y)

private def vaughanTypeIbA (U : ℕ) (a : 𝓞 K7) (X : ℕ) (t : Fr K7) : ℂ :=
  ∑ I ∈ idealBall K7 (U * U), (vaughanCoeffB U U I : ℂ) *
    ∑ y ∈ quotientBoxA a X I, (bumpA a X (gen I * y) : ℂ) * wave t (gen I * y)

private def vaughanTypeIIA (U M : ℕ) (a : 𝓞 K7) (X : ℕ) (t : Fr K7) : ℂ :=
  ∑ I ∈ (idealBall K7 M).filter (fun I => U < Ideal.absNorm I), (vm I : ℂ) *
    ∑ y ∈ (quotientBoxA a X I).filter (fun y => U < nrm y),
      (vaughanCoeffA U (spanI y) : ℂ) * (bumpA a X (gen I * y) : ℂ) * wave t (gen I * y)

private lemma boxA_divisor_swap (a : 𝓞 K7) (X : ℕ) (t : Fr K7)
    (T : Finset (Ideal (𝓞 K7))) (hT : ∀ I ∈ T, I ≠ 0)
    (P : Ideal (𝓞 K7) → Prop) (F : Ideal (𝓞 K7) → Ideal (𝓞 K7) → ℝ) :
    expSumA (fun x => ∑ I ∈ T.filter (fun I => I ∣ spanI x ∧ P (idealDiv (spanI x) I)),
      F I (idealDiv (spanI x) I)) a X t =
    ∑ I ∈ T, ∑ y ∈ (quotientBoxA a X I).filter (fun y => P (spanI y)),
      (F I (spanI y) : ℂ) * (bumpA a X (gen I * y) : ℂ) * wave t (gen I * y) := by
  unfold expSumA
  conv_lhs =>
    simp only [Complex.ofReal_mul, Complex.ofReal_sum, Finset.sum_mul]
    simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I hI => ?_
  have hI0 := hT I hI
  have hdiv (y : 𝓞 K7) : idealDiv (spanI (gen I * y)) I = spanI y := by
    rw [spanI_mul, spanI_gen, idealDiv_mul_right hI0]
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun y _ => gen I * y) ?_ ?_ ?_ ?_
  · intro y hy
    obtain ⟨hyQ, hyP⟩ := Finset.mem_filter.mp hy
    refine Finset.mem_filter.mpr ⟨(mem_quotientBoxA hI0).mp hyQ, ?_, by rwa [hdiv]⟩
    rw [spanI_mul, spanI_gen]
    exact dvd_mul_right _ _
  · exact fun _ _ _ _ h => mul_left_cancel₀ (gen_ne_zero hI0) h
  · intro x hx
    obtain ⟨hxB, hxI, hxP⟩ := Finset.mem_filter.mp hx
    have hxg : gen I ∣ x := Ideal.span_singleton_le_span_singleton.mp
      (by change spanI x ≤ spanI (gen I); rw [spanI_gen]; exact Ideal.dvd_iff_le.mp hxI)
    obtain ⟨y, rfl⟩ := hxg
    rw [hdiv] at hxP
    exact ⟨y, Finset.mem_filter.mpr ⟨(mem_quotientBoxA hI0).mpr hxB, hxP⟩, rfl⟩
  · intro y _
    rw [hdiv]

private lemma boxA_small_swap {a : 𝓞 K7} {X : ℕ} (t : Fr K7)
    (hn : ∀ x ∈ boxA a X, spanI x ≠ 0)
    (L : ℕ) (F : Ideal (𝓞 K7) → Ideal (𝓞 K7) → ℝ) :
    expSumA (fun x => ∑ I ∈ (idealDivisors (spanI x)).filter (fun I => Ideal.absNorm I ≤ L),
      F I (idealDiv (spanI x) I)) a X t =
    ∑ I ∈ idealBall K7 L, ∑ y ∈ quotientBoxA a X I,
      (F I (spanI y) : ℂ) * (bumpA a X (gen I * y) : ℂ) * wave t (gen I * y) := by
  have h := boxA_divisor_swap a X t (idealBall K7 L) (fun _ hi => (mem_idealBall.mp hi).1)
    (fun _ => True) F
  simp only [and_true, Finset.filter_true] at h
  rw [← h]
  unfold expSumA
  refine Finset.sum_congr rfl fun x hx => ?_
  have he : (idealDivisors (spanI x)).filter (fun I => Ideal.absNorm I ≤ L) =
      (idealBall K7 L).filter (fun I => I ∣ spanI x) := by
    ext I
    simp only [Finset.mem_filter, mem_idealBall, mem_idealDivisors (hn x hx)]
    exact ⟨fun h => ⟨⟨ne_zero_of_dvd_ne_zero (hn x hx) h.1, h.2⟩, h.1⟩,
      fun h => ⟨h.2, h.1.2⟩⟩
  dsimp only
  rw [he]

private lemma boxA_large_swap {U M : ℕ} {a : 𝓞 K7} {X : ℕ} (t : Fr K7)
    (hU : 1 ≤ U) (hX : ∀ x ∈ boxA a X, U < nrm x ∧ nrm x ≤ M * U) :
    expSumA (fun x => ∑ I ∈ (idealDivisors (spanI x)).filter (fun I =>
      U < Ideal.absNorm I ∧ U < Ideal.absNorm (idealDiv (spanI x) I)),
      (vaughanCoeffA U (idealDiv (spanI x) I) : ℝ) * vm I) a X t =
    vaughanTypeIIA U M a X t := by
  let T := (idealBall K7 M).filter (fun I => U < Ideal.absNorm I)
  let P := fun J : Ideal (𝓞 K7) => U < Ideal.absNorm J
  let F := fun I J : Ideal (𝓞 K7) => (vaughanCoeffA U J : ℝ) * vm I
  refine Eq.trans ?_ ((boxA_divisor_swap a X t T
    (fun _ hi => (mem_idealBall.mp (Finset.mem_filter.mp hi).1).1) P F).trans ?_)
  · unfold expSumA
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨hux, hxm⟩ := hX x hx
    have hx0 : spanI x ≠ 0 := by
      intro hz
      have := nrm_eq_zero.mpr (spanI_eq_zero.mp hz)
      omega
    have he : (idealDivisors (spanI x)).filter (fun I =>
        U < Ideal.absNorm I ∧ U < Ideal.absNorm (idealDiv (spanI x) I)) =
        T.filter (fun I => I ∣ spanI x ∧ P (idealDiv (spanI x) I)) := by
      ext I
      simp only [T, P, Finset.mem_filter, mem_idealBall, mem_idealDivisors hx0]
      constructor
      · rintro ⟨hd, hlo, hhi⟩
        have hle : Ideal.absNorm I ≤ M := by
          apply Nat.le_of_mul_le_mul_right _ hU
          calc
            _ ≤ Ideal.absNorm I * Ideal.absNorm (idealDiv (spanI x) I) :=
              Nat.mul_le_mul_left _ hhi.le
            _ = nrm x := by rw [← map_mul, mul_idealDiv hd, absNorm_spanI]
            _ ≤ M * U := hxm
        exact ⟨⟨⟨ne_zero_of_dvd_ne_zero hx0 hd, hle⟩, hlo⟩, hd, hhi⟩
      · rintro ⟨⟨_, hlo⟩, hd, hhi⟩
        exact ⟨hd, hlo, hhi⟩
    dsimp only
    rw [he]
    congr 3
    exact Finset.sum_congr (by ext; simp only [Finset.mem_filter]) (fun _ _ => rfl)
  · unfold vaughanTypeIIA
    refine Finset.sum_congr rfl fun I _ => ?_
    simp only [P, absNorm_spanI, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [F, Complex.ofReal_mul, Complex.ofReal_intCast]
    ring

private lemma vaughan_decompositionA (U M : ℕ) (a : 𝓞 K7) (X : ℕ) (t : Fr K7)
    (hU : 1 ≤ U) (hX : ∀ x ∈ boxA a X, U < nrm x ∧ nrm x ≤ M * U) :
    vSumA a X t = vaughanTypeIaA U a X t - vaughanTypeIbA U a X t - vaughanTypeIIA U M a X t := by
  have hn : ∀ x ∈ boxA a X, spanI x ≠ 0 := by
    intro x hx h
    have h0 := nrm_eq_zero.mpr (spanI_eq_zero.mp h)
    have := (hX x hx).1
    omega
  have ha := boxA_small_swap t hn U
    (fun I J => (idealMu I : ℝ) * Real.log (Ideal.absNorm J : ℝ))
  have hb := boxA_small_swap t hn (U * U) (fun I _ => vaughanCoeffB U U I)
  have ha' : (∑ I ∈ idealBall K7 U, ∑ y ∈ quotientBoxA a X I,
      (((idealMu I : ℝ) * Real.log (Ideal.absNorm (spanI y) : ℝ) : ℝ) : ℂ) *
      (bumpA a X (gen I * y) : ℂ) * wave t (gen I * y)) = vaughanTypeIaA U a X t := by
    unfold vaughanTypeIaA
    simp only [absNorm_spanI, Complex.ofReal_mul, Complex.ofReal_intCast, Finset.mul_sum, mul_assoc]
  have hb' : (∑ I ∈ idealBall K7 (U * U), ∑ y ∈ quotientBoxA a X I,
      (vaughanCoeffB U U I : ℂ) * (bumpA a X (gen I * y) : ℂ) * wave t (gen I * y)) =
      vaughanTypeIbA U a X t := by
    unfold vaughanTypeIbA
    simp only [Finset.mul_sum, mul_assoc]
  rw [← ha.trans ha', ← hb.trans hb', ← boxA_large_swap t hU hX]
  unfold vSumA expSumA
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hv := pointwise_vaughan_identity hU (hn x hx)
    (show U < Ideal.absNorm (spanI x) by rw [absNorm_spanI]; exact (hX x hx).1)
  rw [wt, hv]
  simp only [sub_mul, Complex.ofReal_sub]

/-! ### Type I minor-arc bounds on `boxA a X` -/

private lemma typeI_shift_kernelA (S : Finset (𝓞 K7)) (x b : 𝓞 K7) (t : Fr K7)
    (f : 𝓞 K7 → ℝ) {B : ℝ} (hb : 0 ≤ B)
    (hs : ∀ y ∉ S, f y = 0) (hd : ∀ y, |f (y - b) - f y| ≤ B) :
    ‖∑ y ∈ S, (f y : ℂ) * wave t (x * y)‖ * ‖wave t (x * b) - 1‖ ≤
      2 * (S.card : ℝ) * B := by
  let T := S.image (fun y => y + b)
  let U := T ∪ S
  have hcard : (U.card : ℝ) ≤ 2 * S.card := by
    have hc : U.card ≤ 2 * S.card := by
      have hT : T.card ≤ S.card := Finset.card_image_le
      have hU : U.card ≤ T.card + S.card := Finset.card_union_le _ _
      omega
    exact_mod_cast hc
  have hshift : (∑ y ∈ S, (f y : ℂ) * wave t (x * y)) * wave t (x * b) =
      ∑ y ∈ U, (f (y - b) : ℂ) * wave t (x * y) := by
    have hno : ∀ y ∈ U, y ∉ T → (f (y - b) : ℂ) * wave t (x * y) = 0 := by
      intro y _ hy
      have hn : y - b ∉ S := fun h => hy (Finset.mem_image.mpr ⟨y - b, h, sub_add_cancel _ _⟩)
      rw [hs _ hn, Complex.ofReal_zero, zero_mul]
    rw [← Finset.sum_subset (show T ⊆ U from Finset.subset_union_left) hno, Finset.sum_mul]
    unfold T
    rw [Finset.sum_image (fun _ _ _ _ h => add_right_cancel h)]
    apply Finset.sum_congr rfl
    intro y _
    rw [add_sub_cancel_right, mul_add, wave_add, mul_assoc]
  have hbase : (∑ y ∈ S, (f y : ℂ) * wave t (x * y)) =
      ∑ y ∈ U, (f y : ℂ) * wave t (x * y) := by
    apply Finset.sum_subset Finset.subset_union_right
    intro y _ hn
    rw [hs _ hn, Complex.ofReal_zero, zero_mul]
  rw [← norm_mul, mul_sub, mul_one, hshift, hbase, ← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _y ∈ U, B := by
      apply Finset.sum_le_sum
      intro y _
      rw [← sub_mul, norm_mul, norm_wave, mul_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
      exact hd y
    _ = U.card * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard hb

private lemma typeI_product_diffA {a b p q L D u : ℝ}
    (hL : 0 ≤ L) (hD : 0 ≤ D) (hu : 0 ≤ u) (hq : |q| ≤ 1)
    (hpq : |p - q| ≤ u) (ha : p ≠ 0 → |a| ≤ L) (hb : q ≠ 0 → |b| ≤ L)
    (hab : p ≠ 0 → q ≠ 0 → |a - b| ≤ D * u) :
    |a * p - b * q| ≤ (L + D) * u := by
  have hLu : L * u ≤ (L + D) * u :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD) hu
  by_cases hp0 : p = 0
  · rw [hp0, mul_zero, zero_sub, abs_neg, abs_mul]
    by_cases hq0 : q = 0
    · simp only [hq0, abs_zero, mul_zero]; positivity
    rw [hp0, zero_sub, abs_neg] at hpq
    exact (mul_le_mul (hb hq0) hpq (abs_nonneg _) hL).trans hLu
  by_cases hq0 : q = 0
  · rw [hq0, mul_zero, sub_zero, abs_mul]
    rw [hq0, sub_zero] at hpq
    exact (mul_le_mul (ha hp0) hpq (abs_nonneg _) hL).trans hLu
  rw [show a * p - b * q = a * (p - q) + (a - b) * q by ring, add_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul (ha hp0) hpq (abs_nonneg _) hL)
    ((mul_le_of_le_one_right (abs_nonneg _) hq).trans (hab hp0 hq0))

private lemma typeI_countA {x : 𝓞 K7} (hx : x ≠ 0) {a : 𝓞 K7} {X : ℕ} (hX : 0 < X)
    {S : Finset (𝓞 K7)} (hS : ∀ y, y ∈ S ↔ x * y ∈ boxA a X) :
    (S.card : ℝ) ≤ (3 : ℝ) ^ deg K7 * (X : ℝ) ^ deg K7 := by
  have hcard : S.card ≤ (boxA a X).card :=
    Finset.card_le_card_of_injOn (x * ·) (fun y h => (hS y).mp h)
      (fun _ _ _ _ h => mul_left_cancel₀ hx h)
  rw [card_boxA] at hcard
  rw [← mul_pow]
  exact_mod_cast hcard.trans (Nat.pow_le_pow_left (show 2 * X + 1 ≤ 3 * X by omega) _)

private lemma typeI_inner_boundA {a : 𝓞 K7} {X : ℕ} (hX : 0 < X)
    {x : 𝓞 K7} (hx : x ≠ 0) {S : Finset (𝓞 K7)} (hS : ∀ y, y ∈ S ↔ x * y ∈ boxA a X)
    (t : Fr K7) (i : Idx K7) {L D : ℝ} (hL : 0 ≤ L) (hD : 0 ≤ D)
    (W : 𝓞 K7 → ℝ) (hW : ∀ y, x * y ∈ boxA a X → |W y| ≤ L)
    (hDW : ∀ y z, x * y ∈ boxA a X → x * z ∈ boxA a X →
      |W y - W z| ≤ D * ht (x * y - x * z) / X) :
    ‖∑ y ∈ S, (W y : ℂ) * (bumpA a X (x * y) : ℂ) * wave t (x * y)‖ *
      ‖wave t (nrm x • RingOfIntegers.basis K7 i) - 1‖ ≤
      2 * ((3 : ℝ) ^ deg K7 * (X : ℝ) ^ deg K7) * ((L + D) * ((nrm x : ℝ) / X)) := by
  have hdiv : x ∣ nrm x • RingOfIntegers.basis K7 i := by
    rw [nsmul_eq_mul]
    exact dvd_mul_of_dvd_left (dvd_natCast_nrm x) _
  obtain ⟨b, hb⟩ := hdiv
  let f (y : 𝓞 K7) := W y * bumpA a X (x * y)
  have hs : ∀ y ∉ S, f y = 0 := by
    intro y hy
    exact mul_eq_zero_of_right _ (bumpA_eq_zero_of_notMem_boxA hX (mt (hS y).mpr hy))
  have hm (y : 𝓞 K7) (hy : bumpA a X (x * y) ≠ 0) : x * y ∈ boxA a X :=
    of_not_not (mt (bumpA_eq_zero_of_notMem_boxA hX) hy)
  have hd (y : 𝓞 K7) : |f (y - b) - f y| ≤ (L + D) * ((nrm x : ℝ) / X) := by
    have hht : ht (x * (y - b) - x * y) = (nrm x : ℝ) := by
      rw [mul_sub, sub_sub_cancel_left, ht_neg, ← hb]
      simpa [ht_basis] using ht_zsmul (nrm x) (RingOfIntegers.basis K7 i)
    have hbp := bumpA_lipschitz a X (x * (y - b)) (x * y)
    rw [hht] at hbp
    have hq : |bumpA a X (x * y)| ≤ 1 := by
      rw [abs_of_nonneg (bumpA_nonneg _ _ _)]; exact bumpA_le_one _ _ _
    refine typeI_product_diffA hL hD (by positivity) hq hbp
      (fun h => hW _ (hm _ h)) (fun h => hW _ (hm _ h)) ?_
    intro hp hq'
    have h := hDW _ _ (hm _ hp) (hm _ hq')
    rwa [hht, mul_div_assoc] at h
  have hsum := typeI_shift_kernelA S x b t f (by positivity) hs hd
  simp only [f, Complex.ofReal_mul] at hsum
  rw [hb]
  apply hsum.trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (typeI_countA hx hX hS) (by norm_num)) (by positivity)

private lemma typeI_shiftA (a : 𝓞 K7) (ha : ∀ v, geoConst K7 + 1 ≤ realVal a v) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ X : ℕ, 2 ≤ X → ∀ x : 𝓞 K7, x ≠ 0 →
      ∀ S : Finset (𝓞 K7), (∀ y, y ∈ S ↔ x * y ∈ boxA a X) →
      ∀ (t : Fr K7) (i : Idx K7),
        let E := C * nrm x * Real.log (X : ℝ) * (X : ℝ) ^ deg K7 / X
        let D := ‖wave t (nrm x • RingOfIntegers.basis K7 i) - 1‖
        (‖∑ y ∈ S, (Real.log (nrm y : ℝ) : ℂ) *
          (bumpA a X (x * y) : ℂ) * wave t (x * y)‖ * D ≤ E) ∧
        (‖∑ y ∈ S, (bumpA a X (x * y) : ℂ) * wave t (x * y)‖ * D ≤ E) := by
  let M := ‖emb a‖ + geoConst K7
  have hM : 1 ≤ M := (one_le_geoConst K7).trans (le_add_of_nonneg_left (norm_nonneg _))
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  let D := (deg K7 : ℝ) * geoConst K7
  have hD : 0 ≤ D := mul_nonneg (Nat.cast_nonneg _) (geoConst_pos K7).le
  let A := 1 + (deg K7 : ℝ) * Real.log M + D
  have hA : 0 ≤ A := by
    unfold A
    have := Real.log_nonneg hM
    positivity
  let L := (deg K7 : ℝ) + A / Real.log 2
  let C := max 1 (2 * (3 : ℝ) ^ deg K7 * L)
  refine ⟨C, le_max_left _ _, ?_⟩
  intro X hX x hx S hS t i
  have hX0 : 0 < X := by omega
  have hX1 : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hX2 : (1 : ℝ) ≤ X := by linarith
  have hX3 : (0 : ℝ) < X := Nat.cast_pos.mpr hX0
  have hln := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hX1
  have hln2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  let B := 1 + (deg K7 : ℝ) * Real.log (M * X)
  have hB : 1 ≤ B := le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (one_le_mul_of_one_le_of_one_le hM hX2)))
  have hBL : B + D ≤ L * Real.log X := by
    have hA' : A ≤ A / Real.log 2 * Real.log X := by
      calc
        _ = A / Real.log 2 * Real.log 2 := (div_mul_cancel₀ _ hln2.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hln (div_nonneg hA hln2.le)
    unfold B L
    rw [Real.log_mul hM0.ne' hX3.ne']
    unfold A at *
    linarith only [hA']
  have hE : 2 * ((3 : ℝ) ^ deg K7 * (X : ℝ) ^ deg K7) * ((B + D) * ((nrm x : ℝ) / X)) ≤
      C * nrm x * Real.log (X : ℝ) * (X : ℝ) ^ deg K7 / X := by
    calc
      _ ≤ 2 * ((3 : ℝ) ^ deg K7 * (X : ℝ) ^ deg K7) * ((L * Real.log X) * ((nrm x : ℝ) / X)) := by
        gcongr
      _ = 2 * (3 : ℝ) ^ deg K7 * L * nrm x * Real.log (X : ℝ) * (X : ℝ) ^ deg K7 / X := by ring
      _ ≤ _ := by
        have hc' : 2 * (3 : ℝ) ^ deg K7 * L ≤ C := le_max_right _ _
        gcongr
  have hnrm_pos (y : 𝓞 K7) (hy : x * y ∈ boxA a X) : (0 : ℝ) < nrm y := by
    apply Nat.cast_pos.mpr
    exact Nat.pos_of_ne_zero (nrm_eq_zero.not.mpr
      (right_ne_zero_of_mul (ne_zero_of_mem_boxA ha hX0 hy)))
  have hlog_bd (y : 𝓞 K7) (hy : x * y ∈ boxA a X) : |Real.log (nrm y : ℝ)| ≤ B := by
    have hxn : 1 ≤ nrm x := Nat.pos_of_ne_zero (nrm_eq_zero.not.mpr hx)
    have hle : nrm y ≤ nrm (x * y) := by rw [nrm_mul]; exact Nat.le_mul_of_pos_left _ hxn
    have h := (Nat.cast_le.mpr hle).trans (nrm_boxA_bounds ha hy).2
    have hl := Real.log_le_log (hnrm_pos y hy) h
    rw [Real.log_pow] at hl
    rw [abs_of_nonneg (Real.log_natCast_nonneg _)]
    exact hl.trans (le_add_of_nonneg_left zero_le_one)
  have hlog_diff (y z : 𝓞 K7) (hy : x * y ∈ boxA a X) (hz : x * z ∈ boxA a X) :
      |Real.log (nrm y : ℝ) - Real.log (nrm z : ℝ)| ≤ D * ht (x * y - x * z) / X := by
    have hxn : (nrm x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (nrm_eq_zero.not.mpr hx)
    have h := log_nrm_boxA_sub ha hX0 hy hz
    rw [nrm_mul, nrm_mul, Nat.cast_mul, Nat.cast_mul,
      Real.log_mul hxn (hnrm_pos y hy).ne', Real.log_mul hxn (hnrm_pos z hz).ne'] at h
    simpa only [add_sub_add_left_eq_sub] using h
  constructor
  · apply le_trans _ hE
    exact typeI_inner_boundA hX0 hx hS t i (zero_le_one.trans hB) hD
      (fun y => Real.log (nrm y : ℝ)) hlog_bd hlog_diff
  · apply le_trans _ hE
    have h := typeI_inner_boundA hX0 hx hS t i (zero_le_one.trans hB) hD
      (fun _ => 1) (fun _ _ => by simpa only [abs_one] using hB)
      (fun y z _ _ => by
        rw [sub_self, abs_zero]
        exact div_nonneg (mul_nonneg hD (ht_nonneg _)) hX3.le)
    simpa only [Complex.ofReal_one, one_mul] using h

private lemma typeI_freq7 {q Q X : ℕ} {t : Fr K7}
    (hq : 0 < q) (hqQ : q ≤ Q) (ht : ¬ major Q X t) :
    ∃ i : Idx K7, (Q : ℝ) / X ≤ ‖wave t (q • RingOfIntegers.basis K7 i) - 1‖ := by
  have hn : ¬ width (q • t) ≤ (Q : ℝ) / X := mt (major_of_width_nsmul_le hq hqQ) ht
  rw [width_le_iff (by positivity)] at hn
  push Not at hn
  obtain ⟨i, hi⟩ := hn
  refine ⟨i, ?_⟩
  rw [wave_nsmul, ← wave_nsmul_left]
  exact hi.le.trans ((le_mul_of_one_le_left (norm_nonneg _)
    (by norm_num : (1 : ℝ) ≤ 4)).trans (norm_wave_sub_one_ge _ _))

private lemma typeI_term7 {q Q X d : ℕ} {C Z D : ℝ} {z : ℂ} (hX : 0 < X)
    (hC : 1 ≤ C) (hq : (q : ℝ) ≤ Z) (hD : (Q : ℝ) / X ≤ D)
    (he : ‖z‖ * D ≤ C * q * Real.log (X : ℝ) * (X : ℝ) ^ d / X) :
    ‖z‖ * Q ≤ C * Z * Real.log (X : ℝ) * (X : ℝ) ^ d := by
  have hx : (0 : ℝ) < X := by exact_mod_cast hX
  have ha := (mul_le_mul_of_nonneg_left hD (norm_nonneg z)).trans he
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right hx] at ha
  exact ha.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq (zero_le_one.trans hC))
      (Real.log_natCast_nonneg _)) (by positivity))

private lemma typeI_total7 {B X Q : ℕ} {C H Z : ℝ} (hQ : 1 ≤ Q)
    (hC : 1 ≤ C) (hZ : 0 ≤ Z) (hlog : 1 ≤ Real.log (X : ℝ))
    (hlarge : H * C * Z ^ 3 * Real.log (X : ℝ) * Real.log (X : ℝ) ^ B ≤ (Q : ℝ))
    (T : Finset (Ideal (𝓞 K7))) (hcard : (T.card : ℝ) ≤ H * Z)
    (a f : Ideal (𝓞 K7) → ℂ)
    (ha : ∀ I ∈ T, ‖a I‖ ≤ Z)
    (hf : ∀ I ∈ T, ‖f I‖ * Q ≤ C * Z * Real.log (X : ℝ) * (X : ℝ) ^ deg K7) :
    ‖∑ I ∈ T, a I * f I‖ ≤ skipBound K7 B X := by
  have hq : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hl := zero_lt_one.trans_le hlog
  apply le_of_mul_le_mul_right _ hq
  calc
    _ ≤ (∑ I ∈ T, ‖a I * f I‖) * (Q : ℝ) :=
      mul_le_mul_of_nonneg_right (norm_sum_le _ _) hq.le
    _ ≤ ∑ _I ∈ T, Z * (C * Z * Real.log (X : ℝ) * (X : ℝ) ^ deg K7) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun I hI => ?_
      rw [norm_mul, mul_assoc]
      exact mul_le_mul (ha I hI) (hf I hI) (by positivity) hZ
    _ ≤ H * Z * (Z * (C * Z * Real.log (X : ℝ) * (X : ℝ) ^ deg K7)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ ≤ _ := by
      rw [skipBound, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hl _)]
      convert mul_le_mul_of_nonneg_right hlarge (show 0 ≤ (X : ℝ) ^ deg K7 by positivity)
        using 1 <;> ring

private lemma typeI_boundA (a : 𝓞 K7) (ha : ∀ v, geoConst K7 + 1 ≤ realVal a v) (B D : ℕ) :
    ∃ A : ℕ, ∀ᶠ X : ℕ in atTop, ∀ t : Fr K7, ¬ major (scale A X) X t →
      ‖vaughanTypeIaA (scale D X) a X t‖ ≤ skipBound K7 B X ∧
      ‖vaughanTypeIbA (scale D X) a X t‖ ≤ skipBound K7 B X := by
  obtain ⟨C, hC, hshift⟩ := typeI_shiftA a ha
  obtain ⟨H, hH, hcard⟩ := card_idealBall_le K7
  let A := D * 2 * 3 + 1 + B + 1
  refine ⟨A, ?_⟩
  filter_upwards [Minor.log_ge 1, eventually_ge_atTop 2,
    Minor.scale_large (D * 2 * 3 + 1 + B) (H * C)] with X hlog hX hscale
  intro t ht
  let U := scale D X
  let Q := scale A X
  let Z := Real.log (X : ℝ) ^ (D * 2)
  have hZ : 1 ≤ Z := one_le_pow₀ hlog
  have hZ0 := zero_le_one.trans hZ
  have hQ : 1 ≤ Q := Minor.scale_pos A hlog
  have hlarge : H * C * Z ^ 3 * Real.log (X : ℝ) * Real.log (X : ℝ) ^ B ≤ (Q : ℝ) := by
    rw [pow_add _ _ B, pow_succ _ (D * 2 * 3), pow_mul _ _ 3] at hscale
    dsimp [Z, Q, A]
    convert hscale using 1; ring
  have hU2 : ((U * U : ℕ) : ℝ) ≤ Z := by
    rw [Nat.cast_mul, ← sq]; dsimp [Z]; rw [pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Minor.scale_le D X) _
  have hU : (U : ℝ) ≤ Z := (Nat.cast_le.mpr (Nat.le_mul_self U)).trans hU2
  have hUQ : U * U ≤ Q :=
    (Nat.le_floor hU2).trans (Minor.scale_mono hlog (by unfold A; omega : D * 2 ≤ A))
  have hcard' (M : ℕ) (hm : (M : ℝ) ≤ Z) : ((idealBall K7 M).card : ℝ) ≤ H * Z :=
    (hcard M).trans (mul_le_mul_of_nonneg_left hm (zero_le_one.trans hH))
  have hshort (I : Ideal (𝓞 K7)) (hi : I ∈ idealBall K7 (U * U)) :
      (‖∑ y ∈ quotientBoxA a X I, (Real.log (nrm y : ℝ) : ℂ) *
        (bumpA a X (gen I * y) : ℂ) * wave t (gen I * y)‖ * Q ≤
        C * Z * Real.log (X : ℝ) * (X : ℝ) ^ deg K7) ∧
      (‖∑ y ∈ quotientBoxA a X I, (bumpA a X (gen I * y) : ℂ) * wave t (gen I * y)‖ * Q ≤
        C * Z * Real.log (X : ℝ) * (X : ℝ) ^ deg K7) := by
    obtain ⟨h0, hu⟩ := mem_idealBall.mp hi
    have hp : 0 < nrm (gen I) := (nrm_gen I).symm ▸ absNorm_pos h0
    have hq : nrm (gen I) ≤ U * U := (nrm_gen I).trans_le hu
    have hqZ : (nrm (gen I) : ℝ) ≤ Z := (Nat.cast_le.mpr hq).trans hU2
    obtain ⟨i, hphase⟩ := typeI_freq7 hp (hq.trans hUQ) ht
    obtain ⟨ha', hb'⟩ := hshift X hX (gen I) (gen_ne_zero h0) (quotientBoxA a X I)
      (fun _ => mem_quotientBoxA h0) t i
    have hpX : 0 < X := by omega
    exact ⟨typeI_term7 hpX hC hqZ hphase ha', typeI_term7 hpX hC hqZ hphase hb'⟩
  constructor
  · unfold vaughanTypeIaA
    refine typeI_total7 hQ hC hZ0 hlog hlarge _ (hcard' U hU) _ _ ?_ ?_
    · intro I _
      rw [Complex.norm_intCast]
      exact le_trans (by exact_mod_cast idealMu_abs_le_one I) hZ
    · intro I hi
      obtain ⟨h0, hu⟩ := mem_idealBall.mp hi
      exact (hshort I (mem_idealBall.mpr ⟨h0, hu.trans (Nat.le_mul_self U)⟩)).1
  · unfold vaughanTypeIbA
    refine typeI_total7 hQ hC hZ0 hlog hlarge _ (hcard' (U * U) hU2) _ _ ?_
      (fun I hi => (hshort I hi).2)
    intro I hi
    obtain ⟨h0, hu⟩ := mem_idealBall.mp hi
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hp : 0 < (Ideal.absNorm I : ℝ) := by exact_mod_cast absNorm_pos h0
    exact (abs_vaughanCoeffB_le h0).trans
      ((Real.log_le_sub_one_of_pos hp).trans ((sub_le_self _ zero_le_one).trans
        ((Nat.cast_le.mpr hu).trans hU2)))

/-! ### Type II bilinear slicing on `boxA a X` -/

private lemma shift_sum_one7 {M : ℕ} (hht : ht (1 : 𝓞 K7) ≤ M) (f : 𝓞 K7 → ℂ)
    (hs : ∀ m, f m ≠ 0 → ht m ≤ 2 * (M : ℝ)) :
    ∑ m ∈ cube K7 (4 * M), f (m + 1) = ∑ m ∈ cube K7 (4 * M), f m := by
  refine Finset.sum_bij_ne_zero (fun m _ _ => m + 1) ?_ ?_ ?_ (fun _ _ _ => rfl)
  · intro m _ hm
    apply mem_cube.mpr; push_cast
    linarith [hs _ hm, Nat.cast_nonneg (α := ℝ) M]
  · intro m _ _ n _ _ h; exact add_right_cancel h
  · intro m _ hm
    have hmem : m - 1 ∈ cube K7 (4 * M) := by
      apply mem_cube.mpr; push_cast
      linarith [hs m hm, ht_sub_le m 1, Nat.cast_nonneg (α := ℝ) M]
    exact ⟨m - 1, hmem, by simpa using hm, sub_add_cancel _ _⟩

private lemma first_difference7 {M : ℕ} {A : ℝ} (hht : ht (1 : 𝓞 K7) ≤ M)
    (u : Fr K7) (f : 𝓞 K7 → ℝ) (hs : ∀ m, f m ≠ 0 → ht m ≤ 2 * (M : ℝ))
    (hd : ∀ m, |f m - f (m + 1)| ≤ A / M) :
    ‖∑ m ∈ cube K7 (4 * M), (f m : ℂ) * wave u m‖ * ‖u 1‖ ≤
      ((cube K7 (4 * M)).card : ℝ) * (A / M) := by
  have hsh := shift_sum_one7 hht (fun m => (f m : ℂ) * wave u m)
    (fun m hm => hs m (fun h => hm (by simp [h])))
  have he : (∑ m ∈ cube K7 (4 * M), (f m : ℂ) * wave u m) * (wave u 1 - 1) =
      ∑ m ∈ cube K7 (4 * M), ((f m - f (m + 1) : ℝ) : ℂ) * wave u (m + 1) := by
    rw [mul_sub, mul_one, Finset.sum_mul, ← hsh, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [wave_add, Complex.ofReal_sub]; ring
  have hn : ‖u 1‖ ≤ ‖wave u 1 - 1‖ := by
    linarith only [norm_wave_sub_one_ge u 1, norm_nonneg (u 1)]
  calc
    _ ≤ ‖∑ m ∈ cube K7 (4 * M), (f m : ℂ) * wave u m‖ * ‖wave u 1 - 1‖ :=
      mul_le_mul_of_nonneg_left hn (norm_nonneg _)
    _ = ‖∑ m ∈ cube K7 (4 * M), ((f m - f (m + 1) : ℝ) : ℂ) * wave u (m + 1)‖ :=
      by rw [← norm_mul, he]
    _ ≤ ∑ _m ∈ cube K7 (4 * M), A / M := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
      rw [norm_mul, norm_wave, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact hd m
    _ = _ := by simp

private lemma weighted_loss7 {M : ℕ} {A P : ℝ} (hht : ht (1 : 𝓞 K7) ≤ M)
    (hM : 1 ≤ M) (hA : 1 ≤ A) (hP : 1 ≤ P) (u : Fr K7) (f : 𝓞 K7 → ℝ)
    (hf : ∀ m, |f m| ≤ 1) (hs : ∀ m, f m ≠ 0 → ht m ≤ 2 * (M : ℝ))
    (hd : ∀ m, |f m - f (m + 1)| ≤ A / M) :
    ‖∑ m ∈ cube K7 (4 * M), (f m : ℂ) * wave u m‖ ≤
      (A * 9 ^ deg K7) * (M : ℝ) ^ deg K7 * Slice.loss u M P 1 := by
  have hP0 : 0 < P := by linarith
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hcard := Slice.card_cube_le_four K7 hM (le_refl (4 * M))
  unfold Slice.loss
  split
  · rw [mul_one]
    calc
      _ ≤ ∑ _m ∈ cube K7 (4 * M), (1 : ℝ) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
        rw [norm_mul, norm_wave, mul_one, Complex.norm_real, Real.norm_eq_abs]
        exact hf m
      _ = ((cube K7 (4 * M)).card : ℝ) := by simp
      _ ≤ (9 : ℝ) ^ deg K7 * (M : ℝ) ^ deg K7 := hcard
      _ ≤ A * (9 ^ deg K7 * (M : ℝ) ^ deg K7) := le_mul_of_one_le_left (by positivity) hA
      _ = _ := by ring
  · next h =>
    have hlt : P / M < ‖u 1‖ := lt_of_not_ge h
    calc
      _ ≤ ((cube K7 (4 * M)).card : ℝ) * (A / M) / (P / M) :=
        (le_div_iff₀ (by positivity)).mpr
          ((mul_le_mul_of_nonneg_left hlt.le (norm_nonneg _)).trans (first_difference7 hht u f hs hd))
      _ = A * ((cube K7 (4 * M)).card : ℝ) * (1 / P) := by field_simp
      _ ≤ A * (9 ^ deg K7 * (M : ℝ) ^ deg K7) * (1 / P) := by gcongr
      _ = _ := by ring

private lemma product_diff7 {a b x y : ℝ} (ha : |a| ≤ 1) (hy : |y| ≤ 1) :
    |a * x - b * y| ≤ |x - y| + |a - b| := by
  rw [show a * x - b * y = a * (x - y) + (a - b) * y by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) ha)
    (mul_le_of_le_one_right (abs_nonneg _) hy)

private lemma bumpA_abs_le_one (a : 𝓞 K7) (X : ℕ) (x : 𝓞 K7) : |bumpA a X x| ≤ 1 := by
  rw [abs_of_nonneg (bumpA_nonneg _ _ _)]
  exact bumpA_le_one _ _ _

private lemma step_boundA {X M C Y : ℕ} (hX : 0 < X) (hM : 1 ≤ M)
    (hlen : M * Y ≤ C * X) (a : 𝓞 K7) (m : 𝓞 K7) {y : 𝓞 K7} (hy : y ∈ cube K7 Y) :
    |bumpA a X (m * y) - bumpA a X ((m + 1) * y)| ≤ (C : ℝ) / M := by
  refine (bumpA_lipschitz _ _ _ _).trans ?_
  rw [show m * y - (m + 1) * y = -y by ring, ht_neg,
    div_le_div_iff₀ (by exact_mod_cast hX) (by exact_mod_cast hM), mul_comm]
  exact (mul_le_mul_of_nonneg_left (mem_cube.mp hy) (Nat.cast_nonneg _)).trans
    (by exact_mod_cast hlen)

private def sliceKernelA (a : 𝓞 K7) (X : ℕ) (t : Fr K7) (m y : 𝓞 K7) : ℂ :=
  (bumpA a X (m * y) : ℂ) * wave t (m * y)

private def corrConst7 (C : ℕ) : ℝ :=
  (1 + ht (1 : 𝓞 K7) + 2 * C) * 9 ^ deg K7

private lemma corrConst7_pos (C : ℕ) : 0 < corrConst7 C := by
  unfold corrConst7; have := ht_nonneg (1 : 𝓞 K7); positivity

private lemma correlation_boundA {X M C Y : ℕ} {P : ℝ} (hX : 0 < X) (hM : 1 ≤ M)
    (hht : ht (1 : 𝓞 K7) ≤ M) (hlen : M * Y ≤ C * X) (hP : 1 ≤ P)
    (a : 𝓞 K7) (t : Fr K7) {y z : 𝓞 K7} (hy : y ∈ cube K7 Y) (hz : z ∈ cube K7 Y) :
    ‖∑ m ∈ cube K7 (4 * M), (bumpA 0 (2 * M) m : ℂ) *
      sliceKernelA a X t m y * star (sliceKernelA a X t m z)‖ ≤
      corrConst7 C * (M : ℝ) ^ deg K7 * Slice.loss t M P (y - z) := by
  let f (m : 𝓞 K7) := bumpA 0 (2 * M) m * (bumpA a X (m * y) * bumpA a X (m * z))
  have h1 (m : 𝓞 K7) : |bumpA a X (m * y) * bumpA a X (m * z)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (bumpA_abs_le_one _ _ _)).trans
      (bumpA_abs_le_one _ _ _)
  have hf (m : 𝓞 K7) : |f m| ≤ 1 := by
    rw [show f m = _ from rfl, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (bumpA_abs_le_one _ _ _)).trans (h1 m)
  have hs (m : 𝓞 K7) (hm : f m ≠ 0) : ht m ≤ 2 * (M : ℝ) := by
    have hmem : m ∈ boxA 0 (2 * M) := by
      by_contra h
      exact hm (by simp [f, bumpA_eq_zero_of_notMem_boxA (by omega : 0 < 2 * M) h])
    simpa [centerA] using mem_boxA.mp hmem
  have hd (m : 𝓞 K7) : |f m - f (m + 1)| ≤ (1 + ht (1 : 𝓞 K7) + 2 * C) / M := by
    have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
    have h0 := bumpA_lipschitz 0 (2 * M) m (m + 1)
    rw [show m - (m + 1) = -1 by ring, ht_neg, Nat.cast_mul, Nat.cast_ofNat] at h0
    refine (product_diff7 (bumpA_abs_le_one _ _ _) (h1 (m + 1))).trans ?_
    have h2 := product_diff7 (a := bumpA a X (m * y)) (b := bumpA a X ((m + 1) * y))
      (x := bumpA a X (m * z)) (y := bumpA a X ((m + 1) * z))
      (bumpA_abs_le_one _ _ _) (bumpA_abs_le_one _ _ _)
    have h3 := h2.trans (add_le_add (step_boundA hX hM hlen a m hz)
      (step_boundA hX hM hlen a m hy))
    refine (add_le_add h3 h0).trans ?_
    field_simp
    linarith [ht_nonneg (1 : 𝓞 K7)]
  have he (m : 𝓞 K7) :
      (bumpA 0 (2 * M) m : ℂ) * sliceKernelA a X t m y * star (sliceKernelA a X t m z) =
        (f m : ℂ) * wave (mulFr t (y - z)) m := by
    rw [wave_mulFr, mul_comm (y - z), mul_sub, wave_sub]
    simp only [sliceKernelA, f, Complex.ofReal_mul, Complex.star_def, map_mul, Complex.conj_ofReal]
    ring
  rw [Finset.sum_congr rfl (fun m _ => he m)]
  have hA : 1 ≤ 1 + ht (1 : 𝓞 K7) + 2 * C := by
    linarith [ht_nonneg (1 : 𝓞 K7), Nat.cast_nonneg (α := ℝ) C]
  have hb := weighted_loss7 hht hM hA hP (mulFr t (y - z)) f hf hs hd
  simpa only [Slice.loss, mulFr_apply, mul_one, corrConst7] using hb

private lemma expand_moment7 {α β : Type} (S : Finset α) (T : Finset β) (w : α → ℝ)
    (b : β → ℂ) (f : α → β → ℂ) :
    ((∑ m ∈ S, w m * ‖∑ y ∈ T, b y * f m y‖ ^ 2 : ℝ) : ℂ) =
      ∑ y ∈ T, ∑ z ∈ T, b y * star (b z) *
        ∑ m ∈ S, (w m : ℂ) * f m y * star (f m z) := by
  have he (m : α) : ((w m * ‖∑ y ∈ T, b y * f m y‖ ^ 2 : ℝ) : ℂ) =
      ∑ y ∈ T, ∑ z ∈ T, b y * star (b z) * ((w m : ℂ) * f m y * star (f m z)) := by
    rw [Complex.ofReal_mul, Complex.sq_norm, ← Complex.mul_conj, map_sum,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [map_mul, Complex.star_def]; ring
  rw [Complex.ofReal_sum, Finset.sum_congr rfl (fun m _ => he m), Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm

private lemma schur_rows7 {β : Type} (T : Finset β) (b : β → ℂ) (G : β → β → ℝ)
    (hG : ∀ y z, 0 ≤ G y z) (hsym : ∀ y z, G y z = G z y)
    {R : ℝ} (hrow : ∀ y ∈ T, ∑ z ∈ T, G y z ≤ R) :
    ∑ y ∈ T, ∑ z ∈ T, ‖b y‖ * ‖b z‖ * G y z ≤ (∑ y ∈ T, ‖b y‖ ^ 2) * R := by
  have h1 : ∑ y ∈ T, ∑ z ∈ T, ‖b y‖ ^ 2 * G y z ≤ (∑ y ∈ T, ‖b y‖ ^ 2) * R := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun y hy => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hrow y hy) (by positivity)
  have h2 : ∑ y ∈ T, ∑ z ∈ T, ‖b z‖ ^ 2 * G y z =
      ∑ y ∈ T, ∑ z ∈ T, ‖b y‖ ^ 2 * G y z := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    rw [hsym]
  have h3 : 2 * (∑ y ∈ T, ∑ z ∈ T, ‖b y‖ * ‖b z‖ * G y z) ≤
      (∑ y ∈ T, ∑ z ∈ T, ‖b y‖ ^ 2 * G y z) + ∑ y ∈ T, ∑ z ∈ T, ‖b z‖ ^ 2 * G y z := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => ?_
    linarith only [mul_nonneg (sq_nonneg (‖b y‖ - ‖b z‖)) (hG y z)]
  linarith only [h1, h2, h3]

private lemma moment_le7 {α β : Type} (S : Finset α) (T : Finset β) (w : α → ℝ) (b : β → ℂ)
    (f : α → β → ℂ) (G : β → β → ℝ) (hG : ∀ y z, 0 ≤ G y z)
    (hsym : ∀ y z, G y z = G z y)
    (hcorr : ∀ y ∈ T, ∀ z ∈ T, ‖∑ m ∈ S, (w m : ℂ) * f m y * star (f m z)‖ ≤ G y z)
    {R : ℝ} (hrow : ∀ y ∈ T, ∑ z ∈ T, G y z ≤ R) :
    ∑ m ∈ S, w m * ‖∑ y ∈ T, b y * f m y‖ ^ 2 ≤ (∑ y ∈ T, ‖b y‖ ^ 2) * R := by
  have h := Complex.re_le_norm ((∑ m ∈ S, w m * ‖∑ y ∈ T, b y * f m y‖ ^ 2 : ℝ) : ℂ)
  rw [Complex.ofReal_re, expand_moment7] at h
  refine h.trans (le_trans ?_ (schur_rows7 T b G hG hsym hrow))
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y hy => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z hz => ?_)
  rw [norm_mul, norm_mul, norm_star]
  exact mul_le_mul_of_nonneg_left (hcorr y hy z hz) (by positivity)

private lemma expand_cutoffA {M : ℕ} (hM : 1 ≤ M) (g : 𝓞 K7 → ℂ) :
    ∑ m ∈ cube K7 M, ‖g m‖ ^ 2 ≤
      2 * ∑ m ∈ cube K7 (4 * M), bumpA 0 (2 * M) m * ‖g m‖ ^ 2 := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hsub : cube K7 M ⊆ cube K7 (4 * M) := by
    intro x hx
    exact mem_cube.mpr ((mem_cube.mp hx).trans (by push_cast; linarith))
  rw [Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun m _ _ => mul_nonneg (by norm_num) (mul_nonneg (bumpA_nonneg _ _ _) (sq_nonneg _))))
  refine Finset.sum_le_sum fun m hm => ?_
  rw [← mul_assoc]
  apply le_mul_of_one_le_left (sq_nonneg _)
  have h : ht m / (2 * (M : ℝ)) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mem_cube.mp hm]
  simp only [bumpA, centerA, zero_mul, sub_zero, Nat.cast_mul, Nat.cast_ofNat]
  linarith only [h, le_max_right 0 (1 - ht m / (2 * (M : ℝ)))]

private lemma bilinear_sqA {X M C Y : ℕ} {P R : ℝ} (hX : 0 < X) (hM : 1 ≤ M)
    (hht : ht (1 : 𝓞 K7) ≤ M) (hlen : M * Y ≤ C * X) (hP : 1 ≤ P)
    (a0 : 𝓞 K7) (t : Fr K7) (a b : 𝓞 K7 → ℂ)
    (hrow : ∀ y ∈ cube K7 Y, ∑ z ∈ cube K7 Y, Slice.loss t M P (y - z) ≤ R) :
    ‖∑ m ∈ cube K7 M, ∑ y ∈ cube K7 Y,
      a m * b y * (bumpA a0 X (m * y) : ℂ) * wave t (m * y)‖ ^ 2 ≤
      (∑ m ∈ cube K7 M, ‖a m‖ ^ 2) *
        (2 * ((∑ y ∈ cube K7 Y, ‖b y‖ ^ 2) * (corrConst7 C * (M : ℝ) ^ deg K7 * R))) := by
  let g (m : 𝓞 K7) := ∑ y ∈ cube K7 Y, b y * sliceKernelA a0 X t m y
  let G (y z : 𝓞 K7) := corrConst7 C * (M : ℝ) ^ deg K7 * Slice.loss t M P (y - z)
  have hscale : 0 ≤ corrConst7 C * (M : ℝ) ^ deg K7 :=
    mul_nonneg (corrConst7_pos C).le (by positivity)
  have hG (y z : 𝓞 K7) : 0 ≤ G y z := mul_nonneg hscale (Slice.loss_nonneg _ _ hP _)
  have hsym (y z : 𝓞 K7) : G y z = G z y := by
    unfold G; rw [← neg_sub z y, Slice.loss_neg]
  have hGsum (y : 𝓞 K7) (hy : y ∈ cube K7 Y) :
      ∑ z ∈ cube K7 Y, G y z ≤ corrConst7 C * (M : ℝ) ^ deg K7 * R := by
    unfold G; rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hrow y hy) hscale
  have hmoment := moment_le7 (cube K7 (4 * M)) (cube K7 Y) (bumpA 0 (2 * M)) b
    (sliceKernelA a0 X t) G hG hsym
    (fun _ hy _ hz => correlation_boundA hX hM hht hlen hP a0 t hy hz) hGsum
  have he (m : 𝓞 K7) : ∑ y ∈ cube K7 Y,
      a m * b y * (bumpA a0 X (m * y) : ℂ) * wave t (m * y) = a m * g m := by
    unfold g; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold sliceKernelA; ring
  rw [Finset.sum_congr rfl (fun m _ => he m)]
  calc
    _ ≤ (∑ m ∈ cube K7 M, ‖a m‖ * ‖g m‖) ^ 2 := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      simpa only [norm_mul] using norm_sum_le (cube K7 M) (fun m => a m * g m)
    _ ≤ (∑ m ∈ cube K7 M, ‖a m‖ ^ 2) * ∑ m ∈ cube K7 M, ‖g m‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((expand_cutoffA hM g).trans (mul_le_mul_of_nonneg_left hmoment (by norm_num))) (by positivity)

private def blockConst7 (C : ℕ) : ℝ :=
  2 * corrConst7 C * (1 + 9 ^ deg K7)

private lemma block_row7 {Q X M Y C : ℕ} {P : ℝ} {t : Fr K7}
    (hX : 0 < X) (hP : 1 ≤ P) (hPdeg : (9 : ℝ) ^ deg K7 ≤ P)
    (hM : 8 * P ^ 5 ≤ M) (hY : P ^ 2 ≤ Y) (hlen : M * Y ≤ C * X)
    (hQ : 2 * P ^ (2 * deg K7 + 4) ≤ Q) (ht : ¬ major Q X t) :
    ∃ D : ℝ, 0 < D ∧
      (∀ y ∈ cube K7 Y, ∑ z ∈ cube K7 Y, Slice.loss t M P (y - z) ≤
        (1 + (9 : ℝ) ^ deg K7) * (Y : ℝ) ^ deg K7 / D) ∧
      ((M : ℝ) * Y) ^ (deg K7 * 2) * P ≤ (((C : ℝ) + 1) * X) ^ (deg K7 * 2) * D := by
  have hP0 : 0 < P := by linarith
  by_cases h : (X : ℝ) ≤ P * M * Y
  · refine ⟨P, hP0, fun _ hy => Slice.row_minor hX hP hPdeg hM hY h hQ ht hy, ?_⟩
    have hle : (M : ℝ) * Y ≤ (C : ℝ) * X := by exact_mod_cast hlen
    have hle' : (M : ℝ) * Y ≤ ((C : ℝ) + 1) * X := by linarith [Nat.cast_nonneg (α := ℝ) X]
    gcongr
  · have hY1 : 1 ≤ Y := by exact_mod_cast (one_le_pow₀ hP).trans hY
    refine ⟨1, zero_lt_one, fun y _ => ?_, ?_⟩
    · rw [div_one]; exact Slice.row_trivial t M hP hY1 y
    · have hpow : P ≤ P ^ (deg K7 * 2) := by
        simpa using pow_le_pow_right₀ hP (show 1 ≤ deg K7 * 2 by have := deg_pos K7; omega)
      have hprod : (M : ℝ) * Y * P ≤ ((C : ℝ) + 1) * X := by
        linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) C) (Nat.cast_nonneg (α := ℝ) X)]
      rw [mul_one]
      calc
        _ ≤ ((M : ℝ) * Y) ^ (deg K7 * 2) * P ^ (deg K7 * 2) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = ((M : ℝ) * Y * P) ^ (deg K7 * 2) := (mul_pow _ _ _).symm
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hprod _

private lemma typeII_boundA (a0 : 𝓞 K7) (B C : ℕ) :
    ∃ D A : ℕ, ∀ᶠ X : ℕ in atTop, ∀ M Y : ℕ,
      scale D X ≤ M → scale D X ≤ Y → M * Y ≤ C * X →
      ∀ a b : 𝓞 K7 → ℂ,
      (∑ m ∈ cube K7 M, ‖a m‖ ^ 2) ≤ (M : ℝ) ^ deg K7 * (Real.log (X : ℝ)) ^ C →
      (∑ y ∈ cube K7 Y, ‖b y‖ ^ 2) ≤ (Y : ℝ) ^ deg K7 * (Real.log (X : ℝ)) ^ C →
      ∀ t : Fr K7, ¬ major (scale A X) X t →
      ‖∑ m ∈ cube K7 M, ∑ y ∈ cube K7 Y,
        a m * b y * (bumpA a0 X (m * y) : ℂ) * wave t (m * y)‖ ≤ skipBound K7 B X := by
  let H := B * 2 + C * 2 + 1
  refine ⟨H * 5 + 1, H * (2 * deg K7 + 4) + 1, ?_⟩
  filter_upwards [eventually_gt_atTop 0, Minor.log_ge 1, Minor.log_ge (9 ^ deg K7),
    Minor.log_ge (ht (1 : 𝓞 K7)),
    Minor.log_ge (blockConst7 C * ((C : ℝ) + 1) ^ (deg K7 * 2)),
    Minor.scale_large (H * 5) 8, Minor.scale_large (H * (2 * deg K7 + 4)) 2]
    with X hX hlog hdeg hht hconst hsize hmajor
  intro M Y hM hY hlen a b ha hb t hminor
  let L := Real.log (X : ℝ)
  let P := L ^ H
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one hlog
  have hLP : L ≤ P := by simpa using pow_le_pow_right₀ hlog (show 1 ≤ H by unfold H; omega)
  have hP : 1 ≤ P := hlog.trans hLP
  have hP0 : 0 < P := hL.trans_le hLP
  rw [pow_mul] at hsize hmajor
  have hM' : 8 * P ^ 5 ≤ M := hsize.trans (by exact_mod_cast hM)
  have hY' : P ^ 2 ≤ Y := by
    have h1 : 8 * P ^ 5 ≤ Y := hsize.trans (by exact_mod_cast hY)
    linarith [pow_le_pow_right₀ hP (by decide : 2 ≤ 5), pow_nonneg hP0.le 5]
  have hht' : ht (1 : 𝓞 K7) ≤ M := by
    have h1 : P ≤ P ^ 5 := by simpa using pow_le_pow_right₀ hP (by decide : 1 ≤ 5)
    linarith only [hht.trans hLP, h1, hP0, hM']
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ M := by linarith [one_le_pow₀ (n := 5) hP]
    exact_mod_cast this
  obtain ⟨D, hD, hrow, hprod⟩ := block_row7 hX hP (hdeg.trans hLP) hM' hY' hlen hmajor hminor
  have hbound := bilinear_sqA hX hM1 hht' hlen hP a0 t a b hrow
  have hratio : ((M : ℝ) * Y) ^ (deg K7 * 2) * P / D ≤ (((C : ℝ) + 1) * X) ^ (deg K7 * 2) :=
    (div_le_iff₀ hD).mpr hprod
  have hcorr_nn : 0 ≤ corrConst7 C := (corrConst7_pos C).le
  have hconst_nn : 0 ≤ blockConst7 C := by unfold blockConst7; positivity
  have hs : ‖∑ m ∈ cube K7 M, ∑ y ∈ cube K7 Y,
      a m * b y * (bumpA a0 X (m * y) : ℂ) * wave t (m * y)‖ ^ 2 * P ≤
      blockConst7 C * ((C : ℝ) + 1) ^ (deg K7 * 2) * (X : ℝ) ^ (deg K7 * 2) *
        Real.log (X : ℝ) ^ (C * 2) := by
    refine (mul_le_mul_of_nonneg_right hbound hP0.le).trans ?_
    calc
      _ ≤ ((M : ℝ) ^ deg K7 * Real.log (X : ℝ) ^ C) *
          (2 * (((Y : ℝ) ^ deg K7 * Real.log (X : ℝ) ^ C) *
            (corrConst7 C * (M : ℝ) ^ deg K7 *
              ((1 + (9 : ℝ) ^ deg K7) * (Y : ℝ) ^ deg K7 / D)))) * P := by gcongr
      _ = blockConst7 C * (((M : ℝ) * Y) ^ (deg K7 * 2) * P / D) *
          Real.log (X : ℝ) ^ (C * 2) := by
        unfold blockConst7; rw [mul_pow, pow_mul, pow_mul, pow_mul]; ring
      _ ≤ blockConst7 C * (((C : ℝ) + 1) * X) ^ (deg K7 * 2) *
          Real.log (X : ℝ) ^ (C * 2) := by gcongr
      _ = _ := by rw [mul_pow, ← mul_assoc (blockConst7 C)]
  apply (sq_le_sq₀ (norm_nonneg _) (Minor.skip_nonneg K7 B X)).mp
  apply le_of_mul_le_mul_right _ hP0
  refine hs.trans ?_
  calc
    _ ≤ L * (X : ℝ) ^ (deg K7 * 2) * L ^ (C * 2) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hconst (by positivity)) (by positivity)
    _ = skipBound K7 B X ^ 2 * P := by
      change _ = ((X : ℝ) ^ deg K7 / L ^ B) ^ 2 * L ^ (B * 2 + C * 2 + 1)
      rw [pow_succ L (B * 2 + C * 2), pow_add, pow_mul L B, pow_mul (X : ℝ)]
      field_simp

/-! ### Dyadic assembly into `minor_estimateA` -/

private lemma expandA {a0 : 𝓞 K7} {X U P Y : ℕ} {H : ℝ} (t : Fr K7) (hX : 0 < X)
    (W : Finset (Ideal (𝓞 K7))) (G : Ideal (𝓞 K7) → Finset (𝓞 K7))
    (b : Ideal (𝓞 K7) → ℂ)
    (hG : ∀ I ∈ W, ∀ y : 𝓞 K7, y ∈ G I ↔ gen I * y ∈ boxA a0 X)
    (hP : ∀ I ∈ W, gen I ∈ cube K7 P)
    (hY : ∀ I ∈ W, ∀ y ∈ G I, y ∈ cube K7 Y ∧ (Y : ℝ) ^ deg K7 ≤ H * nrm y) :
    (∑ I ∈ W, (vm I : ℂ) * ∑ y ∈ (G I).filter (fun y => U < nrm y),
      b (spanI y) * (bumpA a0 X (gen I * y) : ℂ) * wave t (gen I * y)) =
    ∑ m ∈ cube K7 P, ∑ y ∈ cube K7 Y, Minor.leftWeight W m * Minor.rightWeight b U Y H y *
      (bumpA a0 X (m * y) : ℂ) * wave t (m * y) := by
  have hsub : W.image gen ⊆ cube K7 P := by
    intro m hm; obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hm; exact hP I hI
  rw [← Finset.sum_subset hsub, Finset.sum_image gen_injective.injOn]
  · refine Finset.sum_congr rfl fun I hI => ?_
    have hleft : Minor.leftWeight W (gen I) = (vm I : ℂ) := by
      rw [Minor.leftWeight, ite_eq_left (Finset.mem_image_of_mem gen hI), wt, spanI_gen]
    have hsubY : (G I).filter (fun y => U < nrm y) ⊆ cube K7 Y :=
      fun y hy => (hY I hI y (Finset.mem_filter.mp hy).1).1
    rw [Finset.mul_sum, ← Finset.sum_subset hsubY]
    · refine Finset.sum_congr rfl fun y hy => ?_
      obtain ⟨hyG, hyU⟩ := Finset.mem_filter.mp hy
      have hco : Minor.cofactor U Y H y := ⟨hyU, (hY I hI y hyG).2⟩
      rw [hleft, Minor.rightWeight, ite_eq_left hco]; ring
    · intro y _ hy
      by_cases hyG : y ∈ G I
      · have hco : ¬ Minor.cofactor U Y H y := fun h => hy (Finset.mem_filter.mpr ⟨hyG, h.1⟩)
        simp [Minor.rightWeight, hco]
      · have hn : gen I * y ∉ boxA a0 X := mt (hG I hI y).mpr hyG
        simp [bumpA_eq_zero_of_notMem_boxA hX hn]
  · intro m _ hm; simp [Minor.leftWeight, hm]

private lemma exists_sizeA {a0 : 𝓞 K7} (ha : ∀ v, geoConst K7 + 1 ≤ realVal a0 v) :
    ∃ H : ℝ, 1 ≤ H ∧
      ∀ (R S : ℝ) (X : ℕ), 0 < R → 0 < S → R * S = X →
        ∀ I : Ideal (𝓞 K7), R ^ deg K7 ≤ Ideal.absNorm I → (Ideal.absNorm I : ℝ) ≤ 2 * R ^ deg K7 →
          ht (gen I) ≤ H * R ∧ ∀ y : 𝓞 K7, gen I * y ∈ boxA a0 X →
            ht y ≤ H * S ∧ S ^ deg K7 ≤ 2 * nrm y := by
  obtain ⟨A, hA, ha'⟩ := gen_ht_le K7
  obtain ⟨D, hD, hd⟩ := gen_div_bound K7
  let E := 1 + ht a0
  let H := max (2 * A) (D * E)
  have h1 : 1 ≤ H := le_trans (by linarith : 1 ≤ 2 * A) (le_max_left _ _)
  refine ⟨H, h1, ?_⟩
  intro R S X hR hS hRS I hlo hhi
  let r := (Ideal.absNorm I : ℝ) ^ (1 / (deg K7 : ℝ))
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hrpow : r ^ deg K7 = (Ideal.absNorm I : ℝ) := by
    unfold r; rw [one_div, Real.rpow_inv_natCast_pow (by positivity) (deg_pos K7).ne']
  have hlow : R ≤ r := le_of_pow_le_pow_left₀ (deg_pos K7).ne' hr (hrpow.symm ▸ hlo)
  have hhigh : r ≤ 2 * R := by
    apply le_of_pow_le_pow_left₀ (deg_pos K7).ne' (by positivity)
    rw [hrpow, mul_pow]
    exact hhi.trans (mul_le_mul_of_nonneg_right
      (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (deg_pos K7).ne') (by positivity))
  constructor
  · calc
      _ ≤ A * r := ha' I
      _ ≤ A * (2 * R) := mul_le_mul_of_nonneg_left hhigh (zero_le_one.trans hA)
      _ = 2 * A * R := by ring
      _ ≤ H * R := mul_le_mul_of_nonneg_right (le_max_left _ _) hR.le
  intro y hy
  constructor
  · apply le_of_mul_le_mul_left _ hR
    calc
      R * ht y ≤ r * ht y := mul_le_mul_of_nonneg_right hlow (ht_nonneg _)
      _ ≤ D * ht (gen I * y) := hd I y
      _ ≤ D * (E * X) := mul_le_mul_of_nonneg_left (ht_le_of_mem_boxA hy) (zero_le_one.trans hD)
      _ = D * E * X := (mul_assoc _ _ _).symm
      _ ≤ H * X := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ = R * (H * S) := by rw [← hRS]; ring
  · have hn := (nrm_boxA_bounds ha hy).1
    rw [nrm_mul, nrm_gen, Nat.cast_mul, ← hRS, mul_pow] at hn
    apply le_of_mul_le_mul_left _ (pow_pos hR (deg K7))
    calc
      _ ≤ (Ideal.absNorm I : ℝ) * nrm y := hn
      _ ≤ 2 * R ^ deg K7 * nrm y := mul_le_mul_of_nonneg_right hhi (Nat.cast_nonneg _)
      _ = R ^ deg K7 * (2 * nrm y) := by ring

private lemma factor_boundA {a0 : 𝓞 K7} (ha : ∀ v, geoConst K7 + 1 ≤ realVal a0 v) (B : ℕ) :
    ∃ D A : ℕ, ∀ᶠ X : ℕ in atTop, ∃ M : ℕ, 1 ≤ scale D X ∧
      (∀ x ∈ boxA a0 X, scale D X < nrm x ∧ nrm x ≤ M * scale D X) ∧
      ∀ (G : Ideal (𝓞 K7) → Finset (𝓞 K7)) (b : Ideal (𝓞 K7) → ℂ),
      (∀ I : Ideal (𝓞 K7), I ≠ 0 → ∀ y : 𝓞 K7, y ∈ G I ↔ gen I * y ∈ boxA a0 X) →
      (∀ I, ‖b I‖ ≤ ((idealDivisors I).card : ℝ)) →
      ∀ t : Fr K7, ¬ major (scale A X) X t →
      ‖∑ I ∈ (idealBall K7 M).filter (fun I => scale D X < Ideal.absNorm I),
        (vm I : ℂ) * ∑ y ∈ (G I).filter (fun y => scale D X < nrm y),
        b (spanI y) * (bumpA a0 X (gen I * y) : ℂ) * wave t (gen I * y)‖ ≤ skipBound K7 B X := by
  obtain ⟨H, hH, hfit⟩ := exists_sizeA ha
  let C := 7 + ⌈(H + 1) ^ 2⌉₊
  have hC : 7 ≤ C := Nat.le_add_right _ _
  have hHC : (H + 1) ^ 2 ≤ (C : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_left _ _))
  obtain ⟨A₀, hA₀, hm⟩ := sum_idealDivisors_card_sq_le K7
  obtain ⟨D₀, hcount⟩ := gen_fiber_bound K7 (Minor.factor_ge K7 hH)
  have hweight := Minor.rightWeight_bound hC (one_le_geoConst K7) (Minor.factor_ge K7 hH) hA₀
    nrm_le_ht hcount hm
  obtain ⟨E, A, hstep⟩ := typeII_boundA a0 (B + 3) C
  let D := E * deg K7 + 1
  let N := (‖emb a0‖ + geoConst K7) ^ deg K7
  have hN : 1 ≤ N := one_le_pow₀ ((one_le_geoConst K7).trans (le_add_of_nonneg_left (norm_nonneg _)))
  have hN1 : 1 ≤ N + 1 := by linarith
  have hgrowth := Minor.scale_growth E (deg K7) (C := 2 * (N + 1)) (by linarith)
  refine ⟨D, A, ?_⟩
  filter_upwards [hweight, hstep, hgrowth, Minor.scale_small D, Minor.log_ge 1,
    Minor.log_ge ((3 : ℝ) ^ deg K7), Minor.log_bound (deg K7) hN1,
    Minor.dyadic_count (deg K7) hN1] with X hright hbilX hg hus hlog hlarge hlogs hdy
  let U := scale D X
  have hU : 1 ≤ U := Minor.scale_pos D hlog
  have hX : 0 < X := lt_of_le_of_lt (Nat.zero_le U) hus
  obtain ⟨M, hMlo, hMhi, hMX⟩ := Minor.exists_cut (deg_pos K7) hU hus hN
  refine ⟨M, hU, ?_, ?_⟩
  · intro x hx
    obtain ⟨hlo, hhi⟩ := nrm_boxA_bounds ha hx
    rw [mul_pow] at hhi
    refine ⟨hus.trans_le ?_, by exact_mod_cast hhi.trans hMlo⟩
    exact (Nat.le_self_pow (deg_pos K7).ne' X).trans (by exact_mod_cast hlo)
  intro G b hG hb t ht
  apply Minor.dyadic_sum (B := B) (Minor.scale_pos E hlog) (zero_lt_one.trans_le hlog) hN1 hg hMhi
    (hdy M hMX)
  · intro I hI
    obtain ⟨hI', hIu⟩ := Finset.mem_filter.mp hI
    exact ⟨hIu, (mem_idealBall.mp hI').2⟩
  intro R S hr hs hRS W hWT hw
  have hWG : ∀ I ∈ W, ∀ y : 𝓞 K7, y ∈ G I ↔ gen I * y ∈ boxA a0 X :=
    fun I hI => hG I (mem_idealBall.mp (Finset.mem_filter.mp (hWT hI)).1).1
  have hWlog : ∀ I ∈ W, Real.log (Ideal.absNorm I : ℝ) ≤ Real.log (X : ℝ) ^ 2 := by
    intro I hI
    have hn := (mem_idealBall.mp (Finset.mem_filter.mp (hWT hI)).1).2
    have hl := hlogs (Ideal.absNorm I) ((Nat.cast_le.mpr hn).trans hMX)
    linarith
  obtain ⟨P, Y, hP, hY, hPY, hPr, hYs, hYmax⟩ :=
    Minor.block_radii (Minor.scale_pos E hlog) hH hr hs hRS
  have hPY' : P * Y ≤ C * X := by
    exact_mod_cast hPY.trans (mul_le_mul_of_nonneg_right hHC (Nat.cast_nonneg X))
  have hY' : Y ≤ C * X := (Nat.le_mul_of_pos_left Y ((Minor.scale_pos E hlog).trans hP)).trans hPY'
  have hl : (0 : ℝ) < scale E X := by exact_mod_cast Minor.scale_pos E hlog
  have hgeom := hfit R S X (hl.trans_le hr) (hl.trans_le hs) hRS
  have hgen : ∀ I ∈ W, gen I ∈ cube K7 P := by
    intro I hI; obtain ⟨h1, h2⟩ := hw I hI; exact mem_cube.mpr ((hgeom I h1 h2).1.trans hPr)
  have hco : ∀ I ∈ W, ∀ y ∈ G I, y ∈ cube K7 Y ∧ (Y : ℝ) ^ deg K7 ≤ Minor.factor K7 H * nrm y := by
    intro I hI y hy
    obtain ⟨h1, h2⟩ := hw I hI
    obtain ⟨hht, hn⟩ := (hgeom I h1 h2).2 y ((hWG I hI y).mp hy)
    refine ⟨mem_cube.mpr (hht.trans hYs), ?_⟩
    calc
      _ ≤ ((H + 1) * S) ^ deg K7 := pow_le_pow_left₀ (Nat.cast_nonneg _) hYmax _
      _ = (H + 1) ^ deg K7 * S ^ deg K7 := mul_pow _ _ _
      _ ≤ (H + 1) ^ deg K7 * (2 * nrm y) :=
        mul_le_mul_of_nonneg_left hn (pow_nonneg (by linarith) _)
      _ = Minor.factor K7 H * nrm y := by unfold Minor.factor; ring
  rw [expandA (U := U) t hX W G b hWG hgen hco]
  exact hbilX P Y hP hY hPY' _ _
    (Minor.leftWeight_bound hC ((Minor.scale_pos E hlog).trans hP) hlog hlarge W hWlog)
    (hright U Y ((Minor.scale_pos E hlog).trans hY) hY' b hb) t ht

/-- Minor-arc cancellation for any totally-positive shifted box `boxA a X`. -/
theorem minor_estimateA {a : 𝓞 K7} (ha : ∀ v, geoConst K7 + 1 ≤ realVal a v) :
    MinorEstimateA a := by
  intro B
  obtain ⟨D, A₂, h₂⟩ := factor_boundA ha (B + 1)
  obtain ⟨A₁, h₁⟩ := typeI_boundA a ha (B + 1) D
  refine ⟨max A₁ A₂, ?_⟩
  filter_upwards [h₁, h₂, Minor.log_ge 3] with X hI hII hlog
  obtain ⟨M, hU, hX, hlarge⟩ := hII
  intro t ht
  have hL : 1 ≤ Real.log (X : ℝ) := by linarith
  have hminor {A : ℕ} (ha' : A ≤ max A₁ A₂) : ¬ major (scale A X) X t :=
    mt (Minor.major_mono (Minor.scale_mono hL ha')) ht
  obtain ⟨ha', hb'⟩ := hI t (hminor (le_max_left _ _))
  rw [vaughan_decompositionA (scale D X) M a X t hU hX]
  refine Minor.combine K7 B hlog ha' hb' ?_
  exact hlarge (quotientBoxA a X) (fun I => (vaughanCoeffA (scale D X) I : ℂ))
    (fun _ hI _ => mem_quotientBoxA hI)
    (fun I => by rw [Complex.norm_intCast]; exact abs_vaughanCoeffA_le _ I)
    t (hminor (le_max_right _ _))

end Shanks7
end
