import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TupleCRTFourier
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.AveragedArithmeticTransfer
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SquareCharacterMass

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/TupleCharacterPoisson.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators FourierTransform SchwartzMap ComplexConjugate Classical

noncomputable def primitiveGaussPhase {p : ℕ} [NeZero p]
    (χ : DirichletCharacter ℂ p) : ℂ :=
  gaussSum χ ZMod.stdAddChar / (Real.sqrt (p : ℝ) : ℂ)

theorem primitiveGaussPhase_norm {p : ℕ} [NeZero p]
    (χ : DirichletCharacter ℂ p) (hχ : χ.IsPrimitive) :
    ‖primitiveGaussPhase χ‖ = 1 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast NeZero.pos p
  have hg := primitive_gauss_norm_sq χ hχ
  have he : ‖gaussSum χ ZMod.stdAddChar‖ = Real.sqrt (p : ℝ) := by
    nlinarith [Real.sq_sqrt hp.le, Real.sqrt_nonneg (p : ℝ),
      norm_nonneg (gaussSum χ ZMod.stdAddChar)]
  rw [primitiveGaussPhase, norm_div, he, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), div_self (Real.sqrt_pos.mpr hp).ne']

theorem inverse_character_inverse_unit {p : ℕ} (χ : DirichletCharacter ℂ p)
    (x : ZMod p) (hx : IsUnit x) : χ⁻¹ x⁻¹ = χ x := by
  obtain ⟨u, rfl⟩ := hx
  have h := MulChar.inv_apply χ⁻¹ (u : ZMod p)
  rw [inv_inv, Ring.inverse_unit] at h
  simpa only [ZMod.inv_coe_unit] using h.symm

noncomputable def tupleGraphPhase {I : Type*} [Fintype I] (p : I → ℕ)
    [∀ i, NeZero (p i)] (χ : ∀ i, DirichletCharacter ℂ (p i))
    (t : ∀ i, ZMod (p i)) (v : ℤ) : ℂ :=
  ∏ i, ZMod.stdAddChar (t i * ((tupleCofactor p i : ZMod (p i))⁻¹ * (v : ZMod (p i)))) *
    primitiveGaussPhase (χ i) * (χ i)⁻¹ (v : ZMod (p i)) *
      ∏ j ∈ Finset.univ.erase i, χ i (p j : ZMod (p i))


theorem tuple_character_fourier {I : Type*} [Fintype I] (p : I → ℕ)
    [∀ i, NeZero (p i)] [NeZero (∏ i, p i)]
    (hc : Pairwise (fun i j => (p i).Coprime (p j)))
    (χ : ∀ i, DirichletCharacter ℂ (p i)) (hχ : ∀ i, (χ i).IsPrimitive)
    (t : ∀ i, ZMod (p i)) (v : ℤ) :
    additiveFourier (tupleCRTFunction p hc (fun i x => χ i (x - t i))) (-(v : ZMod (∏ i, p i))) =
      (Real.sqrt (∏ i, p i : ℕ) : ℂ)⁻¹ * tupleGraphPhase p χ t v := by
  rw [tupleCRTFunction_fourier]
  have hi (i : I) :
      additiveFourier (fun x => χ i (x - t i))
        ((tupleCofactor p i : ZMod (p i))⁻¹ *
          ZMod.prodEquivPi p hc (-(v : ZMod (∏ i, p i))) i) =
      (Real.sqrt (p i : ℝ) : ℂ)⁻¹ *
        (ZMod.stdAddChar (t i * ((tupleCofactor p i : ZMod (p i))⁻¹ * (v : ZMod (p i)))) *
          primitiveGaussPhase (χ i) * (χ i)⁻¹ (v : ZMod (p i)) *
            ∏ j ∈ Finset.univ.erase i, χ i (p j : ZMod (p i))) := by
    simp only [map_neg, map_intCast, Pi.neg_apply, Pi.intCast_apply, mul_neg]
    rw [additiveFourier_translate, primitive_character_fourier (χ i) (hχ i)]
    simp only [neg_neg, mul_neg]
    rw [map_mul ((χ i)⁻¹), inverse_character_inverse_unit (χ i) _
      ((ZMod.isUnit_iff_coprime _ _).mpr (tupleCofactor_coprime p hc i))]
    have he : χ i (tupleCofactor p i : ZMod (p i)) =
        ∏ j ∈ Finset.univ.erase i, χ i (p j : ZMod (p i)) := by
      simp only [tupleCofactor, Nat.cast_prod, map_prod]
    rw [he]
    have hs : (Real.sqrt (p i : ℝ) : ℂ) ^ 2 = p i := by
      exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (p i))
    have hsp : (Real.sqrt (p i : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (show (0 : ℝ) < p i by exact_mod_cast NeZero.pos (p i))).ne'
    have hpC : (p i : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne (p i)
    unfold primitiveGaussPhase
    field_simp [hpC]
    rw [hs]
    ring
  simp_rw [hi]
  rw [Finset.prod_mul_distrib]
  have hs : (Real.sqrt (∏ i, p i : ℕ) : ℂ) = ∏ i, (Real.sqrt (p i : ℝ) : ℂ) := by
    rw [Nat.cast_prod, Real.sqrt_prod _ (fun i _ => Nat.cast_nonneg (p i)), Complex.ofReal_prod]
  rw [hs, Finset.prod_inv_distrib]
  rfl

theorem tuple_character_poisson {I : Type*} [Fintype I] (p : I → ℕ)
    [∀ i, NeZero (p i)] [NeZero (∏ i, p i)]
    (hc : Pairwise (fun i j => (p i).Coprime (p j)))
    (χ : ∀ i, DirichletCharacter ℂ (p i)) (hχ : ∀ i, (χ i).IsPrimitive)
    (t : ∀ i, ZMod (p i)) (ψ : 𝓢(ℝ, ℂ)) (X : ℝ) (hX : 0 < X) :
    (∑' n : ℤ, (∏ i, χ i ((n : ZMod (p i)) - t i)) * ψ ((n : ℝ) / X)) =
      ((X : ℂ) / (Real.sqrt (∏ i, p i : ℕ) : ℂ)) *
        ∑' v : ℤ, 𝓕 ψ ((v : ℝ) * X / (∏ i, p i : ℕ)) * tupleGraphPhase p χ t v := by
  have hp := scaled_periodic_poisson (tupleCRTFunction p hc (fun i x => χ i (x - t i))) ψ X hX
  simp_rw [tupleCRTFunction_intCast, tuple_character_fourier p hc χ hχ t] at hp
  rw [hp, ← tsum_mul_left, ← tsum_mul_left]
  apply tsum_congr
  intro v
  ring

theorem tupleGraphPhase_norm_le_one {I : Type*} [Fintype I] (p : I → ℕ)
    [∀ i, NeZero (p i)] (χ : ∀ i, DirichletCharacter ℂ (p i))
    (hχ : ∀ i, (χ i).IsPrimitive) (t : ∀ i, ZMod (p i)) (v : ℤ) :
    ‖tupleGraphPhase p χ t v‖ ≤ 1 := by
  rw [tupleGraphPhase, norm_prod]
  apply Finset.prod_le_one₀ (fun i _ => norm_nonneg _)
  intro i _
  simp only [norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe,
    primitiveGaussPhase_norm (χ i) (hχ i), one_mul, norm_prod]
  have hb := Finset.prod_le_one₀ (fun j _ => norm_nonneg (χ i (p j : ZMod (p i))))
    (fun j _ => (χ i).norm_le_one (p j : ZMod (p i))) (s := Finset.univ.erase i)
  exact (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans
    (by simpa only [mul_one] using ((χ i)⁻¹).norm_le_one (v : ZMod (p i)))

theorem tupleGraphPhase_zero {I : Type*} [Fintype I] (p : I → ℕ)
    [∀ i, NeZero (p i)] (χ : ∀ i, DirichletCharacter ℂ (p i))
    (t : ∀ i, ZMod (p i)) (v : ℤ) (i : I) (hi : ¬IsUnit (v : ZMod (p i))) :
    tupleGraphPhase p χ t v = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [((χ i)⁻¹).map_nonunit hi, mul_zero, zero_mul]

theorem tuple_character_poisson_normalized {I : Type*} [Fintype I] (p : I → ℕ)
    [∀ i, NeZero (p i)] [NeZero (∏ i, p i)]
    (hc : Pairwise (fun i j => (p i).Coprime (p j)))
    (χ : ∀ i, DirichletCharacter ℂ (p i)) (hχ : ∀ i, (χ i).IsPrimitive)
    (t : ∀ i, ZMod (p i)) (ψ : 𝓢(ℝ, ℂ)) (X : ℝ) (hX : 0 < X) :
    (∑' n : ℤ, (∏ i, χ i ((n : ZMod (p i)) - t i)) * ψ ((n : ℝ) / X)) /
        (Real.sqrt X : ℂ) =
      ∑' v : ℤ, (Real.sqrt (X / (∏ i, p i : ℕ)) : ℂ) *
        𝓕 ψ ((v : ℝ) * X / (∏ i, p i : ℕ)) * tupleGraphPhase p χ t v := by
  rw [tuple_character_poisson p hc χ hχ t ψ X hX, div_eq_mul_inv, mul_assoc, ← tsum_mul_right,
    ← tsum_mul_left]
  have hM : (0 : ℝ) < (∏ i, p i : ℕ) := by exact_mod_cast NeZero.pos (∏ i, p i)
  have hx : (Real.sqrt X : ℂ) ^ 2 = X := by exact_mod_cast Real.sq_sqrt hX.le
  have hx0 : (Real.sqrt X : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hX).ne'
  have hm0 : (Real.sqrt (∏ i, p i : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hM).ne'
  rw [Real.sqrt_div hX.le]
  push_cast
  apply tsum_congr
  intro v
  field_simp [hx0, hm0]
  rw [hx]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/RepeatedCharacterCancellation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators FourierTransform SchwartzMap Classical

theorem periodic_poisson_complete_mean {N : ℕ} [NeZero N]
    (F : ZMod N → ℂ) (ψ : 𝓢(ℝ, ℂ)) (X H : ℝ) (hX : 0 < X)
    (hH : H < X / N) (hsupp : ∀ x : ℝ, H < |x| → 𝓕 ψ x = 0) :
    (∑' n : ℤ, F (n : ZMod N) * ψ ((n : ℝ) / X)) =
      (X : ℂ) * 𝓕 ψ 0 * additiveFourier F 0 := by
  rw [scaled_periodic_poisson F ψ X hX]
  have hn (n : ℤ) (hne : n ≠ 0) :
      𝓕 ψ ((n : ℝ) * X / N) * additiveFourier F (-(n : ZMod N)) = 0 := by
    have habs : (1 : ℝ) ≤ |(n : ℝ)| := by
      exact_mod_cast (show (1 : ℤ) ≤ |n| by have hh := abs_pos.mpr hne; omega)
    have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
    have hlarge : H < |(n : ℝ) * X / N| := by
      rw [abs_div, abs_mul, abs_of_pos hX, abs_of_pos hN, div_eq_mul_inv, mul_assoc]
      exact hH.trans_le (by
        simpa only [div_eq_mul_inv, one_mul] using
          mul_le_mul_of_nonneg_right habs (mul_nonneg hX.le (inv_nonneg.mpr hN.le)))
    rw [hsupp _ hlarge, zero_mul]
  rw [tsum_eq_single 0 hn]
  simp only [Int.cast_zero, zero_mul, zero_div, neg_zero]
  ring

noncomputable def groupedSlotValue {I : Type*} [Fintype I] (P : Finset ℕ)
    (p : I → P) (χ : I → ∀ q : ℕ, DirichletCharacter ℂ q)
    (t : ∀ q : ℕ, ZMod q) (q : P) (x : ZMod (q : ℕ)) : ℂ :=
  ∏ i ∈ Finset.univ.filter (fun i => p i = q), χ i q (x - t q)

theorem groupedSlotValue_product {I : Type*} [Fintype I] (P : Finset ℕ)
    (p : I → P) (χ : I → ∀ q : ℕ, DirichletCharacter ℂ q)
    (t : ∀ q : ℕ, ZMod q) (n : ℤ) :
    (∏ q : P, groupedSlotValue P p χ t q (n : ZMod (q : ℕ))) =
      ∏ i, χ i (p i) ((n : ZMod (p i : ℕ)) - t (p i)) := by
  unfold groupedSlotValue
  have he (q : P) :
      (∏ i ∈ Finset.univ.filter (fun i => p i = q), χ i q ((n : ZMod (q : ℕ)) - t q)) =
        ∏ i ∈ Finset.univ.filter (fun i => p i = q),
          χ i (p i) ((n : ZMod (p i : ℕ)) - t (p i)) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [(Finset.mem_filter.mp hi).2]
  simp_rw [he]
  exact Finset.prod_fiberwise Finset.univ p _

theorem groupedSlotValue_singleton {I : Type*} [Fintype I] (P : Finset ℕ)
    (p : I → P) (χ : I → ∀ q : ℕ, DirichletCharacter ℂ q)
    (t : ∀ q : ℕ, ZMod q) (i : I) (hi : ∀ j, p j = p i → j = i) :
    groupedSlotValue P p χ t (p i) = fun x => χ i (p i) (x - t (p i)) := by
  have hf : Finset.univ.filter (fun j => p j = p i) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨hi j, fun h => by rw [h]⟩
  funext x
  simp only [groupedSlotValue, hf, Finset.prod_singleton]

theorem grouped_singleton_fourier_zero {I : Type*} [Fintype I] (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime) (p : I → P)
    (χ : I → ∀ q : ℕ, DirichletCharacter ℂ q) (t : ∀ q : ℕ, ZMod q)
    (i : I) (hi : ∀ j, p j = p i → j = i) (hχ : χ i (p i) ≠ 1) :
    let q : P → ℕ := fun q => q
    let : ∀ q : P, NeZero (q : ℕ) := fun q => ⟨(hP q q.property).ne_zero⟩
    let : NeZero (∏ q : P, (q : ℕ)) := ⟨(Finset.prod_pos (s := Finset.univ) (f := fun q : P => (q : ℕ)) (fun q _ => (hP q q.property).pos)).ne'⟩
    let hc : Pairwise (fun a b : P => (a : ℕ).Coprime (b : ℕ)) :=
      fun a b hab => (Nat.coprime_primes (hP a a.property) (hP b b.property)).mpr
        (fun h => hab (Subtype.ext h))
    additiveFourier (tupleCRTFunction q hc (groupedSlotValue P p χ t)) 0 = 0 := by
  intro q _ _ hc
  rw [tupleCRTFunction_fourier]
  apply Finset.prod_eq_zero (Finset.mem_univ (p i))
  simp only [map_zero, Pi.zero_apply, mul_zero, groupedSlotValue_singleton P p χ t i hi]
  let : Fact (p i : ℕ).Prime := ⟨hP (p i) (p i).property⟩
  rw [additiveFourier_translate, mul_zero, neg_zero, AddChar.map_zero_eq_one, one_mul]
  exact additiveFourier_mulChar_zero (χ i (p i)) hχ


theorem grouped_singleton_poisson_zero {I : Type*} [Fintype I] (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime) (p : I → P)
    (χ : I → ∀ q : ℕ, DirichletCharacter ℂ q) (t : ∀ q : ℕ, ZMod q)
    (i : I) (hi : ∀ j, p j = p i → j = i) (hχ : χ i (p i) ≠ 1)
    (ψ : 𝓢(ℝ, ℂ)) (X H : ℝ) (hX : 0 < X)
    (hperiod : H < X / (∏ q : P, (q : ℕ)))
    (hsupp : ∀ x : ℝ, H < |x| → 𝓕 ψ x = 0) :
    (∑' n : ℤ, (∏ j, χ j (p j) ((n : ZMod (p j : ℕ)) - t (p j))) *
      ψ ((n : ℝ) / X)) = 0 := by
  let q : P → ℕ := fun q => q
  let : ∀ q : P, NeZero (q : ℕ) := fun q => ⟨(hP q q.property).ne_zero⟩
  let : NeZero (∏ q : P, (q : ℕ)) :=
    ⟨(Finset.prod_pos (s := Finset.univ) (f := fun q : P => (q : ℕ))
      (fun q _ => (hP q q.property).pos)).ne'⟩
  have hc : Pairwise (fun a b : P => (a : ℕ).Coprime (b : ℕ)) :=
    fun a b hab => (Nat.coprime_primes (hP a a.property) (hP b b.property)).mpr
      (fun h => hab (Subtype.ext h))
  have hz : additiveFourier (tupleCRTFunction q hc (groupedSlotValue P p χ t)) 0 = 0 :=
    grouped_singleton_fourier_zero P hP p χ t i hi hχ
  have hs := periodic_poisson_complete_mean (tupleCRTFunction q hc (groupedSlotValue P p χ t))
    ψ X H hX hperiod hsupp
  simp_rw [tupleCRTFunction_intCast, groupedSlotValue_product] at hs
  rw [hs, hz, mul_zero]

theorem bounded_complete_mean_norm {N : ℕ} [NeZero N]
    (F : ZMod N → ℂ) (hF : ∀ x, ‖F x‖ ≤ 1) : ‖additiveFourier F 0‖ ≤ 1 := by
  have hsum : ‖∑ x, F x‖ ≤ (N : ℝ) := by
    apply (norm_sum_le _ _).trans
    calc
      (∑ x : ZMod N, ‖F x‖) ≤ ∑ _x : ZMod N, (1 : ℝ) :=
        Finset.sum_le_sum (fun x _ => hF x)
      _ = N := by simp
  rw [additiveFourier_apply]
  simp only [mul_zero, neg_zero, AddChar.map_zero_eq_one, mul_one, norm_mul,
    norm_inv, Complex.norm_natCast]
  calc
    (N : ℝ)⁻¹ * ‖∑ x, F x‖ ≤ (N : ℝ)⁻¹ * N :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := inv_mul_cancel₀ (by exact_mod_cast NeZero.ne N)

theorem short_period_character_sum_bound {N : ℕ} [NeZero N]
    (F : ZMod N → ℂ) (hF : ∀ x, ‖F x‖ ≤ 1)
    (ψ : 𝓢(ℝ, ℂ)) (X H : ℝ) (hX : 0 < X)
    (hperiod : H < X / N) (hsupp : ∀ x : ℝ, H < |x| → 𝓕 ψ x = 0) :
    ‖∑' n : ℤ, F (n : ZMod N) * ψ ((n : ℝ) / X)‖ ≤ X * ‖𝓕 ψ 0‖ := by
  rw [periodic_poisson_complete_mean F ψ X H hX hperiod hsupp, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hX]
  exact mul_le_of_le_one_right (by positivity) (bounded_complete_mean_norm F hF)

end Ostmann

end OAI

end
