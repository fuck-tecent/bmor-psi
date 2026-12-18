import Mathlib.Combinatorics.Pigeonhole
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SelectedNonanchorWitness
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticFresnelLimit
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticPoissonParameters
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticSquareCompose

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/KernelPairSelection.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem kernel_pair_filter_card (S T : Finset ℤ) (f g : ℤ → ℤ) (d : ℤ) :
    ((S.product T).filter fun z => f z.1 * g z.2 = d).card =
      Fintype.card {z : S × T // f z.1 * g z.2 = d} := by
  let e : {z : S × T // f z.1 * g z.2 = d} ≃
      {z : ℤ × ℤ // z ∈ (S.product T).filter fun z => f z.1 * g z.2 = d} :=
    { toFun := fun z => ⟨(z.1.1, z.1.2), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨z.1.1.property, z.1.2.property⟩, z.2⟩⟩
      invFun := fun z => ⟨(⟨z.1.1, (Finset.mem_product.mp (Finset.mem_filter.mp z.2).1).1⟩,
        ⟨z.1.2, (Finset.mem_product.mp (Finset.mem_filter.mp z.2).1).2⟩),
          (Finset.mem_filter.mp z.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [Fintype.card_coe] using (Fintype.card_congr e).symm

theorem kernel_pair_population_sum (S T : Finset ℤ) (f g : ℤ → ℤ)
    (R : ℤ → ℤ → Prop) :
    ((S.product T).filter fun z => R (f z.1) (g z.2)).card =
      ∑ q ∈ ((S.image f).product (T.image g)).filter (fun q => R q.1 q.2),
        (S.filter fun x => f x = q.1).card * (T.filter fun y => g y = q.2).card := by
  let U := (S.product T).filter fun z => R (f z.1) (g z.2)
  let V := ((S.image f).product (T.image g)).filter fun q => R q.1 q.2
  have hmap : (U : Set (ℤ × ℤ)).MapsTo (fun z => (f z.1, g z.2)) V := by
    intro z hz
    obtain ⟨hz, hR⟩ := Finset.mem_filter.mp hz
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem f hx, Finset.mem_image_of_mem g hy⟩, hR⟩
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  apply Finset.sum_congr rfl
  intro q hq
  rcases q with ⟨u, v⟩
  have hqR := (Finset.mem_filter.mp hq).2
  have heq : (U.filter fun z => (f z.1, g z.2) = (u, v)) =
      (S.filter fun x => f x = u).product (T.filter fun y => g y = v) := by
    ext z
    simp only [U, Finset.product_eq_sprod, Finset.mem_filter, Finset.mem_product, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨hx, hy⟩, _⟩, hf, hg⟩
      exact ⟨⟨hx, hf⟩, hy, hg⟩
    · rintro ⟨⟨hx, hf⟩, hy, hg⟩
      exact ⟨⟨⟨hx, hy⟩, by simpa only [hf, hg] using hqR⟩, hf, hg⟩
  rw [heq, Finset.product_eq_sprod, Finset.card_product]


theorem exists_populated_nonexceptional_kernels (S T : Finset ℤ) (f g : ℤ → ℤ)
    (d : ℤ) (E K : ℝ) (hK : 0 ≤ K)
    (hbad : (((S.product T).filter fun z => f z.1 * g z.2 = d).card : ℝ) ≤ E)
    (hlarge : ((S.image f).card : ℝ) * (T.image g).card * K + E <
      (S.card : ℝ) * T.card) :
    ∃ u ∈ S.image f, ∃ v ∈ T.image g, u * v ≠ d ∧
      K < ((S.filter fun x => f x = u).card : ℝ) * (T.filter fun y => g y = v).card := by
  let V := ((S.image f).product (T.image g)).filter fun q => q.1 * q.2 ≠ d
  have hsum := kernel_pair_population_sum S T f g (fun u v => u * v ≠ d)
  have hsplit := Finset.card_filter_add_card_filter_not (s := S.product T)
    (fun z : ℤ × ℤ => f z.1 * g z.2 = d)
  have hsplitR : (((S.product T).filter fun z => f z.1 * g z.2 = d).card : ℝ) +
      (((S.product T).filter fun z => f z.1 * g z.2 ≠ d).card : ℝ) =
      (S.card : ℝ) * T.card := by
    exact_mod_cast (hsplit.trans (Finset.card_product S T))
  have hcard : (V.card : ℝ) ≤ ((S.image f).card : ℝ) * (T.image g).card := by
    exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
      (Finset.card_product (S.image f) (T.image g))
  have hsumR : ∑ q ∈ V,
      ((S.filter fun x => f x = q.1).card : ℝ) * (T.filter fun y => g y = q.2).card =
      (((S.product T).filter fun z => f z.1 * g z.2 ≠ d).card : ℝ) := by
    exact_mod_cast hsum.symm
  have htotal : (V.card : ℝ) * K < ∑ q ∈ V,
      ((S.filter fun x => f x = q.1).card : ℝ) * (T.filter fun y => g y = q.2).card := by
    rw [hsumR]
    have hc := mul_le_mul_of_nonneg_right hcard hK
    linarith
  obtain ⟨q, hq, hqpop⟩ := Finset.exists_lt_of_sum_lt (s := V) (f := fun _ => K)
    (g := fun q => ((S.filter fun x => f x = q.1).card : ℝ) * (T.filter fun y => g y = q.2).card)
    (by simpa only [Finset.sum_const, nsmul_eq_mul] using htotal)
  obtain ⟨hq, hqd⟩ := Finset.mem_filter.mp hq
  obtain ⟨hu, hv⟩ := Finset.mem_product.mp hq
  exact ⟨q.1, hu, q.2, hv, hqd, hqpop⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticSqrtIntegral.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory Set
open scoped SchwartzMap

theorem quadratic_sqrt_integral (ρ : ℝ → ℂ) :
    (∫ t : ℝ, (Real.sqrt t)⁻¹ • ρ t) =
      (2 : ℝ) • ∫ x in Ioi (0 : ℝ), ρ (x ^ 2) := by
  have hsupport : (∫ t in Ioi (0 : ℝ), (Real.sqrt t)⁻¹ • ρ t) =
      ∫ t : ℝ, (Real.sqrt t)⁻¹ • ρ t := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    have ht' : t ≤ 0 := le_of_not_gt ht
    simp [Real.sqrt_eq_zero_of_nonpos ht']
  rw [← hsupport, ← integral_comp_rpow_Ioi (fun t : ℝ => (Real.sqrt t)⁻¹ • ρ t)
    (by norm_num : (2 : ℝ) ≠ 0)]
  calc
    _ = ∫ x in Ioi (0 : ℝ), (2 : ℝ) • ρ (x ^ 2) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      have hx₀ : x ≠ 0 := ne_of_gt hx
      simp only [abs_of_pos (by norm_num : (0 : ℝ) < 2),
        show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two,
        Real.sqrt_sq (le_of_lt hx), smul_smul]
      congr 1
      field_simp
    _ = _ := integral_smul _ _

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticUniformPoisson.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators SchwartzMap

 theorem quadratic_uniform_coprime_poisson (ψ : 𝓢(ℝ, ℂ)) (a : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, [NeZero q] → q ≠ 1 →
      ∀ X U V J : ℝ, 0 < X → 0 < U → 0 < V → 1 ≤ J →
      U * J ≤ X → X * J ≤ V → ∀ L : ℕ, (V / X) ^ 2 ≤ (L : ℝ) + 1 →
      ‖(∑' n : ℤ, (1 : DirichletCharacter ℂ q) (n : ZMod q) * ψ ((n : ℝ) / X)) -
        quadraticPoissonCore q ψ X U V L‖ ≤ C * X / J ^ a := by
  obtain ⟨C, hC, hc⟩ := quadratic_truncated_poisson_bound ψ (a + 2)
  refine ⟨3 * C + 1, by positivity, ?_⟩
  intro q _ hq1 X U V J hX hU hV hJ hUJ hJV L hL
  have hUX : U ≤ X := (le_mul_of_one_le_right hU.le hJ).trans hUJ
  have hXV : X ≤ V := (le_mul_of_one_le_right hX.le hJ).trans hJV
  have hbound := hc q hq1 X U V hX hU (hUX.trans hXV) L
  have hparam := quadratic_poisson_parameter_budget a L hX hU hV hJ hUJ hJV hL
  have hparam' :
      U * (U / X) ^ (a + 2 + 1) + X * (X / V) ^ (a + 2 + 1) +
      V * (V / X) ^ (a + 2 + 1) / ((L : ℝ) + 1) ^ (a + 2) ≤ 3 * X / J ^ a := by
    simpa only [Nat.add_assoc] using hparam
  calc
    _ ≤ C * (U * (U / X) ^ (a + 2 + 1) + X * (X / V) ^ (a + 2 + 1) +
        V * (V / X) ^ (a + 2 + 1) / ((L : ℝ) + 1) ^ (a + 2)) := hbound
    _ ≤ C * (3 * X / J ^ a) := mul_le_mul_of_nonneg_left hparam' hC
    _ ≤ (3 * C + 1) * X / J ^ a := by
      have hj0 : 0 < J := lt_of_lt_of_le zero_lt_one hJ
      have hxj : 0 ≤ X / J ^ a := div_nonneg hX.le (pow_nonneg hj0.le _)
      calc
        _ = (3 * C) * (X / J ^ a) := by ring
        _ ≤ (3 * C + 1) * (X / J ^ a) := mul_le_mul_of_nonneg_right (by linarith) hxj
        _ = _ := by ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticPositiveCoprime.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators SchwartzMap

theorem quadratic_coprime_summable {q : ℕ} [NeZero q]
    (ψ : 𝓢(ℝ, ℂ)) {X : ℝ} (hX : 0 < X) :
    Summable (fun n : ℤ => (1 : DirichletCharacter ℂ q) (n : ZMod q) *
      ψ ((n : ℝ) / X)) := by
  apply Summable.of_norm_bounded (quadratic_scaled_summable ψ hX)
  intro n
  rw [principal_character_intCast]
  split_ifs <;> simp

theorem quadratic_coprime_positive_half {q : ℕ} [NeZero q] (hq : q ≠ 1)
    (ψ : 𝓢(ℝ, ℂ)) (heven : Function.Even ψ) {X : ℝ} (hX : 0 < X) :
    (∑' n : ℤ, (1 : DirichletCharacter ℂ q) (n : ZMod q) * ψ ((n : ℝ) / X)) =
      2 * ∑' n : ℕ+, (1 : DirichletCharacter ℂ q) (n : ZMod q) *
        ψ ((n : ℝ) / X) := by
  have hf : Function.Even (fun n : ℤ =>
      (1 : DirichletCharacter ℂ q) (n : ZMod q) * ψ ((n : ℝ) / X)) := by
    intro n
    change (1 : DirichletCharacter ℂ q) ((-n : ℤ) : ZMod q) *
      ψ (((-n : ℤ) : ℝ) / X) =
        (1 : DirichletCharacter ℂ q) (n : ZMod q) * ψ ((n : ℝ) / X)
    rw [principal_character_intCast, principal_character_intCast]
    rw [Int.cast_neg, neg_div, heven ((n : ℝ) / X)]
    congr 2
    simp only [Int.gcd, Int.natAbs_neg]
  have hzero : (1 : DirichletCharacter ℂ q) (0 : ZMod q) = 0 := by
    simpa [hq] using (principal_character_intCast (d := q) (0 : ℤ))
  have hh := tsum_int_eq_zero_add_two_mul_tsum_pnat hf (quadratic_coprime_summable ψ hX)
  simpa [hzero, two_smul, ← two_mul] using hh

theorem quadratic_uniform_positive_poisson (ψ : 𝓢(ℝ, ℂ)) (heven : Function.Even ψ)
    (a : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, [NeZero q] → q ≠ 1 →
      ∀ X U V J : ℝ, 0 < X → 0 < U → 0 < V → 1 ≤ J →
      U * J ≤ X → X * J ≤ V → ∀ L : ℕ, (V / X) ^ 2 ≤ (L : ℝ) + 1 →
      ‖(∑' n : ℕ+, (1 : DirichletCharacter ℂ q) (n : ZMod q) * ψ ((n : ℝ) / X)) -
        quadraticPoissonCore q ψ X U V L / 2‖ ≤ C * X / J ^ a := by
  obtain ⟨C, hC, hc⟩ := quadratic_uniform_coprime_poisson ψ a
  refine ⟨C, hC, ?_⟩
  intro q _ hq X U V J hX hU hV hJ hUJ hJV L hL
  have hh := hc q hq X U V J hX hU hV hJ hUJ hJV L hL
  rw [quadratic_coprime_positive_half hq ψ heven hX] at hh
  have hid : (∑' n : ℕ+, (1 : DirichletCharacter ℂ q) (n : ZMod q) *
      ψ ((n : ℝ) / X)) - quadraticPoissonCore q ψ X U V L / 2 =
      (2 * (∑' n : ℕ+, (1 : DirichletCharacter ℂ q) (n : ZMod q) *
        ψ ((n : ℝ) / X)) - quadraticPoissonCore q ψ X U V L) / 2 := by ring
  rw [hid, norm_div]
  norm_num only [Complex.norm_ofNat]
  have hp : 0 ≤ C * X / J ^ a := by positivity
  exact (div_le_div_of_nonneg_right hh (by norm_num)).trans (by linarith)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticSmallKernelPoisson.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory Set
open scoped Classical BigOperators SchwartzMap FourierTransform

noncomputable def quadraticSmallSquareTest (ρ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  quadraticSquareCompose ρ 1 (by norm_num)

theorem quadraticSmallSquareTest_apply (ρ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    quadraticSmallSquareTest ρ x = ρ (x ^ 2) := by
  simp only [quadraticSmallSquareTest, quadraticSquareCompose_apply, one_mul]

theorem quadraticSmallSquareTest_even (ρ : 𝓢(ℝ, ℂ)) :
    Function.Even (quadraticSmallSquareTest ρ) :=
  quadraticSquareCompose_even ρ 1 _

theorem quadraticSmallSquareTest_fourier_zero (ρ : 𝓢(ℝ, ℂ)) :
    𝓕 (quadraticSmallSquareTest ρ) 0 = 2 * ∫ x in Ioi (0 : ℝ), ρ (x ^ 2) := by
  let ψ := quadraticSmallSquareTest ρ
  have heq : (∫ x in Iic (0 : ℝ), ψ x) = ∫ x in Ioi (0 : ℝ), ψ x := by
    calc
      _ = ∫ x in Ioi (0 : ℝ), ψ (-x) := by
        simpa only [neg_zero] using (integral_comp_neg_Ioi 0 ψ).symm
      _ = _ := setIntegral_congr_fun measurableSet_Ioi
        (fun x _ => quadraticSmallSquareTest_even ρ x)
  rw [quadratic_fourier_phase_integral]
  simp only [mul_zero, neg_zero, realAdditivePhase_zero, one_mul]
  change (∫ x : ℝ, ψ x) = _
  rw [← integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi ψ.integrable,
    compl_Ioi, heq]
  simp only [ψ, quadraticSmallSquareTest_apply]
  ring

noncomputable def quadraticSmallPoissonCore (q : ℕ) (ρ : 𝓢(ℝ, ℂ))
    (X U V : ℝ) (L : ℕ) : ℂ :=
  (X : ℂ) * ((q.totient : ℂ) / q) * (∫ x in Ioi (0 : ℝ), ρ (x ^ 2)) -
  (X : ℂ) * (∫ x in Ioi (0 : ℝ), ρ (x ^ 2)) *
    (∑ d ∈ q.divisors.filter (fun d : ℕ => V < (d : ℝ)),
      (ArithmeticFunction.moebius d : ℂ) / d) +
  (X : ℂ) / 2 *
    (∑ d ∈ q.divisors.filter (fun d : ℕ => U < (d : ℝ) ∧ (d : ℝ) ≤ V),
      ((ArithmeticFunction.moebius d : ℂ) / d) *
        quadraticLatticeWindow (𝓕 (quadraticSmallSquareTest ρ)) (X / d) L)

theorem quadraticSmallPoissonCore_eq (q : ℕ) (ρ : 𝓢(ℝ, ℂ)) (hρ : ρ 0 = 0)
    (X U V : ℝ) (L : ℕ) :
    quadraticSmallPoissonCore q ρ X U V L =
      quadraticPoissonCore q (quadraticSmallSquareTest ρ) X U V L / 2 := by
  have hzero : quadraticSmallSquareTest ρ 0 = 0 := by
    simpa only [quadraticSmallSquareTest_apply, zero_pow (by decide : 2 ≠ 0)] using hρ
  have hsum (F : Finset ℕ) (g : ℕ → ℂ) :
      (∑ d ∈ F, (ArithmeticFunction.moebius d : ℂ) * ((X / d : ℝ) : ℂ) * g d) =
      (X : ℂ) * ∑ d ∈ F, ((ArithmeticFunction.moebius d : ℂ) / d) * g d := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    rw [Complex.ofReal_div, Complex.ofReal_natCast]
    ring
  have hlarge : (∑ d ∈ q.divisors.filter (fun d : ℕ => V < (d : ℝ)),
      (ArithmeticFunction.moebius d : ℂ) * ((X / d : ℝ) : ℂ)) =
      (X : ℂ) * ∑ d ∈ q.divisors.filter (fun d : ℕ => V < (d : ℝ)),
        (ArithmeticFunction.moebius d : ℂ) / d := by
    simpa only [mul_one] using hsum (q.divisors.filter (fun d : ℕ => V < (d : ℝ))) (fun _ => 1)
  unfold quadraticSmallPoissonCore quadraticPoissonCore
  rw [hzero, quadraticSmallSquareTest_fourier_zero, hlarge, hsum]
  ring

theorem quadratic_small_kernel_poisson (ρ : 𝓢(ℝ, ℂ)) (hρ : ρ 0 = 0) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, [NeZero q] → q ≠ 1 →
      ∀ X U V J : ℝ, 0 < X → 0 < U → 0 < V → 1 ≤ J →
      U * J ≤ X → X * J ≤ V → ∀ L : ℕ, (V / X) ^ 2 ≤ (L : ℝ) + 1 →
      ‖(∑' n : ℕ+, (1 : DirichletCharacter ℂ q) (n : ZMod q) *
        ρ (((n : ℝ) / X) ^ 2)) - quadraticSmallPoissonCore q ρ X U V L‖ ≤
          C * X / J ^ A := by
  obtain ⟨C, hC, hc⟩ := quadratic_uniform_positive_poisson
    (quadraticSmallSquareTest ρ) (quadraticSmallSquareTest_even ρ) A
  refine ⟨C, hC, ?_⟩
  intro q _ hq X U V J hX hU hV hJ hUJ hJV L hL
  simpa only [quadraticSmallPoissonCore_eq q ρ hρ X U V L,
    quadraticSmallSquareTest_apply] using hc q hq X U V J hX hU hV hJ hUJ hJV L hL

end Ostmann

end OAI

end
