import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.KernelPopulationBound
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticTruncatedPoisson
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CommonCenterConcreteMoments
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.OuterDivisorParameters
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ComplexCharacterConjugation

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/KernelPairPopulationBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem root_population_product_bound (X m a b C : ℝ)
    (hX : 0 ≤ X) (hm : 0 ≤ m) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (C * (Real.sqrt (X / a) + Real.sqrt m)) *
      (C * (Real.sqrt (X / b) + Real.sqrt m)) ≤
      C ^ 2 * (X / Real.sqrt (a * b) + 2 * Real.sqrt (X * m) + m) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hroota : Real.sqrt (X / a) ≤ Real.sqrt X :=
    Real.sqrt_le_sqrt ((div_le_self hX ha).trans le_rfl)
  have hrootb : Real.sqrt (X / b) ≤ Real.sqrt X :=
    Real.sqrt_le_sqrt (div_le_self hX hb)
  have hab : Real.sqrt (X / a) * Real.sqrt (X / b) = X / Real.sqrt (a * b) := by
    rw [Real.sqrt_div hX, Real.sqrt_div hX, div_mul_div_comm,
      Real.mul_self_sqrt hX, ← Real.sqrt_mul ha0.le]
  have hm2 := Real.sq_sqrt hm
  have hac := mul_le_mul_of_nonneg_right hroota (Real.sqrt_nonneg m)
  have hbc := mul_le_mul_of_nonneg_right hrootb (Real.sqrt_nonneg m)
  have hinside : (Real.sqrt (X / a) + Real.sqrt m) *
      (Real.sqrt (X / b) + Real.sqrt m) ≤
        X / Real.sqrt (a * b) + 2 * Real.sqrt (X * m) + m := by
    rw [Real.sqrt_mul hX]
    nlinarith
  have hh := mul_le_mul_of_nonneg_left hinside (sq_nonneg C)
  convert hh using 1
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticPoissonErrorBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators SchwartzMap

 theorem quadratic_poisson_error_bound (ψ : 𝓢(ℝ, ℂ)) (A : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, ∀ X U V : ℝ, 0 < X → 0 < U → 0 < V → ∀ L : ℕ,
      ‖quadraticPoissonError q ψ X U V L‖ ≤
        C * (U * (U / X) ^ (A + 1) + X * (X / V) ^ (A + 1) +
          V * (V / X) ^ (A + 1) / ((L : ℝ) + 1) ^ A) := by
  obtain ⟨C₁, hC₁, hc₁⟩ := quadratic_small_divisor_tail ψ A
  obtain ⟨C₂, hC₂, hc₂⟩ := quadratic_large_divisor_tail ψ A
  obtain ⟨C₃, hC₃, hc₃⟩ := quadratic_middle_frequency_tail ψ A
  refine ⟨C₁ + C₂ + C₃, by positivity, ?_⟩
  intro q X U V hX hU hV L
  have h₁ := hc₁ q X U hX hU
  have h₂ := hc₂ q X V hX hV
  have h₃ := hc₃ q X U V hX hV L
  have hh : ‖quadraticPoissonError q ψ X U V L‖ ≤
      C₁ * U * (U / X) ^ (A + 1) + C₂ * X * (X / V) ^ (A + 1) +
        C₃ * V * (V / X) ^ (A + 1) / ((L : ℝ) + 1) ^ A := by
    unfold quadraticPoissonError
    apply (norm_add_le _ _).trans
    apply add_le_add _ h₃
    exact (norm_add_le _ _).trans (add_le_add h₁ h₂)
  apply hh.trans
  calc
    _ = C₁ * (U * (U / X) ^ (A + 1)) + C₂ * (X * (X / V) ^ (A + 1)) +
        C₃ * (V * (V / X) ^ (A + 1) / ((L : ℝ) + 1) ^ A) := by ring
    _ ≤ (C₁ + C₂ + C₃) * (U * (U / X) ^ (A + 1)) +
        (C₁ + C₂ + C₃) * (X * (X / V) ^ (A + 1)) +
        (C₁ + C₂ + C₃) * (V * (V / X) ^ (A + 1) / ((L : ℝ) + 1) ^ A) := by gcongr <;> linarith
    _ = _ := by ring

 theorem quadratic_truncated_poisson_bound (ψ : 𝓢(ℝ, ℂ)) (A : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, [NeZero q] → q ≠ 1 →
      ∀ X U V : ℝ, 0 < X → 0 < U → U ≤ V → ∀ L : ℕ,
      ‖(∑' n : ℤ, (1 : DirichletCharacter ℂ q) (n : ZMod q) * ψ ((n : ℝ) / X)) -
        quadraticPoissonCore q ψ X U V L‖ ≤
      C * (U * (U / X) ^ (A + 1) + X * (X / V) ^ (A + 1) +
        V * (V / X) ^ (A + 1) / ((L : ℝ) + 1) ^ A) := by
  obtain ⟨C, hC, hc⟩ := quadratic_poisson_error_bound ψ A
  refine ⟨C, hC, ?_⟩
  intro q _ hq1 X U V hX hU hUV L
  rw [quadratic_truncated_coprime_poisson hq1 ψ hX hUV L, add_sub_cancel_left]
  exact hc q X U V hX hU (hU.trans_le hUV) L

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/CommonCenterFromTuples.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

noncomputable def liftMomentUpper (J r H Z : ℕ) : ℝ :=
  (J.descFactorial r : ℝ) * ((2 * (H : ℝ) + 1) / (Z : ℝ) ^ r + 1)

theorem exists_commonCenter_of_tuple_lifts (P : Finset ℕ)
    (a : ℕ) (ha : 0 < a) (t : ℕ → ℤ) (k d K H Z : ℕ) (hd : d ≤ k + 1)
    (A V : ℝ) (hA : 0 < A) (hV : 0 < V) (hZ : 0 < Z)
    (hprime : ∀ p ∈ P, p.Prime) (hap : ∀ p ∈ P, a < p)
    (hmin : ∀ p ∈ P, Z ≤ p) (hlog : ∀ p ∈ P, V ≤ Real.log (p : ℝ))
    (hbudget : Real.log (2 * (H : ℝ)) < (K + 1 : ℕ) * V)
    (hsmall : 2 * K * (P.card : ℝ) ≤ A ^ 2)
    (E : Finset (Fin (k + 1) ↪ P))
    (hlift : ∀ e ∈ E, ∃ n ∈ Finset.Ico (-(H : ℤ)) (H + 1),
      ∀ i, ((e i).1 : ℤ) ∣ n - a * t (e i).1)
    (hpositive : 0 < (E.card : ℝ) - A ^ d * liftMomentUpper P.card (k + 1 - d) H Z) :
    ∃ n ∈ Finset.Ico (-(H : ℤ)) (H + 1), ∃ h : ℤ, ∃ m : ℕ,
      0 < m ∧ m ≤ a ∧ h.natAbs.Coprime m ∧ |h| ≤ |n| ∧
      A ≤ ((matchingPrimes P a t n).card : ℝ) ∧
      (E.card : ℝ) - A ^ d * liftMomentUpper P.card (k + 1 - d) H Z ≤
        2 * P.card * ((matchingPrimes P a t n).card : ℝ) ^ k ∧
      ∀ (p : ℕ) (hp : p ∈ matchingPrimes P a t n),
        let _ : Fact p.Prime := ⟨hprime p (Finset.mem_filter.mp hp).1⟩
        (t p : ZMod p) = (h : ZMod p) / (m : ZMod p) := by
  exact exists_commonCenter_of_lift_moments P (Finset.Ico (-(H : ℤ)) (H + 1))
    a ha t k d K hd A (liftMomentUpper P.card (k + 1 - d) H Z) E.card V
    hA hV hprime hap hlog
    (fun n hn m hm hne => liftInterval_log_difference H K V hbudget n m hn hm hne)
    hsmall (interval_factorial_moment_le P hprime a t (k + 1 - d) H Z hZ hmin)
    (interval_factorial_moment_ge P a t (k + 1) H E hlift) hpositive

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticWitnessLift.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators SchwartzMap

theorem eventual_quadratic_witness_lift (B : ℝ) (Φ : 𝓢(ℝ, ℂ))
    (hB : 3 ≤ B) (hΦ : ∀ x : ℝ, B ^ 2 < x → Φ x = 0) :
    ∀ᶠ T : ℝ in atTop, ∀ (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
      (D : ∀ p : ℕ, Finset (ZMod p)) (P : Finset ℕ) (_hP : ∀ p ∈ P, p.Prime)
      (k : ℕ) (e : Fin k ↪ P) (t : ℕ → ℤ) (tM : ℤ) (h₀ : ℕ) (X : ℝ),
      0 < X → (Q.toList.prod : ℝ) ≤ Real.exp (T / 50) →
      (Q.card : ℝ) ≤ T ^ (9999999 / 10000000 : ℝ) →
      Real.exp (10 * T) ≤ (primeTupleProduct P e : ℝ) / X →
      (primeTupleProduct P e : ℝ) / X ≤ Real.exp (14 * T) →
      (∀ i, ((e i).1 : ℤ) ∣ tM - t (e i).1) →
      (∃ U V : Finset ℕ, U ⊆ Q ∧ V ⊆ Q ∧ ∃ s : ℕ, 0 < s ∧ s ≤ Q.toList.prod ^ 4 ∧
        (Real.sqrt 2) ^ U.card * Real.exp (-(Q.card : ℝ)) <
          ‖primeDivisorPositive Q hQ D
            (divisorQuadraticScalar (quadraticInverseResidue (primeTupleProduct P e)) V)
            (fun _ => (h₀ : ℝ) + (tM : ℝ) / primeTupleProduct P e) Φ
            ((primeTupleProduct P e : ℝ) / X) V.toList.prod U s‖) →
      ∃ a ∈ Finset.Icc 1 ⌈Real.exp (13 * T / 100)⌉₊, ∃ n : ℤ,
        |(n : ℝ)| ≤ X * Real.exp (13 * T / 100) ∧
        ∀ i, ((e i).1 : ℤ) ∣ n - (a : ℤ) * t (e i).1 := by
  filter_upwards [eventual_primeDivisorPositive_phase_witness B Φ hB hΦ] with T hw
  intro Q hQ D P hP k e t tM h₀ X hX hL hK hRlo hRhi ht hW
  obtain ⟨U, V, hU, hV, s, hs, hsL, hwitness⟩ := hW
  obtain ⟨a, ha, b, hab⟩ := hw Q hQ D U V (primeTupleProduct P e) h₀ s
    ((tM : ℝ) / primeTupleProduct P e) ((primeTupleProduct P e : ℝ) / X) Q.card
    hU hV hs hsL hL (Nat.cast_nonneg _) hK hRlo hRhi hwitness
  let n := approximationLift a (primeTupleProduct P e) tM b
  have hM := primeTupleProduct_pos P hP e
  have hMR : (0 : ℝ) < primeTupleProduct P e := by exact_mod_cast hM
  refine ⟨a, ha, n, ?_, ?_⟩
  · apply (approximationLift_abs_bound a (primeTupleProduct P e) hM tM b _ hab).trans
    apply le_of_eq
    field_simp
  · intro i
    exact approximationLift_congruence a (primeTupleProduct P e) (e i).1 tM b (t (e i).1)
      (Finset.dvd_prod_of_mem (fun j : Fin k => (e j).1) (Finset.mem_univ i)) (ht i)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/KernelDiscardBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical


theorem exists_large_kernel_discard_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset ℤ) (f : ℤ → ℤ) (root : ℤ → ℕ)
      (m : ℕ) (h : ℤ) (X H : ℝ), 0 < m → 0 ≤ X → 0 < H →
      h.natAbs.Coprime m →
      (∀ x ∈ S, f x * (root x : ℤ) ^ 2 = (m : ℤ) * x - h) →
      (∀ x ∈ S, ∀ y ∈ S, |((x - y : ℤ) : ℝ)| ≤ X) →
      ((S.filter fun x => H < |(f x : ℝ)|).card : ℝ) ≤
        (S.image f).card * (C * (Real.sqrt (X / H) + Real.sqrt m)) := by
  obtain ⟨C, hC, hpop⟩ := exists_kernel_population_uniform_bound
  refine ⟨C, hC, ?_⟩
  intro S f root m h X H hm hX hH hred hroot hspan
  let R := S.filter fun x => H < |(f x : ℝ)|
  have hRS : R ⊆ S := Finset.filter_subset _ _
  have hfiber (u : ℤ) (hu : u ∈ R.image f) :
      ((R.filter fun x => f x = u).card : ℝ) ≤ C * (Real.sqrt (X / H) + Real.sqrt m) := by
    obtain ⟨x, hx, hxu⟩ := Finset.mem_image.mp hu
    have hlarge : H < |(u : ℝ)| := by
      have hh := (Finset.mem_filter.mp hx).2
      rwa [hxu] at hh
    have hu0 : u ≠ 0 := by
      intro hu0
      simp only [hu0, Int.cast_zero, abs_zero] at hlarge
      linarith
    have hb := hpop (R.filter fun x => f x = u) root m h u X hm hu0 hred
      (by
        intro y hy
        obtain ⟨hy, heq⟩ := Finset.mem_filter.mp hy
        simpa only [heq] using hroot y (hRS hy))
      (by
        intro y hy z hz
        exact hspan y (hRS (Finset.mem_filter.mp hy).1) z (hRS (Finset.mem_filter.mp hz).1))
    apply hb.trans
    apply mul_le_mul_of_nonneg_left _ hC.le
    exact add_le_add (Real.sqrt_le_sqrt
      (div_le_div_of_nonneg_left hX hH hlarge.le)) le_rfl
  have hc : (R.card : ℝ) ≤ (R.image f).card *
      (C * (Real.sqrt (X / H) + Real.sqrt m)) := by
    rw [Finset.card_eq_sum_card_image f R, Nat.cast_sum]
    simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul (R.image f)
      (fun u => ((R.filter fun x => f x = u).card : ℝ)) _ hfiber
  apply hc.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card (Finset.image_subset_image hRS)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticCharacterReal.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex

theorem quadratic_character_im_zero {q : ℕ} (χ : DirichletCharacter ℂ q)
    (hχ : χ ^ 2 = 1) (x : ZMod q) : (χ x).im = 0 := by
  by_cases hx : IsUnit x
  · have hh := congrArg (fun ψ : DirichletCharacter ℂ q => ψ x) hχ
    have hs : χ x ^ 2 = 1 := by simpa only [pow_two, MulChar.mul_apply, MulChar.one_apply hx] using hh
    rcases (sq_eq_one_iff).mp hs with he | he <;> simp [he]
  · rw [χ.map_nonunit hx]
    rfl

noncomputable def realPartCharacter {q : ℕ} (χ : DirichletCharacter ℂ q)
    (hχ : ∀ x, (χ x).im = 0) : DirichletCharacter ℝ q where
  toFun x := (χ x).re
  map_one' := by simp
  map_mul' := by
    intro x y
    simp only [map_mul, Complex.mul_re, hχ, mul_zero, sub_zero]
  map_nonunit' := by intro x hx; simp [χ.map_nonunit hx]

theorem realPartCharacter_complexification {q : ℕ} (χ : DirichletCharacter ℂ q)
    (hχ : ∀ x, (χ x).im = 0) :
    (realPartCharacter χ hχ).ringHomComp Complex.ofRealHom = χ := by
  ext x
  apply Complex.ext
  · rfl
  · simpa only [MulChar.ringHomComp_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_im] using (hχ x).symm

theorem complexification_conductor {q : ℕ} [NeZero q] (χ : DirichletCharacter ℝ q) :
    DirichletCharacter.conductor (χ.ringHomComp Complex.ofRealHom) = χ.conductor := by
  have hf (d : ℕ) : DirichletCharacter.FactorsThrough
      (χ.ringHomComp Complex.ofRealHom) d ↔ χ.FactorsThrough d := by
    by_cases hd : d ∣ q
    · rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hd,
        DirichletCharacter.factorsThrough_iff_ker_unitsMap hd]
      constructor <;> intro h x hx
      · have hh := h hx
        rw [MonoidHom.mem_ker, Units.ext_iff, MulChar.coe_toUnitHom, Units.val_one] at hh ⊢
        simpa using hh
      · have hh := h hx
        rw [MonoidHom.mem_ker, Units.ext_iff, MulChar.coe_toUnitHom, Units.val_one] at hh ⊢
        simp [hh]
    · exact ⟨fun h => (hd h.dvd).elim, fun h => (hd h.dvd).elim⟩
  unfold DirichletCharacter.conductor
  congr 1
  ext d
  exact hf d

noncomputable def PrimitiveComplexCharacter.asReal (χ : PrimitiveComplexCharacter)
    (hχ : χ.character ^ 2 = 1) : PrimitiveRealCharacter where
  modulus := χ.modulus
  positive := χ.positive
  character := realPartCharacter χ.character (quadratic_character_im_zero χ.character hχ)
  primitive := by
    let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
    rw [DirichletCharacter.isPrimitive_def, ← complexification_conductor,
      realPartCharacter_complexification]
    exact χ.primitive
  nontrivial := by
    intro he
    apply χ.nontrivial
    rw [← realPartCharacter_complexification χ.character (quadratic_character_im_zero χ.character hχ), he]
    simp

@[simp] theorem PrimitiveComplexCharacter.asReal_asComplex (χ : PrimitiveComplexCharacter)
    (hχ : χ.character ^ 2 = 1) : (χ.asReal hχ).asComplex = χ := by
  cases χ
  dsimp only [asReal, PrimitiveRealCharacter.asComplex, PrimitiveRealCharacter.complexCharacter]
  congr
  exact realPartCharacter_complexification _ _

end Ostmann

end OAI

end
