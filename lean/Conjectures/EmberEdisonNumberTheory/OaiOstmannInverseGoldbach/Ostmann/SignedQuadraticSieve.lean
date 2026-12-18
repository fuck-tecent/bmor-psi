import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticKernelCollision
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.LogDerivativeDiskBound
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SquareProductMoment
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SignedSquarefreeRange
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SquarefreeJacobiCharacter

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticSieve/PrimitiveKernelCharacter.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem character_ne_one_of_conductor_dvd {n N : ℕ} [NeZero n]
    (χ : DirichletCharacter ℝ n) (hN : 1 < N) (hdiv : N ∣ χ.conductor) : χ ≠ 1 := by
  intro h
  rw [h, DirichletCharacter.conductor_one] at hdiv
  have := Nat.dvd_one.mp hdiv
  omega

noncomputable def primitiveRealOfCharacter {n : ℕ} [NeZero n]
    (χ : DirichletCharacter ℝ n) (hχ : χ ≠ 1) : PrimitiveRealCharacter where
  modulus := χ.conductor
  positive := Nat.pos_of_ne_zero χ.conductor_ne_zero
  character := χ.primitiveCharacter
  primitive := χ.primitiveCharacter_isPrimitive
  nontrivial := by
    intro h
    have he : χ = 1 := by
      rw [← χ.changeLevel_primitiveCharacter, h, map_one]
    exact hχ he

theorem primitiveRealOfCharacter_value {n : ℕ} [NeZero n]
    (χ : DirichletCharacter ℝ n) (hχ : χ ≠ 1) (a : ℕ) (ha : a.Coprime n) :
    (primitiveRealOfCharacter χ hχ).character a = χ a := by
  change χ.primitiveCharacter (a : ZMod χ.conductor) = χ (a : ZMod n)
  rw [← Int.cast_natCast (R := ZMod χ.conductor),
    ← Int.cast_natCast (R := ZMod n)]
  exact χ.primitiveCharacter_apply_of_isCoprime (Nat.isCoprime_iff_coprime.mpr ha)


theorem exists_odd_kernel_primitive (N : ℕ) (hN : 1 < N) (hsf : Squarefree N)
    (hodd : Odd N) (negative : Bool) :
    ∃ χ : PrimitiveRealCharacter, N ∣ χ.modulus ∧ χ.modulus ≤ 4 * N ∧
      ∀ a : ℕ, Odd a → a.Coprime N →
        χ.character a = (jacobiSym (if negative then -(N : ℤ) else N) a : ℝ) := by
  let : NeZero N := ⟨by omega⟩
  let : NeZero (Nat.lcm N 4) := ⟨Nat.lcm_ne_zero (NeZero.ne N) (by decide)⟩
  let ψ := signedOddKernelCharacter N negative
  have hb := signedOddKernelCharacter_conductor_bounds N negative hsf hodd
  have hn : ψ ≠ 1 := character_ne_one_of_conductor_dvd ψ hN hb.1
  refine ⟨primitiveRealOfCharacter ψ hn, hb.1, hb.2, ?_⟩
  intro a ha haN
  have ha4 : a.Coprime 4 := by simpa using ha.coprime_two_right.pow_right 2
  have hac : a.Coprime (Nat.lcm N 4) :=
    (haN.mul_right ha4).of_dvd_right (Nat.lcm_dvd_mul N 4)
  rw [primitiveRealOfCharacter_value ψ hn a hac]
  exact signedOddKernelCharacter_value N negative hodd a hac ha

theorem exists_even_kernel_primitive (N : ℕ) (hN : 1 < N) (hsf : Squarefree N)
    (hodd : Odd N) (negative : Bool) :
    ∃ χ : PrimitiveRealCharacter, N ∣ χ.modulus ∧ χ.modulus ≤ 8 * N ∧
      ∀ a : ℕ, Odd a → a.Coprime N →
        χ.character a = (jacobiSym (if negative then -(2 * (N : ℤ)) else 2 * N) a : ℝ) := by
  let : NeZero N := ⟨by omega⟩
  let : NeZero (Nat.lcm N 8) := ⟨Nat.lcm_ne_zero (NeZero.ne N) (by decide)⟩
  let ψ := signedEvenKernelCharacter N negative
  have hb := signedEvenKernelCharacter_conductor_bounds N negative hsf hodd
  have hn : ψ ≠ 1 := character_ne_one_of_conductor_dvd ψ hN hb.1
  refine ⟨primitiveRealOfCharacter ψ hn, hb.1, hb.2, ?_⟩
  intro a ha haN
  have ha8 : a.Coprime 8 := by simpa using ha.coprime_two_right.pow_right 3
  have hac : a.Coprime (Nat.lcm N 8) :=
    (haN.mul_right ha8).of_dvd_right (Nat.lcm_dvd_mul N 8)
  rw [primitiveRealOfCharacter_value ψ hn a hac]
  exact signedEvenKernelCharacter_value N negative hodd a hac ha

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticSieve/WeightedJacobiMoment.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

def realJacobi (n m : ℕ) : ℝ := (jacobiSym (n : ℤ) m : ℝ)

theorem realJacobi_abs_le (n m : ℕ) : |realJacobi n m| ≤ 1 := by
  rcases jacobiSym.trichotomy (n : ℤ) m with h | h | h <;> simp [realJacobi, h]

theorem realJacobi_prod {ι : Type*} (S : Finset ι) (s : ι → ℕ) (m : ℕ) :
    realJacobi (∏ i ∈ S, s i) m = ∏ i ∈ S, realJacobi (s i) m := by
  let J : ℕ →* ℝ :=
    { toFun := fun n => realJacobi n m
      map_one' := by simp [realJacobi, jacobiSym.one_left]
      map_mul' := fun a b => by simp [realJacobi, jacobiSym.mul_left] }
  exact map_prod J s S

theorem weighted_jacobi_abs_le_mass (T : Finset ℕ) (μ : ℕ → ℝ)
    (hμ : ∀ m ∈ T, 0 ≤ μ m) (n : ℕ) :
    |∑ m ∈ T, μ m * realJacobi n m| ≤ ∑ m ∈ T, μ m := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro m hm
  rw [abs_mul, abs_of_nonneg (hμ m hm)]
  exact (mul_le_mul_of_nonneg_left (realJacobi_abs_le n m) (hμ m hm)).trans_eq (mul_one _)

theorem weighted_jacobi_moment_expansion {ι : Type*} [Fintype ι]
    (T : Finset ℕ) (μ : ℕ → ℝ) (s : ι → ℕ) (a : ι → ℝ) (q : ℕ) :
    (∑ m ∈ T, μ m * (∑ i, a i * realJacobi (s i) m) ^ q) =
      ∑ t : Fin q → ι, (∏ j, a (t j)) *
        ∑ m ∈ T, μ m * realJacobi (∏ j, s (t j)) m := by
  simp_rw [Fintype.sum_pow, Finset.prod_mul_distrib, ← realJacobi_prod, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  apply Finset.sum_congr rfl
  intro m hm
  ring


theorem weighted_jacobi_even_moment_bound (hB : PublishedBonamiBound)
    (P S T : Finset ℕ) (hS : ∀ s ∈ S, Squarefree s)
    (hP : ∀ s ∈ S, s.primeFactors ⊆ P) (μ : ℕ → ℝ)
    (hμ : ∀ m ∈ T, 0 ≤ μ m) (a : S → ℝ) (l : ℕ) (hl : 0 < l)
    (E : ℝ) (hE : 0 ≤ E)
    (hns : ∀ t : Fin (2 * l) → S, ¬IsSquare (∏ j, (t j).val) →
      |∑ m ∈ T, μ m * realJacobi (∏ j, (t j).val) m| ≤ E) :
    (∑ m ∈ T, μ m * |∑ s : S, a s * realJacobi s.val m| ^ (2 * l)) ≤
      (∑ m ∈ T, μ m) *
        (∑ s : S, ((2 * l - 1 : ℕ) : ℝ) ^ s.val.primeFactors.card * |a s| ^ 2) ^ l +
      E * (∑ s : S, |a s|) ^ (2 * l) := by
  classical
  let W := ∑ m ∈ T, μ m
  have hW : 0 ≤ W := Finset.sum_nonneg hμ
  have hJ (t : Fin (2 * l) → S) :
      |∑ m ∈ T, μ m * realJacobi (∏ j, (t j).val) m| ≤
        W * (if IsSquare (∏ j, (t j).val) then 1 else 0) + E := by
    split_ifs with ht
    · have hh := weighted_jacobi_abs_le_mass T μ hμ (∏ j, (t j).val)
      dsimp [W]
      linarith
    · simpa only [mul_zero, zero_add] using hns t ht
  simp only [Even.pow_abs (even_two_mul l)]
  rw [weighted_jacobi_moment_expansion]
  calc
    _ ≤ ∑ t : Fin (2 * l) → S, (∏ j, |a (t j)|) *
        (W * (if IsSquare (∏ j, (t j).val) then 1 else 0) + E) := by
      apply Finset.sum_le_sum
      intro t ht
      calc
        _ ≤ |(∏ j, a (t j)) * ∑ m ∈ T, μ m * realJacobi (∏ j, (t j).val) m| := le_abs_self _
        _ = (∏ j, |a (t j)|) * |∑ m ∈ T, μ m * realJacobi (∏ j, (t j).val) m| := by
          rw [abs_mul, Finset.abs_prod]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hJ t) (Finset.prod_nonneg (fun _ _ => abs_nonneg _))
    _ = W * (∑ t : Fin (2 * l) → S, (∏ j, |a (t j)|) *
        (if IsSquare (∏ j, (t j).val) then 1 else 0)) + E * (∑ s : S, |a s|) ^ (2 * l) := by
      rw [Fintype.sum_pow, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro t ht
      ring
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left
      (squarefree_diagonal_bonami hB P S hS hP (fun s => |a s|) l hl) hW) _

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticSieve/JacobiComplex.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

noncomputable def jacobiComplex (M : ℕ) [NeZero M] : DirichletCharacter ℂ M :=
  (jacobiCharacterInt M).ringHomComp (Int.castRingHom ℂ)

theorem jacobiComplex_natCast (M : ℕ) [NeZero M] (s : ℕ) :
    jacobiComplex M (s : ZMod M) = (realJacobi s M : ℂ) := by
  change ((jacobiCharacterInt M) (s : ZMod M) : ℂ) = ((jacobiSym (s : ℤ) M : ℝ) : ℂ)
  rw [← Int.cast_natCast s, jacobiCharacterInt_intCast]
  simp

theorem jacobiComplex_isQuadratic (M : ℕ) [NeZero M] : (jacobiComplex M).IsQuadratic := by
  apply MulChar.IsQuadratic.comp
  intro a
  change jacobiSym (a.val : ℤ) M = 0 ∨ jacobiSym (a.val : ℤ) M = 1 ∨ jacobiSym (a.val : ℤ) M = -1
  rcases jacobiSym.trichotomy (a.val : ℤ) M with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticSieve/ComplexJacobiPrimitive.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann


theorem real_character_primitive_complex {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℝ N) (hχ : χ.IsPrimitive) :
    DirichletCharacter.IsPrimitive (χ.ringHomComp Complex.ofRealHom) := by
  let ψ : DirichletCharacter ℂ N := χ.ringHomComp Complex.ofRealHom
  have hd := ψ.conductor_dvd_level
  have hfactor : χ.FactorsThrough ψ.conductor := by
    apply (DirichletCharacter.factorsThrough_iff_ker_unitsMap hd).mpr
    intro u hu
    have hp := (DirichletCharacter.factorsThrough_iff_ker_unitsMap hd).mp
      ψ.factorsThrough_conductor hu
    rw [MonoidHom.mem_ker, Units.ext_iff, MulChar.coe_toUnitHom, Units.val_one] at hp ⊢
    change (χ (u : ZMod N) : ℂ) = 1 at hp
    exact_mod_cast hp
  have hn : N ∣ ψ.conductor := by
    have hh := χ.conductor_dvd_of_mem_conductorSet hfactor
    rwa [hχ] at hh
  exact Nat.dvd_antisymm hd hn

theorem jacobiComplex_eq_real_comp (N : ℕ) [NeZero N] :
    jacobiComplex N = (jacobiCharacter N).ringHomComp Complex.ofRealHom := by
  ext a
  change ((jacobiCharacterInt N) (a : ZMod N) : ℂ) =
    (((jacobiCharacterInt N) (a : ZMod N) : ℝ) : ℂ)
  simp only [Complex.ofReal_intCast]

theorem jacobiComplex_squarefree_primitive (N : ℕ) [NeZero N]
    (hN : Squarefree N) (hodd : Odd N) : (jacobiComplex N).IsPrimitive := by
  rw [jacobiComplex_eq_real_comp]
  exact real_character_primitive_complex _ (jacobiCharacter_squarefree_primitive N hN hodd)

theorem jacobiComplex_intCast (N : ℕ) [NeZero N] (n : ℤ) :
    jacobiComplex N (n : ZMod N) = (jacobiSym n N : ℂ) := by
  change ((jacobiCharacterInt N) (n : ZMod N) : ℂ) = (jacobiSym n N : ℂ)
  rw [jacobiCharacterInt_intCast]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticSieve/SignedQuadraticSieve.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def quadraticNumeratorTwist (d : ℤ) (b : ℕ → ℂ) (s : ℕ) : ℂ :=
  b s * (jacobiSym d s : ℂ)

theorem quadraticSieveEnergy_numeratorTwist_le (N : ℕ) (d : ℤ) (b : ℕ → ℂ) :
    quadraticSieveEnergy N (quadraticNumeratorTwist d b) ≤ quadraticSieveEnergy N b := by
  apply Finset.sum_le_sum
  intro s _
  rcases jacobiSym.trichotomy d s with h | h | h <;>
    simp [quadraticNumeratorTwist, h]

theorem quadraticTransposeSum_mul (N : ℕ) (b : ℕ → ℂ) (d u : ℤ) :
    quadraticTransposeSum N b (d * u) =
      quadraticTransposeSum N (quadraticNumeratorTwist d b) u := by
  apply Finset.sum_congr rfl
  intro s _
  simp only [jacobiSym.mul_left, Int.cast_mul, quadraticNumeratorTwist, mul_assoc]

theorem quadratic_twist_sum_bound (M N : ℕ) (C ε : ℝ) (b : ℕ → ℂ) (d : ℤ)
    (hK : 0 ≤ C * ((M : ℝ) * N) ^ ε * ((M : ℝ) + N))
    (hb : ∀ b' : ℕ → ℂ,
      (∑ v ∈ oddSquarefreeRange M, ‖quadraticTransposeSum N b' v‖ ^ 2) ≤
        C * ((M : ℝ) * N) ^ ε * ((M : ℝ) + N) * quadraticSieveEnergy N b') :
    (∑ v ∈ oddSquarefreeRange M, ‖quadraticTransposeSum N b (d * v)‖ ^ 2) ≤
      C * ((M : ℝ) * N) ^ ε * ((M : ℝ) + N) * quadraticSieveEnergy N b := by
  calc
    _ = ∑ v ∈ oddSquarefreeRange M,
        ‖quadraticTransposeSum N (quadraticNumeratorTwist d b) v‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro v _
      rw [quadraticTransposeSum_mul]
    _ ≤ _ := (hb (quadraticNumeratorTwist d b)).trans
      (mul_le_mul_of_nonneg_left (quadraticSieveEnergy_numeratorTwist_le N d b) hK)


theorem quadratic_signed_bound (P : PublishedQuadraticLargeSieve)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M N : ℕ, 1 ≤ M → 1 ≤ N → ∀ b : ℕ → ℂ,
      (∑ u ∈ signedSquarefreeRange M, ‖quadraticTransposeSum N b u‖ ^ 2) ≤
        C * ((M : ℝ) * N) ^ ε * ((M : ℝ) + N) * quadraticSieveEnergy N b := by
  obtain ⟨C, hC, hbound⟩ := quadratic_transpose_odd_bound P ε hε
  refine ⟨4 * C, by positivity, ?_⟩
  intro M N hM hN b
  have hK : 0 ≤ C * ((M : ℝ) * N) ^ ε * ((M : ℝ) + N) := by positivity
  calc
    _ ≤ ∑ d ∈ quadraticSigns, ∑ v ∈ oddSquarefreeRange M,
        ‖quadraticTransposeSum N b (d * v)‖ ^ 2 :=
      by
        exact sum_signedSquarefreeRange_le M _ (fun _ => sq_nonneg _)
    _ ≤ ∑ _d ∈ quadraticSigns,
        C * ((M : ℝ) * N) ^ ε * ((M : ℝ) + N) * quadraticSieveEnergy N b := by
      apply Finset.sum_le_sum
      intro d _
      exact quadratic_twist_sum_bound M N C ε b d hK (hbound M N hM hN)
    _ = _ := by
      rw [Finset.sum_const, show quadraticSigns.card = 4 by norm_num [quadraticSigns]]
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
      ring


theorem quadratic_kernel_count (P : PublishedQuadraticLargeSieve)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M N : ℕ) (b : ℕ → ℂ) (U : Finset ℤ) (a : ℝ),
      1 ≤ M → 1 ≤ N → 0 < a → U ⊆ signedSquarefreeRange M →
      (∀ u ∈ U, a ≤ ‖quadraticTransposeSum N b u‖) →
      (U.card : ℝ) ≤ C * ((M : ℝ) * N) ^ ε * ((M : ℝ) + N) *
        quadraticSieveEnergy N b / a ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := quadratic_signed_bound P ε hε
  refine ⟨C, hC, ?_⟩
  intro M N b U a hM hN ha hU htest
  apply (le_div_iff₀ (sq_pos_of_pos ha)).mpr
  calc
    (U.card : ℝ) * a ^ 2 = ∑ _u ∈ U, a ^ 2 := by simp
    _ ≤ ∑ u ∈ U, ‖quadraticTransposeSum N b u‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro u hu
      exact pow_le_pow_left₀ ha.le (htest u hu) 2
    _ ≤ ∑ u ∈ signedSquarefreeRange M, ‖quadraticTransposeSum N b u‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hU (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := hbound M N hM hN b

end Ostmann

end OAI

end
