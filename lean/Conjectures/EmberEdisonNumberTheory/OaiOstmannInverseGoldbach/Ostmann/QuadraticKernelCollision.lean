import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SquarefreeJacobiCharacter
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SignedSquarefreeRange
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RootPopulations
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RootContradiction
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticSplitRoot

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticReciprocityCharacter.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem jacobi_odd_numerator_formula (N a : ℕ) (hN : Odd N) (ha : Odd a) :
    jacobiSym (N : ℤ) a = jacobiSym (a : ℤ) N * (ZMod.χ₄ a) ^ (N / 2) := by
  have h := jacobiSym.quadratic_reciprocity' hN ha
  rw [qrSign.symm ha hN, qrSign.neg_one_pow hN ha] at h
  rw [ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp ha), ← pow_mul]
  rw [Nat.mul_comm (a / 2) (N / 2)]
  exact h.trans (mul_comm _ _)

theorem jacobi_negative_odd_formula (N a : ℕ) (hN : Odd N) (ha : Odd a) :
    jacobiSym (-(N : ℤ)) a = jacobiSym (a : ℤ) N * (ZMod.χ₄ a) ^ (N / 2 + 1) := by
  rw [jacobiSym.neg _ ha, jacobi_odd_numerator_formula N a hN ha, pow_succ]
  ring

theorem jacobi_twice_odd_formula (N a : ℕ) (hN : Odd N) (ha : Odd a) :
    jacobiSym (2 * (N : ℤ)) a =
      jacobiSym (a : ℤ) N * (ZMod.χ₄ a) ^ (N / 2) * ZMod.χ₈ a := by
  rw [jacobiSym.mul_left, jacobiSym.at_two ha, jacobi_odd_numerator_formula N a hN ha]
  ring

theorem jacobi_negative_twice_odd_formula (N a : ℕ) (hN : Odd N) (ha : Odd a) :
    jacobiSym (-(2 * (N : ℤ))) a =
      jacobiSym (a : ℤ) N * (ZMod.χ₄ a) ^ (N / 2 + 1) * ZMod.χ₈ a := by
  rw [jacobiSym.neg _ ha, jacobi_twice_odd_formula N a hN ha, pow_succ]
  ring

noncomputable def realFourCharacter : DirichletCharacter ℝ 4 :=
  ZMod.χ₄.ringHomComp (Int.castRingHom ℝ)

noncomputable def realEightCharacter : DirichletCharacter ℝ 8 :=
  ZMod.χ₈.ringHomComp (Int.castRingHom ℝ)

@[simp] theorem realFourCharacter_apply (a : ℕ) : realFourCharacter (a : ZMod 4) = (ZMod.χ₄ a : ℝ) := by
  rfl

@[simp] theorem realEightCharacter_apply (a : ℕ) : realEightCharacter (a : ZMod 8) = (ZMod.χ₈ a : ℝ) := by
  rfl

noncomputable def signedOddKernelCharacter (N : ℕ) [NeZero N] (negative : Bool) :
    DirichletCharacter ℝ (Nat.lcm N 4) :=
  DirichletCharacter.mul (jacobiCharacter N)
    (realFourCharacter ^ (N / 2 + if negative then 1 else 0))

theorem signedOddKernelCharacter_value (N : ℕ) [NeZero N] (negative : Bool)
    (hN : Odd N) (a : ℕ) (ha : a.Coprime (Nat.lcm N 4)) (haodd : Odd a) :
    signedOddKernelCharacter N negative (a : ZMod (Nat.lcm N 4)) =
      (jacobiSym (if negative then -(N : ℤ) else (N : ℤ)) a : ℝ) := by
  have hcop : IsCoprime (a : ℤ) (Nat.lcm N 4) := Nat.isCoprime_iff_coprime.mpr ha
  have hunit : IsUnit (a : ZMod 4) := (ZMod.isUnit_iff_coprime a 4).mpr
    (ha.of_dvd_right (Nat.dvd_lcm_right N 4))
  rw [← Int.cast_natCast (R := ZMod (Nat.lcm N 4))]
  rw [signedOddKernelCharacter, DirichletCharacter.mul, MulChar.mul_apply,
    DirichletCharacter.changeLevel_eq_cast_of_dvd' _ _ hcop,
    DirichletCharacter.changeLevel_eq_cast_of_dvd' _ _ hcop,
    jacobiCharacter_intCast]
  have hpow (k : ℕ) : (realFourCharacter ^ k) ((a : ℤ) : ZMod 4) = (ZMod.χ₄ a : ℝ) ^ k := by
    rw [Int.cast_natCast, ← hunit.unit_spec, MulChar.pow_apply_coe]
    rfl
  rw [hpow]
  cases negative
  · simp only [Bool.false_eq_true, ite_false, add_zero]
    exact_mod_cast (jacobi_odd_numerator_formula N a hN haodd).symm
  · simp only [ite_true]
    exact_mod_cast (jacobi_negative_odd_formula N a hN haodd).symm

noncomputable def evenKernelTwist (k : ℕ) : DirichletCharacter ℝ 8 :=
  (realFourCharacter ^ k).changeLevel (by decide : 4 ∣ 8) * realEightCharacter

theorem evenKernelTwist_value (k a : ℕ) (ha : a.Coprime 8) :
    evenKernelTwist k (a : ZMod 8) = (ZMod.χ₄ a : ℝ) ^ k * (ZMod.χ₈ a : ℝ) := by
  have hcop : IsCoprime (a : ℤ) 8 := Nat.isCoprime_iff_coprime.mpr ha
  have hunit : IsUnit (a : ZMod 4) := (ZMod.isUnit_iff_coprime a 4).mpr
    (ha.of_dvd_right (by decide : 4 ∣ 8))
  rw [evenKernelTwist, MulChar.mul_apply, ← Int.cast_natCast (R := ZMod 8),
    DirichletCharacter.changeLevel_eq_cast_of_dvd' _ _ hcop, Int.cast_natCast,
    ← hunit.unit_spec, MulChar.pow_apply_coe, hunit.unit_spec]
  rfl

noncomputable def signedEvenKernelCharacter (N : ℕ) [NeZero N] (negative : Bool) :
    DirichletCharacter ℝ (Nat.lcm N 8) :=
  DirichletCharacter.mul (jacobiCharacter N)
    (evenKernelTwist (N / 2 + if negative then 1 else 0))

theorem signedEvenKernelCharacter_value (N : ℕ) [NeZero N] (negative : Bool)
    (hN : Odd N) (a : ℕ) (ha : a.Coprime (Nat.lcm N 8)) (haodd : Odd a) :
    signedEvenKernelCharacter N negative (a : ZMod (Nat.lcm N 8)) =
      (jacobiSym (if negative then -(2 * (N : ℤ)) else 2 * (N : ℤ)) a : ℝ) := by
  have hcop : IsCoprime (a : ℤ) (Nat.lcm N 8) := Nat.isCoprime_iff_coprime.mpr ha
  rw [← Int.cast_natCast (R := ZMod (Nat.lcm N 8)), signedEvenKernelCharacter,
    DirichletCharacter.mul, MulChar.mul_apply,
    DirichletCharacter.changeLevel_eq_cast_of_dvd' _ _ hcop,
    DirichletCharacter.changeLevel_eq_cast_of_dvd' _ _ hcop, jacobiCharacter_intCast,
    Int.cast_natCast, evenKernelTwist_value _ _ (ha.of_dvd_right (Nat.dvd_lcm_right N 8))]
  rw [← mul_assoc]
  cases negative
  · simp only [Bool.false_eq_true, ite_false, add_zero]
    exact_mod_cast (jacobi_twice_odd_formula N a hN haodd).symm
  · simp only [ite_true]
    exact_mod_cast (jacobi_negative_twice_odd_formula N a hN haodd).symm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticKernelConductor.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann


theorem conductor_dvd_conductor_mul {n : ℕ} [NeZero n]
    (χ ψ : DirichletCharacter ℝ n) (hcop : χ.conductor.Coprime ψ.conductor) :
    χ.conductor ∣ (χ * ψ).conductor := by
  have h := DirichletCharacter.conductor_mul_dvd_lcm_conductor (χ * ψ) ψ⁻¹
  rw [mul_inv_cancel_right, DirichletCharacter.conductor_inv] at h
  exact hcop.dvd_of_dvd_mul_right (h.trans (Nat.lcm_dvd_mul _ _))


theorem odd_part_dvd_twisted_conductor (N t : ℕ) [NeZero N] [NeZero t]
    (hN : Squarefree N) (hodd : Odd N) (hcop : N.Coprime t)
    (ψ : DirichletCharacter ℝ t) :
    N ∣ (DirichletCharacter.mul (jacobiCharacter N) ψ).conductor := by
  let : NeZero (Nat.lcm N t) := ⟨Nat.lcm_ne_zero (NeZero.ne N) (NeZero.ne t)⟩
  let χ' := (jacobiCharacter N).changeLevel (Nat.dvd_lcm_left N t)
  let ψ' := ψ.changeLevel (Nat.dvd_lcm_right N t)
  have hχ : χ'.conductor = N := by
    rw [DirichletCharacter.conductor_changeLevel]
    exact jacobiCharacter_squarefree_primitive N hN hodd
  have hψ : ψ'.conductor ∣ t := by
    rw [DirichletCharacter.conductor_changeLevel]
    exact ψ.conductor_dvd_level
  have hc : χ'.conductor.Coprime ψ'.conductor := by
    rw [hχ]
    exact hcop.of_dvd_right hψ
  change N ∣ (χ' * ψ').conductor
  simpa only [hχ] using conductor_dvd_conductor_mul χ' ψ' hc

theorem signedOddKernelCharacter_conductor_bounds (N : ℕ) [NeZero N]
    (negative : Bool) (hN : Squarefree N) (hodd : Odd N) :
    N ∣ (signedOddKernelCharacter N negative).conductor ∧
    (signedOddKernelCharacter N negative).conductor ≤ 4 * N := by
  let : NeZero (Nat.lcm N 4) := ⟨Nat.lcm_ne_zero (NeZero.ne N) (by decide)⟩
  refine ⟨odd_part_dvd_twisted_conductor N 4 hN hodd ?_ _, ?_⟩
  · simpa using hodd.coprime_two_right.pow_right 2
  · exact (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne (Nat.lcm N 4)))
      (signedOddKernelCharacter N negative).conductor_dvd_level).trans
      ((Nat.lcm_le_mul (Nat.pos_of_ne_zero (NeZero.ne N)) (by decide : 0 < 4)).trans_eq (Nat.mul_comm N 4))

theorem signedEvenKernelCharacter_conductor_bounds (N : ℕ) [NeZero N]
    (negative : Bool) (hN : Squarefree N) (hodd : Odd N) :
    N ∣ (signedEvenKernelCharacter N negative).conductor ∧
    (signedEvenKernelCharacter N negative).conductor ≤ 8 * N := by
  let : NeZero (Nat.lcm N 8) := ⟨Nat.lcm_ne_zero (NeZero.ne N) (by decide)⟩
  refine ⟨odd_part_dvd_twisted_conductor N 8 hN hodd ?_ _, ?_⟩
  · simpa using hodd.coprime_two_right.pow_right 3
  · exact (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne (Nat.lcm N 8)))
      (signedEvenKernelCharacter N negative).conductor_dvd_level).trans
      ((Nat.lcm_le_mul (Nat.pos_of_ne_zero (NeZero.ne N)) (by decide : 0 < 8)).trans_eq (Nat.mul_comm N 8))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticSieveTranspose.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def quadraticTransposeSum (N : ℕ) (b : ℕ → ℂ) (u : ℤ) : ℂ :=
  ∑ s ∈ oddSquarefreeRange N, b s * (jacobiSym u s : ℂ)

def reciprocityTwist (b : ℕ → ℂ) (s : ℕ) : ℂ := if s % 4 = 3 then -b s else b s

theorem quadraticSieveEnergy_reciprocityTwist (N : ℕ) (b : ℕ → ℂ) :
    quadraticSieveEnergy N (reciprocityTwist b) = quadraticSieveEnergy N b := by
  apply Finset.sum_congr rfl
  intro s _
  unfold reciprocityTwist
  split_ifs <;> simp

theorem quadraticTransposeSum_one_mod_four (N : ℕ) (b : ℕ → ℂ) (u : ℕ)
    (hu : u % 4 = 1) : quadraticTransposeSum N b u = quadraticSieveSum N b u := by
  apply Finset.sum_congr rfl
  intro s hs
  have hsodd := (Finset.mem_filter.mp hs).2.1
  rw [jacobiSym.quadratic_reciprocity_one_mod_four hu hsodd]

theorem quadraticTransposeSum_three_mod_four (N : ℕ) (b : ℕ → ℂ) (u : ℕ)
    (hu : u % 4 = 3) :
    quadraticTransposeSum N b u = quadraticSieveSum N (reciprocityTwist b) u := by
  apply Finset.sum_congr rfl
  intro s hs
  have hsodd := (Finset.mem_filter.mp hs).2.1
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hsodd) with hs1 | hs3
  · rw [jacobiSym.quadratic_reciprocity_one_mod_four' (Nat.odd_iff.mpr (by omega)) hs1]
    simp [reciprocityTwist, hs1]
  · rw [jacobiSym.quadratic_reciprocity_three_mod_four hu hs3]
    simp [reciprocityTwist, hs3]

theorem quadratic_transpose_odd_bound (P : PublishedQuadraticLargeSieve)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M N : ℕ, 1 ≤ M → 1 ≤ N → ∀ b : ℕ → ℂ,
      (∑ u ∈ oddSquarefreeRange M, ‖quadraticTransposeSum N b u‖ ^ 2) ≤
        C * ((M : ℝ) * N) ^ ε * ((M : ℝ) + N) * quadraticSieveEnergy N b := by
  obtain ⟨C, hC, hb⟩ := P ε hε
  refine ⟨2 * C, by positivity, ?_⟩
  intro M N hM hN b
  have h1 := hb M N hM hN b
  have h3 := hb M N hM hN (reciprocityTwist b)
  rw [quadraticSieveEnergy_reciprocityTwist] at h3
  have ht : (∑ u ∈ oddSquarefreeRange M, ‖quadraticTransposeSum N b u‖ ^ 2) ≤
      (∑ u ∈ oddSquarefreeRange M, ‖quadraticSieveSum N b u‖ ^ 2) +
      ∑ u ∈ oddSquarefreeRange M, ‖quadraticSieveSum N (reciprocityTwist b) u‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro u hu
    have huodd := (Finset.mem_filter.mp hu).2.1
    rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp huodd) with hu1 | hu3
    · rw [quadraticTransposeSum_one_mod_four N b u hu1]
      linarith [sq_nonneg ‖quadraticSieveSum N (reciprocityTwist b) u‖]
    · rw [quadraticTransposeSum_three_mod_four N b u hu3]
      linarith [sq_nonneg ‖quadraticSieveSum N b u‖]
  apply ht.trans
  nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticKernelDecomposition.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem exists_signed_squarefree_decomposition (x : ℤ) (hx : x ≠ 0) :
    ∃ (u : ℤ) (t : ℕ), u ≠ 0 ∧ 0 < t ∧ Squarefree u.natAbs ∧
      u * (t : ℤ) ^ 2 = x := by
  obtain ⟨a, t, ha, ht, heq, hsf⟩ := Nat.sq_mul_squarefree_of_pos (Int.natAbs_pos.mpr hx)
  have heqZ : (a : ℤ) * (t : ℤ) ^ 2 = |x| := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast (mul_comm a (t ^ 2)).trans heq
  rcases le_total 0 x with hp | hn
  · refine ⟨a, t, by exact_mod_cast ha.ne', ht, by simpa, ?_⟩
    simpa [abs_of_nonneg hp] using heqZ
  · refine ⟨-(a : ℤ), t, neg_ne_zero.mpr (by exact_mod_cast ha.ne'), ht, by simpa, ?_⟩
    rw [abs_of_nonpos hn] at heqZ
    linear_combination -heqZ

theorem signed_kernel_mem_range {M : ℕ} {u x : ℤ} {t : ℕ}
    (hu : u ≠ 0) (ht : 0 < t) (hsf : Squarefree u.natAbs)
    (heq : u * (t : ℤ) ^ 2 = x) (hbound : |x| ≤ M) :
    u ∈ signedSquarefreeRange M := by
  have htZ : (1 : ℤ) ≤ t := by exact_mod_cast ht
  have huabs : 0 ≤ |u| := abs_nonneg _
  have hle : |u| ≤ |x| := by
    rw [← heq, abs_mul, abs_pow, abs_of_nonneg (by omega : (0 : ℤ) ≤ t)]
    have ht2 : (1 : ℤ) ≤ (t : ℤ) ^ 2 := by nlinarith
    simpa using mul_le_mul_of_nonneg_left ht2 huabs
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp (hle.trans hbound)), hu, hsf⟩


theorem affine_kernel_mem_range {X m : ℕ} {h u x : ℤ} {t : ℕ}
    (hu : u ≠ 0) (ht : 0 < t) (hsf : Squarefree u.natAbs)
    (heq : u * (t : ℤ) ^ 2 = (m : ℤ) * x - h) (hx : |x| ≤ X) :
    u ∈ signedSquarefreeRange (m * X + h.natAbs) := by
  apply signed_kernel_mem_range hu ht hsf heq
  calc
    |(m : ℤ) * x - h| ≤ |(m : ℤ) * x| + |h| := abs_sub _ _
    _ ≤ (m : ℤ) * X + |h| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
      gcongr
    _ = ((m * X + h.natAbs : ℕ) : ℤ) := by simp

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/KernelPopulationCollision.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem kernel_populations_scale_bound (P R : Finset ℕ) (S T : Finset ℤ)
    (hSnon : S.Nonempty) (hTnon : T.Nonempty)
    (rootS rootT : ℤ → ℕ) (m Ds Dt : ℕ) (hm : 0 < m)
    (hDs : 1 ≤ Ds) (hDt : 1 ≤ Dt) (h u v : ℤ) (hu : u ≠ 0) (hv : v ≠ 0)
    (hS : ∀ x ∈ S, u * (rootS x : ℤ) ^ 2 = (m : ℤ) * x - h)
    (hT : ∀ y ∈ T, v * (rootT y : ℤ) ^ 2 = (m : ℤ) * y - h)
    (X : ℝ) (hspanS : ∀ x ∈ S, ∀ y ∈ S, |((x - y : ℤ) : ℝ)| ≤ X)
    (hspanT : ∀ x ∈ T, ∀ y ∈ T, |((x - y : ℤ) : ℝ)| ≤ X)
    (hdiamS : Real.sqrt ((m : ℝ) * X / |(u : ℝ)|) ≤ Ds)
    (hdiamT : Real.sqrt ((m : ℝ) * X / |(v : ℝ)|) ≤ Dt)
    (hprimeDiff : ∀ x ∈ S, ∀ y ∈ T, (x - y).natAbs.Prime)
    (L η C : ℝ) (hRP : R ⊆ P) (hP : ∀ p ∈ P, p.Prime)
    (c : (p : ℕ) → ZMod p)
    (hc : ∀ p ∈ R, (u : ZMod p) * c p ^ 2 = (v : ZMod p))
    (hpm : ∀ p ∈ R, ¬p ∣ m) (hpv : ∀ p ∈ R, ¬p ∣ v.natAbs)
    (hsmall : ∀ p ∈ R, ∀ x ∈ S, ∀ y ∈ T, p < (x - y).natAbs)
    (hL : 0 ≤ L) (hη : η ≤ 1 / 1000)
    (hmertens : (1 / 2 - 5 * η) * L - C ≤
      ∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ))
    (hsplitmass : (3 / 100) * L ≤ ∑ p ∈ R, Real.log (p : ℝ) / (p : ℝ))
    (hbudget : Real.log (Ds : ℝ) + Real.log (Dt : ℝ) +
      (1 / (S.card : ℝ) + 1 / (T.card : ℝ)) * ∑ p ∈ P, Real.log (p : ℝ) ≤
        (101 / 100) * L) : L ≤ 50 * C := by
  classical
  have hcardS := kernelRootPopulation_card S rootS m hm h u hS
  have hcardT := kernelRootPopulation_card T rootT m hm h v hT
  apply root_population_scale_bound P R
    (kernelRootPopulation S rootS) (kernelRootPopulation T rootT)
    (hSnon.image rootS) (hTnon.image rootT) Ds Dt hDs hDt
    (kernelRootPopulation_diameter S rootS m Ds h u hu X hS hspanS hdiamS)
    (kernelRootPopulation_diameter T rootT m Dt h v hv X hT hspanT hdiamT)
    L η C hRP hP c
  · intro p hp hc0
    have hv0 : (v : ZMod p) = 0 := by simpa [hc0] using (hc p hp).symm
    have hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd v p).mp hv0
    exact hpv p hp (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdiv))
  · intro p hp
    let : Fact p.Prime := ⟨hP p (hRP hp)⟩
    exact kernelRootPopulation_residues_disjoint S T rootS rootT m h u v (c p)
      (hpm p hp) hS hT (hc p hp) hprimeDiff (hsmall p hp)
  · exact hL
  · exact hη
  · exact hmertens
  · exact hsplitmass
  · simpa only [hcardS, hcardT] using hbudget

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticKernelCollision.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def quadraticSplitPrimes (P : Finset ℕ) (m : ℕ) (u v : ℤ) : Finset ℕ :=
  P.filter fun p => ¬p ∣ 2 * m * u.natAbs * v.natAbs ∧ jacobiSym (u * v) p = 1

theorem quadratic_split_avoid (P : Finset ℕ) (m : ℕ) (u v : ℤ)
    {p : ℕ} (hp : p ∈ quadraticSplitPrimes P m u v) :
    ¬p ∣ m ∧ ¬p ∣ u.natAbs ∧ ¬p ∣ v.natAbs := by
  have hn := (Finset.mem_filter.mp hp).2.1
  constructor
  · intro hd
    apply hn
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd 2) _) _
  constructor
  · intro hd
    apply hn
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd (2 * m)) _
  · intro hd
    exact hn (dvd_mul_of_dvd_right hd _)


theorem quadratic_kernel_collision_bound (P : Finset ℕ) (S T : Finset ℤ)
    (hSnon : S.Nonempty) (hTnon : T.Nonempty)
    (rootS rootT : ℤ → ℕ) (m Ds Dt : ℕ) (hm : 0 < m)
    (hDs : 1 ≤ Ds) (hDt : 1 ≤ Dt) (h u v : ℤ) (hu : u ≠ 0) (hv : v ≠ 0)
    (hS : ∀ x ∈ S, u * (rootS x : ℤ) ^ 2 = (m : ℤ) * x - h)
    (hT : ∀ y ∈ T, v * (rootT y : ℤ) ^ 2 = (m : ℤ) * y - h)
    (X : ℝ) (hspanS : ∀ x ∈ S, ∀ y ∈ S, |((x - y : ℤ) : ℝ)| ≤ X)
    (hspanT : ∀ x ∈ T, ∀ y ∈ T, |((x - y : ℤ) : ℝ)| ≤ X)
    (hdiamS : Real.sqrt ((m : ℝ) * X / |(u : ℝ)|) ≤ Ds)
    (hdiamT : Real.sqrt ((m : ℝ) * X / |(v : ℝ)|) ≤ Dt)
    (hprimeDiff : ∀ x ∈ S, ∀ y ∈ T, (x - y).natAbs.Prime)
    (L η C : ℝ) (hP : ∀ p ∈ P, p.Prime)
    (hsmall : ∀ p ∈ P, ∀ x ∈ S, ∀ y ∈ T, p < (x - y).natAbs)
    (hL : 0 ≤ L) (hη : η ≤ 1 / 1000)
    (hmertens : (1 / 2 - 5 * η) * L - C ≤ ∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ))
    (hsplitmass : (3 / 100) * L ≤
      ∑ p ∈ quadraticSplitPrimes P m u v, Real.log (p : ℝ) / (p : ℝ))
    (hbudget : Real.log (Ds : ℝ) + Real.log (Dt : ℝ) +
      (1 / (S.card : ℝ) + 1 / (T.card : ℝ)) * ∑ p ∈ P, Real.log (p : ℝ) ≤
        (101 / 100) * L) : L ≤ 50 * C := by
  let R := quadraticSplitPrimes P m u v
  have hRP : R ⊆ P := Finset.filter_subset _ _
  have hex (p : R) : ∃ c : ZMod (p : ℕ), (u : ZMod (p : ℕ)) * c ^ 2 = (v : ZMod (p : ℕ)) :=
    exists_quadratic_split_root u v (hP p (hRP p.property))
      (quadratic_split_avoid P m u v p.property).2.1
      (Finset.mem_filter.mp p.property).2.2
  choose c hc using hex
  let c' (p : ℕ) : ZMod p := if hp : p ∈ R then c ⟨p, hp⟩ else 0
  apply kernel_populations_scale_bound P R S T hSnon hTnon rootS rootT m Ds Dt hm hDs hDt
    h u v hu hv hS hT X hspanS hspanT hdiamS hdiamT hprimeDiff L η C hRP hP c'
  · intro p hp
    simpa only [c', dite_eq_left hp] using hc ⟨p, hp⟩
  · intro p hp
    exact (quadratic_split_avoid P m u v hp).1
  · intro p hp
    exact (quadratic_split_avoid P m u v hp).2.2
  · intro p hp
    exact hsmall p (hRP hp)
  · exact hL
  · exact hη
  · exact hmertens
  · exact hsplitmass
  · exact hbudget

end Ostmann

end OAI

end
