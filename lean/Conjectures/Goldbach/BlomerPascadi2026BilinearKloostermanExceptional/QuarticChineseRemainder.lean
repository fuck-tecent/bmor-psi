import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.BlomerPascadiReduction
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Data.Nat.Squarefree

section

open scoped BigOperators ComplexConjugate
open Matrix

namespace BlomerPascadiResearch

noncomputable def meanMatrix (X : Type*) [Fintype X] : Matrix X X ℂ :=
  fun _ _ => (Fintype.card X : ℂ)⁻¹

noncomputable def reducedPermutation {X : Type*} [Fintype X] [DecidableEq X] (σ : Equiv.Perm X) :
    Matrix X X ℂ := σ.permMatrix ℂ - meanMatrix X

private theorem mean_matrix_square {X : Type*} [Fintype X] [Nonempty X] :
    meanMatrix X * meanMatrix X = meanMatrix X := by
  have hn : (Fintype.card X : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  ext i j
  simp [Matrix.mul_apply, meanMatrix, hn]

theorem reduced_permutation_mul {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (σ τ : Equiv.Perm X) :
    reducedPermutation σ * reducedPermutation τ = reducedPermutation (τ * σ) := by
  have hl : σ.permMatrix ℂ * meanMatrix X = meanMatrix X := PEquiv.toMatrix_toPEquiv_mul σ _
  have hr : meanMatrix X * τ.permMatrix ℂ = meanMatrix X := PEquiv.mul_toMatrix_toPEquiv _ τ
  rw [reducedPermutation, reducedPermutation, reducedPermutation, sub_mul, mul_sub, mul_sub,
    hl, hr, mean_matrix_square, Matrix.permMatrix_mul]
  abel

theorem reduced_permutation_adjoint {X : Type*} [Fintype X] [DecidableEq X] (σ : Equiv.Perm X) :
    (reducedPermutation σ).conjTranspose = reducedPermutation σ⁻¹ := by
  unfold reducedPermutation
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_permMatrix]
  congr 1
  ext i j
  simp [Matrix.conjTranspose_apply, meanMatrix]

theorem reduced_permutation_apply {X : Type*} [Fintype X] [DecidableEq X] (σ : Equiv.Perm X)
    (f : X → ℂ) (hf : ∑ x, f x = 0) :
    (reducedPermutation σ) *ᵥ f = f ∘ σ := by
  rw [reducedPermutation, Matrix.sub_mulVec, Matrix.permMatrix_mulVec]
  have hm : meanMatrix X *ᵥ f = 0 := by
    ext x
    simp [Matrix.mulVec, dotProduct, meanMatrix, ← Finset.mul_sum, hf]
  rw [hm, sub_zero]

theorem reduced_permutation_trace {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X] (σ : Equiv.Perm X) :
    (reducedPermutation σ).trace = (∑ x : X, if σ x = x then (1 : ℂ) else 0) - 1 := by
  have hn : (Fintype.card X : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [reducedPermutation, Matrix.trace_sub]
  have hm : (meanMatrix X).trace = 1 := by simp [Matrix.trace, Matrix.diag, meanMatrix, hn]
  rw [hm]
  congr 1
  unfold Matrix.trace Matrix.diag
  apply Finset.sum_congr rfl
  intro x _
  change (σ.toPEquiv.toMatrix : Matrix X X ℂ) x x = _
  simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]

/-- Frobenius fourth moment of a finite matrix, in the order of the column correlations. -/
theorem gram_trace_as_fourth {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J] (K : Matrix I J ℂ) :
    ((∑ p ∈ (Finset.univ : Finset J) ×ˢ Finset.univ,
      ‖∑ i : I, K i p.1 * star (K i p.2)‖ ^ 2 : ℝ) : ℂ) =
        ((K.conjTranspose * K) ^ 2).trace := by
  classical
  let G := K.conjTranspose * K
  have he (i j : J) : (∑ t : I, K t i * star (K t j)) = G j i := by
    simp only [G, Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have herm : G.conjTranspose = G := by simp [G]
  have hstar (i j : J) : conj (G j i) = G i j := congrArg (fun M : Matrix J J ℂ => M i j) herm
  change _ = (G ^ 2).trace
  rw [Finset.sum_product, Matrix.trace, sq]
  simp only [Complex.ofReal_sum, Matrix.diag_apply, Matrix.mul_apply, he]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Complex.ofReal_pow, ← Complex.conj_mul', hstar]

private theorem cyclic_fourth {R S : Type*} [Monoid R] (f : R → S) (hf : ∀ x y, f (x * y) = f (y * x))
    (A B V : R) (hAB : A * B = B * A) :
    f (((B * V * B) * (A * V * A)) ^ 2) = f ((V * (B * A)) ^ 4) := by
  calc
    _ = f (B * (V * (B * A) * V * (A * B) * V * (B * A) * V * A)) := by
      simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    _ = f ((V * (B * A) * V * (A * B) * V * (B * A) * V * A) * B) := hf _ _
    _ = f ((V * (B * A)) * (V * (A * B)) * (V * (B * A)) * (V * (A * B))) := by
      simp only [mul_assoc]
    _ = _ := by rw [hAB]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]

/-- Exact trace reduction for a self-adjoint inversion V and a normal translation average A. -/
theorem trace_amplified_fourth {X : Type*} [Fintype X] [DecidableEq X] (A V : Matrix X X ℂ)
    (hv : V.conjTranspose = V) (ha : A * A.conjTranspose = A.conjTranspose * A) :
    (((A * V * A).conjTranspose * (A * V * A)) ^ 2).trace =
      ((V * (A.conjTranspose * A)) ^ 4).trace := by
  have h : (A * V * A).conjTranspose = A.conjTranspose * V * A.conjTranspose := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hv, Matrix.mul_assoc]
  rw [h]
  exact cyclic_fourth Matrix.trace Matrix.trace_mul_comm A A.conjTranspose V ha

end BlomerPascadiResearch

end

section

open scoped BigOperators

namespace BlomerPascadiResearch

noncomputable def shiftSum {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h : Fin 4 → F) : ℤ :=
  ∑ z : F, ∏ i, quadraticChar F (h i + z)

def shiftRoots {F : Type*} [Field F] [DecidableEq F] (h : Fin 4 → F) : Finset F :=
  Finset.univ.image fun i => - h i

noncomputable def quarticCorrelation {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h : Fin 4 → F) : ℤ :=
  ∑ q : F × F, ∏ i, quadraticChar F ((q.1 * h i + q.2) ^ 2 - 4)

private theorem sum_outside {F : Type*} [Fintype F] [DecidableEq F] (A : Finset F) :
    (∑ z : F, if z ∈ A then (0 : ℤ) else 1) = (Fintype.card F : ℤ) - A.card := by
  classical
  have hc : (Finset.univ.filter (fun z => z ∉ A)) = Aᶜ := by ext; simp
  simp [Finset.sum_ite, hc, Finset.card_compl, Nat.cast_sub (Finset.card_le_univ _)]

private theorem character_product_sq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h : Fin 4 → F) (z : F) :
    (∏ i, quadraticChar F (h i + z)) ^ 2 =
      if z ∈ shiftRoots h then 0 else 1 := by
  classical
  have hroot : (∏ i, (h i + z)) = 0 ↔ z ∈ shiftRoots h := by
    simp [shiftRoots, Finset.prod_eq_zero_iff, neg_eq_iff_add_eq_zero, add_comm]
  rw [← map_prod]
  by_cases hz : z ∈ shiftRoots h
  · simp [hz, hroot.mpr hz]
  · simpa [hz] using quadraticChar_sq_one (hroot.not.mpr hz)

private theorem sum_zero_slope (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    [NeZero (2 : F)] (h : Fin 4 → F) :
    (∑ q ∈ (Finset.univ : Finset (F × F)).filter (fun q => q.1 = 0),
      ∏ i, quadraticChar F ((q.1 * h i + q.2) ^ 2 - 4)) =
      (Fintype.card F : ℤ) - 2 := by
  classical
  have hfour : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 * 2 by norm_num]
    exact mul_ne_zero (NeZero.ne _) (NeZero.ne _)
  have hsep : (2 : F) ≠ -2 := by
    intro he
    apply hfour
    linear_combination he
  let A : Finset F := {2, -2}
  have hcount : (A.card : ℤ) = 2 := by simp [A, hsep]
  have hcuts (y : F) : y ^ 2 - 4 = 0 ↔ y ∈ A := by
    rw [show y ^ 2 - 4 = (y - 2) * (y + 2) by ring, mul_eq_zero]
    simp [A, sub_eq_zero, add_eq_zero_iff_eq_neg]
  have hvalue (y : F) : quadraticChar F (y ^ 2 - 4) ^ 4 =
      if y ∈ A then 0 else 1 := by
    by_cases hy : y ∈ A
    · simp [hy, (hcuts y).mpr hy]
    · rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul,
        quadraticChar_sq_one ((hcuts y).not.mpr hy)]
      simp [hy]
  rw [Finset.sum_filter, Fintype.sum_prod_type,
    show (Fintype.card F : ℤ) - 2 = (Fintype.card F : ℤ) - A.card by rw [hcount],
    ← sum_outside]
  simp [Finset.sum_ite_irrel]
  exact Finset.sum_congr rfl fun y _ => hvalue y

/-- Exact complete quartic correlation, including repeated shifts. -/
theorem complete_quartic_eq_square (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    [NeZero (2 : F)] (h : Fin 4 → F) :
    quarticCorrelation h = shiftSum h ^ 2 + (shiftRoots h).card - 2 := by
  classical
  have hnonzero := complete_character_correlation_as_square F Finset.univ h
  dsimp only at hnonzero
  simp_rw [character_product_sq] at hnonzero
  rw [sum_outside] at hnonzero
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (F × F))
    (fun q => q.1 = 0) (fun q => ∏ i, quadraticChar F ((q.1 * h i + q.2) ^ 2 - 4))
  rw [sum_zero_slope F h, hnonzero] at hsplit
  unfold quarticCorrelation shiftSum
  linarith

theorem abs_quartic_le_card_sq (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (h : Fin 4 → F) : |quarticCorrelation h| ≤ (Fintype.card F : ℤ) ^ 2 := by
  classical
  unfold quarticCorrelation
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _q : F × F, (1 : ℤ) := by
      apply Finset.sum_le_sum
      intro q _
      rw [← map_prod]
      generalize (∏ i, ((q.1 * h i + q.2) ^ 2 - 4)) = v
      by_cases hv : v = 0
      · simp [hv]
      · rcases quadraticChar_dichotomy hv with hv' | hv' <;> rw [hv'] <;> norm_num
    _ = _ := by simp [Fintype.card_prod, pow_two]

end BlomerPascadiResearch

end

section

open scoped BigOperators

namespace BlomerPascadiResearch

def residueJacobi (q : ℕ) (x : ZMod q) : ℤ := jacobiSym (x.val : ℤ) q

private theorem residueJacobi_intCast (q : ℕ) [NeZero q] (a : ℤ) :
    residueJacobi q (a : ZMod q) = jacobiSym a q := by
  apply jacobiSym.mod_left'
  apply (ZMod.intCast_eq_intCast_iff' _ _ q).mp
  simp

private theorem residueJacobi_mul {m n : ℕ} [NeZero m] [NeZero n] (hc : m.Coprime n)
    (x : ZMod (m * n)) :
    residueJacobi (m * n) x = residueJacobi m ((ZMod.chineseRemainder hc x).1) *
      residueJacobi n ((ZMod.chineseRemainder hc x).2) := by
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
  rw [map_intCast]
  change residueJacobi (m * n) (a : ZMod (m * n)) =
    residueJacobi m (a : ZMod m) * residueJacobi n (a : ZMod n)
  simp only [residueJacobi_intCast, jacobiSym.mul_right]

def jacobiRow (q : ℕ) (h : Fin 4 → ℤ) (z : ZMod q × ZMod q) : ℤ :=
  ∏ i, residueJacobi q ((z.1 * (h i : ZMod q) + z.2) ^ 2 - 4)

noncomputable def jacobiCorrelation (q : ℕ) (h : Fin 4 → ℤ) : ℤ :=
  if hq : q = 0 then 0 else
    have : NeZero q := ⟨hq⟩
    ∑ z, jacobiRow q h z

theorem jacobiCorrelation_eq_sum (q : ℕ) [NeZero q] (h : Fin 4 → ℤ) :
    jacobiCorrelation q h = ∑ z, jacobiRow q h z := dite_eq_right (NeZero.ne q)

theorem jacobiCorrelation_one (h : Fin 4 → ℤ) : jacobiCorrelation 1 h = 1 := by
  simp [jacobiCorrelation_eq_sum, jacobiRow, residueJacobi]

theorem jacobiCorrelation_mul {m n : ℕ} [NeZero m] [NeZero n] (hc : m.Coprime n)
    (h : Fin 4 → ℤ) :
    jacobiCorrelation (m * n) h = jacobiCorrelation m h * jacobiCorrelation n h := by
  classical
  let e := ZMod.chineseRemainder hc
  let E := (e.toEquiv.prodCongr e.toEquiv).trans
    (Equiv.prodProdProdComm (ZMod m) (ZMod n) (ZMod m) (ZMod n))
  have hrow (z : ZMod (m * n) × ZMod (m * n)) :
      jacobiRow (m * n) h z = jacobiRow m h (E z).1 * jacobiRow n h (E z).2 := by
    unfold jacobiRow
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [residueJacobi_mul hc]
    simp only [map_sub, map_pow, map_add, map_mul, map_intCast, map_ofNat]
    rfl
  calc
    jacobiCorrelation (m * n) h =
        ∑ z, jacobiRow m h (E z).1 * jacobiRow n h (E z).2 :=
      (jacobiCorrelation_eq_sum _ _).trans (Finset.sum_congr rfl fun z _ => hrow z)
    _ = ∑ z : (ZMod m × ZMod m) × (ZMod n × ZMod n),
        jacobiRow m h z.1 * jacobiRow n h z.2 :=
      E.sum_comp (fun z => jacobiRow m h z.1 * jacobiRow n h z.2)
    _ = _ := by rw [Fintype.sum_prod_type, jacobiCorrelation_eq_sum, jacobiCorrelation_eq_sum, Finset.sum_mul_sum]

theorem jacobiCorrelation_prime {p : ℕ} [Fact p.Prime] (h : Fin 4 → ℤ) :
    jacobiCorrelation p h = quarticCorrelation (fun i => (h i : ZMod p)) := by
  rw [jacobiCorrelation_eq_sum]
  unfold jacobiRow quarticCorrelation residueJacobi
  simp only [← jacobiSym.legendreSym.to_jacobiSym, legendreSym, Int.cast_natCast,
    ZMod.natCast_zmod_val]

theorem jacobiCorrelation_prod_primes (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (h : Fin 4 → ℤ) :
    jacobiCorrelation (∏ p ∈ s, p) h = ∏ p ∈ s, jacobiCorrelation p h := by
  induction s using Finset.induction_on with
  | empty => simp [jacobiCorrelation_one]
  | @insert a t hat ih =>
    have ha := hs a (Finset.mem_insert_self a t)
    have ht (p : ℕ) (hp : p ∈ t) : p.Prime := hs p (Finset.mem_insert_of_mem hp)
    have : NeZero a := ⟨ha.ne_zero⟩
    have : NeZero (∏ p ∈ t, p) := ⟨Finset.prod_ne_zero_iff.mpr fun p hp => (ht p hp).ne_zero⟩
    have hc : a.Coprime (∏ p ∈ t, p) := Nat.Coprime.prod_right fun p hp =>
      (Nat.coprime_primes ha (ht p hp)).mpr (fun he => hat (he ▸ hp))
    rw [Finset.prod_insert hat, Finset.prod_insert hat, jacobiCorrelation_mul hc, ih ht]

theorem jacobiCorrelation_squarefree (q : ℕ) (hq : Squarefree q) (h : Fin 4 → ℤ) :
    jacobiCorrelation q h = ∏ p ∈ q.primeFactors, jacobiCorrelation p h := by
  calc
    _ = jacobiCorrelation (∏ p ∈ q.primeFactors, p) h := by
      rw [Nat.prod_primeFactors_of_squarefree hq]
    _ = _ := jacobiCorrelation_prod_primes _ (fun _ hp => Nat.prime_of_mem_primeFactors hp) h

end BlomerPascadiResearch

end
