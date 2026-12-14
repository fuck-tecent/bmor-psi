import Mathlib

theorem Conjectures.Erdos.Ms15HyperbolicRootGenerationAdjugateSpanAndM2Order : ((∀ (R : Type) [CommRing R] (l : ℕ) (i j k : Fin (2 * l)) (z z_star eps : R),
  let eMat : Fin (2 * l) → Fin (2 * l) → R → Matrix (Fin (2 * l)) (Fin (2 * l)) R :=
    fun a b u r c => if r = a ∧ c = b then u else 0
  let rootMat : Fin (2 * l) → Fin (2 * l) → R → R → Matrix (Fin (2 * l)) (Fin (2 * l)) R :=
    fun a b u v => eMat a b u - eMat (Fin.rev b) (Fin.rev a) v
  let J_hyp : Matrix (Fin (2 * l)) (Fin (2 * l)) R :=
    fun r c => if r = Fin.rev c then 1 else 0
  i ≠ j → i ≠ Fin.rev j → j ≠ Fin.rev k → i ≠ k →
  rootMat i j z z_star * rootMat j k 1 eps = eMat i k z ∧
  Matrix.transpose (rootMat i j z z) * J_hyp + J_hyp * rootMat i j z z = 0) ∧
(∀ (m : ℕ) (D : Matrix (Fin m) (Fin m) ℤ) (v : Fin m → ℤ),
  ∃ coeff : Fin m → ℤ,
    (Finset.univ : Finset (Fin m)).sum (fun col => coeff col • (fun row => D row col)) =
      Matrix.det D • v) ∧
(∀ (α : Type) (varDim baseDeg : α → ℕ) (orderControlled : α → ℕ → ℕ → Prop),
  (∀ s d : ℕ, 1 ≤ s → 1 ≤ d →
    ∃ p₀ : ℕ, ∀ X : α, varDim X = s → baseDeg X ≤ d →
      ∀ p : ℕ, Nat.Prime p → p₀ < p → orderControlled X p 0) →
  (∀ s d p₀ : ℕ, 1 ≤ s → 1 ≤ d →
    ∃ cFun : ℕ → ℕ, ∀ X : α, varDim X = s → baseDeg X ≤ d →
      ∀ p : ℕ, Nat.Prime p → p ≤ p₀ → orderControlled X p (cFun p)) →
  ∀ s d : ℕ, 1 ≤ s → 1 ≤ d →
    ∃ b p₀ : ℕ, 1 ≤ b ∧
      (∀ p : ℕ, Nat.Prime p → p₀ < p → b.factorization p = 0) ∧
      ∀ X : α, varDim X = s → baseDeg X ≤ d →
        ∀ p : ℕ, Nat.Prime p → orderControlled X p (b.factorization p))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ l i j k z z_star eps e root J hij hij' hjk hik
    have es (a b : Fin (2*l)) (u : R) : e a b u = Matrix.single a b u := by
      ext r c
      simp [e, Matrix.single, eq_comm]
    constructor
    · have h₁ : i.rev ≠ j := Fin.rev_ne_iff.mpr hij'
      have h₂ : i.rev ≠ k.rev := fun h => hik (Fin.rev_inj.mp h)
      simp only [root, es, sub_mul, mul_sub, Matrix.single_mul_single_same,
        Matrix.single_mul_single_of_ne _ _ _ _ hjk,
        Matrix.single_mul_single_of_ne _ _ _ _ h₁,
        Matrix.single_mul_single_of_ne _ _ _ _ h₂, mul_one, sub_zero, sub_self]
    · ext r c
      have hJ (a b : Fin (2*l)) : J a b = if b = a.rev then 1 else 0 := by
        simp only [J, ← Fin.rev_eq_iff (i := a) (j := b), eq_comm]
      have hleft (M : Matrix (Fin (2*l)) (Fin (2*l)) R) :
          (M.transpose * J) r c = M c.rev r := by
        rw [Matrix.mul_apply]
        simp [J, mul_ite]
      have hright (M : Matrix (Fin (2*l)) (Fin (2*l)) R) :
          (J * M) r c = M r.rev c := by
        simp only [Matrix.mul_apply, hJ, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
      rw [Matrix.add_apply, hleft, hright, Matrix.zero_apply]
      dsimp only [root]
      rw [Matrix.sub_apply, Matrix.sub_apply]
      simp only [e, Fin.rev_eq_iff, Fin.rev_rev]
      simp only [and_comm]
      abel
  · intro m D v
    refine ⟨Matrix.cramer D v, ?_⟩
    rw [← Matrix.mulVec_cramer D v]
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  · intro α dim deg ctrl big small s d hs hd
    obtain ⟨N, hN⟩ := big s d hs hd
    obtain ⟨f, hf⟩ := small s d N hs hd
    let P := (Finset.range (N+1)).filter Nat.Prime
    let b := ∏ p ∈ P, p ^ f p
    have hn (p : ℕ) (hp : p ∈ P) : p ^ f p ≠ 0 :=
      pow_ne_zero _ (Finset.mem_filter.mp hp).2.ne_zero
    have hfac (p : ℕ) (hp : Nat.Prime p) :
        b.factorization p = if p ≤ N then f p else 0 := by
      unfold b
      rw [Nat.factorization_prod_apply hn]
      have he (q : ℕ) (hq : q ∈ P) :
          (q ^ f q).factorization p = if q = p then f p else 0 := by
        by_cases e : q = p
        · subst q
          rw [Nat.factorization_pow_self hp, if_pos rfl]
        · simp [Nat.factorization_pow, (Finset.mem_filter.mp hq).2.factorization,
            Finsupp.single_apply, e, Ne.symm e]
      rw [Finset.sum_congr rfl he]
      simp [P, hp, Nat.lt_succ_iff]
    refine ⟨b, N, Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr hn),
      fun p hp h => (hfac p hp).trans (if_neg (not_le.mpr h)), ?_⟩
    intro X hX hD p hp
    rw [hfac p hp]
    split
    · exact hf X hX hD p hp ‹_›
    · exact hN X hX hD p hp (lt_of_not_ge ‹_›)
