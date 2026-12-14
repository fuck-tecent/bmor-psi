import Mathlib

theorem Conjectures.Goldbach.AlpogeProbeMarkedSupportFiber : (by
  classical
  exact
    ∀ N : ℕ, 2 ≤ N → ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) →
      ((Finset.Icc 1 (N-1)).filter fun x => (x*(N-x)).primeFactors ⊆ S).card ≤
        (Nat.log 2 N + 1)^S.card) := by
  intro N hN S hS
  let A := (Finset.Icc 1 (N-1)).filter fun x => (x*(N-x)).primeFactors ⊆ S
  have bounds (x : ↥A) : 1 ≤ x.val ∧ x.val ≤ N-1 :=
    Finset.mem_Icc.mp (Finset.mem_filter.mp x.property).1
  have outside (x : ↥A) (p : ℕ) (hp : p ∉ S) : x.val.factorization p = 0 := by
    have hx := bounds x
    have hsub : x.val.primeFactors ⊆ S :=
      (Nat.primeFactors_mono (dvd_mul_right x.val (N-x.val))
        (mul_ne_zero (by omega) (by omega))).trans (Finset.mem_filter.mp x.property).2
    exact Finsupp.notMem_support_iff.mp (by rw [Nat.support_factorization]; exact mt (@hsub p) hp)
  let code : ↥A → (↥S → Fin (Nat.log 2 N + 1)) := fun x p =>
    ⟨x.val.factorization p.val, by
      have hx := bounds x
      apply Nat.lt_succ_of_le
      apply Nat.le_log_of_pow_le (by decide)
      calc
        _ ≤ p.val ^ x.val.factorization p.val :=
          Nat.pow_le_pow_left (hS _ p.property).two_le _
        _ ≤ x.val := Nat.ordProj_le _ (by omega)
        _ ≤ N := by omega⟩
  have hinj : Function.Injective code := by
    intro x y h
    have hx := bounds x
    have hy := bounds y
    apply Subtype.ext
    refine Nat.eq_of_factorization_eq (by omega) (by omega) fun p => ?_
    by_cases hp : p ∈ S
    · exact congrArg Fin.val (congrFun h ⟨p,hp⟩)
    · rw [outside x p hp, outside y p hp]
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective code hinj
