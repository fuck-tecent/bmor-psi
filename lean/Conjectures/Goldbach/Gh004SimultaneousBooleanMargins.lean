import Conjectures.Goldbach.Gh004SimultaneousBooleanMargins.Diagonal

open Finset Margins

namespace Margins

open scoped Classical in
lemma countValid {n k m : ℕ} [NeZero m] (hk : k ≤ n) {I : Finset ℕ}
    (hi : ∀ i ∈ I, i ≤ min k (n-k)) (b : S → ℕ)
    [DecidablePred (valid (n := n) (k := k) (m := m) I b)]
    [Decidable (∀ A ∈ B n k, ok m I (coeff k A) (dataSum n b A))] :
    ((univ : Finset (↥(L n k) → Fin m)).filter (valid I b)).card =
    if ∀ A ∈ B n k, ok m I (coeff k A) (dataSum n b A) then
      ∏ A ∈ B n k, Nat.gcd m (I.gcd (coeff k A)) else 0 := by
  let p := fun (A : ↥(B n k)) => sat m I (coeff k A.val) (dataSum n b A.val)
  let e : (↥(L n k) → Fin m) ≃ (↥(B n k) → ZMod m) := Equiv.ofBijective _ (coordBij hk)
  let es : {f : ↥(L n k) → Fin m // valid I b f} ≃ ((A : ↥(B n k)) → {x // p A x}) :=
    (Equiv.subtypeEquiv e (q := fun g => ∀ A, p A (g A)) (transform hk hi b)).trans
      Equiv.subtypePiEquivPi
  rw [← Fintype.card_subtype, Fintype.card_congr es]
  split
  next h =>
    rw [Fintype.card_pi, ← prod_attach (B n k)]
    apply prod_congr rfl
    intro A _
    exact scalarCount (h A A.property)
  next h =>
    apply Fintype.card_eq_zero_iff.mpr
    refine ⟨fun g => h ?_⟩
    intro A ha
    exact necessary (g ⟨A,ha⟩).property

end Margins

theorem Conjectures.Goldbach.Gh004SimultaneousBooleanMargins : (by
  classical
  exact
    ∀ n k m : ℕ, k ≤ n → 0 < m →
      ∀ I : Finset ℕ, (∀ i ∈ I, i ≤ min k (n-k)) →
      ∀ b : Finset ℕ → ℕ,
      let X := Finset.Icc 1 n
      let L := fun i : ℕ => X.powersetCard i
      let B := X.powerset.filter (fun A => A.card ≤ min k (n-k) ∧
        ∀ j ∈ X, 2*(A.filter (fun x => x ≤ j)).card ≤ j)
      let D := fun (A : Finset ℕ) (i : ℕ) =>
        if A.card ≤ i then Nat.choose (k-A.card) (i-A.card) else 0
      let Z := fun (A : Finset ℕ) (i : ℕ) => ∑ T ∈ (L i).filter (fun T => A ⊆ T), b T
      let Good := ∀ A ∈ B,
        (∀ i ∈ I, Nat.gcd m (D A i) ∣ Z A i) ∧
        ∀ i ∈ I, ∀ j ∈ I, m * Nat.gcd m (Nat.gcd (D A i) (D A j)) ∣
          Nat.dist (D A i * Z A j) (D A j * Z A i)
      let solutions := (Finset.univ : Finset ((↥(L k)) → Fin m)).filter (fun f =>
        ∀ i ∈ I, ∀ T ∈ L i,
          (∑ U : ↥(L k), if T ⊆ U.val then (f U).val else 0) % m = b T % m)
      solutions.card = if Good then ∏ A ∈ B, Nat.gcd m (I.gcd (D A)) else 0) := by
  classical
  intro n k m hk hm I hi b
  let : NeZero m := ⟨hm.ne'⟩
  refine @countValid n k m _ hk I hi b ?_ ?_
