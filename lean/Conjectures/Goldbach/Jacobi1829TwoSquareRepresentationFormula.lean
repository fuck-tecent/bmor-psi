import Conjectures.Goldbach.Jacobi1829TwoSquaresRepresentationFormula

theorem Conjectures.Goldbach.Jacobi1829TwoSquareRepresentationFormula : (letI := Classical.propDecidable;
∀ (n : ℕ), 1 ≤ n →
  ((((Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ)).filter
    (fun p => p.1 ^ 2 + p.2 ^ 2 = (n : ℤ))).card : ℤ) =
  4 * (((n.divisors.filter (fun d => d % 4 = 1)).card : ℤ) -
       ((n.divisors.filter (fun d => d % 4 = 3)).card : ℤ)))) := by
  intro n hn
  classical
  set S : Finset (ℤ × ℤ) :=
    (Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ)).filter
      (fun p => p.1 ^ 2 + p.2 ^ 2 = (n : ℤ)) with hS
  set D1 : Finset ℕ := n.divisors.filter (fun d => d % 4 = 1) with hD1
  set D3 : Finset ℕ := n.divisors.filter (fun d => d % 4 = 3) with hD3
  let P : ℤ × ℤ → Prop := fun p => p.1 ^ 2 + p.2 ^ 2 = (n : ℤ)
  have hn0 : (0 : ℤ) ≤ n := by positivity
  have hbound : ∀ p : ℤ × ℤ, P p →
      p ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
    intro p hp
    have hx : p.1 ^ 2 ≤ (n : ℤ) := by
      rw [← hp]
      exact le_add_of_nonneg_right (sq_nonneg p.2)
    have hy : p.2 ^ 2 ≤ (n : ℤ) := by
      rw [← hp]
      exact le_add_of_nonneg_left (sq_nonneg p.1)
    have hnn : (n : ℤ) ≤ (n : ℤ) ^ 2 := by nlinarith
    have hx2 : p.1 ^ 2 ≤ (n : ℤ) ^ 2 := hx.trans hnn
    have hy2 : p.2 ^ 2 ≤ (n : ℤ) ^ 2 := hy.trans hnn
    have hxabs : |p.1| ≤ (n : ℤ) := by
      rw [sq_le_sq] at hx2
      simpa [abs_of_nonneg hn0] using hx2
    have hyabs : |p.2| ≤ (n : ℤ) := by
      rw [sq_le_sq] at hy2
      simpa [abs_of_nonneg hn0] using hy2
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp hxabs),
      Finset.mem_Icc.mpr (abs_le.mp hyabs)⟩
  have hmem : ∀ p : ℤ × ℤ, P p ↔ p ∈ S := by
    intro p
    constructor
    · intro hp
      exact Finset.mem_filter.mpr ⟨hbound p hp, hp⟩
    · intro hp
      exact (Finset.mem_filter.mp hp).2
  let e : {p : ℤ × ℤ // P p} ≃ {p : ℤ × ℤ // p ∈ S} :=
    { toFun := fun x => ⟨x.1, (hmem x.1).mp x.2⟩
      invFun := fun x => ⟨x.1, (hmem x.1).mpr x.2⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  have hcard : S.card = Nat.card {p : ℤ × ℤ // P p} := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hcast : (S.card : ℤ) = Nat.card {p : ℤ × ℤ // P p} := by exact_mod_cast hcard
  have hj := Conjectures.Goldbach.Jacobi1829TwoSquaresRepresentationFormula n hn
  have hr : Nat.card {p : ℤ × ℤ // P p} =
      4 * (((D1.card : ℤ) - (D3.card : ℤ))) := by
    convert hj using 3
    all_goals
      congr 1
      congr 1
      ext d
      simp only [hD1, hD3, Finset.mem_filter]
  have hfinal := hcast.trans hr
  simp only [hS, hD1, hD3] at hfinal
  convert hfinal using 3
  all_goals
    first
      | ext x; simp only [Finset.mem_filter]
      | congr 1; congr 1; ext d; simp only [Finset.mem_filter]
