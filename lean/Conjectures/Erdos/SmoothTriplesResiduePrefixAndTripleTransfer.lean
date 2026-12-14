import Mathlib
import Conjectures.Erdos.SmoothTriplesResiduePrefixAndTripleTransfer.Transfer
import Conjectures.Erdos.SmoothTriplesResiduePrefixAndTripleTransfer.Exception
import Conjectures.Erdos.SmoothTriplesResiduePrefixAndTripleTransfer.Product
import Conjectures.Erdos.SmoothTriplesResiduePrefixAndTripleTransfer.Triple
import Conjectures.Erdos.SmoothTriplesResiduePrefixAndTripleTransfer.Reverse


theorem Conjectures.Erdos.SmoothTriplesResiduePrefixAndTripleTransfer : (by
  classical
  exact
    let s : ℝ := 1 - Real.log 2
    let S := fun (X : ℝ) (n : ℕ) =>
      ∀ p : ℕ, p.Prime → p ∣ n → ((p ^ 2 : ℕ) : ℝ) ≤ X
    let x : ℝ → ℕ → ℤ := fun X n => if 0 < n ∧ S X n then 1 else 0
    let Q := fun X : ℝ =>
      (((Finset.Icc 2 (⌊X⌋₊ - 1)).filter fun m : ℕ =>
        S X (m-1) ∧ S X m ∧ S X (m+1)).card : ℝ) / X
    (∀ r h : ℕ, r < 12 → h ≤ 10 →
      Filter.Tendsto (fun X : ℝ =>
        ((∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
          if n % 12 = r then x X n * x X (n + h) else 0 : ℤ) : ℝ) / X)
        Filter.atTop (nhds ((if h = 0 then s else s^2) / 12))) →
    ∀ a : ℕ, 0 < a →
      let Y := fun X : ℝ => X / (a : ℝ)
      (∀ r h : ℕ, r < 12 → h ≤ 10 →
        Filter.Tendsto (fun X : ℝ =>
          ((∑ n ∈ Finset.Icc 1 ⌊Y X⌋₊,
            if n % 12 = r then x X n * x X (n - h) else 0 : ℤ) : ℝ) / X)
          Filter.atTop (nhds ((if h = 0 then s else s^2) / (12 * (a : ℝ))))) ∧
      Filter.Tendsto (fun X : ℝ =>
        ((∑ n ∈ Finset.Icc 1 ⌊Y X⌋₊,
          x X n * x X (n - 1) * x X (n - 2) : ℤ) : ℝ) / Y X - Q (Y X))
        Filter.atTop (nhds 0)) := by
  classical
  intro s S x Q hyp a ha Y
  have hx (X : ℝ) (n : ℕ) : x X n = 0 ∨ x X n = 1 := by
    dsimp [x]
    split <;> simp
  have hz (X : ℝ) : x X 0 = 0 := by simp [x]
  let e (X : ℝ) : ℤ := ∑ n ∈ Finset.Icc 1 ⌊Y X⌋₊, |x X n - x (Y X) n|
  have err : Filter.Tendsto (fun X : ℝ => (e X : ℝ)/X) Filter.atTop (nhds 0) :=
    ST.discrepancy S x (fun _ _ => Iff.rfl) (fun _ _ => rfl) a ha
  constructor
  · intro r h hr hh
    let t := (r+12-h) % 12
    let g (y : ℝ) : ℤ := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
      if n % 12=t then x y n*x y (n+h) else 0
    have hg := ST.scale g (a:ℝ) (by positivity) (if h=0 then s else s^2)
      (hyp t h (Nat.mod_lt _ (by decide)) hh)
    let back (X : ℝ) : ℤ := ∑ n ∈ Finset.Icc 1 ⌊Y X⌋₊,
      if n % 12=r then x X n*x X (n-h) else 0
    refine ST.transfer back (fun X => g (Y X)) e 2 (h:ℤ) _ err hg ?_
    intro X
    have h₁ := ST.pairChange (x X) (x (Y X)) (hx X) (hx (Y X))
      ((hz X).trans (hz _).symm) ⌊Y X⌋₊ r h
    have h₂ := ST.reverse (x (Y X)) (hx (Y X)) (hz _) ⌊Y X⌋₊ r h hr hh
    exact (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)
  · let tri (x' : ℕ → ℤ) (M : ℕ) := ∑ n ∈ Finset.Icc 1 M, x' n*x' (n-1)*x' (n-2)
    let diff (X : ℝ) := tri (x X) ⌊Y X⌋₊ - tri (x (Y X)) ⌊Y X⌋₊
    have hd := ST.transfer diff (fun _ => 0) e 3 0 0 err (by
      simp) (by
      intro X
      rw [sub_zero, add_zero]
      exact ST.tripleChange (x X) (x (Y X)) (hx X) (hx (Y X))
        ((hz X).trans (hz _).symm) ⌊Y X⌋₊)
    have limit := hd.mul_const (a:ℝ)
    rw [zero_mul] at limit
    refine limit.congr' (Filter.Eventually.of_forall fun X => ?_)
    have tr := ST.triple (S (Y X)) (x (Y X)) (fun _ => rfl) ⌊Y X⌋₊
    dsimp [diff,tri,Q]
    rw [tr, Int.cast_sub, Int.cast_natCast, ← sub_div]
    dsimp [Y]
    rw [div_div_eq_mul_div, div_mul_eq_mul_div]
