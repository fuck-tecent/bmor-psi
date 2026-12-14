import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Set.Finite.Lattice

theorem Conjectures.Goldbach.Ogp11Affine : (by
  classical
  exact
    let N := fun (A : ℕ → Prop) (S : Finset ℕ) => ((S.filter A).card : ℝ)
    let p := fun A (S : Finset ℕ) => N A S / S.card
    let ok := fun A (P C D : Finset ℕ) =>
      Disjoint P C ∧ C.Nonempty ∧ D.Nonempty ∧ ∃ L U : ℝ, L ≤ N A (P ∪ C) ∧ N A D ≤ U ∧
        |p A C - p A D| < L/C.card - U/D.card
    ∀ (a b : ℕ) (X : ℕ → ℕ) (P C D : ℕ → Finset ℕ),
    Filter.Tendsto X Filter.atTop Filter.atTop → (∀ n, ∀ x ∈ P n, Nat.Prime x ∧ X n ≤ x) →
    (Set.Infinite {n | ok (fun x => Nat.Prime (a*x+b)) (P n) (C n) (D n)}) →
    Set.Infinite {x : ℕ | Nat.Prime x ∧ Nat.Prime (a*x+b)}) := by
  classical
  intro N p ok a b X P C D hX hP hgood hfin
  obtain ⟨m, hm⟩ := hfin.bddAbove
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.1 (Filter.tendsto_atTop.1 hX (m+1))
  obtain ⟨n, hn, hkn⟩ := hgood.exists_gt k
  obtain ⟨_, _, _, L, U, hL, hU, hgap⟩ := hn
  let A := fun x : ℕ => Nat.Prime (a*x+b)
  have hnone (x : ℕ) (hx : x ∈ P n) : ¬A x := by
    intro h
    obtain ⟨hp, hle⟩ := hP n x hx
    have hxm : x ≤ m := hm (show x ∈ {y : ℕ | Nat.Prime y ∧ Nat.Prime (a*y+b)} from ⟨hp,h⟩)
    have hmn := hk n hkn.le
    omega
  have heq (B : ℕ → Prop) (hB : ∀ x ∈ P n, ¬B x) : N B (P n ∪ C n) = N B (C n) := by
    have he : (P n ∪ C n).filter B = (C n).filter B := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_union]
      exact ⟨fun ⟨hx,ha⟩ => ⟨hx.resolve_left (fun hp => hB x hp ha), ha⟩,
        fun ⟨hx,ha⟩ => ⟨Or.inr hx,ha⟩⟩
    unfold N
    rw [he]
  have hLC : L ≤ N A (C n) := by
    change L ≤ N A (P n ∪ C n) at hL
    rwa [heq A hnone] at hL
  have h1 : L / (C n).card ≤ p A (C n) :=
    div_le_div_of_nonneg_right hLC (Nat.cast_nonneg _)
  have h2 : p A (D n) ≤ U / (D n).card :=
    div_le_div_of_nonneg_right hU (Nat.cast_nonneg _)
  exact (not_le_of_gt hgap) ((sub_le_sub h1 h2).trans (le_abs_self _))
