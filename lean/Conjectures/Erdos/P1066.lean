import Mathlib
import Conjectures.Erdos.P1066.All

/-
Task L-erdos-p1066 (Erdős Problem 1066) - Proof.
Adapted from rathmango/erdos-1066 (Apache License, Version 2.0).
Modifications notice (Apache-2.0 Section 4(b)):
Bundled into 24 helper modules under Conjectures.Erdos.P1066 and adapted
to the compiler of this repository; derived the task theorem
Conjectures.Erdos.P1066 (the 6/23 + eps bound) from the upstream
5/19 bound Erdos1066.lower_5_19.
-/

namespace Erdos1066Bridge

open Filter

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The target quantity of Erdős Problem 1066, phrased with the frozen statement's own
quantifier form. -/
noncomputable def gF (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∀ X : Finset Plane, X.card = n →
    (∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y) →
    ∃ Y ⊆ X, m ≤ Y.card ∧ ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → 1 < dist x y}

/-- Witness points `i • e₁` at integer spacing along a ray. -/
private noncomputable def pt (i : ℕ) : Plane :=
  (i : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

private lemma dist_pt (i j : ℕ) : dist (pt i) (pt j) = |(i : ℝ) - j| := by
  rw [pt, pt, dist_eq_norm, ← sub_smul, norm_smul, PiLp.norm_single]
  simp

private lemma pt_injective : Function.Injective pt := by
  intro i j hij
  have h : |(i : ℝ) - j| = 0 := by
    have := dist_pt i j
    rw [hij, dist_self] at this
    exact this.symm
  have h' : (i : ℝ) - j = 0 := abs_eq_zero.mp h
  exact Nat.cast_injective (sub_eq_zero.mp h')

/-- A configuration of `n` points with pairwise distance at least one exists. -/
private lemma exists_witness (n : ℕ) :
    ∃ X : Finset Plane, X.card = n ∧ ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y := by
  refine ⟨(Finset.range n).map ⟨pt, pt_injective⟩, ?_, ?_⟩
  · rw [Finset.card_map, Finset.card_range]
  · intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
    have hij : i ≠ j := by intro h; exact hxy (by rw [h])
    change 1 ≤ dist (pt i) (pt j)
    rw [dist_pt]
    have hzi : (i : ℤ) - (j : ℤ) ≠ 0 := by
      intro h
      rw [sub_eq_zero] at h
      exact hij (by exact_mod_cast h)
    have h1 : (1 : ℤ) ≤ |(i : ℤ) - (j : ℤ)| := Int.one_le_abs hzi
    calc (1 : ℝ) ≤ ((|(i : ℤ) - (j : ℤ)| : ℤ) : ℝ) := by exact_mod_cast h1
      _ = |(i : ℝ) - (j : ℝ)| := by simp

private lemma bddAbove_frozen (n : ℕ) :
    BddAbove {m : ℕ | ∀ X : Finset Plane, X.card = n →
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y) →
      ∃ Y ⊆ X, m ≤ Y.card ∧ ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → 1 < dist x y} := by
  obtain ⟨X, hX, hpw⟩ := exists_witness n
  refine ⟨n, ?_⟩
  intro m hm
  obtain ⟨Y, hY, hle, -⟩ := hm X hX hpw
  exact le_trans hle (hX ▸ Finset.card_le_card hY)

private lemma pairwise_set_of_finset {X : Finset Plane}
    (h : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y) :
    (X : Set Plane).Pairwise (fun x y => 1 ≤ dist x y) := by
  intro x hx y hy hxy
  exact h x hx y hy hxy

/-- Membership transfer: a bound valid for every penny graph (independence-number form)
yields the existential set form used by the frozen statement. -/
private lemma frozen_mem_of_upstream_mem {n m : ℕ}
    (hm : ∀ X : Finset Plane, X.card = n →
      (X : Set Plane).Pairwise (fun x y => 1 ≤ dist x y) →
      m ≤ (Erdos1066.UnitDistancePlaneGraph (X : Set Plane)).indepNum) :
    ∀ X : Finset Plane, X.card = n → (∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y) →
      ∃ Y ⊆ X, m ≤ Y.card ∧ ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → 1 < dist x y := by
  intro X hX hpw
  have hpw' : (X : Set Plane).Pairwise (fun x y => 1 ≤ dist x y) :=
    pairwise_set_of_finset hpw
  have hbound := hm X hX hpw'
  obtain ⟨s, hs⟩ :=
    SimpleGraph.exists_isNIndepSet_indepNum
      (G := Erdos1066.UnitDistancePlaneGraph (X : Set Plane))
  let emb : ↥(X : Set Plane) ↪ Plane := ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨s.map emb, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨u, _hu, rfl⟩ := Finset.mem_map.mp hy
    exact u.2
  · have hc : (s.map emb).card =
        (Erdos1066.UnitDistancePlaneGraph (X : Set Plane)).indepNum := by
      rw [Finset.card_map, hs.card_eq]
    exact le_trans hbound hc.symm.le
  · intro x hx y hy hxy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
    have huv : u ≠ v := by
      intro h
      exact hxy (by rw [h])
    have hni : ¬ (Erdos1066.UnitDistancePlaneGraph (X : Set Plane)).Adj u v :=
      hs.isIndepSet hu hv huv
    have hne : ¬ (dist (u : Plane) (v : Plane) = 1) := by
      intro h
      exact hni h
    have hge : 1 ≤ dist (u : Plane) (v : Plane) :=
      hpw u.val u.2 v.val v.2 (by intro h; exact huv (Subtype.ext h))
    exact lt_of_le_of_ne hge (Ne.symm hne)

/-- The upstream `g` is dominated by the frozen statement's `g`. -/
theorem g_le_gF (n : ℕ) : Erdos1066.g n ≤ gF n := by
  have hne : ({m : ℕ | ∀ X : Finset Plane, X.card = n →
      (X : Set Plane).Pairwise (fun x y => 1 ≤ dist x y) →
      m ≤ (Erdos1066.UnitDistancePlaneGraph (X : Set Plane)).indepNum}).Nonempty :=
    ⟨0, fun X _ _ => Nat.zero_le _⟩
  refine csSup_le hne ?_
  intro m hm
  have hm' : m ∈ {m : ℕ | ∀ X : Finset Plane, X.card = n →
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y) →
      ∃ Y ⊆ X, m ≤ Y.card ∧ ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → 1 < dist x y} :=
    frozen_mem_of_upstream_mem hm
  exact le_csSup (bddAbove_frozen n) hm'

end Erdos1066Bridge

theorem Conjectures.Erdos.P1066 :
    ( letI := Classical.propDecidable
      let Plane := EuclideanSpace ℝ (Fin 2)
      let g (n : ℕ) : ℕ := sSup {m : ℕ |
        ∀ X : Finset Plane, X.card = n →
          (∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y) →
          ∃ Y ⊆ X, m ≤ Y.card ∧ ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → 1 < dist x y}
      ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in Filter.atTop, (6 / 23 + ε) * (n : ℝ) ≤ (g n : ℝ) ) := by
  classical
  refine ⟨1 / 1000, by norm_num, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 0] with n hn
  have hcoe : (6 / 23 + 1 / 1000 : ℝ) * (n : ℝ) ≤ (5 : ℝ) * (n : ℝ) / 19 := by
    have hconst : (6 / 23 + 1 / 1000 : ℝ) ≤ 5 / 19 := by norm_num
    have hn' : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hup : (5 : ℝ) * (n : ℝ) / 19 ≤ (Erdos1066.g n : ℝ) :=
    Erdos1066.lower_5_19_real n
  have hbridge : (Erdos1066.g n : ℝ) ≤ (Erdos1066Bridge.gF n : ℝ) := by
    exact_mod_cast Erdos1066Bridge.g_le_gF n
  show (6 / 23 + 1 / 1000 : ℝ) * (n : ℝ) ≤ (Erdos1066Bridge.gF n : ℝ)
  linarith
