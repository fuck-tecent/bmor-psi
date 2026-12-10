import Mathlib

open scoped BigOperators

namespace KcShiftCor82

noncomputable def badIntervals (A : Finset ℕ) (e : ℕ → ℝ → ℝ → ℝ)
    (s : ℕ → ℝ) (x τ : ℝ) : Finset ℕ := by
  classical
  exact A.filter (fun a => ∃ u v : ℝ, 0 ≤ u ∧ u ≤ v ∧ v ≤ x ∧
    τ * s a / (a : ℝ) < |e a u v|)

theorem badIntervals_mass (A : Finset ℕ) (e : ℕ → ℝ → ℝ → ℝ)
    (s : ℕ → ℝ) (x τ M : ℝ) (hx : 0 ≤ x) (hτ : 0 < τ)
    (hpos : ∀ a ∈ A, 0 < a) (hs : ∀ a ∈ A, 1 ≤ s a)
    (hL1 : ∀ u v : ℕ → ℝ, (∀ a ∈ A, 0 ≤ u a ∧ u a ≤ v a ∧ v a ≤ x) →
      (∑ a ∈ A, |e a (u a) (v a)|) ≤ M) :
    (∑ a ∈ badIntervals A e s x τ, (1 : ℝ) / (a : ℝ)) ≤ M / τ := by
  classical
  let E := badIntervals A e s x τ
  have hw (a : ℕ) : ∃ z : ℝ × ℝ,
      0 ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ x ∧
        (a ∈ E → τ * s a / (a : ℝ) < |e a z.1 z.2|) := by
    by_cases ha : a ∈ E
    · obtain ⟨u, v, hu, huv, hv, he⟩ := (Finset.mem_filter.mp ha).2
      exact ⟨(u, v), hu, huv, hv, fun _ => he⟩
    · exact ⟨(0, 0), le_rfl, le_rfl, hx, fun h => False.elim (ha h)⟩
  choose z hz using hw
  let u : ℕ → ℝ := fun a => (z a).1
  let v : ℕ → ℝ := fun a => (z a).2
  have hvalid : ∀ a ∈ A, 0 ≤ u a ∧ u a ≤ v a ∧ v a ≤ x := by
    intro a _
    exact ⟨(hz a).1, (hz a).2.1, (hz a).2.2.1⟩
  have hsub : E ⊆ A := Finset.filter_subset _ _
  have hpoint (a : ℕ) (ha : a ∈ E) :
      τ * ((1 : ℝ) / (a : ℝ)) ≤ |e a (u a) (v a)| := by
    have haA := hsub ha
    have haR : 0 < (a : ℝ) := by exact_mod_cast hpos a haA
    have hm : τ * 1 ≤ τ * s a := mul_le_mul_of_nonneg_left (hs a haA) hτ.le
    calc
      τ * ((1 : ℝ) / (a : ℝ)) = (τ * 1) / (a : ℝ) := by ring
      _ ≤ τ * s a / (a : ℝ) := div_le_div_of_nonneg_right hm haR.le
      _ ≤ |e a (u a) (v a)| := ((hz a).2.2.2 ha).le
  apply (le_div_iff₀ hτ).2
  calc
    (∑ a ∈ E, (1 : ℝ) / (a : ℝ)) * τ =
        ∑ a ∈ E, τ * ((1 : ℝ) / (a : ℝ)) := by
      rw [mul_comm, Finset.mul_sum]
    _ ≤ ∑ a ∈ E, |e a (u a) (v a)| := Finset.sum_le_sum hpoint
    _ ≤ ∑ a ∈ A, |e a (u a) (v a)| :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => abs_nonneg _)
    _ ≤ M := hL1 u v hvalid

theorem exceptional_union (A : Finset ℕ) (Ns : Finset ℤ)
    (e : ℤ → ℕ → ℝ → ℝ → ℝ) (s : ℤ → ℕ → ℝ)
    (x τ M : ℝ) (hx : 0 ≤ x) (hτ : 0 < τ)
    (hpos : ∀ a ∈ A, 0 < a) (hs : ∀ N ∈ Ns, ∀ a ∈ A, 1 ≤ s N a)
    (hL1 : ∀ N ∈ Ns, ∀ u v : ℕ → ℝ,
      (∀ a ∈ A, 0 ≤ u a ∧ u a ≤ v a ∧ v a ≤ x) →
        (∑ a ∈ A, |e N a (u a) (v a)|) ≤ M) :
    ∃ E : Finset ℕ, E ⊆ A ∧
      (∑ a ∈ E, (1 : ℝ) / (a : ℝ)) ≤ (Ns.card : ℝ) * (M / τ) ∧
      ∀ a ∈ A, a ∉ E → ∀ N ∈ Ns, ∀ u v : ℝ,
        0 ≤ u → u ≤ v → v ≤ x → |e N a u v| ≤ τ * s N a / (a : ℝ) := by
  classical
  let bad : ℤ → Finset ℕ := fun N => badIntervals A (e N) (s N) x τ
  let E := Ns.biUnion bad
  have hbadsub (N : ℤ) : bad N ⊆ A := Finset.filter_subset _ _
  have hsub : E ⊆ A := by
    intro a ha
    obtain ⟨N, _, hN⟩ := Finset.mem_biUnion.mp ha
    exact hbadsub N hN
  have hmass (N : ℤ) (hN : N ∈ Ns) :
      (∑ a ∈ bad N, (1 : ℝ) / (a : ℝ)) ≤ M / τ :=
    badIntervals_mass A (e N) (s N) x τ M hx hτ hpos (hs N hN) (hL1 N hN)
  refine ⟨E, hsub, ?_, ?_⟩
  · calc
      (∑ a ∈ E, (1 : ℝ) / (a : ℝ)) ≤
          ∑ a ∈ E, ∑ N ∈ Ns, if a ∈ bad N then (1 : ℝ) / (a : ℝ) else 0 := by
        apply Finset.sum_le_sum
        intro a ha
        obtain ⟨N, hN, hab⟩ := Finset.mem_biUnion.mp ha
        have hh := Finset.single_le_sum
          (s := Ns) (f := fun N => if a ∈ bad N then (1 : ℝ) / (a : ℝ) else 0)
          (fun N _ => by split_ifs <;> positivity) hN
        simpa only [if_pos hab] using hh
      _ = ∑ N ∈ Ns, ∑ a ∈ E, if a ∈ bad N then (1 : ℝ) / (a : ℝ) else 0 :=
        Finset.sum_comm
      _ = ∑ N ∈ Ns, ∑ a ∈ bad N, (1 : ℝ) / (a : ℝ) := by
        apply Finset.sum_congr rfl
        intro N hN
        have hf : E.filter (fun a => a ∈ bad N) = bad N := by
          ext a
          constructor
          · exact fun ha => (Finset.mem_filter.mp ha).2
          · intro ha
            exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨N, hN, ha⟩, ha⟩
        rw [← Finset.sum_filter, hf]
      _ ≤ ∑ _N ∈ Ns, M / τ := Finset.sum_le_sum hmass
      _ = (Ns.card : ℝ) * (M / τ) := by simp only [Finset.sum_const, nsmul_eq_mul]
  · intro a ha hnot N hN u v hu huv hv
    by_contra h
    have hab : a ∈ bad N := Finset.mem_filter.mpr
      ⟨ha, u, v, hu, huv, hv, lt_of_not_ge h⟩
    exact hnot (Finset.mem_biUnion.mpr ⟨N, hN, hab⟩)

end KcShiftCor82
