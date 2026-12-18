import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Data.Set.Countable
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Data.Finset.Range

-- Statement: Formal Conjectures, Chapter19.lean:137, 3bc39c3ca064f803f3c959ece04039846e6b3b33.
-- Independent refutation: the two subfamilies are allowed to coincide.
theorem Conjectures.Cuts.Refutef7a0290e40a857a04f152543 : ¬ (by
  classical
  exact
    let IsAD := fun 𝒜 : Set (Set ℕ) => 𝒜.Infinite ∧ (∀ A ∈ 𝒜, A.Infinite) ∧ 𝒜.Pairwise fun A B ↦ (A ∩ B).Finite
    let IsMAD := fun 𝒜 : Set (Set ℕ) => IsAD 𝒜 ∧ ∀ X : Set ℕ, X.Infinite → ∃ A ∈ 𝒜, (A ∩ X).Infinite
    let IsTotallyBoundedWrt := fun 𝒟 ℬ : Set (Set ℕ) => 𝒟.Infinite ∧ ℬ.Infinite ∧ ∀ L ⊆ ℬ, L.Infinite → ∀ h : L → ℕ,
        ∃ A ∈ 𝒟, (A ∩ ⋃ B : L, ((B : Set ℕ) \ Set.Iio (h B))).Infinite
    let IsTotallyMAD := fun 𝒜 : Set (Set ℕ) => IsMAD 𝒜 ∧ ∀ ℬ ⊆ 𝒜, ℬ.Infinite → ∀ 𝒟 ⊆ 𝒜, (Cardinal.mk 𝒟) < Cardinal.continuum → ¬ IsTotallyBoundedWrt 𝒟 ℬ
    ∃ 𝒜, IsTotallyMAD 𝒜) := by
  classical
  rintro ⟨𝒜, hA, hT⟩
  obtain ⟨𝒟, hd, hc, hi⟩ := hA.1.1.exists_subset_countable_infinite
  have hsmall : Cardinal.mk 𝒟 < Cardinal.continuum :=
    lt_of_le_of_lt (Cardinal.le_aleph0_iff_set_countable.mpr hc) Cardinal.aleph0_lt_continuum
  refine hT 𝒟 hd hi 𝒟 hd hsmall ⟨hi, hi, ?_⟩
  intro L hL hinf h
  obtain ⟨B, hB⟩ := hinf.nonempty
  let b : L := ⟨B, hB⟩
  refine ⟨B, hL hB, ?_⟩
  have hb : B.Infinite := hA.1.2.1 B (hd (hL hB))
  have hf : (Set.Iio (h b)).Finite :=
    (Finset.range (h b)).finite_toSet.subset fun _ hx => Finset.mem_range.mpr hx
  apply (hb.sdiff hf).mono
  intro x hx
  exact ⟨hx.1, Set.mem_iUnion.mpr ⟨b, hx⟩⟩
