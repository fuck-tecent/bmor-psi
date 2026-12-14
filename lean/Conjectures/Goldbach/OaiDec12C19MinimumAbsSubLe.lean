import Mathlib

/-
Statement adapted from OpenAI/math, MinimaBasic at 0a7d702ba7.
Copyright (c) OpenAI. Licensed under Apache 2.0.
Changes for version 4.36: independent finite spanning set and order proofs.
-/

theorem Conjectures.Goldbach.OaiDec12C19MinimumAbsSubLe : (by
  classical
  exact
    ∀ {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] {S : Set V} {h : V → ℝ},
    let spanAt := fun (f : V → ℝ) (t : ℝ) => Submodule.span K {x ∈ S | f x ≤ t}
    let minima := fun (f : V → ℝ) (j : ℕ) => sInf {t | j < Module.finrank K (spanAt f t)}
    let disc := fun f : V → ℝ => Submodule.span K S = ⊤ ∧ ∀ t : ℝ, (f '' {x ∈ S | f x ≤ t}).Finite
    disc h →
    ∀ {k : V → ℝ} (d' : disc k) {C : ℝ}
        (hC : ∀ x ∈ S, x ≠ 0 → |h x - k x| ≤ C)
        {i : ℕ} (hi : i < Module.finrank K V), |minima h i - minima k i| ≤ C) := by
  intro K V _ _ _ _ S h spanAt minima disc dh k dk C hC i hi
  let upper := fun (f : V → ℝ) => {t : ℝ | i < Module.finrank K (spanAt f t)}
  have nonempty (f : V → ℝ) (hf : disc f) : (upper f).Nonempty := by
    obtain ⟨T,hT,_,hspan,_⟩ := Submodule.exists_finset_span_eq_linearIndepOn K S
    obtain ⟨b,hb⟩ := (T.finite_toSet.image f).bddAbove
    have he : spanAt f b = ⊤ := by
      apply top_unique
      rw [← hf.1,← hspan]
      exact Submodule.span_mono fun x hx => ⟨hT hx,hb ⟨x,hx,rfl⟩⟩
    refine ⟨b,?_⟩
    change i < Module.finrank K (spanAt f b)
    rw [he,finrank_top]
    exact hi
  have witness (f : V → ℝ) {t : ℝ} (ht : t ∈ upper f) :
      ∃ x ∈ S, x ≠ 0 ∧ f x ≤ t := by
    by_contra! hn
    have he : spanAt f t = ⊥ := Submodule.span_eq_bot.mpr fun x hx =>
      Classical.byContradiction fun hx' => not_lt_of_ge hx.2 (hn x hx.1 hx')
    change i < Module.finrank K (spanAt f t) at ht
    rw [he,finrank_bot] at ht
    exact Nat.not_lt_zero _ ht
  have bounded (f : V → ℝ) (hf : disc f) : BddBelow (upper f) := by
    obtain ⟨b,hb⟩ := (hf.2 0).bddBelow
    refine ⟨min b 0,?_⟩
    intro t ht
    obtain ⟨x,hx,_,hx'⟩ := witness f ht
    rcases le_total 0 t with h|h
    · exact (min_le_right _ _).trans h
    exact (min_le_left _ _).trans ((hb ⟨x,⟨hx,hx'.trans h⟩,rfl⟩).trans hx')
  have cmp (f g : V → ℝ) (hf : disc f) (hg : disc g)
      (hfg : ∀ x ∈ S, x ≠ 0 → f x - g x ≤ C) :
      minima f i - minima g i ≤ C := by
    rw [sub_le_iff_le_add,add_comm,← sub_le_iff_le_add]
    refine le_csInf (nonempty g hg) ?_
    intro t ht
    rw [sub_le_iff_le_add]
    apply csInf_le (bounded f hf)
    have hs : spanAt g t ≤ spanAt f (t+C) := by
      apply Submodule.span_le.mpr
      intro x hx
      by_cases hz : x = 0
      · exact hz.symm ▸ Submodule.zero_mem _
      exact Submodule.subset_span ⟨hx.1,by linarith only [hx.2,hfg x hx.1 hz]⟩
    exact lt_of_lt_of_le ht (Submodule.finrank_mono hs)
  rw [abs_le]
  have h₁ := cmp h k dh dk (fun x hx hz => (abs_le.mp (hC x hx hz)).2)
  have h₂ := cmp k h dk dh (fun x hx hz => by linarith only [(abs_le.mp (hC x hx hz)).1])
  exact ⟨by linarith only [h₂],h₁⟩
