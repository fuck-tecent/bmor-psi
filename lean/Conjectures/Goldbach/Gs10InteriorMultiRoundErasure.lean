import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Filter
import Mathlib.Logic.Function.Iterate

theorem Conjectures.Goldbach.Gs10InteriorMultiRoundErasure : (by
  classical
  exact
    ∀ u : ℕ → ℕ,
      let H := fun (a b : ℤ) (x : ℕ) => a*(x : ℤ)+b*(u x : ℤ)
      let F := fun T : Finset ℕ => T.filter (fun x =>
        ∀ a b : ℤ, a ≠ 0 ∨ b ≠ 0 → ∃ y ∈ T, H a b x < H a b y)
      ∀ T : Finset ℕ, ∀ x j : ℕ, ((F^[j+1]) T).erase x ⊆ (F^[j]) (T.erase x)) := by
  classical
  intro u H F T x j
  have sub (S : Finset ℕ) : F S ⊆ S := Finset.filter_subset _ _
  have mono {A B : Finset ℕ} (h : A ⊆ B) : F A ⊆ F B := by
    intro z hz
    obtain ⟨hz, p⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_filter.mpr ⟨h hz, fun a b hab => ?_⟩
    obtain ⟨y, hy, lt⟩ := p a b hab
    exact ⟨y, h hy, lt⟩
  have step (S : Finset ℕ) (hx : x ∈ F S) : (F S).erase x ⊆ F (S.erase x) := by
    intro z hz
    obtain ⟨ne, hz⟩ := Finset.mem_erase.mp hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ne, sub S hz⟩, fun a b hab => ?_⟩
    obtain ⟨y, hy, lt⟩ := (Finset.mem_filter.mp hz).2 a b hab
    by_cases e : y = x
    · subst y
      obtain ⟨w, hw, h⟩ := (Finset.mem_filter.mp hx).2 a b hab
      exact ⟨w, Finset.mem_erase.mpr ⟨fun e => by subst w; exact lt_irrefl _ h, hw⟩, lt_trans lt h⟩
    · exact ⟨y, Finset.mem_erase.mpr ⟨e, hy⟩, lt⟩
  suffices h : ((F^[j+1]) T).erase x ⊆ (F^[j]) (T.erase x) ∧
      (x ∈ (F^[j+1]) T → ((F^[j+1]) T).erase x ⊆ (F^[j+1]) (T.erase x)) from h.1
  induction j with
  | zero =>
    exact ⟨fun z hz => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hz).1,
      sub T (Finset.mem_erase.mp hz).2⟩, step T⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply' F (j+1) T, Function.iterate_succ_apply' F (j+1) (T.erase x)]
    let S := (F^[j+1]) T
    constructor
    · by_cases hx : x ∈ S
      · intro z hz
        exact ih.2 hx (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hz).1, sub S (Finset.mem_erase.mp hz).2⟩)
      · rw [Function.iterate_succ_apply' F j (T.erase x)]
        have h : S ⊆ (F^[j]) (T.erase x) := by
          intro z hz
          exact ih.1 (Finset.mem_erase.mpr ⟨fun e => hx (e ▸ hz), hz⟩)
        exact fun z hz => mono h (Finset.mem_erase.mp hz).2
    · intro hx z hz
      exact mono (ih.2 (sub S hx)) (step S hx hz)
