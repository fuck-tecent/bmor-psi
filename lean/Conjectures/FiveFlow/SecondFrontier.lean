import Mathlib

theorem Conjectures.FiveFlow.SecondFrontier : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let K : Type := ZMod 5
    let Cut : (E → V) → (E → V) → Finset V → Finset E := fun t h S => Finset.univ.filter (fun e => ¬(t e ∈ S ↔ h e ∈ S))
    let Arc : (E → Prop) → (E → Prop) → V → V → Prop := fun p q x y => ∃ e, (p e ∧ t e = x ∧ h e = y) ∨ (q e ∧ h e = x ∧ t e = y)
    let Reach : (E → Prop) → (E → Prop) → V → V → Prop := fun p q => Relation.ReflTransGen (Arc p q)
    let Safe : E → (E → K) → K → E → Prop := fun d f a e => e ≠ d ∧ f e + a ≠ 0
    let Free : E → (E → K) → K → V → V → Prop := fun d f a => Reach (Safe d f a) (Safe d f (-a))
    let Single : E → (E → K) → K → E → V → V → Prop := fun d f a b => Reach (fun e => Safe d f a e ∨ (e=b ∧ b≠d)) (fun e => Safe d f (-a) e ∨ (e=b ∧ b≠d))
    let Rim : E → Finset V → Finset E := fun d S => (Cut t h S).erase d
    let Wall : E → (E → K) → K → Finset V → Prop := fun d f a S => h d ∈ S ∧ t d ∉ S ∧ ∀ e ∈ Rim d S, (if t e ∈ S then f e else -f e) = -a
    (∀ d f a, (∀ b, ¬ Single d f a b (h d) (t d)) → let T := Finset.univ.filter (fun v => ∃ b, Single d f a b (h d) v)
      Wall d f a T ∧ ∀ x, Free d f a (h d) x → ∀ y, Arc (fun e => e ≠ d) (fun e => e ≠ d) x y → y ∈ T)) := by
  classical
  intro V E _ _ _ _ t h
  dsimp only
  intro d f a hno
  let Sng : E → V → V → Prop := fun b =>
    Relation.ReflTransGen (fun x y => ∃ e,
      (((e ≠ d ∧ f e + a ≠ 0) ∨ (e = b ∧ b ≠ d)) ∧ t e = x ∧ h e = y) ∨
      (((e ≠ d ∧ f e + -a ≠ 0) ∨ (e = b ∧ b ≠ d)) ∧ h e = x ∧ t e = y))
  let T : Finset V := Finset.univ.filter (fun v => ∃ b, Sng b (h d) v)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, d, Relation.ReflTransGen.refl⟩
  · intro hmem
    obtain ⟨b, hb⟩ := (Finset.mem_filter.mp hmem).2
    exact hno b hb
  · intro e he
    have hed : e ≠ d := (Finset.mem_erase.mp he).1
    have hcross : ¬(t e ∈ T ↔ h e ∈ T) := (Finset.mem_filter.mp (Finset.mem_erase.mp he).2).2
    by_cases ht : t e ∈ T
    · rw [ite_eq_left ht]
      have hh : h e ∉ T := fun hh => hcross ⟨fun _ => hh, fun _ => ht⟩
      obtain ⟨b, hb⟩ := (Finset.mem_filter.mp ht).2
      have hzero : f e + a = 0 := by
        by_contra hne
        have hstep : Sng b (h d) (h e) :=
          Relation.ReflTransGen.tail hb ⟨e, Or.inl ⟨Or.inl ⟨hed, hne⟩, rfl, rfl⟩⟩
        exact hh (Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, hstep⟩)
      exact eq_neg_of_add_eq_zero_left hzero
    · rw [ite_eq_right ht]
      have hh : h e ∈ T := by
        by_contra hh
        exact hcross ⟨fun h1 => (ht h1).elim, fun h2 => (hh h2).elim⟩
      obtain ⟨b, hb⟩ := (Finset.mem_filter.mp hh).2
      have hzero : f e + -a = 0 := by
        by_contra hne
        have hstep : Sng b (h d) (t e) :=
          Relation.ReflTransGen.tail hb ⟨e, Or.inr ⟨Or.inl ⟨hed, hne⟩, rfl, rfl⟩⟩
        exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, hstep⟩)
      linear_combination -hzero
  · intro x hfree y harc
    have hlift_all : ∀ b u,
        Relation.ReflTransGen (fun x y => ∃ e, ((e ≠ d ∧ f e + a ≠ 0) ∧ t e = x ∧ h e = y) ∨
          ((e ≠ d ∧ f e + -a ≠ 0) ∧ h e = x ∧ t e = y)) (h d) u →
        Sng b (h d) u := by
      intro b u hu
      induction hu with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        obtain ⟨e', h'⟩ := hstep
        exact Relation.ReflTransGen.tail ih ⟨e', h'.imp (fun h1 => ⟨Or.inl h1.1, h1.2⟩) (fun h2 => ⟨Or.inl h2.1, h2.2⟩)⟩
    obtain ⟨e, ⟨hed, rfl, rfl⟩ | ⟨hed, rfl, rfl⟩⟩ := harc
    · have hstep : Sng e (h d) (h e) :=
        Relation.ReflTransGen.tail (hlift_all e (t e) hfree) ⟨e, Or.inl ⟨Or.inr ⟨rfl, hed⟩, rfl, rfl⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, hstep⟩
    · have hstep : Sng e (h d) (t e) :=
        Relation.ReflTransGen.tail (hlift_all e (h e) hfree) ⟨e, Or.inr ⟨Or.inr ⟨rfl, hed⟩, rfl, rfl⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, hstep⟩
