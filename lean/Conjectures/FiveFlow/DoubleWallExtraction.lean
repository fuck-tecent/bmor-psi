import Mathlib
import Conjectures.FiveFlow.ReachableWall
import Conjectures.FiveFlow.SecondFrontier

theorem Conjectures.FiveFlow.DoubleWallExtraction : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let K : Type := ZMod 5
    let Cut : (E → V) → (E → V) → Finset V → Finset E := fun t h S => Finset.univ.filter (fun e => ¬(t e ∈ S ↔ h e ∈ S))
    let Arc : (E → Prop) → (E → Prop) → V → V → Prop := fun p q x y => ∃ e, (p e ∧ t e = x ∧ h e = y) ∨ (q e ∧ h e = x ∧ t e = y)
    let Reach : (E → Prop) → (E → Prop) → V → V → Prop := fun p q => Relation.ReflTransGen (Arc p q)
    let Safe : E → (E → K) → K → E → Prop := fun d f a e => e ≠ d ∧ f e + a ≠ 0
    let Single : E → (E → K) → K → E → V → V → Prop := fun d f a b => Reach (fun e => Safe d f a e ∨ (e=b ∧ b≠d)) (fun e => Safe d f (-a) e ∨ (e=b ∧ b≠d))
    let Rim : E → Finset V → Finset E := fun d S => (Cut t h S).erase d
    let Wall : E → (E → K) → K → Finset V → Prop := fun d f a S => h d ∈ S ∧ t d ∉ S ∧ ∀ e ∈ Rim d S, (if t e ∈ S then f e else -f e) = -a
    let Double : E → (E → K) → K → Prop := fun d f a => ∃ S T, S ⊆ T ∧ Wall d f a S ∧ Wall d f a T ∧ Disjoint (Rim d S) (Rim d T)
    (∀ d f a, (∀ b, ¬ Single d f a b (h d) (t d)) → Double d f a)) := by
  classical
  intro V E _ _ _ _ t h K Cut Arc Reach Safe Single Rim Wall Double d f a blocked
  let R := Reach (Safe d f a) (Safe d f (-a))
  let S := Finset.univ.filter (R (h d))
  let T := Finset.univ.filter (fun v => ∃ b, Single d f a b (h d) v)
  have relax (v) (p : R (h d) v) : Single d f a d (h d) v := by
    induction p with
    | refl => exact .refl
    | tail _ step ih =>
      apply Relation.ReflTransGen.tail ih
      obtain ⟨e,⟨ok,hx,hy⟩|⟨ok,hx,hy⟩⟩ := step
      · exact ⟨e,Or.inl ⟨Or.inl ok,hx,hy⟩⟩
      · exact ⟨e,Or.inr ⟨Or.inl ok,hx,hy⟩⟩
  have sub : S ⊆ T := fun v hv => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,d,relax v (Finset.mem_filter.mp hv).2⟩
  have first : Wall d f a S := Conjectures.FiveFlow.ReachableWall
    V E t h d f a (fun p => blocked d (relax _ p))
  obtain ⟨second,more⟩ := Conjectures.FiveFlow.SecondFrontier V E t h d f a blocked
  refine ⟨S,T,sub,first,second,Finset.disjoint_left.mpr ?_⟩
  intro e he he'
  obtain ⟨ne,cut⟩ := Finset.mem_erase.mp he
  have diff : ¬ (t e ∈ S ↔ h e ∈ S) := (Finset.mem_filter.mp cut).2
  have cross : ¬ (t e ∈ T ↔ h e ∈ T) := (Finset.mem_filter.mp (Finset.mem_erase.mp he').2).2
  apply cross
  by_cases start : t e ∈ S
  · have reach := more _ (Finset.mem_filter.mp start).2 (h e) ⟨e,Or.inl ⟨ne,rfl,rfl⟩⟩
    exact iff_of_true (sub start) reach
  · have last : h e ∈ S := by
      by_contra out
      exact diff (iff_of_false start out)
    have reach := more _ (Finset.mem_filter.mp last).2 (t e) ⟨e,Or.inr ⟨ne,rfl,rfl⟩⟩
    exact iff_of_true reach (sub last)
