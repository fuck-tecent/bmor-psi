import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

theorem Conjectures.FiveFlow.SingleExceptionCutTest : (by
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
    (∀ d f a b S, Wall d f a S → Single d f a b (h d) (t d) → b ∈ Rim d S)) := by
  intro V E _ _ _ _ t h K Cut Arc Reach Safe Single Rim Wall d f a b S wall path
  by_contra nb
  let P : E → Prop := fun e => Safe d f a e ∨ (e=b ∧ b≠d)
  let Q : E → Prop := fun e => Safe d f (-a) e ∨ (e=b ∧ b≠d)
  have closed : ∀ x y : V, x ∈ S → Arc P Q x y → y ∈ S := by
    intro x y hx arc
    by_contra hy
    obtain ⟨e, he⟩ := arc
    rcases he with ⟨hp, rfl, rfl⟩ | ⟨hq, rfl, rfl⟩
    · have cut : e ∈ Cut t h S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun heq => hy (heq.mp hx)⟩
      rcases hp with ⟨hne,hplus⟩ | ⟨rfl,hne⟩
      · have hw := wall.2.2 e (Finset.mem_erase.mpr ⟨hne,cut⟩)
        rw [ite_eq_left hx] at hw
        exact hplus (by rw [hw, neg_add_cancel])
      · exact nb (Finset.mem_erase.mpr ⟨hne,cut⟩)
    · have cut : e ∈ Cut t h S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun heq => hy (heq.mpr hx)⟩
      rcases hq with ⟨hne,hminus⟩ | ⟨rfl,hne⟩
      · have hw := wall.2.2 e (Finset.mem_erase.mpr ⟨hne,cut⟩)
        rw [ite_eq_right hy] at hw
        exact hminus (by rw [neg_inj.mp hw, add_neg_cancel])
      · exact nb (Finset.mem_erase.mpr ⟨hne,cut⟩)
  have preserve (v : V) (hv : Relation.ReflTransGen (Arc P Q) (h d) v) : v ∈ S := by
    induction hv with
    | refl => exact wall.1
    | tail _ edge ih => exact closed _ _ ih edge
  exact wall.2.1 (preserve _ path)
