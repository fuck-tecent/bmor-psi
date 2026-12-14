import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

theorem Conjectures.FiveFlow.WallBarrierDuality : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let K : Type := ZMod 5
    let Cut : (E → V) → (E → V) → Finset V → Finset E := fun t h S => Finset.univ.filter (fun e => ¬(t e ∈ S ↔ h e ∈ S))
    let Arc : (E → Prop) → (E → Prop) → V → V → Prop := fun p q x y => ∃ e, (p e ∧ t e = x ∧ h e = y) ∨ (q e ∧ h e = x ∧ t e = y)
    let Reach : (E → Prop) → (E → Prop) → V → V → Prop := fun p q => Relation.ReflTransGen (Arc p q)
    let Safe : E → (E → K) → K → E → Prop := fun d f a e => e ≠ d ∧ f e + a ≠ 0
    let Free : E → (E → K) → K → V → V → Prop := fun d f a => Reach (Safe d f a) (Safe d f (-a))
    let Rim : E → Finset V → Finset E := fun d S => (Cut t h S).erase d
    let Wall : E → (E → K) → K → Finset V → Prop := fun d f a S => h d ∈ S ∧ t d ∉ S ∧ ∀ e ∈ Rim d S, (if t e ∈ S then f e else -f e) = -a
    (∀ d f a, ((¬ Free d f a (h d) (t d)) ↔ ∃ S, Wall d f a S))) := by
  classical
  intro V E _ _ _ _ t h K Cut Arc Reach Safe Free Rim Wall d f a
  constructor
  · intro hno
    let S : Finset V := Finset.univ.filter (fun v => Free d f a (h d) v)
    have hs (v : V) : v ∈ S ↔ Free d f a (h d) v :=
      Finset.mem_filter.trans (and_iff_right (Finset.mem_univ v))
    refine ⟨S, (hs _).mpr Relation.ReflTransGen.refl, fun hm => hno ((hs _).mp hm), ?_⟩
    intro e he
    obtain ⟨hne, hc⟩ := Finset.mem_erase.mp he
    have hcut : ¬ (t e ∈ S ↔ h e ∈ S) := (Finset.mem_filter.mp hc).2
    change (if t e ∈ S then f e else -f e) = -a
    by_cases ht : t e ∈ S
    · rw [ite_eq_left ht]
      by_contra hn
      have herr : f e + a ≠ 0 := fun hz => hn (eq_neg_of_add_eq_zero_left hz)
      have hat : Free d f a (h d) (t e) := (hs _).mp ht
      have hu : Free d f a (h d) (h e) :=
        Relation.ReflTransGen.tail hat ⟨e, .inl ⟨⟨hne,herr⟩, rfl, rfl⟩⟩
      exact hcut (iff_of_true ht ((hs _).mpr hu))
    · rw [ite_eq_right ht]
      have hh : h e ∈ S := by
        by_contra hn
        exact hcut (iff_of_false ht hn)
      apply congrArg Neg.neg
      by_contra hn
      have herr : f e + -a ≠ 0 := fun hz => hn (sub_eq_zero.mp (by rwa [sub_eq_add_neg]))
      have hat : Free d f a (h d) (h e) := (hs _).mp hh
      have hu : Free d f a (h d) (t e) :=
        Relation.ReflTransGen.tail hat ⟨e, .inr ⟨⟨hne,herr⟩, rfl, rfl⟩⟩
      exact ht ((hs _).mpr hu)
  
  · rintro ⟨S, wall⟩ hfree
    have stay (v : V) (hv : Free d f a (h d) v) : v ∈ S := by
      unfold Free Reach at hv
      induction hv with
      | refl => exact wall.1
      | @tail u v _ huv hu =>
        by_contra hv
        obtain ⟨e, he⟩ := huv
        rcases he with ⟨hs,rfl,rfl⟩ | ⟨hs,rfl,rfl⟩
        · have hr : e ∈ Rim d S := Finset.mem_erase.mpr ⟨hs.1,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hi => hv (hi.mp hu)⟩⟩
          have hw := wall.2.2 e hr
          rw [ite_eq_left hu] at hw
          exact hs.2 (by rw [hw, neg_add_cancel])
        · have hr : e ∈ Rim d S := Finset.mem_erase.mpr ⟨hs.1,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hi => hv (hi.mpr hu)⟩⟩
          have hw := wall.2.2 e hr
          rw [ite_eq_right hv] at hw
          exact hs.2 (by rw [neg_inj.mp hw, add_neg_cancel])
    exact wall.2.1 (stay _ hfree)

