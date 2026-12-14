import Conjectures.FiveFlow.WallSize
import Conjectures.FiveFlow.ReachableWall

theorem Conjectures.FiveFlow.NestedLabelBudget : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let K : Type := ZMod 5
    let BI : (E → V) → (E → V) → (E → K) → V → K := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let Cut : (E → V) → (E → V) → Finset V → Finset E := fun t h S => Finset.univ.filter (fun e => ¬(t e ∈ S ↔ h e ∈ S))
    let Closed : (E → V) → (E → V) → Prop := fun t h => ∀ S, (Cut t h S).card ≠ 1
    let Long : (E → V) → (E → V) → Finset E := fun t h => Finset.univ.filter (fun e => t e ≠ h e)
    let Circ : (E → V) → (E → V) → (E → K) → Prop := fun t h f => ∀ v, BI t h f v = 0
    let Arc : (E → Prop) → (E → Prop) → V → V → Prop := fun p q x y => ∃ e, (p e ∧ t e = x ∧ h e = y) ∨ (q e ∧ h e = x ∧ t e = y)
    let Reach : (E → Prop) → (E → Prop) → V → V → Prop := fun p q => Relation.ReflTransGen (Arc p q)
    let Private : E → (E → K) → Prop := fun d f => Circ t h f ∧ ∀ e, (f e = 0 ↔ e = d)
    let Safe : E → (E → K) → K → E → Prop := fun d f a e => e ≠ d ∧ f e + a ≠ 0
    let Free : E → (E → K) → K → V → V → Prop := fun d f a => Reach (Safe d f a) (Safe d f (-a))
    let Rim : E → Finset V → Finset E := fun d S => (Cut t h S).erase d
    let Wall : E → (E → K) → K → Finset V → Prop := fun d f a S => h d ∈ S ∧ t d ∉ S ∧ ∀ e ∈ Rim d S, (if t e ∈ S then f e else -f e) = -a
    let Stuck : Prop := ∀ d ∈ Long t h, ∀ f, Private d f → ∀ a : K, a ≠ 0 → ¬ Free d f a (h d) (t d)
    let Caps : Prop := ∀ d ∈ Long t h, ∀ f, Private d f → ∀ a : K, a ≠ 0 → ∀ S T, Wall d f a S → Wall d f (-a) T → S ⊆ T → 15 ≤ ((Long t h).erase d).card
    (Closed t h → Stuck → Caps)) := by
  classical
  intro V E _ _ _ _ t h K BI Cut Closed Long Circ Arc Reach Private Safe Free Rim Wall Stuck Caps hc hs
  intro d hd f hp a ha S T hS hT hST
  have ha2 : 2 * a ≠ 0 := (by decide : ∀ x : ZMod 5, x ≠ 0 → 2 * x ≠ 0) a ha
  let U := Finset.univ.filter (fun v => Free d f (2*a) (h d) v)
  have hU : Wall d f (2*a) U := Conjectures.FiveFlow.ReachableWall V E t h d f (2*a)
    (hs d hd f hp (2*a) ha2)
  have hsub (X : Finset V) : Rim d X ⊆ (Long t h).erase d := by
    intro e he
    obtain ⟨hne, hx⟩ := Finset.mem_erase.mp he
    refine Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun heq => ?_⟩⟩
    exact (Finset.mem_filter.mp hx).2 (by rw [heq])
  have hdiff : Disjoint (Rim d S) (Rim d T) := by
    refine Finset.disjoint_left.mpr fun e heS heT => ?_
    have hx := hS.2.2 e heS
    have hy := hT.2.2 e heT
    have hiff : t e ∈ S ↔ t e ∈ T := by
      refine ⟨fun he => hST he, fun ht => ?_⟩
      by_contra hn
      have hnS := (Finset.mem_filter.mp (Finset.mem_erase.mp heS).2).2
      have hnT := (Finset.mem_filter.mp (Finset.mem_erase.mp heT).2).2
      exact hnT (iff_of_true ht (hST (by by_contra hm; exact hnS (iff_of_false hn hm))))
    simp only [hiff] at hx
    exact (by decide : ∀ x : ZMod 5, x ≠ 0 → -x ≠ - -x) a ha (hx.symm.trans hy)
  have hcross : Disjoint (Rim d S ∪ Rim d T) (Rim d U) := by
    refine Finset.disjoint_left.mpr fun e he heu => ?_
    have h1 : f e = -a ∨ -f e = -a ∨ f e = - -a ∨ -f e = - -a := by
      rcases Finset.mem_union.mp he with h1 | h2
      · have hx := hS.2.2 e h1
        split at hx <;> tauto
      · have hy := hT.2.2 e h2
        split at hy <;> tauto
    have h2 := hU.2.2 e heu
    have hn : ∀ x z : ZMod 5, x ≠ 0 → (z = -x ∨ -z = -x ∨ z = - -x ∨ -z = - -x) →
        (z = -(2*x) ∨ -z = -(2*x)) → False := by decide
    apply hn a (f e) ha h1
    split at h2 <;> tauto
  have hsize (b : K) (X : Finset V) (hb : b ≠ 0) (hw : Wall d f b X) : 5 ≤ (Rim d X).card :=
    (Conjectures.FiveFlow.WallSize V E t h hc d f b X hp hb hw).2
  apply le_trans _ (Finset.card_le_card (Finset.union_subset (Finset.union_subset (hsub S) (hsub T)) (hsub U)))
  rw [Finset.card_union_of_disjoint hcross, Finset.card_union_of_disjoint hdiff]
  exact Nat.add_le_add (Nat.add_le_add (hsize a S ha hS) (hsize (-a) T (neg_ne_zero.mpr ha) hT))
    (hsize (2*a) U ha2 hU)
