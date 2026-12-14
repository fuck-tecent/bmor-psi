import Conjectures.FiveFlow.WallSize

theorem Conjectures.FiveFlow.DeepLayerBudget : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let K : Type := ZMod 5
    let BI : (E → V) → (E → V) → (E → K) → V → K := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let Cut : (E → V) → (E → V) → Finset V → Finset E := fun t h S => Finset.univ.filter (fun e => ¬(t e ∈ S ↔ h e ∈ S))
    let Closed : (E → V) → (E → V) → Prop := fun t h => ∀ S, (Cut t h S).card ≠ 1
    let Long : (E → V) → (E → V) → Finset E := fun t h => Finset.univ.filter (fun e => t e ≠ h e)
    let Circ : (E → V) → (E → V) → (E → K) → Prop := fun t h f => ∀ v, BI t h f v = 0
    let Private : E → (E → K) → Prop := fun d f => Circ t h f ∧ ∀ e, (f e = 0 ↔ e = d)
    let Rim : E → Finset V → Finset E := fun d S => (Cut t h S).erase d
    let Wall : E → (E → K) → K → Finset V → Prop := fun d f a S => h d ∈ S ∧ t d ∉ S ∧ ∀ e ∈ Rim d S, (if t e ∈ S then f e else -f e) = -a
    let Double : E → (E → K) → K → Prop := fun d f a => ∃ S T, S ⊆ T ∧ Wall d f a S ∧ Wall d f a T ∧ Disjoint (Rim d S) (Rim d T)
    (Closed t h → ∀ d f, Private d f → Double d f 1 → Double d f 2 → 20 ≤ ((Long t h).erase d).card)) := by
  classical
  intro V E _ _ _ _ t h K BI Cut Closed Long Circ Private Rim Wall Double hc d f hp
  rintro ⟨S, T, _, hS, hT, hST⟩ ⟨U, W, _, hU, hW, hUW⟩
  have hsub (X : Finset V) : Rim d X ⊆ (Long t h).erase d := by
    intro e he
    obtain ⟨hne, hx⟩ := Finset.mem_erase.mp he
    refine Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun heq => ?_⟩⟩
    exact (Finset.mem_filter.mp hx).2 (by rw [heq])
  have hsep (X Y : Finset V) (hx : Wall d f 1 X) (hy : Wall d f 2 Y) :
      Disjoint (Rim d X) (Rim d Y) := by
    refine Finset.disjoint_left.mpr fun e heX heY => ?_
    have x := hx.2.2 e heX
    have y := hy.2.2 e heY
    have hn : ∀ z : ZMod 5, (z = -1 ∨ -z = -1) → (z = -2 ∨ -z = -2) → False := by decide
    apply hn (f e)
    · split at x <;> exact (by first | exact Or.inl x | exact Or.inr x)
    · split at y <;> exact (by first | exact Or.inl y | exact Or.inr y)
  have hcross : Disjoint (Rim d S ∪ Rim d T) (Rim d U ∪ Rim d W) := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨hsep S U hS hU, hsep S W hS hW⟩, hsep T U hT hU, hsep T W hT hW⟩
  have hsize (a : K) (X : Finset V) (ha : a ≠ 0) (hw : Wall d f a X) : 5 ≤ (Rim d X).card :=
    (Conjectures.FiveFlow.WallSize V E t h hc d f a X hp ha hw).2
  apply le_trans _ (Finset.card_le_card (Finset.union_subset (Finset.union_subset (hsub S) (hsub T))
      (Finset.union_subset (hsub U) (hsub W))))
  rw [Finset.card_union_of_disjoint hcross, Finset.card_union_of_disjoint hST,
    Finset.card_union_of_disjoint hUW]
  exact Nat.add_le_add (Nat.add_le_add (hsize 1 S (by decide) hS) (hsize 1 T (by decide) hT))
    (Nat.add_le_add (hsize 2 U (by decide) hU) (hsize 2 W (by decide) hW))
