import Mathlib
import Conjectures.FiveFlow.PrivateTwoCut
import Conjectures.FiveFlow.ParallelRepair
import Conjectures.FiveFlow.SafePathRepair
import Conjectures.FiveFlow.PrivateRatioDeficit
import Conjectures.FiveFlow.WallSize
import Conjectures.FiveFlow.ReachableWall
import Conjectures.FiveFlow.NestedLabelBudget

theorem Conjectures.FiveFlow.NecessaryObstructionFilters : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let K : Type := ZMod 5
    let BI : (E → V) → (E → V) → (E → K) → V → K := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let Cut : (E → V) → (E → V) → Finset V → Finset E := fun t h S => Finset.univ.filter (fun e => ¬(t e ∈ S ↔ h e ∈ S))
    let Closed : (E → V) → (E → V) → Prop := fun t h => ∀ S, (Cut t h S).card ≠ 1
    let Long : (E → V) → (E → V) → Finset E := fun t h => Finset.univ.filter (fun e => t e ≠ h e)
    let Circ : (E → V) → (E → V) → (E → K) → Prop := fun t h f => ∀ v, BI t h f v = 0
    let Full : (E → V) → (E → V) → Prop := fun t h => ∃ f, Circ t h f ∧ ∀ e, f e ≠ 0
    let Arc : (E → Prop) → (E → Prop) → V → V → Prop := fun p q x y => ∃ e, (p e ∧ t e = x ∧ h e = y) ∨ (q e ∧ h e = x ∧ t e = y)
    let Reach : (E → Prop) → (E → Prop) → V → V → Prop := fun p q => Relation.ReflTransGen (Arc p q)
    let Private : E → (E → K) → Prop := fun d f => Circ t h f ∧ ∀ e, (f e = 0 ↔ e = d)
    let AllPrivate : Prop := ∀ d ∈ Long t h, ∃ f, Private d f
    let Safe : E → (E → K) → K → E → Prop := fun d f a e => e ≠ d ∧ f e + a ≠ 0
    let Free : E → (E → K) → K → V → V → Prop := fun d f a => Reach (Safe d f a) (Safe d f (-a))
    let Rim : E → Finset V → Finset E := fun d S => (Cut t h S).erase d
    let Wall : E → (E → K) → K → Finset V → Prop := fun d f a S => h d ∈ S ∧ t d ∉ S ∧ ∀ e ∈ Rim d S, (if t e ∈ S then f e else -f e) = -a
    let Mix : (E → K) → (E → K) → K → (E → K) := fun f g a e => f e + a * g e
    let Zeros : (E → K) → Finset E := fun f => Finset.univ.filter (fun e => f e = 0)
    let Stuck : Prop := ∀ d ∈ Long t h, ∀ f, Private d f → ∀ a : K, a ≠ 0 → ¬ Free d f a (h d) (t d)
    let Ratios : Prop := ∀ d b, d ≠ b → ∀ f g, Private d f → Private b g → ∀ a : K, a ≠ 0 → (Zeros (Mix f g a)).Nonempty
    let Screen : Prop := Closed t h ∧ (Long t h).Nonempty ∧ AllPrivate ∧ Stuck ∧ Ratios
    let Caps : Prop := ∀ d ∈ Long t h, ∀ f, Private d f → ∀ a : K, a ≠ 0 → ∀ S T, Wall d f a S → Wall d f (-a) T → S ⊆ T → 15 ≤ ((Long t h).erase d).card
    let IsolatedRatios : Prop := ∀ d b, d ≠ b → ∀ f g, Private d f → Private b g → 10 ≤ Fintype.card E + ((Finset.univ.erase (0 : K)).filter (fun a => (Zeros (Mix f g a)).card = 1)).card
    let Thin : Prop := (∀ S, (Cut t h S).card ≠ 2) ∧ ∀ d ∈ Long t h, ∀ b, d ≠ b → ¬ ((t d = t b ∧ h d = h b) ∨ (t d = h b ∧ h d = t b))
    (Closed t h → (Long t h).Nonempty → AllPrivate → ¬ Full t h → Screen ∧ Thin ∧ Caps ∧ IsolatedRatios)) := by
  classical
  intro V E _ _ _ _ t h K BI Cut Closed Long Circ Full Arc Reach Private AllPrivate Safe Free
    Rim Wall Mix Zeros Stuck Ratios Screen Caps IsolatedRatios Thin closed someEdge allp no
  have stuck : Stuck := by
    intro d _ f pf a ha safe
    exact no (Conjectures.FiveFlow.SafePathRepair V E t h d f a pf ha safe)
  obtain ⟨ratios,isolated⟩ := Conjectures.FiveFlow.PrivateRatioDeficit V E t h no
  have thin : Thin := by
    refine ⟨Conjectures.FiveFlow.PrivateTwoCut V E t h allp,?_⟩
    intro d hd b ne parallel
    obtain ⟨f,pf⟩ := allp d hd
    exact no (Conjectures.FiveFlow.ParallelRepair V E t h d b ne parallel f pf)
  exact ⟨⟨closed,someEdge,allp,stuck,ratios⟩,thin,
    Conjectures.FiveFlow.NestedLabelBudget V E t h closed stuck,isolated⟩
