import Mathlib
import Conjectures.FiveFlow.CyclicSixCubicEndpoint

theorem Conjectures.FiveFlow.OddnessEightConditionalEliminator : (by
  classical
  let K : Type := ZMod 5
  let ZI (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (f : E → ℤ) (x : V) : ℤ :=
    ∑ e : E, ((if t e = x then f e else (0 : ℤ)) - (if h e = x then f e else (0 : ℤ)))
  let IntGood (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (f : E → ℤ) : Prop :=
    (∀ e : E, (1 : ℤ) ≤ |f e| ∧ |f e| ≤ (4 : ℤ)) ∧ ∀ v : V, ZI V E t h f v = (0 : ℤ)
  let BI (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (f : E → K) (x : V) : K :=
    ∑ e : E, ((if t e = x then f e else (0 : K)) - (if h e = x then f e else (0 : K)))
  let Full (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) : Prop :=
    ∃ f : E → K, (∀ v : V, BI V E t h f v = (0 : K)) ∧ ∀ e : E, f e ≠ (0 : K)
  let Cut (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (S : Finset V) : Finset E :=
    (Finset.univ : Finset E).filter (fun e : E => ¬ (t e ∈ S ↔ h e ∈ S))
  let Closed (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) : Prop :=
    ∀ S : Finset V, (Cut V E t h S).card ≠ 1
  let Deg (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (v : V) : ℕ :=
    ((Finset.univ : Finset E).filter (fun e : E => t e = v)).card +
    ((Finset.univ : Finset E).filter (fun e : E => h e = v)).card
  let Cubic (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) : Prop :=
    ∀ v : V, Deg V E t h v = 3
  let Circ2 (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (g : E → ZMod 2) : Prop :=
    ∀ v : V, (∑ e : E, ((if t e = v then g e else (0 : ZMod 2)) +
      (if h e = v then g e else (0 : ZMod 2)))) = (0 : ZMod 2)
  let HasCycle (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (S : Finset V) : Prop :=
    ∃ g : E → ZMod 2, (∃ e : E, g e ≠ (0 : ZMod 2)) ∧
      (∀ e : E, g e ≠ (0 : ZMod 2) → t e ∈ S ∧ h e ∈ S) ∧ Circ2 V E t h g
  let CycConn (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (k : ℕ) (t h : E → V) : Prop :=
    ∀ S : Finset V, HasCycle V E t h S →
      HasCycle V E t h ((Finset.univ : Finset V) \ S) → k ≤ (Cut V E t h S).card
  let GirthGe (V E : Type) [Fintype E] [DecidableEq V] (k : ℕ) (t h : E → V) : Prop :=
    ∀ g : E → ZMod 2, Circ2 V E t h g → (∃ e : E, g e ≠ (0 : ZMod 2)) →
      k ≤ ((Finset.univ : Finset E).filter (fun e : E => g e ≠ (0 : ZMod 2))).card
  let DegC (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (c : E → Fin 4) (col : Fin 4) (v : V) : ℕ :=
    ((Finset.univ : Finset E).filter (fun e : E => c e = col ∧ t e = v)).card +
    ((Finset.univ : Finset E).filter (fun e : E => c e = col ∧ h e = v)).card
  let AdjF2 (V E : Type) (t h : E → V) (c : E → Fin 4) (x y : V) : Prop :=
    ∃ e : E, c e ≠ (1 : Fin 4) ∧ ((t e = x ∧ h e = y) ∨ (h e = x ∧ t e = y))
  let CanonColor (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (c : E → Fin 4) (Z : Finset V) : Prop :=
    (∀ v : V, DegC V E t h c (1 : Fin 4) v = 1) ∧
    (∀ v : V, v ∉ Z → DegC V E t h c (2 : Fin 4) v = 1 ∧
      DegC V E t h c (0 : Fin 4) v + DegC V E t h c (3 : Fin 4) v = 1) ∧
    (∀ z ∈ Z, DegC V E t h c (2 : Fin 4) z = 0 ∧
      DegC V E t h c (0 : Fin 4) z = 1 ∧ DegC V E t h c (3 : Fin 4) z = 1) ∧
    (∀ e : E, c e = (0 : Fin 4) → ¬ (t e ∈ Z ↔ h e ∈ Z)) ∧
    (∀ z₁ ∈ Z, ∀ z₂ ∈ Z, Relation.ReflTransGen (AdjF2 V E t h c) z₁ z₂ → z₁ = z₂)
  let Arc (V E : Type) (t h : E → V) (p q : E → Prop) (x y : V) : Prop :=
    ∃ e : E, (p e ∧ t e = x ∧ h e = y) ∨ (q e ∧ h e = x ∧ t e = y)
  let Alt (V E : Type) (t h : E → V) : Prop :=
    ∀ d : E, Relation.ReflTransGen (Arc V E t h (fun e => e ≠ d) (fun e => e ≠ d)) (h d) (t d)
  let OddSixTarget : Prop :=
    ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
      Closed V E t h → Cubic V E t h → CycConn V E 6 t h → GirthGe V E 6 t h →
      (∃ (c : E → Fin 4) (Z : Finset V), CanonColor V E t h c Z ∧ Z.card ≤ 6) → Full V E t h
  exact OddSixTarget →
    (∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
      Closed V E t h → Cubic V E t h → CycConn V E 6 t h → GirthGe V E 6 t h →
      (¬ ∃ (c : E → Fin 4) (Z : Finset V), CanonColor V E t h c Z ∧ Z.card ≤ 6) → Full V E t h) →
    (∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
      Alt V E t h → ∃ r : E → ℤ, IntGood V E t h r)) := by
  classical
  intro K ZI IntGood BI Full Cut Closed Deg Cubic Circ2 HasCycle CycConn GirthGe DegC AdjF2
    CanonColor Arc Alt OddSixTarget h6 h8
  apply Conjectures.FiveFlow.CyclicSixCubicEndpoint
  intro V E _ _ _ _ t h hclosed hcubic hcyc6 hgirth6
  by_cases hc : ∃ (c : E → Fin 4) (Z : Finset V), CanonColor V E t h c Z ∧ Z.card ≤ 6
  · exact h6 V E t h hclosed hcubic hcyc6 hgirth6 hc
  · exact h8 V E t h hclosed hcubic hcyc6 hgirth6 hc
