import Mathlib
import Conjectures.FiveFlow.DeepDirectionDeficit

theorem Conjectures.FiveFlow.PlaneSingletonNeighbors : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let K : Type := ZMod 5
    let ZI : (E → V) → (E → V) → (E → ℤ) → V → ℤ := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let BI : (E → V) → (E → V) → (E → K) → V → K := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let Cut : (E → V) → (E → V) → Finset V → Finset E := fun t h S => Finset.univ.filter (fun e => ¬(t e ∈ S ↔ h e ∈ S))
    let Long : (E → V) → (E → V) → Finset E := fun t h => Finset.univ.filter (fun e => t e ≠ h e)
    let Circ : (E → V) → (E → V) → (E → K) → Prop := fun t h f => ∀ v, BI t h f v = 0
    let Private : E → (E → K) → Prop := fun d f => Circ t h f ∧ ∀ e, (f e = 0 ↔ e = d)
    let Rim : E → Finset V → Finset E := fun d S => (Cut t h S).erase d
    let Wall : E → (E → K) → K → Finset V → Prop := fun d f a S => h d ∈ S ∧ t d ∉ S ∧ ∀ e ∈ Rim d S, (if t e ∈ S then f e else -f e) = -a
    let Double : E → (E → K) → K → Prop := fun d f a => ∃ S T, S ⊆ T ∧ Wall d f a S ∧ Wall d f a T ∧ Disjoint (Rim d S) (Rim d T)
    let Zeros : (E → K) → Finset E := fun f => Finset.univ.filter (fun e => f e = 0)
    let Layers : Prop := ∀ d ∈ Long t h, ∀ f, Private d f → ∀ a : K, a ≠ 0 → Double d f a
    let Cycle : E → (E → ℤ) → Prop := fun d u => u d = 1 ∧ (∀ e, |u e| ≤ 1 ∧ (t e = h e → u e = 0)) ∧ ∀ x, ZI t h u x = 0
    let Line : (E → K) → (E → ℤ) → K → (E → K) := fun f u a e => f e + a * (u e : K)
    let Rect : E → E → (E → ℤ) → (E → ℤ) → Prop := fun d b u v => d ≠ b ∧ Cycle d u ∧ Cycle b v ∧ u b = 0 ∧ v d = 0
    let Plane : (E → K) → (E → ℤ) → (E → ℤ) → K × K → (E → K) := fun f u v z => Line (Line f u z.1) v z.2
    let BasePlane : E → E → (E → ℤ) → (E → ℤ) → (E → K) → Prop := fun d b u v f => Circ t h f ∧ f d = 0 ∧ f b = 0 ∧ ∀ e, u e = 0 → v e = 0 → f e ≠ 0
    let Deep : (E → K) → (E → ℤ) → (E → ℤ) → Prop := fun f u v => ∀ z e, Zeros (Plane f u v z) = {e} → ∀ a : K, a ≠ 0 → (u e ≠ 0 → 2 ≤ (Zeros (Plane f u v (z.1+a,z.2))).card) ∧ (v e ≠ 0 → 2 ≤ (Zeros (Plane f u v (z.1,z.2+a))).card)
    (Layers → ∀ d b u v f, Rect d b u v → BasePlane d b u v f → Deep f u v)) := by
  classical
  intro V E _ _ _ _ t h K ZI BI Cut Long Circ Private Rim Wall Double Zeros Layers Cycle
    Line Rect Plane BasePlane Deep layers d b u v f rect base z e he a ha
  have linear (g : E → K) (w : E → ℤ) (s : K) (p : E)
      (circ : Circ t h g) (cycle : Cycle p w) : Circ t h (Line g w s) := by
    intro x
    have cast : BI t h (fun j => (w j : K)) x = 0 := by
      have heq := congrArg (fun n : ℤ => (n : K)) (cycle.2.2 x)
      simpa only [BI,ZI,Int.cast_sum,Int.cast_sub,Int.cast_ite,Int.cast_zero] using heq
    have add : BI t h (Line g w s) x = BI t h g x + s * BI t h (fun j => (w j : K)) x := by
      dsimp only [BI,Line]
      rw [Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> ring
    rw [add,cast,circ x,mul_zero,add_zero]
  have priv : Private e (Plane f u v z) := by
    refine ⟨linear _ _ _ b (linear _ _ _ d base.1 rect.2.1) rect.2.2.1,?_⟩
    intro j
    have hh := Finset.ext_iff.mp he j
    simpa only [Zeros,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton] using hh
  constructor
  · intro nz
    have eq : Plane f u v (z.1+a,z.2) = Line (Plane f u v z) u a := by
      funext j
      dsimp only [Plane,Line]
      ring
    rw [eq]
    exact Conjectures.FiveFlow.DeepDirectionDeficit V E t h layers d u e _ rect.2.1 priv nz a ha
  · intro nz
    have eq : Plane f u v (z.1,z.2+a) = Line (Plane f u v z) v a := by
      funext j
      dsimp only [Plane,Line]
      ring
    rw [eq]
    exact Conjectures.FiveFlow.DeepDirectionDeficit V E t h layers b v e _ rect.2.2.1 priv nz a ha
