import Mathlib
import Conjectures.FiveFlow.PlaneCollisionMass
import Conjectures.FiveFlow.IndependentPivots
import Conjectures.FiveFlow.DeepDirectionDeficit

private theorem FFLayer.depth : (by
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

theorem Conjectures.FiveFlow.LayeredPlaneCriterion : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let K : Type := ZMod 5
    let ZI : (E → V) → (E → V) → (E → ℤ) → V → ℤ := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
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
    let Double : E → (E → K) → K → Prop := fun d f a => ∃ S T, S ⊆ T ∧ Wall d f a S ∧ Wall d f a T ∧ Disjoint (Rim d S) (Rim d T)
    let Mix : (E → K) → (E → K) → K → (E → K) := fun f g a e => f e + a * g e
    let Zeros : (E → K) → Finset E := fun f => Finset.univ.filter (fun e => f e = 0)
    let Stuck : Prop := ∀ d ∈ Long t h, ∀ f, Private d f → ∀ a : K, a ≠ 0 → ¬ Free d f a (h d) (t d)
    let Ratios : Prop := ∀ d b, d ≠ b → ∀ f g, Private d f → Private b g → ∀ a : K, a ≠ 0 → (Zeros (Mix f g a)).Nonempty
    let Layers : Prop := ∀ d ∈ Long t h, ∀ f, Private d f → ∀ a : K, a ≠ 0 → Double d f a
    let Screen : Prop := Closed t h ∧ (Long t h).Nonempty ∧ AllPrivate ∧ Stuck ∧ Ratios
    let Cycle : E → (E → ℤ) → Prop := fun d u => u d = 1 ∧ (∀ e, |u e| ≤ 1 ∧ (t e = h e → u e = 0)) ∧ ∀ x, ZI t h u x = 0
    let Line : (E → K) → (E → ℤ) → K → (E → K) := fun f u a e => f e + a * (u e : K)
    let Rect : E → E → (E → ℤ) → (E → ℤ) → Prop := fun d b u v => d ≠ b ∧ Cycle d u ∧ Cycle b v ∧ u b = 0 ∧ v d = 0
    let Plane : (E → K) → (E → ℤ) → (E → ℤ) → K × K → (E → K) := fun f u v z => Line (Line f u z.1) v z.2
    let BasePlane : E → E → (E → ℤ) → (E → ℤ) → (E → K) → Prop := fun d b u v f => Circ t h f ∧ f d = 0 ∧ f b = 0 ∧ ∀ e, u e = 0 → v e = 0 → f e ≠ 0
    let Deep : (E → K) → (E → ℤ) → (E → ℤ) → Prop := fun f u v => ∀ z e, Zeros (Plane f u v z) = {e} → ∀ a : K, a ≠ 0 → (u e ≠ 0 → 2 ≤ (Zeros (Plane f u v (z.1+a,z.2))).card) ∧ (v e ≠ 0 → 2 ≤ (Zeros (Plane f u v (z.1,z.2+a))).card)
    let Area : (E → ℤ) → (E → ℤ) → ℕ := fun u v => (Finset.univ.filter (fun e => u e ≠ 0 ∨ v e ≠ 0)).card
    let ExcessPlane : (E → K) → (E → ℤ) → (E → ℤ) → ℕ := fun f u v => ∑ z : K × K, ((Zeros (Plane f u v z)).card - 1)
    let SparsePlane : Prop := ∃ d b u v f, Rect d b u v ∧ BasePlane d b u v f ∧ Deep f u v ∧ 5 * Area u v < ExcessPlane f u v + 25
    let Thin : Prop := (∀ S, (Cut t h S).card ≠ 2) ∧ ∀ d ∈ Long t h, ∀ b, d ≠ b → ¬ ((t d = t b ∧ h d = h b) ∨ (t d = h b ∧ h d = t b))
    (Screen → Thin → Layers → (Full t h ↔ SparsePlane))) := by
  classical
  intro V E _ _ _ _ t h K ZI BI Cut Closed Long Circ Full Arc Reach Private AllPrivate Safe
    Free Rim Wall Double Mix Zeros Stuck Ratios Layers Screen Cycle Line Rect Plane BasePlane
    Deep Area ExcessPlane SparsePlane Thin screen thin layers
  let Covered := fun (g : E → K) (u v : E → ℤ) =>
    Finset.univ.filter (fun z => (Zeros (Plane g u v z)).Nonempty)
  have size : (Finset.univ : Finset (K × K)).card = 25 := by
    rw [Finset.card_univ,Fintype.card_prod]
    change Fintype.card (ZMod 5) * Fintype.card (ZMod 5) = 25
    rw [ZMod.card]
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
  constructor
  · rintro ⟨f,circ,full⟩
    obtain ⟨d,hd⟩ := screen.2.1
    have nd : t d ≠ h d := (Finset.mem_filter.mp hd).2
    have other : ∃ b, d ≠ b ∧ t b ≠ h b := by
      by_contra hn
      apply screen.1 {t d}
      apply Finset.card_eq_one.mpr
      refine ⟨d,Finset.ext fun j => ?_⟩
      simp only [Cut,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      constructor
      · intro hj
        by_contra ne
        exact hn ⟨j,Ne.symm ne,fun eq => hj (by rw [eq])⟩
      · rintro rfl
        exact fun eq => nd (eq.mp rfl).symm
    obtain ⟨b,db,nb⟩ := other
    obtain ⟨u,cu,ub⟩ := Conjectures.FiveFlow.IndependentPivots V E t h screen.1 thin.1 d b db nd
    obtain ⟨v,cv,vd⟩ := Conjectures.FiveFlow.IndependentPivots V E t h screen.1 thin.1 b d db.symm nb
    have rect : Rect d b u v := ⟨db,cu,cv,ub,vd⟩
    let g := Plane f u v (-f d,-f b)
    have base : BasePlane d b u v g := by
      refine ⟨linear _ _ _ b (linear _ _ _ d circ cu) cv,?_,?_,?_⟩
      · simp [g,Plane,Line,cu.1,vd]
      · simp [g,Plane,Line,cv.1,ub]
      · intro e hu hv
        simpa [g,Plane,Line,hu,hv] using full e
    have missing : (f d,f b) ∉ Covered g u v := by
      intro hm
      obtain ⟨e,he⟩ := (Finset.mem_filter.mp hm).2
      have zero : Plane g u v (f d,f b) e = 0 := (Finset.mem_filter.mp he).2
      apply full e
      rw [← zero]
      dsimp only [Plane,Line,g]
      ring
    have few : (Covered g u v).card < 25 := by
      rw [← size]
      exact Finset.card_lt_card ⟨Finset.subset_univ _,fun sub => missing (sub (Finset.mem_univ _))⟩
    refine ⟨d,b,u,v,g,rect,base,FFLayer.depth V E t h layers d b u v g rect base,?_⟩
    have mass : 5 * Area u v = ExcessPlane g u v + (Covered g u v).card :=
      Conjectures.FiveFlow.PlaneCollisionMass V E t h d b u v g rect base
    omega
  · rintro ⟨d,b,u,v,f,rect,base,_,lt⟩
    have mass : 5 * Area u v = ExcessPlane f u v + (Covered f u v).card :=
      Conjectures.FiveFlow.PlaneCollisionMass V E t h d b u v f rect base
    obtain ⟨z,_,good⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show (Covered f u v).card < (Finset.univ : Finset (K × K)).card by omega)
    refine ⟨Plane f u v z,linear _ _ _ b (linear _ _ _ d base.1 rect.2.1) rect.2.2.1,?_⟩
    intro i hz
    exact good (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩⟩⟩)
