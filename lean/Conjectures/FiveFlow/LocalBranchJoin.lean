import Mathlib
import Conjectures.FiveFlow.PrivateTwoCut
import Conjectures.FiveFlow.ParallelRepair
import Conjectures.FiveFlow.SafePathRepair
import Conjectures.FiveFlow.PrivateRatioDeficit
import Conjectures.FiveFlow.WallSize
import Conjectures.FiveFlow.ReachableWall
import Conjectures.FiveFlow.NestedLabelBudget
import Conjectures.FiveFlow.TwoLayerDuality
import Conjectures.FiveFlow.OneExceptionTransfer
import Conjectures.FiveFlow.LineCollisionMass
import Conjectures.FiveFlow.PlaneCollisionMass

theorem Conjectures.FiveFlow.LocalBranchJoin : (by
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
    let Path : (E → Prop) → (E → Prop) → V → V → (E → ℤ) → Prop := fun p q x y w => (∀ e, w e = 0 ∨ (w e = 1 ∧ p e) ∨ (w e = -1 ∧ q e)) ∧ ∀ v, ZI t h w v = (if x = v then 1 else 0) - (if y = v then 1 else 0)
    let Private : E → (E → K) → Prop := fun d f => Circ t h f ∧ ∀ e, (f e = 0 ↔ e = d)
    let AllPrivate : Prop := ∀ d ∈ Long t h, ∃ f, Private d f
    let Safe : E → (E → K) → K → E → Prop := fun d f a e => e ≠ d ∧ f e + a ≠ 0
    let Free : E → (E → K) → K → V → V → Prop := fun d f a => Reach (Safe d f a) (Safe d f (-a))
    let Rim : E → Finset V → Finset E := fun d S => (Cut t h S).erase d
    let Wall : E → (E → K) → K → Finset V → Prop := fun d f a S => h d ∈ S ∧ t d ∉ S ∧ ∀ e ∈ Rim d S, (if t e ∈ S then f e else -f e) = -a
    let Double : E → (E → K) → K → Prop := fun d f a => ∃ S T, S ⊆ T ∧ Wall d f a S ∧ Wall d f a T ∧ Disjoint (Rim d S) (Rim d T)
    let Flip : E → (E → ℤ) → (E → K) := fun d w e => (w e : K) + if e = d then 1 else 0
    let Lift : E → (E → K) → K → (E → ℤ) → (E → K) := fun d f a w e => f e + a * Flip d w e
    let Mix : (E → K) → (E → K) → K → (E → K) := fun f g a e => f e + a * g e
    let Zeros : (E → K) → Finset E := fun f => Finset.univ.filter (fun e => f e = 0)
    let Stuck : Prop := ∀ d ∈ Long t h, ∀ f, Private d f → ∀ a : K, a ≠ 0 → ¬ Free d f a (h d) (t d)
    let Ratios : Prop := ∀ d b, d ≠ b → ∀ f g, Private d f → Private b g → ∀ a : K, a ≠ 0 → (Zeros (Mix f g a)).Nonempty
    let Layers : Prop := ∀ d ∈ Long t h, ∀ f, Private d f → ∀ a : K, a ≠ 0 → Double d f a
    let Screen : Prop := Closed t h ∧ (Long t h).Nonempty ∧ AllPrivate ∧ Stuck ∧ Ratios
    let ChargeTransfer : E → E → (E → K) → (E → K) → Prop := fun d b f g => ∃ a : K, a ≠ 0 ∧ ∃ w, Path (fun e => e ≠ d) (fun e => e ≠ d) (h d) (t d) w ∧ Lift d f a w = g ∧ w b ≠ 0
    let Tangent : Prop := ∃ d b, d ≠ b ∧ t d ≠ h d ∧ t b ≠ h b ∧ ∃ f g, Private d f ∧ Private b g ∧ ChargeTransfer d b f g
    let Cycle : E → (E → ℤ) → Prop := fun d u => u d = 1 ∧ (∀ e, |u e| ≤ 1 ∧ (t e = h e → u e = 0)) ∧ ∀ x, ZI t h u x = 0
    let Line : (E → K) → (E → ℤ) → K → (E → K) := fun f u a e => f e + a * (u e : K)
    let Motion : E → (E → ℤ) → Prop := fun d u => Cycle d u ∧ ∃ b, b ≠ d ∧ ∃ f a, Private d f ∧ a ≠ 0 ∧ Private b (Line f u a)
    let Rich : (E → K) → (E → ℤ) → Prop := fun f u => ∀ a, (Zeros (Line f u a)).card ≠ 1
    let Rect : E → E → (E → ℤ) → (E → ℤ) → Prop := fun d b u v => d ≠ b ∧ Cycle d u ∧ Cycle b v ∧ u b = 0 ∧ v d = 0
    let Plane : (E → K) → (E → ℤ) → (E → ℤ) → K × K → (E → K) := fun f u v z => Line (Line f u z.1) v z.2
    let BaseLine : E → (E → ℤ) → (E → K) → Prop := fun d u f => Circ t h f ∧ f d = 0 ∧ ∀ e, u e = 0 → f e ≠ 0
    let BasePlane : E → E → (E → ℤ) → (E → ℤ) → (E → K) → Prop := fun d b u v f => Circ t h f ∧ f d = 0 ∧ f b = 0 ∧ ∀ e, u e = 0 → v e = 0 → f e ≠ 0
    let Deep : (E → K) → (E → ℤ) → (E → ℤ) → Prop := fun f u v => ∀ z e, Zeros (Plane f u v z) = {e} → ∀ a : K, a ≠ 0 → (u e ≠ 0 → 2 ≤ (Zeros (Plane f u v (z.1+a,z.2))).card) ∧ (v e ≠ 0 → 2 ≤ (Zeros (Plane f u v (z.1,z.2+a))).card)
    let Width : (E → ℤ) → ℕ := fun u => (Finset.univ.filter (fun e => u e ≠ 0)).card
    let Area : (E → ℤ) → (E → ℤ) → ℕ := fun u v => (Finset.univ.filter (fun e => u e ≠ 0 ∨ v e ≠ 0)).card
    let ExcessLine : (E → K) → (E → ℤ) → ℕ := fun f u => ∑ a : K, ((Zeros (Line f u a)).card - 1)
    let ExcessPlane : (E → K) → (E → ℤ) → (E → ℤ) → ℕ := fun f u v => ∑ z : K × K, ((Zeros (Plane f u v z)).card - 1)
    let SparseLine : Prop := ∃ d u f, Motion d u ∧ BaseLine d u f ∧ Rich f u ∧ Width u < ExcessLine f u + 5
    let SparsePlane : Prop := ∃ d b u v f, Rect d b u v ∧ BasePlane d b u v f ∧ Deep f u v ∧ 5 * Area u v < ExcessPlane f u v + 25
    let Caps : Prop := ∀ d ∈ Long t h, ∀ f, Private d f → ∀ a : K, a ≠ 0 → ∀ S T, Wall d f a S → Wall d f (-a) T → S ⊆ T → 15 ≤ ((Long t h).erase d).card
    let IsolatedRatios : Prop := ∀ d b, d ≠ b → ∀ f g, Private d f → Private b g → 10 ≤ Fintype.card E + ((Finset.univ.erase (0 : K)).filter (fun a => (Zeros (Mix f g a)).card = 1)).card
    let Thin : Prop := (∀ S, (Cut t h S).card ≠ 2) ∧ ∀ d ∈ Long t h, ∀ b, d ≠ b → ¬ ((t d = t b ∧ h d = h b) ∨ (t d = h b ∧ h d = t b))
    (Closed t h → (Long t h).Nonempty → AllPrivate → ((Screen ∧ Thin ∧ Caps ∧ IsolatedRatios) → (Tangent → SparseLine) ∧ (Layers → SparsePlane)) → Full t h)) := by
  classical
  intro V E _ _ _ _ t h K ZI BI Cut Closed Long Circ Full Arc Reach Path Private AllPrivate Safe
    Free Rim Wall Double Flip Lift Mix Zeros Stuck Ratios Layers Screen ChargeTransfer Tangent Cycle
    Line Motion Rich Rect Plane BaseLine BasePlane Deep Width Area ExcessLine ExcessPlane SparseLine
    SparsePlane Caps IsolatedRatios Thin closed someEdge allp certificates
  by_contra no
  have stuck : Stuck := by
    intro d _ f pf a ha safe
    exact no (Conjectures.FiveFlow.SafePathRepair V E t h d f a pf ha safe)
  obtain ⟨ratios,isolated⟩ := Conjectures.FiveFlow.PrivateRatioDeficit V E t h no
  have thin : Thin := by
    refine ⟨Conjectures.FiveFlow.PrivateTwoCut V E t h allp,?_⟩
    intro d hd b ne parallel
    obtain ⟨f,pf⟩ := allp d hd
    exact no (Conjectures.FiveFlow.ParallelRepair V E t h d b ne parallel f pf)
  have screen : Screen := ⟨closed,someEdge,allp,stuck,ratios⟩
  have caps := Conjectures.FiveFlow.NestedLabelBudget V E t h closed stuck
  obtain ⟨lineCert,planeCert⟩ := certificates ⟨screen,thin,caps,isolated⟩
  have branches : Tangent ∨ Layers := by
    by_cases tan : Tangent
    · exact Or.inl tan
    right
    intro d hd f pf a nz
    apply (Conjectures.FiveFlow.TwoLayerDuality V E t h d f a).mpr
    intro b path
    obtain ⟨g,pg,move,ne,long⟩ := Conjectures.FiveFlow.OneExceptionTransfer
      V E t h d f a b pf nz (screen.2.2.2.1 d hd f pf a nz) path
    exact tan ⟨d,b,ne.symm,(Finset.mem_filter.mp hd).2,long,f,g,pf,pg,move⟩
  let Bad := fun (g : E → K) (w : E → ℤ) =>
    Finset.univ.filter (fun a => (Zeros (Line g w a)).Nonempty)
  have sizeLine : (Finset.univ : Finset K).card = 5 := by
    rw [Finset.card_univ]
    exact ZMod.card 5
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
  let Covered := fun (g : E → K) (u v : E → ℤ) =>
    Finset.univ.filter (fun z => (Zeros (Plane g u v z)).Nonempty)
  have sizePlane : (Finset.univ : Finset (K × K)).card = 25 := by
    rw [Finset.card_univ,Fintype.card_prod]
    change Fintype.card (ZMod 5) * Fintype.card (ZMod 5) = 25
    rw [ZMod.card]
  apply no
  rcases branches with tan|layers
  · obtain ⟨d,u,f,m,base,_,lt⟩ := lineCert tan
    have mass : Width u = ExcessLine f u + (Bad f u).card :=
      (Conjectures.FiveFlow.LineCollisionMass V E t h d u f m.1 base).1
    obtain ⟨s,_,good⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show (Bad f u).card < (Finset.univ : Finset K).card by omega)
    refine ⟨_,linear f u s d base.1 m.1,?_⟩
    intro i hz
    exact good (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩⟩⟩)
  · obtain ⟨d,b,u,v,f,rect,base,_,lt⟩ := planeCert layers
    have mass : 5 * Area u v = ExcessPlane f u v + (Covered f u v).card :=
      Conjectures.FiveFlow.PlaneCollisionMass V E t h d b u v f rect base
    obtain ⟨z,_,good⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show (Covered f u v).card < (Finset.univ : Finset (K × K)).card by omega)
    refine ⟨Plane f u v z,linear _ _ _ b (linear _ _ _ d base.1 rect.2.1) rect.2.2.1,?_⟩
    intro i hz
    exact good (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩⟩⟩)
