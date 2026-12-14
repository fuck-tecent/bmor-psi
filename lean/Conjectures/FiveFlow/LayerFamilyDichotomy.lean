import Mathlib
import Conjectures.FiveFlow.TwoLayerDuality
import Conjectures.FiveFlow.OneExceptionTransfer
import Conjectures.FiveFlow.TransferDetection
import Conjectures.FiveFlow.WallSize
import Conjectures.FiveFlow.DeepLayerBudget

theorem Conjectures.FiveFlow.LayerFamilyDichotomy : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let K : Type := ZMod 5
    let ZI : (E → V) → (E → V) → (E → ℤ) → V → ℤ := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let BI : (E → V) → (E → V) → (E → K) → V → K := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let Cut : (E → V) → (E → V) → Finset V → Finset E := fun t h S => Finset.univ.filter (fun e => ¬(t e ∈ S ↔ h e ∈ S))
    let Closed : (E → V) → (E → V) → Prop := fun t h => ∀ S, (Cut t h S).card ≠ 1
    let Long : (E → V) → (E → V) → Finset E := fun t h => Finset.univ.filter (fun e => t e ≠ h e)
    let Circ : (E → V) → (E → V) → (E → K) → Prop := fun t h f => ∀ v, BI t h f v = 0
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
    (Screen → ((Tangent ∧ ¬ Layers) ∨ (Layers ∧ ¬ Tangent ∧ 21 ≤ (Long t h).card)))) := by
  classical
  intro V E _ _ _ _ t h K ZI BI Cut Closed Long Circ Arc Reach Path Private AllPrivate Safe Free
    Rim Wall Double Flip Lift Mix Zeros Stuck Ratios Layers Screen ChargeTransfer Tangent screen
  by_cases layers : Layers
  · right
    refine ⟨layers,?_,?_⟩
    · rintro ⟨d,b,ne,long,_,f,g,pf,pg,move⟩
      obtain ⟨a,nz,path⟩ := Conjectures.FiveFlow.TransferDetection V E t h d b f g ne pf pg move
      have hd : d ∈ Long t h := Finset.mem_filter.mpr ⟨Finset.mem_univ _,long⟩
      exact (Conjectures.FiveFlow.TwoLayerDuality V E t h d f a).mp
        (layers d hd f pf a nz) b path
    · obtain ⟨d,hd⟩ := screen.2.1
      obtain ⟨f,pf⟩ := screen.2.2.1 d hd
      have bound : 20 ≤ ((Long t h).erase d).card :=
        Conjectures.FiveFlow.DeepLayerBudget V E t h screen.1 d f pf
          (layers d hd f pf 1 (by decide)) (layers d hd f pf 2 (by decide))
      rw [Finset.card_erase_of_mem hd] at bound
      omega
  · left
    refine ⟨?_,layers⟩
    by_contra no
    apply layers
    intro d hd f pf a nz
    apply (Conjectures.FiveFlow.TwoLayerDuality V E t h d f a).mpr
    intro b path
    obtain ⟨g,pg,move,ne,long⟩ := Conjectures.FiveFlow.OneExceptionTransfer
      V E t h d f a b pf nz (screen.2.2.2.1 d hd f pf a nz) path
    exact no ⟨d,b,ne.symm,(Finset.mem_filter.mp hd).2,long,f,g,pf,pg,move⟩
