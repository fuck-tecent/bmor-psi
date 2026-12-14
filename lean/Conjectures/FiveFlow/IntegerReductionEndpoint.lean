import Conjectures.FiveFlow.BridgeCutEquivalence
import Conjectures.FiveFlow.PrivateMinimization
import Conjectures.FiveFlow.PrivateFromContraction
import Conjectures.FiveFlow.ResiduePreservingLift

theorem Conjectures.FiveFlow.IntegerReductionEndpoint : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let K : Type := ZMod 5
    let ZI : (E → V) → (E → V) → (E → ℤ) → V → ℤ := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let BI : (E → V) → (E → V) → (E → K) → V → K := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let Cut : (E → V) → (E → V) → Finset V → Finset E := fun t h S => Finset.univ.filter (fun e => ¬(t e ∈ S ↔ h e ∈ S))
    let Closed : (E → V) → (E → V) → Prop := fun t h => ∀ S, (Cut t h S).card ≠ 1
    let Long : (E → V) → (E → V) → Finset E := fun t h => Finset.univ.filter (fun e => t e ≠ h e)
    let IntGood : (E → V) → (E → V) → (E → ℤ) → Prop := fun t h f => (∀ e, 1 ≤ |f e| ∧ |f e| ≤ 4) ∧ ∀ v, ZI t h f v = 0
    let Circ : (E → V) → (E → V) → (E → K) → Prop := fun t h f => ∀ v, BI t h f v = 0
    let Full : (E → V) → (E → V) → Prop := fun t h => ∃ f, Circ t h f ∧ ∀ e, f e ≠ 0
    let Arc : (E → Prop) → (E → Prop) → V → V → Prop := fun p q x y => ∃ e, (p e ∧ t e = x ∧ h e = y) ∨ (q e ∧ h e = x ∧ t e = y)
    let Reach : (E → Prop) → (E → Prop) → V → V → Prop := fun p q => Relation.ReflTransGen (Arc p q)
    let Alt : Prop := ∀ d, Reach (fun e => e ≠ d) (fun e => e ≠ d) (h d) (t d)
    ((∀ p q : E → V, Closed p q → (Long p q).Nonempty → (∀ d ∈ Long p q, ∃ f, Circ p q f ∧ ∀ e, (f e = 0 ↔ e = d)) → Full p q) → (Alt ↔ (∃ r, IntGood t h r)))) := by
  classical
  intro V E _ _ _ _ t h K ZI BI Cut Closed Long IntGood Circ Full Arc Reach Alt hlocal
  have hb : Alt ↔ Closed t h := Conjectures.FiveFlow.BridgeCutEquivalence V E t h
  rw [hb]
  constructor
  · intro hc
    have hall : Full t h := by
      by_contra hfail
      obtain ⟨p, hp, hbad, hne, hmin⟩ :=
        Conjectures.FiveFlow.PrivateMinimization V E t h hc hfail
      apply hbad
      apply hlocal (p ∘ t) (p ∘ h) hp hne
      intro d hd
      exact (Conjectures.FiveFlow.PrivateFromContraction V E (p ∘ t) (p ∘ h) d hd
        (hmin d hd)).resolve_left hbad
    obtain ⟨f, hf, hnz⟩ := hall
    obtain ⟨r, hr, _⟩ := Conjectures.FiveFlow.ResiduePreservingLift V E t h f hf hnz
    exact ⟨r, hr⟩
  · rintro ⟨r, hmag, hcon⟩ S hs
    obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hs
    have hz : (∑ e ∈ Cut t h S, if t e ∈ S then r e else -r e) = 0 := by
      trans ∑ v ∈ S, ZI t h r v
      · unfold ZI Cut
        rw [Finset.sum_comm (s := S), Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro e _
        rw [Finset.sum_sub_distrib]
        by_cases ht : t e ∈ S <;> by_cases hh : h e ∈ S <;> simp [ht, hh]
      · exact Finset.sum_eq_zero fun v _ => hcon v
    have hd0 : r d ≠ 0 := by
      intro h0
      have hge := (hmag d).1
      simp [h0] at hge
    rw [hd, Finset.sum_singleton] at hz
    split_ifs at hz <;> simp [hd0] at hz
