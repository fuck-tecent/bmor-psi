import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

theorem Conjectures.FiveFlow.PrivateTwoCut : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let K : Type := ZMod 5
    let BI : (E → V) → (E → V) → (E → K) → V → K := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let Cut : (E → V) → (E → V) → Finset V → Finset E := fun t h S => Finset.univ.filter (fun e => ¬(t e ∈ S ↔ h e ∈ S))
    let Long : (E → V) → (E → V) → Finset E := fun t h => Finset.univ.filter (fun e => t e ≠ h e)
    let Circ : (E → V) → (E → V) → (E → K) → Prop := fun t h f => ∀ v, BI t h f v = 0
    let Private : E → (E → K) → Prop := fun d f => Circ t h f ∧ ∀ e, (f e = 0 ↔ e = d)
    let AllPrivate : Prop := ∀ d ∈ Long t h, ∃ f, Private d f
    (AllPrivate → ∀ S, (Cut t h S).card ≠ 2)) := by
  classical
  intro V E _ _ _ _ t h K BI Cut Long Circ Private AllPrivate hall S hc
  obtain ⟨d, b, hdb, hcut⟩ := Finset.card_eq_two.mp hc
  have hd : d ∈ Cut t h S := by rw [hcut]; simp
  have hlong : d ∈ Long t h := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun he => ?_⟩
    exact (Finset.mem_filter.mp hd).2 (by rw [he])
  obtain ⟨f, hf, hzero⟩ := hall d hlong
  have hz : (∑ e ∈ Cut t h S, if t e ∈ S then f e else -f e) = 0 := by
    trans ∑ v ∈ S, BI t h f v
    · unfold BI Cut
      rw [Finset.sum_comm (s := S), Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.sum_sub_distrib]
      by_cases ht : t e ∈ S <;> by_cases hh : h e ∈ S <;> simp [ht, hh]
    · exact Finset.sum_eq_zero fun v _ => hf v
  have hd0 : f d = 0 := (hzero d).mpr rfl
  have hb : f b ≠ 0 := fun h0 => hdb ((hzero b).mp h0).symm
  rw [hcut, Finset.sum_insert (by simpa using hdb), Finset.sum_singleton] at hz
  by_cases ht : t b ∈ S <;> simp [ht, hd0, hb] at hz
