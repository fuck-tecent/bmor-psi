import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

theorem Conjectures.FiveFlow.BlockedPassage : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let K : Type := ZMod 5
    let ZI : (E → V) → (E → V) → (E → ℤ) → V → ℤ := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let Cut : (E → V) → (E → V) → Finset V → Finset E := fun t h S => Finset.univ.filter (fun e => ¬(t e ∈ S ↔ h e ∈ S))
    let Path : (E → Prop) → (E → Prop) → V → V → (E → ℤ) → Prop := fun p q x y w => (∀ e, w e = 0 ∨ (w e = 1 ∧ p e) ∨ (w e = -1 ∧ q e)) ∧ ∀ v, ZI t h w v = (if x = v then 1 else 0) - (if y = v then 1 else 0)
    let Rim : E → Finset V → Finset E := fun d S => (Cut t h S).erase d
    let Wall : E → (E → K) → K → Finset V → Prop := fun d f a S => h d ∈ S ∧ t d ∉ S ∧ ∀ e ∈ Rim d S, (if t e ∈ S then f e else -f e) = -a
    let Flip : E → (E → ℤ) → (E → K) := fun d w e => (w e : K) + if e = d then 1 else 0
    let Lift : E → (E → K) → K → (E → ℤ) → (E → K) := fun d f a w e => f e + a * Flip d w e
    (∀ d f a S w, Wall d f a S → Path (fun e => e ≠ d) (fun e => e ≠ d) (h d) (t d) w → ∃ e ∈ Rim d S, w e ≠ 0 ∧ Lift d f a w e = 0)) := by
  intro V E _ _ _ _ t h K ZI Cut Path Rim Wall Flip Lift d f a S w wall path
  let edge : E → ℤ := fun e =>
    (if t e ∈ S then w e else 0) - (if h e ∈ S then w e else 0)
  have mass : ∑ e, edge e = 1 := by
    calc
      ∑ e, edge e = ∑ v ∈ S, ZI t h w v := by
        unfold ZI
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro e _
        rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
      _ = 1 := by
        simp_rw [path.2]
        rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq,
          ite_eq_left wall.1, ite_eq_right wall.2.1, sub_zero]
  have existspos : ∃ e, 0 < edge e := by
    by_contra hno
    have hv : ∑ e, edge e ≤ 0 := Finset.sum_nonpos
      (fun e _ => le_of_not_gt (fun he => hno ⟨e,he⟩))
    rw [mass] at hv
    exact (by decide : ¬ (1:ℤ) ≤ 0) hv
  obtain ⟨e, he⟩ := existspos
  unfold edge at he
  have hne : e ≠ d := by
    rcases path.1 e with hz | hp | hn
    · simp [hz] at he
    · exact hp.2
    · exact hn.2
  have hout : ¬ (t e ∈ S ↔ h e ∈ S) := by
    intro hi
    by_cases ht : t e ∈ S
    · simp [ht, hi.mp ht] at he
    · have hh := mt hi.mpr ht
      simp [ht, hh] at he
  have hr : e ∈ Rim d S :=
    Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hout⟩⟩
  refine ⟨e, hr, fun hz => ?_, ?_⟩
  · simp [hz] at he
  · have hw := wall.2.2 e hr
    unfold Lift Flip
    by_cases ht : t e ∈ S
    · have hh : h e ∉ S := fun hv => hout (iff_of_true ht hv)
      rw [ite_eq_left ht] at hw
      rcases path.1 e with hz | hp | hn
      · simp [hz] at he
      · simp [hne, hw, hp.1]
      · simp [ht, hh, hn.1] at he
    · have hh : h e ∈ S := by
        by_contra nh
        exact hout (iff_of_false ht nh)
      rw [ite_eq_right ht] at hw
      rcases path.1 e with hz | hp | hn
      · simp [hz] at he
      · simp [ht, hh, hp.1] at he
      · simp [hne, neg_inj.mp hw, hn.1]
