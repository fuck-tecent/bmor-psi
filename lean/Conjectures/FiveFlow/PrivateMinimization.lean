import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

theorem Conjectures.FiveFlow.PrivateMinimization : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let K : Type := ZMod 5
    let BI : (E → V) → (E → V) → (E → K) → V → K := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let Cut : (E → V) → (E → V) → Finset V → Finset E := fun t h S => Finset.univ.filter (fun e => ¬(t e ∈ S ↔ h e ∈ S))
    let Closed : (E → V) → (E → V) → Prop := fun t h => ∀ S, (Cut t h S).card ≠ 1
    let Long : (E → V) → (E → V) → Finset E := fun t h => Finset.univ.filter (fun e => t e ≠ h e)
    let Circ : (E → V) → (E → V) → (E → K) → Prop := fun t h f => ∀ v, BI t h f v = 0
    let Full : (E → V) → (E → V) → Prop := fun t h => ∃ f, Circ t h f ∧ ∀ e, f e ≠ 0
    let FoldOf : (V → V) → E → V → V := fun p d x => if x = p (h d) then p (t d) else x
    (Closed t h → ¬ Full t h → ∃ (p : V → V), Closed (p ∘ t) (p ∘ h) ∧ ¬ Full (p ∘ t) (p ∘ h) ∧ (Long (p ∘ t) (p ∘ h)).Nonempty ∧ ∀ d ∈ Long (p ∘ t) (p ∘ h), Full (FoldOf p d ∘ (p ∘ t)) (FoldOf p d ∘ (p ∘ h)))) := by
  classical
  intro V E _ _ _ _ t h K BI Cut Closed Long Circ Full FoldOf hc hf
  let P := fun n : ℕ => ∃ p : V → V, Closed (p ∘ t) (p ∘ h) ∧
    ¬ Full (p ∘ t) (p ∘ h) ∧ (Long (p ∘ t) (p ∘ h)).card = n
  have hex : ∃ n, P n := ⟨_, id, hc, hf, rfl⟩
  obtain ⟨p, hp, hbad, hcard⟩ := Nat.find_spec hex
  refine ⟨p, hp, hbad, ?_, ?_⟩
  · by_contra hempty
    have hloops (e : E) : (p ∘ t) e = (p ∘ h) e := by
      by_contra hn
      exact hempty ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩⟩
    apply hbad
    refine ⟨fun _ => 1, ?_, fun _ => (by decide : (1 : ZMod 5) ≠ 0)⟩
    intro x
    unfold BI
    exact Finset.sum_eq_zero fun e _ => by rw [hloops e, sub_self]
  · intro d hd
    by_contra hn
    let q := FoldOf p d ∘ p
    have hq : Closed (q ∘ t) (q ∘ h) := by
      intro S
      let T := Finset.univ.filter (fun x => FoldOf p d x ∈ S)
      have heq : Cut (q ∘ t) (q ∘ h) S = Cut (p ∘ t) (p ∘ h) T := by
        ext e
        simp [Cut, q, T]
      rw [heq]
      exact hp T
    have hm := Nat.find_min' hex (show P (Long (q ∘ t) (q ∘ h)).card from ⟨q, hq, hn, rfl⟩)
    rw [← hcard] at hm
    apply (not_lt_of_ge hm)
    apply Finset.card_lt_card
    constructor
    · intro e he
      have hne := (Finset.mem_filter.mp he).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun eq => hne (congrArg (FoldOf p d) eq)⟩
    · intro hsub
      have hne := (Finset.mem_filter.mp (hsub hd)).2
      exact hne (by simp [q, FoldOf])
