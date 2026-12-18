import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card

theorem Conjectures.PerfectFactorsSixtyFour.FailedShiftOccupancy : (by
    classical
    exact ∀ (p : ℕ) [NeZero p] (V : Type) [Fintype V]
      (T : ZMod p → Equiv.Perm V) (f : V → V) (S : Finset (ZMod p)),
      let row := fun (a : ZMod p) (v : V) => T a (f ((T a).symm v))
      let joined := fun g h : V → V => ∀ c : V → Bool,
        (∀ v, c (g v) = c v) → (∀ v, c (h v) = c v) → ∀ u v, c u = c v
      (∀ v, T 0 v = v) →
      (∀ a b v, T (a + b) v = T a (T b v)) →
      Function.Involutive f → (∀ v, f v ≠ v) →
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → joined (row a) (row b)) →
        ∀ d : ZMod p, d ≠ 0 → ¬ joined f (row d) →
          Disjoint S (S.image (fun a => a + d)) ∧ 2 * S.card ≤ p) := by
  classical
  intro p _ V _ T f S
  dsimp only
  intro _hT0 hTadd _hf_inv _hf_ne hS d hd hnj
  let row : ZMod p → V → V := fun a v => T a (f ((T a).symm v))
  let joined : (V → V) → (V → V) → Prop := fun g h =>
    ∀ c : V → Bool, (∀ v, c (g v) = c v) → (∀ v, c (h v) = c v) → ∀ u v, c u = c v
  have hT_symm_add : ∀ a b v, (T (a + b)).symm v = (T b).symm ((T a).symm v) := by
    intro a b v
    apply (T (a + b)).injective
    rw [Equiv.apply_symm_apply, hTadd, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hnot_joined_shift : ∀ a : ZMod p, ¬ joined (row a) (row (a + d)) := by
    intro a hj
    apply hnj
    intro c hc_f hc_d u v
    let c' : V → Bool := fun x => c ((T a).symm x)
    have hc'_a : ∀ x, c' (row a x) = c' x := by
      intro x
      dsimp only [c', row]
      rw [Equiv.symm_apply_apply]
      exact hc_f ((T a).symm x)
    have hc'_ad : ∀ x, c' (row (a + d) x) = c' x := by
      intro x
      dsimp only [c', row]
      rw [hTadd, Equiv.symm_apply_apply, hT_symm_add]
      exact hc_d ((T a).symm x)
    have hEq := hj c' hc'_a hc'_ad (T a u) (T a v)
    dsimp only [c'] at hEq
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hEq
    exact hEq
  have hdisj : Disjoint S (S.image (fun a => a + d)) := by
    rw [Finset.disjoint_right]
    intro x hx_img hx_S
    rcases Finset.mem_image.mp hx_img with ⟨a, ha_S, rfl⟩
    have hne : a ≠ a + d := by
      intro heq
      have : (0 : ZMod p) = d := by
        have h0 := congrArg (fun z => z - a) heq
        simpa using h0
      exact hd this.symm
    exact hnot_joined_shift a (hS a ha_S (a + d) hx_S hne)
  refine ⟨hdisj, ?_⟩
  have himg_card : (S.image (fun a => a + d)).card = S.card :=
    Finset.card_image_of_injective S (fun _ _ h => add_right_cancel h)
  have hunion_le : (S ∪ S.image (fun a => a + d)).card ≤ p := by
    calc (S ∪ S.image (fun a => a + d)).card
        ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_le_univ _
      _ = Fintype.card (ZMod p) := Finset.card_univ
      _ = p := ZMod.card p
  rw [Finset.card_union_of_disjoint hdisj, himg_card] at hunion_le
  omega
