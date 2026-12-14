import Mathlib.Data.Finset.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.Ogp11Hardy : (by
  classical
  exact
    let N := fun (A : ℕ → Prop) (S : Finset ℕ) => ((S.filter A).card : ℝ)
    let p := fun A (S : Finset ℕ) => N A S / S.card
    let ok := fun A (P C D : Finset ℕ) =>
      Disjoint P C ∧ C.Nonempty ∧ D.Nonempty ∧ ∃ L U : ℝ, L ≤ N A (P ∪ C) ∧ N A D ≤ U ∧
        |p A C - p A D| < L/C.card - U/D.card
    ∀ (A : ℕ → Prop) (P C D : Finset ℕ) (K M W r u v : ℝ),
    Disjoint P C → D.Nonempty → 0 < K → 0 < M → 0 < W →
    ((P ∪ C).card : ℝ) = (K+1)*W → (C.card : ℝ) = K*W → N A P = r*M →
    |N A (P ∪ C)-(K+1)*M| ≤ u*(K+1)*M → |p A D - M/W| ≤ v*(M/W) →
    let e := u*(K+1)/K+v
    let d := |p A C-p A D|
    (|1-r|/K-e)*(M/W) ≤ d ∧ |r-1| ≤ K*(d/(M/W)+e)) := by
  classical
  intro N p _ A P C D K M W r u v hPC _ hK hM hW _ hC hP hU hV e d
  have hKW := mul_pos hK hW
  have hMW := div_pos hM hW
  have hsum : N A (P ∪ C) = r*M + N A C := by
    rw [← hP]
    dsimp only [N]
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter hPC), Nat.cast_add]
  have hcount : p A C * (K*W) = N A C := by
    change N A C / C.card * (K*W) = N A C
    rw [hC, div_mul_cancel₀ _ hKW.ne']
  have hdecomp : (1-r)*M =
      (K*W)*(p A C - p A D) + (K*W)*(p A D - M/W) -
        (N A (P ∪ C) - (K+1)*M) := by
    rw [hsum, ← hcount]
    field_simp
    ring
  have hbound : |1-r| * M ≤ K*W*d + K*W*(v*(M/W)) + u*(K+1)*M := by
    calc
      |1-r| * M = |(1-r)*M| := by rw [abs_mul, abs_of_pos hM]
      _ ≤ |(K*W)*(p A C - p A D) + (K*W)*(p A D - M/W)| +
          |N A (P ∪ C) - (K+1)*M| := by
        rw [hdecomp, sub_eq_add_neg]
        exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
      _ ≤ _ := by
        refine add_le_add ((abs_add_le _ _).trans ?_) hU
        simp only [abs_mul (K*W), abs_of_pos hKW]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hV hKW.le)
  have h : |1-r| / K ≤ d/(M/W) + e := by
    apply (div_le_iff₀ hK).mpr
    apply (mul_le_mul_iff_left₀ hM).mp
    refine hbound.trans_eq ?_
    dsimp only [e]
    field_simp
    ring
  constructor
  · exact (le_div_iff₀ hMW).mp (sub_le_iff_le_add.mpr h)
  · rw [abs_sub_comm, mul_comm K]
    exact (div_le_iff₀ hK).mp h
