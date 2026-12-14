import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.APPeriodFold
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.APPeriodRam

/-!
Complete progression means of the normalised Selberg square and its translates.
The units assumption permits the same folded coefficients in the two factors.
-/

noncomputable section
namespace Five.AP
open GBLin.ShiftDisp GBLin.ShiftSel GBLin.Fiber Finset

private theorem periods {M R T : ℕ} (hR : 2 ≤ R)
    (hp : ∀ d ∈ Icc 1 (R^2), d*M ∣ T) :
    M ∣ T ∧ ∀ q ∈ modes M R, q ∣ T ∧ q.Coprime M := by
  have h : 1 ≤ R^2 := Nat.one_le_pow 2 R (by omega)
  refine ⟨by simpa using hp 1 (mem_Icc.mpr ⟨le_rfl, h⟩), ?_⟩
  intro q hq
  obtain ⟨h,_,hc⟩ := mem_filter.mp hq
  exact ⟨(dvd_mul_right q M).trans (hp q h),hc⟩

private theorem abs_coprime {M : ℕ} (z : ℤ) (hz : IsUnit (z : ZMod M)) :
    z.natAbs.Coprime M := by
  rw [← ZMod.isUnit_iff_coprime]
  rcases le_total 0 z with h|h
  · simpa [← Int.cast_natCast (R := ZMod M) z.natAbs, Int.natCast_natAbs,
      abs_of_nonneg h] using hz
  · rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonpos h, Int.cast_neg]
    exact hz.neg

theorem period_mean {u : ℝ → ℝ} {M s R T : ℕ} (hM : Squarefree M)
    (h0 : ∀ x : ℝ, 1 ≤ x → u x = 0) (hR : 2 ≤ R) (hG : 1 ≤ G u R 2)
    (hT : 1 ≤ T) (hp : ∀ d ∈ Icc 1 (R^2), d*M ∣ T) (hs : s.Coprime M) :
    (M:ℝ) * normW M * ((∑ j ∈ range T, if (j:ZMod M) = s then F u R j else 0) / T) =
      folded u M R 1 := by
  obtain ⟨ht,hq⟩ := periods hR hp
  have h1 : 1 ∈ modes M R := by rw [modes_eq hR]; exact mem_insert_self _ _
  have eq := class_mean (s := s) hT (Nat.pos_of_ne_zero hM.ne_zero) ht
    (modes M R) (folded u M R) hq h1
  rw [← eq, mul_assoc, ← mul_div_assoc, mul_sum]
  refine congrArg ((M:ℝ) * ·) (congrArg (· / (T:ℝ)) (sum_congr rfl fun j _ => ?_))
  split
  · rename_i hj
    have hc : j.Coprime M := by rw [← ZMod.isUnit_iff_coprime, hj, ZMod.isUnit_iff_coprime]; exact hs
    simpa only [Int.natAbs_natCast] using
      folded_expand hM h0 hR hG (j:ℤ) (by simpa only [Int.natAbs_natCast] using hc)
  · exact mul_zero _

theorem period_corr {u : ℝ → ℝ} {M s R T : ℕ} {h : ℤ} (hM : Squarefree M)
    (h0 : ∀ x : ℝ, 1 ≤ x → u x = 0) (hR : 2 ≤ R) (hG : 1 ≤ G u R 2)
    (hT : 1 ≤ T) (hp : ∀ d ∈ Icc 1 (R^2), d*M ∣ T)
    (hs : s.Coprime M) (hh : IsUnit ((s:ZMod M) + h)) :
    (M:ℝ) * normW M ^ 2 * ((∑ j ∈ range T, if (j:ZMod M) = s then
      F u R j * F u R ((j:ℤ)+h) else 0) / T) =
      folded u M R 1 ^ 2 + ∑ q ∈ active M R, folded u M R q ^ 2 * (ramSum q h.natAbs:ℝ) := by
  obtain ⟨ht,hq⟩ := periods hR hp
  have eq := class_pair (s := s) hT (Nat.pos_of_ne_zero hM.ne_zero) ht
    0 h (modes M R) (folded u M R) hq
  have en : 1 ∉ active M R := by simp [active]
  have rhs : (∑ q ∈ modes M R, folded u M R q ^ 2 * (ramSum q (0-h).natAbs:ℝ)) =
      folded u M R 1 ^ 2 + ∑ q ∈ active M R, folded u M R q ^ 2 * (ramSum q h.natAbs:ℝ) := by
    rw [modes_eq hR, sum_insert en, ram_one, Int.cast_one, mul_one, zero_sub, Int.natAbs_neg]
  apply Eq.trans _ (eq.trans rhs)
  rw [mul_assoc, ← mul_div_assoc, mul_sum]
  refine congrArg ((M:ℝ) * ·) (congrArg (· / (T:ℝ)) (sum_congr rfl fun j _ => ?_))
  split
  · rename_i hj
    have hc : (j:ℤ).natAbs.Coprime M := by
      rw [Int.natAbs_natCast, ← ZMod.isUnit_iff_coprime, hj, ZMod.isUnit_iff_coprime]
      exact hs
    have hd : ((j:ℤ)+h).natAbs.Coprime M := by
      apply abs_coprime
      rw [Int.cast_add, Int.cast_natCast, hj]
      exact hh
    rw [add_zero, ← folded_expand hM h0 hR hG _ hc,
      ← folded_expand hM h0 hR hG _ hd]
    ring
  · exact mul_zero _

end Five.AP
