import Conjectures.Erdos.SmoothTriplesIntegerPhaseTableFeasibility.V
import Conjectures.Erdos.SmoothTriplesIntegerPhaseTableFeasibility.Row

namespace Phase

def potential (v w : ℕ) : Row := ⟨posV v + negV w,2,checkV v && checkV w⟩

lemma potential_ok (v w : ℕ) :
    Sound (potential v w) (fun t => V v (t % 1024) - V w (t / 2)) := by
  intro ok _ t ht
  obtain ⟨hv,hw⟩ := Bool.and_eq_true _ _ |>.mp (show checkV v && checkV w = true from ok)
  have vl (j : ℕ) (hj : j < 2048) :
      lane (posV v) j + lane (negV w) j ≤ 2 * 2^51 := by
    have vp := posV_ok hv hj
    have wn := negV_ok hw hj
    have vu := abs_le.mp (checkV_ok hv (show j % 1024 < 1024 by omega))
    have wu := abs_le.mp (checkV_ok hw (show j / 2 < 1024 by omega))
    omega
  have eq : lane (posV v + negV w) t = lane (posV v) t + lane (negV w) t :=
    lane_add (fun j hj => (vl j (lt_of_le_of_lt hj ht)).trans_lt (by decide))
  dsimp only [potential]
  rw [eq]
  refine ⟨?_,vl t ht⟩
  rw [Nat.cast_add,posV_ok hv ht,negV_ok hw ht]
  norm_num
  omega

lemma potential_bound {v w : ℕ} (h : (potential v w).ok = true) {i : ℕ} (hi : i<1024) :
    |V w i| ≤ 100000000000 := by
  have hw : checkV w = true := (Bool.and_eq_true _ _ |>.mp h).2
  exact checkV_ok hw hi

end Phase
