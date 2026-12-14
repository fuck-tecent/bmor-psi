import Conjectures.Erdos.SmoothTriplesIntegerPhaseTableFeasibility.Term
import Conjectures.Erdos.SmoothTriplesIntegerPhaseTableFeasibility.Mask

namespace Phase

def tab (d f : ℕ) (g : ℤ → ℤ) :=
  block (List.range 64) (fun k => term (keymask d f k) (g k))

lemma tab_ok {d f : ℕ} (hd : d=2 ∨ d=3) (hf : f=1 ∨ f=d) (g : ℤ → ℤ) :
    Sound (tab d f g) (fun t => g (key t d f)) := by
  unfold tab
  refine sound_congr (range_ok 64 _ (fun k t => g k * (lane (keymask d f k) t : ℤ)) ?_) ?_
  · intro k hk
    apply term_ok
    intro t ht
    have h := keymask_ok ht hd hf (Finset.mem_range.mp hk)
    split at h <;> omega
  · intro t ht
    have h := key_in t hd f
    have e : ((key t d f).toNat:ℤ) = key t d f := by omega
    rw [Finset.sum_eq_single_of_mem (key t d f).toNat (Finset.mem_range.mpr (by omega))]
    · rw [keymask_ok ht hd hf (by omega),e,ite_eq_left rfl,mul_one]
    · intro k hk ne
      rw [keymask_ok ht hd hf (Finset.mem_range.mp hk),ite_eq_right (by omega),mul_zero]

end Phase
