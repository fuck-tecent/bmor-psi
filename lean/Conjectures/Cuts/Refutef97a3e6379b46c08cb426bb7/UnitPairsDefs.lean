import Conjectures.Cuts.Refutef97a3e6379b46c08cb426bb7.Defs

noncomputable section
namespace PreGcd

def unitPairs (W : ℕ) [NeZero W] : Finset (ZMod W) := by
  classical
  exact Finset.univ.filter fun r => IsUnit r ∧ IsUnit (1-r)

theorem mem_unitPairs {W : ℕ} [NeZero W] {r : ZMod W} :
    r ∈ unitPairs W ↔ IsUnit r ∧ IsUnit (1-r) := by
  classical
  simp [unitPairs]

end PreGcd
