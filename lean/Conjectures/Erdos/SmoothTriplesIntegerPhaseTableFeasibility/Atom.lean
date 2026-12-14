import Conjectures.Erdos.SmoothTriplesIntegerPhaseTableFeasibility.Base

namespace Phase

def atom (m : ℕ) (c : ℤ) : ℕ := m * (2^50+c).toNat + (low 2048 ^^^ m) * 2^50

lemma zero_ok (t : ℕ) : lane 0 t = 0 := by simp [lane_def]

lemma band_ok {a : ℕ} (ha : a≤1) (b : ℕ) (hb : b≤1) : a &&& b = a*b := by
  interval_cases a <;> interval_cases b <;> decide

lemma atom_ok {m : ℕ} {c : ℤ} (hc : |c| ≤ 2^50)
    (hm : ∀ t<2048, lane m t = 0 ∨ lane m t = 1) {t : ℕ} (ht : t<2048) :
    (lane (atom m c) t:ℤ) = 2^50 + c*(lane m t:ℤ) := by
  have hc' := abs_le.mp hc
  have mh (i : ℕ) (hi : i<2048) : lane (m * (2^50+c).toNat) i =
      lane m i * (2^50+c).toNat := by
    apply lane_mul
    intro j hj
    rcases hm j (lt_of_le_of_lt hj hi) with h|h <;> rw [h] <;> simp only [zero_mul,one_mul] <;> omega
  have nh (i : ℕ) (hi : i<2048) : lane ((low 2048 ^^^ m)*2^50) i =
      (1 ^^^ lane m i) * 2^50 := by
    rw [lane_mul, lane_xor, lane_low hi]
    intro j hj
    have hji := lt_of_le_of_lt hj hi
    rw [lane_xor, lane_low hji]
    rcases hm j hji with h|h <;> rw [h] <;> decide
  rw [atom,lane_add,mh t ht,nh t ht]
  · rcases hm t ht with h|h <;> rw [h] <;> simp; omega
  · intro j hj
    have hji := lt_of_le_of_lt hj ht
    rw [mh j hji,nh j hji]
    rcases hm j hji with h|h <;> rw [h] <;> simp; omega

end Phase
