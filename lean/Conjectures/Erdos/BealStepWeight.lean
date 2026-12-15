import Mathlib

theorem Conjectures.Erdos.BealStepWeight : ((∀ x y z a b c H : ℕ, 0 < a → 0 < b → 0 < c → x^a ≤ H → y^b ≤ H → z^c ≤ H → (x*y*z)^(a*b*c) ≤ H^(b*c+a*c+a*b))) := by
  intro x y z a b c H ha hb hc hx hy hz
  rw [mul_pow,mul_pow]
  calc
    _ = (x^a)^(b*c) * (y^b)^(a*c) * (z^c)^(a*b) := by
      simp only [← pow_mul]
      ring
    _ ≤ H^(b*c) * H^(a*c) * H^(a*b) := by gcongr
    _ = _ := by rw [pow_add,pow_add]
