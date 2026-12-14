import Conjectures.Tfc.Tf081.Kernel
noncomputable section
namespace TF081

def Ek (a : ℝ) (f : ℝ → ℝ) (z : ℝ × ℝ) :=
  K a (z.1-z.2) / a * (f z.1-f z.2) * (f z.1-f z.2)

theorem Ek_nonneg {a : ℝ} (ha : 0<a ∧ a<1) (f : ℝ → ℝ) (z : ℝ × ℝ) :
    0 ≤ Ek a f z := by
  rw [Ek,mul_assoc]
  exact mul_nonneg (div_nonneg (K_nonneg ha.1 ha.2 _) ha.1.le) (mul_self_nonneg _)

end TF081
end
