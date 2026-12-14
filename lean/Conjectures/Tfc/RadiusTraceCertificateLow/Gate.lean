import Conjectures.Tfc.RadiusTraceCertificateLow.Layer
import Conjectures.Tfc.RadiusTraceCertificateLow.CapsDefs
import Conjectures.Tfc.RadiusTraceCertificateLow.Kernel

namespace LowMain
open LowFixed LowTree LowCaps

def upper (a l X : ℚ) : Prop :=
  (391/200:ℚ)^2 ≤ X ∨ 0 < a ∧ 35*M ≤ a^3*X^5 + (1-a^3)*l^5

instance (a l X : ℚ) : Decidable (upper a l X) := by unfold upper; infer_instance

def gate (p : Caps) (s : Slice) : Bool :=
  decide (0 ≤ s.slab.1 ∧ s.slab.1 < s.slab.2 ∧ s.slab.2 < 1 ∧
    Q s.b.1.1 = xmin ∧ Q s.b.2.1 = p.yl ∧ 0 < Q s.b.1.2 ∧ 0 < Q s.b.2.2 ∧
    upper s.slab.1 xmin (Q s.b.1.2) ∧ upper s.slab.1 p.yl (Q s.b.2.2)) &&
  LowKernel.check s.slab.1 s.slab.2 p.bM p.L p.H (Q s.t.kl) (Q s.t.kh) s.i s.j

noncomputable def ell : ℝ := (5:ℝ)^(1/4:ℝ)
theorem ell_pos : 0 < ell := by unfold ell; positivity
theorem ell_four : ell^4 = 5 := by
  rw [ell, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 5)]
  norm_num

theorem xmin_le : (xmin:ℝ) ≤ ell := by
  by_contra! hn
  have h := pow_lt_pow_left₀ hn ell_pos.le (by decide : (4:ℕ) ≠ 0)
  rw [ell_four] at h
  norm_num [xmin] at h

theorem upper_real (a l X : ℚ) (z : ℝ) (ha : a < 1) (hl : 0 ≤ l)
    (hz : (l:ℝ) ≤ z) (h : upper a l X) :
    (391/200:ℝ)^2 ≤ (X:ℝ) ∨ 0 < (a:ℝ) ∧
      35*(M:ℝ) ≤ (a:ℝ)^3*(X:ℝ)^5 + (1-(a:ℝ)^3)*z^5 := by
  rcases h with h|⟨h1,h2⟩
  · left
    have hh := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at hh
    exact hh
  · right
    have ah : (a:ℝ) < 1 := by exact_mod_cast ha
    have aa : 0 < (a:ℝ) := by exact_mod_cast h1
    refine ⟨aa,?_⟩
    have low : 35*(M:ℝ) ≤ (a:ℝ)^3*(X:ℝ)^5 + (1-(a:ℝ)^3)*(l:ℝ)^5 := by
      exact_mod_cast h2
    exact low.trans (add_le_add_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by exact_mod_cast hl) hz _)
      (sub_nonneg.mpr (pow_le_one₀ aa.le ah.le))) _)

theorem kernel_zero (a b : ℝ) (ha : 0 ≤ a) (ha' : a < 1) (hb : 1 ≤ b) :
    0 ≤ (if a=0 then 1/(Real.pi*b^2) else TfcLowPhysical.G a b) := by
  have h : 0 ≤ RadiusShell.g a b := RadiusShell.g_nonneg a b ⟨ha,ha'⟩ hb
  by_cases he : a = 0
  · rw [if_pos he]; positivity
  · rw [if_neg he,TfcLowPhysical.G,mul_right_comm (2*Real.pi) a b]
    rw [RadiusShell.g,if_neg he] at h
    exact h
end LowMain
