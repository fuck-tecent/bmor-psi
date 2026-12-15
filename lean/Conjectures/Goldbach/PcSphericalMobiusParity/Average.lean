import Conjectures.Goldbach.PcSphericalMobiusParity.Parity

open Finset Real Pc4
noncomputable section
namespace SpherePC

theorem split_sq {α : ℤ} {v z m S D C : ℝ} (ha : α = 1 ∨ α = -1)
    (he : 2*v = z + (α:ℝ)*m) (hz : |z-S| ≤ C*D) (hd₀ : 0 ≤ D) (hd : D ≤ 1) :
    (v-S/2)^2 ≤ C^2*D + m^2 := by
  have h1 : (z-S)^2 ≤ C^2*D := by
    have h2 := pow_le_pow_left₀ (abs_nonneg _) hz 2
    rw [sq_abs,mul_pow] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left (show D^2 ≤ D by nlinarith) (sq_nonneg _))
  have h2 : v = (z + (α:ℝ)*m)/2 := by linarith
  rw [h2]
  refine le_trans ?_ (add_le_add_left h1 (m^2))
  rcases ha with rfl|rfl <;> norm_num <;>
    nlinarith [sq_nonneg (z-S+m),sq_nonneg (z-S-m)]

variable {h s H : ℕ} {a : Cfg h} {E c c' C : ℝ} {σ : Fin h → ℤ} {e α : ℤ}

theorem parity_average (hr : Ready a.b a.d h E c) (hs : GoodRadius a s)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (he : e = -1 ∨ e = 1) (hp : 0 < h)
    (hf : Flat (a.b^h) (mu a.b)) (hE : 0 < E) (hc : 0 < c')
    (hsq : SquareEstimate a.b a.d a.K c' C H) (hh : H ≤ h)
    (hg : ∀ r ∈ shell a.K a.J a.o s,
      a.N σ e r ≠ 0 → Even (a.N σ e r) ∧ 0 < (a.good σ e r hp).card)
    (ha : α = 1 ∨ α = -1) :
    mean (shell a.K a.J a.o s) (fun r => a.err σ e r hp α) ≤
      (3*E+C^2)*(exp (-c*s)+exp (-c'*√(log (a.b^h:ℕ)))) := by
  let D := exp (-c'*√(log (a.b^h:ℕ)))
  have hd : D ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sqrt_nonneg _))
  have hne : (shell a.K a.J a.o s).Nonempty := by
    rw [← card_pos,a.shell_card]
    exact Nat.mul_pos (Nat.choose_pos hs.2.2.1) (pow_pos a.hk s)
  calc
    _ ≤ mean (shell a.K a.J a.o s) (fun r => C^2*D + a.B σ e r primeW (mu a.b)^2) := by
      apply mean_le
      intro r hr'
      unfold Cfg.err
      split
      · unfold D; positivity
      · next hn =>
        obtain ⟨hev,hg'⟩ := hg r hr' hn
        have hz := hsq h hh a rfl rfl rfl σ e r hp hσ (shell_le hr') he hn hev hg'
        exact split_sq ha (a.parity_split σ e r ha) hz (exp_pos _).le hd
    _ ≤ C^2*D + E*exp (-c*s) := by
      rw [mean_add,mean_const hne]
      exact add_le_add le_rfl (with_prime hr hs hσ he hf)
    _ ≤ _ := by
      rw [mul_add,add_comm (C^2*D)]
      exact add_le_add (mul_le_mul_of_nonneg_right (by nlinarith) (exp_pos _).le)
        (mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le)

end SpherePC
