import Conjectures.Goldbach.PcSphericalMobiusParity.Mobius
import Conjectures.Goldbach.PcPointwiseSieveP4

open Finset Real ArithmeticFunction Pc4 PCDist
noncomputable section
namespace SpherePC

theorem parity_summand {α : ℤ} (ha : α = 1 ∨ α = -1) (b : ℕ) (y : ℤ) (p : ℝ) :
    2 * (if 0 < y ∧ y.natAbs.Coprime b ∧ (moebius y.natAbs:ℤ) = α then p else 0) =
    (if 0 < y ∧ y.natAbs.Coprime b ∧ Squarefree y.natAbs then p else 0) +
      (α:ℝ) * (p * (if 0 ≤ y then mu b y.natAbs else 0)) := by
  rcases lt_trichotomy y 0 with hn|rfl|hp
  · simp [not_lt_of_ge hn.le,not_le_of_gt hn]
  · simp [mu]
  by_cases hc : y.natAbs.Coprime b
  · simp only [← moebius_ne_zero_iff_squarefree]
    rcases moebius_eq_or y.natAbs with hm|hm|hm <;> rcases ha with rfl|rfl <;>
      norm_num [mu,hp,hp.le,hc,hm] <;> split <;> ring
  · simp [mu,hc]

namespace Cfg
variable {h : ℕ} (a : Cfg h) (σ : Fin h → ℤ) (e : ℤ) (r : Fin h → ℕ)

def good (hp : 0 < h) := (a.interval σ r ⟨0,hp⟩).filter
  (fun u => Nat.Coprime u a.b ∧ Int.gcd (a.N σ e r + e * (u:ℤ)) (a.b:ℤ) = 1)

def rho (hp : 0 < h) :=
  ((a.good σ e r hp).card:ℝ) / ((a.interval σ r ⟨0,hp⟩).card:ℝ)

def sf (hp : 0 < h) : ℝ :=
  a.rho σ e r hp * ((a.b:ℝ)/(a.b.totient:ℝ)) *
    ∏' p : ℕ, (if Nat.Prime p ∧ ¬ p ∣ a.b ∧ ¬ (p:ℤ) ∣ a.N σ e r
      then 1 - 1 / ((p:ℝ) * ((p:ℝ) - 1)) else 1)

def bg := mean (a.box σ r) fun x =>
  let y := a.Y σ e r x
  if 0 < y ∧ y.natAbs.Coprime a.b ∧ Squarefree y.natAbs then primeW (value a.b x) else 0

def V (α : ℤ) := ((a.box σ r).card:ℝ)⁻¹ * ∑ x ∈ (a.box σ r).filter (fun x =>
  let y := a.Y σ e r x
  0 < y ∧ y.natAbs.Coprime a.b ∧ (moebius y.natAbs:ℤ) = α), primeW (value a.b x)

def err (hp : 0 < h) (α : ℤ) : ℝ :=
  if a.N σ e r = 0 then 0 else (a.V σ e r α - a.sf σ e r hp / 2) ^ 2

theorem parity_split {α : ℤ} (ha : α = 1 ∨ α = -1) :
    2 * a.V σ e r α = a.bg σ e r + (α:ℝ) * a.B σ e r primeW (mu a.b) := by
  unfold V bg B mean
  rw [sum_filter,mul_left_comm 2,mul_left_comm (α:ℝ),← mul_add,
    mul_sum _ _ 2,mul_sum _ _ (α:ℝ),← sum_add_distrib]
  exact congrArg (_ * ·) (sum_congr rfl fun x _ =>
    parity_summand ha a.b (a.Y σ e r x) (primeW (value a.b x)))

end Cfg

def SquareEstimate (b d K : ℕ) (c C : ℝ) (H : ℕ) :=
  ∀ h ≥ H, ∀ (a : Cfg h), a.b = b → a.d = d → a.K = K →
    ∀ (σ e r) (hp : 0 < h), (∀ i, σ i = 1 ∨ σ i = -1) → (∀ i, r i ≤ K) →
      (e = -1 ∨ e = 1) → a.N σ e r ≠ 0 → Even (a.N σ e r) → 0 < (a.good σ e r hp).card →
      |a.bg σ e r - a.sf σ e r hp| ≤ C * exp (-c * √(Real.log (a.b^h:ℕ)))

theorem square_estimate {b d K : ℕ} (grh : SingleN2sSelberg.GRHProp) (hb : Cases b d K) :
    ∃ c C : ℝ, ∃ H : ℕ, 0 < c ∧ 0 < C ∧ SquareEstimate b d K c C H := by
  obtain ⟨c,C,H,hc,hC,_,hs⟩ := Conjectures.Goldbach.PcPointwiseSieveP4 grh b d K hb
  refine ⟨c,C,H,hc,hC,?_⟩
  rintro h hh a rfl rfl rfl σ e r hp hσ hr he hn hev hg
  have hd : 0 < (a.interval σ r ⟨0,hp⟩).card :=
    hg.trans_le (card_filter_le _ _)
  have hρ : 0 < a.rho σ e r hp := div_pos (Nat.cast_pos.mpr hg) (Nat.cast_pos.mpr hd)
  exact (hs h σ a.l r e hh hp hσ hr a.caps he hn hev hρ).2.2

end SpherePC
