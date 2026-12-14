import Conjectures.Goldbach.Ogp12FactorWeighted.FwPPeriod

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux
namespace PDisp
open Finset
noncomputable section

def M (q a : ℕ) (x y : Point) : ℂ :=
  if N (red q x) * N (red q y) = (a : ZMod q) then 1 else 0

def D (q a : ℕ) (x y : Point) : ℂ := M q a x y - (q:ℂ)⁻¹

def disk (q a : ℕ) [NeZero q] (c : ZMod q) := Finset.univ.filter (fun z : V q => N z * c = a)

def CircleBound : Prop :=
  ∀ q : ℕ, [NeZero q] → ∀ a : ℕ, a.Coprime q → ∀ c : ZMod q,
    (disk q a c).card ≤ q.divisors.card ^ 3 * q

lemma M_crt {q r : ℕ} (h : q.Coprime r) (a : ℕ) (x y : Point) :
    M (q*r) a x y = M q a x y * M r a x y := by
  have hc : ∀ n : ℕ, N (red n x) * N (red n y) = (a:ZMod n) ↔
      (((N x * N y:ℤ) : ZMod n) = ((a:ℤ):ZMod n)) := by
    intro n
    simp only [red_N, Int.cast_mul, Int.cast_natCast]
  simp only [M, hc, cast_crt h]
  split_ifs <;> first | ring1 | tauto

lemma D_crt {p d : ℕ} (h : p.Coprime d) (a : ℕ) (x y : Point) :
    D (p*d) a x y = M d a x y * D p a x y + (p:ℂ)⁻¹ * D d a x y := by
  rw [D, D, D, M_crt h, Nat.cast_mul, mul_inv]
  ring

lemma M_per (q a : ℕ) : Per q (M q a) := by
  intro x y u v hx hy
  unfold M; rw [hx,hy]

lemma D_per (q a : ℕ) : Per q (D q a) := by
  intro x y u v hx hy
  unfold D; rw [M_per q a hx hy]

lemma M_norm {q a : ℕ} (x y : Point) :
    ‖M q a x y‖ = if N (red q x) * N (red q y) = (a:ZMod q) then (1:ℝ) else 0 := by
  unfold M
  split <;> simp

def T (q : ℕ) : ℝ := q.divisors.card

lemma T_one (q : ℕ) [NeZero q] : 1 ≤ T q := by
  exact Nat.one_le_cast.mpr (card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _, NeZero.ne q⟩⟩)

lemma T_nonneg (q : ℕ) : 0 ≤ T q := Nat.cast_nonneg _

lemma M_row {q a : ℕ} [NeZero q] (hc : CircleBound) (ha : a.Coprime q) (x : Point) :
    (∑ y : V q, ‖M q a x (rep y)‖) ≤ T q ^ 3 * q := by
  simp only [M_norm, red_rep, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  simpa [disk, T, mul_comm (N (red q x))] using
    (Nat.cast_le (α := ℝ)).mpr (hc q a ha (N (red q x)))

lemma M_mass {q a : ℕ} [NeZero q] (hc : CircleBound) (ha : a.Coprime q) :
    mass q (M q a) ≤ T q ^ 3 * (q:ℝ)^3 := by
  refine (sum_le_sum fun x _ => M_row hc ha (rep x)).trans ?_
  rw [sum_const, nsmul_eq_mul, card_univ, cardV, Nat.cast_pow]
  exact le_of_eq (by ring)

lemma D_mass {q a : ℕ} [NeZero q] (hc : CircleBound) (ha : a.Coprime q) :
    mass q (D q a) ≤ 2 * T q ^ 3 * (q:ℝ)^3 := by
  have hq : (0:ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  calc
    _ ≤ ∑ x : V q, ∑ y : V q, (‖M q a (rep x) (rep y)‖ + ‖(q:ℂ)⁻¹‖) :=
      sum_le_sum fun _ _ => sum_le_sum fun _ _ => norm_sub_le _ _
    _ = mass q (M q a) + (q:ℝ)^3 := by
      simp only [mass, sum_add_distrib, norm_inv, Complex.norm_natCast, sum_const, card_univ, cardV,
        nsmul_eq_mul, Nat.cast_pow]
      congr 1; field_simp
    _ ≤ _ := by
      have ht := one_le_pow₀ (T_one q) (n := 3)
      nlinarith [M_mass hc ha, mul_le_mul_of_nonneg_right ht (show 0 ≤ (q:ℝ)^3 by positivity)]

end
end PDisp
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
