import Conjectures.Goldbach.Hx1454Exceptions.Part002
import Conjectures.Goldbach.Hx1454Exceptions.Part039
import Conjectures.Goldbach.Hx1454Exceptions.Part040
import Conjectures.Goldbach.Hx1454Exceptions.Part041
import Mathlib

/- Copyright 2026 Tianbao Zhou, Lutong Zou, Kairui Yang, Xu Miao and Tong Yang
CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
Adapted from https://github.com/czynb666/goldbach-19-8/tree/a1e203b0e313cec3c4027392e8e6724ce1237891/lean
Changed module layout, namespaces and large power calculations.
Omitted diagnostic commands. -/

/- Goldbach19.TablePowerDelete -/
section
namespace HXEX19.TablePower

open EndpointPowers

variable (p : Params)

set_option maxRecDepth 8192 in
theorem denominator_count_le {Q P F A : ℝ} (hQ : 1 < Q) (hP : Q^(1-p.u) ≤ P)
    (hF : 0 < F) (hFmax : F ≤ 2^112 * Q^p.zStar) (hA : Q^(2+p.a) ≤ A) :
    3 * F / P + 2 * F^2 / A ≤ 2^227 * Q^(3/5 : ℝ) := by
  have hq : 0 < Q := zero_lt_one.trans hQ
  obtain ⟨ha, hr⟩ := max_le_iff.mp (p.denominator_bounds (r := 1-p.u) le_rfl).2.2.2
  rw [show p.A = 2 + p.a by unfold Params.A Params.b; ring] at ha
  have h₁ : F / P ≤ 2^112 * Q^(3/5 : ℝ) := by
    calc
      F / P ≤ 2^112 * Q^p.zStar / Q^(1-p.u) := div_le_div₀ (by positivity) hFmax
        (Real.rpow_pos_of_pos hq _) hP
      _ = 2^112 * Q^(p.zStar - (1-p.u)) := by rw [mul_div_assoc, ← Real.rpow_sub hq]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ.le hr)
        (by positivity)
  have h₂ : F^2 / A ≤ (2^112)^2 * Q^(3/5 : ℝ) := by
    calc
      F^2 / A ≤ (2^112 * Q^p.zStar)^2 / Q^(2+p.a) := div_le_div₀ (sq_nonneg _)
        (pow_le_pow_left₀ hF.le hFmax 2) (Real.rpow_pos_of_pos hq _) hA
      _ = (2^112)^2 * Q^(2*p.zStar - (2+p.a)) := by
        rw [mul_pow, mul_div_assoc, Real.rpow_sub hq, two_mul p.zStar,
          Real.rpow_add hq p.zStar p.zStar, sq (Q^p.zStar)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ.le ha)
        (by positivity)
  calc
    _ = 3 * (F / P) + 2 * (F^2 / A) := by rw [mul_div_assoc, mul_div_assoc]
    _ ≤ 3 * (2^112 * Q^(3/5 : ℝ)) + 2 * ((2^112)^2 * Q^(3/5 : ℝ)) := add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num))
        (mul_le_mul_of_nonneg_left h₂ (by norm_num))
    _ = (3 * 2^112 + 2 * (2^112)^2) * Q^(3/5 : ℝ) := by rw [add_mul, mul_assoc, mul_assoc 2]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

set_option maxRecDepth 8192 in
private theorem deletion_cost_lt {Q D c x : ℝ} (hQ : 1 < Q) (hgap : 2^629 < Q^p.gap)
    (hD : Q^(2*p.a-p.H) / 2^44 ≤ D) (hc : c * 16 * (2^44)^2 ≤ (2^175)^2)
    (hx : p.gap + x ≤ 2 * (2*p.a-p.H)) : c * Q^x < D^2 / 16 := by
  have hq : 0 < Q := zero_lt_one.trans hQ
  have hbudget : (2^175 : ℝ)^2 < Q^p.gap := by
    apply lt_of_le_of_lt _ hgap
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have hsq := pow_le_pow_left₀ (by positivity) hD 2
  refine lt_of_lt_of_le ?_ (div_le_div_of_nonneg_right hsq (by norm_num : (0:ℝ) ≤ 16))
  rw [div_pow, lt_div_iff₀ (by norm_num : (0:ℝ) < 16),
    lt_div_iff₀ (by positivity : (0:ℝ) < (2^44)^2)]
  calc
    c * Q^x * 16 * (2^44)^2 = c * 16 * (2^44)^2 * Q^x := by ac_rfl
    _ < Q^p.gap * Q^x := mul_lt_mul_of_pos_right (hc.trans_lt hbudget) (Real.rpow_pos_of_pos hq _)
    _ ≤ (Q^(2*p.a-p.H))^2 := by
      rw [← Real.rpow_add hq, sq, ← Real.rpow_add hq, ← two_mul]
      exact Real.rpow_le_rpow_of_exponent_le hQ.le hx

set_option maxRecDepth 8192 in
theorem nonreduced_loss_lt {Q S D G : ℝ} (hQ : 1 < Q) (hgap : 2^629 < Q^p.gap)
    (hS : S = Q^p.a) (hD : Q^(2*p.a-p.H) / 2^44 ≤ D) (hG : G = Q^(-p.g)) :
    2 * 147 * 2^22 * G * S^3 * (2^227 * Q^(3/5 : ℝ)) < D^2 / 16 := by
  have hq : 0 < Q := zero_lt_one.trans hQ
  calc
    _ = (2 * 147 * 2^22 * 2^227) * Q^(-p.g + p.a * ↑(3:ℕ) + 3/5) := by
      rw [hS, hG, Real.rpow_add hq, Real.rpow_add hq, Real.rpow_mul_natCast hq.le]
      ac_rfl
    _ < _ := by
      apply deletion_cost_lt p hQ hgap hD
      · norm_num
      · unfold Params.gap
        push_cast
        linarith only [p.deletion_bounds.2.1, p.hu, p.hw]

set_option maxRecDepth 8192 in
theorem small_shift_loss_lt {Q S D G : ℝ} (hQ : 1 < Q) (hgap : 2^629 < Q^p.gap)
    (hS : S = Q^p.a) (hD : Q^(2*p.a-p.H) / 2^44 ≤ D) (hG : G = Q^(-p.g)) :
    2 * 49 * 2^22 * G * S^4 < D^2 / 16 := by
  have hq : 0 < Q := zero_lt_one.trans hQ
  calc
    _ = 2 * 49 * 2^22 * Q^(-p.g + p.a * ↑(4:ℕ)) := by
      rw [hS, hG, Real.rpow_add hq, Real.rpow_mul_natCast hq.le]
      ac_rfl
    _ < _ := by
      apply deletion_cost_lt p hQ hgap hD
      · norm_num
      · unfold Params.gap
        push_cast
        linarith only [p.deletion_bounds.2.2, p.dhi, p.hu, p.hw]

end HXEX19.TablePower
end

/- Goldbach19.RichBounds -/
section
namespace HXEX19.Rich.RichGraph

open EndpointPowers

variable {V : Type*} {g : RichGraph V} {P : Finset (Route V)}

lemma zpos (g : RichGraph V) : 0 < g.Z := div_pos (pow_pos g.spos _) g.kpos

lemma epos_of_dpos (h : 0 < g.D) : 0 < g.E := by
  by_contra! hE
  exact h.not_ge (div_nonpos_of_nonpos_of_nonneg hE (Nat.cast_nonneg _))

theorem Selected.retained (h : g.Selected P) :
    ∃ n : V × V → Plane, g.Ledger (pairs P) (mass P) n ∧ g.realizes P n ∧
      ((g.kept P n).card : ℝ) ≤ 2 ^ 38 * g.S ^ 2 * Real.sqrt (g.G * g.Z) * g.E *
        (Real.sqrt (13 / g.S ^ 3) + 4 * (13 * g.F) ^ (3 / 2 : ℝ) / (g.S * g.A)) := by
  obtain ⟨n, l, he⟩ := h.ledger
  exact ⟨n, l, he, kept_upper l (fun _ hq => RichPair.part_row h l he hq)⟩

set_option maxRecDepth 8192 in

theorem deletion_costs (g : RichGraph V) (p : Params) {Q : ℝ} (hQ : 1 < Q)
    (hgap : 2 ^ 629 < Q ^ p.gap) (hS : g.S = Q ^ p.a) (hG : g.G = Q ^ (-p.g))
    (hH : Q ^ (1 - p.u) ≤ g.H) (hZ : g.Z ≤ 2 ^ 90 * Q ^ p.zStar)
    (hA : Q ^ (2 + p.a) ≤ g.A) (hD : Q ^ (2 * p.a - p.H) / 2 ^ 44 ≤ g.D) :
    2 * 147 * 2 ^ 22 * g.G * g.S ^ 3 * g.charge ≤ g.D ^ 2 / 16 ∧
    2 * 49 * 2 ^ 22 * g.G * g.S ^ 4 ≤ g.D ^ 2 / 16 := by
  have hF : g.F ≤ 2 ^ 112 * Q ^ p.zStar := by
    calc
      _ = 2 ^ 22 * g.Z := g.budget
      _ ≤ 2 ^ 22 * (2 ^ 90 * Q ^ p.zStar) := mul_le_mul_of_nonneg_left hZ (by positivity)
      _ = _ := by rw [← mul_assoc, ← pow_add]
  have hc := TablePower.denominator_count_le p hQ hH g.fpos hF hA
  have := g.spos
  have := g.gpos
  have hcoeff : 0 ≤ 2 * 147 * 2 ^ 22 * g.G * g.S ^ 3 := by positivity
  exact ⟨(mul_le_mul_of_nonneg_left hc hcoeff).trans
    (TablePower.nonreduced_loss_lt p hQ hgap hS hD hG).le,
    (TablePower.small_shift_loss_lt p hQ hgap hS hD hG).le⟩

theorem Selected.bounds (h : g.Selected P)
    (hu : 2 * 147 * 2 ^ 22 * g.G * g.S ^ 3 * g.charge ≤ g.D ^ 2 / 16)
    (hs : 2 * 49 * 2 ^ 22 * g.G * g.S ^ 4 ≤ g.D ^ 2 / 16) :
    g.E * g.D / 8 ≤ 2 ^ 38 * g.S ^ 2 * Real.sqrt (g.G * g.Z) * g.E *
      (Real.sqrt (13 / g.S ^ 3) + 4 * (13 * g.F) ^ (3 / 2 : ℝ) / (g.S * g.A)) := by
  obtain ⟨_, l, _, hupper⟩ := h.retained
  exact (RichDen.kept_lower h l hu hs).trans hupper

set_option maxRecDepth 8192 in

theorem Selected.bounds_of_scale (h : g.Selected P) (p : Params) {Q : ℝ} (hQ : 1 < Q)
    (hgap : 2 ^ 629 < Q ^ p.gap) (hS : g.S = Q ^ p.a) (hG : g.G = Q ^ (-p.g))
    (hH : Q ^ (1 - p.u) ≤ g.H) (hZ : g.Z ≤ 2 ^ 90 * Q ^ p.zStar)
    (hA : Q ^ (2 + p.a) ≤ g.A) (hD : Q ^ (2 * p.a - p.H) / 2 ^ 44 ≤ g.D) :
    g.E * g.D / 8 ≤ 2 ^ 38 * g.S ^ 2 * Real.sqrt (g.G * g.Z) * g.E *
      (Real.sqrt (13 / g.S ^ 3) + 4 * (13 * g.F) ^ (3 / 2 : ℝ) / (g.S * g.A)) := by
  obtain ⟨hu, hs⟩ := g.deletion_costs p hQ hgap hS hG hH hZ hA hD
  exact h.bounds hu hs

end HXEX19.Rich.RichGraph
end

/- Goldbach19.RowPowerRank -/
section
namespace HXEX19.RowPower

open HXEX19.EndpointPowers

theorem rank_bound (p : Params) {Q S : ℝ} (hQ : 1 < Q) (hS : S = Q ^ p.a) :
    2^38 * S^2 * (2^45 * Q ^ ((p.zStar - p.g) / 2)) * Real.sqrt (13 / S^3) ≤
      2^129 * Q ^ (p.rankOne p.zStar (3 * p.a)) * (Q ^ (2 * p.a - p.H) / 2^44) := by
  have hq : 0 < Q := zero_lt_one.trans hQ
  have hs : 0 < S := hS.symm ▸ Real.rpow_pos_of_pos hq p.a
  have hsq : (Q ^ (3 * p.a / 2))^2 = S^3 := by
    rw [hS, ← Real.rpow_mul_natCast hq.le, ← Real.rpow_mul_natCast hq.le]
    congr 1
    push_cast
    ring
  have hroot : Real.sqrt (13 / S^3) ≤ 4 / Q ^ (3 * p.a / 2) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [div_pow, hsq]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have hpow : S^2 * Q ^ ((p.zStar - p.g) / 2) / Q ^ (3 * p.a / 2) =
      Q ^ (p.rankOne p.zStar (3 * p.a)) * Q ^ (2 * p.a - p.H) := by
    rw [hS, ← Real.rpow_mul_natCast hq.le, ← Real.rpow_add hq, ← Real.rpow_sub hq,
      ← Real.rpow_add hq]
    congr 1
    unfold Params.rankOne
    push_cast
    ring
  calc
    _ ≤ 2^38 * S^2 * (2^45 * Q ^ ((p.zStar - p.g) / 2)) * (4 / Q ^ (3 * p.a / 2)) :=
      mul_le_mul_of_nonneg_left hroot (by positivity)
    _ = 2^85 * (S^2 * Q ^ ((p.zStar - p.g) / 2) / Q ^ (3 * p.a / 2)) := by ring
    _ = _ := by rw [hpow]; ring

end HXEX19.RowPower
end

/- Goldbach19.RowPowerSharp -/
section
namespace HXEX19.RowPower

open HXEX19.EndpointPowers

theorem sharp_bound (p : Params) {Q S A : ℝ} (hQ : 1 < Q) (hS : S = Q ^ p.a)
    (hA : Q ^ (2 + p.a) ≤ A) :
    2^38 * S^2 * (2^45 * Q ^ ((p.zStar - p.g) / 2)) *
        (4 * (2^174 * Q ^ (3 * p.zStar / 2)) / (S * A)) ≤
      2^303 * Q ^ p.sharp * (Q ^ (2 * p.a - p.H) / 2^44) := by
  have hq : 0 < Q := zero_lt_one.trans hQ
  have hs : 0 < S := by rw [hS]; positivity
  have ha : 0 < A := (Real.rpow_pos_of_pos hq _).trans_le hA
  have hpow : S * Q ^ ((p.zStar - p.g) / 2) * Q ^ (3 * p.zStar / 2) =
      Q ^ p.sharp * Q ^ (2 * p.a - p.H) * Q ^ (2 + p.a) := by
    simp only [hS, ← Real.rpow_add hq]
    congr 1
    unfold Params.sharp Params.b
    ring
  rw [← mul_div_assoc, div_le_iff₀ (mul_pos hs ha)]
  calc
    _ = 2^259 * S * (S * Q ^ ((p.zStar - p.g) / 2) * Q ^ (3 * p.zStar / 2)) := by
      rw [show (2:ℝ)^259 = 2^200*2^59 by rw [← pow_add]]
      ring
    _ = 2^303 * Q ^ p.sharp * (Q ^ (2 * p.a - p.H) / 2^44) * (S * Q ^ (2 + p.a)) := by
      rw [hpow, show (2:ℝ)^259 = 2^200*2^59 by rw [← pow_add], show (2:ℝ)^303 = 2^200*2^103 by rw [← pow_add]]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA hs.le) (by positivity)

end HXEX19.RowPower
end

/- Goldbach19.RowPowerRoots -/
section
namespace HXEX19.RowPower

theorem roots_bound {Q Z g z : ℝ} (hQ : 1 < Q) (hZ : 0 < Z) (hZ' : Z ≤ 2^90 * Q ^ z) :
    Real.sqrt (Q ^ (-g) * Z) ≤ 2^45 * Q ^ ((z - g) / 2) ∧
      (13 * (2^22 * Z)) ^ (3/2 : ℝ) ≤ 2^174 * Q ^ (3*z / 2) := by
  have hq : 0 < Q := zero_lt_one.trans hQ
  constructor
  · refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    calc
      Q ^ (-g) * Z ≤ Q ^ (-g) * (2^90 * Q ^ z) :=
        mul_le_mul_of_nonneg_left hZ' (by positivity)
      _ = (2^45 * Q ^ ((z - g) / 2)) ^ 2 := by
        rw [mul_left_comm, ← Real.rpow_add hq, mul_pow, ← pow_mul,
          ← Real.rpow_mul_natCast hq.le,
          show (z - g) / 2 * ↑(2 : ℕ) = -g + z by push_cast; ring]
  · have hbase : 13 * (2^22 * Z) ≤ 2^116 * Q ^ z := by
      calc
        _ ≤ 2^4 * (2^22 * (2^90 * Q ^ z)) :=
          mul_le_mul (by norm_num) (mul_le_mul_of_nonneg_left hZ' (by positivity))
            (by positivity) (by positivity)
        _ = _ := by rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
    calc
      (13 * (2^22 * Z)) ^ (3/2 : ℝ) ≤ (2^116 * Q ^ z) ^ (3/2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hbase (by norm_num)
      _ = 2^174 * Q ^ (3*z / 2) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
          show ↑(116 : ℕ) * (3/2 : ℝ) = ↑(174 : ℕ) by norm_num, Real.rpow_natCast,
          ← Real.rpow_mul hq.le, show z * (3/2) = 3*z / 2 by ring]

end HXEX19.RowPower
end
