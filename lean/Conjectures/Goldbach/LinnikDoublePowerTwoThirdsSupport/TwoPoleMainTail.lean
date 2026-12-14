import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoCostPeriod
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoPoleMain

/- TwoCoprimeMassDefs -/
section

/-! The mass of squarefree denominators coprime to a fixed modulus. -/
namespace Lin2.Pole
open Finset
open scoped Classical

noncomputable def auxMass (H R : ℕ) : ℝ :=
  ∑ d ∈ (Icc 1 R).filter (fun d => d.Coprime H ∧ Squarefree d), 1 / (d.totient:ℝ)

end Lin2.Pole

end

/- TwoPoleMainTail -/
section

/-! The terms of denominator greater than one in the untilted energy.
The exact diagonal uses auxMass with the first term removed. Only the
off-diagonal terms require the absolute Ramanujan majorant. -/

namespace Lin2.Pole
open Finset LinnikK3Outside.SteppedVariance GBLin.ShiftDisp
noncomputable section

def signedExtra (H R i j : ℕ) : ℝ :=
  ∑ d ∈ (Icc 1 R).filter (fun d => 1 < d ∧ d.Coprime H ∧ Squarefree d),
    (ramSum d (Wheel.diff i j) : ℝ) / (d.totient:ℝ)^2

theorem signedExtra_le (H R i j : ℕ) :
    |signedExtra H R i j| ≤ Wheel.ramExtra H R i j := by
  unfold signedExtra Wheel.ramExtra
  refine (abs_sum_le_sum_abs _ _).trans_eq ?_
  exact sum_congr rfl fun d _ => by rw [abs_div, abs_of_nonneg (sq_nonneg (d.totient:ℝ))]

theorem ramSum_zero {d : ℕ} (hd : 0 < d) : ramSum d 0 = d.totient := by
  have he : (range d).filter (fun a => a.Coprime d) =
      (range d).filter (fun a => d.Coprime a) := filter_congr fun a _ => Nat.coprime_comm
  have h := phase_ramSum_all d hd 0
  simp [phase, he, ← Nat.totient_eq_card_coprime] at h
  exact_mod_cast h.symm

theorem signedExtra_diag (H : ℕ) {R : ℕ} (hR : 1 ≤ R) (i : ℕ) :
    signedExtra H R i i = auxMass H R - 1 := by
  have he : (Icc 1 R).filter (fun d => d.Coprime H ∧ Squarefree d) =
      insert 1 ((Icc 1 R).filter (fun d => 1 < d ∧ d.Coprime H ∧ Squarefree d)) := by
    ext d
    by_cases hd : d = 1
    · simp [hd, hR]
    · simp only [mem_filter, mem_Icc, mem_insert, hd, false_or]
      constructor
      · rintro ⟨hr, hc, hs⟩
        exact ⟨hr, by omega, hc, hs⟩
      · rintro ⟨hr, _, h⟩
        exact ⟨hr, h⟩
  rw [signedExtra, auxMass, he, sum_insert (by simp), Nat.totient_one, Nat.cast_one, div_one, add_sub_cancel_left]
  refine sum_congr rfl fun d hd => ?_
  have h : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
  have hp := Nat.totient_pos.mpr h
  rw [Wheel.diff, sub_self, Int.natAbs_zero, ramSum_zero h, Int.cast_natCast]
  field_simp

theorem signedExtra_eq (H R i j : ℕ) :
    signedExtra H R i j =
      ∑ d ∈ (Icc 2 R).filter (fun d => d.Coprime H),
        tau d ^ 2 * (ramSum d (Wheel.diff i j):ℝ) := by
  have he : (Icc 1 R).filter (fun d => 1 < d ∧ d.Coprime H ∧ Squarefree d) =
      ((Icc 2 R).filter (fun d => d.Coprime H)).filter Squarefree := by
    ext d
    simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨hr, h, hc, hs⟩
      exact ⟨⟨⟨h, hr.2⟩, hc⟩, hs⟩
    · rintro ⟨⟨hr, hc⟩, hs⟩
      exact ⟨⟨by omega, hr.2⟩, hr.1, hc, hs⟩
  rw [signedExtra, he, sum_filter]
  refine sum_congr rfl fun d _ => ?_
  rw [tau, div_pow]
  split_ifs with hs
  · rw [show (ArithmeticFunction.moebius d:ℝ)^2 = 1 by
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hs]
    ring
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]
    simp

variable {H : ℕ} [NeZero H]

theorem pair_nonneg (W : ℕ → ℝ) (i j : ℕ) : 0 ≤ Wheel.pair H W i j := by
  have hn (n : ℕ) : 0 ≤ model H n := by unfold model; split <;> positivity
  rw [Wheel.pair]
  refine mul_nonneg (by norm_num) (mul_nonneg (by positivity) (sum_nonneg fun x _ => ?_))
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (hn _)) (hn _)

theorem pair_diag (W : ℕ → ℝ) (i : ℕ) :
    Wheel.pair H W i i =
      1/2 * ((H:ℝ) / H.totient) * Wheel.one H (fun n => W n ^ 2) i := by
  rw [Wheel.pair, Wheel.one]
  simp only [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  unfold model
  split <;> ring

theorem rows_pair (L R : ℕ) (W : ℕ → ℝ) :
    (∑ d ∈ (Icc 2 R).filter (fun d => d.Coprime H), row H L W false d) =
      (L:ℝ)⁻¹^2 * ∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L, Wheel.pair H W i j * signedExtra H R i j := by
  have h (d : ℕ) (hd : d ∈ (Icc 2 R).filter (fun d => d.Coprime H)) :
      row H L W false d = (L:ℝ)⁻¹^2 * ∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L,
        Wheel.pair H W i j * (tau d ^ 2 * (ramSum d (Wheel.diff i j):ℝ)) :=
    row_pair L W d (by have := (mem_Icc.mp (mem_filter.mp hd).1).1; omega)
  rw [sum_congr rfl h, ← mul_sum, sum_comm]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by rw [signedExtra_eq, mul_sum]

def rowError (H : ℕ) [NeZero H] (L R : ℕ) (W : ℕ → ℝ) : ℝ :=
  (L:ℝ)⁻¹^2 * ∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L,
    if i = j then 0 else Wheel.pair H W i j * signedExtra H R i j

theorem rowError_le (L R : ℕ) (W : ℕ → ℝ) :
    |rowError H L R W| ≤ (L:ℝ)⁻¹^2 * ∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L,
      if i = j then 0 else Wheel.pair H W i j * Wheel.ramExtra H R i j := by
  rw [rowError, abs_mul, abs_of_nonneg (sq_nonneg _)]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) (sq_nonneg _)
  refine sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  split_ifs
  · simp
  · rw [abs_mul, abs_of_nonneg (pair_nonneg W i j)]
    exact mul_le_mul_of_nonneg_left (signedExtra_le H R i j) (pair_nonneg W i j)

theorem rows_main (L : ℕ) {R : ℕ} (hR : 1 ≤ R) (W : ℕ → ℝ) :
    (∑ d ∈ (Icc 2 R).filter (fun d => d.Coprime H), row H L W false d) =
      (auxMass H R - 1) * ((H:ℝ)/H.totient) / (2*(L:ℝ)) * Wheel.diag H W L +
        rowError H L R W := by
  let F (i j : ℕ) := Wheel.pair H W i j * signedExtra H R i j
  have he (i : ℕ) (hi : i ∈ Icc 1 L) :
      (∑ j ∈ Icc 1 L, F i j) = F i i + ∑ j ∈ Icc 1 L, if i = j then 0 else F i j := by
    conv_rhs => lhs; rw [← sum_ite_eq_of_mem (Icc 1 L) i (F i) hi]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => by split <;> simp
  rw [rows_pair]
  change (L:ℝ)⁻¹^2 * ∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L, F i j = _
  rw [sum_congr rfl he, sum_add_distrib, mul_add]
  congr 1
  simp only [F, pair_diag, signedExtra_diag H hR, Wheel.diag, ← mul_sum, ← sum_mul]
  ring

theorem rows_main_le (L : ℕ) {R : ℕ} (hR : 1 ≤ R) (W : ℕ → ℝ) :
    |(∑ d ∈ (Icc 2 R).filter (fun d => d.Coprime H), row H L W false d) -
      (auxMass H R - 1) * ((H:ℝ)/H.totient) / (2*(L:ℝ)) * Wheel.diag H W L| ≤
      (L:ℝ)⁻¹^2 * ∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L,
        if i = j then 0 else Wheel.pair H W i j * Wheel.ramExtra H R i j := by
  rw [rows_main L hR W, add_sub_cancel_left]
  exact rowError_le L R W

theorem wheel_main {N : ℕ} (hN : 0 < N) (W : ℕ → ℝ) :
    wheel H N W false = Wheel.joint H W (len N) +
      (auxMass H (cutoff N) - 1) * ((H:ℝ)/H.totient) / (2*(len N:ℝ)) *
        Wheel.diag H W (len N) + rowError H (len N) (cutoff N) W := by
  have hR : 1 ≤ cutoff N := Nat.le_floor (by
    rw [Nat.cast_one]
    exact Real.one_le_rpow (by exact_mod_cast hN) (by norm_num [expo]))
  rw [wheel_eq_one_add hN, row_one, rows_main _ hR, add_assoc]

theorem wheel_main_le {N : ℕ} (hN : 0 < N) (W : ℕ → ℝ) :
    |wheel H N W false - (Wheel.joint H W (len N) +
      (auxMass H (cutoff N) - 1) * ((H:ℝ)/H.totient) / (2*(len N:ℝ)) *
        Wheel.diag H W (len N))| ≤
      (len N:ℝ)⁻¹^2 * ∑ i ∈ Icc 1 (len N), ∑ j ∈ Icc 1 (len N),
        if i = j then 0 else Wheel.pair H W i j * Wheel.ramExtra H (cutoff N) i j := by
  rw [wheel_main hN, add_sub_cancel_left]
  exact rowError_le _ _ W

end
end Lin2.Pole

end
