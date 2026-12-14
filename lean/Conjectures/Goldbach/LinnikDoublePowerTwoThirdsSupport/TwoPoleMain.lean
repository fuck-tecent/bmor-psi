import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoCostPeriod
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.ShiftAverage
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoPoleCoeff
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoPoleCRT

/- TwoRamTailDefs -/
section

/-! Off-diagonal errors at primes outside the fixed wheel.  Ramanujan sums
and their normalization follow the #2753 team's ShiftAverage module. -/
namespace Lin2.Wheel
open Finset GBLin.ShiftDisp
noncomputable section

def diff (i j : ℕ) := ((jump i:ℤ) - jump j).natAbs

def extra (H i j : ℕ) : ℝ :=
  (∏ p ∈ (diff i j).primeFactors.filter (fun p => ¬ p ∣ H), (p:ℝ) / ((p:ℝ)-1)) - 1

def ramExtra (H R i j : ℕ) : ℝ :=
  ∑ q ∈ (Icc 1 R).filter (fun q => 1 < q ∧ q.Coprime H ∧ Squarefree q),
    |(ramSum q (diff i j) : ℝ)| / (q.totient:ℝ)^2

end
end Lin2.Wheel

end

/- TwoPoleMainRam -/
section

/-! Ramanujan sums for integral differences, with no coprimality restriction
on the difference. The complete character sum and the progression change of
variables follow the #2753 team's FiberRatOrth in
BlueLinnikSubpowerTripleVariance.FiberTests and ArcLocal in ArcSteps. -/

open private GBLin.Arc.cop_filter
  from Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.ArcSteps

namespace Lin2.Pole
open Finset LinnikK3Outside.SteppedVariance GBLin.ShiftDisp
noncomputable section

private theorem full_character {q : ℕ} (hq : 0 < q) (z : ℤ) :
    (∑ c ∈ range q, phase ((z:ℝ) * ((c:ℝ) / q))) =
      if q ∣ z.natAbs then (q:ℂ) else 0 := by
  let : NeZero q := ⟨hq.ne'⟩
  calc
    _ = ∑ c : ZMod q, ZMod.stdAddChar (c * (z:ZMod q)) := by
      rw [sum_range_to_zmod]
      refine sum_congr rfl fun c _ => ?_
      have he : (((c.val:ℤ)*z:ℤ):ZMod q) = c * (z:ZMod q) := by simp
      rw [← he, ZMod.stdAddChar_coe, phase]
      congr 1
      push_cast
      ring
    _ = _ := by
      rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q), ZMod.card]
      simp only [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd]
      split <;> simp

private theorem progression_character {q d : ℕ} (hq : 0 < q) (hd : d ∣ q) (z : ℤ) :
    (∑ n ∈ (range q).filter (d ∣ ·), phase ((z:ℝ)*((n:ℝ)/q))) =
      if q / d ∣ z.natAbs then ((q / d : ℕ) : ℂ) else 0 := by
  have hd0 := Nat.pos_of_dvd_of_pos hd hq
  have hdq := Nat.div_pos (Nat.le_of_dvd hq hd) hd0
  rw [← full_character hdq]
  symm
  refine sum_nbij' (fun i => d * i) (fun n => n / d) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    refine mem_filter.mpr ⟨mem_range.mpr ?_, dvd_mul_right _ _⟩
    exact (Nat.mul_lt_mul_left hd0).mpr (mem_range.mp hi) |>.trans_eq (Nat.mul_div_cancel' hd)
  · intro n hn
    obtain ⟨hn, hdn⟩ := mem_filter.mp hn
    rw [mem_range, ← Nat.mul_lt_mul_left hd0, Nat.mul_div_cancel' hd, Nat.mul_div_cancel' hdn]
    exact mem_range.mp hn
  · exact fun i _ => Nat.mul_div_cancel_left i hd0
  · exact fun n hn => Nat.mul_div_cancel' (mem_filter.mp hn).2
  · intro i _
    have he : (q:ℝ) = (d:ℝ) * (q / d : ℕ) := by exact_mod_cast (Nat.mul_div_cancel' hd).symm
    rw [Nat.cast_mul, he]
    congr 2
    field_simp

theorem phase_ramSum_all (d : ℕ) (hd : 0 < d) (Δ : ℤ) :
    (∑ a ∈ (range d).filter (fun a => a.Coprime d), phase ((Δ:ℝ)*((a:ℝ)/d))) =
      (ramSum d Δ.natAbs:ℂ) := by
  have hg := Nat.gcd_pos_of_pos_left Δ.natAbs hd
  have hf : (d.gcd Δ.natAbs).divisors = d.divisors.filter (· ∣ Δ.natAbs) := by
    ext n
    simp [Nat.mem_divisors, hg.ne', hd.ne', Nat.dvd_gcd_iff]
  have hi (k : ℕ) (hk : k ∈ d.divisors) : d / k ∈ d.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hk).1, hd.ne'⟩
  have hj (k : ℕ) (hk : k ∈ d.divisors) : d / (d / k) = k :=
    Nat.div_div_self (Nat.mem_divisors.mp hk).1 hd.ne'
  calc
    _ = ∑ a ∈ range d, (if a.Coprime d then (1:ℂ) else 0) *
        phase ((Δ:ℝ)*((a:ℝ)/d)) := by
      simp only [sum_filter, ite_mul, one_mul, zero_mul]
    _ = ∑ k ∈ d.divisors, (ArithmeticFunction.moebius k : ℂ) *
        ∑ a ∈ (range d).filter (k ∣ ·), phase ((Δ:ℝ)*((a:ℝ)/d)) := by
      simp_rw [GBLin.Arc.cop_filter _ _ hd, sum_mul]
      rw [sum_comm]
      simp only [sum_filter, mul_sum, ite_mul, mul_ite, mul_zero, zero_mul]
    _ = _ := by
      rw [ramSum, hf, Int.cast_sum, sum_filter]
      refine sum_nbij' (fun k => d / k) (fun k => d / k) hi hi hj hj ?_
      intro k hk
      rw [progression_character hd (Nat.mem_divisors.mp hk).1, hj k hk]
      simp only [Int.cast_mul, Int.cast_natCast, mul_ite, mul_zero]

theorem phase_ramSum (d : ℕ) (hd : 0 < d) (_hs : Squarefree d) (Δ : ℤ) :
    (∑ a ∈ (range d).filter (fun a => a.Coprime d), phase ((Δ:ℝ)*((a:ℝ)/d))) =
      (ramSum d Δ.natAbs:ℂ) :=
  phase_ramSum_all d hd Δ

end
end Lin2.Pole

end

/- TwoPoleMain -/
section

/-! The principal denominator and the uniform cost of the signed multiplier.
The tilt estimate keeps the factor 1/50 in the proof from TwoTilt. -/

open private Lin2.orbit_defect Lin2.close_to_one
  from Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoTilt

namespace Lin2.Pole
open Finset LinnikK3Outside.SteppedVariance GBLin.ShiftDisp
noncomputable section

variable {H : ℕ} [NeZero H]

theorem row_nonneg (L : ℕ) (W : ℕ → ℝ) (b : Bool) (d : ℕ) :
    0 ≤ row H L W b d := by
  unfold row
  positivity

theorem row_eq_ampli {d : ℕ} (hd : 0 < d) (hc : d.Coprime H)
    (L : ℕ) (W : ℕ → ℝ) (b : Bool) :
    row H L W b d = 1/2 * ∑ n ∈ nums H d, ‖ampli H L W b d (center H d n)‖^2 := by
  let : NeZero d := ⟨hd.ne'⟩
  rw [row, ampli_parseval hc]

theorem wheel_eq_sum (N : ℕ) (W : ℕ → ℝ) (b : Bool) :
    wheel H N W b =
      ∑ d ∈ (Icc 1 (cutoff N)).filter (fun d => d.Coprime H), row H (len N) W b d := by
  rw [wheel, mul_sum]
  rfl

theorem wheel_eq_one_add {N : ℕ} (hN : 0 < N) (W : ℕ → ℝ) (b : Bool) :
    wheel H N W b = row H (len N) W b 1 +
      ∑ d ∈ (Icc 2 (cutoff N)).filter (fun d => d.Coprime H), row H (len N) W b d := by
  have hR : 1 ≤ cutoff N := Nat.le_floor (by
    rw [Nat.cast_one]
    exact Real.one_le_rpow (by exact_mod_cast hN) (by norm_num [expo]))
  have he : (Icc 1 (cutoff N)).filter (fun d => d.Coprime H) =
      insert 1 ((Icc 2 (cutoff N)).filter (fun d => d.Coprime H)) := by
    ext d
    by_cases hd : d = 1
    · simp [hd, hR]
    · simp only [mem_filter, mem_Icc, mem_insert, hd, false_or]
      omega
  rw [wheel_eq_sum, he, sum_insert (by simp)]

theorem main_tilt_le (L : ℕ) (hL : 0 < L) (θ : ℝ) :
    ‖tilt (1/50) L θ‖ ≤ 1 + 4*(1/50)/(L:ℝ) := by
  let g : ℕ → ℂ := fun i => phase ((jump i : ℝ)*θ)
  have hsq (i : ℕ) : g i ^ 2 = g (i+1) := by
    dsimp only [g]
    rw [sq, ← phase_add, show jump (i+1) = 2 * jump i by rw [jump, jump, pow_succ']]
    push_cast
    congr 1
    ring
  have ha : (∑ i ∈ Icc 1 L, g i) = L * z L θ := by
    rw [z, mul_inv_cancel_left₀ (by exact_mod_cast hL.ne' : (L:ℂ) ≠ 0)]
  have h := Lin2.close_to_one (z_bound L θ) (Lin2.orbit_defect L hL g _ (fun i => norm_phase _) hsq ha)
  rw [show tilt (1/50) L θ = z L θ + (((1/50:ℝ):ℂ)) * (z L θ - 1) by unfold tilt; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/50)]
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h, z_bound L θ, show 0 ≤ (L:ℝ)⁻¹ by positivity]

theorem row_tilt_le (L : ℕ) (hL : 0 < L) (W : ℕ → ℝ) (d : ℕ) :
    row H L W true d ≤ (1 + 4*(1/50)/(L:ℝ))^2 * row H L W false d := by
  let c := 1 + 4*(1/50)/(L:ℝ)
  have hs (a : ℕ) :
      (H:ℝ)⁻¹ * ∑ x : ZMod H, ‖out L W true d a x‖^2 ≤
        c^2 * ((H:ℝ)⁻¹ * ∑ x : ZMod H, ‖out L W false d a x‖^2) := by
    rw [← wheel_parseval (H := H) (out L W true d a),
      ← wheel_parseval (H := H) (out L W false d a), mul_sum]
    refine sum_le_sum fun l _ => ?_
    rw [wheelFT_out, wheelFT_out, norm_mul, mul_pow]
    simp only [mult, Bool.false_eq_true, ↓reduceIte, one_mul]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (main_tilt_le L hL _) 2) (sq_nonneg _)
  change _ ≤ c^2 * _
  rw [row, row, mul_left_comm (c^2), mul_left_comm (c^2), mul_sum _ _ (c^2)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => hs a) (sq_nonneg _)) (by norm_num)

omit [NeZero H] in
private theorem gamma_sq (L : ℕ) (W : ℕ → ℝ) (d a : ℕ) (x : ZMod H) :
    ((‖gamma L W d a x‖^2:ℝ):ℂ) = (L:ℂ)⁻¹^2 *
      ∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L,
        (W x.val:ℂ)^2 * (model H (x-jump i).val:ℂ) * (model H (x-jump j).val:ℂ) *
          phase (((((jump i:ℤ) - jump j):ℤ):ℝ) * ((a:ℝ)/d)) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj']
  simp only [gamma, shift, map_mul, map_inv₀, map_natCast, map_sum, Complex.conj_ofReal]
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, sub_mul, sub_eq_add_neg (_ : ℝ), phase_add, phase_neg]
  ring

omit [NeZero H] in
private theorem gamma_sum (L : ℕ) (W : ℕ → ℝ) (d : ℕ) (hd : 0 < d) (x : ZMod H) :
    (∑ a ∈ (range d).filter (fun a => a.Coprime d), ‖gamma L W d a x‖^2) = (L:ℝ)⁻¹^2 *
      ∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L,
        (W x.val)^2 * model H (x-jump i).val * model H (x-jump j).val *
          (ramSum d (Wheel.diff i j):ℝ) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [gamma_sq]
  rw [← mul_sum, sum_comm]
  push_cast
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum, Wheel.diff, ← phase_ramSum_all d hd ((jump i:ℤ)-jump j)]
  push_cast
  rfl

theorem row_pair (L : ℕ) (W : ℕ → ℝ) (d : ℕ) (hd : 0 < d) :
    row H L W false d = (L:ℝ)⁻¹^2 * ∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L,
      Wheel.pair H W i j * (tau d ^ 2 * (ramSum d (Wheel.diff i j):ℝ)) := by
  unfold row
  simp only [out, Bool.false_eq_true, ↓reduceIte, ← mul_sum]
  rw [sum_comm]
  simp_rw [gamma_sum L W d hd]
  simp only [← mul_sum]
  rw [sum_comm (s := (univ : Finset (ZMod H)))]
  simp only [Wheel.pair, mul_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun x _ => by ring

theorem row_one (L : ℕ) (W : ℕ → ℝ) :
    row H L W false 1 = Wheel.joint H W L := by
  rw [row_pair L W 1 Nat.one_pos, Wheel.joint]
  simp [tau, ramSum]

theorem row_one_le (L : ℕ) (hL : 0 < L) (W : ℕ → ℝ) :
    row H L W true 1 ≤ (1 + 4*(1/50)/(L:ℝ))^2 * Wheel.joint H W L := by
  rw [← row_one]
  exact row_tilt_le L hL W 1

end
end Lin2.Pole

end
