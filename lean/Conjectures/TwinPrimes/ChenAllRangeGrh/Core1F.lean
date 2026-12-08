import Conjectures.TwinPrimes.ChenAllRangeGrh.Core1E

namespace SwitchedMomentsProto
open Real Complex Finset MeasureTheory Set Filter
open scoped BigOperators Classical Topology
def momentT : ℕ → ℚ
  | 0 => 0 | 1 => 1/4 | 2 => 1/2 | 3 => 85/100 | 4 => 13/10
  | 5 => 19/10 | 6 => 27/10 | 7 => 38/10 | 8 => 53/10 | 9 => 75/10
  | 10 => 105/10 | 11 => 15 | 12 => 22 | 13 => 32 | 14 => 48
  | 15 => 72 | 16 => 110 | 17 => 170 | 18 => 260 | _ => 400
def momentL : ℕ → ℚ
  | 0 => 139/100 | 1 => 145/100 | 2 => 151/100 | 3 => 158/100 | 4 => 167/100
  | 5 => 178/100 | 6 => 191/100 | 7 => 206/100 | 8 => 224/100 | 9 => 245/100
  | 10 => 268/100 | 11 => 295/100 | 12 => 326/100 | 13 => 359/100 | 14 => 396/100
  | 15 => 434/100 | 16 => 474/100 | 17 => 516/100 | 18 => 558/100 | _ => 601/100
def momentGridOk : Bool :=
  let a : ℚ := 193 / 100
  let piUp : ℚ := 31416 / 10000
  let T : ℚ := momentT 19
  let LT : ℚ := momentL 19
  let s1 : ℚ := (Finset.range 18).sum fun i =>
    (momentL (i + 2) - momentL (i + 1)) * atanLBQ (momentT (i + 1) / a)
  let s2 : ℚ := (Finset.range 18).sum fun i =>
    (momentL (i + 2) ^ 2 - momentL (i + 1) ^ 2) * atanLBQ (momentT (i + 1) / a)
  let step1 : ℚ := LT * (piUp / 2) - s1
  let step2 : ℚ := LT ^ 2 * (piUp / 2) - s2
  let tail1 : ℚ := ((4 + T) / T) ^ 2 * ((LT + 1) / (4 + T))
  let tail2 : ℚ := ((4 + T) / T) ^ 2 * ((LT ^ 2 + 2 * LT + 2) / (4 + T))
  decide (2 * (step1 / a + tail1) ≤ 343 / 100 ∧ 2 * (step2 / a + tail2) ≤ 815 / 100) &&
  (List.range 19).all (fun i => decide (momentT i < momentT (i + 1) ∧ momentL i ≤ momentL (i + 1))) &&
  (List.range 20).all (fun i => decide (0 ≤ momentT i ∧ 0 ≤ momentL i ∧ 4 + momentT i ≤ expTaylor14 (momentL i)))
theorem momentGridChecked : momentGridOk = true := by decide +kernel
theorem moment_M0_le :
    ∫ t : ℝ, ((193 / 100 : ℝ) ^ 2 + t ^ 2)⁻¹ ≤ 163 / 100 := by
  have ha : (0 : ℝ) < 193 / 100 := by norm_num
  have h1 : (∫ t : ℝ, ((193 / 100 : ℝ) ^ 2 + t ^ 2)⁻¹) =
      ∫ t : ℝ, (1 / (193 / 100 : ℝ) ^ 2) * (1 + (t / (193 / 100 : ℝ)) ^ 2)⁻¹ := by
    refine integral_congr_ae (Eventually.of_forall fun t => ?_); field_simp
  rw [h1, integral_const_mul, Measure.integral_comp_div (fun u : ℝ => (1 + u ^ 2)⁻¹) (193 / 100 : ℝ),
    smul_eq_mul, abs_of_pos ha, show (∫ u : ℝ, (1 + u ^ 2)⁻¹) = Real.pi by
      simpa [add_comm] using integral_univ_inv_one_add_sq]
  have hpi := Real.pi_lt_d4
  linarith
theorem moment_M1_le :
    ∫ t : ℝ, Real.log (4 + |t|) / ((193 / 100 : ℝ) ^ 2 + t ^ 2) ≤ 343 / 100 := by
  have hok := momentGridChecked
  unfold momentGridOk at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hm1, _⟩, hmono_all⟩, hlog_all⟩ := hok
  have hmono : ∀ i < 19, momentT i < momentT (i + 1) ∧ momentL i ≤ momentL (i + 1) := fun i hi => by
    have h := List.all_eq_true.mp hmono_all i (List.mem_range.mpr hi)
    simpa only [decide_eq_true_eq] using h
  have hlog : ∀ i ≤ 19, 0 ≤ momentL i ∧ Real.log (4 + (momentT i : ℝ)) ≤ (momentL i : ℝ) := fun i hi => by
    have h := List.all_eq_true.mp hlog_all i (List.mem_range.mpr (by omega))
    simp only [decide_eq_true_eq] at h
    refine ⟨h.2.1, ?_⟩
    have := log_le_of_expTaylor14 (show (0 : ℚ) < 4 + momentT i by linarith [h.1]) h.2.1 h.2.2
    simpa [Rat.cast_add] using this
  have hmain := integral_inv_sq_mul_log_pow_le 1 (Or.inl rfl) 19 (by omega) momentT momentL rfl hmono hlog
  simp only [pow_one, ite_true] at hmain
  refine hmain.trans ?_
  have hqR := (Rat.cast_le (K := ℝ)).mpr hm1
  push_cast at hqR
  have hLT_nn : (0 : ℝ) ≤ (momentL 19 : ℝ) := by exact_mod_cast (hlog 19 le_rfl).1
  have hpi_le : (momentL 19 : ℝ) * (Real.pi / 2) ≤ (momentL 19 : ℝ) * ((31416 / 10000 : ℝ) / 2) :=
    mul_le_mul_of_nonneg_left (by linarith [Real.pi_lt_d4]) hLT_nn
  linarith
theorem moment_M2_le :
    ∫ t : ℝ, (Real.log (4 + |t|)) ^ 2 / ((193 / 100 : ℝ) ^ 2 + t ^ 2) ≤ 815 / 100 := by
  have hok := momentGridChecked
  unfold momentGridOk at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨_, hm2⟩, hmono_all⟩, hlog_all⟩ := hok
  have hmono : ∀ i < 19, momentT i < momentT (i + 1) ∧ momentL i ≤ momentL (i + 1) := fun i hi => by
    have h := List.all_eq_true.mp hmono_all i (List.mem_range.mpr hi)
    simpa only [decide_eq_true_eq] using h
  have hlog : ∀ i ≤ 19, 0 ≤ momentL i ∧ Real.log (4 + (momentT i : ℝ)) ≤ (momentL i : ℝ) := fun i hi => by
    have h := List.all_eq_true.mp hlog_all i (List.mem_range.mpr (by omega))
    simp only [decide_eq_true_eq] at h
    refine ⟨h.2.1, ?_⟩
    have := log_le_of_expTaylor14 (show (0 : ℚ) < 4 + momentT i by linarith [h.1]) h.2.1 h.2.2
    simpa [Rat.cast_add] using this
  have hmain := integral_inv_sq_mul_log_pow_le 2 (Or.inr rfl) 19 (by omega) momentT momentL rfl hmono hlog
  simp only [show (2 : ℕ) ≠ 1 by decide, ite_false] at hmain
  refine hmain.trans ?_
  have hqR := (Rat.cast_le (K := ℝ)).mpr hm2
  push_cast at hqR
  have hLT_nn : (0 : ℝ) ≤ (momentL 19 : ℝ) ^ 2 := sq_nonneg _
  have hpi_le : (momentL 19 : ℝ) ^ 2 * (Real.pi / 2) ≤ (momentL 19 : ℝ) ^ 2 * ((31416 / 10000 : ℝ) / 2) :=
    mul_le_mul_of_nonneg_left (by linarith [Real.pi_lt_d4]) hLT_nn
  linarith
end SwitchedMomentsProto
namespace PropRosserBridgeProto
open Real Finset ChenSections.UpperSupportProof
open scoped BigOperators Classical
def binReqU (upper : Bool) (j r : ℕ) : ℕ :=
  if r = 0 then 0
  else match upper with
  | true => if r % 2 = 1 then (r + 2) * j + 1 else (r + 1) * j + 1
  | false => if r = 1 then j else if r % 2 = 0 then (r + 2) * j + 1 else (r + 1) * j + 1
def sublistWeightSum (g : ℕ → ℝ) : List ℕ → ℕ → ℝ
  | [], 0 => 1
  | [], _ + 1 => 0
  | _, 0 => 1
  | p :: ps, r + 1 => sublistWeightSum g ps (r + 1) + g p * sublistWeightSum g ps r
end PropRosserBridgeProto
namespace SwitchedExplicitProto
open Real Complex Finset MeasureTheory Set Filter
open scoped BigOperators Topology
open BuchstabSwitchingK2.SmoothExplicitFormula BuchstabSwitchingK2.FiniteSlabs
theorem harmonic_sum_le_seven_tenths_add_log {N : ℕ} (hN : 4 ≤ N) :
    (∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1)) ≤ 7 / 10 + Real.log (N : ℝ) := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases hn4 : n = 3
    · subst hn4
      have hsum4 : (∑ k ∈ Finset.range 4, (1 : ℝ) / ((k : ℝ) + 1)) = 25 / 12 := by
        simp [Finset.sum_range_succ]; norm_num
      rw [hsum4]
      have hlog4 : Real.log ((4 : ℕ) : ℝ) = 2 * Real.log 2 := by
        rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      rw [hlog4]
      linarith [Real.log_two_gt_d9]
    · have hn_ge4 : 4 ≤ n := by omega
      rw [Finset.sum_range_succ]
      have hih := ih hn_ge4
      have hstep : (1 : ℝ) / ((n : ℝ) + 1) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
        rw [Nat.cast_add, Nat.cast_one, ← Real.log_div hn1_pos.ne' hn_pos.ne']
        have h1 := Real.log_le_sub_one_of_pos (div_pos hn_pos hn1_pos)
        rw [Real.log_div hn_pos.ne' hn1_pos.ne'] at h1
        have heq : (n : ℝ) / ((n : ℝ) + 1) - 1 = -(1 / ((n : ℝ) + 1)) := by
          field_simp [hn1_pos.ne']; ring
        rw [heq] at h1
        rw [Real.log_div hn1_pos.ne' hn_pos.ne']
        linarith
      linarith
theorem tsum_inv_mul_succ_le {N : ℕ} (hN : 1 ≤ N) :
    Summable (fun m : ℕ => (1 : ℝ) / (((N + m : ℕ) : ℝ) * (((N + m : ℕ) : ℝ) + 1))) ∧
    (∑' m : ℕ, (1 : ℝ) / (((N + m : ℕ) : ℝ) * (((N + m : ℕ) : ℝ) + 1))) = 1 / (N : ℝ) := by
  have hterm : ∀ m : ℕ, (1 : ℝ) / (((N + m : ℕ) : ℝ) * (((N + m : ℕ) : ℝ) + 1)) =
      1 / ((N + m : ℕ) : ℝ) - 1 / ((N + m + 1 : ℕ) : ℝ) := fun m => by
    have h1 : ((N + m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show N + m ≠ 0 by omega)
    have h2 : ((N + m : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    push_cast; field_simp [h1, h2]; ring
  have hsum_eq : ∀ K : ℕ,
      (∑ m ∈ Finset.range K, (1 : ℝ) / (((N + m : ℕ) : ℝ) * (((N + m : ℕ) : ℝ) + 1))) =
        1 / (N : ℝ) - 1 / ((N + K : ℕ) : ℝ) := fun K => by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ih, hterm K]
      have : N + (K + 1) = N + K + 1 := by omega
      rw [this]; ring
  have hlim : Tendsto (fun K : ℕ => ∑ m ∈ Finset.range K,
      (1 : ℝ) / (((N + m : ℕ) : ℝ) * (((N + m : ℕ) : ℝ) + 1))) atTop (𝓝 (1 / (N : ℝ))) := by
    simp_rw [hsum_eq]
    have h0 : Tendsto (fun K : ℕ => (1 : ℝ) / ((N + K : ℕ) : ℝ)) atTop (𝓝 0) := by
      have hcast : Tendsto (fun K : ℕ => ((N + K : ℕ) : ℝ)) atTop atTop := by
        have h1 : Tendsto (fun K : ℕ => K + N) atTop atTop := tendsto_add_atTop_nat N
        exact (tendsto_natCast_atTop_atTop.comp h1).congr fun K => by
          dsimp only [Function.comp_def]; push_cast; ring
      exact tendsto_const_nhds.div_atTop hcast
    simpa using tendsto_const_nhds.sub h0
  have hhas : HasSum (fun m : ℕ => (1 : ℝ) / (((N + m : ℕ) : ℝ) * (((N + m : ℕ) : ℝ) + 1))) (1 / (N : ℝ)) :=
    (hasSum_iff_tendsto_nat_of_nonneg (fun m => by positivity) _).mpr hlim
  exact ⟨hhas.summable, hhas.tsum_eq⟩
theorem digammaTerm_re_eq (x y : ℝ) (k : ℕ) :
    (digammaTerm k ((x : ℂ) + (y : ℂ) * I)).re =
      1 / ((k : ℝ) + 1) - ((k : ℝ) + x) / (((k : ℝ) + x) ^ 2 + y ^ 2) := by
  unfold digammaTerm
  rw [Complex.sub_re]
  have h1 : ((((k + 1 : ℕ) : ℂ))⁻¹).re = 1 / ((k : ℝ) + 1) := by
    have : ((k + 1 : ℕ) : ℂ) = (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]
  have h2 : ((((x : ℂ) + (y : ℂ) * I) + (k : ℂ))⁻¹).re = ((k : ℝ) + x) / (((k : ℝ) + x) ^ 2 + y ^ 2) := by
    rw [Complex.inv_re, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.natCast_re,
      Complex.add_im, Complex.mul_im, zero_add, Complex.natCast_im]
    ring
  rw [h1, h2]
theorem digammaTerm_tail_pt {x y u N : ℝ} (hx1 : 1 ≤ x) (hx2 : x ≤ 3 / 2)
    (hN_pos : 0 < N) (hu_ge_N : N ≤ u) :
    1 / (u + 1) - (u + x) / ((u + x) ^ 2 + y ^ 2) ≤
      (1 / 2 + y ^ 2 / N) * (1 / (u * (u + 1))) := by
  have hu_pos : 0 < u := hN_pos.trans_le hu_ge_N
  have hden_pos : 0 < (u + x) ^ 2 + y ^ 2 := by positivity
  have hrewrite : 1 / (u + 1) - (u + x) / ((u + x) ^ 2 + y ^ 2) =
      (u + x) * (x - 1) / ((u + 1) * ((u + x) ^ 2 + y ^ 2)) +
      y ^ 2 / ((u + 1) * ((u + x) ^ 2 + y ^ 2)) := by
    field_simp [(by linarith : u + 1 ≠ 0), hden_pos.ne']; ring
  rw [hrewrite]
  have h1 : (u + x) * (x - 1) / ((u + 1) * ((u + x) ^ 2 + y ^ 2)) ≤ (1 / 2) / (u * (u + 1)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hux : u ≤ u + x := by linarith
    have hxm : x - 1 ≤ 1 / 2 := by linarith
    have hsq1 : u * (u + x) ≤ (u + x) ^ 2 + y ^ 2 := by nlinarith [sq_nonneg y]
    have hmul1 : (u + x) * (x - 1) * (u * (u + 1)) ≤ (1 / 2) * (u * (u + x)) * (u + 1) := by
      have : (x - 1) * (u * (u + x) * (u + 1)) ≤ (1 / 2) * (u * (u + x) * (u + 1)) :=
        mul_le_mul_of_nonneg_right hxm (by positivity)
      linarith
    have hmul2 : (1 / 2) * (u * (u + x)) * (u + 1) ≤ (1 / 2) * ((u + 1) * ((u + x) ^ 2 + y ^ 2)) := by
      have := mul_le_mul_of_nonneg_left hsq1 (show (0 : ℝ) ≤ (1 / 2) * (u + 1) by positivity)
      linarith
    exact hmul1.trans hmul2
  have h2 : y ^ 2 / ((u + 1) * ((u + x) ^ 2 + y ^ 2)) ≤ (y ^ 2 / N) / (u * (u + 1)) := by
    have hsq : u ^ 2 ≤ (u + x) ^ 2 + y ^ 2 := by nlinarith [sq_nonneg y]
    have hstep1 : y ^ 2 / ((u + 1) * ((u + x) ^ 2 + y ^ 2)) ≤ y ^ 2 / ((u + 1) * u ^ 2) :=
      div_le_div_of_nonneg_left (sq_nonneg y) (by positivity)
        (mul_le_mul_of_nonneg_left hsq (by linarith))
    have hstep2 : y ^ 2 / ((u + 1) * u ^ 2) ≤ (y ^ 2 / N) / (u * (u + 1)) := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : N * (u * (u + 1)) ≤ u ^ 2 * (u + 1) := by
        have := mul_le_mul_of_nonneg_right hu_ge_N (show (0 : ℝ) ≤ u * (u + 1) by positivity)
        linarith
      have := mul_le_mul_of_nonneg_left this (sq_nonneg y)
      linarith
    exact hstep1.trans hstep2
  exact (add_le_add h1 h2).trans_eq (by ring)
theorem re_digamma_head_le {x y : ℝ} {N : ℕ} (hx1 : 1 ≤ x) (hN4 : 4 ≤ N)
    (hN_le : (N : ℝ) ≤ 4 + 2 * |y|) :
    (∑ k ∈ Finset.range N, (digammaTerm k ((x : ℂ) + (y : ℂ) * I)).re) ≤
      7 / 10 + Real.log (4 + 2 * |y|) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hpt : ∀ k ∈ Finset.range N, (digammaTerm k ((x : ℂ) + (y : ℂ) * I)).re ≤ 1 / ((k : ℝ) + 1) := fun k _ => by
    rw [digammaTerm_re_eq x y k]
    have hnn : 0 ≤ ((k : ℝ) + x) / (((k : ℝ) + x) ^ 2 + y ^ 2) := by positivity
    linarith only [hnn]
  have hs1 := (Finset.sum_le_sum hpt).trans (harmonic_sum_le_seven_tenths_add_log hN4)
  have hlog := Real.log_le_log hN_pos hN_le
  linarith only [hs1, hlog]
theorem re_digamma_tail_le {x y : ℝ} {N : ℕ} (hx1 : 1 ≤ x) (hx2 : x ≤ 3 / 2)
    (hN4 : 4 ≤ N) (hN_gt : 2 * |y| < (N : ℝ))
    (hre_summ : Summable (fun k : ℕ => (digammaTerm k ((x : ℂ) + (y : ℂ) * I)).re)) :
    (∑' m : ℕ, (digammaTerm (m + N) ((x : ℂ) + (y : ℂ) * I)).re) ≤ 3 / 8 := by
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hN_ge4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
  have htel := tsum_inv_mul_succ_le hN1
  have hdom_summ : Summable (fun m : ℕ =>
      (1 / 2 + y ^ 2 / (N : ℝ)) * (1 / (((N + m : ℕ) : ℝ) * (((N + m : ℕ) : ℝ) + 1)))) :=
    htel.1.mul_left _
  have hpt : ∀ m : ℕ, (digammaTerm (m + N) ((x : ℂ) + (y : ℂ) * I)).re ≤
      (1 / 2 + y ^ 2 / (N : ℝ)) * (1 / (((N + m : ℕ) : ℝ) * (((N + m : ℕ) : ℝ) + 1))) := fun m => by
    rw [digammaTerm_re_eq x y (m + N)]
    have hu_eq : ((m + N : ℕ) : ℝ) = ((N + m : ℕ) : ℝ) := by push_cast; ring
    rw [hu_eq]
    exact digammaTerm_tail_pt hx1 hx2 hN_pos (by exact_mod_cast (show N ≤ N + m by omega))
  have hre_shift : Summable (fun m : ℕ => (digammaTerm (m + N) ((x : ℂ) + (y : ℂ) * I)).re) :=
    hre_summ.comp_injective (add_left_injective N)
  have hts : (∑' m : ℕ, (digammaTerm (m + N) ((x : ℂ) + (y : ℂ) * I)).re) ≤
      (1 / 2 + y ^ 2 / (N : ℝ)) * (1 / (N : ℝ)) := by
    have h := hre_shift.tsum_le_tsum hpt hdom_summ
    rw [tsum_mul_left, htel.2] at h
    exact h
  have hyN : 4 * y ^ 2 ≤ (N : ℝ) ^ 2 := by
    have h1 : (2 * |y|) ^ 2 ≤ (N : ℝ) ^ 2 := by
      have := mul_self_le_mul_self (by positivity) hN_gt.le
      simpa [sq] using this
    have h2 : (2 * |y|) ^ 2 = 4 * y ^ 2 := by rw [mul_pow, sq_abs]; ring
    linarith only [h1, h2]
  have hbd : (1 / 2 + y ^ 2 / (N : ℝ)) * (1 / (N : ℝ)) ≤ 3 / 8 := by
    have h1 : (1 / 2 : ℝ) * (1 / (N : ℝ)) ≤ 1 / 8 := by
      have hinv : (1 / (N : ℝ)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ hN_pos (by norm_num : (0 : ℝ) < 4)]; linarith only [hN_ge4]
      linarith only [hinv]
    have h2 : (y ^ 2 / (N : ℝ)) * (1 / (N : ℝ)) ≤ 1 / 4 := by
      rw [mul_one_div, div_div, ← sq, div_le_iff₀ (sq_pos_of_pos hN_pos)]
      linarith only [hyN]
    have hexp : (1 / 2 + y ^ 2 / (N : ℝ)) * (1 / (N : ℝ)) =
        (1 / 2 : ℝ) * (1 / (N : ℝ)) + (y ^ 2 / (N : ℝ)) * (1 / (N : ℝ)) := by ring
    linarith only [hexp, h1, h2]
  exact hts.trans hbd
theorem re_digamma_le_of_re_Icc {x y : ℝ} (hx1 : 1 ≤ x) (hx2 : x ≤ 3 / 2) :
    (Complex.digamma ((x : ℂ) + (y : ℂ) * I)).re ≤
      Real.log (4 + 2 * |y|) + 43 / 40 - Real.eulerMascheroniConstant := by
  have hz : 0 < ((x : ℂ) + (y : ℂ) * I).re := by simp; linarith
  rw [digamma_eq_digammaSeries hz]
  unfold digammaSeries
  rw [Complex.add_re, Complex.neg_re, Complex.ofReal_re]
  have hsumm := summable_digammaTerm hz
  have hre_has : HasSum (fun k : ℕ => (digammaTerm k ((x : ℂ) + (y : ℂ) * I)).re)
      (∑' k : ℕ, digammaTerm k ((x : ℂ) + (y : ℂ) * I)).re :=
    Complex.hasSum_re hsumm.hasSum
  rw [← hre_has.tsum_eq]
  have hre_summ : Summable (fun k : ℕ => (digammaTerm k ((x : ℂ) + (y : ℂ) * I)).re) :=
    hre_has.summable
  obtain ⟨N, hN_eq⟩ : ∃ N : ℕ, N = Nat.floor (2 * |y|) + 4 := ⟨_, rfl⟩
  have hN4 : 4 ≤ N := by omega
  have hN_gt : 2 * |y| < (N : ℝ) := by
    rw [hN_eq]; push_cast; linarith [Nat.lt_floor_add_one (2 * |y|)]
  have hN_le : (N : ℝ) ≤ 4 + 2 * |y| := by
    rw [hN_eq]; push_cast; linarith [Nat.floor_le (show 0 ≤ 2 * |y| by positivity)]
  rw [← hre_summ.sum_add_tsum_nat_add N]
  have hhead := re_digamma_head_le hx1 hN4 hN_le
  have htail := re_digamma_tail_le hx1 hx2 hN4 hN_gt hre_summ
  linarith only [hhead, htail]
theorem two_mul_re_logDeriv_gammaFactor_two_le {f : ℕ} (ψ : DirichletCharacter ℂ f) (u : ℝ) :
    2 * (deriv (DirichletCharacter.gammaFactor ψ) ((2 : ℂ) + (u : ℂ) * I) /
          DirichletCharacter.gammaFactor ψ ((2 : ℂ) + (u : ℂ) * I)).re ≤
      Real.log (4 + |u|) - 63 / 100 := by
  have hs_pos : 0 < ((2 : ℂ) + (u : ℂ) * I).re := by simp
  rw [logDeriv_gammaFactor_eq ψ hs_pos]
  have hpi := log_pi_gt_11447
  have hgam := eulerMascheroniConstant_gt_57_div_100
  have h2abs : 2 * |u / 2| = |u| := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
  split_ifs
  · have harg : ((2 : ℂ) + (u : ℂ) * I) / 2 = ((1 : ℝ) : ℂ) + ((u / 2 : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [harg, Complex.add_re, Complex.div_ofNat_re, Complex.neg_re, Complex.ofReal_re,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
    have hd := re_digamma_le_of_re_Icc (x := 1) (y := u / 2) le_rfl (by norm_num)
    rw [h2abs] at hd
    linarith
  · have harg : (((2 : ℂ) + (u : ℂ) * I) + 1) / 2 = ((3 / 2 : ℝ) : ℂ) + ((u / 2 : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [harg, Complex.add_re, Complex.div_ofNat_re, Complex.neg_re, Complex.ofReal_re,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
    have hd := re_digamma_le_of_re_Icc (x := 3 / 2) (y := u / 2) (by norm_num) le_rfl
    rw [h2abs] at hd
    linarith
def primeLogM100 (p : ℕ) : ℕ :=
  match p with
  | 2 => 694 | 3 => 1099 | 5 => 1610 | 7 => 1946
  | 11 => 2398 | 13 => 2565 | 17 => 2834 | 19 => 2945
  | 23 => 3136 | 29 => 3368 | 31 => 3434 | 37 => 3611
  | 41 => 3714 | 43 => 3762 | 47 => 3851 | 53 => 3971
  | 59 => 4078 | 61 => 4111 | 67 => 4205 | 71 => 4263
  | 73 => 4291 | 79 => 4370 | 83 => 4419 | 89 => 4489
  | 97 => 4575 | _ => 5000
def expTaylor17Nat (m : ℕ) : ℕ :=
  ((List.range 17).map fun j =>
    m ^ j * 1000 ^ (16 - j) * (Nat.factorial 16 / Nat.factorial j)).sum
theorem expTaylor17Nat_div_eq_finset (m : ℕ) :
    (expTaylor17Nat m : ℝ) / ((Nat.factorial 16 : ℝ) * (1000 : ℝ) ^ 16) =
      ∑ j ∈ Finset.range 17, ((m : ℝ) / 1000) ^ j / (Nat.factorial j : ℝ) := by
  have hlist : ∀ n : ℕ, ∀ f : ℕ → ℕ,
      (((List.range n).map f).sum : ℝ) = ∑ j ∈ Finset.range n, (f j : ℝ) := fun n f => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        Nat.cast_add, ih, Finset.sum_range_succ]
  unfold expTaylor17Nat
  rw [hlist 17, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj16 : j ≤ 16 := by have := Finset.mem_range.mp hj; omega
  have hdvd : Nat.factorial j ∣ Nat.factorial 16 := Nat.factorial_dvd_factorial hj16
  have hfac_cast : ((Nat.factorial 16 / Nat.factorial j : ℕ) : ℝ) =
      (Nat.factorial 16 : ℝ) / (Nat.factorial j : ℝ) := by
    rw [Nat.cast_div hdvd (by exact_mod_cast (Nat.factorial_pos j).ne')]
  push_cast
  rw [hfac_cast, div_pow]
  have h1000 : (1000 : ℝ) ^ (16 - j) * (1000 : ℝ) ^ j = (1000 : ℝ) ^ 16 := by
    rw [← pow_add, Nat.sub_add_cancel hj16]
  have hfac16_ne : (Nat.factorial 16 : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos 16).ne'
  have hfacj_ne : (Nat.factorial j : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
  have h1000_ne : (1000 : ℝ) ^ 16 ≠ 0 := by positivity
  have h1000j_ne : (1000 : ℝ) ^ j ≠ 0 := by positivity
  field_simp [hfac16_ne, hfacj_ne, h1000_ne, h1000j_ne]
  rw [← h1000]; ring
theorem log_le_of_expTaylor17Nat {x m : ℕ} (hx : 0 < x)
    (h : x * Nat.factorial 16 * 1000 ^ 16 ≤ expTaylor17Nat m) :
    Real.log (x : ℝ) ≤ (m : ℝ) / 1000 := by
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  rw [Real.log_le_iff_le_exp hxR]
  have hR : (x : ℝ) * ((Nat.factorial 16 : ℝ) * (1000 : ℝ) ^ 16) ≤ (expTaylor17Nat m : ℝ) := by
    have h' : ((x * Nat.factorial 16 * 1000 ^ 16 : ℕ) : ℝ) ≤ (expTaylor17Nat m : ℝ) := by exact_mod_cast h
    push_cast at h'
    linarith only [h']
  have h1 : (x : ℝ) ≤ (expTaylor17Nat m : ℝ) / ((Nat.factorial 16 : ℝ) * (1000 : ℝ) ^ 16) := by
    rw [le_div_iff₀ (by positivity)]
    exact hR
  rw [expTaylor17Nat_div_eq_finset] at h1
  exact h1.trans (Real.sum_le_exp_of_nonneg (by positivity) 17)
def isPowOfAux : ℕ → ℕ → ℕ → Bool
  | 0, _, m => decide (m = 1)
  | fuel + 1, p, m =>
    if m = 1 then true
    else if Nat.mod m p = 0 then isPowOfAux fuel p (m / p)
    else false
theorem isPowOfAux_of_pow (p : ℕ) (hp : 2 ≤ p) : ∀ (k fuel : ℕ), k ≤ fuel → isPowOfAux fuel p (p ^ k) = true
  | 0, 0, _ => by simp [isPowOfAux]
  | 0, fuel + 1, _ => by simp [isPowOfAux]
  | k + 1, 0, h => by omega
  | k + 1, fuel + 1, h => by
    have hne : p ^ (k + 1) ≠ 1 := by
      have : 2 ≤ p ^ (k + 1) := le_trans hp (Nat.le_self_pow (Nat.succ_ne_zero k) p)
      omega
    have hmod : Nat.mod (p ^ (k + 1)) p = 0 := by
      rw [pow_succ]; exact Nat.mul_mod_left _ _
    have hdiv : p ^ (k + 1) / p = p ^ k := by
      rw [pow_succ]; exact Nat.mul_div_cancel _ (by omega)
    simp only [isPowOfAux, hne, ↓reduceIte, hmod, hdiv]
    exact isPowOfAux_of_pow p hp k fuel (by omega)
def vmTermScaled (n : ℕ) : ℕ :=
  if n ≤ 1 then 0
  else
    let p := n.minFac
    if isPowOfAux 7 p n then (primeLogM100 p * 10000000 + n * n - 1) / (n * n) else 0
def primes100 : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]
theorem vmSum100NatChecked : ((List.range 101).map vmTermScaled).sum ≤ 5650000000 := by decide +kernel
theorem primeLog100ExpChecked :
    primes100.all (fun p => decide (p * Nat.factorial 16 * 1000 ^ 16 ≤ expTaylor17Nat (primeLogM100 p))) = true := by
  decide +kernel
theorem mem_primes100_of_prime {p : ℕ} (hp : p.Prime) (hp100 : p ≤ 100) : p ∈ primes100 := by
  have hall : ((List.range 101).all fun q => !Nat.Prime q || q ∈ primes100) = true := by decide +kernel
  have hmem : p ∈ List.range 101 := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp hall p hmem
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at h
  exact h.resolve_left (not_not.mpr hp)
theorem log_le_primeLogUB100 {p : ℕ} (hp : p.Prime) (hp100 : p ≤ 100) :
    Real.log (p : ℝ) ≤ (primeLogM100 p : ℝ) / 1000 := by
  have h := List.all_eq_true.mp primeLog100ExpChecked p (mem_primes100_of_prime hp hp100)
  simp only [decide_eq_true_eq] at h
  exact log_le_of_expTaylor17Nat hp.pos h
theorem vonMangoldt_div_sq_le_vmTermScaled {n : ℕ} (hn100 : n ≤ 100) :
    ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2 ≤ (vmTermScaled n : ℝ) / (10000000000 : ℝ) := by
  unfold vmTermScaled
  by_cases hn1 : n ≤ 1
  · rw [ite_eq_left hn1]
    have h0 : ArithmeticFunction.vonMangoldt n = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn1 with rfl | rfl
      · exact ArithmeticFunction.map_zero
      · exact ArithmeticFunction.vonMangoldt_apply_one
    simp [h0]
  · rw [ite_eq_right hn1]
    have hne1 : n ≠ 1 := by omega
    set p := n.minFac
    have hp : p.Prime := Nat.minFac_prime hne1
    by_cases hpp : IsPrimePow n
    · have hpp_orig : IsPrimePow n := hpp
      obtain ⟨q, k, hq, hk, hqk⟩ := hpp
      have hqp : q.Prime := hq.nat_prime
      have hpeq : p = q := by
        have hdvd_pow : p ∣ q ^ k := by rw [hqk]; exact Nat.minFac_dvd n
        have hdvd_q : p ∣ q := hp.dvd_of_dvd_pow hdvd_pow
        exact ((Nat.dvd_prime hqp).mp hdvd_q).resolve_left hp.ne_one
      subst hpeq
      have hk7 : k ≤ 7 := by
        by_contra hgt
        have h8 : 8 ≤ k := by omega
        have h2p : 2 ≤ p := hp.two_le
        have hpow : 2 ^ 8 ≤ p ^ k :=
          le_trans (Nat.pow_le_pow_right (by norm_num) h8) (Nat.pow_le_pow_left h2p k)
        rw [hqk] at hpow; omega
      have hisp : isPowOfAux 7 p n = true := by
        rw [← hqk]; exact isPowOfAux_of_pow p hp.two_le k 7 hk7
      dsimp only
      rw [ite_eq_left hisp]
      have hvm : ArithmeticFunction.vonMangoldt n = Real.log (p : ℝ) := by
        rw [ArithmeticFunction.vonMangoldt_apply, ite_eq_left hpp_orig]
      have hp100 : p ≤ 100 := (Nat.minFac_le (by omega)).trans hn100
      rw [hvm]
      have hlog := log_le_primeLogUB100 hp hp100
      have hceil : primeLogM100 p * 10000000 ≤
          ((primeLogM100 p * 10000000 + n * n - 1) / (n * n)) * (n * n) := by
        have hnn_pos : 0 < n * n := Nat.mul_pos (by omega) (by omega)
        have hdiv := Nat.div_add_mod (primeLogM100 p * 10000000 + n * n - 1) (n * n)
        rw [mul_comm] at hdiv
        have hmod := Nat.mod_lt (primeLogM100 p * 10000000 + n * n - 1) hnn_pos
        omega
      have hceilR : (primeLogM100 p : ℝ) * 10000000 ≤
          (((primeLogM100 p * 10000000 + n * n - 1) / (n * n) : ℕ) : ℝ) * ((n : ℝ) ^ 2) := by
        have : ((primeLogM100 p * 10000000 : ℕ) : ℝ) ≤
            ((((primeLogM100 p * 10000000 + n * n - 1) / (n * n)) * (n * n) : ℕ) : ℝ) := by
          exact_mod_cast hceil
        push_cast at this
        simpa [sq] using this
      have h1 : Real.log (p : ℝ) / (n : ℝ) ^ 2 ≤ ((primeLogM100 p : ℝ) / 1000) / (n : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hlog (sq_nonneg _)
      refine h1.trans ?_
      have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos (by exact_mod_cast (by omega : 0 < n))
      rw [div_div, div_le_div_iff₀ (mul_pos (by norm_num) hn_pos) (by norm_num : (0 : ℝ) < 10000000000)]
      linarith only [hceilR]
    · rw [ArithmeticFunction.vonMangoldt_apply, ite_eq_right hpp, zero_div]
      positivity
theorem tsum_vonMangoldt_div_sq_tail_le :
    Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2) ∧
    (∑' m : ℕ, ArithmeticFunction.vonMangoldt (m + 101) / ((m + 101 : ℕ) : ℝ) ^ 2) ≤ 60 / 1000 := by
  have hsumm : Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2) := by
    have h := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (2 : ℂ)) (by simp)
    refine h.norm.congr fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · simp only [LSeries.term, hn, ↓reduceIte, norm_div, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
      norm_cast
  refine ⟨hsumm, ?_⟩
  have hanti : AntitoneOn (fun t : ℝ => Real.log t / t ^ 2) (Set.Ici 3) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 3) ?_ ?_ ?_
    · intro t ht
      have ht0 : (t : ℝ) ≠ 0 := by linarith [Set.mem_Ici.mp ht]
      exact ((Real.continuousAt_log ht0).div (continuousAt_id.pow 2) (pow_ne_zero 2 ht0)).continuousWithinAt
    · intro t ht
      have ht0 : (t : ℝ) ≠ 0 := by linarith [Set.mem_Ici.mp (interior_subset ht)]
      exact ((Real.hasDerivAt_log ht0).div (hasDerivAt_pow 2 t) (pow_ne_zero 2 ht0)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht3 : 3 ≤ t := Set.mem_Ici.mp (interior_subset ht)
      have ht0 : t ≠ 0 := by linarith
      have hd := (Real.hasDerivAt_log ht0).div (hasDerivAt_pow 2 t) (pow_ne_zero 2 ht0)
      change deriv (Real.log / fun x : ℝ => x ^ 2) t ≤ 0
      rw [hd.deriv]
      have hlog1 : 1 ≤ Real.log t := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        linarith [Real.exp_one_lt_d9]
      have heq : (t⁻¹ * t ^ 2 - Real.log t * ((2 : ℕ) * t ^ (2 - 1))) / (t ^ 2) ^ 2 = (1 - 2 * Real.log t) / t ^ 3 := by
        push_cast; norm_num; field_simp [ht0]
      rw [heq]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have hcont_log_div_sq : ∀ {a b : ℝ}, 3 ≤ a → a ≤ b →
      IntervalIntegrable (fun t : ℝ => Real.log t / t ^ 2) volume a b := fun {a b} ha hab => by
    have hc : ContinuousOn (fun t : ℝ => Real.log t / t ^ 2) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      intro t ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      exact ((Real.continuousAt_log ht0).div (continuousAt_id.pow 2) (pow_ne_zero 2 ht0)).continuousWithinAt
    exact hc.intervalIntegrable
  have hstep_int : ∀ m : ℕ,
      ArithmeticFunction.vonMangoldt (m + 101) / ((m + 101 : ℕ) : ℝ) ^ 2 ≤
        ∫ t in ((m + 100 : ℕ) : ℝ)..((m + 101 : ℕ) : ℝ), Real.log t / t ^ 2 := fun m => by
    have hvm_le : ArithmeticFunction.vonMangoldt (m + 101) ≤ Real.log ((m + 101 : ℕ) : ℝ) :=
      ArithmeticFunction.vonMangoldt_le_log
    have h1 : ArithmeticFunction.vonMangoldt (m + 101) / ((m + 101 : ℕ) : ℝ) ^ 2 ≤
        Real.log ((m + 101 : ℕ) : ℝ) / ((m + 101 : ℕ) : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hvm_le (sq_nonneg _)
    refine h1.trans ?_
    have hle : ((m + 100 : ℕ) : ℝ) ≤ ((m + 101 : ℕ) : ℝ) := by exact_mod_cast (show m + 100 ≤ m + 101 by omega)
    have hge3 : (3 : ℝ) ≤ ((m + 100 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ m + 100 by omega)
    have hci := hcont_log_div_sq hge3 hle
    have hmono := intervalIntegral.integral_mono_on hle intervalIntegrable_const hci fun t ht =>
      hanti (Set.mem_Ici.mpr (hge3.trans ht.1)) (Set.mem_Ici.mpr ((hge3.trans ht.1).trans ht.2)) ht.2
    have hconst : ∫ _ in ((m + 100 : ℕ) : ℝ)..((m + 101 : ℕ) : ℝ),
        Real.log ((m + 101 : ℕ) : ℝ) / ((m + 101 : ℕ) : ℝ) ^ 2 =
        Real.log ((m + 101 : ℕ) : ℝ) / ((m + 101 : ℕ) : ℝ) ^ 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      push_cast; ring
    linarith
  have hpart : ∀ K : ℕ,
      (∑ m ∈ Finset.range K, ArithmeticFunction.vonMangoldt (m + 101) / ((m + 101 : ℕ) : ℝ) ^ 2) ≤
        (Real.log 100 + 1) / 100 := fun K => by
    have htel : (∑ m ∈ Finset.range K, ∫ t in ((m + 100 : ℕ) : ℝ)..((m + 101 : ℕ) : ℝ), Real.log t / t ^ 2) =
        ∫ t in (100 : ℝ)..((K + 100 : ℕ) : ℝ), Real.log t / t ^ 2 := by
      induction K with
      | zero => simp
      | succ K ih =>
        rw [Finset.sum_range_succ, ih]
        have h1 := hcont_log_div_sq (a := (100 : ℝ)) (b := ((K + 100 : ℕ) : ℝ)) (by norm_num)
          (by exact_mod_cast (show 100 ≤ K + 100 by omega))
        have h2 := hcont_log_div_sq (a := ((K + 100 : ℕ) : ℝ)) (b := ((K + 101 : ℕ) : ℝ))
          (by exact_mod_cast (show 3 ≤ K + 100 by omega))
          (by exact_mod_cast (show K + 100 ≤ K + 101 by omega))
        have heq_idx : K + 1 + 100 = K + 101 := by omega
        rw [heq_idx]
        exact intervalIntegral.integral_add_adjacent_intervals h1 h2
    have hs1 := (Finset.sum_le_sum fun m (_ : m ∈ Finset.range K) => hstep_int m).trans_eq htel
    refine hs1.trans ?_
    have hleK : (100 : ℝ) ≤ ((K + 100 : ℕ) : ℝ) := by exact_mod_cast (show 100 ≤ K + 100 by omega)
    have hd : ∀ t ∈ Set.uIcc (100 : ℝ) ((K + 100 : ℕ) : ℝ),
        HasDerivAt (fun x : ℝ => -((Real.log x + 1) / x)) (Real.log t / t ^ 2) t := fun t ht => by
      rw [Set.uIcc_of_le hleK] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hdiv := (((Real.hasDerivAt_log ht0).add_const (1 : ℝ)).div (hasDerivAt_id t) ht0).neg
      refine hdiv.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl) |>.congr_deriv ?_
      simp only [id_eq]; field_simp [ht0]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont_log_div_sq (by norm_num) hleK)]
    have hnn : 0 ≤ (Real.log ((K + 100 : ℕ) : ℝ) + 1) / ((K + 100 : ℕ) : ℝ) :=
      div_nonneg (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ ((K + 100 : ℕ) : ℝ))]) (by linarith)
    linarith
  have hts_le : (∑' m : ℕ, ArithmeticFunction.vonMangoldt (m + 101) / ((m + 101 : ℕ) : ℝ) ^ 2) ≤
      (Real.log 100 + 1) / 100 := by
    have hsh := hsumm.comp_injective (add_left_injective 101)
    exact Real.tsum_le_of_sum_range_le (fun m => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (sq_nonneg _)) hpart
  refine hts_le.trans ?_
  have hlog100 : Real.log (100 : ℝ) ≤ 47 / 10 := by
    have hnat : 100 * Nat.factorial 16 * 1000 ^ 16 ≤ expTaylor17Nat 4700 := by decide +kernel
    have h := log_le_of_expTaylor17Nat (by norm_num : 0 < 100) hnat
    norm_num at h
    exact h
  linarith
theorem norm_logDeriv_LFunction_two_le {f : ℕ} [NeZero f]
    (χ : DirichletCharacter ℂ f) (u : ℝ) :
    2 * ‖deriv (DirichletCharacter.LFunction χ) ((2 : ℂ) + (u : ℂ) * I) /
          DirichletCharacter.LFunction χ ((2 : ℂ) + (u : ℂ) * I)‖ ≤ 125 / 100 := by
  set s : ℂ := (2 : ℂ) + (u : ℂ) * I
  have hs1 : 1 < s.re := by simp [s]
  have hs2 : s.re = 2 := by simp [s]
  have hL := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs1
  rw [← DirichletCharacter.LFunction_eq_LSeries χ hs1,
    ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs1] at hL
  have hnorm_eq : ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ =
      ‖LSeries ((fun n : ℕ => χ n) * (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) s‖ := by
    rw [← norm_neg, ← neg_div, ← hL]
  rw [hnorm_eq]
  have hsum_norm : Summable (fun n : ℕ => ‖LSeries.term ((fun n : ℕ => χ n) *
      (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) s n‖) :=
    (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs1).norm
  obtain ⟨hvm_summ, htail⟩ := tsum_vonMangoldt_div_sq_tail_le
  have hpt : ∀ n : ℕ, ‖LSeries.term ((fun n : ℕ => χ n) *
      (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) s n‖ ≤
      ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2 := fun n => by
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
      simp only [LSeries.term, hn, ↓reduceIte, Pi.mul_apply, norm_div, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos hn_pos, hs2]
      have hχ1 : ‖χ n‖ ≤ 1 := χ.norm_le_one n
      rw [show (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ (2 : ℕ) by norm_cast]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg hχ1) (sq_nonneg _)
  have hts : ‖LSeries ((fun n : ℕ => χ n) * (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) s‖ ≤
      ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2 :=
    (norm_tsum_le_tsum_norm hsum_norm).trans (hsum_norm.tsum_le_tsum hpt hvm_summ)
  rw [← hvm_summ.sum_add_tsum_nat_add 101] at hts
  have hhead : (∑ n ∈ Finset.range 101, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2) ≤ 565 / 1000 := by
    have hs : (∑ n ∈ Finset.range 101, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2) ≤
        ∑ n ∈ Finset.range 101, (vmTermScaled n : ℝ) / (10000000000 : ℝ) :=
      Finset.sum_le_sum fun n hn =>
        vonMangoldt_div_sq_le_vmTermScaled (by have := Finset.mem_range.mp hn; omega)
    have hlist : ∀ m : ℕ, (∑ k ∈ Finset.range m, (vmTermScaled k : ℝ)) =
        (((List.range m).map vmTermScaled).sum : ℝ) := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append, List.sum_append,
          List.map_singleton, List.sum_singleton, Nat.cast_add]
    rw [← Finset.sum_div, hlist 101] at hs
    have hnatR : ((((List.range 101).map vmTermScaled).sum : ℕ) : ℝ) ≤ (5650000000 : ℝ) := by
      exact_mod_cast vmSum100NatChecked
    have hdiv : ((((List.range 101).map vmTermScaled).sum : ℕ) : ℝ) / (10000000000 : ℝ) ≤ 565 / 1000 := by
      linarith only [hnatR]
    exact hs.trans hdiv
  linarith
theorem hadamard_poisson_sigma_two {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (hPrimLine : BuchstabSwitchingK2.CitedPremises.PrimitiveDirichletLZerosOnLine)
    (u : ℝ) (S : Finset ℂ)
    (hS : ∀ ρ ∈ S, ρ.re = 1 / 2 ∧ DirichletCharacter.LFunction ψ ρ = 0) :
    ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
        (3 / ((3 / 2 : ℝ) ^ 2 + (u - ρ.im) ^ 2)) ≤
      Real.log (f : ℝ) + Real.log (4 + |u|) + 62 / 100 := by
  have hpois := hadamard_poisson_primitive ψ hprim hψ hPrimLine (σ := 2) (by norm_num) u S hS
  have hLne : DirichletCharacter.LFunction ψ ((2 : ℂ) + (u : ℂ) * I) ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) (by simp)
  have h2_cast : ((2 : ℝ) : ℂ) = (2 : ℂ) := by norm_num
  rw [h2_cast, completedLFunction_logDeriv_eq_right' ψ hψ (by simp) hLne, Complex.add_re] at hpois
  have hgam := two_mul_re_logDeriv_gammaFactor_two_le ψ u
  have hLbd := norm_logDeriv_LFunction_two_le ψ u
  have hreL : (deriv (DirichletCharacter.LFunction ψ) ((2 : ℂ) + (u : ℂ) * I) /
      DirichletCharacter.LFunction ψ ((2 : ℂ) + (u : ℂ) * I)).re ≤
      ‖deriv (DirichletCharacter.LFunction ψ) ((2 : ℂ) + (u : ℂ) * I) /
        DirichletCharacter.LFunction ψ ((2 : ℂ) + (u : ℂ) * I)‖ := Complex.re_le_norm _
  have hsimp : ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
        (3 / ((3 / 2 : ℝ) ^ 2 + (u - ρ.im) ^ 2)) =
      ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
        (2 * (2 - 1 / 2) / ((2 - 1 / 2) ^ 2 + (u - ρ.im) ^ 2)) := by
    refine Finset.sum_congr rfl fun _ _ => by norm_num
  rw [hsimp]
  linarith
end SwitchedExplicitProto
namespace SwitchedAbelPrimeProto
open Real Complex Finset MeasureTheory Set Filter
open scoped BigOperators Classical Topology
theorem log_four_add_abs_shift {t δ : ℝ} (hδ : 0 ≤ δ) :
    Real.log (4 + |t| + δ) ≤ Real.log (4 + |t|) + Real.log (1 + δ / 4) := by
  have h4t : 0 < 4 + |t| := by linarith [abs_nonneg t]
  have h1d : 0 < 1 + δ / 4 := by linarith
  rw [← Real.log_mul h4t.ne' h1d.ne']
  refine Real.log_le_log (by linarith) ?_
  nlinarith [abs_nonneg t]
theorem local_zero_count_pointwise {f : ℕ} (S : Finset ℂ) (m : ℂ → ℝ)
    (hm : ∀ ρ ∈ S, 0 ≤ m ρ)
    (hPois : ∀ u : ℝ, ∑ ρ ∈ S, m ρ * (3 / ((3 / 2 : ℝ) ^ 2 + (u - ρ.im) ^ 2)) ≤
      Real.log (f : ℝ) + Real.log (4 + |u|) + 62 / 100)
    (t : ℝ) {T : ℝ} (_hT : 0 ≤ T) :
    ∑ ρ ∈ S.filter (fun ρ => |ρ.im - t| ≤ T), m ρ ≤
      (((3 / 2 : ℝ) ^ 2 + T ^ 2) / 3) * (Real.log (f : ℝ) + Real.log (4 + |t|) + 62 / 100) := by
  have hsub : ∑ ρ ∈ S.filter (fun ρ => |ρ.im - t| ≤ T), m ρ * (3 / ((3 / 2 : ℝ) ^ 2 + T ^ 2)) ≤
      ∑ ρ ∈ S, m ρ * (3 / ((3 / 2 : ℝ) ^ 2 + (t - ρ.im) ^ 2)) := by
    refine (Finset.sum_le_sum fun ρ hρ => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun ρ hρ _ =>
        mul_nonneg (hm ρ hρ) (by positivity))
    have hρS := (Finset.mem_filter.mp hρ).1
    have hρT := (Finset.mem_filter.mp hρ).2
    refine mul_le_mul_of_nonneg_left ?_ (hm ρ hρS)
    have hsq : (t - ρ.im) ^ 2 ≤ T ^ 2 := by
      have h1 : |t - ρ.im| ≤ T := by rwa [abs_sub_comm]
      rw [← sq_abs (t - ρ.im)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  rw [← Finset.sum_mul] at hsub
  have hcomb := hsub.trans (hPois t)
  have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ ((3 / 2 : ℝ) ^ 2 + T ^ 2) / 3)
  refine le_trans ?_ hmul
  have : ((3 / 2 : ℝ) ^ 2 + T ^ 2) / 3 * ((∑ ρ ∈ S.filter (fun ρ => |ρ.im - t| ≤ T), m ρ) *
      (3 / ((3 / 2 : ℝ) ^ 2 + T ^ 2))) = ∑ ρ ∈ S.filter (fun ρ => |ρ.im - t| ≤ T), m ρ := by
    field_simp [(by positivity : (3 / 2 : ℝ) ^ 2 + T ^ 2 ≠ 0)]
  linarith
theorem intervalIntegral_finset_sum_continuous {ι : Type*} (S : Finset ι) (g : ι → ℝ → ℝ)
    (hg : ∀ i ∈ S, Continuous (g i)) (a b : ℝ) :
    IntervalIntegrable (fun u : ℝ => ∑ i ∈ S, g i u) volume a b ∧
    ∫ u in a..b, (∑ i ∈ S, g i u) = ∑ i ∈ S, ∫ u in a..b, g i u := by
  induction S using Finset.cons_induction with
  | empty =>
    refine ⟨by simp, by simp⟩
  | cons x s hx ih =>
    have hgx : Continuous (g x) := hg x (Finset.mem_cons_self x s)
    have hgs : ∀ i ∈ s, Continuous (g i) := fun i hi => hg i (Finset.mem_cons_of_mem hi)
    obtain ⟨hint_s, hsum_s⟩ := ih hgs
    have hint_x : IntervalIntegrable (g x) volume a b := hgx.intervalIntegrable a b
    have hfun : (fun u : ℝ => ∑ i ∈ Finset.cons x s hx, g i u) =
        fun u : ℝ => g x u + ∑ i ∈ s, g i u := by
      funext u; exact Finset.sum_cons hx
    rw [hfun]
    refine ⟨hint_x.add hint_s, ?_⟩
    rw [intervalIntegral.integral_add hint_x hint_s, hsum_s, Finset.sum_cons hx]
theorem local_zero_count_integral {f : ℕ} (S : Finset ℂ) (m : ℂ → ℝ)
    (hm : ∀ ρ ∈ S, 0 ≤ m ρ)
    (hPois : ∀ u : ℝ, ∑ ρ ∈ S, m ρ * (3 / ((3 / 2 : ℝ) ^ 2 + (u - ρ.im) ^ 2)) ≤
      Real.log (f : ℝ) + Real.log (4 + |u|) + 62 / 100)
    (hPoisInt : ∀ (t T ext γ : ℝ), 0 ≤ T → 0 < ext → |γ - t| ≤ T →
      2 * (Real.pi - (3 / 2 : ℝ) / ext - (3 / 2 : ℝ) / (2 * T + ext)) ≤
        ∫ u in (t - T - ext)..(t + T + ext), 3 / ((3 / 2 : ℝ) ^ 2 + (u - γ) ^ 2))
    (t : ℝ) {T ext : ℝ} (hT : 0 ≤ T) (hext : 0 < ext)
    (hκ : 0 < Real.pi - (3 / 2 : ℝ) / ext - (3 / 2 : ℝ) / (2 * T + ext)) :
    ∑ ρ ∈ S.filter (fun ρ => |ρ.im - t| ≤ T), m ρ ≤
      ((T + ext) / (Real.pi - (3 / 2 : ℝ) / ext - (3 / 2 : ℝ) / (2 * T + ext))) *
        (Real.log (f : ℝ) + Real.log (4 + |t|) + Real.log (1 + (T + ext) / 4) + 62 / 100) := by
  set aL : ℝ := t - T - ext
  set bR : ℝ := t + T + ext
  have hab : aL ≤ bR := by dsimp [aL, bR]; linarith
  have hcont_term : ∀ ρ : ℂ, Continuous (fun u : ℝ => m ρ * (3 / ((3 / 2 : ℝ) ^ 2 + (u - ρ.im) ^ 2))) := fun ρ =>
    continuous_const.mul (continuous_const.div
      (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
      (fun u => (show (0 : ℝ) < (3 / 2 : ℝ) ^ 2 + (u - ρ.im) ^ 2 by positivity).ne'))
  have hcont_rhs' : Continuous (fun u : ℝ => Real.log (f : ℝ) + Real.log (4 + |u|) + 62 / 100) := by
    refine (continuous_const.add ?_).add continuous_const
    rw [continuous_iff_continuousAt]
    intro u
    exact (Real.continuousAt_log (by linarith [abs_nonneg u])).comp (continuousAt_const.add continuous_abs.continuousAt)
  obtain ⟨hint_sum, hint_swap⟩ := intervalIntegral_finset_sum_continuous S
    (fun ρ u => m ρ * (3 / ((3 / 2 : ℝ) ^ 2 + (u - ρ.im) ^ 2))) (fun ρ _ => hcont_term ρ) aL bR
  have hint_le := intervalIntegral.integral_mono_on hab hint_sum (hcont_rhs'.intervalIntegrable aL bR)
    (fun u _ => hPois u)
  rw [hint_swap] at hint_le
  have hlhs_le : (∑ ρ ∈ S.filter (fun ρ => |ρ.im - t| ≤ T), m ρ) *
      (2 * (Real.pi - (3 / 2 : ℝ) / ext - (3 / 2 : ℝ) / (2 * T + ext))) ≤
      ∑ ρ ∈ S, ∫ u in aL..bR, m ρ * (3 / ((3 / 2 : ℝ) ^ 2 + (u - ρ.im) ^ 2)) := by
    rw [Finset.sum_mul]
    have h1 : ∑ ρ ∈ S.filter (fun ρ => |ρ.im - t| ≤ T),
          m ρ * (2 * (Real.pi - (3 / 2 : ℝ) / ext - (3 / 2 : ℝ) / (2 * T + ext))) ≤
        ∑ ρ ∈ S.filter (fun ρ => |ρ.im - t| ≤ T),
          ∫ u in aL..bR, m ρ * (3 / ((3 / 2 : ℝ) ^ 2 + (u - ρ.im) ^ 2)) := by
      refine Finset.sum_le_sum fun ρ hρ => ?_
      have hρS := (Finset.mem_filter.mp hρ).1
      have hρT := (Finset.mem_filter.mp hρ).2
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hPoisInt t T ext ρ.im hT hext hρT) (hm ρ hρS)
    refine h1.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun ρ hρ _ => ?_)
    exact intervalIntegral.integral_nonneg hab fun u _ => mul_nonneg (hm ρ hρ) (by positivity)
  have hrhs_le : ∫ u in aL..bR, (Real.log (f : ℝ) + Real.log (4 + |u|) + 62 / 100) ≤
      (2 * (T + ext)) * (Real.log (f : ℝ) + Real.log (4 + |t|) + Real.log (1 + (T + ext) / 4) + 62 / 100) := by
    have hpt : ∀ u ∈ Set.Icc aL bR,
        Real.log (f : ℝ) + Real.log (4 + |u|) + 62 / 100 ≤
          Real.log (f : ℝ) + Real.log (4 + |t|) + Real.log (1 + (T + ext) / 4) + 62 / 100 := fun u hu => by
      have hu_abs : |u| ≤ |t| + (T + ext) := by
        have h1 : |u - t| ≤ T + ext := abs_le.mpr ⟨by dsimp [aL] at hu; linarith [hu.1], by dsimp [bR] at hu; linarith [hu.2]⟩
        have h2 : |u| - |t| ≤ |u - t| := abs_sub_abs_le_abs_sub u t
        linarith
      have hlog1 : Real.log (4 + |u|) ≤ Real.log (4 + |t| + (T + ext)) :=
        Real.log_le_log (by linarith [abs_nonneg u]) (by linarith)
      have hlog2 := log_four_add_abs_shift (t := t) (δ := T + ext) (by linarith)
      linarith
    have hm' := intervalIntegral.integral_mono_on hab (hcont_rhs'.intervalIntegrable aL bR)
      (intervalIntegrable_const (μ := volume)) hpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm'
    refine hm'.trans_eq ?_
    dsimp [aL, bR]; ring
  have hcomb : (∑ ρ ∈ S.filter (fun ρ => |ρ.im - t| ≤ T), m ρ) *
      (2 * (Real.pi - (3 / 2 : ℝ) / ext - (3 / 2 : ℝ) / (2 * T + ext))) ≤
      (2 * (T + ext)) * (Real.log (f : ℝ) + Real.log (4 + |t|) + Real.log (1 + (T + ext) / 4) + 62 / 100) :=
    hlhs_le.trans (hint_le.trans hrhs_le)
  rw [div_mul_eq_mul_div, le_div_iff₀ hκ]
  linarith
theorem zero_shell_unit_bound {f : ℕ} (S : Finset ℂ) (m : ℂ → ℝ)
    (hm : ∀ ρ ∈ S, 0 ≤ m ρ)
    (hPois : ∀ u : ℝ, ∑ ρ ∈ S, m ρ * (3 / ((3 / 2 : ℝ) ^ 2 + (u - ρ.im) ^ 2)) ≤
      Real.log (f : ℝ) + Real.log (4 + |u|) + 62 / 100)
    (t : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ∑ ρ ∈ S.filter (fun ρ => R < |ρ.im - t| ∧ |ρ.im - t| ≤ R + 1), m ρ ≤
      (5 / 3 : ℝ) * (Real.log (f : ℝ) + Real.log (4 + |t|) + Real.log (1 + (R + 1) / 4) + 62 / 100) := by
  let S_pos := S.filter (fun ρ => |ρ.im - (t + R + 1 / 2)| ≤ 1 / 2)
  let S_neg := S.filter (fun ρ => |ρ.im - (t - R - 1 / 2)| ≤ 1 / 2)
  have hsub : S.filter (fun ρ => R < |ρ.im - t| ∧ |ρ.im - t| ≤ R + 1) ⊆ S_pos ∪ S_neg := by
    intro ρ hρ
    obtain ⟨hρS, hlt, hle⟩ := Finset.mem_filter.mp hρ
    rw [Finset.mem_union]
    rcases le_or_gt 0 (ρ.im - t) with hnn | hneg
    · left
      rw [abs_of_nonneg hnn] at hlt hle
      exact Finset.mem_filter.mpr ⟨hρS, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · right
      rw [abs_of_neg hneg] at hlt hle
      exact Finset.mem_filter.mpr ⟨hρS, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have h1 : ∑ ρ ∈ S.filter (fun ρ => R < |ρ.im - t| ∧ |ρ.im - t| ≤ R + 1), m ρ ≤
      (∑ ρ ∈ S_pos, m ρ) + (∑ ρ ∈ S_neg, m ρ) := by
    have hle1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun ρ hρ _ => by
      rcases Finset.mem_union.mp hρ with h | h
      · exact hm ρ (Finset.mem_filter.mp h).1
      · exact hm ρ (Finset.mem_filter.mp h).1
    have hdisj_or : ∑ ρ ∈ S_pos ∪ S_neg, m ρ ≤ (∑ ρ ∈ S_pos, m ρ) + (∑ ρ ∈ S_neg, m ρ) := by
      have hu := Finset.sum_union_inter (s₁ := S_pos) (s₂ := S_neg) (f := m)
      have hinter_nn : 0 ≤ ∑ ρ ∈ S_pos ∩ S_neg, m ρ :=
        Finset.sum_nonneg fun ρ hρ => hm ρ (Finset.mem_filter.mp (Finset.mem_inter.mp hρ).1).1
      linarith
    exact hle1.trans hdisj_or
  have hpos_bd : ∑ ρ ∈ S_pos, m ρ ≤
      (5 / 6 : ℝ) * (Real.log (f : ℝ) + Real.log (4 + |t|) + Real.log (1 + (R + 1) / 4) + 62 / 100) := by
    have h := local_zero_count_pointwise S m hm hPois (t + R + 1 / 2) (T := 1 / 2) (by norm_num)
    have hfac : ((3 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2) / 3 = 5 / 6 := by norm_num
    rw [hfac] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have habs : |t + R + 1 / 2| ≤ |t| + (R + 1) := by
      rw [show t + R + 1 / 2 = t + (R + 1 / 2) by ring]
      have := abs_add_le t (R + 1 / 2)
      rw [abs_of_nonneg (by linarith : 0 ≤ R + 1 / 2)] at this
      linarith
    have hlog1 : Real.log (4 + |t + R + 1 / 2|) ≤ Real.log (4 + |t| + (R + 1)) :=
      Real.log_le_log (by linarith [abs_nonneg (t + R + 1 / 2)]) (by linarith)
    have hlog2 := log_four_add_abs_shift (t := t) (δ := R + 1) (by linarith)
    linarith
  have hneg_bd : ∑ ρ ∈ S_neg, m ρ ≤
      (5 / 6 : ℝ) * (Real.log (f : ℝ) + Real.log (4 + |t|) + Real.log (1 + (R + 1) / 4) + 62 / 100) := by
    have h := local_zero_count_pointwise S m hm hPois (t - R - 1 / 2) (T := 1 / 2) (by norm_num)
    have hfac : ((3 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2) / 3 = 5 / 6 := by norm_num
    rw [hfac] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have habs : |t - R - 1 / 2| ≤ |t| + (R + 1) := by
      rw [show t - R - 1 / 2 = t - (R + 1 / 2) by ring]
      have := abs_sub t (R + 1 / 2)
      rw [abs_of_nonneg (by linarith : 0 ≤ R + 1 / 2)] at this
      linarith
    have hlog1 : Real.log (4 + |t - R - 1 / 2|) ≤ Real.log (4 + |t| + (R + 1)) :=
      Real.log_le_log (by linarith [abs_nonneg (t - R - 1 / 2)]) (by linarith)
    have hlog2 := log_four_add_abs_shift (t := t) (δ := R + 1) (by linarith)
    linarith
  linarith
theorem sum_inv_sq_shift_le {TK : ℝ} (hTK : 2 ≤ TK) (N : ℕ) :
    (∑ k ∈ Finset.range N, (1 : ℝ) / (TK + (k : ℝ)) ^ 2) ≤ 1 / (TK - 1) := by
  have hstep : ∀ k : ℕ, (1 : ℝ) / (TK + (k : ℝ)) ^ 2 ≤
      1 / (TK + (k : ℝ) - 1) - 1 / (TK + (k : ℝ)) := fun k => by
    have h1 : 0 < TK + (k : ℝ) - 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h2 : 0 < TK + (k : ℝ) := by linarith
    have heq : 1 / (TK + (k : ℝ) - 1) - 1 / (TK + (k : ℝ)) =
        1 / ((TK + (k : ℝ) - 1) * (TK + (k : ℝ))) := by
      field_simp [h1.ne', h2.ne']; ring
    rw [heq]
    exact div_le_div_of_nonneg_left zero_le_one (mul_pos h1 h2) (by nlinarith)
  have htel : ∀ n : ℕ, (∑ k ∈ Finset.range n, (1 / (TK + (k : ℝ) - 1) - 1 / (TK + (k : ℝ)))) =
      1 / (TK - 1) - 1 / (TK + (n : ℝ) - 1) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]; push_cast; ring
  have h1 := (Finset.sum_le_sum fun k _ => hstep k).trans_eq (htel N)
  have hnn : 0 ≤ 1 / (TK + (N : ℝ) - 1) := div_nonneg zero_le_one (by linarith [Nat.cast_nonneg (α := ℝ) N])
  linarith
theorem sum_log_div_sq_shift_le {TK : ℝ} (hTK : 8 ≤ TK) (N : ℕ) :
    (∑ k ∈ Finset.range N, Real.log (1 + (TK + (k : ℝ) + 1) / 4) / (TK + (k : ℝ)) ^ 2) ≤
      (Real.log (1 + TK / 4) + 2) / (TK - 1) := by
  have hstep : ∀ k : ℕ,
      Real.log (1 + (TK + (k : ℝ) + 1) / 4) / (TK + (k : ℝ)) ^ 2 ≤
        (Real.log (1 + (TK + (k : ℝ) + 1) / 4) + 1) / (TK + (k : ℝ) - 1) -
        (Real.log (1 + (TK + (k : ℝ) + 2) / 4) + 1) / (TK + (k : ℝ)) := fun k => by
    set u : ℝ := TK + (k : ℝ)
    have hu8 : 8 ≤ u := by dsimp [u]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hu1 : 0 < u - 1 := by linarith
    have hu0 : 0 < u := by linarith
    have hlog_step : Real.log (1 + (u + 2) / 4) - Real.log (1 + (u + 1) / 4) ≤ 1 / (u + 5) := by
      have ha : 0 < 1 + (u + 1) / 4 := by linarith
      have hb : 0 < 1 + (u + 2) / 4 := by linarith
      rw [← Real.log_div hb.ne' ha.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos hb ha)
      have heq : (1 + (u + 2) / 4) / (1 + (u + 1) / 4) - 1 = 1 / (u + 5) := by
        field_simp [ha.ne', (by linarith : u + 5 ≠ 0)]; ring
      linarith
    have hlu_nn : 0 ≤ Real.log (1 + (u + 1) / 4) := Real.log_nonneg (by linarith)
    have hrhs1 : (Real.log (1 + (u + 1) / 4) + 1) / (u - 1) - (Real.log (1 + (u + 2) / 4) + 1) / u =
        (Real.log (1 + (u + 1) / 4) + 1) / (u * (u - 1)) -
        (Real.log (1 + (u + 2) / 4) - Real.log (1 + (u + 1) / 4)) / u := by
      field_simp [hu1.ne', hu0.ne']; ring
    rw [hrhs1]
    have h1 : (Real.log (1 + (u + 1) / 4) + 1) / u ^ 2 ≤ (Real.log (1 + (u + 1) / 4) + 1) / (u * (u - 1)) :=
      div_le_div_of_nonneg_left (by linarith) (mul_pos hu0 hu1) (by nlinarith)
    have h2 : (Real.log (1 + (u + 2) / 4) - Real.log (1 + (u + 1) / 4)) / u ≤ 1 / u ^ 2 := by
      calc (Real.log (1 + (u + 2) / 4) - Real.log (1 + (u + 1) / 4)) / u
          ≤ (1 / (u + 5)) / u := div_le_div_of_nonneg_right hlog_step hu0.le
        _ = 1 / (u * (u + 5)) := by rw [div_div]; ring
        _ ≤ 1 / u ^ 2 := div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hu0) (by nlinarith)
    have hsplit : (Real.log (1 + (u + 1) / 4) + 1) / u ^ 2 - 1 / u ^ 2 =
        Real.log (1 + (u + 1) / 4) / u ^ 2 := by ring
    linarith
  have htel : ∀ n : ℕ,
      (∑ k ∈ Finset.range n,
        ((Real.log (1 + (TK + (k : ℝ) + 1) / 4) + 1) / (TK + (k : ℝ) - 1) -
         (Real.log (1 + (TK + (k : ℝ) + 2) / 4) + 1) / (TK + (k : ℝ)))) =
      (Real.log (1 + (TK + 1) / 4) + 1) / (TK - 1) -
      (Real.log (1 + (TK + (n : ℝ) + 1) / 4) + 1) / (TK + (n : ℝ) - 1) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : TK + ((n + 1 : ℕ) : ℝ) + 1 = TK + (n : ℝ) + 2 := by push_cast; ring
      have h2 : TK + ((n + 1 : ℕ) : ℝ) - 1 = TK + (n : ℝ) := by push_cast; ring
      rw [h1, h2]; ring
  have hsum := (Finset.sum_le_sum fun k _ => hstep k).trans_eq (htel N)
  have hnn : 0 ≤ (Real.log (1 + (TK + (N : ℝ) + 1) / 4) + 1) / (TK + (N : ℝ) - 1) := by
    have : 0 ≤ Real.log (1 + (TK + (N : ℝ) + 1) / 4) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
    exact div_nonneg (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hlog_top : Real.log (1 + (TK + 1) / 4) ≤ Real.log (1 + TK / 4) + 1 := by
    have ha : 0 < 1 + TK / 4 := by linarith
    have hb : 0 < 1 + (TK + 1) / 4 := by linarith
    have hsub : Real.log (1 + (TK + 1) / 4) - Real.log (1 + TK / 4) ≤ 1 := by
      rw [← Real.log_div hb.ne' ha.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos hb ha)
      have h2 : (1 + (TK + 1) / 4) / (1 + TK / 4) ≤ 2 := by
        rw [div_le_iff₀ ha]; linarith
      linarith
    linarith
  have hfin : (Real.log (1 + (TK + 1) / 4) + 1) / (TK - 1) ≤ (Real.log (1 + TK / 4) + 2) / (TK - 1) :=
    div_le_div_of_nonneg_right (by linarith) (by linarith)
  linarith
theorem zero_tail_sum_le {f : ℕ} (S : Finset ℂ) (m : ℂ → ℝ) (E : ℝ → ℝ) {V2 TK : ℝ}
    (hm : ∀ ρ ∈ S, 0 ≤ m ρ)
    (hPois : ∀ u : ℝ, ∑ ρ ∈ S, m ρ * (3 / ((3 / 2 : ℝ) ^ 2 + (u - ρ.im) ^ 2)) ≤
      Real.log (f : ℝ) + Real.log (4 + |u|) + 62 / 100)
    (hV2 : 0 ≤ V2) (hTK : 8 ≤ TK)
    (hE_V2 : ∀ τ : ℝ, 0 < τ → E τ ≤ V2 / τ ^ 2)
    (t : ℝ) :
    ∑ ρ ∈ S.filter (fun ρ => TK < |ρ.im - t|), m ρ * E |ρ.im - t| ≤
      ((5 / 3 : ℝ) * V2 / (TK - 1)) *
        (Real.log (f : ℝ) + Real.log (4 + |t|) + Real.log (1 + TK / 4) + 262 / 100) := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ ρ ∈ S, |ρ.im - t| ≤ TK + (N : ℝ) := by
    refine ⟨∑ ρ ∈ S, Nat.ceil |ρ.im - t|, fun ρ hρ => ?_⟩
    have h1 : |ρ.im - t| ≤ (Nat.ceil |ρ.im - t| : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil |ρ.im - t| ≤ ∑ z ∈ S, Nat.ceil |z.im - t| :=
      Finset.single_le_sum (f := fun z : ℂ => Nat.ceil |z.im - t|) (fun _ _ => Nat.zero_le _) hρ
    have h3 : (Nat.ceil |ρ.im - t| : ℝ) ≤ ((∑ z ∈ S, Nat.ceil |z.im - t| : ℕ) : ℝ) := by exact_mod_cast h2
    linarith
  let shell : ℕ → Finset ℂ := fun k =>
    S.filter (fun ρ => TK + (k : ℝ) < |ρ.im - t| ∧ |ρ.im - t| ≤ TK + (k : ℝ) + 1)
  have hpart : S.filter (fun ρ => TK < |ρ.im - t|) = (Finset.range N).biUnion shell := by
    ext ρ
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, shell]
    constructor
    · rintro ⟨hρS, hgt⟩
      have hleN := hN ρ hρS
      obtain ⟨d, hd_eq⟩ : ∃ d : ℝ, d = |ρ.im - t| - TK := ⟨_, rfl⟩
      have hd_pos : 0 < d := by linarith
      obtain ⟨c, hc_eq⟩ : ∃ c : ℕ, c = Nat.ceil d := ⟨_, rfl⟩
      have hc_ge : d ≤ (c : ℝ) := by rw [hc_eq]; exact Nat.le_ceil d
      have hc_lt : (c : ℝ) < d + 1 := by rw [hc_eq]; exact Nat.ceil_lt_add_one hd_pos.le
      have hc_pos : 1 ≤ c := by
        by_contra h0
        have hc0 : c = 0 := by omega
        rw [hc0, Nat.cast_zero] at hc_ge; linarith
      obtain ⟨k, hk_def⟩ : ∃ k : ℕ, k = c - 1 := ⟨_, rfl⟩
      have hk_eq : (k : ℝ) = (c : ℝ) - 1 := by rw [hk_def, Nat.cast_sub hc_pos, Nat.cast_one]
      have hk_lt : (k : ℝ) < d := by linarith
      have hd_le : d ≤ (k : ℝ) + 1 := by linarith
      have hkN : k < N := by
        have : (k : ℝ) < (N : ℝ) := by linarith
        exact_mod_cast this
      exact ⟨k, hkN, hρS, by linarith, by linarith⟩
    · rintro ⟨k, _, hρS, h1, _⟩
      exact ⟨hρS, by linarith [Nat.cast_nonneg (α := ℝ) k]⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range N : Set ℕ) shell := by
    intro k1 _ k2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ρ h1 h2
    obtain ⟨_, ha1, hb1⟩ := Finset.mem_filter.mp h1
    obtain ⟨_, ha2, hb2⟩ := Finset.mem_filter.mp h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (k1 : ℝ) + 1 ≤ (k2 : ℝ) := by exact_mod_cast hlt
      linarith
    · have : (k2 : ℝ) + 1 ≤ (k1 : ℝ) := by exact_mod_cast hgt
      linarith
  rw [hpart, Finset.sum_biUnion hdisj]
  have hshell_le : ∀ k ∈ Finset.range N,
      (∑ ρ ∈ shell k, m ρ * E |ρ.im - t|) ≤
        (5 / 3 : ℝ) * V2 *
          ((Real.log (f : ℝ) + Real.log (4 + |t|) + 62 / 100) * (1 / (TK + (k : ℝ)) ^ 2) +
           Real.log (1 + (TK + (k : ℝ) + 1) / 4) / (TK + (k : ℝ)) ^ 2) := fun k _ => by
    have hpt : ∀ ρ ∈ shell k, m ρ * E |ρ.im - t| ≤ m ρ * (V2 / (TK + (k : ℝ)) ^ 2) := fun ρ hρ => by
      obtain ⟨hρS, hgt, _⟩ := Finset.mem_filter.mp hρ
      have hTKk_pos : 0 < TK + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hE1 := hE_V2 |ρ.im - t| (hTKk_pos.trans hgt)
      have hsq : (TK + (k : ℝ)) ^ 2 ≤ |ρ.im - t| ^ 2 :=
        pow_le_pow_left₀ hTKk_pos.le hgt.le 2
      have hE2 := hE1.trans (div_le_div_of_nonneg_left hV2 (sq_pos_of_pos hTKk_pos) hsq)
      exact mul_le_mul_of_nonneg_left hE2 (hm ρ hρS)
    have hs1 := (Finset.sum_le_sum hpt).trans_eq (Finset.sum_mul _ _ _).symm
    have hcnt := zero_shell_unit_bound S m hm hPois t (R := TK + (k : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hs2 := hs1.trans (mul_le_mul_of_nonneg_right hcnt (by positivity))
    refine hs2.trans_eq ?_; ring
  have hsum_all := Finset.sum_le_sum hshell_le
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_all
  have h1 := sum_inv_sq_shift_le (by linarith : 2 ≤ TK) N
  have h2 := sum_log_div_sq_shift_le hTK N
  have hlog_nn : 0 ≤ Real.log (f : ℝ) + Real.log (4 + |t|) + 62 / 100 := by
    have hf : 0 ≤ Real.log (f : ℝ) := Real.log_natCast_nonneg f
    have ht : 0 ≤ Real.log (4 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
    linarith
  have hcomb : (Real.log (f : ℝ) + Real.log (4 + |t|) + 62 / 100) *
        (∑ k ∈ Finset.range N, (1 : ℝ) / (TK + (k : ℝ)) ^ 2) +
      ∑ k ∈ Finset.range N, Real.log (1 + (TK + (k : ℝ) + 1) / 4) / (TK + (k : ℝ)) ^ 2 ≤
      (Real.log (f : ℝ) + Real.log (4 + |t|) + 62 / 100) * (1 / (TK - 1)) +
      (Real.log (1 + TK / 4) + 2) / (TK - 1) := add_le_add (mul_le_mul_of_nonneg_left h1 hlog_nn) h2
  have hfin := hsum_all.trans (mul_le_mul_of_nonneg_left hcomb (by positivity))
  refine hfin.trans_eq ?_; ring
theorem abel_vonMangoldt_Ioc (f : ℝ → ℝ) {N1 N2 : ℕ} (hN12 : N1 ≤ N2) :
    let ψ : ℝ → ℝ := fun u => ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, ArithmeticFunction.vonMangoldt n
    (∑ n ∈ Finset.Ioc N1 N2, ArithmeticFunction.vonMangoldt n * f (n : ℝ)) =
      ψ (N2 : ℝ) * f (N2 : ℝ) - ψ (N1 : ℝ) * f (N1 : ℝ) +
      ∑ k ∈ Finset.Ico N1 N2, ψ (k : ℝ) * (f (k : ℝ) - f ((k + 1 : ℕ) : ℝ)) := by
  intro ψ
  induction N2, hN12 using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hIoc : Finset.Ioc N1 (m + 1) = insert (m + 1) (Finset.Ioc N1 m) := by
      ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Ioc N1 m := by simp
    have hIco : Finset.Ico N1 (m + 1) = insert m (Finset.Ico N1 m) := by
      ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot2 : m ∉ Finset.Ico N1 m := by simp
    rw [hIoc, Finset.sum_insert hnot, hIco, Finset.sum_insert hnot2, ih]
    have hψ_step : ψ ((m + 1 : ℕ) : ℝ) - ψ (m : ℝ) = ArithmeticFunction.vonMangoldt (m + 1) := by
      dsimp [ψ]
      rw [Nat.floor_natCast, Nat.floor_natCast]
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      ring
    linarith [show ArithmeticFunction.vonMangoldt (m + 1) * f ((m + 1 : ℕ) : ℝ) =
      (ψ ((m + 1 : ℕ) : ℝ) - ψ (m : ℝ)) * f ((m + 1 : ℕ) : ℝ) by rw [hψ_step]]
theorem log_div_sqrt_le_of_ge_1000 {u : ℝ} (hu : 1000 ≤ u) :
    Real.log u ≤ (7 / 31 : ℝ) * Real.sqrt u := by
  have hlog1000 : (6 : ℝ) ≤ Real.log (1000 : ℝ) := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have h1 : Real.exp 1 ≤ 28 / 10 := by linarith [Real.exp_one_lt_d9]
    have h6 := pow_le_pow_left₀ (Real.exp_pos 1).le h1 6
    rw [← Real.exp_nat_mul] at h6; norm_num at h6; linarith
  have hanti : AntitoneOn (fun v : ℝ => Real.log v / Real.sqrt v) (Set.Ici 1000) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 1000) ?_ ?_ ?_
    · intro v hv
      have hv0 : v ≠ 0 := by linarith [Set.mem_Ici.mp hv]
      exact ((Real.continuousAt_log hv0).div Real.continuous_sqrt.continuousAt
        (Real.sqrt_pos.mpr (by linarith [Set.mem_Ici.mp hv])).ne').continuousWithinAt
    · intro v hv
      have hv0 : v ≠ 0 := by linarith [Set.mem_Ici.mp (interior_subset hv)]
      exact ((Real.hasDerivAt_log hv0).div (Real.hasDerivAt_sqrt hv0)
        (Real.sqrt_pos.mpr (by linarith [Set.mem_Ici.mp (interior_subset hv)])).ne').differentiableAt.differentiableWithinAt
    · intro v hv
      have hv1000 : 1000 ≤ v := Set.mem_Ici.mp (interior_subset hv)
      have hv_pos : 0 < v := by linarith
      have hs_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv_pos
      have hd := (Real.hasDerivAt_log hv_pos.ne').div (Real.hasDerivAt_sqrt hv_pos.ne') hs_pos.ne'
      change deriv (Real.log / Real.sqrt) v ≤ 0
      rw [hd.deriv]
      have hlv : 6 ≤ Real.log v := hlog1000.trans (Real.log_le_log (by norm_num) hv1000)
      have hsq : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv_pos.le
      have heq : (v⁻¹ * Real.sqrt v - Real.log v * (1 / (2 * Real.sqrt v))) / Real.sqrt v ^ 2 =
          (2 - Real.log v) / (2 * v * Real.sqrt v) := by
        field_simp [hv_pos.ne', hs_pos.ne']
        rw [hsq]; ring
      rw [heq]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have hmono := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
  have hlog1000_ub : Real.log (1000 : ℝ) ≤ 7 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h1 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h7 := pow_le_pow_left₀ (by norm_num) h1 7
    rw [← Real.exp_nat_mul] at h7; norm_num at h7; linarith
  have hs1000 : (31 : ℝ) ≤ Real.sqrt 1000 := Real.le_sqrt_of_sq_le (by norm_num)
  have hfrac : Real.log 1000 / Real.sqrt 1000 ≤ 7 / 31 :=
    div_le_div₀ (by norm_num) hlog1000_ub (by norm_num) hs1000
  have hle := hmono.trans hfrac
  rwa [div_le_iff₀ (Real.sqrt_pos.mpr (by linarith))] at hle
theorem sum_vonMangoldt_div_mul_log_le
    (hRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    {N1 N2 : ℕ} (hN1 : 1000 ≤ N1) (hN12 : N1 ≤ N2) :
    (∑ n ∈ Finset.Ioc N1 N2, ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ))) ≤
      Real.log (Real.log (N2 : ℝ) / Real.log (N1 : ℝ)) + 45 / 1000 := by
  let f : ℝ → ℝ := fun u => 1 / (u * Real.log u)
  let fp : ℝ → ℝ := fun u => (1 + Real.log u) / (u ^ 2 * (Real.log u) ^ 2)
  let ψ : ℝ → ℝ := fun u => ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, ArithmeticFunction.vonMangoldt n
  have hN1R : (1000 : ℝ) ≤ (N1 : ℝ) := by exact_mod_cast hN1
  have hN12R : (N1 : ℝ) ≤ (N2 : ℝ) := by exact_mod_cast hN12
  have hlog1000 : (6 : ℝ) ≤ Real.log (1000 : ℝ) := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have h1 : Real.exp 1 ≤ 28 / 10 := by linarith [Real.exp_one_lt_d9]
    have h6 := pow_le_pow_left₀ (Real.exp_pos 1).le h1 6
    rw [← Real.exp_nat_mul] at h6; norm_num at h6; linarith
  have hlogN1 : 6 ≤ Real.log (N1 : ℝ) := hlog1000.trans (Real.log_le_log (by norm_num) hN1R)
  have hlogN2 : 6 ≤ Real.log (N2 : ℝ) := hlogN1.trans (Real.log_le_log (by linarith) hN12R)
  have hderiv_f : ∀ u : ℝ, 2 ≤ u → HasDerivAt f (-fp u) u := fun u hu => by
    have hu0 : u ≠ 0 := by linarith
    have hlu : Real.log u ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hprod : HasDerivAt (fun x : ℝ => x * Real.log x) (1 * Real.log u + u * u⁻¹) u :=
      (hasDerivAt_id u).mul (Real.hasDerivAt_log hu0)
    have hinv := (hasDerivAt_const u (1 : ℝ)).div hprod (mul_ne_zero hu0 hlu)
    refine hinv.congr_deriv ?_
    dsimp [fp]; field_simp [hu0, hlu]; ring
  have hcont_fp : ∀ {a b : ℝ}, 2 ≤ a → a ≤ b → ContinuousOn fp (Set.uIcc a b) := fun {a b} ha hab => by
    rw [Set.uIcc_of_le hab]
    intro u hu
    have hu0 : u ≠ 0 := by linarith [hu.1]
    have hlu : Real.log u ≠ 0 := (Real.log_pos (by linarith [hu.1])).ne'
    exact ((continuousAt_const.add (Real.continuousAt_log hu0)).div
      ((continuousAt_id.pow 2).mul ((Real.continuousAt_log hu0).pow 2))
      (mul_ne_zero (pow_ne_zero 2 hu0) (pow_ne_zero 2 hlu))).continuousWithinAt
  have habel := abel_vonMangoldt_Ioc f hN12
  have hψ_mono : ∀ {a b : ℝ}, a ≤ b → ψ a ≤ ψ b := fun {a b} hab => by
    dsimp [ψ]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.floor_mono hab))
      fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have hψ_err : ∀ u : ℝ, 1000 ≤ u → |ψ u - u| ≤ Real.sqrt u * (Real.log u) ^ 2 / (8 * Real.pi) := fun u hu =>
    Conjectures.Goldbach.RhSchoenfeldPsi hRH u (by linarith)
  have hstep_sum : ∀ k ∈ Finset.Ico N1 N2,
      ψ (k : ℝ) * (f (k : ℝ) - f ((k + 1 : ℕ) : ℝ)) ≤
        ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), (u + Real.sqrt u * (Real.log u) ^ 2 / (8 * Real.pi)) * fp u := fun k hk => by
    have hk_ge : (1000 : ℝ) ≤ (k : ℝ) := hN1R.trans (by exact_mod_cast (Finset.mem_Ico.mp hk).1)
    have hkle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hf_diff : f (k : ℝ) - f ((k + 1 : ℕ) : ℝ) = ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), fp u := by
      have hd : ∀ u ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ), HasDerivAt (fun x => -f x) (fp u) u := fun u hu => by
        rw [Set.uIcc_of_le hkle] at hu
        have h := (hderiv_f u (by linarith [hu.1])).neg
        rw [neg_neg] at h
        exact h
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont_fp (by linarith) hkle).intervalIntegrable]
      ring
    rw [hf_diff, ← intervalIntegral.integral_const_mul]
    have hc_rhs : ContinuousOn (fun u : ℝ => (u + Real.sqrt u * (Real.log u) ^ 2 / (8 * Real.pi)) * fp u)
        (Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
      refine ContinuousOn.mul ?_ (hcont_fp (by linarith) hkle)
      rw [Set.uIcc_of_le hkle]
      intro u hu
      have hu0 : u ≠ 0 := by linarith [hu.1]
      exact (continuousAt_id.add ((Real.continuous_sqrt.continuousAt.mul
        ((Real.continuousAt_log hu0).pow 2)).div_const _)).continuousWithinAt
    refine intervalIntegral.integral_mono_on hkle
      ((hcont_fp (by linarith) hkle).intervalIntegrable.const_mul _) hc_rhs.intervalIntegrable fun u hu => ?_
    have hfp_nn : 0 ≤ fp u := by
      dsimp [fp]; have := Real.log_nonneg (show (1 : ℝ) ≤ u by linarith [hu.1]); positivity
    have hψ_le : ψ (k : ℝ) ≤ u + Real.sqrt u * (Real.log u) ^ 2 / (8 * Real.pi) := by
      have h1 := hψ_mono hu.1
      have h2 := (abs_le.mp (hψ_err u (by linarith [hu.1]))).2
      linarith
    exact mul_le_mul_of_nonneg_right hψ_le hfp_nn
  have htel_int : ∀ m : ℕ, N1 ≤ m →
      (∑ k ∈ Finset.Ico N1 m, ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ),
          (u + Real.sqrt u * (Real.log u) ^ 2 / (8 * Real.pi)) * fp u) =
        ∫ u in (N1 : ℝ)..(m : ℝ), (u + Real.sqrt u * (Real.log u) ^ 2 / (8 * Real.pi)) * fp u := fun m hm => by
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hIco : Finset.Ico N1 (m + 1) = insert m (Finset.Ico N1 m) := by
        ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp), ih, add_comm]
      have hc : ∀ a b : ℝ, 1000 ≤ a → a ≤ b →
          IntervalIntegrable (fun u : ℝ => (u + Real.sqrt u * (Real.log u) ^ 2 / (8 * Real.pi)) * fp u) volume a b :=
        fun a b ha hab => by
          refine (ContinuousOn.mul ?_ (hcont_fp (by linarith) hab)).intervalIntegrable
          rw [Set.uIcc_of_le hab]
          intro u hu
          have hu0 : u ≠ 0 := by linarith [hu.1]
          exact (continuousAt_id.add ((Real.continuous_sqrt.continuousAt.mul
            ((Real.continuousAt_log hu0).pow 2)).div_const _)).continuousWithinAt
      exact intervalIntegral.integral_add_adjacent_intervals
        (hc (N1 : ℝ) (m : ℝ) hN1R (by exact_mod_cast hm))
        (hc (m : ℝ) ((m + 1 : ℕ) : ℝ) (hN1R.trans (by exact_mod_cast hm)) (by push_cast; linarith))
  have hanti : ∀ u ∈ Set.uIcc (N1 : ℝ) (N2 : ℝ),
      HasDerivAt (fun x : ℝ => (Real.log (Real.log x) - 1 / Real.log x) -
          2 * (Real.log x + 3) / (8 * Real.pi * Real.sqrt x))
        ((u + Real.sqrt u * (Real.log u) ^ 2 / (8 * Real.pi)) * fp u) u := fun u hu => by
    rw [Set.uIcc_of_le hN12R] at hu
    have hu_pos : 0 < u := by linarith [hu.1]
    have hlu_pos : 0 < Real.log u := lt_of_lt_of_le (by norm_num) (hlogN1.trans (Real.log_le_log (by linarith) hu.1))
    have hs_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
    have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu_pos.le
    have hd1 : HasDerivAt (fun x : ℝ => Real.log (Real.log x)) ((Real.log u)⁻¹ * u⁻¹) u :=
      (Real.hasDerivAt_log hlu_pos.ne').comp u (Real.hasDerivAt_log hu_pos.ne')
    have hd2 : HasDerivAt (fun x : ℝ => 1 / Real.log x) (-(u⁻¹) / (Real.log u) ^ 2) u := by
      have h := (hasDerivAt_const u (1 : ℝ)).div (Real.hasDerivAt_log hu_pos.ne') hlu_pos.ne'
      refine h.congr_deriv ?_; field_simp [hu_pos.ne', hlu_pos.ne']; ring
    have hd3 : HasDerivAt (fun x : ℝ => 2 * (Real.log x + 3) / (8 * Real.pi * Real.sqrt x))
        (-(1 + Real.log u) / (8 * Real.pi * u * Real.sqrt u)) u := by
      have hnum : HasDerivAt (fun x : ℝ => 2 * (Real.log x + 3)) (2 * u⁻¹) u := by
        simpa using ((Real.hasDerivAt_log hu_pos.ne').add_const (3 : ℝ)).const_mul 2
      have hden : HasDerivAt (fun x : ℝ => 8 * Real.pi * Real.sqrt x)
          (8 * Real.pi * (1 / (2 * Real.sqrt u))) u :=
        (Real.hasDerivAt_sqrt hu_pos.ne').const_mul (8 * Real.pi)
      have hq := hnum.div hden (mul_ne_zero (by positivity) hs_pos.ne')
      refine hq.congr_deriv ?_
      field_simp [hu_pos.ne', hs_pos.ne', Real.pi_pos.ne']
      rw [hsq]; ring
    refine ((hd1.sub hd2).sub hd3).congr_deriv ?_
    dsimp [fp]
    field_simp [hu_pos.ne', hlu_pos.ne', hs_pos.ne', Real.pi_pos.ne']
    linear_combination -((1 + Real.log u) * Real.log u ^ 2) * hsq
  have hc_int : ContinuousOn (fun u : ℝ => (u + Real.sqrt u * (Real.log u) ^ 2 / (8 * Real.pi)) * fp u)
      (Set.uIcc (N1 : ℝ) (N2 : ℝ)) := by
    refine ContinuousOn.mul ?_ (hcont_fp (by linarith) hN12R)
    rw [Set.uIcc_of_le hN12R]
    intro u hu
    have hu0 : u ≠ 0 := by linarith [hu.1]
    exact (continuousAt_id.add ((Real.continuous_sqrt.continuousAt.mul
      ((Real.continuousAt_log hu0).pow 2)).div_const _)).continuousWithinAt
  have hint_eval := intervalIntegral.integral_eq_sub_of_hasDerivAt hanti hc_int.intervalIntegrable
  have hsum_le : (∑ n ∈ Finset.Ioc N1 N2, ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ))) ≤
      ψ (N2 : ℝ) * f (N2 : ℝ) - ψ (N1 : ℝ) * f (N1 : ℝ) +
      ((Real.log (Real.log (N2 : ℝ)) - 1 / Real.log (N2 : ℝ)) -
        2 * (Real.log (N2 : ℝ) + 3) / (8 * Real.pi * Real.sqrt (N2 : ℝ))) -
      ((Real.log (Real.log (N1 : ℝ)) - 1 / Real.log (N1 : ℝ)) -
        2 * (Real.log (N1 : ℝ) + 3) / (8 * Real.pi * Real.sqrt (N1 : ℝ))) := by
    have h1 : (∑ n ∈ Finset.Ioc N1 N2, ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ))) =
        ∑ n ∈ Finset.Ioc N1 N2, ArithmeticFunction.vonMangoldt n * f (n : ℝ) := by
      refine Finset.sum_congr rfl fun n _ => by dsimp [f]; ring
    rw [h1, habel]
    have h2 := (Finset.sum_le_sum hstep_sum).trans_eq ((htel_int N2 hN12).trans hint_eval)
    linarith only [h2]
  have hbd2 : ψ (N2 : ℝ) * f (N2 : ℝ) - 1 / Real.log (N2 : ℝ) ≤ Real.log (N2 : ℝ) / (8 * Real.pi * Real.sqrt (N2 : ℝ)) := by
    have h := (abs_le.mp (hψ_err (N2 : ℝ) (by linarith))).2
    have hN2_pos : (0 : ℝ) < (N2 : ℝ) := by linarith
    have hs_pos : 0 < Real.sqrt (N2 : ℝ) := Real.sqrt_pos.mpr hN2_pos
    have hsq : Real.sqrt (N2 : ℝ) ^ 2 = (N2 : ℝ) := Real.sq_sqrt hN2_pos.le
    have hf_pos : 0 ≤ f (N2 : ℝ) := by dsimp [f]; positivity
    have hm := mul_le_mul_of_nonneg_right h hf_pos
    have h1 : (N2 : ℝ) * f (N2 : ℝ) = 1 / Real.log (N2 : ℝ) := by
      dsimp [f]; field_simp [hN2_pos.ne', (by linarith : Real.log (N2 : ℝ) ≠ 0)]
    have h2 : (Real.sqrt (N2 : ℝ) * (Real.log (N2 : ℝ)) ^ 2 / (8 * Real.pi)) * f (N2 : ℝ) =
        Real.log (N2 : ℝ) / (8 * Real.pi * Real.sqrt (N2 : ℝ)) := by
      dsimp [f]; field_simp [hN2_pos.ne', hs_pos.ne', Real.pi_pos.ne', (by linarith : Real.log (N2 : ℝ) ≠ 0)]
      rw [hsq]
    linarith only [hm, h1, h2, show (ψ (N2 : ℝ) - (N2 : ℝ)) * f (N2 : ℝ) = ψ (N2 : ℝ) * f (N2 : ℝ) - (N2 : ℝ) * f (N2 : ℝ) by ring]
  have hbd1 : 1 / Real.log (N1 : ℝ) - ψ (N1 : ℝ) * f (N1 : ℝ) ≤ Real.log (N1 : ℝ) / (8 * Real.pi * Real.sqrt (N1 : ℝ)) := by
    have h := (abs_le.mp (hψ_err (N1 : ℝ) hN1R)).1
    have hN1_pos : (0 : ℝ) < (N1 : ℝ) := by linarith
    have hs_pos : 0 < Real.sqrt (N1 : ℝ) := Real.sqrt_pos.mpr hN1_pos
    have hsq : Real.sqrt (N1 : ℝ) ^ 2 = (N1 : ℝ) := Real.sq_sqrt hN1_pos.le
    have hf_pos : 0 ≤ f (N1 : ℝ) := by dsimp [f]; positivity
    have hm := mul_le_mul_of_nonneg_right (show (N1 : ℝ) - ψ (N1 : ℝ) ≤ Real.sqrt (N1 : ℝ) * (Real.log (N1 : ℝ)) ^ 2 / (8 * Real.pi) by linarith) hf_pos
    have h1 : (N1 : ℝ) * f (N1 : ℝ) = 1 / Real.log (N1 : ℝ) := by
      dsimp [f]; field_simp [hN1_pos.ne', (by linarith : Real.log (N1 : ℝ) ≠ 0)]
    have h2 : (Real.sqrt (N1 : ℝ) * (Real.log (N1 : ℝ)) ^ 2 / (8 * Real.pi)) * f (N1 : ℝ) =
        Real.log (N1 : ℝ) / (8 * Real.pi * Real.sqrt (N1 : ℝ)) := by
      dsimp [f]; field_simp [hN1_pos.ne', hs_pos.ne', Real.pi_pos.ne', (by linarith : Real.log (N1 : ℝ) ≠ 0)]
      rw [hsq]
    linarith only [hm, h1, h2, show ((N1 : ℝ) - ψ (N1 : ℝ)) * f (N1 : ℝ) = (N1 : ℝ) * f (N1 : ℝ) - ψ (N1 : ℝ) * f (N1 : ℝ) by ring]
  have hN2_neg : Real.log (N2 : ℝ) / (8 * Real.pi * Real.sqrt (N2 : ℝ)) -
      2 * (Real.log (N2 : ℝ) + 3) / (8 * Real.pi * Real.sqrt (N2 : ℝ)) ≤ 0 := by
    have heq : Real.log (N2 : ℝ) / (8 * Real.pi * Real.sqrt (N2 : ℝ)) -
        2 * (Real.log (N2 : ℝ) + 3) / (8 * Real.pi * Real.sqrt (N2 : ℝ)) =
        -(Real.log (N2 : ℝ) + 6) / (8 * Real.pi * Real.sqrt (N2 : ℝ)) := by ring
    rw [heq]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have hN1_err : (3 * Real.log (N1 : ℝ) + 6) / (8 * Real.pi * Real.sqrt (N1 : ℝ)) ≤ 45 / 1000 := by
    have hlog_bd := log_div_sqrt_le_of_ge_1000 hN1R
    have hsN1 : (31 : ℝ) ≤ Real.sqrt (N1 : ℝ) := Real.le_sqrt_of_sq_le (by linarith)
    have hpi : (24 : ℝ) ≤ 8 * Real.pi := by linarith [Real.pi_gt_three]
    rw [div_le_iff₀ (by positivity)]
    have hnum : 3 * Real.log (N1 : ℝ) + 6 ≤ (27 / 31 : ℝ) * Real.sqrt (N1 : ℝ) := by linarith
    have hden : (45 / 1000 : ℝ) * (24 * Real.sqrt (N1 : ℝ)) ≤ (45 / 1000 : ℝ) * (8 * Real.pi * Real.sqrt (N1 : ℝ)) := by
      have := mul_le_mul_of_nonneg_right hpi (Real.sqrt_nonneg (N1 : ℝ))
      linarith
    linarith only [hnum, hden, show (27 / 31 : ℝ) * Real.sqrt (N1 : ℝ) ≤ (45 / 1000 : ℝ) * (24 * Real.sqrt (N1 : ℝ)) by linarith]
  have hlog_div : Real.log (Real.log (N2 : ℝ)) - Real.log (Real.log (N1 : ℝ)) =
      Real.log (Real.log (N2 : ℝ) / Real.log (N1 : ℝ)) :=
    (Real.log_div (by linarith) (by linarith)).symm
  have hN1_comb : Real.log (N1 : ℝ) / (8 * Real.pi * Real.sqrt (N1 : ℝ)) +
      2 * (Real.log (N1 : ℝ) + 3) / (8 * Real.pi * Real.sqrt (N1 : ℝ)) =
      (3 * Real.log (N1 : ℝ) + 6) / (8 * Real.pi * Real.sqrt (N1 : ℝ)) := by ring
  linarith only [hsum_le, hbd2, hbd1, hN2_neg, hN1_err, hlog_div, hN1_comb]
end SwitchedAbelPrimeProto
namespace SwitchedContourProto
open Real Complex Finset MeasureTheory Set Filter
open scoped BigOperators Classical Topology
open BuchstabSwitchingK2.SmoothExplicitFormula BuchstabSwitchingK2.FiniteSlabs
noncomputable def trapW (lo a b hi v : ℝ) : ℝ :=
  if v ≤ lo then 0
  else if v ≤ a then (v - lo) / (a - lo)
  else if v ≤ b then 1
  else if v ≤ hi then (hi - v) / (hi - b)
  else 0
noncomputable def smoothH (lo a b hi : ℝ) (s : ℂ) : ℂ :=
  ∫ v in lo..hi, ((trapW lo a b hi v / v : ℝ) : ℂ) * Complex.exp (s * (v : ℂ))
noncomputable def trapKer (lo a b hi t u : ℝ) : ℂ :=
  if u ≤ 0 then 0
  else ((trapW lo a b hi (Real.log u) / Real.log u : ℝ) : ℂ) *
    (u : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * I)
noncomputable def smoothPrimeSum (lo a b hi t : ℝ) {d : ℕ} (χ : DirichletCharacter ℂ d) : ℂ :=
  ∑ n ∈ Finset.Icc 1 (Nat.floor (Real.exp hi)),
    χ n * (ArithmeticFunction.vonMangoldt n : ℂ) *
      ((trapW lo a b hi (Real.log (n : ℝ)) / Real.log (n : ℝ) : ℝ) : ℂ) *
      (n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * I)
theorem trapW_zero_of_le {lo a b hi v : ℝ} (hv : v ≤ lo) : trapW lo a b hi v = 0 := by
  unfold trapW; simp [hv]
theorem trapW_zero_of_ge {lo a b hi v : ℝ} (h1 : lo < a) (h2 : a ≤ b) (h3 : b < hi) (hv : hi ≤ v) :
    trapW lo a b hi v = 0 := by
  unfold trapW
  by_cases he : v = hi
  · rw [he]
    have c1 : ¬ hi ≤ lo := by linarith
    have c2 : ¬ hi ≤ a := by linarith
    have c3 : ¬ hi ≤ b := by linarith
    simp [c1, c2, c3]
  · have hgt : hi < v := lt_of_le_of_ne hv (Ne.symm he)
    have c1 : ¬ v ≤ lo := by linarith
    have c2 : ¬ v ≤ a := by linarith
    have c3 : ¬ v ≤ b := by linarith
    have c4 : ¬ v ≤ hi := not_le.mpr hgt
    simp [c1, c2, c3, c4]
theorem trapW_continuous {lo a b hi : ℝ} (h1 : lo < a) (h2 : a ≤ b) (h3 : b < hi) :
    Continuous (trapW lo a b hi) := by
  have heq : trapW lo a b hi =
      fun v => max 0 (min 1 (min ((v - lo) / (a - lo)) ((hi - v) / (hi - b)))) := by
    funext v; unfold trapW
    have d1 : 0 < a - lo := sub_pos.mpr h1
    have d2 : 0 < hi - b := sub_pos.mpr h3
    split_ifs with c1 c2 c3 c4
    · have hle : (v - lo) / (a - lo) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) d1.le
      exact (max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans hle))).symm
    · have h0 : 0 ≤ (v - lo) / (a - lo) := div_nonneg (by linarith) d1.le
      have h1' : (v - lo) / (a - lo) ≤ 1 := (div_le_one d1).mpr (by linarith)
      have h2' : 1 ≤ (hi - v) / (hi - b) := (one_le_div d2).mpr (by linarith)
      rw [min_eq_left (h1'.trans h2'), min_eq_right h1', max_eq_right h0]
    · have h1' : 1 ≤ (v - lo) / (a - lo) := (one_le_div d1).mpr (by linarith)
      have h2' : 1 ≤ (hi - v) / (hi - b) := (one_le_div d2).mpr (by linarith)
      rw [min_eq_left (le_min h1' h2'), max_eq_right zero_le_one]
    · have h0 : 0 ≤ (hi - v) / (hi - b) := div_nonneg (by linarith) d2.le
      have h1' : (hi - v) / (hi - b) ≤ 1 := (div_le_one d2).mpr (by linarith)
      have h2' : 1 ≤ (v - lo) / (a - lo) := (one_le_div d1).mpr (by linarith)
      rw [min_eq_right (h1'.trans h2'), min_eq_right h1', max_eq_right h0]
    · have hle : (hi - v) / (hi - b) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) d2.le
      exact (max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans hle))).symm
  rw [heq]
  fun_prop
theorem trapKer_zero_of_le_exp {lo a b hi t u : ℝ} (hu : u ≤ Real.exp lo) :
    trapKer lo a b hi t u = 0 := by
  unfold trapKer
  split_ifs with h0
  · rfl
  · push Not at h0
    have hlog : Real.log u ≤ lo := by
      rw [← Real.log_exp lo]; exact Real.log_le_log h0 hu
    rw [trapW_zero_of_le hlog, zero_div, Complex.ofReal_zero, zero_mul]
theorem trapKer_zero_of_ge_exp {lo a b hi t u : ℝ} (h1 : lo < a) (h2 : a ≤ b) (h3 : b < hi)
    (hu : Real.exp hi ≤ u) : trapKer lo a b hi t u = 0 := by
  unfold trapKer
  have hu_pos : 0 < u := (Real.exp_pos hi).trans_le hu
  rw [ite_eq_right (not_le.mpr hu_pos)]
  have hlog : hi ≤ Real.log u := by
    rw [← Real.log_exp hi]; exact Real.log_le_log (Real.exp_pos hi) hu
  rw [trapW_zero_of_ge h1 h2 h3 hlog, zero_div, Complex.ofReal_zero, zero_mul]
theorem continuousAt_trapKer {lo a b hi t u : ℝ} (h0 : 0 < lo) (h1 : lo < a) (h2 : a ≤ b) (h3 : b < hi)
    (hu : 0 < u) : ContinuousAt (trapKer lo a b hi t) u := by
  by_cases hsmall : u < Real.exp lo
  · have hev : trapKer lo a b hi t =ᶠ[𝓝 u] fun _ => (0 : ℂ) := by
      filter_upwards [Iio_mem_nhds hsmall] with v hv
      exact trapKer_zero_of_le_exp hv.le
    exact continuousAt_const.congr hev.symm
  · push Not at hsmall
    have hlog_pos : 0 < Real.log u := lt_of_lt_of_le h0 (by rw [← Real.log_exp lo]; exact Real.log_le_log (Real.exp_pos lo) hsmall)
    have hgt_half : Real.exp (lo / 2) < u :=
      (Real.exp_lt_exp.mpr (by linarith)).trans_le hsmall
    have hev : trapKer lo a b hi t =ᶠ[𝓝 u]
        fun v => ((trapW lo a b hi (Real.log v) / Real.log v : ℝ) : ℂ) *
          (v : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * I) := by
      filter_upwards [Ioi_mem_nhds hgt_half] with v hv
      have hv_pos : 0 < v := (Real.exp_pos _).trans hv
      unfold trapKer; rw [ite_eq_right (not_le.mpr hv_pos)]
    have hc_log : ContinuousAt Real.log u := Real.continuousAt_log hu.ne'
    have hc_num : ContinuousAt (fun v : ℝ => trapW lo a b hi (Real.log v)) u :=
      (trapW_continuous h1 h2 h3).continuousAt.comp hc_log
    have hc_div : ContinuousAt (fun v : ℝ => trapW lo a b hi (Real.log v) / Real.log v) u :=
      hc_num.div hc_log hlog_pos.ne'
    have hc_cpow : ContinuousAt (fun v : ℝ => (v : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * I)) u :=
      Complex.continuous_ofReal.continuousAt.cpow continuousAt_const (Or.inl (by simp [hu]))
    exact ((Complex.continuous_ofReal.continuousAt.comp hc_div).mul hc_cpow).congr hev.symm
theorem intervalIntegral_comp_exp_complex {lo hi : ℝ} (hlo_hi : lo ≤ hi) (f : ℝ → ℂ)
    (hf : ContinuousOn f (Set.Icc (Real.exp lo) (Real.exp hi))) :
    ∫ u in Real.exp lo..Real.exp hi, f u = ∫ v in lo..hi, ((Real.exp v : ℝ) : ℂ) * f (Real.exp v) := by
  have hderiv : ∀ v ∈ Set.uIcc lo hi, HasDerivAt Real.exp (Real.exp v) v := fun v _ => Real.hasDerivAt_exp v
  have hc_exp : ContinuousOn Real.exp (Set.uIcc lo hi) := Real.continuous_exp.continuousOn
  have himg : Real.exp '' Set.uIcc lo hi ⊆ Set.Icc (Real.exp lo) (Real.exp hi) := by
    rintro _ ⟨v, hv, rfl⟩
    rw [Set.uIcc_of_le hlo_hi] at hv
    exact ⟨Real.exp_le_exp.mpr hv.1, Real.exp_le_exp.mpr hv.2⟩
  have hf_img : ContinuousOn f (Real.exp '' Set.uIcc lo hi) := hf.mono himg
  have hint_lhs : IntervalIntegrable f volume (Real.exp lo) (Real.exp hi) := by
    rw [← Set.uIcc_of_le (Real.exp_le_exp.mpr hlo_hi)] at hf
    exact hf.intervalIntegrable
  have hint_rhs : IntervalIntegrable (fun v : ℝ => ((Real.exp v : ℝ) : ℂ) * f (Real.exp v)) volume lo hi := by
    have hc : ContinuousOn (fun v : ℝ => ((Real.exp v : ℝ) : ℂ) * f (Real.exp v)) (Set.uIcc lo hi) :=
      (Complex.continuous_ofReal.comp Real.continuous_exp).continuousOn.mul
        (hf_img.comp hc_exp (Set.mapsTo_image _ _))
    exact hc.intervalIntegrable
  apply Complex.ext
  · have hre_l : (∫ u in Real.exp lo..Real.exp hi, f u).re = ∫ u in Real.exp lo..Real.exp hi, (f u).re := by
      have h := Complex.reCLM.intervalIntegral_comp_comm hint_lhs
      simpa only [Complex.reCLM_apply] using h.symm
    have hre_r : (∫ v in lo..hi, ((Real.exp v : ℝ) : ℂ) * f (Real.exp v)).re =
        ∫ v in lo..hi, Real.exp v * (f (Real.exp v)).re := by
      have h := Complex.reCLM.intervalIntegral_comp_comm hint_rhs
      simpa only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero] using h.symm
    rw [hre_l, hre_r]
    have hsub := intervalIntegral.integral_comp_mul_deriv' (f := Real.exp) (f' := Real.exp)
      (g := fun u => (f u).re) hderiv hc_exp (Complex.continuous_re.comp_continuousOn hf_img)
    simpa only [Function.comp_apply, mul_comm] using hsub.symm
  · have him_l : (∫ u in Real.exp lo..Real.exp hi, f u).im = ∫ u in Real.exp lo..Real.exp hi, (f u).im := by
      have h := Complex.imCLM.intervalIntegral_comp_comm hint_lhs
      simpa only [Complex.imCLM_apply] using h.symm
    have him_r : (∫ v in lo..hi, ((Real.exp v : ℝ) : ℂ) * f (Real.exp v)).im =
        ∫ v in lo..hi, Real.exp v * (f (Real.exp v)).im := by
      have h := Complex.imCLM.intervalIntegral_comp_comm hint_rhs
      simpa only [Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero] using h.symm
    rw [him_l, him_r]
    have hsub := intervalIntegral.integral_comp_mul_deriv' (f := Real.exp) (f' := Real.exp)
      (g := fun u => (f u).im) hderiv hc_exp (Complex.continuous_im.comp_continuousOn hf_img)
    simpa only [Function.comp_apply, mul_comm] using hsub.symm
theorem hasMellin_trapKer {lo a b hi t : ℝ} (h0 : 0 < lo) (h1 : lo < a) (h2 : a ≤ b) (h3 : b < hi)
    (s : ℂ) :
    HasMellin (trapKer lo a b hi t) s (smoothH lo a b hi (s - ((1 / 2 : ℂ) + (t : ℂ) * I))) := by
  have hlo_hi : lo ≤ hi := h1.le.trans (h2.trans h3.le)
  have hexp_le : Real.exp lo ≤ Real.exp hi := Real.exp_le_exp.mpr hlo_hi
  have hc_int : ContinuousOn (fun u : ℝ => (u : ℂ) ^ (s - 1) * trapKer lo a b hi t u)
      (Set.Icc (Real.exp lo) (Real.exp hi)) := by
    intro u hu
    have hu_pos : 0 < u := (Real.exp_pos lo).trans_le hu.1
    have h1' : ContinuousAt (fun v : ℝ => (v : ℂ) ^ (s - 1)) u :=
      Complex.continuous_ofReal.continuousAt.cpow continuousAt_const (Or.inl (by simp [hu_pos]))
    exact (h1'.mul (continuousAt_trapKer h0 h1 h2 h3 hu_pos)).continuousWithinAt
  have hsplit_set : Set.Ioi (0 : ℝ) =
      (Set.Ioc (0 : ℝ) (Real.exp lo) ∪ Set.Ioc (Real.exp lo) (Real.exp hi)) ∪ Set.Ioi (Real.exp hi) := by
    rw [Set.Ioc_union_Ioc_eq_Ioc (Real.exp_pos lo).le hexp_le,
      Set.Ioc_union_Ioi_eq_Ioi (Real.exp_pos hi).le]
  have hint_left : IntegrableOn (fun u : ℝ => (u : ℂ) ^ (s - 1) • trapKer lo a b hi t u)
      (Set.Ioc (0 : ℝ) (Real.exp lo)) :=
    integrableOn_zero.congr_fun (fun u hu => by rw [trapKer_zero_of_le_exp hu.2, smul_zero]) measurableSet_Ioc
  have hint_mid : IntegrableOn (fun u : ℝ => (u : ℂ) ^ (s - 1) • trapKer lo a b hi t u)
      (Set.Ioc (Real.exp lo) (Real.exp hi)) := by
    simpa only [smul_eq_mul] using hc_int.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hint_right : IntegrableOn (fun u : ℝ => (u : ℂ) ^ (s - 1) • trapKer lo a b hi t u)
      (Set.Ioi (Real.exp hi)) :=
    integrableOn_zero.congr_fun (fun u hu => by rw [trapKer_zero_of_ge_exp h1 h2 h3 (Set.mem_Ioi.mp hu).le, smul_zero]) measurableSet_Ioi
  have hconv : MellinConvergent (trapKer lo a b hi t) s := by
    unfold MellinConvergent
    rw [hsplit_set]
    exact (hint_left.union hint_mid).union hint_right
  refine ⟨hconv, ?_⟩
  unfold mellin
  have hdisj1 : Disjoint (Set.Ioc (0 : ℝ) (Real.exp lo)) (Set.Ioc (Real.exp lo) (Real.exp hi)) :=
    Set.disjoint_left.mpr fun u hu1 hu2 => not_lt_of_ge hu1.2 hu2.1
  have hdisj2 : Disjoint (Set.Ioc (0 : ℝ) (Real.exp lo) ∪ Set.Ioc (Real.exp lo) (Real.exp hi)) (Set.Ioi (Real.exp hi)) := by
    rw [Set.Ioc_union_Ioc_eq_Ioc (Real.exp_pos lo).le hexp_le]
    exact Set.Ioc_disjoint_Ioi_same
  have hzero1 : ∫ u in Set.Ioc (0 : ℝ) (Real.exp lo), (u : ℂ) ^ (s - 1) • trapKer lo a b hi t u = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioc fun u hu => by rw [trapKer_zero_of_le_exp hu.2, smul_zero]]
    exact integral_zero _ _
  have hzero3 : ∫ u in Set.Ioi (Real.exp hi), (u : ℂ) ^ (s - 1) • trapKer lo a b hi t u = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun u hu => by
      rw [trapKer_zero_of_ge_exp h1 h2 h3 (Set.mem_Ioi.mp hu).le, smul_zero]]
    exact integral_zero _ _
  rw [hsplit_set, setIntegral_union hdisj2 measurableSet_Ioi (hint_left.union hint_mid) hint_right,
    setIntegral_union hdisj1 measurableSet_Ioc hint_left hint_mid, hzero1, hzero3, zero_add, add_zero]
  simp only [smul_eq_mul]
  rw [← intervalIntegral.integral_of_le hexp_le, intervalIntegral_comp_exp_complex hlo_hi _ hc_int]
  unfold smoothH
  refine intervalIntegral.integral_congr fun v hv => ?_
  rw [Set.uIcc_of_le hlo_hi] at hv
  have hexp_pos : 0 < Real.exp v := Real.exp_pos v
  unfold trapKer
  rw [ite_eq_right (not_le.mpr hexp_pos), Real.log_exp]
  have hcp1 : ((Real.exp v : ℝ) : ℂ) ^ (s - 1) = Complex.exp ((s - 1) * (v : ℂ)) := by
    rw [Complex.ofReal_exp, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
      Complex.log_exp (by simp only [Complex.ofReal_im, Left.neg_neg_iff]; exact Real.pi_pos)
        (by simp only [Complex.ofReal_im]; exact Real.pi_pos.le)]
    ring_nf
  have hcp2 : ((Real.exp v : ℝ) : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * I) =
      Complex.exp ((-(1 / 2 : ℂ) - (t : ℂ) * I) * (v : ℂ)) := by
    rw [Complex.ofReal_exp, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
      Complex.log_exp (by simp only [Complex.ofReal_im, Left.neg_neg_iff]; exact Real.pi_pos)
        (by simp only [Complex.ofReal_im]; exact Real.pi_pos.le)]
    ring_nf
  rw [hcp1, hcp2, Complex.ofReal_exp]
  have hexp_comb : Complex.exp (v : ℂ) * (Complex.exp ((s - 1) * (v : ℂ)) *
      (((trapW lo a b hi v / v : ℝ) : ℂ) * Complex.exp ((-(1 / 2 : ℂ) - (t : ℂ) * I) * (v : ℂ)))) =
      ((trapW lo a b hi v / v : ℝ) : ℂ) *
        (Complex.exp (v : ℂ) * Complex.exp ((s - 1) * (v : ℂ)) *
          Complex.exp ((-(1 / 2 : ℂ) - (t : ℂ) * I) * (v : ℂ))) := by ring
  rw [hexp_comb, ← Complex.exp_add, ← Complex.exp_add]
  congr 2; ring
theorem analyticOnNhd_smoothH {lo a b hi : ℝ} (h0 : 0 < lo) (h1 : lo < a) (h2 : a ≤ b) (h3 : b < hi) :
    AnalyticOnNhd ℂ (smoothH lo a b hi) Set.univ := by
  have hdiff_mellin : Differentiable ℂ (mellin (trapKer lo a b hi 0)) := by
    intro s
    have hloc : LocallyIntegrableOn (trapKer lo a b hi 0) (Set.Ioi 0) volume := by
      have hc : ContinuousOn (trapKer lo a b hi 0) (Set.Ioi 0) :=
        fun u hu => (continuousAt_trapKer h0 h1 h2 h3 hu).continuousWithinAt
      exact hc.locallyIntegrableOn measurableSet_Ioi
    have htop : trapKer lo a b hi 0 =O[atTop] (fun u : ℝ => u ^ (-(s.re + 1))) := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [Filter.eventually_ge_atTop (Real.exp hi)] with u hu
      rw [trapKer_zero_of_ge_exp h1 h2 h3 hu, norm_zero]
      positivity
    have hbot : trapKer lo a b hi 0 =O[nhdsWithin 0 (Set.Ioi 0)] (fun u : ℝ => u ^ (-(s.re - 1))) := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (Real.exp_pos lo))] with u hu
      rw [trapKer_zero_of_le_exp hu.le, norm_zero]
      positivity
    exact (mellin_hasDerivAt_of_isBigO_rpow hloc htop (by linarith) hbot (by linarith)).2.differentiableAt
  have heq : smoothH lo a b hi = fun s => mellin (trapKer lo a b hi 0) (s + (1 / 2 : ℂ)) := by
    funext s
    have hm := (hasMellin_trapKer h0 h1 h2 h3 (t := 0) (s + (1 / 2 : ℂ))).2
    simp only [Complex.ofReal_zero, zero_mul, add_zero, add_sub_cancel_right] at hm
    exact hm.symm
  rw [heq]
  exact (hdiff_mellin.comp (differentiable_id.add (differentiable_const _))).differentiableOn.analyticOnNhd isOpen_univ
theorem integrable_inv_one_add_sq_shift (t : ℝ) :
    Integrable (fun y : ℝ => (1 + (y - t) ^ 2)⁻¹) := by
  have h0 : Integrable (fun u : ℝ => (1 + u ^ 2)⁻¹) := by
    simpa [add_comm] using integrable_inv_one_add_sq
  exact h0.comp_sub_right t
theorem trapKer_term_eq_vertical_integral {lo a b hi t : ℝ}
    (h0 : 0 < lo) (h1 : lo < a) (h2 : a ≤ b) (h3 : b < hi)
    (hvi : VerticalIntegrable (mellin (trapKer lo a b hi t)) (3 / 2 : ℝ))
    (a_seq : ℕ → ℂ) {n : ℕ} (hn1 : 1 ≤ n) :
    a_seq n * trapKer lo a b hi t (n : ℝ) =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ y : ℝ, LSeries.term a_seq (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I) n *
          smoothH lo a b hi ((((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hinv := mellinInv_mellin_eq (3 / 2 : ℝ) (trapKer lo a b hi t) hnR
    (hasMellin_trapKer h0 h1 h2 h3 ((3 / 2 : ℝ) : ℂ)).1 hvi (continuousAt_trapKer h0 h1 h2 h3 hnR)
  rw [← hinv, mellinInv, Complex.real_smul, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hpull : a_seq n * ((1 / (2 * (Real.pi : ℂ))) *
        ∫ y : ℝ, ((n : ℝ) : ℂ) ^ (-(((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) •
          mellin (trapKer lo a b hi t) (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) =
      (1 / (2 * (Real.pi : ℂ))) *
        (a_seq n * ∫ y : ℝ, ((n : ℝ) : ℂ) ^ (-(((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) *
          mellin (trapKer lo a b hi t) (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) := by
    simp only [smul_eq_mul]; ring
  rw [hpull, ← integral_const_mul]
  refine congrArg ((1 / (2 * (Real.pi : ℂ))) * ·) ?_
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [(hasMellin_trapKer h0 h1 h2 h3 (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I)).2,
    LSeries.term_of_ne_zero (Nat.pos_iff_ne_zero.mp hn_pos),
    Complex.ofReal_natCast, Complex.cpow_neg]
  ring
theorem smoothPrimeSum_eq_vertical_integral {lo a b hi t : ℝ} {d : ℕ} [NeZero d]
    (h0 : 0 < lo) (h1 : lo < a) (h2 : a ≤ b) (h3 : b < hi)
    (χ : DirichletCharacter ℂ d)
    (hdecay : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ,
      ‖smoothH lo a b hi ((1 : ℂ) + ((y - t : ℝ) : ℂ) * I)‖ ≤ C * (1 + (y - t) ^ 2)⁻¹) :
    smoothPrimeSum lo a b hi t χ =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ y : ℝ, (-(deriv (DirichletCharacter.LFunction χ) ((3 / 2 : ℂ) + (y : ℂ) * I) /
            DirichletCharacter.LFunction χ ((3 / 2 : ℂ) + (y : ℂ) * I))) *
          smoothH lo a b hi (((3 / 2 : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
  rcases hdecay with ⟨C, hC_nn, hC_bd⟩
  let sLine : ℝ → ℂ := fun y => ((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I
  have hsLine_eq : ∀ y : ℝ, sLine y = (3 / 2 : ℂ) + (y : ℂ) * I := fun y => by
    dsimp [sLine]; push_cast; rfl
  have hs_cont : Continuous sLine :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hshift_eq : ∀ y : ℝ, sLine y - ((1 / 2 : ℂ) + (t : ℂ) * I) = (1 : ℂ) + ((y - t : ℝ) : ℂ) * I := fun y => by
    rw [hsLine_eq y]; push_cast; ring
  have hm_eq : ∀ y : ℝ, mellin (trapKer lo a b hi t) (sLine y) =
      smoothH lo a b hi (sLine y - ((1 / 2 : ℂ) + (t : ℂ) * I)) := fun y =>
    (hasMellin_trapKer h0 h1 h2 h3 (sLine y)).2
  have hc_H : Continuous (fun y : ℝ => smoothH lo a b hi (sLine y - ((1 / 2 : ℂ) + (t : ℂ) * I))) :=
    (continuousOn_univ.mp (analyticOnNhd_smoothH h0 h1 h2 h3).continuousOn).comp
      (hs_cont.sub continuous_const)
  have hvi : VerticalIntegrable (mellin (trapKer lo a b hi t)) (3 / 2 : ℝ) := by
    unfold VerticalIntegrable
    refine ((integrable_inv_one_add_sq_shift t).const_mul C).mono' ?_ (ae_of_all _ fun y => ?_)
    · exact (hc_H.congr fun y => (hm_eq y).symm).aestronglyMeasurable
    · rw [hm_eq y, hshift_eq y]; exact hC_bd y
  have hvi_H : Integrable (fun y : ℝ => ‖smoothH lo a b hi (sLine y - ((1 / 2 : ℂ) + (t : ℂ) * I))‖) :=
    (hvi.congr (Eventually.of_forall hm_eq)).norm
  let a_seq : ℕ → ℂ := (fun n : ℕ => χ n) * (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))
  have hsum : LSeriesSummable a_seq (3 / 2 : ℂ) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ (by simp; norm_num)
  have hterm_id : ∀ n : ℕ, 1 ≤ n →
      a_seq n * trapKer lo a b hi t (n : ℝ) =
        (1 / (2 * (Real.pi : ℂ))) *
          ∫ y : ℝ, LSeries.term a_seq (sLine y) n *
            smoothH lo a b hi (sLine y - ((1 / 2 : ℂ) + (t : ℂ) * I)) :=
    fun _ hn1 => trapKer_term_eq_vertical_integral h0 h1 h2 h3 hvi a_seq hn1
  have hfin_eq_tsum : smoothPrimeSum lo a b hi t χ =
      ∑' n : ℕ, (if n = 0 then 0 else a_seq n * trapKer lo a b hi t (n : ℝ)) := by
    rw [tsum_eq_sum (s := Finset.Icc 1 (Nat.floor (Real.exp hi)))]
    · unfold smoothPrimeSum
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hn0 : n ≠ 0 := by omega
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      simp only [hn0, ↓reduceIte, a_seq, Pi.mul_apply, trapKer, ite_eq_right (not_le.mpr hnR),
        Complex.ofReal_natCast]
      ring
    · intro n hn
      by_cases hn0 : n = 0
      · simp [hn0]
      · simp only [hn0, ↓reduceIte]
        have hgt : Nat.floor (Real.exp hi) < n := by
          by_contra hle
          exact hn (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn0, le_of_not_gt hle⟩)
        have hge : Real.exp hi ≤ (n : ℝ) := (Nat.lt_of_floor_lt hgt).le
        rw [trapKer_zero_of_ge_exp h1 h2 h3 hge, mul_zero]
  rw [hfin_eq_tsum]
  let F : ℕ → ℝ → ℂ := fun n y =>
    LSeries.term a_seq (sLine y) n * smoothH lo a b hi (sLine y - ((1 / 2 : ℂ) + (t : ℂ) * I))
  have hLHS_terms : ∀ n : ℕ,
      (if n = 0 then 0 else a_seq n * trapKer lo a b hi t (n : ℝ)) =
        (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ, F n y := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [F, LSeries.term_zero]
    · simp only [hn0, ↓reduceIte]
      exact hterm_id n (Nat.one_le_iff_ne_zero.mpr hn0)
  simp_rw [hLHS_terms, tsum_mul_left]
  refine congrArg ((1 / (2 * (Real.pi : ℂ))) * ·) ?_
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) volume := fun n => by
    have hc1 : Continuous (fun y : ℝ => LSeries.term a_seq (sLine y) n) := by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [LSeries.term_zero]; exact continuous_const
      · simp only [LSeries.term_of_ne_zero hn0]
        refine continuous_const.div (hs_cont.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hn0))) fun y => ?_
        rw [Ne, cpow_eq_zero_iff, not_and_or, Nat.cast_eq_zero]; exact Or.inl hn0
    exact (hc1.mul hc_H).aestronglyMeasurable
  have hsum_norm : Summable (fun n : ℕ => ‖LSeries.term a_seq (3 / 2 : ℂ) n‖) :=
    summable_norm_iff.mpr hsum
  have hF_norm_eq : ∀ (n : ℕ) (y : ℝ),
      ‖F n y‖ = ‖LSeries.term a_seq (3 / 2 : ℂ) n‖ *
        ‖smoothH lo a b hi (sLine y - ((1 / 2 : ℂ) + (t : ℂ) * I))‖ := fun n y => by
    simp only [F, norm_mul]
    have ht_norm : ‖LSeries.term a_seq (sLine y) n‖ = ‖LSeries.term a_seq (3 / 2 : ℂ) n‖ := by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · simp only [LSeries.term_of_ne_zero hn0, norm_div]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
          Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
        simp [sLine]
    rw [ht_norm]
  let Cy : ℝ → ℝ := fun y => ‖smoothH lo a b hi (sLine y - ((1 / 2 : ℂ) + (t : ℂ) * I))‖
  have hCy_meas : Measurable Cy := hc_H.norm.measurable
  have hlint_ne_top : (∑' n : ℕ, ∫⁻ y : ℝ, ‖F n y‖ₑ) ≠ ⊤ := by
    have hterm_lint : ∀ n : ℕ, ∫⁻ y : ℝ, ‖F n y‖ₑ =
        ENNReal.ofReal ‖LSeries.term a_seq (3 / 2 : ℂ) n‖ * ∫⁻ y : ℝ, ENNReal.ofReal (Cy y) := fun n => by
      have heq : (fun y : ℝ => ‖F n y‖ₑ) =
          fun y : ℝ => ENNReal.ofReal ‖LSeries.term a_seq (3 / 2 : ℂ) n‖ * ENNReal.ofReal (Cy y) := by
        ext y
        rw [← ofReal_norm, hF_norm_eq n y, ENNReal.ofReal_mul (norm_nonneg _)]
      rw [heq, lintegral_const_mul _ hCy_meas.ennreal_ofReal]
    simp_rw [hterm_lint, ENNReal.tsum_mul_right]
    refine ENNReal.mul_ne_top ?_ ?_
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hsum_norm]
      exact ENNReal.ofReal_ne_top
    · have hfin := hvi_H.2
      rw [hasFiniteIntegral_iff_eNorm] at hfin
      have heq : (fun y : ℝ => ENNReal.ofReal (Cy y)) = fun y : ℝ => ‖Cy y‖ₑ := by
        ext y; rw [Real.eNorm_eq_ofReal (norm_nonneg _)]
      rw [heq]; exact hfin.ne
  rw [← integral_tsum hF_meas hlint_ne_top]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [← hsLine_eq y]
  have hre : 1 < (sLine y).re := by simp [sLine]; norm_num
  have hL := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hre
  rw [← DirichletCharacter.LFunction_eq_LSeries χ hre,
    ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hre] at hL
  have hL' : LSeries a_seq (sLine y) =
      -(deriv (DirichletCharacter.LFunction χ) (sLine y) / DirichletCharacter.LFunction χ (sLine y)) := by
    dsimp [a_seq]; rw [hL, neg_div]
  dsimp only [F]
  rw [tsum_mul_right]
  change LSeries a_seq (sLine y) * _ = _
  rw [hL']
theorem log_five_add_abs_le (t u : ℝ) :
    Real.log (5 + |t + u|) ≤ Real.log (4 + |t|) + Real.log (2 + |u|) := by
  have h1 : 0 < 4 + |t| := by linarith [abs_nonneg t]
  have h2 : 0 < 2 + |u| := by linarith [abs_nonneg u]
  rw [← Real.log_mul h1.ne' h2.ne']
  refine Real.log_le_log (by linarith [abs_nonneg (t + u)]) ?_
  have htri : |t + u| ≤ |t| + |u| := abs_add_le t u
  nlinarith [abs_nonneg t, abs_nonneg u]
theorem integral_inv_sq_Ioi_one :
    IntegrableOn (fun u : ℝ => (u ^ 2)⁻¹) (Set.Ioi (1 : ℝ)) ∧
    (∫ u in Set.Ioi (1 : ℝ), (u ^ 2)⁻¹) = 1 := by
  have heq : Set.EqOn (fun u : ℝ => u ^ (-(2 : ℝ))) (fun u : ℝ => (u ^ 2)⁻¹) (Set.Ioi (1 : ℝ)) := by
    intro u hu
    dsimp only
    have hu_pos : 0 < u := lt_trans zero_lt_one (Set.mem_Ioi.mp hu)
    rw [Real.rpow_neg hu_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hint0 : IntegrableOn (fun u : ℝ => u ^ (-(2 : ℝ))) (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  refine ⟨hint0.congr_fun heq measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi heq, integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
  norm_num
theorem integral_piece_const_inv_sq {I0 V2 : ℝ} (_hI0 : 0 ≤ I0) (_hV2 : 0 ≤ V2) :
    Integrable (fun u : ℝ => if |u| ≤ 1 then I0 else V2 / u ^ 2) ∧
    (∫ u : ℝ, if |u| ≤ 1 then I0 else V2 / u ^ 2) = 2 * (I0 + V2) := by
  let g : ℝ → ℝ := fun u => if |u| ≤ 1 then I0 else V2 / u ^ 2
  have hIoi_eq : Set.EqOn (fun u : ℝ => V2 * (u ^ 2)⁻¹) g (Set.Ioi (1 : ℝ)) := fun u hu => by
    have hu1 : 1 < u := Set.mem_Ioi.mp hu
    have hu0 : 0 < u := lt_trans zero_lt_one hu1
    dsimp [g]
    rw [ite_eq_right (not_le.mpr (by rw [abs_of_pos hu0]; exact hu1)), div_eq_mul_inv]
  have hIoi_int : IntegrableOn g (Set.Ioi (1 : ℝ)) :=
    IntegrableOn.congr_fun (integral_inv_sq_Ioi_one.1.const_mul V2) hIoi_eq measurableSet_Ioi
  have hIio_int : IntegrableOn g (Set.Iio (-1 : ℝ)) := by
    have h := hIoi_int.comp_neg
    simpa only [Set.neg_Ioi, g, abs_neg, neg_sq] using h
  have hIcc_int : IntegrableOn g (Set.Icc (-1 : ℝ) 1) :=
    IntegrableOn.congr_fun continuousOn_const.integrableOn_Icc
      (fun u hu => (ite_eq_left (abs_le.mpr hu)).symm) measurableSet_Icc
  have hun : (Set.univ : Set ℝ) = Set.Icc (-1 : ℝ) 1 ∪ (Set.Iio (-1 : ℝ) ∪ Set.Ioi (1 : ℝ)) := by
    ext u
    simp only [Set.mem_univ, Set.mem_union, Set.mem_Icc, Set.mem_Iio, Set.mem_Ioi, true_iff]
    rcases lt_or_ge u (-1) with h1 | h1
    · exact Or.inr (Or.inl h1)
    · rcases lt_or_ge 1 u with h2 | h2
      · exact Or.inr (Or.inr h2)
      · exact Or.inl ⟨h1, h2⟩
  have h1i : Integrable g := by
    rw [← integrableOn_univ, hun]
    exact hIcc_int.union (hIio_int.union hIoi_int)
  refine ⟨h1i, ?_⟩
  have hc1 := integral_add_compl (s := Set.Icc (-1 : ℝ) 1) measurableSet_Icc h1i
  have hcompl : (Set.Icc (-1 : ℝ) 1)ᶜ = Set.Iio (-1 : ℝ) ∪ Set.Ioi (1 : ℝ) := by
    ext u; simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, not_and_or, not_le]
  rw [← hc1, hcompl, setIntegral_union
    (Set.disjoint_left.mpr fun u hu1 hu2 => by linarith [Set.mem_Iio.mp hu1, Set.mem_Ioi.mp hu2])
    measurableSet_Ioi hIio_int hIoi_int]
  have he1 : (∫ u in Set.Icc (-1 : ℝ) 1, g u) = 2 * I0 := by
    rw [setIntegral_congr_fun measurableSet_Icc fun u hu => ite_eq_left (abs_le.mpr hu),
      setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
    ring
  have he2 : (∫ u in Set.Ioi (1 : ℝ), g u) = V2 := by
    rw [← setIntegral_congr_fun measurableSet_Ioi hIoi_eq, integral_const_mul, integral_inv_sq_Ioi_one.2, mul_one]
  have he3 : (∫ u in Set.Iio (-1 : ℝ), g u) = V2 := by
    have h := integral_comp_neg_Ioi (f := g) (1 : ℝ)
    have h_eq : (fun u : ℝ => g (-u)) = g := by funext u; dsimp [g]; simp [abs_neg]
    rw [h_eq] at h
    rw [← MeasureTheory.integral_Iic_eq_integral_Iio]
    exact h.symm.trans he2
  rw [he1, he2, he3]; ring
theorem integral_piece_log_inv_sq {I0 V2 : ℝ} (hI0 : 0 ≤ I0) (hV2 : 0 ≤ V2) :
    Integrable (fun u : ℝ => if |u| ≤ 1 then I0 * Real.log 3 else V2 * Real.log (2 + |u|) / u ^ 2) ∧
    (∫ u : ℝ, if |u| ≤ 1 then I0 * Real.log 3 else V2 * Real.log (2 + |u|) / u ^ 2) ≤
      2 * (I0 * Real.log 3 + 3 * V2) := by
  have hlog3_le2 : Real.log 3 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h1' : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2' := pow_le_pow_left₀ (by norm_num) h1' 2
    rw [← Real.exp_nat_mul] at h2'; norm_num at h2'; linarith
  have h1_ioi : IntegrableOn (fun u : ℝ => (2 : ℝ) / u ^ 2) (Set.Ioi (1 : ℝ)) ∧
      ∫ u in Set.Ioi (1 : ℝ), (2 : ℝ) / u ^ 2 = 2 := by
    simp_rw [div_eq_mul_inv]
    refine ⟨integral_inv_sq_Ioi_one.1.const_mul 2, ?_⟩
    rw [integral_const_mul, integral_inv_sq_Ioi_one.2]; norm_num
  have h2_ioi : IntegrableOn (fun u : ℝ => Real.log u / u ^ 2) (Set.Ioi (1 : ℝ)) ∧
      ∫ u in Set.Ioi (1 : ℝ), Real.log u / u ^ 2 = 1 := by
    have hd : ∀ u ∈ Set.Ici (1 : ℝ), HasDerivAt (fun x : ℝ => -((Real.log x + 1) / x)) (Real.log u / u ^ 2) u := fun u hu => by
      have hu0 : u ≠ 0 := by linarith [Set.mem_Ici.mp hu]
      have h := (((Real.hasDerivAt_log hu0).add_const (1 : ℝ)).div (hasDerivAt_id u) hu0).neg
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl) |>.congr_deriv ?_
      simp only [id_eq]; field_simp [hu0]; ring
    have hlim : Tendsto (fun x : ℝ => -((Real.log x + 1) / x)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
        simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have h1' : Tendsto (fun x : ℝ => (1 : ℝ) / x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
      simpa [add_div] using (h0.add h1').neg
    have hint := integrableOn_Ioi_deriv_of_nonneg' hd
      (fun u hu => div_nonneg (Real.log_nonneg (Set.mem_Ioi.mp hu).le) (sq_nonneg u))
      hlim
    refine ⟨hint, ?_⟩
    simpa using integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hlim
  have htail_int : IntegrableOn (fun u : ℝ => (2 + Real.log u) / u ^ 2) (Set.Ioi (1 : ℝ)) ∧
      ∫ u in Set.Ioi (1 : ℝ), (2 + Real.log u) / u ^ 2 = 3 := by
    have heq : (fun u : ℝ => (2 + Real.log u) / u ^ 2) = fun u => 2 / u ^ 2 + Real.log u / u ^ 2 := by
      funext u; exact add_div _ _ _
    rw [heq]
    exact ⟨h1_ioi.1.add h2_ioi.1, by rw [integral_add h1_ioi.1 h2_ioi.1, h1_ioi.2, h2_ioi.2]; norm_num⟩
  let dom2 : ℝ → ℝ := fun u => if |u| ≤ 1 then I0 * Real.log 3 else V2 * ((2 + Real.log |u|) / u ^ 2)
  have hIoi_eq : Set.EqOn (fun u : ℝ => V2 * ((2 + Real.log u) / u ^ 2)) dom2 (Set.Ioi (1 : ℝ)) := fun u hu => by
    have hu1 : 1 < u := Set.mem_Ioi.mp hu
    have hu_pos : 0 < u := lt_trans zero_lt_one hu1
    dsimp [dom2]
    rw [ite_eq_right (not_le.mpr (by rw [abs_of_pos hu_pos]; exact hu1)), abs_of_pos hu_pos]
  have hIoi' : IntegrableOn dom2 (Set.Ioi (1 : ℝ)) :=
    IntegrableOn.congr_fun (htail_int.1.const_mul V2) hIoi_eq measurableSet_Ioi
  have hIio' : IntegrableOn dom2 (Set.Iio (-1 : ℝ)) := by
    have h := hIoi'.comp_neg
    simpa only [Set.neg_Ioi, dom2, abs_neg, neg_sq] using h
  have hIcc' : IntegrableOn dom2 (Set.Icc (-1 : ℝ) 1) :=
    IntegrableOn.congr_fun continuousOn_const.integrableOn_Icc
      (fun u hu => (ite_eq_left (abs_le.mpr hu)).symm) measurableSet_Icc
  have hun : (Set.univ : Set ℝ) = Set.Icc (-1 : ℝ) 1 ∪ (Set.Iio (-1 : ℝ) ∪ Set.Ioi (1 : ℝ)) := by
    ext u
    simp only [Set.mem_univ, Set.mem_union, Set.mem_Icc, Set.mem_Iio, Set.mem_Ioi, true_iff]
    rcases lt_or_ge u (-1) with h1 | h1
    · exact Or.inr (Or.inl h1)
    · rcases lt_or_ge 1 u with h2 | h2
      · exact Or.inr (Or.inr h2)
      · exact Or.inl ⟨h1, h2⟩
  have hdom2_int : Integrable dom2 := by
    rw [← integrableOn_univ, hun]
    exact hIcc'.union (hIio'.union hIoi')
  have hpt_le : ∀ u : ℝ,
      (if |u| ≤ 1 then I0 * Real.log 3 else V2 * Real.log (2 + |u|) / u ^ 2) ≤ dom2 u := fun u => by
    dsimp [dom2]
    split_ifs with hu
    · exact le_rfl
    · push Not at hu
      have hlog : Real.log (2 + |u|) ≤ 2 + Real.log |u| := by
        have h2 := Real.log_le_log (by linarith) (show 2 + |u| ≤ 3 * |u| by linarith)
        rw [Real.log_mul (by norm_num) (by linarith)] at h2; linarith
      have hm := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hV2) (sq_nonneg u)
      simpa [mul_div_assoc] using hm
  have h2i : Integrable (fun u : ℝ => if |u| ≤ 1 then I0 * Real.log 3 else V2 * Real.log (2 + |u|) / u ^ 2) := by
    have hcont_out : ContinuousOn (fun u : ℝ => V2 * Real.log (2 + |u|) / u ^ 2) (Set.Iio (-1 : ℝ) ∪ Set.Ioi (1 : ℝ)) := by
      intro u hu
      have hu0 : u ≠ 0 := by
        rcases hu with h1 | h2
        · linarith [Set.mem_Iio.mp h1]
        · linarith [Set.mem_Ioi.mp h2]
      have hlog_c : ContinuousAt (fun x : ℝ => Real.log (2 + |x|)) u :=
        (Real.continuousAt_log (by linarith [abs_nonneg u])).comp (continuousAt_const.add continuous_abs.continuousAt)
      exact ((continuousAt_const.mul hlog_c).div (continuousAt_id.pow 2) (pow_ne_zero 2 hu0)).continuousWithinAt
    have hmeas_f : AEStronglyMeasurable
        (fun u : ℝ => if |u| ≤ 1 then I0 * Real.log 3 else V2 * Real.log (2 + |u|) / u ^ 2) volume := by
      have h1_m : AEStronglyMeasurable
          (fun u : ℝ => if |u| ≤ 1 then I0 * Real.log 3 else V2 * Real.log (2 + |u|) / u ^ 2)
          (volume.restrict (Set.Icc (-1 : ℝ) 1)) :=
        continuousOn_const.aestronglyMeasurable measurableSet_Icc |>.congr
          (ae_restrict_of_forall_mem measurableSet_Icc fun u hu => (ite_eq_left (abs_le.mpr hu)).symm)
      have h2_m : AEStronglyMeasurable
          (fun u : ℝ => if |u| ≤ 1 then I0 * Real.log 3 else V2 * Real.log (2 + |u|) / u ^ 2)
          (volume.restrict (Set.Iio (-1 : ℝ) ∪ Set.Ioi (1 : ℝ))) :=
        (hcont_out.aestronglyMeasurable (measurableSet_Iio.union measurableSet_Ioi)).congr
          (ae_restrict_of_forall_mem (measurableSet_Iio.union measurableSet_Ioi) fun u hu => by
            have habs : 1 < |u| := by
              rcases hu with h1 | h2
              · rw [abs_of_neg (by linarith [Set.mem_Iio.mp h1])]; linarith [Set.mem_Iio.mp h1]
              · rw [abs_of_pos (by linarith [Set.mem_Ioi.mp h2])]; exact Set.mem_Ioi.mp h2
            exact (ite_eq_right (not_le.mpr habs)).symm)
      have huni := aestronglyMeasurable_union_iff.mpr ⟨h1_m, h2_m⟩
      rw [← hun, Measure.restrict_univ] at huni
      exact huni
    refine hdom2_int.mono' hmeas_f (ae_of_all _ fun u => ?_)
    rw [Real.norm_of_nonneg (by
      split_ifs
      · exact mul_nonneg hI0 (Real.log_nonneg (by norm_num))
      · exact div_nonneg (mul_nonneg hV2 (Real.log_nonneg (by linarith [abs_nonneg u]))) (sq_nonneg _))]
    exact hpt_le u
  refine ⟨h2i, (integral_mono h2i hdom2_int hpt_le).trans_eq ?_⟩
  have hc1 := integral_add_compl (s := Set.Icc (-1 : ℝ) 1) measurableSet_Icc hdom2_int
  have hcompl : (Set.Icc (-1 : ℝ) 1)ᶜ = Set.Iio (-1 : ℝ) ∪ Set.Ioi (1 : ℝ) := by
    ext u; simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, not_and_or, not_le]
  rw [← hc1, hcompl, setIntegral_union
    (Set.disjoint_left.mpr fun u hu1 hu2 => by linarith [Set.mem_Iio.mp hu1, Set.mem_Ioi.mp hu2])
    measurableSet_Ioi hIio' hIoi']
  have he1 : (∫ u in Set.Icc (-1 : ℝ) 1, dom2 u) = 2 * (I0 * Real.log 3) := by
    rw [setIntegral_congr_fun measurableSet_Icc fun u hu => ite_eq_left (abs_le.mpr hu),
      setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
    ring
  have he2 : (∫ u in Set.Ioi (1 : ℝ), dom2 u) = 3 * V2 := by
    rw [← setIntegral_congr_fun measurableSet_Ioi hIoi_eq, integral_const_mul, htail_int.2]; ring
  have he3 : (∫ u in Set.Iio (-1 : ℝ), dom2 u) = 3 * V2 := by
    have h := integral_comp_neg_Ioi (f := dom2) (1 : ℝ)
    have h_eq : (fun u : ℝ => dom2 (-u)) = dom2 := by funext u; dsimp [dom2]; simp [abs_neg]
    rw [h_eq] at h
    rw [← MeasureTheory.integral_Iic_eq_integral_Iio]
    exact h.symm.trans he2
  rw [he1, he2, he3]; ring
end SwitchedContourProto
