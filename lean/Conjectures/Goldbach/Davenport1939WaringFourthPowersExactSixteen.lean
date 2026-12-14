import Conjectures.Goldbach.Davenport1939WaringFourthPowersExactSixteen.DavenportMajorAggregate
import Conjectures.Goldbach.Davenport1939WaringFourthPowersExactSixteen.DavenportWaringMinor
import Conjectures.Goldbach.Davenport1939WaringFourthPowersExactSixteen.DavenportLower
import Conjectures.Goldbach.Davenport1939WaringFourthPowersExactSixteen.VendorWaring.WaringUniformDensities

open MeasureTheory Filter
open scoped BigOperators Topology
namespace DavenportExact
open AnalyticNumberTheory.AdditiveNumberTheory
open DavenportMajorAggregate DavenportWaringDissection DavenportWaringMinor
open DavenportWideArcs (cut)
noncomputable section

theorem quartic_count_approx {P n : ℕ} (hP : 2 ≤ P) (hn : n < (P+1)^4)
    {C K : ℝ} (hC : 0 ≤ C)
    (hMajor : ‖majorArcIntegral (W P n) (cut P:ℝ) (recipSpan P) - A P n‖ ≤
        C*(P:ℝ)^(47/4:ℝ))
    (hMinor : ‖minorArcIntegral (W P n) (cut P:ℝ) (recipSpan P)‖ ≤
        K*(P:ℝ)^(12-1/12:ℝ)) :
    ‖(waringCount 4 16 n:ℂ)/(P:ℂ)^12 - truncMain P n‖ ≤
      (C+K)*(P:ℝ)^(-(1/12:ℝ)) := by
  have h₀ : (0:ℝ) < P := Nat.cast_pos.mpr (by omega)
  have h1 : (1:ℝ) ≤ P := by exact_mod_cast (show 1 ≤ P by omega)
  have hPnz : (P:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heq : (waringCount 4 16 n:ℂ) =
      majorArcIntegral (W P n) (cut P:ℝ) (recipSpan P) +
      minorArcIntegral (W P n) (cut P:ℝ) (recipSpan P) :=
    waringCount_eq_arcIntegrals (s:=16) (by omega) hn
      (dissection_parameters hP).1 (dissection_parameters hP).2
  have hh : ‖(waringCount 4 16 n:ℂ)- A P n‖ ≤ (C+K)*(P:ℝ)^(12-1/12:ℝ) := by
    rw [heq, add_sub_right_comm, add_mul]
    refine (norm_add_le _ _).trans (add_le_add (hMajor.trans ?_) hMinor)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)) hC
  rw [show (waringCount 4 16 n:ℂ)/(P:ℂ)^12 - truncMain P n =
    ((waringCount 4 16 n:ℂ) - A P n)/(P:ℂ)^12 by rw [A_eq hP]; field_simp,
    norm_div,norm_pow,Complex.norm_natCast,div_le_iff₀ (pow_pos h₀ _)]
  calc
    _ ≤ _ := hh
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_natCast (P:ℝ) 12,← Real.rpow_add h₀]
      norm_num [show -(1/12:ℝ)+(12:ℕ)=12-1/12 by norm_num]

theorem count_approx_limit {ι : Type*} {l : Filter ι} (P n : ι → ℕ) (hP : Tendsto P l atTop)
    (hn : ∀ᶠ i in l, n i < (P i+1)^4) :
    Tendsto (fun i => (waringCount 4 16 (n i):ℂ)/(P i:ℂ)^12 -
      waringSingularSeries 4 16 (n i)*waringSingularIntegral 16 4 (n i/(P i:ℝ)^4)) l (𝓝 0) := by
  obtain ⟨C,hC,hM⟩ := major_approximation
  obtain ⟨K,hK,hm⟩ := minor_actual_waring_bound
  have hZ : Tendsto (fun i => (waringCount 4 16 (n i):ℂ)/(P i:ℂ)^12 -
       truncMain (P i) (n i)) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (g := fun i => (C+K)*(P i:ℝ)^(-(1/12:ℝ)))
      (.of_forall fun _ => norm_nonneg _) ?_ ?_
    · filter_upwards [hP.eventually_ge_atTop 2, hn] with i hi hni
      exact quartic_count_approx hi hni hC.le (hM (P i) (n i) hi) (hm (P i) (n i) hi)
    · have hR := (tendsto_rpow_neg_atTop (show (0:ℝ) < 1/12 by norm_num)).comp
        (tendsto_natCast_atTop_atTop.comp hP)
      simpa only [Function.comp_apply,mul_zero] using hR.const_mul (C+K)
  simpa only [sub_add_sub_cancel,zero_add] using hZ.add (truncMain_limit P n hP)

theorem upper :
    ∃ N0 : ℕ, 1 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N →
      ∃ xs : Fin 16 → ℕ, Finset.sum Finset.univ (fun i : Fin 16 => (xs i)^4) = N := by
  let u (n : ℕ) := (n:ℝ)^(1/4:ℝ)
  let P (n : ℕ) := ⌊u n⌋₊+1
  let t (n : ℕ) := n/(P n:ℝ)^4
  let c : ℝ := Real.Gamma (1/4+1)^16/Real.Gamma (16/4)
  have hc : 0 < c := div_pos (pow_pos (Real.Gamma_pos_of_pos (by norm_num)) _)
    (Real.Gamma_pos_of_pos (by norm_num))
  have hu : Tendsto u atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hP : Tendsto P atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_succ _) (tendsto_nat_floor_atTop.comp hu)
  have hP0 (n : ℕ) : 0 < (P n:ℝ) := by dsimp [P]; positivity
  have hp (n : ℕ) : u n < P n := by
    simpa only [P,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one (u n)
  have hUP (n : ℕ) : u n^4 = (n:ℝ) := by
    dsimp [u]
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  have hnP (n : ℕ) : (n:ℝ) < (P n:ℝ)^4 := by
    rw [← hUP n]
    exact pow_lt_pow_left₀ (hp n) (by dsimp [u]; positivity) (by norm_num)
  have hn (n : ℕ) : n < (P n+1)^4 := by
    have h : n < (P n)^4 := by exact_mod_cast hnP n
    exact h.trans_le (Nat.pow_le_pow_left (Nat.le_succ _) _)
  have hCut (n : ℕ) (hn : 1 ≤ n) : (P n:ℝ) ≤ 2*u n := by
    have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hu1 : 1 ≤ u n := Real.one_le_rpow h1 (by norm_num)
    dsimp [P]
    push_cast
    linarith [Nat.floor_le (zero_le_one.trans hu1)]
  obtain ⟨b,hb,hS⟩ := exists_pos_le_waringSingularSeries_re_of_four_mul (k:=4) (s:=16) (by omega) (by omega)
  let eps : ℝ := b*c*(1/16:ℝ)^3/2
  have heps : 0 < eps := by dsimp [eps]; positivity
  let main (n : ℕ) : ℂ := waringSingularSeries 4 16 n * waringSingularIntegral 16 4 (t n)
  have hMain (n : ℕ) (hn1 : 1 ≤ n) : 2*eps ≤ (main n).re := by
    have hn0 : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
    have ht1 : t n < 1 := (div_lt_one (pow_pos (hP0 n) _)).mpr (hnP n)
    have ht0 : 0 < t n := div_pos hn0 (pow_pos (hP0 n) _)
    have ht_lo : (1/16:ℝ) ≤ t n := by
      apply (le_div_iff₀ (pow_pos (hP0 n) _)).mpr
      have h := pow_le_pow_left₀ (hP0 n).le (hCut n hn1) 4
      rw [mul_pow,hUP] at h
      nlinarith
    have hJ := waringSingularIntegral_eq_density (s:=16) (k:=4) (by omega) (by omega) ht0 ht1
    have hJ' : waringSingularIntegral 16 4 (t n) = Complex.ofReal (c*(t n)^3) := by
      simpa [c,show ((16:ℝ) / 4 - 1)=((3:ℕ):ℝ) by norm_num, Real.rpow_natCast] using hJ
    change _ ≤ (waringSingularSeries 4 16 n * waringSingularIntegral 16 4 (t n)).re
    rw [hJ',Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    calc
      _ = b*(c*(1/16:ℝ)^3) := by dsimp [eps]; ring
      _ ≤ (waringSingularSeries 4 16 n).re * (c*(t n)^3) :=
        mul_le_mul (hS n)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) ht_lo 3) hc.le)
          (by positivity) (hb.le.trans (hS n))
  have hv := count_approx_limit P id hP (.of_forall hn)
  have hpos : ∀ᶠ n in atTop, 0 < waringCount 4 16 n := by
    filter_upwards [Metric.tendsto_nhds.mp hv eps heps,eventually_ge_atTop 1] with n hE hn1
    by_contra! hnz
    have hz : waringCount 4 16 n = 0 := by omega
    change dist ((waringCount 4 16 n:ℂ)/(P n:ℂ)^12 - main n) 0 < eps at hE
    rw [dist_zero_right, hz, Nat.cast_zero,zero_div,zero_sub,norm_neg] at hE
    have hN := Complex.re_le_norm (main n)
    linarith [hMain n hn1]
  obtain ⟨N0,hN0⟩ := eventually_atTop.1 hpos
  refine ⟨max 1 N0,le_max_left _ _,fun N hN => ?_⟩
  exact (waringCount_pos_iff (by omega)).mp (hN0 N ((le_max_right _ _).trans hN))

end
end DavenportExact

theorem Conjectures.Goldbach.Davenport1939WaringFourthPowersExactSixteen : (letI := Classical.propDecidable;
(∃ N0 : ℕ, 1 ≤ N0 ∧
  ∀ N : ℕ, N0 ≤ N →
    ∃ xs : Fin 16 → ℕ, Finset.sum Finset.univ (fun i : Fin 16 => (xs i) ^ 4) = N) ∧
(∀ N0 : ℕ, ∃ N : ℕ, N0 ≤ N ∧
  ¬∃ xs : Fin 15 → ℕ, Finset.sum Finset.univ (fun i : Fin 15 => (xs i) ^ 4) = N)) :=
  ⟨DavenportExact.upper,DavenportFourthPowersLower.davenport_fourth_power_lower⟩

