import Conjectures.Legendre.RichertWeightFloor.GridFinalCore
import Conjectures.Legendre.RichertWeightFloor.PrimeEndpoint
import Conjectures.Legendre.RichertWeightFloor.Cousin
import Conjectures.Legendre.RichertWeightFloor.SieveEndpoint
import Conjectures.Legendre.RichertWeightFloor.ProfileCenter

section PrimeRoughPart

open Filter Finset Dyadic2k.RI IwaniecLaborde

namespace LegendreFloor.Sieve

noncomputable section

private theorem empty_cover (P : Empty → ℝ) :
    Cover (1/2000) (ballBox P 1) (1/4) := by
  intro r hr hR
  refine ⟨∅, true, fun μ ν hμ hν => ?_⟩
  have hμ0 : μ = 0 := by
    have hl := hμ.1
    have hu := hμ.2
    simp [total] at hl hu
    exact le_antisymm hu hl
  have hν0 : ν = 0 := by
    have hl := hν.1
    have hu := hν.2
    simp [total] at hl hu
    exact le_antisymm hu hl
  subst μ
  subst ν
  change Expo (1/2000) (0+r) (0+0)
  simp only [zero_add, Expo]
  exact ⟨by linarith, by norm_num, Or.inl (by norm_num)⟩

private theorem sift_one_eq_count {n : ℕ} (hn : 3 ≤ n) :
    sift n ⌈X n ^ (1/8 : ℝ)⌉₊ (1 : AF) = count n 1 := by
  change sift n (baseCutoff n) (1 : AF) = count n 1
  rw [sift_of_clear (clear_one _) n]
  calc
    _ = ∑ m ∈ window n, (if m.Coprime (IwaniecLaborde.primorial (baseCutoff n)) then 1 else 0 : ℝ) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have he : divisorSum (⇑(1 : AF)) m = 1 := by
        unfold divisorSum
        rw [← ArithmeticFunction.coe_mul_zeta_apply, one_mul]
        simp [ArithmeticFunction.zeta_apply_ne (window_ne_zero hm)]
      rw [he, one_mul]
    _ = _ := by
      rw [← Finset.sum_filter, marker_rough_filter hn]
      simp [count]

theorem rough_upper : ∀ᶠ n : ℕ in atTop, L n * count n 1 ≤ 20 * (2*n:ℝ) := by
  let P : Empty → ℝ := fun i => nomatch i
  let f : Family Empty := fun _ i => nomatch i
  have h := bound_upper_leaf (z := 1/8) (by norm_num : 0 < (1/2000 : ℝ)) (by norm_num)
    (by norm_num : (0 : ℝ) < 1) (empty_cover P) (fun i => nomatch i)
    (by norm_num) (by norm_num)
  obtain ⟨ρ,hρ,hb⟩ := h 1 (by norm_num)
  have hf : Regular P ρ f := by
    refine ⟨1, by norm_num, ?_⟩
    filter_upwards with n
    constructor
    · exact fun i => Empty.elim i
    · simp
  have hv : upperMain (1/4) (1/8) = 8 := by
    rw [upperMain, leafUpperProfile_initial (by norm_num) (by norm_num)]
    norm_num
  have hh := hb f hf (1/8) (by simpa using hρ)
  filter_upwards [hh, eventually_ge_atTop (3 : ℕ)] with n hn hN
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  simp only [hv, one_mul, score, Finset.univ_eq_empty, Finset.prod_empty] at hn
  rw [mul_one, sift_one_eq_count hN] at hn
  exact ((div_le_iff₀ (by positivity : 0 < 2*(n:ℝ))).mp hn).trans (by nlinarith)

end

end LegendreFloor.Sieve

end PrimeRoughPart

section PrimeFinalPart

open Filter MeasureTheory

namespace LegendreFloor.Sieve
noncomputable section

private theorem marked_initial (n : ℕ) : markedTotal n (1/8) = 0 := by
  have hz : markBox (band n (1/8) (1/8)) (mark n) = 0 := by
    ext p
    rw [markBox_band]
    simp [band]
  rw [markedTotal,hz]
  simp [sift]

theorem marker_bound_of_prices
    {B : ℝ → ℝ} {C : ℝ}
    (hB : ∀ x ∈ Set.Ico (1/8 : ℝ) (1/2), Bound (fun _ : Unit => x) (1/8) 1 (B x))
    (hint : IntervalIntegrable (fun x => B x * ((1-2*x)/x)) volume (1/8) (1/2))
    (hc : (∫ x in (1/8 : ℝ)..(1/2), B x * ((1-2*x)/x)) < C) :
    ∀ᶠ n : ℕ in atTop,
      (∑ p ∈ primeBand n, mark n p * count n p) ≤ (C : ℝ) * (2 * n / L n) := by
  let g : ℝ → ℝ := fun x => if x = 1/2 then 480 else B x * ((1-2*x)/x)
  have heq : Set.EqOn (fun x => B x * ((1-2*x)/x)) g (Set.uIoo (1/8) (1/2)) := by
    rw [Set.uIoo_of_le (by norm_num : (1/8:ℝ) ≤ 1/2)]
    intro x hx
    exact (ite_eq_right hx.2.ne).symm
  have hg := hint.congr_uIoo heq
  rw [intervalIntegral.integral_congr_uIoo heq] at hc
  have hlocal (x : ℝ) (hx : x ∈ Set.Icc (1/8 : ℝ) (1/2)) (ε : ℝ) (hε : 0 < ε) :
      ∃ δ : ℝ, 0 < δ ∧ ∀ u v : ℝ, 1/8 ≤ u → u ≤ x → x ≤ v → v ≤ 1/2 → v-u < δ →
        ∀ᶠ n : ℕ in atTop, markedTotal n v - markedTotal n u ≤
          (g x + ε) * (v-u) + ε * (v-u) := by
    rcases hx.2.eq_or_lt with rfl | hlt
    · refine ⟨1,one_pos,?_⟩
      intro u v hu hu' hv hv' _
      have he : v = 1/2 := le_antisymm hv' hv
      subst v
      filter_upwards [marked_endpoint rough_upper hu hu'] with n hn
      rw [show g (1/2) = 480 by simp [g]]
      nlinarith
    · rw [show g x = B x * ((1-2*x)/x) from ite_eq_right hlt.ne]
      exact marked_local (by linarith [hx.1]) (hB x ⟨hx.1,hlt⟩) ε hε
  have h := slope_integral (by norm_num) hg hlocal _ (sub_pos.mpr hc)
  filter_upwards [h,eventually_ge_atTop 3,baseL_atTop.eventually_gt_atTop 0]
    with n hn hn3 hL
  rw [marked_initial, sub_zero,add_sub_cancel] at hn
  rw [marker_eq_sift hn3, ← mul_div_assoc, le_div_iff₀ hL, mul_comm _ (L n)]
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  exact (div_le_iff₀ (by positivity : (0:ℝ) < 2 * n)).mp hn

end
end LegendreFloor.Sieve

end PrimeFinalPart

section GridFinalLocalPart

open Filter MeasureTheory

namespace LegendreFloor.Sieve

noncomputable section

/-- Integrate a constant bound on one grid cell, allowing a separate value
of the local bound at the right endpoint. -/
theorem grid_marked_local {a b B : ℝ} (ha : 0 < a) (ha' : 1 / 8 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 1 / 2)
    (hB : ∀ v ∈ Set.Ico a b, Bound (fun _ : Unit => v) (1 / 8) 1 B)
    (hr : b < 1 / 2 → ∃ D : ℝ, Bound (fun _ : Unit => b) (1 / 8) 1 D)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, markedTotal n b - markedTotal n a ≤
      B * (Real.log b - Real.log a - 2 * (b - a)) + ε := by
  obtain ⟨D, hD⟩ : ∃ D : ℝ, b < 1 / 2 → Bound (fun _ : Unit => b) (1 / 8) 1 D := by
    by_cases h : b < 1 / 2
    · obtain ⟨D, hD⟩ := hr h
      exact ⟨D, fun _ => hD⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  let f : ℝ → ℝ := fun x => B * ((1 - 2 * x) / x)
  let g : ℝ → ℝ := fun x =>
    if x = b then (if b = 1 / 2 then 480 else D * ((1 - 2 * b) / b)) else f x
  have hx0 (x : ℝ) (hx : x ∈ Set.Icc a b) : x ≠ 0 := (ha.trans_le hx.1).ne'
  have hcont : ContinuousOn f (Set.Icc a b) :=
    continuousOn_const.mul
      ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).div continuousOn_id hx0)
  have hi : IntervalIntegrable f volume a b := hcont.intervalIntegrable_of_Icc hab
  have hfg : Set.EqOn f g (Set.uIoo a b) := by
    rw [Set.uIoo_of_le hab]
    intro x hx
    exact (ite_eq_right hx.2.ne).symm
  have hg := hi.congr_uIoo hfg
  have hInt : (∫ x in a..b, g x) = B * (Real.log b - Real.log a - 2 * (b - a)) := by
    rw [← intervalIntegral.integral_congr_uIoo hfg]
    have hderiv (x : ℝ) (hx : x ∈ Set.uIcc a b) :
        HasDerivAt (fun t => B * (Real.log t - 2 * t)) (f x) x := by
      rw [Set.uIcc_of_le hab] at hx
      have h₀ := hx0 x hx
      refine (((Real.hasDerivAt_log h₀).sub ((hasDerivAt_id' x).const_mul (2 : ℝ))).const_mul B).congr_deriv ?_
      dsimp only [f]
      field_simp [h₀]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hi]
    ring
  have hlocal (x : ℝ) (hx : x ∈ Set.Icc a b) (e : ℝ) (he : 0 < e) :
      ∃ δ : ℝ, 0 < δ ∧ ∀ u v : ℝ, a ≤ u → u ≤ x → x ≤ v → v ≤ b → v - u < δ →
        ∀ᶠ n : ℕ in atTop, markedTotal n v - markedTotal n u ≤
          (g x + e) * (v - u) + e * (v - u) := by
    rcases hx.2.eq_or_lt with hxb | hxb
    · subst x
      rcases hb.eq_or_lt with hhalf | hhalf
      · subst b
        refine ⟨1, one_pos, ?_⟩
        intro u v hu hux hxv hv _
        have hv' : v = 1 / 2 := le_antisymm hv hxv
        subst v
        filter_upwards [marked_endpoint rough_upper (ha'.trans hu) hux] with n hn
        rw [show g (1 / 2) = 480 by simp [g]]
        nlinarith only [hn, mul_nonneg he.le (sub_nonneg.mpr hux)]
      · obtain ⟨δ, hδ, hloc⟩ := marked_local (ha.trans_le hab) (hD hhalf) e he
        refine ⟨δ, hδ, fun u v hu hux hxv hv huv => ?_⟩
        simpa only [g, ite_true, ite_false, hhalf.ne] using
          hloc u v (ha'.trans hu) hux hxv (hv.trans hb) huv
    · obtain ⟨δ, hδ, hloc⟩ := marked_local (ha.trans_le hx.1) (hB x ⟨hx.1, hxb⟩) e he
      refine ⟨δ, hδ, fun u v hu hux hxv hv huv => ?_⟩
      simpa only [g, f, ite_false, hxb.ne] using
        hloc u v (ha'.trans hu) hux hxv (hv.trans hb) huv
  simpa only [hInt] using slope_integral (F := markedTotal) hab hg hlocal ε hε

end

end LegendreFloor.Sieve

end GridFinalLocalPart

section GridFinalMarksPart

open Finset Filter

namespace LegendreFloor.Sieve
noncomputable section

variable {K S : ℕ} {U : ℕ → ℕ}

def GridMarks (K S : ℕ) (U : ℕ → ℕ) : Prop :=
  ∀ i ∈ Ico (K/8) (K/2), ∀ v ∈ Set.Ico ((i:ℝ)/K) (((i:ℝ)+1)/K),
    ErrorBound (fun _ : Unit => v) (1/8) 1 ((U i:ℝ)/S)

theorem grid_cell_price (hK : 0 < K) (h8 : 8 ∣ K) (hS : 0 < S) (hU : GridMarks K S U)
    {i : ℕ} (hi : i ∈ Ico (K/8) (K/2)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      markedTotal n (((i:ℝ)+1)/K) - markedTotal n ((i:ℝ)/K) ≤
        center * (((8*S + U i)*gridCost K i:ℕ):ℝ) / ((S:ℝ)*gridScale) + ε := by
  obtain ⟨hip,ha,hab,hb⟩ := grid_segment hK h8 hi
  have hk : 0 < (K:ℝ) := by exact_mod_cast hK
  have hr : ((i:ℝ)+1)/K < 1/2 →
      ∃ D : ℝ, Bound (fun _ : Unit => ((i:ℝ)+1)/K) (1/8) 1 D := by
    intro h
    have hh : i+1 < K/2 := by
      rw [← grid_terminal hK h8,div_lt_div_iff_of_pos_right hk] at h
      exact_mod_cast h
    have hn : i+1 ∈ Ico (K/8) (K/2) := mem_Ico.mpr
      ⟨(mem_Ico.mp hi).1.trans (Nat.le_succ i),hh⟩
    have he : ((i:ℝ)+1)/K ∈ Set.Ico (((i+1:ℕ):ℝ)/K) ((((i+1:ℕ):ℝ)+1)/K) := by
      push_cast
      exact ⟨le_rfl,div_lt_div_of_pos_right (by linarith) hk⟩
    exact ⟨_,hU (i+1) hn _ he⟩
  have hm := grid_marked_local (by linarith only [ha]) ha hab.le hb (fun _ hv => hU i hi _ hv)
    hr ε hε
  filter_upwards [hm] with n hn
  have hx := center_pos
  refine hn.trans ?_
  rw [← grid_cost_mul hS U]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (grid_cost_bound hK hip) (by positivity)) ε

theorem grid_fold_price (hK : 0 < K) (h8 : 8 ∣ K) (hS : 0 < S) (hU : GridMarks K S U)
    (j : ℕ) (hj : K/8 + j ≤ K/2) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, markedTotal n (((K/8+j:ℕ):ℝ)/K) ≤
      center * (gridFold K S U j:ℝ) / ((S:ℝ)*gridScale) + ε := by
  induction j generalizing ε with
  | zero =>
    filter_upwards with n
    have hz : markBox (band n (1/8) (1/8)) (mark n) = 0 := by
      ext p
      rw [markBox_band]
      simp [band]
    rw [Nat.add_zero,grid_initial hK h8,markedTotal,hz,gridFold]
    simpa [sift] using hε.le
  | succ j ih =>
    have hi : K/8+j ∈ Ico (K/8) (K/2) := mem_Ico.mpr ⟨by omega,by omega⟩
    filter_upwards [ih (by omega) _ (half_pos hε),grid_cell_price hK h8 hS hU hi _ (half_pos hε)]
      with n hl hr
    rw [gridFold, ← Nat.add_assoc, Nat.cast_add (K/8+j) 1, Nat.cast_one]
    rw [Nat.cast_add (gridFold K S U j),mul_add,add_div (center * (gridFold K S U j:ℝ))]
    linarith only [hl,hr]

theorem grid_mark_price (hK : 0 < K) (h8 : 8 ∣ K) (hS : 0 < S) (hU : GridMarks K S U)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      L n * (∑ p ∈ primeBand n, mark n p * count n p) / (2*n) ≤
        center * ((gridTotal K S U:ℝ) / ((S:ℝ)*gridScale)) + ε := by
  have hg := grid_fold_price hK h8 hS hU (K/2-K/8) (by omega) ε hε
  rw [Nat.add_sub_of_le (show K/8 ≤ K/2 by omega),grid_terminal hK h8] at hg
  filter_upwards [hg,eventually_ge_atTop 3] with n hn hn3
  rw [marker_eq_sift hn3,← mul_div_assoc]
  exact hn

end
end LegendreFloor.Sieve

end GridFinalMarksPart

section GridFinalBasePart

open Filter Finset Dyadic2k.RI

namespace LegendreFloor.Sieve
noncomputable section

private theorem grid_sift_one {n : ℕ} (hn : 3 ≤ n) :
    sift n ⌈X n ^ (1/8 : ℝ)⌉₊ (1 : AF) = count n 1 := by
  change sift n (baseCutoff n) (1 : AF) = count n 1
  unfold sift
  simp only [one_mul]
  calc
    _ = ∑ m ∈ window n,
        (if m.Coprime (IwaniecLaborde.primorial (baseCutoff n)) then 1 else 0 : ℝ) :=
      sum_congr rfl fun _ hm => sieveCond_apply (window_ne_zero hm)
    _ = _ := by
      rw [← sum_filter, marker_rough_filter hn]
      simp [count]

/-- The lower grid bound at the empty factor list is a lower bound for the initial sieve count. -/
theorem grid_base_lower {B : ℝ}
    (hl : ErrorBound (fun _ : Empty => (0 : ℝ)) (1/8) (-1) B)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, center * (8-B) - ε ≤ L n * count n 1 / (2*n) := by
  obtain ⟨ρ, hρ, h⟩ := hl ε hε
  let f : Family Empty := fun _ i => nomatch i
  have hf : Regular (fun _ : Empty => (0 : ℝ)) ρ f := by
    refine ⟨1, one_pos, ?_⟩
    filter_upwards with n
    constructor
    · exact fun i => nomatch i
    · simp
  have hb := h f hf (1/8) (by simpa using hρ)
  filter_upwards [hb, eventually_ge_atTop (3 : ℕ)] with n hn hn3
  simp only [score, Finset.univ_eq_empty, Finset.prod_empty, mul_one, grid_sift_one hn3] at hn
  norm_num at hn
  linarith only [hn]

end
end LegendreFloor.Sieve

end GridFinalBasePart

section GridFinalPart

open Finset Filter

namespace LegendreFloor.Sieve
noncomputable section

/-- The two initial dynamic bounds and the integer comparison imply the weight floor. -/
theorem grid_final {K S l : ℕ} {U : ℕ → ℕ}
    (hK : 0 < K) (h8 : 8 ∣ K) (hS : 0 < S)
    (hU : ∀ i ∈ Ico (K/8) (K/2), ∀ v ∈ Set.Ico ((i:ℝ)/K) (((i:ℝ)+1)/K),
      ErrorBound (fun _ : Unit => v) (1/8) 1 ((U i:ℝ)/S))
    (hl : ErrorBound (fun _ : Empty => (0:ℝ)) (1/8) (-1) ((l:ℝ)/S))
    (hc : gridCheck K S U l = true) :
    ∃ N : ℕ, 3 ≤ N ∧ ∀ n ≥ N, (4/3:ℝ)*n/Real.log n ≤ weight n := by
  let A := center * (8-(l:ℝ)/S)
  let B := center * ((gridTotal K S U:ℝ)/((S:ℝ)*gridScale))
  have hg : 4/3 < A-B := grid_check_gap hS hc
  let ε := (A-B-4/3)/3
  have hε : 0 < ε := by unfold ε; linarith only [hg]
  have hw : ∀ᶠ n : ℕ in atTop, (4/3:ℝ)*n/Real.log n ≤ weight n := by
    filter_upwards [grid_base_lower hl ε hε,grid_mark_price hK h8 hS hU ε hε,
      lower_weight ε hε,eventually_ge_atTop (3 : ℕ)] with n hb hu hw hn
    let marks := ∑ p ∈ primeBand n, mark n p * count n p
    change A - ε ≤ L n * count n 1 / (2*n) at hb
    change L n * marks / (2*n) ≤ B + ε at hu
    change count n 1 - marks - ε * (n / Real.log n) ≤ weight n at hw
    have hs : 4/3+ε ≤ L n * (count n 1 - marks) / (2*n) := by
      rw [mul_sub,sub_div]
      unfold ε at *
      linarith only [hb,hu]
    have hn₀ : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hL : 0 < L n := by
      rw [log_square]
      exact mul_pos (by norm_num) (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))
    have he : (4/3+ε) * ((n:ℝ)/Real.log n) ≤ count n 1 - marks := by
      rw [← x_scale, ← mul_div_assoc,div_le_iff₀ hL,mul_comm _ (L n)]
      exact (le_div_iff₀ (by positivity : 0 < (2:ℝ)*n)).mp hs
    rw [mul_div_assoc]
    linarith only [hw,he]
  obtain ⟨N,hN⟩ := eventually_atTop.1 hw
  exact ⟨max 3 N,le_max_left _ _,fun n hn => hN n ((le_max_right _ _).trans hn)⟩

end
end LegendreFloor.Sieve

end GridFinalPart
