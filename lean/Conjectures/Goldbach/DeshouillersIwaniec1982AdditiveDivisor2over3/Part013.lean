import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part012
import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part008
import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part010

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex HeathBrown1979
noncomputable section

def radialGrid (L : ℕ) := (radialScales L) ×ˢ (radialScales L)
def gridWeight (s : ℕ × ℕ) (a r : ℕ) : ℝ := radialWeight s.1 a * radialWeight s.2 r
def gridCutoff (M Δ η : ℝ) (g : ℕ) (s : ℕ × ℕ) : ℝ :=
  max 1 (((g:ℝ)*(2*2^s.1)*(2*2^s.2))/(2*Real.pi*Δ)*M^η)

theorem grid_mass {L a r : ℕ} (ha : 1 ≤ a) (ha' : a ≤ L) (hr : 1 ≤ r) (hr' : r ≤ L) :
    ∑ s ∈ radialGrid L, gridWeight s a r = 1 := by
  simp only [radialGrid,gridWeight,Finset.sum_product,← Finset.mul_sum,
    radialWeight_sum hr hr',mul_one,radialWeight_sum ha ha']

theorem gridCutoff_valid {M Δ η : ℝ} (hM : 0 < M) (hΔ : 0 < Δ)
    (g a r : ℕ) (s : ℕ × ℕ) (hw : gridWeight s a r ≠ 0) :
    0 < gridCutoff M Δ η g s ∧ (weilAPModulus g a r:ℝ)/(2*Real.pi*Δ)*M^η ≤ gridCutoff M Δ η g s := by
  obtain ⟨ha,hr⟩ := mul_ne_zero_iff.mp hw
  have hb₁ := radialWeight_upper ha
  have hb₂ := radialWeight_upper hr
  have hq : (weilAPModulus g a r:ℝ) ≤ g*(2*(2:ℝ)^s.1)*(2*(2:ℝ)^s.2) := by
    unfold weilAPModulus
    push_cast
    gcongr
  refine ⟨lt_of_lt_of_le zero_lt_one (le_max_left _ _),le_trans ?_ (le_max_right _ _)⟩
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hq (by positivity)) (Real.rpow_nonneg hM.le _)

theorem grid_average_error {L a r : ℕ} (ha : 1 ≤ a) (ha' : a ≤ L) (hr : 1 ≤ r) (hr' : r ≤ L)
    (z : ℂ) (F : ℕ × ℕ → ℂ) (E : ℝ)
    (hb : ∀ s ∈ radialGrid L, gridWeight s a r ≠ 0 → ‖z - F s‖ ≤ E) :
    ‖z - ∑ s ∈ radialGrid L, (gridWeight s a r:ℂ)*F s‖ ≤ E := by
  have hm := grid_mass ha ha' hr hr'
  have hc : (∑ s ∈ radialGrid L, (gridWeight s a r:ℂ)) = 1 := by exact_mod_cast hm
  have he : z - ∑ s ∈ radialGrid L, (gridWeight s a r:ℂ)*F s =
      ∑ s ∈ radialGrid L, (gridWeight s a r:ℂ)*(z-F s) := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hc,one_mul]
  rw [he]
  refine (norm_sum_le ..).trans ((Finset.sum_le_sum (g:=fun s => gridWeight s a r * E) ?_).trans_eq ?_)
  · intro s hs
    by_cases hz : gridWeight s a r = 0
    · simp [hz]
    have hpos : 0 ≤ gridWeight s a r := mul_nonneg (radialWindow_nonneg _) (radialWindow_nonneg _)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hpos]
    exact mul_le_mul_of_nonneg_left (hb s hs hz) hpos
  · rw [← Finset.sum_mul,hm,one_mul]
end
end DiAdditiveResearch.Arithmetic
end

section
open private DiAdditiveResearch.Arithmetic.divisor_pair_sum_bound from Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part011
namespace DiAdditiveResearch.Arithmetic
open Set Complex HeathBrown1979 Filter
open scoped ContDiff Topology
noncomputable section

set_option maxHeartbeats 800000 in
def finiteBoxMode (h g a r : ℕ) (M : ℝ) (W : ℝ → ℂ) (H : ℝ) : ℂ :=
  (((weilAPModulus g a r:ℝ):ℂ)⁻¹)*
  ∑ k ∈ (Finset.Icc (-⌊H⌋) ⌊H⌋).erase (0:ℤ), weilAPFourierTerm h g a r M 0 W k

set_option maxHeartbeats 800000 in
def smoothBoxSum (h : ℕ) (M Δ η : ℝ) (W : ℝ → ℂ) : ℂ :=
  4 * ∑ g ∈ h.divisors, ∑ s ∈ radialGrid (weilDivisorLimit M h g),
    ∑ a ∈ Finset.Icc 1 (weilDivisorLimit M h g),
      ∑ r ∈ (Finset.Icc 1 (weilDivisorLimit M h g)).filter (fun r => r.Coprime a),
        (gridWeight s a r:ℂ)*finiteBoxMode h g a r M W (gridCutoff M Δ η g s)

set_option maxHeartbeats 800000 in
private theorem commute_box (I : Finset ℕ) (J : ℕ → Finset ℕ) (S : Finset (ℕ × ℕ))
    (F : (ℕ × ℕ) → ℕ → ℕ → ℂ) :
    ∑ a ∈ I, ∑ r ∈ J a, ∑ s ∈ S, F s a r = ∑ s ∈ S, ∑ a ∈ I, ∑ r ∈ J a, F s a r := by
  calc _ = ∑ a ∈ I, ∑ s ∈ S, ∑ r ∈ J a, F s a r :=
         Finset.sum_congr rfl fun a _ => Finset.sum_comm
       _ = _ := Finset.sum_comm

set_option maxHeartbeats 800000 in
/-- For each g the original infinite nonzero Poisson term is reduced
to separate smooth dyadic (a,r) boxes with a single longitudinal cutoff
per box. Positivity of the partition avoids a loss in the number of boxes. -/
theorem doublePoisson_smooth_boxes {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ (h : ℕ) {M Δ B : ℝ}, 1 ≤ Δ → Δ ≤ M → (h:ℝ) ≤ M → 0 ≤ B →
      ∀ W : ℝ → ℂ, ContDiff ℝ ∞ W → (∀ x ∉ Icc (M/2) (4*M), W x = 0) →
      W =ᶠ[𝓝 (M/2)] 0 → W =ᶠ[𝓝 (4*M)] 0 →
      (∀ i ≤ N+2, ∀ x ∈ Icc (M/2) (4*M), Δ^i*‖iteratedDeriv i W x‖ ≤ B) →
      ‖doublePoissonNonzeroSum h M 0 W - smoothBoxSum h M Δ η W‖ ≤ D*h.divisors.card*B := by
  obtain ⟨N,hN⟩ := choose_tail_order hη
  obtain ⟨C,hC,hcut⟩ := uniform_arithmetic_truncation N
  have hZ : 0 ≤ reciprocalSquareMass := tsum_nonneg fun k : ℤ => inv_nonneg.mpr (sq_nonneg _)
  refine ⟨N,128000*C*reciprocalSquareMass,by positivity,?_⟩
  intro h M Δ B hΔ hΔM hh hB W hW hs hL hR hJ
  have hM := hΔ.trans hΔM
  have hM0 := one_pos.trans_le hM
  have hΔ0 := one_pos.trans_le hΔ
  let F (g a r : ℕ) := (((weilAPModulus g a r:ℝ):ℂ)⁻¹) *
    ∑' k : ℤ, if k=0 then 0 else weilAPFourierTerm h g a r M 0 W k
  let Q (g : ℕ) (s : ℕ × ℕ) (a r : ℕ) := finiteBoxMode h g a r M W (gridCutoff M Δ η g s)
  let T (g a r : ℕ) := F g a r -
    ∑ s ∈ radialGrid (weilDivisorLimit M h g), (gridWeight s a r:ℂ)*Q g s a r
  have hb : ∀ g ∈ h.divisors, ∀ a ∈ Finset.Icc 1 (weilDivisorLimit M h g),
      ∀ r ∈ (Finset.Icc 1 (weilDivisorLimit M h g)).filter (fun r => r.Coprime a),
      ‖T g a r‖ ≤ 1600*(C*B)*reciprocalSquareMass/M := by
    intro g hg a ha r hr
    obtain ⟨ha0,ha'⟩ := Finset.mem_Icc.mp ha
    obtain ⟨hr0,hr'⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1
    have hg0 := Nat.pos_of_mem_divisors hg
    apply grid_average_error ha0 ha' hr0 hr' (F g a r) (fun s => Q g s a r) _
    intro s _ hw
    obtain ⟨hpos,hhcut⟩ := gridCutoff_valid hM0 hΔ0 g a r s hw
    have hq : 0 < weilAPModulus g a r := by unfold weilAPModulus; positivity
    have ht := hcut h g a r hΔ0 hΔM hh hg0 ha0 hr0 hB hpos W hW hs hL hR hJ
    have hcost := one_progression_cost hM hΔ (by exact_mod_cast hq : (1:ℝ) ≤ weilAPModulus g a r)
      ((divisor_range_cost hM hh hg0).2 a ha' r hr') (mul_nonneg hC.le hB) hpos hZ N
      (hN hM (by positivity) hpos hhcut)
    simpa only [F,Q,finiteBoxMode,Finset.mul_sum] using ht.trans hcost
  have ht := DiAdditiveResearch.Arithmetic.divisor_pair_sum_bound h M hM hh T _ (by positivity) hb
  have he : doublePoissonNonzeroSum h M 0 W - smoothBoxSum h M Δ η W =
      4*∑ g ∈ h.divisors, ∑ a ∈ Finset.Icc 1 (weilDivisorLimit M h g),
        ∑ r ∈ (Finset.Icc 1 (weilDivisorLimit M h g)).filter (fun r => r.Coprime a), T g a r := by
    unfold doublePoissonNonzeroSum weilPrimitiveSum smoothBoxSum
    simp only [T,F,Q,Finset.sum_sub_distrib,mul_sub,Complex.ofReal_inv]
    congr 2
    apply Finset.sum_congr rfl
    intro g _
    exact (commute_box _ _ _ (fun s a r => (gridWeight s a r:ℂ)*finiteBoxMode h g a r M W (gridCutoff M Δ η g s))).symm
  rw [he]
  refine ht.trans_eq ?_
  field_simp [hM0.ne']
  <;> ring
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex HeathBrown1979 DiAdditiveResearch.Stationary
open scoped ContDiff Topology
noncomputable section

set_option maxHeartbeats 650000 in
def radialTest (s : ℝ) : ℂ := radialWindow s
set_option maxHeartbeats 650000 in
theorem radialTest_smooth : ContDiff ℝ ∞ radialTest := Complex.ofRealCLM.contDiff.comp radialWindow_smooth
set_option maxHeartbeats 650000 in
theorem radialTest_support (s : ℝ) (hs : s ∉ Ioo (1/2:ℝ) 4) : radialTest s = 0 := by
  have h : s ∉ Ioo (1/2:ℝ) (3/2) := fun h => hs ⟨h.1,by linarith [h.2]⟩
  simp [radialTest,radialWindow_support s h]

set_option maxHeartbeats 650000 in
def radialBoundary (W : ℝ → ℂ) (h g a : ℕ) (R x r : ℝ) : ℂ :=
  let L := Real.log (((g:ℝ)*R)^2/x)
  deriv (longitudinal W h g a) x * logWindow radialTest w0 L (r/R) -
    (longitudinal W h g a x/(x:ℂ)) * logWindow radialTest (deriv w0) L (r/R)

set_option maxHeartbeats 650000 in
theorem radialBoundary_smooth (W : ℝ → ℂ) (h g a : ℕ) (R x : ℝ) :
    ContDiff ℝ ∞ (radialBoundary W h g a R x) := by
  let L := Real.log (((g:ℝ)*R)^2/x)
  have hm : ContDiff ℝ ∞ (fun r : ℝ => (L,r/R)) := contDiff_const.prodMk (contDiff_id.div_const _)
  have h₀ := (logWindow_joint radialTest_smooth radialTest_support w0_contDiff).comp (f:=fun r : ℝ => (L,r/R)) hm
  have h₁ := (logWindow_joint radialTest_smooth radialTest_support (contDiff_infty_iff_deriv.mp w0_contDiff).2).comp (f:=fun r : ℝ => (L,r/R)) hm
  exact (contDiff_const.mul h₀).sub (contDiff_const.mul h₁)

set_option maxHeartbeats 650000 in
theorem radialBoundary_support (W : ℝ → ℂ) (h g a : ℕ) {R x r : ℝ} (hR : 0 < R)
    (hh : r ∉ Icc (R/2) (4*R)) : radialBoundary W h g a R x r = 0 := by
  have hs : r/R ∉ Ioo (1/2:ℝ) 4 := by
    intro H
    exact hh ⟨by linarith [(lt_div_iff₀ hR).mp H.1],((div_lt_iff₀ hR).mp H.2).le⟩
  simp [radialBoundary,logWindow,radialTest_support _ hs]

set_option maxHeartbeats 650000 in
theorem radialBoundary_at_nat {R x : ℝ} (hR : 0 < R) (hx : 0 < x)
    (W : ℝ → ℂ) (hW : ContDiff ℝ 1 W) (h g a r : ℕ) (hg : 0 < g) (ha : 0 < a) (hr : 0 < r) :
    radialTest ((r:ℝ)/R) * deriv (weilAPKernel W 0 h g a r) x = radialBoundary W h g a R x r :=
  divisor_weight_split hx hR W hW radialTest h g a r hg ha hr

set_option maxHeartbeats 650000 in
theorem radialBoundary_beyond_limit {M R x : ℝ} (hM : 0 < M) (hR : 0 < R) (hx : x ∈ Icc (M/2) (4*M))
    (W : ℝ → ℂ) (hW : ContDiff ℝ 1 W) (h g a r : ℕ) (hg : 0 < g) (ha : 0 < a)
    (hr : weilDivisorLimit M h g < r) : radialBoundary W h g a R x r = 0 := by
  have hx0 : 0 < x := by linarith [hx.1]
  have hr0 : 0 < r := lt_of_le_of_lt (Nat.zero_le _) hr
  have hg' : (0:ℝ) < g := Nat.cast_pos.mpr hg
  have hl : 2*Real.sqrt (4*M+h)/(g:ℝ) < r := (Nat.floor_lt' (by omega : r ≠ 0)).mp hr
  have hsq := mul_self_lt_mul_self (show 0 ≤ 2*Real.sqrt (4*M+h) by positivity) ((div_lt_iff₀ hg').mp hl)
  have hY : 0 ≤ 4*M+h := by positivity
  have harg : 2 ≤ ((g:ℝ)*r)^2/x := (le_div_iff₀ hx0).mpr (by nlinarith [Real.sq_sqrt hY,hx.2,Nat.cast_nonneg (α:=ℝ) h])
  have ht : 1/2 ≤ Real.log (((g:ℝ)*r)^2/x) := by linarith [Real.log_le_log (by norm_num : (0:ℝ) < 2) harg,Real.log_two_gt_d9]
  rw [← radialBoundary_at_nat hR hx0 W hW h g a r hg ha hr0,longitudinal_derivative W hW h g a r hg ha hr0 hx0,
    w0_eq_zero_of_ge ht,deriv_w0_off (by rw [abs_of_nonneg (by linarith : 0 ≤ Real.log (((g:ℝ)*r)^2/x))]; exact ht)]
  simp
end
end DiAdditiveResearch.Arithmetic
end
