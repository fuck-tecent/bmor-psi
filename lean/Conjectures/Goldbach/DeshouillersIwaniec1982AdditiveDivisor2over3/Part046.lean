import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part045

section
namespace DiAdditiveResearch.Signed
open Set Complex BlueMod.FI BlueMod.CRK
noncomputable section

def lowBudget (τ z W : ℝ) (N : ℕ) :=
  Real.cosh (Real.pi/2)*(14*W/z^N)*((Real.log (2/τ)+2)*Real.sqrt (2/τ))*(8*z)

theorem complementary_multiplier_savings {τ r : ℝ} (hτ : 0 < τ) (hsmall : τ ≤ 1/100)
    (hr : 3/16 ≤ r) (ht : tpar r ≤ 1/2) (g : WinTest τ (8*τ)) (v : ℝ) (hv : v ≠ 0) (N : ℕ)
    (w : ℕ → ℝ → ℂ) {W : ℝ} (hwg : w 0 = fun t => g.physical (τ*t)/(t:ℂ))
    (hw0 : Continuous (w 0)) (hw : ∀ j < N, ∀ t ∈ Icc (1:ℝ) 8, HasDerivAt (w j) (w (j+1) t) t)
    (hc : ∀ j ≤ N, ContinuousOn (w j) (Icc (1:ℝ) 8))
    (hzero : ∀ j < N, w j 1 = 0 ∧ w j 8 = 0) (hW : ∀ t ∈ Icc (1:ℝ) 8, ‖w N t‖ ≤ W) :
    Real.cosh (Real.pi*tpar r)*‖multOpp (modulateWindow g v).physical r‖*(8*|v*τ|) ≤
      lowBudget τ |v*τ| W N := by
  have h := multiplier_small_argument hτ hsmall hr g v hv N w hwg hw0 hw hc hzero hW
  have hW0 := (norm_nonneg _).trans (hW 1 (by norm_num))
  have ht0 : 0 ≤ tpar r := Real.sqrt_nonneg _
  have hth : 0 ≤ thpar r := Real.sqrt_nonneg _
  have hthle : thpar r ≤ 1/4 := by
    unfold thpar; apply Real.sqrt_le_iff.mpr; constructor <;> linarith
  have he : |2*thpar r| ≤ 1/2 := by rw [abs_of_nonneg (by positivity)]; linarith
  have hbase : 1 ≤ 2/τ := (le_div_iff₀ hτ).mpr (by linarith)
  have hlog : 0 ≤ Real.log (2/τ) := Real.log_nonneg hbase
  have hpow : (2/τ)^|2*thpar r| ≤ Real.sqrt (2/τ) := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hbase he
  have hcos : Real.cosh (Real.pi*tpar r) ≤ Real.cosh (Real.pi/2) := by
    apply Real.cosh_le_cosh.mpr
    rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left ht Real.pi_pos.le]
  unfold lowBudget
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc _ ≤ Real.cosh (Real.pi/2)*((14*W/|v*τ|^N)*((Real.log (2/τ)+2)*(2/τ)^|2*thpar r|)) :=
           mul_le_mul hcos h (norm_nonneg _) (Real.cosh_pos _).le
       _ ≤ Real.cosh (Real.pi/2)*((14*W/|v*τ|^N)*((Real.log (2/τ)+2)*Real.sqrt (2/τ))) := by gcongr
       _ = _ := by ring
end
end DiAdditiveResearch.Signed
end

section
namespace DiAdditiveResearch.Signed
open Set Complex BlueMod.FI BlueMod.CRK
noncomputable section

set_option maxHeartbeats 1300000 in
def farBudget (τ M : ℝ) :=
  (Real.pi/2)*Real.exp 200*(1+Real.log (2*τ⁻¹))*7*(2:ℝ)^6*(Nat.factorial 6:ℝ)*M*Real.log 8

set_option maxHeartbeats 1300000 in
def windowBudget (τ z W M : ℝ) (N : ℕ) :=
  max (lowBudget τ z W N) (max (32*principalBudget τ W) (64*farBudget τ M))

set_option maxHeartbeats 1300000 in
theorem uniform_physical_multiplier {τ v : ℝ} (hτ : 0 < τ) (hcut : 8*τ ≤ 1/100) (hz : 1 ≤ |v*τ|)
    (g : WinTest τ (8*τ)) (N : ℕ) (hN : 2 ≤ N) (w : ℕ → ℝ → ℂ) {W M : ℝ}
    (hwg : w 0 = fun t => g.physical (τ*t)/(t:ℂ)) (hw0 : Continuous (w 0))
    (hw : ∀ j < N, ∀ t ∈ Icc (1:ℝ) 8, HasDerivAt (w j) (w (j+1) t) t)
    (hc : ∀ j ≤ N, ContinuousOn (w j) (Icc (1:ℝ) 8))
    (hzero : ∀ j < N, w j 1 = 0 ∧ w j 8 = 0)
    (hW : ∀ j ≤ N, ∀ t ∈ Icc (1:ℝ) 8, ‖w j t‖ ≤ W)
    (hM : ∀ u ∈ Icc (Real.log τ) (Real.log (8*τ)), ∀ j ≤ 6, ‖iteratedDeriv j g.profile u‖ ≤ M)
    {r : ℝ} (hr : 3/16 ≤ r) :
    ‖multOpp (modulateWindow g v).physical r‖ ≤
      (windowBudget τ |v*τ| W M N/(8*|v*τ|))*rho (8*|v*τ|) r := by
  let z := |v*τ|
  let t := tpar r
  let V := Real.cosh (Real.pi*t)*‖multOpp (modulateWindow g v).physical r‖
  let A := windowBudget τ z W M N
  have hzt : 1 ≤ z := hz
  have hY : 1 ≤ 8*z := by linarith
  have hW0 := (norm_nonneg _).trans (hW 0 (Nat.zero_le N) 1 (by norm_num))
  have hM0 := (norm_nonneg _).trans (hM (Real.log τ)
      (left_mem_Icc.mpr (Real.log_le_log hτ (by linarith))) 0 (by decide))
  have hlog : 0 ≤ Real.log (2*τ⁻¹) := by
    apply Real.log_nonneg
    have hrec : 1 ≤ τ⁻¹ := by rw [← one_div,le_div_iff₀ hτ]; linarith
    linarith
  have hF : 0 ≤ farBudget τ M := by unfold farBudget; positivity
  have hP : 0 ≤ principalBudget τ W := by unfold principalBudget; positivity
  have hV : 0 ≤ V := mul_nonneg (Real.cosh_pos _).le (norm_nonneg _)
  have haL : lowBudget τ z W N ≤ A := le_max_left _ _
  have haP : 32*principalBudget τ W ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have haF : 64*farBudget τ M ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  have hA : 0 ≤ A := (mul_nonneg (by norm_num) hP).trans haP
  have hv : v ≠ 0 := by rintro rfl; norm_num at hz
  have regular (ht : 1/2 ≤ t) : 1/4 ≤ r := by
    by_contra! h
    have he : t = 0 := Real.sqrt_eq_zero_of_nonpos (by linarith : r-1/4 ≤ 0)
    linarith
  have hi (ht : 1/2 ≤ t) := principal_multiplier_savings hτ (by linarith) (regular ht) ht g v
    (w 0) (w 1) (w 2) hwg (hw 0 (by omega)) (hw 1 (by omega)) (hc 2 hN)
    (fun x hx => ⟨hW _ (by omega) _ hx,hW _ (by omega) _ hx,hW _ hN _ hx⟩)
    ⟨(hzero 0 (by omega)).1,(hzero 1 (by omega)).1⟩ ⟨(hzero 0 (by omega)).2,(hzero 1 (by omega)).2⟩
  have hs (ht : 1/2 ≤ t) := real_resonance_to_envelope ht hzt hP hV (hi ht).1 (hi ht).2
  apply multiplier_cubic_envelope hY hA
  · intro hcenter
    by_cases ht : 1/2 ≤ t
    · exact ((hs ht).1 hcenter).trans haP
    · exact (complementary_multiplier_savings hτ (by linarith) hr (le_of_lt (lt_of_not_ge ht))
        g v hv N w hwg hw0 hw hc hzero (hW N le_rfl)).trans haL
  · intro ht
    have ht0 : 1/2 ≤ t := by change 8*z < t at ht; linarith
    exact ((hs ht0).2 ht).trans (pow_le_pow_left₀ (mul_nonneg (by norm_num) hP) haP 2)
  · intro ht
    change 8*z < t at ht
    have hge : 1 ≤ t := by linarith
    have hf := modulated_far_frequency hτ hcut (regular (by linarith)) hge g hM (v:=v)
    have hpow : (1+8*z)^6 ≤ (2*(8*z))^6 := by apply pow_le_pow_left₀ (by linarith); linarith
    calc _ ≤ farBudget τ M*(1+8*z)^6 := hf
         _ ≤ farBudget τ M*(2*(8*z))^6 := mul_le_mul_of_nonneg_left hpow hF
         _ = (64*farBudget τ M)*(8*z)^6 := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right haF (by positivity)
end
end DiAdditiveResearch.Signed
end

section
namespace DiAdditiveResearch.Signed
open Set Complex Filter BlueMod.FI BlueMod.CRK BlueMod.Exc.LeafMellin
open scoped Topology ContDiff
noncomputable section

set_option maxHeartbeats 700000 in
def intrinsicWeight {τ : ℝ} (g : WinTest τ (8*τ)) (t : ℝ) : ℂ := g.physical (τ*t)/(t:ℂ)

set_option maxHeartbeats 700000 in
lemma intrinsicWeight_support {τ : ℝ} (hτ : 0 < τ) (g : WinTest τ (8*τ)) :
    tsupport (intrinsicWeight g) ⊆ Icc (1:ℝ) 8 := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  have hg : g.physical (τ*t) ≠ 0 := by
    intro he; exact ht (by simp [intrinsicWeight,he])
  have hs := g.physical_support hg
  exact ⟨le_of_mul_le_mul_left (a:=τ) (by simpa using hs.1) hτ,
         le_of_mul_le_mul_left (a:=τ) (by simpa [mul_comm] using hs.2) hτ⟩

set_option maxHeartbeats 700000 in
lemma intrinsicWeight_smooth {τ : ℝ} (hτ : 0 < τ) (g : WinTest τ (8*τ)) :
    ContDiff ℝ ∞ (intrinsicWeight g) := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  by_cases h : t = 0
  · subst t
    have he : intrinsicWeight g =ᶠ[𝓝 0] (0 : ℝ → ℂ) := by
      filter_upwards [isOpen_Iio.mem_nhds (show (0:ℝ) ∈ Iio 1 by norm_num)] with t ht
      by_contra hn
      exact (not_le_of_gt ht) (intrinsicWeight_support hτ g (subset_tsupport _ hn)).1
    exact contDiffAt_const.congr_of_eventuallyEq he
  · have hnum : ContDiffAt ℝ ∞ (fun s : ℝ => g.physical (τ*s)) t :=
      ((g.physical_contDiff hτ).comp (contDiff_const.mul contDiff_id)).contDiffAt
    have hi : ContDiffAt ℝ ∞ (fun s : ℝ => ((s⁻¹:ℝ):ℂ)) t :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp t (contDiffAt_inv ℝ h)
    change ContDiffAt ℝ ∞ (fun s : ℝ => g.physical (τ*s)/(s:ℂ)) t
    simpa only [div_eq_mul_inv,Complex.ofReal_inv] using hnum.mul hi

set_option maxHeartbeats 700000 in
lemma intrinsicWeight_jets_boundary {τ : ℝ} (hτ : 0 < τ) (g : WinTest τ (8*τ)) (j : ℕ) :
    iteratedDeriv j (intrinsicWeight g) 1 = 0 ∧ iteratedDeriv j (intrinsicWeight g) 8 = 0 := by
  let s := {x : ℝ | iteratedDeriv j (intrinsicWeight g) x = 0}
  have hclosed : IsClosed s := isClosed_eq ((intrinsicWeight_smooth hτ g).continuous_iteratedDeriv j
      (mod_cast le_top)) continuous_const
  have hleft : Iio (1:ℝ) ⊆ s := fun t ht => iteratedDeriv_eq_zero_of_notMem
    (fun h => (not_le_of_gt ht) (intrinsicWeight_support hτ g h).1)
  have hright : Ioi (8:ℝ) ⊆ s := fun t ht => iteratedDeriv_eq_zero_of_notMem
    (fun h => (not_le_of_gt ht) (intrinsicWeight_support hτ g h).2)
  exact ⟨(closure_minimal hleft hclosed) (by rw [closure_Iio]; exact (le_rfl : (1:ℝ) ≤ 1)),
         (closure_minimal hright hclosed) (by rw [closure_Ioi]; exact (le_rfl : (8:ℝ) ≤ 8))⟩

set_option maxHeartbeats 700000 in
/-- For a single smooth window the constants depend only on its unmodulated
derivatives. One pair of constants works simultaneously for all modulation
parameters and the entire Selberg spectral support. -/
theorem intrinsic_window_multiplier {τ : ℝ} (hτ : 0 < τ) (hcut : 8*τ ≤ 1/100)
    (g : WinTest τ (8*τ)) (N : ℕ) (hN : 2 ≤ N) :
    ∃ W M : ℝ, 0 ≤ W ∧ 0 ≤ M ∧ ∀ v : ℝ, 1 ≤ |v*τ| → ∀ r : ℝ, 3/16 ≤ r →
      ‖multOpp (modulateWindow g v).physical r‖ ≤
      (windowBudget τ |v*τ| W M N/(8*|v*τ|))*rho (8*|v*τ|) r := by
  have hs := intrinsicWeight_smooth hτ g
  have hcompact : HasCompactSupport (intrinsicWeight g) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (intrinsicWeight_support hτ g)
  obtain ⟨W,hW0,hW⟩ := exists_bound_iteratedDeriv hs hcompact N
  obtain ⟨M,hM0,hM⟩ := exists_bound_iteratedDeriv g.smooth g.compact 6
  refine ⟨W,M,hW0,hM0,?_⟩
  intro v hz r hr
  apply uniform_physical_multiplier hτ hcut hz g N hN (fun j => iteratedDeriv j (intrinsicWeight g))
  · funext t; simp [intrinsicWeight]
  · simpa using hs.continuous
  · intro j hj t _
    rw [iteratedDeriv_succ]
    exact (hs.differentiable_iteratedDeriv j (by exact_mod_cast ENat.natCast_lt_top j) t).hasDerivAt
  · intro j _; exact (hs.continuous_iteratedDeriv j (mod_cast le_top)).continuousOn
  · intro j _; exact intrinsicWeight_jets_boundary hτ g j
  · intro j hj t _; exact hW j hj t
  · intro t _ j hj; exact hM j hj t
  · exact hr
end
end DiAdditiveResearch.Signed
end
