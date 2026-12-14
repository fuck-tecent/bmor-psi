import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part046

section
namespace DiAdditiveResearch.Signed
open Set Complex Filter BlueMod.FI BlueMod.CRK BlueMod.Exc.LeafMellin
open scoped Topology ContDiff
noncomputable section

set_option maxHeartbeats 700000 in
def dilateWindow {τ : ℝ} (hτ : 0 < τ) (g : WinTest 1 (8*1)) : WinTest τ (8*τ) :=
  (g.shift τ hτ).mono (by simp) (by simp [mul_comm])

set_option maxHeartbeats 700000 in
lemma intrinsicWeight_dilate {τ : ℝ} (hτ : 0 < τ) (g : WinTest 1 (8*1)) :
    intrinsicWeight (dilateWindow hτ g) = intrinsicWeight g := by
  funext t
  dsimp only [intrinsicWeight]
  rw [one_mul]
  by_cases ht : 0 < t
  · simp only [WinTest.physical,if_pos ht,if_pos (mul_pos hτ ht)]
    change g.profile (Real.log (τ*t)-Real.log τ)/(t:ℂ) = _
    rw [Real.log_mul hτ.ne' ht.ne',add_sub_cancel_left]
  · simp [WinTest.physical,ht,not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hτ.le (not_lt.mp ht))]

set_option maxHeartbeats 700000 in
/-- The derivative constants for the level-one estimate are simultaneous
in the dilation τ, the modulation v and the spectral coordinate r. -/
theorem dilated_window_multiplier (g : WinTest 1 (8*1)) (N : ℕ) (hN : 2 ≤ N) :
    ∃ W M : ℝ, 0 ≤ W ∧ 0 ≤ M ∧ ∀ {τ : ℝ} (hτ : 0 < τ), 8*τ ≤ 1/100 →
      ∀ v : ℝ, 1 ≤ |v*τ| → ∀ r : ℝ, 3/16 ≤ r →
      ‖multOpp (modulateWindow (dilateWindow hτ g) v).physical r‖ ≤
      (windowBudget τ |v*τ| W M N/(8*|v*τ|))*rho (8*|v*τ|) r := by
  have hs := intrinsicWeight_smooth (τ:=1) one_pos g
  have hcompact : HasCompactSupport (intrinsicWeight g) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (intrinsicWeight_support one_pos g)
  obtain ⟨W,hW0,hW⟩ := exists_bound_iteratedDeriv hs hcompact N
  obtain ⟨M,hM0,hM⟩ := exists_bound_iteratedDeriv g.smooth g.compact 6
  refine ⟨W,M,hW0,hM0,?_⟩
  intro τ hτ hcut v hz r hr
  apply uniform_physical_multiplier hτ hcut hz (dilateWindow hτ g) N hN (fun j => iteratedDeriv j (intrinsicWeight g))
  · rw [iteratedDeriv_zero,← intrinsicWeight_dilate hτ g]; rfl
  · simpa using hs.continuous
  · intro j hj t _
    rw [iteratedDeriv_succ]
    exact (hs.differentiable_iteratedDeriv j (by exact_mod_cast ENat.natCast_lt_top j) t).hasDerivAt
  · intro j _; exact (hs.continuous_iteratedDeriv j (mod_cast le_top)).continuousOn
  · intro j _; exact intrinsicWeight_jets_boundary one_pos g j
  · intro j hj t _; exact hW j hj t
  · intro u _ j hj
    change ‖iteratedDeriv j (fun x : ℝ => g.profile (x-Real.log τ)) u‖ ≤ M
    rw [iteratedDeriv_comp_sub_const]; exact hM j hj _
  · exact hr
end
end DiAdditiveResearch.Signed
end

section
namespace DiAdditiveResearch.Signed
open Set Complex BlueMod.FI BlueMod.CRK
noncomputable section

set_option maxHeartbeats 950000 in
def windowConstant (W M : ℝ) :=
  112*Real.cosh (Real.pi/2)*W +
    32*2*Real.sqrt (2*Real.pi)*Real.exp 1*291312*W +
    64*(Real.pi/2)*Real.exp 200*7*(2:ℝ)^6*(Nat.factorial 6:ℝ)*M*Real.log 8

set_option maxHeartbeats 950000 in
theorem windowConstant_nonneg {W M : ℝ} (hW : 0 ≤ W) (hM : 0 ≤ M) :
    0 ≤ windowConstant W M := by unfold windowConstant; positivity

set_option maxHeartbeats 950000 in
/-- Absorb the worst Selberg complementary exponent by genuine modulation.
Only a logarithm of the physical scale survives; constants are independent
of that scale and of v. -/
theorem absorb_window_budget {τ z W M : ℝ} (hτ : 0 < τ) (hcut : 8*τ ≤ 1/100)
    (hz : 1 ≤ z) (hW : 0 ≤ W) (hM : 0 ≤ M) {N : ℕ} (hN : 1 ≤ N)
    (habs : Real.sqrt (2/τ) ≤ z^(N-1)) :
    windowBudget τ z W M N ≤ windowConstant W M*(2+Real.log (2/τ)) := by
  let L := 2+Real.log (2/τ)
  have hlog : 0 ≤ Real.log (2/τ) := Real.log_nonneg ((le_div_iff₀ hτ).mpr (by linarith))
  have hL : 1 ≤ L := by dsimp [L]; linarith
  have hz0 : 0 < z := by linarith
  have hA : 0 ≤ 112*Real.cosh (Real.pi/2)*W := by positivity
  have hB : 0 ≤ 32*2*Real.sqrt (2*Real.pi)*Real.exp 1*291312*W := by positivity
  have hC : 0 ≤ 64*(Real.pi/2)*Real.exp 200*7*(2:ℝ)^6*(Nat.factorial 6:ℝ)*M*Real.log 8 := by positivity
  have hA' : 112*Real.cosh (Real.pi/2)*W ≤ windowConstant W M := by unfold windowConstant; linarith
  have hB' : 32*2*Real.sqrt (2*Real.pi)*Real.exp 1*291312*W ≤ windowConstant W M := by unfold windowConstant; linarith
  have hC' : 64*(Real.pi/2)*Real.exp 200*7*(2:ℝ)^6*(Nat.factorial 6:ℝ)*M*Real.log 8 ≤ windowConstant W M := by
    unfold windowConstant; linarith
  apply max_le
  · have heq : z^(N-1)*z = z^N := by rw [← pow_succ]; congr 1; omega
    have hh := (mul_le_mul_of_nonneg_right habs hz0.le).trans_eq heq
    have hratio : (Real.sqrt (2/τ)*z)/z^N ≤ 1 := (div_le_one (pow_pos hz0 _)).mpr hh
    calc lowBudget τ z W N = (112*Real.cosh (Real.pi/2)*W*L)*((Real.sqrt (2/τ)*z)/z^N) := by
           unfold lowBudget L; ring
         _ ≤ (112*Real.cosh (Real.pi/2)*W)*L := by
           exact mul_le_of_le_one_right (mul_nonneg hA (by linarith)) hratio
         _ ≤ _ := mul_le_mul_of_nonneg_right hA' (by linarith)
  · apply max_le
    · have hex : Real.exp (8*‖(((4*τ:ℝ):ℂ)^2)‖) ≤ Real.exp 1 := by
        apply Real.exp_le_exp.mpr
        rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
        have hsmall : 4*τ ≤ 1/4 := by linarith
        nlinarith only [pow_le_pow_left₀ (show 0 ≤ 4*τ by positivity) hsmall 2]
      calc 32*principalBudget τ W ≤ 32*2*Real.sqrt (2*Real.pi)*Real.exp 1*291312*W := by
              unfold principalBudget; calc _ = 32*2*Real.sqrt (2*Real.pi)*Real.exp (8*‖(((4*τ:ℝ):ℂ)^2)‖)*291312*W := by ring
                                          _ ≤ _ := by gcongr
           _ ≤ windowConstant W M := hB'
           _ ≤ _ := le_mul_of_one_le_right (windowConstant_nonneg hW hM) hL
    · have hlog' : 1+Real.log (2*τ⁻¹) ≤ L := by dsimp [L]; rw [← div_eq_mul_inv]; linarith
      calc 64*farBudget τ M =
             (64*(Real.pi/2)*Real.exp 200*7*(2:ℝ)^6*(Nat.factorial 6:ℝ)*M*Real.log 8)*(1+Real.log (2*τ⁻¹)) := by
                unfold farBudget; ring
           _ ≤ _ := (mul_le_mul_of_nonneg_left hlog' hC).trans (mul_le_mul_of_nonneg_right hC' (by linarith))
end
end DiAdditiveResearch.Signed
end

section
namespace DiAdditiveResearch.Signed
open Set Complex BlueMod.FI BlueMod.CRK
open scoped ComplexConjugate
noncomputable section

set_option maxHeartbeats 1100000 in
/-- A uniform bound for the actual double frequency sum of modulated
opposite-sign Kloosterman sums. D depends only on the fixed undilated test
and differentiation order; C is the level-one spectral sieve constant. -/
theorem dilated_geometric_sieve {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/2)
    (g : WinTest 1 (8*1)) (N : ℕ) (hN : 2 ≤ N) :
    ∃ C D : ℝ, 0 < C ∧ 0 ≤ D ∧
      ∀ {τ : ℝ} (hτ : 0 < τ), 8*τ ≤ 1/100 → ∀ (v P Q : ℝ) (J M : Finset ℤ)
      (c d : ℤ → ℂ) (hJ : ∀ n ∈ J, 0 < n) (hM : ∀ m ∈ M, m < 0),
      0 < P → 0 < Q → 1 ≤ |v*τ| → Real.sqrt (2/τ) ≤ |v*τ|^(N-1) →
      (∀ n ∈ J, (n.natAbs:ℝ) ≤ 2*P) → (∀ m ∈ M, (m.natAbs:ℝ) ≤ 2*Q) →
      let Y := 8*|v*τ|
      ‖∑ m ∈ M.attach, conj (d m) * ∑ n ∈ J.attach, c n *
        modulatedSignedSum hτ (dilateWindow hτ g) v n m (hJ n n.2).ne' (hM m m.2).ne‖ ≤
      (D*(2+Real.log (2/τ))/Y)*Real.sqrt (C*(Y^2+Q)*((Q+1)*Y)^ε * ∑ m ∈ M, ‖d m‖^2) *
            Real.sqrt (C*(Y^2+P)*((P+1)*Y)^ε * ∑ n ∈ J, ‖c n‖^2) := by
  obtain ⟨C,hC,hs⟩ := geometric_bound_of_multiplier he he'
  obtain ⟨W,M₀,hW,hM₀,hu⟩ := dilated_window_multiplier g N hN
  have hD := windowConstant_nonneg hW hM₀
  refine ⟨C,windowConstant W M₀,hC,hD,?_⟩
  intro τ hτ hcut v P Q J M c d hJ hM hP hQ hz hab hj hm
  let Y := 8*|v*τ|
  have hY : 1 ≤ Y := by dsimp [Y]; linarith
  have hY0 : 0 < Y := by linarith
  have hlog : 0 ≤ Real.log (2/τ) := Real.log_nonneg ((le_div_iff₀ hτ).mpr (by linarith))
  have hB : 0 ≤ windowConstant W M₀*(2+Real.log (2/τ))/Y := by positivity
  apply hs hτ (dilateWindow hτ g) v P Q Y _ J M c d hJ hM hP hQ hY hB hj hm
  intro r hr
  exact (hu hτ hcut v hz r hr).trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (absorb_window_budget hτ hcut hz hW hM₀ (by omega) hab) hY0.le)
    (rho_nonneg hY0.le r))
end
end DiAdditiveResearch.Signed
end
