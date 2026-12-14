import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part048
import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part036

section
namespace DiAdditiveResearch.Signed
open Set Complex BlueMod.FI BlueMod.CRK
open scoped ComplexConjugate
noncomputable section

set_option maxHeartbeats 1100000 in
/-- A nonseparable weight is charged the total of its mixed discrete
derivative budgets, with no factor equal to the number of frequencies. -/
theorem joint_geometric_sieve {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {τ : ℝ} (hτ : 0 < τ) (v P Q : ℝ) (N A B : ℕ) (J M : Finset ℤ)
      (c d : ℤ → ℂ) (hJ : ∀ n ∈ J, 0 < n) (hM : ∀ m ∈ M, m < 0)
      (F : ℕ → ℕ → ℝ → ℂ) (g : ℕ → ℕ → WinTest τ (8*τ)) (W U : ℕ → ℕ → ℝ),
      (∀ m t, F 0 m t = 0) → (∀ n t, F n 0 t = 0) →
      (∀ a < A, ∀ b < B, (g a b).physical = mixedStep F a b) →
      (∀ n ∈ J, n.natAbs ≤ A) → (∀ m ∈ M, m.natAbs ≤ B) →
      8*τ ≤ 1/100 → 2 ≤ N →
      (∀ a < A, ∀ b < B, physicalJetBound (g a b) N (W a b) ∧ logJetBound (g a b) (U a b)) →
      0 < P → 0 < Q → 1 ≤ |v*τ| → Real.sqrt (2/τ) ≤ |v*τ|^(N-1) →
      (∀ n ∈ J, (n.natAbs:ℝ) ≤ 2*P) → (∀ m ∈ M, (m.natAbs:ℝ) ≤ 2*Q) →
      let Y := 8*|v*τ|
      ‖jointModulatedSum hτ v J M c d hJ hM F‖ ≤
      (∑ a ∈ Finset.range A,∑ b ∈ Finset.range B,windowConstant (W a b) (U a b))*
        ((2+Real.log (2/τ))/Y*
        Real.sqrt (C*(Y^2+Q)*((Q+1)*Y)^ε * ∑ m ∈ M, ‖d m‖^2) *
        Real.sqrt (C*(Y^2+P)*((P+1)*Y)^ε * ∑ n ∈ J, ‖c n‖^2)) := by
  obtain ⟨C,hC,hs⟩ := explicit_window_sieve he he'
  refine ⟨C,hC,?_⟩
  intro τ hτ v P Q N A B J M c d hJ hM F g W U h₁ h₂ hg hA hB hcut hN hjets hP hQ hz hab hj hm
  let Y := 8*|v*τ|
  have hY : 0 < Y := by dsimp [Y]; positivity
  have hlog : 0 ≤ Real.log (2/τ) := Real.log_nonneg ((le_div_iff₀ hτ).mpr (by linarith))
  let T := ((2+Real.log (2/τ))/Y*
        Real.sqrt (C*(Y^2+Q)*((Q+1)*Y)^ε * ∑ m ∈ M, ‖d m‖^2) *
        Real.sqrt (C*(Y^2+P)*((P+1)*Y)^ε * ∑ n ∈ J, ‖c n‖^2))
  rw [jointModulatedSum_decompose hτ v J M c d hJ hM F h₁ h₂ A B hA hB g hg]
  apply le_trans (norm_sum_le _ _)
  calc _ ≤ ∑ a ∈ Finset.range A, ∑ b ∈ Finset.range B,windowConstant (W a b) (U a b)*T := by
            apply Finset.sum_le_sum
            intro a ha
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
            intro b hb
            obtain ⟨hw,hu⟩ := hjets a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb)
            have hW0 := (norm_nonneg _).trans (hw 0 (Nat.zero_le N) 1 (by norm_num))
            have hU0 := (norm_nonneg _).trans (hu (Real.log τ)
              (left_mem_Icc.mpr (Real.log_le_log hτ (by linarith))) 0 (by decide))
            have hD := windowConstant_nonneg hW0 hU0
            have hB0 : 0 ≤ windowConstant (W a b) (U a b)*(2+Real.log (2/τ))/Y := by positivity
            have h := hs hτ (g a b) v P Q (W a b) (U a b) N J M (aboveIndex a c) (aboveIndex b d)
              hJ hM hcut hN hw hu hP hQ hz hab hj hm
            dsimp only at h
            refine h.trans ?_
            dsimp only [T]
            calc _ ≤ (windowConstant (W a b) (U a b)*(2+Real.log (2/τ))/Y) *
                        Real.sqrt (C*(Y^2+Q)*((Q+1)*Y)^ε * ∑ m ∈ M, ‖d m‖^2) *
                        Real.sqrt (C*(Y^2+P)*((P+1)*Y)^ε * ∑ n ∈ J, ‖c n‖^2) := by
                      have eqv (p : ℝ) (hp : 0 < p) (S : Finset ℤ) (k : ℕ) (f : ℤ → ℂ) :
                          Real.sqrt (C*(Y^2+p)*((p+1)*Y)^ε * ∑ n ∈ S, ‖aboveIndex k f n‖^2) ≤
                          Real.sqrt (C*(Y^2+p)*((p+1)*Y)^ε * ∑ n ∈ S, ‖f n‖^2) :=
                        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (mask_energy_le k f S) (by positivity))
                      exact mul_le_mul (mul_le_mul_of_nonneg_left (eqv Q hQ M b d) hB0) (eqv P hP J a c)
                        (Real.sqrt_nonneg _) (mul_nonneg hB0 (Real.sqrt_nonneg _))
                 _ = _ := by ring
       _ = _ := by simp only [Finset.sum_mul,T,Y]
end
end DiAdditiveResearch.Signed
end

section
namespace DiAdditiveResearch.Signed
open Set Complex BlueMod.FI BlueMod.CRK
noncomputable section

/-- The differentiation order is chosen once for a given high-modulation
threshold. It is independent of the modulus scale, block, and x. -/
theorem uniform_absorption_order {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ {x τ z : ℝ}, 1 ≤ x → 0 < τ →
      2 ≤ τ*x^2 → x^η ≤ z → 1 ≤ z ∧ Real.sqrt (2/τ) ≤ z^(N-1) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/η)
  refine ⟨k+2,by omega,?_⟩
  intro x τ z hx hτ hτx hz
  have hx0 := zero_lt_one.trans_le hx
  have hz1 := (Real.one_le_rpow hx hη.le).trans hz
  have hk' : 1 ≤ η*((k+1:ℕ):ℝ) := by
    have hh := (div_lt_iff₀ hη).mp hk
    push_cast; nlinarith
  have hr : Real.sqrt (2/τ) ≤ x := Real.sqrt_le_iff.mpr
    ⟨hx0.le,(div_le_iff₀ hτ).mpr (by linarith only [hτx,show τ*x^2 = x^2*τ by ring])⟩
  refine ⟨hz1,hr.trans ?_⟩
  have hn : k+2-1=k+1 := by omega
  rw [hn]
  calc x = x^(1:ℝ) := (Real.rpow_one _).symm
       _ ≤ x^(η*((k+1:ℕ):ℝ)) := Real.rpow_le_rpow_of_exponent_le hx hk'
       _ = (x^η)^(k+1) := by rw [Real.rpow_mul hx0.le,Real.rpow_natCast]
       _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg hx0.le _) hz _

/-- The weak scale inequality used above follows directly from the
physical window and the small-divisor cutoff. -/
theorem physical_scale_absorption {x M H K d : ℝ} (hx : 4 ≤ x) (hM : 0 < M)
    (hm : M ≤ 4*Real.sqrt x) (hH : 1/2 ≤ H) (hK : 1/2 ≤ K) (hd : 1 ≤ d) :
    let τ := 2*Real.pi*Real.sqrt (d*H*K)/M
    2 ≤ τ*x^2 := by
  have hx0 : 0 ≤ x := by linarith
  have hHK : 1/4 ≤ H*K := (by nlinarith only [mul_le_mul hH hK (by norm_num : 0 ≤ (1/2:ℝ)) (by linarith : 0 ≤ H)])
  have hHK' : 1/4 ≤ d*H*K := by
    nlinarith only [hHK,mul_le_mul_of_nonneg_right hd (by linarith : 0 ≤ H*K)]
  have hroot : 1/2 ≤ Real.sqrt (d*H*K) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hq : 2 ≤ 2*Real.pi*Real.sqrt (d*H*K) := by
    have hr := mul_le_mul_of_nonneg_left hroot Real.pi_pos.le
    nlinarith only [Real.pi_gt_three, hr]
  have hxm : M ≤ x^2 := by
    have hs : Real.sqrt x ≤ x := (Real.sqrt_le_iff).mpr ⟨hx0,by nlinarith⟩
    nlinarith only [hm,hs,mul_nonneg (by linarith : 0 ≤ x-4) hx0]
  dsimp only
  rw [div_mul_eq_mul_div,le_div_iff₀ hM]
  exact (mul_le_mul_of_nonneg_left hxm (by norm_num : 0 ≤ (2:ℝ))).trans
    (mul_le_mul_of_nonneg_right hq (sq_nonneg x))
end
end DiAdditiveResearch.Signed
end

section
namespace DiAdditiveResearch.Arithmetic
open Real Filter Set
noncomputable section

/-- The two normalized spectral parameters on the genuine arithmetic rectangle. -/
theorem retained_spectral_parameters {M Δ T H K d x : ℝ} {g i j : ℕ} {k l : ℤ}
    (hM : 0 ≤ M) (ht : 0 ≤ T) (hΔ : 0 < Δ) (hd : 0 < d) (hg : 0 < g)
    (hx : M/2 ≤ x) (hH : 0 < H) (hK : 0 < K)
    (hk : H ≤ |(k:ℝ)|) (hk' : |(k:ℝ)| ≤ 2*H)
    (hl : K ≤ |(l:ℝ)|) (hl' : |(l:ℝ)| ≤ 2*K)
    (h : retainedMode M Δ T g (i,j) k l) :
    let τ := 2*Real.pi*Real.sqrt (d*H*K)/(2:ℝ)^i
    let v := Real.sqrt (x/((g:ℝ)*d))
    0 < τ ∧ τ*Δ ≤ 128*Real.pi*Real.sqrt ((g:ℝ)*d*M)*T ∧ T ≤ 4*|v*τ| := by
  let A := (2:ℝ)^i
  let τ := 2*Real.pi*Real.sqrt (d*H*K)/A
  let v := Real.sqrt (x/((g:ℝ)*d))
  have hA : 0 < A := by dsimp [A];positivity
  have hg' : 0 < (g:ℝ) := by exact_mod_cast hg
  have hx0 : 0 ≤ x := by linarith
  have hτ : 0 < τ := by dsimp [τ];positivity
  have hτ' := retained_spectral_scale hM hΔ ht hd.le hg hH.le hk hK.le hl h
  have hz := retained_modulation_lower hM ht hg hx hH.le hk' hK.le hl' h
  change T^2 ≤ 512*(H*K*x)/((g:ℝ)*A^2) at hz
  have hv2 : v^2 = x/((g:ℝ)*d) := Real.sq_sqrt (by positivity)
  have ht2 : τ^2 = (2*Real.pi)^2*(d*H*K)/A^2 := by
    dsimp only [τ];rw [div_pow,mul_pow (2*Real.pi),Real.sq_sqrt (by positivity)]
  have he : (v*τ)^2 = (2*Real.pi)^2*(H*K*x)/((g:ℝ)*A^2) := by
    rw [mul_pow,hv2,ht2];field_simp [hg'.ne',hd.ne',hA.ne'] <;> ring
  have hh : 512 ≤ 16*(2*Real.pi)^2 := by nlinarith only [Real.pi_gt_three,sq_nonneg (Real.pi-3)]
  refine ⟨hτ,(le_div_iff₀ hΔ).mp hτ',le_of_sq_le_sq ?_ (by positivity)⟩
  rw [mul_pow,sq_abs,he]
  have pr := mul_le_mul_of_nonneg_right hh (show 0 ≤ H*K*x/((g:ℝ)*A^2) by positivity)
  exact hz.trans (by convert pr using 1 <;> ring)
end
end DiAdditiveResearch.Arithmetic
end
