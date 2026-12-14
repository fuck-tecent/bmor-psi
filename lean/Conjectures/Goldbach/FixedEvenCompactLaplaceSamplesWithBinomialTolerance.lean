import Mathlib
open MeasureTheory Set Filter Real
open scoped ContDiff FourierTransform Topology ENNReal RealInnerProductSpace
noncomputable section
namespace CompactBinomial

theorem bump {ν h q : ℝ} (hν : 0 < ν) (hh : 0 < h)
    (hq : 1 - Real.exp (-h * ν) < q) :
    ∃ a : ℝ → ℂ, ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧
      (∀ v, ‖a v‖ ≤ q) ∧ ∀ v ∈ Icc 0 ν, a v = 1 - Complex.exp ((-h * v : ℝ) : ℂ) := by
  let r := fun v : ℝ => 1 - Real.exp (-h * v)
  have hr : ContDiff ℝ ∞ r := by unfold r; fun_prop
  let U := Ioo (-1 : ℝ) (ν + 1) ∩ {v | |r v| < q}
  have hU : IsOpen U := isOpen_Ioo.inter (isOpen_lt hr.continuous.abs continuous_const)
  have ht : Icc 0 ν ⊆ U := by
    rintro v ⟨v0,vν⟩
    refine ⟨⟨by linarith, by linarith⟩,?_⟩
    change |1 - Real.exp (-h * v)| < q
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))]
    have := Real.exp_le_exp.mpr (show -h*ν ≤ -h*v by nlinarith)
    linarith
  obtain ⟨χ,hχ,hχr,hχs,hχ1⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) hU isClosed_Icc ht
  have hq0 : 0 < q := by
    have := Real.exp_le_one_iff.mpr (show -h*ν ≤ 0 by nlinarith)
    linarith
  refine ⟨fun v => ((χ v * r v : ℝ) : ℂ), Complex.ofRealCLM.contDiff.comp (hχ.mul hr), ?_, ?_, ?_⟩
  · apply HasCompactSupport.intro' (K := Icc (-1) (ν + 1)) isCompact_Icc isClosed_Icc
    intro v hv
    have hv' : v ∉ Function.support χ := by
      rw [hχs]; exact fun e => hv (Ioo_subset_Icc_self e.1)
    simp [Function.notMem_support.mp hv']
  · intro v
    by_cases he : χ v = 0
    · simpa [he] using hq0.le
    have hu : v ∈ U := hχs ▸ (show v ∈ Function.support χ from he)
    obtain ⟨h0,h1⟩ := hχr (mem_range_self v)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
    exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans (le_of_lt hu.2)
  · intro v hv
    simp [r,(hχ1 v).mp hv,Complex.ofReal_exp]

theorem derivBound (a : ℝ → ℂ) (ha : ContDiff ℝ ∞ a) {q : ℝ} (hq : 0 < q)
    (hq1 : q < 1) (haq : ∀ x, ‖a x‖ ≤ q) (K : Set ℝ) (hc : IsCompact K) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, n ≤ m → ∀ x ∈ K,
      ‖iteratedDeriv n (a ^ m) x‖ ≤ C * (m:ℝ)^n * q^(m-n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      refine ⟨1, by norm_num, fun m hm x hx => ?_⟩
      simpa [norm_pow] using pow_le_pow_left₀ (norm_nonneg _) (haq x) m
    | succ n =>
      choose! C hC hI using ih
      choose B hB using fun j : ℕ =>
        hc.exists_bound_of_continuousOn ((ha.continuous_iteratedDeriv (j+1) (by simp)).continuousOn)
      refine ⟨∑ i ∈ Finset.range (n+1), (n.choose i:ℝ) * |C i| * |B (n-i)|,
        Finset.sum_nonneg (fun _ _ => by positivity), ?_⟩
      intro m hm x hx
      have hd : deriv (a^m) = fun x => (m:ℂ) * ((a^(m-1)) x * deriv a x) := by
        funext y
        rw [deriv_pow ((ha.differentiable (by simp)) y)]
        simp only [Pi.pow_apply,mul_assoc]
      have hc1 : ContDiff ℝ (n:ℕ∞ω) (a^(m-1)) :=
        (ha.pow (m-1)).of_le (by simp)
      have hc2 : ContDiff ℝ (n:ℕ∞ω) (deriv a) :=
        (contDiff_infty_iff_deriv.mp ha).2.of_le (by simp)
      rw [iteratedDeriv_succ',hd,iteratedDeriv_const_mul_field,
        iteratedDeriv_fun_mul (hc1.contDiffAt (x := x)) hc2.contDiffAt,
        norm_mul,Complex.norm_natCast]
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Nat.cast_nonneg _)).trans ?_
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum ?_
      intro i hi
      have hin := Finset.mem_range.mp hi
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      have hD : ‖iteratedDeriv (n-i) (deriv a) x‖ ≤ |B (n-i)| := by
        rw [← iteratedDeriv_succ']
        exact (hB _ _ hx).trans (le_abs_self _)
      have hA : ‖iteratedDeriv i (a^(m-1)) x‖ ≤ |C i| * (m:ℝ)^n*q^(m-(n+1)) := by
        refine (hI i hin (m-1) (by omega) x hx).trans ?_
        have hz := hC i hin
        have hpow : ((m-1:ℕ):ℝ)^i ≤ (m:ℝ)^n :=
          (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (Nat.sub_le m 1)) i).trans
            (pow_le_pow_right₀ hm1 (by omega))
        exact mul_le_mul (mul_le_mul (le_abs_self _) hpow (by positivity) (by positivity))
          (pow_le_pow_of_le_one hq.le hq1.le (by omega)) (by positivity) (by positivity)
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      calc
        _ ≤ (m:ℝ) * ((n.choose i:ℝ) * (|C i| * (m:ℝ)^n*q^(m-(n+1))) * |B (n-i)|) := by gcongr
        _ = _ := by ring

theorem supPow {a : ℝ → ℂ} {m : ℕ} (hm : 0 < m) (j : ℕ) :
    tsupport (iteratedDeriv j (a^m)) ⊆ tsupport a := by
  induction j with
  | zero =>
    rw [iteratedDeriv_zero]
    apply closure_mono
    intro v hv
    change a v ≠ 0
    intro he
    exact hv (by simp [he,zero_pow hm.ne'])
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact tsupport_deriv_subset.trans ih

theorem smoothDecay (a : ℝ → ℂ) (ha : ContDiff ℝ ∞ a) (hK : HasCompactSupport a)
    {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (haq : ∀ x, ‖a x‖ ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 3 ≤ m →
      Integrable (a^m) ∧ ∀ u : ℝ,
        (1 + |u|^3)*‖𝓕 (a^m) u‖ ≤ C * (m:ℝ)^3 * q^(m-3) := by
  let K := tsupport a
  have hc : IsCompact K := hK
  obtain ⟨C,hC,hD⟩ := derivBound a ha hq hq1 haq K hc 3
  refine ⟨1 + volume.real K + ((2*π)^3)⁻¹ * (C * volume.real K), by positivity, ?_⟩
  intro m hm
  have hp : 0 < m := by omega
  have hI : ∀ j : ℕ, Integrable (iteratedDeriv j (a^m)) := by
    intro j
    exact ((ha.pow m).continuous_iteratedDeriv j (by simp)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hc (subset_closure.trans (supPow hp _)))
  have hb : ∀ (j : ℕ) (R : ℝ), (∀ x ∈ K, ‖iteratedDeriv j (a^m) x‖ ≤ R) →
      (∫ v : ℝ, ‖iteratedDeriv j (a^m) v‖) ≤ R * volume.real K := by
    intro j R hR
    have ho : ∀ x ∉ K, ‖iteratedDeriv j (a^m) x‖ = 0 := by
      intro x hx
      exact norm_eq_zero.mpr (Function.notMem_support.mp
        (fun hu => hx (supPow hp j (subset_closure hu))))
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero ho]
    have h := norm_setIntegral_le_of_norm_le_const (μ:=volume)
      (f:=fun x => ‖iteratedDeriv j (a^m) x‖) (C:=R) hc.measure_lt_top
      (fun x hx => by rw [Real.norm_eq_abs,abs_norm]; exact hR x hx)
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  refine ⟨by simpa using hI 0,fun u => ?_⟩
  refine (Real.one_add_pow_mul_norm_fourier_le (f:=a^m) (n:=3)
    ((ha.pow m).of_le (by simp)) (fun i _ => hI i) u).trans ?_
  let R := (m:ℝ)^3 * q^(m-3)
  have hR : 0 ≤ R := by unfold R; positivity
  have ha0 : (∫ v : ℝ, ‖(a^m) v‖) ≤ R * volume.real K := by
    have h' := hb 0 R
    rw [iteratedDeriv_zero] at h'
    apply h'
    intro x _
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    rw [Pi.pow_apply,norm_pow]
    refine (pow_le_pow_left₀ (norm_nonneg _) (haq x) m).trans ?_
    exact (pow_le_pow_of_le_one hq.le hq1.le (Nat.sub_le m 3)).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hm'))
  refine (add_le_add ha0 (mul_le_mul_of_nonneg_left
    (hb 3 _ (hD m hm)) (by positivity))).trans ?_
  unfold R at *
  linarith only [hR]

theorem weightDecay (f : ℝ → ℂ) {B : ℝ} (h : ∀ u : ℝ, (1+|u|^3)*‖𝓕 f u‖ ≤ B)
    (u : ℝ) : (1 + 2 * π * |u|) * ‖𝓕 f u‖ ≤ (20 * B) * (1 + u^2)⁻¹ := by
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have hpoly : (1 + 2*π*|u|)*(1+u^2) ≤ 20 * (1+|u|^3) := by
    rw [← sq_abs u]
    calc
      _ ≤ (1 + 2*4*|u|)*(1+|u|^2) := by gcongr; exact Real.pi_lt_four.le
      _ ≤ _ := by
        have ha := abs_nonneg u
        by_cases hu : |u| ≤ 1
        · nlinarith [pow_nonneg ha 3, pow_le_one₀ ha hu (n:=2)]
        · have hu1 : 1 ≤ |u| := by linarith
          nlinarith [pow_le_pow_right₀ hu1 (show 2 ≤ 3 by norm_num),
            pow_le_pow_right₀ hu1 (show 1 ≤ 3 by norm_num)]
  convert (mul_le_mul_of_nonneg_right hpoly (norm_nonneg (𝓕 f u))).trans
    (show 20 * (1+|u|^3) * ‖𝓕 f u‖ ≤ 20*B by linarith only [h u]) using 1
  ring

set_option maxHeartbeats 800000 in
theorem pairBound (f w : ℝ → ℂ) {B M : ℝ} (hM : 0 ≤ M)
    (hf : Continuous f) (hI : Integrable f) (hw : Integrable w)
    (hD : ∀ u : ℝ, (1 + |u|^3)*‖𝓕 f u‖ ≤ B)
    (hW : ∀ ξ : ℝ, ‖∫ v : ℝ, w v * Complex.exp (-(Complex.I * (ξ:ℂ)) * (v:ℂ))‖
       ≤ M * (1+|ξ|)) :
    ‖∫ x, f x * w x‖ ≤ (20 * B * M)*π := by
  have hFt : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hI
  have hFI : Integrable (𝓕 f) := by
    refine (integrable_inv_one_add_sq.const_mul (20*B)).mono' hFt.aestronglyMeasurable ?_
    filter_upwards with u
    exact (le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (by positivity))).trans
      (weightDecay f hD u)
  have hid : 𝓕 (fun x => 𝓕 f (-x)) = f := by
    rw [← Real.fourierInv_eq_fourier_comp_neg, hf.fourierInv_fourier_eq hI hFI]
  have hPair : (∫ x, f x * w x) = ∫ x : ℝ, 𝓕 f (-x) * 𝓕 w x := by
    conv_lhs => rw [← hid]
    have hflip : (innerₗ ℝ).flip = innerₗ ℝ := by
      apply LinearMap.ext; intro x
      apply LinearMap.ext; intro y
      exact real_inner_comm x y
    have hp := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
        Real.continuous_fourierChar continuous_inner hFI.comp_neg hw
    rw [hflip] at hp
    exact hp
  have hFw (u : ℝ) : ‖𝓕 w u‖ ≤ M * (1 + 2 * π * |u|) := by
    have he : 𝓕 w u = ∫ v : ℝ, w v *
        Complex.exp (-(Complex.I * ((2 * π * u : ℝ) : ℂ)) * (v:ℂ)) := by
      rw [Real.fourier_eq']
      congr 1
      funext v
      rw [smul_eq_mul, mul_comm,Real.inner_apply]
      push_cast
      congr 2
      ring
    rw [he]
    simpa [abs_mul,abs_of_pos Real.pi_pos] using hW (2 * π * u)
  rw [hPair]
  have hB := norm_integral_le_of_norm_le
    (f := fun x : ℝ => 𝓕 f (-x) * 𝓕 w x)
    (integrable_inv_one_add_sq.const_mul (20*B*M))
  rw [integral_const_mul,integral_univ_inv_one_add_sq] at hB
  apply hB
  filter_upwards with u
  have hu := weightDecay f hD (-u)
  rw [abs_neg,neg_sq] at hu
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left (hFw u) (norm_nonneg _)).trans ?_
  convert mul_le_mul_of_nonneg_right hu hM using 1 <;> ring

set_option maxHeartbeats 800000 in
theorem binomialBound {ν h : ℝ} (hh : 0 < h)
    (w a : ℝ → ℂ) (hw : Integrable w)
    (hs : ∀ v : ℝ, v ∉ Set.Icc (0 : ℝ) ν → w v = 0)
    (ha : ∀ v ∈ Icc 0 ν, a v = 1 - Complex.exp ((-h * v : ℝ) : ℂ)) (m : ℕ) :
    let T := fun z : ℂ => ∫ v : ℝ, w v * Complex.exp (-z * (v : ℂ))
    ‖T 0‖ ≤ (∑ j ∈ Finset.Icc 1 m, (m.choose j : ℝ) *
      ‖T (((j : ℝ)*h : ℝ) : ℂ)‖) + ‖∫ x, (a^m) x * w x‖ := by
  intro T
  let z := fun j : ℕ => (((j : ℝ)*h : ℝ):ℂ)
  let W := fun (j : ℕ) (v : ℝ) => w v * Complex.exp (-z j * (v:ℂ))
  let c := fun j : ℕ => (-1:ℂ)^j * (m.choose j:ℂ)
  have hI (j : ℕ) : Integrable (W j) := by
    have hf : Continuous (fun v : ℝ => Complex.exp (-z j * (v:ℂ))) := by fun_prop
    refine hw.norm.mono' (hw.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
    filter_upwards with v
    by_cases hv : v ∈ Icc 0 ν
    · rw [norm_mul,Complex.norm_exp]
      apply mul_le_of_le_one_right (norm_nonneg _)
      unfold z
      rw [Real.exp_le_one_iff, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hv.1
    · simp [W,hs v hv]
  have he (x : ℝ) : (a^m) x * w x =
      ∑ j ∈ Finset.range (m+1), c j * W j x := by
    by_cases hx : x ∈ Icc 0 ν
    · rw [Pi.pow_apply,ha x hx,sub_eq_neg_add,add_pow,Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro j _
      unfold c W z
      rw [neg_eq_neg_one_mul (Complex.exp _),mul_pow,← Complex.exp_nat_mul,
        show (j:ℂ)*((-h*x : ℝ):ℂ) = -(((j:ℝ)*h : ℝ):ℂ) * (x:ℂ) by push_cast; ring]
      ring
    · simp [W,hs x hx]
  have hsum : (∫ x, (a^m) x * w x) =
      T 0 + ∑ j ∈ Finset.Icc 1 m, c j * T (z j) := by
    simp_rw [he]
    rw [integral_finsetSum _ (fun j _ => (hI j).const_mul (c j))]
    simp_rw [integral_const_mul]
    rw [show Finset.range (m+1) = insert 0 (Finset.Icc 1 m) by
       ext j; simp only [Finset.mem_range,Finset.mem_insert,Finset.mem_Icc]; omega,
       Finset.sum_insert (by simp)]
    have hident (j : ℕ) : (∫ x, W j x) = T (z j) := rfl
    simp_rw [hident]
    rw [show c 0 = 1 by simp [c],show z 0 = 0 by simp [z],one_mul]
  rw [add_comm _ (‖∫ x, (a^m) x * w x‖)]
  have hn : ‖∑ j ∈ Finset.Icc 1 m, c j * T (z j)‖ ≤
      ∑ j ∈ Finset.Icc 1 m, (m.choose j:ℝ) * ‖T (z j)‖ := by
    refine (norm_sum_le _ _).trans ?_
    exact Finset.sum_le_sum fun j _ => by simp [norm_mul,c,norm_pow]
  exact (show ‖T 0‖ = ‖(∫ x, (a^m) x * w x) -
      ∑ j ∈ Finset.Icc 1 m, c j * T (z j)‖ by rw [hsum,add_sub_cancel_right]).le.trans
    ((norm_sub_le _ _).trans (add_le_add le_rfl hn))

end CompactBinomial
end
open CompactBinomial

theorem Conjectures.Goldbach.FixedEvenCompactLaplaceSamplesWithBinomialTolerance : (by
  classical
  exact ∀ (ν h q : ℝ), 0 < ν → 0 < h → 1-Real.exp (-h*ν) < q → q < 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℝ) (w : ℝ → ℂ), 0 ≤ M →
      MeasureTheory.Integrable w →
      (∀ v : ℝ, v ∉ Set.Icc (0 : ℝ) ν → w v = 0) →
      let T := fun z : ℂ => ∫ v : ℝ, w v * Complex.exp (-z * (v : ℂ))
      (∀ ξ : ℝ, ‖T (Complex.I * (ξ : ℂ))‖ ≤ M*(1+|ξ|)) →
      ∀ m : ℕ, 3 ≤ m →
        ‖T 0‖ ≤ (∑ j ∈ Finset.Icc 1 m, (m.choose j : ℝ) *
          ‖T (((j : ℝ)*h : ℝ) : ℂ)‖) + C*M*(m : ℝ)^3*q^(m-3)) := by
  intro ν h q hν hh hq hq1
  have hq0 : 0 < q := by
    have := Real.exp_le_one_iff.mpr (show -h*ν ≤ 0 by nlinarith)
    linarith
  obtain ⟨a,ha,hK,haq,hae⟩ := bump hν hh hq
  obtain ⟨C,hC,hD⟩ := smoothDecay a ha hK hq0 hq1 haq
  refine ⟨20*C*π,by positivity,?_⟩
  intro M w hM hw hs T hW m hm
  obtain ⟨hI,hF⟩ := hD m hm
  have hp := pairBound (a^m) w hM (ha.pow m).continuous hI hw hF hW
  refine (binomialBound hh w a hw hs hae m).trans (add_le_add le_rfl ?_)
  simpa only [mul_assoc,mul_left_comm,mul_comm] using hp
