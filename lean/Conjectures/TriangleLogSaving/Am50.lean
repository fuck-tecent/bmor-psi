import Mathlib

open Set MeasureTheory intervalIntegral Filter
open scoped Topology Classical

namespace Am50Local

lemma quad_antitone {K : ℕ} (hK : 1 ≤ K) (f : ℝ → ℝ)
    (hf : AntitoneOn f (Icc 1 (K : ℝ)))
    (h0 : ∀ x ∈ Icc 1 (K : ℝ), 0 ≤ f x) :
    |(∑ n ∈ Finset.Icc 1 K, f n) - ∫ x in (1 : ℝ)..(K : ℝ), f x| ≤ f 1 := by
  have hh₁ := hf.integral_le_sum_Ico hK
  have hh₂ := hf.sum_le_integral_Ico hK
  norm_num at hh₁ hh₂
  have hK' : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hK0 := h0 K ⟨hK', le_rfl⟩
  have hE : Finset.Icc 1 K = insert K (Finset.Ico 1 K) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hF : Finset.Icc 1 K = insert 1 (Finset.Ico 2 (K+1)) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hNE : K ∉ Finset.Ico 1 K := by simp
  have hNF : 1 ∉ Finset.Ico 2 (K+1) := by simp
  have hsum : (∑ n ∈ Finset.Ico 1 K, f (↑(n+1):ℝ)) =
      ∑ n ∈ Finset.Ico 2 (K+1), f n := by
    simpa [Nat.add_comm] using (Finset.sum_Ico_add (fun n : ℕ => f n) 1 K 1)
  norm_num at hsum
  rw [hsum] at hh₂
  rw [abs_of_nonneg]
  · conv_lhs => rw [hF, Finset.sum_insert hNF]
    norm_num
    linarith
  · rw [hE, Finset.sum_insert hNE]
    linarith

end Am50Local

namespace Am50Local

noncomputable def v (K x : ℝ) : ℝ := 1 - Real.log x / Real.log K

lemma v_nonneg {K x : ℝ} (hK : 1 < K) (hx : x ∈ Icc 1 K) :
    0 ≤ v K x := by
  have hlog := Real.log_pos hK
  have hlogx := Real.log_le_log (by linarith [hx.1] : 0 < x) hx.2
  exact sub_nonneg.mpr ((div_le_one hlog).mpr hlogx)

lemma vanti {K : ℝ} (hK : 1 < K) : AntitoneOn (v K) (Icc 1 K) := by
  intro x hx y _ hxy
  unfold v
  have hlog := Real.log_pos hK
  have hlogxy := Real.log_le_log (by linarith [hx.1] : 0 < x) hxy
  exact sub_le_sub_left (div_le_div_of_nonneg_right hlogxy hlog.le) _

lemma v_one (K : ℝ) : v K 1 = 1 := by simp [v]

lemma subInt {K : ℝ} (hK : 1 < K) {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ x in (1:ℝ)..K, g (v K x) / x) = Real.log K * ∫ u in Icc (0:ℝ) 1, g u := by
  have hlog : 0 < Real.log K := Real.log_pos hK
  have hder : ∀ x ∈ uIcc (1:ℝ) K, HasDerivAt (v K) (-(1/x) / Real.log K) x := by
    rw [uIcc_of_le hK.le]
    intro x hx
    have hp : x ≠ 0 := by linarith [hx.1]
    unfold v
    simpa only [one_div, neg_div] using ((Real.hasDerivAt_log hp).div_const (Real.log K)).const_sub 1
  have hc : ContinuousOn (fun x : ℝ => -(1/x) / Real.log K) (uIcc 1 K) := by
    rw [uIcc_of_le hK.le]
    apply ContinuousOn.div_const
    apply ContinuousOn.neg
    exact continuousOn_const.div continuous_id.continuousOn (fun x hx => by linarith [hx.1])
  have he := intervalIntegral.integral_comp_mul_deriv hder hc hg
  have hk0 : v K K = 0 := by simp [v, hlog.ne']
  rw [v_one, hk0] at he
  have hswap : (∫ x in (1:ℝ)..0, g x) = -(∫ x in (0:ℝ)..1, g x) := intervalIntegral.integral_symm 0 1
  rw [hswap] at he
  have he' : (∫ x in (1:ℝ)..K, (g (v K x) / x) * (-(Real.log K)⁻¹)) =
      -(∫ x in (0:ℝ)..1, g x) := by
    rw [← he]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [Function.comp_apply, div_eq_mul_inv]
    ring
  rw [intervalIntegral.integral_mul_const] at he'
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  have he'' := congrArg (fun z : ℝ => z * (-Real.log K)) he'
  calc
    (∫ x in (1:ℝ)..K, g (v K x) / x) =
      (((∫ x in (1:ℝ)..K, g (v K x) / x) * (-(Real.log K)⁻¹)) * (-Real.log K)) := by
        field_simp
    _ = _ := by rw [he'']; ring

end Am50Local

namespace Am50Local

noncomputable section

def h₀ (s u : ℝ) : ℝ := 2 * Real.cosh (2*u*s)
def h₁ (s u : ℝ) : ℝ := 4*u * Real.sinh (2*u*s)
def h₂ (s u : ℝ) : ℝ := 8*u^2 * Real.cosh (2*u*s)

lemma hd₀ (s u : ℝ) : HasDerivAt (fun z => h₀ z u) (h₁ s u) s := by
  have hh := (Real.hasDerivAt_cosh (2*u*s)).comp s ((hasDerivAt_id s).const_mul (2*u))
  convert hh.const_mul 2 using 1
  · rfl
  · simp only [h₁, mul_one]
    ring

lemma hd₁ (s u : ℝ) : HasDerivAt (fun z => h₁ z u) (h₂ s u) s := by
  have hh := (Real.hasDerivAt_sinh (2*u*s)).comp s ((hasDerivAt_id s).const_mul (2*u))
  convert hh.const_mul (4*u) using 1
  · rfl
  · simp only [h₂, mul_one]
    ring

lemma h0smooth {n : ℕ∞} : ContDiff ℝ n (Function.uncurry h₀) := by
  unfold Function.uncurry h₀
  fun_prop

lemma h1smooth {n : ℕ∞} : ContDiff ℝ n (Function.uncurry h₁) := by
  unfold Function.uncurry h₁
  fun_prop

lemma integralD (f g : ℝ → ℝ → ℝ)
    (hf : ContDiff ℝ 1 f.uncurry) (hg : Continuous g.uncurry)
    (h : ∀ s u, HasDerivAt (fun z => f z u) (g s u) s) (s : ℝ) :
    HasDerivAt (fun z => ∫ u in Icc (0:ℝ) 1, f z u)
      (∫ u in Icc (0:ℝ) 1, g s u) s := by
  simp only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  have hh := intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (μ := volume) (f := f) (a := 0) (b := 1) (x₀ := s) (u := univ) univ_mem hf.contDiffOn
  have hder : (fun u => fderiv ℝ (fun z => f z u) s) =
      (fun u => ContinuousLinearMap.toSpanSingleton ℝ (g s u)) := by
    funext u
    exact (h s u).hasFDerivAt.fderiv
  rw [hder] at hh
  have hc : Continuous (fun u => g s u) := hg.comp (continuous_const.prodMk continuous_id)
  have hcont : Continuous (fun u => ContinuousLinearMap.toSpanSingleton ℝ (g s u)) := by
    have heq : (fun u => ContinuousLinearMap.toSpanSingleton ℝ (g s u)) =
        (fun u => g s u • ContinuousLinearMap.id ℝ ℝ) := by
      funext u
      apply ContinuousLinearMap.ext
      intro x
      simp [ContinuousLinearMap.toSpanSingleton, mul_comm]
    rw [heq]
    exact hc.smul continuous_const
  have hh' := hh.hasDerivAt
  rw [ContinuousLinearMap.intervalIntegral_apply (hcont.intervalIntegrable 0 1) (1:ℝ)] at hh'
  simpa using hh'

lemma B0smooth :
    ContDiff ℝ 2 (fun s => ∫ u in Icc (0:ℝ) 1, h₀ s u) := by
  simp only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  exact (h0smooth (n:=2)).parametric_intervalIntegral

end
end Am50Local

namespace Am50Local
noncomputable section
def D (g : ℝ → ℝ → ℝ) (K : ℕ) (s : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 K, g s (v K n) / n
def J (g : ℝ → ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ u in Icc (0:ℝ) 1, g s u

lemma DD (f g : ℝ → ℝ → ℝ)
    (h : ∀ s u, HasDerivAt (fun z => f z u) (g s u) s) (K : ℕ) :
    deriv (D f K) = D g K := by
  funext s
  apply HasDerivAt.deriv
  unfold D
  exact HasDerivAt.fun_sum (fun n _ => (h s (v K n)).div_const n)

lemma DJ (f g : ℝ → ℝ → ℝ)
    (hf : ContDiff ℝ 1 f.uncurry) (hg : Continuous g.uncurry)
    (h : ∀ s u, HasDerivAt (fun z => f z u) (g s u) s) :
    deriv (J f) = J g := by
  funext s
  exact (integralD f g hf hg h s).deriv

lemma H2cont : Continuous (Function.uncurry h₂) := by
  unfold Function.uncurry h₂
  fun_prop

end
end Am50Local

namespace Am50Local
noncomputable section

lemma estimate {K : ℕ} (hK : 2 ≤ K) {g : ℝ → ℝ} (hg : Continuous g)
    (hm : MonotoneOn g (Ici 0)) (hp : ∀ u, 0 ≤ u → 0 ≤ g u) :
    |(∑ n ∈ Finset.Icc 1 K, g (v K n) / n) -
      Real.log K * (∫ u in Icc (0:ℝ) 1, g u)| ≤ g 1 := by
  have hk : (1:ℝ) < K := by exact_mod_cast (show 1 < K by omega)
  have h0 : ∀ x ∈ Icc (1:ℝ) K, 0 ≤ g (v K x) :=
    fun x hx => hp _ (v_nonneg hk hx)
  have ha : AntitoneOn (fun x : ℝ => g (v K x) / x) (Icc 1 K) := by
    intro x hx y hy hxy
    have hnm := hm (v_nonneg hk hy) (v_nonneg hk hx) (vanti hk hx hy hxy)
    exact (div_le_div_of_nonneg_right hnm (by linarith [hy.1])).trans
      (div_le_div_of_nonneg_left (h0 x hx) (by linarith [hx.1]) hxy)
  have hq := quad_antitone (show 1 ≤ K by omega) (fun x => g (v K x) / x) ha
    (fun x hx => div_nonneg (h0 x hx) (by linarith [hx.1]))
  rw [subInt hk hg] at hq
  simpa [v_one] using hq

lemma cm {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) :
    Real.cosh a ≤ Real.cosh b := by
  apply Real.cosh_le_cosh.mpr
  simpa only [abs_of_nonneg ha, abs_of_nonneg (ha.trans h)] using h

lemma H0mono {s : ℝ} (hs : 0 ≤ s) : MonotoneOn (h₀ s) (Ici 0) := by
  intro x hx y _ hxy
  change 0 ≤ x at hx
  unfold h₀
  have hh := cm (a := 2*x*s) (b := 2*y*s) (by positivity)
    (mul_le_mul_of_nonneg_right (by linarith) hs)
  linarith

lemma H1mono {s : ℝ} (hs : 0 ≤ s) : MonotoneOn (h₁ s) (Ici 0) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  unfold h₁
  exact mul_le_mul (by linarith) (Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_right (by linarith) hs))
    (Real.sinh_nonneg_iff.mpr (by positivity)) (by positivity)

lemma H2mono {s : ℝ} (hs : 0 ≤ s) : MonotoneOn (h₂ s) (Ici 0) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  unfold h₂
  exact mul_le_mul (by nlinarith) (cm (by positivity) (mul_le_mul_of_nonneg_right (by linarith) hs))
    (Real.cosh_pos _).le (by positivity)

lemma boundPos {K : ℕ} (hK : 2 ≤ K) {s R : ℝ} (hs : 0 ≤ s) (hsR : s ≤ R) :
    |D h₀ K s - Real.log K * J h₀ s| ≤ h₀ R 1 ∧
    |D h₁ K s - Real.log K * J h₁ s| ≤ h₁ R 1 ∧
    |D h₂ K s - Real.log K * J h₂ s| ≤ h₂ R 1 := by
  have hcs := cm (a:=2*s) (b:=2*R) (by positivity) (by linarith)
  have hss : Real.sinh (2*s) ≤ Real.sinh (2*R) := Real.sinh_le_sinh.mpr (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · refine (estimate hK (g:=h₀ s) (by unfold h₀; fun_prop) (H0mono hs) (fun u _ => ?_)).trans ?_
    · exact mul_nonneg (by norm_num) (Real.cosh_pos _).le
    · unfold h₀
      simp only [mul_one]
      linarith
  · refine (estimate hK (g:=h₁ s) (by unfold h₁; fun_prop) (H1mono hs) (fun u hu => ?_)).trans ?_
    · exact mul_nonneg (by positivity) (Real.sinh_nonneg_iff.mpr (by positivity))
    · unfold h₁
      simp only [mul_one]
      linarith
  · refine (estimate hK (g:=h₂ s) (by unfold h₂; fun_prop) (H2mono hs) (fun u _ => ?_)).trans ?_
    · exact mul_nonneg (by positivity) (Real.cosh_pos _).le
    · unfold h₂
      simp only [mul_one, one_pow]
      linarith

lemma boundAll {K : ℕ} (hK : 2 ≤ K) {s R : ℝ} (hsR : |s| ≤ R) :
    |D h₀ K s - Real.log K * J h₀ s| ≤ h₀ R 1 ∧
    |D h₁ K s - Real.log K * J h₁ s| ≤ h₁ R 1 ∧
    |D h₂ K s - Real.log K * J h₂ s| ≤ h₂ R 1 := by
  by_cases hs : 0 ≤ s
  · exact boundPos hK hs (by simpa [abs_of_nonneg hs] using hsR)
  have ha : 0 ≤ -s := by linarith
  have hb : -s ≤ R := by simpa [abs_of_nonpos (le_of_not_ge hs)] using hsR
  have hh := boundPos hK ha hb
  have h₀e (u : ℝ) : h₀ (-s) u = h₀ s u := by simp [h₀, mul_neg]
  have h₁o (u : ℝ) : h₁ (-s) u = -h₁ s u := by simp [h₁, mul_neg]
  have h₂e (u : ℝ) : h₂ (-s) u = h₂ s u := by simp [h₂, mul_neg]
  simp only [D, J, h₀e, h₁o, h₂e, neg_div, Finset.sum_neg_distrib, MeasureTheory.integral_neg, mul_neg] at hh
  rw [show -(∑ n ∈ Finset.Icc 1 K, h₁ s (v K n) / n) -
      -(Real.log K * (∫ u in Icc (0:ℝ) 1, h₁ s u)) =
    -(D h₁ K s - Real.log K * J h₁ s) by unfold D J; ring, abs_neg] at hh
  exact hh

end
end Am50Local

open Am50Local

theorem Conjectures.TriangleLogSaving.Am50 : (
open MeasureTheory in
open scoped Classical in
∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ, 2 ≤ K →
let ν := fun n : ℕ => 1 - Real.log n / Real.log K
let A := fun s : ℝ => ∑ n ∈ Finset.Icc 1 K, 2*Real.cosh (2*ν n*s)/n
let B := fun s : ℝ => ∫ u in Set.Icc (0:ℝ) 1, 2*Real.cosh (2*u*s)
ContDiff ℝ 2 B ∧ ∀ s : ℝ, |s| ≤ R → ∀ j : ℕ, j ≤ 2 →
|iteratedDeriv j A s - Real.log K * iteratedDeriv j B s| ≤ C
) := by
  intro R hR
  have p₀ : 0 < h₀ R 1 := mul_pos (by norm_num) (Real.cosh_pos _)
  have p₁ : 0 ≤ h₁ R 1 :=
    mul_nonneg (by norm_num) (Real.sinh_nonneg_iff.mpr (by positivity))
  have p₂ : 0 < h₂ R 1 := mul_pos (by norm_num) (Real.cosh_pos _)
  refine ⟨h₀ R 1 + h₁ R 1 + h₂ R 1, by linarith, ?_⟩
  intro K hK
  refine ⟨B0smooth, ?_⟩
  change ∀ s : ℝ, |s| ≤ R → ∀ j : ℕ, j ≤ 2 →
    |iteratedDeriv j (D h₀ K) s - Real.log K * iteratedDeriv j (J h₀) s| ≤ _
  have dA₀ := DD h₀ h₁ hd₀ K
  have dA₁ := DD h₁ h₂ hd₁ K
  have dB₀ := DJ h₀ h₁ h0smooth (h1smooth (n:=1)).continuous hd₀
  have dB₁ := DJ h₁ h₂ h1smooth H2cont hd₁
  intro s hs j hj
  obtain ⟨b₀,b₁,b₂⟩ := boundAll hK hs
  have jv : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases jv with rfl | rfl | rfl
  · rw [iteratedDeriv_zero, iteratedDeriv_zero]
    exact b₀.trans (by linarith)
  · simp only [iteratedDeriv_succ, iteratedDeriv_zero, dA₀, dB₀]
    exact b₁.trans (by linarith)
  · simp only [show (2:ℕ) = 1+1 by rfl, iteratedDeriv_succ, iteratedDeriv_zero, dA₀, dA₁, dB₀, dB₁]
    exact b₂.trans (by linarith)
