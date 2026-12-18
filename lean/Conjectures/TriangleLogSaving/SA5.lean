import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.TriangleLogSaving.SZ1
import Conjectures.EmberEdisonNumberTheory.LixiangPrimeDistribution.AnalyticNumberTheory.PrimeDistribution.ChebyshevMeanSquare
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open Finset ArithmeticFunction
noncomputable section
open Filter MeasureTheory
private def aaRh : Prop := (∀ s : ℂ, 1/2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) →
  ∀ x : ℝ, (73.2:ℝ) ≤ x →
  |(∑ n ∈ Icc 1 ⌊x⌋₊, vonMangoldt n) - x| ≤ Real.sqrt x * Real.log x^2 / (8*Real.pi)
private def aaP (n : ℕ) := if n.Prime then Real.log n else 0
private def aaV (f : ℕ → ℝ) (k : ℕ) := ∑ n ∈ Ico 1 k, f n*f (k-n)
private def aaZ (n : ℕ) := vonMangoldt n - 1
private def aaC := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p:ℝ)-1)^2 else 1
private def aaW (n : ℕ) := ∏ p ∈ n.primeFactors, if 2 < p then 1+1/((p:ℝ)-2) else 1
private def aaS (k : ℕ) := if 2 ∣ k then 2*aaC*aaW k else 0
private def aaD (k : ℕ) := aaV aaZ k - ((k:ℝ)-1)*(aaS k-1)
private def aaL (F : ℕ → ℝ) (N h : ℕ) :=
  ∑ t ∈ Icc 1 (2*h), (min t (2*h-t) : ℝ)/(2*(h:ℝ)) * F (N+1-t)
private def aaBudget (N : ℕ) := (N:ℝ)^2 * Real.log N^3
private def aaU (N : ℕ) := Real.log N ^ ((3:ℝ)/2)
private lemma aaAux {N : ℕ} (hn : 100 ≤ N) : 1 ≤ Real.log N := by
  have h : (4:ℝ) ≤ N := by exact_mod_cast (show 4 ≤ N by omega)
  have h₂ := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
  have ht := Real.log_le_log (show (0:ℝ) < 2^2 by norm_num) (show (2:ℝ)^2 ≤ N by linarith)
  rw [Real.log_pow] at ht
  norm_num at ht;linarith
private lemma aaUSq {N : ℕ} (hn : 100 ≤ N) : aaU N ^ 2 = Real.log N^3 := by
  have hl := aaAux hn
  unfold aaU
  rw [← Real.rpow_natCast,← Real.rpow_mul (by linarith : 0 ≤ Real.log N)]
  norm_num
private lemma aaUL {N : ℕ} (hn : 100 ≤ N) : Real.log N ≤ aaU N := by
  have h := Real.rpow_le_rpow_of_exponent_le (aaAux hn) (by norm_num : (1:ℝ) ≤ 3/2)
  rwa [Real.rpow_one] at h

private def xaP (S : Finset ℂ) (c : ℂ → ℂ) (u : ℝ) :=
  ∑ z ∈ S, c z * Complex.exp (((z.im*u:ℝ):ℂ)*Complex.I)
private def xaCoef (m : ℂ → ℕ) (z : ℂ) := (m z:ℂ)/z
private def xaKernel : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (S : Finset ℂ) (c : ℂ → ℂ),
    (∫ u in (0:ℝ)..1, ‖xaP S c u‖^2) ≤
      K*∑ z ∈ S, ∑ w ∈ S, ‖c z‖*‖c w‖/(1+(z.im-w.im)^2)
private def xaExt : Prop :=
  ∃ K B C X : ℝ, 0 < K ∧ 0 < B ∧ 0 < C ∧ 1 ≤ X ∧ ∀ Y : ℝ, X ≤ Y →
    ∃ (S : Finset ℂ) (m : ℂ → ℕ),
      (∑ z ∈ S,(m z:ℝ)*Real.log (|z.im|+2)/‖z‖^2) ≤ B ∧
      (∀ t : ℝ, (∑ z ∈ S, (m z:ℝ)/(1+(t-z.im)^2)) ≤ C*Real.log (|t|+2)) ∧
      ∀ x ∈ Set.Icc X Y, |Chebyshev.psi x-x| ≤
        K*Real.log x+Real.sqrt x*‖xaP S (xaCoef m) (Real.log x)‖

private lemma xaPC (S : Finset ℂ) (c : ℂ → ℂ) : Continuous (xaP S c) := by
  unfold xaP
  fun_prop
private lemma xaShift {K : ℝ} (hK : ∀ (S : Finset ℂ) (c : ℂ → ℂ),
    (∫ u in (0:ℝ)..1, ‖xaP S c u‖^2) ≤
      K*∑ z ∈ S, ∑ w ∈ S, ‖c z‖*‖c w‖/(1+(z.im-w.im)^2))
    (S : Finset ℂ) (c : ℂ → ℂ) (t : ℝ) :
    (∫ u in t..t+1, ‖xaP S c u‖^2) ≤
      K*∑ z ∈ S, ∑ w ∈ S, ‖c z‖*‖c w‖/(1+(z.im-w.im)^2) := by
  let b (z : ℂ) := c z * Complex.exp (((z.im*t:ℝ):ℂ)*Complex.I)
  have he (u : ℝ) : xaP S b u = xaP S c (u+t) := by
    refine sum_congr rfl fun z _ => ?_
    unfold b
    rw [mul_assoc,← Complex.exp_add]
    push_cast;ring_nf
  have hn (z : ℂ) : ‖b z‖ = ‖c z‖ := by simp [b,norm_mul,Complex.norm_exp]
  have hi := hK S b
  simp_rw [he,hn] at hi
  rw [intervalIntegral.integral_comp_add_right (fun u => ‖xaP S c u‖^2),zero_add,add_comm 1] at hi
  exact hi

private lemma xaEnergy {B C : ℝ} (hc : 0 < C) (S : Finset ℂ) (m : ℂ → ℕ)
    (hb : (∑ z ∈ S,(m z:ℝ)*Real.log (|z.im|+2)/‖z‖^2) ≤ B)
    (h : ∀ t : ℝ, (∑ z ∈ S, (m z:ℝ)/(1+(t-z.im)^2)) ≤ C*Real.log (|t|+2)) :
    (∑ z ∈ S, ∑ w ∈ S, ‖xaCoef m z‖*‖xaCoef m w‖/(1+(z.im-w.im)^2)) ≤ C*B := by
  let f (z w : ℂ) := (m z:ℝ)/‖z‖^2 * ((m w:ℝ)/(1+(z.im-w.im)^2))
  have h1 : (∑ z ∈ S, ∑ w ∈ S, f z w) ≤ C*B := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hb hc.le)
    rw [mul_sum]
    refine sum_le_sum fun z _ => ?_
    unfold f
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left (h z.im) (by positivity)).trans_eq (by ring)
  have h2 : (∑ z ∈ S, ∑ w ∈ S, f w z) ≤ C*B := by rw [sum_comm];exact h1
  have he (z w : ℂ) : ‖xaCoef m z‖*‖xaCoef m w‖/(1+(z.im-w.im)^2) ≤
      (f z w+f w z)/2 := by
    unfold f xaCoef
    rw [norm_div,norm_div,Complex.norm_natCast,Complex.norm_natCast,sub_sq_comm w.im z.im]
    have hx := mul_nonneg (by positivity : 0 ≤ (m z:ℝ)*m w/(1+(z.im-w.im)^2))
      (sq_nonneg (‖z‖⁻¹ - ‖w‖⁻¹))
    simp only [div_eq_mul_inv,← inv_pow] at hx ⊢
    nlinarith only [hx]
  refine (sum_le_sum fun z _ => sum_le_sum fun w _ => he z w).trans ?_
  simp_rw [← sum_div,sum_add_distrib]
  linarith


private def xaE (n : ℕ) := ∑ k ∈ Icc 1 n, aaZ k
private lemma xaPsi (n : ℕ) (x : ℝ) (hx : x ∈ Set.Ioo (n:ℝ) (↑(n+1:ℕ))) :
    xaE n = Chebyshev.psi x - (n:ℝ) := by
  have h1 := Nat.floor_eq_on_Ico n x ⟨hx.1.le,by simpa using hx.2⟩
  have he : Ioc 0 n = Icc 1 n := by ext;simp [Nat.succ_le_iff]
  rw [Chebyshev.psi,h1,he,xaE]
  simp [aaZ,sum_sub_distrib]
private lemma xaPoint (K x y Y : ℝ) (n : ℕ) (hk : 0 < K) (hy : 0 ≤ y) (hx : 1 ≤ x)
    (hx' : x ≤ Y) (hn : x ∈ Set.Ioo (n:ℝ) (↑(n+1:ℕ)))
    (he : |Chebyshev.psi x-x| ≤ K*Real.log x+Real.sqrt x*y) :
    xaE n ^ 2 ≤ Y^2*((2*(2*K+1)^2+2*y^2)*x⁻¹) := by
  have h0 : 0 < x := by linarith
  have hL : Real.log x ≤ 2*Real.sqrt x := by
    have h := Real.log_le_rpow_div h0.le (by norm_num : (0:ℝ)<1/2)
    rw [←Real.sqrt_eq_rpow] at h
    linarith
  have hh : |xaE n| ≤ (2*K+1+y)*Real.sqrt x := by
    rw [xaPsi n x hn]
    obtain ⟨hl,hu⟩ := hn
    push_cast at hu
    have h1 := mul_le_mul_of_nonneg_left hL hk.le
    have h2 := Real.one_le_sqrt.mpr hx
    exact abs_le.mpr ⟨by nlinarith [(abs_le.mp he).1],by nlinarith [(abs_le.mp he).2]⟩
  have h3 := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs,mul_pow,Real.sq_sqrt h0.le] at h3
  refine h3.trans ?_
  rw [← mul_assoc,← div_eq_mul_inv,le_div_iff₀ h0,mul_assoc,← sq,mul_comm (Y^2)]
  exact mul_le_mul (by nlinarith [sq_nonneg (2*K+1-y)]) (pow_le_pow_left₀ h0.le hx' 2)
    (sq_nonneg _) (by positivity)

set_option maxHeartbeats 300000 in
private lemma xaSumStep {M N : ℕ} (hmn : M ≤ N) (G : ℝ → ℝ)
    (hg : ContinuousOn G (Set.uIcc (M:ℝ) N))
    (hpoint : ∀ n ∈ Ico M N, ∀ x ∈ Set.Ioo (n:ℝ) ↑(n+1:ℕ),
      xaE n ^ 2 ≤ (N:ℝ)^2*G x) :
    (∑ n ∈ Ico M N, xaE n ^ 2) ≤ (N:ℝ)^2*(∫ x in (M:ℝ)..N, G x) := by
  have hh : (M:ℝ) ≤ N := by exact_mod_cast hmn
  have hi (n : ℕ) (h : n ∈ Ico M N) :
      Set.uIcc (n:ℝ) (↑(n+1:ℕ)) ⊆ Set.uIcc (M:ℝ) N := by
    rw [Set.uIcc_of_le hh,Set.uIcc_of_le (by simp)]
    exact Set.Icc_subset_Icc (Nat.cast_le.mpr (mem_Ico.mp h).1) (Nat.cast_le.mpr (mem_Ico.mp h).2)
  have hgi (n : ℕ) (h : n ∈ Ico M N) : IntervalIntegrable G volume (n:ℝ) ↑(n+1:ℕ) :=
    (hg.mono (hi n h)).intervalIntegrable
  calc
    _ ≤ ∑ n ∈ Ico M N, (N:ℝ)^2*(∫ x in (n:ℝ)..↑(n+1:ℕ), G x) := by
      refine sum_le_sum fun n h => ?_
      rw [← intervalIntegral.integral_const_mul]
      have heq : xaE n ^ 2 = ∫ _x in (n:ℝ)..↑(n+1:ℕ), xaE n^2 := by
        simp [intervalIntegral.integral_const]
      rw [heq]
      refine intervalIntegral.integral_mono_on_of_le_Ioo (by simp) intervalIntegrable_const
        ((hgi n h).const_mul _) ?_
      intro x hx
      exact hpoint n h x hx
    _ ≤ _ := by
      rw [← mul_sum,intervalIntegral.sum_integral_adjacent_intervals_Ico
        (a:=fun k => (k:ℝ)) (f:=G) hmn (fun k hk => hgi k (mem_Ico.mpr hk))]

private lemma xaQU (K D t : ℝ) (P : ℝ → ℂ) (hp : Continuous P)
    (hP : (∫ u in t..t+1, ‖P u‖^2) ≤ D) :
    (∫ u in t..t+1, 2*(2*K+1)^2+2*‖P u‖^2) ≤ 2*(2*K+1)^2+2*D := by
  have hpc : Continuous (fun u => ‖P u‖^2) := by fun_prop
  rw [intervalIntegral.integral_add intervalIntegrable_const
      ((hpc.intervalIntegrable _ _).const_mul 2),intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul,smul_eq_mul]
  linarith only [hP]

set_option maxHeartbeats 350000 in
private lemma xaBlock {M N : ℕ} (hm : 1 ≤ M) (hmn : M ≤ N) (hn : N ≤ 2*M)
    (K D : ℝ) (hk : 0 < K) (P : ℝ → ℂ) (hp : Continuous P)
    (hP : ∀ t : ℝ, (∫ u in t..t+1, ‖P u‖^2) ≤ D)
    (he : ∀ x ∈ Set.Icc (M:ℝ) (N:ℝ), |Chebyshev.psi x-x| ≤ K*Real.log x+Real.sqrt x*‖P (Real.log x)‖) :
    (∑ n ∈ Ico M N, xaE n ^ 2) ≤ (N:ℝ)^2*(2*(2*K+1)^2+2*D) := by
  let Q (u : ℝ) := 2*(2*K+1)^2+2*‖P u‖^2
  let G (x : ℝ) := Q (Real.log x)*x⁻¹
  have hQ : Continuous Q := by unfold Q;fun_prop
  have hh : (M:ℝ) ≤ N := by exact_mod_cast hmn
  have h0 : (1:ℝ) ≤ M := by exact_mod_cast hm
  have hm' : (0:ℝ) < M := by linarith
  have hpos {x : ℝ} (hx : x ∈ Set.uIcc (M:ℝ) N) : 0 < x :=
    hm'.trans_le ((show x ∈ Set.Icc (M:ℝ) N by rwa [Set.uIcc_of_le hh] at hx).1)
  have hinv : ContinuousOn (fun x : ℝ => x⁻¹) (Set.uIcc (M:ℝ) N) :=
    continuousOn_id.inv₀ fun _ hx => (hpos hx).ne'
  have hg : ContinuousOn G (Set.uIcc (M:ℝ) N) :=
    (hQ.comp_continuousOn (Real.continuousOn_log.mono (fun _ hx => (hpos hx).ne'))).mul hinv
  have hsub :=
    intervalIntegral.integral_comp_mul_deriv (a:=(M:ℝ)) (b:=(N:ℝ)) (f:=Real.log) (f':=fun x => x⁻¹)
      (fun x hx => Real.hasDerivAt_log (hpos hx).ne') hinv hQ
  have hL : Real.log N ≤ Real.log M+1 := by
    have h1 := Real.log_le_log (hm'.trans_le hh) (show (N:ℝ) ≤ 2*M by exact_mod_cast hn)
    rw [Real.log_mul (by norm_num) hm'.ne'] at h1
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hs := xaSumStep hmn G hg (by
    intro n h x hx
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp h
    have hx' : x ∈ Set.Icc (M:ℝ) N :=
      ⟨(Nat.cast_le.mpr h₁).trans hx.1.le,hx.2.le.trans (Nat.cast_le.mpr h₂)⟩
    exact xaPoint K x ‖P (Real.log x)‖ N n hk (norm_nonneg _) (h0.trans hx'.1) hx'.2 hx (he x hx'))
  change (∫ x in (M:ℝ)..N, G x) = ∫ u in Real.log M..Real.log N, Q u at hsub
  rw [hsub] at hs
  refine hs.trans ?_
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hQ₀ (t : ℝ) : 0 ≤ Q t := by dsimp only [Q];positivity
  have hQQ : (∫ u in Real.log M..Real.log N, Q u) ≤ ∫ u in Real.log M..Real.log M+1, Q u :=
    intervalIntegral.integral_mono_interval (f:=Q) (μ:=volume) le_rfl (Real.log_le_log hm' hh)
      hL ((ae_restrict_mem (μ := volume) measurableSet_Ioc).mono fun t _ => hQ₀ t) (hQ.intervalIntegrable _ _)
  exact hQQ.trans (xaQU K D (Real.log M) P hp (hP (Real.log M)))

private def xaMS : Prop := ∃ A : ℝ, 0 < A ∧ ∀ N : ℕ, 1 ≤ N →
    (∑ n ∈ range (N+1), xaE n ^ 2) ≤ A*(N:ℝ)^2

set_option maxHeartbeats 1200000 in
private lemma xaMean (h1 : xaKernel) (h2 : xaExt) : xaMS := by
  obtain ⟨K,hk,hK⟩ := h1
  obtain ⟨F,B,C,X,hf,hb,hc,hx,h⟩ := h2
  let D := 2*(2*F+1)^2+2*(K*(C*B))
  let U := ∑ n ∈ range (2*⌈X⌉₊+1), xaE n ^ 2
  have hu : 0 ≤ U := sum_nonneg fun _ _ => sq_nonneg _
  have hd : 0 < D := by unfold D;positivity
  let A := U+8*D
  have ha : 0 < A := by unfold A;positivity
  refine ⟨A,ha,?_⟩
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro hn
    have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
    by_cases hs : N ≤ 2*⌈X⌉₊
    · refine le_trans (b := U) (sum_le_sum_of_subset_of_nonneg
        (range_mono (Nat.succ_le_succ hs)) (fun _ _ _ => sq_nonneg _)) ?_
      exact (show U ≤ A by unfold A;linarith).trans (le_mul_of_one_le_right ha.le
        (one_le_pow₀ hn'))
    have hh : 1 ≤ ⌈X⌉₊ := by exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
    have hm : X ≤ (↑(N/2+1:ℕ):ℝ) :=
      (Nat.le_ceil X).trans (Nat.cast_le.mpr (by omega))
    have hm' : (↑(N/2+1:ℕ):ℝ) ≤ ↑(N+1:ℕ) := Nat.cast_le.mpr (by omega)
    obtain ⟨S,m,hB,hC,hE⟩ := h _ (hm.trans hm')
    have ht := xaBlock (M:=N/2+1) (N:=N+1) (by omega) (by omega) (by omega)
      F (K*(C*B)) hf _ (xaPC S (xaCoef m))
      (fun t => (xaShift hK S (xaCoef m) t).trans
        (mul_le_mul_of_nonneg_left (xaEnergy hc S m hB hC) hk.le))
      (fun x hxx => hE x ⟨hm.trans hxx.1,hxx.2⟩)
    rw [← sum_range_add_sum_Ico _ (show N/2+1 ≤ N+1 by omega)]
    refine (add_le_add (ih (N/2) (by omega) (by omega)) ht).trans ?_
    have hhalf : (↑(N/2:ℕ):ℝ) ≤ N/2 := by
      rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
      exact_mod_cast (show N/2*2 ≤ N by omega)
    have hsmall := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hhalf 2) ha.le
    have hbig := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (show (↑(N+1:ℕ):ℝ) ≤ 2*N by push_cast;linarith) 2) hd.le
    change A * _ + _ * D ≤ _
    nlinarith only [hsmall,hbig, mul_nonneg (show 0 ≤ A-8*D by unfold A;linarith)
      (sq_nonneg (N:ℝ)),mul_nonneg hd.le (sq_nonneg (N:ℝ))]


private lemma xaLayer (F : ℕ → ℝ) (N h : ℕ) :
    aaL F N h = (∑ i ∈ range h, ∑ j ∈ range h, F (N-i-j))/(2*(h:ℝ)) := by
  let s := range h ×ˢ range h
  let I := Icc 1 (2*h)
  let g (p : ℕ × ℕ) := p.1+p.2+1
  have hm (p : ℕ × ℕ) (hp : p ∈ s) : g p ∈ I := by
    simp only [s,mem_product,mem_range] at hp
    simp only [I,g,mem_Icc];omega
  have hc (t : ℕ) (ht : t ∈ I) :
      ((s.filter (fun p => g p = t)).card:ℝ) = min (t:ℝ) (↑(2*h:ℕ)-t) := by
    have he : (s.filter (fun p => g p = t)).card = (Ico (t-h) (min h t)).card := by
      refine card_nbij' Prod.fst (fun i => (i,t-1-i)) ?_ ?_ ?_ ?_ <;>
        simp only [Set.MapsTo,Set.LeftInvOn,Set.RightInvOn,mem_coe,
          s,mem_filter,mem_product,mem_range,g,mem_Ico,Prod.forall,Prod.mk.injEq] <;>
        intros <;> first | omega | trivial | exact ⟨trivial,by omega⟩
    rw [he,Nat.card_Ico]
    have := mem_Icc.mp ht
    rw [show min h t - (t-h) = min t (2*h-t) by omega,Nat.cast_min,Nat.cast_sub (by omega)]
  have he : (∑ i ∈ range h, ∑ j ∈ range h, F (N-i-j)) =
      ∑ t ∈ I, ((s.filter (fun p => g p = t)).card:ℝ) * F (N+1-t) := by
    rw [← sum_product']
    calc
      _ = ∑ p ∈ s, ∑ t ∈ I, if g p = t then F (N+1-t) else 0 := by
        refine sum_congr rfl fun p hp => ?_
        rw [sum_ite_eq_of_mem I (g p) (fun t => F (N+1-t)) (hm p hp)]
        unfold g;congr 1;omega
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun t _ => ?_
        rw [← sum_filter,sum_const,nsmul_eq_mul]
  rw [he,sum_div]
  refine sum_congr rfl fun t ht => ?_
  rw [hc t ht];push_cast;ring

private def xaConv (f g : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range (n+1), f i*g (n-i)
private def xaZ (n : ℕ) := if n = 0 then (0:ℝ) else aaZ n
private lemma xaSym (f g : ℕ → ℝ) (n : ℕ) : xaConv f g n = xaConv g f n := by
  unfold xaConv
  rw [← sum_range_reflect (fun i => f i*g (n-i)) (n+1)]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  simp only [Nat.add_sub_cancel,Nat.sub_sub_self (show i ≤ n by omega),mul_comm]
private lemma xaStep (f : ℕ → ℝ) (n : ℕ) :
    xaConv f xaE (n+1) - xaConv f xaE n = xaConv f xaZ (n+1) := by
  have he (k : ℕ) : xaE (k+1) - xaE k = xaZ (k+1) := by
    have h : Icc 1 (k+1) = insert (k+1) (Icc 1 k) := by
      ext;simp only [mem_Icc,mem_insert];omega
    simp [xaE,h,xaZ]
  unfold xaConv
  rw [sum_range_succ, sum_range_succ (f:=fun i => f i * xaZ (n+1-i)) (n:=n+1)]
  simp only [Nat.sub_self,show xaE 0 = 0 by simp [xaE],show xaZ 0 = 0 by simp [xaZ],
    mul_zero,add_zero,← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [← mul_sub,show n+1-i = n-i+1 by omega,he]
private lemma xaR (n : ℕ) : xaConv xaZ xaZ n = aaV aaZ n := by
  unfold xaConv aaV
  rw [sum_range_succ,Nat.sub_self,show xaZ 0 = 0 by simp [xaZ],mul_zero,add_zero]
  symm
  calc
    _ = ∑ i ∈ Ico 1 n, xaZ i * xaZ (n-i) := by
      refine sum_congr rfl fun i hi => ?_
      have := mem_Ico.mp hi
      simp [xaZ,show i ≠ 0 by omega,show n-i ≠ 0 by omega]
    _ = _ := by
      refine sum_subset (fun i hi => mem_range.mpr (mem_Ico.mp hi).2) ?_
      intro i hi hn
      have := mem_range.mp hi
      simp only [mem_Ico] at hn
      simp [show i = 0 by omega,xaZ]
private lemma xaTel (F G : ℕ → ℝ) (he : ∀ n, F (n+1)-F n = G (n+1))
    (m h : ℕ) (hh : h ≤ m) : (∑ i ∈ range h, G (m-i)) = F m - F (m-h) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ,ih (by omega)]
    have ht := he (m-(h+1))
    rw [show m-(h+1)+1 = m-h by omega] at ht
    linarith

private lemma xaCS : (∀ (E : ℕ → ℝ) (j N : ℕ), j ≤ N →
 |∑ b ∈ Finset.range (j+1), E b * E (j-b)| ≤ ∑ b ∈ Finset.range (N+1), (E b)^2) := by
  intro E j N hj
  have hr : (∑ b ∈ Finset.range (j+1), E (j-b)^2) =
      ∑ b ∈ Finset.range (j+1), E b ^ 2 :=
    Finset.sum_range_reflect (fun b => E b ^ 2) (j+1)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ hj)) (fun i _ _ => sq_nonneg (E i)))
  apply abs_le.mpr
  have h₁ := Finset.sum_le_sum (s := Finset.range (j+1))
    (fun i _ => show -(E i ^ 2 + E (j-i)^2) ≤ 2 * (E i * E (j-i)) by
      linarith [sq_nonneg (E i + E (j-i))])
  have h₂ := Finset.sum_le_sum (s := Finset.range (j+1))
    (fun i _ => show 2 * (E i * E (j-i)) ≤ E i ^ 2 + E (j-i)^2 by
      linarith [sq_nonneg (E i - E (j-i))])
  rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, hr, ← Finset.mul_sum] at h₁
  rw [Finset.sum_add_distrib, hr, ← Finset.mul_sum] at h₂
  constructor <;> linarith

private lemma xaLong (ms : xaMS) :
    ∃ K : ℝ, 0 < K ∧ ∀ N h : ℕ, 100 ≤ N → 0 < h → 2*h ≤ N →
      (N:ℝ)/aaU N < h → |aaL (aaV aaZ) N h| ≤ K*N*aaU N := by
  obtain ⟨A,ha,hA⟩ := ms
  refine ⟨2*A,by positivity,?_⟩
  intro N h hn hh ht hu
  let F := xaConv xaE xaE
  let G := xaConv xaZ xaE
  have hF (n : ℕ) : F (n+1)-F n = G (n+1) :=
    (xaStep xaE n).trans (xaSym _ _ _)
  have hG (n : ℕ) : G (n+1)-G n = aaV aaZ (n+1) :=
    (xaStep xaZ n).trans (xaR _)
  have he (i : ℕ) (hi : i ∈ range h) :
      (∑ j ∈ range h, aaV aaZ (N-i-j)) = G (N-i)-G (N-h-i) := by
    have := mem_range.mp hi
    rw [xaTel G _ hG _ h (by omega),show N-i-h = N-h-i by omega]
  rw [xaLayer,sum_congr rfl he,sum_sub_distrib,xaTel F G hF _ h (by omega),
    xaTel F G hF _ h (by omega),abs_div,abs_of_pos (by positivity : (0:ℝ)<2*h),
    div_le_iff₀ (by positivity : (0:ℝ)<2*h)]
  have hB (j : ℕ) (hj : j ≤ N) : |F j| ≤ A*(N:ℝ)^2 :=
    (xaCS xaE j N hj).trans (hA N (by omega))
  have hv : 0 < aaU N := by linarith [aaUL hn,aaAux hn]
  have H := mul_le_mul_of_nonneg_left ((div_lt_iff₀ hv).mp hu).le
    (show 0 ≤ 4*A*N by positivity)
  exact abs_le.mpr (by
    have h1 := abs_le.mp (hB N le_rfl)
    have h2 := abs_le.mp (hB (N-h) (by omega))
    have h3 := abs_le.mp (hB (N-h-h) (by omega))
    constructor <;> linarith)

private def xaDis : Prop := ∃ C : ℝ, 0 < C ∧ ∀ a H : ℕ, 0 < H →
  |(∑ n ∈ Ioc a (a+H), aaS n) - (H:ℝ)| ≤ C * Real.log (2*((a:ℝ)+(H:ℝ)))

private def xaT (n h : ℕ) := ∑ j ∈ range h, (aaS (n-j)-1)
private lemma xaWt (n h : ℕ) (hh : h ≤ n) :
    (∑ j ∈ range h, (((n-j:ℕ):ℝ)-1)*(aaS (n-j)-1)) =
    ((n:ℝ)-h)*xaT n h + ∑ j ∈ range h, xaT n j := by
  induction h with
  | zero => simp [xaT]
  | succ h ih =>
    rw [sum_range_succ,ih (by omega),sum_range_succ]
    have he : xaT n (h+1) = xaT n h + (aaS (n-h)-1) := sum_range_succ _ _
    rw [he,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
    ring
private lemma xaDisBd (hd : xaDis) :
    ∃ A : ℝ, 0 < A ∧ ∀ N h : ℕ, 100 ≤ N → 0 < h → 2*h ≤ N →
      |aaL (aaV aaZ) N h-aaL aaD N h| ≤ A*N*Real.log N := by
  obtain ⟨C,hc,H⟩ := hd
  refine ⟨C,hc,?_⟩
  intro N h hn hh ht
  have hl := aaAux hn
  let B := 2*C*Real.log N
  have hb : 0 ≤ B := by unfold B;positivity
  have hi (n j : ℕ) (hj : j ≤ n) (hnn : n ≤ N) : |xaT n j| ≤ B := by
    by_cases hz : j = 0
    · simpa [hz,xaT] using hb
    have he : (∑ i ∈ range j, aaS (n-i)) = ∑ i ∈ Ioc (n-j) (n-j+j), aaS i := by
      refine sum_nbij' (fun i => n-i) (fun i => n-i) ?_ ?_ ?_ ?_ ?_ <;>
        simp only [Set.MapsTo,Set.LeftInvOn,Set.RightInvOn,mem_coe,mem_range,mem_Ioc] <;>
        intros <;> first | omega | rfl | trivial
    rw [xaT,sum_sub_distrib,he,sum_const,card_range,nsmul_eq_mul,mul_one]
    refine (H (n-j) j (by omega)).trans ?_
    rw [Nat.cast_sub hj,sub_add_cancel]
    have hlog := Real.log_le_log (by have : 0 < n := (by omega);positivity :
      (0:ℝ) < 2*n) (show 2*(n:ℝ) ≤ 2*N by gcongr)
    rw [Real.log_mul (by norm_num) (by positivity : (N:ℝ) ≠ 0)] at hlog
    unfold B
    nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hw (n : ℕ) (hm : h ≤ n) (hnn : n ≤ N) :
      |∑ j ∈ range h, (((n-j:ℕ):ℝ)-1)*(aaS (n-j)-1)| ≤ N*B := by
    rw [xaWt _ _ hm]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hm))]
    refine (add_le_add (mul_le_mul_of_nonneg_left (hi n h hm hnn)
      (sub_nonneg.mpr (Nat.cast_le.mpr hm))) ((abs_sum_le_sum_abs _ _).trans
        (sum_le_sum fun j hj => hi n j ((mem_range.mp hj).le.trans hm) hnn))).trans ?_
    rw [sum_const,card_range,nsmul_eq_mul]
    nlinarith [show (n:ℝ) ≤ N by exact_mod_cast hnn]
  rw [xaLayer,xaLayer,← sub_div,← sum_sub_distrib,abs_div,abs_of_pos (by positivity : (0:ℝ)<2*h),
    div_le_iff₀ (by positivity : (0:ℝ)<2*h)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ range h, (N:ℝ)*B := by
      refine sum_le_sum fun i hi => ?_
      have := mem_range.mp hi
      simp only [← sum_sub_distrib,aaD,sub_sub_cancel]
      exact hw (N-i) (by omega) (by omega)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul];unfold B;ring


private def aaIdx (N : ℕ) := (range (N+1)).filter (fun i : ℕ =>
    2*2^i ≤ N ∧ Real.sqrt N/Real.log N < (2:ℝ)^i ∧ (2:ℝ)^i ≤ (N:ℝ)/aaU N)
private def xaL := aaL (aaV aaZ)
private def xaDiff (N h : ℕ) := xaL N h - xaL N (2*h)/2
private lemma xaFour {N i : ℕ} (hn : 100 ≤ N) (hi : i ∈ aaIdx N) : 4*2^i ≤ N := by
  have hL : 3 ≤ Real.log N := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<2^6)
      (show (2:ℝ)^6 ≤ N by norm_num;exact_mod_cast (show 64 ≤ N by omega))
    rw [Real.log_pow] at h
    norm_num at h
    linarith [Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)]
  have hu : 4 ≤ aaU N := by
    have h1 := pow_le_pow_left₀ (by norm_num) hL 3
    nlinarith [aaUSq hn,aaUL hn]
  have h := (le_div_iff₀ (by linarith : 0 < aaU N)).mp (mem_filter.mp hi).2.2.2
  exact_mod_cast (show (4:ℝ)*2^i ≤ N by nlinarith [show (0:ℝ)<2^i by positivity])
private lemma xaOut {N i : ℕ} (hn : 100 ≤ N) (hi : i ∈ aaIdx N) (ho : i+1 ∉ aaIdx N) :
    (N:ℝ)/aaU N < (2:ℝ)^(i+1) := by
  by_contra! h
  apply ho
  have ht := xaFour hn hi
  have hi' : i < 2^i := Nat.lt_two_pow_self
  refine mem_filter.mpr ⟨mem_range.mpr (by omega),by rw [pow_succ];omega,?_,h⟩
  exact (mem_filter.mp hi).2.2.1.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))

private lemma xaShiftUp (N : ℕ) (hn : 100 ≤ N) (K : ℝ)
    (hb : ∀ h : ℕ, 0 < h → 2*h ≤ N → (N:ℝ)/aaU N < h → |xaL N h| ≤ K*N*aaU N) :
    ∑ i ∈ aaIdx N, xaL N (2^(i+1))^2 ≤
      (∑ i ∈ aaIdx N, xaL N (2^i)^2) + K^2*aaBudget N := by
  let s := (aaIdx N).image (fun i => i+1)
  have hi : Set.InjOn (fun i => i+1) (aaIdx N) := by
    intro i hi j hj he
    dsimp at he;omega
  let f (j : ℕ) := xaL N (2^j)^2
  rw [← sum_image (f := f) hi]
  have hbnd (j : ℕ) (hj : j ∈ s \ aaIdx N) : f j ≤ K^2*aaBudget N := by
    obtain ⟨hs,hnj⟩ := mem_sdiff.mp hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
    have he := xaOut hn hi hnj
    have hu := xaFour hn hi
    have ht := pow_le_pow_left₀ (abs_nonneg _) (hb (2^(i+1)) (by positivity)
      (by rw [pow_succ];omega) (by exact_mod_cast he)) 2
    rw [sq_abs,mul_pow,mul_pow,aaUSq hn] at ht
    exact ht.trans_eq (by unfold aaBudget;ring)
  have hcard : (s \ aaIdx N).card ≤ 1 := by
    rw [card_le_one]
    intro j hj k hk
    obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
    obtain ⟨hk,hk'⟩ := mem_sdiff.mp hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hk
    have he := xaOut hn hi hj'
    have hg := xaOut hn hl hk'
    have hc : l < i+1 := lt_of_not_ge fun hh =>
      (not_le.mpr he) ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hh).trans (mem_filter.mp hl).2.2.2)
    have hd : i < l+1 := lt_of_not_ge fun hh =>
      (not_le.mpr hg) ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hh).trans (mem_filter.mp hi).2.2.2)
    omega
  have hle : 0 ≤ K^2*aaBudget N := by have := aaAux hn;unfold aaBudget; positivity
  calc
    _ ≤ ∑ i ∈ (s \ aaIdx N) ∪ aaIdx N, f i := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => sq_nonneg _)
      intro i hi
      by_cases h : i ∈ aaIdx N
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,h⟩)
    _ ≤ _ := by
      rw [sum_union sdiff_disjoint,add_comm]
      apply add_le_add_right
      refine (sum_le_sum hbnd).trans ?_
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_of_le_one_left hle (by exact_mod_cast hcard)

private lemma aaCard (N : ℕ) (hn : 100 ≤ N) :
    ((aaIdx N).card:ℝ) ≤ 3*Real.log N := by
  have hl := aaAux hn
  have hsub : aaIdx N ⊆ range (⌊2*Real.log N⌋₊+1) := by
    intro i hi
    have h := (mem_filter.mp hi).2.1
    rw [mem_range,Nat.lt_succ_iff]
    apply Nat.le_floor
    have hm : (2:ℝ)^i ≤ N := by exact_mod_cast (show 2^i ≤ N by omega)
    have hu := Real.log_le_log (by positivity) hm
    rw [Real.log_pow] at hu
    have hb := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
    nlinarith [Nat.cast_nonneg (α := ℝ) i]
  have h := card_le_card hsub
  rw [card_range] at h
  refine (Nat.cast_le.mpr h).trans ?_
  push_cast;linarith [Nat.floor_le (show 0 ≤ 2*Real.log N by linarith)]


private def aaGood (F : ℕ → ℕ → ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 100 ≤ N →
   ∑ i ∈ aaIdx N, F N (2^i)^2 ≤ C*aaBudget N

private lemma aaClose (F G : ℕ → ℕ → ℝ) {A : ℝ} (ha : 0 < A)
    (h : ∀ N i : ℕ, 100 ≤ N → i ∈ aaIdx N →
      |F N (2^i)-G N (2^i)| ≤ A*N*Real.log N) :
    aaGood F → aaGood G := by
  rintro ⟨C,hc,hF⟩
  refine ⟨2*C+6*A^2,by positivity,?_⟩
  intro N hn
  calc
    _ ≤ ∑ i ∈ aaIdx N, (2*F N (2^i)^2 + 2*(A*N*Real.log N)^2) := by
      refine sum_le_sum fun i hi => ?_
      have he := pow_le_pow_left₀ (abs_nonneg _) (h N i hn hi) 2
      rw [sq_abs] at he
      nlinarith [sq_nonneg (2*F N (2^i)-G N (2^i))]
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
      exact (add_le_add (mul_le_mul_of_nonneg_left (hF N hn) (by norm_num : (0:ℝ) ≤ 2))
        (mul_le_mul_of_nonneg_right (aaCard N hn) (by positivity :
          0 ≤ 2*(A*N*Real.log N)^2))).trans_eq (by unfold aaBudget;ring)
private lemma xaCompare (ms : xaMS) : aaGood xaL ↔ aaGood xaDiff := by
  obtain ⟨K,hk,hK⟩ := xaLong ms
  have hp (N : ℕ) (_hn : 100 ≤ N) (i : ℕ) (_hi : i ∈ aaIdx N) :
      xaDiff N (2^i) = xaL N (2^i) - 1/2*xaL N (2^(i+1)) := by
    rw [xaDiff,pow_succ'];ring
  constructor
  · rintro ⟨C,hc,h⟩
    refine ⟨3*C+K^2,by positivity,?_⟩
    intro N hn
    have hs := xaShiftUp N hn K (hK N · hn)
    have hv := h N hn
    have hl := aaAux hn
    have hb : 0 ≤ K^2*aaBudget N := by unfold aaBudget;positivity
    have he : 0 ≤ C*aaBudget N := by unfold aaBudget;positivity
    calc
      _ ≤ ∑ i ∈ aaIdx N, (2*xaL N (2^i)^2 + 1/2*xaL N (2^(i+1))^2) := by
        refine sum_le_sum fun i hi => ?_
        rw [hp N hn i hi]
        nlinarith [sq_nonneg (xaL N (2^i)+1/2*xaL N (2^(i+1)))]
      _ ≤ _ := by
        rw [sum_add_distrib,← mul_sum,← mul_sum]
        linarith
  · rintro ⟨C,hc,h⟩
    refine ⟨4*C+K^2,by positivity,?_⟩
    intro N hn
    have hs := xaShiftUp N hn K (hK N · hn)
    have hv := h N hn
    have he : (∑ i ∈ aaIdx N, xaL N (2^i)^2) ≤
        ∑ i ∈ aaIdx N, (2*xaDiff N (2^i)^2 + 1/2*xaL N (2^(i+1))^2) := by
      refine sum_le_sum fun i hi => ?_
      rw [hp N hn i hi]
      nlinarith [sq_nonneg (xaL N (2^i)-xaL N (2^(i+1)))]
    rw [sum_add_distrib,← mul_sum,← mul_sum] at he
    linarith


private lemma xaEquiv (ms : xaMS) (hd : xaDis) :
    aaGood (aaL aaD) ↔ aaGood xaDiff := by
  obtain ⟨A,ha,h⟩ := xaDisBd hd
  have he (N i : ℕ) (hn : 100 ≤ N) (hi : i ∈ aaIdx N) :=
    h N (2^i) hn (by positivity) (mem_filter.mp hi).2.1
  refine Iff.trans ⟨aaClose _ _ ha ?_,aaClose _ _ ha he⟩ (xaCompare ms)
  intro N i hn hi
  rw [abs_sub_comm]
  exact he N i hn hi
open scoped ComplexConjugate

private def nnI := Set.Icc (-(1/2:ℝ)) (1/2)
private def nnE (n : ℕ) (x : ℝ) := Complex.exp (Complex.I * ((2*Real.pi*(n:ℝ)*x:ℝ):ℂ))
private def nnZ (s : Finset ℕ) (f : ℕ → ℂ) (x : ℝ) := ∑ n ∈ s, f n * nnE n x
private def nnK (h : ℕ) (x : ℝ) := ∑ j ∈ range h, nnE j x

private lemma nnEc (n : ℕ) : Continuous (nnE n) := by unfold nnE; fun_prop
private lemma nnZc (s : Finset ℕ) (f : ℕ → ℂ) : Continuous (nnZ s f) :=
  continuous_finsetSum _ fun n _ => continuous_const.mul (nnEc n)
private lemma nnKc (h : ℕ) : Continuous (nnK h) :=
  continuous_finsetSum _ fun n _ => nnEc n
private lemma nnEn (n : ℕ) (x : ℝ) : ‖nnE n x‖ = 1 := by simp [nnE,Complex.norm_exp]
private lemma nnEa (i j : ℕ) (x : ℝ) : nnE (i+j) x = nnE i x * nnE j x := by
  unfold nnE
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma nnOrtho (n m : ℕ) :
    (∫ x in nnI, nnE n x * conj (nnE m x)) = if n = m then (1:ℂ) else 0 := by
  by_cases he : n = m
  · subst m
    simp [Complex.mul_conj,Complex.normSq_eq_norm_sq,nnEn,nnI]
    norm_num
  rw [ite_eq_right he]
  let c := ((n:ℂ)-(m:ℂ)) * (2 * (Real.pi:ℂ) * Complex.I)
  have hc : c ≠ 0 := by
    unfold c
    exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast he))
      (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
  have hc' : Complex.exp c = 1 := by
    simpa [c] using Complex.exp_int_mul_two_pi_mul_I ((n:ℤ)-m)
  have eq : (fun x => nnE n x * conj (nnE m x)) = fun x : ℝ => Complex.exp (c*x) := by
    funext x
    unfold nnE c
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul,Complex.conj_I,Complex.conj_ofReal]
    push_cast
    ring
  unfold nnI
  rw [eq,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : -(1/2:ℝ) ≤ 1/2),
    integral_exp_mul_complex hc]
  rw [show c * ((1/2:ℝ):ℂ) = c * ((-(1/2:ℝ)):ℂ) + c by push_cast; ring,Complex.exp_add,hc']
  simp

private lemma nnIntSum {s : Finset ℕ} {F : ℕ → ℝ → ℂ} (h : ∀ n, Continuous (F n)) :
    (∫ x in nnI, ∑ n ∈ s, F n x) = ∑ n ∈ s, ∫ x in nnI, F n x :=
  integral_finsetSum s fun n _ => (h n).continuousOn.integrableOn_Icc


private def xaZZ (N : ℕ) := nnZ (Icc 1 N) (fun n => (aaZ n:ℂ))
private def xaNeg (N : ℕ) (x : ℝ) := Complex.exp (Complex.I * ((-2*Real.pi*(N:ℝ)*x:ℝ):ℂ))
private lemma xaNegE (N : ℕ) (x : ℝ) : xaNeg N x = conj (nnE N x) := by
  unfold xaNeg nnE
  rw [← Complex.exp_conj];simp only [map_mul,Complex.conj_I,Complex.conj_ofReal];push_cast;ring_nf
private lemma xaZZc (N : ℕ) : Continuous (xaZZ N) := nnZc _ _
private lemma xaNegC (N : ℕ) : Continuous (xaNeg N) := by unfold xaNeg;fun_prop
private lemma xaCoeff (N r : ℕ) (hr : r ≤ N) :
    (∫ x in nnI, xaZZ N x ^ 2 * xaNeg N x * nnE r x) = (aaV aaZ (N-r):ℂ) := by
  let s := Icc 1 N
  let f (n m : ℕ) := (aaZ n:ℂ)*aaZ m
  let H (n m : ℕ) (x : ℝ) := f n m*(nnE (n+m+r) x * conj (nnE N x))
  have hc (n m : ℕ) : Continuous (H n m) :=
    continuous_const.mul ((nnEc _).mul (nnEc _).star)
  have he (x : ℝ) : xaZZ N x ^ 2 * xaNeg N x * nnE r x =
      ∑ n ∈ s, ∑ m ∈ s, H n m x := by
    unfold xaZZ nnZ
    rw [sq,sum_mul,sum_mul,sum_mul]
    refine sum_congr rfl fun n _ => ?_
    rw [mul_sum,sum_mul,sum_mul]
    refine sum_congr rfl fun m _ => ?_
    unfold H f
    rw [nnEa,nnEa,xaNegE];ring
  simp_rw [he]
  rw [nnIntSum (F:=fun n x => ∑ m ∈ s, H n m x)
    (fun n => continuous_finsetSum _ fun m _ => hc n m)]
  simp_rw [fun n => nnIntSum (s:=s) (hc n)]
  simp only [H,integral_const_mul,nnOrtho,mul_ite,mul_one,mul_zero]
  rw [← sum_product',← sum_filter,aaV,Complex.ofReal_sum]
  refine sum_nbij' Prod.fst (fun i => (i,N-r-i)) ?_ ?_ ?_ ?_ ?_
  · simp only [s,mem_filter,mem_product,mem_Icc,mem_Ico,Prod.forall];intros;omega
  · simp only [s,mem_filter,mem_product,mem_Icc,mem_Ico];intros;omega
  · rintro ⟨i,j⟩ hij
    simp only [s,mem_filter,mem_product,mem_Icc] at hij
    exact Prod.ext rfl (by dsimp;omega)
  · intros;rfl
  · rintro ⟨i,j⟩ hij
    simp only [s,mem_filter,mem_product,mem_Icc] at hij
    simp only [f,Complex.ofReal_mul,show N-r-i = j by omega]

private lemma xaFourier (N h : ℕ) (ht : 2*h ≤ N) :
    (∫ x in nnI, xaZZ N x ^ 2 * xaNeg N x * (nnK h x)^2/(2*(h:ℂ))) =
      (aaL (aaV aaZ) N h:ℂ) := by
  let H (i j : ℕ) (x : ℝ) := xaZZ N x ^ 2 * xaNeg N x * nnE (i+j) x
  have hc (i j : ℕ) : Continuous (H i j) :=
    (((xaZZc N).pow 2).mul (xaNegC N)).mul (nnEc _)
  have he (x : ℝ) : xaZZ N x ^ 2 * xaNeg N x * (nnK h x)^2 =
      ∑ i ∈ range h, ∑ j ∈ range h, H i j x := by
    unfold nnK
    rw [sq (∑ j ∈ range h, nnE j x),sum_mul,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum,mul_sum]
    exact sum_congr rfl fun j _ => by unfold H;rw [nnEa]
  simp_rw [he]
  rw [integral_div,nnIntSum (F:=fun i x => ∑ j ∈ range h, H i j x)
    (fun i => continuous_finsetSum _ fun j _ => hc i j),xaLayer]
  push_cast
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [nnIntSum (hc i)]
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.mp hi
  have := mem_range.mp hj
  rw [Nat.sub_sub]
  exact xaCoeff _ _ (by omega)

private def xaK (N h : ℕ) (x : ℝ) := xaNeg N x *
  ((nnK h x)^2/(2*(h:ℂ)) - (nnK (2*h) x)^2/(8*(h:ℂ)))
private def xaFun (N h : ℕ) (x : ℝ) := (xaZZ N x)^2 * xaK N h x
private lemma xaFc (N h : ℕ) : Continuous (xaFun N h) :=
  ((xaZZc N).pow 2).mul ((xaNegC N).mul ((((nnKc h).pow 2).div_const _).sub
    (((nnKc (2*h)).pow 2).div_const _)))
private lemma xaFull (N h : ℕ) (ht : 4*h ≤ N) :
    (∫ x in nnI, xaFun N h x) = (xaDiff N h:ℂ) := by
  let U (m : ℕ) (x : ℝ) := xaZZ N x ^ 2 * xaNeg N x * (nnK m x)^2/(2*(m:ℂ))
  have hc (m : ℕ) : Continuous (U m) :=
    ((((xaZZc N).pow 2).mul (xaNegC N)).mul ((nnKc m).pow 2)).div_const _
  have he (x : ℝ) : xaFun N h x = U h x - U (2*h) x/2 := by
    unfold xaFun xaK U
    push_cast
    by_cases hh : (h:ℂ) = 0
    · simp [hh]
    field_simp;ring
  simp_rw [he]
  have hi (m : ℕ) : IntegrableOn (U m) nnI volume := (hc m).continuousOn.integrableOn_Icc
  rw [integral_sub (hi h) ((hi (2*h)).div_const 2),integral_div (2:ℂ) (U (2*h))]
  unfold U xaDiff xaL
  rw [xaFourier N h (by omega),xaFourier N (2*h) (by omega)]
  push_cast <;> rfl

private lemma xaKSmall (N h : ℕ) (hh : 0 < h) (x : ℝ) :
    ‖xaK N h x‖ ≤ 4*(h:ℝ)^2*|x| := by
  have ha : ‖nnK h x‖ ≤ h := by
    refine (norm_sum_le _ _).trans ?_
    simp [nnEn]
  have he : nnK (2*h) x = nnK h x * (1+nnE h x) := by
    unfold nnK
    rw [two_mul,sum_range_add,mul_add,mul_one,sum_mul]
    exact congrArg _ (sum_congr rfl fun i _ => by rw [add_comm,nnEa])
  have hw : ‖nnE h x - 1‖ ≤ 8*h*|x| := by
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi*(h:ℝ))]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith [Real.pi_le_four]) (by positivity)) (abs_nonneg _)
  have hw' : ‖(3:ℂ)+nnE h x‖ ≤ 4 := by
    refine (norm_add_le _ _).trans ?_
    rw [nnEn];norm_num
  have heq : xaK N h x = -xaNeg N x * (nnK h x)^2 * (nnE h x-1)*(3+nnE h x)/(8*(h:ℂ)) := by
    rw [xaK,he]
    field_simp;ring
  rw [heq,norm_div,norm_mul,norm_mul,norm_mul,norm_neg,xaNegE,RCLike.norm_conj,nnEn,
    one_mul,norm_pow,norm_mul,Complex.norm_natCast]
  norm_num
  refine (div_le_div_of_nonneg_right (mul_le_mul
    (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ha 2) hw (norm_nonneg _) (by positivity))
    hw' (norm_nonneg _) (by positivity)) (by positivity)).trans ?_
  apply le_of_eq
  field_simp
  <;> ring


private lemma xaAbel (N : ℕ) (x : ℝ) :
    xaZZ N x = (xaE N:ℂ)*nnE N x +
      (∑ i ∈ range N, (xaE i:ℂ)*nnE i x)*(1-nnE 1 x) := by
  induction N with
  | zero => simp [xaZZ,nnZ,xaE]
  | succ N ih =>
    have he : Icc 1 (N+1) = insert (N+1) (Icc 1 N) := by
      ext;simp only [mem_Icc,mem_insert];omega
    have h1 : xaZZ (N+1) x = (aaZ (N+1):ℂ)*nnE (N+1) x + xaZZ N x := by
      simp [xaZZ,nnZ,he]
    have h2 : xaE (N+1) = aaZ (N+1) + xaE N := by simp [xaE,he]
    rw [h1,h2,ih,sum_range_succ,nnEa,Complex.ofReal_add]
    ring

private lemma xaZSmall (ms : xaMS) (H : aaRh) (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 100 ≤ N → ∀ x : ℝ, |x| ≤ 1/N →
      ‖xaZZ N x‖ ≤ C*Real.sqrt N*Real.log N^2 := by
  obtain ⟨A,ha,hA⟩ := ms
  refine ⟨1+8*Real.sqrt A,by positivity,?_⟩
  intro N hn x hx
  have h0 : (0:ℝ) < N := by positivity
  have hl := aaAux hn
  have hr : ∀ s : ℂ, 1/2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
    intro s hs ht he
    have hz : ¬∃ n : ℕ, s = -2 * (n+1) := by
      rintro ⟨n,rfl⟩
      norm_num at hs
      linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    exact hs.ne (rh s he hz ht).symm
  have hN : |xaE N| ≤ Real.sqrt N * Real.log N^2 := by
    have h1 := H hr N (by linarith [show (100:ℝ) ≤ N by exact_mod_cast hn])
    rw [Nat.floor_natCast] at h1
    simp only [xaE,aaZ,sum_sub_distrib,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,mul_one]
    exact h1.trans (div_le_self (by positivity) (by linarith [Real.pi_gt_three]))
  have hb : ‖∑ i ∈ range N, (xaE i:ℂ)*nnE i x‖ ≤ Real.sqrt A*Real.sqrt N*N := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul,nnEn,mul_one,Complex.norm_real,Real.norm_eq_abs]
    apply le_of_sq_le_sq _ (by positivity)
    have h := sum_mul_sq_le_sq_mul_sq (range N) (fun _ => (1:ℝ)) (fun i => |xaE i|)
    simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one,sq_abs] at h
    rw [mul_pow,mul_pow,Real.sq_sqrt ha.le,Real.sq_sqrt h0.le]
    refine h.trans ?_
    have hm : (∑ i ∈ range N, xaE i ^ 2) ≤ A*(N:ℝ)^2 :=
      (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ _))
        (fun i _ _ => sq_nonneg _)).trans (hA N (by omega))
    exact (mul_le_mul_of_nonneg_left hm h0.le).trans_eq (by ring)
  have hp : ‖1-nnE 1 x‖ ≤ 8/N := by
    rw [norm_sub_rev]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi*(↑(1:ℕ):ℝ))]
    push_cast
    exact (mul_le_mul (by linarith [Real.pi_le_four] : 2*Real.pi*1 ≤ 8) hx (abs_nonneg _)
      (by norm_num)).trans_eq (by ring)
  rw [xaAbel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,nnEn,mul_one,Complex.norm_real,Real.norm_eq_abs]
  refine (add_le_add hN (mul_le_mul hb hp (norm_nonneg _) (by positivity))).trans ?_
  rw [show Real.sqrt A*Real.sqrt N*N*(8/N) = 8*Real.sqrt A*Real.sqrt N by field_simp]
  nlinarith only [mul_le_mul_of_nonneg_left (one_le_pow₀ hl (n:=2))
    (show 0 ≤ 8*Real.sqrt A*Real.sqrt N by positivity)]

private def xaBall (j : ℕ) := Set.Icc (-(1/(2:ℝ)^j)) (1/(2:ℝ)^j)
private def xaShell (j : ℕ) := {x : ℝ | 1/(2:ℝ)^(j+1) < |x| ∧ |x| ≤ 1/(2:ℝ)^j}
private lemma xaSplit (f : ℝ → ℂ) (hf : Continuous f) (J : ℕ) :
    (∫ x in nnI, f x) = (∫ x in xaBall (J+1), f x) +
      ∑ j ∈ Icc 1 J, ∫ x in xaShell j, f x := by
  induction J with
  | zero => simp [nnI,xaBall]
  | succ J ih =>
    let j := J+1
    have he : xaBall j = xaBall (j+1) ∪ xaShell j := by
      have ht : 1/(2:ℝ)^(j+1) ≤ 1/2^j :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
      ext x
      simp only [xaBall,Set.mem_Icc,← abs_le,xaShell,Set.mem_union,Set.mem_ofPred]
      constructor
      · intro h
        exact or_iff_not_imp_left.mpr (fun h' => ⟨lt_of_not_ge h',h⟩)
      · exact fun h => h.elim (fun h => h.trans ht) And.right
    have hd : Disjoint (xaBall (j+1)) (xaShell j) :=
      Set.disjoint_left.mpr fun _ hx hy => (not_lt.mpr (abs_le.mpr hx)) hy.1
    have hm : MeasurableSet (xaShell j) :=
      (measurableSet_lt measurable_const (continuous_abs.measurable)).inter
        (measurableSet_le (continuous_abs.measurable) measurable_const)
    have hi : IntegrableOn f (xaShell j) volume := by
      have hb : IntegrableOn f (xaBall j) volume := hf.continuousOn.integrableOn_Icc
      exact hb.mono_set (he.symm ▸ Set.subset_union_right)
    have hs : Icc 1 (J+1) = insert (J+1) (Icc 1 J) := by
      ext;simp only [mem_Icc,mem_insert];omega
    rw [ih,hs,sum_insert (by simp),← add_assoc]
    congr 1
    change (∫ x in xaBall j, f x) = _
    rw [he,setIntegral_union hd hm (show IntegrableOn f (xaBall (j+1)) volume from
      hf.continuousOn.integrableOn_Icc) hi]

private lemma xaIdxJ {N : ℕ} (hn : 100 ≤ N) :
    Icc 1 (Nat.log 2 N) = (Icc 1 N).filter (fun j => 2^j ≤ N) := by
  ext j
  simp only [mem_filter,mem_Icc,← Nat.le_log_iff_pow_le (by norm_num : 1 < 2)
    (show N ≠ 0 by omega)]
  have := Nat.log_le_self 2 N
  omega


private lemma xaMiddle (ms : xaMS) (H : aaRh) (rh : RiemannHypothesis) :
    ∃ A : ℝ, 0 < A ∧ ∀ N i : ℕ, 100 ≤ N → i ∈ aaIdx N →
      ‖∫ x in xaBall (Nat.log 2 N+1), xaFun N (2^i) x‖ ≤ A*N*Real.log N := by
  obtain ⟨C,hc,hC⟩ := xaZSmall ms H rh
  refine ⟨8*C^2,by positivity,?_⟩
  intro N i hn hi
  let h := 2^i
  let r := 1/(2:ℝ)^(Nat.log 2 N+1)
  have hr : r ≤ 1/N := one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N).le)
  have hr0 : 0 < r := by unfold r;positivity
  have hl := aaAux hn
  have h0 : (0:ℝ) < N := by positivity
  have hu : 0 < aaU N := by linarith [aaUL hn]
  have ht : (h:ℝ)*aaU N ≤ N := (le_div_iff₀ hu).mp (by
    simpa [h] using (mem_filter.mp hi).2.2.2)
  have hp := pow_le_pow_left₀ (by positivity) ht 2
  rw [mul_pow,aaUSq hn] at hp
  have hb (x : ℝ) (hx : x ∈ Set.Icc (-r) r) :
      ‖xaFun N h x‖ ≤ 4*C^2*(N:ℝ)^2*Real.log N := by
    have hx' := (abs_le.mpr hx).trans hr
    rw [xaFun,norm_mul,norm_pow]
    refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hC N hn x hx') 2)
      ((xaKSmall N h (by unfold h;positivity) x).trans
        (mul_le_mul_of_nonneg_left hx' (by positivity))) (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_pow,mul_pow,Real.sq_sqrt h0.le]
    refine le_trans (b := (4*C^2*Real.log N)*((h:ℝ)^2*Real.log N^3)) ?_
      ((mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq (by ring))
    apply le_of_eq;field_simp
    <;> ring
  refine (norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top hb).trans ?_
  rw [Real.volume_real_Icc,max_eq_left (by linarith)]
  refine (mul_le_mul_of_nonneg_left (show r - -r ≤ 2/N by rw [show (2:ℝ)/N = 2*(1/N) by ring];linarith) (by positivity)).trans ?_
  apply le_of_eq
  field_simp
  <;> ring

private lemma xaTri {h : ℝ} (hh : 0 < h) (F : Finset ℕ) (s : Finset ℤ)
    (f : ℤ → ℕ → ℝ) (w : ℤ → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hf : ∀ i ∈ s, h * (∑ u ∈ F, (f i u)^2) ≤ (w i)^2) :
    h*(∑ u ∈ F, (∑ i ∈ s, f i u)^2) ≤ (∑ i ∈ s, w i)^2 := by
  have h1 (i : ℤ) (hi : i ∈ s) (j : ℤ) (hj : j ∈ s) :
      h*(∑ u ∈ F, f i u * f j u) ≤ w i * w j := by
    apply le_of_sq_le_sq _ (mul_nonneg (hw i hi) (hw j hj))
    rw [mul_pow,mul_pow]
    refine (mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq F (f i) (f j)) (sq_nonneg h)).trans ?_
    rw [sq h,mul_mul_mul_comm]
    exact mul_le_mul (hf i hi) (hf j hj) (by positivity) (sq_nonneg _)
  have he : (∑ u ∈ F, (∑ i ∈ s, f i u)^2) =
      ∑ i ∈ s, ∑ j ∈ s, ∑ u ∈ F, f i u * f j u := by
    simp_rw [sq,sum_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  rw [he,sq,sum_mul,mul_sum]
  exact sum_le_sum fun i hi => by rw [mul_sum,mul_sum];exact sum_le_sum (h1 i hi)


private def xaRow (g : ℕ → ℕ → ℂ) (N i : ℕ) (k : ℤ) :=
    ∑ j ∈ (Icc 1 N).filter (fun j : ℕ => 2^j ≤ N ∧ (j:ℤ) = (i:ℤ)+k), g i j
private lemma xaRowEq (g : ℕ → ℕ → ℂ) (N i : ℕ) (hn : 100 ≤ N) (hi : i ∈ aaIdx N) :
    (∑ j ∈ Icc 1 (Nat.log 2 N), g i j) =
      ∑ k ∈ Icc (-(N:ℤ)) (N:ℤ), xaRow g N i k := by
  have hi' := mem_range.mp (mem_filter.mp hi).1
  rw [xaIdxJ hn]
  unfold xaRow
  simp_rw [sum_filter]
  rw [sum_comm (s:=Icc (-(N:ℤ)) (N:ℤ))]
  refine sum_congr rfl fun j hj => ?_
  have := mem_Icc.mp hj
  rw [sum_eq_single_of_mem ((j:ℤ)-i) (mem_Icc.mpr (by omega)) (by
    intro k _ hk
    exact if_neg (by omega))]
  simp
private lemma xaRows (g : ℕ → ℕ → ℂ) (N : ℕ) (hn : 100 ≤ N)
    (b : ℤ → ℝ) (hb : ∀ k, 0 ≤ b k) (hs : Summable (fun k => Real.sqrt (b k)))
    (hf : ∀ k : ℤ, (∑ i ∈ aaIdx N, ‖xaRow g N i k‖^2) ≤ b k * aaBudget N) :
    (∑ i ∈ aaIdx N, ‖∑ j ∈ Icc 1 (Nat.log 2 N), g i j‖^2) ≤
      (∑' k : ℤ, Real.sqrt (b k))^2*aaBudget N := by
  let s := Icc (-(N:ℤ)) (N:ℤ)
  let w (k : ℤ) := Real.sqrt (b k)*Real.sqrt (aaBudget N)
  have hl := aaAux hn
  have hp : 0 ≤ aaBudget N := by unfold aaBudget;positivity
  have ht := xaTri (by norm_num : (0:ℝ)<1) (aaIdx N) s (fun k i => ‖xaRow g N i k‖)
    w (fun _ _ => by unfold w;positivity) (fun k _ => by
      unfold w
      rw [one_mul,mul_pow,Real.sq_sqrt (hb k),Real.sq_sqrt hp]
      exact hf k)
  rw [one_mul] at ht
  refine le_trans ?_ (ht.trans ?_)
  · refine sum_le_sum fun i hi => ?_
    rw [xaRowEq g N i hn hi]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
  unfold w
  rw [← sum_mul,mul_pow,Real.sq_sqrt hp]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (hs.sum_le_tsum s (fun _ _ => Real.sqrt_nonneg _)) 2) hp


private def xaG (N i j : ℕ) := ∫ x in xaShell j, xaFun N (2^i) x
private lemma xaImp (ms : xaMS) (H : aaRh) (rh : RiemannHypothesis)
    (b : ℤ → ℝ) (hb : ∀ k, 0 ≤ b k) (hs : Summable (fun k => Real.sqrt (b k)))
    (hf : ∀ N : ℕ, ∀ k : ℤ, 100 ≤ N →
      (∑ i ∈ aaIdx N, ‖xaRow (xaG N) N i k‖^2) ≤ b k * aaBudget N) : aaGood xaDiff := by
  obtain ⟨A,ha,hA⟩ := xaMiddle ms H rh
  let f (N h : ℕ) := (∑ j ∈ Icc 1 (Nat.log 2 N), ∫ x in xaShell j, xaFun N h x).re
  refine aaClose f xaDiff ha ?_ ?_
  · intro N i hn hi
    have he := xaSplit _ (xaFc N (2^i)) (Nat.log 2 N)
    rw [xaFull N _ (xaFour hn hi)] at he
    have he' := congrArg Complex.re he
    rw [Complex.ofReal_re,Complex.add_re] at he'
    unfold f
    rw [he',show ∀ a b : ℝ, b-(a+b) = -a by intros;ring,abs_neg]
    exact (Complex.abs_re_le_norm _).trans (hA N i hn hi)
  · refine ⟨(∑' k : ℤ, Real.sqrt (b k))^2+1,by positivity,?_⟩
    intro N hn
    have hl := aaAux hn
    refine le_trans ?_ ((xaRows (xaG N) N hn b hb hs (fun k => hf N k hn)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by unfold aaBudget;positivity)))
    refine sum_le_sum fun i hi => ?_
    exact (sq_abs (f N (2^i))).symm.le.trans
      (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2)


/-
SPDX-License-Identifier: Apache-2.0
Copyright lixiang90 and contributors.
Upstream project AnalyticNumberTheory by lixiang90 (GitHub).
Adapted finite kernel and explicit formula estimates from ZeroFrequencyMean
and ChebyshevMeanSquare (ee0c5f6412e1e6b564f60fda355415ff90173ee3).
The translated unit interval bound above avoids a logarithmic loss.
-/
section
open LixiangAnalyticNumberTheory.AnalyticTools LixiangAnalyticNumberTheory.RiemannZeta
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical
private theorem xaKernelBound :
    ∃ C > 0, ∀ (S : Finset ℂ), (∀ z ∈ S,z ∈ CriticalStripZeros) → ∀ t : ℝ,
      (∑ z ∈ S, (zeroMultiplicity z:ℝ)/(1+(t-z.im)^2)) ≤ C*Real.log (|t|+2) := by
  obtain ⟨C,hC,HC⟩ := tsum_criticalStripZeros_inv_one_add_sq_le
  refine ⟨C,hC,?_⟩
  intro S hS t
  let Z := S.subtype (· ∈ CriticalStripZeros)
  have he : (∑ z ∈ Z, (zeroMultiplicity (z:ℂ):ℝ)/(1+(t-(z:ℂ).im)^2)) =
      ∑ z ∈ S,(zeroMultiplicity z:ℝ)/(1+(t-z.im)^2) := Finset.sum_subtype_of_mem (fun z : ℂ => (zeroMultiplicity z:ℝ)/(1+(t-z.im)^2)) hS
  rw [←he]
  apply ((summable_criticalStripZeros_inv_one_add_sq t).sum_le_tsum Z
    (fun z _ => div_nonneg (Nat.cast_nonneg _) (by positivity))).trans (HC t)


private lemma xaGetKernel : xaKernel := by
  obtain ⟨K,hK,h⟩ := frequencyPolynomial_mean_square_kernel
  refine ⟨K,hK,fun S c => ?_⟩
  have h1 := h S c Complex.im (le_refl (1:ℝ))
  rw [mul_one] at h1
  exact h1

private lemma xaGetExt (rh : RiemannHypothesis) : xaExt := by
  have hRH := riemannHypothesisProp_iff_mathlib.mpr rh
  obtain ⟨K,hK,herr⟩ := sharp_explicit_formula_high_truncation
  obtain ⟨a,ha⟩ := eventually_atTop.mp herr
  obtain ⟨B,hB,HB⟩ := log_weighted_zero_square_bound
  obtain ⟨C,hC,HC⟩ := xaKernelBound
  let A := max 1 a
  have hA : 1 ≤ A := le_max_left ..
  refine ⟨K,B,C,A,hK,hB,hC,hA,?_⟩
  intro X _hX
  let T := X^8
  let S := nontrivialZerosUpTo T
  have hS (z : ℂ) (hz : z ∈ S) : z ∈ CriticalStripZeros := by
    obtain ⟨h,h₀,h₁,_⟩ := mem_nontrivialZerosUpTo.mp hz
    exact mem_criticalStripZeros.mpr ⟨h,h₀,h₁⟩
  refine ⟨S,zeroMultiplicity,HB S hS,HC S hS,?_⟩
  intro x hx
  have hx₀ := (zero_lt_one.trans_le hA).trans_le hx.1
  have herr := ha x ((le_max_right ..).trans hx.1) (T := T) (pow_le_pow_left₀ hx₀.le hx.2 8)
  have hn := norm_sub_le (((Chebyshev.psi x:ℂ)-x)+sharpZetaZeroSum x T) (sharpZetaZeroSum x T)
  rw [add_sub_cancel_right,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hn
  apply hn.trans (add_le_add (by simpa only [Complex.ofReal_sub] using herr) _)
  rw [sharpZetaZeroSum_eq_frequencyPolynomial_of_rh hRH hx₀,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg x)]
  <;> exact le_rfl
end

private lemma xaGetDis : xaDis := by
  obtain ⟨C,hc,H⟩ := Conjectures.TriangleLogSaving.SZ1.2.2.2.2
  exact ⟨C,hc,fun a h hh => (H a h hh).2.1⟩


set_option maxHeartbeats 1500000 in
theorem Conjectures.TriangleLogSaving.SA5 : (RiemannHypothesis →
let idx : ℕ → ℕ → Finset ℕ := fun N long =>
  let u := (Real.log N)^((3:ℝ)/2)
  let v := Real.sqrt N/Real.log N
  (Finset.range (N+1)).filter (fun i : ℕ =>
    2*2^i ≤ N ∧ (if long = 1 then v < (2:ℝ)^i ∧ (2:ℝ)^i ≤ (N:ℝ)/u
      else u < (2:ℝ)^i ∧ (2:ℝ)^i ≤ v))
let budget : ℕ → ℝ := fun N => (N:ℝ)^2 * Real.log N^3
let C₂ : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p:ℝ)-1)^2 else 1
let W : ℕ → ℝ := fun n => ∏ p ∈ n.primeFactors, if 2 < p then 1 + 1 / ((p:ℝ)-2) else 1
let S : ℕ → ℝ := fun n => if 2 ∣ n then 2*C₂*W n else 0
let z : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n - 1
let layer : (ℕ → ℝ) → ℕ → ℕ → ℝ := fun f N h =>
  ∑ t ∈ Finset.Icc 1 (2*h), (min t (2*h-t) : ℝ)/(2*(h:ℝ)) * f (N+1-t)
let Rz : ℕ → ℝ := fun k => ∑ n ∈ Finset.Ico 1 k, z n*z (k-n)
let L : ℕ → ℕ → ℝ := layer Rz
let D : ℕ → ℕ → ℝ := layer (fun k => Rz k - ((k:ℝ)-1)*(S k - 1))
let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
let Z : ℕ → ℝ → ℂ := fun N x => ∑ n ∈ Finset.Icc 1 N, (z n:ℂ)*e (2*Real.pi*(n:ℝ)*x)
let A : ℕ → ℝ → ℂ := fun h x => ∑ n ∈ Finset.range h, e (2*Real.pi*(n:ℝ)*x)
let K : ℕ → ℕ → ℝ → ℂ := fun N h x => e (-2*Real.pi*(N:ℝ)*x) *
  ((A h x)^2/(2*(h:ℂ)) - (A (2*h) x)^2/(8*(h:ℂ)))
let G : ℕ → ℕ → ℕ → ℂ := fun N i j =>
  ∫ x in {x : ℝ | 1/(2:ℝ)^(j+1) < |x| ∧ |x| ≤ 1/(2:ℝ)^j}, (Z N x)^2*K N (2^i) x
let col : ℕ → ℤ → ℝ := fun N k =>
  ∑ i ∈ idx N 1, ‖∑ j ∈ (Finset.Icc 1 N).filter (fun j : ℕ =>
    2^j ≤ N ∧ (j:ℤ) = (i:ℤ)+k), G N i j‖^2
let P := (∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 100 ≤ N →
  (∑ i ∈ idx N 1, (D N (2^i))^2) ≤ C*budget N)
(P ↔ (∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 100 ≤ N →
  (∑ i ∈ (idx N 1).filter (fun i : ℕ => 4*2^i ≤ N),
    (L N (2^i) - L N (2*2^i)/2)^2) ≤ C*budget N)) ∧
(∀ b : ℤ → ℝ, (∀ k, 0 ≤ b k) → Summable (fun k => Real.sqrt (b k)) →
  (∀ (N : ℕ) (k : ℤ), 100 ≤ N → col N k ≤ b k*budget N) → P)) := by
  intro rh idx budget C₂ W S z layer Rz L D e Z A K G col P
  have ms := xaMean xaGetKernel (xaGetExt rh)
  have h := xaEquiv ms xaGetDis
  constructor
  · change aaGood (aaL aaD) ↔ (∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 100 ≤ N →
      (∑ i ∈ (aaIdx N).filter (fun i : ℕ => 4*2^i ≤ N), xaDiff N (2^i)^2) ≤ C*aaBudget N)
    refine h.trans ?_
    unfold aaGood
    constructor <;> rintro ⟨C,hc,hC⟩ <;> refine ⟨C,hc,?_⟩ <;> intro N hn
    · rw [filter_eq_self.mpr (fun i hi => xaFour hn hi)]
      exact hC N hn
    · have he := hC N hn
      rw [filter_eq_self.mpr (fun i hi => xaFour hn hi)] at he
      exact he
  · intro b hb hs hf
    exact h.mpr (xaImp ms Conjectures.Goldbach.RhSchoenfeldPsi rh b hb hs hf)
