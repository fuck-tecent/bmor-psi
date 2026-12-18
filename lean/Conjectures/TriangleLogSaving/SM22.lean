import Conjectures.EmberEdisonNumberTheory.FrontierTwistedMangoldtInteger
import Conjectures.Goldbach.Mertens1874ThreePrimeTheorems
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Finset MeasureTheory
noncomputable section
open Filter Topology Real
private def ntHyp : Prop :=
    (by
  classical
  exact ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ (N : ℕ) (t : ℝ), 1 ≤ N →
      ‖(∑ n ∈ Finset.range (N + 1), χ (n : ZMod q) *
          (ArithmeticFunction.vonMangoldt n : ℂ) * Complex.exp (((-t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I)) -
        (if χ = 1 then (N : ℂ) ^ (1 - t * Complex.I) / (1 - t * Complex.I) else 0)‖ ≤
        K * Real.sqrt ((N : ℝ) + 1) *
          Real.log (4 * q * (2 * |t| + ((N : ℝ) + 2) ^ 3 + 4)) ^ 2)


private def mwHyp : Prop := (letI := Classical.propDecidable;
∃ M γ C : ℝ, 0 < C ∧
  Filter.Tendsto
    (fun K : ℕ => (Finset.sum (Finset.Icc 1 K) (fun k : ℕ => (1 : ℝ) / (k : ℝ))) - Real.log (K : ℝ))
    Filter.atTop (nhds γ) ∧
  ∀ N : ℕ, 3 ≤ N →
    |(Finset.sum ((Finset.Icc 2 N).filter Nat.Prime) (fun p : ℕ => Real.log (p : ℝ) / (p : ℝ))) -
      Real.log (N : ℝ)| ≤ C ∧
    |(Finset.sum ((Finset.Icc 2 N).filter Nat.Prime) (fun p : ℕ => (1 : ℝ) / (p : ℝ))) -
      (Real.log (Real.log (N : ℝ)) + M)| ≤ C / Real.log (N : ℝ) ∧
    |(Finset.prod ((Finset.Icc 2 N).filter Nat.Prime) (fun p : ℕ => (1 : ℝ) - 1 / (p : ℝ))) -
      Real.exp (-γ) / Real.log (N : ℝ)| ≤ C / (Real.log (N : ℝ)) ^ 2)

private def mwE (x : ℝ) := Complex.exp (Complex.I * (x:ℂ))
private def mwA {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (τ : ℝ) (n : ℕ) :=
  χ (n : ZMod q) * mwE (τ*log n)
private def mwF {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (τ : ℝ) (n : ℕ) : ℝ :=
  if n.Prime then (mwA χ τ n).re * log n else 0
private def mwB {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (τ : ℝ) (n : ℕ) :=
  mwA χ τ n * (ArithmeticFunction.vonMangoldt n : ℂ)
private def mwS (K : ℕ) (τ : ℝ) (f : ℕ → ℂ) :=
  ∑ p ∈ Icc 2 K, if p.Prime ∧ p^2 ≤ K then (f p*mwE (τ*log p)).re/(p:ℝ) else 0

private lemma mwNorm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (τ : ℝ) (n : ℕ) :
    ‖mwA χ τ n‖ ≤ 1 := by
  rw [mwA,norm_mul,(show ∀ x : ℝ, ‖mwE x‖ = 1 by intro x; simp [mwE,Complex.norm_exp]) _,mul_one]
  exact DirichletCharacter.norm_le_one χ _

private lemma mwReduce {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (τ : ℝ) (N : ℕ) :
    |∑ n ∈ range (N+1), mwF χ τ n| ≤
      ‖∑ n ∈ range (N+1), mwB χ τ n‖ + (Chebyshev.psi N - Chebyshev.theta N) := by
  have hd : |(∑ n ∈ range (N+1), mwF χ τ n) - (∑ n ∈ range (N+1), mwB χ τ n).re| ≤
      Chebyshev.psi N - Chebyshev.theta N := by
    rw [Complex.re_sum,← sum_sub_distrib,Chebyshev.psi_sub_theta_eq_sum_not_prime,
      Nat.floor_natCast,sum_filter]
    have he : range (N+1) = insert 0 (Ioc 0 N) := by
      ext n;simp only [mem_range,mem_insert,mem_Ioc];omega
    rw [he,sum_insert (by simp)]
    simp only [mwF,Nat.not_prime_zero,↓reduceIte,mwB,ArithmeticFunction.map_zero,
      Complex.ofReal_zero,mul_zero,Complex.zero_re,sub_self,zero_add]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => ?_)
    by_cases hn : n.Prime
    · simp only [hn,↓reduceIte,not_true_eq_false,ArithmeticFunction.vonMangoldt_apply_prime hn,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,sub_self,abs_zero,le_refl]
    simp only [hn,not_false_eq_true,↓reduceIte,zero_sub,abs_neg,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero,abs_mul,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg
      ((Complex.abs_re_le_norm _).trans (mwNorm χ τ n))
  have hh := abs_sub_abs_le_abs_sub (∑ n ∈ range (N+1), mwF χ τ n) (∑ n ∈ range (N+1), mwB χ τ n).re
  linarith [Complex.abs_re_le_norm (∑ n ∈ range (N+1), mwB χ τ n)]

private lemma mwTau {K : ℕ} {t τ : ℝ} (hK : 100 ≤ (K:ℝ)) (ht : 0 < t)
    (hd : |τ-t| ≤ 10*(K:ℝ)) (hf : ⌊sqrt (t/(2*Real.pi))⌋₊ = K) :
    (K:ℝ) ≤ τ ∧ |τ| ≤ 100*(K:ℝ)^2 := by
  have h1 := Nat.floor_le (show 0 ≤ sqrt (t/(2*Real.pi)) by positivity)
  have h2 := Nat.lt_floor_add_one (sqrt (t/(2*Real.pi)))
  rw [hf] at h1 h2
  have h3 := pow_le_pow_left₀ (by positivity) h1 2
  have h4 := pow_le_pow_left₀ (by positivity) h2.le 2
  rw [Real.sq_sqrt (by positivity),le_div_iff₀ (by positivity)] at h3
  rw [Real.sq_sqrt (by positivity),div_le_iff₀ (by positivity)] at h4
  have h5 := mul_le_mul_of_nonneg_left (show 6 ≤ 2*Real.pi by linarith [Real.pi_gt_three]) (sq_nonneg (K:ℝ))
  have h6 := mul_le_mul_of_nonneg_left (show 2*Real.pi ≤ 8 by linarith [Real.pi_lt_four]) (sq_nonneg ((K:ℝ)+1))
  obtain ⟨h7,h8⟩ := abs_le.mp hd
  have hl : (K:ℝ) ≤ τ := by nlinarith
  rw [abs_of_nonneg (by linarith : 0 ≤ τ)]
  exact ⟨hl,by nlinarith⟩

private lemma mwLog {K q N : ℕ} {τ : ℝ} (hK : 100 ≤ (K:ℝ))
    (hq : q ≤ K) (hq0 : 0 < q) (hn : N ≤ K) (hτ : |τ| ≤ 100*(K:ℝ)^2) :
    log (4*(q:ℝ)*(2*|τ|+((N:ℝ)+2)^3+4))^2 ≤ 49*log K^2 := by
  have hk : (0:ℝ) < K := by linarith
  let U := (4:ℝ)*q*(2*|τ|+((N:ℝ)+2)^3+4)
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq0
  have hu : 1 ≤ U := by
    have hh := mul_le_mul hq1 (show (1:ℝ) ≤ 2*|τ|+((N:ℝ)+2)^3+4 by
      linarith [abs_nonneg τ,show 0 ≤ ((N:ℝ)+2)^3 by positivity]) (by norm_num) (by positivity)
    unfold U;linarith
  have he : U ≤ (K:ℝ)^7 := by
    have hn' : (N:ℝ) ≤ K := by exact_mod_cast hn
    have hq' : (q:ℝ) ≤ K := by exact_mod_cast hq
    have h := pow_le_pow_left₀ (by positivity) (show (N:ℝ)+2 ≤ 2*K by linarith) 3
    have h1 : (K:ℝ)^2 ≤ (K:ℝ)^3 := pow_le_pow_right₀ (by linarith) (by decide)
    have h2 : 1 ≤ (K:ℝ)^3 := one_le_pow₀ (by linarith)
    calc
      U ≤ 4*(K:ℝ)*(212*(K:ℝ)^3) := by
        unfold U;apply mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hK 3) (show 0 ≤ (K:ℝ)^4 by positivity)]
  have hh := log_le_log (by linarith : 0 < U) he
  rw [log_pow] at hh
  norm_num at hh
  exact (pow_le_pow_left₀ (log_nonneg hu) hh 2).trans_eq (by ring)

private lemma mwMain {N : ℕ} {τ : ℝ} (hn : 1 ≤ N) (ht : (N:ℝ) ≤ τ) :
    ‖(N:ℂ)^(1-((-τ:ℝ):ℂ)*Complex.I)/(1-((-τ:ℝ):ℂ)*Complex.I)‖ ≤ 1 := by
  have h1 : (N:ℝ) ≤ ‖1-((-τ:ℝ):ℂ)*Complex.I‖ := by
    have h := Complex.abs_im_le_norm (1-((-τ:ℝ):ℂ)*Complex.I)
    simp only [Complex.sub_im,Complex.one_im,Complex.mul_I_im,Complex.ofReal_re,zero_sub,neg_neg] at h
    exact ht.trans ((le_abs_self _).trans h)
  rw [norm_div,Complex.norm_natCast_cpow_of_pos hn]
  simp only [Complex.sub_re,Complex.one_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,sub_zero,rpow_one]
  exact (div_le_one (lt_of_lt_of_le (by positivity) h1)).mpr h1

private lemma mwPrefix (H : ntHyp) : ∃ A : ℝ, 0 < A ∧
    ∀ (K q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (τ : ℝ),
    100 ≤ (K:ℝ) → 1 ≤ log K → q ≤ K → χ.IsPrimitive → (K:ℝ) ≤ τ → |τ| ≤ 100*(K:ℝ)^2 →
    ∀ N : ℕ, 1 ≤ N → N ≤ K →
    |∑ n ∈ range (N+1), mwF χ τ n| ≤ A*sqrt N*log K^2 := by
  classical
  obtain ⟨C,hC,hc⟩ := H
  obtain ⟨D,hd⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨98*C+1+|D|,by positivity,?_⟩
  intro K q hq χ τ hk hl hqk hχ ht ht' N hn hnk
  have hk' : 0 < q := NeZero.pos _
  have hp : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hs : sqrt ((N:ℝ)+1) ≤ 2*sqrt N := by
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (N:ℝ)+1),Real.sq_sqrt (Nat.cast_nonneg N),
      Real.sqrt_nonneg (N:ℝ)]
  have h := hc q χ hχ N (-τ) hn
  have he (n : ℕ) :
      χ (n:ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) *
        Complex.exp (((- -τ * Real.log (n:ℝ) : ℝ):ℂ)*Complex.I) = mwB χ τ n := by
    rw [neg_neg,mwB,mwA,mwE,mul_comm Complex.I];ring
  simp_rw [he,abs_neg] at h
  have hm : ‖(if χ = 1 then (N:ℂ)^(1-((-τ:ℝ):ℂ)*Complex.I)/(1-((-τ:ℝ):ℂ)*Complex.I) else 0)‖ ≤ 1 := by
    split
    · exact mwMain hn ((Nat.cast_le.mpr hnk).trans ht)
    simp
  have hc' := h.trans (mul_le_mul (mul_le_mul_of_nonneg_left hs hC.le)
    (mwLog hk hqk hk' hnk ht') (sq_nonneg _) (by positivity))
  refine (mwReduce χ τ N).trans ((add_le_add ((norm_le_norm_sub_add _ _).trans
    (add_le_add hc' hm)) (hd N)).trans ?_)
  have hsq := one_le_pow₀ hl (n:=2)
  have hy : 1 ≤ sqrt N := Real.one_le_sqrt.mpr hp
  have hz := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg (N:ℝ))
  rw [mul_one] at hz
  nlinarith [mul_le_mul (le_abs_self D) hz (Real.sqrt_nonneg (N:ℝ)) (abs_nonneg D)]

private def mwCut (D : ℕ) (f : ℕ → ℝ) (n : ℕ) := if D < n then f n else 0
private def mwW (D n : ℕ) := 1/((↑(max D n):ℝ)*log (max D n:ℕ))
private lemma mwCutBd {D N : ℕ} {L A : ℝ} (hD : 3 ≤ D) (hL : 1 ≤ L) (hA : 0 < A)
    (hd : L^6 ≤ (D:ℝ)) (f : ℕ → ℝ)
    (hf : ∀ n, 1 ≤ n → n ≤ N → |∑ k ∈ range (n+1), f k| ≤ A*sqrt n*L^2) :
    ∀ k ≤ N+1, ∑ n ∈ range k, mwCut D f n ≤ ∑ _n ∈ range k, (2*A/L) := by
  intro k hk
  rw [sum_const,nsmul_eq_mul,card_range]
  by_cases h : k ≤ D+1
  · rw [sum_eq_zero (fun i hi => by rw [mwCut,ite_eq_right (by have := mem_range.mp hi;omega)])]
    positivity
  have hk0 : 1 ≤ k := by omega
  have hn : D ≤ k-1 := by omega
  have h1 : (∑ n ∈ range k, mwCut D f n) =
      (∑ n ∈ range (k-1+1), f n) - ∑ n ∈ range (D+1), f n := by
    rw [Nat.sub_add_cancel hk0,← sum_range_add_sum_Ico f (by omega : D+1 ≤ k),
      ← sum_range_add_sum_Ico (mwCut D f) (by omega : D+1 ≤ k),
      sum_eq_zero (s:=range (D+1)) (f:=mwCut D f) (fun i hi => by
        rw [mwCut,ite_eq_right (by have := mem_range.mp hi;omega)]),zero_add,add_sub_cancel_left]
    exact sum_congr rfl fun i hi => by rw [mwCut,ite_eq_left (show D < i from (mem_Ico.mp hi).1)]
  rw [h1]
  have hu (n : ℕ) (h₁ : D ≤ n) (h₂ : n ≤ k-1) :
      |∑ i ∈ range (n+1), f i| ≤ (k:ℝ)*A/L := by
    have h3 : L^3 ≤ sqrt n := by
      apply Real.le_sqrt (by positivity) (by positivity) |>.mpr
      rw [← pow_mul]
      exact hd.trans (by exact_mod_cast h₁)
    refine (hf n (by omega) (by omega)).trans ((le_div_iff₀ (by linarith)).mpr ?_)
    have h4 := mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg (n:ℝ))
    rw [Real.mul_self_sqrt (by positivity)] at h4
    have h5 : (n:ℝ) ≤ k := by exact_mod_cast (show n ≤ k by omega)
    nlinarith [mul_le_mul_of_nonneg_left (h4.trans h5) hA.le]
  rw [show (k:ℝ)*(2*A/L) = 2*((k:ℝ)*A/L) by ring]
  linarith [(abs_le.mp (hu (k-1) hn le_rfl)).2,(abs_le.mp (hu D le_rfl hn)).1]

private lemma mwWeight {D : ℕ} (hd : 3 ≤ D) :
    (0 ≤ mwW D) ∧ Antitone (mwW D) ∧
    ∀ N : ℕ, (∑ n ∈ range (N+1), mwW D n) ≤ 4+2*log N := by
  have hh (n : ℕ) : (2:ℝ) ≤ ↑(max D n) := by exact_mod_cast (show 2 ≤ max D n by omega)
  have hl (n : ℕ) : 1/2 ≤ log ↑(max D n) :=
    (by linarith [Real.log_two_gt_d9] : (1:ℝ)/2 ≤ log 2).trans (log_le_log (by norm_num) (hh n))
  have hp (n : ℕ) : 0 < log ↑(max D n) := by linarith [hl n]
  have hq (n : ℕ) : (0:ℝ) < ↑(max D n) := by linarith [hh n]
  refine ⟨fun n => div_nonneg zero_le_one (mul_nonneg (hq n).le (hp n).le),?_,?_⟩
  · intro i j hij
    have he : (↑(max D i):ℝ) ≤ ↑(max D j) := by exact_mod_cast max_le_max le_rfl hij
    exact one_div_le_one_div_of_le (mul_pos (hq i) (hp i))
      (mul_le_mul he (log_le_log (hq i) he) (hp i).le (hq j).le)
  intro N
  have hm (n : ℕ) : mwW D n ≤ 2/↑(max D n) := by
    rw [mwW,div_le_div_iff₀ (mul_pos (hq n) (hp n)) (hq n)]
    nlinarith [mul_le_mul_of_nonneg_left (hl n) (hq n).le]
  rw [show range (N+1) = insert 0 (Icc 1 N) by ext n;simp only [mem_range,mem_insert,mem_Icc];omega,
    sum_insert (by simp)]
  have h0 : mwW D 0 ≤ 2 := (hm 0).trans (div_le_self (by norm_num) (by linarith [hh 0]))
  have hb : (∑ n ∈ Icc 1 N, mwW D n) ≤ 2*(harmonic N:ℝ) := by
    rw [harmonic_eq_sum_Icc,Rat.cast_sum,mul_sum]
    refine sum_le_sum fun i hi => (hm i).trans ?_
    rw [Rat.cast_inv,Rat.cast_natCast,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by norm_num)
      (by exact_mod_cast (show 0 < i from (mem_Icc.mp hi).1)) (by exact_mod_cast le_max_right D i)
  linarith [harmonic_le_one_add_log N]

private lemma mwTail {K D N : ℕ} {A : ℝ} (hD : 3 ≤ D) (hL : 1 ≤ log K) (hA : 0 < A)
    (hd : log K^6 ≤ (D:ℝ)) (hn : 1 ≤ N) (hnk : N ≤ K) (f : ℕ → ℝ)
    (hf : ∀ n, 1 ≤ n → n ≤ K → |∑ k ∈ range (n+1), f k| ≤ A*sqrt n*log K^2) :
    (∑ i ∈ range (N+1), mwCut D f i * mwW D i) ≤ 12*A := by
  have hl : 0 < log K := by linarith
  obtain ⟨h1,h2,h3⟩ := mwWeight hD
  have he := sum_mul_le_sum_mul_of_sum_range_le
    (mwCutBd (N:=N) hD hL hA hd f (fun n h h' => hf n h (h'.trans hnk))) h1 (h2.antitoneOn _)
  refine he.trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (h3 N) (by positivity : 0 ≤ 2*A/log K)).trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ hl]
  have h := log_le_log (by positivity : (0:ℝ) < N) (Nat.cast_le.mpr hnk)
  nlinarith [mul_le_mul_of_nonneg_left (by linarith : 4+2*log N ≤ 6*log K) hA.le]

private def mwPr (D : ℕ) := (Icc 2 D).filter Nat.Prime
private def mwSum (D : ℕ) := ∑ p ∈ mwPr D, 1/(p:ℝ)
private lemma mwSplit {K D q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (τ : ℝ) :
    mwS K τ (fun p => χ (p:ZMod q)) ≤ mwSum D +
      ∑ n ∈ range (K.sqrt+1), mwCut D (mwF χ τ) n * mwW D n := by
  let S := (Icc 2 K).filter (fun p : ℕ => p.Prime ∧ p^2 ≤ K)
  have hs : S = (range (K.sqrt+1)).filter Nat.Prime := by
    ext p
    simp only [S,mem_filter,mem_Icc,mem_range,Nat.lt_succ_iff,Nat.le_sqrt,sq]
    exact ⟨fun h => ⟨h.2.2,h.2.1⟩,fun ⟨h,hp⟩ => ⟨⟨hp.two_le,
      (Nat.le_mul_of_pos_right _ hp.pos).trans h⟩,hp,h⟩⟩
  unfold mwS
  rw [← sum_filter,← sum_filter_add_sum_filter_not S (fun p => p ≤ D)]
  apply add_le_add
  · refine (sum_le_sum (g:=fun p : ℕ => 1/(p:ℝ)) ?_).trans (sum_le_sum_of_subset_of_nonneg ?_ (by intros;positivity))
    · intro p _
      exact div_le_div_of_nonneg_right ((Complex.re_le_norm _).trans (mwNorm χ τ p)) (by positivity)
    intro p hp
    obtain ⟨h,h'⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_filter.mp h).2.1.two_le,h'⟩,(mem_filter.mp h).2.1⟩
  rw [hs,filter_filter,sum_filter]
  apply le_of_eq
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p.Prime
  · by_cases hd : D < p
    · have h1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
      simp only [hp,not_le,hd,true_and,↓reduceIte,mwCut,mwF,mwW,max_eq_right hd.le,mwA]
      have hl := log_pos h1
      field_simp
    simp [mwCut,hd,hp,not_le]
  simp [mwCut,mwF,hp]

private lemma mwFactors {K q D : ℕ} (hq : 0 < q) (hk : q ≤ K) (hd : log K ≤ (D:ℝ)) :
    (∑ p ∈ q.primeFactors, 1/(p:ℝ)) ≤ mwSum D + 2 := by
  have hc : (q.primeFactors.card:ℝ) ≤ 2*log K := by
    have hprod := Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
    have hp : (0:ℝ) < ∏ p ∈ q.primeFactors, (p:ℝ) :=
      prod_pos fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    have hl := log_le_log hp (show (∏ p ∈ q.primeFactors, (p:ℝ)) ≤ K by
      rw [← Nat.cast_prod];exact Nat.cast_le.mpr (hprod.trans hk))
    rw [Real.log_prod (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)] at hl
    have h := sum_le_sum (s:=q.primeFactors) (f:=fun _ => (1:ℝ)/2)
      (g:=fun p : ℕ => log (p:ℝ)) (fun p hp =>
        (by linarith [Real.log_two_gt_d9] : (1:ℝ)/2 ≤ log 2).trans
          (log_le_log (by norm_num) (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le)))
    rw [sum_const,nsmul_eq_mul] at h
    linarith
  rw [← sum_filter_add_sum_filter_not q.primeFactors (fun p => p ≤ D)]
  apply add_le_add
  · apply sum_le_sum_of_subset_of_nonneg _ (by intros;positivity)
    intro p hp
    obtain ⟨h,h'⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors h).two_le,h'⟩,
      Nat.prime_of_mem_primeFactors h⟩
  refine (sum_le_sum (g:=fun _ => 1/((D:ℝ)+1)) ?_).trans ?_
  · intro p hp
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast
      (show D+1 ≤ p from Nat.lt_of_not_le (mem_filter.mp hp).2))
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
  exact (Nat.cast_le.mpr (card_filter_le _ _) : (↑(q.primeFactors.filter fun p => ¬p ≤ D).card:ℝ)
    ≤ q.primeFactors.card).trans (by linarith)

private lemma mwSmall (H : mwHyp) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ, 2 ≤ log K → 1 ≤ log (log K) →
      let D := ⌈log K^6⌉₊
      3 ≤ D ∧ log K ≤ (D:ℝ) ∧ mwSum D ≤ log (log (log K)) + C := by
  classical
  obtain ⟨M,γ,C,hc,_,h⟩ := H
  refine ⟨|M|+C+7,by positivity,?_⟩
  intro K hk hl D
  have hp : 0 < log K := by linarith
  have h1 : 64 ≤ log K^6 := by nlinarith [pow_le_pow_left₀ (by norm_num) hk 6]
  have hd : log K^6 ≤ (D:ℝ) := Nat.le_ceil _
  have hD : 3 ≤ D := by exact_mod_cast (by linarith : (3:ℝ) ≤ D)
  have he : log K ≤ (D:ℝ) := (by simpa using pow_le_pow_right₀ (by linarith : 1 ≤ log K) (by decide : 1 ≤ 6) : log K ≤ log K^6).trans hd
  refine ⟨hD,he,?_⟩
  have h2 : 1 ≤ log D := hl.trans (Real.log_le_log hp he)
  have h3 : (D:ℝ) ≤ log K^7 := by
    have hj : (D:ℝ) < log K^6+1 := Nat.ceil_lt_add_one (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hk (show 0 ≤ log K^6 by positivity)]
  have h4 := log_le_log (by linarith : (0:ℝ) < D) h3
  rw [Real.log_pow] at h4
  norm_num at h4
  have h5 := log_le_log (by linarith : 0 < log D) h4
  rw [Real.log_mul (by norm_num) (by linarith)] at h5
  have hi : ∀ d : DecidablePred Nat.Prime, @Finset.filter ℕ Nat.Prime d (Icc 2 D) = mwPr D := by
    intro d
    unfold mwPr
    congr 1
  have h6 := (abs_le.mp (h D hD).2.1).2
  rw [hi] at h6
  change mwSum D - (log (log D)+M) ≤ C/log D at h6
  linarith [le_abs_self M,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 7),
    div_le_self hc.le h2]

private def mwOK (K : ℕ) (t τ : ℝ) : Prop :=
  0 < t ∧ |τ-t| ≤ 10*(K:ℝ) ∧
  ∀ u ∈ Set.Icc t (t+2*sqrt t), ⌊sqrt (u/(2*Real.pi))⌋₊ = K

private lemma mwUniform (H : ntHyp) (M : mwHyp) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ K : ℕ in atTop, 1 ≤ K ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t τ : ℝ),
      q ≤ K → χ.IsPrimitive → mwOK K t τ →
      mwS K τ (fun p => χ (p:ZMod q)) ≤ C*log (log (log K)) ∧
      (∑ p ∈ q.primeFactors, 1/(p:ℝ)) ≤ C*log (log (log K)) := by
  obtain ⟨A,hA,ha⟩ := mwPrefix H
  obtain ⟨B,hB,hb⟩ := mwSmall M
  refine ⟨B+12*A+3,by positivity,?_⟩
  have h₀ := tendsto_natCast_atTop_atTop (R:=ℝ)
  have h₁ := tendsto_log_atTop.comp h₀
  have h₂ := tendsto_log_atTop.comp h₁
  have h₃ := tendsto_log_atTop.comp h₂
  filter_upwards [h₀.eventually (eventually_ge_atTop 100),h₁.eventually (eventually_ge_atTop 2),
    h₂.eventually (eventually_ge_atTop 1),h₃.eventually (eventually_ge_atTop 1)] with K hk hl hm hn
  change 100 ≤ (K:ℝ) at hk
  change 2 ≤ log K at hl
  change 1 ≤ log (log K) at hm
  change 1 ≤ log (log (log K)) at hn
  have hk1 : 1 ≤ K := by exact_mod_cast (show (1:ℝ) ≤ K by linarith)
  refine ⟨hk1,?_⟩
  intro q hq χ t τ hqk hχ hok
  obtain ⟨ht,ht',hτ⟩ := hok
  obtain ⟨h1,h2⟩ := mwTau hk ht ht' (hτ t ⟨le_rfl,le_add_of_nonneg_right (by positivity)⟩)
  have h3 := ha K q χ τ hk (by linarith) hqk hχ h1 h2
  obtain ⟨hd,hd',hs⟩ := hb K hl hm
  let D := ⌈log K^6⌉₊
  have hw := mwTail hd (by linarith : 1 ≤ log K) hA (Nat.le_ceil _)
    (show 1 ≤ K.sqrt by rw [Nat.le_sqrt];simpa using hk1) (Nat.sqrt_le_self K) _ h3
  have hv := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ B+12*A+3)
  constructor
  · refine (mwSplit (D:=D) χ τ).trans ((add_le_add hs hw).trans ?_)
    nlinarith [mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ B+12*A+2)]
  refine (mwFactors (NeZero.pos q) hqk hd').trans ?_
  nlinarith [mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ B+12*A+2)]

private lemma mwFinish (H : ntHyp) (M : mwHyp) :
    (∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ (K : ℕ) (t τ : ℝ), N ≤ K → mwOK K t τ →
      mwS K τ (fun _ => 1) ≤ C*log (log (log K))) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (K q : ℕ) [NeZero q]
      (χ : DirichletCharacter ℂ q) (t τ : ℝ), N ≤ K → q ≤ K → χ.IsPrimitive → mwOK K t τ →
      mwS K τ (fun p => χ (p:ZMod q)) ≤ ε*log (log K) ∧
      (∑ p ∈ q.primeFactors, 1/(p:ℝ)) ≤ C*log (log (log K))) := by
  obtain ⟨C,hc,hu⟩ := mwUniform H M
  obtain ⟨N,hN⟩ := eventually_atTop.mp hu
  constructor
  · refine ⟨C,hc,N,?_⟩
    intro K t τ hk h
    have h1 : (fun p : ℕ => (1 : DirichletCharacter ℂ 1) (p:ZMod 1)) = fun _ => (1:ℂ) := by
      funext p
      exact MulChar.one_apply ((ZMod.isUnit_iff_coprime p 1).mpr (Nat.coprime_one_right _))
    rw [← h1]
    exact ((hN K hk).2 1 1 t τ (hN K hk).1 DirichletCharacter.isPrimitive_one_level_one h).1
  refine ⟨C,hc,?_⟩
  intro ε he
  have ht := tendsto_log_atTop.comp (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have hv := ht.eventually (Real.isLittleO_log_id_atTop.bound (div_pos he hc))
  obtain ⟨R,hR⟩ := eventually_atTop.mp (hv.and (ht.eventually (eventually_ge_atTop 0)))
  refine ⟨max N R,?_⟩
  intro K q hq χ t τ hk hqk hχ hok
  obtain ⟨hN',hR'⟩ := max_le_iff.mp hk
  obtain ⟨h₁,h₂⟩ := (hN K hN').2 q χ t τ hqk hχ hok
  refine ⟨h₁.trans ?_,h₂⟩
  obtain ⟨h3,h4⟩ := hR K hR'
  change ‖log (log (log K))‖ ≤ ε/C * ‖log (log K)‖ at h3
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ log (log K) from h4),
    div_mul_eq_mul_div,le_div_iff₀ hc] at h3
  exact (mul_comm _ _).le.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) hc.le).trans h3)


set_option maxHeartbeats 1500000 in
theorem Conjectures.TriangleLogSaving.SM22 : (let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
let ok : ℕ → ℝ → ℝ → Prop := fun K t τ => 0 < t ∧ |τ-t| ≤ 10*(K:ℝ) ∧
  ∀ u ∈ Set.Icc t (t+2*Real.sqrt t), ⌊Real.sqrt (u/(2*Real.pi))⌋₊ = K
let S : ℕ → ℝ → (ℕ → ℂ) → ℝ := fun K τ f =>
  ∑ p ∈ Finset.Icc 2 K, if p.Prime ∧ p^2 ≤ K then
    (f p*e (τ*Real.log p)).re/(p:ℝ) else 0
(RiemannHypothesis → ∃ C : ℝ, 0 < C ∧ ∃ M : ℕ, ∀ (K : ℕ) (t τ : ℝ), M ≤ K → ok K t τ →
  S K τ (fun _ => 1) ≤ C*Real.log (Real.log (Real.log K))) ∧
((∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ), χ.IsPrimitive →
  0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2) →
  ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ (K q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (t τ : ℝ), M ≤ K → q ≤ K → χ.IsPrimitive → ok K t τ →
    S K τ (fun p => χ (p:ZMod q)) ≤ ε*Real.log (Real.log K) ∧
    (∑ p ∈ q.primeFactors, 1/(p:ℝ)) ≤ C*Real.log (Real.log (Real.log K)))) := by
  intro e ok S
  have h := mwFinish Conjectures.EmberEdisonNumberTheory.FrontierTwistedMangoldtInteger Conjectures.Goldbach.Mertens1874ThreePrimeTheorems
  exact ⟨fun _ => h.1,fun _ => h.2⟩
