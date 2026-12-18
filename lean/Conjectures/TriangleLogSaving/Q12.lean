import Mathlib
import Conjectures.TriangleLogSaving.D04bV2
import Conjectures.Goldbach.ZetaZeroCountExplicit
import Conjectures.Goldbach.GmSmoothingKernelMellin
import Conjectures.Goldbach.GmSmoothedExplicitFormula
import Conjectures.TriangleLogSaving.SD2V2
import Conjectures.TriangleLogSaving.D04cV2.Density
import Conjectures.TriangleLogSaving.D04cV2
import Conjectures.TriangleLogSaving.D04eV2
namespace Qt
open Finset

private noncomputable def mass (y : ℝ) := TriD04cV2Local.wt y/(1+|y|)^2
private noncomputable def term (U u : ℝ) (p : ℝ × ℝ) :=
  TriD04cV2Proof.pairC U p * TriD04cV2Proof.e ((p.1+p.2)*Real.log u)
private noncomputable def block (G : Finset ℝ) (U u : ℝ) (r : ℕ) : ℝ :=
  2*(∑ y ∈ G, ∑ z ∈ G, if (2:ℝ)^r ≤ (y+z)/2 ∧ (y+z)/2 < 2*(2:ℝ)^r then term U u (y,z) else 0).re
private noncomputable def grid (G : Finset ℝ) (n : ℕ) :=
  (G ×ˢ G).filter fun p => 2 ≤ p.1+p.2 ∧ p.1+p.2 < 2*(2:ℝ)^n
private noncomputable def tri (N : ℕ) :=
  ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N-a),
    (ArithmeticFunction.vonMangoldt a - 1) * (ArithmeticFunction.vonMangoldt b - 1)

private lemma joinErrors {s t f a b x w : ℝ}
    (h : |s-t| ≤ a*x*w) (k : |s-f| ≤ b*x*w) :
    |t-f| ≤ (a+b)*x*w := by
  rw [add_mul, add_mul]
  exact (abs_sub_le t s f).trans (add_le_add ((abs_sub_comm t s).le.trans h) k)

private lemma compareS (rh : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 16 ≤ N →
      |tri N - 2*(N:ℝ)*(TriD04cV2Proof.F ((N:ℝ)^4) N).re| ≤ K*N*(Real.log N)^2 := by
  obtain ⟨a,ha,h⟩ := Conjectures.TriangleLogSaving.D04bV2
  obtain ⟨b,hb,k⟩ := Conjectures.TriangleLogSaving.D04cV2 rh
  refine ⟨a+b, add_pos ha hb, ?_⟩
  intro N hN
  have hn : 3 ≤ N := by omega
  have hu : (N:ℝ) < (N:ℝ)^2 + 1 := by nlinarith [sq_nonneg ((N:ℝ)-1/2)]
  have ht : tri N = D04bFinite.t ⌊(N:ℝ)⌋₊ := by
    rw [Nat.floor_natCast]
    simp only [tri, D04bFinite.t, D04bFinite.z, Finset.mul_sum]
  rw [ht]
  exact joinErrors (h N hn N le_rfl hu).2 ((k N hn).2 N le_rfl hu).2

private lemma capture (n : ℕ) (x : ℝ) (c : ℂ) :
    (∑ r ∈ range n, if (2:ℝ)^r ≤ x/2 ∧ x/2 < 2*(2:ℝ)^r then c else 0) =
      if 2 ≤ x ∧ x < 2*(2:ℝ)^n then c else 0 := by
  induction n with
  | zero =>
    have bad : ¬ (2 ≤ x ∧ x < 2*(2:ℝ)^0) := by
      rintro ⟨ha, hb⟩
      norm_num at hb
      exact (not_lt.mpr ha) hb
    rw [sum_range_zero, ite_eq_right bad]
  | succ n ih =>
    rw [sum_range_succ, ih, pow_succ]
    have hn : (1:ℝ) ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
    by_cases hm : x < 2*(2:ℝ)^n
    · rw [ite_eq_right (show ¬ ((2:ℝ)^n ≤ x/2 ∧ x/2 < 2*(2:ℝ)^n) from
          fun h => by linarith only [h.1, hm]), add_zero]
      have ht : x < 2*((2:ℝ)^n*2) := by linarith only [hm, hn]
      simp only [hm, ht, and_true]
    · have hx : 2 ≤ x := by linarith only [hm, hn]
      have hl : (2:ℝ)^n ≤ x/2 := by linarith only [hm]
      have eq : x/2 < 2*(2:ℝ)^n ↔ x < 2*((2:ℝ)^n*2) := by
        constructor <;> intro h <;> linarith only [h]
      simp only [hm, hx, hl, eq, and_false, true_and, ite_false, zero_add]

private lemma collapse (G : Finset ℝ) (n : ℕ) (U u : ℝ) :
    (∑ r ∈ range (2^Nat.clog 2 n), if r < n then block G U u r else 0) =
      2*(∑ p ∈ grid G n, term U u p).re := by
  have e : (range (2^Nat.clog 2 n)).filter (fun r => r < n) = range n := by
    ext r
    simp only [mem_filter, mem_range]
    exact ⟨And.right, fun h => ⟨h.trans_le (Nat.le_pow_clog (by decide) n), h⟩⟩
  rw [← sum_filter, e]
  unfold block grid
  rw [← mul_sum, ← Complex.re_sum, sum_filter, sum_product, sum_comm]
  apply congrArg (fun c : ℂ => 2*c.re)
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun z _ => capture n (y+z) (term U u (y,z))

private lemma damp (U v : ℝ) (hu : (16:ℝ)^4 ≤ U) (hv : 0 ≤ v)
    (ht : v < 2 ∨ 2*(U*Real.log U^2) ≤ v) :
    (1+v)^4 * Real.exp (-v/U) ≤ 81 := by
  have hu0 : 0 < U := by linarith
  have h1 : 0 < 1+v := by linarith
  rcases ht with ht | ht
  · have he : Real.exp (-v/U) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hu0.le)
    calc
      _ ≤ (3:ℝ)^4 * 1 := mul_le_mul (pow_le_pow_left₀ h1.le (by linarith) _)
        he (Real.exp_pos _).le (by norm_num)
      _ = 81 := by norm_num
  have hu8 : 8 ≤ U := by linarith
  have hlu : 8 ≤ Real.log U := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 2^16)
      (show (2:ℝ)^16 ≤ U by linarith)
    rw [Real.log_pow] at h
    norm_num at h
    linarith [Real.log_two_gt_d9]
  have hl8 : Real.log 8 ≤ Real.log U := Real.log_le_log (by norm_num) hu8
  have hl : 1+v ≤ 8*U * Real.exp (v/(8*U)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
    rw [mul_add, mul_div_cancel₀ _ (by positivity : 8*U ≠ 0), mul_one]
    linarith
  have hlog := Real.log_le_log h1 hl
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num) hu0.ne', Real.log_exp] at hlog
  have hsq : 2*Real.log U^2 ≤ v/U := (le_div_iff₀ hu0).mpr (by linarith)
  have hdec : 4 * Real.log (1+v) + -v/U ≤ 0 := by
    rw [show v/(8*U) = (v/U)/8 by ring] at hlog
    rw [neg_div]
    nlinarith [mul_nonneg (show 0 ≤ Real.log U - 8 by linarith)
      (show 0 ≤ Real.log U by linarith)]
  have he : (1+v)^4 * Real.exp (-v/U) ≤ 1 := by
    rw [← Real.exp_log (pow_pos h1 4), ← Real.exp_add, Real.exp_le_one_iff,
      Real.log_pow]
    simpa only [Nat.cast_ofNat] using hdec
  exact he.trans (by norm_num)

set_option maxHeartbeats 600000 in
private lemma pairSmall (U : ℝ) (p : ℝ × ℝ) (hu : (16:ℝ)^4 ≤ U)
    (ht : p.1+p.2 < 2 ∨ 2*(U*Real.log U^2) ≤ p.1+p.2) :
    ‖TriD04cV2Proof.pairC U p‖ ≤ 1620 * (mass p.1 * mass p.2) := by
  change ‖ClosePairs.coeff U p‖ ≤ 1620 *
    ((ClosePairs.wt p.1 / (1+|p.1|)^2) * (ClosePairs.wt p.2 / (1+|p.2|)^2))
  have hp₁ := ClosePairs.wt_nonneg p.1
  have hp₂ := ClosePairs.wt_nonneg p.2
  by_cases hp : ClosePairs.active p
  · have hy := hp.1.1
    have hz := hp.1.2
    have hv := add_pos hy hz
    have hd := damp U (p.1+p.2) hu hv.le ht
    have hfac : (1+p.1)^2 * (1+p.2)^2 ≤ (1+(p.1+p.2))^4 := by
      calc
        _ ≤ (1+(p.1+p.2))^2 * (1+(p.1+p.2))^2 := by
          exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _)
            (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) (by positivity)
        _ = _ := by ring
    have htail := (mul_le_mul_of_nonneg_right hfac (Real.exp_pos (-(p.1+p.2)/U)).le).trans hd
    have hratio : ‖Complex.Gamma (ClosePairs.rho p.1)‖ *
        ‖Complex.Gamma (ClosePairs.rho p.2)‖ /
        ‖Complex.Gamma (1+ClosePairs.rho p.1+ClosePairs.rho p.2)‖ ≤ 20 := by
      refine (ClosePairs.gamma_ratio hv).trans ?_
      have h1 : 1 ≤ p.1+p.2+1 := by linarith
      have h2 := Real.one_le_sqrt.mpr h1
      have h3 := one_le_mul_of_one_le_of_one_le h1 h2
      apply (div_le_iff₀ (show 0 < (p.1+p.2+1)*Real.sqrt (p.1+p.2+1) by linarith)).mpr
      linarith
    rw [ClosePairs.coeff_norm U hp, abs_of_pos hy, abs_of_pos hz]
    have hnorm : ClosePairs.amp U p =
        (ClosePairs.wt p.1 * ClosePairs.wt p.2) *
        (Real.exp (-(p.1+p.2)/U) *
          (‖Complex.Gamma (ClosePairs.rho p.1)‖ *
           ‖Complex.Gamma (ClosePairs.rho p.2)‖ /
           ‖Complex.Gamma (1+ClosePairs.rho p.1+ClosePairs.rho p.2)‖)) := by
      unfold ClosePairs.amp ClosePairs.wt ClosePairs.v
      rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_natCast,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      push_cast
      ring
    rw [hnorm, div_mul_div_comm, ← mul_div_assoc (1620:ℝ)]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hratio (Real.exp_pos _).le)
      (mul_nonneg hp₁ hp₂)).trans ?_
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ = (ClosePairs.wt p.1 * ClosePairs.wt p.2 * 20) *
          ((1+p.1)^2 * (1+p.2)^2 * Real.exp (-(p.1+p.2)/U)) := by ring
      _ ≤ (ClosePairs.wt p.1 * ClosePairs.wt p.2 * 20) * 81 :=
        mul_le_mul_of_nonneg_left htail (by positivity)
      _ = _ := by ring
  · rw [ClosePairs.inactive_zero U hp, norm_zero]
    positivity

private noncomputable def major (p : ℝ × ℝ) : ℝ := 1620*(mass p.1 * mass p.2)
private noncomputable def tailCost := ∑' p, major p

private lemma massPos (y : ℝ) : 0 ≤ mass y :=
  div_nonneg (TriD04cV2Local.wt_nonneg _) (sq_nonneg _)

private lemma majorPos (p : ℝ × ℝ) : 0 ≤ major p :=
  mul_nonneg (by norm_num) (mul_nonneg (massPos _) (massPos _))

private lemma logCut (D : ℝ) (hD : 1 ≤ D) :
    D ≤ (2:ℝ)^(⌊Real.logb 2 D⌋₊ + 1) ∧ (2:ℝ)^(⌊Real.logb 2 D⌋₊ + 1) ≤ 2*D := by
  have hd : 0 < D := by linarith
  have hl : 0 ≤ Real.logb 2 D := Real.logb_nonneg (by norm_num) hD
  have lo := (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ)<2) hd).mp (Nat.floor_le hl)
  have hi := (Real.logb_lt_iff_lt_rpow (by norm_num : (1:ℝ)<2) hd).mp (Nat.lt_floor_add_one (Real.logb 2 D))
  rw [Real.rpow_natCast] at lo
  rw [Real.rpow_add (by norm_num : (0:ℝ)<2), Real.rpow_one, Real.rpow_natCast] at hi
  rw [pow_succ]
  exact ⟨hi.le, by linarith⟩

private lemma truncate (U u : ℝ) (hu : (16:ℝ)^4 ≤ U) :
    let D := U*Real.log U^2
    let n := ⌊Real.logb 2 D⌋₊+1
    let G := ClosePairs.zset (4*D)
    ‖TriD04cV2Proof.F U u - ∑ p ∈ grid G n, term U u p‖ ≤ tailCost := by
  intro D n G
  have lu := Real.log_le_log (by norm_num : (0:ℝ) < 2^16)
    (show (2:ℝ)^16 ≤ U by norm_num at hu ⊢; exact hu)
  rw [Real.log_pow] at lu
  norm_num at lu
  have hD : 1 ≤ D := by
    have h : 1 ≤ Real.log U := by linarith [Real.log_two_gt_d9]
    exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ h)
  obtain ⟨lo,hi⟩ := logCut D hD
  let b := fun p : ℝ × ℝ => if p ∈ grid G n then term U u p else 0
  let a := fun p : ℝ × ℝ => term U u p - b p
  have hsum : Summable major := by
    have m : Summable mass := TriD04cV2Proof.weight_square
    exact (m.mul_of_nonneg m massPos massPos).mul_left (1620:ℝ)
  have point (p : ℝ × ℝ) : ‖a p‖ ≤ major p := by
    by_cases he : p ∈ grid G n
    · simpa only [a,b,ite_eq_left he,sub_self,norm_zero] using majorPos p
    simp only [a,b,ite_eq_right he,sub_zero,term,norm_mul,TriD04cV2Proof.e,
      Complex.norm_exp,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_im,
      zero_mul,mul_zero,sub_zero,Real.exp_zero,mul_one]
    by_cases hp : ClosePairs.active p
    · refine pairSmall U p hu ?_
      by_contra! h
      have htop : p.1+p.2 < 2*(2:ℝ)^n := by unfold n; exact h.2.trans_le (mul_le_mul_of_nonneg_left lo (by norm_num))
      have hh : p.1+p.2 ≤ 4*D := by unfold n at htop; linarith only [htop,hi]
      exact he (mem_filter.mpr ⟨ClosePairs.pgrid hp hh, h.1, htop⟩)
    · have hz : TriD04cV2Proof.pairC U p = 0 := ClosePairs.inactive_zero U hp
      rw [hz,norm_zero]
      exact majorPos p
  have hs : Summable (fun p => ‖a p‖) :=
    Summable.of_nonneg_of_le (fun p => norm_nonneg _) point hsum
  have hb : HasSum b (∑ p ∈ grid G n, term U u p) := by
    have h : HasSum b (∑ p ∈ grid G n, b p) :=
      hasSum_sum_of_ne_finset_zero (fun p h => ite_eq_right h)
    rw [sum_congr (show grid G n = grid G n from rfl) (fun p hp => show b p = term U u p from ite_eq_left hp)] at h
    exact h
  have ht : HasSum (term U u) ((∑' p, a p) + ∑ p ∈ grid G n, term U u p) := by
    simpa only [a,sub_add_cancel] using hs.of_norm.hasSum.add hb
  change ‖(∑' p, term U u p) - _‖ ≤ _
  rw [ht.tsum_eq,add_sub_cancel_right]
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum point hsum)

private noncomputable def raw (U u : ℝ) (y z : ℝ) : ℂ :=
  ((TriD04cV2Proof.mult y*TriD04cV2Proof.mult z:ℕ):ℂ)*(Real.exp (-(y+z)/U):ℂ)*
    Complex.Gamma (TriD04cV2Local.rho y)*Complex.Gamma (TriD04cV2Local.rho z)/
    Complex.Gamma (1+TriD04cV2Local.rho y+TriD04cV2Local.rho z)*
    TriD04cV2Proof.e ((y+z)*Real.log u)

private noncomputable def value (n : ℕ) (G : Finset ℝ) (U u : ℝ) (r : ℕ) : ℝ :=
  if r < n then
    2*(∑ y ∈ G, ∑ z ∈ G, if (2:ℝ)^r ≤ (y+z)/2 ∧ (y+z)/2 < 2*(2:ℝ)^r then
      raw U u y z else 0).re
  else 0

private lemma matchBand (T : ℝ) (n : ℕ) (U u : ℝ) (r : ℕ) :
    value n (ClosePairs.zset T) U u r =
      if r < n then block (ClosePairs.zset T) U u r else 0 := by
  unfold value block
  split_ifs with h
  · apply congrArg (fun c : ℂ => 2*c.re)
    refine sum_congr rfl fun y hy => sum_congr rfl fun z hz => ?_
    have hpos := And.intro (ClosePairs.zmem.mp hy).1.1 (ClosePairs.zmem.mp hz).1.1
    simp only [term,TriD04cV2Proof.pairC,ite_eq_left hpos,raw]
  · rfl

private lemma allBlocks (T : ℝ) (n : ℕ) (U u : ℝ) :
    (∑ r ∈ range (2^Nat.clog 2 n), value n (ClosePairs.zset T) U u (0*2^Nat.clog 2 n+r)) =
       2*(∑ p ∈ grid (ClosePairs.zset T) n, term U u p).re := by
  simpa only [Nat.zero_mul, Nat.zero_add, matchBand] using
    (show (∑ r ∈ range (2^Nat.clog 2 n), if r < n then block (ClosePairs.zset T) U u r else 0)
         = _ from collapse (ClosePairs.zset T) n U u)

private lemma assemble (N : ℕ) (A K : ℝ) (hn : 16 ≤ N) (ha : 0 < A)
    (hk : |tri N - 2*(N:ℝ)*(TriD04cV2Proof.F ((N:ℝ)^4) N).re| ≤ K*N*(Real.log N)^2)
    (hb : let U := (N:ℝ)^4
          let D := U*Real.log U^2
          let n := ⌊Real.logb 2 D⌋₊+1
          let G := ClosePairs.zset (4*D)
          let L := Nat.clog 2 n
          |∑ r ∈ range (2^L), value n G U N (0*2^L+r)| ≤ A*(Real.log N)^2/(1+(L:ℝ))^2) :
    |tri N| ≤ (K+A+2*tailCost)*N*(Real.log N)^2 := by
  let U := (N:ℝ)^4
  let D := U*Real.log U^2
  let n := ⌊Real.logb 2 D⌋₊+1
  let G := ClosePairs.zset (4*D)
  let L := Nat.clog 2 n
  have hU : (16:ℝ)^4 ≤ U := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hn) 4
  let P := ∑ p ∈ grid G n, term U N p
  let F := TriD04cV2Proof.F U N
  have t : |F.re-P.re| ≤ tailCost := by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (truncate U N hU)
  have b : |2*P.re| ≤ A*(Real.log N)^2 := by
    have b1 : |2*P.re| ≤ A*(Real.log N)^2/(1+(L:ℝ))^2 := by
      unfold P G
      rw [← allBlocks]
      exact hb
    exact b1.trans (div_le_self (by positivity) (one_le_pow₀ (le_add_of_nonneg_right (by positivity))))
  have tc : 0 ≤ tailCost := (abs_nonneg _).trans t
  have tl : tailCost ≤ tailCost*(Real.log N)^2 := by
    have q := Real.log_le_log (by norm_num : (0:ℝ)<2^4) (show (2:ℝ)^4 ≤ N by norm_num; exact hn)
    rw [Real.log_pow] at q
    norm_num at q
    exact le_mul_of_one_le_right tc (one_le_pow₀ (by linarith [Real.log_two_gt_d9]))
  have bf : |2*F.re| ≤ A*(Real.log N)^2+2*tailCost*(Real.log N)^2 := by
    obtain ⟨b₁,b₂⟩ := abs_le.mp b
    obtain ⟨t₁,t₂⟩ := abs_le.mp t
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have v := mul_le_mul_of_nonneg_left bf (Nat.cast_nonneg N)
  change |tri N - 2*(N:ℝ)*F.re| ≤ _ at hk
  have w := abs_add_le (tri N - 2*(N:ℝ)*F.re) (2*(N:ℝ)*F.re)
  rw [sub_add_cancel] at w
  refine w.trans ?_
  rw [mul_comm (2:ℝ) (N:ℝ),mul_assoc (N:ℝ),abs_mul (N:ℝ), Nat.abs_cast]
  rw [mul_comm (2:ℝ) (N:ℝ),mul_assoc (N:ℝ)] at hk
  exact (add_le_add hk v).trans_eq (by ring)

private lemma extend (f : ℕ → ℝ) (K : ℝ)
    (h : ∀ n : ℕ, 16 ≤ n → f n ≤ K*n*(Real.log n)^2) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → f n ≤ c*n*(Real.log n)^2 := by
  let b (n : ℕ) := |f n / ((n:ℝ)*(Real.log n)^2)|
  let c := |K| + 1 + ∑ n ∈ range 16, b n
  have nz : 0 ≤ ∑ n ∈ range 16, b n := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨c, by unfold c; positivity, ?_⟩
  intro n hn
  by_cases q : 16 ≤ n
  · refine (h n q).trans ?_
    have le : K ≤ c := by unfold c; linarith [le_abs_self K]
    gcongr
  · have hn' : (1:ℝ) < n := by exact_mod_cast (show 1<n by omega)
    have hp := Real.log_pos hn'
    rw [mul_assoc c, ← div_le_iff₀ (by positivity)]
    have l : b n ≤ ∑ i ∈ range 16, b i :=
      single_le_sum (f := b) (fun i _ => abs_nonneg _) (mem_range.mpr (by omega : n<16))
    exact (le_abs_self _).trans (l.trans (le_add_of_nonneg_left (by positivity)))

end Qt
open Qt



theorem Conjectures.TriangleLogSaving.Q12 : ((
  RiemannHypothesis →
  let ρ : ℝ → ℂ := fun y => (1/2:ℂ)+(y:ℂ)*Complex.I
  let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta (ρ y)
  let full : Set ℝ → Finset ℝ → Prop := fun I Γ =>
    ∀ y : ℝ, y ∈ Γ ↔ y ∈ I ∧ 0 < mult y
  let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x:ℂ))
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 16 ≤ N →
  let U := (N:ℝ)^4
  let D := U*Real.log U^2
  let n := ⌊Real.logb 2 D⌋₊ + 1
  let L := Nat.clog 2 n
  ∀ Γ : Finset ℝ, full (Set.Ioc 0 (4*D)) Γ →
  let value : ℕ → ℝ := fun r =>
   if r < n then
    let T := (2:ℝ)^r
    2*(∑ y ∈ Γ, ∑ z ∈ Γ, if T ≤ (y+z)/2 ∧ (y+z)/2 < 2*T then
      ((mult y*mult z:ℕ):ℂ)*(Real.exp (-(y+z)/U):ℂ)*
      Complex.Gamma (ρ y)*Complex.Gamma (ρ z)/Complex.Gamma (1+ρ y+ρ z)*
      e ((y+z)*Real.log N) else 0).re
   else 0
  ∀ j : ℕ, j ≤ L → ∀ m : ℕ, m < 2^(L-j) →
   |∑ r ∈ Finset.range (2^j), value (m*2^j+r)| ≤ C*Real.log N^2/(1+(j:ℝ))^2
) →
(
  RiemannHypothesis →
    let z : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n - 1
    let S : ℕ → ℝ := fun N =>
      ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N - a), z a * z b
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      |S N| ≤ C * (N : ℝ) * (Real.log (N : ℝ)) ^ 2
)) := by
  intro h rh
  obtain ⟨A, hA, hBlock⟩ := h rh
  obtain ⟨K, _, hK⟩ := compareS rh
  apply Qt.extend (fun n => |tri n|) (K+A+2*tailCost)
  intro N hn
  refine assemble N A K hn hA (hK N hn) ?_
  let U := (N:ℝ)^4
  let D := U*Real.log U^2
  let n := ⌊Real.logb 2 D⌋₊+1
  let L := Nat.clog 2 n
  exact hBlock N hn (ClosePairs.zset (4*D)) (fun _ => ClosePairs.zmem) L le_rfl 0 (by positivity)
