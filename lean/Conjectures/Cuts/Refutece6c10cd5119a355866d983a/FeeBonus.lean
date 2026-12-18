import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.SLargePrime
import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.Short

/-
Adapted from helpscott/erdos-672-lean d0ccc2c54899f5123578501929eca24dfcf9ae2e
(Next672 and Step672; parts adapt openai/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0,
and herakles-dev/erdos672-four-squares-lean 68adec55180c6103ac5511a5c91c84b25a5044f9, Apache-2.0).
SPDX-License-Identifier: Apache-2.0
Changes for Goldbach: port to v4.36.0, merge modules, use the accepted Oai14Beal modules.
-/

section

noncomputable section
namespace Next672
namespace AP

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
lemma square_margin {n j : ℕ} (hn : 74≤n) (hu : n≤109) (hj : j≤34) :
    n^n*(n*2^n)*j.lcmUpto^2 < (max (3*n) (j^2))^n := by
  have check : ∀ i : Fin 110, 74 ≤ i.val → ∀ k : Fin 35,
      i.val^i.val*(i.val*2^i.val)*k.val.lcmUpto^2 < (max (3*i.val) (k.val^2))^i.val :=
    by decide +kernel
  exact check ⟨n,by omega⟩ hn ⟨j,by omega⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem bigger_square (P : AP) (hw : P.IsPower 2) (hn : 74≤P.n) (hu : P.n≤109) :
    P.BigFactor := by
  by_contra hb
  let A : Step672.AP := ⟨P.a,P.d,P.n,P.ha,P.hd,by omega,P.cop⟩
  have w : A.IsPower 2 := hw
  have f : ¬ A.BigFactor := hb
  have lo : 74≤A.n := hn
  have hi : A.n≤109 := hu
  have us : A.top.sqrt≤34 := by
    have sm := A.top_small f
    have u := sm.trans (Nat.pow_le_pow_left hi 3)
    by_contra! neg
    have lt := (Nat.pow_le_pow_left (show 35≤A.top.sqrt by omega) 2).trans
      (show A.top.sqrt^2 ≤ A.top by rw [sq];exact Nat.sqrt_le _)
    have := Nat.pow_le_pow_left lt 2
    omega
  have tp := A.n_pos
  have t : A.n.factorial*(max (3*A.n) (A.top.sqrt^2))^A.n ≤ A.n^A.n*A.total := by
    rcases le_total (3*A.n) (A.top.sqrt^2) with l|l
    · rw [max_eq_right l]
      have d : A.top.sqrt^2 ≤ A.top := by rw [sq];exact Nat.sqrt_le _
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left d _)).trans A.elementary_product
    · rw [max_eq_left l,mul_pow]
      have m := Nat.mul_le_mul_left (A.n^A.n) (A.square_min_total w f)
      exact (by convert m using 1; ring)
  have up := t.trans (Nat.mul_le_mul_left _ (A.parity_bound w))
  have g := Nat.mul_lt_mul_of_pos_left (square_margin lo hi us) (Nat.factorial_pos A.n)
  apply g.not_ge
  convert up using 1
  ring
end AP
end Next672
end

end

section

noncomputable section
namespace Next672
open Finset Real
open Step672 (metric metric_det metric_quad)
open OAI.NumberTheory.Beal.Spectral

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
def sag (n i : ℕ) : ℝ := (i:ℝ) * ((n:ℝ)-i) / (n:ℝ)^2
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
def bonus (n i : ℕ) : ℝ := sag n i + (sag n i)^2

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
lemma sag_bounds {n i : ℕ} (hn : 0<n) (hi : i≤n) : 0 ≤ sag n i ∧ sag n i ≤ 1/4 := by
  have hei : (i:ℝ) ≤ n := by exact_mod_cast hi
  unfold sag
  constructor
  · exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hei)) (by positivity)
  · rw [div_le_iff₀ (by positivity)]; nlinarith only [sq_nonneg ((n:ℝ)-2*i)]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
lemma bonus_bounds {n i : ℕ} (hn : 0<n) (hi : i≤n) :
    0 ≤ bonus n i ∧ bonus n i ≤ 5/16 := by
  have h := sag_bounds hn hi
  unfold bonus
  constructor <;> nlinarith

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
lemma log_bonus {u : ℝ} (ha : 0≤u) (hb : u≤1/4) :
    log (1-2*u) / 2 ≤ -(u+u^2) := by
  have he : |2*u| < 1 := by rw [abs_of_nonneg (by positivity : 0≤2*u)];linarith
  have h := sum_le_hasSum (range 2) (fun i _ => by positivity)
    (Real.hasSum_pow_div_log_of_abs_lt_one he)
  norm_num [sum_range_succ] at h
  linarith

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
lemma fee_bonus (F : Flag) {i n : ℕ} {S : ℝ} (hx : F.α 0 = -(i : ℤ)) (hy : F.α 1 = 1)
    (hn : 0 < n) (hi : i ≤ n) (hs : 0 < S) :
    F.fee (metric n S) ≤ log n / 2 - bonus n i := by
  have hn' : 0 < (n:ℝ) := by positivity
  let Q := (i:ℝ)^2 + ((n:ℝ)-i)^2
  obtain ⟨ha,hb⟩ := sag_bounds hn hi
  have e : Q = (n:ℝ)^2*(1-2*sag n i) := by
    unfold Q sag; field_simp;ring
  have h₀ : 0 < 1-2*sag n i := by linarith
  have hq : 0<Q := by rw [e];positivity
  have hl : log Q = 2*log n + log (1-2*sag n i) := by
    rw [e,log_mul (by positivity) h₀.ne',log_pow];norm_num
  unfold Flag.fee
  dsimp only
  rw [metric_det, metric_quad F hx hy, Complex.norm_of_nonneg (sq_nonneg _),
    Complex.norm_of_nonneg]
  · change log (((n:ℝ)*S)^2) / 4 + log ((Q*S)/((n:ℝ)*S)^2) / 2 ≤ _
    rw [log_div (by positivity) (by positivity),log_pow,log_mul hn'.ne' hs.ne',
      log_mul hq.ne' hs.ne',hl]
    unfold bonus
    norm_num
    linarith only [log_bonus ha hb]
  · exact le_of_lt (div_pos (mul_pos hq hs) (by positivity))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
lemma moments (n : ℕ) :
    (∑ i ∈ range (n+1), (i:ℝ)) = (n:ℝ)*(n+1)/2 ∧
    (∑ i ∈ range (n+1), (i:ℝ)^3) = (n:ℝ)^2*(n+1)^2/4 ∧
    (∑ i ∈ range (n+1), (i:ℝ)^4) =
      (n:ℝ)*(n+1)*(2*n+1)*(3*(n:ℝ)^2+3*n-1)/30 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ _ (n+1),sum_range_succ _ (n+1),sum_range_succ _ (n+1),
      ih.1,ih.2.1,ih.2.2]
    push_cast
    exact ⟨by ring,by ring,by ring⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
lemma bonus_sum (n : ℕ) (hn : 10 ≤ n) :
    ((n:ℝ)/5-0.02) ≤ ∑ i ∈ range (n+1), bonus n i := by
  have hx : 10 ≤ (n:ℝ) := by exact_mod_cast hn
  have he : 0 < (n:ℝ) := by linarith
  have e : (∑ i ∈ range (n+1), bonus n i)*(n:ℝ)^4 =
      (n:ℝ)^5/5 - (n:ℝ)^3/6 - (n:ℝ)/30 := by
    rw [sum_mul]
    have t (i : ℕ) : bonus n i*(n:ℝ)^4 =
        (i:ℝ)*(n:ℝ)^3 - (i:ℝ)^3*(2*n)+(i:ℝ)^4 := by
      unfold bonus sag
      field_simp;ring
    simp only [t,sum_add_distrib,sum_sub_distrib,←sum_mul,(moments n).1,
      (moments n).2.1,(moments n).2.2]
    ring
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<(n:ℝ)^4)
  rw [e]
  have h : (n:ℝ) ≤ (n:ℝ)^3 := by
    simpa using pow_le_pow_right₀ (show (1:ℝ)≤n by linarith) (by decide : 1≤3)
  linarith only [h,mul_le_mul_of_nonneg_right hx (by positivity : (0:ℝ) ≤ (n:ℝ)^3)]

end Next672
end

end
