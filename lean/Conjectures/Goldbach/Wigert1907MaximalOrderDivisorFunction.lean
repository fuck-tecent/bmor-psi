import Mathlib

open Finset Filter Real
open scoped Topology

namespace Conjectures.Goldbach

private theorem factor_log_sum {n : ℕ} (hn : n ≠ 0) :
    (∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * log p) = log n := by
  have e := congrArg (fun z : ℕ => log (z : ℝ)) (Nat.prod_primeFactors_pow_factorization hn)
  push_cast at e
  rw [Real.log_prod (fun p hp => pow_ne_zero _ (Nat.cast_ne_zero.mpr
    (Nat.prime_of_mem_primeFactors hp).ne_zero))] at e
  simpa only [Real.log_pow] using e.symm

private theorem logd_est {n : ℕ} (hn : n ≠ 0) {y : ℝ} (hy : 1 < y) :
    log (n.divisors.card : ℝ) ≤
      y * log (1 + log n / log 2) + (log 2 / log y) * log n := by
  classical
  let S := n.primeFactors
  let f (p : ℕ) := log ((n.factorization p : ℝ) + 1)
  let g (p : ℕ) := (n.factorization p : ℝ) * log p
  have sumg : (∑ p ∈ S, g p) = log n := factor_log_sum hn
  have sumf : log (n.divisors.card : ℝ) = ∑ p ∈ S, f p := by
    rw [Nat.card_divisors hn, Nat.cast_prod, Real.log_prod (by intros; positivity)]
    simp [S,f]
  have gn (p : ℕ) (hp : p ∈ S) : 0 ≤ g p := by
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
  have l2 : 0 < log 2 := Real.log_pos (by norm_num)
  have ly := Real.log_pos hy
  let A := log (1 + log n / log 2)
  have hA : 0 ≤ A := Real.log_nonneg (by
    have h := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn : (1:ℝ) ≤ n)
    linarith [div_nonneg h l2.le])
  have hpwise (p : ℕ) (hp : p ∈ S) :
      f p ≤ (if (p : ℝ) ≤ y then A else 0) + (log 2 / log y) * g p := by
    have hgp := gn p hp
    have hlog : log 2 ≤ log p := Real.log_le_log (by norm_num) (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le)
    by_cases h : (p : ℝ) ≤ y
    · rw [ite_eq_left h]
      have hle : g p ≤ log n := sumg ▸ single_le_sum gn hp
      have hb : (n.factorization p : ℝ) ≤ log n / log 2 := (le_div_iff₀ l2).2
        ((mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)).trans hle)
      exact (Real.log_le_log (by positivity) (by linarith : (n.factorization p : ℝ)+1 ≤ 1+log n/log 2)).trans
        (le_add_of_nonneg_right (mul_nonneg (div_nonneg l2.le ly.le) hgp))
    · rw [ite_eq_right h,zero_add]
      have ha (k : ℕ) : k+1 ≤ 2^k := by
        induction k with
        | zero => decide
        | succ k ih => rw [pow_succ]; omega
      have hp2 : (n.factorization p : ℝ)+1 ≤ (2 : ℝ)^(n.factorization p) := by exact_mod_cast ha _
      have hlf := Real.log_le_log (by positivity) hp2
      rw [Real.log_pow] at hlf
      apply hlf.trans
      have hlp : log y ≤ log p := Real.log_le_log (by linarith) (le_of_lt (lt_of_not_ge h))
      dsimp [g]; rw [div_mul_eq_mul_div, le_div_iff₀ ly]
      calc _ = (n.factorization p : ℝ) * log 2 * log y := rfl
           _ ≤ (n.factorization p : ℝ) * log 2 * log p := mul_le_mul_of_nonneg_left hlp (by positivity)
           _ = _ := by ring
  have hcard : ((S.filter (fun p : ℕ => (p:ℝ) ≤ y)).card : ℝ) ≤ y := by
    have sub : S.filter (fun p : ℕ => (p:ℝ) ≤ y) ⊆ Icc 1 ⌊y⌋₊ := by
      intro p hp
      obtain ⟨hp,hpy⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).one_le,Nat.le_floor hpy⟩
    have h := card_le_card sub
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at h
    exact (show ((S.filter (fun p : ℕ => (p:ℝ) ≤ y)).card : ℝ) ≤ ⌊y⌋₊ by exact_mod_cast h).trans
      (Nat.floor_le (by linarith))
  calc
    _ = ∑ p ∈ S, f p := sumf
    _ ≤ _ := sum_le_sum hpwise
    _ = ((S.filter (fun p : ℕ => (p:ℝ) ≤ y)).card : ℝ) * A + (log 2 / log y) * log n := by
      rw [sum_add_distrib, ← mul_sum, sumg, ← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ _ := by gcongr

private theorem wigUpper (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ((Nat.divisors n).card : ℝ) ≤
      (2 : ℝ) ^ ((1+ε)*log n / log (log n)) := by
  let a := 1 / (1 + ε/2)
  have ha : 0 < a := by dsimp [a]; positivity
  have ha1 : a < 1 := by dsimp [a]; rw [div_lt_one (by positivity)]; linarith
  have harel : (1 + ε/2)*a = 1 := by dsimp [a];field_simp
  have l2 : 0 < log 2 := Real.log_pos (by norm_num)
  have lim : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have small := (isLittleO_log_rpow_rpow_atTop 2 (sub_pos.mpr ha1)).bound
    (show 0 < ε*log 2/4 by positivity)
  filter_upwards [lim.eventually small,lim.eventually_ge_atTop 4, eventually_ge_atTop 2] with n hs hL hn
  let L := log (n:ℝ)
  change 4 ≤ L at hL
  have lp : 0 < L := by linarith
  have ll : 0 < log L := Real.log_pos (by linarith)
  have y1 : 1 < L ^ a := Real.one_lt_rpow (by linarith) ha
  have est := logd_est (n:=n) (by omega) y1
  change log (n.divisors.card : ℝ) ≤ L^a * log (1+L/log 2) + log 2 / log (L^a) * L at est
  rw [Real.log_rpow lp] at est
  have b : 1+L/log 2 ≤ L^2 := by
    have hdiv : L/log 2 ≤ 2*L := (div_le_iff₀ l2).mpr (by nlinarith [Real.log_two_gt_d9, mul_nonneg lp.le (show 0 ≤ log 2-1/2 by linarith [Real.log_two_gt_d9])])
    nlinarith [sq_nonneg (L-2)]
  have bm := Real.log_le_log (show 0 < 1+L/log 2 by positivity) b
  rw [Real.log_pow] at bm
  have main : (log L)^2 ≤ (ε*log 2/4) * L^(1-a) := by
    change ‖(log L)^(2:ℝ)‖ ≤ (ε*log 2/4)*‖L^(1-a)‖ at hs
    simpa only [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg (log L)),
      Real.norm_of_nonneg (Real.rpow_nonneg lp.le (1-a))] using hs
  have sm := mul_le_mul_of_nonneg_left main (Real.rpow_nonneg lp.le a)
  have powers : L^a * L^(1-a) = L := by rw [← Real.rpow_add lp];simp
  have sm' : L^a * (log L)^2 ≤ (ε*log 2/4)*L := by
    calc _ ≤ _ := sm
         _ = _ := by calc
           _ = (ε*log 2/4)*(L^a*L^(1-a)) := by ring
           _ = _ := by rw [powers]
  have bd : log 2/(a*log L)*L*log L = (1+ε/2)*log 2*L := by
    dsimp [a];field_simp [ll.ne',show 1+ε/2 ≠ 0 by positivity]
  have hh := mul_le_mul_of_nonneg_right est ll.le
  have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bm (Real.rpow_nonneg lp.le a)) ll.le
  have goal : log (n.divisors.card : ℝ) ≤ log 2*((1+ε)*L/log L) := by
    rw [← mul_div_assoc, le_div_iff₀ ll]
    nlinarith only [hh,hb,bd,sm',mul_nonneg (mul_nonneg hε.le l2.le) lp.le]
  calc
    _ = Real.exp (log (n.divisors.card : ℝ)) := (Real.exp_log (by exact_mod_cast
      (Finset.card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr (by omega)⟩ : 0 < n.divisors.card))).symm
    _ ≤ _ := (Real.exp_le_exp.mpr goal).trans_eq (Real.rpow_def_of_pos (by norm_num) _).symm

theorem Wigert1907MaximalOrderDivisorFunction :
letI := Classical.propDecidable;
∀ ε : ℝ, 0 < ε →
  (∃ N0 : ℕ, 16 ≤ N0 ∧
    ∀ n : ℕ, N0 ≤ n →
      ((Nat.divisors n).card : ℝ) ≤
        (2 : ℝ) ^ ((1 + ε) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))) ∧
  (∀ X0 : ℕ, ∃ n : ℕ, X0 ≤ n ∧ 16 ≤ n ∧
    (2 : ℝ) ^ ((1 - ε) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ≤
      ((Nat.divisors n).card : ℝ)) := by
  intro ε hε
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 (wigUpper ε hε)
  refine ⟨⟨max 16 N, le_max_left _ _,fun n hn => hN n ((le_max_right _ _).trans hn)⟩, ?_⟩
  intro X
  have hlim := Nat.tendsto_log_primorial_div_atTop.eventually
    (lt_mem_nhds (by norm_num : (1/2 : ℝ)<1))
  have hl : Tendsto (fun x : ℕ => log (x:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlarge := hl.eventually_ge_atTop (log 2/ε)
  obtain ⟨x,hx,hs,hg⟩ := (hlim.and (hlarge.and (eventually_ge_atTop (max 16 X)))).exists
  let m := primorial x
  have hxm : x ≤ m := le_primorial_self
  have x16 : 16 ≤ x := (le_max_left _ _).trans hg
  have hx0 : 0 < (x:ℝ) := by exact_mod_cast (by omega : 0 < x)
  have hm0 : m ≠ 0 := (primorial_pos x).ne'
  have xlog : 0 < log (x:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  have hb : (x:ℝ)/2 < log (m:ℝ) := by
    change 1/2 < log (m:ℝ)/(x:ℝ) at hx
    linarith [(lt_div_iff₀ hx0).mp hx]
  have hll : 0 < log (log (m:ℝ)) := Real.log_pos (by
    have : (16:ℝ) ≤ x := by exact_mod_cast x16
    linarith)
  have cmp := Real.log_le_log (show 0 < (x:ℝ)/2 by positivity) hb.le
  rw [Real.log_div hx0.ne' (by norm_num)] at cmp
  have cut : (1-ε)*log (x:ℝ) ≤ log (log (m:ℝ)) := by
    change log 2/ε ≤ log (x:ℝ) at hs
    nlinarith [(div_le_iff₀ hε).mp hs]
  have htheta := Chebyshev.theta_le_pi_mul_log x
  rw [Chebyshev.theta_eq_log_primorial] at htheta
  simp only [Nat.floor_natCast] at htheta
  have hpow : (1-ε)*log (m:ℝ) / log (log (m:ℝ)) ≤ (x.primeCounting : ℝ) := by
    apply (div_le_iff₀ hll).mpr
    by_cases he : 0 ≤ 1-ε
    · nlinarith only [mul_le_mul_of_nonneg_left htheta he,
        mul_le_mul_of_nonneg_left cut (Nat.cast_nonneg x.primeCounting)]
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge he) (by linarith)).trans (by positivity)
  have subset : x.primesLE ⊆ m.primeFactors := by
    intro p hp
    obtain ⟨hp2,hp1⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hp1,hp1.dvd_primorial_iff.mpr hp2,hm0⟩
  have cnt : 2^x.primeCounting ≤ m.divisors.card := by
    rw [← Nat.primesLE_card_eq_primeCounting, Nat.card_divisors hm0]
    calc
      _ ≤ (2:ℕ)^m.primeFactors.card := Nat.pow_le_pow_right (by decide) (card_le_card subset)
      _ = ∏ _p ∈ m.primeFactors, (2:ℕ) := by simp
      _ ≤ _ := prod_le_prod (fun p hp => by
        have h := Nat.mem_primeFactors.mp hp
        have hpos := Finsupp.mem_support_iff.mp (m.support_factorization.symm ▸ hp)
        omega)
  refine ⟨m, (le_max_right _ _).trans (hg.trans hxm), x16.trans hxm, ?_⟩
  calc
    _ ≤ (2:ℝ)^(x.primeCounting:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hpow
    _ = _ := Real.rpow_natCast _ _
    _ ≤ _ := by exact_mod_cast cnt

end Conjectures.Goldbach
