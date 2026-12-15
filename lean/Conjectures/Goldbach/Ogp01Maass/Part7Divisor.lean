import Conjectures.Goldbach.Ogp01Maass.Part6Sieve

open Finset Filter
open ArithmeticFunction hiding log
noncomputable section
namespace MaassReduction
namespace Divisor

def U (M : ℕ) (Q : Finset ℕ) := unmarked (Icc 1 M) Q

lemma divides_mem {n M d : ℕ} {Q : Finset ℕ} (hn : n ∈ U M Q) (hd : d ∈ n.divisors) :
    d ∈ U M Q := by
  obtain ⟨hl,ht⟩ := mem_filter.mp hn
  have he := Nat.dvd_of_mem_divisors hd
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
    (Nat.le_of_dvd (mem_Icc.mp hl).1 he).trans (mem_Icc.mp hl).2⟩,?_⟩
  refine Nat.eq_zero_of_le_zero (le_trans (card_le_card ?_) ht.le)
  intro p hp
  exact mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.trans he⟩

open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux

def D (k n : ℕ) := Conjectures.Goldbach.Ogp12DiagonalWeighted_aux.tau n ^ k

lemma Dpos (k n : ℕ) : 0 ≤ D k n := by
  unfold D Conjectures.Goldbach.Ogp12DiagonalWeighted_aux.tau
  positivity

lemma Dmul (k m n : ℕ) : D k (m*n) ≤ D k m * D k n := by
  unfold D
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by unfold Conjectures.Goldbach.Ogp12DiagonalWeighted_aux.tau; positivity)
    (tau_submul m n) _

-- Convolution on a divisor-closed set, with the complementary variable unrestricted.
lemma fibre (M : ℕ) (Q : Finset ℕ) (w : ℕ → ℕ → ℝ) (hw : ∀ d m, 0 ≤ w d m) :
    ∑ n ∈ U M Q, ∑ d ∈ n.divisors, w d (n/d) ≤
    ∑ m ∈ U M Q, ∑ d ∈ Icc 1 (M/m), w d m := by
  let s := (U M Q).sigma (fun m => Icc 1 (M/m))
  let f : (Σ _m : ℕ, ℕ) → ℕ := fun t => t.2 * t.1
  let W : (Σ _m : ℕ, ℕ) → ℝ := fun t => w t.2 t.1
  refine le_trans (b := ∑ t ∈ s, W t) ?_ (le_of_eq (sum_sigma _ _ _))
  refine le_trans (b := ∑ n ∈ U M Q, ∑ t ∈ s with f t = n, W t) ?_ ?_
  · refine sum_le_sum fun n hn => ?_
    let g : ℕ → (Σ _m : ℕ, ℕ) := fun d => ⟨n/d,d⟩
    have hi : Set.InjOn g n.divisors := fun _ _ _ _ h => congrArg Sigma.snd h
    change ∑ d ∈ n.divisors, W (g d) ≤ _
    rw [← sum_image hi]
    refine sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr ?_) (fun _ _ _ => hw _ _)
    intro d hd
    have he := Nat.dvd_of_mem_divisors hd
    have hd' := Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd he,(Nat.mem_divisors.mp hd).2⟩
    refine mem_filter.mpr ⟨mem_sigma.mpr ⟨divides_mem hn hd',mem_Icc.mpr
      ⟨Nat.pos_of_mem_divisors hd,?_⟩⟩,Nat.mul_div_cancel' he⟩
    apply (Nat.le_div_iff_mul_le (Nat.pos_of_mem_divisors hd')).mpr
    exact (Nat.mul_div_cancel' he).trans_le (mem_Icc.mp (mem_filter.mp hn).1).2
  · rw [sum_fiberwise_eq_sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => hw _ _)

def ppCost (k : ℕ) : ℝ := (4:ℝ)^k * Real.exp 1 * k.factorial

lemma pp_bound (k : ℕ) {d M : ℕ} (hd : d ≤ M) (hpp : IsPrimePow d) :
    D k d ≤ ppCost k * Real.sqrt M := by
  obtain ⟨p,j,hp,_,rfl⟩ := (isPrimePow_nat_iff _).mp hpp
  have hm : (0:ℝ) < M := Nat.cast_pos.mpr ((pow_pos hp.pos j).trans_le hd)
  have hlog := Real.log_le_log (by positivity : 0 < (2:ℝ)^j)
    (show (2:ℝ)^j ≤ (M:ℝ) by exact_mod_cast (Nat.pow_le_pow_left hp.two_le j).trans hd)
  rw [Real.log_pow] at hlog
  let t := Real.log M * (1/2) + 1
  have hle : (j:ℝ)+1 ≤ 4*t := by
    unfold t
    nlinarith [Nat.cast_nonneg (α := ℝ) j,Real.log_two_gt_d9]
  have ht : 0 ≤ t := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hs := (div_le_iff₀ (by positivity : 0 < (k.factorial:ℝ))).mp
    (Real.pow_div_factorial_le_exp t ht k)
  unfold D Conjectures.Goldbach.Ogp12DiagonalWeighted_aux.tau
  rw [Nat.divisors_prime_pow hp, card_map, card_range, Nat.cast_add, Nat.cast_one]
  refine (pow_le_pow_left₀ (by positivity) hle k).trans ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (4:ℝ)^k)).trans_eq ?_
  unfold t ppCost
  rw [Real.exp_add,Real.sqrt_eq_rpow,Real.rpow_def_of_pos hm]
  ring

-- Chebyshev bounds the nonprime part by a constant times the square root.
lemma weighted_psi (k : ℕ) : ∃ A : ℝ, 0 < A ∧ ∀ M : ℕ,
    (∑ d ∈ Icc 1 M, D k d * vonMangoldt d) ≤ A*M := by
  obtain ⟨B,hB⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hc : 0 < ppCost k := by unfold ppCost; positivity
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 4)
  refine ⟨2^k * (Real.log 4 + 4) + ppCost k * |B|, by positivity, fun M => ?_⟩
  have hI : Icc 1 M = Ioc 0 ⌊(M:ℝ)⌋₊ := by ext; simp; omega
  rw [hI, ← sum_filter_add_sum_filter_not _ Nat.Prime]
  let S := Ioc 0 ⌊(M:ℝ)⌋₊
  have hp : (∑ d ∈ S with d.Prime, D k d * vonMangoldt d) ≤
      2^k * ((Real.log 4 + 4) * M) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg M)) (by positivity))
    unfold Chebyshev.psi
    rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset Nat.Prime S)
      (fun _ _ _ => mul_nonneg (by positivity) vonMangoldt_nonneg))
    refine sum_le_sum fun d hd => ?_
    have hd' := (mem_filter.mp hd).2
    have he : D k d = 2^k := by
      unfold D Conjectures.Goldbach.Ogp12DiagonalWeighted_aux.tau
      have hr := Nat.divisors_prime_pow hd' 1
      rw [pow_one] at hr
      rw [hr,card_map,card_range]
      norm_num
    rw [he]
  have hq : (∑ d ∈ S with ¬d.Prime, D k d * vonMangoldt d) ≤
      ppCost k * Real.sqrt M * (|B| * Real.sqrt M) := by
    have hb := (hB M).trans (mul_le_mul_of_nonneg_right (le_abs_self B) (Real.sqrt_nonneg _))
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime] at hb
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun d hd => ?_
    by_cases hpp : IsPrimePow d
    · exact mul_le_mul_of_nonneg_right (pp_bound k (by
        simpa using (mem_Ioc.mp (mem_filter.mp hd).1).2) hpp) vonMangoldt_nonneg
    · rw [vonMangoldt_eq_zero_iff.mpr hpp,mul_zero,mul_zero]
  refine (add_le_add hp hq).trans_eq ?_
  rw [mul_mul_mul_comm (ppCost k),Real.mul_self_sqrt (Nat.cast_nonneg _)]
  ring

-- The fibre count adapts harmonic_step from Ogp12DiagonalWeighted.Progressions
-- to the divisor-closed set of unmarked integers.
lemma harmonic_unmarked_step (M k : ℕ) (Q : Finset ℕ) :
    (∑ n ∈ U M Q, D (k+1) n / n) ≤ (∑ n ∈ U M Q, D k n / n)^2 := by
  let S := U M Q
  let idx (p : ℕ × ℕ) := p.1 * p.2
  let w (n : ℕ) := D k n / n
  have hw (n : ℕ) : 0 ≤ w n := div_nonneg (Dpos _ _) (Nat.cast_nonneg _)
  have hcard (n : ℕ) (hn : n ∈ S) : n.divisors.card ≤
      ((S ×ˢ S).filter fun p => idx p = n).card := by
    refine card_le_card_of_injOn (fun d => (d, n / d)) (fun d hd => ?_)
      (fun _ _ _ _ he => congrArg Prod.fst he)
    have hd' := Nat.dvd_of_mem_divisors hd
    exact mem_filter.mpr ⟨mem_product.mpr ⟨divides_mem hn hd, divides_mem hn (Nat.mem_divisors.mpr
      ⟨Nat.div_dvd_of_dvd hd', (Nat.mem_divisors.mp hd).2⟩)⟩, Nat.mul_div_cancel' hd'⟩
  calc
    _ ≤ ∑ n ∈ S, ∑ p ∈ S ×ˢ S with idx p = n, w n := by
      refine sum_le_sum fun n hn => ?_
      rw [sum_const, nsmul_eq_mul, D, pow_succ', mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcard n hn)) (hw n)
    _ = ∑ p ∈ S ×ˢ S with idx p ∈ S, w (idx p) :=
      sum_fiberwise_eq_sum_filter' _ _ idx w
    _ ≤ ∑ p ∈ S ×ˢ S, w p.1 * w p.2 := by
      refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => hw _)).trans ?_
      refine sum_le_sum fun p _ => ?_
      dsimp only [w, idx]
      rw [div_mul_div_comm, Nat.cast_mul]
      exact div_le_div_of_nonneg_right (Dmul _ _ _) (by positivity)
    _ = _ := by rw [sum_product, sq, sum_mul_sum]

lemma restricted_harmonic (k : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, (∑ m ∈ U ⌊2*X⌋₊ (pool X), D k m / m) ≤ Real.log X ^ δ := by
  induction k generalizing δ with
  | zero =>
    have h := harmonic_unmarked hd
    simpa only [U,D,pow_zero,one_div] using h
  | succ k ih =>
    filter_upwards [ih (show 0 < δ/2 by positivity),eventually_gt_atTop 1] with X hw hx
    refine (harmonic_unmarked_step _ k _).trans (le_trans (pow_le_pow_left₀
      (sum_nonneg fun n _ => div_nonneg (Dpos _ _) (Nat.cast_nonneg _)) hw 2) ?_)
    rw [sq, ← Real.rpow_add (Real.log_pos hx),add_halves]

lemma log_sum {k M : ℕ} {A : ℝ} (Q : Finset ℕ) (hA : 0 < A)
    (ha : ∀ Y : ℕ, (∑ d ∈ Icc 1 Y, D k d * vonMangoldt d) ≤ A*Y) :
    (∑ n ∈ U M Q, D k n * Real.log n) ≤ A*M * ∑ m ∈ U M Q, D k m / m := by
  let w := fun d m => D k d * vonMangoldt d * D k m
  refine le_trans ?_ ((fibre M Q w (fun d m => mul_nonneg
    (mul_nonneg (Dpos _ _) vonMangoldt_nonneg) (Dpos _ _))).trans ?_)
  · refine sum_le_sum fun n _ => ?_
    rw [← vonMangoldt_sum, mul_sum]
    refine sum_le_sum fun d hd => ?_
    have h := Dmul k d (n/d)
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)] at h
    exact (mul_le_mul_of_nonneg_right h vonMangoldt_nonneg).trans_eq (by unfold w; ring)
  · rw [mul_sum]
    refine sum_le_sum fun m _ => ?_
    unfold w
    rw [← sum_mul]
    refine (mul_le_mul_of_nonneg_right (ha _) (Dpos k m)).trans ?_
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Nat.cast_div_le hA.le)
      (Dpos k m)).trans_eq (by ring)

lemma log_bound {k : ℕ} {A X : ℝ} (Q : Finset ℕ) (hA : 0 < A) (hx : 1 < X)
    (ha : ∀ Y : ℕ, (∑ d ∈ Icc 1 Y, D k d * vonMangoldt d) ≤ A*Y) :
    (∑ n ∈ U ⌊2*X⌋₊ Q, D k n) * Real.log X ≤
      (2*A+1)*X * ∑ m ∈ U ⌊2*X⌋₊ Q, D k m / m := by
  let S := U ⌊2*X⌋₊ Q
  let H := ∑ m ∈ S, D k m / m
  have hx0 : 0 < X := by linarith
  have hH : 0 ≤ H := sum_nonneg fun _ _ => div_nonneg (Dpos _ _) (Nat.cast_nonneg _)
  calc
    _ ≤ (∑ n ∈ S, D k n * Real.log n) + X * H := by
      unfold H
      rw [sum_mul,mul_sum,← sum_add_distrib]
      refine sum_le_sum fun n hn => ?_
      have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr (mem_Icc.mp (mem_filter.mp hn).1).1
      have hu : Real.log X ≤ Real.log n + X/n := by
        have ht := Real.log_le_sub_one_of_pos (div_pos hx0 hn0)
        rw [Real.log_div hx0.ne' hn0.ne'] at ht
        linarith
      exact (mul_le_mul_of_nonneg_left hu (Dpos k n)).trans_eq (by ring)
    _ ≤ A*(2*X)*H + X*H := by
      exact add_le_add_left ((log_sum Q hA ha).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) hA.le) hH)) _
    _ = _ := by change A*(2*X)*H + X*H = (2*A+1)*X*H; ring

end Divisor

theorem divisor_bound {C ε : ℝ} (hC : 1 ≤ C) (he : 0 < ε) :
    ∀ᶠ X : ℝ in Filter.atTop, ∑ t ∈ unmarked (Icc 1 ⌊2*X⌋₊) (pool X), tau C t ^ 2 ≤
      X * Real.log X ^ (-1+ε) := by
  let j := ⌈C-1⌉₊
  have hj : C ≤ j + (1:ℝ) := by linarith [show C-1 ≤ j by exact Nat.le_ceil _]
  let k := j * 2
  obtain ⟨A,hA,ha⟩ := Divisor.weighted_psi k
  have he' : 0 < ε/2 := by positivity
  filter_upwards [eventually_gt_atTop 1, Divisor.restricted_harmonic k he',
    (tendsto_rpow_atTop he').comp Real.tendsto_log_atTop |>.eventually_ge_atTop (2*A+1)]
    with X hx hh hcost
  have hl := Real.log_pos hx
  have hx0 : 0 < X := by linarith
  change 2*A+1 ≤ Real.log X ^ (ε/2) at hcost
  apply le_of_mul_le_mul_right _ hl
  refine le_trans (b := (∑ n ∈ Divisor.U ⌊2*X⌋₊ (pool X), Divisor.D k n) * Real.log X)
    (mul_le_mul_of_nonneg_right (sum_le_sum ?_) hl.le) ?_
  · intro n hn
    unfold Divisor.D k
    rw [pow_mul]
    exact pow_le_pow_left₀ (tau_nonneg hC n) (MaassMode.weight_le hC hj
      (mem_Icc.mp (mem_filter.mp hn).1).1) 2
  · refine (Divisor.log_bound (pool X) hA hx ha).trans ?_
    calc
      _ ≤ (Real.log X ^ (ε/2))*X * Real.log X ^ (ε/2) :=
        (mul_le_mul_of_nonneg_left hh (by positivity)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcost hx0.le) (by positivity))
      _ = _ := by
        rw [mul_comm _ X, mul_assoc, ← Real.rpow_add hl, mul_assoc,
          ← Real.rpow_add_one hl.ne',show ε/2+ε/2 = -1+ε+1 by ring]

end MaassReduction
end
