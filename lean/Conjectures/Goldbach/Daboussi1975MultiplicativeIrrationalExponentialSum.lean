import Mathlib

open Finset

namespace DaboussiPrimeDivisors

def hit (p n : ℕ) : ℝ := if p ∣ n then 1 else 0

noncomputable def omega (P : Finset ℕ) (n : ℕ) : ℝ := ∑ p ∈ P, hit p n

noncomputable def mass (P : Finset ℕ) : ℝ := ∑ p ∈ P, 1/(p:ℝ)

theorem mass_nonneg (P : Finset ℕ) : 0 ≤ mass P := sum_nonneg fun _ _ => by positivity

private theorem count (N d : ℕ) : ∑ n ∈ Icc 1 N, hit d n = ((N/d : ℕ) : ℝ) := by
  have h : (Icc 1 N).filter (fun n => d ∣ n) =
      (range N.succ).filter (fun n => n ≠ 0 ∧ d ∣ n) := by
    ext n
    simp only [mem_filter, mem_Icc, mem_range]
    omega
  rw [← Nat.card_multiples' N d, ← h]
  simp [hit, sum_boole]

private theorem count_upper (N d : ℕ) (hd : 0 < d) :
    ∑ n ∈ Icc 1 N, hit d n ≤ (N:ℝ)*(1/(d:ℝ)) := by
  rw [count,← div_eq_mul_one_div,le_div_iff₀ (by exact_mod_cast hd)]
  exact_mod_cast Nat.div_mul_le_self N d

private theorem count_lower (N d : ℕ) (hd : 0 < d) :
    (N:ℝ)*(1/(d:ℝ))-1 ≤ ∑ n ∈ Icc 1 N, hit d n := by
  rw [count,← div_eq_mul_one_div]
  have h := Nat.lt_mul_div_succ N hd
  have h' : (N:ℝ) ≤ ((N/d:ℕ)+1 : ℝ)*d := by
    exact_mod_cast (show N ≤ (N/d+1)*d by nlinarith)
  have hdiv := (div_le_iff₀ (by exact_mod_cast hd : (0:ℝ)<d)).2 h'
  linarith

private theorem mean_lower (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (N : ℕ) :
    (N:ℝ)*mass P-P.card ≤ ∑ n ∈ Icc 1 N, omega P n := by
  unfold mass omega
  rw [sum_comm (s := Icc 1 N),mul_sum]
  have h := sum_le_sum (s := P) (fun p hp => count_lower N p (hP p hp).pos)
  simpa only [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] using h

private theorem pair_upper (p q N : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) :
    ∑ n ∈ Icc 1 N, hit p n * hit q n ≤ (N:ℝ)*(1/p)*(1/q) +
      (if p = q then (N:ℝ)*(1/p) else 0) := by
  by_cases he : p=q
  · subst q
    have hh (n : ℕ) : hit p n * hit p n = hit p n := by unfold hit; split <;> simp
    simp only [hh, ↓reduceIte]
    linarith only [count_upper N p hp.pos,show 0 ≤ (N:ℝ)*(1/p)*(1/p) by positivity]
  · have hc : p.Coprime q := (Nat.coprime_primes hp hq).2 he
    have hh (n : ℕ) : hit p n * hit q n = hit (p*q) n := by
      unfold hit
      have hiff : p*q ∣ n ↔ p ∣ n ∧ q ∣ n :=
        ⟨fun h => ⟨(dvd_mul_right p q).trans h,(dvd_mul_left q p).trans h⟩,
          fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
      simp only [hiff]
      split_ifs <;> simp_all
    simp only [hh, ite_eq_right he,add_zero]
    have h := count_upper N (p*q) (Nat.mul_pos hp.pos hq.pos)
    push_cast at h
    convert h using 1
    ring

private theorem second_raw (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (N : ℕ) :
    (∑ n ∈ Icc 1 N, (omega P n)^2) ≤ (N:ℝ)*(mass P)^2+(N:ℝ)*mass P := by
  calc _ = ∑ p ∈ P, ∑ q ∈ P, ∑ n ∈ Icc 1 N, hit p n * hit q n := by
         simp only [omega,pow_two,sum_mul_sum]
         rw [sum_comm (s := Icc 1 N)]
         exact sum_congr rfl fun _ _ => sum_comm
       _ ≤ ∑ p ∈ P, ∑ q ∈ P, ((N:ℝ)*(1/p)*(1/q) + (if p=q then (N:ℝ)*(1/p) else 0)) :=
         sum_le_sum fun p hp => sum_le_sum fun q hq => pair_upper p q N (hP p hp) (hP q hq)
       _ = _ := by
         simp_rw [sum_add_distrib,← mul_sum]
         simp only [sum_ite_eq, sum_congr rfl (fun p hp => ite_eq_left hp)]
         simp [mass,←mul_sum,←sum_mul,pow_two,mul_assoc]

theorem secondMoment (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (N : ℕ) :
    (∑ n ∈ Icc 1 N, (omega P n - mass P)^2) ≤
      (N:ℝ)*mass P + 2*(P.card:ℝ)*mass P := by
  have hcard : (Icc 1 N).card = N := by simp
  have hex : (∑ n ∈ Icc 1 N, (omega P n - mass P)^2) =
      (∑ n ∈ Icc 1 N, (omega P n)^2) - 2*mass P*(∑ n ∈ Icc 1 N, omega P n) +
       (N:ℝ)*(mass P)^2 := by
    simp_rw [show ∀ n : ℕ, (omega P n-mass P)^2 = (omega P n)^2-2*mass P*omega P n+(mass P)^2 by intro n; ring]
    rw [sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,hcard,nsmul_eq_mul]
  rw [hex]
  have hl := mul_le_mul_of_nonneg_left (mean_lower P hP N) (mass_nonneg P)
  nlinarith only [second_raw P hP N,hl]

theorem firstMoment (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (N : ℕ)
    (hN : 2*P.card ≤ N) :
    (∑ n ∈ Icc 1 N, |omega P n-mass P|) ≤ (N:ℝ)*Real.sqrt (2*mass P) := by
  have hcard : (Icc 1 N).card = N := by simp
  have hcs := sq_sum_le_card_mul_sum_sq (s := Icc 1 N) (f := fun n => |omega P n-mass P|)
  simp only [sq_abs,hcard] at hcs
  have hr : 2*(P.card:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have h2 := secondMoment P hP N
  have h3 := mul_le_mul_of_nonneg_right hr (mass_nonneg P)
  have h4 : (∑ n ∈ Icc 1 N, (omega P n-mass P)^2) ≤ (N:ℝ)*(2*mass P) := by linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg N : (0:ℝ)≤N)
  have ht := Real.sq_sqrt (mul_nonneg (by norm_num : (0:ℝ)≤2) (mass_nonneg P))
  have hsq : (∑ n ∈ Icc 1 N, |omega P n-mass P|)^2 ≤ ((N:ℝ)*Real.sqrt (2*mass P))^2 := by
    rw [mul_pow,ht]
    nlinarith only [hcs,h5]
  exact le_of_sq_le_sq hsq (by positivity)

end DaboussiPrimeDivisors

open Finset
namespace DaboussiCorrection

private theorem sum_divisibles (N p : ℕ) (hp : 0 < p) (g : ℕ → ℂ) :
    (∑ n ∈ Icc 1 N, if p ∣ n then g n else 0) =
    ∑ m ∈ Icc 1 N, if p * m ≤ N then g (p*m) else 0 := by
  rw [← sum_filter, ← sum_filter]
  symm
  apply sum_nbij' (fun m => p*m) (fun n => n/p)
  · intro m hm
    simp only [mem_filter, mem_Icc] at *
    exact ⟨⟨Nat.mul_pos hp hm.1.1, hm.2⟩, dvd_mul_right p m⟩
  · intro n hn
    simp only [mem_filter, mem_Icc] at *
    exact ⟨⟨Nat.div_pos (Nat.le_of_dvd hn.1.1 hn.2) hp,
      (Nat.div_le_self n p).trans hn.1.2⟩, (Nat.mul_div_cancel' hn.2).le.trans hn.1.2⟩
  · intro m _
    exact Nat.mul_div_cancel_left m hp
  · intro n hn
    exact Nat.mul_div_cancel' (mem_filter.mp hn).2
  · intros
    rfl

private theorem square_count (N : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, 2 ≤ p) :
    (∑ p ∈ P, N / p / p) ≤ N := by
  let g (j : ℕ) := N / max 1 j
  have hdrop (j : ℕ) : g (j+1) ≤ g j :=
    Nat.div_le_div_left (max_le_max_left 1 (by omega)) (by omega)
  have htel (K : ℕ) : (∑ p ∈ Icc 1 K, (g (p-1) - g p)) + g K = N := by
    induction K with
    | zero => simp [g]
    | succ K ih =>
      rw [sum_Icc_succ_top (by omega : 1 ≤ K+1)]
      simp only [Nat.succ_sub_one]
      have := hdrop K
      omega
  have heach (p : ℕ) (hp : 2 ≤ p) : N / p / p ≤ g (p-1) - g p := by
    have hp' : 1 ≤ p-1 := by omega
    simp only [g, max_eq_right hp', max_eq_right (by omega : 1 ≤ p)]
    have hs : (N/p/p)*(p-1) ≤ N/p :=
      (Nat.mul_le_mul_left _ (Nat.sub_le p 1)).trans (Nat.div_mul_le_self (N/p) p)
    have hprod : (N/p+N/p/p)*(p-1) ≤ N := calc
      _ = (N/p)*(p-1)+(N/p/p)*(p-1) := Nat.add_mul .. 
      _ ≤ (N/p)*(p-1)+N/p := Nat.add_le_add_left hs _
      _ = (N/p)*p := by
        rw [← Nat.mul_succ]
        congr 1
        omega
      _ ≤ N := Nat.div_mul_le_self .. 
    have := (Nat.le_div_iff_mul_le hp').mpr hprod
    omega
  let B := P.sup id
  have hsub : P ⊆ Icc 1 B := by
    intro p hp
    exact mem_Icc.mpr ⟨by have := hP p hp; omega, Finset.le_sup (f := id) hp⟩
  calc
    _ ≤ ∑ p ∈ P, (g (p-1) - g p) := sum_le_sum (fun p hp => heach p (hP p hp))
    _ ≤ ∑ p ∈ Icc 1 B, (g (p-1) - g p) :=
      sum_le_sum_of_subset_of_nonneg hsub (by intros; omega)
    _ ≤ N := by have := htel B; omega

private theorem bad_sum (p N : ℕ) (hp : 0 < p) :
    (∑ m ∈ Icc 1 N, if p*m ≤ N ∧ p ∣ m then (2:ℝ) else 0) =
    2 * (↑(N/p/p) : ℝ) := by
  rw [← sum_filter]
  have hset : ((Icc 1 N).filter (fun m => p*m ≤ N ∧ p ∣ m)) =
      (Ioc 0 (N/p)).filter (fun m => p ∣ m) := by
    ext m
    simp only [mem_filter, mem_Icc, mem_Ioc]
    rw [Nat.le_div_iff_mul_le hp, Nat.mul_comm m p]
    have hle (h : p*m ≤ N) : m ≤ N := 
      (Nat.le_mul_of_pos_left m hp).trans h
    omega
  rw [hset, sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul, mul_comm]

theorem multiplicative_error (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (N : ℕ)
    (f e : ℕ → ℂ) (hmul : ∀ m n : ℕ, Nat.Coprime m n → f (m*n) = f m*f n)
    (hf : ∀ n : ℕ, ‖f n‖ ≤ 1) (he : ∀ n : ℕ, ‖e n‖ ≤ 1) :
    ‖(∑ n ∈ Icc 1 N, (↑(∑ p ∈ P, if p ∣ n then (1:ℝ) else 0) : ℂ)*f n*e n) -
      (∑ m ∈ Icc 1 N, f m * ∑ p ∈ P, if p*m ≤ N then f p*e (p*m) else 0)‖ ≤
      2 * (N:ℝ) := by
  let X (p m : ℕ) : ℂ := if p*m ≤ N then f (p*m)*e (p*m) else 0
  let Y (p m : ℕ) : ℂ := if p*m ≤ N then f m*(f p*e (p*m)) else 0
  have h1 (n : ℕ) : (↑(∑ p ∈ P, if p ∣ n then (1:ℝ) else 0) : ℂ)*f n*e n =
      ∑ p ∈ P, if p ∣ n then f n*e n else 0 := by
    rw [← sum_filter, ← sum_filter]
    simp [mul_assoc]
  have h2 (m : ℕ) : (f m * ∑ p ∈ P, if p*m ≤ N then f p*e (p*m) else 0) =
      ∑ p ∈ P, Y p m := by simp [Y, mul_sum, mul_ite]
  simp_rw [h1, h2]
  rw [sum_comm (s := Icc 1 N) (t := P), sum_comm (s := Icc 1 N) (t := P)]
  have hre : (∑ p ∈ P, ∑ n ∈ Icc 1 N, if p ∣ n then f n*e n else 0) =
      ∑ p ∈ P, ∑ m ∈ Icc 1 N, X p m := by
    exact sum_congr rfl fun p hp => sum_divisibles N p (hP p hp).pos (fun n => f n*e n)
  rw [hre, ← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  have hpt (p : ℕ) (hp : p.Prime) (m : ℕ) :
      ‖X p m - Y p m‖ ≤ if p*m ≤ N ∧ p ∣ m then (2:ℝ) else 0 := by
    by_cases hcut : p*m ≤ N
    · by_cases hd : p ∣ m
      · simp only [X, Y, hcut, hd, and_self, ite_true]
        calc
          _ ≤ ‖f (p*m)*e (p*m)‖ + ‖f m*(f p*e (p*m))‖ := norm_sub_le .. 
          _ ≤ 1+1 := by
            simp only [norm_mul]
            have hb {x y : ℝ} (hx : x ≤ 1) (hy0 : 0 ≤ y) (hy : y ≤ 1) : x*y ≤ 1 :=
              (mul_le_of_le_one_left hy0 hx).trans hy
            exact add_le_add (hb (hf _) (norm_nonneg _) (he _))
              (hb (hf _) (by positivity) (hb (hf _) (norm_nonneg _) (he _)))
          _ = 2 := by norm_num
      · simp [X, Y, hcut, hd, hmul p m (hp.coprime_iff_not_dvd.mpr hd), mul_assoc,
          mul_left_comm]
    · simp [X, Y, hcut]
  calc
    _ ≤ ∑ p ∈ P, ‖∑ m ∈ Icc 1 N, (X p m - Y p m)‖ := norm_sum_le .. 
    _ ≤ ∑ p ∈ P, ∑ m ∈ Icc 1 N, ‖X p m - Y p m‖ :=
      sum_le_sum (fun _ _ => norm_sum_le ..)
    _ ≤ ∑ p ∈ P, ∑ m ∈ Icc 1 N, if p*m≤N ∧ p∣m then (2:ℝ) else 0 :=
      sum_le_sum (fun p hp => sum_le_sum (fun m _ => hpt p (hP p hp) m))
    _ = ∑ p ∈ P, 2 * (↑(N/p/p):ℝ) :=
      sum_congr rfl (fun p hp => bad_sum p N (hP p hp).pos)
    _ = 2 * (↑(∑ p ∈ P, N/p/p):ℝ) := by simp [mul_sum]
    _ ≤ 2*(N:ℝ) := by
      gcongr
      exact_mod_cast square_count N P (fun p hp => (hP p hp).two_le)

end DaboussiCorrection

namespace DaboussiCorr
open Finset
open scoped ComplexConjugate BigOperators

noncomputable def phase (α : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * α : ℂ))

private theorem phase_norm (α : ℝ) (n : ℕ) : ‖phase α n‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private theorem phase_mul (α : ℝ) (p m : ℕ) : phase α (p*m) = (phase α p)^m := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem phase_injective (α : ℝ) (hα : Irrational α) : Function.Injective (phase α) := by
  intro p q hpq
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hpq
  have him := congrArg Complex.im hk
  simp [Complex.mul_im, Complex.mul_re] at him
  by_contra hn
  have hsub : (p : ℤ) - q ≠ 0 := by exact sub_ne_zero.mpr (by exact_mod_cast hn)
  have hirr := hα.intCast_mul hsub
  have he : (((p : ℤ)-q : ℤ) : ℝ) * α = (k : ℝ) := by
    push_cast
    nlinarith only [him, Real.pi_pos, mul_ne_zero (show (2:ℝ) ≠ 0 by norm_num) Real.pi_ne_zero]
  rw [he] at hirr
  exact hirr ⟨(k : ℚ), by simp⟩

private theorem geom_interval (u : ℂ) (hu : ‖u‖ = 1) (hu' : u ≠ 1) (J : ℕ) :
    ‖∑ m ∈ Icc 1 J, u^m‖ ≤ 2 / ‖u-1‖ := by
  rw [← Ico_succ_right_eq_Icc]
  change ‖∑ m ∈ Ico 1 (J+1), u^m‖ ≤ _
  rw [geom_sum_Ico hu' (by omega : 1 ≤ J+1), norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ ‖u ^ (J + 1)‖ + ‖u ^ 1‖ := norm_sub_le _ _
    _ = _ := by simp [norm_pow, hu]; norm_num

private theorem norm_sq_sum {ι : Type*} (P : Finset ι) (a : ι → ℂ) :
    ‖∑ p ∈ P, a p‖^2 = ∑ p ∈ P, ∑ q ∈ P, (a p * conj (a q)).re := by
  have h := congrArg Complex.re (Complex.mul_conj' (∑ p ∈ P, a p))
  rw [Finset.sum_comm (s := P) (t := P)]
  simpa only [map_sum, sum_mul, mul_sum, Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re] using h.symm

private theorem corr_pair {α : ℝ} (f : ℕ → ℂ) (p q N : ℕ) (hp : 0 < p) (hq : 0 < q) :
    (∑ m ∈ Icc 1 N,
      (if p*m ≤ N then f p * phase α (p*m) else 0) *
        conj (if q*m ≤ N then f q * phase α (q*m) else 0)) =
    (f p * conj (f q)) * ∑ m ∈ Icc 1 (min (N/p) (N/q)), (phase α p * conj (phase α q))^m := by
  classical
  let J := min (N/p) (N/q)
  have hJ : J ≤ N := (min_le_left _ _).trans (Nat.div_le_self _ _)
  have hfilter : ((Icc 1 N).filter (· ≤ J)) = Icc 1 J := by
    ext m
    simp only [mem_filter, mem_Icc]
    omega
  rw [show min (N/p) (N/q) = J by rfl, ← hfilter, mul_sum, sum_filter]
  apply sum_congr rfl
  intro m hm
  have hp' : p*m ≤ N ↔ m ≤ N/p := by rw [Nat.le_div_iff_mul_le hp, Nat.mul_comm]
  have hq' : q*m ≤ N ↔ m ≤ N/q := by rw [Nat.le_div_iff_mul_le hq, Nat.mul_comm]
  by_cases hmP : p*m ≤ N <;> by_cases hmQ : q*m ≤ N <;>
    simp [hmP, hmQ, J, le_min_iff, ← hp', ← hq', phase_mul, mul_pow, mul_left_comm, mul_assoc]

private theorem phase_mul_conj (α : ℝ) (p : ℕ) : phase α p * conj (phase α p) = 1 := by
  rw [Complex.mul_conj', phase_norm]
  norm_num

private theorem ratio_ne_one {α : ℝ} (hα : Irrational α) {p q : ℕ} (h : p ≠ q) :
    phase α p * conj (phase α q) ≠ 1 := by
  intro he
  have hc := congrArg (· * phase α q) he
  rw [mul_assoc, mul_comm (conj (phase α q)), phase_mul_conj, mul_one, one_mul] at hc
  exact h (phase_injective α hα hc)

private theorem corr_bound_pair {α : ℝ} (hα : Irrational α) (f : ℕ → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) (p q N : ℕ) (hp : 0 < p) (hq : 0 < q) :
    (∑ m ∈ Icc 1 N,
      ((if p*m ≤ N then f p * phase α (p*m) else 0) *
        conj (if q*m ≤ N then f q * phase α (q*m) else 0)).re) ≤
      (if p = q then (N:ℝ) * (1 / (p:ℝ)) else 0) +
        2 / ‖phase α p * conj (phase α q) - 1‖ := by
  rw [← Complex.re_sum, corr_pair f p q N hp hq]
  by_cases he : p = q
  · subst q
    rw [ite_eq_left rfl, phase_mul_conj]
    simp only [min_self, one_pow, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul, mul_one, sub_self, norm_zero, div_zero, add_zero,
      Complex.mul_conj', ← Complex.ofReal_pow, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im,
      zero_mul, sub_zero]
    have hsq : ‖f p‖^2 ≤ 1 := by nlinarith [hf p, norm_nonneg (f p)]
    calc
      _ ≤ 1 * (↑(N/p):ℝ) := mul_le_mul_of_nonneg_right hsq (by positivity)
      _ ≤ _ := by simpa [div_eq_mul_inv] using (Nat.cast_div_le (α := ℝ) (m := N) (n := p))
  · rw [ite_eq_right he, zero_add]
    let G := ∑ m ∈ Icc 1 (min (N/p) (N/q)), (phase α p * conj (phase α q))^m
    change (f p * conj (f q) * G).re ≤ _
    calc
      _ ≤ ‖f p * conj (f q) * G‖ := Complex.re_le_norm _
      _ ≤ 1 * ‖G‖ := by
        rw [norm_mul, norm_mul, Complex.norm_conj]
        exact mul_le_mul_of_nonneg_right (by simpa using mul_le_mul (hf p) (hf q) (norm_nonneg _) zero_le_one) (norm_nonneg _)
      _ ≤ _ := by
        rw [one_mul]
        exact geom_interval _ (by simp [phase_norm]) (ratio_ne_one hα he) _

/-- The diagonal has coefficient one, and the total off-diagonal cost is uniform in N. -/
theorem correlation (P : Finset ℕ) (hP : ∀ p ∈ P, 0 < p) (f : ℕ → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) (α : ℝ) (hα : Irrational α) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ N : ℕ,
      (∑ m ∈ Icc 1 N, ‖∑ p ∈ P, if p*m ≤ N then f p * phase α (p*m) else 0‖^2) ≤
        (N:ℝ) * (∑ p ∈ P, 1 / (p:ℝ)) + B := by
  classical
  let C := fun p q => 2 / ‖phase α p * conj (phase α q) - 1‖
  refine ⟨∑ p ∈ P, ∑ q ∈ P, C p q, sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => by dsimp [C]; positivity)), ?_⟩
  intro N
  simp_rw [norm_sq_sum]
  rw [Finset.sum_comm (s := Icc 1 N) (t := P)]
  simp_rw [Finset.sum_comm (s := Icc 1 N) (t := P)]
  calc
    _ ≤ ∑ p ∈ P, ∑ q ∈ P, ((if p = q then (N:ℝ) * (1 / (p:ℝ)) else 0) + C p q) :=
      sum_le_sum fun p hp => sum_le_sum fun q hq => corr_bound_pair hα f hf p q N (hP p hp) (hP q hq)
    _ = _ := by simp [sum_add_distrib, ← mul_sum]

end DaboussiCorr

open scoped BigOperators

namespace DaboussiAverage

theorem large_mass (K : ℝ) :
    ∃ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p) ∧ K < ∑ p ∈ P, (1 / (p : ℝ)) := by
  classical
  by_contra! h
  apply Nat.Primes.not_summable_one_div
  apply summable_of_sum_le (c := K) (by intro i; positivity)
  intro s
  let g : Nat.Primes ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  have hp : ∀ p ∈ s.map g, p.Prime := by
    intro p hp
    obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hp
    exact q.property
  have hb := h (s.map g) hp
  rw [Finset.sum_map] at hb
  exact hb

theorem combine (N : ℕ) (W : ℝ) (weight : ℕ → ℝ) (f e T : ℕ → ℂ)
    (hW : 1 ≤ W) (hf : ∀ n, ‖f n‖ ≤ 1) (he : ∀ n, ‖e n‖ ≤ 1)
    (hdev : ∑ n ∈ Finset.Icc 1 N, |weight n - W| ≤ N * Real.sqrt (2*W))
    (hrem : ‖(∑ n ∈ Finset.Icc 1 N, (weight n : ℂ) * f n * e n) -
                (∑ m ∈ Finset.Icc 1 N, f m * T m)‖ ≤ 2 * (N : ℝ))
    (hcross : ∑ m ∈ Finset.Icc 1 N, ‖T m‖^2 ≤ (N : ℝ) * (W+1)) :
    W * ‖∑ n ∈ Finset.Icc 1 N, f n * e n‖ ≤ (N : ℝ) * (8 * Real.sqrt W) := by
  classical
  let I := Finset.Icc 1 N
  let S := ∑ n ∈ I, f n * e n
  let A := ∑ n ∈ I, (weight n : ℂ) * f n * e n
  let B := ∑ m ∈ I, f m * T m
  have hfirst : ‖(W:ℂ)*S - A‖ ≤ (N:ℝ) * Real.sqrt (2*W) := by
    dsimp only [S, A]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ => ?_).trans hdev)
    rw [show (W:ℂ)*(f n*e n)-(weight n:ℂ)*f n*e n = ((weight n:ℂ)-W)*(-(f n*e n)) by ring,
      norm_mul, norm_neg, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hf n)).trans (he n))
  have hsquares : (∑ n ∈ I, ‖T n‖)^2 ≤ (N:ℝ)^2 * (W+1) := by
    have hc : I.card = N := by simp [I]
    calc
      _ ≤ (I.card:ℝ) * ∑ n ∈ I, ‖T n‖^2 := sq_sum_le_card_mul_sum_sq
      _ ≤ (N:ℝ)*((N:ℝ)*(W+1)) := by rw [hc]; gcongr
      _ = _ := by ring
  have hsum : ∑ n ∈ I, ‖T n‖ ≤ (N:ℝ)*Real.sqrt (W+1) := by
    apply le_of_sq_le_sq (by rwa [mul_pow, Real.sq_sqrt (by linarith)])
    positivity
  have hlast : ‖B‖ ≤ (N:ℝ)*Real.sqrt (W+1) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ => ?_).trans hsum)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hf n)
  have htri : ‖(W:ℂ)*S‖ ≤ ‖(W:ℂ)*S - A‖ + ‖A-B‖ + ‖B‖ := by
    calc
      ‖(W:ℂ)*S‖ = ‖((W:ℂ)*S-A)+(A-B)+B‖ := by congr 1; abel
      _ ≤ ‖(W:ℂ)*S-A+(A-B)‖ + ‖B‖ := norm_add_le _ _
      _ ≤ _ := by gcongr; exact norm_add_le _ _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at htri
  have hs : 1 ≤ Real.sqrt W := (Real.one_le_sqrt).mpr hW
  have hs2 : Real.sqrt (2*W) ≤ 2*Real.sqrt W := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · rw [mul_pow, Real.sq_sqrt (by linarith)]; linarith
  have hs3 : Real.sqrt (W+1) ≤ 2*Real.sqrt W := by
    apply (Real.sqrt_le_sqrt (by linarith : W + 1 ≤ 2*W)).trans hs2
  calc
    W * ‖S‖ ≤ _ := htri
    _ ≤ (N:ℝ)*Real.sqrt (2*W) + 2*(N:ℝ) + (N:ℝ)*Real.sqrt (W+1) := by
      exact add_le_add (add_le_add hfirst hrem) hlast
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hs2 (Nat.cast_nonneg N : 0 ≤ (N:ℝ)),
      mul_le_mul_of_nonneg_left hs3 (Nat.cast_nonneg N : 0 ≤ (N:ℝ)),
      mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg N : 0 ≤ (N:ℝ))]

theorem limit_step {ε W : ℝ} (hε : 0 < ε) (hW : max 1 ((8 / ε)^2) < W) :
    1 ≤ W ∧ 8 * Real.sqrt W ≤ ε * W := by
  have h1 : 1 < W := (le_max_left ..).trans_lt hW
  have h2 : (8 / ε)^2 < W := (le_max_right ..).trans_lt hW
  have hs : 8 / ε < Real.sqrt W := (Real.lt_sqrt (by positivity)).mpr h2
  have h3 : 8 ≤ ε * Real.sqrt W := by
    have := (div_lt_iff₀ hε).mp hs
    linarith [mul_comm (Real.sqrt W) ε]
  refine ⟨h1.le, ?_⟩
  convert mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg W) using 1
  nlinarith [Real.sq_sqrt (show 0 ≤ W by linarith),mul_assoc ε (Real.sqrt W) (Real.sqrt W),
    congrArg (fun w : ℝ => ε*w) (Real.sq_sqrt (show 0 ≤ W by linarith))]

end DaboussiAverage

theorem Conjectures.Goldbach.Daboussi1975MultiplicativeIrrationalExponentialSum : (letI := Classical.propDecidable;
∀ f : ℕ → ℂ, f 1 = 1 →
  (∀ m n : ℕ, Nat.Coprime m n → f (m * n) = f m * f n) →
  (∀ n : ℕ, ‖f n‖ ≤ 1) →
  ∀ α : ℝ, Irrational α →
  ∀ ε : ℝ, ε > 0 → ∃ N₀ : ℕ, N₀ ≥ 1 ∧ ∀ N : ℕ, N ≥ N₀ →
    ‖(∑ n ∈ Finset.Icc 1 N,
      f n * Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * α : ℂ))) / (N : ℂ)‖ ≤ ε) := by
  classical
  intro f _hf1 hmul hf α hα ε hε
  obtain ⟨P, hP, hmass⟩ := DaboussiAverage.large_mass (max 1 ((8 / ε)^2))
  let W := DaboussiPrimeDivisors.mass P
  obtain ⟨hW, hεW⟩ := DaboussiAverage.limit_step hε hmass
  let e := DaboussiCorr.phase α
  have he (n : ℕ) : ‖e n‖ ≤ 1 := by
    simp [e, DaboussiCorr.phase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  obtain ⟨B, _hB, hc⟩ := DaboussiCorr.correlation P (fun p hp => (hP p hp).pos) f hf α hα
  obtain ⟨M, hM⟩ := exists_nat_ge B
  refine ⟨max 1 (max (2*P.card) M), le_max_left .., ?_⟩
  intro N hN
  have hn : 1 ≤ N := (le_max_left ..).trans hN
  have hmid : max (2*P.card) M ≤ N := (le_max_right ..).trans hN
  have hcount : 2*P.card ≤ N := (le_max_left ..).trans hmid
  have hMN : M ≤ N := (le_max_right ..).trans hmid
  have hBN : B ≤ (N:ℝ) := hM.trans (by exact_mod_cast hMN)
  let T (m : ℕ) := ∑ p ∈ P, if p*m ≤ N then f p * e (p*m) else 0
  have hcross : ∑ m ∈ Finset.Icc 1 N, ‖T m‖^2 ≤ (N:ℝ)*(W+1) := by
    calc
      _ ≤ (N:ℝ)*W+B := hc N
      _ ≤ _ := by linarith
  have hrem : ‖(∑ n ∈ Finset.Icc 1 N, (DaboussiPrimeDivisors.omega P n : ℂ) * f n * e n) -
                (∑ m ∈ Finset.Icc 1 N, f m * T m)‖ ≤ 2 * (N : ℝ) := by
    exact DaboussiCorrection.multiplicative_error P hP N f e hmul hf he
  have hmain := DaboussiAverage.combine N W (DaboussiPrimeDivisors.omega P) f e T hW hf he
    (DaboussiPrimeDivisors.firstMoment P hP N hcount) hrem hcross
  have hnpos : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  have hwpos : 0 < W := lt_of_lt_of_le zero_lt_one hW
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ hnpos]
  apply le_of_mul_le_mul_left (a := W) _ hwpos
  calc
    _ ≤ (N:ℝ) * (8 * Real.sqrt W) := hmain
    _ ≤ (N:ℝ) * (ε * W) := mul_le_mul_of_nonneg_left hεW hnpos.le
    _ = _ := by ring
