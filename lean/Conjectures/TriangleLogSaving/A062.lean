import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Finset

namespace TriangleA062

private noncomputable def wt (d : ℕ) : ℝ :=
  if 1 ≤ d ∧ Odd d ∧ Squarefree d
  then ∏ p ∈ d.primeFactors, (1 / ((p : ℝ) - 2))
  else 0

private lemma big_prime {d p : ℕ} (ho : Odd d) (hp : p ∈ d.primeFactors) :
    (3 : ℝ) ≤ p := by
  have h := (Nat.mem_primeFactors.mp hp).1.two_le
  have hn : p ≠ 2 := fun e => ho.not_two_dvd_nat (e ▸ Nat.dvd_of_mem_primeFactors hp)
  exact_mod_cast (show 3 ≤ p by omega)

private lemma wt_nn (d : ℕ) : 0 ≤ wt d := by
  unfold wt
  split
  next h =>
    refine prod_nonneg fun p hp => div_nonneg zero_le_one ?_
    linarith [big_prime h.2.1 hp]
  next => exact le_rfl

private noncomputable def coeff (S : Finset ℕ) : ℝ := ∏ p ∈ S, (6 : ℝ) / p

private lemma coeff_nn (S : Finset ℕ) : 0 ≤ coeff S :=
  prod_nonneg fun _ _ => by positivity

-- Expand the prime factors of d. Each selected subset has product dividing d.
private lemma pointwise {d Y : ℕ} (hd : d ∈ Ioc 0 Y) :
    d * wt d ≤ ∑ S ∈ (Ioc 0 Y).powerset,
      if (∏ p ∈ S, p) ∣ d then coeff S else 0 := by
  have hs : d.primeFactors ⊆ Ioc 0 Y := by
    intro p hp
    have h := Nat.mem_primeFactors.mp hp
    exact mem_Ioc.mpr ⟨h.1.pos, (Nat.le_of_dvd (mem_Ioc.mp hd).1 h.2.1).trans (mem_Ioc.mp hd).2⟩
  unfold wt
  split
  next h =>
    have hp : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree h.2.2]
    calc
      _ = ∏ p ∈ d.primeFactors, ((p : ℝ) * (1 / (p - 2))) := by
        rw [prod_mul_distrib, ← hp]
      _ ≤ ∏ p ∈ d.primeFactors, (1 + (6 : ℝ) / p) := by
        refine prod_le_prod₀ ?_ ?_
        · intro p hpd
          have hp3 := big_prime h.2.1 hpd
          exact mul_nonneg (by positivity) (div_nonneg zero_le_one (by linarith))
        · intro p hpd
          have hp3 := big_prime h.2.1 hpd
          have hp0 : 0 < (p : ℝ) := by linarith
          have hp2 : 0 < (p : ℝ) - 2 := by linarith
          field_simp
          linarith
      _ = ∑ S ∈ d.primeFactors.powerset, if (∏ p ∈ S, p) ∣ d then coeff S else 0 := by
        rw [prod_one_add]
        refine sum_congr rfl fun S hS => ?_
        have hdiv := (prod_dvd_prod_of_subset S d.primeFactors (fun p => p)
          (mem_powerset.mp hS)).trans (Nat.prod_primeFactors_dvd d)
        rw [ite_eq_left hdiv]
        rfl
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr hs)
        (fun S _ _ => by split; exact coeff_nn S; exact le_rfl)
  next =>
    rw [mul_zero]
    exact sum_nonneg fun S _ => by split; exact coeff_nn S; exact le_rfl

private noncomputable def D : ℝ := Real.exp (∑' n : ℕ, (6 : ℝ) / n ^ 2)
private lemma D_pos : 0 < D := Real.exp_pos _

private lemma products (Y : ℕ) :
    (∑ S ∈ (Ioc 0 Y).powerset, coeff S / ((∏ p ∈ S, p : ℕ) : ℝ)) ≤ D := by
  have hsum : Summable (fun n : ℕ => (6 : ℝ) / n ^ 2) := by
    simpa [div_eq_mul_inv] using
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left 6
  calc
    _ = ∏ p ∈ Ioc 0 Y, (1 + (6 : ℝ) / p ^ 2) := by
      rw [prod_one_add]
      refine sum_congr rfl fun S _ => ?_
      unfold coeff
      rw [Nat.cast_prod, ← prod_div_distrib]
      exact prod_congr rfl fun p _ => by simp [div_eq_mul_inv, sq, mul_assoc]
    _ ≤ ∏ p ∈ Ioc 0 Y, Real.exp ((6 : ℝ) / p ^ 2) := by
      exact prod_le_prod₀ (fun p _ => by positivity)
        fun p _ => by rw [add_comm]; exact Real.add_one_le_exp _
    _ ≤ D := by
      rw [← Real.exp_sum]
      exact Real.exp_le_exp.mpr (hsum.sum_le_tsum _ (fun n _ => by positivity))

private lemma multiples (Y q : ℕ) (u : ℝ) :
    (∑ n ∈ Ioc 0 Y, if q ∣ n then u else 0) = ((Y / q : ℕ) : ℝ) * u := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div]

private lemma mean (Y : ℕ) : (∑ d ∈ Ioc 0 Y, d * wt d) ≤ Y * D := by
  calc
    _ ≤ ∑ d ∈ Ioc 0 Y, ∑ S ∈ (Ioc 0 Y).powerset,
        if (∏ p ∈ S, p) ∣ d then coeff S else 0 := sum_le_sum fun _ hd => pointwise hd
    _ ≤ (Y : ℝ) * ∑ S ∈ (Ioc 0 Y).powerset, coeff S / ((∏ p ∈ S, p : ℕ) : ℝ) := by
      rw [sum_comm, mul_sum]
      refine sum_le_sum fun S _ => ?_
      rw [multiples]
      exact (mul_le_mul_of_nonneg_right Nat.cast_div_le (coeff_nn S)).trans_eq (by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_left (products Y) (by positivity)

-- If n ≤ 2(u+1), every index in (u,n] is at least n/2.
private lemma block (u n : ℕ) (hn : 1 ≤ n) (h : n ≤ 2 * (u + 1)) :
    (∑ d ∈ Ioc u n, wt d) ≤ 2 * D := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  apply le_of_mul_le_mul_left _ (half_pos hp)
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ d ∈ Ioc u n, (d : ℝ) * wt d := by
      refine sum_le_sum fun d hd => mul_le_mul_of_nonneg_right ?_ (wt_nn d)
      have hdn : n ≤ 2 * d := by have := (mem_Ioc.mp hd).1; omega
      have hc : (n : ℝ) ≤ 2 * d := by exact_mod_cast hdn
      linarith
    _ ≤ ∑ d ∈ Ioc 0 n, (d : ℝ) * wt d :=
      sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc (Nat.zero_le u) le_rfl)
        (fun d _ _ => mul_nonneg (by positivity) (wt_nn d))
    _ ≤ _ := (mean n).trans_eq (by ring)

private noncomputable def C0 : ℝ := 6 * D / Real.log 2
private lemma log2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
private lemma C0_pos : 0 < C0 := div_pos (mul_pos (by norm_num) D_pos) log2_pos
private lemma scale (n : ℕ) (hn : 1 ≤ n) :
    6 * D ≤ C0 * Real.log (2 * (n : ℝ)) := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  calc
    6 * D = C0 * Real.log 2 := (div_mul_cancel₀ _ log2_pos.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.log_le_log (by norm_num) (by linarith)) C0_pos.le

private lemma prefix_bound (Y : ℕ) (hY : 1 ≤ Y) :
    (∑ d ∈ Ioc 0 Y, wt d) ≤ C0 * Real.log (2 * (Y : ℝ)) := by
  induction Y using Nat.strong_induction_on with
  | ind Y ih =>
    by_cases he : Y = 1
    · subst Y
      exact (block 0 1 le_rfl (by decide)).trans
        ((show 2 * D ≤ 6 * D by linarith [D_pos]).trans (scale 1 le_rfl))
    let n := Y / 2
    have hn : 1 ≤ n := by dsimp [n]; omega
    have hnY : n < Y := by dsimp [n]; omega
    have h2 : Y ≤ 2 * (n + 1) := by dsimp [n]; omega
    have h3 : 2 * n ≤ Y := by dsimp [n]; omega
    have hr : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hr' : 2 * (n : ℝ) ≤ Y := by exact_mod_cast h3
    rw [← sum_Ioc_consecutive wt (Nat.zero_le n) hnY.le]
    calc
      _ ≤ C0 * Real.log (2 * (n : ℝ)) + 2 * D := add_le_add
        (ih n hnY hn) (block n Y hY h2)
      _ ≤ C0 * Real.log (2 * (2 * (n : ℝ))) := by
        rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : 2 * (n : ℝ) ≠ 0),
          mul_add, show C0 * Real.log 2 = 6 * D from div_mul_cancel₀ _ log2_pos.ne']
        linarith [D_pos]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.log_le_log (by positivity) (by linarith)) C0_pos.le

private lemma block_div (Y n : ℕ) (hY : 1 ≤ Y) (hn : Y ≤ n) (h : n ≤ 2 * Y) :
    (∑ d ∈ Ioc Y n, wt d / (d : ℝ)) ≤ 2 * D / (Y : ℝ) := by
  have h0 : 0 < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  calc
    _ ≤ ∑ d ∈ Ioc Y n, wt d * (Y : ℝ)⁻¹ := by
      refine sum_le_sum fun d hd => ?_
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (wt_nn _) h0
        (by exact_mod_cast (mem_Ioc.mp hd).1.le)
    _ ≤ _ := by
      rw [← sum_mul, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (block Y n (hY.trans hn) (by omega)) h0.le

private lemma tail_bound (Y M : ℕ) (hY : 1 ≤ Y) (hM : Y ≤ M) :
    (∑ d ∈ Ioc Y M, wt d / (d : ℝ)) ≤ 4 * D / (Y : ℝ) := by
  have h0 : 0 < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  by_cases h : M ≤ 2 * Y
  · exact (block_div Y M hY hM h).trans
      (div_le_div_of_nonneg_right (by linarith [D_pos]) h0.le)
  have hh : 2 * Y ≤ M := by omega
  rw [← sum_Ioc_consecutive (fun d => wt d / (d : ℝ)) (show Y ≤ 2 * Y by omega) hh]
  refine (add_le_add (block_div Y (2 * Y) hY (by omega) le_rfl)
    (tail_bound (2 * Y) M (by omega) hh)).trans_eq ?_
  push_cast
  ring
termination_by M - Y
decreasing_by omega

private lemma weighted_total (N : ℕ) (hN : 1 ≤ N) :
    (∑ d ∈ Ioc 0 N, wt d / (d : ℝ)) ≤ 5 * D := by
  rw [← sum_Ioc_consecutive (fun d => wt d / (d : ℝ)) (show 0 ≤ 1 by decide) hN]
  have h := mean 1
  have ht := tail_bound 1 N le_rfl hN
  have he : Ioc 0 1 = ({1} : Finset ℕ) := by ext d; simp
  rw [he, sum_singleton] at h ⊢
  norm_num at h ht ⊢
  linarith


-- Every subset of a set of odd primes gives one odd squarefree integer.
private def den (s : Finset ℕ) := ∏ p ∈ s, p
private def vals (s : Finset ℕ) := s.powerset.image den
private def ok (s : Finset ℕ) : Prop := ∀ p ∈ s, Nat.Prime p ∧ 2 < p

private lemma pf {s : Finset ℕ} (hs : ok s) : (den s).primeFactors = s :=
  Nat.primeFactors_prod fun p hp => (hs p hp).1

private lemma smaller {s u : Finset ℕ} (hs : ok s) (hu : u ∈ s.powerset) : ok u :=
  fun p hp => hs p (mem_powerset.mp hu hp)

private lemma den_pos {s : Finset ℕ} (hs : ok s) : 0 < den s :=
  prod_pos fun p hp => (hs p hp).1.pos

private lemma den_weight {s : Finset ℕ} (hs : ok s) :
    wt (den s) = ∏ p ∈ s, (1 / ((p : ℝ) - 2)) := by
  have h : Odd (den s) := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    intro hd
    have hm := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, (den_pos hs).ne'⟩
    rw [pf hs] at hm
    exact lt_irrefl _ (hs 2 hm).2
  have hq := Nat.squarefree_prod_primeFactors (den s)
  rw [pf hs] at hq
  unfold wt
  rw [ite_eq_left ⟨den_pos hs, h, hq⟩, pf hs]

private lemma inj {s : Finset ℕ} (hs : ok s) : Set.InjOn den ↑s.powerset := by
  intro u hu v hv e
  rw [← pf (smaller hs hu), ← pf (smaller hs hv), e]

private lemma mem_vals {s : Finset ℕ} {d : ℕ} (hw : wt d ≠ 0)
    (hs : d.primeFactors ⊆ s) : d ∈ vals s := by
  unfold wt at hw
  split at hw
  next h =>
    exact mem_image.mpr ⟨d.primeFactors, mem_powerset.mpr hs, Nat.prod_primeFactors_of_squarefree h.2.2⟩
  next => contradiction

private lemma in_den {s : Finset ℕ} (hs : ok s) : vals s ⊆ Ioc 0 (den s) := by
  intro d hd
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hd
  exact mem_Ioc.mpr ⟨den_pos (smaller hs hu), Nat.le_of_dvd (den_pos hs)
    (prod_dvd_prod_of_subset u s (fun p => p) (mem_powerset.mp hu))⟩

private lemma odd_factors {d p : ℕ} (hw : wt d ≠ 0) (hp : p ∈ d.primeFactors) : 2 < p := by
  unfold wt at hw
  split at hw
  next h =>
    have : 3 ≤ p := by exact_mod_cast (big_prime h.2.1 hp)
    exact this
  next => contradiction

private lemma expand {k N : ℕ} (hk : 0 < k) (hkn : k ≤ N) :
    (∏ p ∈ k.primeFactors.filter (fun p => 2 < p), (1 + 1 / ((p : ℝ) - 2))) =
      ∑ d ∈ Ioc 0 N, if d ∣ k then wt d else 0 := by
  let s := k.primeFactors.filter (fun p => 2 < p)
  have hs : ok s := fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩
  have hd : den s ∣ k := (prod_dvd_prod_of_subset s k.primeFactors (fun p => p)
    (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd k)
  have hsub : vals s ⊆ Ioc 0 N := (in_den hs).trans
    (Ioc_subset_Ioc le_rfl ((Nat.le_of_dvd hk hd).trans hkn))
  rw [← sum_subset hsub (f := fun d => if d ∣ k then wt d else 0) (by
    intro d _ hn
    split
    next h =>
      by_contra hw
      exact hn (mem_vals hw (fun p hp =>
        mem_filter.mpr ⟨Nat.primeFactors_mono h hk.ne' hp, odd_factors hw hp⟩))
    next => rfl)]
  unfold vals
  rw [sum_image (inj hs), prod_one_add]
  refine sum_congr rfl fun u hu => ?_
  have hv : den u ∣ k :=
    (prod_dvd_prod_of_subset u s (fun p => p) (mem_powerset.mp hu)).trans hd
  rw [ite_eq_left hv, den_weight (smaller hs hu)]

private noncomputable def accum (n : ℕ) := ∑ d ∈ Ioc 0 n, wt d / (d : ℝ)
private noncomputable def mass : ℝ := ⨆ n, accum n

private lemma accum_mono : Monotone accum :=
  fun _ _ h => sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc le_rfl h)
    (fun d _ _ => div_nonneg (wt_nn d) (by positivity))

private lemma accum_le (n : ℕ) : accum n ≤ mass := by
  apply le_ciSup _ n
  refine ⟨5 * D, ?_⟩
  rintro _ ⟨m, rfl⟩
  exact (accum_mono (Nat.le_succ m)).trans (weighted_total _ (by omega))

private lemma one_le_accum (n : ℕ) (hn : 1 ≤ n) : 1 ≤ accum n := by
  refine le_trans ?_ (accum_mono hn)
  have h : Ioc 0 1 = ({1} : Finset ℕ) := by ext d; simp
  simp [accum, h, wt, odd_one]

private lemma mass_ge : 1 ≤ mass := (one_le_accum 1 le_rfl).trans (accum_le _)
private lemma mass_pos : 0 < mass := zero_lt_one.trans_le mass_ge

private lemma rem_bound (n : ℕ) (hn : 1 ≤ n) : mass - accum n ≤ 4 * D / n := by
  rw [sub_le_iff_le_add', show mass = ⨆ m, accum m from rfl]
  refine ciSup_le fun m => (accum_mono (le_max_left m n)).trans ?_
  have h := le_max_right m n
  unfold accum
  rw [← sum_Ioc_consecutive (fun d => wt d / (d : ℝ)) (Nat.zero_le n) h]
  exact add_le_add le_rfl (tail_bound n _ hn h)


-- Inverting the finite Euler product leaves the mass of all products of its primes.
private lemma euler (s : Finset ℕ) (hs : ok s) :
    (∏ p ∈ s, (1 - 1 / (((p : ℝ) - 1) ^ 2))) =
      (∑ d ∈ vals s, wt d / (d : ℝ))⁻¹ := by
  calc
    _ = ∏ p ∈ s, (1 + (1 / ((p : ℝ) - 2)) / p)⁻¹ := by
      refine prod_congr rfl fun p hp => ?_
      have h : (2 : ℝ) < p := by exact_mod_cast (hs p hp).2
      have h0 : (0 : ℝ) < p := by linarith
      have h1 : 0 < (p : ℝ) - 1 := by linarith
      have h2 : 0 < (p : ℝ) - 2 := by linarith
      apply eq_inv_of_mul_eq_one_left
      field_simp
      ring
    _ = _ := by
      unfold vals
      rw [prod_inv_distrib, prod_one_add, sum_image (inj hs)]
      congr 1
      refine sum_congr rfl fun u hu => ?_
      rw [den_weight (smaller hs hu), prod_div_distrib]
      simp only [den, Nat.cast_prod]

private lemma sandwich (P : ℕ) :
    accum P ≤ ∑ d ∈ vals ((Icc 3 P).filter Nat.Prime), wt d / (d : ℝ) := by
  let t := (Ioc 0 P).filter (fun d => wt d ≠ 0)
  have hsub : t ⊆ vals ((Icc 3 P).filter Nat.Prime) := by
    intro d hd
    obtain ⟨hd', hw⟩ := mem_filter.mp hd
    refine mem_vals hw fun p hp => ?_
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hd'
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨odd_factors hw hp,
      (Nat.le_of_dvd h₁ (Nat.dvd_of_mem_primeFactors hp)).trans h₂⟩,
      Nat.prime_of_mem_primeFactors hp⟩
  have he : (∑ d ∈ t, wt d / (d : ℝ)) = accum P := by
    refine sum_subset (filter_subset _ _) ?_
    intro d hd hn
    have hw : wt d = 0 := Classical.byContradiction fun hw => hn (mem_filter.mpr ⟨hd, hw⟩)
    rw [hw, zero_div]
  rw [← he]
  exact sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => div_nonneg (wt_nn d) (by positivity))

private lemma convergence (ε : ℝ) (he : 0 < ε) :
    ∃ P0 : ℕ, ∀ P : ℕ, P0 ≤ P →
      |mass⁻¹ - ∏ p ∈ (Icc 3 P).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))| ≤ ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (4 * D / ε)
  refine ⟨n + 1, fun P hP => ?_⟩
  have hp : 1 ≤ P := by omega
  have hpr : 0 < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
  let s := (Icc 3 P).filter Nat.Prime
  have hs : ok s := fun p h =>
    ⟨(mem_filter.mp h).2, (mem_Icc.mp (mem_filter.mp h).1).1⟩
  let v := ∑ d ∈ vals s, wt d / (d : ℝ)
  have hlow : accum P ≤ v := sandwich P
  have hu : v ≤ mass := by
    refine le_trans ?_ (accum_le (den s))
    exact sum_le_sum_of_subset_of_nonneg (in_den hs)
      (fun d _ _ => div_nonneg (wt_nn d) (by positivity))
  have hv : 1 ≤ v := (one_le_accum P hp).trans hlow
  have hv0 := zero_lt_one.trans_le hv
  rw [euler s hs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (inv_anti₀ hv0 hu))]
  calc
    v⁻¹ - mass⁻¹ = (mass - v) / (v * mass) := by
      have hm := mass_pos
      field_simp
    _ ≤ mass - v := div_le_self (sub_nonneg.mpr hu) (one_le_mul_of_one_le_of_one_le hv mass_ge)
    _ ≤ mass - accum P := sub_le_sub_left hlow _
    _ ≤ 4 * D / P := rem_bound P hp
    _ ≤ ε := by
      rw [div_le_iff₀ hpr, mul_comm ε]
      exact ((div_lt_iff₀ he).mp hn).le.trans
        (mul_le_mul_of_nonneg_right (show (n : ℝ) ≤ P by exact_mod_cast (show n ≤ P by omega)) he.le)

private lemma div_error (a H q : ℕ) (hq : 0 < q) :
    |(((a + H) / q : ℕ) : ℝ) - ((a / q : ℕ) : ℝ) - H / (q : ℝ)| ≤ 1 := by
  have hpos : 0 < (q : ℝ) := by exact_mod_cast hq
  have bounds (n : ℕ) : ((n / q : ℕ) : ℝ) ≤ n / (q : ℝ) ∧
      (n : ℝ) / q < ((n / q : ℕ) : ℝ) + 1 := by
    refine ⟨Nat.cast_div_le, ?_⟩
    rw [div_lt_iff₀ hpos, add_mul, one_mul]
    exact_mod_cast (Nat.lt_div_mul_add (a := n) hq)
  obtain ⟨h₁,h₂⟩ := bounds (a + H)
  obtain ⟨h₃,h₄⟩ := bounds a
  rw [Nat.cast_add, add_div] at h₁ h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private noncomputable def count (N a H : ℕ) : ℝ :=
  ∑ k ∈ Ioc a (a + H), ∑ d ∈ Ioc 0 N, if 2 * d ∣ k then wt d else 0

private lemma count_error (N a H : ℕ) (hN : 1 ≤ N) :
    |count N a H - (H : ℝ) / 2 * accum N| ≤ C0 * Real.log (2 * (N : ℝ)) := by
  unfold count accum
  rw [sum_comm, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (prefix_bound N hN))
  refine sum_le_sum fun d hd => ?_
  let q := 2 * d
  have hq : 0 < q := Nat.mul_pos (by decide) (mem_Ioc.mp hd).1
  have eq := sum_Ioc_consecutive (fun k => if q ∣ k then wt d else 0)
    (Nat.zero_le a) (Nat.le_add_right a H)
  rw [multiples, multiples] at eq
  have h : (∑ k ∈ Ioc a (a + H), if 2 * d ∣ k then wt d else 0)
      - (H : ℝ) / 2 * (wt d / (d : ℝ)) =
      ((((a + H) / q : ℕ) : ℝ) - ((a / q : ℕ) : ℝ) - H / (q : ℝ)) * wt d := by
    rw [eq_sub_of_add_eq' eq, sub_mul, sub_mul]
    dsimp [q]
    push_cast
    ring
  rw [h, abs_mul, abs_of_nonneg (wt_nn d)]
  exact mul_le_of_le_one_left (wt_nn d) (div_error a H q hq)

private lemma even_sum {N k : ℕ} (hk : 0 < k) (hkn : k ≤ N) :
    (if Even k then
      2 * mass⁻¹ * ∏ p ∈ k.primeFactors.filter (fun p => 2 < p), (1 + 1 / ((p : ℝ) - 2))
      else 0) = 2 * mass⁻¹ * ∑ d ∈ Ioc 0 N, if 2 * d ∣ k then wt d else 0 := by
  by_cases he : Even k
  · rw [ite_eq_left he, expand hk hkn]
    congr 1
    refine sum_congr rfl fun d _ => ?_
    by_cases hw : wt d = 0
    · simp [hw]
    have ho : Odd d := by
      unfold wt at hw
      split at hw
      next h => exact h.2.1
      next => contradiction
    have heq : 2 * d ∣ k ↔ d ∣ k :=
      ⟨fun h => dvd_of_mul_left_dvd h,
        (Nat.coprime_two_left.mpr ho).mul_dvd_of_dvd_of_dvd (even_iff_two_dvd.mp he)⟩
    simp only [heq]
  · have hn (d : ℕ) : ¬ 2 * d ∣ k :=
      fun h => he (even_iff_two_dvd.mpr (dvd_of_mul_right_dvd h))
    simp [he, hn]

end TriangleA062
open TriangleA062

theorem Conjectures.TriangleLogSaving.A062 : (∃ C2 C : ℝ, 0 < C2 ∧ 0 < C ∧
  (∀ ε : ℝ, 0 < ε → ∃ P0 : ℕ, ∀ P : ℕ, P0 ≤ P →
    |C2 - ∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))| ≤ ε) ∧
  let sing : ℕ → ℝ := fun k =>
    if Even k then
      2 * C2 * ∏ p ∈ k.primeFactors.filter (fun p => 2 < p), (1 + 1 / ((p : ℝ) - 2))
    else 0
  ∀ (N a H : ℕ), 2 ≤ N → a + H ≤ N →
    |∑ k ∈ Finset.Ioc a (a + H), (sing k - 1)| ≤ C * Real.log (2 * (N : ℝ))) := by
  refine ⟨mass⁻¹, 3 * C0, inv_pos.mpr mass_pos, mul_pos (by norm_num) C0_pos, convergence, ?_⟩
  intro sing N a H hN ha
  have hn : 1 ≤ N := by omega
  have hpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hsum : (∑ k ∈ Ioc a (a + H), sing k) = 2 * mass⁻¹ * count N a H := by
    unfold count
    rw [mul_sum]
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨h₁, h₂⟩ := mem_Ioc.mp hk
    exact even_sum (by omega : 0 < k) (h₂.trans ha)
  have htail : (H : ℝ) * (mass - accum N) ≤ C0 * Real.log (2 * (N : ℝ)) := by
    calc
      _ ≤ (N : ℝ) * (4 * D / N) := mul_le_mul
        (by exact_mod_cast (show H ≤ N by omega)) (rem_bound N hn)
        (sub_nonneg.mpr (accum_le N)) hpos.le
      _ = 4 * D := by field_simp
      _ ≤ 6 * D := by linarith [D_pos]
      _ ≤ _ := scale N hn
  have hconst : (∑ _k ∈ Ioc a (a + H), (1 : ℝ)) = H := by
    rw [sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc, Nat.add_sub_cancel_left]
  rw [sum_sub_distrib, hsum, hconst]
  let E := count N a H - (H : ℝ) / 2 * accum N
  have eq : 2 * mass⁻¹ * count N a H - H =
      mass⁻¹ * (2 * E - H * (mass - accum N)) := by
    have h := mass_pos
    unfold E
    field_simp
    ring
  rw [eq, abs_mul, abs_of_pos (inv_pos.mpr mass_pos)]
  have hinv : mass⁻¹ ≤ 1 := (inv_anti₀ zero_lt_one mass_ge).trans_eq inv_one
  refine (mul_le_of_le_one_left (abs_nonneg _) hinv).trans ((abs_sub _ _).trans ?_)
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_nonneg (show (0 : ℝ) ≤ (H : ℝ) by positivity), abs_of_nonneg (sub_nonneg.mpr (accum_le N))]
  unfold E
  linarith [count_error N a H hn]
