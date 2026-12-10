import Mathlib
import Conjectures.Goldbach.KcTargetThm16Interval.Defs

/-! Facts about the admissible family and the mark sets, shared by the minor-arc blocks:
positivity and spacing of the scales, disjointness of the mark sets, product description
of `InA`, and Chebyshev-Mertens bounds on `V_i` and `Vmass`.

Adapted from Conjectures.Goldbach.KcTargetThm26BilinearV2 (Minor/Red/Marks.lean and
Minor/Red/Common.lean), for Karalis-Cleveland Zenodo v4 (Sections 2-3, 17). -/

noncomputable section

open scoped BigOperators
open Finset

namespace KcThm16.MinRed

open KcThm16

private lemma marks_prime_dvd_finset_prod {ι : Type*} {s : Finset ι} {f : ι → ℕ} {p : ℕ}
    (hp : p.Prime) (hdvd : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact (hp.not_dvd_one hdvd).elim
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · rcases ih h2 with ⟨i, hi, hid⟩
      exact ⟨i, Finset.mem_insert_of_mem hi, hid⟩

private lemma marks_prod_le_prod_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

private lemma marks_squarefree_prod_distinct_primes {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℕ) (hprime : ∀ i ∈ s, (f i).Prime) (hinj : Set.InjOn f (s : Set ι)) :
    Squarefree (∏ i ∈ s, f i) ∧
      (∏ i ∈ s, f i).primeFactors = s.image f := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hpa : (f a).Prime := hprime a (Finset.mem_insert_self a s)
    have hps : ∀ i ∈ s, (f i).Prime := fun i hi => hprime i (Finset.mem_insert_of_mem hi)
    have hinjs : Set.InjOn f (s : Set ι) :=
      hinj.mono (by intro x hx; exact Finset.mem_insert_of_mem hx)
    obtain ⟨hsq_s, hpf_s⟩ := ih hps hinjs
    have hprod_pos : 0 < ∏ i ∈ s, f i := Finset.prod_pos fun i hi => (hps i hi).pos
    have hnotdvd : ¬ f a ∣ ∏ i ∈ s, f i := by
      intro hdvd
      obtain ⟨i, hi, hid⟩ := marks_prime_dvd_finset_prod hpa hdvd
      have heq : f a = f i := (Nat.prime_dvd_prime_iff_eq hpa (hps i hi)).mp hid
      exact ha ((hinj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) heq) ▸ hi)
    have hcop : Nat.Coprime (f a) (∏ i ∈ s, f i) := hpa.coprime_iff_not_dvd.mpr hnotdvd
    rw [Finset.prod_insert ha, Finset.image_insert]
    refine ⟨(Nat.squarefree_mul hcop).mpr ⟨hpa.squarefree, hsq_s⟩, ?_⟩
    rw [Nat.primeFactors_mul hpa.ne_zero hprod_pos.ne', hpa.primeFactors, hpf_s]
    ext x; simp

open Classical in
private lemma marks_sum_inv_primes_dyadic_le {x : ℝ} (hx : 4 ≤ x) :
    ∑ p ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x ≤ (p : ℝ)), (1 : ℝ) / (p : ℝ) ≤
      (2 * Real.log 4) / Real.log x := by
  have hxpos : (0 : ℝ) < x := by linarith
  have hlogx : (0 : ℝ) < Real.log x := Real.log_pos (by linarith)
  have hsum :
      ∑ p ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x ≤ (p : ℝ)), (1 : ℝ) / (p : ℝ) ≤
        ∑ p ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x ≤ (p : ℝ)),
          Real.log (p : ℝ) / (x * Real.log x) := by
    refine Finset.sum_le_sum fun p hp => ?_
    have hpf := (Finset.mem_filter.mp hp).2
    have hpx : x ≤ (p : ℝ) := hpf.2
    have hppos : (0 : ℝ) < (p : ℝ) := by linarith
    have hlogp : Real.log x ≤ Real.log (p : ℝ) := Real.log_le_log hxpos hpx
    rw [div_le_div_iff₀ hppos (mul_pos hxpos hlogx)]
    nlinarith
  have hsub :
      (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x ≤ (p : ℝ)) ⊆
        (Finset.Icc 0 ⌊2 * x⌋₊).filter Nat.Prime := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hI, hpr, _⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_Icc.mp hI).2⟩, hpr⟩
  have htheta :
      ∑ p ∈ (Finset.Icc 0 ⌊2 * x⌋₊).filter Nat.Prime, Real.log (p : ℝ) = Chebyshev.theta (2 * x) :=
    (Chebyshev.theta_eq_sum_Icc (2 * x)).symm
  have hle_theta :
      ∑ p ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x ≤ (p : ℝ)), Real.log (p : ℝ) ≤
        Real.log 4 * (2 * x) := by
    calc
      ∑ p ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x ≤ (p : ℝ)), Real.log (p : ℝ)
          ≤ ∑ p ∈ (Finset.Icc 0 ⌊2 * x⌋₊).filter Nat.Prime, Real.log (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
              Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)
      _ = Chebyshev.theta (2 * x) := htheta
      _ ≤ Real.log 4 * (2 * x) := Chebyshev.theta_le_log4_mul_x (by linarith)
  calc
    ∑ p ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x ≤ (p : ℝ)), (1 : ℝ) / (p : ℝ)
        ≤ (∑ p ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x ≤ (p : ℝ)),
            Real.log (p : ℝ)) / (x * Real.log x) := by
          simpa [Finset.sum_div] using hsum
    _ ≤ (Real.log 4 * (2 * x)) / (x * Real.log x) :=
          div_le_div_of_nonneg_right hle_theta (by positivity)
    _ = (2 * Real.log 4) / Real.log x := by field_simp [hxpos.ne', hlogx.ne']

private lemma marks_sum_biUnion_le_nonneg {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ x ∈ t a ∪ s.biUnion t, f x ≤ (∑ x ∈ t a, f x) + ∑ x ∈ s.biUnion t, f x := by
      have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hnn : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ => hf x
      linarith
    exact le_trans hunion (add_le_add le_rfl ih)

open Classical in
private lemma marks_sum_inv_primes_exp_interval_le {T : ℝ} (hT : 4 ≤ T) :
    ∑ p ∈ (Finset.Icc 1 ⌊Real.exp (2 * T)⌋₊).filter
        (fun p : ℕ => p.Prime ∧ Real.exp T < (p : ℝ)), (1 : ℝ) / (p : ℝ) ≤ 6 := by
  set m : ℕ := ⌊T / Real.log 2⌋₊ + 1
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  let piece := fun r : ℕ =>
    (Finset.Icc 1 ⌊2 * ((2 : ℝ) ^ r * Real.exp T)⌋₊).filter
      (fun p : ℕ => p.Prime ∧ (2 : ℝ) ^ r * Real.exp T ≤ (p : ℝ))
  have hcov :
      (Finset.Icc 1 ⌊Real.exp (2 * T)⌋₊).filter (fun p : ℕ => p.Prime ∧ Real.exp T < (p : ℝ)) ⊆
        (Finset.range m).biUnion piece := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hI, hpr, hgt⟩
    have hp_le : (p : ℝ) ≤ Real.exp (2 * T) :=
      le_trans (by exact_mod_cast (Finset.mem_Icc.mp hI).2) (Nat.floor_le (by positivity))
    have hratio_gt : 1 < (p : ℝ) / Real.exp T := (one_lt_div (Real.exp_pos T)).mpr hgt
    have hlog_nonneg : 0 ≤ Real.log ((p : ℝ) / Real.exp T) / Real.log 2 :=
      div_nonneg (Real.log_nonneg hratio_gt.le) hlog2.le
    set r : ℕ := ⌊Real.log ((p : ℝ) / Real.exp T) / Real.log 2⌋₊
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
    have hr_lt : r < m := by
      have hlog_le : Real.log ((p : ℝ) / Real.exp T) ≤ T := by
        rw [Real.log_div hp_pos.ne' (Real.exp_pos T).ne', Real.log_exp]
        have h1 : Real.log (p : ℝ) ≤ 2 * T := by
          rw [Real.log_le_iff_le_exp hp_pos]; exact hp_le
        linarith
      have hdiv_le : Real.log ((p : ℝ) / Real.exp T) / Real.log 2 ≤ T / Real.log 2 :=
        div_le_div_of_nonneg_right hlog_le hlog2.le
      have hfl : r ≤ ⌊T / Real.log 2⌋₊ := Nat.floor_mono hdiv_le
      omega
    refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr hr_lt, ?_⟩
    have hr_le : (r : ℝ) * Real.log 2 ≤ Real.log ((p : ℝ) / Real.exp T) :=
      (le_div_iff₀ hlog2).mp (Nat.floor_le hlog_nonneg)
    have hr_gt : Real.log ((p : ℝ) / Real.exp T) < ((r : ℝ) + 1) * Real.log 2 :=
      (div_lt_iff₀ hlog2).mp (Nat.lt_floor_add_one _)
    have h2r_le : (2 : ℝ) ^ r ≤ (p : ℝ) / Real.exp T := by
      calc (2 : ℝ) ^ r = Real.exp ((r : ℝ) * Real.log 2) := by
            rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
        _ ≤ Real.exp (Real.log ((p : ℝ) / Real.exp T)) := Real.exp_le_exp.mpr hr_le
        _ = (p : ℝ) / Real.exp T := Real.exp_log (by linarith)
    have h2r_lt : (p : ℝ) / Real.exp T < 2 * (2 : ℝ) ^ r := by
      have h1 : (p : ℝ) / Real.exp T < Real.exp (((r : ℝ) + 1) * Real.log 2) := by
        rw [← Real.exp_log (by linarith : 0 < (p : ℝ) / Real.exp T)]
        exact Real.exp_lt_exp.mpr hr_gt
      have h2 : Real.exp (((r : ℝ) + 1) * Real.log 2) = 2 * (2 : ℝ) ^ r := by
        rw [add_mul, one_mul, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2),
          mul_comm (r : ℝ), Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
          Real.rpow_natCast, mul_comm]
      linarith
    have hlow : (2 : ℝ) ^ r * Real.exp T ≤ (p : ℝ) := (le_div_iff₀ (Real.exp_pos T)).mp h2r_le
    have hhi : (p : ℝ) ≤ 2 * ((2 : ℝ) ^ r * Real.exp T) := by
      have := (div_lt_iff₀ (Real.exp_pos T)).mp h2r_lt
      linarith
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1, ?_⟩, hpr, hlow⟩
    exact Nat.le_floor hhi
  have hexp4 : (4 : ℝ) ≤ Real.exp T := by
    have h1 : T + 1 ≤ Real.exp T := by linarith [Real.add_one_le_exp T]
    linarith
  have hpiece_bd : ∀ r ∈ Finset.range m,
      ∑ p ∈ piece r, (1 : ℝ) / (p : ℝ) ≤ (2 * Real.log 4) / T := by
    intro r _
    have hx4 : (4 : ℝ) ≤ (2 : ℝ) ^ r * Real.exp T := by
      have h2r : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
      nlinarith
    have hlogx : T ≤ Real.log ((2 : ℝ) ^ r * Real.exp T) := by
      rw [Real.log_mul (by positivity) (Real.exp_pos T).ne', Real.log_exp]
      have : 0 ≤ Real.log ((2 : ℝ) ^ r) := Real.log_nonneg (one_le_pow₀ (by norm_num))
      linarith
    exact (marks_sum_inv_primes_dyadic_le hx4).trans
      (div_le_div_of_nonneg_left (by positivity) (by linarith) hlogx)
  have hm_le : (m : ℝ) ≤ T / Real.log 2 + 1 := by
    simp only [m, Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (div_nonneg (by linarith : 0 ≤ T) hlog2.le)]
  calc
    ∑ p ∈ (Finset.Icc 1 ⌊Real.exp (2 * T)⌋₊).filter
        (fun p : ℕ => p.Prime ∧ Real.exp T < (p : ℝ)), (1 : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ (Finset.range m).biUnion piece, (1 : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => by positivity
    _ ≤ ∑ r ∈ Finset.range m, ∑ p ∈ piece r, (1 : ℝ) / (p : ℝ) :=
          marks_sum_biUnion_le_nonneg _ _ _ (fun _ => by positivity)
    _ ≤ ∑ _r ∈ Finset.range m, (2 * Real.log 4) / T := Finset.sum_le_sum hpiece_bd
    _ = (m : ℝ) * ((2 * Real.log 4) / T) := by simp
    _ ≤ (T / Real.log 2 + 1) * ((2 * Real.log 4) / T) :=
          mul_le_mul_of_nonneg_right hm_le (by positivity)
    _ = 4 + (4 * Real.log 2) / T := by
          rw [hlog4]; field_simp [hlog2.ne', (by linarith : T ≠ 0)]; ring
    _ ≤ 6 := by
          have h1 : (4 * Real.log 2) / T ≤ 1 := by
            rw [div_le_one (by linarith)]; linarith
          linarith

open Classical in
private lemma marks_sum_inv_primes_quad_ge {x : ℝ} (hx : (10 : ℝ) ^ 16 ≤ x) :
    (1 : ℝ) / (4 * Real.log (4 * x)) ≤
      ∑ p ∈ (Finset.Icc 1 ⌊4 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x < (p : ℝ)),
        (1 : ℝ) / (p : ℝ) := by
  have hxpos : (0 : ℝ) < x := by linarith [show (0 : ℝ) < (10 : ℝ) ^ 16 by norm_num]
  have hx16 : (10 : ℝ) ^ 16 ≤ x := hx
  have hlog2_ge : (6 : ℝ) / 10 ≤ Real.log 2 := by
    have h := Real.log_two_gt_d9; linarith
  have hlog2_le : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  set N : ℕ := ⌊4 * x⌋₊
  have hN_ge : 4 * x - 1 ≤ (N : ℝ) := by linarith [Nat.lt_floor_add_one (4 * x)]
  have hN_le : (N : ℝ) ≤ 4 * x := Nat.floor_le (by linarith)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : (10 : ℝ) ^ 16 ≤ x := hx
    linarith [show (10 : ℝ) ≤ (10 : ℝ) ^ 16 by norm_num]
  have hsqrtN : Real.sqrt (N : ℝ) ≤ 2 * Real.sqrt x := by
    calc Real.sqrt (N : ℝ) ≤ Real.sqrt (4 * x) := Real.sqrt_le_sqrt hN_le
      _ = Real.sqrt 4 * Real.sqrt x := Real.sqrt_mul (by norm_num) x
      _ = 2 * Real.sqrt x := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt_ge : (10 : ℝ) ^ 8 ≤ Real.sqrt x := by
    have h1 : ((10 : ℝ) ^ 8) ^ 2 ≤ x := by norm_num at hx16 ⊢; linarith
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ (10 : ℝ) ^ 8)] using Real.sqrt_le_sqrt h1
  have hq_ge : (10 : ℝ) ^ 4 ≤ Real.sqrt (Real.sqrt x) := by
    have h1 : ((10 : ℝ) ^ 4) ^ 2 ≤ Real.sqrt x := by norm_num at hsqrt_ge ⊢; linarith
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ (10 : ℝ) ^ 4)] using Real.sqrt_le_sqrt h1
  have hlog4x : Real.log (4 * x) ≤ 8 * Real.sqrt (Real.sqrt x) := by
    have h1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith : 0 < 4 * x) ((1 : ℝ) / 4))
    rw [Real.log_rpow (by linarith : 0 < 4 * x)] at h1
    have hpow4 : (4 * x) ^ ((1 : ℝ) / 4) ≤ 2 * Real.sqrt (Real.sqrt x) := by
      have h4 : (4 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
        have h4a : (4 : ℝ) ≤ 2 ^ 4 := by norm_num
        have h4b : (4 : ℝ) ^ ((1 : ℝ) / 4) ≤ ((2 : ℝ) ^ 4) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow (by norm_num) h4a (by norm_num)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h4b
        norm_num at h4b; exact h4b
      rw [Real.mul_rpow (by norm_num) hxpos.le]
      have hxx : x ^ ((1 : ℝ) / 4) = Real.sqrt (Real.sqrt x) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hxpos.le]; norm_num
      rw [hxx]
      exact mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg _)
    linarith
  have hlogN_le : Real.log (N : ℝ) ≤ 8 * Real.sqrt (Real.sqrt x) :=
    (Real.log_le_log hN_pos hN_le).trans hlog4x
  have hlogNp1_le : Real.log ((N : ℝ) + 1) ≤ 8 * Real.sqrt (Real.sqrt x) + 1 := by
    have h1 : (N : ℝ) + 1 ≤ 2 * (4 * x) := by linarith [show (1 : ℝ) ≤ (10 : ℝ) ^ 16 by norm_num]
    calc Real.log ((N : ℝ) + 1) ≤ Real.log (2 * (4 * x)) := Real.log_le_log (by linarith) h1
      _ = Real.log 2 + Real.log (4 * x) := Real.log_mul (by norm_num) (by linarith)
      _ ≤ 1 + 8 * Real.sqrt (Real.sqrt x) := by linarith
      _ = 8 * Real.sqrt (Real.sqrt x) + 1 := by ring
  have hsqrt_prod : 32 * Real.sqrt x * Real.sqrt (Real.sqrt x) ≤ x / 100 := by
    have hsq1 : Real.sqrt (Real.sqrt x) * Real.sqrt (Real.sqrt x) = Real.sqrt x :=
      Real.mul_self_sqrt (Real.sqrt_nonneg x)
    have hsq2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hxpos.le
    have h3200 : (3200 : ℝ) ≤ Real.sqrt (Real.sqrt x) := by
      have : (3200 : ℝ) ≤ (10 : ℝ) ^ 4 := by norm_num
      linarith
    have h1 : (3200 : ℝ) * Real.sqrt (Real.sqrt x) ≤ Real.sqrt x := by
      conv_rhs => rw [← hsq1]
      exact mul_le_mul_of_nonneg_right h3200 (Real.sqrt_nonneg _)
    have h2 : (3200 : ℝ) * Real.sqrt x * Real.sqrt (Real.sqrt x) ≤ Real.sqrt x * Real.sqrt x := by
      calc (3200 : ℝ) * Real.sqrt x * Real.sqrt (Real.sqrt x)
          = Real.sqrt x * ((3200 : ℝ) * Real.sqrt (Real.sqrt x)) := by ring
        _ ≤ Real.sqrt x * Real.sqrt x := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
    rw [hsq2] at h2
    linarith
  have htheta_diff : x ≤ Chebyshev.theta (4 * x) - Chebyshev.theta x := by
    have hge := Chebyshev.theta_ge N
    rw [← Chebyshev.theta_eq_theta_coe_floor (4 * x)] at hge
    have hle := Chebyshev.theta_le_log4_mul_x hxpos.le
    rw [hlog4] at hle
    have h2s : 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤
        32 * Real.sqrt x * Real.sqrt (Real.sqrt x) := by
      have hnn2 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by
        have : (1 : ℝ) ≤ (10 : ℝ) ^ 16 := by norm_num
        linarith)
      calc 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)
          ≤ 2 * (2 * Real.sqrt x) * (8 * Real.sqrt (Real.sqrt x)) :=
            mul_le_mul (by linarith) hlogN_le hnn2 (by positivity)
        _ = 32 * Real.sqrt x * Real.sqrt (Real.sqrt x) := by ring
    have hsmall : 8 * Real.sqrt (Real.sqrt x) + 1 ≤ x / 100 := by
      have h1 : (1 : ℝ) ≤ Real.sqrt x := by
        have : (1 : ℝ) ≤ (10 : ℝ) ^ 8 := by norm_num
        linarith
      nlinarith [hsqrt_prod, Real.sqrt_nonneg (Real.sqrt x)]
    have h1x : (1 : ℝ) ≤ x / 100 := by
      have : (100 : ℝ) ≤ (10 : ℝ) ^ 16 := by norm_num
      linarith
    nlinarith [hge, hle, hN_ge, hlog2_ge, hlog2_le, h2s, hsqrt_prod, hlogNp1_le, hsmall, h1x]
  have hdiff_eq : Chebyshev.theta (4 * x) - Chebyshev.theta x =
      ∑ p ∈ (Finset.Icc 1 ⌊4 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x < (p : ℝ)),
        Real.log (p : ℝ) := by
    rw [Chebyshev.theta_eq_sum_Icc (4 * x), Chebyshev.theta_eq_sum_Icc x]
    have h0a : Finset.Icc 0 ⌊4 * x⌋₊ = insert 0 (Finset.Icc 1 ⌊4 * x⌋₊) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h0b : Finset.Icc 0 ⌊x⌋₊ = insert 0 (Finset.Icc 1 ⌊x⌋₊) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h0a, h0b, Finset.filter_insert, Finset.filter_insert]
    simp only [Nat.not_prime_zero, ↓reduceIte]
    have hsub : (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime ⊆ (Finset.Icc 1 ⌊4 * x⌋₊).filter Nat.Prime := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hI, hpr⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1,
        le_trans (Finset.mem_Icc.mp hI).2 (Nat.floor_mono (by linarith))⟩, hpr⟩
    rw [← Finset.sum_sdiff hsub]
    have hsdiff :
        (Finset.Icc 1 ⌊4 * x⌋₊).filter Nat.Prime \ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime =
          (Finset.Icc 1 ⌊4 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x < (p : ℝ)) := by
      ext p
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, not_and]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, hpr⟩, hnot⟩
        refine ⟨⟨h1, h2⟩, hpr, ?_⟩
        by_contra hle
        push Not at hle
        exact hnot ⟨h1, Nat.le_floor hle⟩ hpr
      · rintro ⟨⟨h1, h2⟩, hpr, hgt⟩
        refine ⟨⟨⟨h1, h2⟩, hpr⟩, fun hI _ => ?_⟩
        have hle : (p : ℝ) ≤ x := le_trans (by exact_mod_cast hI.2) (Nat.floor_le hxpos.le)
        linarith
    rw [hsdiff]; ring
  have hlog4x_pos : (0 : ℝ) < Real.log (4 * x) := Real.log_pos (by
    have : (1 : ℝ) < (10 : ℝ) ^ 16 := by norm_num
    linarith [hx16])
  have hterm :
      ∑ p ∈ (Finset.Icc 1 ⌊4 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x < (p : ℝ)),
          Real.log (p : ℝ) ≤
        (4 * x * Real.log (4 * x)) *
          ∑ p ∈ (Finset.Icc 1 ⌊4 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x < (p : ℝ)),
            (1 : ℝ) / (p : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    rcases Finset.mem_filter.mp hp with ⟨hI, hpr, _⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
    have hp_le : (p : ℝ) ≤ 4 * x := le_trans (by exact_mod_cast (Finset.mem_Icc.mp hI).2) hN_le
    have hlogp_le : Real.log (p : ℝ) ≤ Real.log (4 * x) := Real.log_le_log hp_pos hp_le
    rw [mul_one_div, le_div_iff₀ hp_pos]
    nlinarith [Real.log_nonneg (by exact_mod_cast hpr.one_le : (1 : ℝ) ≤ (p : ℝ))]
  rw [hdiff_eq] at htheta_diff
  have h1 : x ≤ (4 * x * Real.log (4 * x)) *
      ∑ p ∈ (Finset.Icc 1 ⌊4 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x < (p : ℝ)),
        (1 : ℝ) / (p : ℝ) :=
    le_trans htheta_diff hterm
  rw [div_le_iff₀ (by positivity)]
  have h2 : (4 * x * Real.log (4 * x)) *
      ∑ p ∈ (Finset.Icc 1 ⌊4 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x < (p : ℝ)),
        (1 : ℝ) / (p : ℝ) =
      x * ((4 * Real.log (4 * x)) *
        ∑ p ∈ (Finset.Icc 1 ⌊4 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x < (p : ℝ)),
          (1 : ℝ) / (p : ℝ)) := by
    ring
  rw [h2] at h1
  exact le_of_mul_le_mul_left (by linarith) hxpos

open Classical in
private lemma marks_sum_inv_primes_exp_interval_ge {T : ℝ} (hT : 40 ≤ T) :
    (1 : ℝ) / 24 ≤
      ∑ p ∈ (Finset.Icc 1 ⌊Real.exp (2 * T)⌋₊).filter
        (fun p : ℕ => p.Prime ∧ Real.exp T < (p : ℝ)), (1 : ℝ) / (p : ℝ) := by
  have hlog4_pos : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
  have hlog4_le : Real.log 4 ≤ (3 : ℝ) / 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have h2 : Real.log 2 < (7 : ℝ) / 10 := by linarith [Real.log_two_lt_d9]
    linarith
  set m : ℕ := ⌊T / Real.log 4⌋₊
  let piece := fun r : ℕ =>
    (Finset.Icc 1 ⌊4 * ((4 : ℝ) ^ r * Real.exp T)⌋₊).filter
      (fun p : ℕ => p.Prime ∧ (4 : ℝ) ^ r * Real.exp T < (p : ℝ))
  have hdisj : Set.PairwiseDisjoint (Finset.range m : Set ℕ) piece := by
    intro r₁ _ r₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_filter.mp hp1 with ⟨hI1, _, hgt1⟩
    rcases Finset.mem_filter.mp hp2 with ⟨hI2, _, hgt2⟩
    have hle1 : (p : ℝ) ≤ 4 * ((4 : ℝ) ^ r₁ * Real.exp T) :=
      le_trans (by exact_mod_cast (Finset.mem_Icc.mp hI1).2) (Nat.floor_le (by positivity))
    have hle2 : (p : ℝ) ≤ 4 * ((4 : ℝ) ^ r₂ * Real.exp T) :=
      le_trans (by exact_mod_cast (Finset.mem_Icc.mp hI2).2) (Nat.floor_le (by positivity))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h4 : (4 : ℝ) * (4 : ℝ) ^ r₁ ≤ (4 : ℝ) ^ r₂ := by
        calc (4 : ℝ) * (4 : ℝ) ^ r₁ = (4 : ℝ) ^ (r₁ + 1) := by rw [pow_succ, mul_comm]
          _ ≤ (4 : ℝ) ^ r₂ := pow_le_pow_right₀ (by norm_num) hlt
      have := mul_le_mul_of_nonneg_right h4 (Real.exp_pos T).le
      linarith
    · have h4 : (4 : ℝ) * (4 : ℝ) ^ r₂ ≤ (4 : ℝ) ^ r₁ := by
        calc (4 : ℝ) * (4 : ℝ) ^ r₂ = (4 : ℝ) ^ (r₂ + 1) := by rw [pow_succ, mul_comm]
          _ ≤ (4 : ℝ) ^ r₁ := pow_le_pow_right₀ (by norm_num) hgt
      have := mul_le_mul_of_nonneg_right h4 (Real.exp_pos T).le
      linarith
  have hsub : (Finset.range m).biUnion piece ⊆
      (Finset.Icc 1 ⌊Real.exp (2 * T)⌋₊).filter (fun p : ℕ => p.Prime ∧ Real.exp T < (p : ℝ)) := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨r, hr, hpr⟩
    rcases Finset.mem_filter.mp hpr with ⟨hI, hprime, hgt⟩
    have hr_lt : r < m := Finset.mem_range.mp hr
    have hr1_le : ((r + 1 : ℕ) : ℝ) ≤ T / Real.log 4 := by
      have : r + 1 ≤ m := hr_lt
      exact le_trans (by exact_mod_cast this) (Nat.floor_le (div_nonneg (by linarith) hlog4_pos.le))
    have h4r1 : 4 * ((4 : ℝ) ^ r * Real.exp T) ≤ Real.exp (2 * T) := by
      have h1 : (4 : ℝ) ^ (r + 1) ≤ Real.exp T := by
        have hlog : ((r + 1 : ℕ) : ℝ) * Real.log 4 ≤ T := (le_div_iff₀ hlog4_pos).mp hr1_le
        calc (4 : ℝ) ^ (r + 1) = Real.exp (((r + 1 : ℕ) : ℝ) * Real.log 4) := by
              rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 4),
                Real.rpow_natCast]
          _ ≤ Real.exp T := Real.exp_le_exp.mpr hlog
      have h2 : 4 * ((4 : ℝ) ^ r * Real.exp T) = (4 : ℝ) ^ (r + 1) * Real.exp T := by
        rw [pow_succ]; ring
      rw [h2, show 2 * T = T + T by ring, Real.exp_add]
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos T).le
    have hgtT : Real.exp T < (p : ℝ) := by
      have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ r := one_le_pow₀ (by norm_num)
      nlinarith [Real.exp_pos T]
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1,
      le_trans (Finset.mem_Icc.mp hI).2 (Nat.floor_mono h4r1)⟩, hprime, hgtT⟩
  have hexp40 : (10 : ℝ) ^ 16 ≤ Real.exp T := by
    have h1 : (10 : ℝ) ≤ Real.exp (5 / 2 : ℝ) := by
      have h5 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 2) 5
      norm_num [Finset.sum_range_succ, Nat.factorial] at h5
      linarith
    calc (10 : ℝ) ^ 16 ≤ (Real.exp (5 / 2 : ℝ)) ^ 16 := pow_le_pow_left₀ (by norm_num) h1 16
      _ = Real.exp (16 * (5 / 2 : ℝ)) := by rw [← Real.exp_nat_mul]; norm_num
      _ = Real.exp 40 := by norm_num
      _ ≤ Real.exp T := Real.exp_le_exp.mpr hT
  have hpiece_ge : ∀ r ∈ Finset.range m, (1 : ℝ) / (8 * T) ≤ ∑ p ∈ piece r, (1 : ℝ) / (p : ℝ) := by
    intro r hr
    have hr_lt : r < m := Finset.mem_range.mp hr
    have hr1_le : ((r + 1 : ℕ) : ℝ) ≤ T / Real.log 4 :=
      le_trans (by exact_mod_cast hr_lt) (Nat.floor_le (div_nonneg (by linarith) hlog4_pos.le))
    have h4r1 : 4 * ((4 : ℝ) ^ r * Real.exp T) ≤ Real.exp (2 * T) := by
      have h1 : (4 : ℝ) ^ (r + 1) ≤ Real.exp T := by
        have hlog : ((r + 1 : ℕ) : ℝ) * Real.log 4 ≤ T := (le_div_iff₀ hlog4_pos).mp hr1_le
        calc (4 : ℝ) ^ (r + 1) = Real.exp (((r + 1 : ℕ) : ℝ) * Real.log 4) := by
              rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 4),
                Real.rpow_natCast]
          _ ≤ Real.exp T := Real.exp_le_exp.mpr hlog
      have h2 : 4 * ((4 : ℝ) ^ r * Real.exp T) = (4 : ℝ) ^ (r + 1) * Real.exp T := by
        rw [pow_succ]; ring
      rw [h2, show 2 * T = T + T by ring, Real.exp_add]
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos T).le
    have hx16 : (10 : ℝ) ^ 16 ≤ (4 : ℝ) ^ r * Real.exp T := by
      have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ r := one_le_pow₀ (by norm_num)
      nlinarith [Real.exp_pos T]
    have hlog_le : Real.log (4 * ((4 : ℝ) ^ r * Real.exp T)) ≤ 2 * T := by
      rw [Real.log_le_iff_le_exp (by positivity)]; exact h4r1
    have hlog_pos : 0 < Real.log (4 * ((4 : ℝ) ^ r * Real.exp T)) :=
      Real.log_pos (by linarith [show (1 : ℝ) < (10 : ℝ) ^ 16 by norm_num])
    exact le_trans (by
      rw [show (8 : ℝ) * T = 4 * (2 * T) by ring]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith))
      (marks_sum_inv_primes_quad_ge hx16)
  have hm_ge : T / 3 ≤ (m : ℝ) := by
    have h1 : T / Real.log 4 - 1 < (m : ℝ) := by linarith [Nat.lt_floor_add_one (T / Real.log 4)]
    have h2 : (2 : ℝ) / 3 * T ≤ T / Real.log 4 := by
      rw [le_div_iff₀ hlog4_pos]; nlinarith
    linarith
  calc
    (1 : ℝ) / 24 = (T / 3) * ((1 : ℝ) / (8 * T)) := by field_simp [(by linarith : T ≠ 0)]; ring
    _ ≤ (m : ℝ) * ((1 : ℝ) / (8 * T)) := mul_le_mul_of_nonneg_right hm_ge (by positivity)
    _ = ∑ _r ∈ Finset.range m, (1 : ℝ) / (8 * T) := by simp
    _ ≤ ∑ r ∈ Finset.range m, ∑ p ∈ piece r, (1 : ℝ) / (p : ℝ) := Finset.sum_le_sum hpiece_ge
    _ = ∑ p ∈ (Finset.range m).biUnion piece, (1 : ℝ) / (p : ℝ) :=
          (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ p ∈ (Finset.Icc 1 ⌊Real.exp (2 * T)⌋₊).filter
          (fun p : ℕ => p.Prime ∧ Real.exp T < (p : ℝ)), (1 : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity

lemma one_lt_log_of_three_le {N : ℕ} (hN : 3 ≤ N) : (1 : ℝ) < Real.log (N : ℝ) := by
  have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  linarith [Real.exp_one_lt_d9]

lemma lam_one_pos {N k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ} (hF : Family N k lam B₀ θ₂)
    (hB : 0 < B₀) (hN : 3 ≤ N) : 0 < lam 1 := by
  have hL := one_lt_log_of_three_le hN
  have hlogL : 0 < Real.log (Real.log (N : ℝ)) := Real.log_pos hL
  exact lt_of_lt_of_le (mul_pos hB hlogL) hF.1

lemma lam_one_le {N k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ} (hF : Family N k lam B₀ θ₂)
    (hB : 0 < B₀) (hN : 3 ≤ N) : ∀ i : ℕ, 1 ≤ i → i ≤ k → lam 1 ≤ lam i := by
  have h1 := lam_one_pos hF hB hN
  intro i hi hik
  induction i with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact le_rfl
    · have ihn := ih hn (by omega)
      have h7 := hF.2.2 n hn (by omega)
      linarith

lemma lam_seven_le {N k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ} (hF : Family N k lam B₀ θ₂)
    (hB : 0 < B₀) (hN : 3 ≤ N) : ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ k → 7 * lam i ≤ lam j := by
  have h1 := lam_one_pos hF hB hN
  have hle := lam_one_le hF hB hN
  intro i j hi hij hjk
  induction j with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge i n with hlt | hge
    · have ihn := ih hlt (by omega)
      have h7 := hF.2.2 n (by omega) (by omega)
      have hpos : 0 ≤ lam n := le_trans h1.le (hle n (by omega) (by omega))
      linarith
    · have hin : i = n := by omega
      subst hin
      exact hF.2.2 i hi (by omega)

lemma mem_markSet {N k : ℕ} {lam : ℕ → ℝ} {i : Fin k} {ℓ : ℕ} :
    ℓ ∈ markSet N k lam i ↔ (1 ≤ ℓ ∧ ℓ ≤ N) ∧ Nat.Prime ℓ ∧ ¬ (ℓ ∣ N) ∧
      Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)) := by
  unfold markSet
  rw [Finset.mem_filter, Finset.mem_Icc]

lemma markSet_disjoint {N k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ} (hF : Family N k lam B₀ θ₂)
    (hB : 0 < B₀) (hN : 3 ≤ N) {i j : Fin k} (hij : i ≠ j) :
    Disjoint (markSet N k lam i) (markSet N k lam j) := by
  rw [Finset.disjoint_left]
  intro ℓ hi hj
  rw [mem_markSet] at hi hj
  have h1 := lam_one_pos hF hB hN
  have hle := lam_one_le hF hB hN
  have h7 := lam_seven_le hF hB hN
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hlt' : (i : ℕ) < (j : ℕ) := hlt
    have hs := h7 ((i : ℕ) + 1) ((j : ℕ) + 1) (by omega) (by omega) (by omega)
    have hpos : 0 < lam ((i : ℕ) + 1) := lt_of_lt_of_le h1 (hle _ (by omega) (by omega))
    have hexp : Real.exp (2 * lam ((i : ℕ) + 1)) ≤ Real.exp (lam ((j : ℕ) + 1)) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith [hi.2.2.2.2, hj.2.2.2.1]
  · have hgt' : (j : ℕ) < (i : ℕ) := hgt
    have hs := h7 ((j : ℕ) + 1) ((i : ℕ) + 1) (by omega) (by omega) (by omega)
    have hpos : 0 < lam ((j : ℕ) + 1) := lt_of_lt_of_le h1 (hle _ (by omega) (by omega))
    have hexp : Real.exp (2 * lam ((j : ℕ) + 1)) ≤ Real.exp (lam ((i : ℕ) + 1)) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith [hj.2.2.2.2, hi.2.2.2.1]

/-- `InA` is the set of products of one mark from each `P i`, given disjoint mark sets. -/
lemma inA_iff_prod {N k : ℕ} {lam : ℕ → ℝ}
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSet N k lam i) (markSet N k lam j))
    (a : ℕ) :
    InA N k lam a ↔ ∃ f : Fin k → ℕ, (∀ i, f i ∈ markSet N k lam i) ∧ a = ∏ i, f i := by
  classical
  have hinj_of : ∀ f : Fin k → ℕ, (∀ i, f i ∈ markSet N k lam i) → Function.Injective f := by
    intro f hf i j hfij
    by_contra hne
    have hd := hdisj i j hne
    have hi := hf i
    rw [hfij] at hi
    exact Finset.disjoint_left.mp hd hi (hf j)
  constructor
  · rintro ⟨hsq, hcard, hone⟩
    have hex : ∀ i : Fin k, ∃ x, a.primeFactors.filter (fun ℓ => ℓ ∈ markSet N k lam i) = {x} :=
      fun i => Finset.card_eq_one.mp (hone i)
    choose f hf using hex
    have hfmem : ∀ i, f i ∈ a.primeFactors ∧ f i ∈ markSet N k lam i := by
      intro i
      have : f i ∈ a.primeFactors.filter (fun ℓ => ℓ ∈ markSet N k lam i) := by
        rw [hf i]; exact Finset.mem_singleton_self _
      exact Finset.mem_filter.mp this
    have hinj := hinj_of f (fun i => (hfmem i).2)
    have hsub : Finset.univ.image f ⊆ a.primeFactors := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact (hfmem i).1
    have hcardim : (Finset.univ.image f).card = k := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have heq : Finset.univ.image f = a.primeFactors :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcardim, hcard])
    refine ⟨f, fun i => (hfmem i).2, ?_⟩
    rw [← Nat.prod_primeFactors_of_squarefree hsq, ← heq, Finset.prod_image]
    intro x _ y _ hxy
    exact hinj hxy
  · rintro ⟨f, hf, rfl⟩
    have hinj := hinj_of f hf
    have hprime : ∀ i ∈ (Finset.univ : Finset (Fin k)), (f i).Prime :=
      fun i _ => (mem_markSet.mp (hf i)).2.1
    obtain ⟨hsq, hpf⟩ := marks_squarefree_prod_distinct_primes Finset.univ f hprime
      (hinj.injOn)
    refine ⟨hsq, ?_, ?_⟩
    · rw [hpf, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    · intro i
      rw [Finset.card_eq_one]
      refine ⟨f i, ?_⟩
      ext x
      rw [hpf, Finset.mem_filter, Finset.mem_singleton, Finset.mem_image]
      constructor
      · rintro ⟨⟨j, _, rfl⟩, hj⟩
        by_contra hne
        have hji : j ≠ i := fun h => hne (h ▸ rfl)
        exact Finset.disjoint_left.mp (hdisj j i hji) (hf j) hj
      · rintro rfl
        exact ⟨⟨i, Finset.mem_univ _, rfl⟩, hf i⟩

lemma lam_mono {N k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ} (hF : Family N k lam B₀ θ₂)
    (hB : 0 < B₀) (hN : 3 ≤ N) : ∀ i j : ℕ, 1 ≤ i → i ≤ j → j ≤ k → lam i ≤ lam j := by
  intro i j hi hij hjk
  rcases Nat.lt_or_ge i j with hlt | hge
  · have h7 := lam_seven_le hF hB hN i j hi hlt hjk
    have hpos : 0 < lam i :=
      lt_of_lt_of_le (lam_one_pos hF hB hN) (lam_one_le hF hB hN i hi (by omega))
    linarith
  · have : i = j := by omega
    subst this; exact le_rfl

lemma primeFactors_card_le_two_log {n : ℕ} (hn : 1 ≤ n) :
    (n.primeFactors.card : ℝ) ≤ 2 * Real.log (n : ℝ) := by
  have hprod_le : 2 ^ n.primeFactors.card ≤ n := by
    have h1 : 2 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p := by
      calc 2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, 2 := by simp
        _ ≤ ∏ p ∈ n.primeFactors, p :=
              Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    have h2 : ∏ p ∈ n.primeFactors, p ≤ n :=
      Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)
    exact h1.trans h2
  have hreal : ((2 : ℝ) ^ n.primeFactors.card) ≤ (n : ℝ) := by exact_mod_cast hprod_le
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n.primeFactors.card := by positivity
  have hlog : Real.log ((2 : ℝ) ^ n.primeFactors.card) ≤ Real.log (n : ℝ) :=
    Real.log_le_log hpos hreal
  rw [Real.log_pow] at hlog
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith [Nat.cast_nonneg (α := ℝ) n.primeFactors.card]

/-- Crude bounds `1/30 ≤ V_i ≤ 6` (adapted from `KcTargetThm26BilinearV2.Minor.Red.Marks`). -/
lemma Vi_bounds {N k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ} (hF : Family N k lam B₀ θ₂)
    (hB : 0 < B₀) (hN : 4 ≤ N) (hT40 : 40 ≤ lam 1)
    (hlamk : 2 * lam k ≤ Real.log (N : ℝ))
    (hHsub : 2 * Real.log (N : ℝ) * Real.exp (-(lam 1)) ≤ 1 / 120) :
    (∀ i : Fin k, (1 : ℝ) / 30 ≤ ∑ p ∈ markSet N k lam i, (1 : ℝ) / (p : ℝ) ∧
        ∑ p ∈ markSet N k lam i, (1 : ℝ) / (p : ℝ) ≤ 6) ∧
      ((1 : ℝ) / 30) ^ k ≤ Vmass N k lam ∧ Vmass N k lam ≤ (6 : ℝ) ^ k := by
  have hN3 : 3 ≤ N := by omega
  set L := Real.log (N : ℝ) with hLdef
  have hL : (1 : ℝ) < L := one_lt_log_of_three_le hN3
  have hLpos : (0 : ℝ) < L := by linarith
  have hper : ∀ i : Fin k, (1 : ℝ) / 30 ≤ ∑ p ∈ markSet N k lam i, (1 : ℝ) / (p : ℝ) ∧
      ∑ p ∈ markSet N k lam i, (1 : ℝ) / (p : ℝ) ≤ 6 := by
    intro i
    set T : ℝ := lam ((i : ℕ) + 1) with hTdef
    have hT1 : lam 1 ≤ T := lam_one_le hF hB hN3 _ (by omega) (by omega)
    have hT_ge : 40 ≤ T := le_trans hT40 hT1
    have hTk : T ≤ lam k := lam_mono hF hB hN3 _ _ (by omega) (by omega) le_rfl
    have h2T_le : 2 * T ≤ L := by linarith
    have hexp2T_le_H : Real.exp (2 * T) ≤ (N : ℝ) := by
      calc Real.exp (2 * T) ≤ Real.exp L := Real.exp_le_exp.mpr h2T_le
        _ = (N : ℝ) := Real.exp_log (by positivity)
    set Full : Finset ℕ := (Finset.Icc 1 ⌊Real.exp (2 * T)⌋₊).filter
      (fun p : ℕ => p.Prime ∧ Real.exp T < (p : ℝ))
    have hPsub : markSet N k lam i ⊆ Full := by
      intro p hp
      rcases mem_markSet.mp hp with ⟨hI, hpr, _, hgt, hle⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hI.1, ?_⟩, hpr, hgt⟩
      exact Nat.le_floor hle
    set Hbad : Finset ℕ := N.primeFactors.filter (fun p : ℕ => Real.exp T < (p : ℝ))
    have hFsub : Full ⊆ markSet N k lam i ∪ Hbad := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hI, hpr, hgt⟩
      have hp_le_exp : (p : ℝ) ≤ Real.exp (2 * T) :=
        le_trans (by exact_mod_cast (Finset.mem_Icc.mp hI).2) (Nat.floor_le (by positivity))
      have hp_le_H : p ≤ N := by
        have : (p : ℝ) ≤ (N : ℝ) := hp_le_exp.trans hexp2T_le_H
        exact_mod_cast this
      by_cases hdvd : p ∣ N
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨hpr, hdvd, by omega⟩, hgt⟩)
      · exact Finset.mem_union_left _ (mem_markSet.mpr
          ⟨⟨(Finset.mem_Icc.mp hI).1, hp_le_H⟩, hpr, hdvd, hgt, hp_le_exp⟩)
    have hupper : ∑ p ∈ markSet N k lam i, (1 : ℝ) / (p : ℝ) ≤ 6 := by
      calc ∑ p ∈ markSet N k lam i, (1 : ℝ) / (p : ℝ) ≤ ∑ p ∈ Full, (1 : ℝ) / (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hPsub fun _ _ _ => by positivity
        _ ≤ 6 := marks_sum_inv_primes_exp_interval_le (by linarith : 4 ≤ T)
    have hdiv_sum : ∑ p ∈ Hbad, (1 : ℝ) / (p : ℝ) ≤ 1 / 120 := by
      have hterm : ∀ p ∈ Hbad, (1 : ℝ) / (p : ℝ) ≤ Real.exp (-(lam 1)) := by
        intro p hp
        have hgt := (Finset.mem_filter.mp hp).2
        have hge : Real.exp (lam 1) < (p : ℝ) :=
          lt_of_le_of_lt (Real.exp_le_exp.mpr hT1) hgt
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (Real.exp_pos _) hge.le
      calc
        ∑ p ∈ Hbad, (1 : ℝ) / (p : ℝ)
            ≤ ∑ _p ∈ Hbad, Real.exp (-(lam 1)) := Finset.sum_le_sum hterm
        _ = (Hbad.card : ℝ) * Real.exp (-(lam 1)) := by simp
        _ ≤ (N.primeFactors.card : ℝ) * Real.exp (-(lam 1)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) (by positivity)
        _ ≤ (2 * L) * Real.exp (-(lam 1)) :=
              mul_le_mul_of_nonneg_right (primeFactors_card_le_two_log (by omega)) (by positivity)
        _ ≤ 1 / 120 := hHsub
    have hlower : (1 : ℝ) / 30 ≤ ∑ p ∈ markSet N k lam i, (1 : ℝ) / (p : ℝ) := by
      have hF_ge := marks_sum_inv_primes_exp_interval_ge hT_ge
      have h1 : ∑ p ∈ Full, (1 : ℝ) / (p : ℝ) ≤
          ∑ p ∈ markSet N k lam i ∪ Hbad, (1 : ℝ) / (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hFsub fun _ _ _ => by positivity
      have hunion := Finset.sum_union_inter (s₁ := markSet N k lam i) (s₂ := Hbad)
        (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
      have hinter : 0 ≤ ∑ p ∈ markSet N k lam i ∩ Hbad, (1 : ℝ) / (p : ℝ) :=
        Finset.sum_nonneg fun _ _ => by positivity
      linarith
    exact ⟨hlower, hupper⟩
  refine ⟨hper, ?_, ?_⟩
  · unfold Vmass
    calc ((1 : ℝ) / 30) ^ k = ∏ _i : Fin k, ((1 : ℝ) / 30) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ i : Fin k, ∑ p ∈ markSet N k lam i, (1 : ℝ) / (p : ℝ) :=
          marks_prod_le_prod_nonneg (fun _ _ => by positivity) (fun i _ => (hper i).1)
  · unfold Vmass
    calc ∏ i : Fin k, ∑ p ∈ markSet N k lam i, (1 : ℝ) / (p : ℝ) ≤ ∏ _i : Fin k, (6 : ℝ) :=
          marks_prod_le_prod_nonneg (fun i _ => by linarith [(hper i).1]) (fun i _ => (hper i).2)
      _ = (6 : ℝ) ^ k := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma exp_twenty_ge : (1296 : ℝ) ≤ Real.exp 20 := by
  have h5 : (6 : ℝ) ≤ Real.exp 5 := by linarith [Real.add_one_le_exp (5 : ℝ)]
  have h20 : Real.exp 20 = Real.exp 5 ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h20]
  calc (1296 : ℝ) = 6 ^ 4 := by norm_num
    _ ≤ Real.exp 5 ^ 4 := pow_le_pow_left₀ (by norm_num) h5 4

/-- For `log N ≥ e^20` an admissible family satisfies the size hypotheses of `Vi_bounds`. -/
lemma family_large {N k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ} (hF : Family N k lam B₀ θ₂)
    (hB : 2 ≤ B₀) (hθ2 : θ₂ < 1 / 2) (hL : Real.exp 20 ≤ Real.log (N : ℝ)) :
    40 ≤ lam 1 ∧ 2 * lam k ≤ Real.log (N : ℝ) ∧
      2 * Real.log (N : ℝ) * Real.exp (-(lam 1)) ≤ 1 / 120 := by
  set L := Real.log (N : ℝ) with hLdef
  have h1296 := exp_twenty_ge
  have hLpos : 0 < L := by linarith
  have hlogL : 20 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hLpos]; exact hL
  have hlam1 : B₀ * Real.log L ≤ lam 1 := hF.1
  have h2log : 2 * Real.log L ≤ lam 1 := by nlinarith
  refine ⟨by linarith, ?_, ?_⟩
  · have hk : lam k ≤ L ^ θ₂ := hF.2.1
    have hL1 : 1 ≤ L := by linarith
    have hrp : L ^ θ₂ ≤ L ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hL1 hθ2.le
    rw [← Real.sqrt_eq_rpow] at hrp
    have hsq := Real.sq_sqrt hLpos.le
    have hs2 : 2 ≤ Real.sqrt L := by
      rw [Real.le_sqrt (by norm_num) hLpos.le]; linarith
    nlinarith [Real.sqrt_nonneg L]
  · have hexp : Real.exp (-(lam 1)) ≤ Real.exp (-(2 * Real.log L)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hval : Real.exp (-(2 * Real.log L)) = 1 / (L * L) := by
      rw [Real.exp_neg, show 2 * Real.log L = Real.log (L * L) by
        rw [Real.log_mul hLpos.ne' hLpos.ne']; ring, Real.exp_log (by positivity), one_div]
    rw [hval] at hexp
    have hLL : 0 < L * L := by positivity
    calc 2 * L * Real.exp (-(lam 1)) ≤ 2 * L * (1 / (L * L)) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = 2 / L := by field_simp
      _ ≤ 1 / 120 := by rw [div_le_div_iff₀ hLpos (by norm_num)]; linarith

end KcThm16.MinRed
