import Conjectures.Goldbach.R32TaoZieglerPartialSumsets.MaynardQuadS2
import Conjectures.Goldbach.R32TaoZieglerPartialSumsets.MaynardQuadS3

open Finset BigOperators

namespace TZPS

/-!
Multi-scale block parameters `blockA` / `blockK`, product weight `yProd`,
1D prime-divisibility upper bounds, and the 3 Markov bounds yielding
`D_sqf_yProd_bounds` and `D2_diag_yProd_lower`.
-/

noncomputable def blockA (r : ℕ) : ℝ :=
  4 * Real.exp ((10 ^ 5 : ℝ) * (2 : ℝ) ^ r)

noncomputable def blockK (r : ℕ) : ℕ :=
  ⌊blockA r / (64 * (2 : ℝ) ^ r * Real.log (1 + blockA r / 4))⌋₊

lemma blockA_ge_100 (r : ℕ) : 100 ≤ blockA r := by
  unfold blockA
  have h2r : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
  have ht : (10 ^ 5 : ℝ) ≤ (10 ^ 5 : ℝ) * (2 : ℝ) ^ r := by nlinarith
  have hexp : 1 + (10 ^ 5 : ℝ) * (2 : ℝ) ^ r ≤ Real.exp ((10 ^ 5 : ℝ) * (2 : ℝ) ^ r) := by
    linarith [Real.add_one_le_exp ((10 ^ 5 : ℝ) * (2 : ℝ) ^ r)]
  linarith

lemma log_one_add_blockA_bounds (r : ℕ) :
    (10 ^ 5 : ℝ) * (2 : ℝ) ^ r ≤ Real.log (1 + blockA r / 4) ∧
    Real.log (1 + blockA r / 4) ≤ 2 * (10 ^ 5 : ℝ) * (2 : ℝ) ^ r := by
  set t : ℝ := (10 ^ 5 : ℝ) * (2 : ℝ) ^ r
  have h2r : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
  have ht1 : (10 ^ 5 : ℝ) ≤ t := by dsimp only [t]; nlinarith
  have hA4 : blockA r / 4 = Real.exp t := by unfold blockA; dsimp only [t]; ring
  rw [hA4]
  constructor
  · have h1 := Real.log_le_log (Real.exp_pos t) (by linarith : Real.exp t ≤ 1 + Real.exp t)
    rwa [Real.log_exp] at h1
  · have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have het : (1 : ℝ) ≤ Real.exp t := Real.one_le_exp (by linarith)
    have hle : 1 + Real.exp t ≤ Real.exp (t + 1) := by
      rw [Real.exp_add]; nlinarith
    have hlog := Real.log_le_log (by positivity) hle
    rw [Real.log_exp] at hlog
    linarith

lemma blockK_ratio_ge_two (r : ℕ) :
    (2 : ℝ) ≤ blockA r / (64 * (2 : ℝ) ^ r * Real.log (1 + blockA r / 4)) := by
  set t : ℝ := (10 ^ 5 : ℝ) * (2 : ℝ) ^ r
  have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have h2r_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
  have ht_ge : (10 ^ 5 : ℝ) ≤ t := by dsimp only [t]; nlinarith
  have hlog_bounds := log_one_add_blockA_bounds r
  have hlog_pos : 0 < Real.log (1 + blockA r / 4) := by linarith
  have hden_pos : 0 < 64 * (2 : ℝ) ^ r * Real.log (1 + blockA r / 4) := by positivity
  rw [le_div_iff₀ hden_pos]
  -- Lower bound `exp t = (exp (t/3))^3 >= (t/3)^3 = t^3 / 27`
  have hexp3 : (t / 3) ^ 3 ≤ Real.exp t := by
    have h1 : t / 3 ≤ Real.exp (t / 3) := by linarith [Real.add_one_le_exp (t / 3)]
    have h2 := pow_le_pow_left₀ (by linarith) h1 3
    rw [← Real.exp_nat_mul] at h2
    have h3 : ((3 : ℕ) : ℝ) * (t / 3) = t := by push_cast; ring
    rwa [h3] at h2
  have hA_ge : 4 * (t / 3) ^ 3 ≤ blockA r := by
    unfold blockA; change 4 * (t / 3) ^ 3 ≤ 4 * Real.exp t; linarith
  have hden_le : 2 * (64 * (2 : ℝ) ^ r * Real.log (1 + blockA r / 4)) ≤ 256 * t ^ 2 := by
    have h1 : Real.log (1 + blockA r / 4) ≤ 2 * t := by dsimp only [t]; linarith [hlog_bounds.2]
    have h2 : (2 : ℝ) ^ r ≤ t := by dsimp only [t]; nlinarith
    have h3 : (2 : ℝ) ^ r * Real.log (1 + blockA r / 4) ≤ 2 * t ^ 2 := by nlinarith
    linarith
  have hcube : 256 * t ^ 2 ≤ 4 * (t / 3) ^ 3 := by
    have h1 : 4 * (t / 3) ^ 3 = (4 / 27 : ℝ) * t * t ^ 2 := by ring
    rw [h1]
    nlinarith [sq_nonneg t]
  linarith

lemma blockK_ge_two (r : ℕ) : 2 ≤ blockK r := by
  unfold blockK
  exact Nat.le_floor (blockK_ratio_ge_two r)

lemma blockK_bounds (r : ℕ) :
    blockA r / (128 * (2 : ℝ) ^ r * Real.log (1 + blockA r / 4)) ≤ (blockK r : ℝ) ∧
    (blockK r : ℝ) ≤ blockA r / (64 * (2 : ℝ) ^ r * Real.log (1 + blockA r / 4)) := by
  set q : ℝ := blockA r / (64 * (2 : ℝ) ^ r * Real.log (1 + blockA r / 4))
  have hq2 : (2 : ℝ) ≤ q := blockK_ratio_ge_two r
  constructor
  · have hlt : q - 1 < (⌊q⌋₊ : ℝ) := Nat.sub_one_lt_floor q
    have hhalf : blockA r / (128 * (2 : ℝ) ^ r * Real.log (1 + blockA r / 4)) = q / 2 := by
      dsimp only [q]; ring
    rw [hhalf]
    change q / 2 ≤ (⌊q⌋₊ : ℝ)
    linarith
  · exact Nat.floor_le (by linarith)

lemma sum_blockK_ratio_le (R_blk : ℕ) :
    (∑ r ∈ Finset.range R_blk, (blockK r : ℝ) * (4 * Real.log (1 + blockA r / 4) / blockA r)) ≤ 1 / 8 := by
  have hpt : ∀ r ∈ Finset.range R_blk,
      (blockK r : ℝ) * (4 * Real.log (1 + blockA r / 4) / blockA r) ≤ (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ r := by
    intro r _
    have hA_pos : 0 < blockA r := lt_of_lt_of_le (by norm_num) (blockA_ge_100 r)
    have hlog_pos : 0 < Real.log (1 + blockA r / 4) := by
      have h1 := (log_one_add_blockA_bounds r).1
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
      linarith
    have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    have hle := (blockK_bounds r).2
    have hm := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ 4 * Real.log (1 + blockA r / 4) / blockA r)
    refine hm.trans_eq ?_
    rw [one_div_pow]
    set Lr := Real.log (1 + blockA r / 4)
    have hLr_ne : Lr ≠ 0 := hlog_pos.ne'
    field_simp [hA_pos.ne', hLr_ne, h2r_pos.ne']
    ring
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [← Finset.mul_sum]
  have hgeom : ∀ n : ℕ, (∑ r ∈ Finset.range n, (1 / 2 : ℝ) ^ r) ≤ 2 := by
    intro n
    have hexact : (∑ r ∈ Finset.range n, (1 / 2 : ℝ) ^ r) = 2 - 2 * (1 / 2 : ℝ) ^ n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        ring
    rw [hexact]
    have : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ n := by positivity
    linarith
  have h := hgeom R_blk
  linarith

/-! ### Product weight `yProd` and 1D coordinate identities -/

noncomputable def yProd {K : ℕ} (W : ℕ) (A : Fin K → ℝ) (R : ℕ) (r : Fin K → ℕ) : ℝ :=
  if r ∈ TupleBox K R W then ∏ i : Fin K, wt1 W (A i) R (r i) else 0

lemma yProd_supp {K W R : ℕ} {A : Fin K → ℝ} {r : Fin K → ℕ} (hr : r ∉ TupleBox K R W) :
    yProd W A R r = 0 := by
  unfold yProd; simp [hr]

lemma yProd_nonneg {K W R : ℕ} {A : Fin K → ℝ} (hA : ∀ i, 0 ≤ A i) (hR : 2 ≤ R) (r : Fin K → ℕ) :
    0 ≤ yProd W A R r := by
  unfold yProd
  split_ifs
  · exact Finset.prod_nonneg fun i _ => wt1_nonneg (hA i) hR
  · exact le_rfl

lemma yProd_le_prod {K W R : ℕ} {A : Fin K → ℝ} (hA : ∀ i, 0 ≤ A i) (hR : 2 ≤ R) (r : Fin K → ℕ) :
    yProd W A R r ≤ ∏ i : Fin K, wt1 W (A i) R (r i) := by
  unfold yProd
  split_ifs
  · exact le_rfl
  · exact Finset.prod_nonneg fun i _ => wt1_nonneg (hA i) hR

lemma yProd_dec {K W R : ℕ} {A : Fin K → ℝ} (hA : ∀ i, 0 ≤ A i) (hR : 2 ≤ R)
    (r c : Fin K → ℕ) (hc : ∀ i, 1 ≤ c i) :
    yProd W A R (fun i => r i * c i) ≤ yProd W A R r := by
  by_cases hrc : (fun i => r i * c i) ∈ TupleBox K R W
  · have hrc_f := mem_filter.mp hrc
    have hrc' := mem_SqfTupleBox_iff.mp hrc_f.1
    have hr_sqbox : r ∈ SqfTupleBox K R W := by
      rw [mem_SqfTupleBox_iff]; intro i
      have hr_pos : 1 ≤ r i := by
        by_contra h0; have hr0 : r i = 0 := by omega
        have := (hrc' i).1; rw [hr0, zero_mul] at this; omega
      exact ⟨hr_pos, (Nat.le_mul_of_pos_right (r i) (hc i)).trans (hrc' i).2.1,
        squarefree_of_dvd (hrc' i).2.2.1 (dvd_mul_right (r i) (c i)),
        (hrc' i).2.2.2.coprime_dvd_left (dvd_mul_right (r i) (c i))⟩
    have hprod_dvd : (∏ i : Fin K, r i) ∣ ∏ i : Fin K, (r i * c i) :=
      Finset.prod_dvd_prod_of_dvd r (fun i => r i * c i) fun i _ => dvd_mul_right (r i) (c i)
    have hrc_pos : 0 < ∏ i : Fin K, (r i * c i) := Finset.prod_pos fun i _ => (hrc' i).1
    have hr_tb : r ∈ TupleBox K R W :=
      mem_filter.mpr ⟨hr_sqbox, squarefree_of_dvd hrc_f.2.1 hprod_dvd,
        (Nat.le_of_dvd hrc_pos hprod_dvd).trans hrc_f.2.2⟩
    unfold yProd
    simp only [hrc, hr_tb, ↓reduceIte]
    exact prod_le_prod_nonneg (fun i _ => wt1_nonneg (hA i) hR) fun i _ => wt1_mul_le (hA i) hR
  · rw [yProd_supp hrc]; exact yProd_nonneg hA hR r

private lemma wt1_eq_zero_of_not_CoordSqf {W R d : ℕ} {A : ℝ} (hd : d ∈ Finset.Icc 1 R)
    (hnot : d ∉ CoordSqf R W) : wt1 W A R d = 0 := by
  unfold wt1
  split_ifs with h
  · exfalso; exact hnot (mem_CoordSqf_iff.mpr ⟨h.1, (mem_Icc.mp hd).2, h.2.2.1, h.2.2.2⟩)
  · rfl

lemma I1_eq_sum_CoordSqf (W : ℕ) (A : ℝ) (R : ℕ) :
    I1 W A R = ∑ d ∈ CoordSqf R W, (wt1 W A R d) ^ 2 / (d.totient : ℝ) := by
  unfold I1
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnd => ?_
  rw [wt1_eq_zero_of_not_CoordSqf hd hnd]; simp

lemma J1_eq_sum_CoordSqf (W : ℕ) (A : ℝ) (R : ℕ) :
    J1 W A R = ∑ d ∈ CoordSqf R W, wt1 W A R d / (d.totient : ℝ) := by
  unfold J1
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnd => ?_
  rw [wt1_eq_zero_of_not_CoordSqf hd hnd]; simp

lemma M1_eq_sum_CoordSqf (W : ℕ) (A : ℝ) (R : ℕ) :
    M1 W A R = ∑ d ∈ CoordSqf R W, (Real.log (d : ℝ) / Real.log (R : ℝ)) * (wt1 W A R d) ^ 2 / (d.totient : ℝ) := by
  unfold M1
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnd => ?_
  rw [wt1_eq_zero_of_not_CoordSqf hd hnd]; simp

private lemma sum_CoordSqf_dvd_prime_wt1_sq_le {W R p : ℕ} {A : ℝ}
    (hA : 0 ≤ A) (hR : 2 ≤ R) (hp : p.Prime) :
    (∑ d ∈ (CoordSqf R W).filter (fun d => p ∣ d), (wt1 W A R d) ^ 2 / (d.totient : ℝ)) ≤
      (1 / ((p : ℝ) - 1)) * I1 W A R := by
  have hp_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    linarith
  have hpt : ∀ d ∈ (CoordSqf R W).filter (fun d => p ∣ d),
      (wt1 W A R d) ^ 2 / (d.totient : ℝ) ≤
        (1 / ((p : ℝ) - 1)) * ((wt1 W A R (d / p)) ^ 2 / ((d / p).totient : ℝ)) := by
    intro d hd
    have hd' := mem_CoordSqf_iff.mp (mem_filter.mp hd).1
    have hpd := (mem_filter.mp hd).2
    have hcop := coprime_div_of_squarefree hd'.2.2.1 hpd
    have hmul : (d / p) * p = d := by rw [mul_comm]; exact Nat.mul_div_cancel' hpd
    have hwt : wt1 W A R d ≤ wt1 W A R (d / p) := by
      conv_lhs => rw [← hmul]
      exact wt1_mul_le hA hR
    have hsq := pow_le_pow_left₀ (wt1_nonneg hA hR) hwt 2
    have htot : (d.totient : ℝ) = ((p : ℝ) - 1) * ((d / p).totient : ℝ) := by
      have h1 : d.totient = p.totient * (d / p).totient := by
        conv_lhs => rw [← Nat.mul_div_cancel' hpd]
        exact Nat.totient_mul hcop
      rw [h1, Nat.totient_prime hp, Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one]
    rw [htot]
    have hdiv := div_le_div_of_nonneg_right hsq (mul_nonneg hp_pos.le (Nat.cast_nonneg ((d / p).totient)))
    exact hdiv.trans_eq (by rw [div_mul_eq_div_div]; ring)
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [← Finset.mul_sum, I1_eq_sum_CoordSqf]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hinj : Set.InjOn (fun d : ℕ => d / p) (((CoordSqf R W).filter (fun d => p ∣ d)) : Set ℕ) := by
    intro d1 hd1 d2 hd2 heq
    dsimp only at heq
    rw [← Nat.mul_div_cancel' (mem_filter.mp (Finset.mem_coe.mp hd1)).2,
        ← Nat.mul_div_cancel' (mem_filter.mp (Finset.mem_coe.mp hd2)).2, heq]
  have hsub : ((CoordSqf R W).filter (fun d => p ∣ d)).image (fun d => d / p) ⊆ CoordSqf R W := by
    intro a ha
    obtain ⟨d, hd, rfl⟩ := mem_image.mp ha
    have hd' := mem_CoordSqf_iff.mp (mem_filter.mp hd).1
    have hpd := (mem_filter.mp hd).2
    have hdvd : d / p ∣ d := ⟨p, by rw [mul_comm, Nat.mul_div_cancel' hpd]⟩
    exact mem_CoordSqf_iff.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hpd) hp.pos,
      (Nat.div_le_self _ _).trans hd'.2.1, squarefree_of_dvd hd'.2.2.1 hdvd, hd'.2.2.2.coprime_dvd_left hdvd⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun a : ℕ => (wt1 W A R a) ^ 2 / (a.totient : ℝ)) (fun _ _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
  rwa [Finset.sum_image hinj] at hle

private lemma sum_CoordSqf_dvd_prime_wt1_le {W R p : ℕ} {A : ℝ}
    (hA : 0 ≤ A) (hR : 2 ≤ R) (hp : p.Prime) :
    (∑ d ∈ (CoordSqf R W).filter (fun d => p ∣ d), wt1 W A R d / (d.totient : ℝ)) ≤
      (1 / ((p : ℝ) - 1)) * J1 W A R := by
  have hp_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    linarith
  have hpt : ∀ d ∈ (CoordSqf R W).filter (fun d => p ∣ d),
      wt1 W A R d / (d.totient : ℝ) ≤
        (1 / ((p : ℝ) - 1)) * (wt1 W A R (d / p) / ((d / p).totient : ℝ)) := by
    intro d hd
    have hd' := mem_CoordSqf_iff.mp (mem_filter.mp hd).1
    have hpd := (mem_filter.mp hd).2
    have hcop := coprime_div_of_squarefree hd'.2.2.1 hpd
    have hmul : (d / p) * p = d := by rw [mul_comm]; exact Nat.mul_div_cancel' hpd
    have hwt : wt1 W A R d ≤ wt1 W A R (d / p) := by
      conv_lhs => rw [← hmul]
      exact wt1_mul_le hA hR
    have htot : (d.totient : ℝ) = ((p : ℝ) - 1) * ((d / p).totient : ℝ) := by
      have h1 : d.totient = p.totient * (d / p).totient := by
        conv_lhs => rw [← Nat.mul_div_cancel' hpd]
        exact Nat.totient_mul hcop
      rw [h1, Nat.totient_prime hp, Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one]
    rw [htot]
    have hdiv := div_le_div_of_nonneg_right hwt (mul_nonneg hp_pos.le (Nat.cast_nonneg ((d / p).totient)))
    exact hdiv.trans_eq (by rw [div_mul_eq_div_div]; ring)
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [← Finset.mul_sum, J1_eq_sum_CoordSqf]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hinj : Set.InjOn (fun d : ℕ => d / p) (((CoordSqf R W).filter (fun d => p ∣ d)) : Set ℕ) := by
    intro d1 hd1 d2 hd2 heq
    dsimp only at heq
    rw [← Nat.mul_div_cancel' (mem_filter.mp (Finset.mem_coe.mp hd1)).2,
        ← Nat.mul_div_cancel' (mem_filter.mp (Finset.mem_coe.mp hd2)).2, heq]
  have hsub : ((CoordSqf R W).filter (fun d => p ∣ d)).image (fun d => d / p) ⊆ CoordSqf R W := by
    intro a ha
    obtain ⟨d, hd, rfl⟩ := mem_image.mp ha
    have hd' := mem_CoordSqf_iff.mp (mem_filter.mp hd).1
    have hpd := (mem_filter.mp hd).2
    have hdvd : d / p ∣ d := ⟨p, by rw [mul_comm, Nat.mul_div_cancel' hpd]⟩
    exact mem_CoordSqf_iff.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hpd) hp.pos,
      (Nat.div_le_self _ _).trans hd'.2.1, squarefree_of_dvd hd'.2.2.1 hdvd, hd'.2.2.2.coprime_dvd_left hdvd⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun a : ℕ => wt1 W A R a / (a.totient : ℝ)) (fun _ _ _ => div_nonneg (wt1_nonneg hA hR) (Nat.cast_nonneg _))
  rwa [Finset.sum_image hinj] at hle

/-! ### The 3 Markov bounds on `BoxS R W S` -/

private def BoxS {K : ℕ} (R W : ℕ) (S : Finset (Fin K)) : Finset (Fin K → ℕ) :=
  Fintype.piFinset (fun i : Fin K => if i ∈ S then CoordSqf R W else {1})

private noncomputable def wS {K : ℕ} (W : ℕ) (A : Fin K → ℝ) (R : ℕ) (S : Finset (Fin K)) (u : Fin K → ℕ) : ℝ :=
  ∏ i ∈ S, (wt1 W (A i) R (u i)) ^ 2 / ((u i).totient : ℝ)

private lemma wS_nonneg {K W R : ℕ} (A : Fin K → ℝ) (S : Finset (Fin K)) (u : Fin K → ℕ) :
    0 ≤ wS W A R S u :=
  Finset.prod_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

private lemma sum_BoxS_prod {K R W : ℕ} (S : Finset (Fin K)) (g : Fin K → ℕ → ℝ) :
    (∑ u ∈ BoxS R W S, ∏ i ∈ S, g i (u i)) = ∏ i ∈ S, ∑ d ∈ CoordSqf R W, g i d := by
  have hpt : ∀ u ∈ BoxS R W S, (∏ i ∈ S, g i (u i)) = ∏ i : Fin K, if i ∈ S then g i (u i) else 1 := by
    intro u _
    rw [← Finset.prod_filter]
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext i; simp
  rw [Finset.sum_congr rfl hpt]
  dsimp only [BoxS]
  rw [← Finset.prod_univ_sum (t := fun i : Fin K => if i ∈ S then CoordSqf R W else {1})
    (f := fun (i : Fin K) (d : ℕ) => if i ∈ S then g i d else 1)]
  have h1 : ∀ i : Fin K, (∑ d ∈ (if i ∈ S then CoordSqf R W else {1}), if i ∈ S then g i d else 1) =
      if i ∈ S then ∑ d ∈ CoordSqf R W, g i d else 1 := fun i => by
    by_cases hi : i ∈ S
    · simp [hi]
    · simp [hi]
  rw [Finset.prod_congr rfl fun i _ => h1 i, ← Finset.prod_filter]
  refine Finset.prod_congr ?_ (fun _ _ => rfl)
  ext i; simp

private lemma sum_BoxS_wS {K R W : ℕ} (A : Fin K → ℝ) (S : Finset (Fin K)) :
    (∑ u ∈ BoxS R W S, wS W A R S u) = ∏ i ∈ S, I1 W (A i) R := by
  unfold wS
  rw [sum_BoxS_prod (g := fun i d => (wt1 W (A i) R d) ^ 2 / (d.totient : ℝ))]
  refine Finset.prod_congr rfl fun i _ => (I1_eq_sum_CoordSqf W (A i) R).symm

/-- Markov bound 1: failure of `Squarefree (∏ i ∈ S, u i)` has mass `≤ (1/100) * ∏_{i ∈ S} I1(A_i)`. -/
private lemma markov_not_sqf_le {K R D : ℕ} (hR : 2 ≤ R) (hD : 400 * 2 ^ (4 * K * K) ≤ D)
    (A : Fin K → ℝ) (hA : ∀ i, 0 ≤ A i) (S : Finset (Fin K)) :
    (∑ u ∈ (BoxS R (primorial D) S).filter (fun u => ¬ Squarefree (∏ i ∈ S, u i)),
      wS (primorial D) A R S u) ≤ (1 / 100 : ℝ) * ∏ i ∈ S, I1 (primorial D) (A i) R := by
  set W := primorial D
  have hD4 : 4 ≤ D := by
    have h1 : 1 ≤ 2 ^ (4 * K * K) := Nat.one_le_pow _ _ (by norm_num)
    omega
  -- Every `u` with `¬ Squarefree (∏ i ∈ S, u i)` has distinct `i ≠ j` in `S` and prime `p ∈ (Ioc D R).filter Prime` dividing both `u i` and `u j`.
  set P := (Finset.Ioc D R).filter Nat.Prime
  set Pairs := (S ×ˢ S).filter (fun ij => ij.1 ≠ ij.2)
  have hcov : ∀ u ∈ (BoxS R W S).filter (fun u => ¬ Squarefree (∏ i ∈ S, u i)),
      ∃ ij ∈ Pairs, ∃ p ∈ P, p ∣ u ij.1 ∧ p ∣ u ij.2 := by
    intro u hu
    obtain ⟨huB, hnsq⟩ := mem_filter.mp hu
    have hu_sq : ∀ i ∈ S, Squarefree (u i) := fun i hi => by
      have hm := Fintype.mem_piFinset.mp huB i
      simp only [hi, ↓reduceIte, mem_CoordSqf_iff] at hm
      exact hm.2.2.1
    have hex_ncop : ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ¬ Nat.Coprime (u i) (u j) := by
      by_contra hall
      push Not at hall
      apply hnsq
      have hgen : ∀ T : Finset (Fin K), T ⊆ S → Squarefree (∏ i ∈ T, u i) := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _; simp
        | insert a T ha ih =>
          intro hsub
          rw [Finset.prod_insert ha, Nat.squarefree_mul_iff]
          refine ⟨Nat.Coprime.prod_right fun j hj =>
            hall a (hsub (mem_insert_self a T)) j (hsub (mem_insert_of_mem hj)) (fun h => ha (h ▸ hj)),
            hu_sq a (hsub (mem_insert_self a T)), ih (fun x hx => hsub (mem_insert_of_mem hx))⟩
      exact hgen S (Finset.Subset.refl S)
    obtain ⟨i, hi, j, hj, hij, hncop⟩ := hex_ncop
    have hg_ne1 : Nat.gcd (u i) (u j) ≠ 1 := fun h => hncop (Nat.coprime_iff_gcd_eq_one.mpr h)
    set p := (Nat.gcd (u i) (u j)).minFac
    have hp : p.Prime := Nat.minFac_prime hg_ne1
    have hpg : p ∣ Nat.gcd (u i) (u j) := Nat.minFac_dvd _
    have hpi : p ∣ u i := hpg.trans (Nat.gcd_dvd_left _ _)
    have hpj : p ∣ u j := hpg.trans (Nat.gcd_dvd_right _ _)
    have hui := Fintype.mem_piFinset.mp huB i
    simp only [hi, ↓reduceIte, mem_CoordSqf_iff] at hui
    have hp_gt : D < p := by
      by_contra hle
      have hpW : p ∣ W := (prime_dvd_primorial_iff hp).mpr (by omega)
      exact hp.not_dvd_one (hui.2.2.2.gcd_eq_one ▸ Nat.dvd_gcd hpi hpW)
    have hp_le : p ≤ R := (Nat.le_of_dvd (by omega) hpi).trans hui.2.1
    exact ⟨(i, j), mem_filter.mpr ⟨mem_product.mpr ⟨hi, hj⟩, hij⟩, p,
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp_gt, hp_le⟩, hp⟩, hpi, hpj⟩
  have hunion_le : (∑ u ∈ (BoxS R W S).filter (fun u => ¬ Squarefree (∏ i ∈ S, u i)), wS W A R S u) ≤
      ∑ ij ∈ Pairs, ∑ p ∈ P,
        ∑ u ∈ (BoxS R W S).filter (fun u => p ∣ u ij.1 ∧ p ∣ u ij.2), wS W A R S u := by
    have hpt : ∀ u ∈ (BoxS R W S).filter (fun u => ¬ Squarefree (∏ i ∈ S, u i)),
        wS W A R S u ≤ ∑ ij ∈ Pairs, ∑ p ∈ P, if p ∣ u ij.1 ∧ p ∣ u ij.2 then wS W A R S u else 0 := by
      intro u hu
      obtain ⟨ij0, hij0, p0, hp0, h1, h2⟩ := hcov u hu
      have hinner : wS W A R S u ≤ ∑ p ∈ P, if p ∣ u ij0.1 ∧ p ∣ u ij0.2 then wS W A R S u else 0 := by
        have hle := Finset.single_le_sum (f := fun p => if p ∣ u ij0.1 ∧ p ∣ u ij0.2 then wS W A R S u else 0)
          (fun _ _ => by split_ifs; exact wS_nonneg A S u; exact le_rfl) hp0
        simpa [h1, h2] using hle
      exact hinner.trans (Finset.single_le_sum
        (f := fun ij => ∑ p ∈ P, if p ∣ u ij.1 ∧ p ∣ u ij.2 then wS W A R S u else 0)
        (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs; exact wS_nonneg A S u; exact le_rfl) hij0)
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun ij _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun u hu => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hu).1).1, (mem_filter.mp hu).2⟩)
      fun u _ _ => wS_nonneg A S u
  -- Bound each `(ij, p)` term by `(1 / (p - 1)^2) * ∏_{ℓ ∈ S} I1(A_ℓ)`
  have hpair_p : ∀ ij ∈ Pairs, ∀ p ∈ P,
      (∑ u ∈ (BoxS R W S).filter (fun u => p ∣ u ij.1 ∧ p ∣ u ij.2), wS W A R S u) ≤
        ((1 : ℝ) / ((p : ℝ) - 1) ^ 2) * ∏ ℓ ∈ S, I1 W (A ℓ) R := by
    intro ij hij p hp
    have hiS : ij.1 ∈ S := (mem_product.mp (mem_filter.mp hij).1).1
    have hjS : ij.2 ∈ S := (mem_product.mp (mem_filter.mp hij).1).2
    have hne : ij.1 ≠ ij.2 := (mem_filter.mp hij).2
    have hp_prime : p.Prime := (mem_filter.mp hp).2
    have hrew : (∑ u ∈ (BoxS R W S).filter (fun u => p ∣ u ij.1 ∧ p ∣ u ij.2), wS W A R S u) =
        ∑ u ∈ BoxS R W S, ∏ ℓ ∈ S,
          if ℓ = ij.1 ∨ ℓ = ij.2 then (if p ∣ u ℓ then (wt1 W (A ℓ) R (u ℓ)) ^ 2 / ((u ℓ).totient : ℝ) else 0)
          else (wt1 W (A ℓ) R (u ℓ)) ^ 2 / ((u ℓ).totient : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ => ?_
      unfold wS
      by_cases hd : p ∣ u ij.1 ∧ p ∣ u ij.2
      · simp only [hd, and_self, ↓reduceIte]
        refine Finset.prod_congr rfl fun ℓ _ => ?_
        split_ifs with h1 h2
        · rfl
        · exfalso; rcases h1 with rfl | rfl; exact h2 hd.1; exact h2 hd.2
        · rfl
      · simp only [hd, ↓reduceIte]
        symm
        by_cases h1 : p ∣ u ij.1
        · have h2 : ¬ p ∣ u ij.2 := fun h => hd ⟨h1, h⟩
          exact Finset.prod_eq_zero hjS (by simp [h2])
        · exact Finset.prod_eq_zero hiS (by simp [h1])
    rw [hrew, sum_BoxS_prod (g := fun ℓ d =>
      if ℓ = ij.1 ∨ ℓ = ij.2 then (if p ∣ d then (wt1 W (A ℓ) R d) ^ 2 / (d.totient : ℝ) else 0)
      else (wt1 W (A ℓ) R d) ^ 2 / (d.totient : ℝ))]
    have hprod_le : (∏ ℓ ∈ S, ∑ d ∈ CoordSqf R W,
          if ℓ = ij.1 ∨ ℓ = ij.2 then (if p ∣ d then (wt1 W (A ℓ) R d) ^ 2 / (d.totient : ℝ) else 0)
          else (wt1 W (A ℓ) R d) ^ 2 / (d.totient : ℝ)) ≤
        ∏ ℓ ∈ S, (if ℓ = ij.1 ∨ ℓ = ij.2 then (1 / ((p : ℝ) - 1)) * I1 W (A ℓ) R else I1 W (A ℓ) R) := by
      refine prod_le_prod_nonneg (fun ℓ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) fun ℓ _ => ?_
      by_cases h12 : ℓ = ij.1 ∨ ℓ = ij.2
      · simp only [h12, ↓reduceIte, ← Finset.sum_filter]
        exact sum_CoordSqf_dvd_prime_wt1_sq_le (hA ℓ) hR hp_prime
      · simp only [h12, ↓reduceIte, I1_eq_sum_CoordSqf]; exact le_rfl
    refine hprod_le.trans_eq ?_
    have hj_in : ij.2 ∈ S.erase ij.1 := mem_erase.mpr ⟨hne.symm, hjS⟩
    rw [← Finset.mul_prod_erase S _ hiS, ← Finset.mul_prod_erase (S.erase ij.1) _ hj_in]
    rw [← Finset.mul_prod_erase S (fun ℓ => I1 W (A ℓ) R) hiS,
        ← Finset.mul_prod_erase (S.erase ij.1) (fun ℓ => I1 W (A ℓ) R) hj_in]
    simp only [true_or, or_true, ↓reduceIte]
    have hrest : (∏ ℓ ∈ (S.erase ij.1).erase ij.2,
          if ℓ = ij.1 ∨ ℓ = ij.2 then (1 / ((p : ℝ) - 1)) * I1 W (A ℓ) R else I1 W (A ℓ) R) =
        ∏ ℓ ∈ (S.erase ij.1).erase ij.2, I1 W (A ℓ) R := by
      refine Finset.prod_congr rfl fun ℓ hℓ => ?_
      have hlj : ℓ ≠ ij.2 := (mem_erase.mp hℓ).1
      have hli : ℓ ≠ ij.1 := (mem_erase.mp (mem_erase.mp hℓ).2).1
      simp [hli, hlj]
    have hp_ne : (p : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
      linarith
    rw [hrest]; field_simp [hp_ne]
  have hsum_le : (∑ ij ∈ Pairs, ∑ p ∈ P,
        ∑ u ∈ (BoxS R W S).filter (fun u => p ∣ u ij.1 ∧ p ∣ u ij.2), wS W A R S u) ≤
      ((Pairs.card : ℝ) * (2 / (D : ℝ))) * ∏ ℓ ∈ S, I1 W (A ℓ) R := by
    have h1 := Finset.sum_le_sum fun ij hij => Finset.sum_le_sum fun p hp => hpair_p ij hij p hp
    have h2 : (∑ _ij ∈ Pairs, ∑ p ∈ P, ((1 : ℝ) / ((p : ℝ) - 1) ^ 2) * ∏ ℓ ∈ S, I1 W (A ℓ) R) =
        (Pairs.card : ℝ) * (∑ p ∈ P, (1 : ℝ) / ((p : ℝ) - 1) ^ 2) * ∏ ℓ ∈ S, I1 W (A ℓ) R := by
      simp_rw [← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
    rw [h2] at h1
    refine h1.trans ?_
    have htail := sum_inv_prime_sub_one_sq_le D R hD4
    have hI_nn : 0 ≤ ∏ ℓ ∈ S, I1 W (A ℓ) R := Finset.prod_nonneg fun ℓ _ => by
      unfold I1; exact Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg Pairs.card)) hI_nn
    exact hm
  refine hunion_le.trans (hsum_le.trans ?_)
  have hI_nn : 0 ≤ ∏ ℓ ∈ S, I1 W (A ℓ) R := Finset.prod_nonneg fun ℓ _ => by
    unfold I1; exact Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  refine mul_le_mul_of_nonneg_right ?_ hI_nn
  have hPairs_card : Pairs.card ≤ K * K := by
    have h1 : Pairs.card ≤ (S ×ˢ S).card := Finset.card_le_card (Finset.filter_subset _ _)
    have h2 : S.card ≤ K := by simpa using Finset.card_le_univ S
    rw [Finset.card_product] at h1
    exact h1.trans (Nat.mul_le_mul h2 h2)
  have hKK_pow : K * K ≤ 2 ^ (4 * K * K) := by
    have h1 : K * K < 2 ^ (K * K) := Nat.lt_two_pow_self
    exact h1.le.trans (Nat.pow_le_pow_right (by norm_num) (by nlinarith))
  have hDR : (400 : ℝ) * ((K * K : ℕ) : ℝ) ≤ (D : ℝ) := by
    exact_mod_cast (Nat.mul_le_mul_left 400 hKK_pow).trans hD
  have hP_le : (Pairs.card : ℝ) ≤ ((K * K : ℕ) : ℝ) := by exact_mod_cast hPairs_card
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  rw [mul_div_assoc', div_le_div_iff₀ hD_pos (by norm_num)]
  nlinarith

/-- Markov bound 2: `∏_{i ∈ S} u_i > R^(3/4)` has mass `≤ (1/6) * ∏_{i ∈ S} I1(A_i)`. -/
private lemma markov_large_prod_le {K R W : ℕ} (hR : 2 ≤ R)
    (A : Fin K → ℝ) (S : Finset (Fin K))
    (hI_pos : ∀ i ∈ S, 0 < I1 W (A i) R)
    (hratio : (∑ i ∈ S, M1 W (A i) R / I1 W (A i) R) ≤ 1 / 8) :
    (∑ u ∈ (BoxS R W S).filter (fun u => (R : ℝ) ^ (3 / 4 : ℝ) < ((∏ i ∈ S, u i : ℕ) : ℝ)),
      wS W A R S u) ≤ (1 / 6 : ℝ) * ∏ i ∈ S, I1 W (A i) R := by
  have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hstep1 : (3 / 4 : ℝ) * (∑ u ∈ (BoxS R W S).filter (fun u => (R : ℝ) ^ (3 / 4 : ℝ) < ((∏ i ∈ S, u i : ℕ) : ℝ)),
        wS W A R S u) ≤
      ∑ u ∈ BoxS R W S, (∑ i ∈ S, Real.log (u i : ℝ) / Real.log (R : ℝ)) * wS W A R S u := by
    rw [Finset.mul_sum]
    have hpt : ∀ u ∈ (BoxS R W S).filter (fun u => (R : ℝ) ^ (3 / 4 : ℝ) < ((∏ i ∈ S, u i : ℕ) : ℝ)),
        (3 / 4 : ℝ) * wS W A R S u ≤ (∑ i ∈ S, Real.log (u i : ℝ) / Real.log (R : ℝ)) * wS W A R S u := by
      intro u hu
      obtain ⟨huB, hgt⟩ := mem_filter.mp hu
      refine mul_le_mul_of_nonneg_right ?_ (wS_nonneg A S u)
      have hlog_lt := Real.log_lt_log (Real.rpow_pos_of_pos hR_pos (3 / 4 : ℝ)) hgt
      rw [Real.log_rpow hR_pos] at hlog_lt
      have hlog_prod : Real.log ((∏ i ∈ S, u i : ℕ) : ℝ) = ∑ i ∈ S, Real.log (u i : ℝ) := by
        push_cast
        rw [Real.log_prod fun i hi => ?_]
        have hm := Fintype.mem_piFinset.mp huB i
        simp only [hi, ↓reduceIte, mem_CoordSqf_iff] at hm
        exact_mod_cast (show u i ≠ 0 by omega)
      rw [hlog_prod] at hlog_lt
      have hdiv_sum : (∑ i ∈ S, Real.log (u i : ℝ) / Real.log (R : ℝ)) =
          (∑ i ∈ S, Real.log (u i : ℝ)) / Real.log (R : ℝ) := by
        simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul]
      rw [hdiv_sum, le_div_iff₀ hlogR_pos]
      exact hlog_lt.le
    refine (Finset.sum_le_sum hpt).trans ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u hu _ => ?_
    refine mul_nonneg (Finset.sum_nonneg fun i hi => ?_) (wS_nonneg A S u)
    have hm := Fintype.mem_piFinset.mp hu i
    simp only [hi, ↓reduceIte, mem_CoordSqf_iff] at hm
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hm.1)) hlogR_pos.le
  have hstep2 : (∑ u ∈ BoxS R W S, (∑ i ∈ S, Real.log (u i : ℝ) / Real.log (R : ℝ)) * wS W A R S u) =
      (∑ i ∈ S, M1 W (A i) R / I1 W (A i) R) * ∏ ℓ ∈ S, I1 W (A ℓ) R := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hprod_eq : ∀ u ∈ BoxS R W S,
        (Real.log (u i : ℝ) / Real.log (R : ℝ)) * wS W A R S u =
        ∏ ℓ ∈ S, if ℓ = i then (Real.log (u ℓ : ℝ) / Real.log (R : ℝ)) * (wt1 W (A ℓ) R (u ℓ)) ^ 2 / ((u ℓ).totient : ℝ)
          else (wt1 W (A ℓ) R (u ℓ)) ^ 2 / ((u ℓ).totient : ℝ) := by
      intro u _
      unfold wS
      rw [← Finset.mul_prod_erase S (fun ℓ => (wt1 W (A ℓ) R (u ℓ)) ^ 2 / ((u ℓ).totient : ℝ)) hi]
      conv_rhs => rw [← Finset.mul_prod_erase S _ hi]
      simp only [↓reduceIte]
      have hrest : (∏ ℓ ∈ S.erase i, if ℓ = i then (Real.log (u ℓ : ℝ) / Real.log (R : ℝ)) * (wt1 W (A ℓ) R (u ℓ)) ^ 2 / ((u ℓ).totient : ℝ)
            else (wt1 W (A ℓ) R (u ℓ)) ^ 2 / ((u ℓ).totient : ℝ)) =
          ∏ ℓ ∈ S.erase i, (wt1 W (A ℓ) R (u ℓ)) ^ 2 / ((u ℓ).totient : ℝ) :=
        Finset.prod_congr rfl fun ℓ hℓ => by simp [(mem_erase.mp hℓ).1]
      rw [hrest]; ring
    rw [Finset.sum_congr rfl hprod_eq, sum_BoxS_prod (g := fun ℓ d =>
      if ℓ = i then (Real.log (d : ℝ) / Real.log (R : ℝ)) * (wt1 W (A ℓ) R d) ^ 2 / (d.totient : ℝ)
      else (wt1 W (A ℓ) R d) ^ 2 / (d.totient : ℝ))]
    rw [← Finset.mul_prod_erase S _ hi]
    conv_rhs => rw [← Finset.mul_prod_erase S (fun ℓ => I1 W (A ℓ) R) hi]
    simp only [↓reduceIte]
    have hM_eq : (∑ d ∈ CoordSqf R W, (Real.log (d : ℝ) / Real.log (R : ℝ)) * (wt1 W (A i) R d) ^ 2 / (d.totient : ℝ)) =
        M1 W (A i) R := (M1_eq_sum_CoordSqf W (A i) R).symm
    have hrest : (∏ ℓ ∈ S.erase i, ∑ d ∈ CoordSqf R W, if ℓ = i then (Real.log (d : ℝ) / Real.log (R : ℝ)) * (wt1 W (A ℓ) R d) ^ 2 / (d.totient : ℝ)
          else (wt1 W (A ℓ) R d) ^ 2 / (d.totient : ℝ)) = ∏ ℓ ∈ S.erase i, I1 W (A ℓ) R :=
      Finset.prod_congr rfl fun ℓ hℓ => by simp [(mem_erase.mp hℓ).1, I1_eq_sum_CoordSqf]
    rw [hM_eq, hrest]
    have hi_ne : I1 W (A i) R ≠ 0 := (hI_pos i hi).ne'
    field_simp [hi_ne]
  have hI_nn : 0 ≤ ∏ ℓ ∈ S, I1 W (A ℓ) R := Finset.prod_nonneg fun ℓ hℓ => (hI_pos ℓ hℓ).le
  have h3 := hstep1.trans (hstep2.le.trans (mul_le_mul_of_nonneg_right hratio hI_nn))
  linarith

private noncomputable def pfInvSum (n : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors, (1 : ℝ) / ((p : ℝ) - 1)

private lemma sum_union_le_add {α : Type*} [DecidableEq α] (A B : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ A ∩ B, 0 ≤ f x) :
    (∑ x ∈ A ∪ B, f x) ≤ (∑ x ∈ A, f x) + (∑ x ∈ B, f x) := by
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)
  have hnn : 0 ≤ ∑ x ∈ A ∩ B, f x := Finset.sum_nonneg hf
  linarith

private lemma sum_biUnion_le_sum {α β : Type*} [DecidableEq β] (S : Finset α) (t : α → Finset β) (f : β → ℝ)
    (hf : ∀ a ∈ S, ∀ x ∈ t a, 0 ≤ f x) :
    (∑ x ∈ S.biUnion t, f x) ≤ ∑ a ∈ S, ∑ x ∈ t a, f x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 := sum_union_le_add (t a) (S.biUnion t) f fun x hx =>
      hf a (mem_insert_self a S) x (mem_inter.mp hx).1
    have h2 := ih fun b hb x hx => hf b (mem_insert_of_mem hb) x hx
    linarith

/-- Markov bound 3: `pfInvSum (∏_{i ∈ S} u_i) > 1/2` has mass `≤ (1/100) * ∏_{i ∈ S} I1(A_i)`. -/
private lemma markov_large_pfsum_le {K R D : ℕ} (hR : 2 ≤ R) (hD : 400 * 2 ^ (4 * K * K) ≤ D)
    (A : Fin K → ℝ) (hA : ∀ i, 0 ≤ A i) (S : Finset (Fin K)) :
    (∑ u ∈ (BoxS R (primorial D) S).filter (fun u => (1 / 2 : ℝ) < pfInvSum (∏ i ∈ S, u i)),
      wS (primorial D) A R S u) ≤ (1 / 100 : ℝ) * ∏ i ∈ S, I1 (primorial D) (A i) R := by
  set W := primorial D
  have hD4 : 4 ≤ D := by
    have h1 : 1 ≤ 2 ^ (4 * K * K) := Nat.one_le_pow _ _ (by norm_num)
    omega
  set P := (Finset.Ioc D R).filter Nat.Prime
  have hstep1 : (1 / 2 : ℝ) * (∑ u ∈ (BoxS R W S).filter (fun u => (1 / 2 : ℝ) < pfInvSum (∏ i ∈ S, u i)),
        wS W A R S u) ≤
      ∑ u ∈ BoxS R W S, (∑ i ∈ S, pfInvSum (u i)) * wS W A R S u := by
    rw [Finset.mul_sum]
    have hpt : ∀ u ∈ (BoxS R W S).filter (fun u => (1 / 2 : ℝ) < pfInvSum (∏ i ∈ S, u i)),
        (1 / 2 : ℝ) * wS W A R S u ≤ (∑ i ∈ S, pfInvSum (u i)) * wS W A R S u := by
      intro u hu
      obtain ⟨huB, hgt⟩ := mem_filter.mp hu
      refine mul_le_mul_of_nonneg_right (hgt.le.trans ?_) (wS_nonneg A S u)
      unfold pfInvSum
      have hsub : (∏ i ∈ S, u i).primeFactors ⊆ S.biUnion (fun i => (u i).primeFactors) := by
        intro p hp
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hpd : p ∣ ∏ i ∈ S, u i := Nat.dvd_of_mem_primeFactors hp
        obtain ⟨i, hi, hpi⟩ := (prime_dvd_finset_prod_iff hpp S u).mp hpd
        have hui := Fintype.mem_piFinset.mp huB i
        simp only [hi, ↓reduceIte, mem_CoordSqf_iff] at hui
        exact mem_biUnion.mpr ⟨i, hi, Nat.mem_primeFactors.mpr ⟨hpp, hpi, by omega⟩⟩
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (f := fun p : ℕ => (1 : ℝ) / ((p : ℝ) - 1)) fun p hp _ => by
          obtain ⟨i, _, hpi⟩ := mem_biUnion.mp hp
          have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hpi).two_le
          have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          positivity
      exact h1.trans (sum_biUnion_le_sum S (fun i => (u i).primeFactors) (fun p : ℕ => (1 : ℝ) / ((p : ℝ) - 1))
        fun i _ p hp => by
          have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
          have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          positivity)
    refine (Finset.sum_le_sum hpt).trans ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u _ _ => ?_
    refine mul_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun p hp => ?_) (wS_nonneg A S u)
    have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    positivity
  -- Bound the expectation over `BoxS R W S` coordinate by coordinate
  have h1D : ∀ i ∈ S, (∑ d ∈ CoordSqf R W, pfInvSum d * ((wt1 W (A i) R d) ^ 2 / (d.totient : ℝ))) ≤
      (2 / (D : ℝ)) * I1 W (A i) R := by
    intro i _
    have hpf_eq : ∀ d ∈ CoordSqf R W, pfInvSum d = ∑ p ∈ P, if p ∣ d then (1 : ℝ) / ((p : ℝ) - 1) else 0 := by
      intro d hd
      have hd' := mem_CoordSqf_iff.mp hd
      unfold pfInvSum
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext p; simp only [P, mem_filter, mem_Ioc, Nat.mem_primeFactors]
      constructor
      · rintro ⟨hpp, hpd, _⟩
        have hp_gt : D < p := by
          by_contra hle
          have hpW : p ∣ W := (prime_dvd_primorial_iff hpp).mpr (by omega)
          exact hpp.not_dvd_one (hd'.2.2.2.gcd_eq_one ▸ Nat.dvd_gcd hpd hpW)
        exact ⟨⟨⟨hp_gt, (Nat.le_of_dvd (by omega) hpd).trans hd'.2.1⟩, hpp⟩, hpd⟩
      · rintro ⟨⟨_, hpp⟩, hpd⟩
        exact ⟨hpp, hpd, by omega⟩
    have hswap : (∑ d ∈ CoordSqf R W, pfInvSum d * ((wt1 W (A i) R d) ^ 2 / (d.totient : ℝ))) =
        ∑ p ∈ P, ((1 : ℝ) / ((p : ℝ) - 1)) *
          ∑ d ∈ (CoordSqf R W).filter (fun d => p ∣ d), (wt1 W (A i) R d) ^ 2 / (d.totient : ℝ) := by
      have h1 : ∀ d ∈ CoordSqf R W,
          pfInvSum d * ((wt1 W (A i) R d) ^ 2 / (d.totient : ℝ)) =
          ∑ p ∈ P, if p ∣ d then ((1 : ℝ) / ((p : ℝ) - 1)) * ((wt1 W (A i) R d) ^ 2 / (d.totient : ℝ)) else 0 := fun d hd => by
        rw [hpf_eq d hd, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => by rw [← Finset.sum_filter, ← Finset.mul_sum]
    rw [hswap]
    have hpt_p : ∀ p ∈ P, ((1 : ℝ) / ((p : ℝ) - 1)) *
          (∑ d ∈ (CoordSqf R W).filter (fun d => p ∣ d), (wt1 W (A i) R d) ^ 2 / (d.totient : ℝ)) ≤
        ((1 : ℝ) / ((p : ℝ) - 1) ^ 2) * I1 W (A i) R := by
      intro p hp
      have hpp := (mem_filter.mp hp).2
      have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
      have hpos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have hm := mul_le_mul_of_nonneg_left (sum_CoordSqf_dvd_prime_wt1_sq_le (W := W) (hA i) hR hpp)
        (by positivity : (0 : ℝ) ≤ (1 : ℝ) / ((p : ℝ) - 1))
      exact hm.trans_eq (by field_simp [hpos.ne'])
    refine (Finset.sum_le_sum hpt_p).trans ?_
    rw [← Finset.sum_mul]
    have hI_nn : 0 ≤ I1 W (A i) R := Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_right (sum_inv_prime_sub_one_sq_le D R hD4) hI_nn
  have hstep2 : (∑ u ∈ BoxS R W S, (∑ i ∈ S, pfInvSum (u i)) * wS W A R S u) ≤
      ((S.card : ℝ) * (2 / (D : ℝ))) * ∏ ℓ ∈ S, I1 W (A ℓ) R := by
    have hdist : (∑ u ∈ BoxS R W S, (∑ i ∈ S, pfInvSum (u i)) * wS W A R S u) =
        ∑ i ∈ S, ∑ u ∈ BoxS R W S, pfInvSum (u i) * wS W A R S u := by
      rw [Finset.sum_congr rfl fun u _ => Finset.sum_mul S (fun i => pfInvSum (u i)) (wS W A R S u), Finset.sum_comm]
    rw [hdist]
    have hcoord : ∀ i ∈ S,
        (∑ u ∈ BoxS R W S, pfInvSum (u i) * wS W A R S u) ≤
        (2 / (D : ℝ)) * ∏ ℓ ∈ S, I1 W (A ℓ) R := by
      intro i hi
      have hprod_eq : ∀ u ∈ BoxS R W S,
          pfInvSum (u i) * wS W A R S u =
          ∏ ℓ ∈ S, if ℓ = i then pfInvSum (u ℓ) * ((wt1 W (A ℓ) R (u ℓ)) ^ 2 / ((u ℓ).totient : ℝ))
            else (wt1 W (A ℓ) R (u ℓ)) ^ 2 / ((u ℓ).totient : ℝ) := by
        intro u _
        unfold wS
        rw [← Finset.mul_prod_erase S (fun ℓ => (wt1 W (A ℓ) R (u ℓ)) ^ 2 / ((u ℓ).totient : ℝ)) hi]
        conv_rhs => rw [← Finset.mul_prod_erase S _ hi]
        simp only [↓reduceIte]
        have hrest : (∏ ℓ ∈ S.erase i, if ℓ = i then pfInvSum (u ℓ) * ((wt1 W (A ℓ) R (u ℓ)) ^ 2 / ((u ℓ).totient : ℝ))
              else (wt1 W (A ℓ) R (u ℓ)) ^ 2 / ((u ℓ).totient : ℝ)) =
            ∏ ℓ ∈ S.erase i, (wt1 W (A ℓ) R (u ℓ)) ^ 2 / ((u ℓ).totient : ℝ) :=
          Finset.prod_congr rfl fun ℓ hℓ => by simp [(mem_erase.mp hℓ).1]
        rw [hrest]; ring
      rw [Finset.sum_congr rfl hprod_eq, sum_BoxS_prod (g := fun ℓ d =>
        if ℓ = i then pfInvSum d * ((wt1 W (A ℓ) R d) ^ 2 / (d.totient : ℝ))
        else (wt1 W (A ℓ) R d) ^ 2 / (d.totient : ℝ))]
      rw [← Finset.mul_prod_erase S _ hi]
      conv_rhs => rw [← Finset.mul_prod_erase S (fun ℓ => I1 W (A ℓ) R) hi]
      simp only [↓reduceIte]
      have hrest : (∏ ℓ ∈ S.erase i, ∑ d ∈ CoordSqf R W,
            if ℓ = i then pfInvSum d * ((wt1 W (A ℓ) R d) ^ 2 / (d.totient : ℝ))
            else (wt1 W (A ℓ) R d) ^ 2 / (d.totient : ℝ)) = ∏ ℓ ∈ S.erase i, I1 W (A ℓ) R :=
        Finset.prod_congr rfl fun ℓ hℓ => by simp [(mem_erase.mp hℓ).1, I1_eq_sum_CoordSqf]
      rw [hrest]
      have hnn : 0 ≤ ∏ ℓ ∈ S.erase i, I1 W (A ℓ) R := Finset.prod_nonneg fun ℓ _ => by
        unfold I1; exact Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
      exact (mul_le_mul_of_nonneg_right (h1D i hi) hnn).trans_eq (by ring)
    refine (Finset.sum_le_sum hcoord).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hI_nn : 0 ≤ ∏ ℓ ∈ S, I1 W (A ℓ) R := Finset.prod_nonneg fun ℓ _ => by
    unfold I1; exact Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hS_le : (S.card : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show S.card ≤ K by simpa using Finset.card_le_univ S)
  have hK_pow : K ≤ 2 ^ (4 * K * K) := by
    have h1 : K < 2 ^ K := Nat.lt_two_pow_self
    have h2 : K ≤ 4 * K * K := by have := Nat.le_mul_self K; nlinarith
    exact h1.le.trans (Nat.pow_le_pow_right (by norm_num) h2)
  have hDR : (400 : ℝ) * (K : ℝ) ≤ (D : ℝ) := by exact_mod_cast (Nat.mul_le_mul_left 400 hK_pow).trans hD
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hcoeff : (S.card : ℝ) * (2 / (D : ℝ)) ≤ 1 / 200 := by
    rw [mul_div_assoc', div_le_div_iff₀ hD_pos (by norm_num)]; nlinarith
  have hcomb := hstep1.trans (hstep2.trans (mul_le_mul_of_nonneg_right hcoeff hI_nn))
  linarith

/-- Good set in `BoxS R W S` has mass `≥ (4/5) * ∏_{i ∈ S} I1(A_i)`. -/
private lemma goodS_mass_ge {K R D : ℕ} (hR : 2 ≤ R) (hD : 400 * 2 ^ (4 * K * K) ≤ D)
    (A : Fin K → ℝ) (hA : ∀ i, 0 ≤ A i) (S : Finset (Fin K))
    (hI_pos : ∀ i ∈ S, 0 < I1 (primorial D) (A i) R)
    (hratio : (∑ i ∈ S, M1 (primorial D) (A i) R / I1 (primorial D) (A i) R) ≤ 1 / 8) :
    (4 / 5 : ℝ) * (∏ i ∈ S, I1 (primorial D) (A i) R) ≤
      ∑ u ∈ (BoxS R (primorial D) S).filter (fun u =>
        Squarefree (∏ i ∈ S, u i) ∧
        ((∏ i ∈ S, u i : ℕ) : ℝ) ≤ (R : ℝ) ^ (3 / 4 : ℝ) ∧
        pfInvSum (∏ i ∈ S, u i) ≤ 1 / 2),
        wS (primorial D) A R S u := by
  set W := primorial D
  set Bad1 := (BoxS R W S).filter (fun u => ¬ Squarefree (∏ i ∈ S, u i))
  set Bad2 := (BoxS R W S).filter (fun u => (R : ℝ) ^ (3 / 4 : ℝ) < ((∏ i ∈ S, u i : ℕ) : ℝ))
  set Bad3 := (BoxS R W S).filter (fun u => (1 / 2 : ℝ) < pfInvSum (∏ i ∈ S, u i))
  have hsplit := Finset.sum_filter_add_sum_filter_not (BoxS R W S)
    (fun u => Squarefree (∏ i ∈ S, u i) ∧
      ((∏ i ∈ S, u i : ℕ) : ℝ) ≤ (R : ℝ) ^ (3 / 4 : ℝ) ∧
      pfInvSum (∏ i ∈ S, u i) ≤ 1 / 2)
    (fun u => wS W A R S u)
  rw [sum_BoxS_wS] at hsplit
  have hbad_le : (∑ u ∈ (BoxS R W S).filter (fun u => ¬ (Squarefree (∏ i ∈ S, u i) ∧
        ((∏ i ∈ S, u i : ℕ) : ℝ) ≤ (R : ℝ) ^ (3 / 4 : ℝ) ∧
        pfInvSum (∏ i ∈ S, u i) ≤ 1 / 2)), wS W A R S u) ≤
      (∑ u ∈ Bad1, wS W A R S u) + (∑ u ∈ Bad2, wS W A R S u) + (∑ u ∈ Bad3, wS W A R S u) := by
    have hsub : (BoxS R W S).filter (fun u => ¬ (Squarefree (∏ i ∈ S, u i) ∧
        ((∏ i ∈ S, u i : ℕ) : ℝ) ≤ (R : ℝ) ^ (3 / 4 : ℝ) ∧
        pfInvSum (∏ i ∈ S, u i) ≤ 1 / 2)) ⊆ Bad1 ∪ (Bad2 ∪ Bad3) := by
      intro u hu
      obtain ⟨huB, hnot⟩ := mem_filter.mp hu
      simp only [mem_union, Bad1, Bad2, Bad3, mem_filter]
      by_cases h1 : Squarefree (∏ i ∈ S, u i)
      · by_cases h2 : ((∏ i ∈ S, u i : ℕ) : ℝ) ≤ (R : ℝ) ^ (3 / 4 : ℝ)
        · right; right; refine ⟨huB, ?_⟩
          by_contra h3; push Not at h3; exact hnot ⟨h1, h2, h3⟩
        · right; left; exact ⟨huB, lt_of_not_ge h2⟩
      · left; exact ⟨huB, h1⟩
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun u => wS W A R S u) fun u _ _ => wS_nonneg A S u
    have h2 := sum_union_le_add Bad1 (Bad2 ∪ Bad3) (fun u => wS W A R S u) (fun u _ => wS_nonneg A S u)
    have h3 := sum_union_le_add Bad2 Bad3 (fun u => wS W A R S u) (fun u _ => wS_nonneg A S u)
    linarith
  have hb1 := markov_not_sqf_le hR hD A hA S
  have hb2 := markov_large_prod_le hR A S hI_pos hratio
  have hb3 := markov_large_pfsum_le hR hD A hA S
  have hI_nn : 0 ≤ ∏ i ∈ S, I1 W (A i) R := Finset.prod_nonneg fun i hi => (hI_pos i hi).le
  linarith

/-! ### Diagonal bounds for `D_sqf` and `D2_diag` with `yProd` -/

lemma D_sqf_yProd_bounds {K R D : ℕ} (hR : 2 ≤ R) (hD : 400 * 2 ^ (4 * K * K) ≤ D)
    (A : Fin K → ℝ) (hA : ∀ i, 0 ≤ A i)
    (hI_pos : ∀ i : Fin K, 0 < I1 (primorial D) (A i) R)
    (hratio : (∑ i : Fin K, M1 (primorial D) (A i) R / I1 (primorial D) (A i) R) ≤ 1 / 8) :
    (4 / 5 : ℝ) * (∏ i : Fin K, I1 (primorial D) (A i) R) ≤ D_sqf K R (primorial D) (yProd (primorial D) A R) ∧
    D_sqf K R (primorial D) (yProd (primorial D) A R) ≤ ∏ i : Fin K, I1 (primorial D) (A i) R := by
  set W := primorial D
  have hBox_univ : BoxS R W (Finset.univ : Finset (Fin K)) = SqfTupleBox K R W := by
    ext u; simp [BoxS, SqfTupleBox]
  have hwS_eq : ∀ u : Fin K → ℕ,
      wS W A R Finset.univ u = (∏ i : Fin K, wt1 W (A i) R (u i)) ^ 2 / (∏ i : Fin K, ((u i).totient : ℝ)) := fun u => by
    unfold wS; rw [Finset.prod_div_distrib, Finset.prod_pow]
  constructor
  · have hgood := goodS_mass_ge hR hD A hA Finset.univ (fun i _ => hI_pos i) hratio
    refine hgood.trans ?_
    rw [hBox_univ]
    unfold D_sqf
    have hsub : (SqfTupleBox K R W).filter (fun u => Squarefree (∏ i : Fin K, u i) ∧
        ((∏ i : Fin K, u i : ℕ) : ℝ) ≤ (R : ℝ) ^ (3 / 4 : ℝ) ∧
        pfInvSum (∏ i : Fin K, u i) ≤ 1 / 2) ⊆
        (SqfTupleBox K R W).filter (fun u => Squarefree (∏ i : Fin K, u i)) := fun u hu =>
      mem_filter.mpr ⟨(mem_filter.mp hu).1, (mem_filter.mp hu).2.1⟩
    have hpt : ∀ u ∈ (SqfTupleBox K R W).filter (fun u => Squarefree (∏ i : Fin K, u i) ∧
          ((∏ i : Fin K, u i : ℕ) : ℝ) ≤ (R : ℝ) ^ (3 / 4 : ℝ) ∧
          pfInvSum (∏ i : Fin K, u i) ≤ 1 / 2),
        wS W A R Finset.univ u = (yProd W A R u) ^ 2 / (∏ i : Fin K, ((u i).totient : ℝ)) := by
      intro u hu
      obtain ⟨hu_sq, hsq, hprod_le, _⟩ := mem_filter.mp hu
      have hR34 : (R : ℝ) ^ (3 / 4 : ℝ) ≤ (R : ℝ) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ R by omega)) (by norm_num : (3 / 4 : ℝ) ≤ 1)
      have hprod_nat : (∏ i : Fin K, u i) ≤ R := by
        exact_mod_cast (hprod_le.trans hR34)
      have hu_tb : u ∈ TupleBox K R W := mem_filter.mpr ⟨hu_sq, hsq, hprod_nat⟩
      rw [hwS_eq]; unfold yProd; simp only [hu_tb, ↓reduceIte]
    rw [Finset.sum_congr rfl hpt]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
      div_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
  · unfold D_sqf
    have h1 : (∑ r ∈ (SqfTupleBox K R W).filter (fun r => Squarefree (∏ i : Fin K, r i)),
          (yProd W A R r) ^ 2 / (∏ i : Fin K, ((r i).totient : ℝ))) ≤
        ∑ r ∈ SqfTupleBox K R W, wS W A R Finset.univ r := by
      refine (Finset.sum_le_sum fun r _ => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u _ _ => wS_nonneg A Finset.univ u)
      rw [hwS_eq]
      refine div_le_div_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
      exact pow_le_pow_left₀ (yProd_nonneg hA hR r) (yProd_le_prod hA hR r) 2
    exact h1.trans_eq (by rw [← hBox_univ, sum_BoxS_wS])

lemma D2_diag_yProd_lower {K R D : ℕ} (hR : 2 ≤ R) (hD : 400 * 2 ^ (4 * K * K) ≤ D)
    (A : Fin K → ℝ) (hA : ∀ i, 0 ≤ A i)
    (hI_pos : ∀ i : Fin K, 0 < I1 (primorial D) (A i) R)
    (hratio : (∑ i : Fin K, M1 (primorial D) (A i) R / I1 (primorial D) (A i) R) ≤ 1 / 8)
    (m : Fin K) :
    (1 / 5 : ℝ) * (J1 (primorial D) (A m) R) ^ 2 * (∏ i ∈ Finset.univ.erase m, I1 (primorial D) (A i) R) ≤
      D2_diag R (primorial D) m (yProd (primorial D) A R) := by
  set W := primorial D
  set S := Finset.univ.erase m
  have hratio_S : (∑ i ∈ S, M1 W (A i) R / I1 W (A i) R) ≤ 1 / 8 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset m Finset.univ) fun i _ _ => ?_).trans hratio
    refine div_nonneg ?_ (hI_pos i).le
    unfold M1
    refine Finset.sum_nonneg fun d hd => ?_
    have hlogR : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
    have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (mem_Icc.mp hd).1)
    positivity
  set Good := (BoxS R W S).filter (fun u =>
    Squarefree (∏ i ∈ S, u i) ∧
    ((∏ i ∈ S, u i : ℕ) : ℝ) ≤ (R : ℝ) ^ (3 / 4 : ℝ) ∧
    pfInvSum (∏ i ∈ S, u i) ≤ 1 / 2)
  have hgood_mass := goodS_mass_ge hR hD A hA S (fun i _ => hI_pos i) hratio_S
  have h1R : (1 : ℕ) ∈ CoordSqf R W := mem_CoordSqf_iff.mpr ⟨le_rfl, by omega, squarefree_one, Nat.coprime_one_left W⟩
  have hsub : Good ⊆ (TupleBox K R W).filter (fun u => u m = 1) := by
    intro u hu
    obtain ⟨huB, hsq, hprod_le, _⟩ := mem_filter.mp hu
    have hum : u m = 1 := by
      have hm := Fintype.mem_piFinset.mp huB m
      simp only [S, mem_erase, ne_eq, not_true_eq_false, false_and, ↓reduceIte, mem_singleton] at hm
      exact hm
    have hu_sqbox : u ∈ SqfTupleBox K R W := by
      rw [SqfTupleBox, Fintype.mem_piFinset]; intro i
      have hi := Fintype.mem_piFinset.mp huB i
      by_cases him : i = m
      · subst him; rw [hum]; exact h1R
      · have hmem : i ∈ S := mem_erase.mpr ⟨him, mem_univ i⟩
        simpa [hmem] using hi
    have hprod_eq : (∏ i : Fin K, u i) = ∏ i ∈ S, u i := by
      rw [← Finset.mul_prod_erase Finset.univ u (mem_univ m), hum, one_mul]
    have hR34 : (R : ℝ) ^ (3 / 4 : ℝ) ≤ (R : ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ R by omega)) (by norm_num : (3 / 4 : ℝ) ≤ 1)
    have hprod_nat : (∏ i : Fin K, u i) ≤ R := by
      rw [hprod_eq]; exact_mod_cast (hprod_le.trans hR34)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hu_sqbox, hprod_eq.symm ▸ hsq, hprod_nat⟩, hum⟩
  -- For every `u ∈ Good`, prove `Ymarg u ≥ (1/2) * J1(A_m) * ∏_{i ∈ S} wt1(A_i, u_i)`
  have hY_ge : ∀ u ∈ Good,
      (1 / 2 : ℝ) * J1 W (A m) R * (∏ i ∈ S, wt1 W (A i) R (u i)) ≤ Ymarg R W m (yProd W A R) u := by
    intro u hu
    obtain ⟨huB, hsqQ, hQ_le, hpfQ⟩ := mem_filter.mp hu
    set Q := ∏ i ∈ S, u i
    have hQ_pos : 0 < Q := Finset.prod_pos fun i hi => by
      have hm := Fintype.mem_piFinset.mp huB i
      simp only [hi, ↓reduceIte, mem_CoordSqf_iff] at hm
      exact hm.1
    have hY_cop : (∏ i ∈ S, wt1 W (A i) R (u i)) *
          (∑ rm ∈ (CoordSqf R W).filter (fun rm => Nat.Coprime rm Q), wt1 W (A m) R rm / (rm.totient : ℝ)) ≤
        Ymarg R W m (yProd W A R) u := by
      unfold Ymarg
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun rm hrm => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
          div_nonneg (yProd_nonneg hA hR _) (Nat.cast_nonneg _))
      obtain ⟨hrm_c, hcop_rm⟩ := mem_filter.mp hrm
      by_cases hrm_le : (rm : ℝ) ≤ (R : ℝ) ^ (1 / 4 : ℝ)
      · have hupd_sqbox : Function.update u m rm ∈ SqfTupleBox K R W := by
          rw [SqfTupleBox, Fintype.mem_piFinset]; intro i
          by_cases him : i = m
          · subst him; simpa using hrm_c
          · have hiS : i ∈ S := mem_erase.mpr ⟨him, mem_univ i⟩
            have hi := Fintype.mem_piFinset.mp huB i
            simp only [hiS, ↓reduceIte] at hi
            simpa [him] using hi
        have hupd_prod : (∏ i : Fin K, Function.update u m rm i) = rm * Q := by
          rw [← Finset.mul_prod_erase Finset.univ (Function.update u m rm) (mem_univ m), Function.update_self]
          congr 1
          refine Finset.prod_congr rfl fun i hi => by simp [(mem_erase.mp hi).1]
        have hupd_sqf : Squarefree (∏ i : Fin K, Function.update u m rm i) := by
          rw [hupd_prod, Nat.squarefree_mul_iff]
          exact ⟨hcop_rm, (mem_CoordSqf_iff.mp hrm_c).2.2.1, hsqQ⟩
        have hupd_le : (∏ i : Fin K, Function.update u m rm i) ≤ R := by
          rw [hupd_prod]
          have hmulR : ((rm * Q : ℕ) : ℝ) ≤ (R : ℝ) := by
            rw [Nat.cast_mul]
            have h1 := mul_le_mul hrm_le hQ_le (Nat.cast_nonneg Q) (Real.rpow_nonneg (Nat.cast_nonneg R) _)
            rw [← Real.rpow_add (by exact_mod_cast (show 0 < R by omega))] at h1
            have hadd : (1 / 4 : ℝ) + 3 / 4 = 1 := by norm_num
            rwa [hadd, Real.rpow_one] at h1
          exact_mod_cast hmulR
        have hupd_tb : Function.update u m rm ∈ TupleBox K R W := mem_filter.mpr ⟨hupd_sqbox, hupd_sqf, hupd_le⟩
        have hy_eq : yProd W A R (Function.update u m rm) =
            wt1 W (A m) R rm * ∏ i ∈ S, wt1 W (A i) R (u i) := by
          unfold yProd
          simp only [hupd_tb, ↓reduceIte]
          rw [← Finset.mul_prod_erase Finset.univ _ (mem_univ m), Function.update_self]
          congr 1
          refine Finset.prod_congr rfl fun i hi => by simp [(mem_erase.mp hi).1]
        rw [hy_eq]; exact le_of_eq (by ring)
      · have hwt0 : wt1 W (A m) R rm = 0 := by
          unfold wt1
          split_ifs with h
          · exfalso; exact hrm_le h.2.1
          · rfl
        rw [hwt0, zero_div, mul_zero]
        exact div_nonneg (yProd_nonneg hA hR _) (Nat.cast_nonneg _)
    -- Lower bound `∑_{Coprime rm Q} wt1(rm)/φ(rm) ≥ (1/2) * J1(A_m)`
    have hcop_ge : (1 / 2 : ℝ) * J1 W (A m) R ≤
        ∑ rm ∈ (CoordSqf R W).filter (fun rm => Nat.Coprime rm Q), wt1 W (A m) R rm / (rm.totient : ℝ) := by
      have hsplit := Finset.sum_filter_add_sum_filter_not (CoordSqf R W) (fun rm => Nat.Coprime rm Q)
        (fun rm => wt1 W (A m) R rm / (rm.totient : ℝ))
      rw [← J1_eq_sum_CoordSqf] at hsplit
      have hdrop_le : (∑ rm ∈ (CoordSqf R W).filter (fun rm => ¬ Nat.Coprime rm Q), wt1 W (A m) R rm / (rm.totient : ℝ)) ≤
          (1 / 2 : ℝ) * J1 W (A m) R := by
        have hpt_nc : ∀ rm ∈ (CoordSqf R W).filter (fun rm => ¬ Nat.Coprime rm Q),
            wt1 W (A m) R rm / (rm.totient : ℝ) ≤
              ∑ p ∈ Q.primeFactors, if p ∣ rm then wt1 W (A m) R rm / (rm.totient : ℝ) else 0 := by
          intro rm hrm
          have hnc := (mem_filter.mp hrm).2
          have hg_ne1 : Nat.gcd rm Q ≠ 1 := fun h => hnc (Nat.coprime_iff_gcd_eq_one.mpr h)
          set p := (Nat.gcd rm Q).minFac
          have hp : p.Prime := Nat.minFac_prime hg_ne1
          have hpg : p ∣ Nat.gcd rm Q := Nat.minFac_dvd _
          have hp_mem : p ∈ Q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpg.trans (Nat.gcd_dvd_right _ _), by omega⟩
          have hle := Finset.single_le_sum (f := fun q => if q ∣ rm then wt1 W (A m) R rm / (rm.totient : ℝ) else 0)
            (fun _ _ => by split_ifs; exact div_nonneg (wt1_nonneg (hA m) hR) (Nat.cast_nonneg _); exact le_rfl) hp_mem
          simpa [hpg.trans (Nat.gcd_dvd_left _ _)] using hle
        refine (Finset.sum_le_sum hpt_nc).trans ?_
        rw [Finset.sum_comm]
        have hper_p : ∀ p ∈ Q.primeFactors,
            (∑ rm ∈ (CoordSqf R W).filter (fun rm => ¬ Nat.Coprime rm Q),
              if p ∣ rm then wt1 W (A m) R rm / (rm.totient : ℝ) else 0) ≤
            ((1 : ℝ) / ((p : ℝ) - 1)) * J1 W (A m) R := by
          intro p hp
          rw [← Finset.sum_filter]
          have hsub_p : ((CoordSqf R W).filter (fun rm => ¬ Nat.Coprime rm Q)).filter (fun rm => p ∣ rm) ⊆
              (CoordSqf R W).filter (fun rm => p ∣ rm) :=
            fun rm hrm => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hrm).1).1, (mem_filter.mp hrm).2⟩
          have hle1 := Finset.sum_le_sum_of_subset_of_nonneg hsub_p
            (f := fun rm => wt1 W (A m) R rm / (rm.totient : ℝ))
            fun _ _ _ => div_nonneg (wt1_nonneg (hA m) hR) (Nat.cast_nonneg _)
          exact hle1.trans (sum_CoordSqf_dvd_prime_wt1_le (hA m) hR (Nat.prime_of_mem_primeFactors hp))
        refine (Finset.sum_le_sum hper_p).trans ?_
        rw [← Finset.sum_mul]
        have hJ_nn : 0 ≤ J1 W (A m) R := Finset.sum_nonneg fun _ _ => div_nonneg (wt1_nonneg (hA m) hR) (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_right hpfQ hJ_nn
      linarith
    have hprod_nn : 0 ≤ ∏ i ∈ S, wt1 W (A i) R (u i) := Finset.prod_nonneg fun i _ => wt1_nonneg (hA i) hR
    have hm := mul_le_mul_of_nonneg_left hcop_ge hprod_nn
    linarith [hY_cop, hm]
  -- Combine `hY_ge` and `hgood_mass` into `D2_diag`
  unfold D2_diag
  have h1 : (∑ u ∈ Good, (1 / 4 : ℝ) * (J1 W (A m) R) ^ 2 * wS W A R S u) ≤
      ∑ u ∈ Good, (Ymarg R W m (yProd W A R) u) ^ 2 / (∏ i : Fin K, ((u i).totient : ℝ)) := by
    refine Finset.sum_le_sum fun u hu => ?_
    have hJ_nn : 0 ≤ J1 W (A m) R := Finset.sum_nonneg fun _ _ => div_nonneg (wt1_nonneg (hA m) hR) (Nat.cast_nonneg _)
    have hprod_nn : 0 ≤ ∏ i ∈ S, wt1 W (A i) R (u i) := Finset.prod_nonneg fun i _ => wt1_nonneg (hA i) hR
    have hsq := pow_le_pow_left₀ (by positivity) (hY_ge u hu) 2
    have hum : u m = 1 := (mem_filter.mp (hsub hu)).2
    have hphi_eq : (∏ i : Fin K, ((u i).totient : ℝ)) = ∏ i ∈ S, ((u i).totient : ℝ) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun i => ((u i).totient : ℝ)) (mem_univ m), hum, Nat.totient_one, Nat.cast_one, one_mul]
    rw [hphi_eq]
    have hdiv := div_le_div_of_nonneg_right hsq
      (Finset.prod_nonneg (s := S) (f := fun i : Fin K => ((u i).totient : ℝ)) fun _ _ => Nat.cast_nonneg _)
    refine le_trans ?_ hdiv
    unfold wS
    rw [Finset.prod_div_distrib, Finset.prod_pow]; exact le_of_eq (by ring)
  have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun u : Fin K → ℕ => (Ymarg R W m (yProd W A R) u) ^ 2 / (∏ i : Fin K, ((u i).totient : ℝ)))
    fun _ _ _ => div_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
  rw [← Finset.mul_sum] at h1
  have h3 := mul_le_mul_of_nonneg_left hgood_mass (by positivity : 0 ≤ (1 / 4 : ℝ) * (J1 W (A m) R) ^ 2)
  have hre : (1 / 4 : ℝ) * J1 W (A m) R ^ 2 * ((4 / 5 : ℝ) * ∏ i ∈ S, I1 W (A i) R) =
      (1 / 5 : ℝ) * J1 W (A m) R ^ 2 * ∏ i ∈ S, I1 W (A i) R := by ring
  linarith [h1, h2, h3, hre]

end TZPS
