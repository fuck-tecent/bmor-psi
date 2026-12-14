import Conjectures.Goldbach.Maynard2015ExponentialClusterGapBound.SharpQuadS2
import Conjectures.Goldbach.Maynard2015ExponentialClusterGapBound.SimplexConcentration
import Conjectures.Goldbach.AnfMinpAkenoBoundedErrorGapTheorem.TupleAndResidues

open Finset BigOperators TZPS MaynardExpCluster

namespace AkenoGap

/-!
Chernoff exponential-moment simplex concentration for `yMaynard`, plus concrete
parameter verification for `K = 3000`, `A = 5`, `B = 15600`, `τ = (e^5 - 1)/15600`,
giving a strict positive lower bound on the Maynard density `akenoKappa`.
-/

/-- Elementary quadratic upper bound `exp x ≤ 1 + x + (17/20) x^2` on `[0, 1/2]`. -/
lemma exp_le_quad_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + x + (17 / 20 : ℝ) * x ^ 2 := by
  have h1 : 1 - x / 4 ≤ Real.exp (-(x / 4)) := by
    have := Real.add_one_le_exp (-(x / 4))
    linarith
  have h0 : 0 ≤ 1 - x / 4 := by linarith
  have hpow : (1 - x / 4) ^ 4 ≤ Real.exp (-x) := by
    have h4 := pow_le_pow_left₀ h0 h1 4
    rw [← Real.exp_nat_mul] at h4
    have heq : ((4 : ℕ) : ℝ) * -(x / 4) = -x := by push_cast; ring
    rwa [heq] at h4
  have hpoly : 1 ≤ (1 - x / 4) ^ 4 * (1 + x + (17 / 20 : ℝ) * x ^ 2) := by
    have hfac : (1 - x / 4) ^ 4 * (1 + x + (17 / 20 : ℝ) * x ^ 2) - 1 =
        x ^ 2 * ((9 / 40 : ℝ) - (43 / 80 : ℝ) * x + (333 / 1280 : ℝ) * x ^ 2 -
          (63 / 1280 : ℝ) * x ^ 3 + (17 / 5120 : ℝ) * x ^ 4) := by ring
    have hx2 : x ^ 2 ≤ 1 / 4 := by nlinarith
    have hx3 : x ^ 3 ≤ 1 / 8 := by nlinarith
    have hx4 : 0 ≤ x ^ 4 := by positivity
    have hinner : 0 ≤ (9 / 40 : ℝ) - (43 / 80 : ℝ) * x + (333 / 1280 : ℝ) * x ^ 2 -
        (63 / 1280 : ℝ) * x ^ 3 + (17 / 5120 : ℝ) * x ^ 4 := by
      have hsq : 0 ≤ (333 / 1280 : ℝ) * x ^ 2 := by positivity
      -- More precisely: (9/40 - 43/80*x + 333/1280*x^2) - 63/1280*x^3
      -- Check: 9/40 - (43/80)*(1/2) = 9/40 - 43/160 = -7/160, so keep +333/1280*x^2!
      -- Complete square: 9/40 - 43/80*x + 333/1280*x^2 >= 9/40 - (43/80)^2 / (4 * 333/1280)?
      -- Even simpler: on [0, 1/2], split at x <= 1/3 or use 333/1280 * (x - 1/2)^2 >= 0!
      have h1' : (9 / 40 : ℝ) - (43 / 80 : ℝ) * x + (333 / 1280 : ℝ) * x ^ 2 - (63 / 1280 : ℝ) * x ^ 3 =
          (333 / 1280 : ℝ) * (x - 1 / 2) ^ 2 + (355 / 1280 : ℝ) * (1 / 2 - x) +
            (63 / 1280 : ℝ) * (1 / 8 - x ^ 3) + (155 / 10240 : ℝ) := by ring
      nlinarith [sq_nonneg (x - 1 / 2)]
    have hmul : 0 ≤ x ^ 2 * ((9 / 40 : ℝ) - (43 / 80 : ℝ) * x + (333 / 1280 : ℝ) * x ^ 2 -
        (63 / 1280 : ℝ) * x ^ 3 + (17 / 5120 : ℝ) * x ^ 4) := mul_nonneg (sq_nonneg x) hinner
    linarith
  have hmul_exp := mul_le_mul_of_nonneg_right hpow (Real.exp_pos x).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul_exp
  have hmul2 := mul_le_mul_of_nonneg_left hmul_exp (show 0 ≤ 1 + x + (17 / 20 : ℝ) * x ^ 2 by positivity)
  have hpos_p : 0 < (1 - x / 4) ^ 4 := by
    have : 0 < 1 - x / 4 := by linarith
    positivity
  have h3 : (1 - x / 4) ^ 4 * Real.exp x ≤ (1 - x / 4) ^ 4 * (1 + x + (17 / 20 : ℝ) * x ^ 2) := by
    nlinarith [Real.exp_pos x]
  exact le_of_mul_le_mul_left h3 hpos_p

/-! ### Chernoff-based lower bound for `D2_diag` -/

private def BoxS' {K : ℕ} (R W : ℕ) (S : Finset (Fin K)) : Finset (Fin K → ℕ) :=
  Fintype.piFinset (fun i : Fin K => if i ∈ S then CoordSqf R W else {1})

private noncomputable def wS' {K : ℕ} (W : ℕ) (B τ : ℝ) (R : ℕ) (S : Finset (Fin K)) (u : Fin K → ℕ) : ℝ :=
  ∏ i ∈ S, (mwt W B τ R (u i)) ^ 2 / ((u i).totient : ℝ)

private lemma wS'_nonneg {K W R : ℕ} (B τ : ℝ) (S : Finset (Fin K)) (u : Fin K → ℕ) :
    0 ≤ wS' W B τ R S u :=
  Finset.prod_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

private lemma mwt_eq_zero_of_not_CoordSqf' {W R d : ℕ} {B τ : ℝ} (hd : d ∈ Finset.Icc 1 R)
    (hnot : d ∉ CoordSqf R W) : mwt W B τ R d = 0 := by
  apply mwt_of_neg; intro h
  exact hnot (mem_CoordSqf_iff.mpr ⟨h.1, (mem_Icc.mp hd).2, h.2.2.1, h.2.2.2⟩)

private lemma mI1_eq_sum_CoordSqf' (W : ℕ) (B τ : ℝ) (R : ℕ) :
    mI1 W B τ R = ∑ d ∈ CoordSqf R W, (mwt W B τ R d) ^ 2 / (d.totient : ℝ) := by
  unfold mI1; symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnd => ?_
  rw [mwt_eq_zero_of_not_CoordSqf' hd hnd]; simp

private lemma mJ1_eq_sum_CoordSqf' (W : ℕ) (B τ : ℝ) (R : ℕ) :
    mJ1 W B τ R = ∑ d ∈ CoordSqf R W, mwt W B τ R d / (d.totient : ℝ) := by
  unfold mJ1; symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnd => ?_
  rw [mwt_eq_zero_of_not_CoordSqf' hd hnd]; simp

private lemma mM1_eq_sum_CoordSqf' (W : ℕ) (B τ : ℝ) (R : ℕ) :
    mM1 W B τ R = ∑ d ∈ CoordSqf R W, (Real.log (d : ℝ) / Real.log (R : ℝ)) * (mwt W B τ R d) ^ 2 / (d.totient : ℝ) := by
  unfold mM1; symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnd => ?_
  rw [mwt_eq_zero_of_not_CoordSqf' hd hnd]; simp

private lemma mV1_eq_sum_CoordSqf' (W : ℕ) (B τ : ℝ) (R : ℕ) :
    mV1 W B τ R = ∑ d ∈ CoordSqf R W, (Real.log (d : ℝ) / Real.log (R : ℝ)) ^ 2 * (mwt W B τ R d) ^ 2 / (d.totient : ℝ) := by
  unfold mV1; symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnd => ?_
  rw [mwt_eq_zero_of_not_CoordSqf' hd hnd]; simp

private lemma sum_BoxS'_prod {K R W : ℕ} (S : Finset (Fin K)) (g : Fin K → ℕ → ℝ) :
    (∑ u ∈ BoxS' R W S, ∏ i ∈ S, g i (u i)) = ∏ i ∈ S, ∑ d ∈ CoordSqf R W, g i d := by
  have hpt : ∀ u ∈ BoxS' R W S, (∏ i ∈ S, g i (u i)) = ∏ i : Fin K, if i ∈ S then g i (u i) else 1 := by
    intro u _
    rw [← Finset.prod_filter]
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext i; simp
  rw [Finset.sum_congr rfl hpt]
  dsimp only [BoxS']
  rw [← Finset.prod_univ_sum (t := fun i : Fin K => if i ∈ S then CoordSqf R W else {1})
    (f := fun (i : Fin K) (d : ℕ) => if i ∈ S then g i d else 1)]
  have h1 : ∀ i : Fin K, (∑ d ∈ (if i ∈ S then CoordSqf R W else {1}), if i ∈ S then g i d else 1) =
      if i ∈ S then ∑ d ∈ CoordSqf R W, g i d else 1 := fun i => by
    by_cases hi : i ∈ S <;> simp [hi]
  rw [Finset.prod_congr rfl fun i _ => h1 i, ← Finset.prod_filter]
  refine Finset.prod_congr ?_ (fun _ _ => rfl)
  ext i; simp

private lemma sum_BoxS'_wS' {K R W : ℕ} (B τ : ℝ) (S : Finset (Fin K)) :
    (∑ u ∈ BoxS' R W S, wS' W B τ R S u) = (mI1 W B τ R) ^ S.card := by
  unfold wS'
  rw [sum_BoxS'_prod (g := fun _ d => (mwt W B τ R d) ^ 2 / (d.totient : ℝ))]
  rw [Finset.prod_congr rfl fun _ _ => (mI1_eq_sum_CoordSqf' W B τ R).symm, Finset.prod_const]

private lemma sum_CoordSqf_dvd_prime_mwt_sq_le' {W R p : ℕ} {B τ : ℝ}
    (hB : 0 ≤ B) (hR : 2 ≤ R) (hp : p.Prime) :
    (∑ d ∈ (CoordSqf R W).filter (fun d => p ∣ d), (mwt W B τ R d) ^ 2 / (d.totient : ℝ)) ≤
      (1 / ((p : ℝ) - 1)) * mI1 W B τ R := by
  have hp_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    linarith
  have hpt : ∀ d ∈ (CoordSqf R W).filter (fun d => p ∣ d),
      (mwt W B τ R d) ^ 2 / (d.totient : ℝ) ≤
        (1 / ((p : ℝ) - 1)) * ((mwt W B τ R (d / p)) ^ 2 / ((d / p).totient : ℝ)) := by
    intro d hd
    have hd' := mem_CoordSqf_iff.mp (mem_filter.mp hd).1
    have hpd := (mem_filter.mp hd).2
    have hcop := coprime_div_of_squarefree hd'.2.2.1 hpd
    have hmul : (d / p) * p = d := by rw [mul_comm]; exact Nat.mul_div_cancel' hpd
    have hwt : mwt W B τ R d ≤ mwt W B τ R (d / p) := by
      conv_lhs => rw [← hmul]
      exact mwt_mul_le hB hR
    have hsq := pow_le_pow_left₀ (mwt_nonneg hB hR) hwt 2
    have htot : (d.totient : ℝ) = ((p : ℝ) - 1) * ((d / p).totient : ℝ) := by
      have h1 : d.totient = p.totient * (d / p).totient := by
        conv_lhs => rw [← Nat.mul_div_cancel' hpd]
        exact Nat.totient_mul hcop
      rw [h1, Nat.totient_prime hp, Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one]
    rw [htot]
    have hdiv := div_le_div_of_nonneg_right hsq (mul_nonneg hp_pos.le (Nat.cast_nonneg ((d / p).totient)))
    exact hdiv.trans_eq (by rw [div_mul_eq_div_div]; ring)
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [← Finset.mul_sum, mI1_eq_sum_CoordSqf']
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
    (f := fun a : ℕ => (mwt W B τ R a) ^ 2 / (a.totient : ℝ)) (fun _ _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
  rwa [Finset.sum_image hinj] at hle

private lemma sum_CoordSqf_dvd_prime_mwt_le' {W R p : ℕ} {B τ : ℝ}
    (hB : 0 ≤ B) (hR : 2 ≤ R) (hp : p.Prime) :
    (∑ d ∈ (CoordSqf R W).filter (fun d => p ∣ d), mwt W B τ R d / (d.totient : ℝ)) ≤
      (1 / ((p : ℝ) - 1)) * mJ1 W B τ R := by
  have hp_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    linarith
  have hpt : ∀ d ∈ (CoordSqf R W).filter (fun d => p ∣ d),
      mwt W B τ R d / (d.totient : ℝ) ≤
        (1 / ((p : ℝ) - 1)) * (mwt W B τ R (d / p) / ((d / p).totient : ℝ)) := by
    intro d hd
    have hd' := mem_CoordSqf_iff.mp (mem_filter.mp hd).1
    have hpd := (mem_filter.mp hd).2
    have hcop := coprime_div_of_squarefree hd'.2.2.1 hpd
    have hmul : (d / p) * p = d := by rw [mul_comm]; exact Nat.mul_div_cancel' hpd
    have hwt : mwt W B τ R d ≤ mwt W B τ R (d / p) := by
      conv_lhs => rw [← hmul]
      exact mwt_mul_le hB hR
    have htot : (d.totient : ℝ) = ((p : ℝ) - 1) * ((d / p).totient : ℝ) := by
      have h1 : d.totient = p.totient * (d / p).totient := by
        conv_lhs => rw [← Nat.mul_div_cancel' hpd]
        exact Nat.totient_mul hcop
      rw [h1, Nat.totient_prime hp, Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one]
    rw [htot]
    have hdiv := div_le_div_of_nonneg_right hwt (mul_nonneg hp_pos.le (Nat.cast_nonneg ((d / p).totient)))
    exact hdiv.trans_eq (by rw [div_mul_eq_div_div]; ring)
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [← Finset.mul_sum, mJ1_eq_sum_CoordSqf']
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
    (f := fun a : ℕ => mwt W B τ R a / (a.totient : ℝ)) (fun _ _ _ => div_nonneg (mwt_nonneg hB hR) (Nat.cast_nonneg _))
  rwa [Finset.sum_image hinj] at hle

/-- Exponential-moment Chernoff tail bound on `BoxS' R W S` using `mI1, mM1, mV1`. -/
private lemma chernoff_large_prod {K R W : ℕ} {B τ η δ : ℝ}
    (hB : 0 ≤ B) (hτ0 : 0 < τ) (hR : 2 ≤ R) (hη0 : 0 < η) (hητ : η * τ ≤ 1 / 2)
    (S : Finset (Fin K))
    (hI_pos : 0 < mI1 W B τ R)
    (hchern : Real.exp (-(η * (1 - τ)) +
      (S.card : ℝ) * (η * (mM1 W B τ R / mI1 W B τ R) + (17 / 20 : ℝ) * η ^ 2 * (mV1 W B τ R / mI1 W B τ R))) ≤ δ / 8) :
    (∑ u ∈ (BoxS' R W S).filter (fun u => (R : ℝ) ^ (1 - τ) < ((∏ i ∈ S, u i : ℕ) : ℝ)),
      wS' W B τ R S u) ≤ (δ / 8) * (mI1 W B τ R) ^ S.card := by
  set L : ℝ := Real.log (R : ℝ)
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  set t : ℕ → ℝ := fun d => Real.log (d : ℝ) / L
  have hpt : ∀ u ∈ (BoxS' R W S).filter (fun u => (R : ℝ) ^ (1 - τ) < ((∏ i ∈ S, u i : ℕ) : ℝ)),
      wS' W B τ R S u ≤
        Real.exp (-(η * (1 - τ))) *
          ∏ i ∈ S, Real.exp (η * t (u i)) * ((mwt W B τ R (u i)) ^ 2 / ((u i).totient : ℝ)) := by
    intro u hu
    obtain ⟨huB, hgt⟩ := mem_filter.mp hu
    have hu_pos : ∀ i ∈ S, 0 < u i := fun i hi => by
      have hm := Fintype.mem_piFinset.mp huB i
      simp only [hi, ↓reduceIte, mem_CoordSqf_iff] at hm; exact hm.1
    have hprod_pos : (0 : ℝ) < ((∏ i ∈ S, u i : ℕ) : ℝ) := by
      exact_mod_cast Finset.prod_pos hu_pos
    have hlog_lt : (1 - τ) * L < Real.log ((∏ i ∈ S, u i : ℕ) : ℝ) := by
      have h1 := Real.log_lt_log (Real.rpow_pos_of_pos hR_pos (1 - τ)) hgt
      rwa [Real.log_rpow hR_pos] at h1
    have hlog_prod : Real.log ((∏ i ∈ S, u i : ℕ) : ℝ) = ∑ i ∈ S, Real.log (u i : ℝ) := by
      rw [Nat.cast_prod, Real.log_prod fun i hi => by exact_mod_cast (hu_pos i hi).ne']
    have hsum_t : 1 - τ < ∑ i ∈ S, t (u i) := by
      dsimp only [t]
      rw [← Finset.sum_div, lt_div_iff₀ hL_pos, ← hlog_prod]
      exact hlog_lt
    have hexp_ge1 : 1 ≤ Real.exp (-(η * (1 - τ))) * ∏ i ∈ S, Real.exp (η * t (u i)) := by
      rw [← Real.exp_sum, ← Finset.mul_sum, ← Real.exp_add]
      have hnn : 0 ≤ -(η * (1 - τ)) + η * ∑ i ∈ S, t (u i) := by nlinarith
      exact Real.one_le_exp hnn
    rw [Finset.prod_mul_distrib, ← mul_assoc]
    change wS' W B τ R S u ≤ (Real.exp (-(η * (1 - τ))) * ∏ i ∈ S, Real.exp (η * t (u i))) * wS' W B τ R S u
    have hwnn : 0 ≤ wS' W B τ R S u := wS'_nonneg B τ S u
    nlinarith
  have h1 : (∑ u ∈ (BoxS' R W S).filter (fun u => (R : ℝ) ^ (1 - τ) < ((∏ i ∈ S, u i : ℕ) : ℝ)), wS' W B τ R S u) ≤
      Real.exp (-(η * (1 - τ))) *
        ∑ u ∈ BoxS' R W S, ∏ i ∈ S, Real.exp (η * t (u i)) * ((mwt W B τ R (u i)) ^ 2 / ((u i).totient : ℝ)) := by
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
      Finset.prod_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
  rw [sum_BoxS'_prod (g := fun _ d => Real.exp (η * t d) * ((mwt W B τ R d) ^ 2 / (d.totient : ℝ))),
      Finset.prod_const] at h1
  have h1D : (∑ d ∈ CoordSqf R W, Real.exp (η * t d) * ((mwt W B τ R d) ^ 2 / (d.totient : ℝ))) ≤
      mI1 W B τ R * Real.exp (η * (mM1 W B τ R / mI1 W B τ R) + (17 / 20 : ℝ) * η ^ 2 * (mV1 W B τ R / mI1 W B τ R)) := by
    have hterm : ∀ d ∈ CoordSqf R W,
        Real.exp (η * t d) * ((mwt W B τ R d) ^ 2 / (d.totient : ℝ)) ≤
          (mwt W B τ R d) ^ 2 / (d.totient : ℝ) +
          η * (t d * (mwt W B τ R d) ^ 2 / (d.totient : ℝ)) +
          (17 / 20 : ℝ) * η ^ 2 * ((t d) ^ 2 * (mwt W B τ R d) ^ 2 / (d.totient : ℝ)) := by
      intro d hd
      have hd' := mem_CoordSqf_iff.mp hd
      by_cases hdt : (d : ℝ) ≤ (R : ℝ) ^ τ
      · have ht0 : 0 ≤ t d := div_nonneg (Real.log_nonneg (by exact_mod_cast hd'.1)) hL_pos.le
        have ht1 : t d ≤ τ := by
          dsimp only [t]; rw [div_le_iff₀ hL_pos]
          have h := Real.log_le_log (by exact_mod_cast hd'.1) hdt
          rwa [Real.log_rpow hR_pos] at h
        have hq := exp_le_quad_half (mul_nonneg hη0.le ht0) ((mul_le_mul_of_nonneg_left ht1 hη0.le).trans hητ)
        have hmul := mul_le_mul_of_nonneg_right hq (div_nonneg (sq_nonneg (mwt W B τ R d)) (Nat.cast_nonneg d.totient))
        exact hmul.trans_eq (by ring)
      · have hw0 : mwt W B τ R d = 0 := mwt_of_neg fun h => hdt h.2.1
        rw [hw0]; simp
    have hsum := (Finset.sum_le_sum hterm).trans_eq (by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [← mI1_eq_sum_CoordSqf', ← mM1_eq_sum_CoordSqf', ← mV1_eq_sum_CoordSqf'])
    have hfac : mI1 W B τ R + η * mM1 W B τ R + (17 / 20 : ℝ) * η ^ 2 * mV1 W B τ R =
        mI1 W B τ R * (1 + (η * (mM1 W B τ R / mI1 W B τ R) + (17 / 20 : ℝ) * η ^ 2 * (mV1 W B τ R / mI1 W B τ R))) := by
      field_simp [hI_pos.ne']; ring
    rw [hfac] at hsum
    refine hsum.trans (mul_le_mul_of_nonneg_left ?_ hI_pos.le)
    linarith [Real.add_one_le_exp (η * (mM1 W B τ R / mI1 W B τ R) + (17 / 20 : ℝ) * η ^ 2 * (mV1 W B τ R / mI1 W B τ R))]
  have h1D_nn : 0 ≤ ∑ d ∈ CoordSqf R W, Real.exp (η * t d) * ((mwt W B τ R d) ^ 2 / (d.totient : ℝ)) :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
  have hpow := pow_le_pow_left₀ h1D_nn h1D S.card
  rw [mul_pow, ← Real.exp_nat_mul] at hpow
  refine h1.trans ((mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le).trans ?_)
  have hcomb : Real.exp (-(η * (1 - τ))) * ((mI1 W B τ R) ^ S.card *
        Real.exp ((S.card : ℝ) * (η * (mM1 W B τ R / mI1 W B τ R) + (17 / 20 : ℝ) * η ^ 2 * (mV1 W B τ R / mI1 W B τ R)))) =
      Real.exp (-(η * (1 - τ)) + (S.card : ℝ) * (η * (mM1 W B τ R / mI1 W B τ R) + (17 / 20 : ℝ) * η ^ 2 * (mV1 W B τ R / mI1 W B τ R))) *
        (mI1 W B τ R) ^ S.card := by
    rw [Real.exp_add]; ring
  rw [hcomb]
  exact mul_le_mul_of_nonneg_right hchern (pow_nonneg hI_pos.le _)

private lemma sum_union_le_add' {α : Type*} [DecidableEq α] (A B : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ A ∪ B, 0 ≤ f x) :
    (∑ x ∈ A ∪ B, f x) ≤ (∑ x ∈ A, f x) + (∑ x ∈ B, f x) := by
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)
  have hnn : 0 ≤ ∑ x ∈ A ∩ B, f x :=
    Finset.sum_nonneg fun x hx => hf x (mem_union_left B (mem_inter.mp hx).1)
  linarith

private lemma markov_not_sqf' {K R D : ℕ} {B τ δ : ℝ} (hB : 0 ≤ B) (hR : 2 ≤ R) (hD4 : 4 ≤ D)
    (hD_sqf : ((K * K : ℕ) : ℝ) * (2 / (D : ℝ)) ≤ δ / 8) (S : Finset (Fin K)) :
    (∑ u ∈ (BoxS' R (TZPS.primorial D) S).filter (fun u => ¬ Squarefree (∏ i ∈ S, u i)),
      wS' (TZPS.primorial D) B τ R S u) ≤ (δ / 8) * (mI1 (TZPS.primorial D) B τ R) ^ S.card := by
  set W := TZPS.primorial D
  set P := (Finset.Ioc D R).filter Nat.Prime
  set Pairs := (S ×ˢ S).filter (fun ij => ij.1 ≠ ij.2)
  have hcov : ∀ u ∈ (BoxS' R W S).filter (fun u => ¬ Squarefree (∏ i ∈ S, u i)),
      ∃ ij ∈ Pairs, ∃ p ∈ P, p ∣ u ij.1 ∧ p ∣ u ij.2 := by
    intro u hu
    obtain ⟨huB, hnsq⟩ := mem_filter.mp hu
    have hu_sq : ∀ i ∈ S, Squarefree (u i) := fun i hi => by
      have hm := Fintype.mem_piFinset.mp huB i
      simp only [hi, ↓reduceIte, mem_CoordSqf_iff] at hm; exact hm.2.2.1
    have hnot_pair : ¬ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Nat.Coprime (u i) (u j) := by
      intro hpair
      apply hnsq
      have hgen : ∀ T : Finset (Fin K), (∀ i ∈ T, Squarefree (u i)) →
          (∀ i ∈ T, ∀ j ∈ T, i ≠ j → Nat.Coprime (u i) (u j)) → Squarefree (∏ i ∈ T, u i) := by
        intro T hTsq hTpair
        induction T using Finset.induction_on with
        | empty => simp
        | insert a T ha ih =>
          rw [Finset.prod_insert ha, Nat.squarefree_mul_iff]
          refine ⟨Nat.Coprime.prod_right fun j hj => hTpair a (mem_insert_self a T) j (mem_insert_of_mem hj) (fun heq => ha (heq ▸ hj)),
            hTsq a (mem_insert_self a T),
            ih (fun i hi => hTsq i (mem_insert_of_mem hi)) (fun i hi j hj hne => hTpair i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hne)⟩
      exact hgen S hu_sq hpair
    push Not at hnot_pair
    obtain ⟨i, hi, j, hj, hij, hnc⟩ := hnot_pair
    have hg_ne1 : Nat.gcd (u i) (u j) ≠ 1 := fun h => hnc (Nat.coprime_iff_gcd_eq_one.mpr h)
    set p := (Nat.gcd (u i) (u j)).minFac
    have hp : p.Prime := Nat.minFac_prime hg_ne1
    have hpg : p ∣ Nat.gcd (u i) (u j) := Nat.minFac_dvd _
    have hpi : p ∣ u i := hpg.trans (Nat.gcd_dvd_left _ _)
    have hpj : p ∣ u j := hpg.trans (Nat.gcd_dvd_right _ _)
    have hui := Fintype.mem_piFinset.mp huB i
    simp only [hi, ↓reduceIte, mem_CoordSqf_iff] at hui
    have hp_gt : D < p := by
      by_contra hle; push Not at hle
      exact hp.not_dvd_one (hui.2.2.2.gcd_eq_one ▸ Nat.dvd_gcd hpi ((prime_dvd_primorial_iff hp).mpr hle))
    exact ⟨(i, j), mem_filter.mpr ⟨mem_product.mpr ⟨hi, hj⟩, hij⟩, p,
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp_gt, (Nat.le_of_dvd hui.1 hpi).trans hui.2.1⟩, hp⟩, hpi, hpj⟩
  have hpt : ∀ u ∈ (BoxS' R W S).filter (fun u => ¬ Squarefree (∏ i ∈ S, u i)),
      wS' W B τ R S u ≤
        ∑ ij ∈ Pairs, ∑ p ∈ P, if p ∣ u ij.1 ∧ p ∣ u ij.2 then wS' W B τ R S u else 0 := by
    intro u hu
    obtain ⟨ij, hij, p, hp, hpi, hpj⟩ := hcov u hu
    have h1 := Finset.single_le_sum
      (f := fun q => if q ∣ u ij.1 ∧ q ∣ u ij.2 then wS' W B τ R S u else 0)
      (fun _ _ => by split_ifs; exact wS'_nonneg B τ S u; exact le_rfl) hp
    simp only [hpi, hpj, and_self, ↓reduceIte] at h1
    have h2 := Finset.single_le_sum
      (f := fun ab => ∑ q ∈ P, if q ∣ u ab.1 ∧ q ∣ u ab.2 then wS' W B τ R S u else 0)
      (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs; exact wS'_nonneg B τ S u; exact le_rfl) hij
    exact h1.trans h2
  have hstep1 : (∑ u ∈ (BoxS' R W S).filter (fun u => ¬ Squarefree (∏ i ∈ S, u i)), wS' W B τ R S u) ≤
      ∑ ij ∈ Pairs, ∑ p ∈ P, ∑ u ∈ BoxS' R W S,
        if p ∣ u ij.1 ∧ p ∣ u ij.2 then wS' W B τ R S u else 0 := by
    refine (Finset.sum_le_sum hpt).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs; exact wS'_nonneg B τ S u; exact le_rfl).trans ?_
    rw [Finset.sum_comm]
    refine le_of_eq (Finset.sum_congr rfl fun ij _ => Finset.sum_comm)
  have hI_nn : 0 ≤ mI1 W B τ R := Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hpair_p : ∀ ij ∈ Pairs, ∀ p ∈ P,
      (∑ u ∈ BoxS' R W S, if p ∣ u ij.1 ∧ p ∣ u ij.2 then wS' W B τ R S u else 0) ≤
        ((1 : ℝ) / (((p : ℝ) - 1) ^ 2)) * (mI1 W B τ R) ^ S.card := by
    intro ij hij p hp
    have hiS : ij.1 ∈ S := (mem_product.mp (mem_filter.mp hij).1).1
    have hjS : ij.2 ∈ S := (mem_product.mp (mem_filter.mp hij).1).2
    have hne : ij.1 ≠ ij.2 := (mem_filter.mp hij).2
    have hpp : p.Prime := (mem_filter.mp hp).2
    have hfactor : ∀ u ∈ BoxS' R W S,
        (if p ∣ u ij.1 ∧ p ∣ u ij.2 then wS' W B τ R S u else 0) =
          ∏ ℓ ∈ S, (if ℓ = ij.1 ∨ ℓ = ij.2 then if p ∣ u ℓ then (mwt W B τ R (u ℓ)) ^ 2 / ((u ℓ).totient : ℝ) else 0
            else (mwt W B τ R (u ℓ)) ^ 2 / ((u ℓ).totient : ℝ)) := by
      intro u _
      by_cases hcond : p ∣ u ij.1 ∧ p ∣ u ij.2
      · rw [if_pos hcond]; unfold wS'
        refine Finset.prod_congr rfl fun ℓ _ => ?_
        by_cases h1 : ℓ = ij.1 ∨ ℓ = ij.2
        · rcases h1 with rfl | rfl <;> simp [hcond.1, hcond.2]
        · simp [h1]
      · rw [if_neg hcond]; symm
        by_cases h1 : p ∣ u ij.1
        · have h2 : ¬ p ∣ u ij.2 := fun h => hcond ⟨h1, h⟩
          exact Finset.prod_eq_zero hjS (by simp [h2])
        · exact Finset.prod_eq_zero hiS (by simp [h1])
    rw [Finset.sum_congr rfl hfactor,
        sum_BoxS'_prod (g := fun ℓ d =>
          if ℓ = ij.1 ∨ ℓ = ij.2 then if p ∣ d then (mwt W B τ R d) ^ 2 / (d.totient : ℝ) else 0
          else (mwt W B τ R d) ^ 2 / (d.totient : ℝ))]
    have hj_er : ij.2 ∈ S.erase ij.1 := mem_erase.mpr ⟨hne.symm, hjS⟩
    rw [← Finset.mul_prod_erase S _ hiS, ← Finset.mul_prod_erase (S.erase ij.1) _ hj_er]
    have hsum1 : (∑ d ∈ CoordSqf R W, if ij.1 = ij.1 ∨ ij.1 = ij.2 then
          if p ∣ d then (mwt W B τ R d) ^ 2 / (d.totient : ℝ) else 0 else (mwt W B τ R d) ^ 2 / (d.totient : ℝ)) ≤
        (1 / ((p : ℝ) - 1)) * mI1 W B τ R := by
      simp only [true_or, ↓reduceIte, ← Finset.sum_filter]
      exact sum_CoordSqf_dvd_prime_mwt_sq_le' hB hR hpp
    have hsum2 : (∑ d ∈ CoordSqf R W, if ij.2 = ij.1 ∨ ij.2 = ij.2 then
          if p ∣ d then (mwt W B τ R d) ^ 2 / (d.totient : ℝ) else 0 else (mwt W B τ R d) ^ 2 / (d.totient : ℝ)) ≤
        (1 / ((p : ℝ) - 1)) * mI1 W B τ R := by
      simp only [or_true, ↓reduceIte, ← Finset.sum_filter]
      exact sum_CoordSqf_dvd_prime_mwt_sq_le' hB hR hpp
    have hrest : (∏ ℓ ∈ (S.erase ij.1).erase ij.2, ∑ d ∈ CoordSqf R W,
          if ℓ = ij.1 ∨ ℓ = ij.2 then if p ∣ d then (mwt W B τ R d) ^ 2 / (d.totient : ℝ) else 0
          else (mwt W B τ R d) ^ 2 / (d.totient : ℝ)) = (mI1 W B τ R) ^ ((S.erase ij.1).erase ij.2).card := by
      calc _ = ∏ _ℓ ∈ (S.erase ij.1).erase ij.2, mI1 W B τ R := Finset.prod_congr rfl fun ℓ hℓ => by
              have hne2 : ℓ ≠ ij.2 := (mem_erase.mp hℓ).1
              have hne1 : ℓ ≠ ij.1 := (mem_erase.mp (mem_erase.mp hℓ).2).1
              simp only [hne1, hne2, or_self, ↓reduceIte]
              exact (mI1_eq_sum_CoordSqf' W B τ R).symm
        _ = (mI1 W B τ R) ^ ((S.erase ij.1).erase ij.2).card := Finset.prod_const _
    rw [hrest]
    have hcard_er : ((S.erase ij.1).erase ij.2).card + 2 = S.card := by
      rw [Finset.card_erase_of_mem hj_er, Finset.card_erase_of_mem hiS]
      have h2 : 2 ≤ S.card := by
        have hsub2 : ({ij.1, ij.2} : Finset (Fin K)) ⊆ S := by
          intro x hx; rcases mem_insert.mp hx with rfl | hx'; exact hiS; rw [mem_singleton.mp hx']; exact hjS
        have hc2 := Finset.card_le_card hsub2
        rwa [Finset.card_pair hne] at hc2
      omega
    have hp_sub1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
      linarith
    have h12 := mul_le_mul hsum1 hsum2
      (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
      (mul_nonneg (div_nonneg zero_le_one hp_sub1_pos.le) hI_nn)
    have h123 := mul_le_mul_of_nonneg_right h12 (pow_nonneg hI_nn ((S.erase ij.1).erase ij.2).card)
    refine (by linarith [h123] : _ ≤ ((1 / ((p : ℝ) - 1)) * mI1 W B τ R) * ((1 / ((p : ℝ) - 1)) * mI1 W B τ R) * (mI1 W B τ R) ^ ((S.erase ij.1).erase ij.2).card).trans_eq ?_
    rw [← hcard_er, pow_add, pow_two]; field_simp [hp_sub1_pos.ne']
  have hstep2 : (∑ ij ∈ Pairs, ∑ p ∈ P, ∑ u ∈ BoxS' R W S,
        if p ∣ u ij.1 ∧ p ∣ u ij.2 then wS' W B τ R S u else 0) ≤
      (Pairs.card : ℝ) * (2 / (D : ℝ)) * (mI1 W B τ R) ^ S.card := by
    have h1 : (∑ ij ∈ Pairs, ∑ p ∈ P, ∑ u ∈ BoxS' R W S,
          if p ∣ u ij.1 ∧ p ∣ u ij.2 then wS' W B τ R S u else 0) ≤
        ∑ _ij ∈ Pairs, ∑ p ∈ P, ((1 : ℝ) / (((p : ℝ) - 1) ^ 2)) * (mI1 W B τ R) ^ S.card :=
      Finset.sum_le_sum fun ij hij => Finset.sum_le_sum fun p hp => hpair_p ij hij p hp
    refine h1.trans ?_
    simp_rw [← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
    have htail : (∑ p ∈ P, (1 : ℝ) / (((p : ℝ) - 1) ^ 2)) ≤ 2 / (D : ℝ) :=
      sum_inv_prime_sub_one_sq_le D R hD4
    have hm1 := mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg Pairs.card)
    have hm2 := mul_le_mul_of_nonneg_right hm1 (pow_nonneg hI_nn S.card)
    linarith [hm2]
  have hPairs_le : (Pairs.card : ℝ) ≤ ((K * K : ℕ) : ℝ) := by
    have h1 : Pairs.card ≤ (S ×ˢ S).card := Finset.card_le_card (Finset.filter_subset _ _)
    have h2 : (S ×ˢ S).card = S.card * S.card := Finset.card_product S S
    have h3 : S.card ≤ K := by simpa using Finset.card_le_univ S
    exact_mod_cast (h1.trans (h2 ▸ Nat.mul_le_mul h3 h3))
  have hcoeff : (Pairs.card : ℝ) * (2 / (D : ℝ)) ≤ δ / 8 :=
    (mul_le_mul_of_nonneg_right hPairs_le (by positivity)).trans hD_sqf
  exact hstep1.trans (hstep2.trans (mul_le_mul_of_nonneg_right hcoeff (pow_nonneg hI_nn _)))

private noncomputable def pfInvSumA (n : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors, (1 : ℝ) / ((p : ℝ) - 1)

private lemma pfInvSumA_prod_le {α : Type*} (T : Finset α) (f : α → ℕ) (hf : ∀ i ∈ T, 1 ≤ f i) :
    pfInvSumA (∏ i ∈ T, f i) ≤ ∑ i ∈ T, pfInvSumA (f i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [pfInvSumA]
  | insert a T ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : f a ≠ 0 := by have := hf a (mem_insert_self a T); omega
    have hT0 : (∏ i ∈ T, f i) ≠ 0 := (Finset.prod_pos fun i hi => hf i (mem_insert_of_mem hi)).ne'
    have h1 : pfInvSumA (f a * ∏ i ∈ T, f i) ≤ pfInvSumA (f a) + pfInvSumA (∏ i ∈ T, f i) := by
      unfold pfInvSumA
      rw [Nat.primeFactors_mul ha0 hT0]
      exact sum_union_le_add' _ _ _ fun p hp => by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
          rcases mem_union.mp hp with h | h <;> exact_mod_cast (Nat.prime_of_mem_primeFactors h).two_le
        exact div_nonneg zero_le_one (by linarith)
    linarith [ih fun i hi => hf i (mem_insert_of_mem hi)]

private lemma markov_large_pfsum' {K R D : ℕ} {B τ δ : ℝ} (hB : 0 ≤ B) (hR : 2 ≤ R) (hD4 : 4 ≤ D)
    (hδ0 : 0 < δ) (hD_pf : (K : ℝ) * (2 / (D : ℝ)) ≤ (δ / 8) * (δ / 8)) (S : Finset (Fin K)) :
    (∑ u ∈ (BoxS' R (TZPS.primorial D) S).filter (fun u => δ / 8 < pfInvSumA (∏ i ∈ S, u i)),
      wS' (TZPS.primorial D) B τ R S u) ≤ (δ / 8) * (mI1 (TZPS.primorial D) B τ R) ^ S.card := by
  set W := TZPS.primorial D
  set P := (Finset.Ioc D R).filter Nat.Prime
  have hI_nn : 0 ≤ mI1 W B τ R := Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hstep1 : (δ / 8) * (∑ u ∈ (BoxS' R W S).filter (fun u => δ / 8 < pfInvSumA (∏ i ∈ S, u i)), wS' W B τ R S u) ≤
      ∑ u ∈ BoxS' R W S, pfInvSumA (∏ i ∈ S, u i) * wS' W B τ R S u := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_right (mem_filter.mp hu).2.le (wS'_nonneg B τ S u)).trans ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u _ _ => ?_
    refine mul_nonneg (Finset.sum_nonneg fun p hp => ?_) (wS'_nonneg B τ S u)
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    exact div_nonneg zero_le_one (by linarith)
  have h1D : (∑ d ∈ CoordSqf R W, pfInvSumA d * ((mwt W B τ R d) ^ 2 / (d.totient : ℝ))) ≤
      (2 / (D : ℝ)) * mI1 W B τ R := by
    have hpf_sub : ∀ d ∈ CoordSqf R W, d.primeFactors ⊆ P := by
      intro d hd p hp
      have hd' := mem_CoordSqf_iff.mp hd
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpd := Nat.dvd_of_mem_primeFactors hp
      have hp_gt : D < p := by
        by_contra hle; push Not at hle
        exact hpp.not_dvd_one (hd'.2.2.2.gcd_eq_one ▸ Nat.dvd_gcd hpd ((prime_dvd_primorial_iff hpp).mpr hle))
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp_gt, (Nat.le_of_dvd hd'.1 hpd).trans hd'.2.1⟩, hpp⟩
    have hrew : ∀ d ∈ CoordSqf R W,
        pfInvSumA d * ((mwt W B τ R d) ^ 2 / (d.totient : ℝ)) =
          ∑ p ∈ P, if p ∣ d then (1 / ((p : ℝ) - 1)) * ((mwt W B τ R d) ^ 2 / (d.totient : ℝ)) else 0 := by
      intro d hd
      have hd' := mem_CoordSqf_iff.mp hd
      unfold pfInvSumA; rw [Finset.sum_mul, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext p; simp only [mem_filter, Nat.mem_primeFactors]
      constructor
      · intro hp; exact ⟨hpf_sub d hd (Nat.mem_primeFactors.mpr hp), hp.2.1⟩
      · rintro ⟨hpP, hpd⟩; exact ⟨(mem_filter.mp hpP).2, hpd, by omega⟩
    rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
    have hper_p : ∀ p ∈ P,
        (∑ d ∈ CoordSqf R W, if p ∣ d then (1 / ((p : ℝ) - 1)) * ((mwt W B τ R d) ^ 2 / (d.totient : ℝ)) else 0) ≤
          ((1 : ℝ) / (((p : ℝ) - 1) ^ 2)) * mI1 W B τ R := by
      intro p hp
      rw [← Finset.sum_filter, ← Finset.mul_sum]
      have hpp := (mem_filter.mp hp).2
      have hp_pos : (0 : ℝ) < (p : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
        linarith
      exact (mul_le_mul_of_nonneg_left (sum_CoordSqf_dvd_prime_mwt_sq_le' hB hR hpp) (by positivity)).trans_eq
        (by rw [← mul_assoc, one_div_mul_one_div, ← sq])
    refine (Finset.sum_le_sum hper_p).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (sum_inv_prime_sub_one_sq_le D R hD4) hI_nn
  have hstep2 : (∑ u ∈ BoxS' R W S, pfInvSumA (∏ i ∈ S, u i) * wS' W B τ R S u) ≤
      (S.card : ℝ) * (2 / (D : ℝ)) * (mI1 W B τ R) ^ S.card := by
    have hpt : ∀ u ∈ BoxS' R W S,
        pfInvSumA (∏ i ∈ S, u i) * wS' W B τ R S u ≤ ∑ i ∈ S, pfInvSumA (u i) * wS' W B τ R S u := by
      intro u hu
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right (pfInvSumA_prod_le S u fun i hi => ?_) (wS'_nonneg B τ S u)
      have hm := Fintype.mem_piFinset.mp hu i
      simp only [hi, ↓reduceIte, mem_CoordSqf_iff] at hm; exact hm.1
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.sum_comm]
    have hcoord : ∀ i ∈ S, (∑ u ∈ BoxS' R W S, pfInvSumA (u i) * wS' W B τ R S u) ≤
        (2 / (D : ℝ)) * (mI1 W B τ R) ^ S.card := by
      intro i hi
      have hprod_eq : ∀ u ∈ BoxS' R W S,
          pfInvSumA (u i) * wS' W B τ R S u =
          ∏ ℓ ∈ S, if ℓ = i then pfInvSumA (u ℓ) * ((mwt W B τ R (u ℓ)) ^ 2 / ((u ℓ).totient : ℝ))
            else (mwt W B τ R (u ℓ)) ^ 2 / ((u ℓ).totient : ℝ) := by
        intro u _; unfold wS'
        rw [← Finset.mul_prod_erase S _ hi]
        conv_rhs => rw [← Finset.mul_prod_erase S _ hi]
        simp only [↓reduceIte]
        have hrest : (∏ ℓ ∈ S.erase i, if ℓ = i then pfInvSumA (u ℓ) * ((mwt W B τ R (u ℓ)) ^ 2 / ((u ℓ).totient : ℝ))
              else (mwt W B τ R (u ℓ)) ^ 2 / ((u ℓ).totient : ℝ)) =
            ∏ ℓ ∈ S.erase i, (mwt W B τ R (u ℓ)) ^ 2 / ((u ℓ).totient : ℝ) :=
          Finset.prod_congr rfl fun ℓ hℓ => by simp [(mem_erase.mp hℓ).1]
        rw [hrest]; ring
      rw [Finset.sum_congr rfl hprod_eq, sum_BoxS'_prod (g := fun ℓ d =>
        if ℓ = i then pfInvSumA d * ((mwt W B τ R d) ^ 2 / (d.totient : ℝ))
        else (mwt W B τ R d) ^ 2 / (d.totient : ℝ)), ← Finset.mul_prod_erase S _ hi]
      simp only [↓reduceIte]
      have hrest : (∏ ℓ ∈ S.erase i, ∑ d ∈ CoordSqf R W,
            if ℓ = i then pfInvSumA d * ((mwt W B τ R d) ^ 2 / (d.totient : ℝ))
            else (mwt W B τ R d) ^ 2 / (d.totient : ℝ)) = (mI1 W B τ R) ^ (S.erase i).card := by
        calc _ = ∏ _ℓ ∈ S.erase i, mI1 W B τ R := Finset.prod_congr rfl fun ℓ hℓ => by
                simp only [(mem_erase.mp hℓ).1, ↓reduceIte]
                exact (mI1_eq_sum_CoordSqf' W B τ R).symm
          _ = (mI1 W B τ R) ^ (S.erase i).card := Finset.prod_const _
      rw [hrest]
      have hpow : (mI1 W B τ R) ^ S.card = mI1 W B τ R * (mI1 W B τ R) ^ (S.erase i).card := by
        rw [← Finset.card_erase_add_one hi, pow_succ, mul_comm]
      rw [hpow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h1D (pow_nonneg hI_nn _)
    refine (Finset.sum_le_sum hcoord).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hS_le : (S.card : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show S.card ≤ K by simpa using Finset.card_le_univ S)
  have hcoeff : (S.card : ℝ) * (2 / (D : ℝ)) ≤ (δ / 8) * (δ / 8) :=
    (mul_le_mul_of_nonneg_right hS_le (by positivity)).trans hD_pf
  have hcomb := hstep1.trans (hstep2.trans (mul_le_mul_of_nonneg_right hcoeff (pow_nonneg hI_nn _)))
  rw [mul_assoc] at hcomb
  exact le_of_mul_le_mul_left hcomb (by linarith)

/-- Chernoff-based sharp `(1 - δ)` lower bound for `D2_diag` with `yMaynard`. -/
lemma D2_diag_yMaynard_lower_chernoff {K R D : ℕ} {B τ η δ : ℝ}
    (hB : 0 ≤ B) (hτ0 : 0 < τ) (_hτ1 : τ ≤ 1)
    (hR : 2 ≤ R) (hD4 : 4 ≤ D) (hη0 : 0 < η) (hητ : η * τ ≤ 1 / 2)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    (hD_sqf : ((K * K : ℕ) : ℝ) * (2 / (D : ℝ)) ≤ δ / 8)
    (hD_pf : (K : ℝ) * (2 / (D : ℝ)) ≤ (δ / 8) * (δ / 8))
    (hI_pos : 0 < mI1 (TZPS.primorial D) B τ R)
    (hchern : Real.exp (-(η * (1 - τ)) +
      ((K - 1 : ℕ) : ℝ) * (η * (mM1 (TZPS.primorial D) B τ R / mI1 (TZPS.primorial D) B τ R) +
        (17 / 20 : ℝ) * η ^ 2 * (mV1 (TZPS.primorial D) B τ R / mI1 (TZPS.primorial D) B τ R))) ≤ δ / 8)
    (j : Fin K) :
    (1 - δ) * (mJ1 (TZPS.primorial D) B τ R) ^ 2 * (mI1 (TZPS.primorial D) B τ R) ^ (K - 1) ≤
      D2_diag R (TZPS.primorial D) j (yMaynard (TZPS.primorial D) B τ R) := by
  set W := TZPS.primorial D
  set S : Finset (Fin K) := Finset.univ.erase j
  have hScard : S.card = K - 1 := by
    rw [Finset.card_erase_of_mem (mem_univ j), Finset.card_univ, Fintype.card_fin]
  set Good := (BoxS' R W S).filter (fun u =>
    Squarefree (∏ i ∈ S, u i) ∧
    ((∏ i ∈ S, u i : ℕ) : ℝ) ≤ (R : ℝ) ^ (1 - τ) ∧
    pfInvSumA (∏ i ∈ S, u i) ≤ δ / 8)
  have hgood_mass : (1 - 3 * δ / 8) * (mI1 W B τ R) ^ S.card ≤ ∑ u ∈ Good, wS' W B τ R S u := by
    set Bad1 := (BoxS' R W S).filter (fun u => ¬ Squarefree (∏ i ∈ S, u i))
    set Bad2 := (BoxS' R W S).filter (fun u => (R : ℝ) ^ (1 - τ) < ((∏ i ∈ S, u i : ℕ) : ℝ))
    set Bad3 := (BoxS' R W S).filter (fun u => δ / 8 < pfInvSumA (∏ i ∈ S, u i))
    have hsplit := Finset.sum_filter_add_sum_filter_not (BoxS' R W S)
      (fun u => Squarefree (∏ i ∈ S, u i) ∧
        ((∏ i ∈ S, u i : ℕ) : ℝ) ≤ (R : ℝ) ^ (1 - τ) ∧
        pfInvSumA (∏ i ∈ S, u i) ≤ δ / 8)
      (fun u => wS' W B τ R S u)
    rw [sum_BoxS'_wS'] at hsplit
    have hsub : (BoxS' R W S).filter (fun u => ¬ (Squarefree (∏ i ∈ S, u i) ∧
        ((∏ i ∈ S, u i : ℕ) : ℝ) ≤ (R : ℝ) ^ (1 - τ) ∧
        pfInvSumA (∏ i ∈ S, u i) ≤ δ / 8)) ⊆ Bad1 ∪ (Bad2 ∪ Bad3) := by
      intro u hu
      obtain ⟨huB, hnot⟩ := mem_filter.mp hu
      simp only [mem_union, Bad1, Bad2, Bad3, mem_filter]
      by_cases h1 : Squarefree (∏ i ∈ S, u i)
      · by_cases h2 : ((∏ i ∈ S, u i : ℕ) : ℝ) ≤ (R : ℝ) ^ (1 - τ)
        · right; right; refine ⟨huB, ?_⟩
          by_contra h3; push Not at h3; exact hnot ⟨h1, h2, h3⟩
        · right; left; exact ⟨huB, lt_of_not_ge h2⟩
      · left; exact ⟨huB, h1⟩
    have hbad_le : (∑ u ∈ (BoxS' R W S).filter (fun u => ¬ (Squarefree (∏ i ∈ S, u i) ∧
          ((∏ i ∈ S, u i : ℕ) : ℝ) ≤ (R : ℝ) ^ (1 - τ) ∧
          pfInvSumA (∏ i ∈ S, u i) ≤ δ / 8)), wS' W B τ R S u) ≤
        (∑ u ∈ Bad1, wS' W B τ R S u) + (∑ u ∈ Bad2, wS' W B τ R S u) + (∑ u ∈ Bad3, wS' W B τ R S u) := by
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun u => wS' W B τ R S u) fun u _ _ => wS'_nonneg B τ S u
      have h2 := sum_union_le_add' Bad1 (Bad2 ∪ Bad3) (fun u => wS' W B τ R S u) (fun u _ => wS'_nonneg B τ S u)
      have h3 := sum_union_le_add' Bad2 Bad3 (fun u => wS' W B τ R S u) (fun u _ => wS'_nonneg B τ S u)
      linarith
    have hb1 := markov_not_sqf' (B := B) (τ := τ) hB hR hD4 hD_sqf S
    have hb2 := chernoff_large_prod hB hτ0 hR hη0 hητ S hI_pos (hScard.symm ▸ hchern)
    have hb3 := markov_large_pfsum' (B := B) (τ := τ) hB hR hD4 hδ0 hD_pf S
    linarith
  have h1R : (1 : ℕ) ∈ CoordSqf R W := mem_CoordSqf_iff.mpr ⟨le_rfl, by omega, squarefree_one, Nat.coprime_one_left W⟩
  have hsub : Good ⊆ (TupleBox K R W).filter (fun u => u j = 1) := by
    intro u hu
    obtain ⟨huB, hsq, hprod_le, _⟩ := mem_filter.mp hu
    have huj : u j = 1 := by
      have hm := Fintype.mem_piFinset.mp huB j
      simp only [S, mem_erase, ne_eq, not_true_eq_false, false_and, ↓reduceIte, mem_singleton] at hm
      exact hm
    have hu_sqbox : u ∈ SqfTupleBox K R W := by
      rw [SqfTupleBox, Fintype.mem_piFinset]; intro i
      have hi := Fintype.mem_piFinset.mp huB i
      by_cases hij : i = j
      · subst hij; rw [huj]; exact h1R
      · have hmem : i ∈ S := mem_erase.mpr ⟨hij, mem_univ i⟩
        simpa [hmem] using hi
    have hprod_eq : (∏ i : Fin K, u i) = ∏ i ∈ S, u i := by
      rw [← Finset.mul_prod_erase Finset.univ u (mem_univ j), huj, one_mul]
    have hR1t : (R : ℝ) ^ (1 - τ) ≤ (R : ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ R by omega)) (by linarith : 1 - τ ≤ 1)
    have hprod_nat : (∏ i : Fin K, u i) ≤ R := by
      rw [hprod_eq]; exact_mod_cast (hprod_le.trans hR1t)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hu_sqbox, hprod_eq.symm ▸ hsq, hprod_nat⟩, huj⟩
  have hY_ge : ∀ u ∈ Good,
      (1 - δ / 8) * mJ1 W B τ R * (∏ i ∈ S, mwt W B τ R (u i)) ≤ Ymarg R W j (yMaynard W B τ R) u := by
    intro u hu
    obtain ⟨huB, hsqQ, hQ_le, hpfQ⟩ := mem_filter.mp hu
    set Q := ∏ i ∈ S, u i
    have hQ_pos : 0 < Q := Finset.prod_pos fun i hi => by
      have hm := Fintype.mem_piFinset.mp huB i
      simp only [hi, ↓reduceIte, mem_CoordSqf_iff] at hm; exact hm.1
    have hY_cop : (∏ i ∈ S, mwt W B τ R (u i)) *
          (∑ rm ∈ (CoordSqf R W).filter (fun rm => Nat.Coprime rm Q), mwt W B τ R rm / (rm.totient : ℝ)) ≤
        Ymarg R W j (yMaynard W B τ R) u := by
      unfold Ymarg; rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun rm hrm => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
          div_nonneg (yMaynard_nonneg hB hR _) (Nat.cast_nonneg _))
      obtain ⟨hrm_c, hcop_rm⟩ := mem_filter.mp hrm
      by_cases hrm_le : (rm : ℝ) ≤ (R : ℝ) ^ τ
      · have hupd_sqbox : Function.update u j rm ∈ SqfTupleBox K R W := by
          rw [SqfTupleBox, Fintype.mem_piFinset]; intro i
          by_cases hij : i = j
          · subst hij; simpa using hrm_c
          · have hiS : i ∈ S := mem_erase.mpr ⟨hij, mem_univ i⟩
            have hi := Fintype.mem_piFinset.mp huB i
            simp only [hiS, ↓reduceIte] at hi; simpa [hij] using hi
        have hupd_prod : (∏ i : Fin K, Function.update u j rm i) = rm * Q := by
          rw [← Finset.mul_prod_erase Finset.univ (Function.update u j rm) (mem_univ j), Function.update_self]
          congr 1; refine Finset.prod_congr rfl fun i hi => by simp [(mem_erase.mp hi).1]
        have hupd_sqf : Squarefree (∏ i : Fin K, Function.update u j rm i) := by
          rw [hupd_prod, Nat.squarefree_mul_iff]
          exact ⟨hcop_rm, (mem_CoordSqf_iff.mp hrm_c).2.2.1, hsqQ⟩
        have hupd_le : (∏ i : Fin K, Function.update u j rm i) ≤ R := by
          rw [hupd_prod]
          have hmulR : ((rm * Q : ℕ) : ℝ) ≤ (R : ℝ) := by
            rw [Nat.cast_mul]
            have h1 := mul_le_mul hrm_le hQ_le (Nat.cast_nonneg Q) (Real.rpow_nonneg (Nat.cast_nonneg R) _)
            rw [← Real.rpow_add (by exact_mod_cast (show 0 < R by omega))] at h1
            have hadd : τ + (1 - τ) = 1 := by ring
            rwa [hadd, Real.rpow_one] at h1
          exact_mod_cast hmulR
        have hupd_tb : Function.update u j rm ∈ TupleBox K R W := mem_filter.mpr ⟨hupd_sqbox, hupd_sqf, hupd_le⟩
        have hy_eq : yMaynard W B τ R (Function.update u j rm) =
            mwt W B τ R rm * ∏ i ∈ S, mwt W B τ R (u i) := by
          unfold yMaynard; simp only [hupd_tb, ↓reduceIte]
          rw [← Finset.mul_prod_erase Finset.univ _ (mem_univ j), Function.update_self]
          congr 1; refine Finset.prod_congr rfl fun i hi => by simp [(mem_erase.mp hi).1]
        rw [hy_eq]; exact le_of_eq (by ring)
      · have hwt0 : mwt W B τ R rm = 0 := mwt_of_neg fun h => hrm_le h.2.1
        rw [hwt0, zero_div, mul_zero]
        exact div_nonneg (yMaynard_nonneg hB hR _) (Nat.cast_nonneg _)
    have hcop_ge : (1 - δ / 8) * mJ1 W B τ R ≤
        ∑ rm ∈ (CoordSqf R W).filter (fun rm => Nat.Coprime rm Q), mwt W B τ R rm / (rm.totient : ℝ) := by
      have hsplit := Finset.sum_filter_add_sum_filter_not (CoordSqf R W) (fun rm => Nat.Coprime rm Q)
        (fun rm => mwt W B τ R rm / (rm.totient : ℝ))
      rw [← mJ1_eq_sum_CoordSqf'] at hsplit
      have hdrop_le : (∑ rm ∈ (CoordSqf R W).filter (fun rm => ¬ Nat.Coprime rm Q), mwt W B τ R rm / (rm.totient : ℝ)) ≤
          (δ / 8) * mJ1 W B τ R := by
        have hpt_nc : ∀ rm ∈ (CoordSqf R W).filter (fun rm => ¬ Nat.Coprime rm Q),
            mwt W B τ R rm / (rm.totient : ℝ) ≤
              ∑ p ∈ Q.primeFactors, if p ∣ rm then mwt W B τ R rm / (rm.totient : ℝ) else 0 := by
          intro rm hrm
          have hnc := (mem_filter.mp hrm).2
          have hg_ne1 : Nat.gcd rm Q ≠ 1 := fun h => hnc (Nat.coprime_iff_gcd_eq_one.mpr h)
          set p := (Nat.gcd rm Q).minFac
          have hp : p.Prime := Nat.minFac_prime hg_ne1
          have hpg : p ∣ Nat.gcd rm Q := Nat.minFac_dvd _
          have hp_mem : p ∈ Q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpg.trans (Nat.gcd_dvd_right _ _), by omega⟩
          have hle := Finset.single_le_sum (f := fun q => if q ∣ rm then mwt W B τ R rm / (rm.totient : ℝ) else 0)
            (fun _ _ => by split_ifs; exact div_nonneg (mwt_nonneg hB hR) (Nat.cast_nonneg _); exact le_rfl) hp_mem
          simpa [hpg.trans (Nat.gcd_dvd_left _ _)] using hle
        refine (Finset.sum_le_sum hpt_nc).trans ?_
        rw [Finset.sum_comm]
        have hper_p : ∀ p ∈ Q.primeFactors,
            (∑ rm ∈ (CoordSqf R W).filter (fun rm => ¬ Nat.Coprime rm Q),
              if p ∣ rm then mwt W B τ R rm / (rm.totient : ℝ) else 0) ≤
            ((1 : ℝ) / ((p : ℝ) - 1)) * mJ1 W B τ R := by
          intro p hp
          rw [← Finset.sum_filter]
          have hsub_p : ((CoordSqf R W).filter (fun rm => ¬ Nat.Coprime rm Q)).filter (fun rm => p ∣ rm) ⊆
              (CoordSqf R W).filter (fun rm => p ∣ rm) :=
            fun rm hrm => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hrm).1).1, (mem_filter.mp hrm).2⟩
          have hle1 := Finset.sum_le_sum_of_subset_of_nonneg hsub_p
            (f := fun rm => mwt W B τ R rm / (rm.totient : ℝ))
            fun _ _ _ => div_nonneg (mwt_nonneg hB hR) (Nat.cast_nonneg _)
          exact hle1.trans (sum_CoordSqf_dvd_prime_mwt_le' hB hR (Nat.prime_of_mem_primeFactors hp))
        refine (Finset.sum_le_sum hper_p).trans ?_
        rw [← Finset.sum_mul]
        have hJ_nn : 0 ≤ mJ1 W B τ R := Finset.sum_nonneg fun _ _ => div_nonneg (mwt_nonneg hB hR) (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_right hpfQ hJ_nn
      linarith
    have hprod_nn : 0 ≤ ∏ i ∈ S, mwt W B τ R (u i) := Finset.prod_nonneg fun _ _ => mwt_nonneg hB hR
    have hm := mul_le_mul_of_nonneg_left hcop_ge hprod_nn
    linarith [hY_cop, hm]
  unfold D2_diag
  have hJ_nn : 0 ≤ mJ1 W B τ R := Finset.sum_nonneg fun _ _ => div_nonneg (mwt_nonneg hB hR) (Nat.cast_nonneg _)
  have h1 : (∑ u ∈ Good, (1 - δ / 8) ^ 2 * (mJ1 W B τ R) ^ 2 * wS' W B τ R S u) ≤
      ∑ u ∈ Good, (Ymarg R W j (yMaynard W B τ R) u) ^ 2 / (∏ i : Fin K, ((u i).totient : ℝ)) := by
    refine Finset.sum_le_sum fun u hu => ?_
    have hprod_nn : 0 ≤ ∏ i ∈ S, mwt W B τ R (u i) := Finset.prod_nonneg fun _ _ => mwt_nonneg hB hR
    have hsq := pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by linarith) hJ_nn) hprod_nn) (hY_ge u hu) 2
    have huj : u j = 1 := (mem_filter.mp (hsub hu)).2
    have hphi_eq : (∏ i : Fin K, ((u i).totient : ℝ)) = ∏ i ∈ S, ((u i).totient : ℝ) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun i => ((u i).totient : ℝ)) (mem_univ j), huj, Nat.totient_one, Nat.cast_one, one_mul]
    rw [hphi_eq]
    have hdiv := div_le_div_of_nonneg_right hsq
      (Finset.prod_nonneg (s := S) (f := fun i : Fin K => ((u i).totient : ℝ)) fun _ _ => Nat.cast_nonneg _)
    refine le_trans ?_ hdiv
    unfold wS'; rw [Finset.prod_div_distrib, Finset.prod_pow]; exact le_of_eq (by ring)
  have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun u : Fin K → ℕ => (Ymarg R W j (yMaynard W B τ R) u) ^ 2 / (∏ i : Fin K, ((u i).totient : ℝ)))
    fun _ _ _ => div_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
  rw [← Finset.mul_sum] at h1
  have h3 := mul_le_mul_of_nonneg_left hgood_mass (mul_nonneg (sq_nonneg (1 - δ / 8)) (sq_nonneg (mJ1 W B τ R)))
  rw [hScard] at h3
  have hcoef : 1 - δ ≤ (1 - δ / 8) ^ 2 * (1 - 3 * δ / 8) := by nlinarith
  have hprod_nn : 0 ≤ (mJ1 W B τ R) ^ 2 * (mI1 W B τ R) ^ (K - 1) :=
    mul_nonneg (sq_nonneg _) (pow_nonneg hI_pos.le _)
  have h4 := mul_le_mul_of_nonneg_right hcoef hprod_nn
  have hre1 : (1 - δ) * mJ1 W B τ R ^ 2 * mI1 W B τ R ^ (K - 1) =
      (1 - δ) * (mJ1 W B τ R ^ 2 * mI1 W B τ R ^ (K - 1)) := by ring
  have hre2 : (1 - δ / 8) ^ 2 * mJ1 W B τ R ^ 2 * ((1 - 3 * δ / 8) * mI1 W B τ R ^ (K - 1)) =
      (1 - δ / 8) ^ 2 * (1 - 3 * δ / 8) * (mJ1 W B τ R ^ 2 * mI1 W B τ R ^ (K - 1)) := by ring
  linarith [h1, h2, h3, h4, hre1, hre2]

/-! ### Concrete Akeno sieve parameters and density `akenoKappa` -/

noncomputable def akenoB : ℝ := 15600

noncomputable def akenoTau : ℝ := (Real.exp 5 - 1) / 15600

noncomputable def akenoEps : ℝ := 1 / 200

noncomputable def akenoDelta : ℝ := 1 / 16

noncomputable def akenoAlpha : ℝ := 246 / 1000

noncomputable def akenoGamma : ℝ := 8 / 1000

noncomputable def akenoY (W R : ℕ) : (Fin akenoK → ℕ) → ℝ :=
  yMaynard W akenoB akenoTau R

noncomputable def akenoLam (W R : ℕ) : (Fin akenoK → ℕ) → ℝ :=
  lambdaOfY akenoK R W (akenoY W R)

/-- Main Maynard density per residue class `v ∈ VSet D`:
`(1 / φ(W)) ∑_j Q2^(j) - (log(3M) / W) Q1`. -/
noncomputable def akenoKappa (W R M : ℕ) : ℝ :=
  (1 / (W.totient : ℝ)) * (∑ j : Fin akenoK, Q2 R W j (akenoLam W R)) -
    (Real.log (3 * (M : ℝ)) / (W : ℝ)) * Q1 akenoK R W (akenoLam W R)

lemma exp_five_bounds : (148 : ℝ) ≤ Real.exp 5 ∧ Real.exp 5 ≤ 149 := by
  have he5 : Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
  rw [he5]
  have hlo : (2.718 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hhi : Real.exp 1 ≤ 2.719 := by linarith [Real.exp_one_lt_d9]
  constructor
  · have h1 := pow_le_pow_left₀ (by norm_num) hlo 5
    linarith [show (148 : ℝ) ≤ (2.718 : ℝ) ^ 5 by norm_num]
  · have h1 := pow_le_pow_left₀ (Real.exp_pos 1).le hhi 5
    linarith [show (2.719 : ℝ) ^ 5 ≤ 149 by norm_num]

lemma akenoTau_bounds : (147 / 15600 : ℝ) ≤ akenoTau ∧ akenoTau ≤ 148 / 15600 := by
  unfold akenoTau
  obtain ⟨hlo, hhi⟩ := exp_five_bounds
  constructor <;> linarith

lemma akenoTau_pos : 0 < akenoTau := by linarith [akenoTau_bounds.1]

lemma akenoTau_le_one : akenoTau ≤ 1 := by linarith [akenoTau_bounds.2]

lemma akenoB_pos : 0 < akenoB := by unfold akenoB; norm_num

set_option maxHeartbeats 800000 in
/-- Auxiliary parameter verification parameterized by a general `K : ℕ` with `hK : K = 3000`,
so large concrete powers are not expanded during typechecking. -/
private lemma akeno_sieve_density_bounds_aux (K : ℕ) (hK : K = 3000) {D : ℕ}
    (hD_eps : Nat.ceil (64 / akenoEps) * 2 ^ (4 * K * K) ≤ D)
    (hD_del : Nat.ceil (256 / akenoDelta ^ 2) * (K * K + 1) ≤ D) :
    ∃ M0 : ℕ, 1000 ≤ M0 ∧
      ∀ M : ℕ, M0 ≤ M →
        let W := TZPS.primorial D
        let R := Nat.floor ((M : ℝ) ^ akenoAlpha)
        let I := mI1 W akenoB akenoTau R
        let J := mJ1 W akenoB akenoTau R
        let lam := lambdaOfY K R W (yMaynard W akenoB akenoTau R)
        let kap := (1 / (W.totient : ℝ)) * (∑ j : Fin K, Q2 R W j lam) -
          (Real.log (3 * (M : ℝ)) / (W : ℝ)) * Q1 K R W lam
        2 ≤ R ∧ R < M ∧
        ((W.totient : ℝ) / (W : ℝ)) * Real.log (R : ℝ) / (2 * akenoB) ≤ I ∧
        I ≤ 2 * ((W.totient : ℝ) / (W : ℝ)) * Real.log (R : ℝ) / akenoB ∧
        J ≤ 6 * ((W.totient : ℝ) / (W : ℝ)) * Real.log (R : ℝ) / akenoB ∧
        0 < I ∧
        Q1 K R W lam ≤ (1 + akenoEps) * I ^ K ∧
        (1 / 20 : ℝ) * (Real.log (3 * (M : ℝ)) / (W : ℝ)) * I ^ K ≤ kap := by
  have hK_pos : 1 ≤ K := by omega
  have hKR : (K : ℝ) = 3000 := by rw [hK]; norm_num
  set W := TZPS.primorial D
  have hW_pos : 1 ≤ W := TZPS.primorial_pos D
  have hW_posR : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW_pos
  have hphiW_posR : (0 : ℝ) < (W.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hW_pos
  set cW : ℝ := (W.totient : ℝ) / (W : ℝ)
  have hcW_pos : 0 < cW := div_pos hphiW_posR hW_posR
  have hBτ_eq : akenoB * akenoTau = Real.exp 5 - 1 := by
    unfold akenoB akenoTau; ring
  have h1Bτ_eq : 1 + akenoB * akenoTau = Real.exp 5 := by linarith
  have hBτ_ge1 : 1 ≤ akenoB * akenoTau := by linarith [exp_five_bounds.1]
  have hε0 : 0 < akenoEps := by unfold akenoEps; norm_num
  have hε1 : akenoEps ≤ 1 / 4 := by unfold akenoEps; norm_num
  have hδ0 : 0 < akenoDelta := by unfold akenoDelta; norm_num
  have hδ1 : akenoDelta ≤ 1 / 4 := by unfold akenoDelta; norm_num
  have hD4 : 4 ≤ D := by
    have h1 : 1 ≤ 2 ^ (4 * K * K) := Nat.one_le_two_pow
    have h2 : 4 ≤ Nat.ceil (64 / akenoEps) := by
      have : (4 : ℝ) ≤ 64 / akenoEps := by unfold akenoEps; norm_num
      exact_mod_cast (this.trans (Nat.le_ceil _))
    have h3 : 4 * 1 ≤ Nat.ceil (64 / akenoEps) * 2 ^ (4 * K * K) := Nat.mul_le_mul h2 h1
    exact le_trans (by norm_num) (le_trans h3 hD_eps)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hD4_Q1 : Nat.ceil (4 / akenoEps) * 2 ^ (4 * K * K) ≤ D := by
    have hc : Nat.ceil (4 / akenoEps) ≤ Nat.ceil (64 / akenoEps) :=
      Nat.ceil_mono (div_le_div_of_nonneg_right (by norm_num) hε0.le)
    exact (Nat.mul_le_mul_right _ hc).trans hD_eps
  have hD_sqf : ((K * K : ℕ) : ℝ) * (2 / (D : ℝ)) ≤ akenoDelta / 8 := by
    have hDR : (256 / akenoDelta ^ 2) * ((K * K : ℕ) : ℝ) ≤ (D : ℝ) := by
      have h1 : ((Nat.ceil (256 / akenoDelta ^ 2) : ℕ) : ℝ) * (((K * K + 1 : ℕ) : ℝ)) ≤ (D : ℝ) := by
        exact_mod_cast hD_del
      have h2 : ((K * K : ℕ) : ℝ) ≤ ((K * K + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_succ (K * K)
      exact (mul_le_mul (Nat.le_ceil _) h2 (Nat.cast_nonneg _) (by positivity)).trans h1
    have hcan : akenoDelta ^ 2 * ((256 / akenoDelta ^ 2) * ((K * K : ℕ) : ℝ)) =
        256 * ((K * K : ℕ) : ℝ) := by field_simp [hδ0.ne']
    have hm1 := mul_le_mul_of_nonneg_left hDR (sq_nonneg akenoDelta)
    rw [hcan] at hm1
    rw [mul_div_assoc', div_le_div_iff₀ hD_pos (by norm_num)]
    have hdel16 : akenoDelta = 1 / 16 := rfl
    rw [hdel16] at hm1 ⊢; linarith
  have hD_pf : (K : ℝ) * (2 / (D : ℝ)) ≤ (akenoDelta / 8) * (akenoDelta / 8) := by
    have hDR : (256 / akenoDelta ^ 2) * (K : ℝ) ≤ (D : ℝ) := by
      have h1 : ((Nat.ceil (256 / akenoDelta ^ 2) : ℕ) : ℝ) * (((K * K + 1 : ℕ) : ℝ)) ≤ (D : ℝ) := by
        exact_mod_cast hD_del
      have h2 : (K : ℝ) ≤ ((K * K + 1 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.le_mul_self K).trans (Nat.le_succ _)
      exact (mul_le_mul (Nat.le_ceil _) h2 (Nat.cast_nonneg _) (by positivity)).trans h1
    have hcan : akenoDelta ^ 2 * ((256 / akenoDelta ^ 2) * (K : ℝ)) = 256 * (K : ℝ) := by
      field_simp [hδ0.ne']
    have hm1 := mul_le_mul_of_nonneg_left hDR (sq_nonneg akenoDelta)
    rw [hcan] at hm1
    rw [mul_div_assoc', show (akenoDelta / 8) * (akenoDelta / 8) = akenoDelta ^ 2 / 64 by ring,
        div_le_div_iff₀ hD_pos (by norm_num)]
    linarith
  obtain ⟨R0, _, hR0_bds⟩ := exists_R0_sharp_wt_bounds hW_pos akenoB_pos akenoTau_pos akenoTau_le_one hBτ_ge1 hε0 hε1
  have hα_pos : 0 < akenoAlpha := by unfold akenoAlpha; norm_num
  have hα_lt1 : akenoAlpha < 1 := by unfold akenoAlpha; norm_num
  obtain ⟨M_thr, hM_thr⟩ := exists_nat_gt (max ((max (R0 : ℝ) 100) ^ (1 / akenoAlpha)) (Real.exp 2000))
  refine ⟨max M_thr 1000, le_max_right _ _, fun M hM => ?_⟩
  have hM1000 : 1000 ≤ M := le_trans (le_max_right _ _) hM
  have hM_thr_le : M_thr ≤ M := le_trans (le_max_left _ _) hM
  have hM_posR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  set R := Nat.floor ((M : ℝ) ^ akenoAlpha)
  have hMα_gt : max (R0 : ℝ) 100 < (M : ℝ) ^ akenoAlpha := by
    have h1 : (max (R0 : ℝ) 100) ^ (1 / akenoAlpha) < (M : ℝ) :=
      lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hM_thr (by exact_mod_cast hM_thr_le))
    have h2 := Real.rpow_lt_rpow (by positivity) h1 hα_pos
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα_pos.ne', Real.rpow_one] at h2
    exact h2
  have hR_ge_R0 : R0 ≤ R := Nat.le_floor ((le_max_left _ _).trans hMα_gt.le)
  have hR100 : 100 ≤ R := Nat.le_floor ((le_max_right _ _).trans hMα_gt.le)
  have hR2 : 2 ≤ R := by omega
  have hR_le_Mα : (R : ℝ) ≤ (M : ℝ) ^ akenoAlpha := Nat.floor_le (by positivity)
  have hRM : R < M := by
    have h1 : (M : ℝ) ^ akenoAlpha < (M : ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (show 1 < M by omega)) hα_lt1
    exact_mod_cast (lt_of_le_of_lt hR_le_Mα h1)
  have hlogM_big : (2000 : ℝ) ≤ Real.log (M : ℝ) := by
    have h1 : Real.exp 2000 < (M : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hM_thr (by exact_mod_cast hM_thr_le))
    exact ((Real.lt_log_iff_exp_lt hM_posR).mpr h1).le
  set L : ℝ := Real.log (R : ℝ)
  have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  have hlog3M_pos : 0 < Real.log (3 * (M : ℝ)) := by
    have hM1000R : (1000 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1000
    exact Real.log_pos (by linarith)
  have hL_ratio : (245 / 1000 : ℝ) * Real.log (3 * (M : ℝ)) ≤ L := by
    have hR_half : (M : ℝ) ^ akenoAlpha / 2 ≤ (R : ℝ) := by
      have h1 : (M : ℝ) ^ akenoAlpha - 1 < (R : ℝ) := Nat.sub_one_lt_floor _
      have h2 : (100 : ℝ) < (M : ℝ) ^ akenoAlpha := lt_of_le_of_lt (le_max_right _ _) hMα_gt
      linarith
    have hL_lo := Real.log_le_log (by positivity) hR_half
    rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hM_posR] at hL_lo
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlog3 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hlog3M : Real.log (3 * (M : ℝ)) = Real.log 3 + Real.log (M : ℝ) :=
      Real.log_mul (by norm_num) hM_posR.ne'
    rw [hlog3M]; unfold akenoAlpha at hL_lo; linarith
  obtain ⟨hI_lo, hI_hi, hJ_lo, hJ_hi, hV_hi⟩ := hR0_bds R hR_ge_R0
  rw [h1Bτ_eq] at hI_lo hI_hi hJ_lo hJ_hi
  rw [Real.log_exp] at hJ_lo hJ_hi
  set I := mI1 W akenoB akenoTau R
  set J := mJ1 W akenoB akenoTau R
  have he5_lo : (148 : ℝ) ≤ Real.exp 5 := exp_five_bounds.1
  have he5_hi : Real.exp 5 ≤ 149 := exp_five_bounds.2
  have hZ_lo : (147 / 148 : ℝ) ≤ 1 - 1 / Real.exp 5 := by
    have h1 : 1 / Real.exp 5 ≤ 1 / 148 := one_div_le_one_div_of_le (by norm_num) he5_lo
    linarith
  have hZ_hi : 1 - 1 / Real.exp 5 ≤ 1 := by
    have : 0 < 1 / Real.exp 5 := by positivity
    linarith
  have hI_lo2 : cW * L / (2 * akenoB) ≤ I := by
    have h1 : (1 / 2 : ℝ) ≤ (1 - akenoEps) * (1 - 1 / Real.exp 5) := by
      unfold akenoEps; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg (mul_nonneg hcW_pos.le hL_pos.le) akenoB_pos.le)
    have hre1 : cW * L / akenoB * (1 / 2) = cW * L / (2 * akenoB) := by ring
    have hre2 : cW * L / akenoB * ((1 - akenoEps) * (1 - 1 / Real.exp 5)) =
        (1 - akenoEps) * cW * L * (1 - 1 / Real.exp 5) / akenoB := by ring
    linarith
  have hI_pos : 0 < I := lt_of_lt_of_le (by have := akenoB_pos; positivity) hI_lo2
  have hI_hi2 : I ≤ 2 * cW * L / akenoB := by
    have h1 : (1 + akenoEps) * (1 - 1 / Real.exp 5) ≤ 2 := by unfold akenoEps; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg (mul_nonneg hcW_pos.le hL_pos.le) akenoB_pos.le)
    have hre1 : cW * L / akenoB * ((1 + akenoEps) * (1 - 1 / Real.exp 5)) =
        (1 + akenoEps) * cW * L * (1 - 1 / Real.exp 5) / akenoB := by ring
    have hre2 : cW * L / akenoB * 2 = 2 * cW * L / akenoB := by ring
    linarith
  have hJ_hi2 : J ≤ 6 * cW * L / akenoB := by
    have h1 : (1 + akenoEps) * 5 ≤ 6 := by unfold akenoEps; norm_num
    have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg (mul_nonneg hcW_pos.le hL_pos.le) akenoB_pos.le)
    have hre1 : cW * L / akenoB * ((1 + akenoEps) * 5) = (1 + akenoEps) * cW * L * 5 / akenoB := by ring
    have hre2 : cW * L / akenoB * 6 = 6 * cW * L / akenoB := by ring
    linarith
  -- Verify Chernoff condition with η = 1 / (2 * akenoTau)
  set η : ℝ := 1 / (2 * akenoTau)
  have hη0 : 0 < η := by dsimp only [η]; have := akenoTau_pos; positivity
  have hητ : η * akenoTau ≤ 1 / 2 := by
    dsimp only [η]; rw [one_div_mul_eq_div, div_le_iff₀ (by linarith [akenoTau_pos])]; ring_nf; linarith
  have hI_lo_num : (199 / 200 : ℝ) * (147 / 148 : ℝ) * (cW * L / akenoB) ≤ I := by
    have h1 : (199 / 200 : ℝ) * (147 / 148 : ℝ) ≤ (1 - akenoEps) * (1 - 1 / Real.exp 5) := by
      unfold akenoEps; linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (div_nonneg (mul_nonneg hcW_pos.le hL_pos.le) akenoB_pos.le)
    have hre : (1 - akenoEps) * (1 - 1 / Real.exp 5) * (cW * L / akenoB) =
        (1 - akenoEps) * cW * L * (1 - 1 / Real.exp 5) / akenoB := by ring
    linarith
  have hJI_hi : J / I ≤ (201 / 199 : ℝ) * 5 * (148 / 147 : ℝ) := by
    rw [div_le_iff₀ hI_pos]
    have h1 : (1 + akenoEps) * 5 ≤ (201 / 199 : ℝ) * 5 * (148 / 147 : ℝ) * ((199 / 200 : ℝ) * (147 / 148 : ℝ)) := by
      unfold akenoEps; norm_num
    have h2 := mul_le_mul_of_nonneg_right h1 (div_nonneg (mul_nonneg hcW_pos.le hL_pos.le) akenoB_pos.le)
    have h3 := mul_le_mul_of_nonneg_left hI_lo_num (by norm_num : (0 : ℝ) ≤ (201 / 199 : ℝ) * 5 * (148 / 147 : ℝ))
    have hre1 : (1 + akenoEps) * 5 * (cW * L / akenoB) = (1 + akenoEps) * cW * L * 5 / akenoB := by ring
    linarith
  have hMI_hi : mM1 W akenoB akenoTau R / I ≤ ((201 / 199 : ℝ) * 5 * (148 / 147 : ℝ) - 1) / akenoB := by
    rw [mM1_eq akenoB_pos hR2]
    have heq : (J - I) / akenoB / I = (J / I - 1) / akenoB := by field_simp [akenoB_pos.ne', hI_pos.ne']
    rw [heq]
    exact div_le_div_of_nonneg_right (by linarith) akenoB_pos.le
  have hVI_hi : mV1 W akenoB akenoTau R / I ≤ (201 / 199 : ℝ) * (148 / 147 : ℝ) * (akenoTau / akenoB) := by
    rw [div_le_iff₀ hI_pos]
    have h1 : (1 + akenoEps) ≤ (201 / 199 : ℝ) * (148 / 147 : ℝ) * ((199 / 200 : ℝ) * (147 / 148 : ℝ)) := by
      unfold akenoEps; norm_num
    have h2 := mul_le_mul_of_nonneg_right h1 (div_nonneg (mul_nonneg (mul_nonneg hcW_pos.le hL_pos.le) akenoTau_pos.le) (sq_nonneg akenoB))
    have h3 := mul_le_mul_of_nonneg_left hI_lo_num (by have := akenoTau_pos; have := akenoB_pos; positivity : (0 : ℝ) ≤ (201 / 199 : ℝ) * (148 / 147 : ℝ) * (akenoTau / akenoB))
    have hre1 : (1 + akenoEps) * (cW * L * akenoTau / akenoB ^ 2) = (1 + akenoEps) * cW * L * akenoTau / akenoB ^ 2 := by ring
    have hre2 : (201 / 199 : ℝ) * (148 / 147 : ℝ) * ((199 / 200 : ℝ) * (147 / 148 : ℝ)) * (cW * L * akenoTau / akenoB ^ 2) =
        (201 / 199 : ℝ) * (148 / 147 : ℝ) * (akenoTau / akenoB) * ((199 / 200 : ℝ) * (147 / 148 : ℝ) * (cW * L / akenoB)) := by ring
    linarith
  have hchern : Real.exp (-(η * (1 - akenoTau)) +
        ((K - 1 : ℕ) : ℝ) * (η * (mM1 W akenoB akenoTau R / I) +
          (17 / 20 : ℝ) * η ^ 2 * (mV1 W akenoB akenoTau R / I))) ≤ akenoDelta / 8 := by
    have hη_lo : (15600 / (2 * 148) : ℝ) ≤ η := by
      dsimp only [η]; rw [le_div_iff₀ (by linarith [akenoTau_pos])]
      have := akenoTau_bounds.2; linarith
    have hη_hi : η ≤ 15600 / (2 * 147) := by
      dsimp only [η]; rw [div_le_iff₀ (by linarith [akenoTau_pos])]
      have := akenoTau_bounds.1; linarith
    have ht1 : -(η * (1 - akenoTau)) ≤ -(15600 / (2 * 148 : ℝ)) + 1 / 2 := by
      have heq : -(η * (1 - akenoTau)) = -η + 1 / 2 := by
        dsimp only [η]; field_simp [akenoTau_pos.ne']; ring
      linarith
    have hK1_le : ((K - 1 : ℕ) : ℝ) ≤ 3000 := by rw [hK]; norm_num
    have hK1_nn : (0 : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have ht2 : η * (mM1 W akenoB akenoTau R / I) ≤
        (15600 / (2 * 147 : ℝ)) * (((201 / 199 : ℝ) * 5 * (148 / 147 : ℝ) - 1) / 15600) := by
      have hM_nn : 0 ≤ mM1 W akenoB akenoTau R / I := by
        refine div_nonneg ?_ hI_pos.le
        unfold mM1; refine Finset.sum_nonneg fun d hd => ?_
        have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (mem_Icc.mp hd).1)
        positivity
      exact mul_le_mul hη_hi (by unfold akenoB at hMI_hi; exact hMI_hi) hM_nn (by norm_num)
    have ht3 : η ^ 2 * (mV1 W akenoB akenoTau R / I) ≤ (1 / 4 : ℝ) * ((201 / 199 : ℝ) * (148 / 147 : ℝ)) / 147 := by
      have h1 := mul_le_mul_of_nonneg_left hVI_hi (sq_nonneg η)
      have hre : η ^ 2 * ((201 / 199 : ℝ) * (148 / 147 : ℝ) * (akenoTau / akenoB)) =
          (1 / 4 : ℝ) * ((201 / 199 : ℝ) * (148 / 147 : ℝ)) / (akenoB * akenoTau) := by
        dsimp only [η]; field_simp [akenoTau_pos.ne', akenoB_pos.ne']; ring
      rw [hre, hBτ_eq] at h1
      refine h1.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
    have hinner_nn : 0 ≤ η * (mM1 W akenoB akenoTau R / I) + (17 / 20 : ℝ) * η ^ 2 * (mV1 W akenoB akenoTau R / I) := by
      have hM_nn : 0 ≤ mM1 W akenoB akenoTau R / I := by
        refine div_nonneg ?_ hI_pos.le
        unfold mM1; refine Finset.sum_nonneg fun d hd => ?_
        have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (mem_Icc.mp hd).1)
        positivity
      have hV_nn : 0 ≤ mV1 W akenoB akenoTau R / I := by
        refine div_nonneg ?_ hI_pos.le
        unfold mV1; refine Finset.sum_nonneg fun _ _ => div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Nat.cast_nonneg _)
      positivity
    have hsum_inner : η * (mM1 W akenoB akenoTau R / I) + (17 / 20 : ℝ) * η ^ 2 * (mV1 W akenoB akenoTau R / I) ≤
        (15600 / (2 * 147 : ℝ)) * (((201 / 199 : ℝ) * 5 * (148 / 147 : ℝ) - 1) / 15600) +
          (17 / 20 : ℝ) * ((1 / 4 : ℝ) * ((201 / 199 : ℝ) * (148 / 147 : ℝ)) / 147) := by
      have hre : (17 / 20 : ℝ) * η ^ 2 * (mV1 W akenoB akenoTau R / I) =
          (17 / 20 : ℝ) * (η ^ 2 * (mV1 W akenoB akenoTau R / I)) := by ring
      rw [hre]; linarith
    have hexp_arg : -(η * (1 - akenoTau)) +
        ((K - 1 : ℕ) : ℝ) * (η * (mM1 W akenoB akenoTau R / I) + (17 / 20 : ℝ) * η ^ 2 * (mV1 W akenoB akenoTau R / I)) ≤ -5 := by
      have hm := mul_le_mul hK1_le hsum_inner hinner_nn (by norm_num)
      linarith
    have hexp_le : Real.exp (-5 : ℝ) ≤ akenoDelta / 8 := by
      rw [Real.exp_neg, ← one_div]
      have h1 : 1 / Real.exp 5 ≤ 1 / 148 := one_div_le_one_div_of_le (by norm_num) he5_lo
      unfold akenoDelta; linarith
    exact (Real.exp_le_exp.mpr hexp_arg).trans hexp_le
  set y := yMaynard W akenoB akenoTau R (K := K)
  set lam := lambdaOfY K R W y
  have hy_supp : ∀ r, r ∉ TupleBox K R W → y r = 0 := fun _ hr => yMaynard_supp hr
  have hy_nn : ∀ r, 0 ≤ y r := fun r => yMaynard_nonneg akenoB_pos.le hR2 r
  have hy_dec : ∀ r c : Fin K → ℕ, (∀ i, 1 ≤ c i) → y (fun i => r i * c i) ≤ y r :=
    fun r c hc => yMaynard_dec akenoB_pos.le hR2 r c hc
  set IK : ℝ := I ^ K
  set IK1 : ℝ := I ^ (K - 1)
  have hIK_eq : IK = IK1 * I := by
    dsimp only [IK, IK1]
    have h1 : K = (K - 1) + 1 := (Nat.sub_add_cancel hK_pos).symm
    conv_lhs => rw [h1, pow_succ]
  have hIK1_nn : 0 ≤ IK1 := pow_nonneg hI_pos.le _
  have hQ1_hi : Q1 K R W lam ≤ (1 + akenoEps) * IK := by
    have h1 := Q1_upper_eps (K := K) (M := R) (D := D) (ε := akenoEps) (by omega : 1 ≤ R) hε0 hε1 hD4_Q1
      y (fun r hr => hy_supp r (fun htb => hr (mem_filter.mp htb).1)) hy_nn hy_dec
    have h2 := D_sqf_yMaynard_le (K := K) (R := R) (W := W) (B := akenoB) (τ := akenoTau) akenoB_pos.le hR2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith))
  have hQ2_lo : ∀ j : Fin K,
      (1 - akenoEps) * (1 - akenoDelta) * J ^ 2 * IK1 ≤ Q2 R W j lam := fun j => by
    have h1 := Q2_lower_eps (K := K) (R := R) (D := D) (ε := akenoEps) (by omega : 1 ≤ R) hε0 hε1 hD_eps
      j y hy_supp hy_nn hy_dec
    have h2 := D2_diag_yMaynard_lower_chernoff (K := K) (R := R) (D := D) (B := akenoB) (τ := akenoTau)
      (η := η) (δ := akenoDelta) akenoB_pos.le akenoTau_pos akenoTau_le_one hR2 hD4 hη0 hητ hδ0 hδ1
      hD_sqf hD_pf hI_pos hchern j
    have hm := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 - akenoEps)
    have hre : (1 - akenoEps) * ((1 - akenoDelta) * J ^ 2 * IK1) =
        (1 - akenoEps) * (1 - akenoDelta) * J ^ 2 * IK1 := by ring
    exact hre ▸ hm.trans h1
  have hsum_Q2 : (K : ℝ) * ((1 - akenoEps) * (1 - akenoDelta) * J ^ 2 * IK1) ≤
      ∑ j : Fin K, Q2 R W j lam := by
    have h := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hQ2_lo j
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    exact h
  have hkappa : (1 / 20 : ℝ) * (Real.log (3 * (M : ℝ)) / (W : ℝ)) * IK ≤
      (1 / (W.totient : ℝ)) * (∑ j : Fin K, Q2 R W j lam) -
        (Real.log (3 * (M : ℝ)) / (W : ℝ)) * Q1 K R W lam := by
    have hQ1_term : (Real.log (3 * (M : ℝ)) / (W : ℝ)) * Q1 K R W lam ≤
        (1 + akenoEps) * (Real.log (3 * (M : ℝ)) / (W : ℝ)) * IK := by
      have hm := mul_le_mul_of_nonneg_left hQ1_hi (div_nonneg hlog3M_pos.le hW_posR.le)
      linarith only [hm, show (Real.log (3 * (M : ℝ)) / (W : ℝ)) * ((1 + akenoEps) * IK) =
        (1 + akenoEps) * (Real.log (3 * (M : ℝ)) / (W : ℝ)) * IK by ring]
    have hQ2_term : (1 + akenoEps + 1 / 20 : ℝ) * (Real.log (3 * (M : ℝ)) / (W : ℝ)) * IK ≤
        (1 / (W.totient : ℝ)) * (∑ j : Fin K, Q2 R W j lam) := by
      have h1me_nn : 0 ≤ 1 - akenoEps := by linarith only [hε1]
      have hJ2_lo : ((1 - akenoEps) * cW * L * 5 / akenoB) ^ 2 ≤ J ^ 2 :=
        pow_le_pow_left₀ (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h1me_nn hcW_pos.le) hL_pos.le) (by norm_num)) akenoB_pos.le) hJ_lo 2
      have hI_hi' : I ≤ (1 + akenoEps) * cW * L / akenoB := by
        have h1pe_nn : 0 ≤ 1 + akenoEps := by linarith only [hε0]
        have h1 := mul_le_mul_of_nonneg_left hZ_hi (mul_nonneg (mul_nonneg h1pe_nn hcW_pos.le) hL_pos.le)
        exact hI_hi.trans (div_le_div_of_nonneg_right (by linarith only [h1]) akenoB_pos.le)
      have hcore : (1 + akenoEps + 1 / 20 : ℝ) * (Real.log (3 * (M : ℝ)) / (W : ℝ)) * I ≤
          (1 / (W.totient : ℝ)) * ((K : ℝ) * ((1 - akenoEps) * (1 - akenoDelta) * J ^ 2)) := by
        have h1pe20_nn : (0 : ℝ) ≤ 1 + akenoEps + 1 / 20 := by linarith only [hε0]
        have hstep1 : (1 + akenoEps + 1 / 20 : ℝ) * (Real.log (3 * (M : ℝ)) / (W : ℝ)) * I ≤
            (1 + akenoEps + 1 / 20 : ℝ) * (Real.log (3 * (M : ℝ)) / (W : ℝ)) * ((1 + akenoEps) * cW * L / akenoB) :=
          mul_le_mul_of_nonneg_left hI_hi' (mul_nonneg h1pe20_nn (div_nonneg hlog3M_pos.le hW_posR.le))
        have hstep2 : (1 / (W.totient : ℝ)) * ((K : ℝ) * ((1 - akenoEps) * (1 - akenoDelta) * (((1 - akenoEps) * cW * L * 5 / akenoB) ^ 2))) ≤
            (1 / (W.totient : ℝ)) * ((K : ℝ) * ((1 - akenoEps) * (1 - akenoDelta) * J ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJ2_lo (mul_nonneg h1me_nn (by linarith only [hδ1]))) (Nat.cast_nonneg _)) (div_nonneg zero_le_one hphiW_posR.le)
        have hstep_mid : (1 + akenoEps + 1 / 20 : ℝ) * (Real.log (3 * (M : ℝ)) / (W : ℝ)) * ((1 + akenoEps) * cW * L / akenoB) ≤
            (1 / (W.totient : ℝ)) * ((K : ℝ) * ((1 - akenoEps) * (1 - akenoDelta) * (((1 - akenoEps) * cW * L * 5 / akenoB) ^ 2))) := by
          have hlhs_eq : (1 + akenoEps + 1 / 20 : ℝ) * (Real.log (3 * (M : ℝ)) / (W : ℝ)) * ((1 + akenoEps) * cW * L / akenoB) =
              ((1 + akenoEps + 1 / 20 : ℝ) * (1 + akenoEps) / akenoB) * (cW / (W : ℝ) * L * Real.log (3 * (M : ℝ))) := by ring
          have hrhs_eq : (1 / (W.totient : ℝ)) * ((K : ℝ) * ((1 - akenoEps) * (1 - akenoDelta) * (((1 - akenoEps) * cW * L * 5 / akenoB) ^ 2))) =
              ((K : ℝ) * (1 - akenoEps) ^ 3 * (1 - akenoDelta) * 25 / akenoB ^ 2) * (cW / (W : ℝ) * L * L) := by
            dsimp only [cW]; field_simp [hW_posR.ne', hphiW_posR.ne', akenoB_pos.ne']; ring
          rw [hlhs_eq, hrhs_eq]
          have hnum : ((1 + akenoEps + 1 / 20 : ℝ) * (1 + akenoEps) / akenoB) ≤
              ((K : ℝ) * (1 - akenoEps) ^ 3 * (1 - akenoDelta) * 25 / akenoB ^ 2) * (245 / 1000 : ℝ) := by
            rw [hKR]; unfold akenoB akenoEps akenoDelta; norm_num
          have hfac_nn : 0 ≤ cW / (W : ℝ) * L := mul_nonneg (div_nonneg hcW_pos.le hW_posR.le) hL_pos.le
          have hL_mul : cW / (W : ℝ) * L * ((245 / 1000 : ℝ) * Real.log (3 * (M : ℝ))) ≤ cW / (W : ℝ) * L * L :=
            mul_le_mul_of_nonneg_left hL_ratio hfac_nn
          have h1 := mul_le_mul_of_nonneg_right hnum (mul_nonneg hfac_nn hlog3M_pos.le)
          have hcoef_nn : 0 ≤ (K : ℝ) * (1 - akenoEps) ^ 3 * (1 - akenoDelta) * 25 / akenoB ^ 2 := by
            refine div_nonneg ?_ (sq_nonneg _)
            exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h1me_nn 3)) (by linarith only [hδ1])) (by norm_num)
          have h2 := mul_le_mul_of_nonneg_left hL_mul hcoef_nn
          linarith only [h1, h2, show ((K : ℝ) * (1 - akenoEps) ^ 3 * (1 - akenoDelta) * 25 / akenoB ^ 2) * (245 / 1000 : ℝ) * (cW / (W : ℝ) * L * Real.log (3 * (M : ℝ))) =
            ((K : ℝ) * (1 - akenoEps) ^ 3 * (1 - akenoDelta) * 25 / akenoB ^ 2) * (cW / (W : ℝ) * L * ((245 / 1000 : ℝ) * Real.log (3 * (M : ℝ)))) by ring]
        exact hstep1.trans (hstep_mid.trans hstep2)
      rw [hIK_eq]
      have hmul := mul_le_mul_of_nonneg_right hcore hIK1_nn
      have hQ2_mul := mul_le_mul_of_nonneg_left hsum_Q2 (div_nonneg zero_le_one hphiW_posR.le)
      have hre1 : (1 + akenoEps + 1 / 20 : ℝ) * (Real.log (3 * (M : ℝ)) / (W : ℝ)) * (IK1 * I) =
          (1 + akenoEps + 1 / 20 : ℝ) * (Real.log (3 * (M : ℝ)) / (W : ℝ)) * I * IK1 := by ring
      have hre2 : (1 / (W.totient : ℝ)) * ((K : ℝ) * ((1 - akenoEps) * (1 - akenoDelta) * J ^ 2)) * IK1 =
          (1 / (W.totient : ℝ)) * ((K : ℝ) * ((1 - akenoEps) * (1 - akenoDelta) * J ^ 2 * IK1)) := by ring
      linarith only [hmul, hQ2_mul, hre1, hre2]
    linarith only [hQ1_term, hQ2_term]
  exact ⟨hR2, hRM, hI_lo2, hI_hi2, hJ_hi2, hI_pos, hQ1_hi, hkappa⟩

private lemma exists_D0_akeno_sieve_density_bounds_aux (K : ℕ) (hK : K = 3000) :
    ∃ D0 : ℕ, 100 ≤ D0 ∧
      ∀ D : ℕ, D0 ≤ D →
        ∃ M0 : ℕ, 1000 ≤ M0 ∧
          ∀ M : ℕ, M0 ≤ M →
            let W := TZPS.primorial D
            let R := Nat.floor ((M : ℝ) ^ akenoAlpha)
            let I := mI1 W akenoB akenoTau R
            let J := mJ1 W akenoB akenoTau R
            let lam := lambdaOfY K R W (yMaynard W akenoB akenoTau R)
            let kap := (1 / (W.totient : ℝ)) * (∑ j : Fin K, Q2 R W j lam) -
              (Real.log (3 * (M : ℝ)) / (W : ℝ)) * Q1 K R W lam
            2 ≤ R ∧ R < M ∧
            ((W.totient : ℝ) / (W : ℝ)) * Real.log (R : ℝ) / (2 * akenoB) ≤ I ∧
            I ≤ 2 * ((W.totient : ℝ) / (W : ℝ)) * Real.log (R : ℝ) / akenoB ∧
            J ≤ 6 * ((W.totient : ℝ) / (W : ℝ)) * Real.log (R : ℝ) / akenoB ∧
            0 < I ∧
            Q1 K R W lam ≤ (1 + akenoEps) * I ^ K ∧
            (1 / 20 : ℝ) * (Real.log (3 * (M : ℝ)) / (W : ℝ)) * I ^ K ≤ kap := by
  refine ⟨max (max (Nat.ceil (64 / akenoEps) * 2 ^ (4 * K * K))
    (Nat.ceil (256 / akenoDelta ^ 2) * (K * K + 1))) 100, le_max_right _ _, fun D hD => ?_⟩
  have hD_eps : Nat.ceil (64 / akenoEps) * 2 ^ (4 * K * K) ≤ D :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hD)
  have hD_del : Nat.ceil (256 / akenoDelta ^ 2) * (K * K + 1) ≤ D :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hD)
  exact akeno_sieve_density_bounds_aux K hK hD_eps hD_del

/-- Master parameter verification: there exists a threshold `D0` such that for any fixed `D ≥ D0`,
for all sufficiently large `M` with `R = ⌊M ^ akenoAlpha⌋₊`, `akenoKappa W R M` has a strict positive
lower bound `≥ (1 / 20) * (log (3M) / W) * mI1^K`, plus matching bounds on `mI1`, `mJ1`, `Q1`. -/
lemma exists_D0_akeno_sieve_density_bounds :
    ∃ D0 : ℕ, 100 ≤ D0 ∧
      ∀ D : ℕ, D0 ≤ D →
        ∃ M0 : ℕ, 1000 ≤ M0 ∧
          ∀ M : ℕ, M0 ≤ M →
            let W := TZPS.primorial D
            let R := Nat.floor ((M : ℝ) ^ akenoAlpha)
            let I := mI1 W akenoB akenoTau R
            let J := mJ1 W akenoB akenoTau R
            2 ≤ R ∧ R < M ∧
            ((W.totient : ℝ) / (W : ℝ)) * Real.log (R : ℝ) / (2 * akenoB) ≤ I ∧
            I ≤ 2 * ((W.totient : ℝ) / (W : ℝ)) * Real.log (R : ℝ) / akenoB ∧
            J ≤ 6 * ((W.totient : ℝ) / (W : ℝ)) * Real.log (R : ℝ) / akenoB ∧
            0 < I ∧
            Q1 akenoK R W (akenoLam W R) ≤ (1 + akenoEps) * I ^ akenoK ∧
            (1 / 20 : ℝ) * (Real.log (3 * (M : ℝ)) / (W : ℝ)) * I ^ akenoK ≤ akenoKappa W R M :=
  exists_D0_akeno_sieve_density_bounds_aux akenoK rfl

end AkenoGap
