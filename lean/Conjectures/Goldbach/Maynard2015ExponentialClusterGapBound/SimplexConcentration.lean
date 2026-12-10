import Conjectures.Goldbach.R32TaoZieglerPartialSumsets.MaynardQuadS2
import Conjectures.Goldbach.Maynard2015ExponentialClusterGapBound.SharpWeight1D

/-!
Discrete simplex concentration for the product Maynard weight yMaynard on TupleBox K R W:
upper bound D_sqf <= mI1^K and sharp (1 - delta) lower bound for D2_diag via discrete
Chebyshev concentration and prime-divisibility Markov bounds.
-/

open Finset BigOperators TZPS

namespace MaynardExpCluster

noncomputable def yMaynard {K : ℕ} (W : ℕ) (B τ : ℝ) (R : ℕ) (r : Fin K → ℕ) : ℝ :=
  if r ∈ TupleBox K R W then ∏ i : Fin K, mwt W B τ R (r i) else 0

lemma yMaynard_supp {K W R : ℕ} {B τ : ℝ} {r : Fin K → ℕ} (hr : r ∉ TupleBox K R W) :
    yMaynard W B τ R r = 0 := by
  unfold yMaynard; simp [hr]

lemma yMaynard_nonneg {K W R : ℕ} {B τ : ℝ} (hB : 0 ≤ B) (hR : 2 ≤ R) (r : Fin K → ℕ) :
    0 ≤ yMaynard W B τ R r := by
  unfold yMaynard; split_ifs
  · exact Finset.prod_nonneg fun _ _ => mwt_nonneg hB hR
  · exact le_rfl

lemma yMaynard_le_prod {K W R : ℕ} {B τ : ℝ} (hB : 0 ≤ B) (hR : 2 ≤ R) (r : Fin K → ℕ) :
    yMaynard W B τ R r ≤ ∏ i : Fin K, mwt W B τ R (r i) := by
  unfold yMaynard; split_ifs
  · exact le_rfl
  · exact Finset.prod_nonneg fun _ _ => mwt_nonneg hB hR

lemma yMaynard_abs_le_one {K W R : ℕ} {B τ : ℝ} (hB : 0 ≤ B) (hR : 2 ≤ R) (r : Fin K → ℕ) :
    |yMaynard W B τ R r| ≤ 1 := by
  rw [abs_of_nonneg (yMaynard_nonneg hB hR r)]
  exact (yMaynard_le_prod hB hR r).trans
    (prod_le_one_nonneg (fun _ _ => mwt_nonneg hB hR) (fun _ _ => mwt_le_one hB hR))

lemma yMaynard_dec {K W R : ℕ} {B τ : ℝ} (hB : 0 ≤ B) (hR : 2 ≤ R)
    (r c : Fin K → ℕ) (hc : ∀ i, 1 ≤ c i) :
    yMaynard W B τ R (fun i => r i * c i) ≤ yMaynard W B τ R r := by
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
    unfold yMaynard; simp only [hrc, hr_tb, ↓reduceIte]
    exact prod_le_prod_nonneg (fun _ _ => mwt_nonneg hB hR) fun _ _ => mwt_mul_le hB hR
  · rw [yMaynard_supp hrc]; exact yMaynard_nonneg hB hR r

private lemma mwt_eq_zero_of_not_CoordSqf {W R d : ℕ} {B τ : ℝ} (hd : d ∈ Finset.Icc 1 R)
    (hnot : d ∉ CoordSqf R W) : mwt W B τ R d = 0 := by
  apply mwt_of_neg; intro h
  exact hnot (mem_CoordSqf_iff.mpr ⟨h.1, (mem_Icc.mp hd).2, h.2.2.1, h.2.2.2⟩)

private lemma mI1_eq_sum_CoordSqf (W : ℕ) (B τ : ℝ) (R : ℕ) :
    mI1 W B τ R = ∑ d ∈ CoordSqf R W, (mwt W B τ R d) ^ 2 / (d.totient : ℝ) := by
  unfold mI1; symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnd => ?_
  rw [mwt_eq_zero_of_not_CoordSqf hd hnd]; simp

private lemma mJ1_eq_sum_CoordSqf (W : ℕ) (B τ : ℝ) (R : ℕ) :
    mJ1 W B τ R = ∑ d ∈ CoordSqf R W, mwt W B τ R d / (d.totient : ℝ) := by
  unfold mJ1; symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnd => ?_
  rw [mwt_eq_zero_of_not_CoordSqf hd hnd]; simp

private lemma mM1_eq_sum_CoordSqf (W : ℕ) (B τ : ℝ) (R : ℕ) :
    mM1 W B τ R = ∑ d ∈ CoordSqf R W, (Real.log (d : ℝ) / Real.log (R : ℝ)) * (mwt W B τ R d) ^ 2 / (d.totient : ℝ) := by
  unfold mM1; symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnd => ?_
  rw [mwt_eq_zero_of_not_CoordSqf hd hnd]; simp

private lemma mV1_eq_sum_CoordSqf (W : ℕ) (B τ : ℝ) (R : ℕ) :
    mV1 W B τ R = ∑ d ∈ CoordSqf R W, (Real.log (d : ℝ) / Real.log (R : ℝ)) ^ 2 * (mwt W B τ R d) ^ 2 / (d.totient : ℝ) := by
  unfold mV1; symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnd => ?_
  rw [mwt_eq_zero_of_not_CoordSqf hd hnd]; simp

private lemma sum_CoordSqf_dvd_prime_mwt_sq_le {W R p : ℕ} {B τ : ℝ}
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
  rw [← Finset.mul_sum, mI1_eq_sum_CoordSqf]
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

private lemma sum_CoordSqf_dvd_prime_mwt_le {W R p : ℕ} {B τ : ℝ}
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
  rw [← Finset.mul_sum, mJ1_eq_sum_CoordSqf]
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

private def BoxS {K : ℕ} (R W : ℕ) (S : Finset (Fin K)) : Finset (Fin K → ℕ) :=
  Fintype.piFinset (fun i : Fin K => if i ∈ S then CoordSqf R W else {1})

private noncomputable def wS {K : ℕ} (W : ℕ) (B τ : ℝ) (R : ℕ) (S : Finset (Fin K)) (u : Fin K → ℕ) : ℝ :=
  ∏ i ∈ S, (mwt W B τ R (u i)) ^ 2 / ((u i).totient : ℝ)

private lemma wS_nonneg {K W R : ℕ} (B τ : ℝ) (S : Finset (Fin K)) (u : Fin K → ℕ) :
    0 ≤ wS W B τ R S u :=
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
    by_cases hi : i ∈ S <;> simp [hi]
  rw [Finset.prod_congr rfl fun i _ => h1 i, ← Finset.prod_filter]
  refine Finset.prod_congr ?_ (fun _ _ => rfl)
  ext i; simp

private lemma sum_BoxS_wS {K R W : ℕ} (B τ : ℝ) (S : Finset (Fin K)) :
    (∑ u ∈ BoxS R W S, wS W B τ R S u) = (mI1 W B τ R) ^ S.card := by
  unfold wS
  rw [sum_BoxS_prod (g := fun _ d => (mwt W B τ R d) ^ 2 / (d.totient : ℝ))]
  rw [Finset.prod_congr rfl fun _ _ => (mI1_eq_sum_CoordSqf W B τ R).symm, Finset.prod_const]

lemma D_sqf_yMaynard_le {K R W : ℕ} {B τ : ℝ} (hB : 0 ≤ B) (hR : 2 ≤ R) :
    D_sqf K R W (yMaynard W B τ R) ≤ (mI1 W B τ R) ^ K := by
  have hBox_univ : BoxS R W (Finset.univ : Finset (Fin K)) = SqfTupleBox K R W := by
    ext u; simp [BoxS, SqfTupleBox]
  have hwS_eq : ∀ u : Fin K → ℕ,
      wS W B τ R Finset.univ u = (∏ i : Fin K, mwt W B τ R (u i)) ^ 2 / (∏ i : Fin K, ((u i).totient : ℝ)) := fun u => by
    unfold wS; rw [Finset.prod_div_distrib, Finset.prod_pow]
  unfold D_sqf
  have h1 : (∑ r ∈ (SqfTupleBox K R W).filter (fun r => Squarefree (∏ i : Fin K, r i)),
        (yMaynard W B τ R r) ^ 2 / (∏ i : Fin K, ((r i).totient : ℝ))) ≤
      ∑ r ∈ SqfTupleBox K R W, wS W B τ R Finset.univ r := by
    refine (Finset.sum_le_sum fun r _ => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u _ _ => wS_nonneg B τ Finset.univ u)
    rw [hwS_eq]
    refine div_le_div_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
    exact pow_le_pow_left₀ (yMaynard_nonneg hB hR r) (yMaynard_le_prod hB hR r) 2
  refine h1.trans_eq ?_
  rw [← hBox_univ, sum_BoxS_wS, Finset.card_univ, Fintype.card_fin]

private lemma markov_not_sqf_eps {K R D : ℕ} {B τ δ : ℝ} (hB : 0 ≤ B) (hR : 2 ≤ R) (hD4 : 4 ≤ D)
    (hD_sqf : ((K * K : ℕ) : ℝ) * (2 / (D : ℝ)) ≤ δ / 8)
    (S : Finset (Fin K)) :
    (∑ u ∈ (BoxS R (primorial D) S).filter (fun u => ¬ Squarefree (∏ i ∈ S, u i)),
      wS (primorial D) B τ R S u) ≤ (δ / 8) * (mI1 (primorial D) B τ R) ^ S.card := by
  set W := primorial D
  set P := (Finset.Ioc D R).filter Nat.Prime
  set Pairs := (S ×ˢ S).filter (fun ij => ij.1 ≠ ij.2)
  have hcov : ∀ u ∈ (BoxS R W S).filter (fun u => ¬ Squarefree (∏ i ∈ S, u i)),
      ∃ ij ∈ Pairs, ∃ p ∈ P, p ∣ u ij.1 ∧ p ∣ u ij.2 := by
    intro u hu
    obtain ⟨huB, hnsq⟩ := mem_filter.mp hu
    have hu_sq : ∀ i ∈ S, Squarefree (u i) := fun i hi => by
      have hm := Fintype.mem_piFinset.mp huB i
      simp only [hi, ↓reduceIte, mem_CoordSqf_iff] at hm; exact hm.2.2.1
    have hex_ncop : ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ¬ Nat.Coprime (u i) (u j) := by
      by_contra hall; push Not at hall; apply hnsq
      have hgen : ∀ T : Finset (Fin K), T ⊆ S → Squarefree (∏ i ∈ T, u i) := by
        intro T; induction T using Finset.induction_on with
        | empty => intro _; simp
        | insert a T ha ih =>
          intro hsub; rw [Finset.prod_insert ha, Nat.squarefree_mul_iff]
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
      exact hp.not_dvd_one (hui.2.2.2.gcd_eq_one ▸ Nat.dvd_gcd hpi ((prime_dvd_primorial_iff hp).mpr (by omega)))
    have hp_le : p ≤ R := (Nat.le_of_dvd (by omega) hpi).trans hui.2.1
    exact ⟨(i, j), mem_filter.mpr ⟨mem_product.mpr ⟨hi, hj⟩, hij⟩, p,
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp_gt, hp_le⟩, hp⟩, hpi, hpj⟩
  have hunion_le : (∑ u ∈ (BoxS R W S).filter (fun u => ¬ Squarefree (∏ i ∈ S, u i)), wS W B τ R S u) ≤
      ∑ ij ∈ Pairs, ∑ p ∈ P,
        ∑ u ∈ (BoxS R W S).filter (fun u => p ∣ u ij.1 ∧ p ∣ u ij.2), wS W B τ R S u := by
    have hpt : ∀ u ∈ (BoxS R W S).filter (fun u => ¬ Squarefree (∏ i ∈ S, u i)),
        wS W B τ R S u ≤ ∑ ij ∈ Pairs, ∑ p ∈ P, if p ∣ u ij.1 ∧ p ∣ u ij.2 then wS W B τ R S u else 0 := by
      intro u hu
      obtain ⟨ij0, hij0, p0, hp0, h1, h2⟩ := hcov u hu
      have hinner : wS W B τ R S u ≤ ∑ p ∈ P, if p ∣ u ij0.1 ∧ p ∣ u ij0.2 then wS W B τ R S u else 0 := by
        have hle := Finset.single_le_sum (f := fun p => if p ∣ u ij0.1 ∧ p ∣ u ij0.2 then wS W B τ R S u else 0)
          (fun _ _ => by split_ifs; exact wS_nonneg B τ S u; exact le_rfl) hp0
        simpa [h1, h2] using hle
      exact hinner.trans (Finset.single_le_sum
        (f := fun ij => ∑ p ∈ P, if p ∣ u ij.1 ∧ p ∣ u ij.2 then wS W B τ R S u else 0)
        (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs; exact wS_nonneg B τ S u; exact le_rfl) hij0)
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.sum_comm]; refine Finset.sum_le_sum fun ij _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_le_sum fun p _ => ?_
    rw [← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun u hu => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hu).1).1, (mem_filter.mp hu).2⟩)
      fun u _ _ => wS_nonneg B τ S u
  have hpair_p : ∀ ij ∈ Pairs, ∀ p ∈ P,
      (∑ u ∈ (BoxS R W S).filter (fun u => p ∣ u ij.1 ∧ p ∣ u ij.2), wS W B τ R S u) ≤
        ((1 : ℝ) / ((p : ℝ) - 1) ^ 2) * (mI1 W B τ R) ^ S.card := by
    intro ij hij p hp
    have hiS : ij.1 ∈ S := (mem_product.mp (mem_filter.mp hij).1).1
    have hjS : ij.2 ∈ S := (mem_product.mp (mem_filter.mp hij).1).2
    have hne : ij.1 ≠ ij.2 := (mem_filter.mp hij).2
    have hp_prime : p.Prime := (mem_filter.mp hp).2
    have hrew : (∑ u ∈ (BoxS R W S).filter (fun u => p ∣ u ij.1 ∧ p ∣ u ij.2), wS W B τ R S u) =
        ∑ u ∈ BoxS R W S, ∏ ℓ ∈ S,
          if ℓ = ij.1 ∨ ℓ = ij.2 then (if p ∣ u ℓ then (mwt W B τ R (u ℓ)) ^ 2 / ((u ℓ).totient : ℝ) else 0)
          else (mwt W B τ R (u ℓ)) ^ 2 / ((u ℓ).totient : ℝ) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun u _ => ?_
      unfold wS
      by_cases hd : p ∣ u ij.1 ∧ p ∣ u ij.2
      · simp only [hd, and_self, ↓reduceIte]
        refine Finset.prod_congr rfl fun ℓ _ => ?_
        split_ifs with h1 h2
        · rfl
        · exfalso; rcases h1 with rfl | rfl; exact h2 hd.1; exact h2 hd.2
        · rfl
      · simp only [hd, ↓reduceIte]; symm
        by_cases h1 : p ∣ u ij.1
        · have h2 : ¬ p ∣ u ij.2 := fun h => hd ⟨h1, h⟩
          exact Finset.prod_eq_zero hjS (by simp [h2])
        · exact Finset.prod_eq_zero hiS (by simp [h1])
    rw [hrew, sum_BoxS_prod (g := fun ℓ d =>
      if ℓ = ij.1 ∨ ℓ = ij.2 then (if p ∣ d then (mwt W B τ R d) ^ 2 / (d.totient : ℝ) else 0)
      else (mwt W B τ R d) ^ 2 / (d.totient : ℝ))]
    have hprod_le : (∏ ℓ ∈ S, ∑ d ∈ CoordSqf R W,
          if ℓ = ij.1 ∨ ℓ = ij.2 then (if p ∣ d then (mwt W B τ R d) ^ 2 / (d.totient : ℝ) else 0)
          else (mwt W B τ R d) ^ 2 / (d.totient : ℝ)) ≤
        ∏ ℓ ∈ S, (if ℓ = ij.1 ∨ ℓ = ij.2 then (1 / ((p : ℝ) - 1)) * mI1 W B τ R else mI1 W B τ R) := by
      refine prod_le_prod_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) fun ℓ _ => ?_
      by_cases h12 : ℓ = ij.1 ∨ ℓ = ij.2
      · simp only [h12, ↓reduceIte, ← Finset.sum_filter]
        exact sum_CoordSqf_dvd_prime_mwt_sq_le hB hR hp_prime
      · simp only [h12, ↓reduceIte, mI1_eq_sum_CoordSqf]; exact le_rfl
    refine hprod_le.trans_eq ?_
    have hj_in : ij.2 ∈ S.erase ij.1 := mem_erase.mpr ⟨hne.symm, hjS⟩
    rw [← Finset.prod_const (mI1 W B τ R)]
    rw [← Finset.mul_prod_erase S _ hiS, ← Finset.mul_prod_erase (S.erase ij.1) _ hj_in]
    rw [← Finset.mul_prod_erase S (fun _ => mI1 W B τ R) hiS,
        ← Finset.mul_prod_erase (S.erase ij.1) (fun _ => mI1 W B τ R) hj_in]
    simp only [true_or, or_true, ↓reduceIte]
    have hrest : (∏ ℓ ∈ (S.erase ij.1).erase ij.2,
          if ℓ = ij.1 ∨ ℓ = ij.2 then (1 / ((p : ℝ) - 1)) * mI1 W B τ R else mI1 W B τ R) =
        ∏ _ℓ ∈ (S.erase ij.1).erase ij.2, mI1 W B τ R := by
      refine Finset.prod_congr rfl fun ℓ hℓ => ?_
      have hlj : ℓ ≠ ij.2 := (mem_erase.mp hℓ).1
      have hli : ℓ ≠ ij.1 := (mem_erase.mp (mem_erase.mp hℓ).2).1
      simp [hli, hlj]
    have hp_ne : (p : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
      linarith
    rw [hrest]; field_simp [hp_ne]
  have hI_nn : 0 ≤ (mI1 W B τ R) ^ S.card := by
    apply pow_nonneg; unfold mI1
    exact Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hsum_le : (∑ ij ∈ Pairs, ∑ p ∈ P,
        ∑ u ∈ (BoxS R W S).filter (fun u => p ∣ u ij.1 ∧ p ∣ u ij.2), wS W B τ R S u) ≤
      ((Pairs.card : ℝ) * (2 / (D : ℝ))) * (mI1 W B τ R) ^ S.card := by
    have h1 := Finset.sum_le_sum fun ij hij => Finset.sum_le_sum fun p hp => hpair_p ij hij p hp
    have h2 : (∑ _ij ∈ Pairs, ∑ p ∈ P, ((1 : ℝ) / ((p : ℝ) - 1) ^ 2) * (mI1 W B τ R) ^ S.card) =
        (Pairs.card : ℝ) * (∑ p ∈ P, (1 : ℝ) / ((p : ℝ) - 1) ^ 2) * (mI1 W B τ R) ^ S.card := by
      simp_rw [← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sum_inv_prime_sub_one_sq_le D R hD4) (Nat.cast_nonneg _)) hI_nn)
  refine hunion_le.trans (hsum_le.trans (mul_le_mul_of_nonneg_right ?_ hI_nn))
  have hPairs_card : Pairs.card ≤ K * K := by
    have h1 : Pairs.card ≤ (S ×ˢ S).card := Finset.card_le_card (Finset.filter_subset _ _)
    have h2 : S.card ≤ K := by simpa using Finset.card_le_univ S
    rw [Finset.card_product] at h1; exact h1.trans (Nat.mul_le_mul h2 h2)
  have hP_le : (Pairs.card : ℝ) ≤ ((K * K : ℕ) : ℝ) := by exact_mod_cast hPairs_card
  exact (mul_le_mul_of_nonneg_right hP_le (by positivity)).trans hD_sqf

private lemma chebyshev_large_prod_eps {K R W : ℕ} {B τ δ : ℝ} (hR : 2 ≤ R)
    (S : Finset (Fin K))
    (hI_pos : 0 < mI1 W B τ R)
    (hgap : 0 < 1 - τ - (S.card : ℝ) * (mM1 W B τ R / mI1 W B τ R))
    (hcheb : (S.card : ℝ) * (mV1 W B τ R / mI1 W B τ R) ≤
      (δ / 8) * (1 - τ - (S.card : ℝ) * (mM1 W B τ R / mI1 W B τ R)) ^ 2) :
    (∑ u ∈ (BoxS R W S).filter (fun u => (R : ℝ) ^ (1 - τ) < ((∏ i ∈ S, u i : ℕ) : ℝ)),
      wS W B τ R S u) ≤ (δ / 8) * (mI1 W B τ R) ^ S.card := by
  set I := mI1 W B τ R
  set M := mM1 W B τ R
  set V := mV1 W B τ R
  set μ := M / I
  set gap := 1 - τ - (S.card : ℝ) * μ
  have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  let X : ℕ → ℝ := fun d => Real.log (d : ℝ) / Real.log (R : ℝ)
  let Z : (Fin K → ℕ) → ℝ := fun u => ∑ i ∈ S, (X (u i) - μ)
  have hstep1 : gap ^ 2 * (∑ u ∈ (BoxS R W S).filter (fun u => (R : ℝ) ^ (1 - τ) < ((∏ i ∈ S, u i : ℕ) : ℝ)),
        wS W B τ R S u) ≤
      ∑ u ∈ BoxS R W S, (Z u) ^ 2 * wS W B τ R S u := by
    rw [Finset.mul_sum]
    have hpt : ∀ u ∈ (BoxS R W S).filter (fun u => (R : ℝ) ^ (1 - τ) < ((∏ i ∈ S, u i : ℕ) : ℝ)),
        gap ^ 2 * wS W B τ R S u ≤ (Z u) ^ 2 * wS W B τ R S u := by
      intro u hu
      obtain ⟨huB, hgt⟩ := mem_filter.mp hu
      refine mul_le_mul_of_nonneg_right ?_ (wS_nonneg B τ S u)
      have hlog_lt := Real.log_lt_log (Real.rpow_pos_of_pos hR_pos (1 - τ)) hgt
      rw [Real.log_rpow hR_pos] at hlog_lt
      have hlog_prod : Real.log ((∏ i ∈ S, u i : ℕ) : ℝ) = ∑ i ∈ S, Real.log (u i : ℝ) := by
        push_cast
        rw [Real.log_prod fun i hi => ?_]
        have hm := Fintype.mem_piFinset.mp huB i
        simp only [hi, ↓reduceIte, mem_CoordSqf_iff] at hm
        exact_mod_cast (show u i ≠ 0 by omega)
      rw [hlog_prod] at hlog_lt
      have hdiv_sum : (∑ i ∈ S, X (u i)) = (∑ i ∈ S, Real.log (u i : ℝ)) / Real.log (R : ℝ) := by
        dsimp only [X]; simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul]
      have h1tau : 1 - τ < ∑ i ∈ S, X (u i) := by
        rw [hdiv_sum, lt_div_iff₀ hlogR_pos]; exact hlog_lt
      have hZ_eq : Z u = (∑ i ∈ S, X (u i)) - (S.card : ℝ) * μ := by
        dsimp only [Z]; rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have hgap_le : gap ≤ Z u := by dsimp only [gap]; linarith
      exact pow_le_pow_left₀ hgap.le hgap_le 2
    exact (Finset.sum_le_sum hpt).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u _ _ =>
        mul_nonneg (sq_nonneg _) (wS_nonneg B τ S u))
  have hmean0 : (∑ d ∈ CoordSqf R W, (X d - μ) * ((mwt W B τ R d) ^ 2 / (d.totient : ℝ))) = 0 := by
    have hrew : (∑ d ∈ CoordSqf R W, (X d - μ) * ((mwt W B τ R d) ^ 2 / (d.totient : ℝ))) =
        (∑ d ∈ CoordSqf R W, X d * (mwt W B τ R d) ^ 2 / (d.totient : ℝ)) -
        μ * (∑ d ∈ CoordSqf R W, (mwt W B τ R d) ^ 2 / (d.totient : ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hrew, ← mM1_eq_sum_CoordSqf, ← mI1_eq_sum_CoordSqf]
    dsimp only [μ, M, I]
    rw [div_mul_cancel₀ _ hI_pos.ne', sub_self]
  have hvar_le : (∑ d ∈ CoordSqf R W, (X d - μ) ^ 2 * ((mwt W B τ R d) ^ 2 / (d.totient : ℝ))) ≤ V := by
    have hrew : (∑ d ∈ CoordSqf R W, (X d - μ) ^ 2 * ((mwt W B τ R d) ^ 2 / (d.totient : ℝ))) =
        (∑ d ∈ CoordSqf R W, (X d) ^ 2 * (mwt W B τ R d) ^ 2 / (d.totient : ℝ)) -
        2 * μ * (∑ d ∈ CoordSqf R W, X d * (mwt W B τ R d) ^ 2 / (d.totient : ℝ)) +
        μ ^ 2 * (∑ d ∈ CoordSqf R W, (mwt W B τ R d) ^ 2 / (d.totient : ℝ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hrew, ← mV1_eq_sum_CoordSqf, ← mM1_eq_sum_CoordSqf, ← mI1_eq_sum_CoordSqf]
    have hM_eq : M = μ * I := by dsimp only [μ, M, I]; rw [div_mul_cancel₀ _ hI_pos.ne']
    change V - 2 * μ * M + μ ^ 2 * I ≤ V
    rw [hM_eq]
    have hnn : 0 ≤ μ ^ 2 * I := mul_nonneg (sq_nonneg μ) hI_pos.le
    linarith
  have hstep2 : (∑ u ∈ BoxS R W S, (Z u) ^ 2 * wS W B τ R S u) ≤
      ((S.card : ℝ) * (V / I)) * I ^ S.card := by
    have hexp : (∑ u ∈ BoxS R W S, (Z u) ^ 2 * wS W B τ R S u) =
        ∑ i ∈ S, ∑ j ∈ S, ∑ u ∈ BoxS R W S, (X (u i) - μ) * (X (u j) - μ) * wS W B τ R S u := by
      have hpt : ∀ u ∈ BoxS R W S, (Z u) ^ 2 * wS W B τ R S u =
          ∑ i ∈ S, ∑ j ∈ S, (X (u i) - μ) * (X (u j) - μ) * wS W B τ R S u := fun u _ => by
        dsimp only [Z]; rw [sq, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hexp]
    have hoff0 : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
        (∑ u ∈ BoxS R W S, (X (u i) - μ) * (X (u j) - μ) * wS W B τ R S u) = 0 := by
      intro i hi j hj hne
      have hprod_eq : ∀ u ∈ BoxS R W S,
          (X (u i) - μ) * (X (u j) - μ) * wS W B τ R S u =
          ∏ ℓ ∈ S, if ℓ = i ∨ ℓ = j then (X (u ℓ) - μ) * ((mwt W B τ R (u ℓ)) ^ 2 / ((u ℓ).totient : ℝ))
            else (mwt W B τ R (u ℓ)) ^ 2 / ((u ℓ).totient : ℝ) := by
        intro u _; unfold wS
        have hj' : j ∈ S.erase i := mem_erase.mpr ⟨hne.symm, hj⟩
        rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase (S.erase i) _ hj']
        conv_rhs => rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase (S.erase i) _ hj']
        simp only [true_or, or_true, ↓reduceIte]
        have hrest : (∏ ℓ ∈ (S.erase i).erase j,
              if ℓ = i ∨ ℓ = j then (X (u ℓ) - μ) * ((mwt W B τ R (u ℓ)) ^ 2 / ((u ℓ).totient : ℝ))
              else (mwt W B τ R (u ℓ)) ^ 2 / ((u ℓ).totient : ℝ)) =
            ∏ ℓ ∈ (S.erase i).erase j, (mwt W B τ R (u ℓ)) ^ 2 / ((u ℓ).totient : ℝ) := by
          refine Finset.prod_congr rfl fun ℓ hℓ => ?_
          have h1 : ℓ ≠ j := (mem_erase.mp hℓ).1
          have h2 : ℓ ≠ i := (mem_erase.mp (mem_erase.mp hℓ).2).1
          simp [h1, h2]
        rw [hrest]; ring
      rw [Finset.sum_congr rfl hprod_eq, sum_BoxS_prod (g := fun ℓ d =>
        if ℓ = i ∨ ℓ = j then (X d - μ) * ((mwt W B τ R d) ^ 2 / (d.totient : ℝ))
        else (mwt W B τ R d) ^ 2 / (d.totient : ℝ))]
      exact Finset.prod_eq_zero hi (by simp [hmean0])
    have hdiag_le : ∀ i ∈ S,
        (∑ u ∈ BoxS R W S, (X (u i) - μ) * (X (u i) - μ) * wS W B τ R S u) ≤ (V / I) * I ^ S.card := by
      intro i hi
      have hprod_eq : ∀ u ∈ BoxS R W S,
          (X (u i) - μ) * (X (u i) - μ) * wS W B τ R S u =
          ∏ ℓ ∈ S, if ℓ = i then (X (u ℓ) - μ) ^ 2 * ((mwt W B τ R (u ℓ)) ^ 2 / ((u ℓ).totient : ℝ))
            else (mwt W B τ R (u ℓ)) ^ 2 / ((u ℓ).totient : ℝ) := by
        intro u _; unfold wS
        rw [← Finset.mul_prod_erase S _ hi]
        conv_rhs => rw [← Finset.mul_prod_erase S _ hi]
        simp only [↓reduceIte]
        have hrest : (∏ ℓ ∈ S.erase i,
              if ℓ = i then (X (u ℓ) - μ) ^ 2 * ((mwt W B τ R (u ℓ)) ^ 2 / ((u ℓ).totient : ℝ))
              else (mwt W B τ R (u ℓ)) ^ 2 / ((u ℓ).totient : ℝ)) =
            ∏ ℓ ∈ S.erase i, (mwt W B τ R (u ℓ)) ^ 2 / ((u ℓ).totient : ℝ) :=
          Finset.prod_congr rfl fun ℓ hℓ => by simp [(mem_erase.mp hℓ).1]
        rw [hrest]; ring
      rw [Finset.sum_congr rfl hprod_eq, sum_BoxS_prod (g := fun ℓ d =>
        if ℓ = i then (X d - μ) ^ 2 * ((mwt W B τ R d) ^ 2 / (d.totient : ℝ))
        else (mwt W B τ R d) ^ 2 / (d.totient : ℝ)), ← Finset.mul_prod_erase S _ hi]
      simp only [↓reduceIte]
      have hrest : (∏ ℓ ∈ S.erase i, ∑ d ∈ CoordSqf R W,
            if ℓ = i then (X d - μ) ^ 2 * ((mwt W B τ R d) ^ 2 / (d.totient : ℝ))
            else (mwt W B τ R d) ^ 2 / (d.totient : ℝ)) = I ^ (S.erase i).card := by
        calc _ = ∏ _ℓ ∈ S.erase i, I := Finset.prod_congr rfl fun ℓ hℓ => by
                simp only [(mem_erase.mp hℓ).1, ↓reduceIte]
                exact (mI1_eq_sum_CoordSqf W B τ R).symm
          _ = I ^ (S.erase i).card := Finset.prod_const I
      rw [hrest]
      have hI_pow : I ^ S.card = I * I ^ (S.erase i).card := by
        have hcard : S.card = (S.erase i).card + 1 := (Finset.card_erase_add_one hi).symm
        rw [hcard, pow_succ, mul_comm]
      rw [hI_pow, ← mul_assoc, div_mul_cancel₀ _ hI_pos.ne']
      exact mul_le_mul_of_nonneg_right hvar_le (pow_nonneg hI_pos.le _)
    have hinner : ∀ i ∈ S, (∑ j ∈ S, ∑ u ∈ BoxS R W S, (X (u i) - μ) * (X (u j) - μ) * wS W B τ R S u) ≤
        (V / I) * I ^ S.card := by
      intro i hi
      rw [← Finset.add_sum_erase S _ hi]
      have h0 : (∑ j ∈ S.erase i, ∑ u ∈ BoxS R W S, (X (u i) - μ) * (X (u j) - μ) * wS W B τ R S u) = 0 :=
        Finset.sum_eq_zero fun j hj => hoff0 i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm
      rw [h0, add_zero]; exact hdiag_le i hi
    calc
      _ ≤ ∑ _i ∈ S, ((V / I) * I ^ S.card) := Finset.sum_le_sum hinner
      _ = ((S.card : ℝ) * (V / I)) * I ^ S.card := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hcomb : gap ^ 2 * (∑ u ∈ (BoxS R W S).filter (fun u => (R : ℝ) ^ (1 - τ) < ((∏ i ∈ S, u i : ℕ) : ℝ)),
        wS W B τ R S u) ≤ (δ / 8) * gap ^ 2 * I ^ S.card := by
    refine hstep1.trans (hstep2.trans ?_)
    exact mul_le_mul_of_nonneg_right hcheb (pow_nonneg hI_pos.le _)
  have hre : (δ / 8) * gap ^ 2 * I ^ S.card = gap ^ 2 * ((δ / 8) * I ^ S.card) := by ring
  rw [hre] at hcomb
  exact le_of_mul_le_mul_left hcomb (sq_pos_of_pos hgap)

private noncomputable def pfInvSum' (n : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors, (1 : ℝ) / ((p : ℝ) - 1)

private lemma sum_union_le_add' {α : Type*} [DecidableEq α] (A B : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ A ∩ B, 0 ≤ f x) :
    (∑ x ∈ A ∪ B, f x) ≤ (∑ x ∈ A, f x) + (∑ x ∈ B, f x) := by
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)
  have hnn : 0 ≤ ∑ x ∈ A ∩ B, f x := Finset.sum_nonneg hf
  linarith

private lemma sum_biUnion_le_sum' {α β : Type*} [DecidableEq β] (S : Finset α) (t : α → Finset β) (f : β → ℝ)
    (hf : ∀ a ∈ S, ∀ x ∈ t a, 0 ≤ f x) :
    (∑ x ∈ S.biUnion t, f x) ≤ ∑ a ∈ S, ∑ x ∈ t a, f x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 := sum_union_le_add' (t a) (S.biUnion t) f fun x hx =>
      hf a (mem_insert_self a S) x (mem_inter.mp hx).1
    have h2 := ih fun b hb x hx => hf b (mem_insert_of_mem hb) x hx
    linarith

private lemma markov_large_pfsum_eps {K R D : ℕ} {B τ δ : ℝ} (hB : 0 ≤ B) (hR : 2 ≤ R) (hD4 : 4 ≤ D)
    (hδ0 : 0 < δ) (hD_pf : (K : ℝ) * (2 / (D : ℝ)) ≤ (δ / 8) * (δ / 8))
    (S : Finset (Fin K)) :
    (∑ u ∈ (BoxS R (primorial D) S).filter (fun u => δ / 8 < pfInvSum' (∏ i ∈ S, u i)),
      wS (primorial D) B τ R S u) ≤ (δ / 8) * (mI1 (primorial D) B τ R) ^ S.card := by
  set W := primorial D
  set P := (Finset.Ioc D R).filter Nat.Prime
  have hstep1 : (δ / 8) * (∑ u ∈ (BoxS R W S).filter (fun u => δ / 8 < pfInvSum' (∏ i ∈ S, u i)),
        wS W B τ R S u) ≤
      ∑ u ∈ BoxS R W S, (∑ i ∈ S, pfInvSum' (u i)) * wS W B τ R S u := by
    rw [Finset.mul_sum]
    have hpt : ∀ u ∈ (BoxS R W S).filter (fun u => δ / 8 < pfInvSum' (∏ i ∈ S, u i)),
        (δ / 8) * wS W B τ R S u ≤ (∑ i ∈ S, pfInvSum' (u i)) * wS W B τ R S u := by
      intro u hu
      obtain ⟨huB, hgt⟩ := mem_filter.mp hu
      refine mul_le_mul_of_nonneg_right (hgt.le.trans ?_) (wS_nonneg B τ S u)
      unfold pfInvSum'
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
      exact h1.trans (sum_biUnion_le_sum' S (fun i => (u i).primeFactors) (fun p : ℕ => (1 : ℝ) / ((p : ℝ) - 1))
        fun _ _ p hp => by
          have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
          have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          positivity)
    refine (Finset.sum_le_sum hpt).trans ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u _ _ => ?_
    refine mul_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun p hp => ?_) (wS_nonneg B τ S u)
    have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    positivity
  have h1D : (∑ d ∈ CoordSqf R W, pfInvSum' d * ((mwt W B τ R d) ^ 2 / (d.totient : ℝ))) ≤
      (2 / (D : ℝ)) * mI1 W B τ R := by
    have hpf_eq : ∀ d ∈ CoordSqf R W, pfInvSum' d = ∑ p ∈ P, if p ∣ d then (1 : ℝ) / ((p : ℝ) - 1) else 0 := by
      intro d hd
      have hd' := mem_CoordSqf_iff.mp hd
      unfold pfInvSum'; rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext p; simp only [P, mem_filter, mem_Ioc, Nat.mem_primeFactors]
      constructor
      · rintro ⟨hpp, hpd, _⟩
        have hp_gt : D < p := by
          by_contra hle
          exact hpp.not_dvd_one (hd'.2.2.2.gcd_eq_one ▸ Nat.dvd_gcd hpd ((prime_dvd_primorial_iff hpp).mpr (by omega)))
        exact ⟨⟨⟨hp_gt, (Nat.le_of_dvd (by omega) hpd).trans hd'.2.1⟩, hpp⟩, hpd⟩
      · rintro ⟨⟨_, hpp⟩, hpd⟩; exact ⟨hpp, hpd, by omega⟩
    have hswap : (∑ d ∈ CoordSqf R W, pfInvSum' d * ((mwt W B τ R d) ^ 2 / (d.totient : ℝ))) =
        ∑ p ∈ P, ((1 : ℝ) / ((p : ℝ) - 1)) *
          ∑ d ∈ (CoordSqf R W).filter (fun d => p ∣ d), (mwt W B τ R d) ^ 2 / (d.totient : ℝ) := by
      have h1 : ∀ d ∈ CoordSqf R W,
          pfInvSum' d * ((mwt W B τ R d) ^ 2 / (d.totient : ℝ)) =
          ∑ p ∈ P, if p ∣ d then ((1 : ℝ) / ((p : ℝ) - 1)) * ((mwt W B τ R d) ^ 2 / (d.totient : ℝ)) else 0 := fun d hd => by
        rw [hpf_eq d hd, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => by rw [← Finset.sum_filter, ← Finset.mul_sum]
    rw [hswap]
    have hpt_p : ∀ p ∈ P, ((1 : ℝ) / ((p : ℝ) - 1)) *
          (∑ d ∈ (CoordSqf R W).filter (fun d => p ∣ d), (mwt W B τ R d) ^ 2 / (d.totient : ℝ)) ≤
        ((1 : ℝ) / ((p : ℝ) - 1) ^ 2) * mI1 W B τ R := by
      intro p hp
      have hpp := (mem_filter.mp hp).2
      have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
      have hpos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have hm := mul_le_mul_of_nonneg_left (sum_CoordSqf_dvd_prime_mwt_sq_le (W := W) (τ := τ) hB hR hpp)
        (by positivity : (0 : ℝ) ≤ (1 : ℝ) / ((p : ℝ) - 1))
      exact hm.trans_eq (by field_simp [hpos.ne'])
    refine (Finset.sum_le_sum hpt_p).trans ?_
    rw [← Finset.sum_mul]
    have hI_nn : 0 ≤ mI1 W B τ R := Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_right (sum_inv_prime_sub_one_sq_le D R hD4) hI_nn
  have hI_nn1 : 0 ≤ mI1 W B τ R := Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hstep2 : (∑ u ∈ BoxS R W S, (∑ i ∈ S, pfInvSum' (u i)) * wS W B τ R S u) ≤
      ((S.card : ℝ) * (2 / (D : ℝ))) * (mI1 W B τ R) ^ S.card := by
    have hdist : (∑ u ∈ BoxS R W S, (∑ i ∈ S, pfInvSum' (u i)) * wS W B τ R S u) =
        ∑ i ∈ S, ∑ u ∈ BoxS R W S, pfInvSum' (u i) * wS W B τ R S u := by
      rw [Finset.sum_congr rfl fun u _ => Finset.sum_mul S (fun i => pfInvSum' (u i)) (wS W B τ R S u), Finset.sum_comm]
    rw [hdist]
    have hcoord : ∀ i ∈ S,
        (∑ u ∈ BoxS R W S, pfInvSum' (u i) * wS W B τ R S u) ≤
        (2 / (D : ℝ)) * (mI1 W B τ R) ^ S.card := by
      intro i hi
      have hprod_eq : ∀ u ∈ BoxS R W S,
          pfInvSum' (u i) * wS W B τ R S u =
          ∏ ℓ ∈ S, if ℓ = i then pfInvSum' (u ℓ) * ((mwt W B τ R (u ℓ)) ^ 2 / ((u ℓ).totient : ℝ))
            else (mwt W B τ R (u ℓ)) ^ 2 / ((u ℓ).totient : ℝ) := by
        intro u _; unfold wS
        rw [← Finset.mul_prod_erase S _ hi]
        conv_rhs => rw [← Finset.mul_prod_erase S _ hi]
        simp only [↓reduceIte]
        have hrest : (∏ ℓ ∈ S.erase i, if ℓ = i then pfInvSum' (u ℓ) * ((mwt W B τ R (u ℓ)) ^ 2 / ((u ℓ).totient : ℝ))
              else (mwt W B τ R (u ℓ)) ^ 2 / ((u ℓ).totient : ℝ)) =
            ∏ ℓ ∈ S.erase i, (mwt W B τ R (u ℓ)) ^ 2 / ((u ℓ).totient : ℝ) :=
          Finset.prod_congr rfl fun ℓ hℓ => by simp [(mem_erase.mp hℓ).1]
        rw [hrest]; ring
      rw [Finset.sum_congr rfl hprod_eq, sum_BoxS_prod (g := fun ℓ d =>
        if ℓ = i then pfInvSum' d * ((mwt W B τ R d) ^ 2 / (d.totient : ℝ))
        else (mwt W B τ R d) ^ 2 / (d.totient : ℝ)), ← Finset.mul_prod_erase S _ hi]
      simp only [↓reduceIte]
      have hrest : (∏ ℓ ∈ S.erase i, ∑ d ∈ CoordSqf R W,
            if ℓ = i then pfInvSum' d * ((mwt W B τ R d) ^ 2 / (d.totient : ℝ))
            else (mwt W B τ R d) ^ 2 / (d.totient : ℝ)) = (mI1 W B τ R) ^ (S.erase i).card := by
        calc _ = ∏ _ℓ ∈ S.erase i, mI1 W B τ R := Finset.prod_congr rfl fun ℓ hℓ => by
                simp only [(mem_erase.mp hℓ).1, ↓reduceIte]
                exact (mI1_eq_sum_CoordSqf W B τ R).symm
          _ = (mI1 W B τ R) ^ (S.erase i).card := Finset.prod_const _
      rw [hrest]
      have hpow : (mI1 W B τ R) ^ S.card = mI1 W B τ R * (mI1 W B τ R) ^ (S.erase i).card := by
        rw [← Finset.card_erase_add_one hi, pow_succ, mul_comm]
      rw [hpow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h1D (pow_nonneg hI_nn1 _)
    refine (Finset.sum_le_sum hcoord).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hS_le : (S.card : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show S.card ≤ K by simpa using Finset.card_le_univ S)
  have hcoeff : (S.card : ℝ) * (2 / (D : ℝ)) ≤ (δ / 8) * (δ / 8) :=
    (mul_le_mul_of_nonneg_right hS_le (by positivity)).trans hD_pf
  have hcomb := hstep1.trans (hstep2.trans (mul_le_mul_of_nonneg_right hcoeff (pow_nonneg hI_nn1 _)))
  rw [mul_assoc] at hcomb
  exact le_of_mul_le_mul_left hcomb (by linarith)

lemma D2_diag_yMaynard_lower {K R D : ℕ} {B τ δ : ℝ}
    (hB : 0 ≤ B) (hτ0 : 0 ≤ τ) (_hτ1 : τ ≤ 1)
    (hR : 2 ≤ R) (hD4 : 4 ≤ D) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    (hD_sqf : ((K * K : ℕ) : ℝ) * (2 / (D : ℝ)) ≤ δ / 8)
    (hD_pf : (K : ℝ) * (2 / (D : ℝ)) ≤ (δ / 8) * (δ / 8))
    (hI_pos : 0 < mI1 (primorial D) B τ R)
    (hgap : 0 < 1 - τ - ((K - 1 : ℕ) : ℝ) * (mM1 (primorial D) B τ R / mI1 (primorial D) B τ R))
    (hcheb : ((K - 1 : ℕ) : ℝ) * (mV1 (primorial D) B τ R / mI1 (primorial D) B τ R) ≤
      (δ / 8) * (1 - τ - ((K - 1 : ℕ) : ℝ) * (mM1 (primorial D) B τ R / mI1 (primorial D) B τ R)) ^ 2)
    (j : Fin K) :
    (1 - δ) * (mJ1 (primorial D) B τ R) ^ 2 * (mI1 (primorial D) B τ R) ^ (K - 1) ≤
      D2_diag R (primorial D) j (yMaynard (primorial D) B τ R) := by
  set W := primorial D
  set S : Finset (Fin K) := Finset.univ.erase j
  have hScard : S.card = K - 1 := by
    rw [Finset.card_erase_of_mem (mem_univ j), Finset.card_univ, Fintype.card_fin]
  set Good := (BoxS R W S).filter (fun u =>
    Squarefree (∏ i ∈ S, u i) ∧
    ((∏ i ∈ S, u i : ℕ) : ℝ) ≤ (R : ℝ) ^ (1 - τ) ∧
    pfInvSum' (∏ i ∈ S, u i) ≤ δ / 8)
  have hgood_mass : (1 - 3 * δ / 8) * (mI1 W B τ R) ^ S.card ≤ ∑ u ∈ Good, wS W B τ R S u := by
    set Bad1 := (BoxS R W S).filter (fun u => ¬ Squarefree (∏ i ∈ S, u i))
    set Bad2 := (BoxS R W S).filter (fun u => (R : ℝ) ^ (1 - τ) < ((∏ i ∈ S, u i : ℕ) : ℝ))
    set Bad3 := (BoxS R W S).filter (fun u => δ / 8 < pfInvSum' (∏ i ∈ S, u i))
    have hsplit := Finset.sum_filter_add_sum_filter_not (BoxS R W S)
      (fun u => Squarefree (∏ i ∈ S, u i) ∧
        ((∏ i ∈ S, u i : ℕ) : ℝ) ≤ (R : ℝ) ^ (1 - τ) ∧
        pfInvSum' (∏ i ∈ S, u i) ≤ δ / 8)
      (fun u => wS W B τ R S u)
    rw [sum_BoxS_wS] at hsplit
    have hsub : (BoxS R W S).filter (fun u => ¬ (Squarefree (∏ i ∈ S, u i) ∧
        ((∏ i ∈ S, u i : ℕ) : ℝ) ≤ (R : ℝ) ^ (1 - τ) ∧
        pfInvSum' (∏ i ∈ S, u i) ≤ δ / 8)) ⊆ Bad1 ∪ (Bad2 ∪ Bad3) := by
      intro u hu
      obtain ⟨huB, hnot⟩ := mem_filter.mp hu
      simp only [mem_union, Bad1, Bad2, Bad3, mem_filter]
      by_cases h1 : Squarefree (∏ i ∈ S, u i)
      · by_cases h2 : ((∏ i ∈ S, u i : ℕ) : ℝ) ≤ (R : ℝ) ^ (1 - τ)
        · right; right; refine ⟨huB, ?_⟩
          by_contra h3; push Not at h3; exact hnot ⟨h1, h2, h3⟩
        · right; left; exact ⟨huB, lt_of_not_ge h2⟩
      · left; exact ⟨huB, h1⟩
    have hbad_le : (∑ u ∈ (BoxS R W S).filter (fun u => ¬ (Squarefree (∏ i ∈ S, u i) ∧
          ((∏ i ∈ S, u i : ℕ) : ℝ) ≤ (R : ℝ) ^ (1 - τ) ∧
          pfInvSum' (∏ i ∈ S, u i) ≤ δ / 8)), wS W B τ R S u) ≤
        (∑ u ∈ Bad1, wS W B τ R S u) + (∑ u ∈ Bad2, wS W B τ R S u) + (∑ u ∈ Bad3, wS W B τ R S u) := by
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun u => wS W B τ R S u) fun u _ _ => wS_nonneg B τ S u
      have h2 := sum_union_le_add' Bad1 (Bad2 ∪ Bad3) (fun u => wS W B τ R S u) (fun u _ => wS_nonneg B τ S u)
      have h3 := sum_union_le_add' Bad2 Bad3 (fun u => wS W B τ R S u) (fun u _ => wS_nonneg B τ S u)
      linarith
    have hb1 := markov_not_sqf_eps (B := B) (τ := τ) hB hR hD4 hD_sqf S
    have hb2 := chebyshev_large_prod_eps hR S hI_pos (hScard ▸ hgap) (hScard ▸ hcheb)
    have hb3 := markov_large_pfsum_eps (B := B) (τ := τ) hB hR hD4 hδ0 hD_pf S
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
      rw [← mJ1_eq_sum_CoordSqf] at hsplit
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
          exact hle1.trans (sum_CoordSqf_dvd_prime_mwt_le hB hR (Nat.prime_of_mem_primeFactors hp))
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
  have h1 : (∑ u ∈ Good, (1 - δ / 8) ^ 2 * (mJ1 W B τ R) ^ 2 * wS W B τ R S u) ≤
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
    unfold wS; rw [Finset.prod_div_distrib, Finset.prod_pow]; exact le_of_eq (by ring)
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

end MaynardExpCluster
