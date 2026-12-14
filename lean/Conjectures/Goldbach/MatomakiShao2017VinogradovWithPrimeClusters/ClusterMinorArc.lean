import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.PolynomialFourierTransference
import Conjectures.Goldbach.PrimeLocalCompatibleColors
import Conjectures.Goldbach.VinogradovPolylogMinorSaving
import Conjectures.Goldbach.MatomakiShao2017VinogradovWithPrimeClusters.ClusterWeight
import Conjectures.Goldbach.MatomakiShao2017VinogradovWithPrimeClusters.ClusterDivisorMoment
import Conjectures.Goldbach.MatomakiShao2017VinogradovWithPrimeClusters.ClusterFourier
import Conjectures.Goldbach.MatomakiShao2017VinogradovWithPrimeClusters.ClusterMajorArc

/-!
Minor-arc Vaughan estimate, Fourier uniformity `cluster_nu_fourier_decay`, interval prime-cluster
lower bound `cluster_interval_prime_lower`, and interval unrestricted `wFull` upper bound
`cluster_interval_wFull_upper`.
-/

namespace MatomakiShao2017

open Finset BigOperators Real TZPS MaynardExpCluster PrimeLocalCompatibleColors

noncomputable section

lemma abs_yMaynard_le_one {K R W : ℕ} {B τ : ℝ}
    (hB : 0 ≤ B) (hτ : 0 ≤ τ) (hR : 2 ≤ R) (r : Fin K → ℕ) :
    |yMaynard W B τ R r| ≤ 1 := by
  rw [abs_of_nonneg (yMaynard_nonneg hB hR r)]
  by_cases hr : r ∈ TupleBox K R W
  · have hpos : ∀ i : Fin K, 1 ≤ r i := fun i => (mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp hr).1 i).1
    have hdec := yMaynard_dec (K := K) (W := W) (τ := τ) hB hR (fun _ => 1) r hpos
    simp only [one_mul] at hdec
    let oneTup : Fin K → ℕ := fun _ => 1
    have hone_tb : oneTup ∈ TupleBox K R W := Finset.mem_filter.mpr
      ⟨mem_SqfTupleBox_iff.mpr fun _ => ⟨le_rfl, (by omega : 1 ≤ R), squarefree_one, Nat.coprime_one_left _⟩,
       by simp [oneTup], by simp [oneTup]; omega⟩
    have hmwt1 : mwt W B τ R 1 = 1 := by
      rw [mwt_of_pos ⟨le_rfl, by simpa using Real.one_le_rpow (by exact_mod_cast (show 1 ≤ R by omega)) hτ,
        squarefree_one, Nat.coprime_one_left _⟩]
      simp
    have hy1 : yMaynard W B τ R oneTup = 1 := by
      unfold yMaynard; rw [ite_eq_left hone_tb]; exact Finset.prod_eq_one fun _ _ => hmwt1
    exact hdec.trans hy1.le
  · rw [yMaynard_supp hr]; norm_num

lemma k_le_D_of_bound {K D : ℕ} (hK : 1 ≤ K)
    (hD_K10 : (230 * (K : ℝ)) ^ 10 + 100 ≤ (D : ℝ)) : K ≤ D := by
  have hKR : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have h1 : (K : ℝ) ≤ (230 * (K : ℝ)) ^ 10 :=
    le_trans (by linarith) (le_self_pow₀ (by linarith) (by decide))
  exact_mod_cast (show (K : ℝ) ≤ (D : ℝ) by linarith)

lemma log_le_inv_rpow {u c : ℝ} (hu : 0 < u) (hc : 0 < c) :
    Real.log u ≤ (1 / c) * u ^ c := by
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu c)
  rw [Real.log_rpow hu] at h
  rw [one_div_mul_eq_div, le_div_iff₀' hc]
  linarith

lemma coprime_of_squarefree_prod {K : ℕ} {d : Fin K → ℕ}
    (hsq : Squarefree (∏ i : Fin K, d i)) {u v : Fin K} (huv : u ≠ v) :
    Nat.Coprime (d u) (d v) := by
  refine Nat.coprime_of_dvd fun p hp hpu hpv => hp.not_isUnit ?_
  have hdvd : d u * d v ∣ ∏ i : Fin K, d i := by
    have hmem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
    rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ u)]
    exact mul_dvd_mul_left (d u) (Finset.dvd_prod_of_mem d hmem)
  exact hsq p ((mul_dvd_mul hpu hpv).trans hdvd)

lemma pair_lcm_props {K R D : ℕ} {d e : Fin K → ℕ}
    (hd : d ∈ TupleBox K R (TZPS.primorial D))
    (he : e ∈ TupleBox K R (TZPS.primorial D))
    (hpair : ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v)) :
    let L : Fin K → ℕ := fun i => Nat.lcm (d i) (e i)
    let Lall := ∏ i : Fin K, L i
    (∀ i, 1 ≤ L i) ∧ (∀ i, Squarefree (L i)) ∧
    (∀ i, Nat.Coprime (L i) (TZPS.primorial D)) ∧
    (∀ u v : Fin K, u ≠ v → Nat.Coprime (L u) (L v)) ∧
    Squarefree Lall ∧ Nat.Coprime Lall (TZPS.primorial D) ∧
    Lall ≤ R ^ 2 ∧ Lall.totient = ∏ i : Fin K, (L i).totient := by
  intro L Lall
  have hdf := Finset.mem_filter.mp hd
  have hef := Finset.mem_filter.mp he
  have hds := mem_SqfTupleBox_iff.mp hdf.1
  have hes := mem_SqfTupleBox_iff.mp hef.1
  have hL1 : ∀ i, 1 ≤ L i := fun i => Nat.lcm_pos (hds i).1 (hes i).1
  have hLsq : ∀ i, Squarefree (L i) := fun i => by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpp
    have hd0 : d i ≠ 0 := Nat.ne_of_gt (hds i).1
    have he0 : e i ≠ 0 := Nat.ne_of_gt (hes i).1
    have hl0 : L i ≠ 0 := Nat.ne_of_gt (hL1 i)
    have h2 : 2 ≤ (L i).factorization p :=
      (Nat.Prime.pow_dvd_iff_le_factorization hp hl0).mp (pow_two p ▸ hpp)
    rw [Nat.factorization_lcm hd0 he0, Finsupp.sup_apply] at h2
    rcases le_max_iff.mp h2 with hle | hle
    · exact hp.not_isUnit ((hds i).2.2.1 p (pow_two p ▸ (Nat.Prime.pow_dvd_iff_le_factorization hp hd0).mpr hle))
    · exact hp.not_isUnit ((hes i).2.2.1 p (pow_two p ▸ (Nat.Prime.pow_dvd_iff_le_factorization hp he0).mpr hle))
  have hLW : ∀ i, Nat.Coprime (L i) (TZPS.primorial D) := fun i => (Nat.Coprime.mul_left (hds i).2.2.2 (hes i).2.2.2).coprime_dvd_left (Nat.lcm_dvd_mul _ _)
  have hLpair : ∀ u v : Fin K, u ≠ v → Nat.Coprime (L u) (L v) := fun u v huv =>
    (Nat.Coprime.mul_left ((Nat.Coprime.mul_right (coprime_of_squarefree_prod hdf.2.1 huv) (hpair u v huv)).coprime_dvd_right (Nat.lcm_dvd_mul _ _))
      ((Nat.Coprime.mul_right (hpair v u huv.symm).symm (coprime_of_squarefree_prod hef.2.1 huv)).coprime_dvd_right (Nat.lcm_dvd_mul _ _))).coprime_dvd_left (Nat.lcm_dvd_mul _ _)
  have hsq_all : ∀ s : Finset (Fin K), Squarefree (∏ i ∈ s, L i) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s his ih =>
      rw [Finset.prod_insert his, Nat.squarefree_mul_iff]
      exact ⟨Nat.Coprime.prod_right fun u hu => hLpair i u fun h => his (h ▸ hu), hLsq i, ih⟩
  have htot_all : ∀ s : Finset (Fin K), (∏ i ∈ s, L i).totient = ∏ i ∈ s, (L i).totient := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s his ih =>
      rw [Finset.prod_insert his, Finset.prod_insert his,
        Nat.totient_mul (Nat.Coprime.prod_right fun u hu => hLpair i u fun h => his (h ▸ hu)), ih]
  have hle : Lall ≤ R ^ 2 := by
    have h1 : Lall ≤ ∏ i : Fin K, (d i * e i) :=
      Finset.prod_le_prod' fun i _ => Nat.le_of_dvd (Nat.mul_pos (hds i).1 (hes i).1) (Nat.lcm_dvd_mul _ _)
    rw [Finset.prod_mul_distrib] at h1
    exact h1.trans (by rw [sq]; exact Nat.mul_le_mul hdf.2.2 hef.2.2)
  exact ⟨hL1, hLsq, hLW, hLpair, hsq_all Finset.univ, Nat.Coprime.prod_left fun i _ => hLW i, hle, htot_all Finset.univ⟩

lemma crt_tuple_class {K W b : ℕ} {L : Fin K → ℕ}
    (hW : 1 ≤ W) (hbW : b < W) (hL1 : ∀ i, 1 ≤ L i)
    (hLW : ∀ i, Nat.Coprime (L i) W)
    (hLpair : ∀ u v : Fin K, u ≠ v → Nat.Coprime (L u) (L v)) :
    ∃ xL : ℕ, xL < ∏ i : Fin K, L i ∧
      ∀ x : ℕ, (∀ i : Fin K, L i ∣ W * (x + i.val) + b) ↔ Nat.mod x (∏ i : Fin K, L i) = xL := by
  set Lall := ∏ i : Fin K, L i
  have hLpos : 1 ≤ Lall := Nat.succ_le_of_lt (Finset.prod_pos fun i _ => hL1 i)
  obtain ⟨aCRT, ha_lt, ha_iff⟩ := crt_shifted_system hW b (fun i => W * i.val) L hL1 hLW hLpair
  have ha_mod := (ha_iff aCRT).mpr (Nat.mod_eq_of_lt ha_lt)
  have haW : aCRT % W = b := ha_mod.1.trans (Nat.mod_eq_of_lt hbW)
  set xL := aCRT / W
  have hxL_lt : xL < Lall := Nat.div_lt_of_lt_mul ha_lt
  have ha_eq : aCRT = W * xL + b := by have hdm := Nat.div_add_mod aCRT W; dsimp only [xL]; omega
  refine ⟨xL, hxL_lt, fun x => ?_⟩
  have hstep : (W * x + b) % (W * Lall) = W * (Nat.mod x Lall) + b := by
    have h1 : W * x + b = (W * Lall) * (x / Lall) + (W * (x % Lall) + b) := by
      have := Nat.div_add_mod x Lall; nlinarith
    have h2 : W * (x % Lall) + b < W * Lall := by
      have := Nat.mod_lt x hLpos; nlinarith
    rw [h1, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt h2]; rfl
  have hwmod : (W * x + b) % W = b % W := by rw [Nat.mul_add_mod_self_left]
  have h1 := ha_iff (W * x + b)
  dsimp only [Lall] at hstep ⊢
  simp only [hwmod, true_and, hstep, ha_eq] at h1
  have hrew : (∀ i : Fin K, L i ∣ W * (x + i.val) + b) ↔ (∀ i : Fin K, L i ∣ W * x + b + W * i.val) := by
    refine forall_congr' fun i => ?_
    rw [show W * (x + i.val) + b = W * x + b + W * i.val by ring]
  rw [hrew, h1]
  exact ⟨fun h => Nat.eq_of_mul_eq_mul_left hW (Nat.add_right_cancel h), fun h => by rw [h]⟩

lemma crt_two_sqf {q Lall u xL : ℕ}
    (hq : 1 ≤ q) (hL1 : 1 ≤ Lall) (hLsq : Squarefree Lall) (hu : u < q) (hxL : xL < Lall)
    (hg : Nat.mod u (Nat.gcd q Lall) = Nat.mod xL (Nat.gcd q Lall)) :
    ∃ xStar : ℕ, xStar < Nat.lcm q Lall ∧
      Nat.mod xStar q = u ∧ Nat.mod xStar Lall = xL ∧
      ∀ x : ℕ, (Nat.mod x Lall = xL ∧ Nat.mod x q = u) ↔ Nat.mod x (Nat.lcm q Lall) = xStar := by
  set g := Nat.gcd q Lall
  set L0 := Lall / g
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left Lall hq
  have hg_dvd_q : g ∣ q := Nat.gcd_dvd_left q Lall
  have hg_dvd_L : g ∣ Lall := Nat.gcd_dvd_right q Lall
  have hL_eq : g * L0 = Lall := Nat.mul_div_cancel' hg_dvd_L
  have hL0_pos : 1 ≤ L0 := Nat.div_pos (Nat.le_of_dvd hL1 hg_dvd_L) hg_pos
  have hcop : Nat.Coprime q L0 := Nat.coprime_of_dvd fun p hp hpq hpL0 => hp.not_isUnit <|
    hLsq p (hL_eq ▸ mul_dvd_mul (Nat.dvd_gcd hpq (hL_eq ▸ dvd_mul_of_dvd_right hpL0 g)) hpL0)
  have hlcm_eq : Nat.lcm q Lall = q * L0 := by
    have h1 := Nat.gcd_mul_lcm q Lall
    nlinarith [hL_eq]
  let cr := Nat.chineseRemainder hcop u xL
  have hlt : cr.val < q * L0 := Nat.chineseRemainder_lt_mul hcop u xL (Nat.ne_of_gt hq) (Nat.ne_of_gt hL0_pos)
  have hcq : cr.val % q = u := Eq.trans cr.property.1 (Nat.mod_eq_of_lt hu)
  have hcL0 : cr.val ≡ xL [MOD L0] := cr.property.2
  have hcg : cr.val ≡ xL [MOD g] := (cr.property.1.of_dvd hg_dvd_q).trans hg
  have hcop_gL0 : Nat.Coprime g L0 := hcop.coprime_dvd_left hg_dvd_q
  have hcL_mod : cr.val ≡ xL [MOD Lall] := hL_eq ▸ (Nat.modEq_and_modEq_iff_modEq_mul hcop_gL0).mp ⟨hcg, hcL0⟩
  have hcL : cr.val % Lall = xL := Eq.trans hcL_mod (Nat.mod_eq_of_lt hxL)
  refine ⟨cr.val, hlcm_eq ▸ hlt, hcq, hcL, fun x => ?_⟩
  rw [hlcm_eq]
  change (x % Lall = xL ∧ x % q = u) ↔ x % (q * L0) = cr.val
  constructor
  · rintro ⟨hx1, hx2⟩
    have h1 : x ≡ cr.val [MOD q] := hx2.trans hcq.symm
    have hL_m : x ≡ cr.val [MOD Lall] := hx1.trans hcL.symm
    have h2 : x ≡ cr.val [MOD L0] := hL_m.of_dvd (hL_eq ▸ dvd_mul_left L0 g)
    have h12 : x ≡ cr.val [MOD q * L0] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
    exact Eq.trans h12 (Nat.mod_eq_of_lt hlt)
  · intro hx
    have hxm : x ≡ cr.val [MOD q * L0] := hx.trans (Nat.mod_eq_of_lt hlt).symm
    have h1 : x ≡ cr.val [MOD q] := hxm.of_dvd (dvd_mul_right q L0)
    have h2 : x ≡ cr.val [MOD L0] := hxm.of_dvd (dvd_mul_left L0 q)
    have h3 : x ≡ cr.val [MOD Lall] := hL_eq ▸ (Nat.modEq_and_modEq_iff_modEq_mul hcop_gL0).mp ⟨h1.of_dvd hg_dvd_q, h2⟩
    exact ⟨Eq.trans h3 hcL, Eq.trans h1 hcq⟩

lemma wExcl_expand_pair {K R D b : ℕ} {lam : (Fin K → ℕ) → ℝ} {j : Fin K}
    (hKD : K ≤ D) (x : ℕ) :
    let W := TZPS.primorial D
    let Tj := (TupleBox K R W).filter (fun d => d j = 1)
    wExcl K R W b lam j x = ∑ d ∈ Tj, ∑ e ∈ Tj,
      if (∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v)) ∧
         (∀ i : Fin K, Nat.lcm (d i) (e i) ∣ W * (x + i.val) + b) then lam d * lam e else 0 := by
  intro W Tj
  unfold wExcl
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun e he => ?_
  have hds := mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1
  have hes := mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
  by_cases hall : ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ W * (x + i.val) + b
  · have hd_all : ∀ i : Fin K, d i ∣ W * (x + i.val) + b := fun i => (Nat.dvd_lcm_left _ _).trans (hall i)
    have he_all : ∀ i : Fin K, e i ∣ W * (x + i.val) + b := fun i => (Nat.dvd_lcm_right _ _).trans (hall i)
    have hpair : ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) := fun u v huv =>
      coprime_of_dvd_W_shift hKD huv (hd_all u) (he_all v) (hds u).2.2.2
    rw [ite_eq_left hd_all, ite_eq_left he_all, ite_eq_left ⟨hpair, hall⟩]
  · conv_rhs => rw [ite_eq_right fun h => hall h.2]
    by_cases h1 : ∀ i : Fin K, d i ∣ W * (x + i.val) + b
    · have h2 : ¬ ∀ i : Fin K, e i ∣ W * (x + i.val) + b := fun h2 => hall fun i => Nat.lcm_dvd (h1 i) (h2 i)
      rw [ite_eq_left h1, ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

lemma wFull_expand_pair {K R D b : ℕ} {lam : (Fin K → ℕ) → ℝ}
    (hKD : K ≤ D) (x : ℕ) :
    let W := TZPS.primorial D
    wFull K R W b lam x = ∑ d ∈ TupleBox K R W, ∑ e ∈ TupleBox K R W,
      if (∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v)) ∧
         (∀ i : Fin K, Nat.lcm (d i) (e i) ∣ W * (x + i.val) + b) then lam d * lam e else 0 := by
  intro W
  unfold wFull
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun e he => ?_
  have hds := mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp hd).1
  have hes := mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp he).1
  by_cases hall : ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ W * (x + i.val) + b
  · have hd_all : ∀ i : Fin K, d i ∣ W * (x + i.val) + b := fun i => (Nat.dvd_lcm_left _ _).trans (hall i)
    have he_all : ∀ i : Fin K, e i ∣ W * (x + i.val) + b := fun i => (Nat.dvd_lcm_right _ _).trans (hall i)
    have hpair : ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) := fun u v huv =>
      coprime_of_dvd_W_shift hKD huv (hd_all u) (he_all v) (hds u).2.2.2
    rw [ite_eq_left hd_all, ite_eq_left he_all, ite_eq_left ⟨hpair, hall⟩]
  · conv_rhs => rw [ite_eq_right fun h => hall h.2]
    by_cases h1 : ∀ i : Fin K, d i ∣ W * (x + i.val) + b
    · have h2 : ¬ ∀ i : Fin K, e i ∣ W * (x + i.val) + b := fun h2 => hall fun i => Nat.lcm_dvd (h1 i) (h2 i)
      rw [ite_eq_left h1, ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

lemma sum_prime_sub_vonMangoldt_le {K R D b M : ℕ} {lam : (Fin K → ℕ) → ℝ} {j : Fin K}
    (hD2 : 2 ≤ D) (hR1 : 1 ≤ R) (hM2 : 2 ≤ M) (hb1 : 1 ≤ b) (hbW : b < TZPS.primorial D)
    (hjM : j.val < M)
    (hlam : ∑ d ∈ TupleBox K R (TZPS.primorial D), |lam d| ≤ (R : ℝ) ^ 5)
    (S : Finset ℕ) (hS : S ⊆ Finset.range M) (w : ℕ → ℂ) (hw : ∀ x, ‖w x‖ ≤ 1) :
    let W := TZPS.primorial D
    ‖∑ x ∈ S, (if (W * (x + j.val) + b).Prime ∧ R < W * (x + j.val) + b then
          ((Real.log ((W * (x + j.val) + b : ℕ) : ℝ) * wExcl K R W b lam j x : ℝ) : ℂ) else 0) * w x -
      ∑ x ∈ S, ((ArithmeticFunction.vonMangoldt (W * (x + j.val) + b) * wExcl K R W b lam j x : ℝ) : ℂ) * w x‖ ≤
      4 * (R : ℝ) ^ 11 * Real.sqrt ((3 * W * M : ℕ) : ℝ) * Real.log (3 * (W : ℝ) * (M : ℝ)) := by
  intro W
  obtain ⟨hW2, _, _⟩ := primorial_props hD2
  rw [← Finset.sum_sub_distrib]
  set fn : ℕ → ℕ := fun x => W * (x + j.val) + b
  have hfn_inj : Function.Injective fn := fun x y h => by dsimp [fn] at h; nlinarith
  have hfn_le : ∀ x ∈ S, fn x ≤ 3 * W * M := fun x hx => by
    have := Finset.mem_range.mp (hS hx); dsimp [fn]; nlinarith
  have hlog_nn : 0 ≤ Real.log (3 * (W : ℝ) * (M : ℝ)) := Real.log_nonneg (by
    have : (12 : ℝ) ≤ 3 * (W : ℝ) * (M : ℝ) := by exact_mod_cast (show 12 ≤ 3 * W * M by nlinarith)
    linarith)
  have hpt : ∀ x ∈ S,
      ‖(if (fn x).Prime ∧ R < fn x then ((Real.log ((fn x : ℕ) : ℝ) * wExcl K R W b lam j x : ℝ) : ℂ) else 0) * w x -
        ((ArithmeticFunction.vonMangoldt (fn x) * wExcl K R W b lam j x : ℝ) : ℂ) * w x‖ ≤
      (R : ℝ) ^ 10 * ((if fn x ≤ R then Real.log (3 * (W : ℝ) * (M : ℝ)) else 0) +
        (if ¬ (fn x).Prime then ArithmeticFunction.vonMangoldt (fn x) else 0)) := by
    intro x hx
    rw [← sub_mul, norm_mul]
    refine (mul_le_mul_of_nonneg_left (hw x) (norm_nonneg _)).trans ?_
    rw [mul_one]
    have hwx_nn : 0 ≤ wExcl K R W b lam j x := wExcl_nonneg _ _ _ _ _ _ x
    have hwx_le : wExcl K R W b lam j x ≤ (R : ℝ) ^ 10 := wExcl_le_pow10 hlam
    have hlam_nn : 0 ≤ ArithmeticFunction.vonMangoldt (fn x) := ArithmeticFunction.vonMangoldt_nonneg
    have hlam_le : ArithmeticFunction.vonMangoldt (fn x) ≤ Real.log (3 * (W : ℝ) * (M : ℝ)) :=
      ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast (show 0 < fn x by dsimp [fn]; omega))
        (by exact_mod_cast hfn_le x hx))
    by_cases hp : (fn x).Prime
    · by_cases hgt : R < fn x
      · rw [ite_eq_left ⟨hp, hgt⟩, ArithmeticFunction.vonMangoldt_apply_prime hp, sub_self, norm_zero]
        split_ifs <;> positivity
      · rw [ite_eq_right fun h => hgt h.2, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg hlam_nn hwx_nn), ite_eq_left (by omega : fn x ≤ R), ite_eq_right (not_not.mpr hp), add_zero, mul_comm]
        exact mul_le_mul hwx_le hlam_le hlam_nn (by positivity)
    · rw [ite_eq_right fun h => hp h.1, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hlam_nn hwx_nn), ite_eq_left hp, mul_comm]
      have hnon : 0 ≤ if fn x ≤ R then Real.log (3 * (W : ℝ) * (M : ℝ)) else 0 := by split_ifs <;> linarith
      exact (mul_le_mul_of_nonneg_right hwx_le hlam_nn).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hpt).trans ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  have hsmall_card : (S.filter (fun x => fn x ≤ R)).card ≤ R + 1 := by
    refine (Finset.card_le_card (t := Finset.range (R + 1)) (fun x hx => Finset.mem_range.mpr ?_)).trans (by simp)
    have := (Finset.mem_filter.mp hx).2; dsimp [fn] at this; nlinarith
  have hsmall : ∑ _x ∈ S.filter (fun x => fn x ≤ R), Real.log (3 * (W : ℝ) * (M : ℝ)) ≤
      2 * (R : ℝ) * Real.log (3 * (W : ℝ) * (M : ℝ)) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hR2 : ((S.filter (fun x => fn x ≤ R)).card : ℝ) ≤ 2 * (R : ℝ) := by exact_mod_cast (hsmall_card.trans (by omega))
    exact mul_le_mul_of_nonneg_right hR2 hlog_nn
  have hnp : ∑ x ∈ S.filter (fun x => ¬ (fn x).Prime), ArithmeticFunction.vonMangoldt (fn x) ≤
      2 * Real.sqrt ((3 * W * M : ℕ) : ℝ) * Real.log (3 * (W : ℝ) * (M : ℝ)) := by
    rw [← Finset.sum_image (f := ArithmeticFunction.vonMangoldt) (fun x _ y _ h => hfn_inj h)]
    have hsub : (S.filter (fun x => ¬ (fn x).Prime)).image fn ⊆ (Finset.Icc 1 (3 * W * M)).filter (fun n => ¬ n.Prime) := by
      intro n hn; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
      have hxf := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp [fn]; omega, hfn_le x hxf.1⟩, hxf.2⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg).trans ?_
    simpa [Nat.cast_mul] using sum_vonMangoldt_nonprime_Icc (X := 3 * W * M) (by nlinarith)
  have hR_ge1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
  have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt ((3 * W * M : ℕ) : ℝ) := by
    rw [Real.one_le_sqrt]; exact_mod_cast (show 1 ≤ 3 * W * M by nlinarith)
  have hR10_nn : (0 : ℝ) ≤ (R : ℝ) ^ 10 := by positivity
  have hsum_le : 2 * (R : ℝ) * Real.log (3 * (W : ℝ) * (M : ℝ)) +
      2 * Real.sqrt ((3 * W * M : ℕ) : ℝ) * Real.log (3 * (W : ℝ) * (M : ℝ)) ≤
      4 * (R : ℝ) * Real.sqrt ((3 * W * M : ℕ) : ℝ) * Real.log (3 * (W : ℝ) * (M : ℝ)) := by
    have h1 : (R : ℝ) ≤ (R : ℝ) * Real.sqrt ((3 * W * M : ℕ) : ℝ) := le_mul_of_one_le_right (by linarith) hsq_ge1
    have h2 : Real.sqrt ((3 * W * M : ℕ) : ℝ) ≤ (R : ℝ) * Real.sqrt ((3 * W * M : ℕ) : ℝ) := le_mul_of_one_le_left (by linarith) hR_ge1
    nlinarith
  exact (mul_le_mul_of_nonneg_left ((add_le_add hsmall hnp).trans hsum_le) hR10_nn).trans_eq (by ring)

lemma sum_wExcl_vonMangoldt_q1 {K R D b T : ℕ} {y : (Fin K → ℕ) → ℝ} {j : Fin K}
    {C_grh β : ℝ}
    (hD2 : 2 ≤ D) (hKD : K ≤ D) (hR1 : 1 ≤ R) (hT2 : 2 ≤ T) (hb1 : 1 ≤ b)
    (hbW : b < TZPS.primorial D) (hbc : Nat.Coprime b (TZPS.primorial D)) (hjT : j.val < T)
    (hlam : ∑ d ∈ TupleBox K R (TZPS.primorial D), |lambdaOfY K R (TZPS.primorial D) y d| ≤ (R : ℝ) ^ 5)
    (hC_grh : 0 < C_grh)
    (hgrh : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(Finset.sum ((Finset.range (X + 1)).filter (fun k => Nat.mod k q = Nat.mod a q))
        (fun k => ArithmeticFunction.vonMangoldt k)) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C_grh * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2) :
    let W := TZPS.primorial D
    let lam := lambdaOfY K R W y
    ‖(((W.totient : ℝ) / (W : ℝ) : ℝ) : ℂ) *
        ∑ x ∈ Finset.range T,
          ((ArithmeticFunction.vonMangoldt (W * (x + j.val) + b) * wExcl K R W b lam j x : ℝ) : ℂ) *
            phase (β * (x : ℝ)) -
      (Q2 R W j lam : ℂ) * ∑ x ∈ Finset.range T, phase (β * (x : ℝ))‖ ≤
      (R : ℝ) ^ 10 * (1 + 2 * Real.pi * (T : ℝ) * |β|) *
        (2 * C_grh * Real.sqrt ((3 * W * T : ℕ) : ℝ) *
          (Real.log (6 * (W : ℝ) * (R : ℝ) ^ 2 * (W : ℝ) * (T : ℝ))) ^ 2 +
          2 * Real.log (3 * (W : ℝ) * (T : ℝ)) + 4) := by
  intro W lam
  obtain ⟨hW2, _, _⟩ := primorial_props hD2
  set Tj := (TupleBox K R W).filter (fun d => d j = 1)
  have hWpos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast (show 0 < W by omega)
  have hφpos : (0 : ℝ) < (W.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (show 0 < W by omega)
  have hS_eq : ∑ x ∈ Finset.range T,
        ((ArithmeticFunction.vonMangoldt (W * (x + j.val) + b) * wExcl K R W b lam j x : ℝ) : ℂ) *
          phase (β * (x : ℝ)) =
      ∑ d ∈ Tj, ∑ e ∈ Tj,
        if hpair : ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then
          (lam d * lam e : ℂ) * ∑ x ∈ Finset.range T,
            (if ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ W * (x + i.val) + b then
              (ArithmeticFunction.vonMangoldt (W * (x + j.val) + b) : ℂ) else 0) * phase (β * (x : ℝ))
        else 0 := by
    have hinner : ∀ x : ℕ,
        ((ArithmeticFunction.vonMangoldt (W * (x + j.val) + b) * wExcl K R W b lam j x : ℝ) : ℂ) *
          phase (β * (x : ℝ)) =
        ∑ d ∈ Tj, ∑ e ∈ Tj,
          if hpair : ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then
            (lam d * lam e : ℂ) * ((if ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ W * (x + i.val) + b then
              (ArithmeticFunction.vonMangoldt (W * (x + j.val) + b) : ℂ) else 0) * phase (β * (x : ℝ)))
          else 0 := fun x => by
      rw [wExcl_expand_pair hKD x, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hp : ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v)
      · rw [dif_pos hp]; by_cases ha : ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ W * (x + i.val) + b
        · rw [ite_eq_left ⟨hp, ha⟩, ite_eq_left ha]; push_cast; ring
        · rw [ite_eq_right fun h => ha h.2, ite_eq_right ha]; simp
      · rw [dif_neg hp, ite_eq_right fun h => hp h.1, mul_zero, Complex.ofReal_zero, zero_mul]
    rw [Finset.sum_congr rfl fun x _ => hinner x, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hp : ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v)
    · rw [dif_pos hp, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by rw [dif_pos hp]
    · rw [dif_neg hp]; exact Finset.sum_eq_zero fun _ _ => dif_neg hp
  have hQ_eq : (Q2 R W j lam : ℂ) * ∑ x ∈ Finset.range T, phase (β * (x : ℝ)) =
      (((W.totient : ℝ) / (W : ℝ) : ℝ) : ℂ) *
      ∑ d ∈ Tj, ∑ e ∈ Tj,
        if hpair : ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then
          (lam d * lam e : ℂ) *
            ((((W : ℝ) / ((W * ∏ i : Fin K, Nat.lcm (d i) (e i)).totient : ℝ) : ℝ) : ℂ) *
              ∑ x ∈ Finset.range T, phase (β * (x : ℝ)))
        else 0 := by
    rw [← cPhi_one_eq_Q2 K R W j lam]; unfold cPhi
    rw [Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    by_cases hp : ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v)
    · obtain ⟨_, _, _, _, _, hLW, _, hLtot⟩ := pair_lcm_props (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp he).1 hp
      rw [dif_pos hp, ite_eq_left ⟨hp, fun _ => one_dvd _⟩, Nat.totient_mul hLW.symm, hLtot, Nat.cast_mul, Nat.cast_prod]
      have hne : (∏ i : Fin K, ((Nat.lcm (d i) (e i)).totient : ℝ)) ≠ 0 :=
        (Finset.prod_pos fun i _ => Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.lcm_pos
          (mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1 i).1
          (mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1 i).1))).ne'
      dsimp only [W] at hWpos hφpos ⊢
      have hWc : ((TZPS.primorial D : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hWpos.ne'
      have hφc : (((TZPS.primorial D).totient : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hφpos.ne'
      have hnec : (∏ i : Fin K, (((Nat.lcm (d i) (e i)).totient : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast hne
      push_cast; field_simp [hWc, hφc, hnec]
    · rw [dif_neg hp, ite_eq_right fun h => hp h.1, Complex.ofReal_zero, zero_mul, mul_zero]
  rw [hS_eq, hQ_eq, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hphi_le : (W.totient : ℝ) / (W : ℝ) ≤ 1 := (div_le_one hWpos).mpr (by exact_mod_cast Nat.totient_le W)
  refine (mul_le_of_le_one_left (norm_nonneg _) hphi_le).trans ?_
  rw [← Finset.sum_sub_distrib]
  set E := (1 + 2 * Real.pi * (T : ℝ) * |β|) *
    (2 * C_grh * Real.sqrt ((3 * W * T : ℕ) : ℝ) *
      (Real.log (6 * (W : ℝ) * (R : ℝ) ^ 2 * (W : ℝ) * (T : ℝ))) ^ 2 +
      2 * Real.log (3 * (W : ℝ) * (T : ℝ)) + 4)
  have hE_nn : 0 ≤ E := by
    have hlog1 : 0 ≤ Real.log (3 * (W : ℝ) * (T : ℝ)) := Real.log_nonneg (by
      exact_mod_cast (show 1 ≤ 3 * W * T by nlinarith))
    positivity
  have hpair_bd : ∀ d ∈ Tj, ‖∑ e ∈ Tj, (if hpair : ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then
        (lam d * lam e : ℂ) * ∑ x ∈ Finset.range T,
          (if ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ W * (x + i.val) + b then
            (ArithmeticFunction.vonMangoldt (W * (x + j.val) + b) : ℂ) else 0) * phase (β * (x : ℝ)) else 0) -
      (∑ e ∈ Tj, if hpair : ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then
        (lam d * lam e : ℂ) * ((((W : ℝ) / ((W * ∏ i : Fin K, Nat.lcm (d i) (e i)).totient : ℝ) : ℝ) : ℂ) *
          ∑ x ∈ Finset.range T, phase (β * (x : ℝ))) else 0)‖ ≤
      ∑ e ∈ Tj, |lam d| * |lam e| * E := fun d hd => by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e he => ?_)
    by_cases hp : ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v)
    · rw [dif_pos hp, dif_pos hp, ← mul_sub, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      set L : Fin K → ℕ := fun i => Nat.lcm (d i) (e i)
      set Lall := ∏ i : Fin K, L i
      obtain ⟨hL1, _, hLW, hLpair, _, _, hLle, _⟩ := pair_lcm_props (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp he).1 hp
      have hLpos : 1 ≤ Lall := Nat.succ_le_of_lt (Finset.prod_pos fun i _ => hL1 i)
      obtain ⟨xL, hxL_lt, hxL_iff⟩ := crt_tuple_class (by omega) hbW hL1 hLW hLpair
      have hLj : L j = 1 := by simp [L, (Finset.mem_filter.mp hd).2, (Finset.mem_filter.mp he).2]
      have hcop := coprime_shift_of_W_crt hKD hbc hLj hLW ((hxL_iff xL).mpr (Nat.mod_eq_of_lt hxL_lt))
      have hab := abel_prog_exp_sum hT2 hW2 hLpos hb1 hbW hjT hxL_lt hcop hC_grh hgrh (β := β)
      have hLleR : (Lall : ℝ) ≤ (R : ℝ) ^ 2 := by exact_mod_cast hLle
      have h1le_arg : (1 : ℝ) ≤ 6 * (W : ℝ) * (Lall : ℝ) * (W : ℝ) * (T : ℝ) := by
        have h1 : 1 ≤ W * Lall := Nat.mul_pos (by omega) hLpos
        have h2 : 1 ≤ W * T := Nat.mul_pos (by omega) (by omega)
        have h3 : (1 : ℝ) ≤ (6 * (W * Lall) * (W * T) : ℕ) := by exact_mod_cast (show 1 ≤ 6 * (W * Lall) * (W * T) by nlinarith)
        push_cast at h3; linarith
      have hlog_mono : (Real.log (6 * (W : ℝ) * (Lall : ℝ) * (W : ℝ) * (T : ℝ))) ^ 2 ≤
          (Real.log (6 * (W : ℝ) * (R : ℝ) ^ 2 * (W : ℝ) * (T : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (Real.log_nonneg h1le_arg)
          (Real.log_le_log (by positivity) (by
            have h6 : (0 : ℝ) ≤ 6 * (W : ℝ) * (W : ℝ) * (T : ℝ) := by positivity
            linarith [mul_le_mul_of_nonneg_right hLleR h6])) 2
      have hrew' : ∑ x ∈ Finset.range T,
            (if ∀ i : Fin K, L i ∣ W * (x + i.val) + b then
              (ArithmeticFunction.vonMangoldt (W * (x + j.val) + b) : ℂ) else 0) * phase (β * (x : ℝ)) =
          ∑ x ∈ Finset.range T,
            (if Nat.mod x Lall = xL then (ArithmeticFunction.vonMangoldt (W * (x + j.val) + b) : ℂ) else 0) *
              phase (β * (x : ℝ)) :=
        Finset.sum_congr rfl fun x _ => congrArg (· * _) (if_congr (hxL_iff x) rfl rfl)
      rw [hrew']
      have hterm_le := mul_le_mul_of_nonneg_left hlog_mono (show 0 ≤ 2 * C_grh * Real.sqrt ((3 * W * T : ℕ) : ℝ) by positivity)
      exact hab.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    · rw [dif_neg hp, dif_neg hp, sub_self, norm_zero]; positivity
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hpair_bd).trans ?_)
  have hsum_eq : ∑ d ∈ Tj, ∑ e ∈ Tj, |lam d| * |lam e| * E = (∑ d ∈ Tj, |lam d|) ^ 2 * E := by
    rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
    exact (Finset.sum_congr rfl fun _ _ => Finset.sum_mul _ _ _).symm
  rw [hsum_eq]
  have hTj_le : ∑ d ∈ Tj, |lam d| ≤ (R : ℝ) ^ 5 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _).trans hlam
  have hsq_le : (∑ d ∈ Tj, |lam d|) ^ 2 ≤ (R : ℝ) ^ 10 :=
    (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hTj_le 2).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_right hsq_le hE_nn).trans_eq (by dsimp [E]; ring)

set_option maxHeartbeats 800000 in
/-- Uniform Vaughan minor-arc bound for a single residue class `n ≡ a* (mod W * Lall)` on `Ioc 0 Xhi`. -/
lemma minor_arc_class_bound {W Lall aStar Xhi M q : ℕ} {α : ℝ} {a : ℤ} {N_v : ℕ}
    (hW : 2 ≤ W) (hL1 : 1 ≤ Lall) (ha_lt : aStar < W * Lall)
    (hM : 1000 ≤ M) (hXhi_ge : N_v ≤ Xhi) (hXhi_le : Xhi ≤ 3 * W * M) (hXhi_lo : M ≤ Xhi)
    (hq1 : 1 ≤ q) (hq_dir : (q : ℝ) ≤ (M : ℝ) ^ (2 / 5 : ℝ)) (ha_cop : IsCoprime a (q : ℤ))
    (hdir : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * ((Nat.floor ((M : ℝ) ^ (2 / 5 : ℝ)) : ℕ) : ℝ)))
    (hminor : (M : ℝ) ^ (1 / 10 : ℝ) < (q : ℝ) ∨ (M : ℝ) ^ (1 / 5 : ℝ) / ((q : ℝ) * (M : ℝ)) < |α - (a : ℝ) / (q : ℝ)|)
    (hL_le : (Lall : ℝ) ≤ (M : ℝ) ^ (1 / 500 : ℝ))
    (hM_big : 8 * (W : ℝ) ≤ (M : ℝ) ^ (1 / 25 : ℝ))
    (hv : ∀ (N : ℕ), N_v ≤ N → ∀ (θ : ℝ) (a' : ℤ) (q' : ℕ), 0 < q' → IsCoprime a' (q' : ℤ) →
      |θ - (a' : ℝ) / (q' : ℝ)| ≤ 1 / (q' : ℝ) ^ 2 → q' ≤ N →
      ‖OAI.Problem337.Vaughan.weightedSum (Finset.Ioc 0 N) (fun k => OAI.Problem337.VaughanBilinear.phase (θ * k))
        ArithmeticFunction.vonMangoldt‖ ≤
        16200 * (Real.log (N : ℝ)) ^ 4 * OAI.Problem337.Vaughan.approximationEnvelope (N : ℝ) (q' : ℝ)) :
    ‖∑ n ∈ (Finset.Ioc 0 Xhi).filter (fun n => Nat.mod n (W * Lall) = aStar),
      (ArithmeticFunction.vonMangoldt n : ℂ) * phase (α * (n : ℝ) / (W : ℝ))‖ ≤
      48600 * (3 * (W : ℝ)) * (Real.log (3 * (W : ℝ) * (M : ℝ))) ^ 4 * (M : ℝ) ^ (191 / 200 : ℝ) := by
  set modQ := W * Lall
  have hmodQ_pos : 1 ≤ modQ := Nat.mul_pos (by omega) hL1
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
  have hWpos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast (show 0 < W by omega)
  have hLpos : (0 : ℝ) < (Lall : ℝ) := by exact_mod_cast hL1
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have horth_exp : ∑ n ∈ (Finset.Ioc 0 Xhi).filter (fun n => Nat.mod n modQ = aStar),
        (ArithmeticFunction.vonMangoldt n : ℂ) * phase (α * (n : ℝ) / (W : ℝ)) =
      ((1 / (modQ : ℝ) : ℝ) : ℂ) * ∑ t ∈ Finset.range modQ,
        phase ((t : ℝ) * (aStar : ℝ) / (modQ : ℝ)) *
          OAI.Problem337.Vaughan.weightedSum (Finset.Ioc 0 Xhi)
            (fun k => OAI.Problem337.VaughanBilinear.phase ((α / (W : ℝ) - (t : ℝ) / (modQ : ℝ)) * (k : ℝ)))
            ArithmeticFunction.vonMangoldt := by
    simp only [OAI.Problem337.Vaughan.weightedSum, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hiff : (modQ : ℤ) ∣ (n : ℤ) - (aStar : ℤ) ↔ Nat.mod n modQ = aStar :=
      ⟨fun h => Eq.trans (Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr h).symm) (Nat.mod_eq_of_lt ha_lt),
       fun h => Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr (h.trans (Nat.mod_eq_of_lt ha_lt).symm)).symm⟩
    have hsum_t : ((1 / (modQ : ℝ) : ℝ) : ℂ) * ∑ t ∈ Finset.range modQ,
          phase ((t : ℝ) * (aStar : ℝ) / (modQ : ℝ)) * ((ArithmeticFunction.vonMangoldt n : ℂ) *
            OAI.Problem337.VaughanBilinear.phase ((α / (W : ℝ) - (t : ℝ) / (modQ : ℝ)) * (n : ℝ))) =
        (if (modQ : ℤ) ∣ (n : ℤ) - (aStar : ℤ) then (1 : ℂ) else 0) *
          ((ArithmeticFunction.vonMangoldt n : ℂ) * phase (α * (n : ℝ) / (W : ℝ))) := by
      rw [← phase_orthog hmodQ_pos ((n : ℤ) - (aStar : ℤ)), mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hvp : OAI.Problem337.VaughanBilinear.phase ((α / (W : ℝ) - (t : ℝ) / (modQ : ℝ)) * (n : ℝ)) =
          phase ((α / (W : ℝ) - (t : ℝ) / (modQ : ℝ)) * (n : ℝ)) := by
        unfold OAI.Problem337.VaughanBilinear.phase phase
        rw [Real.fourierChar_apply]; congr 1
      rw [hvp]
      have hph : phase ((t : ℝ) * (aStar : ℝ) / (modQ : ℝ)) * phase ((α / (W : ℝ) - (t : ℝ) / (modQ : ℝ)) * (n : ℝ)) =
          phase (-(t : ℝ) * (((n : ℤ) - (aStar : ℤ) : ℤ) : ℝ) / (modQ : ℝ)) * phase (α * (n : ℝ) / (W : ℝ)) := by
        rw [← phase_add, ← phase_add]; congr 1; push_cast; ring
      push_cast at hph ⊢; linear_combination (1 / (modQ : ℝ) : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ) * hph
    simp only [Finset.mul_sum] at hsum_t
    rw [hsum_t]
    by_cases h : Nat.mod n modQ = aStar <;> simp [h, hiff]
  rw [horth_exp, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  set Q_dir := Nat.floor ((M : ℝ) ^ (2 / 5 : ℝ))
  set Q_g := Nat.floor ((M : ℝ) ^ (17 / 20 : ℝ))
  have hM25_ge2 : (2 : ℝ) ≤ (M : ℝ) ^ (2 / 5 : ℝ) := by
    have h1 : (2 : ℝ) ^ 5 ≤ (M : ℝ) ^ 2 := by exact_mod_cast (show 32 ≤ M ^ 2 by nlinarith)
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hMpos.le] at h2
    norm_num at h2; exact h2
  have hQdir_1 : 1 ≤ Q_dir := Nat.le_floor (by linarith)
  have hQdir_half : (M : ℝ) ^ (2 / 5 : ℝ) / 2 ≤ (Q_dir : ℝ) := by
    have := Nat.lt_floor_add_one ((M : ℝ) ^ (2 / 5 : ℝ))
    have : (2 : ℝ) ≤ (Q_dir : ℝ) := by exact_mod_cast (Nat.le_floor hM25_ge2)
    linarith
  have hM17_ge : (M : ℝ) ^ (2 / 5 : ℝ) ≤ (M : ℝ) ^ (17 / 20 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
  have hQg_1 : 1 ≤ Q_g := Nat.le_floor (by linarith)
  have hQg_half : (M : ℝ) ^ (17 / 20 : ℝ) / 2 ≤ (Q_g : ℝ) := by
    have := Nat.lt_floor_add_one ((M : ℝ) ^ (17 / 20 : ℝ))
    have : (2 : ℝ) ≤ (Q_g : ℝ) := by exact_mod_cast (Nat.le_floor (hM25_ge2.trans hM17_ge))
    linarith
  set B := 48600 * (3 * (W : ℝ)) * (Real.log (3 * (W : ℝ) * (M : ℝ))) ^ 4 * (M : ℝ) ^ (191 / 200 : ℝ)
  have ht_bd : ∀ t ∈ Finset.range modQ,
      ‖phase ((t : ℝ) * (aStar : ℝ) / (modQ : ℝ)) *
        OAI.Problem337.Vaughan.weightedSum (Finset.Ioc 0 Xhi)
          (fun k => OAI.Problem337.VaughanBilinear.phase ((α / (W : ℝ) - (t : ℝ) / (modQ : ℝ)) * (k : ℝ)))
          ArithmeticFunction.vonMangoldt‖ ≤ B := by
    intro t _
    rw [norm_mul, norm_phase, one_mul]
    set θ := α / (W : ℝ) - (t : ℝ) / (modQ : ℝ)
    obtain ⟨ag, qg, hqg1, hqg_le, hag_cop, hdir_g⟩ := dirichlet_approx θ Q_g hQg_1
    have hqg_pos : (0 : ℝ) < (qg : ℝ) := by exact_mod_cast hqg1
    have hqg_le_X : qg ≤ Xhi := by
      have h1 : (qg : ℝ) ≤ (M : ℝ) ^ (17 / 20 : ℝ) := (by exact_mod_cast hqg_le : (qg : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
      have h2 : (M : ℝ) ^ (17 / 20 : ℝ) ≤ (M : ℝ) := (Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)).trans_eq (Real.rpow_one _)
      exact (show qg ≤ M by exact_mod_cast (h1.trans h2)).trans hXhi_lo
    have hdir_sq : |θ - (ag : ℝ) / (qg : ℝ)| ≤ 1 / (qg : ℝ) ^ 2 :=
      hdir_g.trans (div_le_div_of_nonneg_left zero_le_one (by positivity) (by
        have : (qg : ℝ) ≤ (Q_g : ℝ) := by exact_mod_cast hqg_le
        nlinarith))
    have hqg_gt : (M : ℝ) ^ (9 / 100 : ℝ) < (qg : ℝ) := by
      by_contra hle; push Not at hle
      have hαg : |α - ((t : ℝ) * (qg : ℝ) + (W : ℝ) * (Lall : ℝ) * (ag : ℝ)) / ((Lall : ℝ) * (qg : ℝ))| ≤
          (W : ℝ) / ((qg : ℝ) * (Q_g : ℝ)) := by
        have hrew : α - ((t : ℝ) * (qg : ℝ) + (W : ℝ) * (Lall : ℝ) * (ag : ℝ)) / ((Lall : ℝ) * (qg : ℝ)) =
            (W : ℝ) * (θ - (ag : ℝ) / (qg : ℝ)) := by dsimp [θ, modQ]; push_cast; field_simp [hWpos.ne', hLpos.ne', hqg_pos.ne']; ring
        rw [hrew, abs_mul, abs_of_pos hWpos]
        exact (mul_le_mul_of_nonneg_left hdir_g hWpos.le).trans_eq (by ring)
      set Nint : ℤ := ((t : ℤ) * (qg : ℤ) + (W : ℤ) * (Lall : ℤ) * ag) * (q : ℤ) - a * ((Lall : ℤ) * (qg : ℤ))
      have hdiff : |(Nint : ℝ)| / ((Lall : ℝ) * (qg : ℝ) * (q : ℝ)) ≤
          1 / ((q : ℝ) * (Q_dir : ℝ)) + (W : ℝ) / ((qg : ℝ) * (Q_g : ℝ)) := by
        have hrew : (Nint : ℝ) / ((Lall : ℝ) * (qg : ℝ) * (q : ℝ)) =
            (α - (a : ℝ) / (q : ℝ)) - (α - ((t : ℝ) * (qg : ℝ) + (W : ℝ) * (Lall : ℝ) * (ag : ℝ)) / ((Lall : ℝ) * (qg : ℝ))) := by
          dsimp [Nint]; push_cast; field_simp [hLpos.ne', hqg_pos.ne', hqpos.ne']; ring
        rw [← abs_of_pos (show 0 < (Lall : ℝ) * (qg : ℝ) * (q : ℝ) by positivity), ← abs_div, hrew]
        exact (abs_sub _ _).trans (add_le_add hdir hαg)
      have hN_le : |(Nint : ℝ)| ≤ (Lall : ℝ) * (qg : ℝ) / (Q_dir : ℝ) + (W : ℝ) * (Lall : ℝ) * (q : ℝ) / (Q_g : ℝ) := by
        have h1 := (div_le_iff₀ (show 0 < (Lall : ℝ) * (qg : ℝ) * (q : ℝ) by positivity)).mp hdiff
        have heq : (1 / ((q : ℝ) * (Q_dir : ℝ)) + (W : ℝ) / ((qg : ℝ) * (Q_g : ℝ))) * ((Lall : ℝ) * (qg : ℝ) * (q : ℝ)) =
            (Lall : ℝ) * (qg : ℝ) / (Q_dir : ℝ) + (W : ℝ) * (Lall : ℝ) * (q : ℝ) / (Q_g : ℝ) := by
          field_simp [hqpos.ne', hqg_pos.ne', (show (Q_dir : ℝ) ≠ 0 by exact_mod_cast Nat.ne_of_gt hQdir_1), (show (Q_g : ℝ) ≠ 0 by exact_mod_cast Nat.ne_of_gt hQg_1)]
        linarith
      have ht1 : (Lall : ℝ) * (qg : ℝ) / (Q_dir : ℝ) < 1 / 2 := by
        have h1 : (Lall : ℝ) * (qg : ℝ) / (Q_dir : ℝ) ≤ 2 * ((M : ℝ) ^ (1 / 500 : ℝ) * (M : ℝ) ^ (9 / 100 : ℝ)) / (M : ℝ) ^ (2 / 5 : ℝ) := by
          rw [div_le_div_iff₀ (by exact_mod_cast hQdir_1) (by positivity)]
          have hm := mul_le_mul hL_le hle hqg_pos.le (by positivity)
          have hm2 := mul_le_mul hm (show (M : ℝ) ^ (2 / 5 : ℝ) ≤ 2 * (Q_dir : ℝ) by linarith) (by positivity) (by positivity)
          linarith
        have h2 : (M : ℝ) ^ (1 / 500 : ℝ) * (M : ℝ) ^ (9 / 100 : ℝ) / (M : ℝ) ^ (2 / 5 : ℝ) = (M : ℝ) ^ (-(154 / 500 : ℝ)) := by
          rw [← Real.rpow_add hMpos, ← Real.rpow_sub hMpos]; norm_num
        have h3 : (M : ℝ) ^ (-(154 / 500 : ℝ)) ≤ (M : ℝ) ^ (-(1 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
        have h4 : (4 : ℝ) < (M : ℝ) ^ (1 / 4 : ℝ) := by
          have ha : (4 : ℝ) ^ 4 < (M : ℝ) := by exact_mod_cast (show 256 < M by omega)
          have hb := Real.rpow_lt_rpow (by positivity) ha (by norm_num : (0 : ℝ) < 1 / 4)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at hb; norm_num at hb; exact hb
        have h5 : (M : ℝ) ^ (-(1 / 4 : ℝ)) < 1 / 4 := by
          rw [Real.rpow_neg hMpos.le, ← one_div]; exact one_div_lt_one_div_of_lt (by norm_num) h4
        have h1' : (Lall : ℝ) * (qg : ℝ) / (Q_dir : ℝ) ≤ 2 * ((M : ℝ) ^ (1 / 500 : ℝ) * (M : ℝ) ^ (9 / 100 : ℝ) / (M : ℝ) ^ (2 / 5 : ℝ)) :=
          h1.trans_eq (by ring)
        linarith
      have ht2 : (W : ℝ) * (Lall : ℝ) * (q : ℝ) / (Q_g : ℝ) ≤ 1 / 4 := by
        have h1 : (W : ℝ) * (Lall : ℝ) * (q : ℝ) / (Q_g : ℝ) ≤
            2 * (((M : ℝ) ^ (1 / 25 : ℝ) / 8) * (M : ℝ) ^ (1 / 500 : ℝ) * (M : ℝ) ^ (2 / 5 : ℝ)) / (M : ℝ) ^ (17 / 20 : ℝ) := by
          rw [div_le_div_iff₀ (by exact_mod_cast hQg_1) (by positivity)]
          have hm := mul_le_mul (mul_le_mul (by linarith : (W : ℝ) ≤ (M : ℝ) ^ (1 / 25 : ℝ) / 8) hL_le hLpos.le (by positivity)) hq_dir hqpos.le (by positivity)
          have hm2 := mul_le_mul hm (show (M : ℝ) ^ (17 / 20 : ℝ) ≤ 2 * (Q_g : ℝ) by linarith) (by positivity) (by positivity)
          linarith
        have h2 : (M : ℝ) ^ (1 / 25 : ℝ) * (M : ℝ) ^ (1 / 500 : ℝ) * (M : ℝ) ^ (2 / 5 : ℝ) / (M : ℝ) ^ (17 / 20 : ℝ) =
            (M : ℝ) ^ (-(204 / 500 : ℝ)) := by
          rw [← Real.rpow_add hMpos, ← Real.rpow_add hMpos, ← Real.rpow_sub hMpos]; norm_num
        have h3 : (M : ℝ) ^ (-(204 / 500 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hM1 (by norm_num)
        have h1' : (W : ℝ) * (Lall : ℝ) * (q : ℝ) / (Q_g : ℝ) ≤ (1 / 4) * ((M : ℝ) ^ (1 / 25 : ℝ) * (M : ℝ) ^ (1 / 500 : ℝ) * (M : ℝ) ^ (2 / 5 : ℝ) / (M : ℝ) ^ (17 / 20 : ℝ)) := h1.trans_eq (by ring)
        linarith
      have hN0 : Nint = 0 := by
        have habs : |Nint| < 1 := by exact_mod_cast (show |(Nint : ℝ)| < 1 by linarith)
        exact abs_lt.mp habs |> fun ⟨h1, h2⟩ => by omega
      have heq_int : ((t : ℤ) * (qg : ℤ) + (W : ℤ) * (Lall : ℤ) * ag) * (q : ℤ) = a * ((Lall : ℤ) * (qg : ℤ)) := sub_eq_zero.mp hN0
      have hq_dvd : (q : ℤ) ∣ (Lall : ℤ) * (qg : ℤ) := ha_cop.symm.dvd_of_dvd_mul_left ⟨_, heq_int.symm.trans (mul_comm _ _)⟩
      have hq_le_prod : (q : ℝ) ≤ (Lall : ℝ) * (qg : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (Nat.mul_pos hL1 hqg1) (Int.ofNat_dvd.mp (by simpa using hq_dvd))
      rcases hminor with hq_big | hβ_big
      · have hprod_le : (Lall : ℝ) * (qg : ℝ) ≤ (M : ℝ) ^ (1 / 10 : ℝ) := by
          calc (Lall : ℝ) * (qg : ℝ) ≤ (M : ℝ) ^ (1 / 500 : ℝ) * (M : ℝ) ^ (9 / 100 : ℝ) := mul_le_mul hL_le hle hqg_pos.le (by positivity)
            _ = (M : ℝ) ^ (46 / 500 : ℝ) := by rw [← Real.rpow_add hMpos]; norm_num
            _ ≤ (M : ℝ) ^ (1 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
        linarith
      · have hfrac_eq : (a : ℝ) / (q : ℝ) = ((t : ℝ) * (qg : ℝ) + (W : ℝ) * (Lall : ℝ) * (ag : ℝ)) / ((Lall : ℝ) * (qg : ℝ)) := by
          have : (((t : ℤ) * (qg : ℤ) + (W : ℤ) * (Lall : ℤ) * ag) * (q : ℤ) : ℝ) = (a * ((Lall : ℤ) * (qg : ℤ)) : ℝ) := by exact_mod_cast heq_int
          push_cast at this; field_simp [hqpos.ne', hLpos.ne', hqg_pos.ne']; linarith
        rw [hfrac_eq] at hβ_big
        have hqm_gt : (M : ℝ) ^ (1 / 5 : ℝ) < (q : ℝ) * (M : ℝ) * ((W : ℝ) / ((qg : ℝ) * (Q_g : ℝ))) :=
          ((div_lt_iff₀' (mul_pos hqpos hMpos)).mp hβ_big).trans_le (mul_le_mul_of_nonneg_left hαg (mul_nonneg hqpos.le hMpos.le))
        have hqm_le : (q : ℝ) * (M : ℝ) * ((W : ℝ) / ((qg : ℝ) * (Q_g : ℝ))) ≤ (M : ℝ) ^ (1 / 5 : ℝ) := by
          have h1 : (q : ℝ) * (M : ℝ) * ((W : ℝ) / ((qg : ℝ) * (Q_g : ℝ))) ≤ (Lall : ℝ) * (M : ℝ) * (W : ℝ) / (Q_g : ℝ) := by
            have hQg_ne : (Q_g : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hQg_1
            have hstep := mul_le_mul_of_nonneg_right hq_le_prod (show 0 ≤ (M : ℝ) * ((W : ℝ) / ((qg : ℝ) * (Q_g : ℝ))) by positivity)
            rw [mul_assoc]
            refine hstep.trans_eq ?_
            field_simp [hqg_pos.ne', hQg_ne]
          have h2 : (Lall : ℝ) * (M : ℝ) * (W : ℝ) / (Q_g : ℝ) ≤
              2 * ((M : ℝ) ^ (1 / 500 : ℝ) * (M : ℝ) * ((M : ℝ) ^ (1 / 25 : ℝ) / 8)) / (M : ℝ) ^ (17 / 20 : ℝ) := by
            rw [div_le_div_iff₀ (by exact_mod_cast hQg_1) (by positivity)]
            have hm := mul_le_mul (mul_le_mul_of_nonneg_right hL_le hMpos.le) (by linarith : (W : ℝ) ≤ (M : ℝ) ^ (1 / 25 : ℝ) / 8) hWpos.le (by positivity)
            have hm2 := mul_le_mul hm (show (M : ℝ) ^ (17 / 20 : ℝ) ≤ 2 * (Q_g : ℝ) by linarith) (by positivity) (by positivity)
            linarith
          have h3 : (M : ℝ) ^ (1 / 500 : ℝ) * (M : ℝ) * (M : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) ^ (17 / 20 : ℝ) =
              (M : ℝ) ^ (96 / 500 : ℝ) := by
            rw [show (M : ℝ) ^ (1 / 500 : ℝ) * (M : ℝ) = (M : ℝ) ^ (1 / 500 : ℝ) * (M : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one],
              ← Real.rpow_add hMpos, ← Real.rpow_add hMpos, ← Real.rpow_sub hMpos]; norm_num
          have h4 : (M : ℝ) ^ (96 / 500 : ℝ) ≤ (M : ℝ) ^ (1 / 5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
          have h2' : (Lall : ℝ) * (M : ℝ) * (W : ℝ) / (Q_g : ℝ) ≤ (1 / 4) * ((M : ℝ) ^ (1 / 500 : ℝ) * (M : ℝ) * (M : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) ^ (17 / 20 : ℝ)) := h2.trans_eq (by ring)
          have hM15_nn : (0 : ℝ) ≤ (M : ℝ) ^ (1 / 5 : ℝ) := by positivity
          linarith
        linarith
    have hvg := hv Xhi hXhi_ge θ ag qg (by omega) hag_cop hdir_sq hqg_le_X
    have hXhiR_le : (Xhi : ℝ) ≤ 3 * (W : ℝ) * (M : ℝ) := by exact_mod_cast hXhi_le
    have hXhiR_pos : (0 : ℝ) < (Xhi : ℝ) := by exact_mod_cast (show 0 < Xhi by omega)
    have hlog_le : (Real.log (Xhi : ℝ)) ^ 4 ≤ (Real.log (3 * (W : ℝ) * (M : ℝ))) ^ 4 :=
      pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (show 1 ≤ Xhi by omega))) (Real.log_le_log hXhiR_pos hXhiR_le) 4
    have h3W1 : (1 : ℝ) ≤ 3 * (W : ℝ) := by exact_mod_cast (show 1 ≤ 3 * W by omega)
    have henv : OAI.Problem337.Vaughan.approximationEnvelope (Xhi : ℝ) (qg : ℝ) ≤ 3 * (3 * (W : ℝ)) * (M : ℝ) ^ (191 / 200 : ℝ) := by
      unfold OAI.Problem337.Vaughan.approximationEnvelope
      have he1 : (Xhi : ℝ) / Real.sqrt (qg : ℝ) ≤ (3 * (W : ℝ)) * (M : ℝ) ^ (191 / 200 : ℝ) := by
        have hsq : (M : ℝ) ^ (9 / 200 : ℝ) ≤ Real.sqrt (qg : ℝ) := by
          rw [Real.sqrt_eq_rpow]
          exact (by rw [← Real.rpow_mul hMpos.le]; norm_num : (M : ℝ) ^ (9 / 200 : ℝ) = ((M : ℝ) ^ (9 / 100 : ℝ)) ^ (1 / 2 : ℝ)) ▸
            Real.rpow_le_rpow (by positivity) hqg_gt.le (by norm_num)
        refine (div_le_div₀ (by positivity) hXhiR_le (by positivity) hsq).trans_eq ?_
        rw [mul_div_assoc, show (M : ℝ) / (M : ℝ) ^ (9 / 200 : ℝ) = (M : ℝ) ^ (191 / 200 : ℝ) by
          rw [show (M : ℝ) / (M : ℝ) ^ (9 / 200 : ℝ) = (M : ℝ) ^ (1 : ℝ) / (M : ℝ) ^ (9 / 200 : ℝ) by rw [Real.rpow_one],
            ← Real.rpow_sub hMpos]; norm_num]
      have he2 : (Xhi : ℝ) ^ (4 / 5 : ℝ) ≤ (3 * (W : ℝ)) * (M : ℝ) ^ (191 / 200 : ℝ) := by
        refine (Real.rpow_le_rpow hXhiR_pos.le hXhiR_le (by norm_num)).trans ?_
        rw [Real.mul_rpow (by positivity) hMpos.le]
        exact mul_le_mul ((Real.rpow_le_rpow_of_exponent_le h3W1 (by norm_num)).trans_eq (Real.rpow_one _))
          (Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)) (by positivity) (by positivity)
      have he3 : Real.sqrt ((Xhi : ℝ) * (qg : ℝ)) ≤ (3 * (W : ℝ)) * (M : ℝ) ^ (191 / 200 : ℝ) := by
        have hqg_m : (qg : ℝ) ≤ (M : ℝ) ^ (17 / 20 : ℝ) :=
          (by exact_mod_cast hqg_le : (qg : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
        rw [Real.sqrt_eq_rpow]
        refine (Real.rpow_le_rpow (by positivity) (mul_le_mul hXhiR_le hqg_m hqg_pos.le (by positivity)) (by norm_num)).trans ?_
        rw [mul_assoc, Real.mul_rpow (by positivity) (by positivity),
          show (M : ℝ) * (M : ℝ) ^ (17 / 20 : ℝ) = (M : ℝ) ^ (1 : ℝ) * (M : ℝ) ^ (17 / 20 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_add hMpos, ← Real.rpow_mul hMpos.le]
        exact mul_le_mul ((Real.rpow_le_rpow_of_exponent_le h3W1 (by norm_num)).trans_eq (Real.rpow_one _))
          (Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)) (by positivity) (by positivity)
      linarith
    exact hvg.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hlog_le (by norm_num)) henv
      (OAI.Problem337.Vaughan.approximationEnvelope_nonneg _ _ hXhiR_pos.le) (by positivity)).trans_eq (by ring))
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum ht_bd)) (by positivity)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel (by exact_mod_cast Nat.ne_of_gt hmodQ_pos), one_mul]


end

end MatomakiShao2017
