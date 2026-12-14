import Mathlib
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Interface
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PrepLemmas
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.DispersionPrep1
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.DispersionPrep2













namespace Conjectures.Goldbach.Maynard11over21

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section



section DispersionHelpers

lemma bumpFun_ne_zero_bounds {y Q : ℝ} (hQ : 0 < Q) (h : SwitchSqrt.bumpFun (y / Q) ≠ 0) :
    Q / 2 < y ∧ y < 5 / 2 * Q := by
  constructor
  · by_contra hle
    push Not at hle
    exact h (SwitchSqrt.bumpFun_eq_zero_of_le ((div_le_iff₀ hQ).mpr (by linarith)))
  · by_contra hge
    push Not at hge
    exact h (SwitchSqrt.bumpFun_eq_zero_of_ge ((le_div_iff₀ hQ).mpr (by linarith)))

lemma bumpC_ne_zero_bounds {y M : ℝ} (hM : 0 < M) (h : SwitchSqrt.bumpC (y / M) ≠ 0) :
    M / 2 < y ∧ y < 5 / 2 * M := by
  apply bumpFun_ne_zero_bounds hM
  intro h0
  exact h (by simp [SwitchSqrt.bumpC, h0])


lemma log_pow_le_z0Param {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 16 ≤ x → (Real.log x) ^ A ≤ C * z0Param x := by
  have hlog16 : 1 < Real.log (16 : ℝ) := by
    have h1 : Real.exp 1 < 16 := by have := Real.exp_one_lt_d9; linarith
    simpa using Real.log_lt_log (Real.exp_pos 1) h1
  have hloglog16_pos : 0 < Real.log (Real.log (16 : ℝ)) := Real.log_pos hlog16

  have ho : Tendsto (fun t : ℝ => (Real.log t) ^ (4 : ℝ) / t ^ (1 : ℝ)) atTop (𝓝 0) := by
    have h1 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < (1 : ℝ) / 4 by norm_num)).tendsto_div_nhds_zero
    have h2 : Tendsto (fun t : ℝ => (Real.log t / t ^ ((1 : ℝ) / 4)) ^ (4 : ℝ))
        atTop (𝓝 ((0 : ℝ) ^ (4 : ℝ))) :=
      Tendsto.rpow_const h1 (Or.inr (by norm_num))
    rw [Real.zero_rpow (by norm_num)] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    rw [Real.div_rpow (Real.log_nonneg ht.le) (Real.rpow_nonneg (by linarith) _),
        ← Real.rpow_mul (by linarith)]
    norm_num
  have hlt_ev := ho.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / A by positivity))
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hlt_ev
  let X₀ : ℝ := max 16 (Real.exp (max 2 T₀))
  have hX₀_ge16 : 16 ≤ X₀ := le_max_left _ _
  have hz0_ge1 : ∀ x : ℝ, 16 ≤ x → 1 ≤ z0Param x := by
    intro x hx
    unfold z0Param
    have hlogx : 1 < Real.log x := hlog16.trans_le (Real.log_le_log (by norm_num) hx)
    have hll : 0 < Real.log (Real.log x) := Real.log_pos hlogx
    exact Real.one_le_rpow (by linarith) (by positivity)
  refine ⟨max 1 ((Real.log X₀) ^ A), by positivity, ?_⟩
  intro x hx
  by_cases hbig : X₀ ≤ x
  · have hlogx_ge_T : max 2 T₀ ≤ Real.log x := by
      have h1 : Real.exp (max 2 T₀) ≤ x := (le_max_right 16 _).trans hbig
      simpa using Real.log_le_log (Real.exp_pos _) h1
    have ht_ge2 : 2 ≤ Real.log x := (le_max_left _ _).trans hlogx_ge_T
    have ht_geT : T₀ ≤ Real.log x := (le_max_right _ _).trans hlogx_ge_T
    have hlt := hT₀ (Real.log x) ht_geT
    rw [Real.rpow_one] at hlt
    have hll_pos : 0 < Real.log (Real.log x) := Real.log_pos (by linarith)
    have h4eq : (Real.log (Real.log x)) ^ (4 : ℝ) = (Real.log (Real.log x)) ^ 4 := by
      rw [← Real.rpow_natCast]; norm_num
    rw [h4eq] at hlt
    have hexp_le : A * Real.log (Real.log x) ≤ Real.log x / (Real.log (Real.log x)) ^ 3 := by
      have hmul : (Real.log (Real.log x)) ^ 4 < (1 / A) * Real.log x :=
        (div_lt_iff₀ (by linarith)).mp hlt
      rw [le_div_iff₀ (pow_pos hll_pos 3)]
      have hpow4 : A * Real.log (Real.log x) * (Real.log (Real.log x)) ^ 3 =
          A * (Real.log (Real.log x)) ^ 4 := by ring
      rw [hpow4]
      have hA_mul := mul_lt_mul_of_pos_left hmul hA
      rw [← mul_assoc, mul_one_div_cancel hA.ne', one_mul] at hA_mul
      exact hA_mul.le
    have h1 : (Real.log x) ^ A ≤ z0Param x := by
      unfold z0Param
      rw [Real.rpow_def_of_pos (by linarith : 0 < Real.log x),
          Real.rpow_def_of_pos (by linarith : 0 < x), mul_comm (Real.log (Real.log x)) A,
          mul_one_div]
      exact Real.exp_le_exp.mpr hexp_le
    exact h1.trans (le_mul_of_one_le_left (by linarith [hz0_ge1 x hx]) (le_max_left _ _))
  · have hxle : x ≤ X₀ := (not_le.mp hbig).le
    have h1 : (Real.log x) ^ A ≤ (Real.log X₀) ^ A :=
      Real.rpow_le_rpow (Real.log_nonneg (by linarith)) (Real.log_le_log (by linarith) hxle) hA.le
    exact h1.trans ((le_max_right 1 _).trans (le_mul_of_one_le_right (by positivity) (hz0_ge1 x hx)))

lemma totient_mul_le_mul (a b : ℕ) : (a * b).totient ≤ a.totient * b := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  have ha0 : 0 < a := Nat.pos_of_ne_zero ha
  have hb0 : 0 < b := Nat.pos_of_ne_zero hb
  rw [Nat.totient_eq_card_coprime, Nat.totient_eq_card_coprime]
  set S := (Finset.range (a * b)).filter (fun k => Nat.Coprime (a * b) k)
  set T := ((Finset.range a).filter (fun r => Nat.Coprime a r)) ×ˢ Finset.range b
  have hcardT : T.card = ((Finset.range a).filter (fun r => Nat.Coprime a r)).card * b := by
    rw [Finset.card_product, Finset.card_range]
  rw [← hcardT]
  refine Finset.card_le_card_of_injOn (fun k => (k % a, k / a)) ?_ ?_
  · intro k hk
    obtain ⟨hk_lt, hk_cop⟩ := Finset.mem_filter.mp hk
    rw [Finset.mem_range] at hk_lt
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt k ha0), ?_⟩,
      Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul ha0).mpr (by rw [mul_comm]; exact hk_lt))⟩
    have hcop_a : Nat.Coprime a k := hk_cop.coprime_dvd_left (dvd_mul_right a b)
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hcop_a.symm.gcd_eq_one
  · intro k₁ _ k₂ _ h
    simp only [Prod.mk.injEq] at h
    have h1 := Nat.div_add_mod k₁ a
    have h2 := Nat.div_add_mod k₂ a
    rw [← h1, ← h2, h.1, h.2]



lemma one_sub_sum_inv_primeFactors_le_totient_div :
    ∀ n : ℕ, 1 ≤ n →
      1 - (∑ p ∈ n.primeFactors, (1 : ℝ) / (p : ℝ)) ≤ (n.totient : ℝ) / (n : ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hn1 : n = 1
    · subst hn1; simp
    have hngt1 : 1 < n := by omega
    let p : ℕ := n.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpdvd : p ∣ n := Nat.minFac_dvd n
    let k : ℕ := n.factorization p
    have hk_pos : 1 ≤ k := Nat.Prime.factorization_pos_of_dvd hp (by omega) hpdvd
    have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
    let m : ℕ := n / p ^ k
    have hnm : p ^ k * m = n := Nat.mul_div_cancel' hpk_dvd
    have hm_pos : 1 ≤ m := by
      by_contra hm0; push Not at hm0
      have : m = 0 := Nat.lt_one_iff.mp hm0
      rw [this, mul_zero] at hnm; omega
    have hcop : Nat.Coprime (p ^ k) m := by
      have hnp : ¬ p ∣ m := by
        intro hpm
        have hpk1 : p ^ (k + 1) ∣ n := by
          obtain ⟨t, ht⟩ := hpm
          refine ⟨t, ?_⟩
          calc n = p ^ k * m := hnm.symm
            _ = p ^ k * (p * t) := by rw [ht]
            _ = p ^ (k + 1) * t := by rw [pow_succ]; ring
        have hle := (hp.pow_dvd_iff_le_factorization (by omega : n ≠ 0)).mp hpk1
        omega
      exact (hp.coprime_iff_not_dvd.mpr hnp).pow_left k
    have hm_lt : m < n := by
      have hp2 : 2 ≤ p ^ k := by
        calc 2 ≤ p := hp.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk_pos
      nlinarith
    have hih := ih m hm_lt hm_pos
    have htot_eq : (n.totient : ℝ) / (n : ℝ) =
        (1 - (1 : ℝ) / (p : ℝ)) * ((m.totient : ℝ) / (m : ℝ)) := by
      have htot_mul : n.totient = (p ^ k).totient * m.totient := by
        rw [← hnm]; exact Nat.totient_mul hcop
      have htot_pk : (p ^ k).totient = p ^ (k - 1) * (p - 1) := Nat.totient_prime_pow hp hk_pos
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
      have hpk_split : (p : ℝ) ^ k = (p : ℝ) ^ (k - 1) * (p : ℝ) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := Nat.cast_sub hp.one_le
      rw [htot_mul, htot_pk, ← hnm]
      push_cast
      rw [hpk_split, hp1]
      have hpk1_ne : (p : ℝ) ^ (k - 1) ≠ 0 := by positivity
      field_simp [hp_pos.ne', hm_posR.ne', hpk1_ne]
    have hp_not_m : p ∉ m.primeFactors := by
      intro hmem
      have hpd : p ∣ m := Nat.dvd_of_mem_primeFactors hmem
      have h1 : p ∣ Nat.gcd (p ^ k) m := Nat.dvd_gcd (dvd_pow_self p (by omega)) hpd
      rw [hcop.gcd_eq_one] at h1
      exact hp.ne_one (Nat.dvd_one.mp h1)
    have hsub : insert p m.primeFactors ⊆ n.primeFactors := by
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hqm
      · exact Nat.mem_primeFactors.mpr ⟨hp, hpdvd, by omega⟩
      · exact Nat.mem_primeFactors.mpr
          ⟨Nat.prime_of_mem_primeFactors hqm,
            (Nat.dvd_of_mem_primeFactors hqm).trans ⟨p ^ k, by rw [mul_comm]; exact hnm.symm⟩,
            by omega⟩
    have hsum_le : (1 : ℝ) / (p : ℝ) + ∑ q ∈ m.primeFactors, (1 : ℝ) / (q : ℝ) ≤
        ∑ q ∈ n.primeFactors, (1 : ℝ) / (q : ℝ) := by
      rw [← Finset.sum_insert (f := fun q : ℕ => (1 : ℝ) / (q : ℝ)) hp_not_m]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have ha_nn : (0 : ℝ) ≤ (1 : ℝ) / (p : ℝ) := by positivity
    have ha_le1 : (1 : ℝ) / (p : ℝ) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast hp.pos)]; exact_mod_cast hp.one_le
    have hb_nn : (0 : ℝ) ≤ ∑ q ∈ m.primeFactors, (1 : ℝ) / (q : ℝ) :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    rw [htot_eq]
    have hmul := mul_le_mul_of_nonneg_left hih (by linarith : (0 : ℝ) ≤ 1 - (1 : ℝ) / (p : ℝ))
    have hprod : 0 ≤ ((1 : ℝ) / (p : ℝ)) * (∑ q ∈ m.primeFactors, (1 : ℝ) / (q : ℝ)) :=
      mul_nonneg ha_nn hb_nn
    linarith

lemma primeFactors_card_le_log {n : ℕ} (hn : 1 ≤ n) :
    (n.primeFactors.card : ℝ) ≤ 2 * Real.log (n : ℝ) + 1 := by
  have h2pow : 2 ^ n.primeFactors.card ≤ n := by
    calc 2 ^ n.primeFactors.card
        = ∏ _p ∈ n.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ n.primeFactors, p :=
          Finset.prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
      _ ≤ n := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)
  have h2powR : ((2 : ℝ) ^ n.primeFactors.card) ≤ (n : ℝ) := by exact_mod_cast h2pow
  have hlog := Real.log_le_log (by positivity) h2powR
  rw [Real.log_pow] at hlog
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hcard_nn : (0 : ℝ) ≤ (n.primeFactors.card : ℝ) := Nat.cast_nonneg _
  nlinarith

lemma totient_mul_ratio_close_of_rough {a r : ℕ} (ha : 1 ≤ a) (hr : 1 ≤ r)
    {z : ℝ} (hz : 1 ≤ z) (hrough : IsRoughGt z r) :
    0 ≤ 1 - ((a * r).totient : ℝ) / ((a.totient : ℝ) * (r : ℝ)) ∧
    1 - ((a * r).totient : ℝ) / ((a.totient : ℝ) * (r : ℝ)) ≤ (2 * Real.log (r : ℝ) + 1) / z := by
  have ha_tot : 0 < a.totient := Nat.totient_pos.mpr ha
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have ha_totR : (0 : ℝ) < (a.totient : ℝ) := by exact_mod_cast ha_tot
  have hle1 : ((a * r).totient : ℝ) / ((a.totient : ℝ) * (r : ℝ)) ≤ 1 := by
    rw [div_le_one (mul_pos ha_totR hr_pos)]
    exact_mod_cast totient_mul_le_mul a r
  have hge_r : (r.totient : ℝ) / (r : ℝ) ≤ ((a * r).totient : ℝ) / ((a.totient : ℝ) * (r : ℝ)) := by
    rw [div_le_div_iff₀ hr_pos (mul_pos ha_totR hr_pos)]
    have hmul := ExceptionalModuli.totient_mul_ge a r
    have hmulR : (a.totient : ℝ) * (r.totient : ℝ) ≤ ((a * r).totient : ℝ) := by exact_mod_cast hmul
    nlinarith
  have htot_r := one_sub_sum_inv_primeFactors_le_totient_div r hr
  have hsum_bd : (∑ p ∈ r.primeFactors, (1 : ℝ) / (p : ℝ)) ≤ (r.primeFactors.card : ℝ) / z := by
    calc (∑ p ∈ r.primeFactors, (1 : ℝ) / (p : ℝ))
        ≤ ∑ _p ∈ r.primeFactors, (1 : ℝ) / z := by
          apply Finset.sum_le_sum; intro p hp
          have hpz : z < (p : ℝ) := hrough p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
          exact one_div_le_one_div_of_le (by linarith) hpz.le
      _ = (r.primeFactors.card : ℝ) / z := by simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hpf := primeFactors_card_le_log hr
  have hdiv_le : (r.primeFactors.card : ℝ) / z ≤ (2 * Real.log (r : ℝ) + 1) / z :=
    div_le_div_of_nonneg_right hpf (by linarith)
  exact ⟨by linarith, by linarith⟩


lemma sum_inv_sq_rough_le {z : ℝ} (hz : 2 ≤ z) (X : ℕ) :
    (∑ p ∈ (Finset.Icc 1 X).filter (fun p : ℕ => p.Prime ∧ z < (p : ℝ)),
      (1 : ℝ) / ((p : ℝ) ^ 2)) ≤ 2 / z := by
  let k : ℕ := max 2 (⌊z⌋₊ + 1)
  have hk2 : 2 ≤ k := le_max_left 2 _
  have hzk : z < (k : ℝ) := by
    have h1 : z < (⌊z⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one z
    have h2 : ((⌊z⌋₊ + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right 2 (⌊z⌋₊ + 1)
    push_cast at h2; linarith
  have hsub : (Finset.Icc 1 X).filter (fun p : ℕ => p.Prime ∧ z < (p : ℝ)) ⊆ Finset.Icc k X := by
    intro p hp
    obtain ⟨hpI, _, hpz⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_Icc.mpr ⟨?_, (Finset.mem_Icc.mp hpI).2⟩
    have hfl : ⌊z⌋₊ + 1 ≤ p := by
      have : ⌊z⌋₊ < p := (Nat.floor_lt (by linarith)).mpr hpz
      omega
    have hp2 : 2 ≤ p := by
      have : (2 : ℝ) < (p : ℝ) := lt_of_le_of_lt hz hpz
      exact_mod_cast this.le
    exact max_le hp2 hfl
  have hstep1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1 : ℝ) / ((p : ℝ) ^ 2))
    hsub (fun _ _ _ => by positivity)
  have htele : ∀ n : ℕ, k ≤ n →
      (∑ p ∈ Finset.Icc k n, (1 : ℝ) / ((p : ℝ) ^ 2)) ≤ 1 / ((k - 1 : ℕ) : ℝ) - 1 / (n : ℝ) := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ m ih =>
      intro hkm
      by_cases heq : k = m + 1
      · rw [← heq]
        simp only [Finset.Icc_self, Finset.sum_singleton]
        have hkpos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
        have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := Nat.cast_sub (by omega)
        have hsub_eq : (1 : ℝ) / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) = 1 / (((k : ℝ) - 1) * (k : ℝ)) := by
          rw [hkm1]; field_simp [show (k : ℝ) - 1 ≠ 0 by linarith, hkR.ne']; ring
        rw [hsub_eq]
        exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
      · have hle : k ≤ m := by omega
        have hsplit : Finset.Icc k (m + 1) = insert (m + 1) (Finset.Icc k m) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnotmem : m + 1 ∉ Finset.Icc k m := by simp
        rw [hsplit, Finset.sum_insert hnotmem]
        have him := ih hle
        have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hterm : (1 : ℝ) / (((m + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
          have hsub_eq : (1 : ℝ) / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) = 1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
            field_simp [hmpos.ne', hm1pos.ne']; push_cast; ring
          rw [hsub_eq]
          exact one_div_le_one_div_of_le (by positivity) (by push_cast; nlinarith)
        linarith
  by_cases hX : k ≤ X
  · have h2 := hstep1.trans (htele X hX)
    have hXnn : (0 : ℝ) ≤ 1 / (X : ℝ) := by positivity
    have hk1_ge : z / 2 ≤ ((k - 1 : ℕ) : ℝ) := by
      have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := Nat.cast_sub (by omega)
      rw [hkm1]; linarith
    have hdiv : 1 / ((k - 1 : ℕ) : ℝ) ≤ 2 / z := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    linarith
  · have hemp : Finset.Icc k X = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty] at hstep1
    exact hstep1.trans (by positivity)



lemma sum_shift_divisors_rect_le {a : ℤ} {N : ℝ} {X_m X_b X_max : ℕ}
    (hXmax : 1 ≤ X_max) (hXb_add : X_b + a.natAbs ≤ X_max)
    (hmn_le : ∀ m ∈ Finset.Icc 1 X_m, ∀ n ∈ dyadicIoc N, 1 ≤ m * n ∧ m * n ≤ X_b)
    (j : ℕ) :
    (∑ m ∈ Finset.Icc 1 X_m, ∑ n ∈ dyadicIoc N,
      if ((m * n : ℕ) : ℤ) ≠ a then ((((m * n : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ j else 0) ≤
      2 * (X_max : ℝ) * (Real.log (X_max : ℝ) + 1) ^ (2 ^ (2 * j) + 2) := by
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (X_max : ℝ) + 1 := by
    have : (0 : ℝ) ≤ Real.log (X_max : ℝ) := Real.log_nonneg (by exact_mod_cast hXmax)
    linarith
  let Bset := (Finset.Icc 1 X_b).filter (fun b : ℕ => (b : ℤ) ≠ a)
  have hgroup : (∑ m ∈ Finset.Icc 1 X_m, ∑ n ∈ dyadicIoc N,
      if ((m * n : ℕ) : ℤ) ≠ a then ((((m * n : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ j else 0) ≤
      ∑ b ∈ Bset, (b.divisors.card : ℝ) * ((((b : ℤ) - a).natAbs.divisors.card : ℝ) ^ j) := by
    rw [← Finset.sum_product']
    have hmap : ∀ mn ∈ Finset.Icc 1 X_m ×ˢ dyadicIoc N,
        (if ((mn.1 * mn.2 : ℕ) : ℤ) ≠ a then ((((mn.1 * mn.2 : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ j else 0) =
        ∑ b ∈ Bset, if mn.1 * mn.2 = b then ((((b : ℤ) - a).natAbs.divisors.card : ℝ) ^ j) else 0 := by
      intro mn hmn
      obtain ⟨hm, hn⟩ := Finset.mem_product.mp hmn
      have hmb := hmn_le mn.1 hm mn.2 hn
      by_cases hne : ((mn.1 * mn.2 : ℕ) : ℤ) ≠ a
      · rw [ite_eq_left hne]
        have hmem : mn.1 * mn.2 ∈ Bset :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hmb, hne⟩
        symm
        rw [Finset.sum_eq_single (mn.1 * mn.2) (fun b _ hb => ite_eq_right (Ne.symm hb)) (fun h => absurd hmem h)]
        rw [ite_eq_left rfl]
      · rw [ite_eq_right hne]
        symm; apply Finset.sum_eq_zero; intro b hb
        split_ifs with heq
        · exfalso; exact (Finset.mem_filter.mp hb).2 (heq ▸ not_ne_iff.mp hne)
        · rfl
    rw [Finset.sum_congr rfl hmap, Finset.sum_comm]
    apply Finset.sum_le_sum; intro b hb
    have hb1 : 1 ≤ b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hcard : ((Finset.Icc 1 X_m ×ˢ dyadicIoc N).filter (fun mn => mn.1 * mn.2 = b)).card ≤ b.divisors.card := by
      refine Finset.card_le_card_of_injOn (fun mn => mn.1) ?_ ?_
      · intro mn hmn
        obtain ⟨_, heq⟩ := Finset.mem_filter.mp hmn
        exact Nat.mem_divisors.mpr ⟨⟨mn.2, heq.symm⟩, by omega⟩
      · intro p₁ hp₁ p₂ hp₂ h1
        have he1 := (Finset.mem_filter.mp hp₁).2
        have he2 := (Finset.mem_filter.mp hp₂).2
        have hp1_pos : 0 < p₁.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1).1
        ext
        · exact h1
        · exact Nat.eq_of_mul_eq_mul_left hp1_pos (by dsimp only at h1; rw [he1, ← he2, ← h1])
    exact_mod_cast hcard
  have hshift_2j : (∑ b ∈ Bset, ((((b : ℤ) - a).natAbs.divisors.card : ℝ) ^ (2 * j))) ≤
      2 * (X_max : ℝ) * (Real.log (X_max : ℝ) + 1) ^ (2 ^ (2 * j)) := by
    let Bpos := Bset.filter (fun b : ℕ => a < (b : ℤ))
    let Bneg := Bset.filter (fun b : ℕ => (b : ℤ) < a)
    have hsplit : (∑ b ∈ Bset, ((((b : ℤ) - a).natAbs.divisors.card : ℝ) ^ (2 * j))) =
        (∑ b ∈ Bpos, ((((b : ℤ) - a).natAbs.divisors.card : ℝ) ^ (2 * j))) +
        (∑ b ∈ Bneg, ((((b : ℤ) - a).natAbs.divisors.card : ℝ) ^ (2 * j))) := by
      have hun : Bset = Bpos ∪ Bneg := by
        ext b; simp only [Bpos, Bneg, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hb
          rcases lt_or_gt_of_ne (Finset.mem_filter.mp hb).2 with hlt | hgt
          · exact Or.inr ⟨hb, hlt⟩
          · exact Or.inl ⟨hb, hgt⟩
        · rintro (⟨hb, _⟩ | ⟨hb, _⟩) <;> exact hb
      have hdisj : Disjoint Bpos Bneg := by
        rw [Finset.disjoint_left]; intro b h1 h2
        linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
      rw [hun, Finset.sum_union hdisj]
    have hbd_sub : ∀ (S : Finset ℕ), S ⊆ Bset →
        Set.InjOn (fun b : ℕ => ((b : ℤ) - a).natAbs) (S : Set ℕ) →
        (∑ b ∈ S, ((((b : ℤ) - a).natAbs.divisors.card : ℝ) ^ (2 * j))) ≤
          (X_max : ℝ) * (Real.log (X_max : ℝ) + 1) ^ (2 ^ (2 * j)) := by
      intro S hS hinj
      have himg : S.image (fun b : ℕ => ((b : ℤ) - a).natAbs) ⊆ Finset.Icc 1 X_max := by
        intro k hk
        obtain ⟨b, hbS, rfl⟩ := Finset.mem_image.mp hk
        obtain ⟨hbI, hbne⟩ := Finset.mem_filter.mp (hS hbS)
        have hble : b ≤ X_b := (Finset.mem_Icc.mp hbI).2
        refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
        · have : ((b : ℤ) - a).natAbs ≠ 0 := by intro h0; exact hbne (sub_eq_zero.mp (Int.natAbs_eq_zero.mp h0))
          omega
        · have habs : ((b : ℤ) - a).natAbs ≤ b + a.natAbs := by
            have := Int.natAbs_sub_le (b : ℤ) a; simpa using this
          omega
      calc (∑ b ∈ S, ((((b : ℤ) - a).natAbs.divisors.card : ℝ) ^ (2 * j)))
          = ∑ k ∈ S.image (fun b : ℕ => ((b : ℤ) - a).natAbs), ((k.divisors.card : ℝ) ^ (2 * j)) :=
            (Finset.sum_image (f := fun k : ℕ => ((k.divisors.card : ℝ) ^ (2 * j)))
              (fun b₁ hb₁ b₂ hb₂ heq => hinj hb₁ hb₂ heq)).symm
        _ ≤ ∑ k ∈ Finset.Icc 1 X_max, ((k.divisors.card : ℝ) ^ (2 * j)) :=
            Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by positivity)
        _ ≤ (X_max : ℝ) * (Real.log (X_max : ℝ) + 1) ^ (2 ^ (2 * j)) :=
            sum_divisors_pow_le_log (2 * j) hXmax
    have hpos := hbd_sub Bpos (Finset.filter_subset _ _) (fun b₁ hb₁ b₂ hb₂ heq => by
      dsimp only at heq
      have h1 : a < (b₁ : ℤ) := (Finset.mem_filter.mp hb₁).2
      have h2 : a < (b₂ : ℤ) := (Finset.mem_filter.mp hb₂).2
      have ha1 : (((b₁ : ℤ) - a).natAbs : ℤ) = (b₁ : ℤ) - a := Int.natAbs_of_nonneg (by omega)
      have ha2 : (((b₂ : ℤ) - a).natAbs : ℤ) = (b₂ : ℤ) - a := Int.natAbs_of_nonneg (by omega)
      have heqZ : (((b₁ : ℤ) - a).natAbs : ℤ) = (((b₂ : ℤ) - a).natAbs : ℤ) := by exact_mod_cast heq
      omega)
    have hneg := hbd_sub Bneg (Finset.filter_subset _ _) (fun b₁ hb₁ b₂ hb₂ heq => by
      dsimp only at heq
      have h1 : (b₁ : ℤ) < a := (Finset.mem_filter.mp hb₁).2
      have h2 : (b₂ : ℤ) < a := (Finset.mem_filter.mp hb₂).2
      have ha1 : (((b₁ : ℤ) - a).natAbs : ℤ) = a - (b₁ : ℤ) := by
        rw [← Int.natAbs_neg, neg_sub]; exact Int.natAbs_of_nonneg (by omega)
      have ha2 : (((b₂ : ℤ) - a).natAbs : ℤ) = a - (b₂ : ℤ) := by
        rw [← Int.natAbs_neg, neg_sub]; exact Int.natAbs_of_nonneg (by omega)
      have heqZ : (((b₁ : ℤ) - a).natAbs : ℤ) = (((b₂ : ℤ) - a).natAbs : ℤ) := by exact_mod_cast heq
      omega)
    rw [hsplit]; linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Bset
    (fun b => (b.divisors.card : ℝ))
    (fun b => ((((b : ℤ) - a).natAbs.divisors.card : ℝ) ^ j))
  have h1 : (∑ b ∈ Bset, (b.divisors.card : ℝ) ^ 2) ≤ (X_max : ℝ) * (Real.log (X_max : ℝ) + 1) ^ 4 := by
    have hsub : Bset ⊆ Finset.Icc 1 X_max := fun b hb =>
      Finset.Icc_subset_Icc_right (by omega) (Finset.mem_filter.mp hb).1
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
      (sum_divisors_pow_le_log 2 hXmax)
  have h2 : (∑ b ∈ Bset, ((((b : ℤ) - a).natAbs.divisors.card : ℝ) ^ j) ^ 2) ≤
      2 * (X_max : ℝ) * (Real.log (X_max : ℝ) + 1) ^ (2 ^ (2 * j)) := by
    have heq : (∑ b ∈ Bset, ((((b : ℤ) - a).natAbs.divisors.card : ℝ) ^ j) ^ 2) =
        ∑ b ∈ Bset, ((((b : ℤ) - a).natAbs.divisors.card : ℝ) ^ (2 * j)) := by
      apply Finset.sum_congr rfl; intro b _; rw [← pow_mul, mul_comm j 2]
    rw [heq]; exact hshift_2j
  have hsq : (∑ b ∈ Bset, (b.divisors.card : ℝ) * ((((b : ℤ) - a).natAbs.divisors.card : ℝ) ^ j)) ^ 2 ≤
      (2 * (X_max : ℝ) * (Real.log (X_max : ℝ) + 1) ^ (2 ^ (2 * j) + 2)) ^ 2 := by
    have hp := hcs.trans (mul_le_mul h1 h2 (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity))
    have hexp_le : 4 + 2 ^ (2 * j) ≤ 2 * (2 ^ (2 * j) + 2) := by
      have h : 4 + 2 ^ (2 * j) + 2 ^ (2 * j) = 2 * (2 ^ (2 * j) + 2) := by ring
      exact (Nat.le_add_right _ _).trans_eq h
    calc (∑ b ∈ Bset, (b.divisors.card : ℝ) * ((((b : ℤ) - a).natAbs.divisors.card : ℝ) ^ j)) ^ 2
        ≤ ((X_max : ℝ) * (Real.log (X_max : ℝ) + 1) ^ 4) *
            (2 * (X_max : ℝ) * (Real.log (X_max : ℝ) + 1) ^ (2 ^ (2 * j))) := hp
      _ = 2 * ((X_max : ℝ) ^ 2 * (Real.log (X_max : ℝ) + 1) ^ (4 + 2 ^ (2 * j))) := by
            rw [pow_add]; ring
      _ ≤ 4 * ((X_max : ℝ) ^ 2 * (Real.log (X_max : ℝ) + 1) ^ (2 * (2 ^ (2 * j) + 2))) := by
            have hpow := pow_le_pow_right₀ hlog_ge1 hexp_le
            have hnn : 0 ≤ (X_max : ℝ) ^ 2 * (Real.log (X_max : ℝ) + 1) ^ (2 * (2 ^ (2 * j) + 2)) := by positivity
            have hmul := mul_le_mul_of_nonneg_left hpow (sq_nonneg (X_max : ℝ))
            linarith only [hmul, hnn]
      _ = (2 * (X_max : ℝ) * (Real.log (X_max : ℝ) + 1) ^ (2 ^ (2 * j) + 2)) ^ 2 := by
            rw [mul_pow, mul_pow, ← pow_mul, mul_comm (2 ^ (2 * j) + 2) 2]; ring
  exact hgroup.trans (le_of_sq_le_sq hsq (by positivity))

lemma apWeightC_eq_zero_of_not_coprime {a : ℤ} {q r m n : ℕ}
    (hqa : Nat.Coprime q a.natAbs) (hra : Nat.Coprime r a.natAbs)
    (h : ¬ Nat.Coprime m q ∨ ¬ Nat.Coprime n (q * r)) :
    apWeightC a (q * r) (m * n) = 0 := by
  have hqra : Nat.Coprime (q * r) a.natAbs := hqa.mul_left hra
  have hnot_cop : ¬ Nat.Coprime (m * n) (q * r) := by
    intro hcop
    rcases h with hmq | hnqr
    · exact hmq ((Nat.coprime_mul_iff_left.mp hcop).1.coprime_dvd_right (dvd_mul_right q r))
    · exact hnqr (Nat.coprime_mul_iff_left.mp hcop).2
  have hnot_dvd : ¬ (((q * r : ℕ) : ℤ) ∣ ((m * n : ℕ) : ℤ) - a) := by
    intro hdvd
    apply hnot_cop

    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne1
    let g := Nat.gcd (m * n) (q * r)
    have hg_dvd_mn : g ∣ m * n := Nat.gcd_dvd_left _ _
    have hg_dvd_qr : g ∣ q * r := Nat.gcd_dvd_right _ _
    have hg_dvd_sub : (g : ℤ) ∣ ((m * n : ℕ) : ℤ) - a :=
      (Int.natCast_dvd_natCast.mpr hg_dvd_qr).trans hdvd
    have hg_dvd_aZ : (g : ℤ) ∣ a := by
      have h1 : (g : ℤ) ∣ ((m * n : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hg_dvd_mn
      have h2 := dvd_sub h1 hg_dvd_sub
      simpa using h2
    have hg_dvd_a : g ∣ a.natAbs := Int.natCast_dvd.mp hg_dvd_aZ
    have hg_dvd_gcd : g ∣ Nat.gcd (q * r) a.natAbs := Nat.dvd_gcd hg_dvd_qr hg_dvd_a
    rw [hqra.gcd_eq_one] at hg_dvd_gcd
    exact hne1 (Nat.dvd_one.mp hg_dvd_gcd)
  have hnot_dvd' : ¬ ((q : ℤ) * (r : ℤ) ∣ (m : ℤ) * (n : ℤ) - a) := by
    simpa [Nat.cast_mul] using hnot_dvd
  simp [apWeightC, apWeightR, hnot_dvd', hnot_cop]

lemma apWeightC_split_coprime {a : ℤ} {q r m n : ℕ}
    (hmq : Nat.Coprime m q) (hnqr : Nat.Coprime n (q * r)) :
    apWeightC a (q * r) (m * n) =
      (if ((q * r : ℕ) : ℤ) ∣ ((m * n : ℕ) : ℤ) - a then (1 : ℂ) else 0) -
        (if Nat.Coprime m r then (1 : ℂ) / ((q * r).totient : ℂ) else 0) := by
  have hcop_iff : Nat.Coprime (m * n) (q * r) ↔ Nat.Coprime m r := by
    rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right]
    constructor
    · rintro ⟨⟨_, hmr⟩, _⟩; exact hmr
    · intro hmr; exact ⟨⟨hmq, hmr⟩, hnqr⟩
  simp only [apWeightC, apWeightR, hcop_iff]
  split_ifs <;> simp

lemma dvd_sub_implies_coprime_left {a : ℤ} {q r m n : ℕ}
    (hqa : Nat.Coprime q a.natAbs) (hdvd : ((q * r : ℕ) : ℤ) ∣ ((m * n : ℕ) : ℤ) - a) :
    Nat.Coprime m q := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne1
  let g := Nat.gcd m q
  have hgm : g ∣ m := Nat.gcd_dvd_left _ _
  have hgq : g ∣ q := Nat.gcd_dvd_right _ _
  have hg_sub : (g : ℤ) ∣ ((m * n : ℕ) : ℤ) - a :=
    (Int.natCast_dvd_natCast.mpr (hgq.trans (dvd_mul_right q r))).trans hdvd
  have hg_aZ : (g : ℤ) ∣ a := by
    have h1 : (g : ℤ) ∣ ((m * n : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr (hgm.trans (dvd_mul_right m n))
    simpa using dvd_sub h1 hg_sub
  have hg_gcd : g ∣ Nat.gcd q a.natAbs := Nat.dvd_gcd hgq (Int.natCast_dvd.mp hg_aZ)
  rw [hqa.gcd_eq_one] at hg_gcd
  exact hne1 (Nat.dvd_one.mp hg_gcd)

lemma dvd_sub_both_implies_dvd_diff {a : ℤ} {q r₁ r₂ m n₁ n₂ : ℕ}
    (hqa : Nat.Coprime q a.natAbs)
    (h1 : ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a)
    (h2 : ((q * r₂ : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a) :
    (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) := by
  have hmq : Nat.Coprime m q := dvd_sub_implies_coprime_left hqa h1
  have hq1 : (q : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a := (Int.natCast_dvd_natCast.mpr (dvd_mul_right q r₁)).trans h1
  have hq2 : (q : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a := (Int.natCast_dvd_natCast.mpr (dvd_mul_right q r₂)).trans h2
  have hdiff : (q : ℤ) ∣ (m : ℤ) * ((n₁ : ℤ) - (n₂ : ℤ)) := by
    have h := dvd_sub hq1 hq2
    convert h using 1; push_cast; ring
  have hcopZ : IsCoprime (q : ℤ) (m : ℤ) := (Nat.isCoprime_iff_coprime.mpr hmq.symm)
  exact hcopZ.dvd_of_dvd_mul_left hdiff


private lemma sum_inv_sq_Icc_le_two (N : ℕ) :
    (∑ j ∈ Finset.Icc 1 N, (1 : ℝ) / ((j : ℝ) ^ 2)) ≤ 2 := by
  induction N with
  | zero => simp
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; norm_num
    · have hsub : ∀ n : ℕ, 1 ≤ n →
          (∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / ((j : ℝ) ^ 2)) ≤ 2 - 1 / (n : ℝ) := by
        intro n
        induction n with
        | zero => intro h; omega
        | succ k ihk =>
          intro _
          by_cases hk0 : k = 0
          · subst hk0; norm_num
          · have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
              ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hsplit, Finset.sum_insert (by simp)]
            have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
            have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
            have hterm : (1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
              have hsub_eq : (1 : ℝ) / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) = 1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
                field_simp [hkpos.ne', hk1pos.ne']; push_cast; ring
              rw [hsub_eq]
              exact one_div_le_one_div_of_le (by positivity) (by push_cast; nlinarith)
            linarith [ihk (by omega)]
      have h1 := hsub (m + 1) (by omega)
      have hnn : (0 : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) := by positivity
      linarith



theorem disp_poisson_ap_bump_finset_any_pow (K : ℕ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ), 1 ≤ d → ∀ (a : ℤ) (M : ℝ), 0 < M →
      ∀ (N_m : ℕ), 3 * M ≤ (N_m : ℝ) →
        ∀ (H_real : ℝ), 0 < H_real → 1 ≤ H_real * M / (d : ℝ) →
          ‖(∑ m ∈ (Finset.Icc 1 N_m).filter (fun m : ℕ => (d : ℤ) ∣ ((m : ℤ) - a)),
              SwitchSqrt.bumpC ((m : ℝ) / M)) -
            ((M / (d : ℝ) : ℝ) : ℂ) *
              (SwitchSqrt.bumpHat 0 +
                ∑ h ∈ (Finset.Icc (-(⌊H_real⌋₊ : ℤ)) (⌊H_real⌋₊ : ℤ)).erase 0,
                  SwitchSqrt.bumpHat ((h : ℝ) * M / (d : ℝ)) *
                    SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (d : ℝ)))‖ ≤
            C * ((d : ℝ) / (H_real * M)) ^ K := by
  obtain ⟨C₀, hC₀, hdec⟩ := SwitchSqrt.bumpHat_decay (K + 2)
  refine ⟨16 * (2 : ℝ) ^ K * C₀, by positivity, ?_⟩
  intro d hd a M hM N_m hNm H_real hHr hHrM
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  let α : ℝ := M / (d : ℝ)
  have hα_pos : 0 < α := div_pos hM hd_pos
  have hHrα : 1 ≤ H_real * α := by
    dsimp only [α]; rwa [← mul_div_assoc]
  let H : ℕ := ⌊H_real⌋₊
  let S : Finset ℤ := Finset.Icc (-(H : ℤ)) (H : ℤ)
  let f : ℤ → ℂ := fun h =>
    SwitchSqrt.bumpHat ((h : ℝ) * α) * SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (d : ℝ))
  have hf_norm : ∀ h : ℤ, ‖f h‖ ≤ C₀ / (1 + |(h : ℝ)| * α) ^ (K + 2) := by
    intro h
    dsimp only [f]
    rw [norm_mul, SwitchSqrt.norm_eC, mul_one]
    have h1 := hdec ((h : ℝ) * α)
    rwa [abs_mul, abs_of_pos hα_pos] at h1
  have hsum_nat_inv : Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) ^ 2)) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hsum_tail_nat : Summable (fun k : ℕ => C₀ / (1 + (k : ℝ) * α) ^ (K + 2)) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
      ((hsum_nat_inv.mul_left (C₀ / α ^ 2)).add (summable_of_ne_finset_zero (s := {0}) (fun n hn => by
        simp at hn; simp [hn]) : Summable (fun k : ℕ => if k = 0 then C₀ else 0)))
    by_cases hk0 : k = 0
    · subst hk0; simp
    · simp only [hk0, ↓reduceIte, add_zero]
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hk0)
      have hge1 : (1 : ℝ) ≤ 1 + (k : ℝ) * α := by linarith [mul_pos hk_pos hα_pos]
      calc C₀ / (1 + (k : ℝ) * α) ^ (K + 2)
          ≤ C₀ / (1 + (k : ℝ) * α) ^ 2 :=
            div_le_div_of_nonneg_left hC₀.le (by positivity) (pow_le_pow_right₀ hge1 (by omega))
        _ ≤ C₀ / ((k : ℝ) * α) ^ 2 :=
            div_le_div_of_nonneg_left hC₀.le (by positivity)
              (pow_le_pow_left₀ (by positivity) (by linarith) 2)
        _ = C₀ / α ^ 2 * (1 / (k : ℝ) ^ 2) := by rw [mul_pow]; ring
  have hsum_norm : Summable (fun h : ℤ => ‖f h‖) := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hsum_tail_nat
      simpa using hf_norm (k : ℤ)
    · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hsum_tail_nat
      have h1 := hf_norm (-(k : ℤ))
      simpa [abs_neg] using h1
  have hsum_f : Summable f := hsum_norm.of_norm

  have hexact := poisson_ap_bump_exact_finset d hd a M hM N_m hNm
  have h0S : (0 : ℤ) ∈ S := by simp [S]
  have hS_split : (∑ h ∈ S, f h) = SwitchSqrt.bumpHat 0 +
      ∑ h ∈ S.erase 0, f h := by
    rw [← Finset.add_sum_erase S f h0S]
    simp [f, SwitchSqrt.eC_zero]
  have htsum_split : (∑' h : ℤ, f h) = (∑ h ∈ S, f h) + ∑' h : ℤ, (if h ∈ S then (0 : ℂ) else f h) := by
    have h1 : Summable (fun h : ℤ => if h ∈ S then f h else 0) :=
      summable_of_ne_finset_zero (s := S) (fun h hh => by simp [hh])
    have h2 : Summable (fun h : ℤ => if h ∈ S then (0 : ℂ) else f h) := by
      have h2n : Summable (fun h : ℤ => ‖if h ∈ S then (0 : ℂ) else f h‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
          (fun h => by split_ifs <;> [simp; exact le_rfl]) hsum_norm
      exact h2n.of_norm
    have hadd : (∑' h : ℤ, f h) = (∑' h : ℤ, if h ∈ S then f h else 0) +
        ∑' h : ℤ, if h ∈ S then (0 : ℂ) else f h := by
      rw [← h1.tsum_add h2]
      apply tsum_congr; intro h; split_ifs <;> simp
    rw [hadd, tsum_eq_sum (s := S) (fun h hh => by simp only [hh, ↓reduceIte])]
    congr 1; exact Finset.sum_congr rfl fun h hh => by simp only [hh, ↓reduceIte]
  have hdiff_eq : (∑ m ∈ (Finset.Icc 1 N_m).filter (fun m : ℕ => (d : ℤ) ∣ ((m : ℤ) - a)),
        SwitchSqrt.bumpC ((m : ℝ) / M)) -
      ((M / (d : ℝ) : ℝ) : ℂ) *
        (SwitchSqrt.bumpHat 0 +
          ∑ h ∈ S.erase 0, SwitchSqrt.bumpHat ((h : ℝ) * M / (d : ℝ)) *
            SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (d : ℝ))) =
      ((α : ℝ) : ℂ) * ∑' h : ℤ, if h ∈ S then (0 : ℂ) else f h := by
    have hf_rew : ∀ h : ℤ, SwitchSqrt.bumpHat ((h : ℝ) * M / (d : ℝ)) *
        SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (d : ℝ)) = f h := by
      intro h; simp only [f, α, mul_div_assoc]
    simp_rw [hf_rew] at hexact ⊢
    rw [hexact, htsum_split, hS_split]; ring
  rw [hdiff_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hα_pos.le]

  have hsum_g : Summable (fun k : ℕ => if H < k then (1 : ℝ) / (1 + (k : ℝ) * α) ^ (K + 2) else 0) := by
    have h1 := hsum_tail_nat.mul_left (1 / C₀)
    refine Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity) (fun k => ?_) h1
    split_ifs
    · have : 1 / C₀ * (C₀ / (1 + (k : ℝ) * α) ^ (K + 2)) = 1 / (1 + (k : ℝ) * α) ^ (K + 2) := by
        field_simp [hC₀.ne']
      linarith
    · positivity
  have hnorm_tail : ‖∑' h : ℤ, if h ∈ S then (0 : ℂ) else f h‖ ≤
      2 * C₀ * ∑' k : ℕ, if H < k then (1 : ℝ) / (1 + (k : ℝ) * α) ^ (K + 2) else 0 := by
    have hsum_compl : Summable (fun h : ℤ => ‖if h ∈ S then (0 : ℂ) else f h‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun h => by split_ifs <;> [simp; exact le_rfl]) hsum_norm
    have h1 := norm_tsum_le_tsum_norm hsum_compl
    have h2 : (∑' h : ℤ, ‖if h ∈ S then (0 : ℂ) else f h‖) ≤
        ∑' h : ℤ, (if h ∈ S then (0 : ℝ) else C₀ / (1 + |(h : ℝ)| * α) ^ (K + 2)) := by
      have hsum_rhs : Summable (fun h : ℤ => if h ∈ S then (0 : ℝ) else C₀ / (1 + |(h : ℝ)| * α) ^ (K + 2)) := by
        rw [summable_int_iff_summable_nat_and_neg]
        constructor
        · refine Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) (fun k => ?_) hsum_tail_nat
          split_ifs
          · positivity
          · simp
        · refine Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) (fun k => ?_) hsum_tail_nat
          split_ifs
          · positivity
          · simp [abs_neg]
      refine hsum_compl.tsum_le_tsum (fun h => ?_) hsum_rhs
      split_ifs <;> [simp; exact hf_norm h]
    have h3 : (∑' h : ℤ, (if h ∈ S then (0 : ℝ) else C₀ / (1 + |(h : ℝ)| * α) ^ (K + 2))) =
        2 * C₀ * ∑' k : ℕ, if H < k then (1 : ℝ) / (1 + (k : ℝ) * α) ^ (K + 2) else 0 := by
      have hsm_z : Summable (fun h : ℤ => if h ∈ S then (0 : ℝ) else C₀ / (1 + |(h : ℝ)| * α) ^ (K + 2)) := by
        rw [summable_int_iff_summable_nat_and_neg]
        constructor
        · refine Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) (fun k => ?_) hsum_tail_nat
          split_ifs
          · positivity
          · simp
        · refine Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) (fun k => ?_) hsum_tail_nat
          split_ifs
          · positivity
          · simp [abs_neg]
      rw [tsum_int_eq_zero_add_tsum_pnat hsm_z]
      simp only [h0S, ↓reduceIte, zero_add]
      have hneg_eq : (∑' n : ℕ+, if (-((n : ℕ) : ℤ)) ∈ S then (0 : ℝ) else
            C₀ / (1 + |((-((n : ℕ) : ℤ) : ℤ) : ℝ)| * α) ^ (K + 2)) =
          ∑' n : ℕ+, if ((n : ℕ) : ℤ) ∈ S then (0 : ℝ) else
            C₀ / (1 + |(((n : ℕ) : ℤ) : ℝ)| * α) ^ (K + 2) := by
        apply tsum_congr; intro n
        have hmem : (-((n : ℕ) : ℤ) ∈ S) ↔ (((n : ℕ) : ℤ) ∈ S) := by simp only [S, Finset.mem_Icc]; omega
        simp only [hmem, Int.cast_neg, abs_neg]
      have hpos_eq : (∑' n : ℕ+, if ((n : ℕ) : ℤ) ∈ S then (0 : ℝ) else
            C₀ / (1 + |(((n : ℕ) : ℤ) : ℝ)| * α) ^ (K + 2)) =
          C₀ * ∑' k : ℕ, if H < k then (1 : ℝ) / (1 + (k : ℝ) * α) ^ (K + 2) else 0 := by
        rw [← tsum_mul_left]
        have hsm_n : Summable (fun k : ℕ => C₀ * (if H < k then (1 : ℝ) / (1 + (k : ℝ) * α) ^ (K + 2) else 0)) :=
          hsum_g.mul_left C₀
        rw [hsm_n.tsum_eq_zero_add]
        have h0_zero : C₀ * (if H < 0 then (1 : ℝ) / (1 + ((0 : ℕ) : ℝ) * α) ^ (K + 2) else 0) = 0 := by simp
        rw [h0_zero, zero_add, ← Equiv.tsum_eq Equiv.pnatEquivNat.symm]
        apply tsum_congr; intro k
        have hvalN : ((Equiv.pnatEquivNat.symm k : ℕ+) : ℕ) = k + 1 := rfl
        rw [hvalN]
        have hmem : (((k + 1 : ℕ) : ℤ) ∈ S) ↔ ¬ (H < k + 1) := by
          simp only [S, Finset.mem_Icc]; omega
        by_cases hk : H < k + 1
        · have hnotS : ¬ (((k + 1 : ℕ) : ℤ) ∈ S) := fun h => (hmem.mp h) hk
          simp only [hnotS, hk, ↓reduceIte, Int.cast_natCast, Nat.abs_cast, mul_one_div]
        · have hinS : (((k + 1 : ℕ) : ℤ) ∈ S) := hmem.mpr hk
          simp only [hinS, hk, ↓reduceIte, mul_zero]
      rw [hneg_eq, hpos_eq]; ring
    exact (h1.trans h2).trans_eq h3

  have hmain : α * (∑' k : ℕ, if H < k then (1 : ℝ) / (1 + (k : ℝ) * α) ^ (K + 2) else 0) ≤
      8 * (2 : ℝ) ^ K * ((d : ℝ) / (H_real * M)) ^ K := by
    have hinv_eq : (d : ℝ) / (H_real * M) = 1 / (H_real * α) := by
      dsimp only [α]; field_simp [hd_pos.ne', hHr.ne', hM.ne']
    rw [hinv_eq, ← tsum_mul_left]
    refine Real.tsum_le_of_sum_range_le (fun k => by split_ifs <;> positivity) (fun N_top => ?_)
    by_cases hα1 : 1 ≤ α
    ·
      calc (∑ k ∈ Finset.range N_top, α * if H < k then (1 : ℝ) / (1 + (k : ℝ) * α) ^ (K + 2) else 0)
          ≤ ∑ k ∈ Finset.Icc 1 N_top, (1 / (H_real * α) ^ K) * (1 / (k : ℝ) ^ 2) := by
            have hsub : (Finset.range N_top).filter (fun k => H < k) ⊆ Finset.Icc 1 N_top := by
              intro k hk
              obtain ⟨hkr, hkH⟩ := Finset.mem_filter.mp hk
              rw [Finset.mem_range] at hkr
              exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            have hfilt : (∑ k ∈ Finset.range N_top, α * if H < k then (1 : ℝ) / (1 + (k : ℝ) * α) ^ (K + 2) else 0) =
                ∑ k ∈ (Finset.range N_top).filter (fun k => H < k), α * ((1 : ℝ) / (1 + (k : ℝ) * α) ^ (K + 2)) := by
              rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro k _; split_ifs <;> ring
            rw [hfilt]
            refine (Finset.sum_le_sum fun k hk => ?_).trans
              (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
            have hkH : H < k := (Finset.mem_filter.mp hk).2
            have hk_ge_Hr : H_real < (k : ℝ) := by
              have h1 : H_real < (H : ℝ) + 1 := Nat.lt_floor_add_one H_real
              have h2 : ((H + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkH
              push_cast at h2; linarith
            have hk_pos : (0 : ℝ) < (k : ℝ) := lt_trans hHr hk_ge_Hr
            have hpow_ge : (H_real * α) ^ K * (k : ℝ) ^ 2 * α ≤ (1 + (k : ℝ) * α) ^ (K + 2) := by
              have h1 : (H_real * α) ^ K ≤ ((k : ℝ) * α) ^ K :=
                pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hk_ge_Hr.le hα_pos.le) K
              have h2 : (k : ℝ) ^ 2 * α ≤ ((k : ℝ) * α) ^ 2 := by
                rw [mul_pow]
                exact mul_le_mul_of_nonneg_left (by nlinarith only [hα1]) (sq_nonneg (k : ℝ))
              have h3 : ((k : ℝ) * α) ^ K * ((k : ℝ) * α) ^ 2 = ((k : ℝ) * α) ^ (K + 2) := (pow_add _ K 2).symm
              have h4 : ((k : ℝ) * α) ^ (K + 2) ≤ (1 + (k : ℝ) * α) ^ (K + 2) :=
                pow_le_pow_left₀ (by positivity) (by linarith) (K + 2)
              calc (H_real * α) ^ K * (k : ℝ) ^ 2 * α
                  = (H_real * α) ^ K * ((k : ℝ) ^ 2 * α) := by ring
                _ ≤ ((k : ℝ) * α) ^ K * ((k : ℝ) * α) ^ 2 := mul_le_mul h1 h2 (by positivity) (by positivity)
                _ = ((k : ℝ) * α) ^ (K + 2) := h3
                _ ≤ (1 + (k : ℝ) * α) ^ (K + 2) := h4
            rw [mul_one_div, one_div_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
            linarith
        _ = (1 / (H_real * α) ^ K) * ∑ k ∈ Finset.Icc 1 N_top, (1 : ℝ) / (k : ℝ) ^ 2 := (Finset.mul_sum ..).symm
        _ ≤ (1 / (H_real * α) ^ K) * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le_two N_top) (by positivity)
        _ ≤ 8 * (2 : ℝ) ^ K * (1 / (H_real * α)) ^ K := by
            rw [one_div_pow]
            have h2K : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
            have hnn : 0 ≤ 1 / (H_real * α) ^ K := by positivity
            nlinarith
    ·
      have hα_lt1 : α < 1 := lt_of_not_ge hα1
      let J : ℕ := ⌊H_real * α⌋₊
      have hJ_pos : 1 ≤ J := Nat.le_floor (by norm_num; linarith)
      let M_top : ℕ := ⌊(N_top : ℝ) * α⌋₊ + 1
      let S_k := (Finset.range N_top).filter (fun k => H < k)
      have hfilt : (∑ k ∈ Finset.range N_top, α * if H < k then (1 : ℝ) / (1 + (k : ℝ) * α) ^ (K + 2) else 0) =
          ∑ k ∈ S_k, α * ((1 : ℝ) / (1 + (k : ℝ) * α) ^ (K + 2)) := by
        rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro k _; split_ifs <;> ring
      rw [hfilt]
      have hgroup : (∑ k ∈ S_k, α * ((1 : ℝ) / (1 + (k : ℝ) * α) ^ (K + 2))) ≤
          ∑ j ∈ Finset.Icc J M_top, 2 * ((1 : ℝ) / (j : ℝ) ^ (K + 2)) := by
        have hmap : ∀ k ∈ S_k, ⌊(k : ℝ) * α⌋₊ ∈ Finset.Icc J M_top := by
          intro k hk
          obtain ⟨hkr, hkH⟩ := Finset.mem_filter.mp hk
          rw [Finset.mem_range] at hkr
          have hk_ge : H_real < (k : ℝ) := by
            have h1 : H_real < (H : ℝ) + 1 := Nat.lt_floor_add_one H_real
            have h2 : ((H + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkH
            push_cast at h2; linarith
          refine Finset.mem_Icc.mpr ⟨Nat.floor_mono (mul_le_mul_of_nonneg_right hk_ge.le hα_pos.le), ?_⟩
          have hle : (k : ℝ) * α ≤ (N_top : ℝ) * α :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hkr.le) hα_pos.le
          exact (Nat.floor_mono hle).trans (Nat.le_succ _)
        calc (∑ k ∈ S_k, α * ((1 : ℝ) / (1 + (k : ℝ) * α) ^ (K + 2)))
            = ∑ j ∈ Finset.Icc J M_top,
                ∑ k ∈ S_k.filter (fun k : ℕ => ⌊(k : ℝ) * α⌋₊ = j),
                  α * ((1 : ℝ) / (1 + (k : ℝ) * α) ^ (K + 2)) :=
              (Finset.sum_fiberwise_of_maps_to (g := fun k : ℕ => ⌊(k : ℝ) * α⌋₊) hmap _).symm
          _ ≤ ∑ j ∈ Finset.Icc J M_top, 2 * ((1 : ℝ) / (j : ℝ) ^ (K + 2)) := by
              apply Finset.sum_le_sum; intro j hj
              have hj1 : 1 ≤ j := hJ_pos.trans (Finset.mem_Icc.mp hj).1
              have hfib_le : (∑ k ∈ S_k.filter (fun k : ℕ => ⌊(k : ℝ) * α⌋₊ = j),
                  α * ((1 : ℝ) / (1 + (k : ℝ) * α) ^ (K + 2))) ≤
                  ((S_k.filter (fun k : ℕ => ⌊(k : ℝ) * α⌋₊ = j)).card : ℝ) * (α * ((1 : ℝ) / (j : ℝ) ^ (K + 2))) := by
                rw [← nsmul_eq_mul, ← Finset.sum_const]
                apply Finset.sum_le_sum; intro k hk
                have hkj : ⌊(k : ℝ) * α⌋₊ = j := (Finset.mem_filter.mp hk).2
                have hjle : (j : ℝ) ≤ (k : ℝ) * α := by
                  rw [← hkj]; exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg k) hα_pos.le)
                refine mul_le_mul_of_nonneg_left ?_ hα_pos.le
                exact one_div_le_one_div_of_le (by positivity)
                  (pow_le_pow_left₀ (by positivity) (by linarith) (K + 2))
              have hcard_fib : ((S_k.filter (fun k : ℕ => ⌊(k : ℝ) * α⌋₊ = j)).card : ℝ) ≤ 2 / α := by
                let lo : ℕ := ⌈(j : ℝ) / α⌉₊
                let hi : ℕ := ⌊((j : ℝ) + 1) / α⌋₊
                have hsub_fib : S_k.filter (fun k : ℕ => ⌊(k : ℝ) * α⌋₊ = j) ⊆ Finset.Icc lo hi := by
                  intro k hk
                  have hkj : ⌊(k : ℝ) * α⌋₊ = j := (Finset.mem_filter.mp hk).2
                  have h1 : (j : ℝ) ≤ (k : ℝ) * α := by rw [← hkj]; exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg k) hα_pos.le)
                  have h2 : (k : ℝ) * α < (j : ℝ) + 1 := by rw [← hkj]; exact Nat.lt_floor_add_one _
                  refine Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr ((div_le_iff₀ hα_pos).mpr h1),
                    Nat.le_floor ((le_div_iff₀ hα_pos).mpr h2.le)⟩
                have hc1 : (S_k.filter (fun k : ℕ => ⌊(k : ℝ) * α⌋₊ = j)).card ≤ (Finset.Icc lo hi).card :=
                  Finset.card_le_card hsub_fib
                by_cases hlo_hi : lo ≤ hi
                · have hc2 : ((Finset.Icc lo hi).card : ℝ) = (hi : ℝ) - (lo : ℝ) + 1 := by
                    rw [Nat.card_Icc, Nat.cast_sub (by omega : lo ≤ hi + 1), Nat.cast_add, Nat.cast_one]; ring
                  have hhi_le : (hi : ℝ) ≤ ((j : ℝ) + 1) / α := Nat.floor_le (by positivity)
                  have hlo_ge : (j : ℝ) / α ≤ (lo : ℝ) := Nat.le_ceil _
                  have h1_le : (1 : ℝ) ≤ 1 / α := (le_div_iff₀ hα_pos).mpr (by linarith)
                  have hsub_eq : ((j : ℝ) + 1) / α - (j : ℝ) / α = 1 / α := by ring
                  have h2a_eq : 2 / α = 1 / α + 1 / α := by ring
                  calc ((S_k.filter (fun k : ℕ => ⌊(k : ℝ) * α⌋₊ = j)).card : ℝ)
                      ≤ ((Finset.Icc lo hi).card : ℝ) := by exact_mod_cast hc1
                    _ = (hi : ℝ) - (lo : ℝ) + 1 := hc2
                    _ ≤ 1 / α + 1 := by linarith
                    _ ≤ 2 / α := by linarith
                · have hemp : Finset.Icc lo hi = ∅ := Finset.Icc_eq_empty hlo_hi
                  rw [hemp, Finset.card_empty] at hc1
                  have : (S_k.filter (fun k : ℕ => ⌊(k : ℝ) * α⌋₊ = j)).card = 0 := by omega
                  rw [this, Nat.cast_zero]; positivity
              calc (∑ k ∈ S_k.filter (fun k : ℕ => ⌊(k : ℝ) * α⌋₊ = j),
                      α * ((1 : ℝ) / (1 + (k : ℝ) * α) ^ (K + 2)))
                  ≤ ((S_k.filter (fun k : ℕ => ⌊(k : ℝ) * α⌋₊ = j)).card : ℝ) * (α * ((1 : ℝ) / (j : ℝ) ^ (K + 2))) := hfib_le
                _ ≤ (2 / α) * (α * ((1 : ℝ) / (j : ℝ) ^ (K + 2))) :=
                    mul_le_mul_of_nonneg_right hcard_fib (by positivity)
                _ = 2 * ((1 : ℝ) / (j : ℝ) ^ (K + 2)) := by field_simp [hα_pos.ne']
      have hJ_ge : H_real * α / 2 ≤ (J : ℝ) := by
        have hlt : H_real * α < (J : ℝ) + 1 := Nat.lt_floor_add_one _
        have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ_pos
        linarith
      calc (∑ k ∈ S_k, α * ((1 : ℝ) / (1 + (k : ℝ) * α) ^ (K + 2)))
          ≤ ∑ j ∈ Finset.Icc J M_top, 2 * ((1 : ℝ) / (j : ℝ) ^ (K + 2)) := hgroup
        _ ≤ ∑ j ∈ Finset.Icc 1 M_top, (2 / (J : ℝ) ^ K) * ((1 : ℝ) / (j : ℝ) ^ 2) := by
            have hsubJ : Finset.Icc J M_top ⊆ Finset.Icc 1 M_top :=
              Finset.Icc_subset_Icc_left hJ_pos
            refine (Finset.sum_le_sum fun j hj => ?_).trans
              (Finset.sum_le_sum_of_subset_of_nonneg hsubJ (fun _ _ _ => by positivity))
            have hJj : (J : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
            have hJposR : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ_pos
            have hpow : (J : ℝ) ^ K * (j : ℝ) ^ 2 ≤ (j : ℝ) ^ (K + 2) := by
              rw [pow_add]
              exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hJposR.le hJj K) (sq_nonneg _)
            have hrew_l : 2 * ((1 : ℝ) / (j : ℝ) ^ (K + 2)) = 2 / (j : ℝ) ^ (K + 2) := by ring
            have hrew_r : (2 / (J : ℝ) ^ K) * ((1 : ℝ) / (j : ℝ) ^ 2) = 2 / ((J : ℝ) ^ K * (j : ℝ) ^ 2) := by ring
            rw [hrew_l, hrew_r]
            have hj_posR : (0 : ℝ) < (j : ℝ) := by
              have hj1' : 1 ≤ j := hJ_pos.trans (Finset.mem_Icc.mp hj).1
              exact_mod_cast hj1'
            exact div_le_div_of_nonneg_left (by norm_num) (mul_pos (pow_pos hJposR K) (sq_pos_of_pos hj_posR)) hpow
        _ = (2 / (J : ℝ) ^ K) * ∑ j ∈ Finset.Icc 1 M_top, (1 : ℝ) / (j : ℝ) ^ 2 := (Finset.mul_sum ..).symm
        _ ≤ (2 / (J : ℝ) ^ K) * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le_two M_top) (by positivity)
        _ = 4 / (J : ℝ) ^ K := by ring
        _ ≤ 4 / (H_real * α / 2) ^ K :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity)
              (pow_le_pow_left₀ (by positivity) hJ_ge K)
        _ = 4 * (2 : ℝ) ^ K * (1 / (H_real * α)) ^ K := by rw [div_pow, one_div_pow]; field_simp
        _ ≤ 8 * (2 : ℝ) ^ K * (1 / (H_real * α)) ^ K := by
            have hnn : 0 ≤ (2 : ℝ) ^ K * (1 / (H_real * α)) ^ K := by positivity
            linarith
  calc α * ‖∑' h : ℤ, if h ∈ S then (0 : ℂ) else f h‖
      ≤ α * (2 * C₀ * ∑' k : ℕ, if H < k then (1 : ℝ) / (1 + (k : ℝ) * α) ^ (K + 2) else 0) :=
        mul_le_mul_of_nonneg_left hnorm_tail hα_pos.le
    _ = 2 * C₀ * (α * ∑' k : ℕ, if H < k then (1 : ℝ) / (1 + (k : ℝ) * α) ^ (K + 2) else 0) := by ring
    _ ≤ 2 * C₀ * (8 * (2 : ℝ) ^ K * ((d : ℝ) / (H_real * M)) ^ K) :=
        mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = 16 * (2 : ℝ) ^ K * C₀ * ((d : ℝ) / (H_real * M)) ^ K := by ring

end DispersionHelpers



section DispersionDefs


def dispersionSMT (a : ℤ) (Q R M N : ℝ) (lam : ℕ → ℕ → ℂ) (α : ℕ → ℂ) : ℂ :=
  ((M : ℂ) * SwitchSqrt.bumpHat 0) *
    ∑ q ∈ (Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).filter (fun q => Nat.Coprime q a.natAbs),
      ((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) *
      ∑ r₁ ∈ (dyadicIoc R).filter (fun r₁ => Nat.Coprime r₁ a.natAbs),
        ∑ r₂ ∈ (dyadicIoc R).filter (fun r₂ => Nat.Coprime r₂ a.natAbs),
          (lam q r₁ * starRingEnd ℂ (lam q r₂) * (((q * r₁ * r₂).totient : ℕ) : ℂ) /
            ((((q * r₁).totient : ℕ) : ℂ) * (((q * r₂).totient : ℕ) : ℂ) *
              ((q * r₁ * r₂ : ℕ) : ℂ))) *
          ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ => Nat.Coprime n₁ (q * r₁)),
            ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ => Nat.Coprime n₂ (q * r₂)),
              α n₁ * starRingEnd ℂ (α n₂)


def dispersionS1 (a : ℤ) (Q R M N : ℝ) (lam : ℕ → ℕ → ℂ) (α : ℕ → ℂ) : ℂ :=
  ∑ q ∈ (Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).filter (fun q => Nat.Coprime q a.natAbs),
    ((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) *
    ∑ r₁ ∈ (dyadicIoc R).filter (fun r₁ => Nat.Coprime r₁ a.natAbs),
      ∑ r₂ ∈ (dyadicIoc R).filter (fun r₂ => Nat.Coprime r₂ a.natAbs),
        (lam q r₁ * starRingEnd ℂ (lam q r₂) /
          ((((q * r₁).totient : ℕ) : ℂ) * (((q * r₂).totient : ℕ) : ℂ))) *
        ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ => Nat.Coprime n₁ (q * r₁)),
          ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ => Nat.Coprime n₂ (q * r₂)),
            α n₁ * starRingEnd ℂ (α n₂) *
            ∑ m ∈ (Finset.Icc 1 (⌊3 * M⌋₊ + 1)).filter (fun m => Nat.Coprime m (q * r₁ * r₂)),
              SwitchSqrt.bumpC ((m : ℝ) / M)


def dispersionS2 (a : ℤ) (Q R M N : ℝ) (lam : ℕ → ℕ → ℂ) (α : ℕ → ℂ) : ℂ :=
  ∑ q ∈ (Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).filter (fun q => Nat.Coprime q a.natAbs),
    ((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) *
    ∑ r₁ ∈ (dyadicIoc R).filter (fun r₁ => Nat.Coprime r₁ a.natAbs),
      ∑ r₂ ∈ (dyadicIoc R).filter (fun r₂ => Nat.Coprime r₂ a.natAbs),
        (lam q r₁ * starRingEnd ℂ (lam q r₂) / (((q * r₂).totient : ℕ) : ℂ)) *
        ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ => Nat.Coprime n₁ (q * r₁)),
          ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ => Nat.Coprime n₂ (q * r₂)),
            α n₁ * starRingEnd ℂ (α n₂) *
            ∑ m ∈ (Finset.Icc 1 (⌊3 * M⌋₊ + 1)).filter
                (fun m => ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧ Nat.Coprime m r₂),
              SwitchSqrt.bumpC ((m : ℝ) / M)


def dispersionS3 (a : ℤ) (Q R M N : ℝ) (lam : ℕ → ℕ → ℂ) (α : ℕ → ℂ) : ℂ :=
  ∑ q ∈ (Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).filter (fun q => Nat.Coprime q a.natAbs),
    ((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) *
    ∑ r₁ ∈ (dyadicIoc R).filter (fun r₁ => Nat.Coprime r₁ a.natAbs),
      ∑ r₂ ∈ (dyadicIoc R).filter (fun r₂ => Nat.Coprime r₂ a.natAbs),
        (lam q r₁ * starRingEnd ℂ (lam q r₂)) *
        ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ => Nat.Coprime n₁ (q * r₁)),
          ∑ n₂ ∈ (dyadicIoc N).filter
              (fun n₂ => Nat.Coprime n₂ (q * r₂) ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ))),
            α n₁ * starRingEnd ℂ (α n₂) *
            ∑ m ∈ (Finset.Icc 1 (⌊3 * M⌋₊ + 1)).filter
                (fun m => ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧
                          ((q * r₂ : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a),
              SwitchSqrt.bumpC ((m : ℝ) / M)


def dispersionE1 (a : ℤ) (Q R M N : ℝ) (H₁ : ℕ) (lam : ℕ → ℕ → ℂ) (α : ℕ → ℂ) : ℂ :=
  ∑ q ∈ (Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).filter (fun q => Nat.Coprime q a.natAbs),
    ((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) *
    ∑ r₁ ∈ (dyadicIoc R).filter (fun r₁ => Nat.Coprime r₁ a.natAbs),
      ∑ r₂ ∈ (dyadicIoc R).filter (fun r₂ => Nat.Coprime r₂ a.natAbs),
        (lam q r₁ * starRingEnd ℂ (lam q r₂) /
          ((((q * r₂).totient : ℕ) : ℂ) * ((q * r₁ : ℕ) : ℂ))) *
        ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ => Nat.Coprime n₁ (q * r₁)),
          ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ => Nat.Coprime n₂ (q * r₂)),
            α n₁ * starRingEnd ℂ (α n₂) *
            ∑ h ∈ (Finset.Icc (-(H₁ : ℤ)) (H₁ : ℤ)).erase 0,
              SwitchSqrt.bumpHat ((h : ℝ) * M / ((q * r₁ : ℕ) : ℝ)) *
              SwitchSqrt.eC (((a : ℝ) * (h : ℝ) * (((n₁ : ZMod (q * r₁))⁻¹).val : ℝ)) / ((q * r₁ : ℕ) : ℝ))


def dispersionE2 (a : ℤ) (Q R M N Δ : ℝ) (H₂ : ℕ) (lam : ℕ → ℕ → ℂ) (α : ℕ → ℂ) : ℂ :=
  ∑ q ∈ (Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).filter (fun q => Nat.Coprime q a.natAbs),
    ((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) *
    ∑ r₁ ∈ (dyadicIoc R).filter (fun r₁ => Nat.Coprime r₁ a.natAbs),
      ∑ r₂ ∈ (dyadicIoc R).filter (fun r₂ =>
          Nat.Coprime r₂ a.natAbs ∧ Nat.Coprime r₁ r₂ ∧ Nat.Coprime r₂ q),
        (lam q r₁ * starRingEnd ℂ (lam q r₂) / ((q * r₁ * r₂ : ℕ) : ℂ)) *
        ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ => Nat.Coprime n₁ (q * r₁)),
          ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ =>
              Nat.Coprime n₂ (q * r₂) ∧ Nat.Coprime n₁ n₂ ∧
              (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|),
            α n₁ * starRingEnd ℂ (α n₂) *
            ∑ h ∈ (Finset.Icc (-(H₂ : ℤ)) (H₂ : ℤ)).erase 0,
              SwitchSqrt.bumpHat ((h : ℝ) * M / ((q * r₁ * r₂ : ℕ) : ℝ)) *
              SwitchSqrt.eC (
                ((a : ℝ) * (h : ℝ) * ((((n₁ * r₂ : ℕ) : ZMod (q * r₁))⁻¹).val : ℝ)) / ((q * r₁ : ℕ) : ℝ) +
                ((a : ℝ) * (h : ℝ) * ((((n₂ * q * r₁ : ℕ) : ZMod r₂)⁻¹).val : ℝ)) / (r₂ : ℝ))


def LamDivisorBounded (B₀ : ℝ) (lam : ℕ → ℕ → ℂ) : Prop :=
  ∀ q r : ℕ, 1 ≤ q → 1 ≤ r → ‖lam q r‖ ≤ (((q * r).divisors.card : ℝ) ^ B₀)


def LamRoughSupported (z : ℝ) (lam : ℕ → ℕ → ℂ) : Prop :=
  ∀ q r : ℕ, lam q r ≠ 0 → IsRoughGt z r

lemma h5Dispersion_sum_swap_5 {α₁ α₂ α₃ α₄ α₅ : Type*} (s₁ : Finset α₁) (s₂ : Finset α₂)
    (s₃ : Finset α₃) (s₄ : Finset α₄) (s₅ : Finset α₅) (f : α₁ → α₂ → α₃ → α₄ → α₅ → ℝ) :
    (∑ a ∈ s₁, ∑ b ∈ s₂, ∑ c ∈ s₃, ∑ d ∈ s₄, ∑ e ∈ s₅, f a b c d e) =
    ∑ e ∈ s₅, ∑ d ∈ s₄, ∑ a ∈ s₁, ∑ b ∈ s₂, ∑ c ∈ s₃, f a b c d e := by
  have h1 : ∀ a b c, (∑ d ∈ s₄, ∑ e ∈ s₅, f a b c d e) = ∑ e ∈ s₅, ∑ d ∈ s₄, f a b c d e :=
    fun _ _ _ => Finset.sum_comm
  simp_rw [h1]
  have h2 : ∀ a b, (∑ c ∈ s₃, ∑ e ∈ s₅, ∑ d ∈ s₄, f a b c d e) = ∑ e ∈ s₅, ∑ c ∈ s₃, ∑ d ∈ s₄, f a b c d e :=
    fun _ _ => Finset.sum_comm
  simp_rw [h2]
  have h3 : ∀ a b e, (∑ c ∈ s₃, ∑ d ∈ s₄, f a b c d e) = ∑ d ∈ s₄, ∑ c ∈ s₃, f a b c d e :=
    fun _ _ _ => Finset.sum_comm
  simp_rw [h3]
  have h4 : ∀ a, (∑ b ∈ s₂, ∑ e ∈ s₅, ∑ d ∈ s₄, ∑ c ∈ s₃, f a b c d e) =
      ∑ e ∈ s₅, ∑ b ∈ s₂, ∑ d ∈ s₄, ∑ c ∈ s₃, f a b c d e := fun _ => Finset.sum_comm
  simp_rw [h4]
  have h5 : ∀ a e, (∑ b ∈ s₂, ∑ d ∈ s₄, ∑ c ∈ s₃, f a b c d e) =
      ∑ d ∈ s₄, ∑ b ∈ s₂, ∑ c ∈ s₃, f a b c d e := fun _ _ => Finset.sum_comm
  simp_rw [h5]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro e _
  rw [Finset.sum_comm]

lemma h5Dispersion_mul_three_sums {α₁ α₂ α₃ : Type*} (s₁ : Finset α₁) (s₂ : Finset α₂) (s₃ : Finset α₃)
    (f : α₁ → ℝ) (g : α₂ → ℝ) (h : α₃ → ℝ) (c : ℝ) :
    c * (∑ a ∈ s₁, f a) * (∑ b ∈ s₂, g b) * (∑ d ∈ s₃, h d) =
    ∑ a ∈ s₁, ∑ b ∈ s₂, ∑ d ∈ s₃, f a * g b * h d * c := by
  have h1 : c * (∑ a ∈ s₁, f a) = ∑ a ∈ s₁, c * f a := Finset.mul_sum s₁ f c
  rw [h1, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro a _
  have h2 : (c * f a) * (∑ b ∈ s₂, g b) = ∑ b ∈ s₂, (c * f a) * g b := Finset.mul_sum s₂ g (c * f a)
  rw [h2, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro d _; ring

lemma h5Dispersion_norm_lam_mul_le {B₀ : ℝ} (hB₀ : 1 ≤ B₀) {lam : ℕ → ℕ → ℂ}
    (hlam : LamDivisorBounded B₀ lam) {q r₁ r₂ : ℕ} (hq1 : 1 ≤ q) (hr₁1 : 1 ≤ r₁) (hr₂1 : 1 ≤ r₂) :
    ‖lam q r₁‖ * ‖lam q r₂‖ ≤
      (q.divisors.card : ℝ) ^ (2 * B₀) * (r₁.divisors.card : ℝ) ^ B₀ * (r₂.divisors.card : ℝ) ^ B₀ := by
  have h1 := (hlam q r₁ hq1 hr₁1).trans
    ((Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast card_divisors_mul_le hq1 hr₁1) (by linarith : (0 : ℝ) ≤ B₀)).trans_eq
      (Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
  have h2 := (hlam q r₂ hq1 hr₂1).trans
    ((Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast card_divisors_mul_le hq1 hr₂1) (by linarith : (0 : ℝ) ≤ B₀)).trans_eq
      (Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
  have hq2B : (q.divisors.card : ℝ) ^ B₀ * (q.divisors.card : ℝ) ^ B₀ = (q.divisors.card : ℝ) ^ (2 * B₀) := by
    rw [← Real.rpow_add (by exact_mod_cast divisors_card_pos_of_pos hq1), two_mul]
  have hnn1 : 0 ≤ (q.divisors.card : ℝ) ^ B₀ * (r₁.divisors.card : ℝ) ^ B₀ :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  refine (mul_le_mul h1 h2 (norm_nonneg _) hnn1).trans_eq ?_
  calc ((q.divisors.card : ℝ) ^ B₀ * (r₁.divisors.card : ℝ) ^ B₀) *
        ((q.divisors.card : ℝ) ^ B₀ * (r₂.divisors.card : ℝ) ^ B₀)
      = ((q.divisors.card : ℝ) ^ B₀ * (q.divisors.card : ℝ) ^ B₀) *
          (r₁.divisors.card : ℝ) ^ B₀ * (r₂.divisors.card : ℝ) ^ B₀ := by ring
    _ = _ := by rw [hq2B]


private lemma dispersion1_tri_bound
    {a : ℤ} {B₀ C_tr : ℝ} (hB₀ : 1 ≤ B₀) (hCtr : 0 < C_tr)
    (htriv : ∀ (q : ℕ), 1 ≤ q → ∀ (X : ℝ), 0 < X → ∀ (N : ℕ), 3 * X ≤ (N : ℝ) →
      ‖(∑ m ∈ (Finset.Icc 1 N).filter (fun m : ℕ => Nat.Coprime m q), SwitchSqrt.bumpC ((m : ℝ) / X)) -
        ((((q.totient : ℝ) / (q : ℝ)) * X : ℝ) : ℂ) * SwitchSqrt.bumpHat 0‖ ≤
      C_tr * (q.divisors.card : ℝ))
    {Q R M N : ℝ} (hQ_pos : 0 < Q) (hM_pos : 0 < M)
    {lam : ℕ → ℕ → ℂ} {α : ℕ → ℂ} (hlam : LamDivisorBounded B₀ lam) :
    ‖dispersionS1 a Q R M N lam α - dispersionSMT a Q R M N lam α‖ ≤
      C_tr * (∑ n ∈ dyadicIoc N, ‖α n‖) ^ 2 *
        (∑ r ∈ (dyadicIoc R).filter (fun r => Nat.Coprime r a.natAbs),
          ((r.divisors.card : ℝ) ^ (B₀ + 1)) / (r.totient : ℝ)) ^ 2 *
        (∑ q ∈ (Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).filter (fun q => Nat.Coprime q a.natAbs),
          if Q / 2 < (q : ℝ) then ((q.divisors.card : ℝ) ^ (2 * B₀ + 1)) / ((q.totient : ℝ) ^ 2) else 0) := by
  let X_q : ℕ := ⌊3 * Q⌋₊ + 1
  let X_m : ℕ := ⌊3 * M⌋₊ + 1
  let Qset := (Finset.Icc 1 X_q).filter (fun q => Nat.Coprime q a.natAbs)
  let Rset := (dyadicIoc R).filter (fun r => Nat.Coprime r a.natAbs)
  have hXm_ge : 3 * M ≤ (X_m : ℝ) := by
    dsimp only [X_m]; push_cast; exact (Nat.lt_floor_add_one (3 * M)).le
  have hdiff : dispersionS1 a Q R M N lam α - dispersionSMT a Q R M N lam α =
      ∑ q ∈ Qset, ((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) *
        ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
          (lam q r₁ * starRingEnd ℂ (lam q r₂) /
            ((((q * r₁).totient : ℕ) : ℂ) * (((q * r₂).totient : ℕ) : ℂ))) *
          (∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ => Nat.Coprime n₁ (q * r₁)),
            ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ => Nat.Coprime n₂ (q * r₂)),
              α n₁ * starRingEnd ℂ (α n₂)) *
          ((∑ m ∈ (Finset.Icc 1 X_m).filter (fun m => Nat.Coprime m (q * r₁ * r₂)),
              SwitchSqrt.bumpC ((m : ℝ) / M)) -
            (((((q * r₁ * r₂).totient : ℝ) / ((q * r₁ * r₂ : ℕ) : ℝ)) * M : ℝ) : ℂ) *
              SwitchSqrt.bumpHat 0) := by
    unfold dispersionS1 dispersionSMT
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro q _
    rw [mul_left_comm ((M : ℂ) * SwitchSqrt.bumpHat 0), ← mul_sub]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro r₁ _
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro r₂ _
    have hfactor : (∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ => Nat.Coprime n₁ (q * r₁)),
        ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ => Nat.Coprime n₂ (q * r₂)),
          α n₁ * starRingEnd ℂ (α n₂) *
            ∑ m ∈ (Finset.Icc 1 X_m).filter (fun m => Nat.Coprime m (q * r₁ * r₂)),
              SwitchSqrt.bumpC ((m : ℝ) / M)) =
        (∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ => Nat.Coprime n₁ (q * r₁)),
          ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ => Nat.Coprime n₂ (q * r₂)),
            α n₁ * starRingEnd ℂ (α n₂)) *
        (∑ m ∈ (Finset.Icc 1 X_m).filter (fun m => Nat.Coprime m (q * r₁ * r₂)),
          SwitchSqrt.bumpC ((m : ℝ) / M)) := by
      simp_rw [← Finset.sum_mul]
    rw [hfactor]; push_cast; ring
  rw [hdiff]
  refine (norm_sum_le _ _).trans ?_
  have hrhs_eq : C_tr * (∑ n ∈ dyadicIoc N, ‖α n‖) ^ 2 *
        (∑ r ∈ Rset, ((r.divisors.card : ℝ) ^ (B₀ + 1)) / (r.totient : ℝ)) ^ 2 *
        (∑ q ∈ Qset, if Q / 2 < (q : ℝ) then ((q.divisors.card : ℝ) ^ (2 * B₀ + 1)) / ((q.totient : ℝ) ^ 2) else 0) =
      ∑ q ∈ Qset, if Q / 2 < (q : ℝ) then
        C_tr * (∑ n ∈ dyadicIoc N, ‖α n‖) ^ 2 *
          (∑ r ∈ Rset, ((r.divisors.card : ℝ) ^ (B₀ + 1)) / (r.totient : ℝ)) ^ 2 *
          (((q.divisors.card : ℝ) ^ (2 * B₀ + 1)) / ((q.totient : ℝ) ^ 2)) else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro q _
    by_cases hql : Q / 2 < (q : ℝ)
    · simp only [hql, ↓reduceIte]
    · simp only [hql, ↓reduceIte, mul_zero]
  change (∑ q ∈ Qset, ‖((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) * _‖) ≤ _
  rw [show C_tr * (∑ n ∈ dyadicIoc N, ‖α n‖) ^ 2 *
      (∑ r ∈ (dyadicIoc R).filter (fun r => Nat.Coprime r a.natAbs),
        ((r.divisors.card : ℝ) ^ (B₀ + 1)) / (r.totient : ℝ)) ^ 2 *
      (∑ q ∈ (Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).filter (fun q => Nat.Coprime q a.natAbs),
        if Q / 2 < (q : ℝ) then ((q.divisors.card : ℝ) ^ (2 * B₀ + 1)) / ((q.totient : ℝ) ^ 2) else 0) =
      ∑ q ∈ Qset, if Q / 2 < (q : ℝ) then
        C_tr * (∑ n ∈ dyadicIoc N, ‖α n‖) ^ 2 *
          (∑ r ∈ Rset, ((r.divisors.card : ℝ) ^ (B₀ + 1)) / (r.totient : ℝ)) ^ 2 *
          (((q.divisors.card : ℝ) ^ (2 * B₀ + 1)) / ((q.totient : ℝ) ^ 2)) else 0 from hrhs_eq]
  apply Finset.sum_le_sum; intro q hq
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
  by_cases hb0 : SwitchSqrt.bumpFun ((q : ℝ) / Q) = 0
  · rw [hb0, Complex.ofReal_zero, zero_mul, norm_zero]
    by_cases hql : Q / 2 < (q : ℝ)
    · rw [ite_eq_left hql]
      exact mul_nonneg (mul_nonneg (mul_nonneg hCtr.le (sq_nonneg _)) (sq_nonneg _)) (by positivity)
    · rw [ite_eq_right hql]
  · have hqlo : Q / 2 < (q : ℝ) := (bumpFun_ne_zero_bounds hQ_pos hb0).1
    simp only [hqlo, ↓reduceIte]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (SwitchSqrt.bumpFun_nonneg _)]
    refine (mul_le_of_le_one_left (norm_nonneg _) (SwitchSqrt.bumpFun_le_one _)).trans ?_
    refine (norm_sum_le _ _).trans ?_
    have hr_in : ∀ r₁ ∈ Rset, ‖∑ r₂ ∈ Rset,
        (lam q r₁ * starRingEnd ℂ (lam q r₂) /
          ((((q * r₁).totient : ℕ) : ℂ) * (((q * r₂).totient : ℕ) : ℂ))) *
        (∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ => Nat.Coprime n₁ (q * r₁)),
          ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ => Nat.Coprime n₂ (q * r₂)),
            α n₁ * starRingEnd ℂ (α n₂)) *
        ((∑ m ∈ (Finset.Icc 1 X_m).filter (fun m => Nat.Coprime m (q * r₁ * r₂)),
            SwitchSqrt.bumpC ((m : ℝ) / M)) -
          (((((q * r₁ * r₂).totient : ℝ) / ((q * r₁ * r₂ : ℕ) : ℝ)) * M : ℝ) : ℂ) *
            SwitchSqrt.bumpHat 0)‖ ≤
        C_tr * (∑ n ∈ dyadicIoc N, ‖α n‖) ^ 2 *
          (((q.divisors.card : ℝ) ^ (2 * B₀ + 1)) / ((q.totient : ℝ) ^ 2)) *
          (((r₁.divisors.card : ℝ) ^ (B₀ + 1)) / (r₁.totient : ℝ)) *
          (∑ r₂ ∈ Rset, ((r₂.divisors.card : ℝ) ^ (B₀ + 1)) / (r₂.totient : ℝ)) := by
      intro r₁ hr₁
      have hr₁1 : 1 ≤ r₁ := (Finset.mem_Icc.mp (dyadicIoc_subset_Icc_nonneg R (Finset.mem_filter.mp hr₁).1)).1
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro r₂ hr₂
      have hr₂1 : 1 ≤ r₂ := (Finset.mem_Icc.mp (dyadicIoc_subset_Icc_nonneg R (Finset.mem_filter.mp hr₂).1)).1
      have hqr12_pos : 1 ≤ q * r₁ * r₂ := Nat.mul_pos (Nat.mul_pos hq1 hr₁1) hr₂1
      have htr_bd := htriv (q * r₁ * r₂) hqr12_pos M hM_pos X_m hXm_ge
      have hα_bd : ‖∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ => Nat.Coprime n₁ (q * r₁)),
          ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ => Nat.Coprime n₂ (q * r₂)),
            α n₁ * starRingEnd ℂ (α n₂)‖ ≤ (∑ n ∈ dyadicIoc N, ‖α n‖) ^ 2 := by
        have h1 : ‖∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ => Nat.Coprime n₁ (q * r₁)),
            ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ => Nat.Coprime n₂ (q * r₂)),
              α n₁ * starRingEnd ℂ (α n₂)‖ ≤
            ∑ n₁ ∈ dyadicIoc N, ∑ n₂ ∈ dyadicIoc N, ‖α n₁‖ * ‖α n₂‖ := by
          refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n₁ _ => (norm_sum_le _ _).trans ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))))
          refine (Finset.sum_le_sum fun n₂ _ => by rw [norm_mul, starRingEnd_apply, norm_star]).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)))
        exact h1.trans_eq (by rw [sq, Finset.sum_mul]; apply Finset.sum_congr rfl; intro _ _; rw [Finset.mul_sum])
      have hlam1 : ‖lam q r₁‖ ≤ ((q.divisors.card : ℝ) ^ B₀) * ((r₁.divisors.card : ℝ) ^ B₀) := by
        have hd : ((q * r₁).divisors.card : ℝ) ≤ (q.divisors.card : ℝ) * (r₁.divisors.card : ℝ) := by
          exact_mod_cast card_divisors_mul_le hq1 hr₁1
        exact (hlam q r₁ hq1 hr₁1).trans
          ((Real.rpow_le_rpow (Nat.cast_nonneg _) hd (by linarith : (0 : ℝ) ≤ B₀)).trans_eq
            (Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
      have hlam2 : ‖starRingEnd ℂ (lam q r₂)‖ ≤ ((q.divisors.card : ℝ) ^ B₀) * ((r₂.divisors.card : ℝ) ^ B₀) := by
        rw [starRingEnd_apply, norm_star]
        have hd : ((q * r₂).divisors.card : ℝ) ≤ (q.divisors.card : ℝ) * (r₂.divisors.card : ℝ) := by
          exact_mod_cast card_divisors_mul_le hq1 hr₂1
        exact (hlam q r₂ hq1 hr₂1).trans
          ((Real.rpow_le_rpow (Nat.cast_nonneg _) hd (by linarith : (0 : ℝ) ≤ B₀)).trans_eq
            (Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
      have hdiv_3 : ((q * r₁ * r₂).divisors.card : ℝ) ≤
          (q.divisors.card : ℝ) * (r₁.divisors.card : ℝ) * (r₂.divisors.card : ℝ) := by
        have h1 := card_divisors_mul_le (Nat.mul_pos hq1 hr₁1) hr₂1
        have h2 := card_divisors_mul_le hq1 hr₁1
        exact_mod_cast h1.trans (Nat.mul_le_mul_right _ h2)
      have htot1 : (q.totient : ℝ) * (r₁.totient : ℝ) ≤ ((q * r₁).totient : ℝ) := by
        exact_mod_cast ExceptionalModuli.totient_mul_ge q r₁
      have htot2 : (q.totient : ℝ) * (r₂.totient : ℝ) ≤ ((q * r₂).totient : ℝ) := by
        exact_mod_cast ExceptionalModuli.totient_mul_ge q r₂
      have hqt_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
      have hr1t_pos : (0 : ℝ) < (r₁.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hr₁1
      have hr2t_pos : (0 : ℝ) < (r₂.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hr₂1
      have hfrac : ‖lam q r₁ * starRingEnd ℂ (lam q r₂) /
          ((((q * r₁).totient : ℕ) : ℂ) * (((q * r₂).totient : ℕ) : ℂ))‖ ≤
          ((q.divisors.card : ℝ) ^ (2 * B₀) * (r₁.divisors.card : ℝ) ^ B₀ * (r₂.divisors.card : ℝ) ^ B₀) /
            ((q.totient : ℝ) ^ 2 * (r₁.totient : ℝ) * (r₂.totient : ℝ)) := by
        rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
        have hnum : ‖lam q r₁‖ * ‖starRingEnd ℂ (lam q r₂)‖ ≤
            (q.divisors.card : ℝ) ^ (2 * B₀) * (r₁.divisors.card : ℝ) ^ B₀ * (r₂.divisors.card : ℝ) ^ B₀ := by
          have hprod := mul_le_mul hlam1 hlam2 (norm_nonneg _) (by positivity)
          have hq2B : (q.divisors.card : ℝ) ^ B₀ * (q.divisors.card : ℝ) ^ B₀ =
              (q.divisors.card : ℝ) ^ (2 * B₀) := by
            rw [← Real.rpow_add (by exact_mod_cast divisors_card_pos_of_pos hq1), two_mul]
          calc ‖lam q r₁‖ * ‖starRingEnd ℂ (lam q r₂)‖
              ≤ ((q.divisors.card : ℝ) ^ B₀ * (r₁.divisors.card : ℝ) ^ B₀) *
                  ((q.divisors.card : ℝ) ^ B₀ * (r₂.divisors.card : ℝ) ^ B₀) := hprod
            _ = ((q.divisors.card : ℝ) ^ B₀ * (q.divisors.card : ℝ) ^ B₀) *
                  (r₁.divisors.card : ℝ) ^ B₀ * (r₂.divisors.card : ℝ) ^ B₀ := by ring
            _ = _ := by rw [hq2B]
        have hden : (q.totient : ℝ) ^ 2 * (r₁.totient : ℝ) * (r₂.totient : ℝ) ≤
            ((q * r₁).totient : ℝ) * ((q * r₂).totient : ℝ) := by
          have hmul := mul_le_mul htot1 htot2 (by positivity) (by positivity)
          linarith only [hmul, show (q.totient : ℝ) * (r₁.totient : ℝ) * ((q.totient : ℝ) * (r₂.totient : ℝ)) =
              (q.totient : ℝ) ^ 2 * (r₁.totient : ℝ) * (r₂.totient : ℝ) by ring]
        exact div_le_div₀ (by positivity) hnum (by positivity) hden
      rw [norm_mul, norm_mul]
      have hprod3 := mul_le_mul (mul_le_mul hfrac hα_bd (norm_nonneg _) (by positivity))
        (htr_bd.trans (mul_le_mul_of_nonneg_left hdiv_3 hCtr.le)) (norm_nonneg _) (by positivity)
      refine hprod3.trans_eq ?_
      have hq_exp : (q.divisors.card : ℝ) ^ (2 * B₀) * (q.divisors.card : ℝ) =
          (q.divisors.card : ℝ) ^ (2 * B₀ + 1) := by
        rw [Real.rpow_add (by exact_mod_cast divisors_card_pos_of_pos hq1), Real.rpow_one]
      have hr1_exp : (r₁.divisors.card : ℝ) ^ B₀ * (r₁.divisors.card : ℝ) =
          (r₁.divisors.card : ℝ) ^ (B₀ + 1) := by
        rw [Real.rpow_add (by exact_mod_cast divisors_card_pos_of_pos hr₁1), Real.rpow_one]
      have hr2_exp : (r₂.divisors.card : ℝ) ^ B₀ * (r₂.divisors.card : ℝ) =
          (r₂.divisors.card : ℝ) ^ (B₀ + 1) := by
        rw [Real.rpow_add (by exact_mod_cast divisors_card_pos_of_pos hr₂1), Real.rpow_one]
      calc ((q.divisors.card : ℝ) ^ (2 * B₀) * (r₁.divisors.card : ℝ) ^ B₀ * (r₂.divisors.card : ℝ) ^ B₀) /
            ((q.totient : ℝ) ^ 2 * (r₁.totient : ℝ) * (r₂.totient : ℝ)) *
            (∑ n ∈ dyadicIoc N, ‖α n‖) ^ 2 *
            (C_tr * ((q.divisors.card : ℝ) * (r₁.divisors.card : ℝ) * (r₂.divisors.card : ℝ)))
          = C_tr * (∑ n ∈ dyadicIoc N, ‖α n‖) ^ 2 *
              (((q.divisors.card : ℝ) ^ (2 * B₀) * (q.divisors.card : ℝ)) / ((q.totient : ℝ) ^ 2)) *
              (((r₁.divisors.card : ℝ) ^ B₀ * (r₁.divisors.card : ℝ)) / (r₁.totient : ℝ)) *
              (((r₂.divisors.card : ℝ) ^ B₀ * (r₂.divisors.card : ℝ)) / (r₂.totient : ℝ)) := by ring
        _ = _ := by rw [hq_exp, hr1_exp, hr2_exp]
    refine (Finset.sum_le_sum hr_in).trans_eq ?_
    rw [sq, ← Finset.sum_mul, ← Finset.mul_sum]; ring



theorem dispersion_sum1
    (a : ℤ) (A B₀ : ℝ) (hA : 0 < A) (hB₀ : 1 ≤ B₀) :
    ∃ C_d1 C_M : ℝ, 0 < C_d1 ∧ 0 < C_M ∧
      ∀ (x Q R M N : ℝ), 16 ≤ x →
        (1 : ℝ) / 2 ≤ Q → (1 : ℝ) / 2 ≤ R → 1 ≤ N → (Real.log x) ^ C_M ≤ M →
        Q ≤ x → R ≤ x → N ≤ x →
        ∀ (lam : ℕ → ℕ → ℂ) (α : ℕ → ℂ),
          LamDivisorBounded B₀ lam → DivisorBounded B₀ α →
          ‖dispersionS1 a Q R M N lam α - dispersionSMT a Q R M N lam α‖ ≤
            C_d1 * M * N ^ 2 / (Q * (Real.log x) ^ (2 * A)) := by
  obtain ⟨C_tr, hCtr, htriv⟩ := trivial_completion_bump
  obtain ⟨kB, hkB_def⟩ : ∃ k : ℕ, k = ⌈B₀⌉₊ := ⟨_, rfl⟩
  obtain ⟨E_tot, hEtot_def⟩ : ∃ E : ℕ, E = 2 ^ (2 * kB + 1) + 2 ^ (kB + 1) + 2 ^ (kB + 1) + 2 ^ kB + 2 ^ kB + 6 := ⟨_, rfl⟩
  obtain ⟨C_M, hCM_def⟩ : ∃ C_M : ℝ, C_M = 2 * A + (E_tot : ℝ) + 4 := ⟨_, rfl⟩
  have hCM_pos : 0 < C_M := by rw [hCM_def]; positivity
  obtain ⟨C_d1, hCd1_def⟩ : ∃ C_d1 : ℝ, C_d1 = 256 * C_tr * (4 : ℝ) ^ E_tot := ⟨_, rfl⟩
  have hCd1_pos : 0 < C_d1 := by rw [hCd1_def]; positivity
  refine ⟨C_d1, C_M, hCd1_pos, hCM_pos, ?_⟩
  intro x Q R M N hx hQ hR hN hM_ge hQx hRx hNx lam α hlam hα
  have hx0 : 0 < x := by linarith
  have hlogx_gt1 : 1 < Real.log x := by
    have h1 : Real.exp 1 < 16 := by have := Real.exp_one_lt_d9; linarith
    simpa using Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hx)
  have hlogx_pos : 0 < Real.log x := by linarith
  have hM_pos : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hlogx_pos _) hM_ge
  have hQ_pos : 0 < Q := by linarith
  have hR_pos : 0 < R := by linarith
  let X_q : ℕ := ⌊3 * Q⌋₊ + 1
  let Qset := (Finset.Icc 1 X_q).filter (fun q => Nat.Coprime q a.natAbs)
  let Rset := (dyadicIoc R).filter (fun r => Nat.Coprime r a.natAbs)
  have hlog_bd : ∀ Y : ℕ, 1 ≤ Y → (Y : ℝ) ≤ 6 * x → 1 + Real.log (Y : ℝ) ≤ 4 * Real.log x := by
    intro Y hY1 hYle
    have h6 : Real.log 6 ≤ 2 := by
      have h6lt : (6 : ℝ) < Real.exp 2 := by
        have := Real.exp_one_gt_d9
        have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith
      simpa using (Real.log_lt_log (by norm_num) h6lt).le
    have h1 : Real.log (Y : ℝ) ≤ Real.log (6 * x) := Real.log_le_log (by exact_mod_cast hY1) hYle
    rw [Real.log_mul (by norm_num) hx0.ne'] at h1
    linarith
  have hsum_α : (∑ n ∈ dyadicIoc N, ‖α n‖) ≤ 2 * N * (4 * Real.log x) ^ (2 ^ kB) := by
    have hsub := dyadicIoc_subset_Icc hN
    have hfl1 : 1 ≤ ⌊2 * N⌋₊ := Nat.le_floor (by norm_num; linarith)
    have hfl_le : (⌊2 * N⌋₊ : ℝ) ≤ 2 * N := Nat.floor_le (by positivity)
    have hlogN := hlog_bd ⌊2 * N⌋₊ hfl1 (by linarith)
    calc (∑ n ∈ dyadicIoc N, ‖α n‖)
        ≤ ∑ n ∈ dyadicIoc N, ((n.divisors.card : ℝ) ^ B₀) :=
          Finset.sum_le_sum fun n hn => hα n (Finset.mem_Icc.mp (hsub hn)).1
      _ ≤ ∑ n ∈ Finset.Icc 1 ⌊2 * N⌋₊, ((n.divisors.card : ℝ) ^ B₀) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ (⌊2 * N⌋₊ : ℝ) * (Real.log (⌊2 * N⌋₊ : ℝ) + 1) ^ (2 ^ kB) := by
          rw [hkB_def]; exact sum_divisors_rpow_le (B := B₀) (by linarith) hfl1
      _ ≤ (2 * N) * (4 * Real.log x) ^ (2 ^ kB) :=
          mul_le_mul hfl_le (pow_le_pow_left₀ (by have := Real.log_nonneg (by exact_mod_cast hfl1 : (1 : ℝ) ≤ (⌊2 * N⌋₊ : ℝ)); linarith)
            (by linarith) _) (by positivity) (by positivity)
  have hsum_r : (∑ r ∈ Rset, ((r.divisors.card : ℝ) ^ (B₀ + 1)) / (r.totient : ℝ)) ≤
      2 * (4 * Real.log x) ^ (2 ^ (kB + 1) + 1) := by
    have hfl1 : 1 ≤ ⌊2 * R⌋₊ := Nat.le_floor (by norm_num; linarith)
    have hsub : Rset ⊆ Finset.Icc 1 ⌊2 * R⌋₊ :=
      (Finset.filter_subset _ _).trans (dyadicIoc_subset_Icc_nonneg R)
    have hlogR := hlog_bd ⌊2 * R⌋₊ hfl1 (by linarith [Nat.floor_le (by positivity : 0 ≤ 2 * R)])
    have hceil : ⌈B₀ + 1⌉₊ ≤ kB + 1 := Nat.ceil_le.mpr (by rw [hkB_def]; push_cast; linarith [Nat.le_ceil B₀])
    calc (∑ r ∈ Rset, ((r.divisors.card : ℝ) ^ (B₀ + 1)) / (r.totient : ℝ))
        ≤ ∑ r ∈ Finset.Icc 1 ⌊2 * R⌋₊, ((r.divisors.card : ℝ) ^ (B₀ + 1)) / (r.totient : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ 2 * (1 + Real.log (⌊2 * R⌋₊ : ℝ)) ^ (2 ^ ⌈B₀ + 1⌉₊ + 1) :=
          sum_divisors_rpow_div_totient_le (B := B₀ + 1) (by linarith) hfl1
      _ ≤ 2 * (4 * Real.log x) ^ (2 ^ (kB + 1) + 1) :=
          mul_le_mul_of_nonneg_left
            ((pow_le_pow_left₀ (by have := Real.log_nonneg (by exact_mod_cast hfl1 : (1 : ℝ) ≤ (⌊2 * R⌋₊ : ℝ)); linarith)
              hlogR _).trans (pow_le_pow_right₀ (by linarith) (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hceil) 1)))
            (by norm_num)
  have hsum_q : (∑ q ∈ Qset,
      if Q / 2 < (q : ℝ) then ((q.divisors.card : ℝ) ^ (2 * B₀ + 1)) / ((q.totient : ℝ) ^ 2) else 0) ≤
      (4 / Q) * (2 * (4 * Real.log x) ^ (2 ^ (2 * kB + 1) + 2)) := by
    have hXq1 : 1 ≤ X_q := by omega
    have hXq_le : (X_q : ℝ) ≤ 6 * x := by
      dsimp only [X_q]; push_cast
      have := Nat.floor_le (by positivity : 0 ≤ 3 * Q)
      linarith
    have hlogQ := hlog_bd X_q hXq1 hXq_le
    have hceil2 : ⌈2 * B₀ + 1⌉₊ ≤ 2 * kB + 1 :=
      Nat.ceil_le.mpr (by rw [hkB_def]; push_cast; linarith [Nat.le_ceil B₀])
    have htot_ge : ∀ q ∈ Qset, Q / 2 < (q : ℝ) →
        (1 : ℝ) / (q.totient : ℝ) ≤ (4 / Q) * (1 + Real.log (X_q : ℝ)) := by
      intro q hq hqlo
      have hqI := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
      have hq1 : 1 ≤ q := hqI.1
      have hq_le : (q : ℝ) ≤ (X_q : ℝ) := by exact_mod_cast hqI.2
      have hq_tot_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
      have hdiv := ExceptionalModuli.div_totient_le_two_mul_one_add_log q hq1
      have hlog_q : 1 + Real.log (q : ℝ) ≤ 1 + Real.log (X_q : ℝ) := by
        linarith [Real.log_le_log (by exact_mod_cast hq1) hq_le]
      calc (1 : ℝ) / (q.totient : ℝ)
          = ((q : ℝ) / (q.totient : ℝ)) / (q : ℝ) := by field_simp [hq_tot_pos.ne']
        _ ≤ (2 * (1 + Real.log (q : ℝ))) / (q : ℝ) :=
            div_le_div_of_nonneg_right hdiv (by positivity)
        _ ≤ (2 * (1 + Real.log (X_q : ℝ))) / (Q / 2) :=
            div_le_div₀ (by positivity) (by linarith) (by positivity) hqlo.le
        _ = (4 / Q) * (1 + Real.log (X_q : ℝ)) := by ring
    calc (∑ q ∈ Qset, if Q / 2 < (q : ℝ) then ((q.divisors.card : ℝ) ^ (2 * B₀ + 1)) / ((q.totient : ℝ) ^ 2) else 0)
        ≤ ∑ q ∈ Qset, (4 / Q) * (1 + Real.log (X_q : ℝ)) *
            (((q.divisors.card : ℝ) ^ (2 * B₀ + 1)) / (q.totient : ℝ)) := by
          apply Finset.sum_le_sum; intro q hq
          split_ifs with hqlo
          · have h1 := htot_ge q hq hqlo
            have hrew : ((q.divisors.card : ℝ) ^ (2 * B₀ + 1)) / ((q.totient : ℝ) ^ 2) =
                (1 / (q.totient : ℝ)) * (((q.divisors.card : ℝ) ^ (2 * B₀ + 1)) / (q.totient : ℝ)) := by ring
            rw [hrew]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
          · positivity
      _ = (4 / Q) * (1 + Real.log (X_q : ℝ)) *
            ∑ q ∈ Qset, ((q.divisors.card : ℝ) ^ (2 * B₀ + 1)) / (q.totient : ℝ) := (Finset.mul_sum ..).symm
      _ ≤ (4 / Q) * (4 * Real.log x) *
            (2 * (1 + Real.log (X_q : ℝ)) ^ (2 ^ ⌈2 * B₀ + 1⌉₊ + 1)) := by
          have hsubQ : Qset ⊆ Finset.Icc 1 X_q := Finset.filter_subset _ _
          have hsumQ := (Finset.sum_le_sum_of_subset_of_nonneg hsubQ (fun _ _ _ => by positivity)).trans
            (sum_divisors_rpow_div_totient_le (B := 2 * B₀ + 1) (by linarith) hXq1)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hlogQ (by positivity)) hsumQ
            (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
      _ ≤ (4 / Q) * (2 * (4 * Real.log x) ^ (2 ^ (2 * kB + 1) + 2)) := by
          have hpow1 : (1 + Real.log (X_q : ℝ)) ^ (2 ^ ⌈2 * B₀ + 1⌉₊ + 1) ≤
              (4 * Real.log x) ^ (2 ^ (2 * kB + 1) + 1) :=
            (pow_le_pow_left₀ (by have := Real.log_nonneg (by exact_mod_cast hXq1 : (1 : ℝ) ≤ (X_q : ℝ)); linarith)
              hlogQ _).trans (pow_le_pow_right₀ (by linarith)
                (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hceil2) 1))
          have hrew : (4 / Q) * (4 * Real.log x) * (2 * (4 * Real.log x) ^ (2 ^ (2 * kB + 1) + 1)) =
              (4 / Q) * (2 * (4 * Real.log x) ^ (2 ^ (2 * kB + 1) + 2)) := by
            rw [show 2 ^ (2 * kB + 1) + 2 = (2 ^ (2 * kB + 1) + 1) + 1 by omega, pow_succ]; ring
          rw [← hrew]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow1 (by norm_num)) (by positivity)
  have htri := dispersion1_tri_bound (a := a) hB₀ hCtr htriv hQ_pos hM_pos hlam (R := R) (N := N) (α := α)
  have hcomb : C_tr * (∑ n ∈ dyadicIoc N, ‖α n‖) ^ 2 *
        (∑ r ∈ Rset, ((r.divisors.card : ℝ) ^ (B₀ + 1)) / (r.totient : ℝ)) ^ 2 *
        (∑ q ∈ Qset, if Q / 2 < (q : ℝ) then ((q.divisors.card : ℝ) ^ (2 * B₀ + 1)) / ((q.totient : ℝ) ^ 2) else 0) ≤
      C_d1 * (Real.log x) ^ E_tot * N ^ 2 / Q := by
    have h1 := pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) hsum_α 2
    have h2 := pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => by positivity)) hsum_r 2
    have hprod := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1 hCtr.le) h2 (by positivity) (by positivity))
      hsum_q (Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)) (by positivity)
    refine hprod.trans ?_
    have hexp_eq : ((4 * Real.log x) ^ (2 ^ kB)) ^ 2 * ((4 * Real.log x) ^ (2 ^ (kB + 1) + 1)) ^ 2 *
        (4 * Real.log x) ^ (2 ^ (2 * kB + 1) + 2) ≤ (4 * Real.log x) ^ E_tot := by
      have heq1 : ((4 * Real.log x) ^ (2 ^ kB)) ^ 2 * ((4 * Real.log x) ^ (2 ^ (kB + 1) + 1)) ^ 2 *
          (4 * Real.log x) ^ (2 ^ (2 * kB + 1) + 2) =
          (4 * Real.log x) ^ (2 * 2 ^ kB + 2 * (2 ^ (kB + 1) + 1) + (2 ^ (2 * kB + 1) + 2)) := by
        rw [← pow_mul, ← pow_mul, mul_comm (2 ^ kB) 2, mul_comm (2 ^ (kB + 1) + 1) 2, ← pow_add, ← pow_add]
      rw [heq1]
      exact pow_le_pow_right₀ (by linarith) (by rw [hEtot_def]; omega)
    have hrew : C_tr * (2 * N * (4 * Real.log x) ^ (2 ^ kB)) ^ 2 *
          (2 * (4 * Real.log x) ^ (2 ^ (kB + 1) + 1)) ^ 2 *
          ((4 / Q) * (2 * (4 * Real.log x) ^ (2 ^ (2 * kB + 1) + 2))) =
        128 * C_tr * (((4 * Real.log x) ^ (2 ^ kB)) ^ 2 * ((4 * Real.log x) ^ (2 ^ (kB + 1) + 1)) ^ 2 *
          (4 * Real.log x) ^ (2 ^ (2 * kB + 1) + 2)) * N ^ 2 / Q := by ring
    rw [hrew, hCd1_def]
    have hpow_split : (4 * Real.log x) ^ E_tot = (4 : ℝ) ^ E_tot * (Real.log x) ^ E_tot := mul_pow _ _ _
    have hmul := mul_le_mul_of_nonneg_left hexp_eq (by positivity : (0 : ℝ) ≤ 128 * C_tr)
    have hmul2 := mul_le_mul_of_nonneg_right hmul (sq_nonneg N)
    have hdiv := div_le_div_of_nonneg_right hmul2 hQ_pos.le
    refine hdiv.trans ?_
    rw [hpow_split]
    have hnn : 0 ≤ C_tr * (4 : ℝ) ^ E_tot * (Real.log x) ^ E_tot * N ^ 2 / Q := by positivity
    have h128 : 128 * C_tr * ((4 : ℝ) ^ E_tot * (Real.log x) ^ E_tot) * N ^ 2 / Q =
        128 * (C_tr * (4 : ℝ) ^ E_tot * (Real.log x) ^ E_tot * N ^ 2 / Q) := by ring
    have h256 : 256 * C_tr * (4 : ℝ) ^ E_tot * (Real.log x) ^ E_tot * N ^ 2 / Q =
        256 * (C_tr * (4 : ℝ) ^ E_tot * (Real.log x) ^ E_tot * N ^ 2 / Q) := by ring
    rw [h128, h256]; linarith only [hnn]
  have hlog_M : (Real.log x) ^ E_tot ≤ M / (Real.log x) ^ (2 * A) := by
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos _)]
    calc (Real.log x) ^ E_tot * (Real.log x) ^ (2 * A)
        = (Real.log x) ^ ((E_tot : ℝ) + 2 * A) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hlogx_pos]
      _ ≤ (Real.log x) ^ C_M :=
          Real.rpow_le_rpow_of_exponent_le hlogx_gt1.le (by linarith only [hCM_def])
      _ ≤ M := hM_ge
  calc ‖_‖ ≤ C_d1 * (Real.log x) ^ E_tot * N ^ 2 / Q := htri.trans hcomb
    _ ≤ C_d1 * (M / (Real.log x) ^ (2 * A)) * N ^ 2 / Q :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_M hCd1_pos.le) (sq_nonneg N)) hQ_pos.le
    _ = C_d1 * M * N ^ 2 / (Q * (Real.log x) ^ (2 * A)) := by ring

end DispersionDefs



section Dispersion2

end Dispersion2
end
end Conjectures.Goldbach.Maynard11over21
