import Conjectures.Goldbach.Polymath8bZhang2014BoundedPrimeGaps246.Base

namespace Polymath246
noncomputable section
open Finset BigOperators

/-! ### Block 3 private helpers: generic transforms, boxes and arithmetic -/

def blk3_zT {K : ℕ} (R W : ℕ) (m : Fin K) (lam : (Fin K → ℕ) → ℝ) (a : Fin K → ℕ) : ℝ :=
  (∏ i : Fin K, (ArithmeticFunction.moebius (a i) : ℝ) * (TZPS.totient2 (a i) : ℝ)) *
    ∑ d ∈ (TZPS.TupleBox K R W).filter (fun d => d m = 1 ∧ ∀ i : Fin K, a i ∣ d i),
      lam d / (∏ i : Fin K, ((d i).totient : ℝ))

def blk3_Ym {K : ℕ} (R W : ℕ) (m : Fin K) (y : (Fin K → ℕ) → ℝ) (a : Fin K → ℕ) : ℝ :=
  ∑ rm ∈ TZPS.CoordSqf R W, y (Function.update a m rm) / (rm.totient : ℝ)

def blk3_H2 (W R : ℕ) : ℝ :=
  ∑ c ∈ TZPS.CoordSqf R W, (1 : ℝ) / (TZPS.totient2 c : ℝ)

lemma blk3_coord_mono {R M W x : ℕ} (h : R ≤ M) (hx : x ∈ TZPS.CoordSqf R W) :
    x ∈ TZPS.CoordSqf M W := by
  have hx' := TZPS.mem_CoordSqf_iff.mp hx
  exact TZPS.mem_CoordSqf_iff.mpr ⟨hx'.1, hx'.2.1.trans h, hx'.2.2.1, hx'.2.2.2⟩

lemma blk3_coord_dvd {R W x b : ℕ} (hx : x ∈ TZPS.CoordSqf R W) (hb : b ∣ x) :
    b ∈ TZPS.CoordSqf R W := by
  have hx' := TZPS.mem_CoordSqf_iff.mp hx
  exact TZPS.mem_CoordSqf_iff.mpr ⟨Nat.pos_of_dvd_of_pos hb hx'.1, (Nat.le_of_dvd hx'.1 hb).trans hx'.2.1,
    TZPS.squarefree_of_dvd hx'.2.2.1 hb, hx'.2.2.2.coprime_dvd_left hb⟩

lemma blk3_TB_mono {K R M W : ℕ} (h : R ≤ M) {d : Fin K → ℕ}
    (hd : d ∈ TZPS.TupleBox K R W) : d ∈ TZPS.TupleBox K M W := by
  have hd_tb := mem_filter.mp hd
  have hd' := TZPS.mem_SqfTupleBox_iff.mp hd_tb.1
  exact mem_filter.mpr ⟨TZPS.mem_SqfTupleBox_iff.mpr fun i =>
    ⟨(hd' i).1, (hd' i).2.1.trans h, (hd' i).2.2.1, (hd' i).2.2.2⟩, hd_tb.2.1, hd_tb.2.2.trans h⟩

lemma blk3_mem_Tm_of_dvd {K R W : ℕ} {m : Fin K} {a e : Fin K → ℕ}
    (he : e ∈ TZPS.TupleBox K R W) (hem : e m = 1) (hdvd : ∀ i, a i ∣ e i) :
    a ∈ TZPS.TupleBox K R W ∧ a m = 1 := by
  have he_tb := mem_filter.mp he
  have he' := TZPS.mem_SqfTupleBox_iff.mp he_tb.1
  have ha_sq : a ∈ TZPS.SqfTupleBox K R W := by
    rw [TZPS.mem_SqfTupleBox_iff]; intro i
    exact ⟨Nat.pos_of_dvd_of_pos (hdvd i) (he' i).1, (Nat.le_of_dvd (he' i).1 (hdvd i)).trans (he' i).2.1,
      TZPS.squarefree_of_dvd (he' i).2.2.1 (hdvd i), (he' i).2.2.2.coprime_dvd_left (hdvd i)⟩
  have hprod_dvd : (∏ i : Fin K, a i) ∣ ∏ i : Fin K, e i :=
    Finset.prod_dvd_prod_of_dvd a e fun i _ => hdvd i
  have he_pos : 0 < ∏ i : Fin K, e i := Finset.prod_pos fun i _ => (he' i).1
  refine ⟨mem_filter.mpr ⟨ha_sq, TZPS.squarefree_of_dvd he_tb.2.1 hprod_dvd,
    (Nat.le_of_dvd he_pos hprod_dvd).trans he_tb.2.2⟩, ?_⟩
  have h1 := hdvd m
  rw [hem] at h1
  exact Nat.dvd_one.mp h1

lemma blk3_zT_eq_zero {K R W : ℕ} (m : Fin K) (lam : (Fin K → ℕ) → ℝ) {a : Fin K → ℕ}
    (ha : ¬ (a ∈ TZPS.TupleBox K R W ∧ a m = 1)) : blk3_zT R W m lam a = 0 := by
  unfold blk3_zT
  have hemp : (TZPS.TupleBox K R W).filter (fun d => d m = 1 ∧ ∀ i : Fin K, a i ∣ d i) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro d hd hdc
    exact ha (blk3_mem_Tm_of_dvd hd hdc.1 hdc.2)
  rw [hemp, Finset.sum_empty, mul_zero]

lemma blk3_odd {M D c : ℕ} (hD : 2 ≤ D) (hc : c ∈ TZPS.CoordSqf M (TZPS.primorial D)) :
    ∀ p ∈ c.primeFactors, 3 ≤ p := by
  intro p hp
  have hc' := TZPS.mem_CoordSqf_iff.mp hc
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hp_gt : D < p := by
    by_contra hle
    exact hpp.not_dvd_one (hc'.2.2.2.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp)
      ((TZPS.prime_dvd_primorial_iff hpp).mpr (by omega)))
  omega

lemma blk3_tot2_le {a : ℕ} (ha : Squarefree a) : TZPS.totient2 a ≤ a.totient := by
  rw [TZPS.totient_eq_prod_primeFactors ha ha.ne_zero]
  unfold TZPS.totient2
  exact Finset.prod_le_prod fun p _ => by omega

lemma blk3_coord_tot {M D x : ℕ} (hD : 2 ≤ D) (hx : x ∈ TZPS.CoordSqf M (TZPS.primorial D)) :
    (0 : ℝ) < (TZPS.totient2 x : ℝ) ∧ (TZPS.totient2 x : ℝ) ≤ (x.totient : ℝ) := by
  have hx' := TZPS.mem_CoordSqf_iff.mp hx
  exact ⟨by exact_mod_cast TZPS.totient2_pos (blk3_odd hD hx), by exact_mod_cast blk3_tot2_le hx'.2.2.1⟩

lemma blk3_pow_le {ε : ℝ} (hε : 0 ≤ ε) :
    ∀ n : ℕ, (n : ℝ) * ε ≤ 1 / 2 → (1 + ε) ^ n - 1 ≤ 2 * (n : ℝ) * ε
  | 0, _ => by simp
  | n + 1, h => by
    push_cast at h ⊢
    have hn : (n : ℝ) * ε ≤ 1 / 2 := by nlinarith
    have ih := blk3_pow_le hε n hn
    have h1 : (1 + ε) ^ n ≤ 1 + 2 * (n : ℝ) * ε := by linarith
    have h2 : (1 + ε) ^ n * (1 + ε) ≤ (1 + 2 * (n : ℝ) * ε) * (1 + ε) :=
      mul_le_mul_of_nonneg_right h1 (by linarith)
    have h3 : 2 * (n : ℝ) * ε * ε ≤ ε := mul_le_of_le_one_left hε (by linarith)
    rw [pow_succ]
    nlinarith [h2, h3]

lemma blk3_coord_inv_tot2_sq {M D : ℕ} (hD : 10 ≤ D) :
    (∑ x ∈ TZPS.CoordSqf M (TZPS.primorial D), (1 : ℝ) / (TZPS.totient2 x : ℝ) ^ 2) ≤ 1 + 8 / (D : ℝ) := by
  have hsub : TZPS.CoordSqf M (TZPS.primorial D) ⊆
      insert 1 ((Finset.Icc 2 M).filter (fun d => Squarefree d ∧ Nat.Coprime d (TZPS.primorial D))) := by
    intro x hx
    have hx' := TZPS.mem_CoordSqf_iff.mp hx
    rcases eq_or_lt_of_le hx'.1 with h | h
    · rw [← h]; exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_Icc.mpr ⟨h, hx'.2.1⟩, hx'.2.2.1, hx'.2.2.2⟩)
  have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun b => (1 : ℝ) / (TZPS.totient2 b : ℝ) ^ 2) (fun _ _ _ => by positivity)
  rw [Finset.sum_insert (by simp)] at h2
  have h3 := TZPS.sum_inv_totient2_sq_gt1_le (R := M) hD
  simp only [TZPS.totient2_one, Nat.cast_one, one_pow, div_one] at h2
  linarith

lemma blk3_coord_inv_tot_sq {M D : ℕ} (hD : 4 ≤ D) :
    (∑ x ∈ TZPS.CoordSqf M (TZPS.primorial D), (1 : ℝ) / (x.totient : ℝ) ^ 2) ≤ 1 + 4 / (D : ℝ) := by
  have hsub : TZPS.CoordSqf M (TZPS.primorial D) ⊆
      insert 1 ((Finset.Icc 2 M).filter (fun d => Squarefree d ∧ Nat.Coprime d (TZPS.primorial D))) := by
    intro x hx
    have hx' := TZPS.mem_CoordSqf_iff.mp hx
    rcases eq_or_lt_of_le hx'.1 with h | h
    · rw [← h]; exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_Icc.mpr ⟨h, hx'.2.1⟩, hx'.2.2.1, hx'.2.2.2⟩)
  have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun b => (1 : ℝ) / (b.totient : ℝ) ^ 2) (fun _ _ _ => by positivity)
  rw [Finset.sum_insert (by simp)] at h2
  have h3 := TZPS.sum_inv_totient_sq_gt1_le D M hD
  simp only [Nat.totient_one, Nat.cast_one, one_pow, div_one] at h2
  linarith

lemma blk3_sum_inv_tot2 {e : ℕ} (he : Squarefree e) (hodd : ∀ p ∈ e.primeFactors, 3 ≤ p) :
    (∑ b ∈ e.divisors, (1 : ℝ) / (TZPS.totient2 b : ℝ)) = (e.totient : ℝ) / (TZPS.totient2 e : ℝ) := by
  have he0 : e ≠ 0 := he.ne_zero
  have h1 : ∀ b ∈ e.divisors, (1 : ℝ) / (TZPS.totient2 b : ℝ) =
      (TZPS.totient2 (e / b) : ℝ) / (TZPS.totient2 e : ℝ) := by
    intro b hb
    have hbd : b ∣ e := Nat.dvd_of_mem_divisors hb
    have hqd : e / b ∣ e := Nat.div_dvd_of_dvd hbd
    have hmul : b * (e / b) = e := Nat.mul_div_cancel' hbd
    have hcop := TZPS.coprime_div_of_squarefree he hbd
    have hb0 : b ≠ 0 := fun h => by rw [h, zero_mul] at hmul; exact he0 hmul.symm
    have hq0 : e / b ≠ 0 := fun h => by rw [h, mul_zero] at hmul; exact he0 hmul.symm
    have ht : TZPS.totient2 e = TZPS.totient2 b * TZPS.totient2 (e / b) := by
      conv_lhs => rw [← hmul]
      exact TZPS.totient2_mul_coprime hcop hb0 hq0
    have hbpos : (0 : ℝ) < (TZPS.totient2 b : ℝ) := by
      exact_mod_cast TZPS.totient2_pos (fun p hp => hodd p (Nat.primeFactors_mono hbd he0 hp))
    have hqpos : (0 : ℝ) < (TZPS.totient2 (e / b) : ℝ) := by
      exact_mod_cast TZPS.totient2_pos (fun p hp => hodd p (Nat.primeFactors_mono hqd he0 hp))
    have hb' : (TZPS.totient2 b : ℝ) ≠ 0 := hbpos.ne'
    have hq' : (TZPS.totient2 (e / b) : ℝ) ≠ 0 := hqpos.ne'
    rw [ht, Nat.cast_mul]
    field_simp
  rw [Finset.sum_congr rfl h1, ← Finset.sum_div]
  congr 1
  rw [Nat.sum_div_divisors e (fun b => (TZPS.totient2 b : ℝ))]
  exact_mod_cast TZPS.sum_divisors_totient2 he hodd

lemma blk3_H2_le {R D : ℕ} (hD : 10 ≤ D) :
    blk3_H2 (TZPS.primorial D) R ≤ (1 + 8 / (D : ℝ)) * TZPS.sqfHarmonic (TZPS.primorial D) R := by
  set W := TZPS.primorial D with hW
  set S := TZPS.CoordSqf R W with hS
  have hpt : ∀ c ∈ S, (1 : ℝ) / (TZPS.totient2 c : ℝ) =
      ∑ b ∈ c.divisors, (1 : ℝ) / ((TZPS.totient2 b : ℝ) * (b.totient : ℝ)) *
        ((1 : ℝ) / ((c / b).totient : ℝ)) := by
    intro c hc
    have hc' := TZPS.mem_CoordSqf_iff.mp hc
    have hodd := blk3_odd (by omega) hc
    have hB1 := blk3_sum_inv_tot2 hc'.2.2.1 hodd
    have hcpos : (0 : ℝ) < (c.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hc'.1
    have h2pos : (0 : ℝ) < (TZPS.totient2 c : ℝ) := by exact_mod_cast TZPS.totient2_pos hodd
    have hc0 : (c.totient : ℝ) ≠ 0 := hcpos.ne'
    have hc2 : (TZPS.totient2 c : ℝ) ≠ 0 := h2pos.ne'
    have h1 : (1 : ℝ) / (TZPS.totient2 c : ℝ) =
        (1 / (c.totient : ℝ)) * ∑ b ∈ c.divisors, (1 : ℝ) / (TZPS.totient2 b : ℝ) := by
      rw [hB1]; field_simp
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hbd := Nat.dvd_of_mem_divisors hb
    have hcop := TZPS.coprime_div_of_squarefree hc'.2.2.1 hbd
    have hmul := Nat.mul_div_cancel' hbd
    have htot : (c.totient : ℝ) = (b.totient : ℝ) * ((c / b).totient : ℝ) := by
      conv_lhs => rw [← hmul]
      exact_mod_cast Nat.totient_mul hcop
    rw [htot]; ring
  have hswap : (∑ c ∈ S, ∑ b ∈ c.divisors,
      (1 : ℝ) / ((TZPS.totient2 b : ℝ) * (b.totient : ℝ)) * ((1 : ℝ) / ((c / b).totient : ℝ))) =
      ∑ b ∈ S, ∑ c ∈ S.filter (fun c => b ∣ c),
      (1 : ℝ) / ((TZPS.totient2 b : ℝ) * (b.totient : ℝ)) * ((1 : ℝ) / ((c / b).totient : ℝ)) := by
    refine Finset.sum_comm' fun c b => ?_
    constructor
    · rintro ⟨hc, hb⟩
      have hbd := Nat.dvd_of_mem_divisors hb
      exact ⟨mem_filter.mpr ⟨hc, hbd⟩, blk3_coord_dvd hc hbd⟩
    · rintro ⟨hc, _⟩
      obtain ⟨hcS, hbd⟩ := mem_filter.mp hc
      have hc1 := (TZPS.mem_CoordSqf_iff.mp hcS).1
      exact ⟨hcS, Nat.mem_divisors.mpr ⟨hbd, by omega⟩⟩
  have hinner : ∀ b ∈ S, (∑ c ∈ S.filter (fun c => b ∣ c),
      (1 : ℝ) / ((TZPS.totient2 b : ℝ) * (b.totient : ℝ)) * ((1 : ℝ) / ((c / b).totient : ℝ))) ≤
      (1 : ℝ) / ((TZPS.totient2 b : ℝ) * (b.totient : ℝ)) * TZPS.sqfHarmonic W R := by
    intro b _
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hinj : Set.InjOn (fun c => c / b) ((S.filter (fun c => b ∣ c)) : Set ℕ) := by
      intro x hx y hy hxy
      have hx' := (mem_filter.mp (Finset.mem_coe.mp hx)).2
      have hy' := (mem_filter.mp (Finset.mem_coe.mp hy)).2
      simp only at hxy
      rw [← Nat.mul_div_cancel' hx', ← Nat.mul_div_cancel' hy', hxy]
    have hsub : (S.filter (fun c => b ∣ c)).image (fun c => c / b) ⊆ S := by
      intro c' hc'
      obtain ⟨c, hc, rfl⟩ := mem_image.mp hc'
      obtain ⟨hcS, hbd⟩ := mem_filter.mp hc
      exact blk3_coord_dvd hcS (Nat.div_dvd_of_dvd hbd)
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun c' => (1 : ℝ) / (c'.totient : ℝ)) (fun _ _ _ => by positivity)
    rw [Finset.sum_image hinj] at h1
    exact h1
  have hb_sum : (∑ b ∈ S, (1 : ℝ) / ((TZPS.totient2 b : ℝ) * (b.totient : ℝ))) ≤ 1 + 8 / (D : ℝ) := by
    have h1 : ∀ b ∈ S, (1 : ℝ) / ((TZPS.totient2 b : ℝ) * (b.totient : ℝ)) ≤
        (1 : ℝ) / (TZPS.totient2 b : ℝ) ^ 2 := by
      intro b hb
      have ht := blk3_coord_tot (by omega) hb
      rw [sq]
      exact one_div_le_one_div_of_le (mul_pos ht.1 ht.1) (mul_le_mul_of_nonneg_left ht.2 ht.1.le)
    exact (Finset.sum_le_sum h1).trans (blk3_coord_inv_tot2_sq hD)
  have hH : blk3_H2 W R ≤ ∑ b ∈ S, (1 : ℝ) / ((TZPS.totient2 b : ℝ) * (b.totient : ℝ)) *
      TZPS.sqfHarmonic W R := by
    have hstep1 : blk3_H2 W R = ∑ c ∈ S, ∑ b ∈ c.divisors,
        (1 : ℝ) / ((TZPS.totient2 b : ℝ) * (b.totient : ℝ)) * ((1 : ℝ) / ((c / b).totient : ℝ)) :=
      Finset.sum_congr rfl hpt
    rw [hstep1, hswap]
    exact Finset.sum_le_sum hinner
  rw [← Finset.sum_mul] at hH
  have hsqf_nn : 0 ≤ TZPS.sqfHarmonic W R := Finset.sum_nonneg fun _ _ => by positivity
  exact hH.trans (mul_le_mul_of_nonneg_right hb_sum hsqf_nn)

lemma blk3_prod_ite {K : ℕ} (m : Fin K) (H : ℝ) :
    (∏ i : Fin K, (if i ≠ m then H else 1)) = H ^ (K - 1) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
  have h1 : (∏ i ∈ Finset.univ.erase m, (if i ≠ m then H else 1)) = ∏ i ∈ Finset.univ.erase m, H :=
    Finset.prod_congr rfl fun i hi => ite_eq_left (Finset.ne_of_mem_erase hi)
  rw [h1, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ,
    Fintype.card_fin]
  simp

lemma blk3_box_sum_tot2 {K R W : ℕ} (m : Fin K) :
    (∑ a ∈ Fintype.piFinset (fun i : Fin K => if i ≠ m then TZPS.CoordSqf R W else {1}),
      ∏ i : Fin K, (1 : ℝ) / (TZPS.totient2 (a i) : ℝ)) = (blk3_H2 W R) ^ (K - 1) := by
  rw [← Finset.prod_univ_sum (t := fun i : Fin K => if i ≠ m then TZPS.CoordSqf R W else {1})
    (f := fun _ x => (1 : ℝ) / (TZPS.totient2 x : ℝ))]
  rw [← blk3_prod_ite m (blk3_H2 W R)]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs
  · rfl
  · simp [TZPS.totient2_one]

lemma blk3_box_sum_tot {K R W : ℕ} (m : Fin K) :
    (∑ a ∈ Fintype.piFinset (fun i : Fin K => if i ≠ m then TZPS.CoordSqf R W else {1}),
      ∏ i : Fin K, (1 : ℝ) / ((a i).totient : ℝ)) = (TZPS.sqfHarmonic W R) ^ (K - 1) := by
  rw [← Finset.prod_univ_sum (t := fun i : Fin K => if i ≠ m then TZPS.CoordSqf R W else {1})
    (f := fun _ x => (1 : ℝ) / (x.totient : ℝ))]
  rw [← blk3_prod_ite m (TZPS.sqfHarmonic W R)]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs
  · rfl
  · simp

lemma blk3_Tm_sub_box {K R W : ℕ} (m : Fin K) {a : Fin K → ℕ}
    (ha : a ∈ TZPS.TupleBox K R W) (ham : a m = 1) :
    a ∈ Fintype.piFinset (fun i : Fin K => if i ≠ m then TZPS.CoordSqf R W else {1}) := by
  rw [Fintype.mem_piFinset]; intro i
  by_cases him : i = m
  · subst him; simp [ham]
  · rw [ite_eq_left him]
    exact (Fintype.mem_piFinset.mp (mem_filter.mp ha).1) i

lemma blk3_box_tot {K R D : ℕ} (hD : 2 ≤ D) (m : Fin K) {a : Fin K → ℕ}
    (ha : a ∈ Fintype.piFinset (fun i : Fin K => if i ≠ m then TZPS.CoordSqf R (TZPS.primorial D) else {1}))
    (i : Fin K) :
    (0 : ℝ) < (TZPS.totient2 (a i) : ℝ) ∧ (TZPS.totient2 (a i) : ℝ) ≤ ((a i).totient : ℝ) := by
  have hi := Fintype.mem_piFinset.mp ha i
  split_ifs at hi with h
  · exact blk3_coord_tot hD hi
  · rw [mem_singleton.mp hi]; simp [TZPS.totient2_one]

lemma blk3_one_div_prod {K : ℕ} (f : Fin K → ℝ) :
    (1 : ℝ) / (∏ i : Fin K, f i) = ∏ i : Fin K, (1 : ℝ) / f i := by
  simp only [one_div, Finset.prod_inv_distrib]

lemma blk3_sum_Tm_inv_tot2 {K R D : ℕ} (hD : 2 ≤ D) (m : Fin K) :
    (∑ a ∈ (TZPS.TupleBox K R (TZPS.primorial D)).filter (fun e => e m = 1),
      (1 : ℝ) / (∏ i : Fin K, (TZPS.totient2 (a i) : ℝ))) ≤ (blk3_H2 (TZPS.primorial D) R) ^ (K - 1) := by
  have hsub : (TZPS.TupleBox K R (TZPS.primorial D)).filter (fun e => e m = 1) ⊆
      Fintype.piFinset (fun i : Fin K => if i ≠ m then TZPS.CoordSqf R (TZPS.primorial D) else {1}) := by
    intro a ha
    exact blk3_Tm_sub_box m (mem_filter.mp ha).1 (mem_filter.mp ha).2
  calc (∑ a ∈ (TZPS.TupleBox K R (TZPS.primorial D)).filter (fun e => e m = 1),
        (1 : ℝ) / (∏ i : Fin K, (TZPS.totient2 (a i) : ℝ)))
      = ∑ a ∈ (TZPS.TupleBox K R (TZPS.primorial D)).filter (fun e => e m = 1),
        ∏ i : Fin K, (1 : ℝ) / (TZPS.totient2 (a i) : ℝ) :=
        Finset.sum_congr rfl fun a _ => blk3_one_div_prod _
    _ ≤ ∑ a ∈ Fintype.piFinset (fun i : Fin K => if i ≠ m then TZPS.CoordSqf R (TZPS.primorial D) else {1}),
        ∏ i : Fin K, (1 : ℝ) / (TZPS.totient2 (a i) : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro a ha _
        exact Finset.prod_nonneg fun i _ => (one_div_pos.mpr (blk3_box_tot hD m ha i).1).le
    _ = (blk3_H2 (TZPS.primorial D) R) ^ (K - 1) := blk3_box_sum_tot2 m

lemma blk3_sum_Tm_diff {K R D : ℕ} (hD : 10 ≤ D) (m : Fin K) :
    (∑ a ∈ (TZPS.TupleBox K R (TZPS.primorial D)).filter (fun e => e m = 1),
      ((1 : ℝ) / (∏ i : Fin K, (TZPS.totient2 (a i) : ℝ)) -
        (1 : ℝ) / (∏ i : Fin K, ((a i).totient : ℝ)))) ≤
      ((1 + 8 / (D : ℝ)) ^ K - 1) * (TZPS.sqfHarmonic (TZPS.primorial D) R) ^ (K - 1) := by
  have hsub : (TZPS.TupleBox K R (TZPS.primorial D)).filter (fun e => e m = 1) ⊆
      Fintype.piFinset (fun i : Fin K => if i ≠ m then TZPS.CoordSqf R (TZPS.primorial D) else {1}) := by
    intro a ha
    exact blk3_Tm_sub_box m (mem_filter.mp ha).1 (mem_filter.mp ha).2
  have hH2 := blk3_H2_le (R := R) hD
  have hS_nn : 0 ≤ TZPS.sqfHarmonic (TZPS.primorial D) R := Finset.sum_nonneg fun _ _ => by positivity
  have hH2_pow : (blk3_H2 (TZPS.primorial D) R) ^ (K - 1) ≤
      (1 + 8 / (D : ℝ)) ^ K * (TZPS.sqfHarmonic (TZPS.primorial D) R) ^ (K - 1) := by
    have hH2_nn : 0 ≤ blk3_H2 (TZPS.primorial D) R := Finset.sum_nonneg fun _ _ => by positivity
    have h8 : (0 : ℝ) ≤ 8 / (D : ℝ) := by positivity
    have hp1 : (blk3_H2 (TZPS.primorial D) R) ^ (K - 1) ≤
        ((1 + 8 / (D : ℝ)) * TZPS.sqfHarmonic (TZPS.primorial D) R) ^ (K - 1) :=
      pow_le_pow_left₀ hH2_nn hH2 _
    have hp2 : (1 + 8 / (D : ℝ)) ^ (K - 1) ≤ (1 + 8 / (D : ℝ)) ^ K :=
      pow_le_pow_right₀ (by linarith) (Nat.sub_le K 1)
    rw [mul_pow] at hp1
    exact hp1.trans (mul_le_mul_of_nonneg_right hp2 (pow_nonneg hS_nn _))
  have hfin : (1 + 8 / (D : ℝ)) ^ K * TZPS.sqfHarmonic (TZPS.primorial D) R ^ (K - 1) -
      TZPS.sqfHarmonic (TZPS.primorial D) R ^ (K - 1) =
      ((1 + 8 / (D : ℝ)) ^ K - 1) * TZPS.sqfHarmonic (TZPS.primorial D) R ^ (K - 1) := by ring
  calc (∑ a ∈ (TZPS.TupleBox K R (TZPS.primorial D)).filter (fun e => e m = 1),
      ((1 : ℝ) / (∏ i : Fin K, (TZPS.totient2 (a i) : ℝ)) - (1 : ℝ) / (∏ i : Fin K, ((a i).totient : ℝ))))
      = ∑ a ∈ (TZPS.TupleBox K R (TZPS.primorial D)).filter (fun e => e m = 1),
        ((∏ i : Fin K, (1 : ℝ) / (TZPS.totient2 (a i) : ℝ)) - ∏ i : Fin K, (1 : ℝ) / ((a i).totient : ℝ)) :=
        Finset.sum_congr rfl fun a _ => by rw [blk3_one_div_prod, blk3_one_div_prod]
    _ ≤ ∑ a ∈ Fintype.piFinset (fun i : Fin K => if i ≠ m then TZPS.CoordSqf R (TZPS.primorial D) else {1}),
        ((∏ i : Fin K, (1 : ℝ) / (TZPS.totient2 (a i) : ℝ)) - ∏ i : Fin K, (1 : ℝ) / ((a i).totient : ℝ)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro a ha _
        refine sub_nonneg.mpr (TZPS.prod_le_prod_nonneg ?_ ?_)
        · intro i _
          have ht := blk3_box_tot (by omega) m ha i
          exact (one_div_pos.mpr (lt_of_lt_of_le ht.1 ht.2)).le
        · intro i _
          have ht := blk3_box_tot (by omega) m ha i
          exact one_div_le_one_div_of_le ht.1 ht.2
    _ = (blk3_H2 (TZPS.primorial D) R) ^ (K - 1) - (TZPS.sqfHarmonic (TZPS.primorial D) R) ^ (K - 1) := by
        rw [Finset.sum_sub_distrib, blk3_box_sum_tot2 m, blk3_box_sum_tot m]
    _ ≤ ((1 + 8 / (D : ℝ)) ^ K - 1) * (TZPS.sqfHarmonic (TZPS.primorial D) R) ^ (K - 1) := by
        linarith

/-! ### Exact Mobius inversion for the auxiliary weight -/

lemma blk3_zTilde_gen {K R W : ℕ} (m : Fin K)
    (hodd : ∀ c ∈ TZPS.CoordSqf R W, ∀ p ∈ c.primeFactors, 3 ≤ p)
    (Y : (Fin K → ℕ) → ℝ) {a : Fin K → ℕ} (ha : a ∈ TZPS.TupleBox K R W) (ham : a m = 1) :
    (∏ i : Fin K, (ArithmeticFunction.moebius (a i) : ℝ) * (TZPS.totient2 (a i) : ℝ)) *
      ∑ e ∈ ((TZPS.TupleBox K R W).filter (fun e => e m = 1)).filter (fun e => ∀ i : Fin K, a i ∣ e i),
        (if e ∈ (TZPS.TupleBox K R W).filter (fun e => e m = 1) then
          (∏ i : Fin K, (ArithmeticFunction.moebius (e i) : ℝ) * ((e i).totient : ℝ)) *
            ∑ a' ∈ ((TZPS.TupleBox K R W).filter (fun e => e m = 1)).filter
                (fun a' => ∀ i : Fin K, e i ∣ a' i),
              Y a' / (∏ i : Fin K, (TZPS.totient2 (a' i) : ℝ))
        else 0) / (∏ i : Fin K, ((e i).totient : ℝ)) = Y a := by
  set T := (TZPS.TupleBox K R W).filter (fun e => e m = 1) with hT
  have ha_T : a ∈ T := mem_filter.mpr ⟨ha, ham⟩
  have haS := TZPS.mem_SqfTupleBox_iff.mp (mem_filter.mp ha).1
  have hstep1 : (∑ e ∈ T.filter (fun e => ∀ i : Fin K, a i ∣ e i),
        (if e ∈ T then (∏ i : Fin K, (ArithmeticFunction.moebius (e i) : ℝ) * ((e i).totient : ℝ)) *
            ∑ a' ∈ T.filter (fun a' => ∀ i : Fin K, e i ∣ a' i),
              Y a' / (∏ i : Fin K, (TZPS.totient2 (a' i) : ℝ))
          else 0) / (∏ i : Fin K, ((e i).totient : ℝ))) =
      ∑ e ∈ T.filter (fun e => ∀ i : Fin K, a i ∣ e i),
        ∑ a' ∈ T.filter (fun a' => ∀ i : Fin K, e i ∣ a' i),
          (∏ i : Fin K, (ArithmeticFunction.moebius (e i) : ℝ)) *
            (Y a' / (∏ i : Fin K, (TZPS.totient2 (a' i) : ℝ))) := by
    refine Finset.sum_congr rfl fun e he => ?_
    have heT : e ∈ T := (mem_filter.mp he).1
    have he' := TZPS.mem_SqfTupleBox_iff.mp (mem_filter.mp (mem_filter.mp heT).1).1
    rw [ite_eq_left heT]
    have he_ne0 : (∏ i : Fin K, ((e i).totient : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast (Nat.totient_pos.mpr (he' i).1).ne'
    rw [Finset.prod_mul_distrib, mul_right_comm, mul_div_assoc, div_self he_ne0, mul_one, Finset.mul_sum]
  have hswap : (∑ e ∈ T.filter (fun e => ∀ i : Fin K, a i ∣ e i),
        ∑ a' ∈ T.filter (fun a' => ∀ i : Fin K, e i ∣ a' i),
          (∏ i : Fin K, (ArithmeticFunction.moebius (e i) : ℝ)) *
            (Y a' / (∏ i : Fin K, (TZPS.totient2 (a' i) : ℝ)))) =
      ∑ a' ∈ T.filter (fun a' => ∀ i : Fin K, a i ∣ a' i),
        (Y a' / (∏ i : Fin K, (TZPS.totient2 (a' i) : ℝ))) *
          ∑ e ∈ T.filter (fun e => ∀ i : Fin K, a i ∣ e i ∧ e i ∣ a' i),
            ∏ i : Fin K, (ArithmeticFunction.moebius (e i) : ℝ) := by
    rw [Finset.sum_comm' (t' := T.filter (fun a' => ∀ i : Fin K, a i ∣ a' i))
      (s' := fun a' => T.filter (fun e => ∀ i : Fin K, a i ∣ e i ∧ e i ∣ a' i))]
    · refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ => mul_comm _ _
    · intro e a'
      simp only [mem_filter]
      constructor
      · rintro ⟨⟨heT, hae⟩, ha'T, hea'⟩
        exact ⟨⟨heT, fun i => ⟨hae i, hea' i⟩⟩, ha'T, fun i => (hae i).trans (hea' i)⟩
      · rintro ⟨⟨heT, h12⟩, ha'T, _⟩
        exact ⟨⟨heT, fun i => (h12 i).1⟩, ha'T, fun i => (h12 i).2⟩
  have hinner : ∀ a' ∈ T.filter (fun a' => ∀ i : Fin K, a i ∣ a' i),
      (∑ e ∈ T.filter (fun e => ∀ i : Fin K, a i ∣ e i ∧ e i ∣ a' i),
        ∏ i : Fin K, (ArithmeticFunction.moebius (e i) : ℝ)) =
      if a' = a then ∏ i : Fin K, (ArithmeticFunction.moebius (a i) : ℝ) else 0 := by
    intro a' ha'mem
    have ha'T := (mem_filter.mp ha'mem).1
    have haa' := (mem_filter.mp ha'mem).2
    have ha'_tb := (mem_filter.mp ha'T).1
    have ha'm := (mem_filter.mp ha'T).2
    have hr' := TZPS.mem_SqfTupleBox_iff.mp (mem_filter.mp ha'_tb).1
    have hbox_eq : T.filter (fun e => ∀ i : Fin K, a i ∣ e i ∧ e i ∣ a' i) =
        Fintype.piFinset (fun i : Fin K => (a' i / a i).divisors.image (fun c => a i * c)) := by
      ext e
      simp only [mem_filter, Fintype.mem_piFinset, mem_image, Nat.mem_divisors]
      constructor
      · rintro ⟨_, hdiv⟩ i
        obtain ⟨c, hc⟩ := (hdiv i).1
        have hc_dvd : c ∣ a' i / a i := by
          obtain ⟨q, hq⟩ := (hdiv i).2
          refine ⟨q, ?_⟩
          have h1 : a i * (c * q) = a' i := by rw [← mul_assoc, ← hc, hq]
          exact Nat.div_eq_of_eq_mul_right (by have := (haS i).1; omega) h1.symm
        have hq_ne0 : a' i / a i ≠ 0 :=
          (Nat.div_pos (Nat.le_of_dvd (by have := (hr' i).1; omega) (haa' i)) (by have := (haS i).1; omega)).ne'
        exact ⟨c, ⟨hc_dvd, hq_ne0⟩, hc.symm⟩
      · intro h
        have hdiv : ∀ i : Fin K, a i ∣ e i ∧ e i ∣ a' i := fun i => by
          obtain ⟨c, ⟨hc_dvd, _⟩, hei⟩ := h i
          refine ⟨⟨c, hei.symm⟩, ?_⟩
          rw [← hei]
          have h1 : a i * c ∣ a i * (a' i / a i) := Nat.mul_dvd_mul_left (a i) hc_dvd
          rwa [Nat.mul_div_cancel' (haa' i)] at h1
        have heT := blk3_mem_Tm_of_dvd ha'_tb ha'm (fun i => (hdiv i).2)
        exact ⟨mem_filter.mpr heT, hdiv⟩
    rw [hbox_eq, ← Finset.prod_univ_sum
      (t := fun i : Fin K => (a' i / a i).divisors.image (fun c => a i * c))
      (f := fun (_ : Fin K) (x : ℕ) => (ArithmeticFunction.moebius x : ℝ))]
    have hcoord : ∀ i : Fin K,
        (∑ x ∈ (a' i / a i).divisors.image (fun c => a i * c), (ArithmeticFunction.moebius x : ℝ)) =
        (ArithmeticFunction.moebius (a i) : ℝ) * (if a' i / a i = 1 then 1 else 0) := by
      intro i
      have hai_pos : 0 < a i := (haS i).1
      rw [Finset.sum_image (fun x _ y _ heq => Nat.eq_of_mul_eq_mul_left hai_pos heq)]
      have hcop_ac : ∀ c ∈ (a' i / a i).divisors, Nat.Coprime (a i) c := fun c hc =>
        (TZPS.coprime_div_of_squarefree (hr' i).2.2.1 (haa' i)).coprime_dvd_right (Nat.dvd_of_mem_divisors hc)
      have hpt : ∀ c ∈ (a' i / a i).divisors, (ArithmeticFunction.moebius (a i * c) : ℝ) =
          (ArithmeticFunction.moebius (a i) : ℝ) * (ArithmeticFunction.moebius c : ℝ) := fun c hc => by
        exact_mod_cast TZPS.moebius_mul_coprime (hcop_ac c hc)
      rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
      have hq_pos : 1 ≤ a' i / a i := Nat.div_pos (Nat.le_of_dvd (by have := (hr' i).1; omega) (haa' i)) hai_pos
      rw [TZPS.sum_divisors_moebius_real hq_pos]
    rw [Finset.prod_congr rfl fun i _ => hcoord i, Finset.prod_mul_distrib]
    by_cases hra : a' = a
    · subst hra
      have h1 : ∀ i : Fin K, (if a' i / a' i = 1 then (1 : ℝ) else 0) = 1 := fun i => by
        rw [Nat.div_self (haS i).1]; simp
      simp [h1]
    · have hex : ∃ i : Fin K, a' i / a i ≠ 1 := by
        by_contra hall
        push Not at hall
        apply hra; funext i
        have h1 := Nat.mul_div_cancel' (haa' i)
        rw [hall i, mul_one] at h1; exact h1.symm
      obtain ⟨i0, hi0⟩ := hex
      have hprod0 : (∏ i : Fin K, (if a' i / a i = 1 then (1 : ℝ) else 0)) = 0 :=
        Finset.prod_eq_zero (mem_univ i0) (by simp [hi0])
      simp [hra, hprod0]
  rw [hstep1, hswap, Finset.sum_congr rfl fun a' ha' => by rw [hinner a' ha']]
  have honly : (∑ a' ∈ T.filter (fun a' => ∀ i : Fin K, a i ∣ a' i),
        (Y a' / (∏ i : Fin K, (TZPS.totient2 (a' i) : ℝ))) *
          (if a' = a then ∏ i : Fin K, (ArithmeticFunction.moebius (a i) : ℝ) else 0)) =
      (Y a / (∏ i : Fin K, (TZPS.totient2 (a i) : ℝ))) * ∏ i : Fin K, (ArithmeticFunction.moebius (a i) : ℝ) := by
    rw [Finset.sum_eq_single a]
    · rw [ite_eq_left rfl]
    · intro b _ hb; rw [ite_eq_right hb, mul_zero]
    · intro h; exact absurd (mem_filter.mpr ⟨ha_T, fun i => dvd_refl (a i)⟩) h
  rw [honly, Finset.prod_mul_distrib]
  set Mu := ∏ i : Fin K, (ArithmeticFunction.moebius (a i) : ℝ) with hMu
  set P2 := ∏ i : Fin K, (TZPS.totient2 (a i) : ℝ) with hP2
  have hmu_sq : Mu ^ 2 = 1 := by
    rw [hMu, ← Finset.prod_pow]
    exact Finset.prod_eq_one fun i _ => TZPS.moebius_sq_of_squarefree (haS i).2.2.1
  have htot_ne : P2 ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => by
      exact_mod_cast (TZPS.totient2_pos (hodd (a i) ((Fintype.mem_piFinset.mp (mem_filter.mp ha).1) i))).ne'
  calc Mu * P2 * (Y a / P2 * Mu) = Y a * Mu ^ 2 * (P2 / P2) := by ring
    _ = Y a := by rw [hmu_sq, div_self htot_ne]; ring

/-- Exact Mobius inversion for auxiliary weight lamTilde on TminusM. -/
theorem zTilde_eq_self {R D : ℕ} (hR : 2 ≤ R) (hD : 10 ≤ D) (m : Fin 50)
    (Y : (Fin 50 → ℕ) → ℝ)
    (hY_supp : ∀ a, a ∉ TminusM R (TZPS.primorial D) m → Y a = 0)
    {a : Fin 50 → ℕ} (ha : a ∈ TminusM R (TZPS.primorial D) m) :
    (∏ i : Fin 50, (ArithmeticFunction.moebius (a i) : ℝ) * (TZPS.totient2 (a i) : ℝ)) *
      ∑ e ∈ (TminusM R (TZPS.primorial D) m).filter (fun e => ∀ i : Fin 50, a i ∣ e i),
        lamTilde R (TZPS.primorial D) m Y e / (∏ i : Fin 50, ((e i).totient : ℝ)) = Y a := by
  have _hR0 := hR
  have _hY0 := hY_supp
  have ha' := mem_filter.mp ha
  exact blk3_zTilde_gen m (fun c hc => blk3_odd (by omega) hc) Y ha'.1 ha'.2

/-! ### Bilinear Mobius expansion over pairs (g, s) -/

def blk3_GBox (K M W : ℕ) (m : Fin K) : Finset (Fin K → ℕ) :=
  Fintype.piFinset (fun i : Fin K => if i ≠ m then TZPS.CoordSqf M W else {1})

def blk3_SBox (K M W : ℕ) (m : Fin K) : Finset (Fin K × Fin K → ℕ) :=
  Fintype.piFinset (fun p : Fin K × Fin K =>
    if p.1 ≠ p.2 ∧ p.1 ≠ m ∧ p.2 ≠ m then TZPS.CoordSqf M W else {1})

def blk3_Tup2 (K M W : ℕ) (m : Fin K) : Finset ((Fin K → ℕ) × (Fin K × Fin K → ℕ)) :=
  (blk3_GBox K M W m ×ˢ blk3_SBox K M W m).filter
    (fun gs => Squarefree ((∏ i : Fin K, gs.1 i) * ∏ p : Fin K × Fin K, gs.2 p))

def blk3_tA {K : ℕ} (gs : (Fin K → ℕ) × (Fin K × Fin K → ℕ)) (i : Fin K) : ℕ :=
  gs.1 i * ∏ j : Fin K, gs.2 (i, j)

def blk3_tB {K : ℕ} (gs : (Fin K → ℕ) × (Fin K × Fin K → ℕ)) (j : Fin K) : ℕ :=
  gs.1 j * ∏ i : Fin K, gs.2 (i, j)

def blk3_coef {K : ℕ} (gs : (Fin K → ℕ) × (Fin K × Fin K → ℕ)) : ℝ :=
  (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (gs.2 p) : ℝ)) /
    ((∏ i : Fin K, (TZPS.totient2 (gs.1 i) : ℝ)) *
      (∏ p : Fin K × Fin K, (TZPS.totient2 (gs.2 p) : ℝ) ^ 2))

lemma blk3_expand {K R1 R2 M W : ℕ} (hM : 1 ≤ M) (h1M : R1 ≤ M) (h2M : R2 ≤ M)
    (hodd : ∀ a ∈ TZPS.CoordSqf M W, ∀ p ∈ a.primeFactors, 3 ≤ p)
    (m : Fin K) (lam1 lam2 : (Fin K → ℕ) → ℝ) :
    (∑ d ∈ (TZPS.TupleBox K R1 W).filter (fun d => d m = 1),
      ∑ e ∈ (TZPS.TupleBox K R2 W).filter (fun e => e m = 1),
        if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then
          lam1 d * lam2 e / (∏ i : Fin K, ((Nat.lcm (d i) (e i)).totient : ℝ))
        else 0) =
    ∑ gs ∈ blk3_Tup2 K M W m,
      blk3_coef gs * (blk3_zT R1 W m lam1 (blk3_tA gs) * blk3_zT R2 W m lam2 (blk3_tB gs)) := by
  have h1_mem : 1 ∈ TZPS.CoordSqf M W :=
    TZPS.mem_CoordSqf_iff.mpr ⟨le_rfl, hM, squarefree_one, Nat.coprime_one_left W⟩
  have hQ2_exp : (∑ d ∈ (TZPS.TupleBox K R1 W).filter (fun d => d m = 1),
      ∑ e ∈ (TZPS.TupleBox K R2 W).filter (fun e => e m = 1),
        if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then
          lam1 d * lam2 e / (∏ i : Fin K, ((Nat.lcm (d i) (e i)).totient : ℝ))
        else 0) =
      ∑ gs ∈ blk3_Tup2 K M W m,
        (∏ i : Fin K, (TZPS.totient2 (gs.1 i) : ℝ)) *
          (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (gs.2 p) : ℝ)) *
          (∑ d ∈ (TZPS.TupleBox K R1 W).filter (fun d => d m = 1 ∧ ∀ i : Fin K, blk3_tA gs i ∣ d i),
            lam1 d / (∏ i : Fin K, ((d i).totient : ℝ))) *
          (∑ e ∈ (TZPS.TupleBox K R2 W).filter (fun e => e m = 1 ∧ ∀ j : Fin K, blk3_tB gs j ∣ e j),
            lam2 e / (∏ j : Fin K, ((e j).totient : ℝ))) := by
    have hstep1 : ∀ d ∈ (TZPS.TupleBox K R1 W).filter (fun d => d m = 1),
        ∀ e ∈ (TZPS.TupleBox K R2 W).filter (fun e => e m = 1),
        (if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then
          lam1 d * lam2 e / (∏ i : Fin K, ((Nat.lcm (d i) (e i)).totient : ℝ))
        else 0) =
        (lam1 d / (∏ i : Fin K, ((d i).totient : ℝ))) * (lam2 e / (∏ j : Fin K, ((e j).totient : ℝ))) *
          ∑ gs ∈ blk3_Tup2 K M W m,
            if (∀ i : Fin K, blk3_tA gs i ∣ d i) ∧ (∀ j : Fin K, blk3_tB gs j ∣ e j) then
              (∏ i : Fin K, (TZPS.totient2 (gs.1 i) : ℝ)) *
                (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (gs.2 p) : ℝ))
            else 0 := by
      intro d hd e he
      have hd_tb := (mem_filter.mp hd).1
      have hdm := (mem_filter.mp hd).2
      have he_tb := (mem_filter.mp he).1
      have hem := (mem_filter.mp he).2
      have hd_sq := (mem_filter.mp hd_tb).1
      have he_sq := (mem_filter.mp he_tb).1
      have hd' := TZPS.mem_SqfTupleBox_iff.mp hd_sq
      have he' := TZPS.mem_SqfTupleBox_iff.mp he_sq
      have hdM : ∀ i, d i ∈ TZPS.CoordSqf M W := fun i =>
        blk3_coord_mono h1M ((Fintype.mem_piFinset.mp hd_sq) i)
      have heM : ∀ i, e i ∈ TZPS.CoordSqf M W := fun i =>
        blk3_coord_mono h2M ((Fintype.mem_piFinset.mp he_sq) i)
      have hd_pair := TZPS.pairwise_coprime_of_squarefree_prod (mem_filter.mp hd_tb).2.1
      have he_pair := TZPS.pairwise_coprime_of_squarefree_prod (mem_filter.mp he_tb).2.1
      have hsq_auto : ∀ gs ∈ blk3_GBox K M W m ×ˢ blk3_SBox K M W m,
          ((∀ i : Fin K, gs.1 i ∣ d i ∧ gs.1 i ∣ e i) ∧
            (∀ p : Fin K × Fin K, gs.2 p ∣ d p.1 ∧ gs.2 p ∣ e p.2)) →
          gs ∈ blk3_Tup2 K M W m := by
        intro gs hgs ⟨hg_d, hs_d⟩
        refine mem_filter.mpr ⟨hgs, ?_⟩
        have hgs_m := mem_product.mp hgs
        have hg_sq : ∀ i : Fin K, Squarefree (gs.1 i) := fun i =>
          TZPS.squarefree_of_dvd (hd' i).2.2.1 (hg_d i).1
        have hs_sq : ∀ p : Fin K × Fin K, Squarefree (gs.2 p) := fun p =>
          TZPS.squarefree_of_dvd (hd' p.1).2.2.1 (hs_d p).1
        have hs_diag : ∀ p : Fin K × Fin K, p.1 = p.2 → gs.2 p = 1 := fun p heq => by
          have hp := Fintype.mem_piFinset.mp hgs_m.2 p
          have hnot : ¬ (p.1 ≠ p.2 ∧ p.1 ≠ m ∧ p.2 ≠ m) := fun h => h.1 heq
          simp only [hnot, ↓reduceIte, mem_singleton] at hp; exact hp
        have hg_pair : ∀ i j : Fin K, i ≠ j → Nat.Coprime (gs.1 i) (gs.1 j) := fun i j hne =>
          (hd_pair i j hne).coprime_dvd_left (hg_d i).1 |>.coprime_dvd_right (hg_d j).1
        have hs_pair : ∀ p q : Fin K × Fin K, p ≠ q → Nat.Coprime (gs.2 p) (gs.2 q) := fun p q hne => by
          by_cases h1 : p.1 = q.1
          · have h2 : p.2 ≠ q.2 := fun h2 => hne (Prod.ext h1 h2)
            exact (he_pair p.2 q.2 h2).coprime_dvd_left (hs_d p).2 |>.coprime_dvd_right (hs_d q).2
          · exact (hd_pair p.1 q.1 h1).coprime_dvd_left (hs_d p).1 |>.coprime_dvd_right (hs_d q).1
        have hgs_cop : ∀ (i : Fin K) (p : Fin K × Fin K), Nat.Coprime (gs.1 i) (gs.2 p) := fun i p => by
          by_cases h1 : p.1 = p.2
          · rw [hs_diag p h1]; exact Nat.coprime_one_right _
          · by_cases hi1 : i = p.1
            · have hi2 : i ≠ p.2 := fun h => h1 (hi1.symm.trans h)
              exact (he_pair i p.2 hi2).coprime_dvd_left (hg_d i).2 |>.coprime_dvd_right (hs_d p).2
            · exact (hd_pair i p.1 hi1).coprime_dvd_left (hg_d i).1 |>.coprime_dvd_right (hs_d p).1
        have hsq_g : Squarefree (∏ i : Fin K, gs.1 i) := TZPS.squarefree_prod_of_pairwise_coprime hg_sq hg_pair
        have hsq_s : Squarefree (∏ p : Fin K × Fin K, gs.2 p) := by
          have hgen : ∀ U : Finset (Fin K × Fin K), Squarefree (∏ p ∈ U, gs.2 p) := by
            intro U; induction U using Finset.induction_on with
            | empty => simp
            | insert a U ha ih =>
              rw [Finset.prod_insert ha, Nat.squarefree_mul_iff]
              exact ⟨Nat.Coprime.prod_right fun q hq => hs_pair a q (fun heq => ha (heq ▸ hq)), hs_sq a, ih⟩
          exact hgen Finset.univ
        rw [Nat.squarefree_mul_iff]
        exact ⟨Nat.Coprime.prod_left fun i _ => Nat.Coprime.prod_right fun p _ => hgs_cop i p, hsq_g, hsq_s⟩
      have hdiv_iff : ∀ gs ∈ blk3_Tup2 K M W m,
          ((∀ i : Fin K, blk3_tA gs i ∣ d i) ∧ (∀ j : Fin K, blk3_tB gs j ∣ e j)) ↔
          (∀ i : Fin K, gs.1 i ∣ d i ∧ gs.1 i ∣ e i) ∧
            (∀ p : Fin K × Fin K, gs.2 p ∣ d p.1 ∧ gs.2 p ∣ e p.2) := by
        intro gs hgs
        have hsq_all := (mem_filter.mp hgs).2
        constructor
        · rintro ⟨hA, hB⟩
          refine ⟨fun i => ⟨(dvd_mul_right _ _).trans (hA i), (dvd_mul_right _ _).trans (hB i)⟩,
            fun p => ⟨((Finset.dvd_prod_of_mem (fun j => gs.2 (p.1, j)) (mem_univ p.2)).trans
                (dvd_mul_left _ _)).trans (hA p.1),
              ((Finset.dvd_prod_of_mem (fun i => gs.2 (i, p.2)) (mem_univ p.1)).trans
                (dvd_mul_left _ _)).trans (hB p.2)⟩⟩
        · rintro ⟨hg, hs⟩
          have hcop_gs : Nat.Coprime (∏ i : Fin K, gs.1 i) (∏ p : Fin K × Fin K, gs.2 p) :=
            (Nat.squarefree_mul_iff.mp hsq_all).1
          have hsq_s : Squarefree (∏ p : Fin K × Fin K, gs.2 p) := (Nat.squarefree_mul_iff.mp hsq_all).2.2
          have hs_pair : ∀ p q : Fin K × Fin K, p ≠ q → Nat.Coprime (gs.2 p) (gs.2 q) := fun p q hne => by
            have hdvd : gs.2 p * gs.2 q ∣ ∏ x : Fin K × Fin K, gs.2 x := by
              have h := Finset.prod_dvd_prod_of_subset ({p, q} : Finset (Fin K × Fin K)) Finset.univ gs.2
                (Finset.subset_univ _)
              rwa [Finset.prod_pair hne] at h
            exact (Nat.squarefree_mul_iff.mp (TZPS.squarefree_of_dvd hsq_s hdvd)).1
          have hprod_dvd : ∀ (U : Finset (Fin K)) (f : Fin K → ℕ) (n : ℕ),
              (∀ x ∈ U, ∀ y ∈ U, x ≠ y → Nat.Coprime (f x) (f y)) → (∀ x ∈ U, f x ∣ n) →
                (∏ x ∈ U, f x) ∣ n := by
            intro U f n hpc hfd
            induction U using Finset.induction_on with
            | empty => simp
            | insert a U ha ih =>
              rw [Finset.prod_insert ha]
              exact (Nat.Coprime.prod_right fun y hy => hpc a (mem_insert_self a U) y (mem_insert_of_mem hy)
                (fun heq => ha (heq ▸ hy))).mul_dvd_of_dvd_of_dvd (hfd a (mem_insert_self a U))
                (ih (fun x hx y hy hne => hpc x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) hne)
                  (fun x hx => hfd x (mem_insert_of_mem hx)))
          refine ⟨fun i => ?_, fun j => ?_⟩
          · dsimp only [blk3_tA]
            have hcop_i : Nat.Coprime (gs.1 i) (∏ j : Fin K, gs.2 (i, j)) :=
              Nat.Coprime.prod_right fun j _ =>
                (hcop_gs.coprime_dvd_left (Finset.dvd_prod_of_mem gs.1 (mem_univ i))).coprime_dvd_right
                  (Finset.dvd_prod_of_mem gs.2 (mem_univ (i, j)))
            refine hcop_i.mul_dvd_of_dvd_of_dvd (hg i).1 ?_
            refine hprod_dvd Finset.univ (fun j => gs.2 (i, j)) (d i) ?_ ?_
            · intro j1 _ j2 _ hne; exact hs_pair (i, j1) (i, j2) (fun h => hne (congrArg Prod.snd h))
            · intro j _; exact (hs (i, j)).1
          · dsimp only [blk3_tB]
            have hcop_j : Nat.Coprime (gs.1 j) (∏ i : Fin K, gs.2 (i, j)) :=
              Nat.Coprime.prod_right fun i _ =>
                (hcop_gs.coprime_dvd_left (Finset.dvd_prod_of_mem gs.1 (mem_univ j))).coprime_dvd_right
                  (Finset.dvd_prod_of_mem gs.2 (mem_univ (i, j)))
            refine hcop_j.mul_dvd_of_dvd_of_dvd (hg j).2 ?_
            refine hprod_dvd Finset.univ (fun i => gs.2 (i, j)) (e j) ?_ ?_
            · intro i1 _ i2 _ hne; exact hs_pair (i1, j) (i2, j) (fun h => hne (congrArg Prod.fst h))
            · intro i _; exact (hs (i, j)).2
      have hto_prod : (∑ gs ∈ blk3_Tup2 K M W m,
            if (∀ i : Fin K, blk3_tA gs i ∣ d i) ∧ (∀ j : Fin K, blk3_tB gs j ∣ e j) then
              (∏ i : Fin K, (TZPS.totient2 (gs.1 i) : ℝ)) *
                (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (gs.2 p) : ℝ))
            else 0) =
          (∑ g ∈ blk3_GBox K M W m, ∏ i : Fin K,
            if g i ∣ d i ∧ g i ∣ e i then (TZPS.totient2 (g i) : ℝ) else 0) *
          (∑ s ∈ blk3_SBox K M W m, ∏ p : Fin K × Fin K,
            if s p ∣ d p.1 ∧ s p ∣ e p.2 then (ArithmeticFunction.moebius (s p) : ℝ) else 0) := by
        have hsub_eq : (∑ gs ∈ blk3_Tup2 K M W m,
              if (∀ i : Fin K, blk3_tA gs i ∣ d i) ∧ (∀ j : Fin K, blk3_tB gs j ∣ e j) then
                (∏ i : Fin K, (TZPS.totient2 (gs.1 i) : ℝ)) *
                  (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (gs.2 p) : ℝ))
              else 0) =
            ∑ gs ∈ blk3_GBox K M W m ×ˢ blk3_SBox K M W m,
              (∏ i : Fin K, if gs.1 i ∣ d i ∧ gs.1 i ∣ e i then (TZPS.totient2 (gs.1 i) : ℝ) else 0) *
              (∏ p : Fin K × Fin K, if gs.2 p ∣ d p.1 ∧ gs.2 p ∣ e p.2 then
                (ArithmeticFunction.moebius (gs.2 p) : ℝ) else 0) := by
          have hpt_in : ∀ gs ∈ blk3_Tup2 K M W m,
              (if (∀ i : Fin K, blk3_tA gs i ∣ d i) ∧ (∀ j : Fin K, blk3_tB gs j ∣ e j) then
                (∏ i : Fin K, (TZPS.totient2 (gs.1 i) : ℝ)) *
                  (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (gs.2 p) : ℝ))
              else 0) =
              (∏ i : Fin K, if gs.1 i ∣ d i ∧ gs.1 i ∣ e i then (TZPS.totient2 (gs.1 i) : ℝ) else 0) *
              (∏ p : Fin K × Fin K, if gs.2 p ∣ d p.1 ∧ gs.2 p ∣ e p.2 then
                (ArithmeticFunction.moebius (gs.2 p) : ℝ) else 0) := by
            intro gs hgs
            split_ifs with hc
            · obtain ⟨hg, hs⟩ := (hdiv_iff gs hgs).mp hc
              congr 1
              · exact Finset.prod_congr rfl fun i _ => by simp [hg i]
              · exact Finset.prod_congr rfl fun p _ => by simp [hs p]
            · have hnc : ¬ ((∀ i, gs.1 i ∣ d i ∧ gs.1 i ∣ e i) ∧ (∀ p, gs.2 p ∣ d p.1 ∧ gs.2 p ∣ e p.2)) :=
                fun h => hc ((hdiv_iff gs hgs).mpr h)
              by_cases hg : ∀ i, gs.1 i ∣ d i ∧ gs.1 i ∣ e i
              · have hns : ¬ ∀ p, gs.2 p ∣ d p.1 ∧ gs.2 p ∣ e p.2 := fun hs => hnc ⟨hg, hs⟩
                obtain ⟨p0, hp0⟩ := not_forall.mp hns
                have h0 : (∏ p : Fin K × Fin K, if gs.2 p ∣ d p.1 ∧ gs.2 p ∣ e p.2 then
                    (ArithmeticFunction.moebius (gs.2 p) : ℝ) else 0) = 0 :=
                  Finset.prod_eq_zero (mem_univ p0) (by simp only [hp0, ↓reduceIte])
                rw [h0, mul_zero]
              · obtain ⟨i0, hi0⟩ := not_forall.mp hg
                have h0 : (∏ i : Fin K, if gs.1 i ∣ d i ∧ gs.1 i ∣ e i then
                    (TZPS.totient2 (gs.1 i) : ℝ) else 0) = 0 :=
                  Finset.prod_eq_zero (mem_univ i0) (by simp only [hi0, ↓reduceIte])
                rw [h0, zero_mul]
          rw [Finset.sum_congr rfl hpt_in]
          refine Finset.sum_subset (Finset.filter_subset _ _) fun gs hgs hnot => ?_
          have hnc : ¬ ((∀ i, gs.1 i ∣ d i ∧ gs.1 i ∣ e i) ∧ (∀ p, gs.2 p ∣ d p.1 ∧ gs.2 p ∣ e p.2)) :=
            fun h => hnot (hsq_auto gs hgs h)
          by_cases hg : ∀ i, gs.1 i ∣ d i ∧ gs.1 i ∣ e i
          · have hns : ¬ ∀ p, gs.2 p ∣ d p.1 ∧ gs.2 p ∣ e p.2 := fun hs => hnc ⟨hg, hs⟩
            obtain ⟨p0, hp0⟩ := not_forall.mp hns
            have h0 : (∏ p : Fin K × Fin K, if gs.2 p ∣ d p.1 ∧ gs.2 p ∣ e p.2 then
                (ArithmeticFunction.moebius (gs.2 p) : ℝ) else 0) = 0 :=
              Finset.prod_eq_zero (mem_univ p0) (by simp only [hp0, ↓reduceIte])
            rw [h0, mul_zero]
          · obtain ⟨i0, hi0⟩ := not_forall.mp hg
            have h0 : (∏ i : Fin K, if gs.1 i ∣ d i ∧ gs.1 i ∣ e i then
                (TZPS.totient2 (gs.1 i) : ℝ) else 0) = 0 :=
              Finset.prod_eq_zero (mem_univ i0) (by simp only [hi0, ↓reduceIte])
            rw [h0, zero_mul]
        rw [hsub_eq, Finset.sum_product]
        simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]
      rw [hto_prod]
      have hG : (∑ g ∈ blk3_GBox K M W m, ∏ i : Fin K,
            if g i ∣ d i ∧ g i ∣ e i then (TZPS.totient2 (g i) : ℝ) else 0) =
          ∏ i : Fin K, ((Nat.gcd (d i) (e i)).totient : ℝ) := by
        unfold blk3_GBox
        rw [← Finset.prod_univ_sum (t := fun i : Fin K => if i ≠ m then TZPS.CoordSqf M W else {1})
          (f := fun (i : Fin K) (x : ℕ) => if x ∣ d i ∧ x ∣ e i then (TZPS.totient2 x : ℝ) else 0)]
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases him : i = m
        · subst him; simp [hdm, hem, TZPS.totient2_one]
        · rw [ite_eq_left him, ← Finset.sum_filter]
          have hfeq : (TZPS.CoordSqf M W).filter (fun x => x ∣ d i ∧ x ∣ e i) = (Nat.gcd (d i) (e i)).divisors := by
            ext x; simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
            constructor
            · rintro ⟨_, h1, h2⟩; exact ⟨⟨h1, h2⟩, (Nat.gcd_pos_of_pos_left (e i) (hd' i).1).ne'⟩
            · rintro ⟨⟨h1, h2⟩, _⟩
              exact ⟨blk3_coord_dvd (hdM i) h1, h1, h2⟩
          rw [hfeq]
          have hgsq : Squarefree (Nat.gcd (d i) (e i)) :=
            TZPS.squarefree_of_dvd (hd' i).2.2.1 (Nat.gcd_dvd_left _ _)
          have hodd_g : ∀ p ∈ (Nat.gcd (d i) (e i)).primeFactors, 3 ≤ p := fun p hp =>
            hodd (d i) (hdM i) p (Nat.primeFactors_mono (Nat.gcd_dvd_left _ _) (hd' i).2.2.1.ne_zero hp)
          exact_mod_cast TZPS.sum_divisors_totient2 hgsq hodd_g
      have hS : (∑ s ∈ blk3_SBox K M W m, ∏ p : Fin K × Fin K,
            if s p ∣ d p.1 ∧ s p ∣ e p.2 then (ArithmeticFunction.moebius (s p) : ℝ) else 0) =
          if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then 1 else 0 := by
        unfold blk3_SBox
        rw [← Finset.prod_univ_sum (t := fun p : Fin K × Fin K =>
            if p.1 ≠ p.2 ∧ p.1 ≠ m ∧ p.2 ≠ m then TZPS.CoordSqf M W else {1})
          (f := fun (p : Fin K × Fin K) (x : ℕ) =>
            if x ∣ d p.1 ∧ x ∣ e p.2 then (ArithmeticFunction.moebius x : ℝ) else 0)]
        have hpt : ∀ p : Fin K × Fin K,
            (∑ x ∈ (if p.1 ≠ p.2 ∧ p.1 ≠ m ∧ p.2 ≠ m then TZPS.CoordSqf M W else {1}),
              if x ∣ d p.1 ∧ x ∣ e p.2 then (ArithmeticFunction.moebius x : ℝ) else 0) =
            if p.1 ≠ p.2 ∧ p.1 ≠ m ∧ p.2 ≠ m then
              (if Nat.Coprime (d p.1) (e p.2) then (1 : ℝ) else 0) else 1 := by
          intro p
          by_cases hc : p.1 ≠ p.2 ∧ p.1 ≠ m ∧ p.2 ≠ m
          · rw [ite_eq_left hc, ite_eq_left hc, ← Finset.sum_filter]
            exact TZPS.sum_moebius_common_divisors_CoordSqf (hdM p.1) (heM p.2)
          · simp [hc]
        rw [Finset.prod_congr rfl fun p _ => hpt p]
        split_ifs with hcop
        · refine Finset.prod_eq_one fun p _ => ?_
          by_cases hc : p.1 ≠ p.2 ∧ p.1 ≠ m ∧ p.2 ≠ m
          · simp [hc, hcop p.1 p.2 hc.1]
          · simp [hc]
        · push Not at hcop
          obtain ⟨u, v, hne, hnc⟩ := hcop
          have hum : u ≠ m := fun h => hnc (by subst h; rw [hdm]; exact Nat.coprime_one_left _)
          have hvm : v ≠ m := fun h => hnc (by subst h; rw [hem]; exact Nat.coprime_one_right _)
          refine Finset.prod_eq_zero (mem_univ (u, v)) ?_
          have hc : (u, v).1 ≠ (u, v).2 ∧ (u, v).1 ≠ m ∧ (u, v).2 ≠ m := ⟨hne, hum, hvm⟩
          have hnc' : ¬ Nat.Coprime (d u) (e v) := hnc
          simp [hc, hnc']
      rw [hG, hS]
      split_ifs with hcop
      · rw [mul_one]
        have hlcm_tot : (∏ i : Fin K, ((Nat.lcm (d i) (e i)).totient : ℝ)) *
            (∏ i : Fin K, ((Nat.gcd (d i) (e i)).totient : ℝ)) =
            (∏ i : Fin K, ((d i).totient : ℝ)) * (∏ i : Fin K, ((e i).totient : ℝ)) := by
          rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          exact_mod_cast TZPS.totient_lcm_mul_gcd (hd' i).2.2.1 (he' i).2.2.1
        have hd0 : (∏ i : Fin K, ((d i).totient : ℝ)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast (Nat.totient_pos.mpr (hd' i).1).ne'
        have he0 : (∏ i : Fin K, ((e i).totient : ℝ)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast (Nat.totient_pos.mpr (he' i).1).ne'
        have hl0 : (∏ i : Fin K, ((Nat.lcm (d i) (e i)).totient : ℝ)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun i _ => by
            exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero
              (Nat.lcm_ne_zero (hd' i).2.2.1.ne_zero (he' i).2.2.1.ne_zero))).ne'
        field_simp
        have hre : lam1 d * lam2 e * ((∏ i : Fin K, ((d i).totient : ℝ)) * (∏ i : Fin K, ((e i).totient : ℝ))) =
            lam1 d * lam2 e * ((∏ i : Fin K, ((Nat.lcm (d i) (e i)).totient : ℝ)) *
              (∏ i : Fin K, ((Nat.gcd (d i) (e i)).totient : ℝ))) := by
          rw [hlcm_tot]
        linarith only [hre]
      · simp
    rw [Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun e he => hstep1 d hd e he]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hcomm : (∑ e ∈ (TZPS.TupleBox K R2 W).filter (fun e => e m = 1),
          ∑ d ∈ (TZPS.TupleBox K R1 W).filter (fun d => d m = 1),
            ∑ gs ∈ blk3_Tup2 K M W m, (lam1 d / (∏ i : Fin K, ((d i).totient : ℝ))) *
              (lam2 e / (∏ j : Fin K, ((e j).totient : ℝ))) *
              if (∀ i : Fin K, blk3_tA gs i ∣ d i) ∧ (∀ j : Fin K, blk3_tB gs j ∣ e j) then
                (∏ i : Fin K, (TZPS.totient2 (gs.1 i) : ℝ)) *
                  (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (gs.2 p) : ℝ))
              else 0) =
        ∑ gs ∈ blk3_Tup2 K M W m, ∑ e ∈ (TZPS.TupleBox K R2 W).filter (fun e => e m = 1),
          ∑ d ∈ (TZPS.TupleBox K R1 W).filter (fun d => d m = 1),
            (lam1 d / (∏ i : Fin K, ((d i).totient : ℝ))) * (lam2 e / (∏ j : Fin K, ((e j).totient : ℝ))) *
              if (∀ i : Fin K, blk3_tA gs i ∣ d i) ∧ (∀ j : Fin K, blk3_tB gs j ∣ e j) then
                (∏ i : Fin K, (TZPS.totient2 (gs.1 i) : ℝ)) *
                  (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (gs.2 p) : ℝ))
              else 0 := by
      calc
        _ = ∑ e ∈ (TZPS.TupleBox K R2 W).filter (fun e => e m = 1), ∑ gs ∈ blk3_Tup2 K M W m,
              ∑ d ∈ (TZPS.TupleBox K R1 W).filter (fun d => d m = 1), _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hcomm]
    refine Finset.sum_congr rfl fun gs _ => ?_
    have hflt_d : (TZPS.TupleBox K R1 W).filter (fun d => d m = 1 ∧ ∀ i : Fin K, blk3_tA gs i ∣ d i) =
        ((TZPS.TupleBox K R1 W).filter (fun d => d m = 1)).filter (fun d => ∀ i : Fin K, blk3_tA gs i ∣ d i) := by
      ext d; simp [and_assoc]
    have hflt_e : (TZPS.TupleBox K R2 W).filter (fun e => e m = 1 ∧ ∀ j : Fin K, blk3_tB gs j ∣ e j) =
        ((TZPS.TupleBox K R2 W).filter (fun e => e m = 1)).filter (fun e => ∀ j : Fin K, blk3_tB gs j ∣ e j) := by
      ext e; simp [and_assoc]
    rw [hflt_d, hflt_e,
        Finset.sum_filter (s := (TZPS.TupleBox K R1 W).filter (fun d => d m = 1)),
        Finset.sum_filter (s := (TZPS.TupleBox K R2 W).filter (fun e => e m = 1))]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases heB : ∀ j : Fin K, blk3_tB gs j ∣ e j
    · simp only [heB, implies_true, ↓reduceIte, and_true, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs <;> ring
    · simp only [heB, ↓reduceIte, and_false, mul_zero, Finset.sum_const_zero]
  rw [hQ2_exp]
  refine Finset.sum_congr rfl fun gs hgs => ?_
  have hgs_m := mem_product.mp (mem_filter.mp hgs).1
  have hsq_all := (mem_filter.mp hgs).2
  have hcop_gs : Nat.Coprime (∏ i : Fin K, gs.1 i) (∏ p : Fin K × Fin K, gs.2 p) :=
    (Nat.squarefree_mul_iff.mp hsq_all).1
  have hsq_s : Squarefree (∏ p : Fin K × Fin K, gs.2 p) := (Nat.squarefree_mul_iff.mp hsq_all).2.2
  have hs_pair : ∀ p q : Fin K × Fin K, p ≠ q → Nat.Coprime (gs.2 p) (gs.2 q) := fun p q hne => by
    have hdvd : gs.2 p * gs.2 q ∣ ∏ x : Fin K × Fin K, gs.2 x := by
      have h := Finset.prod_dvd_prod_of_subset ({p, q} : Finset (Fin K × Fin K)) Finset.univ gs.2
        (Finset.subset_univ _)
      rwa [Finset.prod_pair hne] at h
    exact (Nat.squarefree_mul_iff.mp (TZPS.squarefree_of_dvd hsq_s hdvd)).1
  have hg_coord : ∀ i : Fin K, gs.1 i ∈ TZPS.CoordSqf M W := fun i => by
    have hi := Fintype.mem_piFinset.mp hgs_m.1 i
    split_ifs at hi with h
    · exact hi
    · rw [mem_singleton.mp hi]; exact h1_mem
  have hs_coord : ∀ p : Fin K × Fin K, gs.2 p ∈ TZPS.CoordSqf M W := fun p => by
    have hp := Fintype.mem_piFinset.mp hgs_m.2 p
    split_ifs at hp with h
    · exact hp
    · rw [mem_singleton.mp hp]; exact h1_mem
  have hprod_tot2_row : ∀ i : Fin K, TZPS.totient2 (blk3_tA gs i) =
      TZPS.totient2 (gs.1 i) * ∏ j : Fin K, TZPS.totient2 (gs.2 (i, j)) := fun i => by
    dsimp only [blk3_tA]
    have hcop_i : Nat.Coprime (gs.1 i) (∏ j : Fin K, gs.2 (i, j)) :=
      Nat.Coprime.prod_right fun j _ =>
        (hcop_gs.coprime_dvd_left (Finset.dvd_prod_of_mem gs.1 (mem_univ i))).coprime_dvd_right
          (Finset.dvd_prod_of_mem gs.2 (mem_univ (i, j)))
    have hne1 : gs.1 i ≠ 0 := (TZPS.mem_CoordSqf_iff.mp (hg_coord i)).2.2.1.ne_zero
    have hne2 : (∏ j : Fin K, gs.2 (i, j)) ≠ 0 :=
      (Finset.prod_pos fun j _ => (TZPS.mem_CoordSqf_iff.mp (hs_coord (i, j))).1).ne'
    rw [TZPS.totient2_mul_coprime hcop_i hne1 hne2]
    congr 1
    have hgen : ∀ U : Finset (Fin K), TZPS.totient2 (∏ j ∈ U, gs.2 (i, j)) =
        ∏ j ∈ U, TZPS.totient2 (gs.2 (i, j)) := by
      intro U; induction U using Finset.induction_on with
      | empty => simp [TZPS.totient2_one]
      | insert a U ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha,
            TZPS.totient2_mul_coprime (Nat.Coprime.prod_right fun j hj => hs_pair (i, a) (i, j)
              (fun h => ha (by have h' : a = j := congrArg Prod.snd h; rw [h']; exact hj)))
              (TZPS.mem_CoordSqf_iff.mp (hs_coord (i, a))).2.2.1.ne_zero
              (Finset.prod_pos fun j _ => (TZPS.mem_CoordSqf_iff.mp (hs_coord (i, j))).1).ne', ih]
    exact hgen Finset.univ
  have hprod_tot2_col : ∀ j : Fin K, TZPS.totient2 (blk3_tB gs j) =
      TZPS.totient2 (gs.1 j) * ∏ i : Fin K, TZPS.totient2 (gs.2 (i, j)) := fun j => by
    dsimp only [blk3_tB]
    have hcop_j : Nat.Coprime (gs.1 j) (∏ i : Fin K, gs.2 (i, j)) :=
      Nat.Coprime.prod_right fun i _ =>
        (hcop_gs.coprime_dvd_left (Finset.dvd_prod_of_mem gs.1 (mem_univ j))).coprime_dvd_right
          (Finset.dvd_prod_of_mem gs.2 (mem_univ (i, j)))
    have hne1 : gs.1 j ≠ 0 := (TZPS.mem_CoordSqf_iff.mp (hg_coord j)).2.2.1.ne_zero
    have hne2 : (∏ i : Fin K, gs.2 (i, j)) ≠ 0 :=
      (Finset.prod_pos fun i _ => (TZPS.mem_CoordSqf_iff.mp (hs_coord (i, j))).1).ne'
    rw [TZPS.totient2_mul_coprime hcop_j hne1 hne2]
    congr 1
    have hgen : ∀ U : Finset (Fin K), TZPS.totient2 (∏ i ∈ U, gs.2 (i, j)) =
        ∏ i ∈ U, TZPS.totient2 (gs.2 (i, j)) := by
      intro U; induction U using Finset.induction_on with
      | empty => simp [TZPS.totient2_one]
      | insert a U ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha,
            TZPS.totient2_mul_coprime (Nat.Coprime.prod_right fun i hi => hs_pair (a, j) (i, j)
              (fun h => ha (by have h' : a = i := congrArg Prod.fst h; rw [h']; exact hi)))
              (TZPS.mem_CoordSqf_iff.mp (hs_coord (a, j))).2.2.1.ne_zero
              (Finset.prod_pos fun i _ => (TZPS.mem_CoordSqf_iff.mp (hs_coord (i, j))).1).ne', ih]
    exact hgen Finset.univ
  have hprod_mu_row : ∀ i : Fin K, (ArithmeticFunction.moebius (blk3_tA gs i) : ℝ) =
      (ArithmeticFunction.moebius (gs.1 i) : ℝ) *
        ∏ j : Fin K, (ArithmeticFunction.moebius (gs.2 (i, j)) : ℝ) := fun i => by
    dsimp only [blk3_tA]
    have hcop_i : Nat.Coprime (gs.1 i) (∏ j : Fin K, gs.2 (i, j)) :=
      Nat.Coprime.prod_right fun j _ =>
        (hcop_gs.coprime_dvd_left (Finset.dvd_prod_of_mem gs.1 (mem_univ i))).coprime_dvd_right
          (Finset.dvd_prod_of_mem gs.2 (mem_univ (i, j)))
    have h1 : (ArithmeticFunction.moebius (gs.1 i * ∏ j : Fin K, gs.2 (i, j)) : ℝ) =
        (ArithmeticFunction.moebius (gs.1 i) : ℝ) *
          (ArithmeticFunction.moebius (∏ j : Fin K, gs.2 (i, j)) : ℝ) := by
      exact_mod_cast TZPS.moebius_mul_coprime hcop_i
    rw [h1]; congr 1
    have hgen : ∀ U : Finset (Fin K), (ArithmeticFunction.moebius (∏ j ∈ U, gs.2 (i, j)) : ℝ) =
        ∏ j ∈ U, (ArithmeticFunction.moebius (gs.2 (i, j)) : ℝ) := by
      intro U; induction U using Finset.induction_on with
      | empty => simp
      | insert a U ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, ← ih]
        exact_mod_cast TZPS.moebius_mul_coprime (Nat.Coprime.prod_right fun j hj => hs_pair (i, a) (i, j)
          (fun h => ha (by have h' : a = j := congrArg Prod.snd h; rw [h']; exact hj)))
    exact hgen Finset.univ
  have hprod_mu_col : ∀ j : Fin K, (ArithmeticFunction.moebius (blk3_tB gs j) : ℝ) =
      (ArithmeticFunction.moebius (gs.1 j) : ℝ) *
        ∏ i : Fin K, (ArithmeticFunction.moebius (gs.2 (i, j)) : ℝ) := fun j => by
    dsimp only [blk3_tB]
    have hcop_j : Nat.Coprime (gs.1 j) (∏ i : Fin K, gs.2 (i, j)) :=
      Nat.Coprime.prod_right fun i _ =>
        (hcop_gs.coprime_dvd_left (Finset.dvd_prod_of_mem gs.1 (mem_univ j))).coprime_dvd_right
          (Finset.dvd_prod_of_mem gs.2 (mem_univ (i, j)))
    have h1 : (ArithmeticFunction.moebius (gs.1 j * ∏ i : Fin K, gs.2 (i, j)) : ℝ) =
        (ArithmeticFunction.moebius (gs.1 j) : ℝ) *
          (ArithmeticFunction.moebius (∏ i : Fin K, gs.2 (i, j)) : ℝ) := by
      exact_mod_cast TZPS.moebius_mul_coprime hcop_j
    rw [h1]; congr 1
    have hgen : ∀ U : Finset (Fin K), (ArithmeticFunction.moebius (∏ i ∈ U, gs.2 (i, j)) : ℝ) =
        ∏ i ∈ U, (ArithmeticFunction.moebius (gs.2 (i, j)) : ℝ) := by
      intro U; induction U using Finset.induction_on with
      | empty => simp
      | insert a U ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, ← ih]
        exact_mod_cast TZPS.moebius_mul_coprime (Nat.Coprime.prod_right fun i hi => hs_pair (a, j) (i, j)
          (fun h => ha (by have h' : a = i := congrArg Prod.fst h; rw [h']; exact hi)))
    exact hgen Finset.univ
  have hprod_s_eq : ∀ f : (Fin K × Fin K) → ℝ, (∏ i : Fin K, ∏ j : Fin K, f (i, j)) = ∏ p : Fin K × Fin K, f p :=
    fun f => by rw [← Finset.prod_product', Finset.univ_product_univ]
  have hprod_s_eq2 : ∀ f : (Fin K × Fin K) → ℝ, (∏ j : Fin K, ∏ i : Fin K, f (i, j)) = ∏ p : Fin K × Fin K, f p :=
    fun f => by rw [Finset.prod_comm, ← Finset.prod_product', Finset.univ_product_univ]
  have hA_tot : (∏ i : Fin K, (TZPS.totient2 (blk3_tA gs i) : ℝ)) =
      (∏ i : Fin K, (TZPS.totient2 (gs.1 i) : ℝ)) * ∏ p : Fin K × Fin K, (TZPS.totient2 (gs.2 p) : ℝ) := by
    have h1 : ∀ i : Fin K, (TZPS.totient2 (blk3_tA gs i) : ℝ) =
        (TZPS.totient2 (gs.1 i) : ℝ) * ∏ j : Fin K, (TZPS.totient2 (gs.2 (i, j)) : ℝ) := fun i => by
      rw [hprod_tot2_row i]; push_cast; rfl
    rw [Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_mul_distrib,
        hprod_s_eq (fun p => (TZPS.totient2 (gs.2 p) : ℝ))]
  have hB_tot : (∏ j : Fin K, (TZPS.totient2 (blk3_tB gs j) : ℝ)) =
      (∏ j : Fin K, (TZPS.totient2 (gs.1 j) : ℝ)) * ∏ p : Fin K × Fin K, (TZPS.totient2 (gs.2 p) : ℝ) := by
    have h1 : ∀ j : Fin K, (TZPS.totient2 (blk3_tB gs j) : ℝ) =
        (TZPS.totient2 (gs.1 j) : ℝ) * ∏ i : Fin K, (TZPS.totient2 (gs.2 (i, j)) : ℝ) := fun j => by
      rw [hprod_tot2_col j]; push_cast; rfl
    rw [Finset.prod_congr rfl fun j _ => h1 j, Finset.prod_mul_distrib,
        hprod_s_eq2 (fun p => (TZPS.totient2 (gs.2 p) : ℝ))]
  have hA_mu : (∏ i : Fin K, (ArithmeticFunction.moebius (blk3_tA gs i) : ℝ)) =
      (∏ i : Fin K, (ArithmeticFunction.moebius (gs.1 i) : ℝ)) *
        ∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (gs.2 p) : ℝ) := by
    rw [Finset.prod_congr rfl fun i _ => hprod_mu_row i, Finset.prod_mul_distrib,
        hprod_s_eq (fun p => (ArithmeticFunction.moebius (gs.2 p) : ℝ))]
  have hB_mu : (∏ j : Fin K, (ArithmeticFunction.moebius (blk3_tB gs j) : ℝ)) =
      (∏ j : Fin K, (ArithmeticFunction.moebius (gs.1 j) : ℝ)) *
        ∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (gs.2 p) : ℝ) := by
    rw [Finset.prod_congr rfl fun j _ => hprod_mu_col j, Finset.prod_mul_distrib,
        hprod_s_eq2 (fun p => (ArithmeticFunction.moebius (gs.2 p) : ℝ))]
  have hmu_g_sq : (∏ i : Fin K, (ArithmeticFunction.moebius (gs.1 i) : ℝ)) ^ 2 = 1 := by
    rw [← Finset.prod_pow]
    exact Finset.prod_eq_one fun i _ => TZPS.moebius_sq_of_squarefree (TZPS.mem_CoordSqf_iff.mp (hg_coord i)).2.2.1
  have hmu_s_sq : (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (gs.2 p) : ℝ)) ^ 2 = 1 := by
    rw [← Finset.prod_pow]
    exact Finset.prod_eq_one fun p _ => TZPS.moebius_sq_of_squarefree (TZPS.mem_CoordSqf_iff.mp (hs_coord p)).2.2.1
  have htot_g_ne : (∏ i : Fin K, (TZPS.totient2 (gs.1 i) : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast (TZPS.totient2_pos (hodd _ (hg_coord i))).ne'
  have htot_s_ne : (∏ p : Fin K × Fin K, (TZPS.totient2 (gs.2 p) : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => by exact_mod_cast (TZPS.totient2_pos (hodd _ (hs_coord p))).ne'
  have hsq_tot_s : (∏ p : Fin K × Fin K, (TZPS.totient2 (gs.2 p) : ℝ) ^ 2) =
      (∏ p : Fin K × Fin K, (TZPS.totient2 (gs.2 p) : ℝ)) ^ 2 := by
    rw [Finset.prod_pow]
  unfold blk3_zT blk3_coef
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hA_tot, hB_tot, hA_mu, hB_mu, hsq_tot_s]
  set Sd := ∑ d ∈ (TZPS.TupleBox K R1 W).filter (fun d => d m = 1 ∧ ∀ i : Fin K, blk3_tA gs i ∣ d i),
      lam1 d / (∏ i : Fin K, ((d i).totient : ℝ))
  set Se := ∑ e ∈ (TZPS.TupleBox K R2 W).filter (fun e => e m = 1 ∧ ∀ j : Fin K, blk3_tB gs j ∣ e j),
      lam2 e / (∏ j : Fin K, ((e j).totient : ℝ))
  set Ms := ∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (gs.2 p) : ℝ)
  set Mg := ∏ i : Fin K, (ArithmeticFunction.moebius (gs.1 i) : ℝ)
  set Tg := ∏ i : Fin K, (TZPS.totient2 (gs.1 i) : ℝ)
  set Ts := ∏ p : Fin K × Fin K, (TZPS.totient2 (gs.2 p) : ℝ)
  calc Tg * Ms * Sd * Se = Tg * Ms * Sd * Se * (Ms ^ 2 * Mg ^ 2) := by rw [hmu_s_sq, hmu_g_sq]; ring
    _ = Ms / (Tg * Ts ^ 2) * (Mg * Ms * (Tg * Ts) * Sd * (Mg * Ms * (Tg * Ts) * Se)) := by
        field_simp

/-! ### Diagonal versus off-diagonal split of the expansion -/

lemma blk3_one_div_prod' {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (1 : ℝ) / (∏ i ∈ s, f i) = ∏ i ∈ s, (1 : ℝ) / f i := by
  simp only [one_div, Finset.prod_inv_distrib]

lemma blk3_abs_moebius_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    |∏ p ∈ s, (ArithmeticFunction.moebius (f p) : ℝ)| ≤ 1 := by
  rw [Finset.abs_prod]
  refine TZPS.prod_le_one_nonneg (fun _ _ => abs_nonneg _) (fun p _ => ?_)
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one

lemma blk3_main_off {K R2 M D : ℕ} (hM : 1 ≤ M) (h2M : R2 ≤ M) (hD : 10 ≤ D)
    (m : Fin K) (z1 z2 : (Fin K → ℕ) → ℝ) {Z1 Z2 : ℝ}
    (hz1 : ∀ a, |z1 a| ≤ Z1) (hz2 : ∀ a, |z2 a| ≤ Z2)
    (hz2_supp : ∀ a, ¬ (a ∈ TZPS.TupleBox K R2 (TZPS.primorial D) ∧ a m = 1) → z2 a = 0) :
    |(∑ gs ∈ blk3_Tup2 K M (TZPS.primorial D) m, blk3_coef gs * (z1 (blk3_tA gs) * z2 (blk3_tB gs))) -
      ∑ a ∈ (TZPS.TupleBox K R2 (TZPS.primorial D)).filter (fun e => e m = 1),
        z1 a * z2 a / (∏ i : Fin K, (TZPS.totient2 (a i) : ℝ))| ≤
      Z1 * Z2 * (blk3_H2 (TZPS.primorial D) R2) ^ (K - 1) * ((1 + 8 / (D : ℝ)) ^ (K * K) - 1) := by
  have hD2 : 2 ≤ D := by omega
  have h1_mem : 1 ∈ TZPS.CoordSqf M (TZPS.primorial D) :=
    TZPS.mem_CoordSqf_iff.mpr ⟨le_rfl, hM, squarefree_one, Nat.coprime_one_left _⟩
  have hZ1 : 0 ≤ Z1 := (abs_nonneg _).trans (hz1 0)
  have hZ2 : 0 ≤ Z2 := (abs_nonneg _).trans (hz2 0)
  let oneS : Fin K × Fin K → ℕ := fun _ => 1
  have hg_coord : ∀ gs ∈ blk3_Tup2 K M (TZPS.primorial D) m, ∀ i, gs.1 i ∈ TZPS.CoordSqf M (TZPS.primorial D) := by
    intro gs hgs i
    have hi := Fintype.mem_piFinset.mp (mem_product.mp (mem_filter.mp hgs).1).1 i
    split_ifs at hi with h
    · exact hi
    · rw [mem_singleton.mp hi]; exact h1_mem
  have hs_coord : ∀ gs ∈ blk3_Tup2 K M (TZPS.primorial D) m, ∀ p, gs.2 p ∈ TZPS.CoordSqf M (TZPS.primorial D) := by
    intro gs hgs p
    have hp := Fintype.mem_piFinset.mp (mem_product.mp (mem_filter.mp hgs).1).2 p
    split_ifs at hp with h
    · exact hp
    · rw [mem_singleton.mp hp]; exact h1_mem
  have hdiag : (∑ gs ∈ (blk3_Tup2 K M (TZPS.primorial D) m).filter (fun gs => gs.2 = oneS),
        blk3_coef gs * (z1 (blk3_tA gs) * z2 (blk3_tB gs))) =
      ∑ a ∈ (TZPS.TupleBox K R2 (TZPS.primorial D)).filter (fun e => e m = 1),
        z1 a * z2 a / (∏ i : Fin K, (TZPS.totient2 (a i) : ℝ)) := by
    have htA : ∀ g : Fin K → ℕ, blk3_tA (g, oneS) = g := fun g => by
      funext i; simp [blk3_tA, oneS]
    have htB : ∀ g : Fin K → ℕ, blk3_tB (g, oneS) = g := fun g => by
      funext j; simp [blk3_tB, oneS]
    have hcoef : ∀ g : Fin K → ℕ, blk3_coef (g, oneS) = 1 / ∏ i : Fin K, (TZPS.totient2 (g i) : ℝ) := fun g => by
      simp [blk3_coef, oneS, TZPS.totient2_one]
    have hsub : ((TZPS.TupleBox K R2 (TZPS.primorial D)).filter (fun e => e m = 1)).image (fun g => (g, oneS)) ⊆
        (blk3_Tup2 K M (TZPS.primorial D) m).filter (fun gs => gs.2 = oneS) := by
      intro gs hgs
      obtain ⟨g, hg, rfl⟩ := mem_image.mp hgs
      have hg_tb := (mem_filter.mp hg).1
      have hgm' := (mem_filter.mp hg).2
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, ?_⟩, rfl⟩
      · unfold blk3_GBox
        rw [Fintype.mem_piFinset]; intro i
        by_cases him : i = m
        · subst him; simp [hgm']
        · rw [ite_eq_left him]
          exact blk3_coord_mono h2M ((Fintype.mem_piFinset.mp (mem_filter.mp hg_tb).1) i)
      · unfold blk3_SBox
        rw [Fintype.mem_piFinset]; intro p
        split_ifs
        · exact h1_mem
        · exact mem_singleton_self 1
      · simpa [oneS] using (mem_filter.mp hg_tb).2.1
    rw [← Finset.sum_subset hsub ?_]
    · rw [Finset.sum_image (fun x _ y _ h => congrArg Prod.fst h)]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [htA, htB, hcoef]
      ring
    · intro gs hgs hnot
      obtain ⟨_, hs1⟩ := mem_filter.mp hgs
      have hgsT : gs.1 ∉ (TZPS.TupleBox K R2 (TZPS.primorial D)).filter (fun e => e m = 1) :=
        fun h => hnot (mem_image.mpr ⟨gs.1, h, Prod.ext rfl hs1.symm⟩)
      have hB : blk3_tB gs = gs.1 := by
        funext j; simp [blk3_tB, hs1, oneS]
      have hz : z2 (blk3_tB gs) = 0 := by
        rw [hB]; exact hz2_supp _ (fun h => hgsT (mem_filter.mpr h))
      rw [hz, mul_zero, mul_zero]
  have hS_tail : (∑ s ∈ (blk3_SBox K M (TZPS.primorial D) m).erase oneS,
      ∏ p : Fin K × Fin K, (1 : ℝ) / (TZPS.totient2 (s p) : ℝ) ^ 2) ≤ (1 + 8 / (D : ℝ)) ^ (K * K) - 1 := by
    have hone_in : oneS ∈ blk3_SBox K M (TZPS.primorial D) m := by
      unfold blk3_SBox; rw [Fintype.mem_piFinset]; intro p
      split_ifs
      · exact h1_mem
      · exact mem_singleton_self 1
    have hadd := Finset.add_sum_erase (blk3_SBox K M (TZPS.primorial D) m)
      (fun s => ∏ p : Fin K × Fin K, (1 : ℝ) / (TZPS.totient2 (s p) : ℝ) ^ 2) hone_in
    have h1 : (∏ p : Fin K × Fin K, (1 : ℝ) / (TZPS.totient2 (oneS p) : ℝ) ^ 2) = 1 := by
      simp [oneS, TZPS.totient2_one]
    rw [h1] at hadd
    have hpi : (∑ s ∈ blk3_SBox K M (TZPS.primorial D) m,
        ∏ p : Fin K × Fin K, (1 : ℝ) / (TZPS.totient2 (s p) : ℝ) ^ 2) ≤ (1 + 8 / (D : ℝ)) ^ (K * K) := by
      unfold blk3_SBox
      rw [← Finset.prod_univ_sum (t := fun p : Fin K × Fin K =>
          if p.1 ≠ p.2 ∧ p.1 ≠ m ∧ p.2 ≠ m then TZPS.CoordSqf M (TZPS.primorial D) else {1})
        (f := fun (_ : Fin K × Fin K) (x : ℕ) => (1 : ℝ) / (TZPS.totient2 x : ℝ) ^ 2)]
      calc _ ≤ ∏ _p : Fin K × Fin K, (1 + 8 / (D : ℝ)) := by
            refine TZPS.prod_le_prod_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
              (fun p _ => ?_)
            split_ifs
            · exact blk3_coord_inv_tot2_sq hD
            · have : (0 : ℝ) ≤ 8 / (D : ℝ) := by positivity
              simp only [Finset.sum_singleton, TZPS.totient2_one, Nat.cast_one, one_pow, div_one]
              linarith
        _ = (1 + 8 / (D : ℝ)) ^ (K * K) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    linarith
  have hT2 := blk3_sum_Tm_inv_tot2 (R := R2) hD2 m
  have hoff : |∑ gs ∈ (blk3_Tup2 K M (TZPS.primorial D) m).filter (fun gs => ¬ gs.2 = oneS),
      blk3_coef gs * (z1 (blk3_tA gs) * z2 (blk3_tB gs))| ≤
      Z1 * Z2 * (blk3_H2 (TZPS.primorial D) R2) ^ (K - 1) * ((1 + 8 / (D : ℝ)) ^ (K * K) - 1) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hpt : ∀ gs ∈ (blk3_Tup2 K M (TZPS.primorial D) m).filter (fun gs => ¬ gs.2 = oneS),
        |blk3_coef gs * (z1 (blk3_tA gs) * z2 (blk3_tB gs))| ≤
        if gs.1 ∈ (TZPS.TupleBox K R2 (TZPS.primorial D)).filter (fun e => e m = 1) then
          Z1 * Z2 * ((1 : ℝ) / ∏ i : Fin K, (TZPS.totient2 (gs.1 i) : ℝ)) *
            ∏ p : Fin K × Fin K, (1 : ℝ) / (TZPS.totient2 (gs.2 p) : ℝ) ^ 2
        else 0 := by
      intro gs hgs
      have hgsT := (mem_filter.mp hgs).1
      split_ifs with hg
      · have hTg : (0 : ℝ) < ∏ i : Fin K, (TZPS.totient2 (gs.1 i) : ℝ) :=
          Finset.prod_pos fun i _ => (blk3_coord_tot hD2 (hg_coord gs hgsT i)).1
        have hTs : (0 : ℝ) < ∏ p : Fin K × Fin K, (TZPS.totient2 (gs.2 p) : ℝ) ^ 2 :=
          Finset.prod_pos fun p _ => pow_pos (blk3_coord_tot hD2 (hs_coord gs hgsT p)).1 2
        have hcoef : |blk3_coef gs| ≤ (1 : ℝ) / ((∏ i : Fin K, (TZPS.totient2 (gs.1 i) : ℝ)) *
            ∏ p : Fin K × Fin K, (TZPS.totient2 (gs.2 p) : ℝ) ^ 2) := by
          unfold blk3_coef
          rw [abs_div, abs_of_pos (mul_pos hTg hTs)]
          exact div_le_div_of_nonneg_right (blk3_abs_moebius_prod _ _) (mul_pos hTg hTs).le
        rw [abs_mul, abs_mul]
        have h1 := mul_le_mul hcoef (mul_le_mul (hz1 (blk3_tA gs)) (hz2 (blk3_tB gs)) (abs_nonneg _) hZ1)
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (one_div_pos.mpr (mul_pos hTg hTs)).le
        refine h1.trans (le_of_eq ?_)
        rw [← blk3_one_div_prod' Finset.univ (fun p => (TZPS.totient2 (gs.2 p) : ℝ) ^ 2)]
        rw [show (1 : ℝ) / ((∏ i : Fin K, (TZPS.totient2 (gs.1 i) : ℝ)) *
            ∏ p : Fin K × Fin K, (TZPS.totient2 (gs.2 p) : ℝ) ^ 2) =
            (1 / ∏ i : Fin K, (TZPS.totient2 (gs.1 i) : ℝ)) *
              (1 / ∏ p : Fin K × Fin K, (TZPS.totient2 (gs.2 p) : ℝ) ^ 2) by
          rw [div_mul_div_comm, one_mul]]
        ring
      · have hB : ¬ (blk3_tB gs ∈ TZPS.TupleBox K R2 (TZPS.primorial D) ∧ blk3_tB gs m = 1) := by
          intro h
          exact hg (mem_filter.mpr (blk3_mem_Tm_of_dvd h.1 h.2 (fun j => dvd_mul_right _ _)))
        rw [hz2_supp _ hB, mul_zero, mul_zero, abs_zero]
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.sum_filter]
    calc (∑ gs ∈ ((blk3_Tup2 K M (TZPS.primorial D) m).filter (fun gs => ¬ gs.2 = oneS)).filter
          (fun gs => gs.1 ∈ (TZPS.TupleBox K R2 (TZPS.primorial D)).filter (fun e => e m = 1)),
          Z1 * Z2 * ((1 : ℝ) / ∏ i : Fin K, (TZPS.totient2 (gs.1 i) : ℝ)) *
            ∏ p : Fin K × Fin K, (1 : ℝ) / (TZPS.totient2 (gs.2 p) : ℝ) ^ 2)
        ≤ ∑ gs ∈ ((TZPS.TupleBox K R2 (TZPS.primorial D)).filter (fun e => e m = 1)) ×ˢ
            (blk3_SBox K M (TZPS.primorial D) m).erase oneS,
          Z1 * Z2 * ((1 : ℝ) / ∏ i : Fin K, (TZPS.totient2 (gs.1 i) : ℝ)) *
            ∏ p : Fin K × Fin K, (1 : ℝ) / (TZPS.totient2 (gs.2 p) : ℝ) ^ 2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro gs hgs
            obtain ⟨h1, h2⟩ := mem_filter.mp hgs
            obtain ⟨h3, h4⟩ := mem_filter.mp h1
            exact mem_product.mpr ⟨h2, mem_erase.mpr ⟨h4, (mem_product.mp (mem_filter.mp h3).1).2⟩⟩
          · intro gs _ _
            exact mul_nonneg (mul_nonneg (mul_nonneg hZ1 hZ2) (by positivity))
              (Finset.prod_nonneg fun _ _ => by positivity)
      _ = Z1 * Z2 * (∑ g ∈ (TZPS.TupleBox K R2 (TZPS.primorial D)).filter (fun e => e m = 1),
            (1 : ℝ) / ∏ i : Fin K, (TZPS.totient2 (g i) : ℝ)) *
          (∑ s ∈ (blk3_SBox K M (TZPS.primorial D) m).erase oneS,
            ∏ p : Fin K × Fin K, (1 : ℝ) / (TZPS.totient2 (s p) : ℝ) ^ 2) := by
          rw [Finset.sum_product, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          ring
      _ ≤ Z1 * Z2 * (blk3_H2 (TZPS.primorial D) R2) ^ (K - 1) * ((1 + 8 / (D : ℝ)) ^ (K * K) - 1) := by
          have hS_nn : 0 ≤ ∑ s ∈ (blk3_SBox K M (TZPS.primorial D) m).erase oneS,
              ∏ p : Fin K × Fin K, (1 : ℝ) / (TZPS.totient2 (s p) : ℝ) ^ 2 :=
            Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity
          have hH_nn : 0 ≤ (blk3_H2 (TZPS.primorial D) R2) ^ (K - 1) :=
            pow_nonneg (Finset.sum_nonneg fun _ _ => by positivity) _
          exact mul_le_mul (mul_le_mul_of_nonneg_left hT2 (mul_nonneg hZ1 hZ2)) hS_tail hS_nn
            (mul_nonneg (mul_nonneg hZ1 hZ2) hH_nn)
  have hsplit := Finset.sum_filter_add_sum_filter_not (blk3_Tup2 K M (TZPS.primorial D) m) (fun gs => gs.2 = oneS)
    (fun gs => blk3_coef gs * (z1 (blk3_tA gs) * z2 (blk3_tB gs)))
  rw [← hsplit, hdiag, add_sub_cancel_left]
  exact hoff

/-! ### Approximation of the transformed main weight by the marginal sum -/

lemma blk3_zplus {K R D : ℕ} (hR : 1 ≤ R) (hD : 10 ≤ D) (hKD : 8 * K ≤ D)
    (m : Fin K) (y : (Fin K → ℕ) → ℝ) {My : ℝ}
    (hy_supp : ∀ r, r ∉ TZPS.TupleBox K R (TZPS.primorial D) → y r = 0)
    (hy_bd : ∀ r, |y r| ≤ My)
    {a : Fin K → ℕ} (ha_box : a ∈ TZPS.TupleBox K R (TZPS.primorial D)) (ham : a m = 1) :
    |blk3_zT R (TZPS.primorial D) m (TZPS.lambdaOfY K R (TZPS.primorial D) y) a -
      blk3_Ym R (TZPS.primorial D) m y a| ≤
      (10 * (K : ℝ) / (D : ℝ)) * My * TZPS.sqfHarmonic (TZPS.primorial D) R := by
  set W := TZPS.primorial D
  have hD4 : 4 ≤ D := by omega
  have ha_sqbox := (mem_filter.mp ha_box).1
  have ha' := TZPS.mem_SqfTupleBox_iff.mp ha_sqbox
  have hMy : 0 ≤ My := (abs_nonneg _).trans (hy_bd 0)
  have hexact : blk3_zT R W m (TZPS.lambdaOfY K R W y) a =
      (∏ i : Fin K, ((a i : ℝ) * (TZPS.totient2 (a i) : ℝ) / ((a i).totient : ℝ) ^ 2)) *
        ∑ r ∈ (TZPS.TupleBox K R W).filter (fun r => ∀ i : Fin K, i ≠ m → a i ∣ r i),
          (∏ i : Fin K, if i ≠ m then (ArithmeticFunction.moebius (r i / a i) : ℝ) / (((r i / a i).totient : ℝ) ^ 2) else 1) *
            (y r / ((r m).totient : ℝ)) := by
    unfold blk3_zT
    have hstep1 : (∑ d ∈ (TZPS.TupleBox K R W).filter (fun d => d m = 1 ∧ ∀ i : Fin K, a i ∣ d i),
          TZPS.lambdaOfY K R W y d / (∏ i : Fin K, ((d i).totient : ℝ))) =
        ∑ d ∈ (TZPS.TupleBox K R W).filter (fun d => d m = 1 ∧ ∀ i : Fin K, a i ∣ d i),
          ∑ r ∈ (TZPS.TupleBox K R W).filter (fun r => ∀ i : Fin K, d i ∣ r i),
            (∏ i : Fin K, (ArithmeticFunction.moebius (d i) : ℝ) * (d i : ℝ) / ((d i).totient : ℝ)) *
              (y r / (∏ i : Fin K, ((r i).totient : ℝ))) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd_tb := (mem_filter.mp hd).1
      have hd_sq := (mem_filter.mp hd_tb).1
      unfold TZPS.lambdaOfY
      simp only [hd_sq, ↓reduceIte]
      have hfilt_eq : (∑ r ∈ (TZPS.SqfTupleBox K R W).filter (fun r => ∀ i : Fin K, d i ∣ r i),
            y r / (∏ i : Fin K, ((r i).totient : ℝ))) =
          ∑ r ∈ (TZPS.TupleBox K R W).filter (fun r => ∀ i : Fin K, d i ∣ r i),
            y r / (∏ i : Fin K, ((r i).totient : ℝ)) := by
        symm
        refine Finset.sum_subset (fun r hr => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hr).1).1, (mem_filter.mp hr).2⟩) fun r hr hnr => ?_
        have hnot : r ∉ TZPS.TupleBox K R W := fun htb => hnr (mem_filter.mpr ⟨htb, (mem_filter.mp hr).2⟩)
        rw [hy_supp r hnot, zero_div]
      rw [hfilt_eq, mul_div_right_comm, ← Finset.prod_div_distrib, Finset.mul_sum]
    rw [hstep1]
    have hswap : (∑ d ∈ (TZPS.TupleBox K R W).filter (fun d => d m = 1 ∧ ∀ i : Fin K, a i ∣ d i),
          ∑ r ∈ (TZPS.TupleBox K R W).filter (fun r => ∀ i : Fin K, d i ∣ r i),
            (∏ i : Fin K, (ArithmeticFunction.moebius (d i) : ℝ) * (d i : ℝ) / ((d i).totient : ℝ)) *
              (y r / (∏ i : Fin K, ((r i).totient : ℝ)))) =
        ∑ r ∈ (TZPS.TupleBox K R W).filter (fun r => ∀ i : Fin K, i ≠ m → a i ∣ r i),
          (y r / (∏ i : Fin K, ((r i).totient : ℝ))) *
            ∑ d ∈ (TZPS.TupleBox K R W).filter (fun d => d m = 1 ∧ ∀ i : Fin K, a i ∣ d i ∧ d i ∣ r i),
              ∏ i : Fin K, (ArithmeticFunction.moebius (d i) : ℝ) * (d i : ℝ) / ((d i).totient : ℝ) := by
      have h1 : ∀ d ∈ (TZPS.TupleBox K R W).filter (fun d => d m = 1 ∧ ∀ i : Fin K, a i ∣ d i),
          (∑ r ∈ (TZPS.TupleBox K R W).filter (fun r => ∀ i : Fin K, d i ∣ r i),
            (∏ i : Fin K, (ArithmeticFunction.moebius (d i) : ℝ) * (d i : ℝ) / ((d i).totient : ℝ)) *
              (y r / (∏ i : Fin K, ((r i).totient : ℝ)))) =
          ∑ r ∈ (TZPS.TupleBox K R W).filter (fun r => ∀ i : Fin K, i ≠ m → a i ∣ r i),
            if ∀ i : Fin K, d i ∣ r i then
              (∏ i : Fin K, (ArithmeticFunction.moebius (d i) : ℝ) * (d i : ℝ) / ((d i).totient : ℝ)) *
                (y r / (∏ i : Fin K, ((r i).totient : ℝ)))
            else 0 := by
        intro d hd
        have had := (mem_filter.mp hd).2.2
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext r; simp only [mem_filter]
        constructor
        · rintro ⟨hr, hdr⟩; exact ⟨⟨hr, fun i _ => (had i).trans (hdr i)⟩, hdr⟩
        · rintro ⟨⟨hr, _⟩, hdr⟩; exact ⟨hr, hdr⟩
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr ?_ (fun _ _ => mul_comm _ _)
      ext d; simp only [mem_filter]
      constructor
      · rintro ⟨⟨hd, hdm, h1⟩, h2⟩; exact ⟨hd, hdm, fun i => ⟨h1 i, h2 i⟩⟩
      · rintro ⟨hd, hdm, h12⟩; exact ⟨⟨hd, hdm, fun i => (h12 i).1⟩, fun i => (h12 i).2⟩
    rw [hswap]
    have hinner : ∀ r ∈ (TZPS.TupleBox K R W).filter (fun r => ∀ i : Fin K, i ≠ m → a i ∣ r i),
        (∑ d ∈ (TZPS.TupleBox K R W).filter (fun d => d m = 1 ∧ ∀ i : Fin K, a i ∣ d i ∧ d i ∣ r i),
          ∏ i : Fin K, (ArithmeticFunction.moebius (d i) : ℝ) * (d i : ℝ) / ((d i).totient : ℝ)) =
        ∏ i : Fin K, if i ≠ m then (ArithmeticFunction.moebius (r i) : ℝ) * (a i : ℝ) / ((r i).totient : ℝ) else 1 := by
      intro r hr
      have hr_tb := (mem_filter.mp hr).1
      have hr_sq := (mem_filter.mp hr_tb).1
      have hr' := TZPS.mem_SqfTupleBox_iff.mp hr_sq
      have har : ∀ i : Fin K, a i ∣ r i := fun i => by
        by_cases him : i = m
        · subst him; rw [ham]; exact one_dvd _
        · exact (mem_filter.mp hr).2 i him
      have hset : (TZPS.TupleBox K R W).filter (fun d => d m = 1 ∧ ∀ i : Fin K, a i ∣ d i ∧ d i ∣ r i) =
          Fintype.piFinset (fun i : Fin K => if i ≠ m then (r i).divisors.filter (fun x => a i ∣ x) else {1}) := by
        ext d
        simp only [mem_filter, Fintype.mem_piFinset]
        constructor
        · rintro ⟨_, hdm, hdiv⟩ i
          by_cases him : i = m
          · subst him; simp [hdm]
          · have h1 : (if i ≠ m then (r i).divisors.filter (fun x => a i ∣ x) else {1}) =
                (r i).divisors.filter (fun x => a i ∣ x) := by simp [him]
            rw [h1, mem_filter, Nat.mem_divisors]
            exact ⟨⟨(hdiv i).2, (hr' i).2.2.1.ne_zero⟩, (hdiv i).1⟩
        · intro h
          have hdm : d m = 1 := by have hm := h m; simp at hm; exact hm
          have hdiv : ∀ i : Fin K, a i ∣ d i ∧ d i ∣ r i := fun i => by
            have hi := h i
            by_cases him : i = m
            · subst him; simp at hi; rw [hi, ham]; exact ⟨dvd_refl 1, one_dvd _⟩
            · have h1 : (if i ≠ m then (r i).divisors.filter (fun x => a i ∣ x) else {1}) =
                  (r i).divisors.filter (fun x => a i ∣ x) := by simp [him]
              rw [h1, mem_filter, Nat.mem_divisors] at hi
              exact ⟨hi.2, hi.1.1⟩
          have hd_sq : d ∈ TZPS.SqfTupleBox K R W := by
            rw [TZPS.mem_SqfTupleBox_iff]; intro i
            exact ⟨Nat.pos_of_dvd_of_pos (hdiv i).2 (hr' i).1,
              (Nat.le_of_dvd (hr' i).1 (hdiv i).2).trans (hr' i).2.1,
              TZPS.squarefree_of_dvd (hr' i).2.2.1 (hdiv i).2, (hr' i).2.2.2.coprime_dvd_left (hdiv i).2⟩
          have hprod_dvd : (∏ i : Fin K, d i) ∣ ∏ i : Fin K, r i :=
            Finset.prod_dvd_prod_of_dvd d r fun i _ => (hdiv i).2
          have hr_pos : 0 < ∏ i : Fin K, r i := Finset.prod_pos fun i _ => (hr' i).1
          exact ⟨mem_filter.mpr ⟨hd_sq, TZPS.squarefree_of_dvd (mem_filter.mp hr_tb).2.1 hprod_dvd,
            (Nat.le_of_dvd hr_pos hprod_dvd).trans (mem_filter.mp hr_tb).2.2⟩, hdm, hdiv⟩
      rw [hset, ← Finset.prod_univ_sum
        (t := fun i : Fin K => if i ≠ m then (r i).divisors.filter (fun x => a i ∣ x) else {1})
        (f := fun (_ : Fin K) (x : ℕ) => (ArithmeticFunction.moebius x : ℝ) * (x : ℝ) / (x.totient : ℝ))]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases him : i = m
      · subst him; simp
      · have h1 : (if i ≠ m then (r i).divisors.filter (fun x => a i ∣ x) else {1}) =
            (r i).divisors.filter (fun x => a i ∣ x) := by simp [him]
        have h2 : (if i ≠ m then (ArithmeticFunction.moebius (r i) : ℝ) * (a i : ℝ) / ((r i).totient : ℝ) else 1) =
            (ArithmeticFunction.moebius (r i) : ℝ) * (a i : ℝ) / ((r i).totient : ℝ) := by simp [him]
        rw [h1, h2]
        exact TZPS.sum_divisors_moebius_mul_div_totient (hr' i).2.2.1 (har i)
    rw [Finset.sum_congr rfl fun r hr => by rw [hinner r hr], Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' := TZPS.mem_SqfTupleBox_iff.mp (mem_filter.mp (mem_filter.mp hr).1).1
    have har : ∀ i : Fin K, a i ∣ r i := fun i => by
      by_cases him : i = m
      · subst him; rw [ham]; exact one_dvd _
      · exact (mem_filter.mp hr).2 i him
    have hprod_eq : (∏ i : Fin K, (ArithmeticFunction.moebius (a i) : ℝ) * (TZPS.totient2 (a i) : ℝ)) *
          ((y r / (∏ i : Fin K, ((r i).totient : ℝ))) *
            ∏ i : Fin K, if i ≠ m then (ArithmeticFunction.moebius (r i) : ℝ) * (a i : ℝ) / ((r i).totient : ℝ) else 1) =
        (∏ i : Fin K, ((a i : ℝ) * (TZPS.totient2 (a i) : ℝ) / ((a i).totient : ℝ) ^ 2)) *
          ((∏ i : Fin K, if i ≠ m then (ArithmeticFunction.moebius (r i / a i) : ℝ) / (((r i / a i).totient : ℝ) ^ 2) else 1) *
            (y r / ((r m).totient : ℝ))) := by
      have hfactor : ∀ i : Fin K,
          ((ArithmeticFunction.moebius (a i) : ℝ) * (TZPS.totient2 (a i) : ℝ)) *
            ((if i ≠ m then (ArithmeticFunction.moebius (r i) : ℝ) * (a i : ℝ) / ((r i).totient : ℝ) else 1) /
              (if i ≠ m then ((r i).totient : ℝ) else 1)) =
          ((a i : ℝ) * (TZPS.totient2 (a i) : ℝ) / ((a i).totient : ℝ) ^ 2) *
            (if i ≠ m then (ArithmeticFunction.moebius (r i / a i) : ℝ) / (((r i / a i).totient : ℝ) ^ 2) else 1) := by
        intro i
        by_cases him : i = m
        · subst him; simp [ham, TZPS.totient2_one]
        · have hcop := TZPS.coprime_div_of_squarefree (hr' i).2.2.1 (har i)
          have hmul := Nat.mul_div_cancel' (har i)
          have hmu_r : (ArithmeticFunction.moebius (r i) : ℝ) =
              (ArithmeticFunction.moebius (a i) : ℝ) * (ArithmeticFunction.moebius (r i / a i) : ℝ) := by
            conv_lhs => rw [← hmul]
            exact_mod_cast TZPS.moebius_mul_coprime hcop
          have htot_r : ((r i).totient : ℝ) = ((a i).totient : ℝ) * (((r i / a i).totient : ℝ)) := by
            conv_lhs => rw [← hmul]
            exact_mod_cast Nat.totient_mul hcop
          have hmu_sq : (ArithmeticFunction.moebius (a i) : ℝ) ^ 2 = 1 := TZPS.moebius_sq_of_squarefree (ha' i).2.2.1
          simp only [him, ne_eq, not_false_eq_true, ↓reduceIte]
          rw [hmu_r, htot_r]
          have h1 : (ArithmeticFunction.moebius (a i) : ℝ) * (TZPS.totient2 (a i) : ℝ) *
              ((ArithmeticFunction.moebius (a i) : ℝ) * (ArithmeticFunction.moebius (r i / a i) : ℝ) * (a i : ℝ) /
                (((a i).totient : ℝ) * ((r i / a i).totient : ℝ)) / (((a i).totient : ℝ) * ((r i / a i).totient : ℝ))) =
              ((ArithmeticFunction.moebius (a i) : ℝ) ^ 2) *
                (((a i : ℝ) * (TZPS.totient2 (a i) : ℝ) / ((a i).totient : ℝ) ^ 2) *
                  ((ArithmeticFunction.moebius (r i / a i) : ℝ) / ((r i / a i).totient : ℝ) ^ 2)) := by ring
          rw [h1, hmu_sq, one_mul]
      have hphi_split : (∏ i : Fin K, ((r i).totient : ℝ)) =
          ((r m).totient : ℝ) * ∏ i : Fin K, if i ≠ m then ((r i).totient : ℝ) else 1 := by
        rw [← Finset.mul_prod_erase Finset.univ (fun i => ((r i).totient : ℝ)) (mem_univ m)]
        congr 1
        rw [← Finset.prod_filter]
        refine Finset.prod_congr ?_ (fun _ _ => rfl)
        ext i; simp [Finset.mem_erase]
      have hre1 : (∏ i : Fin K, (ArithmeticFunction.moebius (a i) : ℝ) * (TZPS.totient2 (a i) : ℝ)) *
            ((y r / (∏ i : Fin K, ((r i).totient : ℝ))) *
              ∏ i : Fin K, if i ≠ m then (ArithmeticFunction.moebius (r i) : ℝ) * (a i : ℝ) / ((r i).totient : ℝ) else 1) =
          (∏ i : Fin K, ((ArithmeticFunction.moebius (a i) : ℝ) * (TZPS.totient2 (a i) : ℝ)) *
            ((if i ≠ m then (ArithmeticFunction.moebius (r i) : ℝ) * (a i : ℝ) / ((r i).totient : ℝ) else 1) /
              (if i ≠ m then ((r i).totient : ℝ) else 1))) * (y r / ((r m).totient : ℝ)) := by
        conv_rhs => rw [Finset.prod_mul_distrib, Finset.prod_div_distrib]
        rw [hphi_split]; ring
      rw [hre1, Finset.prod_congr rfl fun i _ => hfactor i, Finset.prod_mul_distrib]; ring
    exact hprod_eq
  rw [hexact]
  have hpref_lo : 1 - 2 * (K : ℝ) / (D : ℝ) ≤
      ∏ i : Fin K, ((a i : ℝ) * (TZPS.totient2 (a i) : ℝ) / ((a i).totient : ℝ) ^ 2) := by
    have hpt : ∀ i : Fin K, 1 - 2 / (D : ℝ) ≤
        (a i : ℝ) * (TZPS.totient2 (a i) : ℝ) / ((a i).totient : ℝ) ^ 2 := fun i =>
      (TZPS.mul_totient2_div_sq_bounds (ha' i).2.2.1 hD4 (ha' i).2.2.2).1
    have hD4R : (4 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD4
    have h2D : 2 / (D : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have hle1 : (1 - 2 / (D : ℝ)) ^ K ≤
        ∏ i : Fin K, ((a i : ℝ) * (TZPS.totient2 (a i) : ℝ) / ((a i).totient : ℝ) ^ 2) := by
      have hpow : (1 - 2 / (D : ℝ)) ^ K = ∏ _i : Fin K, (1 - 2 / (D : ℝ)) := by simp
      rw [hpow]
      exact TZPS.prod_le_prod_nonneg (fun _ _ => by linarith) (fun i _ => hpt i)
    have h2K : 1 - (K : ℝ) * (2 / (D : ℝ)) ≤ (1 - 2 / (D : ℝ)) ^ K := by
      have h1 := TZPS.prod_one_sub_ge_one_sub_sum (Finset.univ : Finset (Fin K)) (fun _ => 2 / (D : ℝ))
        (fun _ _ => by positivity) (fun _ _ => h2D)
      simp only [Finset.prod_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      exact h1
    have hre : (K : ℝ) * (2 / (D : ℝ)) = 2 * (K : ℝ) / (D : ℝ) := by ring
    linarith
  have hpref_hi : (∏ i : Fin K, ((a i : ℝ) * (TZPS.totient2 (a i) : ℝ) / ((a i).totient : ℝ) ^ 2)) ≤ 1 :=
    TZPS.prod_le_one_nonneg (fun _ _ => by positivity)
      (fun i _ => (TZPS.mul_totient2_div_sq_bounds (ha' i).2.2.1 hD4 (ha' i).2.2.2).2)
  have hpref_nn : 0 ≤ ∏ i : Fin K, ((a i : ℝ) * (TZPS.totient2 (a i) : ℝ) / ((a i).totient : ℝ) ^ 2) :=
    Finset.prod_nonneg fun _ _ => by positivity
  set S_r := (TZPS.TupleBox K R W).filter (fun r => ∀ i : Fin K, i ≠ m → a i ∣ r i)
  have hdiag : (∑ r ∈ S_r.filter (fun r => ∀ i : Fin K, i ≠ m → r i = a i),
        (∏ i : Fin K, if i ≠ m then (ArithmeticFunction.moebius (r i / a i) : ℝ) / (((r i / a i).totient : ℝ) ^ 2) else 1) *
          (y r / ((r m).totient : ℝ))) = blk3_Ym R W m y a := by
    unfold blk3_Ym
    have hcongr : (∑ r ∈ S_r.filter (fun r => ∀ i : Fin K, i ≠ m → r i = a i),
          (∏ i : Fin K, if i ≠ m then (ArithmeticFunction.moebius (r i / a i) : ℝ) / (((r i / a i).totient : ℝ) ^ 2) else 1) *
            (y r / ((r m).totient : ℝ))) =
        ∑ r ∈ S_r.filter (fun r => ∀ i : Fin K, i ≠ m → r i = a i), y r / ((r m).totient : ℝ) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have heq := (mem_filter.mp hr).2
      have h1 : (∏ i : Fin K, if i ≠ m then (ArithmeticFunction.moebius (r i / a i) : ℝ) / (((r i / a i).totient : ℝ) ^ 2) else 1) = 1 := by
        refine Finset.prod_eq_one fun i _ => ?_
        by_cases him : i = m
        · simp [him]
        · rw [heq i him, Nat.div_self (ha' i).1]; simp [him]
      rw [h1, one_mul]
    rw [hcongr]
    have hbij : S_r.filter (fun r => ∀ i : Fin K, i ≠ m → r i = a i) =
        ((TZPS.CoordSqf R W).filter (fun rm => Function.update a m rm ∈ TZPS.TupleBox K R W)).image (Function.update a m) := by
      ext r; simp only [S_r, mem_filter, mem_image]
      constructor
      · rintro ⟨⟨hr_tb, _⟩, heq⟩
        have hrm : r m ∈ TZPS.CoordSqf R W := (Fintype.mem_piFinset.mp (mem_filter.mp hr_tb).1) m
        have hupd : Function.update a m (r m) = r := by
          funext i
          by_cases him : i = m
          · subst him; simp
          · simp [him, heq i him]
        exact ⟨r m, ⟨hrm, hupd.symm ▸ hr_tb⟩, hupd⟩
      · rintro ⟨rm, ⟨_, hupd_tb⟩, rfl⟩
        exact ⟨⟨hupd_tb, fun i him => by simp [him]⟩, fun i him => by simp [him]⟩
    have hinj : Set.InjOn (Function.update a m)
        (((TZPS.CoordSqf R W).filter (fun rm => Function.update a m rm ∈ TZPS.TupleBox K R W)) : Set ℕ) := by
      intro x _ y _ heq
      have := congrFun heq m; simpa using this
    rw [hbij, Finset.sum_image hinj]
    have hpt : ∀ rm ∈ (TZPS.CoordSqf R W).filter (fun rm => Function.update a m rm ∈ TZPS.TupleBox K R W),
        y (Function.update a m rm) / (((Function.update a m rm) m).totient : ℝ) =
        y (Function.update a m rm) / (rm.totient : ℝ) := fun rm _ => by simp
    rw [Finset.sum_congr rfl hpt]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun rm hrm hnr => ?_
    have hnot : Function.update a m rm ∉ TZPS.TupleBox K R W := fun h => hnr (mem_filter.mpr ⟨hrm, h⟩)
    rw [hy_supp _ hnot, zero_div]
  have hoff : |∑ r ∈ S_r.filter (fun r => ¬ ∀ i : Fin K, i ≠ m → r i = a i),
        (∏ i : Fin K, if i ≠ m then (ArithmeticFunction.moebius (r i / a i) : ℝ) /
          (((r i / a i).totient : ℝ) ^ 2) else 1) * (y r / ((r m).totient : ℝ))| ≤
      (8 * (K : ℝ) / (D : ℝ)) * My * TZPS.sqfHarmonic W R := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    let oneC : Fin K → ℕ := fun _ => 1
    let enc : (Fin K → ℕ) → (Fin K → ℕ) × ℕ := fun r => (fun i => if i ≠ m then r i / a i else 1, r m)
    have hmaps : (S_r.filter (fun r => ¬ ∀ i : Fin K, i ≠ m → r i = a i)).image enc ⊆
        ((Fintype.piFinset (fun i : Fin K => if i ≠ m then TZPS.CoordSqf R W else {1})).erase oneC) ×ˢ
          TZPS.CoordSqf R W := by
      intro x hx
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hx
      obtain ⟨hrS, hneq⟩ := mem_filter.mp hr
      obtain ⟨hr_tb, har⟩ := mem_filter.mp hrS
      have hr' := TZPS.mem_SqfTupleBox_iff.mp (mem_filter.mp hr_tb).1
      refine mem_product.mpr ⟨mem_erase.mpr ⟨?_, ?_⟩, (Fintype.mem_piFinset.mp (mem_filter.mp hr_tb).1) m⟩
      · intro heq1
        apply hneq; intro i him
        have h1 := congrFun heq1 i
        dsimp only [enc, oneC] at h1
        simp only [him, ne_eq, not_false_eq_true, ↓reduceIte] at h1
        have hmul := Nat.mul_div_cancel' (har i him)
        rw [h1, mul_one] at hmul; exact hmul.symm
      · rw [Fintype.mem_piFinset]; intro i
        dsimp only [enc]
        by_cases him : i = m
        · subst him; simp
        · rw [ite_eq_left him, ite_eq_left him, TZPS.mem_CoordSqf_iff]
          have hdvd_q : r i / a i ∣ r i := ⟨a i, by rw [mul_comm, Nat.mul_div_cancel' (har i him)]⟩
          exact ⟨Nat.div_pos (Nat.le_of_dvd (by have := (hr' i).1; omega) (har i him)) (ha' i).1,
            (Nat.div_le_self _ _).trans (hr' i).2.1,
            TZPS.squarefree_of_dvd (hr' i).2.2.1 hdvd_q, (hr' i).2.2.2.coprime_dvd_left hdvd_q⟩
    have hinj : Set.InjOn enc ((S_r.filter (fun r => ¬ ∀ i : Fin K, i ≠ m → r i = a i)) : Set (Fin K → ℕ)) := by
      intro r1 hr1 r2 hr2 heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      have har1 := (mem_filter.mp (mem_filter.mp (Finset.mem_coe.mp hr1)).1).2
      have har2 := (mem_filter.mp (mem_filter.mp (Finset.mem_coe.mp hr2)).1).2
      funext i
      by_cases him : i = m
      · subst him; exact h2
      · have hi := congrFun h1 i
        dsimp only [enc] at hi
        simp only [him, ne_eq, not_false_eq_true, ↓reduceIte] at hi
        rw [← Nat.mul_div_cancel' (har1 i him), ← Nat.mul_div_cancel' (har2 i him), hi]
    have hpt : ∀ r ∈ S_r.filter (fun r => ¬ ∀ i : Fin K, i ≠ m → r i = a i),
        |(∏ i : Fin K, if i ≠ m then (ArithmeticFunction.moebius (r i / a i) : ℝ) /
          (((r i / a i).totient : ℝ) ^ 2) else 1) * (y r / ((r m).totient : ℝ))| ≤
        (∏ i : Fin K, (1 : ℝ) / (((enc r).1 i).totient : ℝ) ^ 2) * (My / (((enc r).2).totient : ℝ)) := by
      intro r hr
      have hrS := (mem_filter.mp hr).1
      have hr' := TZPS.mem_SqfTupleBox_iff.mp (mem_filter.mp (mem_filter.mp hrS).1).1
      have har := (mem_filter.mp hrS).2
      rw [abs_mul, Finset.abs_prod, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ ((r m).totient : ℝ) by positivity)]
      have hprod_le : (∏ i : Fin K, |if i ≠ m then (ArithmeticFunction.moebius (r i / a i) : ℝ) /
          (((r i / a i).totient : ℝ) ^ 2) else 1|) ≤
          ∏ i : Fin K, (1 : ℝ) / (((enc r).1 i).totient : ℝ) ^ 2 := by
        refine TZPS.prod_le_prod_nonneg (fun _ _ => abs_nonneg _) (fun i _ => ?_)
        dsimp only [enc]
        by_cases him : i = m
        · subst him; simp
        · simp only [him, ne_eq, not_false_eq_true, ↓reduceIte]
          rw [abs_div, abs_of_nonneg (sq_nonneg (((r i / a i).totient : ℝ)))]
          have hdvd_q : r i / a i ∣ r i := ⟨a i, by rw [mul_comm, Nat.mul_div_cancel' (har i him)]⟩
          have hsq_q := TZPS.squarefree_of_dvd (hr' i).2.2.1 hdvd_q
          have hmu1 : |(ArithmeticFunction.moebius (r i / a i) : ℝ)| = 1 := by
            have hsq := TZPS.moebius_sq_of_squarefree hsq_q
            nlinarith only [sq_abs (ArithmeticFunction.moebius (r i / a i) : ℝ), hsq,
              abs_nonneg (ArithmeticFunction.moebius (r i / a i) : ℝ)]
          rw [hmu1]
      have hy_le : |y r| / ((r m).totient : ℝ) ≤ My / (((enc r).2).totient : ℝ) :=
        div_le_div_of_nonneg_right (hy_bd r) (Nat.cast_nonneg _)
      exact mul_le_mul hprod_le hy_le (div_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
        (Finset.prod_nonneg fun _ _ => by positivity)
    have hone_in : oneC ∈ Fintype.piFinset (fun i : Fin K => if i ≠ m then TZPS.CoordSqf R W else {1}) := by
      rw [Fintype.mem_piFinset]; intro i; dsimp only [oneC]
      by_cases him : i = m
      · subst him; simp
      · rw [ite_eq_left him]
        exact TZPS.mem_CoordSqf_iff.mpr ⟨le_rfl, hR, squarefree_one, Nat.coprime_one_left W⟩
    have hC_sum : (∑ c ∈ (Fintype.piFinset (fun i : Fin K => if i ≠ m then TZPS.CoordSqf R W else {1})).erase oneC,
        ∏ i : Fin K, (1 : ℝ) / ((c i).totient : ℝ) ^ 2) ≤ 8 * (K : ℝ) / (D : ℝ) := by
      have hadd := Finset.add_sum_erase (Fintype.piFinset (fun i : Fin K => if i ≠ m then TZPS.CoordSqf R W else {1}))
        (fun c => ∏ i : Fin K, (1 : ℝ) / ((c i).totient : ℝ) ^ 2) hone_in
      have h1 : (∏ i : Fin K, (1 : ℝ) / ((oneC i).totient : ℝ) ^ 2) = 1 := by simp [oneC]
      rw [h1] at hadd
      have hpi : (∑ c ∈ Fintype.piFinset (fun i : Fin K => if i ≠ m then TZPS.CoordSqf R W else {1}),
          ∏ i : Fin K, (1 : ℝ) / ((c i).totient : ℝ) ^ 2) ≤ (1 + 4 / (D : ℝ)) ^ K := by
        rw [← Finset.prod_univ_sum (t := fun i : Fin K => if i ≠ m then TZPS.CoordSqf R W else {1})
          (f := fun (_ : Fin K) (x : ℕ) => (1 : ℝ) / (x.totient : ℝ) ^ 2)]
        calc _ ≤ ∏ _i : Fin K, (1 + 4 / (D : ℝ)) := by
              refine TZPS.prod_le_prod_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
                (fun i _ => ?_)
              split_ifs
              · exact blk3_coord_inv_tot_sq hD4
              · have : (0 : ℝ) ≤ 4 / (D : ℝ) := by positivity
                simp only [Finset.sum_singleton, Nat.totient_one, Nat.cast_one, one_pow, div_one]
                linarith
          _ = (1 + 4 / (D : ℝ)) ^ K := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hKD' : (K : ℝ) * (4 / (D : ℝ)) ≤ 1 / 2 := by
        have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
        have h8 : (8 * K : ℝ) ≤ (D : ℝ) := by exact_mod_cast hKD
        rw [mul_div_assoc', div_le_div_iff₀ hDpos (by norm_num)]
        linarith
      have hpow := blk3_pow_le (ε := 4 / (D : ℝ)) (by positivity) K hKD'
      have h8 : 2 * (K : ℝ) * (4 / (D : ℝ)) = 8 * (K : ℝ) / (D : ℝ) := by ring
      linarith
    have hS : TZPS.sqfHarmonic W R = ∑ rm ∈ TZPS.CoordSqf R W, (1 : ℝ) / (rm.totient : ℝ) := rfl
    calc (∑ r ∈ S_r.filter (fun r => ¬ ∀ i : Fin K, i ≠ m → r i = a i),
          |(∏ i : Fin K, if i ≠ m then (ArithmeticFunction.moebius (r i / a i) : ℝ) /
            (((r i / a i).totient : ℝ) ^ 2) else 1) * (y r / ((r m).totient : ℝ))|)
        ≤ ∑ r ∈ S_r.filter (fun r => ¬ ∀ i : Fin K, i ≠ m → r i = a i),
          (∏ i : Fin K, (1 : ℝ) / (((enc r).1 i).totient : ℝ) ^ 2) * (My / (((enc r).2).totient : ℝ)) :=
          Finset.sum_le_sum hpt
      _ = ∑ x ∈ (S_r.filter (fun r => ¬ ∀ i : Fin K, i ≠ m → r i = a i)).image enc,
          (∏ i : Fin K, (1 : ℝ) / ((x.1 i).totient : ℝ) ^ 2) * (My / ((x.2).totient : ℝ)) :=
          (Finset.sum_image (f := fun x : (Fin K → ℕ) × ℕ =>
            (∏ i : Fin K, (1 : ℝ) / ((x.1 i).totient : ℝ) ^ 2) * (My / ((x.2).totient : ℝ))) hinj).symm
      _ ≤ ∑ x ∈ ((Fintype.piFinset (fun i : Fin K => if i ≠ m then TZPS.CoordSqf R W else {1})).erase oneC) ×ˢ
            TZPS.CoordSqf R W,
          (∏ i : Fin K, (1 : ℝ) / ((x.1 i).totient : ℝ) ^ 2) * (My / ((x.2).totient : ℝ)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hmaps
          intro x _ _
          exact mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (div_nonneg hMy (Nat.cast_nonneg _))
      _ = (∑ c ∈ (Fintype.piFinset (fun i : Fin K => if i ≠ m then TZPS.CoordSqf R W else {1})).erase oneC,
            ∏ i : Fin K, (1 : ℝ) / ((c i).totient : ℝ) ^ 2) * (My * TZPS.sqfHarmonic W R) := by
          rw [Finset.sum_product, hS, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun rm _ => ?_
          ring
      _ ≤ (8 * (K : ℝ) / (D : ℝ)) * (My * TZPS.sqfHarmonic W R) :=
          mul_le_mul_of_nonneg_right hC_sum (mul_nonneg hMy (Finset.sum_nonneg fun _ _ => by positivity))
      _ = (8 * (K : ℝ) / (D : ℝ)) * My * TZPS.sqfHarmonic W R := by ring
  have hY_bd : |blk3_Ym R W m y a| ≤ My * TZPS.sqfHarmonic W R := by
    unfold blk3_Ym
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [show TZPS.sqfHarmonic W R = ∑ rm ∈ TZPS.CoordSqf R W, (1 : ℝ) / (rm.totient : ℝ) from rfl,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun rm _ => ?_
    rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (rm.totient : ℝ) by positivity), mul_one_div]
    exact div_le_div_of_nonneg_right (hy_bd _) (Nat.cast_nonneg _)
  have hsplit := Finset.sum_filter_add_sum_filter_not S_r (fun r => ∀ i : Fin K, i ≠ m → r i = a i)
    (fun r => (∏ i : Fin K, if i ≠ m then (ArithmeticFunction.moebius (r i / a i) : ℝ) /
      (((r i / a i).totient : ℝ) ^ 2) else 1) * (y r / ((r m).totient : ℝ)))
  rw [← hsplit, hdiag]
  set P := ∏ i : Fin K, ((a i : ℝ) * (TZPS.totient2 (a i) : ℝ) / ((a i).totient : ℝ) ^ 2) with hP
  set Yv := blk3_Ym R W m y a with hYv
  set O := ∑ r ∈ S_r.filter (fun r => ¬ ∀ i : Fin K, i ≠ m → r i = a i),
      (∏ i : Fin K, if i ≠ m then (ArithmeticFunction.moebius (r i / a i) : ℝ) /
        (((r i / a i).totient : ℝ) ^ 2) else 1) * (y r / ((r m).totient : ℝ)) with hO
  have hP1 : |P - 1| ≤ 2 * (K : ℝ) / (D : ℝ) := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  have hkey : P * (Yv + O) - Yv = (P - 1) * Yv + P * O := by ring
  rw [hkey]
  calc |(P - 1) * Yv + P * O| ≤ |(P - 1) * Yv| + |P * O| := abs_add_le _ _
    _ = |P - 1| * |Yv| + P * |O| := by rw [abs_mul, abs_mul, abs_of_nonneg hpref_nn]
    _ ≤ (2 * (K : ℝ) / (D : ℝ)) * (My * TZPS.sqfHarmonic W R) +
          1 * ((8 * (K : ℝ) / (D : ℝ)) * My * TZPS.sqfHarmonic W R) := add_le_add
          (mul_le_mul hP1 hY_bd (abs_nonneg _) (by positivity))
          (mul_le_mul hpref_hi hoff (abs_nonneg _) zero_le_one)
    _ = (10 * (K : ℝ) / (D : ℝ)) * My * TZPS.sqfHarmonic W R := by ring

/-! ### Radii, harmonic sums and numeric bookkeeping -/


end
end Polymath246
