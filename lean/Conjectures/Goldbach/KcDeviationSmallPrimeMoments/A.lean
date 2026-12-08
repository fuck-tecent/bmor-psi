import Mathlib
import Conjectures.Goldbach.KcDeviationSmallPrimeExistence

namespace KcSpmP

open Real Finset Filter Topology
open scoped BigOperators Classical

lemma kw_nonneg (m : ℕ) : 0 ≤ KcSpe.kw m := by
  unfold KcSpe.kw
  split_ifs
  · exact Real.log_natCast_nonneg m
  · exact le_rfl

lemma kRm_mono {H1 H2 : ℕ} (hH : H1 ≤ H2) (n : ℕ) :
    KcSpe.kRm H1 n ≤ KcSpe.kRm H2 n := by
  unfold KcSpe.kRm
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hH)
    fun t _ _ => mul_nonneg (kw_nonneg t) (kw_nonneg (n - t))

lemma kRp_mono {H1 H2 : ℕ} (hH : H1 ≤ H2) (n : ℕ) :
    KcSpe.kRp H1 n ≤ KcSpe.kRp H2 n := by
  unfold KcSpe.kRp
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hH)
    fun t _ _ => mul_nonneg (kw_nonneg t) (kw_nonneg (n + t))

lemma kRm_zero (n : ℕ) : KcSpe.kRm 0 n = 0 := by
  simp [KcSpe.kRm]

lemma kRp_zero (n : ℕ) : KcSpe.kRp 0 n = 0 := by
  simp [KcSpe.kRp]

lemma sum_Ioc_eq_sub_kRm (a0 b0 n : ℕ) (hab : a0 ≤ b0) :
    (∑ t ∈ Finset.Ioc a0 b0, KcSpe.kw t * KcSpe.kw (n - t)) =
      KcSpe.kRm b0 n - KcSpe.kRm a0 n := by
  unfold KcSpe.kRm
  have h1 : ∀ m : ℕ, Finset.Icc 1 m = Finset.Ioc 0 m := fun m => by
    ext t; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [h1 b0, h1 a0]
  have hs := Finset.sum_Ioc_consecutive (f := fun t => KcSpe.kw t * KcSpe.kw (n - t))
    (Nat.zero_le a0) hab
  linarith only [hs]

lemma sum_Ioc_eq_sub_kRp (a0 b0 n : ℕ) (hab : a0 ≤ b0) :
    (∑ t ∈ Finset.Ioc a0 b0, KcSpe.kw t * KcSpe.kw (n + t)) =
      KcSpe.kRp b0 n - KcSpe.kRp a0 n := by
  unfold KcSpe.kRp
  have h1 : ∀ m : ℕ, Finset.Icc 1 m = Finset.Ioc 0 m := fun m => by
    ext t; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [h1 b0, h1 a0]
  have hs := Finset.sum_Ioc_consecutive (f := fun t => KcSpe.kw t * KcSpe.kw (n + t))
    (Nat.zero_le a0) hab
  linarith only [hs]

lemma interval_to_Ioc (h lo hi : ℝ) (lc rc : Bool)
    (h0 : 0 ≤ lo) (h1 : lo ≤ hi) (h2 : hi ≤ h) :
    ∃ a0 b0 : ℕ, b0 ≤ Nat.floor h ∧
      ((Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ =>
        (if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
        (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi))) = Finset.Ioc a0 b0 ∧
      (a0 ≤ b0 → |(hi - lo) - ((b0 : ℝ) - (a0 : ℝ))| ≤ 1) ∧
      (b0 < a0 → hi - lo ≤ 1) := by
  let a0 : ℕ := if lc = true then Nat.ceil lo - 1 else Nat.floor lo
  let b0 : ℕ := if rc = true then Nat.floor hi else Nat.ceil hi - 1
  have ha0_iff : ∀ t : ℕ, 1 ≤ t → ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ↔ a0 < t) := by
    intro t ht
    cases lc with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, a0]
      exact (Nat.floor_lt h0).symm
    | true =>
      simp only [↓reduceIte, a0]
      by_cases hlo0 : lo = 0
      · subst hlo0
        simp only [Nat.ceil_zero, Nat.zero_sub]
        constructor
        · intro _; omega
        · intro _; positivity
      · have hlo_pos : 0 < lo := lt_of_le_of_ne h0 (Ne.symm hlo0)
        have hcp : 1 ≤ Nat.ceil lo := Nat.ceil_pos.mpr hlo_pos
        rw [← Nat.ceil_le]
        omega
  have hb0_iff : ∀ t : ℕ, 1 ≤ t → ((if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi) ↔ t ≤ b0) := by
    intro t ht
    cases rc with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, b0]
      by_cases hhi0 : hi = 0
      · subst hhi0
        simp only [Nat.ceil_zero, Nat.zero_sub]
        constructor
        · intro hlt; have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
          linarith only [hlt, this]
        · intro hle; omega
      · have hhi_pos : 0 < hi := lt_of_le_of_ne (h0.trans h1) (Ne.symm hhi0)
        have hcp : 1 ≤ Nat.ceil hi := Nat.ceil_pos.mpr hhi_pos
        rw [← Nat.lt_ceil]
        omega
    | true =>
      simp only [↓reduceIte, b0]
      exact (Nat.le_floor_iff (h0.trans h1)).symm
  have hb0_le : b0 ≤ Nat.floor h := by
    cases rc with
    | true => simp only [↓reduceIte, b0]; exact Nat.floor_mono h2
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, b0]
      by_cases hhi0 : hi = 0
      · subst hhi0; simp
      · have hhi_pos : 0 < hi := lt_of_le_of_ne (h0.trans h1) (Ne.symm hhi0)
        have hcp : 1 ≤ Nat.ceil hi := Nat.ceil_pos.mpr hhi_pos
        have hlt : ((Nat.ceil hi - 1 : ℕ) : ℝ) < hi := by
          rw [Nat.cast_sub hcp, Nat.cast_one]
          linarith only [Nat.ceil_lt_add_one (h0.trans h1)]
        exact Nat.le_floor (hlt.le.trans h2)
  have ha0_bounds : lo - 1 ≤ (a0 : ℝ) ∧ (a0 : ℝ) ≤ lo := by
    cases lc with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, a0]
      exact ⟨(Nat.sub_one_lt_floor lo).le, Nat.floor_le h0⟩
    | true =>
      simp only [↓reduceIte, a0]
      by_cases hlo0 : lo = 0
      · subst hlo0; simp
      · have hlo_pos : 0 < lo := lt_of_le_of_ne h0 (Ne.symm hlo0)
        have hcp : 1 ≤ Nat.ceil lo := Nat.ceil_pos.mpr hlo_pos
        rw [Nat.cast_sub hcp, Nat.cast_one]
        exact ⟨by linarith only [Nat.le_ceil lo], by linarith only [Nat.ceil_lt_add_one h0]⟩
  have hb0_bounds : hi - 1 ≤ (b0 : ℝ) ∧ (b0 : ℝ) ≤ hi := by
    cases rc with
    | true =>
      simp only [↓reduceIte, b0]
      exact ⟨(Nat.sub_one_lt_floor hi).le, Nat.floor_le (h0.trans h1)⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, b0]
      by_cases hhi0 : hi = 0
      · subst hhi0; simp
      · have hhi_pos : 0 < hi := lt_of_le_of_ne (h0.trans h1) (Ne.symm hhi0)
        have hcp : 1 ≤ Nat.ceil hi := Nat.ceil_pos.mpr hhi_pos
        rw [Nat.cast_sub hcp, Nat.cast_one]
        exact ⟨by linarith only [Nat.le_ceil hi], by linarith only [Nat.ceil_lt_add_one (h0.trans h1)]⟩
  refine ⟨a0, b0, hb0_le, ?_, ?_, ?_⟩
  · ext t
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨ht1, _⟩, hlc, hrc⟩
      exact ⟨(ha0_iff t ht1).mp hlc, (hb0_iff t ht1).mp hrc⟩
    · rintro ⟨ha, hb⟩
      have ht1 : 1 ≤ t := by omega
      exact ⟨⟨ht1, le_trans hb hb0_le⟩, (ha0_iff t ht1).mpr ha, (hb0_iff t ht1).mpr hb⟩
  · intro _
    rw [abs_le]
    constructor <;> linarith only [ha0_bounds.1, ha0_bounds.2, hb0_bounds.1, hb0_bounds.2]
  · intro hlt
    have hR : (b0 : ℝ) + 1 ≤ (a0 : ℝ) := by exact_mod_cast hlt
    linarith only [hR, ha0_bounds.2, hb0_bounds.1]

lemma exists_grid_bracket (f : ℕ → ℕ) (K x : ℕ) (hK : 1 ≤ K)
    (hmono : ∀ j, j < K → f j ≤ f (j + 1)) (hlo : f 0 ≤ x) (hhi : x ≤ f K) :
    ∃ j < K, f j ≤ x ∧ x ≤ f (j + 1) := by
  induction K with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      exact ⟨0, Nat.zero_lt_one, hlo, hhi⟩
    · by_cases hle : x ≤ f m
      · obtain ⟨j, hj, h1, h2⟩ := ih (by omega) (fun j hj => hmono j (by omega)) hle
        exact ⟨j, by omega, h1, h2⟩
      · exact ⟨m, Nat.lt_succ_self m, by omega, hhi⟩

lemma grid_step_le (D K j : ℕ) (hK : 0 < K) :
    ((j + 1) * D / K) - (j * D / K) ≤ D / K + 1 := by
  have h1 : (j + 1) * D = j * D + D := by ring
  rw [h1]
  have ha := Nat.div_add_mod (j * D) K
  have hb := Nat.div_add_mod D K
  have hma := Nat.mod_lt (j * D) hK
  have hmb := Nat.mod_lt D hK
  have hlt : j * D + D < K * (j * D / K + D / K + 2) := by nlinarith
  have hle : (j * D + D) / K < j * D / K + D / K + 2 :=
    (Nat.div_lt_iff_lt_mul hK).mpr (by linarith)
  exact Nat.sub_le_iff_le_add.mpr (by omega)

lemma ap_mult_count (N d q : ℕ) (a : ℤ) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (hcop : Nat.Coprime d q) (hdq_le : d * q ≤ N + 1) :
    (((Finset.Icc (N + 1) (2 * N + 1)).filter (fun n : ℕ => (d : ℤ) ∣ (n : ℤ) - a ∧ q ∣ n)).card : ℝ) ≤
      2 * ((N : ℝ) + 1) / ((d : ℝ) * (q : ℝ)) := by
  set S := (Finset.Icc (N + 1) (2 * N + 1)).filter (fun n : ℕ => (d : ℤ) ∣ (n : ℤ) - a ∧ q ∣ n) with hS
  have hdq_pos : 0 < d * q := Nat.mul_pos (by omega) (by omega)
  by_cases hne : S.Nonempty
  · let n0 := S.min' hne
    have hn0_mem : n0 ∈ S := S.min'_mem hne
    rcases Finset.mem_filter.mp hn0_mem with ⟨hn0_I, hn0_d, hn0_q⟩
    have hn0_lo : N + 1 ≤ n0 := (Finset.mem_Icc.mp hn0_I).1
    have hsub : S ⊆ (Finset.range (N / (d * q) + 1)).image (fun k => n0 + k * (d * q)) := by
      intro n hn
      have hn0_le : n0 ≤ n := S.min'_le n hn
      rcases Finset.mem_filter.mp hn with ⟨hn_I, hn_d, hn_q⟩
      have hn_hi : n ≤ 2 * N + 1 := (Finset.mem_Icc.mp hn_I).2
      have hd_subZ : (d : ℤ) ∣ ((n : ℤ) - (n0 : ℤ)) := by
        have h := dvd_sub hn_d hn0_d
        rwa [show ((n : ℤ) - a) - ((n0 : ℤ) - a) = (n : ℤ) - (n0 : ℤ) by ring] at h
      have hd_subN : d ∣ n - n0 := by
        have hcast : ((n - n0 : ℕ) : ℤ) = (n : ℤ) - (n0 : ℤ) := Nat.cast_sub hn0_le
        rw [← hcast] at hd_subZ
        exact Int.ofNat_dvd.mp hd_subZ
      have hq_subN : q ∣ n - n0 := Nat.dvd_sub hn_q hn0_q
      have hdq_dvd : d * q ∣ n - n0 := hcop.mul_dvd_of_dvd_of_dvd hd_subN hq_subN
      rcases hdq_dvd with ⟨k, hk⟩
      rw [mul_comm] at hk
      have hk_le : k ≤ N / (d * q) := by
        rw [Nat.le_div_iff_mul_le hdq_pos]
        omega
      refine Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), ?_⟩
      omega
    have hcard : S.card ≤ N / (d * q) + 1 := by
      calc S.card ≤ ((Finset.range (N / (d * q) + 1)).image (fun k => n0 + k * (d * q))).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.range (N / (d * q) + 1)).card := Finset.card_image_le
        _ = N / (d * q) + 1 := Finset.card_range _
    have hcardR : (S.card : ℝ) ≤ ((N : ℝ) + 1) / ((d : ℝ) * (q : ℝ)) + 1 := by
      have h1 : (S.card : ℝ) ≤ ((N / (d * q) : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
      have h2 : ((N / (d * q) : ℕ) : ℝ) ≤ ((N : ℝ) + 1) / ((d : ℝ) * (q : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have h3 : (N / (d * q)) * (d * q) ≤ N := Nat.div_mul_le_self N (d * q)
        have h4 : ((N / (d * q) : ℕ) : ℝ) * ((d : ℝ) * (q : ℝ)) ≤ (N : ℝ) := by exact_mod_cast h3
        linarith only [h4]
      linarith only [h1, h2]
    have h1_le : (1 : ℝ) ≤ ((N : ℝ) + 1) / ((d : ℝ) * (q : ℝ)) := by
      rw [one_le_div (by positivity)]
      exact_mod_cast hdq_le
    have h2eq : 2 * ((N : ℝ) + 1) / ((d : ℝ) * (q : ℝ)) =
        ((N : ℝ) + 1) / ((d : ℝ) * (q : ℝ)) + ((N : ℝ) + 1) / ((d : ℝ) * (q : ℝ)) := by ring
    linarith only [hcardR, h1_le, h2eq]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    positivity

lemma ap_avg_subset (N d P : ℕ) (a : ℤ) (s : Finset ℕ)
    (hd : 1 ≤ d) (hs : ∀ p ∈ s, Nat.Prime p ∧ ¬ (p ∣ d))
    (hm_le : GoldbachDensity.modulusOf s ≤ P) (hdP : d * P ≤ N + 1) :
    ∑ n ∈ (Finset.Icc (N + 1) (2 * N + 1)).filter (fun n : ℕ => Even n ∧ (d : ℤ) ∣ (n : ℤ) - a),
        ∏ p ∈ s, |GoldbachDensity.localTerm n p| ≤
      2 * ((N : ℝ) + 1) / (d : ℝ) *
        ∏ p ∈ s, (1 / ((p : ℝ) - 1) / (p : ℝ) + 1 / ((p : ℝ) - 1) ^ 2) := by
  let NS := (Finset.Icc (N + 1) (2 * N + 1)).filter (fun n : ℕ => Even n ∧ (d : ℤ) ∣ (n : ℤ) - a)
  let af : ℕ → ℝ := fun p => 1 / ((p : ℝ) - 1) ^ 2
  let bf : ℕ → ℝ := fun p => 1 / ((p : ℝ) - 1)
  have hbf_nn : ∀ p ∈ s, 0 ≤ bf p := fun p hp => by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hs p hp).1.two_le
    dsimp [bf]; apply div_nonneg zero_le_one; linarith only [this]
  have haf_nn : ∀ p, 0 ≤ af p := fun p => by dsimp [af]; positivity
  have hstep1 : ∀ n ∈ NS, ∏ p ∈ s, |GoldbachDensity.localTerm n p| ≤
      ∑ t ∈ s.powerset, (∏ p ∈ t, (if p ∣ n then bf p else 0)) * ∏ p ∈ s \ t, af p := by
    intro n _
    rw [← Finset.prod_add]
    apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
    intro p hp
    rw [add_comm]
    have hlt := KcSpe.singular_abs_local_le n p (hs p hp).1.two_le
    split_ifs at hlt ⊢ <;> simpa [af, bf] using hlt
  refine (Finset.sum_le_sum hstep1).trans ?_
  rw [Finset.sum_comm]
  have hstep2 : ∀ t ∈ s.powerset,
      ∑ n ∈ NS, (∏ p ∈ t, (if p ∣ n then bf p else 0)) * ∏ p ∈ s \ t, af p ≤
        (2 * ((N : ℝ) + 1) / (d : ℝ)) * ((∏ p ∈ t, (bf p / (p : ℝ))) * ∏ p ∈ s \ t, af p) := by
    intro t ht
    have hts : t ⊆ s := Finset.mem_powerset.mp ht
    have hA : 0 ≤ ∏ p ∈ s \ t, af p := Finset.prod_nonneg fun p _ => haf_nn p
    have hB : 0 ≤ ∏ p ∈ t, bf p := Finset.prod_nonneg fun p hp => hbf_nn p (hts hp)
    simp only [Finset.prod_ite_zero]
    rw [← Finset.sum_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    let q : ℕ := ∏ p ∈ t, p
    have hq1 : 1 ≤ q := by
      apply Nat.one_le_iff_ne_zero.mpr
      dsimp [q]
      exact Finset.prod_ne_zero_iff.mpr fun p hp => (hs p (hts hp)).1.ne_zero
    have hq_le_P : q ≤ P := by
      have h1 : q ≤ GoldbachDensity.modulusOf s :=
        Finset.prod_le_prod_of_subset_of_one_le hts fun p hp _ => (hs p hp).1.one_le
      exact h1.trans hm_le
    have hcop_dq : Nat.Coprime d q := by
      dsimp [q]
      refine Nat.Coprime.prod_right fun p hp => ?_
      exact ((hs p (hts hp)).1.coprime_iff_not_dvd.mpr (hs p (hts hp)).2).symm
    have hdq_le : d * q ≤ N + 1 := (Nat.mul_le_mul_left d hq_le_P).trans hdP
    have hsub_cnt : NS.filter (fun n => ∀ p ∈ t, p ∣ n) ⊆
        (Finset.Icc (N + 1) (2 * N + 1)).filter (fun n => (d : ℤ) ∣ (n : ℤ) - a ∧ q ∣ n) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnNS, hdvd⟩
      rcases Finset.mem_filter.mp hnNS with ⟨hnI, _, hnd⟩
      exact Finset.mem_filter.mpr ⟨hnI, hnd, Finset.prod_primes_dvd n (fun p hp => (hs p (hts hp)).1.prime) hdvd⟩
    have hc2 : ((NS.filter (fun n => ∀ p ∈ t, p ∣ n)).card : ℝ) ≤
        2 * ((N : ℝ) + 1) / ((d : ℝ) * (q : ℝ)) :=
      (Nat.cast_le.mpr (Finset.card_le_card hsub_cnt)).trans (ap_mult_count N d q a hd hq1 hcop_dq hdq_le)
    have hq_cast : (q : ℝ) = ∏ p ∈ t, (p : ℝ) := by dsimp [q]; rw [Nat.cast_prod]
    rw [hq_cast] at hc2
    have hprod_div : (∏ p ∈ t, (bf p / (p : ℝ))) = (∏ p ∈ t, bf p) / ∏ p ∈ t, (p : ℝ) :=
      Finset.prod_div_distrib _ _
    have hq_pos : (0 : ℝ) < ∏ p ∈ t, (p : ℝ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast (hs p (hts hp)).1.pos
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    calc
      ((NS.filter (fun n => ∀ p ∈ t, p ∣ n)).card : ℝ) * (∏ p ∈ t, bf p) * ∏ p ∈ s \ t, af p
          ≤ (2 * ((N : ℝ) + 1) / ((d : ℝ) * ∏ p ∈ t, (p : ℝ))) * (∏ p ∈ t, bf p) * ∏ p ∈ s \ t, af p :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc2 hB) hA
      _ = (2 * ((N : ℝ) + 1) / (d : ℝ)) * (((∏ p ∈ t, bf p) / ∏ p ∈ t, (p : ℝ)) * ∏ p ∈ s \ t, af p) := by
            field_simp [hd_pos.ne', hq_pos.ne']
      _ = (2 * ((N : ℝ) + 1) / (d : ℝ)) * ((∏ p ∈ t, (bf p / (p : ℝ))) * ∏ p ∈ s \ t, af p) := by
            rw [hprod_div]
  refine (Finset.sum_le_sum hstep2).trans ?_
  rw [← Finset.mul_sum, ← Finset.prod_add]

lemma prod_one_add_abs_local_le (n : ℕ) (S0 : Finset ℕ)
    (hn : 0 < n) (he : Even n) (hS0_pr : ∀ p ∈ S0, Nat.Prime p) :
    (∏ p ∈ S0, (1 + |GoldbachDensity.localTerm n p|)) ≤ 6 * KcSq.kS n := by
  have h2_val : 1 + |GoldbachDensity.localTerm n 2| = 2 := by
    have h2n : 2 ∣ n := he.two_dvd
    simp [GoldbachDensity.localTerm, h2n]; norm_num
  let Sodd := S0.filter (fun p => 2 < p)
  have hS0_split : (∏ p ∈ S0, (1 + |GoldbachDensity.localTerm n p|)) ≤
      2 * ∏ p ∈ Sodd, (1 + |GoldbachDensity.localTerm n p|) := by
    by_cases h2 : 2 ∈ S0
    · have heq : S0 = insert 2 Sodd := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_filter, Sodd]
        constructor
        · intro hp
          have hp2 := (hS0_pr p hp).two_le
          by_cases heq2 : p = 2
          · exact Or.inl heq2
          · exact Or.inr ⟨hp, by omega⟩
        · rintro (rfl | ⟨hp, _⟩); exact h2; exact hp
      have h2n : 2 ∉ Sodd := by simp [Sodd]
      rw [heq, Finset.prod_insert h2n, h2_val]
    · have heq : S0 = Sodd := by
        ext p
        simp only [Finset.mem_filter, Sodd]
        constructor
        · intro hp
          have hp2 := (hS0_pr p hp).two_le
          have hne : p ≠ 2 := fun h => h2 (h ▸ hp)
          exact ⟨hp, by omega⟩
        · exact fun h => h.1
      rw [heq]
      have hnn : 0 ≤ ∏ p ∈ Sodd, (1 + |GoldbachDensity.localTerm n p|) :=
        Finset.prod_nonneg fun _ _ => by positivity
      linarith only [hnn]
  -- Split Sodd into p | n and p ∤ n
  let Sdiv := Sodd.filter (fun p => p ∣ n)
  let Sndiv := Sodd.filter (fun p => ¬ p ∣ n)
  have hSodd_eq : (∏ p ∈ Sodd, (1 + |GoldbachDensity.localTerm n p|)) =
      (∏ p ∈ Sdiv, (1 + |GoldbachDensity.localTerm n p|)) *
      (∏ p ∈ Sndiv, (1 + |GoldbachDensity.localTerm n p|)) := by
    exact (Finset.prod_filter_mul_prod_filter_not Sodd (fun p => p ∣ n) _).symm
  have hSdiv_le : (∏ p ∈ Sdiv, (1 + |GoldbachDensity.localTerm n p|)) ≤
      ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    have hsub : Sdiv ⊆ n.primeFactors.filter (fun p => 2 < p) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpodd, hpd⟩
      rcases Finset.mem_filter.mp hpodd with ⟨hpS0, hp2⟩
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hS0_pr p hpS0, hpd, hn.ne'⟩, hp2⟩
    have hterm_le : ∀ p ∈ Sdiv, 1 + |GoldbachDensity.localTerm n p| ≤ ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpodd, hpd⟩
      have hp2 : 2 < p := (Finset.mem_filter.mp hpodd).2
      have hp2R : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
      simp only [GoldbachDensity.localTerm, hpd, ↓reduceIte]
      rw [abs_of_nonneg (div_nonneg zero_le_one (by linarith only [hp2R])),
        le_div_iff₀ (by linarith only [hp2R])]
      have h1 : (1 + 1 / ((p : ℝ) - 1)) * ((p : ℝ) - 2) =
          ((p : ℝ) * ((p : ℝ) - 2)) / ((p : ℝ) - 1) := by
        field_simp [show (p : ℝ) - 1 ≠ 0 by linarith only [hp2R]]; ring
      rw [h1, div_le_iff₀ (by linarith only [hp2R])]
      nlinarith only [hp2R]
    calc
      (∏ p ∈ Sdiv, (1 + |GoldbachDensity.localTerm n p|))
          ≤ ∏ p ∈ Sdiv, ((p : ℝ) - 1) / ((p : ℝ) - 2) :=
            Finset.prod_le_prod₀ (fun _ _ => by positivity) hterm_le
      _ ≤ ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
            rw [← Finset.prod_sdiff hsub]
            exact le_mul_of_one_le_left
              (Finset.prod_nonneg fun p hp => by
                have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp (hsub hp)).2
                apply div_nonneg <;> linarith only [hp2])
              (KcSpe.singular_ratio_ge_one _ fun p hp =>
                (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2)
  have hSndiv_le : (∏ p ∈ Sndiv, (1 + |GoldbachDensity.localTerm n p|)) ≤ 3 := by
    have h1 : (∏ p ∈ Sndiv, (1 + |GoldbachDensity.localTerm n p|)) ≤
        ∏ p ∈ Sndiv, (1 + 1 / ((p : ℝ) - 1) ^ 2) := by
      apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨_, hpnd⟩
      simp only [GoldbachDensity.localTerm, hpnd, ↓reduceIte, abs_div, abs_neg, abs_one,
        abs_of_nonneg (sq_nonneg ((p : ℝ) - 1))]
      exact le_rfl
    have h2 : (∏ p ∈ Sndiv, (1 + 1 / ((p : ℝ) - 1) ^ 2)) ≤
        Real.exp (∑ p ∈ Sndiv, 1 / ((p : ℝ) - 1) ^ 2) :=
      KcSpe.singular_prod_le_exp Sndiv _ fun _ _ => by positivity
    have hsum1 : ∑ p ∈ Sndiv, 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by
      let M := Sndiv.sup id + 1
      have hsubM : Sndiv ⊆ Finset.Icc 3 M := by
        intro p hp
        have hp2 : 2 < p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have hle : p ≤ Sndiv.sup id := Finset.le_sup (f := id) hp
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have htel : ∀ k : ℕ, ∑ m ∈ Finset.Icc 3 (k + 2), (1 : ℝ) / ((m : ℝ) - 1) ^ 2 ≤ 1 := by
        intro k
        have htele : ∑ m ∈ Finset.Icc 3 (k + 2), (1 : ℝ) / (((m : ℝ) - 2) * ((m : ℝ) - 1)) =
            1 - 1 / ((k : ℝ) + 1) := by
          induction k with
          | zero => simp
          | succ r ih =>
            rw [show r + 1 + 2 = (r + 2) + 1 by omega, Finset.sum_Icc_succ_top (by omega), ih]
            push_cast
            have ha : ((r : ℝ) + 2 + 1 - 2) = (r : ℝ) + 1 := by ring
            have hb : ((r : ℝ) + 2 + 1 - 1) = (r : ℝ) + 2 := by ring
            rw [ha, hb]
            have h1 : (r : ℝ) + 1 ≠ 0 := by positivity
            have h2 : (r : ℝ) + 2 ≠ 0 := by positivity
            field_simp [h1, h2]; ring
        have hterm : ∀ m ∈ Finset.Icc 3 (k + 2),
            (1 : ℝ) / ((m : ℝ) - 1) ^ 2 ≤ 1 / (((m : ℝ) - 2) * ((m : ℝ) - 1)) := by
          intro m hm
          have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
          apply one_div_le_one_div_of_le (by nlinarith only [hm3]) (by nlinarith only [hm3])
        have hle := (Finset.sum_le_sum hterm).trans htele.le
        have : 0 ≤ 1 / ((k : ℝ) + 1) := by positivity
        linarith only [hle, this]
      have hsub2 : Finset.Icc 3 M ⊆ Finset.Icc 3 (M + 2) := Finset.Icc_subset_Icc_right (by omega)
      exact (Finset.sum_le_sum_of_subset_of_nonneg (hsubM.trans hsub2) fun _ _ _ => by positivity).trans (htel M)
    have hexp1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    exact h1.trans (h2.trans ((Real.exp_le_exp.mpr hsum1).trans hexp1))
  have h2C2 : 1 ≤ 2 * KcSq.kC2 := KcSpe.singular_two_kC2
  have hrat_nn : 0 ≤ ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) :=
    Finset.prod_nonneg fun p hp => by
      have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
      apply div_nonneg <;> linarith only [hp2]
  have hSodd_le : (∏ p ∈ Sodd, (1 + |GoldbachDensity.localTerm n p|)) ≤
      3 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    rw [hSodd_eq]
    have hmul := mul_le_mul hSdiv_le hSndiv_le (Finset.prod_nonneg fun _ _ => by positivity) hrat_nn
    linarith only [hmul]
  have hprod_le_S : (∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤ KcSq.kS n := by
    unfold KcSq.kS
    exact le_mul_of_one_le_left hrat_nn h2C2
  linarith only [hS0_split, hSodd_le, hprod_le_S]

lemma finite_singular_S0_eq (n : ℕ) (S0 : Finset ℕ) (hn : 0 < n) (he : Even n)
    (h2 : 2 ∈ S0) (hpr : ∀ p ∈ S0, Nat.Prime p) :
    (∏ p ∈ S0, (1 + GoldbachDensity.localTerm n p)) =
      2 * (∏ p ∈ S0.filter (fun p => 2 < p), (1 - 1 / ((p : ℝ) - 1) ^ 2)) *
        (∏ p ∈ (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => p ∈ S0),
          ((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
  let Sodd := S0.filter (fun p => 2 < p)
  have hS0_eq : S0 = insert 2 Sodd := by
    ext p
    simp only [Finset.mem_insert, Finset.mem_filter, Sodd]
    constructor
    · intro hp
      have hp2 := (hpr p hp).two_le
      by_cases h : p = 2; exact Or.inl h; exact Or.inr ⟨hp, by omega⟩
    · rintro (rfl | ⟨hp, _⟩); exact h2; exact hp
  have h2n : 2 ∉ Sodd := by simp [Sodd]
  conv_lhs => rw [hS0_eq, Finset.prod_insert h2n]
  have h2v : 1 + GoldbachDensity.localTerm n 2 = 2 := by
    have h2d : 2 ∣ n := he.two_dvd
    simp [GoldbachDensity.localTerm, h2d]; norm_num
  rw [h2v]
  have hfac : ∀ p ∈ Sodd, 1 + GoldbachDensity.localTerm n p =
      (1 - 1 / ((p : ℝ) - 1) ^ 2) * (if p ∣ n then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) := by
    intro p hp
    have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
    unfold GoldbachDensity.localTerm
    split_ifs with hpd
    · field_simp [show (p : ℝ) - 1 ≠ 0 by linarith only [hp2], show (p : ℝ) - 2 ≠ 0 by linarith only [hp2]]; ring
    · ring
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, ← Finset.prod_filter]
  have hfilt_eq : Sodd.filter (fun p => p ∣ n) = (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => p ∈ S0) := by
    ext p
    simp only [Finset.mem_filter, Sodd, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hpS0, hp2⟩, hpd⟩; exact ⟨⟨⟨hpr p hpS0, hpd, hn.ne'⟩, hp2⟩, hpS0⟩
    · rintro ⟨⟨⟨_, hpd, _⟩, hp2⟩, hpS0⟩; exact ⟨⟨hpS0, hp2⟩, hpd⟩
  rw [hfilt_eq, mul_assoc]

lemma trunc_diff_ap_le (n P : ℕ) (S0 : Finset ℕ) (hn : 0 < n) (he : Even n)
    (hS0_sub : S0 ⊆ GoldbachDensity.primesThrough P)
    (hS0_mod : ∀ s ⊆ S0, GoldbachDensity.modulusOf s ≤ P) :
    |GoldbachDensity.truncatedSingular n P - ∏ p ∈ S0, (1 + GoldbachDensity.localTerm n p)| ≤
      6 * KcSq.kS n *
        ∑ s2 ∈ ((GoldbachDensity.primesThrough P \ S0).powerset).filter
          (fun s2 => s2.Nonempty ∧ GoldbachDensity.modulusOf s2 ≤ P),
          ∏ p ∈ s2, |GoldbachDensity.localTerm n p| := by
  let SP := GoldbachDensity.primesThrough P
  let GoodS := (SP.powerset \ S0.powerset).filter (fun s => GoldbachDensity.modulusOf s ≤ P)
  have hdiff : GoldbachDensity.truncatedSingular n P - ∏ p ∈ S0, (1 + GoldbachDensity.localTerm n p) =
      ∑ s ∈ GoodS, GoldbachDensity.localProduct n s := by
    rw [Finset.prod_one_add]
    unfold GoldbachDensity.truncatedSingular
    rw [← Finset.sum_sdiff (Finset.powerset_mono.mpr hS0_sub)]
    have hin : ∀ s ∈ S0.powerset,
        (if GoldbachDensity.modulusOf s ≤ P then GoldbachDensity.localProduct n s else 0) =
          ∏ p ∈ s, GoldbachDensity.localTerm n p := by
      intro s hs
      have hm := hS0_mod s (Finset.mem_powerset.mp hs)
      simp only [hm, ↓reduceIte]; rfl
    rw [Finset.sum_congr rfl hin, add_sub_cancel_right, Finset.sum_filter]
  rw [hdiff]
  have habs : |∑ s ∈ GoodS, GoldbachDensity.localProduct n s| ≤
      ∑ s ∈ GoodS, ∏ p ∈ s, |GoldbachDensity.localTerm n p| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
    unfold GoldbachDensity.localProduct; rw [Finset.abs_prod]
  let S2 := ((SP \ S0).powerset).filter (fun s2 => s2.Nonempty ∧ GoldbachDensity.modulusOf s2 ≤ P)
  have hmap : ∑ s ∈ GoodS, ∏ p ∈ s, |GoldbachDensity.localTerm n p| ≤
      ∑ p12 ∈ S0.powerset ×ˢ S2,
        (∏ p ∈ p12.1, |GoldbachDensity.localTerm n p|) * (∏ p ∈ p12.2, |GoldbachDensity.localTerm n p|) := by
    let φ : Finset ℕ → Finset ℕ × Finset ℕ := fun s => (s ∩ S0, s \ S0)
    have hiu : ∀ s : Finset ℕ, (s ∩ S0) ∪ (s \ S0) = s := fun s => by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hφ_inj : Set.InjOn φ (GoodS : Set (Finset ℕ)) := by
      intro s1 _ s2 _ h12
      have h1 : s1 ∩ S0 = s2 ∩ S0 := congrArg Prod.fst h12
      have h2 : s1 \ S0 = s2 \ S0 := congrArg Prod.snd h12
      calc s1 = (s1 ∩ S0) ∪ (s1 \ S0) := (hiu s1).symm
        _ = (s2 ∩ S0) ∪ (s2 \ S0) := by rw [h1, h2]
        _ = s2 := hiu s2
    have hφ_sub : GoodS.image φ ⊆ S0.powerset ×ˢ S2 := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
      rcases Finset.mem_filter.mp hs with ⟨hs_sd, hs_mod⟩
      rcases Finset.mem_sdiff.mp hs_sd with ⟨hs_SP, hs_nS0⟩
      have hsSP : s ⊆ SP := Finset.mem_powerset.mp hs_SP
      refine Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hsSP Subset.rfl), ?_, ?_⟩⟩
      · by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
        exact hs_nS0 (Finset.mem_powerset.mpr hemp)
      · exact (Finset.prod_le_prod_of_subset_of_one_le Finset.sdiff_subset fun p hp _ =>
          (Finset.mem_filter.mp (hsSP hp)).2.one_le).trans hs_mod
    have hprod_eq : ∀ s ∈ GoodS, ∏ p ∈ s, |GoldbachDensity.localTerm n p| =
        (∏ p ∈ (φ s).1, |GoldbachDensity.localTerm n p|) * (∏ p ∈ (φ s).2, |GoldbachDensity.localTerm n p|) := by
      intro s _
      dsimp [φ]
      rw [← Finset.prod_union disjoint_inf_sdiff, hiu s]
    calc
      ∑ s ∈ GoodS, ∏ p ∈ s, |GoldbachDensity.localTerm n p|
          = ∑ s ∈ GoodS, ((∏ p ∈ (φ s).1, |GoldbachDensity.localTerm n p|) *
              (∏ p ∈ (φ s).2, |GoldbachDensity.localTerm n p|)) := Finset.sum_congr rfl hprod_eq
      _ = ∑ p12 ∈ GoodS.image φ, ((∏ p ∈ p12.1, |GoldbachDensity.localTerm n p|) *
              (∏ p ∈ p12.2, |GoldbachDensity.localTerm n p|)) :=
            (Finset.sum_image (f := fun p12 : Finset ℕ × Finset ℕ =>
              (∏ p ∈ p12.1, |GoldbachDensity.localTerm n p|) * (∏ p ∈ p12.2, |GoldbachDensity.localTerm n p|))
              hφ_inj).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hφ_sub fun _ _ _ =>
              mul_nonneg (Finset.prod_nonneg fun _ _ => abs_nonneg _) (Finset.prod_nonneg fun _ _ => abs_nonneg _)
  have hprod_sum : (∑ p12 ∈ S0.powerset ×ˢ S2,
        (∏ p ∈ p12.1, |GoldbachDensity.localTerm n p|) * (∏ p ∈ p12.2, |GoldbachDensity.localTerm n p|)) =
      (∏ p ∈ S0, (1 + |GoldbachDensity.localTerm n p|)) *
        ∑ s2 ∈ S2, ∏ p ∈ s2, |GoldbachDensity.localTerm n p| := by
    rw [Finset.sum_product]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, ← Finset.prod_one_add]
  have hS0_pr : ∀ p ∈ S0, Nat.Prime p := fun p hp => (Finset.mem_filter.mp (hS0_sub hp)).2
  have hS0_le6 : (∏ p ∈ S0, (1 + |GoldbachDensity.localTerm n p|)) ≤ 6 * KcSq.kS n :=
    prod_one_add_abs_local_le n S0 hn he hS0_pr
  have hS2_nn : 0 ≤ ∑ s2 ∈ S2, ∏ p ∈ s2, |GoldbachDensity.localTerm n p| :=
    Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => abs_nonneg _
  exact habs.trans (hmap.trans (hprod_sum.le.trans (mul_le_mul_of_nonneg_right hS0_le6 hS2_nn)))

lemma minor_pointwise_B (B : ℕ) (hB : 1 ≤ B) :
    ∃ H0 : ℕ, ∀ H : ℕ, H0 ≤ H → ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
      let P : ℕ := (Nat.log 2 (H + 2)) ^ (2 * B + 16)
      (∀ q ∈ Finset.Icc 1 P, ∀ a ∈ Finset.range (q + 1), Nat.Coprime a q →
        (P : ℝ) / ((q : ℝ) * (H : ℝ)) < |α - (a : ℝ) / (q : ℝ)|) →
      ‖KcSpe.kA H α‖ ≤ (H : ℝ) / (Real.log (H : ℝ)) ^ B := by
  obtain ⟨N, hN⟩ := Conjectures.Goldbach.VinogradovPolylogMinorSaving (B : ℝ) (by exact_mod_cast (show 0 < B by omega))
  refine ⟨max N 3, fun H hH α h0 h1 hα => ?_⟩
  have hc : ⌈(B : ℝ)⌉₊ = B := Nat.ceil_natCast B
  rw [hc] at hN
  have hmem := hN H (le_trans (le_max_left _ _) hH) α ⟨h0, h1⟩ ?_
  · have h2 := hmem.2
    have hS : (∑ k ∈ Finset.range (H + 1), ((if Nat.Prime k then Real.log (k : ℝ) else 0 : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * ((k : ℝ) * α) : ℝ) : ℂ) * Complex.I)) = KcSpe.kA H α := by
      unfold KcSpe.kA KcSpe.kee KcSpe.kw
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
      simp [Nat.not_prime_zero]; rfl
    have hr : (Real.log (H : ℝ)) ^ (-(B : ℝ)) = 1 / (Real.log (H : ℝ)) ^ B := by
      rw [Real.rpow_neg (Real.log_nonneg (by
        have : (3 : ℝ) ≤ (H : ℝ) := by exact_mod_cast le_trans (le_max_right N 3) hH
        linarith only [this])), Real.rpow_natCast, one_div]
    rw [← hS]
    refine h2.trans (le_of_eq ?_)
    rw [hr]; ring
  · rintro ⟨q, a, hq1, hqP, haq, hcop, hle⟩
    exact absurd hle (not_le.mpr (hα q (Finset.mem_Icc.mpr ⟨hq1, hqP⟩) a (Finset.mem_range.mpr (by omega)) hcop))

lemma variance_core_M (H X P : ℕ) (Mmin C1 C2 C3 : ℝ) (hH : 1 ≤ H) (hX : 1 ≤ X)
    (_hMmin : 0 ≤ Mmin) (hC3 : 0 ≤ C3) (h2P3 : 2 * (P : ℝ) ^ 3 ≤ (H : ℝ))
    (hmin : ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
      (∀ q ∈ Finset.Icc 1 P, ∀ a ∈ Finset.range (q + 1), Nat.Coprime a q →
        (P : ℝ) / ((q : ℝ) * (H : ℝ)) < |α - (a : ℝ) / (q : ℝ)|) →
      ‖KcSpe.kA H α‖ ≤ Mmin)
    (hC1 : ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
      (∀ q ∈ Finset.Icc 1 P, ∀ a ∈ Finset.range (q + 1), Nat.Coprime a q →
        (P : ℝ) / ((q : ℝ) * (H : ℝ)) < |α - (a : ℝ) / (q : ℝ)|) →
      ‖KcSpe.kYr P X α‖ ≤ C1 * (P : ℝ) ^ 2 * (H : ℝ) ^ 2 / (X : ℝ))
    (hC2 : ∀ (q a : ℕ) (β : ℝ), 1 ≤ q → q ≤ P → a ∈ Finset.Icc 1 q → Nat.Coprime a q →
      |β| ≤ 1 / (2 * (P : ℝ) ^ 2) →
      ‖KcSpe.kYr P X ((a : ℝ) / (q : ℝ) + β) - KcSpe.kmf q * KcSpe.kT X β‖ ≤ C2 * (P : ℝ) ^ 6 / (X : ℝ))
    (hC3i : ∀ q : ℕ, 1 ≤ q → q ≤ P →
      ∫ β in (-((P : ℝ) / ((q : ℝ) * (H : ℝ))))..((P : ℝ) / ((q : ℝ) * (H : ℝ))),
        ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
          ‖KcSpe.kY X ((a : ℝ) / (q : ℝ) + β) - KcSpe.kmf q * KcSpe.kT X β‖ ^ 2 ≤
        C3 * (q : ℝ) * ((P : ℝ) / ((q : ℝ) * (H : ℝ))) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2) :
    ∫ α in (0 : ℝ)..1, ‖KcSpe.kA H α‖ ^ 2 * ‖KcSpe.kY X α - KcSpe.kYr P X α‖ ^ 2 ≤
      2 * Mmin ^ 2 * (Real.log 4 * (X : ℝ) * Real.log (X : ℝ)) +
      2 * (C1 * (P : ℝ) ^ 2 * (H : ℝ) ^ 2 / (X : ℝ)) ^ 2 * (Real.log 4 * (H : ℝ) * Real.log (H : ℝ)) +
      (Real.log 4 * (H : ℝ)) ^ 2 * ((P : ℝ) * ((P : ℝ) + 1) * ((P : ℝ) / (H : ℝ)) *
        (2 * C3 * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 + 4 * (C2 * (P : ℝ) ^ 6 / (X : ℝ)) ^ 2)) := by
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  set A1 : ℝ := 2 * Mmin ^ 2 with hA1
  set A2 : ℝ := 2 * (C1 * (P : ℝ) ^ 2 * (H : ℝ) ^ 2 / (X : ℝ)) ^ 2 with hA2
  set L : ℝ := (Real.log 4 * (H : ℝ)) ^ 2 with hL
  set E : ℝ := C2 * (P : ℝ) ^ 6 / (X : ℝ) with hE
  set dl : ℕ → ℝ := fun q => (P : ℝ) / ((q : ℝ) * (H : ℝ)) with hdl
  set T : ℕ → Finset ℕ := fun q => (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q) with hT
  set ind : ℕ → ℕ → ℝ → ℝ := fun q a α =>
    (Set.Icc ((a : ℝ) / (q : ℝ) - dl q) ((a : ℝ) / (q : ℝ) + dl q)).indicator
      (fun α => ‖KcSpe.kY X α - KcSpe.kYr P X α‖ ^ 2) α with hind
  have hA1n : 0 ≤ A1 := by positivity
  have hA2n : 0 ≤ A2 := by positivity
  have hLn : 0 ≤ L := by positivity
  have hindn : ∀ q a α, 0 ≤ ind q a α := fun q a α =>
    Set.indicator_nonneg (fun _ _ => by positivity) α
  have hindi : ∀ q a, IntervalIntegrable (ind q a) MeasureTheory.volume 0 1 := fun q a =>
    KcSpe.variance_ind_ii _ (KcSpe.variance_D_cont P X) _ measurableSet_Icc
  have hSi : IntervalIntegrable (fun α => ∑ q ∈ Finset.Icc 1 P, ∑ a ∈ T q, ind q a α)
      MeasureTheory.volume 0 1 := by
    have := IntervalIntegrable.sum (Finset.Icc 1 P) (fun q _ => IntervalIntegrable.sum (T q) (fun a _ => hindi q a))
    convert this using 1; ext α; simp [Finset.sum_apply]
  have hYi : IntervalIntegrable (fun α => ‖KcSpe.kY X α‖ ^ 2) MeasureTheory.volume 0 1 :=
    ((KcSpe.variance_kY_cont X).norm.pow 2).intervalIntegrable _ _
  have hAi : IntervalIntegrable (fun α => ‖KcSpe.kA H α‖ ^ 2) MeasureTheory.volume 0 1 :=
    ((KcSpe.variance_kA_cont H).norm.pow 2).intervalIntegrable _ _
  have hfi : IntervalIntegrable (fun α => ‖KcSpe.kA H α‖ ^ 2 * ‖KcSpe.kY X α - KcSpe.kYr P X α‖ ^ 2)
      MeasureTheory.volume 0 1 :=
    (((KcSpe.variance_kA_cont H).norm.pow 2).mul (KcSpe.variance_D_cont P X)).intervalIntegrable _ _
  have hgi : IntervalIntegrable (fun α => A1 * ‖KcSpe.kY X α‖ ^ 2 + A2 * ‖KcSpe.kA H α‖ ^ 2 +
      L * ∑ q ∈ Finset.Icc 1 P, ∑ a ∈ T q, ind q a α) MeasureTheory.volume 0 1 :=
    ((hYi.const_mul A1).add (hAi.const_mul A2)).add (hSi.const_mul L)
  have hpt : ∀ α ∈ Set.Icc (0 : ℝ) 1, ‖KcSpe.kA H α‖ ^ 2 * ‖KcSpe.kY X α - KcSpe.kYr P X α‖ ^ 2 ≤
      A1 * ‖KcSpe.kY X α‖ ^ 2 + A2 * ‖KcSpe.kA H α‖ ^ 2 + L * ∑ q ∈ Finset.Icc 1 P, ∑ a ∈ T q, ind q a α := by
    intro α hα
    have hS0 : 0 ≤ ∑ q ∈ Finset.Icc 1 P, ∑ a ∈ T q, ind q a α :=
      Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun a _ => hindn q a α
    by_cases hm : ∀ q ∈ Finset.Icc 1 P, ∀ a ∈ Finset.range (q + 1), Nat.Coprime a q →
        (P : ℝ) / ((q : ℝ) * (H : ℝ)) < |α - (a : ℝ) / (q : ℝ)|
    · have h1 := hmin α hα.1 hα.2 hm
      have h2 := hC1 α hα.1 hα.2 hm
      have hD : ‖KcSpe.kY X α - KcSpe.kYr P X α‖ ^ 2 ≤ 2 * ‖KcSpe.kY X α‖ ^ 2 + 2 * ‖KcSpe.kYr P X α‖ ^ 2 := by
        have ht := norm_sub_le (KcSpe.kY X α) (KcSpe.kYr P X α)
        have e1 := pow_le_pow_left₀ (norm_nonneg _) ht 2
        nlinarith [sq_nonneg (‖KcSpe.kY X α‖ - ‖KcSpe.kYr P X α‖)]
      have e1 : ‖KcSpe.kA H α‖ ^ 2 ≤ Mmin ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have e2 : ‖KcSpe.kYr P X α‖ ^ 2 ≤ (C1 * (P : ℝ) ^ 2 * (H : ℝ) ^ 2 / (X : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h2 2
      calc ‖KcSpe.kA H α‖ ^ 2 * ‖KcSpe.kY X α - KcSpe.kYr P X α‖ ^ 2
          ≤ ‖KcSpe.kA H α‖ ^ 2 * (2 * ‖KcSpe.kY X α‖ ^ 2 + 2 * ‖KcSpe.kYr P X α‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hD (by positivity)
        _ = 2 * (‖KcSpe.kA H α‖ ^ 2 * ‖KcSpe.kY X α‖ ^ 2) + 2 * (‖KcSpe.kA H α‖ ^ 2 * ‖KcSpe.kYr P X α‖ ^ 2) := by ring
        _ ≤ 2 * (Mmin ^ 2 * ‖KcSpe.kY X α‖ ^ 2) +
              2 * (‖KcSpe.kA H α‖ ^ 2 * (C1 * (P : ℝ) ^ 2 * (H : ℝ) ^ 2 / (X : ℝ)) ^ 2) := by
            have f1 := mul_le_mul_of_nonneg_right e1 (sq_nonneg ‖KcSpe.kY X α‖)
            have f2 := mul_le_mul_of_nonneg_left e2 (sq_nonneg ‖KcSpe.kA H α‖)
            linarith only [f1, f2]
        _ = A1 * ‖KcSpe.kY X α‖ ^ 2 + A2 * ‖KcSpe.kA H α‖ ^ 2 := by rw [hA1, hA2]; ring
        _ ≤ _ := by have := mul_nonneg hLn hS0; linarith only [this]
    · push Not at hm
      obtain ⟨q, hq, a, ha, hcop, hle⟩ := hm
      have hkA : ‖KcSpe.kA H α‖ ^ 2 ≤ L := pow_le_pow_left₀ (norm_nonneg _) (KcSpe.variance_kA_le H α) 2
      have hin : ‖KcSpe.kY X α - KcSpe.kYr P X α‖ ^ 2 = ind q a α := by
        simp only [hind]; rw [Set.indicator_of_mem]
        have := abs_le.mp hle
        simp only [hdl, Set.mem_Icc]; constructor <;> linarith only [this.1, this.2]
      have hsum : ind q a α ≤ ∑ q ∈ Finset.Icc 1 P, ∑ a ∈ T q, ind q a α := by
        refine le_trans ?_ (Finset.single_le_sum (f := fun q => ∑ a ∈ T q, ind q a α)
          (fun q _ => Finset.sum_nonneg fun a _ => hindn q a α) hq)
        exact Finset.single_le_sum (f := fun a => ind q a α) (fun a _ => hindn q a α)
          (Finset.mem_filter.mpr ⟨ha, hcop⟩)
      have hY0 : 0 ≤ A1 * ‖KcSpe.kY X α‖ ^ 2 := by positivity
      have hA0 : 0 ≤ A2 * ‖KcSpe.kA H α‖ ^ 2 := by positivity
      have : ‖KcSpe.kA H α‖ ^ 2 * ‖KcSpe.kY X α - KcSpe.kYr P X α‖ ^ 2 ≤
          L * ∑ q ∈ Finset.Icc 1 P, ∑ a ∈ T q, ind q a α := by
        rw [hin]; exact mul_le_mul hkA hsum (hindn q a α) hLn
      linarith only [this, hY0, hA0]
  have hmain := intervalIntegral.integral_mono_on (by norm_num) hfi hgi hpt
  refine hmain.trans ?_
  rw [intervalIntegral.integral_add ((hYi.const_mul A1).add (hAi.const_mul A2)) (hSi.const_mul L),
    intervalIntegral.integral_add (hYi.const_mul A1) (hAi.const_mul A2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun q _ => IntervalIntegrable.sum (T q)
      (fun a _ => hindi q a) |> fun h => by convert h using 1; ext α; simp [Finset.sum_apply])]
  have iY := KcSpe.variance_int_kY X hX
  have iA := KcSpe.variance_int_kA H hH
  have hq_bound : ∀ q ∈ Finset.Icc 1 P, (∫ α in (0 : ℝ)..1, ∑ a ∈ T q, ind q a α) ≤
      ((P : ℝ) + 1) * ((P : ℝ) / (H : ℝ) * (2 * C3 * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 + 4 * E ^ 2)) := by
    intro q hq
    rw [Finset.mem_Icc] at hq
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hq.1
    have hqd : (q : ℝ) * dl q = (P : ℝ) / (H : ℝ) := by simp only [hdl]; field_simp
    have hdl0 : 0 ≤ dl q := by simp only [hdl]; positivity
    have hdlP : dl q ≤ 1 / (2 * (P : ℝ) ^ 2) := by
      rcases Nat.eq_zero_or_pos P with rfl | hPp
      · omega
      have hPpos : (0 : ℝ) < P := by exact_mod_cast hPp
      simp only [hdl]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.1
      nlinarith only [h2P3, hq1, hPpos, hHpos]
    have hJ := KcSpe.variance_arc_sum P X q (dl q) E _ hq.1 hdl0 hdlP
      (fun a β ha hc hb => hC2 q a β hq.1 hq.2 ha hc hb) (hC3i q hq.1 hq.2)
    rw [intervalIntegral.integral_finsetSum (fun a _ => hindi q a)]
    have hcard : ((T q).card : ℝ) ≤ (P : ℝ) + 1 := by
      have : (T q).card ≤ (Finset.range (q + 1)).card := Finset.card_filter_le _ _
      rw [Finset.card_range] at this
      exact_mod_cast (show (T q).card ≤ P + 1 by omega)
    have hbnd : ∀ a ∈ T q, (∫ α in (0 : ℝ)..1, ind q a α) ≤
        (P : ℝ) / (H : ℝ) * (2 * C3 * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 + 4 * E ^ 2) := by
      intro a ha
      rcases Finset.mem_filter.mp ha with ⟨ha1, hcop⟩
      exact (KcSpe.variance_arc_one P X q a (dl q) hq.1 hdl0 ha1 hcop).trans
        (hJ.trans (le_of_eq (by rw [← hqd]; ring)))
    exact (Finset.sum_le_sum hbnd).trans (by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity))
  have hsumq := Finset.sum_le_sum hq_bound
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hsumq
  have hPc : ((P + 1 - 1 : ℕ) : ℝ) = (P : ℝ) := by simp
  rw [hPc] at hsumq
  have k1 := mul_le_mul_of_nonneg_left iY hA1n
  have k2 := mul_le_mul_of_nonneg_left iA hA2n
  have k3 := mul_le_mul_of_nonneg_left hsumq hLn
  have : (P : ℝ) * (((P : ℝ) + 1) * ((P : ℝ) / (H : ℝ) *
      (2 * C3 * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 + 4 * E ^ 2))) =
      (P : ℝ) * ((P : ℝ) + 1) * ((P : ℝ) / (H : ℝ)) *
      (2 * C3 * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 + 4 * E ^ 2) := by ring
  rw [this] at k3
  linarith only [k1, k2, k3]

lemma variance_band_AP (A θ : ℝ) (hA : 1 ≤ A) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    let B : ℕ := Nat.ceil A + 3
    let Mexp : ℕ := 2 * B + 16
    let PB : ℕ → ℕ := fun H => (Nat.log 2 (H + 2)) ^ Mexp
    ∃ Cv N0 : ℝ, 0 < Cv ∧ 16 ≤ N0 ∧ ∀ (N : ℝ) (d : ℕ), N0 ≤ N → 1 ≤ d → (d : ℝ) ≤ (Real.log N) ^ A →
      ∀ H : ℕ, N ^ (θ / 2) ≤ (H : ℝ) → (H : ℝ) ≤ 3 * N ^ θ →
        1 ≤ PB H ∧ 2 ≤ H ∧ 10 * H ≤ Nat.floor N ∧
        d ≤ PB H ∧ d * PB H ≤ Nat.floor N + 1 ∧
        3 ≤ Nat.log 4 (PB H / d) ∧
        Real.log (Real.log N) ≤ (Nat.log 4 (PB H / d) : ℝ) ∧
        (∫ α in (0 : ℝ)..1, ‖KcSpe.kA H α‖ ^ 2 *
            ‖KcSpe.kY (KcSpe.kX N) α - KcSpe.kYr (PB H) (KcSpe.kX N) α‖ ^ 2) ≤
          Cv * ((KcSpe.kX N : ℝ) / (d : ℝ)) * (H : ℝ) ^ 2 / Real.log (KcSpe.kX N : ℝ) := by
  intro B Mexp PB
  have hB4 : 4 ≤ B := by
    have : 1 ≤ Nat.ceil A := Nat.ceil_pos.mpr (by linarith only [hA])
    dsimp [B]; omega
  have hBA : A + 3 ≤ (B : ℝ) := by
    have : A ≤ (Nat.ceil A : ℝ) := Nat.le_ceil A
    dsimp [B]; push_cast; linarith only [this]
  obtain ⟨H0, hH0⟩ := minor_pointwise_B B (by omega)
  obtain ⟨C1, _, hC1⟩ := KcSpe.kYr_minor
  obtain ⟨C2, _, hC2⟩ := KcSpe.kYr_major
  obtain ⟨C3, hC3, X0, hX0⟩ := KcSpe.major_arc
  have hlog_fac : 0 < (θ / 8) ^ (2 * B) := by positivity
  let Klog : ℝ := (8 / θ) ^ (2 * B)
  have hKlog_pos : 0 < Klog := by dsimp [Klog]; positivity
  -- Asymptotic inequalities in N
  have hev : ∀ᶠ N : ℝ in atTop,
      16 ≤ N ∧
      (H0 : ℝ) + 4 ≤ N ^ (θ / 2) ∧
      (X0 : ℝ) + 4 ≤ N ∧
      4 / θ + 4 ≤ Real.log N ∧
      (Real.log N) ^ A ≤ (θ / 16) ^ Mexp * (Real.log N) ^ (Mexp - 10) ∧
      4 ^ 4 ≤ (Real.log N) ^ 10 ∧
      Real.log (Real.log N) ≤ 2 * Real.log (Real.log N) - 1 ∧
      2 * (3 * Real.log N) ^ (3 * Mexp) * (2 * Real.log N) ^ 3 ≤ N ^ (θ / 2) ∧
      (Real.log N) ^ A * (3 * Real.log N) ^ (4 * Mexp) * (3 * N ^ θ) ^ 3 * (2 * Real.log N) ^ 2 ≤ N ^ 3 ∧
      (Real.log N) ^ A * (3 * Real.log N) ^ Mexp ≤ N / 2 ∧
      (Real.log N) ^ A * (3 * Real.log N) ^ (15 * Mexp) * (2 * Real.log N) ≤ N ^ 3 ∧
      (Real.log N) ^ A * (3 * Real.log N) ^ (3 * Mexp) * (2 * Real.log N) ^ 3 ≤ N ^ (θ / 2) ∧
      30 * N ^ θ ≤ N / 2 ∧
      (Real.log N) ^ A * (2 * Real.log N) ^ 2 * Klog ≤ (Real.log N) ^ (2 * B) ∧
      (3 * Real.log N) ^ (4 * Mexp) ≤ N := by
    have hpoly_th2_1 := KcSpe.params_poly (3 * Mexp + 3) (2 * 3 ^ (3 * Mexp) * 8) (θ / 2) (by positivity)
    have hpoly_th2_2 := KcSpe.params_poly (B + 3 * Mexp + 3) (3 ^ (3 * Mexp) * 8) (θ / 2) (by positivity)
    have hpoly_1mt := KcSpe.params_poly (B + 4 * Mexp + 2) (3 ^ (4 * Mexp) * 27 * 4) (3 * (1 - θ)) (by linarith only [hθ1])
    have hpoly_1a := KcSpe.params_poly (B + Mexp) (2 * 3 ^ Mexp) 1 one_pos
    have hpoly_15 := KcSpe.params_poly (B + 15 * Mexp + 1) (3 ^ (15 * Mexp) * 2) 3 (by norm_num)
    have hpoly_4m := KcSpe.params_poly (4 * Mexp) (3 ^ (4 * Mexp)) 1 one_pos
    have hpoly_th := (tendsto_rpow_atTop (show 0 < 1 - θ by linarith only [hθ1])).eventually_ge_atTop 60
    have hL_big := Real.tendsto_log_atTop.eventually_ge_atTop (max (max (4 / θ + 4) (4 ^ 4))
      (max ((16 / θ) ^ Mexp) (4 * Klog + 4)))
    filter_upwards [Filter.eventually_ge_atTop (16 : ℝ),
      (tendsto_rpow_atTop (show 0 < θ / 2 by positivity)).eventually_ge_atTop ((H0 : ℝ) + 4),
      Filter.eventually_ge_atTop ((X0 : ℝ) + 4),
      hL_big,
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 2,
      hpoly_th2_1, hpoly_th2_2, hpoly_1mt, hpoly_1a, hpoly_15, hpoly_4m, hpoly_th] with
      N h16 hH0N hX0N hL hll2 hp1 hp2 hp3 hp4 hp5 hp6 hp7
    have hNpos : 0 < N := by linarith only [h16]
    have hL_4θ : 4 / θ + 4 ≤ Real.log N := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hL)
    have hL_256 : (4 : ℝ) ^ 4 ≤ Real.log N := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hL)
    have hL_th : (16 / θ) ^ Mexp ≤ Real.log N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL)
    have hL_K : 4 * Klog + 4 ≤ Real.log N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL)
    have hL1 : 1 ≤ Real.log N := by linarith only [hL_256]
    have hMexp_ge : B + 11 ≤ Mexp := by dsimp [Mexp]; omega
    have hA_B : (Real.log N) ^ A ≤ (Real.log N) ^ B := by
      have hAB : A ≤ (B : ℝ) := by linarith only [hBA]
      have h := Real.rpow_le_rpow_of_exponent_le hL1 hAB
      rwa [Real.rpow_natCast] at h
    refine ⟨h16, hH0N, hX0N, hL_4θ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- (log N)^A ≤ (θ/16)^Mexp * (log N)^(Mexp - 10)
      have h2 : (16 / θ) ^ Mexp * (Real.log N) ^ B ≤ (Real.log N) ^ (Mexp - 10) := by
        have hsub : B + 1 ≤ Mexp - 10 := by dsimp [Mexp]; omega
        have h3 : (Real.log N) ^ (B + 1) ≤ (Real.log N) ^ (Mexp - 10) := pow_le_pow_right₀ hL1 hsub
        rw [pow_succ, mul_comm] at h3
        exact (mul_le_mul_of_nonneg_right hL_th (by positivity)).trans h3
      have hpos_t : 0 < (θ / 16) ^ Mexp := by positivity
      have hinv : (θ / 16) ^ Mexp * (16 / θ) ^ Mexp = 1 := by
        rw [← mul_pow, show (θ / 16) * (16 / θ) = 1 by field_simp [hθ0.ne'], one_pow]
      have h3 := mul_le_mul_of_nonneg_left h2 hpos_t.le
      rw [← mul_assoc, hinv, one_mul] at h3
      exact hA_B.trans h3
    · have : Real.log N ≤ (Real.log N) ^ 10 := le_self_pow₀ hL1 (by norm_num)
      linarith only [hL_256, this]
    · change 2 ≤ Real.log (Real.log N) at hll2
      linarith only [hll2]
    · refine le_trans (le_of_eq ?_) hp1; ring
    · have h0 : (Real.log N) ^ A * (3 * Real.log N) ^ (4 * Mexp) * (3 * N ^ θ) ^ 3 * (2 * Real.log N) ^ 2 ≤
          ((3 ^ (4 * Mexp) * 27 * 4) * (Real.log N) ^ (B + 4 * Mexp + 2)) * (N ^ θ) ^ 3 := by
        have h1 := mul_le_mul_of_nonneg_right hA_B
          (show 0 ≤ (3 * Real.log N) ^ (4 * Mexp) * (3 * N ^ θ) ^ 3 * (2 * Real.log N) ^ 2 by positivity)
        refine (by linarith only [h1] : (Real.log N) ^ A * (3 * Real.log N) ^ (4 * Mexp) * (3 * N ^ θ) ^ 3 * (2 * Real.log N) ^ 2 ≤
          (Real.log N) ^ B * ((3 * Real.log N) ^ (4 * Mexp) * (3 * N ^ θ) ^ 3 * (2 * Real.log N) ^ 2)).trans_eq ?_
        rw [mul_pow, mul_pow, mul_pow, pow_add, pow_add]; ring
      have h2 := mul_le_mul_of_nonneg_right hp3 (pow_nonneg (Real.rpow_nonneg hNpos.le θ) 3)
      refine h0.trans (h2.trans_eq ?_)
      rw [← Real.rpow_natCast (N ^ θ) 3, ← Real.rpow_mul hNpos.le, ← Real.rpow_add hNpos]
      have : 3 * (1 - θ) + θ * (3 : ℕ) = (3 : ℕ) := by push_cast; ring
      rw [this, Real.rpow_natCast]
    · have h2 : (Real.log N) ^ A * (3 * Real.log N) ^ Mexp ≤ (3 ^ Mexp) * (Real.log N) ^ (B + Mexp) := by
        have h3 := mul_le_mul_of_nonneg_right hA_B (pow_nonneg (show 0 ≤ 3 * Real.log N by positivity) Mexp)
        refine h3.trans_eq ?_; rw [mul_pow, pow_add]; ring
      rw [Real.rpow_one] at hp4
      linarith only [h2, hp4]
    · rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hp5
      have h0 : (Real.log N) ^ A * (3 * Real.log N) ^ (15 * Mexp) * (2 * Real.log N) ≤
          (3 ^ (15 * Mexp) * 2) * (Real.log N) ^ (B + 15 * Mexp + 1) := by
        have h1 := mul_le_mul_of_nonneg_right hA_B
          (show 0 ≤ (3 * Real.log N) ^ (15 * Mexp) * (2 * Real.log N) by positivity)
        have hstep : (Real.log N) ^ A * (3 * Real.log N) ^ (15 * Mexp) * (2 * Real.log N) ≤
            (Real.log N) ^ B * ((3 * Real.log N) ^ (15 * Mexp) * (2 * Real.log N)) := by
          rwa [mul_assoc]
        refine hstep.trans_eq ?_
        rw [mul_pow, pow_add (Real.log N) (B + 15 * Mexp) 1, pow_add (Real.log N) B (15 * Mexp), pow_one]
        ac_rfl
      exact h0.trans hp5
    · have h0 : (Real.log N) ^ A * (3 * Real.log N) ^ (3 * Mexp) * (2 * Real.log N) ^ 3 ≤
          (3 ^ (3 * Mexp) * 8) * (Real.log N) ^ (B + 3 * Mexp + 3) := by
        have h1 := mul_le_mul_of_nonneg_right hA_B
          (show 0 ≤ (3 * Real.log N) ^ (3 * Mexp) * (2 * Real.log N) ^ 3 by positivity)
        have hstep : (Real.log N) ^ A * (3 * Real.log N) ^ (3 * Mexp) * (2 * Real.log N) ^ 3 ≤
            (Real.log N) ^ B * ((3 * Real.log N) ^ (3 * Mexp) * (2 * Real.log N) ^ 3) := by
          rwa [mul_assoc]
        refine hstep.trans_eq ?_
        rw [mul_pow, mul_pow, show (2 : ℝ) ^ 3 = 8 by norm_num,
          pow_add (Real.log N) (B + 3 * Mexp) 3, pow_add (Real.log N) B (3 * Mexp)]
        ac_rfl
      exact h0.trans hp2
    · have hmul := mul_le_mul_of_nonneg_right hp7 (Real.rpow_nonneg hNpos.le θ)
      rw [← Real.rpow_add hNpos, show (1 - θ) + θ = 1 by ring, Real.rpow_one] at hmul
      linarith only [hmul]
    · have h2 : (Real.log N) ^ A * (2 * Real.log N) ^ 2 * Klog ≤
          (4 * Klog) * (Real.log N) ^ (B + 2) := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA_B (sq_nonneg (2 * Real.log N))) hKlog_pos.le
        refine this.trans_eq ?_; rw [pow_add]; ring
      have h3 : (4 * Klog) * (Real.log N) ^ (B + 2) ≤ (Real.log N) ^ (B + 3) := by
        rw [pow_succ (Real.log N) (B + 2), mul_comm ((Real.log N) ^ (B + 2)) (Real.log N)]
        exact mul_le_mul_of_nonneg_right (by linarith only [hL_K]) (by positivity)
      have h4 : (Real.log N) ^ (B + 3) ≤ (Real.log N) ^ (2 * B) := pow_le_pow_right₀ hL1 (by omega)
      exact h2.trans (h3.trans h4)
    · rw [Real.rpow_one] at hp6
      refine le_trans (le_of_eq ?_) hp6; ring
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hev
  have hg : 0 < Real.log 4 := Real.log_pos (by norm_num)
  let Cv : ℝ := 2 * Real.log 4 + 2 * C1 ^ 2 * Real.log 4 + 4 * Real.log 4 ^ 2 * C3 +
    8 * Real.log 4 ^ 2 * C2 ^ 2
  refine ⟨Cv, max N0 16, by dsimp [Cv]; positivity, le_max_right _ _, ?_⟩
  intro N d hN hd1 hdA H hH_lo hH_hi
  obtain ⟨h16, hH0N, hX0N, hL4θ, hd_PB, h256L, hll_2, h2P3_b, hP4H3, hdP_b, hP15, hP3L4, h30H, hKlog_b, hP4N⟩ :=
    hN0 N (le_trans (le_max_left _ _) hN)
  have hNpos : 0 < N := by linarith only [h16]
  have hLpos : 0 < Real.log N := Real.log_pos (by linarith only [h16])
  have hL1 : 1 ≤ Real.log N := by linarith only [hL4θ, show 0 < 4 / θ by positivity]
  have hHpos : (0 : ℝ) < (H : ℝ) := by linarith only [hH0N, hH_lo, Nat.cast_nonneg (α := ℝ) H0]
  have hH2 : 2 ≤ H := by
    have : (2 : ℝ) ≤ (H : ℝ) := by linarith only [hH0N, hH_lo, Nat.cast_nonneg (α := ℝ) H0]
    exact_mod_cast this
  have hHH0 : H0 ≤ H := by
    have : (H0 : ℝ) ≤ (H : ℝ) := by linarith only [hH0N, hH_lo]
    exact_mod_cast this
  have hP1 : 1 ≤ PB H := by
    dsimp [PB]; exact Nat.one_le_pow _ _ (Nat.log_pos (by norm_num) (by omega))
  have hP1r : (1 : ℝ) ≤ (PB H : ℝ) := by exact_mod_cast hP1
  -- Bounds on Nat.log 2 (H + 2)
  let m : ℕ := Nat.log 2 (H + 2)
  have hm_up : (m : ℝ) ≤ 3 * Real.log N := by
    have h1 : (2 : ℝ) ^ m ≤ (H : ℝ) + 2 := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : H + 2 ≠ 0)
    have h2 : (H : ℝ) + 2 ≤ N ^ 2 := by
      have : N ^ θ ≤ N := by
        have := Real.rpow_le_rpow_of_exponent_le (by linarith only [h16]) hθ1.le
        simpa using this
      nlinarith only [hH_hi, this, h16]
    have h3 : (m : ℝ) * Real.log 2 ≤ 2 * Real.log N := by
      calc (m : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ m) := by rw [Real.log_pow]
        _ ≤ Real.log (N ^ 2) := Real.log_le_log (by positivity) (h1.trans h2)
        _ = 2 * Real.log N := by rw [Real.log_pow]; push_cast; ring
    have hl2 := Real.log_two_gt_d9
    nlinarith only [h3, hl2, Nat.cast_nonneg (α := ℝ) m]
  have hm_lo : (θ / 8) * Real.log N ≤ (m : ℝ) := by
    have h1 : (H : ℝ) + 2 < (2 : ℝ) ^ (m + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) (H + 2)
    have h2 : N ^ (θ / 2) < (2 : ℝ) ^ (m + 1) := by linarith only [hH_lo, h1]
    have h3 : (θ / 2) * Real.log N < ((m : ℝ) + 1) * Real.log 2 := by
      have := Real.log_lt_log (Real.rpow_pos_of_pos hNpos _) h2
      rw [Real.log_rpow hNpos, Real.log_pow] at this
      push_cast at this; linarith only [this]
    have hl2 := Real.log_two_lt_d9
    have h4 : 1 ≤ (θ / 4) * Real.log N := by
      have : 4 / θ ≤ Real.log N := by linarith only [hL4θ]
      have := (div_le_iff₀ hθ0).mp this
      linarith only [this]
    nlinarith only [h3, hl2, h4, Nat.cast_nonneg (α := ℝ) m]
  have hP_up : (PB H : ℝ) ≤ (3 * Real.log N) ^ Mexp := by
    dsimp [PB]; push_cast; exact pow_le_pow_left₀ (Nat.cast_nonneg m) hm_up Mexp
  have hP_lo : ((θ / 8) * Real.log N) ^ Mexp ≤ (PB H : ℝ) := by
    dsimp [PB]; push_cast; exact pow_le_pow_left₀ (by positivity) hm_lo Mexp
  have hPB_div_d : (Real.log N) ^ 10 ≤ ((PB H / d : ℕ) : ℝ) := by
    have hP_ge : (2 : ℝ) * (d : ℝ) * (Real.log N) ^ 10 ≤ (PB H : ℝ) := by
      have h1 : (d : ℝ) ≤ (θ / 16) ^ Mexp * (Real.log N) ^ (Mexp - 10) := hdA.trans hd_PB
      have h2 : (2 : ℝ) * (θ / 16) ^ Mexp ≤ (θ / 8) ^ Mexp := by
        have hpow : (θ / 8) ^ Mexp = (2 : ℝ) ^ Mexp * (θ / 16) ^ Mexp := by
          rw [← mul_pow]; congr 1; ring
        rw [hpow]
        have h2M : (2 : ℝ) ≤ (2 : ℝ) ^ Mexp := le_self_pow₀ (by norm_num) (by dsimp [Mexp]; omega)
        exact mul_le_mul_of_nonneg_right h2M (by positivity)
      have h3 : (2 : ℝ) * (d : ℝ) * (Real.log N) ^ 10 ≤
          (2 * (θ / 16) ^ Mexp) * (Real.log N) ^ Mexp := by
        have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2))
          (pow_nonneg hLpos.le 10)
        refine h4.trans_eq ?_
        have hadd : (Mexp - 10) + 10 = Mexp := by dsimp [Mexp]; omega
        rw [mul_assoc, mul_assoc, ← pow_add, hadd]; ring
      have h5 : (2 * (θ / 16) ^ Mexp) * (Real.log N) ^ Mexp ≤ ((θ / 8) * Real.log N) ^ Mexp := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right h2 (pow_nonneg hLpos.le Mexp)
      exact h3.trans (h5.trans hP_lo)
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hdiv_ge : 2 * (Real.log N) ^ 10 ≤ (PB H : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ hd_pos]; linarith only [hP_ge]
    have hnat_div : (PB H : ℝ) / (d : ℝ) - 1 < ((PB H / d : ℕ) : ℝ) := by
      have ha := Nat.div_add_mod (PB H) d
      have hm := Nat.mod_lt (PB H) (show 0 < d by omega)
      have hR : (d : ℝ) * ((PB H / d : ℕ) : ℝ) + ((PB H % d : ℕ) : ℝ) = (PB H : ℝ) := by exact_mod_cast ha
      have hmR : ((PB H % d : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast hm
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hd_pos]
      nlinarith only [hR, hmR]
    have hL10_ge1 : (1 : ℝ) ≤ (Real.log N) ^ 10 := one_le_pow₀ hL1
    linarith only [hdiv_ge, hnat_div, hL10_ge1]
  have hd_le_PB : d ≤ PB H := by
    have : 1 ≤ PB H / d := by
      have h10 : (1 : ℝ) ≤ (Real.log N) ^ 10 := one_le_pow₀ hL1
      have : (1 : ℝ) ≤ ((PB H / d : ℕ) : ℝ) := by linarith only [hPB_div_d, h10]
      exact_mod_cast this
    exact (Nat.le_div_iff_mul_le (by omega)).mp this |> fun h => by linarith
  have hz3 : 3 ≤ Nat.log 4 (PB H / d) := by
    have h1 : 4 ^ 3 ≤ PB H / d := by
      have : ((4 ^ 3 : ℕ) : ℝ) ≤ ((PB H / d : ℕ) : ℝ) := by
        push_cast; linarith only [h256L, hPB_div_d]
      exact_mod_cast this
    exact Nat.le_log_of_pow_le (by norm_num) h1
  have hz_ll : Real.log (Real.log N) ≤ (Nat.log 4 (PB H / d) : ℝ) := by
    have hlt : PB H / d < 4 ^ (Nat.log 4 (PB H / d) + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) (PB H / d)
    have hltR : (Real.log N) ^ 10 < (4 : ℝ) ^ (Nat.log 4 (PB H / d) + 1) :=
      lt_of_le_of_lt hPB_div_d (by exact_mod_cast hlt)
    have hlog := Real.log_lt_log (pow_pos hLpos 10) hltR
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    have hl4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [hl4] at hlog
    have hl2 := Real.log_two_lt_d9
    nlinarith only [hlog, hl2, hll_2, Nat.cast_nonneg (α := ℝ) (Nat.log 4 (PB H / d))]
  have hflN_gt : N - 1 < (Nat.floor N : ℝ) := Nat.sub_one_lt_floor N
  have hflN_le : (Nat.floor N : ℝ) ≤ N := Nat.floor_le hNpos.le
  have h10H : 10 * H ≤ Nat.floor N := by
    have : 10 * (H : ℝ) ≤ (Nat.floor N : ℝ) := by linarith only [hH_hi, h30H, hflN_gt, h16]
    exact_mod_cast this
  have hdP_le : d * PB H ≤ Nat.floor N + 1 := by
    have h1 : (d : ℝ) * (PB H : ℝ) ≤ N / 2 :=
      (mul_le_mul hdA hP_up (Nat.cast_nonneg _) (by positivity)).trans hdP_b
    have h2 : ((d * PB H : ℕ) : ℝ) ≤ ((Nat.floor N + 1 : ℕ) : ℝ) := by
      push_cast; linarith only [h1, hflN_gt, h16]
    exact_mod_cast h2
  -- Now apply variance_core_M
  let X : ℕ := KcSpe.kX N
  have hXeq : (X : ℝ) = 4 * (Nat.floor N : ℝ) := by simp [X, KcSpe.kX]
  have hX_ge_N : N ≤ (X : ℝ) := by rw [hXeq]; linarith only [hflN_gt, h16]
  have hX_le_N2 : (X : ℝ) ≤ N ^ 2 := by rw [hXeq]; nlinarith only [hflN_le, h16]
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith only [hX_ge_N, h16]
  have hX1 : 1 ≤ X := by exact_mod_cast (show (1 : ℝ) ≤ (X : ℝ) by linarith only [hX_ge_N, h16])
  have hXX0 : X0 ≤ X := by exact_mod_cast (show (X0 : ℝ) ≤ (X : ℝ) by linarith only [hX0N, hX_ge_N])
  have hlX_le : Real.log (X : ℝ) ≤ 2 * Real.log N := by
    calc Real.log (X : ℝ) ≤ Real.log (N ^ 2) := Real.log_le_log hXpos hX_le_N2
      _ = 2 * Real.log N := by rw [Real.log_pow]; push_cast; ring
  have hlX_ge : Real.log N ≤ Real.log (X : ℝ) := Real.log_le_log hNpos hX_ge_N
  have hlX1 : 1 ≤ Real.log (X : ℝ) := hL1.trans hlX_ge
  have hHl_ge : (θ / 2) * Real.log N ≤ Real.log (H : ℝ) := by
    have := Real.log_le_log (Real.rpow_pos_of_pos hNpos _) hH_lo
    rwa [Real.log_rpow hNpos] at this
  have hHl_pos : 0 < Real.log (H : ℝ) := by linarith only [hHl_ge, show 0 < (θ / 2) * Real.log N by positivity]
  have hH_le_X : (H : ℝ) ≤ (X : ℝ) := by
    have : (10 * H : ℝ) ≤ (Nat.floor N : ℝ) := by exact_mod_cast h10H
    rw [hXeq]; linarith only [this, hHpos]
  have hHl_le_X : Real.log (H : ℝ) ≤ Real.log (X : ℝ) := Real.log_le_log hHpos hH_le_X
  have h2P3 : 2 * (PB H : ℝ) ^ 3 ≤ (H : ℝ) := by
    have h1 : 2 * (PB H : ℝ) ^ 3 ≤ 2 * (3 * Real.log N) ^ (3 * Mexp) := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg _) hP_up 3
      rw [← pow_mul, mul_comm Mexp 3] at this
      linarith only [this]
    have h2 : (1 : ℝ) ≤ (2 * Real.log N) ^ 3 := one_le_pow₀ (by linarith only [hL1])
    have h3 : 2 * (3 * Real.log N) ^ (3 * Mexp) ≤ 2 * (3 * Real.log N) ^ (3 * Mexp) * (2 * Real.log N) ^ 3 :=
      le_mul_of_one_le_right (by positivity) h2
    linarith only [h1, h3, h2P3_b, hH_lo]
  have hPH : PB H ≤ H := by
    have : (PB H : ℝ) ≤ (PB H : ℝ) ^ 3 := le_self_pow₀ hP1r (by norm_num)
    exact_mod_cast (show (PB H : ℝ) ≤ (H : ℝ) by linarith only [this, h2P3])
  have hP4X : (PB H : ℝ) ^ 4 ≤ (X : ℝ) := by
    have h1 : (PB H : ℝ) ^ 4 ≤ (3 * Real.log N) ^ (4 * Mexp) := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg _) hP_up 4
      rwa [← pow_mul, mul_comm Mexp 4] at this
    linarith only [h1, hP4N, hX_ge_N]
  have hP4Xn : (PB H) ^ 4 ≤ X := by exact_mod_cast hP4X
  refine ⟨hP1, hH2, h10H, hd_le_PB, hdP_le, hz3, hz_ll, ?_⟩
  have hcore := variance_core_M H X (PB H) ((H : ℝ) / (Real.log (H : ℝ)) ^ B) C1 C2 C3
    (by omega) hX1 (by positivity) hC3.le h2P3
    (fun α h0 h1 hm => hH0 H hHH0 α h0 h1 hm)
    (fun α h0 h1 hm => hC1 (PB H) X H α hX1 (by omega) hPH h0 h1 hm)
    (fun q a β hq1 hqP ha hc hbb => hC2 (PB H) X q a β hX1 hq1 hqP ha hc hbb)
    (fun q hq1 hqP => by
      have hqP' : (q : ℝ) ≤ (PB H : ℝ) := by exact_mod_cast hqP
      apply hX0 X q _ hXX0 hq1
      · exact le_trans (Nat.pow_le_pow_left hqP 4) hP4Xn
      · rw [div_le_div_iff₀ hXpos (by positivity)]
        have : (q : ℝ) * (H : ℝ) ≤ (PB H : ℝ) * (X : ℝ) := mul_le_mul hqP' hH_le_X hHpos.le (by positivity)
        linarith only [this]
      · rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hP2 : 2 * (PB H : ℝ) ≤ (H : ℝ) := by
          have : (PB H : ℝ) ≤ (PB H : ℝ) ^ 3 := le_self_pow₀ hP1r (by norm_num)
          linarith only [this, h2P3]
        have h1 : (PB H : ℝ) * (2 * (q : ℝ)) = (q : ℝ) * (2 * (PB H : ℝ)) := by ring
        have h2 : (q : ℝ) * (2 * (PB H : ℝ)) ≤ (q : ℝ) * (H : ℝ) := mul_le_mul_of_nonneg_left hP2 (by positivity)
        linarith only [h1, h2])
  refine hcore.trans ?_
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  -- Bound each of the 4 terms by its share of Cv * (X / d) * H^2 / log X
  have ht1 : 2 * ((H : ℝ) / (Real.log (H : ℝ)) ^ B) ^ 2 * (Real.log 4 * (X : ℝ) * Real.log (X : ℝ)) ≤
      (2 * Real.log 4) * ((X : ℝ) / (d : ℝ)) * (H : ℝ) ^ 2 / Real.log (X : ℝ) := by
    have hden : (d : ℝ) * (Real.log (X : ℝ)) ^ 2 ≤ (Real.log (H : ℝ)) ^ (2 * B) := by
      have h1 : (d : ℝ) * (Real.log (X : ℝ)) ^ 2 ≤ (Real.log N) ^ A * (2 * Real.log N) ^ 2 :=
        mul_le_mul hdA (pow_le_pow_left₀ (by linarith only [hlX1]) hlX_le 2) (sq_nonneg _) (by positivity)
      have h2 : ((θ / 8) * Real.log N) ^ (2 * B) ≤ (Real.log (H : ℝ)) ^ (2 * B) := by
        have : (θ / 8) * Real.log N ≤ (θ / 2) * Real.log N := by nlinarith only [hθ0, hLpos]
        exact pow_le_pow_left₀ (by positivity) (this.trans hHl_ge) (2 * B)
      have h3 : (Real.log N) ^ A * (2 * Real.log N) ^ 2 ≤ ((θ / 8) * Real.log N) ^ (2 * B) := by
        have hinv : (θ / 8) ^ (2 * B) * Klog = 1 := by
          dsimp [Klog]; rw [← mul_pow, show (θ / 8) * (8 / θ) = 1 by field_simp [hθ0.ne'], one_pow]
        have h4 := mul_le_mul_of_nonneg_left hKlog_b (by positivity : 0 ≤ (θ / 8) ^ (2 * B))
        rw [show (θ / 8) ^ (2 * B) * ((Real.log N) ^ A * (2 * Real.log N) ^ 2 * Klog) =
            ((θ / 8) ^ (2 * B) * Klog) * ((Real.log N) ^ A * (2 * Real.log N) ^ 2) by ring,
          hinv, one_mul, ← mul_pow] at h4
        exact h4
      exact h1.trans (h3.trans h2)
    have hratio : 1 / ((Real.log (H : ℝ)) ^ B) ^ 2 ≤ 1 / ((d : ℝ) * (Real.log (X : ℝ)) ^ 2) := by
      rw [← pow_mul, mul_comm B 2]
      exact one_div_le_one_div_of_le (by positivity) hden
    have heq1 : 2 * ((H : ℝ) / (Real.log (H : ℝ)) ^ B) ^ 2 * (Real.log 4 * (X : ℝ) * Real.log (X : ℝ)) =
        (2 * Real.log 4 * (X : ℝ) * (H : ℝ) ^ 2 * Real.log (X : ℝ)) * (1 / ((Real.log (H : ℝ)) ^ B) ^ 2) := by
      rw [div_pow]; ring
    rw [heq1]
    have hmul := mul_le_mul_of_nonneg_left hratio (by positivity : 0 ≤ 2 * Real.log 4 * (X : ℝ) * (H : ℝ) ^ 2 * Real.log (X : ℝ))
    refine hmul.trans_eq ?_
    field_simp [hd_pos.ne', (show Real.log (X : ℝ) ≠ 0 by linarith only [hlX1])]
  have ht2 : 2 * (C1 * (PB H : ℝ) ^ 2 * (H : ℝ) ^ 2 / (X : ℝ)) ^ 2 * (Real.log 4 * (H : ℝ) * Real.log (H : ℝ)) ≤
      (2 * C1 ^ 2 * Real.log 4) * ((X : ℝ) / (d : ℝ)) * (H : ℝ) ^ 2 / Real.log (X : ℝ) := by
    have hcore2 : (d : ℝ) * (PB H : ℝ) ^ 4 * (H : ℝ) ^ 3 * (Real.log (X : ℝ)) ^ 2 ≤ (X : ℝ) ^ 3 := by
      have h1 : (PB H : ℝ) ^ 4 ≤ (3 * Real.log N) ^ (4 * Mexp) := by
        have := pow_le_pow_left₀ (Nat.cast_nonneg _) hP_up 4
        rwa [← pow_mul, mul_comm Mexp 4] at this
      have h2 : (H : ℝ) ^ 3 ≤ (3 * N ^ θ) ^ 3 := pow_le_pow_left₀ hHpos.le hH_hi 3
      have h3 : (Real.log (X : ℝ)) ^ 2 ≤ (2 * Real.log N) ^ 2 :=
        pow_le_pow_left₀ (by linarith only [hlX1]) hlX_le 2
      have h4 : (d : ℝ) * (PB H : ℝ) ^ 4 ≤ (Real.log N) ^ A * (3 * Real.log N) ^ (4 * Mexp) :=
        mul_le_mul hdA h1 (by positivity) (by positivity)
      have h5 : (d : ℝ) * (PB H : ℝ) ^ 4 * (H : ℝ) ^ 3 ≤
          (Real.log N) ^ A * (3 * Real.log N) ^ (4 * Mexp) * (3 * N ^ θ) ^ 3 :=
        mul_le_mul h4 h2 (by positivity) (by positivity)
      have h6 : (d : ℝ) * (PB H : ℝ) ^ 4 * (H : ℝ) ^ 3 * (Real.log (X : ℝ)) ^ 2 ≤
          (Real.log N) ^ A * (3 * Real.log N) ^ (4 * Mexp) * (3 * N ^ θ) ^ 3 * (2 * Real.log N) ^ 2 :=
        mul_le_mul h5 h3 (by positivity) (by positivity)
      have h7 : N ^ 3 ≤ (X : ℝ) ^ 3 := pow_le_pow_left₀ hNpos.le hX_ge_N 3
      exact h6.trans (hP4H3.trans h7)
    have hlX_pos : 0 < Real.log (X : ℝ) := by linarith only [hlX1]
    have hstep1 : 2 * (C1 * (PB H : ℝ) ^ 2 * (H : ℝ) ^ 2 / (X : ℝ)) ^ 2 * (Real.log 4 * (H : ℝ) * Real.log (H : ℝ)) ≤
        2 * (C1 * (PB H : ℝ) ^ 2 * (H : ℝ) ^ 2 / (X : ℝ)) ^ 2 * (Real.log 4 * (H : ℝ) * Real.log (X : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left hHl_le_X (by positivity)
    refine hstep1.trans ?_
    have heqL : 2 * (C1 * (PB H : ℝ) ^ 2 * (H : ℝ) ^ 2 / (X : ℝ)) ^ 2 * (Real.log 4 * (H : ℝ) * Real.log (X : ℝ)) =
        ((2 * C1 ^ 2 * Real.log 4) * (H : ℝ) ^ 2 / ((d : ℝ) * (X : ℝ) ^ 2 * Real.log (X : ℝ))) *
          ((d : ℝ) * (PB H : ℝ) ^ 4 * (H : ℝ) ^ 3 * (Real.log (X : ℝ)) ^ 2) := by
      field_simp [hd_pos.ne', hXpos.ne', hlX_pos.ne']
    rw [heqL]
    have hmul := mul_le_mul_of_nonneg_left hcore2 (by positivity :
      0 ≤ (2 * C1 ^ 2 * Real.log 4) * (H : ℝ) ^ 2 / ((d : ℝ) * (X : ℝ) ^ 2 * Real.log (X : ℝ)))
    refine hmul.trans_eq ?_
    field_simp [hd_pos.ne', hXpos.ne', hlX_pos.ne']
  have ht34 : (Real.log 4 * (H : ℝ)) ^ 2 * ((PB H : ℝ) * ((PB H : ℝ) + 1) * ((PB H : ℝ) / (H : ℝ)) *
      (2 * C3 * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 + 4 * (C2 * (PB H : ℝ) ^ 6 / (X : ℝ)) ^ 2)) ≤
      (4 * Real.log 4 ^ 2 * C3 + 8 * Real.log 4 ^ 2 * C2 ^ 2) * ((X : ℝ) / (d : ℝ)) * (H : ℝ) ^ 2 / Real.log (X : ℝ) := by
    have hlX_pos : 0 < Real.log (X : ℝ) := by linarith only [hlX1]
    have hP_add : (PB H : ℝ) + 1 ≤ 2 * (PB H : ℝ) := by linarith only [hP1r]
    have hfac : (PB H : ℝ) * ((PB H : ℝ) + 1) * ((PB H : ℝ) / (H : ℝ)) ≤ 2 * (PB H : ℝ) ^ 3 / (H : ℝ) := by
      have h1 : (PB H : ℝ) * ((PB H : ℝ) + 1) ≤ (PB H : ℝ) * (2 * (PB H : ℝ)) :=
        mul_le_mul_of_nonneg_left hP_add (by positivity)
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (PB H : ℝ) / (H : ℝ))
      refine h2.trans_eq ?_; ring
    have hsplit : (Real.log 4 * (H : ℝ)) ^ 2 * ((PB H : ℝ) * ((PB H : ℝ) + 1) * ((PB H : ℝ) / (H : ℝ)) *
        (2 * C3 * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 + 4 * (C2 * (PB H : ℝ) ^ 6 / (X : ℝ)) ^ 2)) ≤
        (4 * Real.log 4 ^ 2 * C3) * ((PB H : ℝ) ^ 3 * (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2) +
        (8 * Real.log 4 ^ 2 * C2 ^ 2) * ((PB H : ℝ) ^ 15 * (H : ℝ) / (X : ℝ) ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hfac (by positivity :
          0 ≤ 2 * C3 * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 + 4 * (C2 * (PB H : ℝ) ^ 6 / (X : ℝ)) ^ 2))
        (sq_nonneg (Real.log 4 * (H : ℝ)))
      refine h1.trans_eq ?_
      field_simp [hHpos.ne', hXpos.ne']; ring
    have hcore3 : (d : ℝ) * (PB H : ℝ) ^ 3 * (Real.log (X : ℝ)) ^ 3 ≤ (H : ℝ) := by
      have h1 : (PB H : ℝ) ^ 3 ≤ (3 * Real.log N) ^ (3 * Mexp) := by
        have := pow_le_pow_left₀ (Nat.cast_nonneg _) hP_up 3
        rwa [← pow_mul, mul_comm Mexp 3] at this
      have h2 : (Real.log (X : ℝ)) ^ 3 ≤ (2 * Real.log N) ^ 3 :=
        pow_le_pow_left₀ (by linarith only [hlX1]) hlX_le 3
      have h3 : (d : ℝ) * (PB H : ℝ) ^ 3 * (Real.log (X : ℝ)) ^ 3 ≤
          (Real.log N) ^ A * (3 * Real.log N) ^ (3 * Mexp) * (2 * Real.log N) ^ 3 :=
        mul_le_mul (mul_le_mul hdA h1 (by positivity) (by positivity)) h2 (by positivity) (by positivity)
      exact h3.trans (hP3L4.trans hH_lo)
    have hcore4 : (d : ℝ) * (PB H : ℝ) ^ 15 * Real.log (X : ℝ) ≤ (X : ℝ) ^ 3 * (H : ℝ) := by
      have h1 : (PB H : ℝ) ^ 15 ≤ (3 * Real.log N) ^ (15 * Mexp) := by
        have := pow_le_pow_left₀ (Nat.cast_nonneg _) hP_up 15
        rwa [← pow_mul, mul_comm Mexp 15] at this
      have h2 : (d : ℝ) * (PB H : ℝ) ^ 15 * Real.log (X : ℝ) ≤
          (Real.log N) ^ A * (3 * Real.log N) ^ (15 * Mexp) * (2 * Real.log N) :=
        mul_le_mul (mul_le_mul hdA h1 (by positivity) (by positivity)) hlX_le hlX_pos.le (by positivity)
      have h3 : N ^ 3 ≤ (X : ℝ) ^ 3 := pow_le_pow_left₀ hNpos.le hX_ge_N 3
      have h4 : (X : ℝ) ^ 3 ≤ (X : ℝ) ^ 3 * (H : ℝ) :=
        le_mul_of_one_le_right (by positivity) (by exact_mod_cast (show 1 ≤ H by omega))
      exact h2.trans (hP15.trans (h3.trans h4))
    have ht3 : (4 * Real.log 4 ^ 2 * C3) * ((PB H : ℝ) ^ 3 * (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2) ≤
        (4 * Real.log 4 ^ 2 * C3) * ((X : ℝ) / (d : ℝ)) * (H : ℝ) ^ 2 / Real.log (X : ℝ) := by
      have heq3 : (4 * Real.log 4 ^ 2 * C3) * ((PB H : ℝ) ^ 3 * (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2) =
          ((4 * Real.log 4 ^ 2 * C3) * (H : ℝ) * (X : ℝ) / ((d : ℝ) * Real.log (X : ℝ))) *
            ((d : ℝ) * (PB H : ℝ) ^ 3 * (Real.log (X : ℝ)) ^ 3) := by
        field_simp [hd_pos.ne', hlX_pos.ne']
      rw [heq3]
      have hmul := mul_le_mul_of_nonneg_left hcore3 (by positivity :
        0 ≤ (4 * Real.log 4 ^ 2 * C3) * (H : ℝ) * (X : ℝ) / ((d : ℝ) * Real.log (X : ℝ)))
      refine hmul.trans_eq ?_
      field_simp [hd_pos.ne', hlX_pos.ne']
    have ht4 : (8 * Real.log 4 ^ 2 * C2 ^ 2) * ((PB H : ℝ) ^ 15 * (H : ℝ) / (X : ℝ) ^ 2) ≤
        (8 * Real.log 4 ^ 2 * C2 ^ 2) * ((X : ℝ) / (d : ℝ)) * (H : ℝ) ^ 2 / Real.log (X : ℝ) := by
      have heq4 : (8 * Real.log 4 ^ 2 * C2 ^ 2) * ((PB H : ℝ) ^ 15 * (H : ℝ) / (X : ℝ) ^ 2) =
          ((8 * Real.log 4 ^ 2 * C2 ^ 2) * (H : ℝ) / ((d : ℝ) * (X : ℝ) ^ 2 * Real.log (X : ℝ))) *
            ((d : ℝ) * (PB H : ℝ) ^ 15 * Real.log (X : ℝ)) := by
        field_simp [hd_pos.ne', hXpos.ne', hlX_pos.ne']
      rw [heq4]
      have hmul := mul_le_mul_of_nonneg_left hcore4 (by positivity :
        0 ≤ (8 * Real.log 4 ^ 2 * C2 ^ 2) * (H : ℝ) / ((d : ℝ) * (X : ℝ) ^ 2 * Real.log (X : ℝ)))
      refine hmul.trans_eq ?_
      field_simp [hd_pos.ne', hXpos.ne', hlX_pos.ne']
    have hsum34 : (4 * Real.log 4 ^ 2 * C3 + 8 * Real.log 4 ^ 2 * C2 ^ 2) * ((X : ℝ) / (d : ℝ)) * (H : ℝ) ^ 2 / Real.log (X : ℝ) =
        (4 * Real.log 4 ^ 2 * C3) * ((X : ℝ) / (d : ℝ)) * (H : ℝ) ^ 2 / Real.log (X : ℝ) +
        (8 * Real.log 4 ^ 2 * C2 ^ 2) * ((X : ℝ) / (d : ℝ)) * (H : ℝ) ^ 2 / Real.log (X : ℝ) := by ring
    linarith only [hsplit, ht3, ht4, hsum34]
  have hCveq : Cv * ((X : ℝ) / (d : ℝ)) * (H : ℝ) ^ 2 / Real.log (X : ℝ) =
      (2 * Real.log 4) * ((X : ℝ) / (d : ℝ)) * (H : ℝ) ^ 2 / Real.log (X : ℝ) +
      (2 * C1 ^ 2 * Real.log 4) * ((X : ℝ) / (d : ℝ)) * (H : ℝ) ^ 2 / Real.log (X : ℝ) +
      (4 * Real.log 4 ^ 2 * C3 + 8 * Real.log 4 ^ 2 * C2 ^ 2) * ((X : ℝ) / (d : ℝ)) * (H : ℝ) ^ 2 / Real.log (X : ℝ) := by
    dsimp [Cv]; ring
  linarith only [ht1, ht2, ht34, hCveq]



end KcSpmP
