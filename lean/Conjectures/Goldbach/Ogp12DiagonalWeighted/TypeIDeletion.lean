import Conjectures.Goldbach.Ogp12DiagonalWeighted.TypeIMobius

namespace Conjectures.Goldbach.Ogp12DiagonalWeighted_aux

open Finset ArithmeticFunction Filter
noncomputable section

theorem multiple_sum (N : ℕ) {p : ℕ} (hp : 0 < p) (f : ℕ → ℝ) :
    ∑ n ∈ Icc 1 N with p ∣ n, f n = ∑ n ∈ Icc 1 (N / p), f (p * n) := by
  symm
  refine sum_bij' (fun n _ => p * n) (fun n _ => n / p) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro n hn
    obtain ⟨hn, hN⟩ := mem_Icc.mp hn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp hn, by
      rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp).mp hN⟩, dvd_mul_right _ _⟩
  · intro n hn
    obtain ⟨hn, hd⟩ := mem_filter.mp hn
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp hn).1 hd) hp,
      Nat.div_le_div_right (mem_Icc.mp hn).2⟩
  · exact fun n _ => Nat.mul_div_cancel_left n hp
  · exact fun n hn => Nat.mul_div_cancel' (mem_filter.mp hn).2

lemma rootMu_prime_mul {a b q p n : ℕ} (hp : p.Prime) (hq : p.Coprime q) (hn : 0 < n) :
    rootMu a b q (p * n) = -(roots a b p : ℝ) * rootMu a b (p * q) n := by
  unfold rootMu
  by_cases hc : p.Coprime n
  · have he : (p * n).Coprime q ↔ n.Coprime (p * q) := by
      rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right]
      exact ⟨fun h => ⟨hc.symm, h.2⟩, fun h => ⟨hq, h.2⟩⟩
    simp only [he, isMultiplicative_moebius.map_mul_of_coprime hc,
      moebius_apply_prime hp, roots_mul hp.pos hn hc]
    split <;> push_cast <;> ring
  · have hs : ¬ Squarefree (p * n) := fun h => hc (Nat.coprime_of_squarefree_mul h)
    simp [Nat.coprime_mul_iff_right, show ¬ n.Coprime p from fun h => hc h.symm,
      moebius_eq_zero_of_not_squarefree hs]

def rootMertens (a b q N : ℕ) : ℝ := ∑ n ∈ Icc 1 N, rootMu a b q n

lemma rootMertens_step {a b q p : ℕ} (hp : p.Prime) (hq : p.Coprime q) (N : ℕ) :
    rootMertens a b (p * q) N = rootMertens a b q N + roots a b p * rootMertens a b (p * q) (N / p) := by
  have he : rootMertens a b q N - rootMertens a b (p * q) N =
      ∑ n ∈ Icc 1 N with p ∣ n, rootMu a b q n := by
    rw [rootMertens, rootMertens, ← sum_sub_distrib, sum_filter]
    refine sum_congr rfl fun n _ => ?_
    have hc : n.Coprime p ↔ ¬ p ∣ n := Nat.coprime_comm.trans hp.coprime_iff_not_dvd
    simp only [rootMu, Nat.coprime_mul_iff_right, hc]
    by_cases hd : p ∣ n <;> simp [hd]
  rw [multiple_sum N hp.pos] at he
  have ht : ∑ n ∈ Icc 1 (N / p), rootMu a b q (p * n) =
      -(roots a b p : ℝ) * rootMertens a b (p * q) (N / p) := by
    rw [rootMertens, mul_sum]
    exact sum_congr rfl fun n hn => rootMu_prime_mul hp hq (mem_Icc.mp hn).1
  linarith only [he, ht]

def sieveFactor (p : ℕ) : ℝ := 1 + 6 / (p : ℝ)

def edgeFactor (p : ℕ) : ℝ := if p < 17 then 10 else (p : ℝ) ^ (1 / 4 : ℝ)

lemma sieveFactor_pos (p : ℕ) : 0 < sieveFactor p := by unfold sieveFactor; positivity

lemma edgeFactor_pos {p : ℕ} (hp : 0 < p) : 0 < edgeFactor p := by
  unfold edgeFactor
  split
  · norm_num
  · have : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    positivity

lemma deletion_factors {a b p : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (hp : p.Prime) :
    (p : ℝ) + roots a b p * sieveFactor p ≤ sieveFactor p * p ∧
    (p : ℝ) ^ (3 / 4 : ℝ) + roots a b p * edgeFactor p ≤ edgeFactor p * (p : ℝ) ^ (3 / 4 : ℝ) := by
  have hpos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hr2 : (roots a b p : ℝ) ≤ 2 := by exact_mod_cast roots_prime_le_two ha hb hab hp
  constructor
  · by_cases h2 : p = 2
    · subst p
      have hr1 : (roots a b 2 : ℝ) ≤ 1 := by exact_mod_cast roots_two_le_one ha hb hab
      unfold sieveFactor
      norm_num
      linarith
    · have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by have := hp.two_le; omega)
      refine (add_le_add_right (mul_le_mul_of_nonneg_right hr2 (sieveFactor_pos p).le) _).trans ?_
      unfold sieveFactor
      field_simp
      linarith
  · by_cases h2 : p = 2
    · subst p
      have hr1 : (roots a b 2 : ℝ) ≤ 1 := by exact_mod_cast roots_two_le_one ha hb hab
      have hpow : (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (3 / 4 : ℝ) := by
        have h4 : ((3 / 2 : ℝ) ^ (4 : ℕ)) ≤ (((2 : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ)) := by
          rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
        exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity) h4
      rw [edgeFactor, ite_eq_left (by decide : 2 < 17)]
      nlinarith
    · by_cases h17 : p < 17
      · have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by have := hp.two_le; omega)
        have hpow : (9 / 4 : ℝ) ≤ (p : ℝ) ^ (3 / 4 : ℝ) := by
          have h4 : ((9 / 4 : ℝ) ^ (4 : ℕ)) ≤ (((p : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ)) := by
            rw [← Real.rpow_mul_natCast hpos.le, show (3 / 4 : ℝ) * (4 : ℕ) = (3 : ℕ) by norm_num,
              Real.rpow_natCast]
            have h3 : (3 : ℝ) ^ 3 ≤ (p : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hp3 3
            norm_num at h3 ⊢
            linarith
          exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity) h4
        rw [edgeFactor, ite_eq_left h17]
        nlinarith
      · have hq : (2 : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) := by
          have h4 : (2 : ℝ) ^ (4 : ℕ) ≤ (((p : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ)) := by
            rw [← Real.rpow_mul_natCast hpos.le, show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num, Real.rpow_one]
            exact_mod_cast (show 16 ≤ p by omega)
          exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity) h4
        have hhalf : (2 : ℝ) ≤ (p : ℝ) ^ (1 / 2 : ℝ) := by
          have : ((p : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = (p : ℝ) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_mul_natCast hpos.le]; norm_num
          nlinarith
        have h34 : 2 * (p : ℝ) ^ (1 / 4 : ℝ) ≤ (p : ℝ) ^ (3 / 4 : ℝ) := by
          have : (p : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (1 / 4 : ℝ) = (p : ℝ) ^ (3 / 4 : ℝ) := by
            rw [← Real.rpow_add hpos]; norm_num
          rw [← this]
          exact mul_le_mul_of_nonneg_right hhalf (by positivity)
        rw [edgeFactor, ite_eq_right h17]
        have h1 : (roots a b p : ℝ) * (p : ℝ) ^ (1 / 4 : ℝ) ≤ 2 * (p : ℝ) ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right hr2 (by positivity)
        have h2 : 2 * (p : ℝ) ^ (3 / 4 : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right hq (by positivity)
        linarith

lemma sieveProduct_le {q : ℕ} (hq : 0 < q) :
    ∏ p ∈ q.primeFactors, sieveFactor p ≤ (1 + Real.log q) ^ 6 := by
  have hd (s : Finset ℕ) (hs : s ∈ q.primeFactors.powerset) : ∏ p ∈ s, p ∣ q :=
    dvd_trans (prod_dvd_prod_of_subset _ _ _ (mem_powerset.mp hs)) (Nat.prod_primeFactors_dvd _)
  have hi (s : Finset ℕ) (hs : s ∈ q.primeFactors.powerset) :
      (∏ p ∈ s, p).primeFactors = s := Nat.primeFactors_prod fun _ hp =>
    Nat.prime_of_mem_primeFactors (mem_powerset.mp hs hp)
  calc
    _ ≤ ∏ p ∈ q.primeFactors, (1 + ((p : ℝ)⁻¹)) ^ 6 := by
      refine prod_le_prod₀ (fun p _ => (sieveFactor_pos p).le) fun p _ => ?_
      rw [sieveFactor, div_eq_mul_inv]
      have hx : 0 ≤ ((p : ℝ)⁻¹) := by positivity
      have hdiff : (1 + (p : ℝ)⁻¹) ^ 6 - (1 + 6 * (p : ℝ)⁻¹) =
          ((p : ℝ)⁻¹) ^ 2 * (15 + 20 * (p : ℝ)⁻¹ + 15 * ((p : ℝ)⁻¹) ^ 2 +
            6 * ((p : ℝ)⁻¹) ^ 3 + ((p : ℝ)⁻¹) ^ 4) := by ring
      have hnn : 0 ≤ (1 + (p : ℝ)⁻¹) ^ 6 - (1 + 6 * (p : ℝ)⁻¹) := by rw [hdiff]; positivity
      linarith
    _ ≤ _ := by
      rw [prod_pow, prod_one_add]
      apply pow_le_pow_left₀ (by positivity)
      have hh := harmonic_le_one_add_log q
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hh
      refine le_trans ?_ hh
      refine sum_le_sum_of_injOn (fun s => ∏ p ∈ s, p) ?_ ?_ ?_ (fun _ _ _ => by positivity)
      · intro s hs t ht he
        exact (hi s hs).symm.trans ((congrArg Nat.primeFactors he).trans (hi t ht))
      · intro n hn
        obtain ⟨s, hs, rfl⟩ := mem_image.mp hn
        exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (hd s hs) hq, Nat.le_of_dvd hq (hd s hs)⟩
      · intro s _; simp [prod_inv_distrib]

lemma edgeProduct_le {q : ℕ} (hq : 0 < q) :
    ∏ p ∈ q.primeFactors, edgeFactor p ≤ (10 : ℝ) ^ 17 * (q : ℝ) ^ (1 / 4 : ℝ) := by
  calc
    _ ≤ ∏ p ∈ q.primeFactors, (if p < 17 then (10 : ℝ) else 1) * (p : ℝ) ^ (1 / 4 : ℝ) := by
      refine prod_le_prod₀ (fun p hp => (edgeFactor_pos (Nat.prime_of_mem_primeFactors hp).pos).le) fun p hp => ?_
      have ho : (1 : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) :=
        Real.one_le_rpow (Nat.one_le_cast.mpr (Nat.prime_of_mem_primeFactors hp).pos) (by norm_num)
      unfold edgeFactor
      split <;> linarith
    _ ≤ _ := by
      rw [prod_mul_distrib, ← prod_filter, prod_const]
      have hsub : (q.primeFactors.filter (fun p => p < 17)) ⊆ range 17 :=
        fun p hp => mem_range.mpr (mem_filter.mp hp).2
      have hc := card_le_card hsub
      rw [card_range] at hc
      have hprod : ∏ p ∈ q.primeFactors, (p : ℝ) ^ (1 / 4 : ℝ) = ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
        suffices ∀ S : Finset ℕ, ∏ p ∈ S, (p : ℝ) ^ (1 / 4 : ℝ) = ((∏ p ∈ S, p : ℕ) : ℝ) ^ (1 / 4 : ℝ) from
          this q.primeFactors
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | insert p s hps ih =>
          rw [prod_insert hps, prod_insert hps, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ih]
      rw [hprod]
      exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hc)
        (Real.rpow_le_rpow (by positivity)
          (Nat.cast_le.mpr (Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q))) (by norm_num))
        (by positivity) (by positivity)

lemma deletion_absorb {P R A B D : ℝ} (hp : 0 < P) (_hr : 0 ≤ R) (_ha : 0 ≤ A)
    (hb : 0 ≤ B) (hd : 0 ≤ D) (he : P + R * A ≤ A * P) :
    B * D + R * (A * B * (D / P)) ≤ A * B * D := by
  field_simp
  linarith only [mul_le_mul_of_nonneg_right he (mul_nonneg hb hd)]

theorem deletion_bound {a b : ℕ} (ha0 : 0 < a) (hb0 : 0 < b) (hab : a.Coprime b)
    {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : ∀ N : ℕ, |rootMertens a b 1 N| ≤ A * N + B * (N : ℝ) ^ (3 / 4 : ℝ))
    (q : ℕ) (hq : 0 < q) (N : ℕ) :
    |rootMertens a b q N| ≤ (∏ p ∈ q.primeFactors, sieveFactor p) * A * N +
      (∏ p ∈ q.primeFactors, edgeFactor p) * B * (N : ℝ) ^ (3 / 4 : ℝ) := by
  induction q using induction_on_primes generalizing N with
  | zero => omega
  | one => simpa using h N
  | prime_mul p q hp ih =>
    have hq' : 0 < q := Nat.pos_of_mul_pos_left hq
    rw [Nat.primeFactors_mul hp.ne_zero hq'.ne', hp.primeFactors, singleton_union]
    by_cases hc : p.Coprime q
    · have hn : p ∉ q.primeFactors := fun h => hp.coprime_iff_not_dvd.mp hc
        (Nat.dvd_of_mem_primeFactors h)
      rw [prod_insert hn, prod_insert hn]
      have hs := prod_pos (s := q.primeFactors) fun p _ => sieveFactor_pos p
      have ht := prod_pos (s := q.primeFactors) fun p hp' => edgeFactor_pos (Nat.prime_of_mem_primeFactors hp').pos
      have hpos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
      have hsp := sieveFactor_pos p
      have hep := edgeFactor_pos hp.pos
      induction N using Nat.strong_induction_on with
      | ind N rec =>
        by_cases hz : N = 0
        · simp [hz, rootMertens]
        have hrec := rec (N / p) (Nat.div_lt_self (Nat.pos_of_ne_zero hz) hp.one_lt)
        rw [rootMertens_step hp hc N]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, Nat.abs_cast]
        refine (add_le_add (ih hq' N) (mul_le_mul_of_nonneg_left hrec (by positivity))).trans ?_
        rw [mul_add, add_add_add_comm, mul_assoc (sieveFactor p), mul_assoc (edgeFactor p)]
        apply add_le_add
        · refine le_trans ?_ (deletion_absorb hpos (Nat.cast_nonneg _) hsp.le
            (mul_nonneg hs.le ha) (Nat.cast_nonneg N) (deletion_factors ha0 hb0 hab hp).1)
          gcongr; exact Nat.cast_div_le
        · refine le_trans ?_ (deletion_absorb (Real.rpow_pos_of_pos hpos (3 / 4 : ℝ))
            (Nat.cast_nonneg _) hep.le (mul_nonneg ht.le hb) (Real.rpow_nonneg (Nat.cast_nonneg N) _)
            (deletion_factors ha0 hb0 hab hp).2)
          rw [← Real.div_rpow (Nat.cast_nonneg N) hpos.le]
          gcongr; exact Nat.cast_div_le
    · have hd : p ∣ q := not_not.mp (fun h => hc (hp.coprime_iff_not_dvd.mpr h))
      have he : rootMertens a b (p * q) N = rootMertens a b q N := by
        refine sum_congr rfl fun n _ => ?_
        have he : n.Coprime (p * q) ↔ n.Coprime q := by
          rw [Nat.coprime_mul_iff_right]
          exact ⟨And.right, fun h => ⟨h.of_dvd_right hd, h⟩⟩
        simp only [rootMu, he]
      rw [he, insert_eq_of_mem (Nat.mem_primeFactors.mpr ⟨hp, hd, hq'.ne'⟩)]
      exact ih hq' N

lemma rootMertens_one_coarse (a b N : ℕ) : |rootMertens a b 1 N| ≤ (N : ℝ) ^ 2 := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have he : (N : ℝ) ^ 2 = ∑ _n ∈ Icc 1 N, (N : ℝ) := by simp [sq, Nat.card_Icc]
  rw [he]
  refine sum_le_sum fun n hn => ?_
  rw [rootMu, ite_eq_left (Nat.coprime_one_right n), abs_mul, Nat.abs_cast]
  have hμ : |(moebius n : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := n)
  refine (mul_le_of_le_one_left (by positivity) hμ).trans ?_
  exact Nat.cast_le.mpr (((card_filter_le _ _).trans_eq (card_range n)).trans (mem_Icc.mp hn).2)

set_option maxHeartbeats 600000 in
theorem rootMertens_uniform {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (J : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 0 < q →
      (q : ℝ) ≤ (N : ℝ) ^ (4 / 9 : ℝ) → |rootMertens a b q N| ≤ N / Real.log N ^ J := by
  let L := J + 7
  have hb1 : ∀ᶠ X : ℝ in atTop, ∀ Y : ℝ, X ^ (1 / 64 : ℝ) ≤ Y →
      |rootMertens a b 1 ⌊Y⌋₊| ≤ Y / Real.log Y ^ L := by
    obtain ⟨T, ht⟩ := eventually_atTop.1 (rootMu_saving_one ha hb hab L)
    filter_upwards [eventually_gt_atTop 0,
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 64)).eventually (eventually_ge_atTop T)]
      with X hx hX
    intro Y hy
    exact ht Y (hX.trans hy) _ (Nat.floor_le ((Real.rpow_nonneg hx.le _).trans hy))
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hnat.eventually hb1, hnat.eventually (log_large (128 * 64 ^ L)),
    hnat.eventually (power_saving (by norm_num : ((4 / 9) * (1 / 4) + 1 / 64 * 2 + 3 / 4 : ℝ) < 1)
      (2 * 10 ^ 17) 0 J), eventually_gt_atTop 1] with N hN hl hsave hn
  intro q hq hqN
  let X : ℝ := N
  change 128 * (64 : ℝ) ^ L ≤ Real.log X at hl
  have hx : 1 < X := Nat.one_lt_cast.mpr hn
  have hx0 : 0 < X := by linarith
  have hlog := Real.log_pos hx
  have hl1 : 1 ≤ Real.log X := by linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 64) (n := L)]
  let Y := X ^ (1 / 64 : ℝ)
  have hy : 1 ≤ Y := Real.one_le_rpow hx.le (by norm_num)
  have hly : Real.log Y = 1 / 64 * Real.log X := Real.log_rpow hx0 _
  have hly' : 0 < Real.log Y := by rw [hly]; positivity
  have hbase (M : ℕ) : |rootMertens a b 1 M| ≤ 1 / Real.log Y ^ L * M + Y ^ 2 * (M : ℝ) ^ (3 / 4 : ℝ) := by
    rcases le_total Y (M : ℝ) with hm | hm
    · have hh := hN M hm
      rw [Nat.floor_natCast] at hh
      refine hh.trans (le_add_of_le_of_nonneg ?_ (by positivity))
      rw [div_mul_eq_mul_div, one_mul]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hly'.le (Real.log_le_log (by linarith) hm) _)
    · by_cases hz : M = 0
      · simp [hz, rootMertens]
      have ht : 1 ≤ (M : ℝ) ^ (3 / 4 : ℝ) :=
        Real.one_le_rpow (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hz)) (by norm_num)
      exact (rootMertens_one_coarse a b M).trans (le_add_of_nonneg_of_le (by positivity)
        ((pow_le_pow_left₀ (by positivity) hm 2).trans (le_mul_of_one_le_right (by positivity) ht)))
  have hqX : (q : ℝ) ≤ X := hqN.trans ((Real.rpow_le_rpow_of_exponent_le hx.le
    (by norm_num : (4 / 9 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have hlogq := Real.log_le_log (Nat.cast_pos.mpr hq) hqX
  have hq1 : 0 ≤ Real.log q := Real.log_nonneg (Nat.one_le_cast.mpr hq)
  refine (deletion_bound ha hb hab (by positivity) (by positivity) hbase q hq N).trans ?_
  have hs : (∏ p ∈ q.primeFactors, sieveFactor p) * (1 / Real.log Y ^ L) * X ≤
      X / Real.log X ^ J / 2 := by
    have hc := (sieveProduct_le hq).trans (pow_le_pow_left₀ (by positivity)
      (by linarith : 1 + Real.log q ≤ 2 * Real.log X) 6)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc
      (by positivity : 0 ≤ 1 / Real.log Y ^ L)) hx0.le).trans ?_
    rw [hly, mul_pow, mul_pow, one_div_pow, show Real.log X ^ L = Real.log X ^ J * Real.log X ^ 7 from pow_add _ _ _]
    field_simp
    linarith only [hl]
  have ht : (∏ p ∈ q.primeFactors, edgeFactor p) * Y ^ 2 * X ^ (3 / 4 : ℝ) ≤
      X / Real.log X ^ J / 2 := by
    have hq14 : (q : ℝ) ^ (1 / 4 : ℝ) ≤ X ^ ((4 / 9 : ℝ) * (1 / 4 : ℝ)) := by
      rw [Real.rpow_mul hx0.le]
      exact Real.rpow_le_rpow (Nat.cast_nonneg q) hqN (by norm_num)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ((edgeProduct_le hq).trans
      (mul_le_mul_of_nonneg_left hq14 (by positivity))) (sq_nonneg Y)) (Real.rpow_nonneg hx0.le _)).trans ?_
    change 2 * (10 : ℝ) ^ 17 * Real.log X ^ 0 * X ^ ((4 / 9) * (1 / 4) + 1 / 64 * 2 + 3 / 4 : ℝ) ≤ _ at hsave
    have hY2 : Y ^ 2 = X ^ (1 / 64 * 2 : ℝ) := by
      dsimp [Y]; rw [← Real.rpow_mul_natCast hx0.le]; norm_num
    rw [Real.rpow_add hx0, Real.rpow_add hx0, ← hY2] at hsave
    unfold X at *
    linarith only [hsave]
  exact (add_le_add hs ht).trans_eq (add_halves _)

end
end Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
