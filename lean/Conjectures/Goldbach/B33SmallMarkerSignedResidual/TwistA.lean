import Mathlib
import Conjectures.Goldbach.GmSmoothedExplicitFormula

section TwistedGRHResidueSection

open Complex Finset
open scoped BigOperators

namespace TwistedGRHResidue

lemma sum_char_mul_conj {q : ℕ} [NeZero q] (r : ZMod q) {s : ZMod q} (hs : IsUnit s) :
    ∑ χ : DirichletCharacter ℂ q, χ r * (starRingEnd ℂ) (χ s) =
      if r = s then (q.totient : ℂ) else 0 := by
  have h1 : ∀ χ : DirichletCharacter ℂ q, χ r * (starRingEnd ℂ) (χ s) = χ (Ring.inverse s * r) := by
    intro χ
    have : (starRingEnd ℂ) (χ s) = χ (Ring.inverse s) := by
      have h := MulChar.star_apply' χ s
      rw [MulChar.inv_apply] at h
      simpa using h
    rw [this, ← map_mul, mul_comm]
  simp_rw [h1]
  rw [DirichletCharacter.sum_characters_eq]
  congr 1
  apply propext
  constructor
  · intro h
    have := congrArg (fun t => s * t) h
    simp only [mul_one] at this
    rw [← mul_assoc, Ring.mul_inverse_cancel s hs, one_mul] at this
    exact this
  · rintro rfl
    exact Ring.inverse_mul_cancel r hs

lemma parseval {q : ℕ} [NeZero q] (A : ZMod q → ℂ) :
    ∑ χ : DirichletCharacter ℂ q, ‖∑ r, A r * χ r‖ ^ 2 =
      (q.totient : ℝ) * ∑ r ∈ univ.filter IsUnit, ‖A r‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  have hsq : ∀ z : ℂ, ((‖z‖ : ℂ)) ^ 2 = z * (starRingEnd ℂ) z := by
    intro z; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
  simp_rw [hsq]
  have hexp : ∀ χ : DirichletCharacter ℂ q,
      (∑ r, A r * χ r) * (starRingEnd ℂ) (∑ r, A r * χ r) =
        ∑ r, ∑ s, A r * (starRingEnd ℂ) (A s) * (χ r * (starRingEnd ℂ) (χ s)) := by
    intro χ
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul]; ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (γ := DirichletCharacter ℂ q)]
  have hinner : ∀ r s : ZMod q,
      ∑ χ : DirichletCharacter ℂ q, A r * (starRingEnd ℂ) (A s) * (χ r * (starRingEnd ℂ) (χ s)) =
        if IsUnit s ∧ r = s then (q.totient : ℂ) * (A r * (starRingEnd ℂ) (A s)) else 0 := by
    intro r s
    rw [← Finset.mul_sum]
    by_cases hs : IsUnit s
    · rw [sum_char_mul_conj r hs]
      by_cases hrs : r = s
      · simp [hs, hrs]; ring
      · simp [hs, hrs]
    · have : ∀ χ : DirichletCharacter ℂ q, χ s = 0 := fun χ => MulChar.map_nonunit χ hs
      simp [this, hs]
  simp_rw [hinner]
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : IsUnit r
  · rw [Finset.sum_eq_single r]
    · simp [hr]
    · intro s _ hsr
      rw [if_neg]; rintro ⟨-, rfl⟩; exact hsr rfl
    · intro h; exact absurd (Finset.mem_univ r) h
  · rw [if_neg hr]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [if_neg]; rintro ⟨hs, rfl⟩; exact hr hs

lemma card_units_filter {q : ℕ} [NeZero q] :
    ((univ : Finset (ZMod q)).filter IsUnit).card = q.totient := by
  have : (univ.filter (IsUnit : ZMod q → Prop)) =
      (univ : Finset (ZMod q)ˣ).map ⟨Units.val, Units.val_injective⟩ := by
    ext x; simp [IsUnit]
  rw [this, card_map, card_univ, ZMod.card_units_eq_totient]

noncomputable def ex (t : ℝ) : ℂ := Complex.exp (↑(2 * Real.pi * t) * Complex.I)

lemma norm_ex (t : ℝ) : ‖ex t‖ = 1 := by
  unfold ex; rw [Complex.norm_exp_ofReal_mul_I]

lemma ex_add (s t : ℝ) : ex (s + t) = ex s * ex t := by
  unfold ex; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma ex_int (k : ℤ) : ex k = 1 := by
  unfold ex
  rw [Complex.exp_eq_one_iff]; exact ⟨k, by push_cast; ring⟩

lemma ex_add_int (t : ℝ) (k : ℤ) : ex (t + k) = ex t := by
  rw [ex_add, ex_int, mul_one]

lemma ex_nat_mul (n : ℕ) (t : ℝ) : ex (n * t) = ex t ^ n := by
  induction n with
  | zero => simp [ex]
  | succ n ih => rw [pow_succ, ← ih, ← ex_add]; congr 1; push_cast; ring

lemma ex_eq_one_iff (t : ℝ) : ex t = 1 ↔ ∃ k : ℤ, t = k := by
  unfold ex
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h2 : ((t : ℂ)) * (2 * Real.pi * Complex.I) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [← hk]; push_cast; ring
    have := mul_right_cancel₀ hpi h2
    exact_mod_cast this
  · rintro ⟨k, rfl⟩; exact ⟨k, by push_cast; ring⟩

lemma geom_ex_zero (m : ℕ) (t : ℝ) (hm : ∃ k : ℤ, (m : ℝ) * t = k) (hne : ¬ ∃ k : ℤ, t = k) :
    ∑ n ∈ range m, ex (n * t) = 0 := by
  have hz : ex t ≠ 1 := fun h => hne ((ex_eq_one_iff t).mp h)
  have hzm : ex t ^ m = 1 := by
    obtain ⟨k, hk⟩ := hm; rw [← ex_nat_mul, hk, ex_int]
  simp_rw [ex_nat_mul]
  rw [geom_sum_eq hz, hzm, sub_self, zero_div]

lemma unit_exp_sum_zero (p : ℕ) (hp : p.Prime) (a : ℤ) (ha : ¬ (p : ℤ) ∣ a) :
    ∑ n ∈ (range (p ^ 2)).filter (fun n => ¬ p ∣ n), ex (n * ((a : ℝ) / (p ^ 2 : ℕ))) = 0 := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hfull : ∑ n ∈ range (p ^ 2), ex (n * ((a : ℝ) / (p ^ 2 : ℕ))) = 0 := by
    apply geom_ex_zero
    · refine ⟨a, ?_⟩; push_cast; field_simp
    · rintro ⟨k, hk⟩
      apply ha
      refine ⟨p * k, ?_⟩
      have : (a : ℝ) = (p : ℝ) ^ 2 * k := by
        push_cast at hk; field_simp at hk; linarith
      have : (a : ℝ) = ((p * (p * k) : ℤ) : ℝ) := by push_cast; rw [this]; ring
      exact_mod_cast this
  have hmult : ∑ n ∈ (range (p ^ 2)).filter (fun n => p ∣ n), ex (n * ((a : ℝ) / (p ^ 2 : ℕ))) = 0 := by
    have himg : (range (p ^ 2)).filter (fun n => p ∣ n) = (range p).image (fun s => p * s) := by
      ext n; simp only [mem_filter, mem_range, mem_image]
      constructor
      · rintro ⟨hn, s, rfl⟩
        refine ⟨s, ?_, rfl⟩
        have : p * s < p * p := by nlinarith
        exact Nat.lt_of_mul_lt_mul_left this
      · rintro ⟨s, hs, rfl⟩
        exact ⟨by nlinarith, dvd_mul_right p s⟩
    rw [himg, sum_image (fun x _ y _ h => mul_right_injective₀ hp.ne_zero h)]
    have : ∀ s : ℕ, ex (((p * s : ℕ) : ℝ) * ((a : ℝ) / (p ^ 2 : ℕ))) = ex (s * ((a : ℝ) / p)) := by
      intro s; congr 1; push_cast; field_simp
    simp_rw [this]
    apply geom_ex_zero
    · exact ⟨a, by field_simp⟩
    · rintro ⟨k, hk⟩
      apply ha
      refine ⟨k, ?_⟩
      have : (a : ℝ) = p * k := by field_simp at hk; linarith
      exact_mod_cast this
  have hsplit := sum_filter_add_sum_filter_not (range (p ^ 2)) (fun n => p ∣ n)
    (fun n : ℕ => ex (n * ((a : ℝ) / (p ^ 2 : ℕ))))
  rw [hfull, hmult, zero_add] at hsplit
  exact hsplit

lemma pp_part_le (p : ℕ) (hp : p.Prime) (N : ℕ) :
    ∑ n ∈ (range N).filter (fun n => p ∣ n), (ArithmeticFunction.vonMangoldt n) ≤ Real.log N := by
  rcases Nat.lt_or_ge N 2 with hN | hN
  · have h0 : ∑ n ∈ (range N).filter (fun n => p ∣ n), (ArithmeticFunction.vonMangoldt n) = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      simp only [mem_filter, mem_range] at hn
      have : n = 0 := by omega
      subst this; simp
    rw [h0]; exact Real.log_natCast_nonneg N
  set K := Nat.log p (N - 1)
  have hpK : p ^ K ≤ N - 1 := Nat.pow_log_le_self p (by omega)
  have hsub : ((range N).filter (fun n => p ∣ n)).filter (fun n => (ArithmeticFunction.vonMangoldt n) ≠ 0) ⊆ (p ^ K).divisors := by
    intro n hn
    simp only [mem_filter, mem_range] at hn
    obtain ⟨⟨hnN, hpn⟩, hΛ⟩ := hn
    rw [ArithmeticFunction.vonMangoldt_ne_zero_iff, isPrimePow_nat_iff] at hΛ
    obtain ⟨p', k, hp', hk, rfl⟩ := hΛ
    have : p = p' := (Nat.prime_dvd_prime_iff_eq hp hp').mp (hp.dvd_of_dvd_pow hpn)
    subst this
    rw [Nat.mem_divisors]
    refine ⟨Nat.pow_dvd_pow p (Nat.le_log_of_pow_le hp.one_lt (by omega)), pow_ne_zero K hp.ne_zero⟩
  calc ∑ n ∈ (range N).filter (fun n => p ∣ n), (ArithmeticFunction.vonMangoldt n)
      = ∑ n ∈ ((range N).filter (fun n => p ∣ n)).filter (fun n => (ArithmeticFunction.vonMangoldt n) ≠ 0), (ArithmeticFunction.vonMangoldt n) := by
        rw [sum_filter_ne_zero]
    _ ≤ ∑ n ∈ (p ^ K).divisors, (ArithmeticFunction.vonMangoldt n) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = Real.log (p ^ K : ℕ) := ArithmeticFunction.vonMangoldt_sum
    _ ≤ Real.log N := by
        apply Real.log_le_log (by exact_mod_cast pow_pos hp.pos K)
        exact_mod_cast (show p ^ K ≤ N by omega)

lemma card_chars (q : ℕ) [NeZero q] :
    (univ : Finset (DirichletCharacter ℂ q)).card = q.totient := by
  rw [card_univ, ← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]

lemma mean_bound {q : ℕ} [NeZero q] (A e : ZMod q → ℂ)
    (he1 : ∀ r, IsUnit r → ‖e r‖ = 1) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ‖∑ r, A r * χ r‖ ≤ B) :
    ‖∑ r ∈ univ.filter IsUnit, A r * e r‖ ≤ Real.sqrt q.totient * B +
      ‖(∑ r ∈ univ.filter IsUnit, A r) / (q.totient : ℂ)‖ * ‖∑ r ∈ univ.filter IsUnit, e r‖ := by
  classical
  set U : Finset (ZMod q) := univ.filter IsUnit with hU
  have hUcard : U.card = q.totient := by rw [hU, card_units_filter]
  have hm0 : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hm0' : (q.totient : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
  set Abar : ℂ := (∑ r ∈ U, A r) / (q.totient : ℂ) with hAbar
  set A' : ZMod q → ℂ := fun r => if IsUnit r then A r - Abar else 0 with hA'
  have hS : ∑ r ∈ U, A r * e r = ∑ r ∈ U, A' r * e r + Abar * ∑ r ∈ U, e r := by
    have h : ∑ r ∈ U, A' r * e r = ∑ r ∈ U, A r * e r - Abar * ∑ r ∈ U, e r := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hu : IsUnit r := (Finset.mem_filter.mp hr).2
      simp only [hA', if_pos hu]; ring
    rw [h]; ring
  have hhat : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∑ r, A' r * χ r = ∑ r, A r * χ r := by
    intro χ hχ
    have h0 : ∑ r, χ r = 0 := MulChar.sum_eq_zero_of_ne_one hχ
    have h : ∀ r, A' r * χ r = A r * χ r - Abar * χ r := by
      intro r; by_cases hu : IsUnit r
      · simp only [hA', if_pos hu]; ring
      · simp only [hA', if_neg hu, MulChar.map_nonunit χ hu]; ring
    simp_rw [h]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h0, mul_zero, sub_zero]
  have hhat1 : ∑ r, A' r * (1 : DirichletCharacter ℂ q) r = 0 := by
    have h : ∀ r, A' r * (1 : DirichletCharacter ℂ q) r = if IsUnit r then A r - Abar else 0 := by
      intro r; by_cases hu : IsUnit r
      · simp only [hA', if_pos hu, MulChar.one_apply hu, mul_one]
      · simp only [hA', if_neg hu, zero_mul]
    simp_rw [h]
    rw [← Finset.sum_filter, ← hU, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hUcard,
      hAbar]
    field_simp
    ring
  have hsum : ∑ χ : DirichletCharacter ℂ q, ‖∑ r, A' r * χ r‖ ^ 2 ≤ q.totient * B ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ q)), hhat1,
      norm_zero, sq, mul_zero, zero_add]
    calc ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q), ‖∑ r, A' r * χ r‖ ^ 2
        ≤ ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q), B ^ 2 := by
          refine Finset.sum_le_sum fun χ hχ => ?_
          have hχ1 : χ ≠ 1 := Finset.ne_of_mem_erase hχ
          rw [hhat χ hχ1]
          exact pow_le_pow_left₀ (norm_nonneg _) (hB χ hχ1) 2
      _ = ((univ.erase (1 : DirichletCharacter ℂ q)).card : ℝ) * B ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ q.totient * B ^ 2 := by
          gcongr
          have := Finset.card_erase_le (s := (univ : Finset (DirichletCharacter ℂ q))) (a := 1)
          rw [card_chars] at this
          exact_mod_cast this
  have hvar : ∑ r ∈ U, ‖A' r‖ ^ 2 ≤ B ^ 2 := by
    have hP := parseval A'
    rw [hP] at hsum
    exact le_of_mul_le_mul_left hsum hm0
  have hnn : 0 ≤ ∑ r ∈ U, ‖A' r‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hdev : ‖∑ r ∈ U, A' r * e r‖ ≤ Real.sqrt q.totient * B := by
    calc ‖∑ r ∈ U, A' r * e r‖ ≤ ∑ r ∈ U, ‖A' r‖ := by
          refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun r hr => ?_))
          rw [norm_mul, he1 r (Finset.mem_filter.mp hr).2, mul_one]
      _ ≤ Real.sqrt q.totient * B := by
          have h1 : (∑ r ∈ U, ‖A' r‖) ^ 2 ≤ U.card * ∑ r ∈ U, ‖A' r‖ ^ 2 :=
            sq_sum_le_card_mul_sum_sq
          rw [hUcard] at h1
          have h2 : (∑ r ∈ U, ‖A' r‖) ^ 2 ≤ (Real.sqrt q.totient * B) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hm0.le]
            calc _ ≤ _ := h1
              _ ≤ (q.totient : ℝ) * B ^ 2 := by gcongr
          exact (pow_le_pow_iff_left₀ hnn (by positivity) (by norm_num)).mp h2
  rw [hS]
  refine (norm_add_le _ _).trans (add_le_add hdev (le_of_eq (norm_mul _ _)))

def BigQBound : Prop :=
  ∀ (x2 : ℝ) (x3 : ℕ) [x4 : NeZero x3] (x5 : DirichletCharacter ℂ x3), (10 : ℝ) ^ (8 : ℕ) ≤ x2 →
    (3 : ℕ) ≤ x3 → (↑x3 : ℝ) ≤ x2 → x5 ≠ (1 : DirichletCharacter ℂ x3) →
    ‖∑ x10 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊, ↑(ArithmeticFunction.vonMangoldt x10) * x5 ↑x10‖ ≤
      √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) +
        (3 / 4 : ℝ) * Real.log x2 + (2 : ℝ) * Real.log ↑x3)

lemma log_ge_18 {x : ℝ} (hx : (10 : ℝ) ^ (8 : ℕ) ≤ x) : (18 : ℝ) ≤ Real.log x := by
  have h26 : (2 : ℝ) ^ (26 : ℕ) ≤ x := le_trans (by norm_num) hx
  have := Real.log_le_log (by positivity) h26
  rw [Real.log_pow] at this
  push_cast at this
  linarith [Real.log_two_gt_d9]

lemma char_sum_range_big (hB : BigQBound) {q M : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 3 ≤ q) (hM : 10 ^ 8 + 1 ≤ M) (hqM : q < M) (hχ : χ ≠ 1) :
    ‖∑ n ∈ range M, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ n‖ ≤
      Real.sqrt M * Real.log M ^ 2 / 2 := by
  have hMR : (10 : ℝ) ^ (8 : ℕ) + 1 ≤ (M : ℝ) := by exact_mod_cast hM
  set x : ℝ := (M : ℝ) - 1 / 2 with hx
  have hM1 : 1 ≤ M := by omega
  have hcast : (((M - 1 : ℕ)) : ℝ) = (M : ℝ) - 1 := by rw [Nat.cast_sub hM1]; simp
  have hfloor : ⌊x⌋₊ = M - 1 := by
    rw [Nat.floor_eq_iff (by rw [hx]; linarith)]
    rw [hcast, hx]
    constructor <;> linarith
  have hx8 : (10 : ℝ) ^ (8 : ℕ) ≤ x := by rw [hx]; linarith
  have hqx : (q : ℝ) ≤ x := by
    have : (q : ℝ) ≤ (M : ℝ) - 1 := by
      have h1 : q ≤ M - 1 := by omega
      have h2 : ((q : ℕ) : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := by exact_mod_cast h1
      rwa [hcast] at h2
    rw [hx]; linarith
  have htool := hB x q χ hx8 hq hqx hχ
  rw [hfloor] at htool
  have hrange : ∑ n ∈ range M, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ n =
      ∑ n ∈ Finset.Icc 1 (M - 1), ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ n := by
    have h1 : range M = insert 0 (Finset.Icc 1 (M - 1)) := by
      ext n; simp only [mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [h1, Finset.sum_insert (by simp)]
    simp
  rw [hrange]
  refine htool.trans ?_

  have hx0 : 0 < x := by linarith [show (0 : ℝ) < 10 ^ (8 : ℕ) by positivity]
  have hxM : x ≤ M := by rw [hx]; linarith
  have hℓ : (18 : ℝ) ≤ Real.log x := log_ge_18 hx8
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hlq0 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (show 1 ≤ q by omega))
  have hlq : Real.log q ≤ Real.log x := Real.log_le_log hq0 hqx
  have hpi : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
  set ℓ := Real.log x with hℓdef
  have hbr : ℓ ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log q * ℓ / ((2 : ℝ) * Real.pi) +
      (3 / 4 : ℝ) * ℓ + (2 : ℝ) * Real.log q ≤ ℓ ^ 2 / 2 := by
    have h1 : ℓ ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) ≤ ℓ ^ 2 / 24 := by
      apply div_le_div_of_nonneg_left (sq_nonneg ℓ) (by norm_num); linarith
    have h2 : Real.log q * ℓ / ((2 : ℝ) * Real.pi) ≤ ℓ ^ 2 / 6 := by
      have hlq : Real.log q * ℓ ≤ ℓ ^ 2 := by nlinarith
      calc Real.log q * ℓ / ((2 : ℝ) * Real.pi) ≤ ℓ ^ 2 / ((2 : ℝ) * Real.pi) :=
            div_le_div_of_nonneg_right hlq (by positivity)
        _ ≤ ℓ ^ 2 / 6 := by
            apply div_le_div_of_nonneg_left (sq_nonneg ℓ) (by norm_num); linarith
    have h3 : (3 / 4 : ℝ) * ℓ + (2 : ℝ) * Real.log q ≤ ℓ ^ 2 / 6 := by nlinarith
    linarith
  have hsx : Real.sqrt x ≤ Real.sqrt M := Real.sqrt_le_sqrt hxM
  have hlx : ℓ ≤ Real.log M := Real.log_le_log hx0 hxM
  calc √x * (ℓ ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log q * ℓ / ((2 : ℝ) * Real.pi) +
        (3 / 4 : ℝ) * ℓ + (2 : ℝ) * Real.log q)
      ≤ Real.sqrt x * (ℓ ^ 2 / 2) := mul_le_mul_of_nonneg_left hbr (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt M * (Real.log M ^ 2 / 2) := by
        apply mul_le_mul hsx _ (by positivity) (Real.sqrt_nonneg _)
        have : ℓ ^ 2 ≤ Real.log M ^ 2 := pow_le_pow_left₀ (by linarith) hlx 2
        linarith
    _ = Real.sqrt M * Real.log M ^ 2 / 2 := by ring

lemma card_primeFactors_le (q : ℕ) (hq : 1 ≤ q) :
    (q.primeFactors.card : ℝ) ≤ Real.log (q : ℝ) / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hlog2, ← Real.log_pow]
  have hpow_le_q : 2 ^ q.primeFactors.card ≤ q := by
    have h1' : 2 ^ q.primeFactors.card = ∏ _p ∈ q.primeFactors, 2 := by
      rw [Finset.prod_const]
    have h2' : ∏ _p ∈ q.primeFactors, 2 ≤ ∏ p ∈ q.primeFactors, p :=
      Finset.prod_le_prod' (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    have h3' : ∏ p ∈ q.primeFactors, p ≤ q :=
      Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd q)
    omega
  have hpow_le_qR : (2 : ℝ) ^ q.primeFactors.card ≤ (q : ℝ) := by exact_mod_cast hpow_le_q
  exact Real.log_le_log (by positivity) hpow_le_qR

lemma nonunit_part_le {q : ℕ} (hq : 1 ≤ q) (M : ℕ) :
    ∑ n ∈ (range M).filter (fun n => ¬ n.Coprime q), ArithmeticFunction.vonMangoldt n ≤
      (Real.log q / Real.log 2) * Real.log M := by
  have hnn : ∀ n, 0 ≤ ArithmeticFunction.vonMangoldt n := fun n => ArithmeticFunction.vonMangoldt_nonneg
  have h1 : ∑ n ∈ (range M).filter (fun n => ¬ n.Coprime q), ArithmeticFunction.vonMangoldt n ≤
      ∑ p ∈ q.primeFactors, ∑ n ∈ (range M).filter (fun n => p ∣ n), ArithmeticFunction.vonMangoldt n := by
    rw [Finset.sum_filter]
    have h : ∀ p ∈ q.primeFactors, ∑ n ∈ (range M).filter (fun n => p ∣ n),
        ArithmeticFunction.vonMangoldt n =
        ∑ n ∈ range M, if p ∣ n then ArithmeticFunction.vonMangoldt n else 0 :=
      fun p _ => Finset.sum_filter _ _
    rw [Finset.sum_congr rfl h, Finset.sum_comm]
    refine Finset.sum_le_sum fun n _ => ?_
    have hRnn : 0 ≤ ∑ p' ∈ q.primeFactors,
        (if p' ∣ n then ArithmeticFunction.vonMangoldt n else 0) :=
      Finset.sum_nonneg fun p' _ => ite_nonneg (hnn n) le_rfl
    by_cases hnc : n.Coprime q
    · rw [if_neg (not_not.mpr hnc)]; exact hRnn
    · rw [if_pos hnc]
      obtain ⟨p, hp, hpn, hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
      have hpmem : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpq, by omega⟩
      have hle := Finset.single_le_sum
        (f := fun p' => if p' ∣ n then ArithmeticFunction.vonMangoldt n else 0)
        (fun i _ => ite_nonneg (hnn n) le_rfl) hpmem
      simp only [if_pos hpn] at hle
      exact hle
  have h2 : ∑ p ∈ q.primeFactors, ∑ n ∈ (range M).filter (fun n => p ∣ n),
      ArithmeticFunction.vonMangoldt n ≤ q.primeFactors.card * Real.log M := by
    calc _ ≤ ∑ p ∈ q.primeFactors, Real.log M :=
          Finset.sum_le_sum fun p hp => pp_part_le p (Nat.prime_of_mem_primeFactors hp) M
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hlogM : 0 ≤ Real.log M := Real.log_natCast_nonneg M
  calc _ ≤ _ := h1
    _ ≤ _ := h2
    _ ≤ (Real.log q / Real.log 2) * Real.log M :=
        mul_le_mul_of_nonneg_right (card_primeFactors_le q hq) hlogM

lemma vonMangoldt_sum_le (M : ℕ) :
    ∑ n ∈ range M, ArithmeticFunction.vonMangoldt n ≤ M * Real.log M := by
  calc ∑ n ∈ range M, ArithmeticFunction.vonMangoldt n ≤ ∑ _n ∈ range M, Real.log M := by
        refine Finset.sum_le_sum fun n hn => ?_
        refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
        rcases Nat.eq_zero_or_pos n with h0 | hpos
        · subst h0; simp [Real.log_natCast_nonneg]
        · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast (mem_range.mp hn).le)
    _ = M * Real.log M := by rw [Finset.sum_const, card_range, nsmul_eq_mul]

theorem aux_ex_zero : ex 0 = 1 := by
  simp [ex]

theorem aux_ex_nat_mul (n : ℕ) (t : ℝ) : ex ((n : ℝ) * t) = ex t ^ n := by
  unfold ex
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem aux_ex_intCast (k : ℤ) : ex (k : ℝ) = 1 := by
  unfold ex
  rw [Complex.exp_eq_one_iff]
  exact ⟨k, by push_cast; ring⟩

theorem aux_ex_eq_one_iff (t : ℝ) : ex t = 1 ↔ ∃ k : ℤ, t = k := by
  constructor
  · intro h
    unfold ex at h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨k, hk⟩ := h
    refine ⟨k, ?_⟩
    have h2 : ((2 * Real.pi * t : ℝ) : ℂ) = ((2 * Real.pi * k : ℝ) : ℂ) := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      rw [hk]
      push_cast
      ring
    have h3 : 2 * Real.pi * t = 2 * Real.pi * k := Complex.ofReal_injective h2
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    exact mul_left_cancel₀ hpi h3
  · rintro ⟨k, rfl⟩
    exact aux_ex_intCast k

theorem aux_sum_range_ex_eq_zero (m : ℕ) (a : ℤ) (h : ¬ (m : ℤ) ∣ a) :
    ∑ s ∈ range m, ex ((s : ℝ) * ((a : ℝ) / (m : ℝ))) = 0 := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    simp
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  simp_rw [aux_ex_nat_mul]
  have hz : ex ((a : ℝ) / (m : ℝ)) ≠ 1 := by
    intro hz1
    rw [aux_ex_eq_one_iff] at hz1
    obtain ⟨k, hk⟩ := hz1
    apply h
    refine ⟨k, ?_⟩
    have h1 : (a : ℝ) = (m : ℝ) * (k : ℝ) := by
      rw [← hk]
      field_simp
    exact_mod_cast h1
  have hzm : ex ((a : ℝ) / (m : ℝ)) ^ m = 1 := by
    rw [← aux_ex_nat_mul]
    have h1 : (m : ℝ) * ((a : ℝ) / (m : ℝ)) = (a : ℝ) := by
      field_simp
    rw [h1]
    exact aux_ex_intCast a
  rw [geom_sum_eq hz, hzm, sub_self, zero_div]

theorem aux_sum_moebius_dvd_eq (n q : ℕ) (hq : q ≠ 0) :
    ∑ d ∈ q.divisors, (if d ∣ n then (ArithmeticFunction.moebius d : ℂ) else 0) =
      if n.Coprime q then 1 else 0 := by
  rw [← Finset.sum_filter]
  have h1 : q.divisors.filter (fun d => d ∣ n) = (Nat.gcd n q).divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨hdq, _⟩, hdn⟩
      exact ⟨⟨hdn, hdq⟩, Nat.gcd_ne_zero_right hq⟩
    · rintro ⟨⟨hdn, hdq⟩, _⟩
      exact ⟨⟨hdq, hq⟩, hdn⟩
  rw [h1]
  have h2 := congrArg (fun f : ArithmeticFunction ℤ => f (Nat.gcd n q))
    ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h2
  have h3 : ∑ d ∈ (Nat.gcd n q).divisors, (ArithmeticFunction.moebius d : ℂ) =
      ((∑ d ∈ (Nat.gcd n q).divisors, ArithmeticFunction.moebius d : ℤ) : ℂ) := by
    push_cast
    rfl
  rw [h3, h2]
  unfold Nat.Coprime
  split_ifs <;> simp

theorem aux_sum_units_eq_sum_coprime {q : ℕ} [NeZero q] (f : ℕ → ℂ) :
    ∑ r ∈ (univ : Finset (ZMod q)).filter IsUnit, f r.val =
      ∑ n ∈ (range q).filter (fun n => n.Coprime q), f n := by
  refine Finset.sum_nbij' (fun r : ZMod q => r.val) (fun n : ℕ => (n : ZMod q)) ?_ ?_ ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨ZMod.val_lt r, ?_⟩
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    exact hr
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (ZMod.isUnit_iff_coprime n q).mpr hn.2
  · intro r _
    exact ZMod.natCast_zmod_val r
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    exact ZMod.val_cast_of_lt hn.1
  · intro r _
    rfl

theorem aux_sum_filter_dvd_range {q d : ℕ} (hd : 0 < d) (hdq : d ∣ q) (f : ℕ → ℂ) :
    ∑ n ∈ (range q).filter (fun n => d ∣ n), f n = ∑ s ∈ range (q / d), f (d * s) := by
  obtain ⟨m, rfl⟩ := hdq
  rw [Nat.mul_div_cancel_left m hd]
  refine Finset.sum_nbij' (fun n : ℕ => n / d) (fun s : ℕ => d * s) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    simp only [Finset.mem_range]
    obtain ⟨hnq, k, rfl⟩ := hn
    rw [Nat.mul_div_cancel_left k hd]
    exact Nat.lt_of_mul_lt_mul_left hnq
  · intro s hs
    simp only [Finset.mem_range] at hs
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.mul_lt_mul_of_pos_left hs hd, Dvd.intro s rfl⟩
  · intro n hn
    simp only [Finset.mem_filter] at hn
    exact Nat.mul_div_cancel' hn.2
  · intro s _
    exact Nat.mul_div_cancel_left s hd
  · intro n hn
    simp only [Finset.mem_filter] at hn
    rw [Nat.mul_div_cancel' hn.2]

theorem aux_sum_coprime_eq_sum_divisors {q : ℕ} (hq : q ≠ 0) (f : ℕ → ℂ) :
    ∑ n ∈ (range q).filter (fun n => n.Coprime q), f n =
      ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) * ∑ s ∈ range (q / d), f (d * s) := by
  rw [Finset.sum_filter]
  have step1 : ∀ n ∈ range q, (if n.Coprime q then f n else 0) =
      ∑ d ∈ q.divisors, (if d ∣ n then (ArithmeticFunction.moebius d : ℂ) * f n else 0) := by
    intro n _
    have h1 : ∑ d ∈ q.divisors, (if d ∣ n then (ArithmeticFunction.moebius d : ℂ) * f n else 0) =
        (∑ d ∈ q.divisors, (if d ∣ n then (ArithmeticFunction.moebius d : ℂ) else 0)) * f n := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      split_ifs <;> simp
    rw [h1, aux_sum_moebius_dvd_eq n q hq]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl step1, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  rw [Nat.mem_divisors] at hd
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd.1 (Nat.pos_of_ne_zero hq)
  rw [← Finset.sum_filter, ← Finset.mul_sum, aux_sum_filter_dvd_range hd0 hd.1 f]

theorem ramanujan_units_eq_moebius {q : ℕ} [NeZero q] (a : ℤ) (ha : a.natAbs.Coprime q) :
    ∑ r ∈ (univ : Finset (ZMod q)).filter IsUnit, ex ((r.val : ℝ) * ((a : ℝ) / (q : ℝ))) =
      (ArithmeticFunction.moebius q : ℂ) := by
  have hq : q ≠ 0 := NeZero.ne q
  rw [aux_sum_units_eq_sum_coprime (fun n => ex ((n : ℝ) * ((a : ℝ) / (q : ℝ)))),
    aux_sum_coprime_eq_sum_divisors hq]
  have step : ∀ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) *
      ∑ s ∈ range (q / d), ex (((d * s : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ))) =
        if d = q then (ArithmeticFunction.moebius d : ℂ) else 0 := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    obtain ⟨⟨m, hm⟩, _⟩ := hd
    have hd0 : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h | h
      · subst h
        simp at hm
        exact absurd hm hq
      · exact h
    have hqd : q / d = m := by
      rw [hm]
      exact Nat.mul_div_cancel_left m hd0
    have hterm : ∀ s : ℕ, ex (((d * s : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ))) =
        ex ((s : ℝ) * ((a : ℝ) / (m : ℝ))) := by
      intro s
      congr 1
      have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
      have hm0 : m ≠ 0 := by
        rintro rfl
        simp at hm
        exact hq hm
      have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
      rw [hm]
      push_cast
      field_simp
    rw [hqd]
    simp_rw [hterm]
    by_cases hdq : d = q
    · rw [ite_eq_left hdq]
      have hm1 : m = 1 := by
        subst hdq
        have h1 : d * m = d * 1 := by rw [← hm, mul_one]
        exact Nat.eq_of_mul_eq_mul_left hd0 h1
      subst hm1
      simp [aux_ex_zero]
    · rw [ite_eq_right hdq, aux_sum_range_ex_eq_zero m a ?_, mul_zero]
      intro hma
      have h1 : m ∣ a.natAbs := Int.natCast_dvd.mp hma
      have h2 : m ∣ q := ⟨d, by rw [hm, mul_comm]⟩
      have h3 : m = 1 := Nat.eq_one_of_dvd_coprimes ha h1 h2
      apply hdq
      rw [hm, h3, mul_one]
  rw [Finset.sum_congr rfl step, Finset.sum_ite_eq', ite_eq_left (Nat.mem_divisors_self q hq)]

theorem ramanujan_units_norm_le_one {q : ℕ} [NeZero q] (a : ℤ) (ha : a.natAbs.Coprime q) :
    ‖∑ r ∈ (univ : Finset (ZMod q)).filter IsUnit, ex ((r.val : ℝ) * ((a : ℝ) / (q : ℝ)))‖ ≤ 1 := by
  rw [ramanujan_units_eq_moebius a ha, Complex.norm_intCast]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one

theorem aux_totient_sq (n : ℕ) : n ≤ (if 2 ∣ n then 2 else 1) * n.totient ^ 2 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp
  | prime_pow p k hp hk =>
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.totient_prime_pow_succ hp]
    by_cases hp2 : p = 2
    · subst hp2
      rw [ite_eq_left (dvd_pow_self 2 (Nat.succ_ne_zero j))]
      have h1 : 2 ^ j ≤ 2 ^ j * 2 ^ j := Nat.le_mul_of_pos_right _ (by positivity)
      calc 2 ^ (j + 1) = 2 * 2 ^ j := by ring
        _ ≤ 2 * (2 ^ j * 2 ^ j) := Nat.mul_le_mul_left 2 h1
        _ = 2 * (2 ^ j * (2 - 1)) ^ 2 := by ring
    · have hp3 : 3 ≤ p := by
        have := hp.two_le
        omega
      have h1 : 0 < (if 2 ∣ p ^ (j + 1) then 2 else 1) := by
        split_ifs <;> norm_num
      have h2 : p ≤ (p - 1) ^ 2 := by
        obtain ⟨r, rfl⟩ : ∃ r, p = r + 3 := ⟨p - 3, by omega⟩
        rw [show r + 3 - 1 = r + 2 by omega]
        nlinarith
      have h3 : p ^ j ≤ p ^ j * p ^ j := Nat.le_mul_of_pos_right _ (by positivity)
      calc p ^ (j + 1) = p ^ j * p := by ring
        _ ≤ (p ^ j * p ^ j) * (p - 1) ^ 2 := Nat.mul_le_mul h3 h2
        _ = (p ^ j * (p - 1)) ^ 2 := by ring
        _ ≤ (if 2 ∣ p ^ (j + 1) then 2 else 1) * (p ^ j * (p - 1)) ^ 2 :=
          Nat.le_mul_of_pos_left _ h1
  | coprime a b ha hb hab iha ihb =>
    rw [Nat.totient_mul hab]
    by_cases h2a : 2 ∣ a
    · have h2b : ¬ 2 ∣ b := by
        intro h2b
        have := Nat.eq_one_of_dvd_coprimes hab h2a h2b
        omega
      rw [ite_eq_left h2a] at iha
      rw [ite_eq_right h2b] at ihb
      rw [ite_eq_left (Dvd.dvd.mul_right h2a b)]
      calc a * b ≤ (2 * a.totient ^ 2) * (1 * b.totient ^ 2) := Nat.mul_le_mul iha ihb
        _ = 2 * (a.totient * b.totient) ^ 2 := by ring
    · by_cases h2b : 2 ∣ b
      · rw [ite_eq_right h2a] at iha
        rw [ite_eq_left h2b] at ihb
        rw [ite_eq_left (Dvd.dvd.mul_left h2b a)]
        calc a * b ≤ (1 * a.totient ^ 2) * (2 * b.totient ^ 2) := Nat.mul_le_mul iha ihb
          _ = 2 * (a.totient * b.totient) ^ 2 := by ring
      · rw [ite_eq_right h2a] at iha
        rw [ite_eq_right h2b] at ihb
        have h2ab : ¬ 2 ∣ a * b := by
          intro h
          rcases (Nat.Prime.dvd_mul Nat.prime_two).mp h with h | h
          · exact h2a h
          · exact h2b h
        rw [ite_eq_right h2ab]
        calc a * b ≤ (1 * a.totient ^ 2) * (1 * b.totient ^ 2) := Nat.mul_le_mul iha ihb
          _ = 1 * (a.totient * b.totient) ^ 2 := by ring

theorem le_two_mul_totient_sq (q : ℕ) : (q : ℝ) ≤ 2 * (q.totient : ℝ) ^ 2 := by
  have h1 := aux_totient_sq q
  have h2 : (if 2 ∣ q then 2 else 1) * q.totient ^ 2 ≤ 2 * q.totient ^ 2 := by
    apply Nat.mul_le_mul_right
    split_ifs <;> norm_num
  have h3 : q ≤ 2 * q.totient ^ 2 := le_trans h1 h2
  exact_mod_cast h3

lemma expsum_numeric {q M φ : ℝ} (hφ0 : 0 < φ) (hφq : φ ≤ q) (htot : q ≤ 2 * φ ^ 2)
    (hq3 : 3 ≤ q) (hqM : q ≤ M) (hM : (10 : ℝ) ^ (8 : ℕ) + 1 ≤ M) (hL : 18 ≤ Real.log M) :
    Real.sqrt φ * (Real.sqrt M * Real.log M ^ 2 / 2) + M * Real.log M / φ +
        (Real.log q / Real.log 2) * Real.log M ≤
      Real.log M ^ 2 * (Real.sqrt (q * M) + M / Real.sqrt q) := by
  set L := Real.log M with hLdef
  have hM0 : (0 : ℝ) < M := by linarith [show (0 : ℝ) < 10 ^ (8 : ℕ) by positivity]
  have hlogq : Real.log q ≤ L := Real.log_le_log (by linarith) hqM
  have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hT1 : (Real.log q / Real.log 2) * L ≤ 1.5 * L ^ 2 := by
    have h : Real.log q / Real.log 2 ≤ 1.5 * L := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    calc _ ≤ (1.5 * L) * L := mul_le_mul_of_nonneg_right h (by linarith)
      _ = 1.5 * L ^ 2 := by ring
  have hsφ : Real.sqrt φ ≤ Real.sqrt q := Real.sqrt_le_sqrt hφq
  have hsqM : Real.sqrt (q * M) = Real.sqrt q * Real.sqrt M := Real.sqrt_mul (by linarith) _
  have hT2 : Real.sqrt φ * (Real.sqrt M * L ^ 2 / 2) ≤ Real.sqrt (q * M) * L ^ 2 / 2 := by
    rw [hsqM]
    calc Real.sqrt φ * (Real.sqrt M * L ^ 2 / 2) ≤ Real.sqrt q * (Real.sqrt M * L ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right hsφ (by positivity)
      _ = _ := by ring
  have hsq0 : 0 < Real.sqrt q := Real.sqrt_pos.mpr (by linarith)
  have hsq_le : Real.sqrt q ≤ 1.5 * φ := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [sq_nonneg φ]⟩
  have hT3 : M * L / φ ≤ (M / Real.sqrt q) * L ^ 2 / 2 := by
    have key : M * L / φ ≤ M * L * 1.5 / Real.sqrt q := by
      rw [div_le_div_iff₀ hφ0 hsq0]
      have := mul_le_mul_of_nonneg_left hsq_le (by positivity : (0 : ℝ) ≤ M * L)
      nlinarith
    have hMq : 0 ≤ M / Real.sqrt q := by positivity
    calc M * L / φ ≤ M * L * 1.5 / Real.sqrt q := key
      _ = (M / Real.sqrt q) * (1.5 * L) := by ring
      _ ≤ (M / Real.sqrt q) * (L ^ 2 / 2) := mul_le_mul_of_nonneg_left (by nlinarith) hMq
      _ = (M / Real.sqrt q) * L ^ 2 / 2 := by ring
  have hsqM_ge : 3 ≤ Real.sqrt (q * M) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith
  have ht0 : 0 ≤ M / Real.sqrt q := by positivity
  calc _ ≤ Real.sqrt (q * M) * L ^ 2 / 2 + (M / Real.sqrt q) * L ^ 2 / 2 + 1.5 * L ^ 2 := by
        linarith [hT1, hT2, hT3]
    _ ≤ L ^ 2 * (Real.sqrt (q * M) + M / Real.sqrt q) := by
        nlinarith [mul_nonneg (sq_nonneg L) (by linarith : (0 : ℝ) ≤ Real.sqrt (q * M) / 2 - 1.5),
          mul_nonneg (sq_nonneg L) ht0]

theorem expsum_bound (hBig : BigQBound) {q M : ℕ} (a : ℤ) (hq : 3 ≤ q) (ha : a.natAbs.Coprime q)
    (hqM : q < M) (hM : 10 ^ 8 + 1 ≤ M) :
    ‖∑ n ∈ range M, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((n : ℝ) * ((a : ℝ) / (q : ℝ)))‖ ≤
      Real.log M ^ 2 * (Real.sqrt ((q : ℝ) * M) + M / Real.sqrt q) := by
  haveI : NeZero q := ⟨by omega⟩
  set α : ℝ := (a : ℝ) / (q : ℝ) with hα
  have hunitn : ∀ n : ℕ, n.Coprime q → IsUnit ((n : ZMod q)) := fun n h =>
    (ZMod.isUnit_iff_coprime n q).mpr h
  have hnotunit : ∀ n : ℕ, ¬ n.Coprime q → ¬ IsUnit ((n : ZMod q)) := fun n h hu =>
    h ((ZMod.isUnit_iff_coprime n q).mp hu)
  rw [← Finset.sum_filter_add_sum_filter_not (range M) (fun n => n.Coprime q)]

  have hNC : ‖∑ n ∈ (range M).filter (fun n => ¬ n.Coprime q),
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((n : ℝ) * α)‖ ≤
        (Real.log q / Real.log 2) * Real.log M := by
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun n _ => ?_)) (nonunit_part_le (by omega) M)
    rw [norm_mul, norm_ex, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]

  set A : ZMod q → ℂ := fun r => ∑ n ∈ ((range M).filter (fun n => n.Coprime q)).filter
      (fun n : ℕ => ((n : ZMod q)) = r), ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) with hA
  set e : ZMod q → ℂ := fun r => ex (((r.val : ℕ) : ℝ) * α) with he
  have hunit : ∑ n ∈ (range M).filter (fun n => n.Coprime q),
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((n : ℝ) * α) =
        ∑ r ∈ univ.filter IsUnit, A r * e r := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := (range M).filter (fun n => n.Coprime q))
      (t := univ.filter IsUnit) (g := fun n : ℕ => ((n : ZMod q)))]
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [hA, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hnr : ((n : ZMod q)) = r := (Finset.mem_filter.mp hn).2
      congr 1
      rw [he]
      have hval : r.val = n % q := by rw [← hnr, ZMod.val_natCast]
      have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
      have hdecomp : (n : ℝ) * α = ((r.val : ℕ) : ℝ) * α + ((((n / q : ℕ) : ℤ) * a : ℤ) : ℝ) := by
        rw [hval, hα]
        have hn' : (n : ℝ) = ((n % q : ℕ) : ℝ) + (q : ℝ) * ((n / q : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mod_add_div n q).symm
        rw [Int.cast_mul, Int.cast_natCast]
        conv_lhs => rw [hn']
        field_simp
      rw [hdecomp, ex_add_int]
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hunitn n (Finset.mem_filter.mp hn).2

  set B : ℝ := Real.sqrt M * Real.log M ^ 2 / 2 with hB
  have hB0 : 0 ≤ B := by positivity
  have hchar : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ‖∑ r, A r * χ r‖ ≤ B := by
    intro χ hχ
    have h1 : ∑ r, A r * χ r = ∑ n ∈ (range M).filter (fun n => n.Coprime q),
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ n := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := (range M).filter (fun n => n.Coprime q))
        (t := univ) (g := fun n : ℕ => ((n : ZMod q))) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hA, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [(Finset.mem_filter.mp hn).2]
    have h2 : ∑ n ∈ (range M).filter (fun n => n.Coprime q),
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ n =
          ∑ n ∈ range M, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ n := by
      apply Finset.sum_filter_of_ne
      intro n _ hne
      by_contra hpn
      apply hne
      rw [MulChar.map_nonunit χ (hnotunit n hpn), mul_zero]
    rw [h1, h2, hB]
    exact char_sum_range_big hBig χ hq hM hqM hχ
  have hU := mean_bound A e (fun r _ => norm_ex _) B hB0 hchar
  have hram : ‖∑ r ∈ univ.filter IsUnit, e r‖ ≤ 1 := by
    rw [he]; exact ramanujan_units_norm_le_one a ha
  have hmeanA : ‖(∑ r ∈ univ.filter IsUnit, A r) / (q.totient : ℂ)‖ ≤
      M * Real.log M / q.totient := by
    have h1 : ∑ r ∈ univ.filter IsUnit, A r = ∑ n ∈ (range M).filter (fun n => n.Coprime q),
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) := by
      rw [hA]
      refine Finset.sum_fiberwise_of_maps_to (g := fun n : ℕ => ((n : ZMod q))) ?_ _
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hunitn n (Finset.mem_filter.mp hn).2
    rw [h1, norm_div, Complex.norm_natCast]
    have h2 : ‖∑ n ∈ (range M).filter (fun n => n.Coprime q),
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖ ≤ M * Real.log M := by
      rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Finset.sum_nonneg fun n _ => ArithmeticFunction.vonMangoldt_nonneg)]
      calc _ ≤ ∑ n ∈ range M, ArithmeticFunction.vonMangoldt n :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
        _ ≤ _ := vonMangoldt_sum_le M
    exact div_le_div_of_nonneg_right h2 (Nat.cast_nonneg _)
  have hcop : ‖∑ n ∈ (range M).filter (fun n => n.Coprime q),
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((n : ℝ) * α)‖ ≤
        Real.sqrt q.totient * B + M * Real.log M / q.totient := by
    rw [hunit]
    refine hU.trans (add_le_add le_rfl ?_)
    calc _ ≤ (M * Real.log M / q.totient) * 1 :=
          mul_le_mul hmeanA hram (norm_nonneg _) (by positivity)
      _ = _ := mul_one _
  have hMR : (10 : ℝ) ^ (8 : ℕ) + 1 ≤ (M : ℝ) := by exact_mod_cast hM
  have hL : (18 : ℝ) ≤ Real.log M := log_ge_18 (by linarith)
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hqMR : (q : ℝ) ≤ M := by exact_mod_cast hqM.le
  have hφq : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  have hφpos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hnum := expsum_numeric hφpos hφq (le_two_mul_totient_sq q) hq3 hqMR hMR hL
  calc _ ≤ ‖∑ n ∈ (range M).filter (fun n => n.Coprime q),
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((n : ℝ) * α)‖ +
        ‖∑ n ∈ (range M).filter (fun n => ¬ n.Coprime q),
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((n : ℝ) * α)‖ := norm_add_le _ _
    _ ≤ (Real.sqrt q.totient * B + M * Real.log M / q.totient) +
          (Real.log q / Real.log 2) * Real.log M := add_le_add hcop hNC
    _ ≤ _ := by rw [hB]; exact hnum

lemma exp_eq_ex (n : ℕ) (t : ℝ) :
    Complex.exp (↑((2 : ℝ) * Real.pi * ↑n * t) * Complex.I) = ex ((n : ℝ) * t) := by
  unfold ex; congr 2; push_cast; ring

lemma trivial_bound (M : ℕ) (t : ℝ) :
    ‖∑ n ∈ range M, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((n : ℝ) * t)‖ ≤
      M * Real.log M := by
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun n _ => ?_)) (vonMangoldt_sum_le M)
  rw [norm_mul, norm_ex, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]

lemma log_sq_absorb (ε : ℝ) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ N : ℝ, (N0 : ℝ) ≤ N → 20 * Real.log N ^ 2 ≤ N ^ ε := by
  refine ⟨⌈(320 / ε ^ 2) ^ (2 / ε)⌉₊ + 1, fun N hN => ?_⟩
  have hbig : (320 / ε ^ 2) ^ (2 / ε) < N := by
    have := Nat.le_ceil ((320 / ε ^ 2) ^ (2 / ε))
    push_cast at hN; linarith
  have hpos : 0 < (320 / ε ^ 2) ^ (2 / ε) := by positivity
  have hN0 : 0 < N := lt_trans hpos hbig
  have hl := Real.log_le_rpow_div hN0.le (show 0 < ε / 4 by linarith)
  have hl0 : 0 ≤ Real.log N := by
    have : (1 : ℝ) ≤ N := by
      have h1 : (1 : ℝ) ≤ ((⌈(320 / ε ^ 2) ^ (2 / ε)⌉₊ + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_add_left 1 _
      linarith
    exact Real.log_nonneg this
  have hsq : Real.log N ^ 2 ≤ (N ^ (ε / 4) / (ε / 4)) ^ 2 := pow_le_pow_left₀ hl0 hl 2
  have hrw : (N ^ (ε / 4) / (ε / 4)) ^ 2 = 16 / ε ^ 2 * N ^ (ε / 2) := by
    rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; field_simp; ring_nf
  have hkey : 320 / ε ^ 2 ≤ N ^ (ε / 2) := by
    have h := Real.rpow_le_rpow hpos.le hbig.le (show (0 : ℝ) ≤ ε / 2 by linarith)
    rwa [← Real.rpow_mul (by positivity), show 2 / ε * (ε / 2) = 1 by field_simp,
      Real.rpow_one] at h
  have hsplit : N ^ ε = N ^ (ε / 2) * N ^ (ε / 2) := by
    rw [← Real.rpow_add hN0]; ring_nf
  rw [hsplit]
  calc 20 * Real.log N ^ 2 ≤ 20 * (16 / ε ^ 2 * N ^ (ε / 2)) := by rw [← hrw]; linarith
    _ = (320 / ε ^ 2) * N ^ (ε / 2) := by ring
    _ ≤ N ^ (ε / 2) * N ^ (ε / 2) := by gcongr

lemma sqrt_le_two_of_le_two {q : ℕ} (hq : q ≤ 2) : Real.sqrt q ≤ 2 := by
  rw [Real.sqrt_le_iff]
  refine ⟨by norm_num, ?_⟩
  have : (q : ℝ) ≤ 2 := by exact_mod_cast hq
  linarith

theorem rat_bound (hBig : BigQBound) (ε : ℝ) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ (α : ℚ) (M : ℕ), M ≤ N →
      ‖∑ n ∈ range M, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((n : ℝ) * (α : ℝ))‖ ≤
        (N : ℝ) ^ ε * ((N : ℝ) / Real.sqrt α.den + Real.sqrt ((N : ℝ) * α.den)) := by
  obtain ⟨N1, hN1⟩ := log_sq_absorb ε hε
  refine ⟨N1 + 10 ^ 16, fun N hN α M hMN => ?_⟩
  have hNR : (10 : ℝ) ^ (16 : ℕ) ≤ N := by
    have : 10 ^ 16 ≤ N := le_trans (Nat.le_add_left _ _) hN
    exact_mod_cast this
  have hN1R : (N1 : ℝ) ≤ N := by
    have : N1 ≤ N := le_trans (Nat.le_add_right _ _) hN
    exact_mod_cast this
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hNR
  have habs := hN1 N hN1R
  have hlogN : (18 : ℝ) ≤ Real.log N := log_ge_18 (le_trans (by norm_num) hNR)
  set q := α.den with hqdef
  set a := α.num with hadef
  have hq1 : 1 ≤ q := α.den_pos
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hα : (α : ℝ) = (a : ℝ) / (q : ℝ) := by rw [Rat.cast_def]
  have hcop : a.natAbs.Coprime q := α.reduced
  set T : ℝ := (N : ℝ) / Real.sqrt q + Real.sqrt ((N : ℝ) * q) with hT
  have hsq0 : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hT0 : 0 ≤ T := by positivity
  have hMN' : (M : ℝ) ≤ N := by exact_mod_cast hMN
  have hclaim : ‖∑ n ∈ range M, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
      ex ((n : ℝ) * (α : ℝ))‖ ≤ 2 * Real.log N ^ 2 * T := by
    by_cases hmain : 3 ≤ q ∧ q < M ∧ 100000001 ≤ M
    · obtain ⟨hq3, hqM, hM8⟩ := hmain
      rw [hα]
      refine (expsum_bound hBig a hq3 hcop hqM (by norm_num; omega)).trans ?_
      have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
      have hlogM : Real.log M ≤ Real.log N := Real.log_le_log hMpos hMN'
      have hlogM0 : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast (show 1 ≤ M by omega))
      have h1 : Real.sqrt ((q : ℝ) * M) ≤ Real.sqrt ((N : ℝ) * q) :=
        Real.sqrt_le_sqrt (by nlinarith)
      have h2 : (M : ℝ) / Real.sqrt q ≤ N / Real.sqrt q := div_le_div_of_nonneg_right hMN' hsq0.le
      have h3 : Real.log M ^ 2 ≤ Real.log N ^ 2 := pow_le_pow_left₀ hlogM0 hlogM 2
      calc Real.log M ^ 2 * (Real.sqrt ((q : ℝ) * M) + M / Real.sqrt q) ≤ Real.log N ^ 2 * T :=
            mul_le_mul h3 (by rw [hT]; linarith) (by positivity) (by positivity)
        _ ≤ 2 * Real.log N ^ 2 * T := by nlinarith [sq_nonneg (Real.log N)]
    · refine (trivial_bound M (α : ℝ)).trans ?_
      have hsqNq : (10 : ℝ) ^ (8 : ℕ) ≤ Real.sqrt ((N : ℝ) * q) := by
        rw [Real.le_sqrt (by positivity) (by positivity)]; nlinarith
      have hMle : (M : ℝ) ≤ 2 * T := by
        rcases (show q ≤ 2 ∨ M ≤ q ∨ M ≤ 100000000 by omega) with h | h | h
        · have hs2 := sqrt_le_two_of_le_two h
          have : (N : ℝ) / 2 ≤ N / Real.sqrt q := div_le_div_of_nonneg_left hN0.le hsq0 hs2
          have : (0 : ℝ) ≤ Real.sqrt ((N : ℝ) * q) := Real.sqrt_nonneg _
          rw [hT]; linarith
        · have hMq : (M : ℝ) ≤ q := by exact_mod_cast h
          have : (M : ℝ) ≤ Real.sqrt ((N : ℝ) * q) := by
            rw [Real.le_sqrt (by positivity) (by positivity)]; nlinarith
          have : (0 : ℝ) ≤ N / Real.sqrt q := by positivity
          rw [hT]; linarith
        · have hM8 : (M : ℝ) ≤ 100000000 := by exact_mod_cast h
          have : (0 : ℝ) ≤ N / Real.sqrt q := by positivity
          have h8 : (100000000 : ℝ) ≤ Real.sqrt ((N : ℝ) * q) := by
            rw [Real.le_sqrt (by norm_num) (by positivity)]
            have : (10 : ℝ) ^ (16 : ℕ) ≤ (N : ℝ) * q := by nlinarith
            norm_num at this ⊢; linarith
          rw [hT]; linarith
      have hlogMN : (M : ℝ) * Real.log M ≤ M * Real.log N := by
        rcases Nat.eq_zero_or_pos M with h0 | hpos
        · simp [h0]
        · exact mul_le_mul_of_nonneg_left
            (Real.log_le_log (by exact_mod_cast hpos) hMN') (by positivity)
      calc (M : ℝ) * Real.log M ≤ M * Real.log N := hlogMN
        _ ≤ (2 * T) * Real.log N := mul_le_mul_of_nonneg_right hMle (by linarith)
        _ ≤ 2 * Real.log N ^ 2 * T := by
            nlinarith [mul_nonneg (mul_nonneg hT0 (by linarith : (0 : ℝ) ≤ Real.log N))
              (by linarith : (0 : ℝ) ≤ Real.log N - 1)]
  calc _ ≤ 2 * Real.log N ^ 2 * T := hclaim
    _ ≤ (N : ℝ) ^ ε * T :=
        mul_le_mul_of_nonneg_right (by nlinarith [habs, sq_nonneg (Real.log N)]) hT0

lemma abel_bound (N : ℕ) (g : ℕ → ℂ) (η C : ℝ) (hC : ∀ m ≤ N, ‖∑ n ∈ range m, g n‖ ≤ C)
    (hη : (N : ℝ) * |η| ≤ 1) :
    ‖∑ n ∈ range N, g n * ex ((n : ℝ) * η)‖ ≤ (1 + 2 * Real.pi) * C := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (Nat.zero_le _))
  have h := Finset.sum_range_by_parts (fun n : ℕ => ex ((n : ℝ) * η)) g (n := N)
  simp only [smul_eq_mul] at h
  have hcomm : ∑ n ∈ range N, g n * ex ((n : ℝ) * η) = ∑ n ∈ range N, ex ((n : ℝ) * η) * g n :=
    Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  rw [hcomm, h]
  have hdiff : ∀ i : ℕ, ‖ex (((i + 1 : ℕ) : ℝ) * η) - ex ((i : ℝ) * η)‖ ≤ 2 * Real.pi * |η| := by
    intro i
    have h1 : ex (((i + 1 : ℕ) : ℝ) * η) = ex ((i : ℝ) * η) * ex η := by
      rw [← ex_add]; congr 1; push_cast; ring
    rw [h1, show ex ((i : ℝ) * η) * ex η - ex ((i : ℝ) * η) = ex ((i : ℝ) * η) * (ex η - 1) by ring,
      norm_mul, norm_ex, one_mul]
    have h2 : ex η = Complex.exp (Complex.I * ((2 * Real.pi * η : ℝ) : ℂ)) := by
      unfold ex; congr 1; ring
    rw [h2]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  have hNm1 : ((N - 1 : ℕ) : ℝ) * |η| ≤ 1 := by
    have : ((N - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
    nlinarith [abs_nonneg η]
  calc _ ≤ ‖ex (((N - 1 : ℕ) : ℝ) * η) * ∑ i ∈ range N, g i‖ +
        ‖∑ i ∈ range (N - 1), (ex (((i + 1 : ℕ) : ℝ) * η) - ex ((i : ℝ) * η)) *
          ∑ j ∈ range (i + 1), g j‖ := norm_sub_le _ _
    _ ≤ C + ∑ i ∈ range (N - 1), (2 * Real.pi * |η|) * C := by
        refine add_le_add ?_ ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_))
        · rw [norm_mul, norm_ex, one_mul]; exact hC N le_rfl
        · rw [norm_mul]
          have hi' : i + 1 ≤ N := by have := Finset.mem_range.mp hi; omega
          exact mul_le_mul (hdiff i) (hC (i + 1) hi') (norm_nonneg _) (by positivity)
    _ = C + ((N - 1 : ℕ) : ℝ) * |η| * (2 * Real.pi) * C := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ C + 1 * (2 * Real.pi) * C := by
        gcongr
    _ = (1 + 2 * Real.pi) * C := by ring

lemma segment_bound (hBig : BigQBound) {N q : ℕ} (a : ℤ) (hN : 10 ^ 16 ≤ N) (hq0 : 0 < q)
    (hqN : q ^ 2 ≤ N) (hcop : a.natAbs.Coprime q) (m : ℕ) (hm : m ≤ N) :
    ‖∑ n ∈ range m, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((n : ℝ) * ((a : ℝ) / q))‖ ≤
      2 * Real.log N ^ 2 * ((N : ℝ) / Real.sqrt q) := by
  have hNR : (10 : ℝ) ^ (16 : ℕ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hNR
  have hlogN : (18 : ℝ) ≤ Real.log N := log_ge_18 (le_trans (by norm_num) hNR)
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq0
  have hsq0 : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hqN' : (q : ℝ) ^ 2 ≤ N := by exact_mod_cast hqN
  have hmN : (m : ℝ) ≤ N := by exact_mod_cast hm
  have hsqq : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt (by linarith)
  have hsqN : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN0.le
  have hq_le_sqN : (q : ℝ) ≤ Real.sqrt N := by
    rw [Real.le_sqrt (by linarith) hN0.le]; exact hqN'
  have hsq_le_q : Real.sqrt q ≤ q := by nlinarith [Real.sqrt_nonneg (q : ℝ)]
  have hP : 0 ≤ (N : ℝ) / Real.sqrt q := by positivity
  by_cases hmain : 3 ≤ q ∧ q < m ∧ 100000001 ≤ m
  · obtain ⟨hq3, hqm, hm8⟩ := hmain
    refine (expsum_bound hBig a hq3 hcop hqm (by norm_num; omega)).trans ?_
    have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hlogm : Real.log m ≤ Real.log N := Real.log_le_log hmpos hmN
    have hlogm0 : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
    have h1 : Real.sqrt ((q : ℝ) * m) ≤ N / Real.sqrt q := by
      rw [le_div_iff₀ hsq0, Real.sqrt_mul (by linarith)]
      have : Real.sqrt m ≤ Real.sqrt N := Real.sqrt_le_sqrt hmN
      calc Real.sqrt q * Real.sqrt m * Real.sqrt q = q * Real.sqrt m := by rw [mul_comm, ← mul_assoc, hsqq]
        _ ≤ Real.sqrt N * Real.sqrt N := mul_le_mul hq_le_sqN this (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = N := hsqN
    have h2 : (m : ℝ) / Real.sqrt q ≤ N / Real.sqrt q := div_le_div_of_nonneg_right hmN hsq0.le
    have h3 : Real.log m ^ 2 ≤ Real.log N ^ 2 := pow_le_pow_left₀ hlogm0 hlogm 2
    calc Real.log m ^ 2 * (Real.sqrt ((q : ℝ) * m) + m / Real.sqrt q)
        ≤ Real.log N ^ 2 * (2 * ((N : ℝ) / Real.sqrt q)) :=
          mul_le_mul h3 (by linarith) (by positivity) (by positivity)
      _ = 2 * Real.log N ^ 2 * ((N : ℝ) / Real.sqrt q) := by ring
  · refine (trivial_bound m _).trans ?_
    have hmle : (m : ℝ) ≤ 2 * ((N : ℝ) / Real.sqrt q) := by
      rcases (show q ≤ 2 ∨ m ≤ q ∨ m ≤ 100000000 by omega) with h | h | h
      · have hs2 := sqrt_le_two_of_le_two h
        have : (N : ℝ) / 2 ≤ N / Real.sqrt q := div_le_div_of_nonneg_left hN0.le hsq0 hs2
        linarith
      · have hmq : (m : ℝ) ≤ q := by exact_mod_cast h
        have : (q : ℝ) ≤ N / Real.sqrt q := by
          rw [le_div_iff₀ hsq0]
          calc (q : ℝ) * Real.sqrt q ≤ q * q := mul_le_mul_of_nonneg_left hsq_le_q (by linarith)
            _ = (q : ℝ) ^ 2 := by ring
            _ ≤ N := hqN'
        linarith
      · have hm8 : (m : ℝ) ≤ 100000000 := by exact_mod_cast h
        have hsN : (100000000 : ℝ) ≤ Real.sqrt N := by
          rw [Real.le_sqrt (by norm_num) hN0.le]; norm_num at hNR ⊢; linarith
        have : Real.sqrt N ≤ N / Real.sqrt q := by
          rw [le_div_iff₀ hsq0]
          have hsqq' : Real.sqrt q ≤ Real.sqrt N := Real.sqrt_le_sqrt (by nlinarith)
          calc Real.sqrt N * Real.sqrt q ≤ Real.sqrt N * Real.sqrt N :=
                mul_le_mul_of_nonneg_left hsqq' (Real.sqrt_nonneg _)
            _ = N := hsqN
        linarith
    have hlogmN : (m : ℝ) * Real.log m ≤ m * Real.log N := by
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · simp [h0]
      · exact mul_le_mul_of_nonneg_left
          (Real.log_le_log (by exact_mod_cast hpos) hmN) (by positivity)
    calc (m : ℝ) * Real.log m ≤ m * Real.log N := hlogmN
      _ ≤ (2 * ((N : ℝ) / Real.sqrt q)) * Real.log N :=
          mul_le_mul_of_nonneg_right hmle (by linarith)
      _ ≤ 2 * Real.log N ^ 2 * ((N : ℝ) / Real.sqrt q) := by
          nlinarith [mul_nonneg (mul_nonneg hP (by linarith : (0 : ℝ) ≤ Real.log N))
            (by linarith : (0 : ℝ) ≤ Real.log N - 1)]

theorem psq_bound (hBig : BigQBound) (ε : ℝ) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ p : ℕ, p.Prime → N0 ≤ (p ^ 2) ^ 2 → ∀ (a : ℤ), a.natAbs.Coprime (p ^ 2) →
      ∀ M : ℕ, p ^ 3 < M → M ≤ (p ^ 2) ^ 2 →
        ‖∑ n ∈ range M, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          ex ((n : ℝ) * ((a : ℝ) / ((p ^ 2 : ℕ) : ℝ)))‖ ≤
          (((p ^ 2) ^ 2 : ℕ) : ℝ) ^ ((3 / 4 : ℝ) + ε) := by
  obtain ⟨N1, hN1⟩ := log_sq_absorb ε hε
  refine ⟨N1 + 10 ^ 12, fun p hp hN a ha M hM1 hM2 => ?_⟩
  have hp4 : (p ^ 2) ^ 2 = p ^ 4 := by rw [← pow_mul]
  have hp1000 : 1000 ≤ p := by
    by_contra h
    push_neg at h
    have h1 : p ^ 4 ≤ 999 ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have h2 : (999 : ℕ) ^ 4 < 10 ^ 12 := by norm_num
    have h3 : 10 ^ 12 ≤ (p ^ 2) ^ 2 := le_trans (Nat.le_add_left _ _) hN
    rw [hp4] at h3
    omega
  have hp3 : 10 ^ 9 ≤ p ^ 3 := by
    calc 10 ^ 9 = 1000 ^ 3 := by norm_num
      _ ≤ p ^ 3 := Nat.pow_le_pow_left hp1000 3
  have hq3 : 3 ≤ p ^ 2 := by nlinarith
  have hqM : p ^ 2 < M := by
    have : p ^ 2 < p ^ 3 := Nat.pow_lt_pow_right (by omega) (by norm_num)
    omega
  have hM8 : 10 ^ 8 + 1 ≤ M := by
    have : 10 ^ 8 + 1 ≤ 10 ^ 9 := by norm_num
    omega
  have hE := expsum_bound hBig a hq3 ha hqM hM8
  refine hE.trans ?_

  have hpR : (1000 : ℝ) ≤ p := by exact_mod_cast hp1000
  have hp0 : (0 : ℝ) < p := by linarith
  have hQ : (((p ^ 2) ^ 2 : ℕ) : ℝ) = (p : ℝ) ^ 4 := by push_cast; ring
  have hqR : (((p ^ 2 : ℕ)) : ℝ) = (p : ℝ) ^ 2 := by push_cast; ring
  have hMQ : (M : ℝ) ≤ (p : ℝ) ^ 4 := by
    have : (M : ℝ) ≤ (((p ^ 2) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hM2
    rwa [hQ] at this
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hsq : Real.sqrt (((p ^ 2 : ℕ)) : ℝ) = p := by
    rw [hqR, Real.sqrt_sq hp0.le]
  have hsqM : Real.sqrt (M : ℝ) ≤ (p : ℝ) ^ 2 := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have hlogM : Real.log M ≤ Real.log ((p : ℝ) ^ 4) := Real.log_le_log hM0 hMQ
  have hlogM0 : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast (show 1 ≤ M by omega))
  set Q : ℝ := (p : ℝ) ^ 4 with hQdef
  have hQ1 : (N1 : ℝ) ≤ Q := by
    have : N1 ≤ (p ^ 2) ^ 2 := le_trans (Nat.le_add_right _ _) hN
    have : (N1 : ℝ) ≤ (((p ^ 2) ^ 2 : ℕ) : ℝ) := by exact_mod_cast this
    rwa [hQ] at this
  have habs := hN1 Q hQ1
  have hQ0 : 0 < Q := by positivity
  have hQ34 : Q ^ (3 / 4 : ℝ) = (p : ℝ) ^ 3 := by
    rw [hQdef, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]; norm_num
  have hbr : Real.sqrt ((((p ^ 2 : ℕ)) : ℝ) * M) + M / Real.sqrt (((p ^ 2 : ℕ)) : ℝ) ≤ 2 * (p : ℝ) ^ 3 := by
    rw [Real.sqrt_mul (by positivity), hsq]
    have h1 : (p : ℝ) * Real.sqrt M ≤ (p : ℝ) ^ 3 := by
      calc (p : ℝ) * Real.sqrt M ≤ p * (p : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsqM hp0.le
        _ = (p : ℝ) ^ 3 := by ring
    have h2 : (M : ℝ) / p ≤ (p : ℝ) ^ 3 := by
      rw [div_le_iff₀ hp0]; nlinarith
    linarith
  rw [hQ, Real.rpow_add hQ0, hQ34]
  have hl2 : Real.log M ^ 2 ≤ Real.log Q ^ 2 := pow_le_pow_left₀ hlogM0 hlogM 2
  calc Real.log M ^ 2 * (Real.sqrt ((((p ^ 2 : ℕ)) : ℝ) * M) + M / Real.sqrt (((p ^ 2 : ℕ)) : ℝ))
      ≤ Real.log Q ^ 2 * (2 * (p : ℝ) ^ 3) := mul_le_mul hl2 hbr (by positivity) (by positivity)
    _ = (p : ℝ) ^ 3 * (2 * Real.log Q ^ 2) := by ring
    _ ≤ (p : ℝ) ^ 3 * Q ^ ε := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith [sq_nonneg (Real.log Q)]

lemma log_sq_absorb_gen (C : ℝ) (hC : 0 < C) (ε : ℝ) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ N : ℝ, (N0 : ℝ) ≤ N → C * Real.log N ^ 2 ≤ N ^ ε := by
  have hK : 0 < 16 * C / ε ^ 2 := by positivity
  refine ⟨⌈(16 * C / ε ^ 2) ^ (2 / ε)⌉₊ + 1, fun N hN => ?_⟩
  have hbig : (16 * C / ε ^ 2) ^ (2 / ε) < N := by
    have := Nat.le_ceil ((16 * C / ε ^ 2) ^ (2 / ε))
    push_cast at hN; linarith
  have hpos : 0 < (16 * C / ε ^ 2) ^ (2 / ε) := Real.rpow_pos_of_pos hK _
  have hN0 : 0 < N := lt_trans hpos hbig
  have hl := Real.log_le_rpow_div hN0.le (show 0 < ε / 4 by linarith)
  have hl0 : 0 ≤ Real.log N := by
    have : (1 : ℝ) ≤ N := by
      have h1 : (1 : ℝ) ≤ ((⌈(16 * C / ε ^ 2) ^ (2 / ε)⌉₊ + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_add_left 1 _
      linarith
    exact Real.log_nonneg this
  have hsq : Real.log N ^ 2 ≤ (N ^ (ε / 4) / (ε / 4)) ^ 2 := pow_le_pow_left₀ hl0 hl 2
  have hrw : (N ^ (ε / 4) / (ε / 4)) ^ 2 = 16 / ε ^ 2 * N ^ (ε / 2) := by
    rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; field_simp; ring_nf
  have hkey : 16 * C / ε ^ 2 ≤ N ^ (ε / 2) := by
    have h := Real.rpow_le_rpow hpos.le hbig.le (show (0 : ℝ) ≤ ε / 2 by linarith)
    rwa [← Real.rpow_mul hK.le, show 2 / ε * (ε / 2) = 1 by field_simp,
      Real.rpow_one] at h
  have hsplit : N ^ ε = N ^ (ε / 2) * N ^ (ε / 2) := by
    rw [← Real.rpow_add hN0]; ring_nf
  rw [hsplit]
  calc C * Real.log N ^ 2 ≤ C * (16 / ε ^ 2 * N ^ (ε / 2)) := by
        rw [← hrw]; exact mul_le_mul_of_nonneg_left hsq hC.le
    _ = (16 * C / ε ^ 2) * N ^ (ε / 2) := by ring
    _ ≤ N ^ (ε / 2) * N ^ (ε / 2) := by gcongr

lemma log_four_absorb (C : ℝ) (hC : 0 < C) (ε : ℝ) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ N : ℝ, (N0 : ℝ) ≤ N → C * Real.log N ^ 4 ≤ N ^ ε := by
  obtain ⟨A, hA⟩ := log_sq_absorb_gen C hC (ε / 2) (by linarith)
  obtain ⟨B, hB⟩ := log_sq_absorb_gen 1 one_pos (ε / 2) (by linarith)
  refine ⟨A + B + 1, fun N hN => ?_⟩
  have hNA : (A : ℝ) ≤ N := le_trans (by exact_mod_cast (show A ≤ A + B + 1 by omega)) hN
  have hNB : (B : ℝ) ≤ N := le_trans (by exact_mod_cast (show B ≤ A + B + 1 by omega)) hN
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by exact_mod_cast (show 0 < A + B + 1 by omega)) hN
  have h1 := hA N hNA
  have h2 := hB N hNB
  calc C * Real.log N ^ 4 = (C * Real.log N ^ 2) * (1 * Real.log N ^ 2) := by ring
    _ ≤ N ^ (ε / 2) * N ^ (ε / 2) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = N ^ ε := by rw [← Real.rpow_add hN0]; ring_nf

lemma uniform_rat_bound (hBig : BigQBound) {N q : ℕ} (a : ℤ) (hN : 10 ^ 16 ≤ N) (hq1 : 1 ≤ q)
    (hcop : a.natAbs.Coprime q) (M : ℕ) (hMN : M ≤ N) :
    ‖∑ n ∈ range M, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((n : ℝ) * ((a : ℝ) / (q : ℝ)))‖ ≤
      2 * Real.log N ^ 2 * ((N : ℝ) / Real.sqrt q + Real.sqrt ((N : ℝ) * q)) := by
  have hNR : (10 : ℝ) ^ (16 : ℕ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hNR
  have hlogN : (18 : ℝ) ≤ Real.log N := log_ge_18 (le_trans (by norm_num) hNR)
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  set T : ℝ := (N : ℝ) / Real.sqrt q + Real.sqrt ((N : ℝ) * q) with hT
  have hsq0 : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hT0 : 0 ≤ T := by positivity
  have hMN' : (M : ℝ) ≤ N := by exact_mod_cast hMN
  by_cases hmain : 3 ≤ q ∧ q < M ∧ 100000001 ≤ M
  · obtain ⟨hq3, hqM, hM8⟩ := hmain
    refine (expsum_bound hBig a hq3 hcop hqM (by norm_num; omega)).trans ?_
    have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    have hlogM : Real.log M ≤ Real.log N := Real.log_le_log hMpos hMN'
    have hlogM0 : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast (show 1 ≤ M by omega))
    have h1 : Real.sqrt ((q : ℝ) * M) ≤ Real.sqrt ((N : ℝ) * q) :=
      Real.sqrt_le_sqrt (by nlinarith)
    have h2 : (M : ℝ) / Real.sqrt q ≤ N / Real.sqrt q := div_le_div_of_nonneg_right hMN' hsq0.le
    have h3 : Real.log M ^ 2 ≤ Real.log N ^ 2 := pow_le_pow_left₀ hlogM0 hlogM 2
    calc Real.log M ^ 2 * (Real.sqrt ((q : ℝ) * M) + M / Real.sqrt q) ≤ Real.log N ^ 2 * T :=
          mul_le_mul h3 (by rw [hT]; linarith) (by positivity) (by positivity)
      _ ≤ 2 * Real.log N ^ 2 * T := by nlinarith [sq_nonneg (Real.log N)]
  · refine (trivial_bound M _).trans ?_
    have hMle : (M : ℝ) ≤ 2 * T := by
      rcases (show q ≤ 2 ∨ M ≤ q ∨ M ≤ 100000000 by omega) with h | h | h
      · have hs2 := sqrt_le_two_of_le_two h
        have : (N : ℝ) / 2 ≤ N / Real.sqrt q := div_le_div_of_nonneg_left hN0.le hsq0 hs2
        have : (0 : ℝ) ≤ Real.sqrt ((N : ℝ) * q) := Real.sqrt_nonneg _
        rw [hT]; linarith
      · have hMq : (M : ℝ) ≤ q := by exact_mod_cast h
        have : (M : ℝ) ≤ Real.sqrt ((N : ℝ) * q) := by
          rw [Real.le_sqrt (by positivity) (by positivity)]; nlinarith
        have : (0 : ℝ) ≤ N / Real.sqrt q := by positivity
        rw [hT]; linarith
      · have hM8 : (M : ℝ) ≤ 100000000 := by exact_mod_cast h
        have : (0 : ℝ) ≤ N / Real.sqrt q := by positivity
        have h8 : (100000000 : ℝ) ≤ Real.sqrt ((N : ℝ) * q) := by
          rw [Real.le_sqrt (by norm_num) (by positivity)]
          have : (10 : ℝ) ^ (16 : ℕ) ≤ (N : ℝ) * q := by nlinarith
          norm_num at this ⊢; linarith
        rw [hT]; linarith
    have hlogMN : (M : ℝ) * Real.log M ≤ M * Real.log N := by
      rcases Nat.eq_zero_or_pos M with h0 | hpos
      · simp [h0]
      · exact mul_le_mul_of_nonneg_left
          (Real.log_le_log (by exact_mod_cast hpos) hMN') (by positivity)
    calc (M : ℝ) * Real.log M ≤ M * Real.log N := hlogMN
      _ ≤ (2 * T) * Real.log N := mul_le_mul_of_nonneg_right hMle (by linarith)
      _ ≤ 2 * Real.log N ^ 2 * T := by
          nlinarith [mul_nonneg (mul_nonneg hT0 (by linarith : (0 : ℝ) ≤ Real.log N))
            (by linarith : (0 : ℝ) ≤ Real.log N - 1)]

lemma nonprime_sum_le (N : ℕ) :
    ∑ n ∈ (range N).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n ≤
      2 * Real.sqrt N * Real.log N := by
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · subst h0; simp
  have h1 : ∑ n ∈ (range N).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n ≤
      ∑ n ∈ (Finset.Ioc 0 ⌊(N : ℝ)⌋₊).filter (fun n => ¬ n.Prime),
        ArithmeticFunction.vonMangoldt n := by
    rw [Nat.floor_natCast, ← Finset.sum_filter_ne_zero]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_
      (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at hn ⊢
    obtain ⟨⟨hnN, hnp⟩, hΛ⟩ := hn
    have hn0 : n ≠ 0 := by rintro rfl; simp at hΛ
    exact ⟨⟨by omega, by omega⟩, hnp⟩
  rw [← Chebyshev.psi_sub_theta_eq_sum_not_prime] at h1
  exact h1.trans (Chebyshev.psi_sub_theta_le (by exact_mod_cast hpos))

lemma prime_sum_norm_le (N : ℕ) (f : ℕ → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ ArithmeticFunction.vonMangoldt n) :
    ‖∑ n ∈ (range N).filter (fun n => Nat.Prime n), f n‖ ≤
      ‖∑ n ∈ range N, f n‖ + 2 * Real.sqrt N * Real.log N := by
  have h := Finset.sum_filter_add_sum_filter_not (range N) (fun n => Nat.Prime n) f
  have h' : ∑ n ∈ (range N).filter (fun n => Nat.Prime n), f n =
      ∑ n ∈ range N, f n - ∑ n ∈ (range N).filter (fun n => ¬ Nat.Prime n), f n := by
    rw [← h]; ring
  rw [h']
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ => hf n).trans (nonprime_sum_le N))

lemma norm_term_le (n : ℕ) (t : ℝ) :
    ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((n : ℝ) * t)‖ ≤
      ArithmeticFunction.vonMangoldt n := by
  rw [norm_mul, norm_ex, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]

lemma sqrt_mul_log_mono {m N : ℕ} (hm : m ≤ N) :
    Real.sqrt m * Real.log m ≤ Real.sqrt N * Real.log N := by
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · subst h0; simp only [Nat.cast_zero, Real.sqrt_zero, zero_mul]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.log_natCast_nonneg N)
  · have hmR : (0 : ℝ) < m := by exact_mod_cast hpos
    have hmN : (m : ℝ) ≤ N := by exact_mod_cast hm
    exact mul_le_mul (Real.sqrt_le_sqrt hmN) (Real.log_le_log hmR hmN)
      (Real.log_nonneg (by exact_mod_cast hpos)) (Real.sqrt_nonneg _)

lemma prime_uniform_bound (hBig : BigQBound) {N q : ℕ} (a : ℤ) (hN : 10 ^ 16 ≤ N) (hq1 : 1 ≤ q)
    (hcop : a.natAbs.Coprime q) (m : ℕ) (hm : m ≤ N) :
    ‖∑ n ∈ (range m).filter (fun n => Nat.Prime n),
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((n : ℝ) * ((a : ℝ) / (q : ℝ)))‖ ≤
      3 * Real.log N ^ 2 * ((N : ℝ) / Real.sqrt q + Real.sqrt ((N : ℝ) * q)) := by
  have hNR : (10 : ℝ) ^ (16 : ℕ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hNR
  have hlogN : (18 : ℝ) ≤ Real.log N := log_ge_18 (le_trans (by norm_num) hNR)
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have h1 := prime_sum_norm_le m _ (fun n => norm_term_le n ((a : ℝ) / (q : ℝ)))
  have h2 := uniform_rat_bound hBig a hN hq1 hcop m hm
  have h3 := sqrt_mul_log_mono hm
  have hsN : Real.sqrt N ≤ Real.sqrt ((N : ℝ) * q) := Real.sqrt_le_sqrt (by nlinarith)
  have hP : 0 ≤ (N : ℝ) / Real.sqrt q := by positivity
  have h4 : 2 * Real.sqrt N * Real.log N ≤
      Real.log N ^ 2 * ((N : ℝ) / Real.sqrt q + Real.sqrt ((N : ℝ) * q)) := by
    have : 2 * Real.log N ≤ Real.log N ^ 2 := by nlinarith
    have hs0 : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
    nlinarith [mul_le_mul this hsN hs0 (sq_nonneg _), mul_nonneg (sq_nonneg (Real.log N)) hP]
  linarith

lemma minor_core (hBig : BigQBound) {N q : ℕ} (a : ℤ) (β : ℝ) (hN16 : 10 ^ 16 ≤ N) (hq0 : 0 < q)
    (hqN : q ^ 2 ≤ N) (hcop : a.natAbs.Coprime q)
    (hη : (q : ℝ) * N * |β - (a : ℝ) / (q : ℝ)| ≤ q) :
    ‖∑ n ∈ range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((n : ℝ) * β)‖ ≤
      15 * Real.log N ^ 2 * ((N : ℝ) / Real.sqrt q) := by
  have hNR : (10 : ℝ) ^ (16 : ℕ) ≤ N := by exact_mod_cast hN16
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hNR
  set η := β - (a : ℝ) / (q : ℝ) with hηdef
  have hsplit : ∀ n : ℕ, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((n : ℝ) * β) =
      (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((n : ℝ) * ((a : ℝ) / (q : ℝ)))) *
        ex ((n : ℝ) * η) := by
    intro n; rw [mul_assoc, ← ex_add]; congr 2; rw [hηdef]; ring
  rw [Finset.sum_congr rfl (fun n _ => hsplit n)]
  have hq0R : (0 : ℝ) < q := by exact_mod_cast hq0
  have hNη : (N : ℝ) * |η| ≤ 1 := by
    have h1 : (q : ℝ) * ((N : ℝ) * |η|) ≤ (q : ℝ) * 1 := by
      rw [mul_one, ← mul_assoc]; exact hη
    exact le_of_mul_le_mul_left h1 hq0R
  have hA := abel_bound N (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
      ex ((n : ℝ) * ((a : ℝ) / (q : ℝ)))) η (2 * Real.log N ^ 2 * ((N : ℝ) / Real.sqrt q))
    (fun m hm => segment_bound hBig a hN16 hq0 hqN hcop m hm) hNη
  refine hA.trans ?_
  have hpi : Real.pi < 3.15 := by linarith [Real.pi_lt_d2]
  have hP : 0 ≤ (N : ℝ) / Real.sqrt q := by positivity
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 13 - 4 * Real.pi)
    (mul_nonneg (sq_nonneg (Real.log N)) hP)]

lemma minor_prime (hBig : BigQBound) {N q : ℕ} (a : ℤ) (β : ℝ) (hN16 : 10 ^ 16 ≤ N) (hq0 : 0 < q)
    (hqN : q ^ 2 ≤ N) (hcop : a.natAbs.Coprime q)
    (hη : (q : ℝ) * N * |β - (a : ℝ) / (q : ℝ)| ≤ q) :
    2 * ‖∑ n ∈ (range N).filter (fun n => Nat.Prime n),
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((n : ℝ) * β)‖ ≤
      32 * Real.log N ^ 2 * ((N : ℝ) / Real.sqrt q) := by
  have hNR : (10 : ℝ) ^ (16 : ℕ) ≤ N := by exact_mod_cast hN16
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hNR
  have hlogN : (18 : ℝ) ≤ Real.log N := log_ge_18 (le_trans (by norm_num) hNR)
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq0
  have hsq0 : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have h1 := prime_sum_norm_le N _ (fun n => norm_term_le n β)
  have h2 := minor_core hBig a β hN16 hq0 hqN hcop hη
  have hqN' : (q : ℝ) ≤ N := by
    have : q ≤ N := le_trans (Nat.le_self_pow (by norm_num) q) hqN
    exact_mod_cast this
  have hsN : Real.sqrt N ≤ (N : ℝ) / Real.sqrt q := by
    rw [le_div_iff₀ hsq0]
    calc Real.sqrt N * Real.sqrt q ≤ Real.sqrt N * Real.sqrt N :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hqN') (Real.sqrt_nonneg _)
      _ = N := Real.mul_self_sqrt hN0.le
  have hP : 0 ≤ (N : ℝ) / Real.sqrt q := by positivity
  have h4 : 2 * Real.sqrt N * Real.log N ≤ Real.log N ^ 2 * ((N : ℝ) / Real.sqrt q) := by
    have : 2 * Real.log N ≤ Real.log N ^ 2 := by nlinarith
    nlinarith [mul_le_mul this hsN (Real.sqrt_nonneg _) (sq_nonneg _)]
  linarith

lemma mean_square_le (N : ℕ) (S : ℕ → ℝ) (B : ℝ) (hS : ∀ m ≤ N, S m ≤ B) (hS0 : ∀ m, 0 ≤ S m)
    (hN : 1 ≤ N) :
    S N ^ 2 + (∑ k ∈ range (N - 1), S (k + 1) ^ 2) / N ≤ 2 * B ^ 2 := by
  have hB0 : 0 ≤ B := (hS0 N).trans (hS N le_rfl)
  have h1 : S N ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (hS0 N) (hS N le_rfl) 2
  have h2 : ∑ k ∈ range (N - 1), S (k + 1) ^ 2 ≤ ∑ _k ∈ range (N - 1), B ^ 2 :=
    Finset.sum_le_sum fun k hk => pow_le_pow_left₀ (hS0 _)
      (hS _ (by have := Finset.mem_range.mp hk; omega)) 2
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h3 : ((N - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
  have h4 : (∑ k ∈ range (N - 1), S (k + 1) ^ 2) / N ≤ B ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg B]
  linarith

theorem psq_bound2 (hBig : BigQBound) (ε : ℝ) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ p : ℕ, p.Prime → N0 ≤ (p ^ 2) ^ 2 → ∀ (a : ℤ), a.natAbs.Coprime (p ^ 2) →
      ∀ M : ℕ, p ^ 2 < M → M ≤ (p ^ 2) ^ 2 →
        ‖∑ n ∈ range M, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          ex ((n : ℝ) * ((a : ℝ) / ((p ^ 2 : ℕ) : ℝ)))‖ ≤
          (((p ^ 2) ^ 2 : ℕ) : ℝ) ^ ((3 / 4 : ℝ) + ε) := by
  obtain ⟨N1, hN1⟩ := log_sq_absorb ε hε
  refine ⟨N1 + 10 ^ 16, fun p hp hN a ha M hM1 hM2 => ?_⟩
  have hp4 : (p ^ 2) ^ 2 = p ^ 4 := by rw [← pow_mul]
  have hp1000 : 10000 ≤ p := by
    by_contra h
    push_neg at h
    have h1 : p ^ 4 ≤ 9999 ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have h2 : (9999 : ℕ) ^ 4 < 10 ^ 16 := by norm_num
    have h3 : 10 ^ 16 ≤ (p ^ 2) ^ 2 := le_trans (Nat.le_add_left _ _) hN
    rw [hp4] at h3
    omega
  have hp2 : 10 ^ 8 ≤ p ^ 2 := by
    calc 10 ^ 8 = 10000 ^ 2 := by norm_num
      _ ≤ p ^ 2 := Nat.pow_le_pow_left hp1000 2
  have hq3 : 3 ≤ p ^ 2 := by omega
  have hqM : p ^ 2 < M := hM1
  have hM8 : 10 ^ 8 + 1 ≤ M := by omega
  have hE := expsum_bound hBig a hq3 ha hqM hM8
  refine hE.trans ?_

  have hpR : (10000 : ℝ) ≤ p := by exact_mod_cast hp1000
  have hp0 : (0 : ℝ) < p := by linarith
  have hQ : (((p ^ 2) ^ 2 : ℕ) : ℝ) = (p : ℝ) ^ 4 := by push_cast; ring
  have hqR : (((p ^ 2 : ℕ)) : ℝ) = (p : ℝ) ^ 2 := by push_cast; ring
  have hMQ : (M : ℝ) ≤ (p : ℝ) ^ 4 := by
    have : (M : ℝ) ≤ (((p ^ 2) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hM2
    rwa [hQ] at this
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hsq : Real.sqrt (((p ^ 2 : ℕ)) : ℝ) = p := by
    rw [hqR, Real.sqrt_sq hp0.le]
  have hsqM : Real.sqrt (M : ℝ) ≤ (p : ℝ) ^ 2 := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have hlogM : Real.log M ≤ Real.log ((p : ℝ) ^ 4) := Real.log_le_log hM0 hMQ
  have hlogM0 : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast (show 1 ≤ M by omega))
  set Q : ℝ := (p : ℝ) ^ 4 with hQdef
  have hQ1 : (N1 : ℝ) ≤ Q := by
    have : N1 ≤ (p ^ 2) ^ 2 := le_trans (Nat.le_add_right _ _) hN
    have : (N1 : ℝ) ≤ (((p ^ 2) ^ 2 : ℕ) : ℝ) := by exact_mod_cast this
    rwa [hQ] at this
  have habs := hN1 Q hQ1
  have hQ0 : 0 < Q := by positivity
  have hQ34 : Q ^ (3 / 4 : ℝ) = (p : ℝ) ^ 3 := by
    rw [hQdef, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]; norm_num
  have hbr : Real.sqrt ((((p ^ 2 : ℕ)) : ℝ) * M) + M / Real.sqrt (((p ^ 2 : ℕ)) : ℝ) ≤ 2 * (p : ℝ) ^ 3 := by
    rw [Real.sqrt_mul (by positivity), hsq]
    have h1 : (p : ℝ) * Real.sqrt M ≤ (p : ℝ) ^ 3 := by
      calc (p : ℝ) * Real.sqrt M ≤ p * (p : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsqM hp0.le
        _ = (p : ℝ) ^ 3 := by ring
    have h2 : (M : ℝ) / p ≤ (p : ℝ) ^ 3 := by
      rw [div_le_iff₀ hp0]; nlinarith
    linarith
  rw [hQ, Real.rpow_add hQ0, hQ34]
  have hl2 : Real.log M ^ 2 ≤ Real.log Q ^ 2 := pow_le_pow_left₀ hlogM0 hlogM 2
  calc Real.log M ^ 2 * (Real.sqrt ((((p ^ 2 : ℕ)) : ℝ) * M) + M / Real.sqrt (((p ^ 2 : ℕ)) : ℝ))
      ≤ Real.log Q ^ 2 * (2 * (p : ℝ) ^ 3) := mul_le_mul hl2 hbr (by positivity) (by positivity)
    _ = (p : ℝ) ^ 3 * (2 * Real.log Q ^ 2) := by ring
    _ ≤ (p : ℝ) ^ 3 * Q ^ ε := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith [sq_nonneg (Real.log Q)]

lemma corr_eq_pairs (f : ℕ → ℝ) (M q : ℕ) (hq : 0 < q) :
    ∑ h ∈ Icc 1 ((M - 1) / q), ∑ n ∈ range (M - q * h), f n * f (n + q * h) =
      ∑ x ∈ (range M ×ˢ range M).filter
        (fun x => x.1 < x.2 ∧ ((x.1 : ZMod q) = (x.2 : ZMod q))), f x.1 * f x.2 := by
  rw [Finset.sum_sigma']
  apply Finset.sum_nbij' (fun x => (x.2, x.2 + q * x.1)) (fun y => ⟨(y.2 - y.1) / q, y.1⟩)
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    have hpos : 0 < q * x.1 := Nat.mul_pos hq (by omega)
    refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
    push_cast
    rw [ZMod.natCast_self, zero_mul, add_zero]
  · intro y hy
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hy
    obtain ⟨⟨hy1, hy2⟩, hlt, hcls⟩ := hy
    have hd : q ∣ y.2 - y.1 :=
      (Nat.modEq_iff_dvd' hlt.le).mp ((ZMod.natCast_eq_natCast_iff _ _ _).mp hcls)
    have hmul : q * ((y.2 - y.1) / q) = y.2 - y.1 := Nat.mul_div_cancel' hd
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range]
    refine ⟨⟨Nat.div_pos (Nat.le_of_dvd (by omega) hd) hq,
      Nat.div_le_div_right (by omega)⟩, by omega⟩
  · intro x hx
    simp only [Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ hq]
  · intro y hy
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hy
    obtain ⟨⟨hy1, hy2⟩, hlt, hcls⟩ := hy
    have hd : q ∣ y.2 - y.1 :=
      (Nat.modEq_iff_dvd' hlt.le).mp ((ZMod.natCast_eq_natCast_iff _ _ _).mp hcls)
    have hmul : q * ((y.2 - y.1) / q) = y.2 - y.1 := Nat.mul_div_cancel' hd
    ext
    · rfl
    · simp only; rw [hmul]; omega
  · intro x hx; rfl

lemma sum_sq_fibers (f : ℕ → ℝ) (M q : ℕ) [NeZero q] :
    ∑ r : ZMod q, (∑ n ∈ (range M).filter (fun n : ℕ => ((n : ZMod q)) = r), f n) ^ 2 =
      ∑ n ∈ range M, f n ^ 2 + 2 * ∑ x ∈ (range M ×ˢ range M).filter
        (fun x => x.1 < x.2 ∧ ((x.1 : ZMod q) = (x.2 : ZMod q))), f x.1 * f x.2 := by
  set T := (range M ×ˢ range M).filter (fun x : ℕ × ℕ => ((x.1 : ZMod q) = (x.2 : ZMod q))) with hT
  have h1 : ∑ r : ZMod q, (∑ n ∈ (range M).filter (fun n : ℕ => ((n : ZMod q)) = r), f n) ^ 2 =
      ∑ x ∈ T, f x.1 * f x.2 := by
    rw [← Finset.sum_fiberwise T (fun x : ℕ × ℕ => ((x.1 : ZMod q))) (fun x => f x.1 * f x.2)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext x
    simp only [hT, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨⟨h1, h3⟩, by rw [h2, h4]⟩, h2⟩
    · rintro ⟨⟨⟨h1, h3⟩, h5⟩, h2⟩; exact ⟨⟨h1, h2⟩, h3, by rw [← h5]; exact h2⟩
  rw [h1]

  rw [← Finset.sum_filter_add_sum_filter_not T (fun x : ℕ × ℕ => x.1 < x.2)]
  rw [← Finset.sum_filter_add_sum_filter_not (T.filter (fun x : ℕ × ℕ => ¬ x.1 < x.2))
    (fun x : ℕ × ℕ => x.1 = x.2)]
  have hlt : T.filter (fun x : ℕ × ℕ => x.1 < x.2) = (range M ×ˢ range M).filter
      (fun x => x.1 < x.2 ∧ ((x.1 : ZMod q) = (x.2 : ZMod q))) := by
    ext x; simp only [hT, Finset.mem_filter]; tauto
  have hdiag : ∑ x ∈ (T.filter (fun x : ℕ × ℕ => ¬ x.1 < x.2)).filter (fun x : ℕ × ℕ => x.1 = x.2),
      f x.1 * f x.2 = ∑ n ∈ range M, f n ^ 2 := by
    symm
    apply Finset.sum_nbij' (fun n => (n, n)) (fun x => x.1)
    · intro n hn
      simp only [Finset.mem_coe, Finset.mem_range] at hn
      simp [hT, hn]
    · intro x hx
      simp only [Finset.mem_coe, hT, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
      simp only [Finset.mem_coe, Finset.mem_range]
      exact hx.1.1.1.1
    · intro n _; rfl
    · intro x hx
      simp only [Finset.mem_coe, hT, Finset.mem_filter] at hx
      ext
      · rfl
      · exact hx.2
    · intro n _; simp [sq]
  have hgt : ∑ x ∈ (T.filter (fun x : ℕ × ℕ => ¬ x.1 < x.2)).filter (fun x : ℕ × ℕ => ¬ x.1 = x.2),
      f x.1 * f x.2 = ∑ x ∈ T.filter (fun x : ℕ × ℕ => x.1 < x.2), f x.1 * f x.2 := by
    apply Finset.sum_nbij' Prod.swap Prod.swap
    · intro x hx
      simp only [Finset.mem_coe, hT, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx ⊢
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hx
      exact ⟨⟨⟨h2, h1⟩, h3.symm⟩, by simp only [Prod.fst_swap, Prod.snd_swap]; omega⟩
    · intro x hx
      simp only [Finset.mem_coe, hT, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx ⊢
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hx
      exact ⟨⟨⟨⟨h2, h1⟩, h3.symm⟩, by simp only [Prod.fst_swap, Prod.snd_swap]; omega⟩,
        by simp only [Prod.fst_swap, Prod.snd_swap]; omega⟩
    · intro x _; exact Prod.swap_swap x
    · intro x _; exact Prod.swap_swap x
    · intro x _; simp only [Prod.fst_swap, Prod.snd_swap]; ring
  rw [hdiag, hgt, hlt]
  ring

lemma variance_bound {q : ℕ} [NeZero q] (A : ZMod q → ℂ) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ‖∑ r, A r * χ r‖ ≤ B) :
    ∑ r ∈ univ.filter IsUnit,
      ‖A r - (∑ s ∈ univ.filter IsUnit, A s) / (q.totient : ℂ)‖ ^ 2 ≤ B ^ 2 := by
  classical
  set U : Finset (ZMod q) := univ.filter IsUnit with hU
  have hUcard : U.card = q.totient := by rw [hU, card_units_filter]
  have hm0 : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hm0' : (q.totient : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
  set Abar : ℂ := (∑ r ∈ U, A r) / (q.totient : ℂ) with hAbar
  set A' : ZMod q → ℂ := fun r => if IsUnit r then A r - Abar else 0 with hA'
  have hhat : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∑ r, A' r * χ r = ∑ r, A r * χ r := by
    intro χ hχ
    have h0 : ∑ r, χ r = 0 := MulChar.sum_eq_zero_of_ne_one hχ
    have h : ∀ r, A' r * χ r = A r * χ r - Abar * χ r := by
      intro r; by_cases hu : IsUnit r
      · simp only [hA', if_pos hu]; ring
      · simp only [hA', if_neg hu, MulChar.map_nonunit χ hu]; ring
    simp_rw [h]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h0, mul_zero, sub_zero]
  have hhat1 : ∑ r, A' r * (1 : DirichletCharacter ℂ q) r = 0 := by
    have h : ∀ r, A' r * (1 : DirichletCharacter ℂ q) r = if IsUnit r then A r - Abar else 0 := by
      intro r; by_cases hu : IsUnit r
      · simp only [hA', if_pos hu, MulChar.one_apply hu, mul_one]
      · simp only [hA', if_neg hu, zero_mul]
    simp_rw [h]
    rw [← Finset.sum_filter, ← hU, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hUcard,
      hAbar]
    field_simp
    ring
  have hsum : ∑ χ : DirichletCharacter ℂ q, ‖∑ r, A' r * χ r‖ ^ 2 ≤ q.totient * B ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ q)), hhat1,
      norm_zero, sq, mul_zero, zero_add]
    calc ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q), ‖∑ r, A' r * χ r‖ ^ 2
        ≤ ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q), B ^ 2 := by
          refine Finset.sum_le_sum fun χ hχ => ?_
          have hχ1 : χ ≠ 1 := Finset.ne_of_mem_erase hχ
          rw [hhat χ hχ1]
          exact pow_le_pow_left₀ (norm_nonneg _) (hB χ hχ1) 2
      _ = ((univ.erase (1 : DirichletCharacter ℂ q)).card : ℝ) * B ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ q.totient * B ^ 2 := by
          gcongr
          have := Finset.card_erase_le (s := (univ : Finset (DirichletCharacter ℂ q))) (a := 1)
          rw [card_chars] at this
          exact_mod_cast this
  have hvar : ∑ r ∈ U, ‖A' r‖ ^ 2 ≤ B ^ 2 := by
    have hP := parseval A'
    rw [hP] at hsum
    exact le_of_mul_le_mul_left hsum hm0
  calc ∑ r ∈ U, ‖A r - Abar‖ ^ 2 = ∑ r ∈ U, ‖A' r‖ ^ 2 := by
        refine Finset.sum_congr rfl fun r hr => ?_
        simp only [hA', if_pos (Finset.mem_filter.mp hr).2]
    _ ≤ B ^ 2 := hvar

lemma variance_real {q : ℕ} [NeZero q] (a : ZMod q → ℝ) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ‖∑ r, (a r : ℂ) * χ r‖ ≤ B) :
    ∑ r ∈ univ.filter IsUnit, a r ^ 2 - (∑ r ∈ univ.filter IsUnit, a r) ^ 2 / q.totient ≤ B ^ 2 := by
  have h := variance_bound (fun r => (a r : ℂ)) B hB0 hB
  set U : Finset (ZMod q) := univ.filter IsUnit with hU
  have hφ : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  set m : ℝ := (∑ r ∈ U, a r) / q.totient with hm
  have hcast : ∀ r, ‖(a r : ℂ) - (∑ s ∈ U, (a s : ℂ)) / (q.totient : ℂ)‖ ^ 2 = (a r - m) ^ 2 := by
    intro r
    have e : ((a r - m : ℝ) : ℂ) = (a r : ℂ) - (∑ s ∈ U, (a s : ℂ)) / (q.totient : ℂ) := by
      rw [hm]; push_cast; ring
    rw [← e, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp only [hcast] at h
  have hUc : (U.card : ℝ) = q.totient := by rw [hU, card_units_filter]
  have h2 : ∑ r ∈ U, (a r - m) ^ 2 = ∑ r ∈ U, a r ^ 2 - 2 * m * ∑ r ∈ U, a r + U.card * m ^ 2 := by
    have : ∀ r ∈ U, (a r - m) ^ 2 = a r ^ 2 - 2 * m * a r + m ^ 2 := fun r _ => by ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]
  have h3 : 2 * m * ∑ r ∈ U, a r - U.card * m ^ 2 = (∑ r ∈ U, a r) ^ 2 / q.totient := by
    rw [hUc, hm]; field_simp; ring
  linarith

lemma var_core (hBig : BigQBound) {N p M : ℕ} (hp : p.Prime) (hN : 10 ^ 16 ≤ N)
    (hpN : (p ^ 2) ^ 2 ≤ N) (hMN : M ≤ N) (hM4 : N ^ 3 < M ^ 4) :
    (∑ h ∈ Icc 1 ((M - 1) / p ^ 2), ∑ n ∈ range (M - p ^ 2 * h),
        (fun n : ℕ => if p ∣ n then (0 : ℝ) else ArithmeticFunction.vonMangoldt n) n *
        (fun n : ℕ => if p ∣ n then (0 : ℝ) else ArithmeticFunction.vonMangoldt n) (n + p ^ 2 * h)) -
      (∑ n ∈ (range M).filter (fun n => ¬ p ∣ n), ArithmeticFunction.vonMangoldt n) ^ 2 /
        ((2 : ℝ) * (p : ℝ) * ((p : ℝ) - 1)) ≤ (N : ℝ) * Real.log N ^ 4 / 8 := by
  set f : ℕ → ℝ := fun n : ℕ => if p ∣ n then (0 : ℝ) else ArithmeticFunction.vonMangoldt n with hf
  have hp2 : 2 ≤ p := hp.two_le
  have hq0 : 0 < p ^ 2 := by positivity
  haveI : NeZero (p ^ 2) := ⟨by positivity⟩

  have hp3 : p ^ 3 < M := by
    have h1 : (p ^ 3) ^ 4 ≤ N ^ 3 := by
      calc (p ^ 3) ^ 4 = ((p ^ 2) ^ 2) ^ 3 := by ring
        _ ≤ N ^ 3 := Nat.pow_le_pow_left hpN 3
    exact (Nat.pow_lt_pow_iff_left (by norm_num)).mp (lt_of_le_of_lt h1 hM4)
  have hqM : p ^ 2 < M := lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by norm_num)) hp3
  have hM8 : 10 ^ 8 + 1 ≤ M := by
    by_contra h
    push_neg at h
    have h1 : M ^ 4 ≤ (10 ^ 8) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have h2 : (10 ^ 16) ^ 3 ≤ N ^ 3 := Nat.pow_le_pow_left hN 3
    have h3 : ((10 : ℕ) ^ 8) ^ 4 ≤ (10 ^ 16) ^ 3 := by norm_num
    omega
  have hq3 : 3 ≤ p ^ 2 := by nlinarith
  rw [corr_eq_pairs f M (p ^ 2) hq0]
  have hsq := sum_sq_fibers f M (p ^ 2)

  set a : ZMod (p ^ 2) → ℝ := fun r => ∑ n ∈ (range M).filter (fun n : ℕ => ((n : ZMod (p ^ 2))) = r), f n
    with ha
  have hnu : ∀ n : ℕ, ¬ IsUnit ((n : ZMod (p ^ 2))) → f n = 0 := by
    intro n hn
    have : p ∣ n := by
      rw [ZMod.isUnit_iff_coprime] at hn
      by_contra hpn
      exact hn (Nat.Coprime.pow_right 2 ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpn).symm)
    simp [hf, this]
  have ha0 : ∀ r : ZMod (p ^ 2), ¬ IsUnit r → a r = 0 := by
    intro r hr
    refine Finset.sum_eq_zero fun n hn => hnu n ?_
    rw [(Finset.mem_filter.mp hn).2]; exact hr
  have hsqU : ∑ r : ZMod (p ^ 2), a r ^ 2 = ∑ r ∈ univ.filter IsUnit, a r ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs with hr
    · rfl
    · rw [ha0 r hr]; ring
  have hsumU : ∑ r ∈ univ.filter IsUnit, a r =
      ∑ n ∈ (range M).filter (fun n => ¬ p ∣ n), ArithmeticFunction.vonMangoldt n := by
    have h1 : ∑ r ∈ univ.filter IsUnit, a r = ∑ r : ZMod (p ^ 2), a r := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs with hr
      · rfl
      · rw [ha0 r hr]
    rw [h1, ha, Finset.sum_fiberwise (range M) (fun n : ℕ => ((n : ZMod (p ^ 2)))) f,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [hf]
    split_ifs <;> simp_all

  have hchar : ∀ χ : DirichletCharacter ℂ (p ^ 2), χ ≠ 1 →
      ‖∑ r, (a r : ℂ) * χ r‖ ≤ Real.sqrt M * Real.log M ^ 2 / 2 := by
    intro χ hχ
    have h1 : ∑ r, (a r : ℂ) * χ r = ∑ n ∈ range M, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ n := by
      have h2 : ∑ r, (a r : ℂ) * χ r = ∑ n ∈ range M, (f n : ℂ) * χ n := by
        rw [← Finset.sum_fiberwise (range M) (fun n : ℕ => ((n : ZMod (p ^ 2))))
          (fun n => (f n : ℂ) * χ n)]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [ha]; push_cast; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [(Finset.mem_filter.mp hn).2]
      rw [h2]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hpn : p ∣ n
      · have hnu' : ¬ IsUnit ((n : ZMod (p ^ 2))) := by
          rw [ZMod.isUnit_iff_coprime]
          intro hc
          exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd
            (Nat.Coprime.coprime_dvd_right (dvd_pow_self p two_ne_zero) hc).symm hpn)
        rw [MulChar.map_nonunit χ hnu', mul_zero, mul_zero]
      · simp [hf, hpn]
    rw [h1]
    exact char_sum_range_big hBig χ hq3 hM8 hqM hχ
  have hvar := variance_real a _ (by positivity) hchar

  have hφ : ((p ^ 2).totient : ℝ) = (p : ℝ) * ((p : ℝ) - 1) := by
    rw [Nat.totient_prime_pow hp (by norm_num)]
    have : 1 ≤ p := hp.one_lt.le
    push_cast [Nat.cast_sub this]
    ring
  have hφpos : (0 : ℝ) < (p : ℝ) * ((p : ℝ) - 1) := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    nlinarith
  rw [hφ] at hvar
  rw [hsqU] at hsq
  rw [hsumU] at hvar
  have hf2 : 0 ≤ ∑ n ∈ range M, f n ^ 2 := Finset.sum_nonneg fun n _ => sq_nonneg _

  have hMR : (10 : ℝ) ^ (8 : ℕ) + 1 ≤ (M : ℝ) := by exact_mod_cast hM8
  have hM0 : (0 : ℝ) < M := by linarith [show (0 : ℝ) < 10 ^ (8 : ℕ) by positivity]
  have hMN' : (M : ℝ) ≤ N := by exact_mod_cast hMN
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
  have hlogMN : Real.log M ≤ Real.log N := Real.log_le_log hM0 hMN'
  have hB2 : (Real.sqrt M * Real.log M ^ 2 / 2) ^ 2 = M * Real.log M ^ 4 / 4 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hM0.le]; ring
  rw [hB2] at hvar
  have hfin : (M : ℝ) * Real.log M ^ 4 ≤ N * Real.log N ^ 4 :=
    mul_le_mul hMN' (pow_le_pow_left₀ hlogM hlogMN 4) (by positivity) (by positivity)
  set S := ∑ n ∈ (range M).filter (fun n => ¬ p ∣ n), ArithmeticFunction.vonMangoldt n
  set P := ∑ x ∈ (range M ×ˢ range M).filter
      (fun x => x.1 < x.2 ∧ ((x.1 : ZMod (p ^ 2)) = (x.2 : ZMod (p ^ 2)))), f x.1 * f x.2
  have hdiv : S ^ 2 / (2 * (p : ℝ) * ((p : ℝ) - 1)) = (S ^ 2 / ((p : ℝ) * ((p : ℝ) - 1))) / 2 := by
    field_simp
  rw [hdiv]
  linarith

end TwistedGRHResidue
end TwistedGRHResidueSection
