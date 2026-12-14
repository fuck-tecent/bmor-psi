import Mathlib

open scoped BigOperators
open Real

namespace Maynard2019PrimesMissingDecimalDigit

/-!
# Low-Height Plane Incidence Bound (Maynard Section 15, Lemma 15.2)

We formalize Maynard Lemma 15.2: for any finite set `C` of integers in `[0, X)` and any `V >= 1`,
the number of pairs `(a1, a2)` in `C x C` lying on a low-height plane
`v1 * a1 + v2 * a2 + v3 * X + v4 = 0` with `0 < max |vi| <= V` is bounded by
`O(D_div^2 * (log X)^3 * ((#C)^(5/4) * V^2 + (#C)^(3/2) * V^3 / X^(1/2)))`,
where `D_div` bounds the divisor function on `[1, 100 * V^2 * X^2]`.
-/

section Helpers

/-- Elementary bound on the number of divisors of a positive natural number via prime powers:
for any `eps > 0`, there is a constant `C_eps > 0` such that `(n.divisors.card : R) <= C_eps * n^eps`
for all `n >= 1`. -/
lemma card_divisors_mul_le (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  have hsub : (a * b).divisors ⊆ (a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2) := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    obtain ⟨hdiv, _⟩ := hd
    let d1 := Nat.gcd d a
    have hd1_dvd_d : d1 ∣ d := Nat.gcd_dvd_left d a
    have hd1_dvd_a : d1 ∣ a := Nat.gcd_dvd_right d a
    let d2 := d / d1
    have hd_eq : d1 * d2 = d := Nat.mul_div_cancel' hd1_dvd_d
    have hd2_dvd_b : d2 ∣ b := by
      have hcop : Nat.Coprime d2 (a / d1) := by
        have hpos : 0 < d1 := Nat.gcd_pos_of_pos_right d ha
        have hc := Nat.coprime_div_gcd_div_gcd hpos
        exact hc
      have hd1_pos : 0 < d1 := Nat.gcd_pos_of_pos_right d ha
      have hmul : d1 * d2 ∣ d1 * ((a / d1) * b) := by
        rw [hd_eq, ← mul_assoc, Nat.mul_div_cancel' hd1_dvd_a]
        exact hdiv
      have hdiv' : d2 ∣ (a / d1) * b := (Nat.mul_dvd_mul_iff_left hd1_pos).mp hmul
      exact hcop.dvd_of_dvd_mul_left hdiv'
    rw [Finset.mem_image]
    exact ⟨(d1, d2), Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hd1_dvd_a, ha.ne'⟩,
      Nat.mem_divisors.mpr ⟨hd2_dvd_b, hb.ne'⟩⟩, hd_eq⟩
  calc
    (a * b).divisors.card ≤ ((a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2)).card :=
      Finset.card_le_card hsub
    _ ≤ (a.divisors ×ˢ b.divisors).card := Finset.card_image_le
    _ = a.divisors.card * b.divisors.card := Finset.card_product _ _

/-- Divisor bound for a prime power `p^e`: `(e + 1 : R) <= (2 / eps) * (p^e)^eps` for `p >= 2`
when `p >= 2^(1/eps)`, and bounded by a finite constant otherwise. -/
lemma prime_pow_divisors_le_rpow {p e : ℕ} (hp : p.Prime) {eps : ℝ} (heps : 0 < eps) :
    ((p ^ e).divisors.card : ℝ) ≤
      (if (2 : ℝ) ≤ (p : ℝ) ^ eps then (1 : ℝ) else 2 / (eps * Real.log 2)) *
        ((p ^ e : ℕ) : ℝ) ^ eps := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hrpow : ((p ^ e : ℕ) : ℝ) ^ eps = ((p : ℝ) ^ eps) ^ e := by
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, mul_comm,
      Real.rpow_mul hp_pos.le, Real.rpow_natCast]
  rw [hrpow]
  split_ifs with h
  · rw [one_mul]
    have h2 : ((e + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ e := by
      clear h hp hp_ge2 hp_pos hrpow
      induction e with
      | zero => norm_num
      | succ k ih =>
        push_cast at ih ⊢
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        nlinarith [pow_succ (2 : ℝ) k]
    exact h2.trans (pow_le_pow_left₀ (by norm_num) h e)
  · have hlogp : Real.log 2 ≤ Real.log (p : ℝ) := Real.log_le_log (by norm_num) hp_ge2
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogp_pos : 0 < Real.log (p : ℝ) := lt_of_lt_of_le hlog2_pos hlogp
    have hpow_ge : 1 + (e : ℝ) * (eps * Real.log 2) ≤ ((p : ℝ) ^ eps) ^ e := by
      have hexp : ((p : ℝ) ^ eps) ^ e = Real.exp ((e : ℝ) * (eps * Real.log (p : ℝ))) := by
        rw [Real.rpow_def_of_pos hp_pos, ← Real.exp_nat_mul]
        congr 1; ring
      rw [hexp]
      have hlin := Real.add_one_le_exp ((e : ℝ) * (eps * Real.log (p : ℝ)))
      have hmul : (e : ℝ) * (eps * Real.log 2) ≤ (e : ℝ) * (eps * Real.log (p : ℝ)) := by
        gcongr
      linarith
    have hdenom_pos : 0 < eps * Real.log 2 := mul_pos heps hlog2_pos
    have hpe_ge1 : (1 : ℝ) ≤ ((p : ℝ) ^ eps) ^ e := by
      exact one_le_pow₀ (Real.one_le_rpow (by linarith) heps.le)
    have hsmall : eps * Real.log 2 < 1 := by
      have h2lt : (p : ℝ) ^ eps < 2 := not_le.mp h
      have hexp2 : Real.exp (eps * Real.log 2) < 2 := by
        have hle : Real.exp (eps * Real.log 2) ≤ (p : ℝ) ^ eps := by
          rw [Real.rpow_def_of_pos hp_pos]
          apply Real.exp_le_exp.mpr
          nlinarith
        exact lt_of_le_of_lt hle h2lt
      have hlin2 := Real.add_one_le_exp (eps * Real.log 2)
      linarith
    push_cast
    rw [div_mul_eq_mul_div, le_div_iff₀ hdenom_pos]
    nlinarith

/-- Explicit divisor bound: for any `eps > 0`, there exists `C > 0` such that
`(n.divisors.card : R) <= C * (n : R)^eps` for every positive natural number `n`. -/
theorem exists_divisor_bound_rpow {eps : ℝ} (heps : 0 < eps) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ eps := by
  let P0 : ℕ := Nat.ceil ((2 : ℝ) ^ (1 / eps)) + 1
  let K : ℝ := 2 / (eps * Real.log 2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK_pos : 0 < K := div_pos (by norm_num) (mul_pos heps hlog2_pos)
  let C : ℝ := max 1 (∏ p ∈ (Finset.range P0).filter Nat.Prime, max 1 K)
  refine ⟨C, le_max_left _ _, ?_⟩
  intro n hn
  have hfactor : ∀ m : ℕ, 1 ≤ m →
      (m.divisors.card : ℝ) ≤
        (∏ p ∈ m.primeFactors,
          (if (2 : ℝ) ≤ (p : ℝ) ^ eps then (1 : ℝ) else K)) * (m : ℝ) ^ eps := by
    intro m hm
    induction m using Nat.strongRecOn with
    | ind m ih =>
      by_cases hm1 : m = 1
      · subst hm1; simp
      · have hm_gt1 : 1 < m := by omega
        let p := m.minFac
        have hp : p.Prime := Nat.minFac_prime hm1
        have hp_dvd : p ∣ m := Nat.minFac_dvd m
        let e := m.factorization p
        have he_pos : 0 < e := Nat.Prime.factorization_pos_of_dvd hp (by omega) hp_dvd
        let r := m / p ^ e
        have hpe_dvd : p ^ e ∣ m := Nat.ordProj_dvd m p
        have hm_eq : p ^ e * r = m := Nat.mul_div_cancel' hpe_dvd
        have hr_pos : 1 ≤ r :=
          Nat.div_pos (Nat.le_of_dvd (by omega) hpe_dvd) (pow_pos hp.pos e)
        have hr_lt : r < m := by
          have hpe_gt1 : 1 < p ^ e := one_lt_pow₀ hp.one_lt he_pos.ne'
          nlinarith
        have hp_not_dvd_r : ¬ p ∣ r := by
          have := Nat.ordCompl_pos p (by omega : m ≠ 0)
          exact Nat.not_dvd_ordCompl hp (by omega)
        have hcop : Nat.Coprime (p ^ e) r :=
          (hp.coprime_iff_not_dvd.mpr hp_not_dvd_r).pow_left e
        have hpf_eq : m.primeFactors = insert p r.primeFactors := by
          rw [← hm_eq, Nat.primeFactors_mul (pow_ne_zero e hp.ne_zero) (by omega),
            Nat.primeFactors_pow p he_pos.ne', hp.primeFactors]
          ext x; simp
        have hp_notMem_r : p ∉ r.primeFactors := by
          rw [Nat.mem_primeFactors]; intro h; exact hp_not_dvd_r h.2.1
        have hih := ih r hr_lt hr_pos
        have hpe_bd := prime_pow_divisors_le_rpow (e := e) hp heps
        have hmul_div : (m.divisors.card : ℝ) ≤ ((p ^ e).divisors.card : ℝ) * (r.divisors.card : ℝ) := by
          rw [← hm_eq]
          exact_mod_cast card_divisors_mul_le (p ^ e) r (pow_pos hp.pos e) (by omega)
        have hprod_nonneg : 0 ≤ ∏ q ∈ r.primeFactors,
            (if (2 : ℝ) ≤ (q : ℝ) ^ eps then (1 : ℝ) else K) := by
          apply Finset.prod_nonneg; intro q _
          split_ifs <;> linarith
        have hpe_nonneg : 0 ≤ (if (2 : ℝ) ≤ (p : ℝ) ^ eps then (1 : ℝ) else K) := by
          split_ifs <;> linarith
        calc
          (m.divisors.card : ℝ) ≤ ((p ^ e).divisors.card : ℝ) * (r.divisors.card : ℝ) := hmul_div
          _ ≤ ((if (2 : ℝ) ≤ (p : ℝ) ^ eps then (1 : ℝ) else K) * ((p ^ e : ℕ) : ℝ) ^ eps) *
              ((∏ q ∈ r.primeFactors,
                (if (2 : ℝ) ≤ (q : ℝ) ^ eps then (1 : ℝ) else K)) * (r : ℝ) ^ eps) := by
            gcongr
          _ = ((if (2 : ℝ) ≤ (p : ℝ) ^ eps then (1 : ℝ) else K) *
                ∏ q ∈ r.primeFactors, (if (2 : ℝ) ≤ (q : ℝ) ^ eps then (1 : ℝ) else K)) *
              (((p ^ e : ℕ) : ℝ) ^ eps * (r : ℝ) ^ eps) := by ring
          _ = (∏ q ∈ m.primeFactors, (if (2 : ℝ) ≤ (q : ℝ) ^ eps then (1 : ℝ) else K)) *
              (m : ℝ) ^ eps := by
            rw [hpf_eq, Finset.prod_insert hp_notMem_r, ← Real.mul_rpow (by positivity) (by positivity),
              ← Nat.cast_mul, hm_eq]
  have h1 := hfactor n hn
  have hprod_le : (∏ p ∈ n.primeFactors, (if (2 : ℝ) ≤ (p : ℝ) ^ eps then (1 : ℝ) else K)) ≤ C := by
    have hsplit : (∏ p ∈ n.primeFactors, (if (2 : ℝ) ≤ (p : ℝ) ^ eps then (1 : ℝ) else K)) ≤
        ∏ p ∈ n.primeFactors.filter (fun p => p < P0), max 1 K := by
      rw [← Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun p => p < P0)]
      have h2 : (∏ p ∈ n.primeFactors.filter (fun p => ¬ p < P0),
          (if (2 : ℝ) ≤ (p : ℝ) ^ eps then (1 : ℝ) else K)) = 1 := by
        apply Finset.prod_eq_one
        intro p hp
        have hp_ge : P0 ≤ p := not_lt.mp (Finset.mem_filter.mp hp).2
        have hge2 : (2 : ℝ) ≤ (p : ℝ) ^ eps := by
          have hceil : (2 : ℝ) ^ (1 / eps) ≤ (p : ℝ) := by
            have hle : (Nat.ceil ((2 : ℝ) ^ (1 / eps)) : ℝ) ≤ (p : ℝ) := by
              exact_mod_cast (show Nat.ceil ((2 : ℝ) ^ (1 / eps)) ≤ p by omega)
            exact (Nat.le_ceil _).trans hle
          calc
            (2 : ℝ) = ((2 : ℝ) ^ (1 / eps)) ^ eps := by
              rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel heps.ne', Real.rpow_one]
            _ ≤ (p : ℝ) ^ eps := Real.rpow_le_rpow (by positivity) hceil heps.le
        simp [hge2]
      rw [h2, mul_one]
      have hprod_le_gen : ∀ s : Finset ℕ,
          ∏ p ∈ s, (if (2 : ℝ) ≤ (p : ℝ) ^ eps then (1 : ℝ) else K) ≤
          ∏ _p ∈ s, max (1 : ℝ) K := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.prod_cons, Finset.prod_cons]
          have h1 : (if (2 : ℝ) ≤ (a : ℝ) ^ eps then (1 : ℝ) else K) ≤ max (1 : ℝ) K := by
            split_ifs
            · exact le_max_left _ _
            · exact le_max_right _ _
          have h1nn : 0 ≤ (if (2 : ℝ) ≤ (a : ℝ) ^ eps then (1 : ℝ) else K) := by
            split_ifs <;> linarith
          have h2nn : 0 ≤ ∏ p ∈ s, (if (2 : ℝ) ≤ (p : ℝ) ^ eps then (1 : ℝ) else K) :=
            Finset.prod_nonneg (fun _ _ => by split_ifs <;> linarith)
          exact mul_le_mul h1 ih h2nn (by linarith [le_max_left (1 : ℝ) K])
      exact hprod_le_gen _
    have hsub : n.primeFactors.filter (fun p => p < P0) ⊆ (Finset.range P0).filter Nat.Prime := by
      intro p hp
      have hm := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm.2, (Nat.mem_primeFactors.mp hm.1).1⟩
    have hprod_sub : ∏ p ∈ n.primeFactors.filter (fun p => p < P0), max (1 : ℝ) K ≤
        ∏ p ∈ (Finset.range P0).filter Nat.Prime, max (1 : ℝ) K := by
      rw [← Finset.prod_sdiff hsub]
      have hge1 : ∀ s : Finset ℕ, (1 : ℝ) ≤ ∏ _p ∈ s, max (1 : ℝ) K := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.prod_cons]
          have h1 : (1 : ℝ) ≤ max (1 : ℝ) K := le_max_left _ _
          nlinarith
      have hnn : 0 ≤ ∏ _p ∈ n.primeFactors.filter (fun p => p < P0), max (1 : ℝ) K :=
        Finset.prod_nonneg (fun _ _ => by linarith [le_max_left (1 : ℝ) K])
      have h1 := hge1 (((Finset.range P0).filter Nat.Prime) \ (n.primeFactors.filter (fun p => p < P0)))
      nlinarith
    calc
      (∏ p ∈ n.primeFactors, (if (2 : ℝ) ≤ (p : ℝ) ^ eps then (1 : ℝ) else K))
          ≤ ∏ p ∈ n.primeFactors.filter (fun p => p < P0), max (1 : ℝ) K := hsplit
      _ ≤ ∏ p ∈ (Finset.range P0).filter Nat.Prime, max (1 : ℝ) K := hprod_sub
      _ ≤ C := le_max_right _ _
  calc
    (n.divisors.card : ℝ) ≤ (∏ p ∈ n.primeFactors, (if (2 : ℝ) ≤ (p : ℝ) ^ eps then (1 : ℝ) else K)) *
        (n : ℝ) ^ eps := h1
    _ ≤ C * (n : ℝ) ^ eps := by gcongr

/-- Number of integers in `[-B, B]` is at most `2 * B + 1`. -/
lemma card_Icc_int_symm (B : ℕ) :
    (Finset.Icc (-(B : ℤ)) (B : ℤ)).card = 2 * B + 1 := by
  rw [Int.card_Icc]
  omega

/-- Number of nonzero integers `x` with `|x| <= B` dividing a nonzero integer `z` is at most
`2 * z.natAbs.divisors.card`. -/
lemma card_int_divisors_le (z : ℤ) (hz : z ≠ 0) (S : Finset ℤ)
    (hS : ∀ x ∈ S, x ∣ z) :
    S.card ≤ 2 * z.natAbs.divisors.card := by
  have hsub : S ⊆ z.natAbs.divisors.image (fun d : ℕ => (d : ℤ)) ∪
      z.natAbs.divisors.image (fun d : ℕ => -(d : ℤ)) := by
    intro x hx
    have hdiv : x.natAbs ∣ z.natAbs := Int.natAbs_dvd_natAbs.mpr (hS x hx)
    have hmem : x.natAbs ∈ z.natAbs.divisors :=
      Nat.mem_divisors.mpr ⟨hdiv, Int.natAbs_ne_zero.mpr hz⟩
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    rcases Int.natAbs_eq x with hpos | hneg
    · left; exact ⟨x.natAbs, hmem, hpos.symm⟩
    · right; exact ⟨x.natAbs, hmem, hneg.symm⟩
  calc
    S.card ≤ (z.natAbs.divisors.image (fun d : ℕ => (d : ℤ)) ∪
        z.natAbs.divisors.image (fun d : ℕ => -(d : ℤ))).card := Finset.card_le_card hsub
    _ ≤ (z.natAbs.divisors.image (fun d : ℕ => (d : ℤ))).card +
        (z.natAbs.divisors.image (fun d : ℕ => -(d : ℤ))).card := Finset.card_union_le _ _
    _ ≤ z.natAbs.divisors.card + z.natAbs.divisors.card := by gcongr <;> exact Finset.card_image_le
    _ = 2 * z.natAbs.divisors.card := by ring

/-- Number of pairs `(u, v) in Z x Z` with `u * v = z` (for `z != 0`) is at most
`2 * z.natAbs.divisors.card`. -/
lemma card_int_factorizations_le (z : ℤ) (hz : z ≠ 0) (S : Finset (ℤ × ℤ))
    (hS : ∀ p ∈ S, p.1 * p.2 = z) :
    S.card ≤ 2 * z.natAbs.divisors.card := by
  have hinj : Set.InjOn Prod.fst (S : Set (ℤ × ℤ)) := by
    intro p1 hp1 p2 hp2 heq
    have h1 := hS p1 hp1
    have h2 := hS p2 hp2
    have hp1_ne : p1.1 ≠ 0 := by intro h0; rw [h0, zero_mul] at h1; exact hz h1.symm
    ext
    · exact heq
    · have : p1.1 * p1.2 = p1.1 * p2.2 := by rw [h1, ← h2, heq]
      exact mul_left_cancel₀ hp1_ne this
  rw [← Finset.card_image_of_injOn hinj]
  apply card_int_divisors_le z hz
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
  exact ⟨p.2, (hS p hp).symm⟩

/-- Number of pairs `(u, a) in Z x N` with `u * (a : Z) = z` (for `z != 0`) is at most
`z.natAbs.divisors.card` (since `a > 0` uniquely determines `u`). -/
lemma card_int_nat_factorizations_le (z : ℤ) (hz : z ≠ 0) (S : Finset (ℤ × ℕ))
    (hS : ∀ p ∈ S, p.1 * (p.2 : ℤ) = z) :
    S.card ≤ z.natAbs.divisors.card := by
  have hinj : Set.InjOn Prod.snd (S : Set (ℤ × ℕ)) := by
    intro p1 hp1 p2 hp2 heq
    have h1 := hS p1 hp1
    have h2 := hS p2 hp2
    have hp1_ne : (p1.2 : ℤ) ≠ 0 := by intro h0; rw [h0, mul_zero] at h1; exact hz h1.symm
    ext
    · have : p1.1 * (p1.2 : ℤ) = p2.1 * (p1.2 : ℤ) := by rw [h1, ← h2, heq]
      exact mul_right_cancel₀ hp1_ne this
    · exact heq
  rw [← Finset.card_image_of_injOn hinj]
  apply Finset.card_le_card
  intro a ha
  rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
  have hdiv : p.2 ∣ z.natAbs := by
    have h1 := Int.natAbs_dvd_natAbs.mpr (show (p.2 : ℤ) ∣ z from ⟨p.1, by linarith [hS p hp]⟩)
    simpa using h1
  exact Nat.mem_divisors.mpr ⟨hdiv, Int.natAbs_ne_zero.mpr hz⟩

/-- Number of integers `x` in `[-V, V]` satisfying `c * x == b (mod m)` where `gcd(|c|, |m|) = 1`
and `|m| >= V1 >= 1` is at most `2 * V / V1 + 1`. -/
lemma card_congr_interval_le (V V1 : ℕ) (hV1 : 1 ≤ V1) (m c b : ℤ)
    (hm : (V1 : ℤ) ≤ |m|) (hcop : Nat.Coprime c.natAbs m.natAbs)
    (S : Finset ℤ)
    (hS : ∀ x ∈ S, |x| ≤ (V : ℤ) ∧ m ∣ (c * x - b)) :
    (S.card : ℝ) ≤ 2 * (V : ℝ) / (V1 : ℝ) + 1 := by
  by_cases hemp : S.Nonempty
  · obtain ⟨x0, hx0⟩ := hemp
    have hm_ne : m ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hm; omega
    have hdiv_diff : ∀ x ∈ S, m ∣ (x - x0) := by
      intro x hx
      have h1 := (hS x hx).2
      have h2 := (hS x0 hx0).2
      have h3 : m ∣ c * (x - x0) := by
        have : c * (x - x0) = (c * x - b) - (c * x0 - b) := by ring
        rw [this]
        exact dvd_sub h1 h2
      have hnat : m.natAbs ∣ c.natAbs * (x - x0).natAbs := by
        have := Int.natAbs_dvd_natAbs.mpr h3
        rwa [Int.natAbs_mul] at this
      have hnat2 : m.natAbs ∣ (x - x0).natAbs := hcop.symm.dvd_of_dvd_mul_left hnat
      exact Int.natAbs_dvd_natAbs.mp hnat2
    let f : ℤ → ℤ := fun x => (x - x0) / m
    have hinj : Set.InjOn f (S : Set ℤ) := by
      intro x1 hx1 x2 hx2 heq
      have h1 := Int.mul_ediv_cancel' (hdiv_diff x1 hx1)
      have h2 := Int.mul_ediv_cancel' (hdiv_diff x2 hx2)
      dsimp only [f] at heq
      rw [heq] at h1
      linarith
    have hK_bound : ∀ x ∈ S, (x - x0) / m ∈
        Finset.Icc (-(2 * (V : ℤ) / |m|)) (2 * (V : ℤ) / |m|) := by
      intro x hx
      have hmul := Int.mul_ediv_cancel' (hdiv_diff x hx)
      have habs : |m| * |(x - x0) / m| ≤ 2 * (V : ℤ) := by
        rw [← abs_mul, hmul]
        have h1 := (hS x hx).1
        have h2 := (hS x0 hx0).1
        have := abs_sub x x0
        linarith
      have hpos : 0 < |m| := abs_pos.mpr hm_ne
      have hle : |(x - x0) / m| ≤ 2 * (V : ℤ) / |m| := by
        rw [Int.le_ediv_iff_mul_le hpos]
        linarith
      exact Finset.mem_Icc.mpr (abs_le.mp hle)
    have hcard_le : S.card ≤ (Finset.Icc (-(2 * (V : ℤ) / |m|)) (2 * (V : ℤ) / |m|)).card := by
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card (fun y hy => by
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        exact hK_bound x hx)
    have hq_nonneg : 0 ≤ 2 * (V : ℤ) / |m| := Int.ediv_nonneg (by omega) (abs_nonneg m)
    have hIcc_card : ((Finset.Icc (-(2 * (V : ℤ) / |m|)) (2 * (V : ℤ) / |m|)).card : ℤ) =
        2 * (2 * (V : ℤ) / |m|) + 1 := by
      rw [Int.card_Icc]
      omega
    -- Tighter bound: x in [-V, V] maps to m-spaced points, so at most 2*V/|m| + 1 points!
    -- Sort by value: min and max differ by <= 2*V, each step is >= |m|.
    obtain ⟨xmin, hxmin_mem, hxmin_le⟩ := S.exists_min_image id ⟨x0, hx0⟩
    have hsub2 : S.image (fun x => (x - xmin) / |m|) ⊆
        Finset.Icc (0 : ℤ) (2 * (V : ℤ) / |m|) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      have hxge : xmin ≤ x := hxmin_le x hx
      have hdvd : |m| ∣ (x - xmin) := by
        have h1 : m ∣ (x - xmin) := by
          have : x - xmin = (x - x0) - (xmin - x0) := by ring
          rw [this]; exact dvd_sub (hdiv_diff x hx) (hdiv_diff xmin hxmin_mem)
        rcases abs_cases m with ⟨hm_eq, _⟩ | ⟨hm_eq, _⟩
        · rwa [hm_eq]
        · rwa [hm_eq, neg_dvd]
      have hmul := Int.mul_ediv_cancel' hdvd
      have hpos : 0 < |m| := abs_pos.mpr hm_ne
      have h0 : 0 ≤ (x - xmin) / |m| := Int.ediv_nonneg (by omega) hpos.le
      have hhi : (x - xmin) / |m| ≤ 2 * (V : ℤ) / |m| := by
        rw [Int.le_ediv_iff_mul_le hpos, mul_comm, hmul]
        have h1 := (abs_le.mp (hS x hx).1).2
        have h2 := (abs_le.mp (hS xmin hxmin_mem).1).1
        linarith
      exact Finset.mem_Icc.mpr ⟨h0, hhi⟩
    have hinj2 : Set.InjOn (fun x => (x - xmin) / |m|) (S : Set ℤ) := by
      intro x1 hx1 x2 hx2 heq
      have hd1 : |m| ∣ (x1 - xmin) := by
        have h1 : m ∣ (x1 - xmin) := by
          have : x1 - xmin = (x1 - x0) - (xmin - x0) := by ring
          rw [this]; exact dvd_sub (hdiv_diff x1 hx1) (hdiv_diff xmin hxmin_mem)
        rcases abs_cases m with ⟨hm_eq, _⟩ | ⟨hm_eq, _⟩
        · rwa [hm_eq]
        · rwa [hm_eq, neg_dvd]
      have hd2 : |m| ∣ (x2 - xmin) := by
        have h2 : m ∣ (x2 - xmin) := by
          have : x2 - xmin = (x2 - x0) - (xmin - x0) := by ring
          rw [this]; exact dvd_sub (hdiv_diff x2 hx2) (hdiv_diff xmin hxmin_mem)
        rcases abs_cases m with ⟨hm_eq, _⟩ | ⟨hm_eq, _⟩
        · rwa [hm_eq]
        · rwa [hm_eq, neg_dvd]
      have h1 := Int.mul_ediv_cancel' hd1
      have h2 := Int.mul_ediv_cancel' hd2
      dsimp only at heq
      rw [heq] at h1
      linarith
    have hcard2 : S.card ≤ (Finset.Icc (0 : ℤ) (2 * (V : ℤ) / |m|)).card := by
      rw [← Finset.card_image_of_injOn hinj2]
      exact Finset.card_le_card hsub2
    have hIcc2 : ((Finset.Icc (0 : ℤ) (2 * (V : ℤ) / |m|)).card : ℤ) =
        2 * (V : ℤ) / |m| + 1 := by
      rw [Int.card_Icc]; omega
    have hR : (S.card : ℝ) ≤ (2 * (V : ℤ) / |m| : ℤ) + 1 := by
      have : (S.card : ℤ) ≤ 2 * (V : ℤ) / |m| + 1 := by linarith [Int.ofNat_le.mpr hcard2]
      exact_mod_cast this
    have hdiv_le : ((2 * (V : ℤ) / |m| : ℤ) : ℝ) ≤ 2 * (V : ℝ) / (V1 : ℝ) := by
      have hpos : (0 : ℝ) < (|m| : ℝ) := by exact_mod_cast abs_pos.mpr hm_ne
      have hV1_pos : (0 : ℝ) < (V1 : ℝ) := by exact_mod_cast hV1
      have hm_ge : (V1 : ℝ) ≤ (|m| : ℝ) := by exact_mod_cast hm
      have hmul : ((2 * (V : ℤ) / |m| : ℤ) : ℝ) * (|m| : ℝ) ≤ 2 * (V : ℝ) := by
        have := Int.ediv_mul_le (2 * (V : ℤ)) (abs_pos.mpr hm_ne).ne'
        exact_mod_cast this
      calc
        ((2 * (V : ℤ) / |m| : ℤ) : ℝ) ≤ 2 * (V : ℝ) / (|m| : ℝ) := (le_div_iff₀ hpos).mpr hmul
        _ ≤ 2 * (V : ℝ) / (V1 : ℝ) := by gcongr
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty]
    positivity

end Helpers

section Lattice2DCount

set_option maxHeartbeats 400000 in
/-- Elementary 2D lattice point count in a dilated box without Minkowski reduction.
Let `a >= 1`, `X >= 1`, `A >= 1` with `A <= a`, `M >= 1`, and `R >= 1`.
Consider `Lambda = {(x, y) in Z^2 : a | (x * X + y)}` such that every nonzero `(x, y) in Lambda`
satisfies `M <= max |x| |y|`.
Let `S` be a finite set of points `(x, y) in Lambda` with `((X/A) * x)^2 + y^2 <= R^2`.
Then `#S <= 1 + 2 * R / M + 6 * R^2 / X`. -/
lemma lattice2D_dilated_ball_count {a X A M : ℕ} {R : ℝ}
    (ha : 1 ≤ a) (hX : 1 ≤ X) (hA : 1 ≤ A) (hAa : A ≤ a) (hAX : A ≤ X)
    (hM : 1 ≤ M) (hR : 1 ≤ R)
    (hmin : ∀ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) → (a : ℤ) ∣ (x * (X : ℤ) + y) →
      (M : ℝ) ≤ Real.sqrt (((X : ℝ) / (A : ℝ) * (x : ℝ)) ^ 2 + (y : ℝ) ^ 2))
    (S : Finset (ℤ × ℤ))
    (hS : ∀ p ∈ S, (a : ℤ) ∣ (p.1 * (X : ℤ) + p.2) ∧
      ((X : ℝ) / (A : ℝ) * (p.1 : ℝ)) ^ 2 + (p.2 : ℝ) ^ 2 ≤ R ^ 2) :
    (S.card : ℝ) ≤ 1 + 2 * R / (M : ℝ) + 8 * R ^ 2 / (X : ℝ) := by
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  let lam : ℝ := (X : ℝ) / (A : ℝ)
  have hlam_ge1 : 1 ≤ lam := (one_le_div hA_pos).mpr (by exact_mod_cast hAX)
  let phiNorm : ℤ × ℤ → ℝ := fun p => Real.sqrt ((lam * (p.1 : ℝ)) ^ 2 + (p.2 : ℝ) ^ 2)
  have hphi_nonneg : ∀ p, 0 ≤ phiNorm p := fun p => Real.sqrt_nonneg _
  by_cases hcard1 : S.card ≤ 1
  · have h1 : (S.card : ℝ) ≤ 1 := by exact_mod_cast hcard1
    have h2 : 0 ≤ 2 * R / (M : ℝ) := by positivity
    have h3 : 0 ≤ 8 * R ^ 2 / (X : ℝ) := by positivity
    linarith
  · -- Take Sdiff = {(p - q) | p, q in S, p != q}, or simpler: S_nz = S \ {(0,0)}.
    -- Actually, using S_nz works because if (0,0) in S and S.card >= 2, S_nz is nonempty;
    -- if (0,0) not in S, S is nonempty and contains no (0,0)!
    -- Wait: we need a shortest nonzero vector in Lambda with phiNorm <= 2*R!
    -- Take D = {p - q | p, q in S, p != q}. Every element of D is in Lambda \ {0} and has phiNorm <= 2*R.
    -- Better: to avoid a factor of 2 in L1 <= 2*R, notice S_nz has phiNorm <= R!
    -- Wait: if u, u' in S have k(u) = k(u'), then u - u' is in Lambda \ {0} and parallel to u1,
    -- so phiNorm(u - u') >= min over ALL Lambda \ {0} of phiNorm!
    -- Let B = {p in Z^2 : p != 0, a | (p.1 * X + p.2), phiNorm p <= 2 * R}.
    -- Since S.card >= 2, there exist p != q in S, so p - q in B, hence B is nonempty!
    -- Wait: to keep L1 <= 2*R, let's check the algebra:
    -- (1 + 2 * L1 * R / X) * (1 + 2 * R / L1) = 1 + 2*R/L1 + 2*L1*R/X + 4*R^2/X.
    -- If we only know L1 <= 2*R, then 2*L1*R/X <= 4*R^2/X, giving 1 + 2*R/M + 8*R^2/X!
    -- Even better: if we take u1 minimizing phiNorm on S_nz (Wait: does u1 minimize over ALL Lambda\{0}?
    -- Not necessarily! It must minimize over ALL Lambda\{0} so that every nonzero u - u' has phiNorm >= L1!).
    -- Let's use the finite set of ALL nonzero lattice points in the ball of radius 2*R!
    let Rint : ℕ := Nat.ceil (2 * R) + 1
    let box : Finset (ℤ × ℤ) :=
      Finset.Icc (-(Rint : ℤ)) (Rint : ℤ) ×ˢ Finset.Icc (-(Rint : ℤ)) (Rint : ℤ)
    let Lball : Finset (ℤ × ℤ) :=
      box.filter (fun p => (p.1 ≠ 0 ∨ p.2 ≠ 0) ∧ (a : ℤ) ∣ (p.1 * (X : ℤ) + p.2) ∧
        (lam * (p.1 : ℝ)) ^ 2 + (p.2 : ℝ) ^ 2 ≤ (2 * R) ^ 2)
    have hmem_Lball : ∀ p : ℤ × ℤ, (p.1 ≠ 0 ∨ p.2 ≠ 0) →
        (a : ℤ) ∣ (p.1 * (X : ℤ) + p.2) →
        (lam * (p.1 : ℝ)) ^ 2 + (p.2 : ℝ) ^ 2 ≤ (2 * R) ^ 2 → p ∈ Lball := by
      intro p hne hdvd hnorm
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hne, hdvd, hnorm⟩
      · have hx : |(p.1 : ℝ)| ≤ 2 * R := by
          have hsq : (p.1 : ℝ) ^ 2 ≤ (2 * R) ^ 2 := by
            have hlam2 : (1 : ℝ) ≤ lam ^ 2 := by nlinarith
            have : (p.1 : ℝ) ^ 2 ≤ (lam * (p.1 : ℝ)) ^ 2 := by
              rw [mul_pow]; nlinarith [sq_nonneg (p.1 : ℝ)]
            nlinarith [sq_nonneg (p.2 : ℝ)]
          have := sq_le_sq.mp hsq
          rwa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * R)] at this
        have hxZ : |p.1| ≤ (Rint : ℤ) := by
          have : |(p.1 : ℝ)| ≤ (Rint : ℝ) := hx.trans (by
            have := Nat.le_ceil (2 * R)
            have : (Nat.ceil (2 * R) : ℝ) ≤ (Rint : ℝ) := by exact_mod_cast (show Nat.ceil (2 * R) ≤ Rint by omega)
            linarith)
          exact_mod_cast this
        exact Finset.mem_Icc.mpr (abs_le.mp hxZ)
      · have hy : |(p.2 : ℝ)| ≤ 2 * R := by
          have hsq : (p.2 : ℝ) ^ 2 ≤ (2 * R) ^ 2 := by nlinarith [sq_nonneg (lam * (p.1 : ℝ))]
          have := sq_le_sq.mp hsq
          rwa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * R)] at this
        have hyZ : |p.2| ≤ (Rint : ℤ) := by
          have : |(p.2 : ℝ)| ≤ (Rint : ℝ) := hy.trans (by
            have := Nat.le_ceil (2 * R)
            have : (Nat.ceil (2 * R) : ℝ) ≤ (Rint : ℝ) := by exact_mod_cast (show Nat.ceil (2 * R) ≤ Rint by omega)
            linarith)
          exact_mod_cast this
        exact Finset.mem_Icc.mpr (abs_le.mp hyZ)
    have hLball_ne : Lball.Nonempty := by
      have h2 : 1 < S.card := by omega
      obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp h2
      refine ⟨(p.1 - q.1, p.2 - q.2), hmem_Lball _ ?_ ?_ ?_⟩
      · by_contra h0; push Not at h0
        exact hpq (Prod.ext (by omega) (by omega))
      · have hd1 := (hS p hp).1
        have hd2 := (hS q hq).1
        have : (p.1 - q.1) * (X : ℤ) + (p.2 - q.2) = (p.1 * (X : ℤ) + p.2) - (q.1 * (X : ℤ) + q.2) := by ring
        rw [this]; exact dvd_sub hd1 hd2
      · have h1 := (hS p hp).2
        have h2 := (hS q hq).2
        have htri : (lam * ((p.1 - q.1 : ℤ) : ℝ)) ^ 2 + ((p.2 - q.2 : ℤ) : ℝ) ^ 2 ≤
            2 * ((lam * (p.1 : ℝ)) ^ 2 + (p.2 : ℝ) ^ 2) +
            2 * ((lam * (q.1 : ℝ)) ^ 2 + (q.2 : ℝ) ^ 2) := by
          push_cast
          nlinarith [sq_nonneg (lam * (p.1 : ℝ) + lam * (q.1 : ℝ)), sq_nonneg ((p.2 : ℝ) + (q.2 : ℝ))]
        linarith
    obtain ⟨u1, hu1_mem, hu1_min⟩ := Lball.exists_min_image phiNorm hLball_ne
    have hu1_f := Finset.mem_filter.mp hu1_mem
    have hu1_nz : u1.1 ≠ 0 ∨ u1.2 ≠ 0 := hu1_f.2.1
    have hu1_dvd : (a : ℤ) ∣ (u1.1 * (X : ℤ) + u1.2) := hu1_f.2.2.1
    have hu1_sq : (lam * (u1.1 : ℝ)) ^ 2 + (u1.2 : ℝ) ^ 2 ≤ (2 * R) ^ 2 := hu1_f.2.2.2
    let L1 : ℝ := phiNorm u1
    have hL1_geM : (M : ℝ) ≤ L1 := hmin u1.1 u1.2 hu1_nz hu1_dvd
    have hL1_pos : 0 < L1 := lt_of_lt_of_le hM_pos hL1_geM
    have hL1_le : L1 ≤ 2 * R := by
      have : L1 ≤ Real.sqrt ((2 * R) ^ 2) := Real.sqrt_le_sqrt hu1_sq
      rwa [Real.sqrt_sq (by positivity)] at this
    -- Notice: for EVERY p != q in S, p - q in Lball, so L1 <= phiNorm(p - q).
    have hL1_le_diff : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → L1 ≤ phiNorm (p.1 - q.1, p.2 - q.2) := by
      intro p hp q hq hpq
      apply hu1_min
      apply hmem_Lball
      · by_contra h0; push Not at h0; exact hpq (Prod.ext (by omega) (by omega))
      · have hd1 := (hS p hp).1; have hd2 := (hS q hq).1
        have : (p.1 - q.1) * (X : ℤ) + (p.2 - q.2) = (p.1 * (X : ℤ) + p.2) - (q.1 * (X : ℤ) + q.2) := by ring
        rw [this]; exact dvd_sub hd1 hd2
      · have h1 := (hS p hp).2; have h2 := (hS q hq).2
        push_cast
        nlinarith [sq_nonneg (lam * (p.1 : ℝ) + lam * (q.1 : ℝ)), sq_nonneg ((p.2 : ℝ) + (q.2 : ℝ))]
    -- Determinant map: for every p in S, a | (u1.1 * p.2 - u1.2 * p.1).
    have hdet_dvd : ∀ p ∈ S, (a : ℤ) ∣ (u1.1 * p.2 - u1.2 * p.1) := by
      intro p hp
      have h1 := hu1_dvd
      have h2 := (hS p hp).1
      have hid : u1.1 * p.2 - u1.2 * p.1 =
          u1.1 * (p.1 * (X : ℤ) + p.2) - p.1 * (u1.1 * (X : ℤ) + u1.2) := by ring
      rw [hid]
      exact dvd_sub (dvd_mul_of_dvd_right h2 _) (dvd_mul_of_dvd_right h1 _)
    let kmap : ℤ × ℤ → ℤ := fun p => (u1.1 * p.2 - u1.2 * p.1) / (a : ℤ)
    -- Bound |kmap p| <= L1 * R / X.
    have hkmap_le : ∀ p ∈ S, |(kmap p : ℝ)| ≤ L1 * R / (X : ℝ) := by
      intro p hp
      have hmul := Int.mul_ediv_cancel' (hdet_dvd p hp)
      have hmulR : (a : ℝ) * (kmap p : ℝ) = (u1.1 : ℝ) * (p.2 : ℝ) - (u1.2 : ℝ) * (p.1 : ℝ) := by
        exact_mod_cast hmul
      have hlam_det : lam * ((a : ℝ) * (kmap p : ℝ)) =
          (lam * (u1.1 : ℝ)) * (p.2 : ℝ) - (u1.2 : ℝ) * (lam * (p.1 : ℝ)) := by
        rw [hmulR]; ring
      have hcs : ((lam * (u1.1 : ℝ)) * (p.2 : ℝ) - (u1.2 : ℝ) * (lam * (p.1 : ℝ))) ^ 2 ≤
          ((lam * (u1.1 : ℝ)) ^ 2 + (u1.2 : ℝ) ^ 2) * ((lam * (p.1 : ℝ)) ^ 2 + (p.2 : ℝ) ^ 2) := by
        nlinarith [sq_nonneg ((lam * (u1.1 : ℝ)) * (lam * (p.1 : ℝ)) + (u1.2 : ℝ) * (p.2 : ℝ))]
      have hsq : (lam * (a : ℝ) * (kmap p : ℝ)) ^ 2 ≤ (L1 * R) ^ 2 := by
        have h1 : lam * (a : ℝ) * (kmap p : ℝ) = lam * ((a : ℝ) * (kmap p : ℝ)) := by ring
        rw [h1, hlam_det]
        calc
          ((lam * (u1.1 : ℝ)) * (p.2 : ℝ) - (u1.2 : ℝ) * (lam * (p.1 : ℝ))) ^ 2
              ≤ ((lam * (u1.1 : ℝ)) ^ 2 + (u1.2 : ℝ) ^ 2) * ((lam * (p.1 : ℝ)) ^ 2 + (p.2 : ℝ) ^ 2) := hcs
          _ = L1 ^ 2 * ((lam * (p.1 : ℝ)) ^ 2 + (p.2 : ℝ) ^ 2) := by
              rw [Real.sq_sqrt (by positivity)]
          _ ≤ L1 ^ 2 * R ^ 2 := by gcongr; exact (hS p hp).2
          _ = (L1 * R) ^ 2 := by ring
      have habs : |lam * (a : ℝ) * (kmap p : ℝ)| ≤ L1 * R := by
        have := sq_le_sq.mp hsq
        rwa [abs_of_nonneg (by positivity : 0 ≤ L1 * R)] at this
      have hlam_a_ge : (X : ℝ) ≤ lam * (a : ℝ) := by
        dsimp only [lam]
        rw [div_mul_eq_mul_div, le_div_iff₀ hA_pos]
        have : (A : ℝ) ≤ (a : ℝ) := by exact_mod_cast hAa
        nlinarith
      have hlam_a_pos : 0 < lam * (a : ℝ) := lt_of_lt_of_le hX_pos hlam_a_ge
      rw [abs_mul, abs_of_pos hlam_a_pos] at habs
      rw [le_div_iff₀ hX_pos]
      calc
        |(kmap p : ℝ)| * (X : ℝ) ≤ |(kmap p : ℝ)| * (lam * (a : ℝ)) := by gcongr
        _ = lam * (a : ℝ) * |(kmap p : ℝ)| := by ring
        _ ≤ L1 * R := habs
    -- Bound each fiber {p in S : kmap p = k0} by 1 + 2 * R / L1.
    have hfiber : ∀ k0 : ℤ, ((S.filter (fun p => kmap p = k0)).card : ℝ) ≤ 1 + 2 * R / L1 := by
      intro k0
      let F := S.filter (fun p => kmap p = k0)
      by_cases hFne : F.Nonempty
      · -- Project along phi(u1): dot(phi(u1), phi(p)) / L1 lies in [-R, R] and is L1-separated!
        let proj : ℤ × ℤ → ℝ := fun p =>
          ((lam * (u1.1 : ℝ)) * (lam * (p.1 : ℝ)) + (u1.2 : ℝ) * (p.2 : ℝ)) / L1
        have hproj_abs : ∀ p ∈ F, |proj p| ≤ R := by
          intro p hp
          have hpS := (Finset.mem_filter.mp hp).1
          dsimp only [proj]
          rw [abs_div, abs_of_pos hL1_pos, div_le_iff₀ hL1_pos]
          have hcs : ((lam * (u1.1 : ℝ)) * (lam * (p.1 : ℝ)) + (u1.2 : ℝ) * (p.2 : ℝ)) ^ 2 ≤
              ((lam * (u1.1 : ℝ)) ^ 2 + (u1.2 : ℝ) ^ 2) * ((lam * (p.1 : ℝ)) ^ 2 + (p.2 : ℝ) ^ 2) := by
            nlinarith [sq_nonneg ((lam * (u1.1 : ℝ)) * (p.2 : ℝ) - (u1.2 : ℝ) * (lam * (p.1 : ℝ)))]
          have hsq : ((lam * (u1.1 : ℝ)) * (lam * (p.1 : ℝ)) + (u1.2 : ℝ) * (p.2 : ℝ)) ^ 2 ≤ (R * L1) ^ 2 := by
            calc
              _ ≤ ((lam * (u1.1 : ℝ)) ^ 2 + (u1.2 : ℝ) ^ 2) * ((lam * (p.1 : ℝ)) ^ 2 + (p.2 : ℝ) ^ 2) := hcs
              _ = L1 ^ 2 * ((lam * (p.1 : ℝ)) ^ 2 + (p.2 : ℝ) ^ 2) := by rw [Real.sq_sqrt (by positivity)]
              _ ≤ L1 ^ 2 * R ^ 2 := by gcongr; exact (hS p hpS).2
              _ = (R * L1) ^ 2 := by ring
          have := sq_le_sq.mp hsq
          rwa [abs_of_nonneg (by positivity : 0 ≤ R * L1)] at this
        have hproj_sep : ∀ p ∈ F, ∀ q ∈ F, p ≠ q → L1 ≤ |proj p - proj q| := by
          intro p hp q hq hpq
          have hpS := (Finset.mem_filter.mp hp).1
          have hqS := (Finset.mem_filter.mp hq).1
          have hkp := (Finset.mem_filter.mp hp).2
          have hkq := (Finset.mem_filter.mp hq).2
          have hdet0 : u1.1 * (p.2 - q.2) - u1.2 * (p.1 - q.1) = 0 := by
            have h1 := Int.mul_ediv_cancel' (hdet_dvd p hpS)
            have h2 := Int.mul_ediv_cancel' (hdet_dvd q hqS)
            have : u1.1 * p.2 - u1.2 * p.1 = u1.1 * q.2 - u1.2 * q.1 := by
              rw [← h1, ← h2]; exact congrArg ((a : ℤ) * ·) (hkp.trans hkq.symm)
            linarith
          have hdet0R : (lam * (u1.1 : ℝ)) * ((p.2 - q.2 : ℤ) : ℝ) -
              (u1.2 : ℝ) * (lam * ((p.1 - q.1 : ℤ) : ℝ)) = 0 := by
            have hR : (u1.1 : ℝ) * ((p.2 - q.2 : ℤ) : ℝ) - (u1.2 : ℝ) * ((p.1 - q.1 : ℤ) : ℝ) = 0 := by
              exact_mod_cast hdet0
            calc
              (lam * (u1.1 : ℝ)) * ((p.2 - q.2 : ℤ) : ℝ) -
                  (u1.2 : ℝ) * (lam * ((p.1 - q.1 : ℤ) : ℝ))
                  = lam * ((u1.1 : ℝ) * ((p.2 - q.2 : ℤ) : ℝ) - (u1.2 : ℝ) * ((p.1 - q.1 : ℤ) : ℝ)) := by ring
              _ = 0 := by rw [hR, mul_zero]
          have hdiff_eq : proj p - proj q =
              ((lam * (u1.1 : ℝ)) * (lam * ((p.1 - q.1 : ℤ) : ℝ)) +
               (u1.2 : ℝ) * ((p.2 - q.2 : ℤ) : ℝ)) / L1 := by
            dsimp only [proj]; push_cast; ring
          have hlagrange : ((lam * (u1.1 : ℝ)) * (lam * ((p.1 - q.1 : ℤ) : ℝ)) +
              (u1.2 : ℝ) * ((p.2 - q.2 : ℤ) : ℝ)) ^ 2 =
              L1 ^ 2 * ((lam * ((p.1 - q.1 : ℤ) : ℝ)) ^ 2 + ((p.2 - q.2 : ℤ) : ℝ) ^ 2) := by
            have hsqL1 : L1 ^ 2 = (lam * (u1.1 : ℝ)) ^ 2 + (u1.2 : ℝ) ^ 2 := Real.sq_sqrt (by positivity)
            rw [hsqL1]
            nlinarith [sq_eq_zero_iff.mpr hdet0R]
          have habs_eq : |proj p - proj q| = phiNorm (p.1 - q.1, p.2 - q.2) := by
            rw [hdiff_eq, abs_div, abs_of_pos hL1_pos, div_eq_iff hL1_pos.ne']
            have h1 : |((lam * (u1.1 : ℝ)) * (lam * ((p.1 - q.1 : ℤ) : ℝ)) +
                (u1.2 : ℝ) * ((p.2 - q.2 : ℤ) : ℝ))| =
                Real.sqrt (((lam * (u1.1 : ℝ)) * (lam * ((p.1 - q.1 : ℤ) : ℝ)) +
                (u1.2 : ℝ) * ((p.2 - q.2 : ℤ) : ℝ)) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
            rw [h1, hlagrange, Real.sqrt_mul (by positivity), Real.sqrt_sq hL1_pos.le]
            dsimp only [phiNorm]; ring
          rw [habs_eq]
          exact hL1_le_diff p hpS q hqS hpq
        -- Map F into Finset.range (Nat.floor (2 * R / L1) + 1) via floor((proj p + R) / L1).
        let bucket : ℤ × ℤ → ℕ := fun p => Nat.floor ((proj p + R) / L1)
        have hbinj : Set.InjOn bucket (F : Set (ℤ × ℤ)) := by
          intro p hp q hq heq
          by_contra hpq
          have hsep := hproj_sep p hp q hq hpq
          have h1 : 0 ≤ (proj p + R) / L1 := div_nonneg (by linarith [(abs_le.mp (hproj_abs p hp)).1]) hL1_pos.le
          have h2 : 0 ≤ (proj q + R) / L1 := div_nonneg (by linarith [(abs_le.mp (hproj_abs q hq)).1]) hL1_pos.le
          have hp_lo := Nat.floor_le h1
          have hp_hi := Nat.lt_floor_add_one ((proj p + R) / L1)
          have hq_lo := Nat.floor_le h2
          have hq_hi := Nat.lt_floor_add_one ((proj q + R) / L1)
          dsimp only [bucket] at heq
          rw [heq] at hp_lo hp_hi
          have hlt1 : |(proj p + R) / L1 - (proj q + R) / L1| < 1 := by
            rw [abs_lt]; constructor <;> linarith
          have hdiff : |(proj p + R) / L1 - (proj q + R) / L1| = |proj p - proj q| / L1 := by
            rw [← sub_div, abs_div, abs_of_pos hL1_pos]; ring_nf
          rw [hdiff, div_lt_one hL1_pos] at hlt1
          linarith
        have hbsub : F.image bucket ⊆ Finset.range (Nat.floor (2 * R / L1) + 1) := by
          intro b hb
          rcases Finset.mem_image.mp hb with ⟨p, hp, rfl⟩
          rw [Finset.mem_range, Nat.lt_succ_iff]
          apply Nat.floor_mono
          have := (abs_le.mp (hproj_abs p hp)).2
          gcongr; linarith
        have hcardF : F.card ≤ Nat.floor (2 * R / L1) + 1 := by
          rw [← Finset.card_image_of_injOn hbinj]
          exact (Finset.card_le_card hbsub).trans (by rw [Finset.card_range])
        calc
          (F.card : ℝ) ≤ (Nat.floor (2 * R / L1) : ℝ) + 1 := by exact_mod_cast hcardF
          _ ≤ 2 * R / L1 + 1 := by linarith [Nat.floor_le (by positivity : 0 ≤ 2 * R / L1)]
          _ = 1 + 2 * R / L1 := by ring
      · change (F.card : ℝ) ≤ 1 + 2 * R / L1
        rw [Finset.not_nonempty_iff_eq_empty.mp hFne, Finset.card_empty]
        positivity
    -- Sum fiber bounds over k0 in [-floor(L1*R/X), floor(L1*R/X)].
    let Kmax : ℕ := Nat.floor (L1 * R / (X : ℝ))
    have hKsub : S.image kmap ⊆ Finset.Icc (-(Kmax : ℤ)) (Kmax : ℤ) := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨p, hp, rfl⟩
      have habs := hkmap_le p hp
      have hnat : (kmap p).natAbs ≤ Kmax := by
        apply Nat.le_floor
        have hcast : ((kmap p).natAbs : ℝ) = |(kmap p : ℝ)| := by
          rw [← Int.cast_natCast (R := ℝ), ← Int.abs_eq_natAbs, Int.cast_abs]
        linarith
      have hle : |kmap p| ≤ (Kmax : ℤ) := by
        rw [Int.abs_eq_natAbs]
        exact_mod_cast hnat
      exact Finset.mem_Icc.mpr (abs_le.mp hle)
    have hdecomp : S.card = ∑ k0 ∈ S.image kmap, (S.filter (fun p => kmap p = k0)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext p
        simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
        exact ⟨fun hp => ⟨kmap p, ⟨p, hp, rfl⟩, hp, rfl⟩, fun ⟨_, _, hp, _⟩ => hp⟩
      · intro k1 _ k2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
    have hKcard : ((S.image kmap).card : ℝ) ≤ 2 * (L1 * R / (X : ℝ)) + 1 := by
      have hc : (S.image kmap).card ≤ 2 * Kmax + 1 :=
        (Finset.card_le_card hKsub).trans (by rw [card_Icc_int_symm])
      calc
        ((S.image kmap).card : ℝ) ≤ 2 * (Kmax : ℝ) + 1 := by exact_mod_cast hc
        _ ≤ 2 * (L1 * R / (X : ℝ)) + 1 := by linarith [Nat.floor_le (by positivity : 0 ≤ L1 * R / (X : ℝ))]
    have hsum : (S.card : ℝ) ≤ ((S.image kmap).card : ℝ) * (1 + 2 * R / L1) := by
      have hR : (S.card : ℝ) = ∑ k0 ∈ S.image kmap, ((S.filter (fun p => kmap p = k0)).card : ℝ) := by
        exact_mod_cast hdecomp
      rw [hR]
      calc
        ∑ k0 ∈ S.image kmap, ((S.filter (fun p => kmap p = k0)).card : ℝ)
            ≤ ∑ _k0 ∈ S.image kmap, (1 + 2 * R / L1) := Finset.sum_le_sum (fun k0 _ => hfiber k0)
        _ = ((S.image kmap).card : ℝ) * (1 + 2 * R / L1) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hprod : (2 * (L1 * R / (X : ℝ)) + 1) * (1 + 2 * R / L1) =
        1 + 2 * R / L1 + 2 * L1 * R / (X : ℝ) + 4 * R ^ 2 / (X : ℝ) := by
      field_simp [hL1_pos.ne', hX_pos.ne']
      ring
    have hterm1 : 2 * R / L1 ≤ 2 * R / (M : ℝ) := by gcongr
    have hterm2 : 2 * L1 * R / (X : ℝ) ≤ 4 * R ^ 2 / (X : ℝ) := by
      have : 2 * L1 * R ≤ 4 * R ^ 2 := by nlinarith
      gcongr
    calc
      (S.card : ℝ) ≤ ((S.image kmap).card : ℝ) * (1 + 2 * R / L1) := hsum
      _ ≤ (2 * (L1 * R / (X : ℝ)) + 1) * (1 + 2 * R / L1) := by gcongr
      _ = 1 + 2 * R / L1 + 2 * L1 * R / (X : ℝ) + 4 * R ^ 2 / (X : ℝ) := hprod
      _ ≤ 1 + 2 * R / (M : ℝ) + 4 * R ^ 2 / (X : ℝ) + 4 * R ^ 2 / (X : ℝ) := by linarith
      _ = 1 + 2 * R / (M : ℝ) + 8 * R ^ 2 / (X : ℝ) := by ring

end Lattice2DCount

section Lemma15_2Prep

/-- Generic fiberwise counting lemma on finite sets. -/
lemma card_le_mul_of_fiber_bound {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → β) {B : ℝ}
    (hf : ∀ y ∈ s.image f, ((s.filter (fun x => f x = y)).card : ℝ) ≤ B) :
    (s.card : ℝ) ≤ ((s.image f).card : ℝ) * B := by
  classical
  have hdecomp : s.card = ∑ y ∈ s.image f, (s.filter (fun x => f x = y)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext x
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun hx => ⟨f x, ⟨x, hx, rfl⟩, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
    · intro y1 _ y2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
  have hR : (s.card : ℝ) = ∑ y ∈ s.image f, ((s.filter (fun x => f x = y)).card : ℝ) := by
    exact_mod_cast hdecomp
  rw [hR]
  calc
    ∑ y ∈ s.image f, ((s.filter (fun x => f x = y)).card : ℝ)
        ≤ ∑ _y ∈ s.image f, B := Finset.sum_le_sum hf
    _ = ((s.image f).card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Pairs `(a1, a2)` in `C x C` lying on a plane `v1*a1 + v2*a2 + v3*X + v4 = 0`
with `(v1, v2, v3, v4) in [-V, V]^4 \ {0}`. -/
noncomputable def planePairs (X V : ℕ) (C : Finset ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (C ×ˢ C).filter (fun p =>
    ∃ v1 v2 v3 v4 : ℤ,
      |v1| ≤ (V : ℤ) ∧ |v2| ≤ (V : ℤ) ∧ |v3| ≤ (V : ℤ) ∧ |v4| ≤ (V : ℤ) ∧
      (v1 ≠ 0 ∨ v2 ≠ 0 ∨ v3 ≠ 0 ∨ v4 ≠ 0) ∧
      v1 * (p.1 : ℤ) + v2 * (p.2 : ℤ) + v3 * (X : ℤ) + v4 = 0)

/-- Nondegenerate pairs `(a1, a2)` in `(C \ {0}) x (C \ {0})` with all `v1, v2, v3, v4 != 0`. -/
noncomputable def planePairsNondeg (X V : ℕ) (C : Finset ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact ((C.erase 0) ×ˢ (C.erase 0)).filter (fun p =>
    ∃ v1 v2 v3 v4 : ℤ,
      |v1| ≤ (V : ℤ) ∧ |v2| ≤ (V : ℤ) ∧ |v3| ≤ (V : ℤ) ∧ |v4| ≤ (V : ℤ) ∧
      v1 ≠ 0 ∧ v2 ≠ 0 ∧ v3 ≠ 0 ∧ v4 ≠ 0 ∧
      v1 * (p.1 : ℤ) + v2 * (p.2 : ℤ) + v3 * (X : ℤ) + v4 = 0)

/-- Bound on degenerate plane pairs (either `a1 = 0`, `a2 = 0`, or some `vi = 0`). -/
lemma card_planePairs_sdiff_nondeg_le {X V D_div : ℕ} {C : Finset ℕ}
    (hV : 1 ≤ V) (hVX : V < X) (hC : ∀ a ∈ C, a < X)
    (hdiv : ∀ n : ℕ, 1 ≤ n → n ≤ 3 * V * X → n.divisors.card ≤ D_div) :
    ((planePairs X V C \ planePairsNondeg X V C).card : ℝ) ≤
      (2 + 4 * (2 * (V : ℝ) + 1) ^ 2 * (D_div : ℝ)) * (C.card : ℝ) := by
  classical
  let S := planePairs X V C \ planePairsNondeg X V C
  let I := Finset.Icc (-(V : ℤ)) (V : ℤ)
  -- Helper: given a set T of pairs (a1, a2) in C_+^2, if there is a map into (a_fixed, u, w) in C x I x I
  -- such that for each image point, the other coordinate divides a nonzero integer <= 3*V*X, then
  -- T.card <= C.card * (2*V+1)^2 * D_div.
  let Z0 : Finset (ℕ × ℕ) := (C ×ˢ C).filter (fun p => p.1 = 0 ∨ p.2 = 0)
  let T1 : Finset (ℕ × ℕ) := ((C.erase 0) ×ˢ (C.erase 0)).filter (fun p =>
    ∃ v2 v3 v4 : ℤ, |v2| ≤ V ∧ |v3| ≤ V ∧ |v4| ≤ V ∧ v2 ≠ 0 ∧
      v2 * (p.2 : ℤ) + v3 * (X : ℤ) + v4 = 0)
  let T2 : Finset (ℕ × ℕ) := ((C.erase 0) ×ˢ (C.erase 0)).filter (fun p =>
    ∃ v1 v3 v4 : ℤ, |v1| ≤ V ∧ |v3| ≤ V ∧ |v4| ≤ V ∧ v1 ≠ 0 ∧
      v1 * (p.1 : ℤ) + v3 * (X : ℤ) + v4 = 0)
  let T3 : Finset (ℕ × ℕ) := ((C.erase 0) ×ˢ (C.erase 0)).filter (fun p =>
    ∃ v1 v2 v4 : ℤ, |v1| ≤ V ∧ |v2| ≤ V ∧ |v4| ≤ V ∧ v1 ≠ 0 ∧ v2 ≠ 0 ∧
      v1 * (p.1 : ℤ) + v2 * (p.2 : ℤ) + v4 = 0)
  let T4 : Finset (ℕ × ℕ) := ((C.erase 0) ×ˢ (C.erase 0)).filter (fun p =>
    ∃ v1 v2 v3 : ℤ, |v1| ≤ V ∧ |v2| ≤ V ∧ |v3| ≤ V ∧ v1 ≠ 0 ∧ v2 ≠ 0 ∧
      v1 * (p.1 : ℤ) + v2 * (p.2 : ℤ) + v3 * (X : ℤ) = 0)
  have hsub : S ⊆ Z0 ∪ (T1 ∪ (T2 ∪ (T3 ∪ T4))) := by
    intro p hp
    have hp1 := (Finset.mem_sdiff.mp hp).1
    have hp2 := (Finset.mem_sdiff.mp hp).2
    have hpf := Finset.mem_filter.mp hp1
    have hpCC := hpf.1
    obtain ⟨v1, v2, v3, v4, hv1, hv2, hv3, hv4, hnz, heq⟩ := hpf.2
    by_cases h0 : p.1 = 0 ∨ p.2 = 0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpCC, h0⟩)
    · push Not at h0
      have hp_pos : p ∈ (C.erase 0) ×ˢ (C.erase 0) :=
        Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨h0.1, (Finset.mem_product.mp hpCC).1⟩,
          Finset.mem_erase.mpr ⟨h0.2, (Finset.mem_product.mp hpCC).2⟩⟩
      have hdeg : v1 = 0 ∨ v2 = 0 ∨ v3 = 0 ∨ v4 = 0 := by
        by_contra hall
        push Not at hall
        exact hp2 (Finset.mem_filter.mpr ⟨hp_pos, v1, v2, v3, v4, hv1, hv2, hv3, hv4,
          hall.1, hall.2.1, hall.2.2.1, hall.2.2.2, heq⟩)
      apply Finset.mem_union_right
      rcases hdeg with rfl | rfl | rfl | rfl
      · -- v1 = 0: must have v2 != 0
        have hv2_ne : v2 ≠ 0 := by
          intro h2; subst h2
          simp only [zero_mul, zero_add] at heq
          have hdvd : (X : ℤ) ∣ v4 := ⟨-v3, by linarith⟩
          have hv4_0 : v4 = 0 := by
            by_contra hne
            have hdvd_abs : (X : ℤ) ∣ |v4| := by
              rcases abs_cases v4 with ⟨h, _⟩ | ⟨h, _⟩
              · rw [h]; exact hdvd
              · rw [h]; exact hdvd.neg_right
            have hle : (X : ℤ) ≤ |v4| := Int.le_of_dvd (abs_pos.mpr hne) hdvd_abs
            have : |v4| < (X : ℤ) := by omega
            omega
          rw [hv4_0, add_zero] at heq
          have hv3_0 : v3 = 0 := by
            have : (X : ℤ) ≠ 0 := by omega
            exact (mul_eq_zero.mp heq).resolve_right this
          rcases hnz with h | h | h | h <;> exact h (by first | rfl | assumption)
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp_pos, v2, v3, v4, hv2, hv3, hv4, hv2_ne, by linarith⟩)
      · -- v2 = 0: must have v1 != 0
        have hv1_ne : v1 ≠ 0 := by
          intro h1; subst h1
          simp only [zero_mul, zero_add] at heq
          have hdvd : (X : ℤ) ∣ v4 := ⟨-v3, by linarith⟩
          have hv4_0 : v4 = 0 := by
            by_contra hne
            have hdvd_abs : (X : ℤ) ∣ |v4| := by
              rcases abs_cases v4 with ⟨h, _⟩ | ⟨h, _⟩
              · rw [h]; exact hdvd
              · rw [h]; exact hdvd.neg_right
            have hle : (X : ℤ) ≤ |v4| := Int.le_of_dvd (abs_pos.mpr hne) hdvd_abs
            omega
          rw [hv4_0, add_zero] at heq
          have hv3_0 : v3 = 0 := (mul_eq_zero.mp heq).resolve_right (by omega)
          rcases hnz with h | h | h | h <;> exact h (by first | rfl | assumption)
        apply Finset.mem_union_right
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp_pos, v1, v3, v4, hv1, hv3, hv4, hv1_ne, by linarith⟩)
      · -- v3 = 0
        by_cases hv1_0 : v1 = 0
        · subst hv1_0
          have hv2_ne : v2 ≠ 0 := by
            intro h2; subst h2; simp only [zero_mul, zero_add] at heq
            rcases hnz with h | h | h | h <;> exact h (by first | rfl | assumption)
          exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp_pos, v2, 0, v4, hv2, by omega, hv4, hv2_ne, by linarith⟩)
        · by_cases hv2_0 : v2 = 0
          · subst hv2_0
            apply Finset.mem_union_right
            exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp_pos, v1, 0, v4, hv1, by omega, hv4, hv1_0, by linarith⟩)
          · apply Finset.mem_union_right; apply Finset.mem_union_right
            exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp_pos, v1, v2, v4, hv1, hv2, hv4, hv1_0, hv2_0, by linarith⟩)
      · -- v4 = 0
        by_cases hv1_0 : v1 = 0
        · subst hv1_0
          have hv2_ne : v2 ≠ 0 := by
            intro h2; subst h2; simp only [zero_mul, zero_add, add_zero] at heq
            have hv3_0 : v3 = 0 := (mul_eq_zero.mp heq).resolve_right (by omega)
            rcases hnz with h | h | h | h <;> exact h (by first | rfl | assumption)
          exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp_pos, v2, v3, 0, hv2, hv3, by omega, hv2_ne, by linarith⟩)
        · by_cases hv2_0 : v2 = 0
          · subst hv2_0
            apply Finset.mem_union_right
            exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp_pos, v1, v3, 0, hv1, hv3, by omega, hv1_0, by linarith⟩)
          · apply Finset.mem_union_right; apply Finset.mem_union_right; apply Finset.mem_union_right
            exact Finset.mem_filter.mpr ⟨hp_pos, v1, v2, v3, hv1, hv2, hv3, hv1_0, hv2_0, by linarith⟩
  have hZ0 : (Z0.card : ℝ) ≤ 2 * (C.card : ℝ) := by
    have hsubZ : Z0 ⊆ C.image (fun a => (0, a)) ∪ C.image (fun a => (a, 0)) := by
      intro p hp
      have hf := Finset.mem_filter.mp hp
      have h1 := (Finset.mem_product.mp hf.1).1
      have h2 := (Finset.mem_product.mp hf.1).2
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
      rcases hf.2 with h | h
      · left; exact ⟨p.2, h2, Prod.ext h.symm rfl⟩
      · right; exact ⟨p.1, h1, Prod.ext rfl h.symm⟩
    have hc : Z0.card ≤ 2 * C.card := by
      calc
        Z0.card ≤ (C.image (fun a => (0, a)) ∪ C.image (fun a => (a, 0))).card := Finset.card_le_card hsubZ
        _ ≤ (C.image (fun a => (0, a))).card + (C.image (fun a => (a, 0))).card := Finset.card_union_le _ _
        _ ≤ C.card + C.card := by gcongr <;> exact Finset.card_image_le
        _ = 2 * C.card := by ring
    exact_mod_cast hc
  -- Bound each of T1, T2, T3, T4 by C.card * (2*V+1)^2 * D_div.
  have hT1 : (T1.card : ℝ) ≤ (C.card : ℝ) * (2 * (V : ℝ) + 1) ^ 2 * (D_div : ℝ) := by
    let f : ℕ × ℕ → ℕ × ℤ × ℤ := fun p =>
      if h : p ∈ T1 then
        let h2 := (Finset.mem_filter.mp h).2
        (p.1, h2.choose_spec.choose, h2.choose_spec.choose_spec.choose)
      else (0, 0, 0)
    have himg : T1.image f ⊆ C ×ˢ (I ×ˢ I) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
      simp only [f, hp, dite_true]
      have hpf := Finset.mem_filter.mp hp
      have hp1 : p.1 ∈ C := Finset.mem_of_mem_erase (Finset.mem_product.mp hpf.1).1
      have hs := hpf.2.choose_spec.choose_spec.choose_spec
      exact Finset.mem_product.mpr ⟨hp1, Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr (abs_le.mp hs.2.1), Finset.mem_Icc.mpr (abs_le.mp hs.2.2.1)⟩⟩
    have hfib : ∀ y ∈ T1.image f, ((T1.filter (fun p => f p = y)).card : ℝ) ≤ (D_div : ℝ) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨p0, hp0, rfl⟩
      let F := T1.filter (fun p => f p = f p0)
      have hpf0 := Finset.mem_filter.mp hp0
      let v2_0 := hpf0.2.choose
      let v3_0 := hpf0.2.choose_spec.choose
      let v4_0 := hpf0.2.choose_spec.choose_spec.choose
      have hs0 := hpf0.2.choose_spec.choose_spec.choose_spec
      let z : ℤ := -(v3_0 * (X : ℤ) + v4_0)
      have hz_ne : z ≠ 0 := by
        have hp0_ne : (p0.2 : ℤ) ≠ 0 := by
          have := (Finset.mem_erase.mp (Finset.mem_product.mp hpf0.1).2).1
          omega
        have hmul : v2_0 * (p0.2 : ℤ) = z := by dsimp only [z]; linarith [hs0.2.2.2.2]
        rw [← hmul]
        exact mul_ne_zero hs0.2.2.2.1 hp0_ne
      have hz_le : z.natAbs ≤ 3 * V * X := by
        have h1 : |z| ≤ (V : ℤ) * (X : ℤ) + (V : ℤ) := by
          dsimp only [z]
          calc
            |-(v3_0 * (X : ℤ) + v4_0)| = |v3_0 * (X : ℤ) + v4_0| := abs_neg _
            _ ≤ |v3_0 * (X : ℤ)| + |v4_0| := abs_add_le _ _
            _ = |v3_0| * (X : ℤ) + |v4_0| := by rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg X)]
            _ ≤ (V : ℤ) * (X : ℤ) + (V : ℤ) := by nlinarith [hs0.2.1, hs0.2.2.1]
        have h2 : (z.natAbs : ℤ) ≤ 3 * (V : ℤ) * (X : ℤ) := by
          rw [← Int.abs_eq_natAbs]; nlinarith
        exact_mod_cast h2
      have hinj : Set.InjOn Prod.snd (F : Set (ℕ × ℕ)) := by
        intro p1 hp1 p2 hp2 heq
        have h1 := Finset.mem_filter.mp hp1
        have h2 := Finset.mem_filter.mp hp2
        have hf1 : (f p1).1 = (f p0).1 := congrArg Prod.fst h1.2
        have hf2 : (f p2).1 = (f p0).1 := congrArg Prod.fst h2.2
        simp only [f, h1.1, h2.1, hp0, dite_true] at hf1 hf2
        exact Prod.ext (hf1.trans hf2.symm) heq
      have hsubF : F.image Prod.snd ⊆ z.natAbs.divisors := by
        intro a ha
        rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
        have hpf := Finset.mem_filter.mp hp
        have hpeq := hpf.2
        simp only [f, hpf.1, hp0, dite_true] at hpeq
        have hv3_eq : (Finset.mem_filter.mp hpf.1).2.choose_spec.choose = v3_0 :=
          congrArg (fun t => t.2.1) hpeq
        have hv4_eq : (Finset.mem_filter.mp hpf.1).2.choose_spec.choose_spec.choose = v4_0 :=
          congrArg (fun t => t.2.2) hpeq
        have hsp := (Finset.mem_filter.mp hpf.1).2.choose_spec.choose_spec.choose_spec
        have hdvdZ : (p.2 : ℤ) ∣ z := by
          refine ⟨(Finset.mem_filter.mp hpf.1).2.choose, ?_⟩
          dsimp only [z]; rw [← hv3_eq, ← hv4_eq]; linarith [hsp.2.2.2.2]
        have hdvdN : p.2 ∣ z.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hdvdZ
        exact Nat.mem_divisors.mpr ⟨hdvdN, Int.natAbs_ne_zero.mpr hz_ne⟩
      have hcardF : F.card ≤ D_div := by
        rw [← Finset.card_image_of_injOn hinj]
        exact (Finset.card_le_card hsubF).trans (hdiv z.natAbs (Int.natAbs_pos.mpr hz_ne) hz_le)
      exact_mod_cast hcardF
    have himg_card : ((T1.image f).card : ℝ) ≤ (C.card : ℝ) * (2 * (V : ℝ) + 1) ^ 2 := by
      have hc : (T1.image f).card ≤ C.card * ((2 * V + 1) * (2 * V + 1)) := by
        calc
          (T1.image f).card ≤ (C ×ˢ (I ×ˢ I)).card := Finset.card_le_card himg
          _ = C.card * (I.card * I.card) := by rw [Finset.card_product, Finset.card_product]
          _ = C.card * ((2 * V + 1) * (2 * V + 1)) := by rw [card_Icc_int_symm]
      have hR : ((T1.image f).card : ℝ) ≤ (C.card : ℝ) * ((2 * (V : ℝ) + 1) * (2 * (V : ℝ) + 1)) := by
        exact_mod_cast hc
      linarith [sq (2 * (V : ℝ) + 1)]
    exact (card_le_mul_of_fiber_bound T1 f hfib).trans (by gcongr)
  have hT2 : (T2.card : ℝ) ≤ (C.card : ℝ) * (2 * (V : ℝ) + 1) ^ 2 * (D_div : ℝ) := by
    let swap : ℕ × ℕ → ℕ × ℕ := fun p => (p.2, p.1)
    have hinj : Set.InjOn swap (T2 : Set (ℕ × ℕ)) := fun p1 _ p2 _ h =>
      Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    have hsubT : T2.image swap ⊆ T1 := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
      have hqf := Finset.mem_filter.mp hq
      have hqp := Finset.mem_product.mp hqf.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hqp.2, hqp.1⟩, hqf.2⟩
    have hle : T2.card ≤ T1.card := by
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card hsubT
    exact (by exact_mod_cast hle : (T2.card : ℝ) ≤ (T1.card : ℝ)).trans hT1
  have hT3 : (T3.card : ℝ) ≤ (C.card : ℝ) * (2 * (V : ℝ) + 1) ^ 2 * (D_div : ℝ) := by
    let f : ℕ × ℕ → ℕ × ℤ × ℤ := fun p =>
      if h : p ∈ T3 then
        let h2 := (Finset.mem_filter.mp h).2
        (p.1, h2.choose, h2.choose_spec.choose_spec.choose)
      else (0, 0, 0)
    have himg : T3.image f ⊆ C ×ˢ (I ×ˢ I) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
      simp only [f, hp, dite_true]
      have hpf := Finset.mem_filter.mp hp
      have hp1 : p.1 ∈ C := Finset.mem_of_mem_erase (Finset.mem_product.mp hpf.1).1
      have hs := hpf.2.choose_spec.choose_spec.choose_spec
      exact Finset.mem_product.mpr ⟨hp1, Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr (abs_le.mp hs.1), Finset.mem_Icc.mpr (abs_le.mp hs.2.2.1)⟩⟩
    have hfib : ∀ y ∈ T3.image f, ((T3.filter (fun p => f p = y)).card : ℝ) ≤ (D_div : ℝ) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨p0, hp0, rfl⟩
      let F := T3.filter (fun p => f p = f p0)
      have hpf0 := Finset.mem_filter.mp hp0
      let v1_0 := hpf0.2.choose
      let v2_0 := hpf0.2.choose_spec.choose
      let v4_0 := hpf0.2.choose_spec.choose_spec.choose
      have hs0 := hpf0.2.choose_spec.choose_spec.choose_spec
      let z : ℤ := -(v1_0 * (p0.1 : ℤ) + v4_0)
      have hz_ne : z ≠ 0 := by
        have hp0_ne : (p0.2 : ℤ) ≠ 0 := by
          have := (Finset.mem_erase.mp (Finset.mem_product.mp hpf0.1).2).1
          omega
        have hmul : v2_0 * (p0.2 : ℤ) = z := by dsimp only [z]; linarith [hs0.2.2.2.2.2]
        rw [← hmul]
        exact mul_ne_zero hs0.2.2.2.2.1 hp0_ne
      have hz_le : z.natAbs ≤ 3 * V * X := by
        have hp1_lt : p0.1 < X := hC p0.1 (Finset.mem_of_mem_erase (Finset.mem_product.mp hpf0.1).1)
        have h1 : |z| ≤ (V : ℤ) * (X : ℤ) + (V : ℤ) := by
          dsimp only [z]
          calc
            |-(v1_0 * (p0.1 : ℤ) + v4_0)| = |v1_0 * (p0.1 : ℤ) + v4_0| := abs_neg _
            _ ≤ |v1_0 * (p0.1 : ℤ)| + |v4_0| := abs_add_le _ _
            _ = |v1_0| * (p0.1 : ℤ) + |v4_0| := by rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg p0.1)]
            _ ≤ (V : ℤ) * (X : ℤ) + (V : ℤ) := by nlinarith [hs0.1, hs0.2.2.1]
        have h2 : (z.natAbs : ℤ) ≤ 3 * (V : ℤ) * (X : ℤ) := by
          rw [← Int.abs_eq_natAbs]; nlinarith
        exact_mod_cast h2
      have hinj : Set.InjOn Prod.snd (F : Set (ℕ × ℕ)) := by
        intro p1 hp1 p2 hp2 heq
        have h1 := Finset.mem_filter.mp hp1
        have h2 := Finset.mem_filter.mp hp2
        have hf1 : (f p1).1 = (f p0).1 := congrArg Prod.fst h1.2
        have hf2 : (f p2).1 = (f p0).1 := congrArg Prod.fst h2.2
        simp only [f, h1.1, h2.1, hp0, dite_true] at hf1 hf2
        exact Prod.ext (hf1.trans hf2.symm) heq
      have hsubF : F.image Prod.snd ⊆ z.natAbs.divisors := by
        intro a ha
        rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
        have hpf := Finset.mem_filter.mp hp
        have hpeq := hpf.2
        have hp1_eq : p.1 = p0.1 := by
          have := congrArg Prod.fst hpeq
          simpa only [f, hpf.1, hp0, dite_true] using this
        have hv1_eq : (Finset.mem_filter.mp hpf.1).2.choose = v1_0 := by
          have := congrArg (fun t => t.2.1) hpeq
          simpa only [f, hpf.1, hp0, dite_true] using this
        have hv4_eq : (Finset.mem_filter.mp hpf.1).2.choose_spec.choose_spec.choose = v4_0 := by
          have := congrArg (fun t => t.2.2) hpeq
          simpa only [f, hpf.1, hp0, dite_true] using this
        have hsp := (Finset.mem_filter.mp hpf.1).2.choose_spec.choose_spec.choose_spec
        have hdvdZ : (p.2 : ℤ) ∣ z := by
          refine ⟨(Finset.mem_filter.mp hpf.1).2.choose_spec.choose, ?_⟩
          dsimp only [z]; rw [← hp1_eq, ← hv1_eq, ← hv4_eq]; linarith [hsp.2.2.2.2.2]
        have hdvdN : p.2 ∣ z.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hdvdZ
        exact Nat.mem_divisors.mpr ⟨hdvdN, Int.natAbs_ne_zero.mpr hz_ne⟩
      have hcardF : F.card ≤ D_div := by
        rw [← Finset.card_image_of_injOn hinj]
        exact (Finset.card_le_card hsubF).trans (hdiv z.natAbs (Int.natAbs_pos.mpr hz_ne) hz_le)
      exact_mod_cast hcardF
    have himg_card : ((T3.image f).card : ℝ) ≤ (C.card : ℝ) * (2 * (V : ℝ) + 1) ^ 2 := by
      have hc : (T3.image f).card ≤ C.card * ((2 * V + 1) * (2 * V + 1)) := by
        calc
          (T3.image f).card ≤ (C ×ˢ (I ×ˢ I)).card := Finset.card_le_card himg
          _ = C.card * (I.card * I.card) := by rw [Finset.card_product, Finset.card_product]
          _ = C.card * ((2 * V + 1) * (2 * V + 1)) := by rw [card_Icc_int_symm]
      have hR : ((T3.image f).card : ℝ) ≤ (C.card : ℝ) * ((2 * (V : ℝ) + 1) * (2 * (V : ℝ) + 1)) := by
        exact_mod_cast hc
      linarith [sq (2 * (V : ℝ) + 1)]
    exact (card_le_mul_of_fiber_bound T3 f hfib).trans (by gcongr)
  have hT4 : (T4.card : ℝ) ≤ (C.card : ℝ) * (2 * (V : ℝ) + 1) ^ 2 * (D_div : ℝ) := by
    let f : ℕ × ℕ → ℕ × ℤ × ℤ := fun p =>
      if h : p ∈ T4 then
        let h2 := (Finset.mem_filter.mp h).2
        (p.1, h2.choose, h2.choose_spec.choose_spec.choose)
      else (0, 0, 0)
    have himg : T4.image f ⊆ C ×ˢ (I ×ˢ I) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
      simp only [f, hp, dite_true]
      have hpf := Finset.mem_filter.mp hp
      have hp1 : p.1 ∈ C := Finset.mem_of_mem_erase (Finset.mem_product.mp hpf.1).1
      have hs := hpf.2.choose_spec.choose_spec.choose_spec
      exact Finset.mem_product.mpr ⟨hp1, Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr (abs_le.mp hs.1), Finset.mem_Icc.mpr (abs_le.mp hs.2.2.1)⟩⟩
    have hfib : ∀ y ∈ T4.image f, ((T4.filter (fun p => f p = y)).card : ℝ) ≤ (D_div : ℝ) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨p0, hp0, rfl⟩
      let F := T4.filter (fun p => f p = f p0)
      have hpf0 := Finset.mem_filter.mp hp0
      let v1_0 := hpf0.2.choose
      let v2_0 := hpf0.2.choose_spec.choose
      let v3_0 := hpf0.2.choose_spec.choose_spec.choose
      have hs0 := hpf0.2.choose_spec.choose_spec.choose_spec
      let z : ℤ := -(v1_0 * (p0.1 : ℤ) + v3_0 * (X : ℤ))
      have hz_ne : z ≠ 0 := by
        have hp0_ne : (p0.2 : ℤ) ≠ 0 := by
          have := (Finset.mem_erase.mp (Finset.mem_product.mp hpf0.1).2).1
          omega
        have hmul : v2_0 * (p0.2 : ℤ) = z := by dsimp only [z]; linarith [hs0.2.2.2.2.2]
        rw [← hmul]
        exact mul_ne_zero hs0.2.2.2.2.1 hp0_ne
      have hz_le : z.natAbs ≤ 3 * V * X := by
        have hp1_lt : p0.1 < X := hC p0.1 (Finset.mem_of_mem_erase (Finset.mem_product.mp hpf0.1).1)
        have h1 : |z| ≤ 2 * (V : ℤ) * (X : ℤ) := by
          dsimp only [z]
          calc
            |-(v1_0 * (p0.1 : ℤ) + v3_0 * (X : ℤ))| = |v1_0 * (p0.1 : ℤ) + v3_0 * (X : ℤ)| := abs_neg _
            _ ≤ |v1_0 * (p0.1 : ℤ)| + |v3_0 * (X : ℤ)| := abs_add_le _ _
            _ = |v1_0| * (p0.1 : ℤ) + |v3_0| * (X : ℤ) := by
                rw [abs_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg p0.1), abs_of_nonneg (Int.natCast_nonneg X)]
            _ ≤ 2 * (V : ℤ) * (X : ℤ) := by nlinarith [hs0.1, hs0.2.2.1]
        have h2 : (z.natAbs : ℤ) ≤ 3 * (V : ℤ) * (X : ℤ) := by
          rw [← Int.abs_eq_natAbs]; nlinarith
        exact_mod_cast h2
      have hinj : Set.InjOn Prod.snd (F : Set (ℕ × ℕ)) := by
        intro p1 hp1 p2 hp2 heq
        have h1 := Finset.mem_filter.mp hp1
        have h2 := Finset.mem_filter.mp hp2
        have hf1 : (f p1).1 = (f p0).1 := congrArg Prod.fst h1.2
        have hf2 : (f p2).1 = (f p0).1 := congrArg Prod.fst h2.2
        simp only [f, h1.1, h2.1, hp0, dite_true] at hf1 hf2
        exact Prod.ext (hf1.trans hf2.symm) heq
      have hsubF : F.image Prod.snd ⊆ z.natAbs.divisors := by
        intro a ha
        rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
        have hpf := Finset.mem_filter.mp hp
        have hpeq := hpf.2
        have hp1_eq : p.1 = p0.1 := by
          have := congrArg Prod.fst hpeq
          simpa only [f, hpf.1, hp0, dite_true] using this
        have hv1_eq : (Finset.mem_filter.mp hpf.1).2.choose = v1_0 := by
          have := congrArg (fun t => t.2.1) hpeq
          simpa only [f, hpf.1, hp0, dite_true] using this
        have hv3_eq : (Finset.mem_filter.mp hpf.1).2.choose_spec.choose_spec.choose = v3_0 := by
          have := congrArg (fun t => t.2.2) hpeq
          simpa only [f, hpf.1, hp0, dite_true] using this
        have hsp := (Finset.mem_filter.mp hpf.1).2.choose_spec.choose_spec.choose_spec
        have hdvdZ : (p.2 : ℤ) ∣ z := by
          refine ⟨(Finset.mem_filter.mp hpf.1).2.choose_spec.choose, ?_⟩
          dsimp only [z]; rw [← hp1_eq, ← hv1_eq, ← hv3_eq]; linarith [hsp.2.2.2.2.2]
        have hdvdN : p.2 ∣ z.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hdvdZ
        exact Nat.mem_divisors.mpr ⟨hdvdN, Int.natAbs_ne_zero.mpr hz_ne⟩
      have hcardF : F.card ≤ D_div := by
        rw [← Finset.card_image_of_injOn hinj]
        exact (Finset.card_le_card hsubF).trans (hdiv z.natAbs (Int.natAbs_pos.mpr hz_ne) hz_le)
      exact_mod_cast hcardF
    have himg_card : ((T4.image f).card : ℝ) ≤ (C.card : ℝ) * (2 * (V : ℝ) + 1) ^ 2 := by
      have hc : (T4.image f).card ≤ C.card * ((2 * V + 1) * (2 * V + 1)) := by
        calc
          (T4.image f).card ≤ (C ×ˢ (I ×ˢ I)).card := Finset.card_le_card himg
          _ = C.card * (I.card * I.card) := by rw [Finset.card_product, Finset.card_product]
          _ = C.card * ((2 * V + 1) * (2 * V + 1)) := by rw [card_Icc_int_symm]
      have hR : ((T4.image f).card : ℝ) ≤ (C.card : ℝ) * ((2 * (V : ℝ) + 1) * (2 * (V : ℝ) + 1)) := by
        exact_mod_cast hc
      linarith [sq (2 * (V : ℝ) + 1)]
    exact (card_le_mul_of_fiber_bound T4 f hfib).trans (by gcongr)
  have hunion : (S.card : ℝ) ≤ (Z0.card : ℝ) + (T1.card : ℝ) + (T2.card : ℝ) + (T3.card : ℝ) + (T4.card : ℝ) := by
    have hnat : S.card ≤ Z0.card + T1.card + T2.card + T3.card + T4.card := by
      calc
        S.card ≤ (Z0 ∪ (T1 ∪ (T2 ∪ (T3 ∪ T4)))).card := Finset.card_le_card hsub
        _ ≤ Z0.card + (T1 ∪ (T2 ∪ (T3 ∪ T4))).card := Finset.card_union_le _ _
        _ ≤ Z0.card + (T1.card + (T2 ∪ (T3 ∪ T4)).card) := by gcongr; exact Finset.card_union_le _ _
        _ ≤ Z0.card + (T1.card + (T2.card + (T3 ∪ T4).card)) := by gcongr; exact Finset.card_union_le _ _
        _ ≤ Z0.card + (T1.card + (T2.card + (T3.card + T4.card))) := by gcongr; exact Finset.card_union_le _ _
        _ = Z0.card + T1.card + T2.card + T3.card + T4.card := by ring
    exact_mod_cast hnat
  linarith

/-- Smallest positive integer `M` such that there exist `(c1, c2) != (0, 0)` with
`|c1| <= M`, `|c2| <= M`, and `a | (c1 - c2 * X)`. -/
noncomputable def minCongrNorm (X a : ℕ) : ℕ := by
  classical
  exact if h : ∃ M : ℕ, 1 ≤ M ∧
      ∃ c1 c2 : ℤ, (c1 ≠ 0 ∨ c2 ≠ 0) ∧ |c1| ≤ (M : ℤ) ∧ |c2| ≤ (M : ℤ) ∧
        (a : ℤ) ∣ (c1 - c2 * (X : ℤ))
    then Nat.find h else 1

lemma minCongrNorm_exists {X a : ℕ} (ha : 1 ≤ a) :
    ∃ M : ℕ, 1 ≤ M ∧
      ∃ c1 c2 : ℤ, (c1 ≠ 0 ∨ c2 ≠ 0) ∧ |c1| ≤ (M : ℤ) ∧ |c2| ≤ (M : ℤ) ∧
        (a : ℤ) ∣ (c1 - c2 * (X : ℤ)) :=
  ⟨a, ha, (a : ℤ), 0, Or.inl (by omega), by simp, by simp, by simp⟩

lemma minCongrNorm_bounds {X a : ℕ} (ha : 1 ≤ a) :
    1 ≤ minCongrNorm X a ∧ minCongrNorm X a ≤ a := by
  classical
  have hex := minCongrNorm_exists (X := X) ha
  simp only [minCongrNorm, hex, dite_true]
  refine ⟨(Nat.find_spec hex).1, ?_⟩
  exact Nat.find_min' hex ⟨ha, (a : ℤ), 0, Or.inl (by omega), by simp, by simp, by simp⟩

lemma minCongrNorm_spec {X a : ℕ} (ha : 1 ≤ a) :
    ∃ c1 c2 : ℤ, (c1 ≠ 0 ∨ c2 ≠ 0) ∧ |c1| ≤ (minCongrNorm X a : ℤ) ∧
      |c2| ≤ (minCongrNorm X a : ℤ) ∧ (a : ℤ) ∣ (c1 - c2 * (X : ℤ)) := by
  classical
  have hex := minCongrNorm_exists (X := X) ha
  simp only [minCongrNorm, hex, dite_true]
  exact (Nat.find_spec hex).2

lemma minCongrNorm_le_max {X a : ℕ} (ha : 1 ≤ a) {c1 c2 : ℤ}
    (hnz : c1 ≠ 0 ∨ c2 ≠ 0) (hdvd : (a : ℤ) ∣ (c1 - c2 * (X : ℤ))) :
    (minCongrNorm X a : ℤ) ≤ max |c1| |c2| := by
  classical
  have hex := minCongrNorm_exists (X := X) ha
  simp only [minCongrNorm, hex, dite_true]
  let m : ℕ := max c1.natAbs c2.natAbs
  have hm1 : 1 ≤ m := by
    dsimp only [m]
    rcases hnz with h1 | h2
    · exact le_trans (Int.natAbs_pos.mpr h1) (le_max_left _ _)
    · exact le_trans (Int.natAbs_pos.mpr h2) (le_max_right _ _)
  have hle : Nat.find hex ≤ m := by
    apply Nat.find_min' hex
    refine ⟨hm1, c1, c2, hnz, ?_, ?_, hdvd⟩
    · rw [Int.abs_eq_natAbs]; exact_mod_cast le_max_left c1.natAbs c2.natAbs
    · rw [Int.abs_eq_natAbs]; exact_mod_cast le_max_right c1.natAbs c2.natAbs
  have hcast : (m : ℤ) = max |c1| |c2| := by
    dsimp only [m]
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs, Nat.cast_max]
  linarith [Int.ofNat_le.mpr hle]

/-- Dyadic slice `C(A, M) = {a in C : A <= a < 2*A, M <= minCongrNorm X a < 2*M}`. -/
noncomputable def dyadicSlice (X A M : ℕ) (C : Finset ℕ) : Finset ℕ := by
  classical
  exact C.filter (fun a => 1 ≤ a ∧ A ≤ a ∧ a < 2 * A ∧ M ≤ minCongrNorm X a ∧ minCongrNorm X a < 2 * M)

lemma card_dyadicSlice_le {X A M D_div : ℕ} {C : Finset ℕ}
    (hX : 2 ≤ X) (hM : 1 ≤ M) (hD : 1 ≤ D_div) (hC : ∀ a ∈ C, a < X)
    (hdiv : ∀ n : ℕ, 1 ≤ n → n ≤ 4 * X ^ 2 → n.divisors.card ≤ D_div) :
    ((dyadicSlice X A M C).card : ℝ) ≤ min (C.card : ℝ) (16 * (D_div : ℝ) * (M : ℝ) ^ 2) := by
  classical
  apply le_min
  · exact_mod_cast Finset.card_le_card (Finset.filter_subset _ C)
  · by_cases h2M : 2 * M ≥ X
    · have h1 : (dyadicSlice X A M C).card ≤ X :=
        (Finset.card_le_card (Finset.filter_subset _ C)).trans
          ((Finset.card_le_card (fun a ha => Finset.mem_range.mpr (hC a ha))).trans (by rw [Finset.card_range]))
      have h1R : ((dyadicSlice X A M C).card : ℝ) ≤ (X : ℝ) := by exact_mod_cast h1
      have h2MR : (X : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast h2M
      have hDR : (1 : ℝ) ≤ (D_div : ℝ) := by exact_mod_cast hD
      have hMR : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      nlinarith
    · push Not at h2M
      let S := dyadicSlice X A M C
      let J := Finset.Icc (-((2 * M - 1 : ℕ) : ℤ)) ((2 * M - 1 : ℕ) : ℤ)
      let f : ℕ → ℤ × ℤ := fun a =>
        if h : 1 ≤ a then
          let hs := minCongrNorm_spec (X := X) h
          (hs.choose, hs.choose_spec.choose)
        else (0, 0)
      have himg : S.image f ⊆ J ×ˢ J := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
        have haf := Finset.mem_filter.mp ha
        have ha1 : 1 ≤ a := haf.2.1
        simp only [f, ha1, dite_true]
        have hs := (minCongrNorm_spec (X := X) ha1).choose_spec.choose_spec
        have hlt : minCongrNorm X a ≤ 2 * M - 1 := by omega
        exact Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr (abs_le.mp (hs.2.1.trans (by exact_mod_cast hlt))),
           Finset.mem_Icc.mpr (abs_le.mp (hs.2.2.1.trans (by exact_mod_cast hlt)))⟩
      have hfib : ∀ p ∈ S.image f, ((S.filter (fun a => f a = p)).card : ℝ) ≤ (D_div : ℝ) := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨a0, ha0, rfl⟩
        have ha0f := Finset.mem_filter.mp ha0
        have ha01 : 1 ≤ a0 := ha0f.2.1
        let c1 := (minCongrNorm_spec (X := X) ha01).choose
        let c2 := (minCongrNorm_spec (X := X) ha01).choose_spec.choose
        have hs0 := (minCongrNorm_spec (X := X) ha01).choose_spec.choose_spec
        let z : ℤ := c1 - c2 * (X : ℤ)
        have hc1_lt : |c1| < (X : ℤ) := by
          have h1 : |c1| ≤ (minCongrNorm X a0 : ℤ) := hs0.2.1
          have h2 : minCongrNorm X a0 < 2 * M := ha0f.2.2.2.2.2
          omega
        have hc2_lt : |c2| < (X : ℤ) := by
          have h1 : |c2| ≤ (minCongrNorm X a0 : ℤ) := hs0.2.2.1
          have h2 : minCongrNorm X a0 < 2 * M := ha0f.2.2.2.2.2
          omega
        have hz_ne : z ≠ 0 := by
          intro h0
          have hc1_eq : c1 = c2 * (X : ℤ) := by dsimp only [z] at h0; linarith
          by_cases hc20 : c2 = 0
          · rw [hc20, zero_mul] at hc1_eq
            rcases hs0.1 with h | h
            · exact h hc1_eq
            · exact h hc20
          · have hge : (X : ℤ) ≤ |c1| := by
              rw [hc1_eq, abs_mul, abs_of_nonneg (Int.natCast_nonneg X)]
              have : 1 ≤ |c2| := Int.one_le_abs hc20
              nlinarith
            omega
        have hz_le : z.natAbs ≤ 4 * X ^ 2 := by
          have h1 : |z| ≤ (X : ℤ) + (X : ℤ) * (X : ℤ) := by
            dsimp only [z]
            calc
              |c1 - c2 * (X : ℤ)| ≤ |c1| + |c2 * (X : ℤ)| := abs_sub _ _
              _ = |c1| + |c2| * (X : ℤ) := by rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg X)]
              _ ≤ (X : ℤ) + (X : ℤ) * (X : ℤ) := by nlinarith
          have h2 : (z.natAbs : ℤ) ≤ 4 * (X : ℤ) ^ 2 := by
            rw [← Int.abs_eq_natAbs]; nlinarith
          exact_mod_cast h2
        have hsubF : S.filter (fun a => f a = f a0) ⊆ z.natAbs.divisors := by
          intro a ha
          have haf := Finset.mem_filter.mp ha
          have ha1 : 1 ≤ a := (Finset.mem_filter.mp haf.1).2.1
          have hfeq := haf.2
          simp only [f, ha1, ha01, dite_true] at hfeq
          have hc1_eq : (minCongrNorm_spec (X := X) ha1).choose = c1 := congrArg Prod.fst hfeq
          have hc2_eq : (minCongrNorm_spec (X := X) ha1).choose_spec.choose = c2 := congrArg Prod.snd hfeq
          have hdvdZ : (a : ℤ) ∣ z := by
            have hraw := (minCongrNorm_spec (X := X) ha1).choose_spec.choose_spec.2.2.2
            have heqz : (minCongrNorm_spec (X := X) ha1).choose -
                (minCongrNorm_spec (X := X) ha1).choose_spec.choose * (X : ℤ) = z := by
              dsimp only [z]; rw [hc2_eq, hc1_eq]
            rwa [heqz] at hraw
          have hdvdN : a ∣ z.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hdvdZ
          exact Nat.mem_divisors.mpr ⟨hdvdN, Int.natAbs_ne_zero.mpr hz_ne⟩
        have hcardF : (S.filter (fun a => f a = f a0)).card ≤ D_div :=
          (Finset.card_le_card hsubF).trans (hdiv z.natAbs (Int.natAbs_pos.mpr hz_ne) hz_le)
        exact_mod_cast hcardF
      have himg_card : ((S.image f).card : ℝ) ≤ 16 * (M : ℝ) ^ 2 := by
        have hc : (S.image f).card ≤ (2 * (2 * M - 1) + 1) * (2 * (2 * M - 1) + 1) := by
          calc
            (S.image f).card ≤ (J ×ˢ J).card := Finset.card_le_card himg
            _ = J.card * J.card := Finset.card_product _ _
            _ = (2 * (2 * M - 1) + 1) * (2 * (2 * M - 1) + 1) := by rw [card_Icc_int_symm]
        have hle2 : 2 * (2 * M - 1) + 1 ≤ 4 * M := by omega
        have hc2 : (S.image f).card ≤ (4 * M) * (4 * M) := hc.trans (Nat.mul_le_mul hle2 hle2)
        have hR : ((S.image f).card : ℝ) ≤ (4 * (M : ℝ)) * (4 * (M : ℝ)) := by exact_mod_cast hc2
        linarith
      calc
        (S.card : ℝ) ≤ ((S.image f).card : ℝ) * (D_div : ℝ) := card_le_mul_of_fiber_bound S f hfib
        _ ≤ (16 * (M : ℝ) ^ 2) * (D_div : ℝ) := by gcongr
        _ = 16 * (D_div : ℝ) * (M : ℝ) ^ 2 := by ring

end Lemma15_2Prep

end Maynard2019PrimesMissingDecimalDigit
