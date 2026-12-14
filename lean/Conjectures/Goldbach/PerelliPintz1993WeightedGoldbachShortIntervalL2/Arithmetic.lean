import Conjectures.Goldbach.MontgomeryVaughan1975TruncatedSingularSeriesTail

namespace PerelliPintzArithmetic

open Finset Real
open Conjectures.Goldbach.Montgomery1970PrimesApVarianceAsymptoticAux

noncomputable section

def singular (P k : ℕ) : ℝ :=
  2 * (∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
      (∏ p ∈ (Finset.Icc 3 P).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ k),
        (((p : ℝ) - 1) / ((p : ℝ) - 2)))

def coefficient (q k : ℕ) : ℂ :=
  ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) ^ 2 *
    ∑ a ∈ (Finset.Icc 1 q).filter (fun a => a.Coprime q),
      RamanujanDivisorExpansion.E (-(k : ℝ) * ((a : ℝ) / q))

def ramSeries (Q k : ℕ) : ℂ := ∑ q ∈ Icc 1 Q, coefficient q k

private theorem residue_eq (q k : ℕ) (hq : 0 < q) :
    (∑ a ∈ (Icc 1 q).filter (fun a => a.Coprime q),
      RamanujanDivisorExpansion.E (-(k : ℝ) * ((a : ℝ) / q))) =
      (BinaryRamanujanEuler.c q k : ℂ) := by
  classical
  by_cases hq1 : q = 1
  · subst q
    have hEn := RamanujanDivisorExpansion.E_nat k
    have h0 := RamanujanDivisorExpansion.E_add (k : ℝ) (-(k : ℝ))
    rw [hEn, one_mul, add_neg_cancel, RamanujanDivisorExpansion.E_zero] at h0
    simp [BinaryRamanujanEuler.c, Finset.sum_filter, h0.symm]
  have hset : (Icc 1 q).filter (fun b => b.Coprime q) =
      (range q).filter (fun b => b.Coprime q) := by
    ext b
    simp only [mem_filter, mem_range, mem_Icc]
    constructor
    · rintro ⟨⟨_, hb⟩, hc⟩
      exact ⟨lt_of_le_of_ne hb (fun he => by subst b; simp_all), hc⟩
    · rintro ⟨hb, hc⟩
      have hb0 : b ≠ 0 := by
        intro he
        subst b
        exact hq1 (by simpa using hc)
      exact ⟨⟨by omega, hb.le⟩, hc⟩
  have hd : (q.gcd k).divisors = q.divisors.filter (fun d => d ∣ k) := by
    ext d
    simp [Nat.mem_divisors, hq.ne', (Nat.gcd_pos_of_pos_left k hq).ne', Nat.dvd_gcd_iff]
  have hh := Conjectures.Goldbach.AlpogeWangRamanujanSumDivisorPhaseIdentity q (-(k : ℤ)) hq
  simp only [Int.natAbs_neg, Int.natAbs_natCast, Int.cast_neg, Int.cast_natCast, hd] at hh
  rw [hset, BinaryRamanujanEuler.c, Complex.ofReal_sum]
  push_cast
  rw [hh]
  apply sum_congr rfl
  intro b _
  change RamanujanDivisorExpansion.E (-(k : ℝ) * ((b : ℝ) / q)) =
    RamanujanDivisorExpansion.E ((b : ℝ) * -(k : ℝ) / q)
  congr 1
  ring

theorem coefficient_eq (q k : ℕ) (hq : 0 < q) :
    coefficient q k = (BinaryRamanujanEuler.a k q : ℂ) := by
  rw [coefficient, residue_eq q k hq]
  unfold BinaryRamanujanEuler.a
  by_cases h : Squarefree q
  · rw [ite_eq_left h, div_pow, show (ArithmeticFunction.moebius q : ℂ) ^ 2 = 1 by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree h]
    push_cast
    ring
  · simp [h, ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]

private theorem rpow_product_bound (a : ℝ) (d m : ℕ)
    (hd : 0 < d) (hm : 0 < m) (A : ℕ → ℝ) (hA : ∀ n, 0 < n → MVTail.ratio n ≤ A n)
    (hAn : ∀ n, 0 ≤ A n) :
    ((d * m : ℕ) : ℝ) ^ a * ((d : ℝ) * MVTail.ratio (d * m) ^ 2) /
        ((d * m : ℕ) : ℝ) ^ 2 ≤
      ((d : ℝ) ^ (a - 1) * (A d) ^ 2) * ((m : ℝ) ^ (a - 2) * (A m) ^ 2) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hrat : MVTail.ratio (d * m) ≤ A d * A m :=
    (MVTail.ratio_mul hd hm).trans
      (mul_le_mul (hA d hd) (hA m hm) (MVTail.ratio_nonneg m) (hAn d))
  calc
    _ ≤ ((d * m : ℕ) : ℝ) ^ a * ((d : ℝ) * (A d * A m) ^ 2) /
        ((d * m : ℕ) : ℝ) ^ 2 := by
      gcongr
      exact MVTail.ratio_nonneg _
    _ = _ := by
      push_cast
      rw [Real.mul_rpow hdR.le hmR.le, mul_pow, mul_pow, Real.rpow_sub hdR,
        Real.rpow_sub hmR, Real.rpow_one, Real.rpow_two]
      field_simp

private theorem prefix_rankin :
    ∃ D : ℝ, 0 < D ∧ ∀ k T : ℕ, 0 < k →
      (∑ q ∈ Icc 1 T, (q : ℝ) ^ (1 / 16 : ℝ) * ‖coefficient q k‖) ≤
        D * ∑ d ∈ k.divisors, (d : ℝ) ^ (-(29 / 32) : ℝ) := by
  obtain ⟨K, hK, hτ⟩ :=
    Conjectures.Goldbach.QuarticSquareSlice_aux.divisor_bound (1 / 64) (by norm_num)
  let f := fun n : ℕ => (n : ℝ) ^ (-(61 / 32) : ℝ)
  have hf : Summable f := Real.summable_nat_rpow.mpr (by norm_num)
  have hf0 (n : ℕ) : 0 ≤ f n := by positivity
  let J := 1 + ∑' n : ℕ, f n
  have hJ0 : 0 ≤ ∑' n : ℕ, f n := tsum_nonneg hf0
  have hJ : 0 < J := by dsimp [J]; linarith
  let A := fun n : ℕ => K * (n : ℝ) ^ (1 / 64 : ℝ)
  have hA n (hn : 0 < n) : MVTail.ratio n ≤ A n :=
    (MVTail.ratio_le_card hn).trans (hτ n)
  have hA0 n : 0 ≤ A n := by positivity
  refine ⟨K ^ 4 * J, by positivity, ?_⟩
  intro k T hk
  let w := fun q : ℕ => (q : ℝ) ^ (1 / 16 : ℝ) / (q : ℝ) ^ 2
  let F := fun q d : ℕ =>
    if d ∣ k then w q * ((d : ℝ) * MVTail.ratio q ^ 2) else 0
  calc
    _ ≤ ∑ q ∈ Icc 1 T, ∑ d ∈ q.divisors, F q d := by
      refine sum_le_sum fun q hq => ?_
      have hq0 := (mem_Icc.mp hq).1
      have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
      rw [coefficient_eq q k hq0, Complex.norm_real, Real.norm_eq_abs]
      have hb := mul_le_mul_of_nonneg_left (MVTail.ram_weight q k hq0)
        (show 0 ≤ w q by positivity)
      convert hb using 1
      · dsimp [w]
        field_simp
      · rw [mul_sum]
        exact (sum_congr rfl fun d _ => by by_cases hd : d ∣ k <;> simp [F, hd]).symm
    _ = ∑ d ∈ Icc 1 T, ∑ m ∈ Icc 1 (T / d), F (d * m) d := by
      rw [← sum_Icc_divisors_swap]
      exact sum_congr rfl fun q _ => sum_congr rfl fun d hd => by
        rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
    _ ≤ ∑ d ∈ Icc 1 T, if d ∣ k then K ^ 4 * J * (d : ℝ) ^ (-(29 / 32) : ℝ) else 0 := by
      refine sum_le_sum fun d hd => ?_
      by_cases hdk : d ∣ k
      · simp only [F, ite_eq_left hdk]
        have hd0 := (mem_Icc.mp hd).1
        have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
        calc
          _ ≤ ∑ m ∈ Icc 1 (T / d), (K ^ 4 * (d : ℝ) ^ (-(29 / 32) : ℝ)) * f m := by
            refine sum_le_sum fun m hm => ?_
            have hm0 := (mem_Icc.mp hm).1
            have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
            calc
              _ = ((d * m : ℕ) : ℝ) ^ (1 / 16 : ℝ) *
                    ((d : ℝ) * MVTail.ratio (d * m) ^ 2) / ((d * m : ℕ) : ℝ) ^ 2 := by
                unfold w
                ring
              _ ≤ ((d : ℝ) ^ (1 / 16 - 1 : ℝ) * A d ^ 2) *
                    ((m : ℝ) ^ (1 / 16 - 2 : ℝ) * A m ^ 2) :=
                rpow_product_bound _ _ _ hd0 hm0 A hA hA0
              _ = _ := by
                dsimp [A, f]
                rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hdR.le, ← Real.rpow_mul_natCast hmR.le]
                push_cast
                calc
                  _ = K ^ 4 * ((d : ℝ) ^ (1 / 16 - 1 : ℝ) * (d : ℝ) ^ (1 / 64 * 2 : ℝ)) *
                      ((m : ℝ) ^ (1 / 16 - 2 : ℝ) * (m : ℝ) ^ (1 / 64 * 2 : ℝ)) := by ring
                  _ = _ := by
                    rw [← Real.rpow_add hdR, ← Real.rpow_add hmR]
                    norm_num
          _ = (K ^ 4 * (d : ℝ) ^ (-(29 / 32) : ℝ)) * ∑ m ∈ Icc 1 (T / d), f m := by rw [mul_sum]
          _ ≤ _ := by
            have hs := hf.sum_le_tsum (Icc 1 (T / d)) (fun m _ => hf0 m)
            calc
              _ ≤ (K ^ 4 * (d : ℝ) ^ (-(29 / 32) : ℝ)) * J :=
                mul_le_mul_of_nonneg_left (by dsimp [J]; linarith) (by positivity)
              _ = _ := by ring
      · simp [F, hdk]
    _ ≤ _ := by
      rw [← sum_filter, mul_sum]
      apply sum_le_sum_of_subset_of_nonneg
      · intro d hd
        exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, hk.ne'⟩
      · intros
        positivity

-- Group the square of the divisor sum by the least common multiple of the two divisors.
private theorem divisor_sum_sq (k : ℕ) (hk : 0 < k) (D : ℝ)
    (hτ : ∀ n : ℕ, (n.divisors.card : ℝ) ≤ D * (n : ℝ) ^ (1 / 64 : ℝ)) :
    (∑ d ∈ k.divisors, (d : ℝ) ^ (-(29 / 32) : ℝ)) ^ 2 ≤
      D ^ 2 * ∑ t ∈ k.divisors, (t : ℝ) ^ (-(7 / 8) : ℝ) := by
  classical
  let f := fun d : ℕ => (d : ℝ) ^ (-(29 / 32) : ℝ)
  let g := fun t : ℕ => (t : ℝ) ^ (-(7 / 8) : ℝ)
  let S := k.divisors ×ˢ k.divisors
  let L := fun p : ℕ × ℕ => p.1.lcm p.2
  have hL (p : ℕ × ℕ) (hp : p ∈ S) : L p ∈ k.divisors := by
    obtain ⟨h1, h2⟩ := mem_product.mp hp
    exact Nat.mem_divisors.mpr ⟨Nat.lcm_dvd (Nat.dvd_of_mem_divisors h1)
      (Nat.dvd_of_mem_divisors h2), hk.ne'⟩
  have hfiber (t : ℕ) (ht : t ∈ k.divisors) :
      ∑ p ∈ S.filter (fun p => L p = t), f p.1 * f p.2 ≤ D ^ 2 * g t := by
    have ht0 := Nat.pos_of_mem_divisors ht
    have htR : (0 : ℝ) < t := by exact_mod_cast ht0
    have hsub : S.filter (fun p => L p = t) ⊆ t.divisors ×ˢ t.divisors := by
      intro p hp
      have h := (mem_filter.mp hp).2
      exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨h ▸ Nat.dvd_lcm_left p.1 p.2, ht0.ne'⟩,
        Nat.mem_divisors.mpr ⟨h ▸ Nat.dvd_lcm_right p.1 p.2, ht0.ne'⟩⟩
    calc
      _ ≤ ∑ _p ∈ S.filter (fun p => L p = t), f t := by
        refine sum_le_sum fun p hp => ?_
        have h := (mem_filter.mp hp).2
        have hle : (t : ℝ) ≤ (p.1 : ℝ) * (p.2 : ℝ) := by
          have hpos : 0 < p.1 * p.2 := Nat.mul_pos
            (Nat.pos_of_mem_divisors (mem_product.mp (mem_filter.mp hp).1).1)
            (Nat.pos_of_mem_divisors (mem_product.mp (mem_filter.mp hp).1).2)
          change p.1.lcm p.2 = t at h
          exact_mod_cast Nat.le_of_dvd hpos (h ▸ Nat.lcm_dvd_mul p.1 p.2)
        dsimp [f]
        rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
        exact Real.rpow_le_rpow_of_nonpos htR hle (by norm_num)
      _ ≤ ∑ _p ∈ t.divisors ×ˢ t.divisors, f t :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = (t.divisors.card : ℝ) ^ 2 * f t := by
        rw [sum_const, nsmul_eq_mul, card_product, Nat.cast_mul, pow_two]
      _ ≤ (D * (t : ℝ) ^ (1 / 64 : ℝ)) ^ 2 * f t := by
        gcongr
        exact hτ t
      _ = _ := by
        dsimp [f, g]
        rw [mul_pow, ← Real.rpow_mul_natCast htR.le, mul_assoc, ← Real.rpow_add htR]
        norm_num
  calc
    _ = ∑ p ∈ S, f p.1 * f p.2 := by
      rw [sum_product, pow_two, sum_mul]
      exact sum_congr rfl fun _ _ => mul_sum ..
    _ = ∑ t ∈ k.divisors, ∑ p ∈ S.filter (fun p => L p = t), f p.1 * f p.2 :=
      (sum_fiberwise_of_maps_to hL (fun p => f p.1 * f p.2)).symm
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum hfiber

private theorem interval_dvd_count (X H t : ℕ) :
    (((Ioc X (X + H)).filter (fun k => t ∣ k)).card : ℝ) ≤ (H : ℝ) / t + 1 := by
  have hn :
      ((Ioc X (X + H)).filter (fun k => t ∣ k)).card ≤ H / t + 1 := by
    have hdis : Disjoint ((Ioc 0 X).filter (fun k => t ∣ k))
        ((Ioc X (X + H)).filter (fun k => t ∣ k)) :=
      (Ioc_disjoint_Ioc_of_le (le_rfl : X ≤ X)).mono (filter_subset _ _) (filter_subset _ _)
    have hcard := card_union_of_disjoint hdis
    rw [← filter_union, Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (Nat.le_add_right _ _),
      Nat.Ioc_filter_dvd_card_eq_div, Nat.Ioc_filter_dvd_card_eq_div] at hcard
    have hle := Nat.add_div_le_div_add_div_add_one X H t
    omega
  calc
    _ ≤ ((H / t + 1 : ℕ) : ℝ) := by exact_mod_cast hn
    _ ≤ _ := by
      push_cast
      exact add_le_add_left (Nat.cast_div_le (α := ℝ) (m := H) (n := t)) 1

private theorem divisor_window_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ X H : ℕ, 1 ≤ X → H ≤ X → (X : ℝ) ^ (1 / 3 : ℝ) ≤ H →
      (∑ k ∈ Ioc X (X + H), ∑ t ∈ k.divisors, (t : ℝ) ^ (-(7 / 8) : ℝ)) ≤ C * H := by
  classical
  let f := fun t : ℕ => (t : ℝ) ^ (-(7 / 8) : ℝ)
  let g := fun t : ℕ => (t : ℝ) ^ (-(15 / 8) : ℝ)
  let j := fun t : ℕ => (t : ℝ) ^ (-(9 / 8) : ℝ)
  have hg : Summable g := Real.summable_nat_rpow.mpr (by norm_num)
  have hj : Summable j := Real.summable_nat_rpow.mpr (by norm_num)
  have hg0 : 0 ≤ ∑' t : ℕ, g t := tsum_nonneg fun _ => by positivity
  have hj0 : 0 ≤ ∑' t : ℕ, j t := tsum_nonneg fun _ => by positivity
  refine ⟨(∑' t : ℕ, g t) + 2 * (∑' t : ℕ, j t) + 1, by linarith, ?_⟩
  intro X H hX hHX hroot
  have hXR : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hroot' : ((2 * X : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤ 2 * H := by
    push_cast
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity : (0 : ℝ) ≤ X)]
    have htwo : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 4 : ℝ) ≤ 1)
    have hXpow := Real.rpow_le_rpow_of_exponent_le hXR (by norm_num : (1 / 4 : ℝ) ≤ 1 / 3)
    exact mul_le_mul htwo (hXpow.trans hroot) (by positivity) (by norm_num)
  change (∑ k ∈ Ioc X (X + H), ∑ t ∈ k.divisors, f t) ≤ _
  calc
    _ = ∑ k ∈ Ioc X (X + H), ∑ t ∈ Icc 1 (2 * X), if t ∣ k then f t else 0 := by
      refine sum_congr rfl fun k hk => ?_
      rw [← sum_filter]
      apply sum_congr _ fun _ _ => rfl
      have hk' := mem_Ioc.mp hk
      ext t
      simp only [Nat.mem_divisors, mem_filter, mem_Icc]
      constructor
      · rintro ⟨hd, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), (Nat.le_of_dvd (by omega) hd).trans (by omega)⟩, hd⟩
      · rintro ⟨_, hd⟩
        exact ⟨hd, by omega⟩
    _ = ∑ t ∈ Icc 1 (2 * X), (((Ioc X (X + H)).filter (fun k => t ∣ k)).card : ℝ) * f t := by
      rw [sum_comm]
      exact sum_congr rfl fun t _ => by rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ ∑ t ∈ Icc 1 (2 * X), ((H : ℝ) * g t + (2 * H) * j t) := by
      refine sum_le_sum fun t ht => ?_
      have htlo : (0 : ℝ) < t := by exact_mod_cast (mem_Icc.mp ht).1
      have hthi : (t : ℝ) ≤ ((2 * X : ℕ) : ℝ) := by exact_mod_cast (mem_Icc.mp ht).2
      have hpow : (t : ℝ) ^ (1 / 4 : ℝ) ≤ 2 * H :=
        (Real.rpow_le_rpow htlo.le hthi (by norm_num)).trans hroot'
      calc
        _ ≤ ((H : ℝ) / t + 1) * f t := mul_le_mul_of_nonneg_right
          (interval_dvd_count X H t) (by positivity)
        _ = (H : ℝ) * g t + (t : ℝ) ^ (1 / 4 : ℝ) * j t := by
          dsimp [f, g, j]
          rw [← Real.rpow_add htlo]
          have hfdiv : (t : ℝ) ^ (-(7 / 8) : ℝ) / (t : ℝ) =
              (t : ℝ) ^ (-(15 / 8) : ℝ) := by
            calc
              _ = (t : ℝ) ^ (-(7 / 8) : ℝ) / (t : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
              _ = _ := by rw [← Real.rpow_sub htlo]; norm_num
          rw [add_mul, one_mul, div_mul_eq_mul_div, mul_div_assoc, hfdiv]
          norm_num
        _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right hpow (show 0 ≤ j t by positivity)) _
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      have hgs := hg.sum_le_tsum (Icc 1 (2 * X)) fun n _ => show 0 ≤ g n by positivity
      have hjs := hj.sum_le_tsum (Icc 1 (2 * X)) fun n _ => show 0 ≤ j n by positivity
      calc
        _ ≤ (H : ℝ) * (∑' t : ℕ, g t) + 2 * H * (∑' t : ℕ, j t) := by gcongr
        _ ≤ _ := by nlinarith only [show (0 : ℝ) ≤ H by positivity]

theorem weighted_window_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ X H T : ℕ, 1 ≤ X → H ≤ X → (X : ℝ) ^ (1 / 3 : ℝ) ≤ H →
      (∑ k ∈ Ioc X (X + H),
        (∑ q ∈ Icc 1 T, (q : ℝ) ^ (1 / 16 : ℝ) * ‖coefficient q k‖) ^ 2) ≤ C * H := by
  obtain ⟨D, hD, hprefix⟩ := prefix_rankin
  obtain ⟨K, hK, hτ⟩ :=
    Conjectures.Goldbach.QuarticSquareSlice_aux.divisor_bound (1 / 64) (by norm_num)
  obtain ⟨J, hJ, hwindow⟩ := divisor_window_bound
  refine ⟨D ^ 2 * K ^ 2 * J, by positivity, ?_⟩
  intro X H T hX hHX hroot
  calc
    _ ≤ ∑ k ∈ Ioc X (X + H), D ^ 2 *
        ((∑ d ∈ k.divisors, (d : ℝ) ^ (-(29 / 32) : ℝ)) ^ 2) := by
      refine sum_le_sum fun k hk => ?_
      have hk0 : 0 < k := Nat.zero_lt_of_lt (mem_Ioc.mp hk).1
      rw [← mul_pow]
      apply pow_le_pow_left₀
      · exact sum_nonneg fun _ _ => by positivity
      · exact hprefix k T hk0
    _ ≤ ∑ k ∈ Ioc X (X + H), (D ^ 2 * K ^ 2) *
        (∑ t ∈ k.divisors, (t : ℝ) ^ (-(7 / 8) : ℝ)) := by
      refine sum_le_sum fun k hk => ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (divisor_sum_sq k (Nat.zero_lt_of_lt (mem_Ioc.mp hk).1) K hτ) (by positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      calc
        _ ≤ (D ^ 2 * K ^ 2) * (J * H) :=
          mul_le_mul_of_nonneg_left (hwindow X H hX hHX hroot) (by positivity)
        _ = _ := by ring

theorem absolute_window_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ X H T : ℕ, 1 ≤ X → H ≤ X → (X : ℝ) ^ (1 / 3 : ℝ) ≤ H →
      (∑ k ∈ Ioc X (X + H), (∑ q ∈ Icc 1 T, ‖coefficient q k‖) ^ 2) ≤ C * H := by
  obtain ⟨C, hC, hbound⟩ := weighted_window_bound
  refine ⟨C, hC, fun X H T hX hHX hroot => ?_⟩
  refine le_trans ?_ (hbound X H T hX hHX hroot)
  refine sum_le_sum fun k _ => pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _) ?_ 2
  refine sum_le_sum fun q hq => ?_
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (mem_Icc.mp hq).1
  exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_rpow hq1 (by norm_num))

theorem ramSeries_window_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ X H T : ℕ, 1 ≤ X → H ≤ X → (X : ℝ) ^ (1 / 3 : ℝ) ≤ H →
      (∑ k ∈ Ioc X (X + H), ‖ramSeries T k‖ ^ 2) ≤ C * H := by
  obtain ⟨C, hC, hbound⟩ := absolute_window_bound
  refine ⟨C, hC, fun X H T hX hHX hroot => ?_⟩
  refine le_trans ?_ (hbound X H T hX hHX hroot)
  exact sum_le_sum fun _ _ => pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2

-- The finite Euler product expands over the divisors of the primorial.
private theorem singular_divisor_sum (P k : ℕ) (hP : 3 ≤ P) (hk : 2 ∣ k) :
    singular P k = ∑ d ∈ (primorial P).divisors, BinaryRamanujanEuler.a k d := by
  classical
  let W := BinaryRamanujanEuler.W k
  let A := (Icc 3 P).filter Nat.Prime
  let G := fun p : ℕ => 1 - 1 / ((p : ℝ) - 1) ^ 2
  let M := fun p : ℕ => ((p : ℝ) - 1) / ((p : ℝ) - 2)
  have hset : P.primesLE = insert 2 A := by
    ext p
    simp only [Nat.mem_primesLE, mem_insert, mem_filter, mem_Icc, A]
    constructor
    · rintro ⟨hle, hp⟩
      by_cases h : p = 2
      · exact Or.inl h
      · exact Or.inr ⟨⟨by have := hp.two_le; omega, hle⟩, hp⟩
    · rintro (rfl | ⟨⟨_, hle⟩, hp⟩)
      · exact ⟨by omega, Nat.prime_two⟩
      · exact ⟨hle, hp⟩
  have hterm (p : ℕ) (hp : p ∈ A) :
      G p * (if p ∣ k then M p else 1) = 1 + W p := by
    have hp' := (mem_filter.mp hp).2
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1
    have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (p : ℝ) - 2 ≠ 0 := by linarith
    by_cases hpk : p ∣ k
    · simp only [W, BinaryRamanujanEuler.W, ite_eq_left hp', ite_eq_left hpk, G, M]
      field_simp
      ring
    · simp only [W, BinaryRamanujanEuler.W, ite_eq_left hp', ite_eq_right hpk, G, mul_one]
      ring
  let F := ArithmeticFunction.prodPrimeFactors W
  have hF := (ArithmeticFunction.IsMultiplicative.prodPrimeFactors W).prodPrimeFactors_one_add_of_squarefree
    (squarefree_primorial P)
  calc
    _ = 2 * ∏ p ∈ A, (1 + W p) := by
      change 2 * (∏ p ∈ A, G p) * (∏ p ∈ (Icc 3 P).filter (fun p => Nat.Prime p ∧ p ∣ k), M p) = _
      rw [show (Icc 3 P).filter (fun p => Nat.Prime p ∧ p ∣ k) = A.filter (fun p => p ∣ k) by
        ext p; simp [A, and_assoc]]
      rw [show (∏ p ∈ A.filter (fun p => p ∣ k), M p) =
        ∏ p ∈ A, (if p ∣ k then M p else 1) from prod_filter (fun p => p ∣ k) M,
        mul_assoc, ← prod_mul_distrib]
      exact congrArg (fun z : ℝ => 2 * z) (prod_congr rfl hterm)
    _ = ∏ p ∈ (primorial P).primeFactors, (1 + W p) := by
      rw [primeFactors_primorial, hset, prod_insert (by simp [A])]
      congr 1
      norm_num [W, BinaryRamanujanEuler.W, Nat.prime_two, hk]
    _ = ∏ p ∈ (primorial P).primeFactors, (1 + F p) := by
      refine prod_congr rfl fun p hp => ?_
      have hp' := Nat.prime_of_mem_primeFactors hp
      simp [F, ArithmeticFunction.prodPrimeFactors_apply hp'.ne_zero, hp'.primeFactors]
    _ = ∑ d ∈ (primorial P).divisors, F d := hF
    _ = _ := by
      refine sum_congr rfl fun d hd => ?_
      have hds := (squarefree_primorial P).squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)
      rw [BinaryRamanujanEuler.factor k hds]
      exact ArithmeticFunction.prodPrimeFactors_apply hds.ne_zero

private theorem singular_eq_coefficient_sum (P k : ℕ) (hP : 3 ≤ P) (hk : 2 ∣ k) :
    (singular P k : ℂ) = ∑ q ∈ (primorial P).divisors, coefficient q k := by
  rw [singular_divisor_sum P k hP hk, Complex.ofReal_sum]
  exact sum_congr rfl fun q hq => (coefficient_eq q k (Nat.pos_of_mem_divisors hq)).symm

private theorem split_prefix (P Q k : ℕ) (hP : 3 ≤ P) (hQ : 0 < Q) (hk : 2 ∣ k) :
    ‖ramSeries Q k - (singular P k : ℂ)‖ ≤
      2 * (((min P Q : ℕ) : ℝ) ^ (-(1 / 16) : ℝ)) *
        (∑ q ∈ Icc 1 (max Q (primorial P)), (q : ℝ) ^ (1 / 16 : ℝ) * ‖coefficient q k‖) := by
  classical
  let L := min P Q
  let U := (Icc 1 L).filter Squarefree
  let S := Icc 1 Q
  let V := (primorial P).divisors
  let T := max Q (primorial P)
  have hUS : U ⊆ S := by
    intro q hq
    obtain ⟨h1, hL⟩ := mem_Icc.mp (mem_filter.mp hq).1
    exact mem_Icc.mpr ⟨h1, hL.trans (min_le_right _ _)⟩
  have hUV : U ⊆ V := by
    intro q hq
    obtain ⟨hql, hsf⟩ := mem_filter.mp hq
    exact Nat.mem_divisors.mpr ⟨hsf.dvd_primorial.trans
      (primorial_dvd_primorial ((mem_Icc.mp hql).2.trans (min_le_left _ _))),
      primorial_ne_zero _⟩
  have hSV (s : Finset ℕ) (ht : s ⊆ Icc 1 T) (hspos : ∀ q ∈ s, 0 < q) :
      ‖∑ q ∈ s \ U, coefficient q k‖ ≤ ((L : ℝ) ^ (-(1 / 16) : ℝ)) *
        (∑ q ∈ Icc 1 T, (q : ℝ) ^ (1 / 16 : ℝ) * ‖coefficient q k‖) := by
    refine (norm_sum_le ..).trans ?_
    rw [mul_sum]
    refine (sum_le_sum fun q hq => ?_).trans
      (sum_le_sum_of_subset_of_nonneg ((sdiff_subset : s \ U ⊆ s).trans ht)
        fun _ _ _ => by positivity)
    have hqs : q ∈ s := (mem_sdiff.mp hq).1
    have hqpos : 0 < q := hspos q hqs
    by_cases hqL : L ≤ q
    · have hqLR : (L : ℝ) ≤ q := by exact_mod_cast hqL
      have hLR : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by dsimp [L]; omega)
      have hp : (1 : ℝ) ≤ (L : ℝ) ^ (-(1 / 16) : ℝ) * (q : ℝ) ^ (1 / 16 : ℝ) := by
        rw [Real.rpow_neg hLR.le, inv_mul_eq_div, le_div_iff₀ (Real.rpow_pos_of_pos hLR _), one_mul]
        exact Real.rpow_le_rpow hLR.le hqLR (by norm_num)
      rw [← mul_assoc]
      exact le_mul_of_one_le_left (norm_nonneg _) hp
    · have hns : ¬Squarefree q := by
        intro hsf
        exact (mem_sdiff.mp hq).2 (mem_filter.mpr ⟨mem_Icc.mpr ⟨hqpos, by omega⟩, hsf⟩)
      rw [coefficient_eq q k hqpos]
      simp [BinaryRamanujanEuler.a, hns]
  have hST : S ⊆ Icc 1 T := by
    intro q hq
    obtain ⟨h1, h2⟩ := mem_Icc.mp hq
    exact mem_Icc.mpr ⟨h1, h2.trans (le_max_left _ _)⟩
  have hVT : V ⊆ Icc 1 T := by
    intro q hq
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hq, (Nat.le_of_dvd (primorial_pos P) (Nat.dvd_of_mem_divisors hq)).trans (le_max_right _ _)⟩
  rw [ramSeries, singular_eq_coefficient_sum P k hP hk]
  change ‖(∑ q ∈ S, coefficient q k) - (∑ q ∈ V, coefficient q k)‖ ≤ _
  rw [← sum_sdiff hUS, ← sum_sdiff hUV]
  have hsub :
      ((∑ q ∈ S \ U, coefficient q k) + ∑ q ∈ U, coefficient q k) -
        ((∑ q ∈ V \ U, coefficient q k) + ∑ q ∈ U, coefficient q k) =
      (∑ q ∈ S \ U, coefficient q k) - ∑ q ∈ V \ U, coefficient q k := by ring
  rw [hsub]
  calc
    _ ≤ ‖∑ q ∈ S \ U, coefficient q k‖ + ‖∑ q ∈ V \ U, coefficient q k‖ := norm_sub_le _ _
    _ ≤ _ := by
      have h1 := hSV S hST fun q hq => (mem_Icc.mp hq).1
      have h2 := hSV V hVT fun q hq => Nat.pos_of_mem_divisors hq
      change _ ≤ 2 * (L : ℝ) ^ (-(1 / 16) : ℝ) *
        ∑ q ∈ Icc 1 T, (q : ℝ) ^ (1 / 16 : ℝ) * ‖coefficient q k‖
      linarith only [h1, h2]

theorem comparison_window :
    ∃ C : ℝ, 0 < C ∧ ∀ X H P Q : ℕ, 1 ≤ X → H ≤ X → (X : ℝ) ^ (1 / 3 : ℝ) ≤ H →
      3 ≤ P → 1 ≤ Q →
      (∑ k ∈ (Ioc X (X + H)).filter (fun k => 2 ∣ k),
        ‖ramSeries Q k - (singular P k : ℂ)‖ ^ 2) ≤ C * H * ((min P Q : ℕ) : ℝ) ^ (-(1 / 8) : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := weighted_window_bound
  refine ⟨4 * C, by positivity, ?_⟩
  intro X H P Q hX hHX hroot hP hQ
  let T := max Q (primorial P)
  let L := min P Q
  let M := fun k => ∑ q ∈ Icc 1 T, (q : ℝ) ^ (1 / 16 : ℝ) * ‖coefficient q k‖
  let W := 2 * (L : ℝ) ^ (-(1 / 16) : ℝ)
  have hW : 0 ≤ W := by positivity
  calc
    _ ≤ ∑ k ∈ (Ioc X (X + H)).filter (fun k => 2 ∣ k), W ^ 2 * (M k) ^ 2 := by
      refine sum_le_sum fun k hk => ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (split_prefix P Q k hP hQ (mem_filter.mp hk).2) 2
    _ ≤ ∑ k ∈ Ioc X (X + H), W ^ 2 * (M k) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ ≤ W ^ 2 * (C * H) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hbound X H T hX hHX hroot) (sq_nonneg _)
    _ = _ := by
      dsimp [W, L]
      rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg (min P Q))]
      norm_num
      ring

theorem log_comparison_window (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (B B₀ : ℝ) (X H : ℕ), 8 * A ≤ B → 8 * A ≤ B₀ → 4 ≤ X →
      H ≤ X → (X : ℝ) ^ (1 / 3 : ℝ) ≤ H →
      let P := max 3 (Nat.floor ((Real.log (X : ℝ)) ^ B))
      let Q := Nat.floor ((Real.log ((2 * X : ℕ) : ℝ)) ^ B₀)
      (∑ k ∈ (Ioc X (X + H)).filter (fun k => 2 ∣ k),
        ‖ramSeries Q k - (singular P k : ℂ)‖ ^ 2) ≤ C * H * (Real.log (X : ℝ)) ^ (-A) := by
  obtain ⟨C, hC, hbound⟩ := comparison_window
  refine ⟨2 * C, by positivity, ?_⟩
  intro B B₀ X H hB hB₀ hX hHX hroot P Q
  let l := Real.log (X : ℝ)
  let m := Real.log ((2 * X : ℕ) : ℝ)
  have hx : (4 : ℝ) ≤ X := by exact_mod_cast hX
  have hl1 : 1 ≤ l := by
    dsimp [l]
    have he : Real.exp 1 ≤ X := by linarith [Real.exp_one_lt_d9]
    simpa using Real.log_le_log (Real.exp_pos 1) he
  have hl : 0 < l := by linarith
  have hlm : l ≤ m := by
    dsimp [l, m]
    exact Real.log_le_log (by positivity) (by push_cast; linarith)
  have hb : l ^ (8 * A) ≤ l ^ B := Real.rpow_le_rpow_of_exponent_le hl1 hB
  have hb₀ : l ^ (8 * A) ≤ m ^ B₀ :=
    (Real.rpow_le_rpow_of_exponent_le hl1 hB₀).trans (Real.rpow_le_rpow hl.le hlm (by linarith))
  have hlpow : 1 ≤ l ^ (8 * A) := Real.one_le_rpow hl1 (by positivity)
  have hfloor (x : ℝ) (hx₁ : l ^ (8 * A) ≤ x) :
      l ^ (8 * A) / 2 ≤ (Nat.floor x : ℝ) :=
    (div_le_div_of_nonneg_right hx₁ (by norm_num)).trans (Nat.div_two_lt_floor (hlpow.trans hx₁)).le
  have hP : l ^ (8 * A) / 2 ≤ (P : ℝ) :=
    (hfloor _ hb).trans (by exact_mod_cast le_max_right 3 (Nat.floor (l ^ B)))
  have hQ : l ^ (8 * A) / 2 ≤ (Q : ℝ) := hfloor _ hb₀
  have hQ₁ : 1 ≤ Q := (Nat.one_le_floor_iff _).mpr (hlpow.trans hb₀)
  have hmin : l ^ (8 * A) / 2 ≤ ((min P Q : ℕ) : ℝ) := by
    simpa only [Nat.cast_min] using le_min hP hQ
  have hpow : ((min P Q : ℕ) : ℝ) ^ (-(1 / 8) : ℝ) ≤ 2 * l ^ (-A) := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) hmin (by norm_num)).trans ?_
    rw [Real.div_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul hl.le,
      show (8 * A) * (-(1 / 8) : ℝ) = -A by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      div_inv_eq_mul]
    have h2 : (2 : ℝ) ^ (1 / 8 : ℝ) ≤ 2 := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 8 : ℝ) ≤ 1)
    exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (mul_comm ..)
  calc
    _ ≤ C * H * ((min P Q : ℕ) : ℝ) ^ (-(1 / 8) : ℝ) :=
      hbound X H P Q (by omega) hHX hroot (le_max_left ..) hQ₁
    _ ≤ C * H * (2 * l ^ (-A)) := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by ring

end

end PerelliPintzArithmetic
