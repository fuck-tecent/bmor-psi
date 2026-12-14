import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.BasicSetup
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.CongruenceDensity
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.MainTermAsymptotic

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators

/-!
# Type I Congruence Distribution for Friedlander-Iwaniec (1998)

Establishes the exact individual congruence count error bound
`|fiCongCount x d - fiLocalDensity d * fiMainScale x|` for all odd squarefree `d >= 1`
and `x >= 4`, together with the summed Level-of-Distribution bound up to `D <= x^(1/2 - eps)`.
-/

/-- Divisor sum identity `sum_{e | d} mu(e) / e = phi(d) / d` for squarefree `d >= 1`. -/
lemma sum_moebius_div_eq_totient_div {d : ℕ} (hd : Squarefree d) :
    (∑ e ∈ d.divisors, (ArithmeticFunction.moebius e : ℝ) / (e : ℝ)) =
      (Nat.totient d : ℝ) / (d : ℝ) := by
  have hd0 : d ≠ 0 := hd.ne_zero
  have hprod :
      (∑ e ∈ d.divisors, (ArithmeticFunction.moebius e : ℝ) / (e : ℝ)) =
        ∏ p ∈ d.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) := by
    revert hd hd0
    induction d using Nat.strong_induction_on with
    | ind n ih =>
      intro hn hn0
      by_cases hn1 : n = 1
      · subst hn1; simp
      have hp : (Nat.minFac n).Prime := Nat.minFac_prime hn1
      set p : ℕ := Nat.minFac n
      rcases Nat.minFac_dvd n with ⟨m, hm_eq⟩
      have hm0 : m ≠ 0 := fun hm => hn0 (by rw [hm_eq, hm, mul_zero])
      have hcop : Nat.Coprime p m := by
        rw [hp.coprime_iff_not_dvd]
        intro hpm
        have hp2 : p * p ∣ n := by rw [hm_eq]; exact mul_dvd_mul_left p hpm
        exact hp.not_isUnit (hn p hp2)
      have hsq_m : Squarefree m := by rw [hm_eq] at hn; exact hn.of_mul_right
      have hm_lt : m < n := by
        rw [hm_eq]
        exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm0) hp.one_lt
      have hdiv_mul : (p * m).divisors =
          (p.divisors ×ˢ m.divisors).image (fun ab => ab.1 * ab.2) := by
        ext k
        simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product]
        constructor
        · rintro ⟨hk, hpm0⟩
          have h1 : Nat.gcd k p ∣ p := Nat.gcd_dvd_right k p
          have h2 : k / Nat.gcd k p ∣ m := by
            have hcop_g : Nat.Coprime (k / Nat.gcd k p) (p / Nat.gcd k p) :=
              Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right k hp.pos)
            have hdvd1 : (k / Nat.gcd k p) * Nat.gcd k p = k :=
              Nat.div_mul_cancel (Nat.gcd_dvd_left k p)
            have hdvd2 : (p / Nat.gcd k p) * Nat.gcd k p = p :=
              Nat.div_mul_cancel h1
            have hprod_dvd : (k / Nat.gcd k p) * Nat.gcd k p ∣ ((p / Nat.gcd k p) * m) * Nat.gcd k p := by
              rw [hdvd1, mul_assoc, mul_comm m, ← mul_assoc, hdvd2]
              exact hk
            have hcancel : k / Nat.gcd k p ∣ (p / Nat.gcd k p) * m :=
              (mul_dvd_mul_iff_right (Nat.ne_of_gt (Nat.gcd_pos_of_pos_right k hp.pos))).mp hprod_dvd
            exact hcop_g.dvd_of_dvd_mul_left hcancel
          refine ⟨(Nat.gcd k p, k / Nat.gcd k p), ⟨⟨h1, hp.ne_zero⟩, ⟨h2, hm0⟩⟩, ?_⟩
          exact Nat.mul_div_cancel' (Nat.gcd_dvd_left k p)
        · rintro ⟨⟨a, b⟩, ⟨⟨ha, _⟩, ⟨hb, _⟩⟩, rfl⟩
          exact ⟨mul_dvd_mul ha hb, mul_ne_zero hp.ne_zero hm0⟩
      have hinj : Set.InjOn (fun ab : ℕ × ℕ => ab.1 * ab.2) (p.divisors ×ˢ m.divisors : Finset (ℕ × ℕ)) := by
        intro x hx y hy hxy
        dsimp only at hxy
        simp only [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors] at hx hy
        have hx1 : x.1 ∣ y.1 := (hcop.coprime_dvd_left hx.1.1 |>.coprime_dvd_right hy.2.1).dvd_of_dvd_mul_right
          ⟨x.2, hxy.symm⟩
        have hy1 : y.1 ∣ x.1 := (hcop.coprime_dvd_left hy.1.1 |>.coprime_dvd_right hx.2.1).dvd_of_dvd_mul_right
          ⟨y.2, hxy⟩
        have h1eq : x.1 = y.1 := Nat.dvd_antisymm hx1 hy1
        have hx1_pos : 0 < x.1 := Nat.pos_of_dvd_of_pos hx.1.1 hp.pos
        have h2eq : x.2 = y.2 := Nat.eq_of_mul_eq_mul_left hx1_pos (by rw [← h1eq] at hxy; exact hxy)
        exact Prod.ext h1eq h2eq
      rw [hm_eq, hdiv_mul, Finset.sum_image hinj, Finset.sum_product]
      have hterm : ∀ a ∈ p.divisors, ∀ b ∈ m.divisors,
          (ArithmeticFunction.moebius (a * b) : ℝ) / ((a * b : ℕ) : ℝ) =
            ((ArithmeticFunction.moebius a : ℝ) / (a : ℝ)) *
            ((ArithmeticFunction.moebius b : ℝ) / (b : ℝ)) := by
        intro a ha b hb
        have hcop_ab : Nat.Coprime a b :=
          hcop.coprime_dvd_left (Nat.mem_divisors.mp ha).1 |>.coprime_dvd_right (Nat.mem_divisors.mp hb).1
        rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_ab]
        push_cast
        ring
      have hsplit :
          (∑ a ∈ p.divisors, ∑ b ∈ m.divisors,
            (ArithmeticFunction.moebius (a * b) : ℝ) / ((a * b : ℕ) : ℝ)) =
          (∑ a ∈ p.divisors, (ArithmeticFunction.moebius a : ℝ) / (a : ℝ)) *
          (∑ b ∈ m.divisors, (ArithmeticFunction.moebius b : ℝ) / (b : ℝ)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro a ha
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro b hb
        exact hterm a ha b hb
      rw [hsplit, ih m hm_lt hsq_m hm0]
      have hp_sum : (∑ a ∈ p.divisors, (ArithmeticFunction.moebius a : ℝ) / (a : ℝ)) =
          1 - (1 : ℝ) / (p : ℝ) := by
        rw [hp.divisors, Finset.sum_pair hp.ne_one.symm]
        rw [ArithmeticFunction.moebius_apply_one, ArithmeticFunction.moebius_apply_prime hp]
        push_cast
        ring
      rw [hp_sum]
      have hpf : (p * m).primeFactors = insert p m.primeFactors := by
        rw [hcop.primeFactors_mul, hp.primeFactors, Finset.singleton_union]
      have hp_not : p ∉ m.primeFactors := by
        intro hmem
        exact (hp.coprime_iff_not_dvd.mp hcop) (Nat.dvd_of_mem_primeFactors hmem)
      rw [hpf, Finset.prod_insert hp_not]
  rw [hprod]
  have hprod_d : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
    have hnat : d = ∏ p ∈ d.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hd).symm
    conv_lhs => rw [hnat]
    rw [Nat.cast_prod]
  have hphi_d : (Nat.totient d : ℝ) = ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) := by
    have hnat : Nat.totient d = ∏ p ∈ d.primeFactors, (p - 1) := by
      rw [Nat.totient_eq_div_primeFactors_mul]
      have hsq : d = ∏ p ∈ d.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hd).symm
      rw [← hsq, Nat.div_self (Nat.pos_of_ne_zero hd0), one_mul]
    rw [hnat, Nat.cast_prod]
    refine Finset.prod_congr rfl ?_
    intro p hp
    exact Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le
  rw [hphi_d, hprod_d, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl ?_
  intro p hp
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
  field_simp [hp0]

/-- Divisor sum identity `sum_{e | d} mu(e) / e^2 = prod_{p | d} (1 - 1 / p^2)` for squarefree `d`. -/
lemma sum_moebius_div_sq_eq_prod {d : ℕ} (hd : Squarefree d) :
    (∑ e ∈ d.divisors, (ArithmeticFunction.moebius e : ℝ) / (e : ℝ) ^ 2) =
      ∏ p ∈ d.primeFactors, (1 - (1 : ℝ) / (p : ℝ) ^ 2) := by
  have hd0 : d ≠ 0 := hd.ne_zero
  revert hd hd0
  induction d using Nat.strong_induction_on with
  | ind n ih =>
    intro hn hn0
    by_cases hn1 : n = 1
    · subst hn1; simp
    have hp : (Nat.minFac n).Prime := Nat.minFac_prime hn1
    set p : ℕ := Nat.minFac n
    rcases Nat.minFac_dvd n with ⟨m, hm_eq⟩
    have hm0 : m ≠ 0 := fun hm => hn0 (by rw [hm_eq, hm, mul_zero])
    have hcop : Nat.Coprime p m := by
      rw [hp.coprime_iff_not_dvd]
      intro hpm
      have hp2 : p * p ∣ n := by rw [hm_eq]; exact mul_dvd_mul_left p hpm
      exact hp.not_isUnit (hn p hp2)
    have hsq_m : Squarefree m := by rw [hm_eq] at hn; exact hn.of_mul_right
    have hm_lt : m < n := by
      rw [hm_eq]
      exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm0) hp.one_lt
    have hdiv_mul : (p * m).divisors =
        (p.divisors ×ˢ m.divisors).image (fun ab => ab.1 * ab.2) := by
      ext k
      simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product]
      constructor
      · rintro ⟨hk, _⟩
        have h1 : Nat.gcd k p ∣ p := Nat.gcd_dvd_right k p
        have h2 : k / Nat.gcd k p ∣ m := by
          have hcop_g : Nat.Coprime (k / Nat.gcd k p) (p / Nat.gcd k p) :=
            Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right k hp.pos)
          have hdvd1 : (k / Nat.gcd k p) * Nat.gcd k p = k :=
            Nat.div_mul_cancel (Nat.gcd_dvd_left k p)
          have hdvd2 : (p / Nat.gcd k p) * Nat.gcd k p = p :=
            Nat.div_mul_cancel h1
          have hprod_dvd : (k / Nat.gcd k p) * Nat.gcd k p ∣ ((p / Nat.gcd k p) * m) * Nat.gcd k p := by
            rw [hdvd1, mul_assoc, mul_comm m, ← mul_assoc, hdvd2]
            exact hk
          have hcancel : k / Nat.gcd k p ∣ (p / Nat.gcd k p) * m :=
            (mul_dvd_mul_iff_right (Nat.ne_of_gt (Nat.gcd_pos_of_pos_right k hp.pos))).mp hprod_dvd
          exact hcop_g.dvd_of_dvd_mul_left hcancel
        refine ⟨(Nat.gcd k p, k / Nat.gcd k p), ⟨⟨h1, hp.ne_zero⟩, ⟨h2, hm0⟩⟩, ?_⟩
        exact Nat.mul_div_cancel' (Nat.gcd_dvd_left k p)
      · rintro ⟨⟨a, b⟩, ⟨⟨ha, _⟩, ⟨hb, _⟩⟩, rfl⟩
        exact ⟨mul_dvd_mul ha hb, mul_ne_zero hp.ne_zero hm0⟩
    have hinj : Set.InjOn (fun ab : ℕ × ℕ => ab.1 * ab.2) (p.divisors ×ˢ m.divisors : Finset (ℕ × ℕ)) := by
      intro x hx y hy hxy
      dsimp only at hxy
      simp only [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors] at hx hy
      have hx1 : x.1 ∣ y.1 := (hcop.coprime_dvd_left hx.1.1 |>.coprime_dvd_right hy.2.1).dvd_of_dvd_mul_right
        ⟨x.2, hxy.symm⟩
      have hy1 : y.1 ∣ x.1 := (hcop.coprime_dvd_left hy.1.1 |>.coprime_dvd_right hx.2.1).dvd_of_dvd_mul_right
        ⟨y.2, hxy⟩
      have h1eq : x.1 = y.1 := Nat.dvd_antisymm hx1 hy1
      have hx1_pos : 0 < x.1 := Nat.pos_of_dvd_of_pos hx.1.1 hp.pos
      have h2eq : x.2 = y.2 := Nat.eq_of_mul_eq_mul_left hx1_pos (by rw [← h1eq] at hxy; exact hxy)
      exact Prod.ext h1eq h2eq
    rw [hm_eq, hdiv_mul, Finset.sum_image hinj, Finset.sum_product]
    have hsplit :
        (∑ a ∈ p.divisors, ∑ b ∈ m.divisors,
          (ArithmeticFunction.moebius (a * b) : ℝ) / ((a * b : ℕ) : ℝ) ^ 2) =
        (∑ a ∈ p.divisors, (ArithmeticFunction.moebius a : ℝ) / (a : ℝ) ^ 2) *
        (∑ b ∈ m.divisors, (ArithmeticFunction.moebius b : ℝ) / (b : ℝ) ^ 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro a ha
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro b hb
      have hcop_ab : Nat.Coprime a b :=
        hcop.coprime_dvd_left (Nat.mem_divisors.mp ha).1 |>.coprime_dvd_right (Nat.mem_divisors.mp hb).1
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_ab]
      push_cast
      ring
    rw [hsplit, ih m hm_lt hsq_m hm0]
    have hp_sum : (∑ a ∈ p.divisors, (ArithmeticFunction.moebius a : ℝ) / (a : ℝ) ^ 2) =
        1 - (1 : ℝ) / (p : ℝ) ^ 2 := by
      rw [hp.divisors, Finset.sum_pair hp.ne_one.symm]
      rw [ArithmeticFunction.moebius_apply_one, ArithmeticFunction.moebius_apply_prime hp]
      push_cast
      ring
    rw [hp_sum]
    have hpf : (p * m).primeFactors = insert p m.primeFactors := by
      rw [hcop.primeFactors_mul, hp.primeFactors, Finset.singleton_union]
    have hp_not : p ∉ m.primeFactors := by
      intro hmem
      exact (hp.coprime_iff_not_dvd.mp hcop) (Nat.dvd_of_mem_primeFactors hmem)
    rw [hpf, Finset.prod_insert hp_not]

/-! ### Odd coprime reciprocal square sum and Mobius inverse -/

lemma hasSum_odd_coprime_one_div_sq {d : ℕ} (hd : Squarefree d) (hodd : Odd d) :
    HasSum (fun m : ℕ => if Odd m ∧ Nat.Coprime m d then (1 : ℝ) / (m : ℝ) ^ 2 else 0)
      ((Real.pi ^ 2 / 8) * ∏ p ∈ d.primeFactors, (1 - (1 : ℝ) / (p : ℝ) ^ 2)) := by
  have hterm : ∀ e ∈ d.divisors,
      HasSum (fun m : ℕ => if Odd m ∧ e ∣ m then (ArithmeticFunction.moebius e : ℝ) / (m : ℝ) ^ 2 else 0)
        (((ArithmeticFunction.moebius e : ℝ) / (e : ℝ) ^ 2) * (Real.pi ^ 2 / 8)) := by
    intro e he
    have hed : e ∣ d := (Nat.mem_divisors.mp he).1
    have he_pos : 0 < e := Nat.pos_of_dvd_of_pos hed (Nat.pos_of_ne_zero hd.ne_zero)
    have he_odd : Odd e := by
      rcases hed with ⟨t, ht⟩
      exact (Nat.odd_mul.mp (by rwa [← ht])).1
    have hinj : Function.Injective (fun n : ℕ => e * n) := fun a b h => by
      dsimp only at h
      exact Nat.eq_of_mul_eq_mul_left he_pos h
    rw [← hinj.hasSum_iff
      (f := fun m : ℕ => if Odd m ∧ e ∣ m then (ArithmeticFunction.moebius e : ℝ) / (m : ℝ) ^ 2 else 0)
      (by
        intro m hm
        have hnot : ¬ (Odd m ∧ e ∣ m) := by
          rintro ⟨_, ⟨n, rfl⟩⟩
          exact hm ⟨n, rfl⟩
        simp [hnot])]
    have hmul := hasSum_odd_one_div_sq.mul_left ((ArithmeticFunction.moebius e : ℝ) / (e : ℝ) ^ 2)
    convert hmul using 1
    ext n
    by_cases hn : Odd n
    · have hodd_en : Odd (e * n) := he_odd.mul hn
      have hdvd_en : e ∣ e * n := dvd_mul_right e n
      simp only [Function.comp_apply, hn, hodd_en, hdvd_en, and_self, ↓reduceIte]
      push_cast
      ring
    · have hnot_en : ¬ Odd (e * n) := fun h => hn (Nat.odd_mul.mp h).2
      simp only [Function.comp_apply, hn, hnot_en, false_and, ↓reduceIte, mul_zero]
  have hsum := hasSum_sum hterm
  rw [← Finset.sum_mul, sum_moebius_div_sq_eq_prod hd, mul_comm] at hsum
  convert hsum using 1
  ext m
  by_cases hm : Odd m
  · have hfilt :
        (∑ e ∈ d.divisors, if Odd m ∧ e ∣ m then (ArithmeticFunction.moebius e : ℝ) / (m : ℝ) ^ 2 else 0) =
          ((∑ e ∈ (Nat.gcd m d).divisors, (ArithmeticFunction.moebius e : ℝ)) / (m : ℝ) ^ 2) := by
      have hset : d.divisors.filter (fun e => e ∣ m) = (Nat.gcd m d).divisors := by
        ext e
        simp only [Finset.mem_filter, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨hed, hd0⟩, hem⟩
          exact ⟨Nat.dvd_gcd hem hed, Nat.ne_of_gt (Nat.gcd_pos_of_pos_right m (Nat.pos_of_ne_zero hd0))⟩
        · rintro ⟨heg, _⟩
          exact ⟨⟨dvd_trans heg (Nat.gcd_dvd_right m d), hd.ne_zero⟩,
            dvd_trans heg (Nat.gcd_dvd_left m d)⟩
      calc
        (∑ e ∈ d.divisors, if Odd m ∧ e ∣ m then (ArithmeticFunction.moebius e : ℝ) / (m : ℝ) ^ 2 else 0)
            = ∑ e ∈ d.divisors, if e ∣ m then (ArithmeticFunction.moebius e : ℝ) / (m : ℝ) ^ 2 else 0 := by
              refine Finset.sum_congr rfl ?_
              intro e _
              simp [hm]
        _ = ∑ e ∈ d.divisors.filter (fun e => e ∣ m), (ArithmeticFunction.moebius e : ℝ) / (m : ℝ) ^ 2 := by
              rw [Finset.sum_filter]
        _ = ∑ e ∈ (Nat.gcd m d).divisors, (ArithmeticFunction.moebius e : ℝ) / (m : ℝ) ^ 2 := by
              rw [hset]
        _ = (∑ e ∈ (Nat.gcd m d).divisors, (ArithmeticFunction.moebius e : ℝ)) / (m : ℝ) ^ 2 := by
              rw [Finset.sum_div]
    rw [hfilt, sum_moebius_divisors_real (Nat.gcd m d)]
    by_cases hcop : Nat.Coprime m d
    · simp [hm, hcop]
    · simp [hm, hcop]
  · simp [hm]

lemma summable_odd_coprime_moebius_div_sq (d : ℕ) :
    Summable (fun k : ℕ => if Odd k ∧ Nat.Coprime k d then
      (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2 else 0) := by
  refine Summable.of_norm_bounded summable_one_div_sq ?_
  intro k
  split_ifs
  · rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (k : ℝ))]
    exact div_le_div_of_nonneg_right (abs_moebius_le_one k) (sq_nonneg _)
  · simp

theorem hasSum_odd_coprime_moebius_div_sq {d : ℕ} (hd : Squarefree d) (hodd : Odd d) :
    HasSum (fun k : ℕ => if Odd k ∧ Nat.Coprime k d then
      (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2 else 0)
      ((8 / Real.pi ^ 2) * ∏ p ∈ d.primeFactors, (1 - (1 : ℝ) / (p : ℝ) ^ 2)⁻¹) := by
  let f : ℕ → ℝ := fun k => if Odd k ∧ Nat.Coprime k d then
    (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2 else 0
  let g : ℕ → ℝ := fun m => if Odd m ∧ Nat.Coprime m d then (1 : ℝ) / (m : ℝ) ^ 2 else 0
  have hf_sum : Summable f := summable_odd_coprime_moebius_div_sq d
  have hg_has : HasSum g ((Real.pi ^ 2 / 8) * ∏ p ∈ d.primeFactors, (1 - (1 : ℝ) / (p : ℝ) ^ 2)) :=
    hasSum_odd_coprime_one_div_sq hd hodd
  have hprod_tendsto :
      Filter.Tendsto
        (fun N : ℕ => (∑ k ∈ Finset.range (N + 1), f k) * (∑ m ∈ Finset.range (N + 1), g m))
        Filter.atTop
        (nhds ((∑' k, f k) * ((Real.pi ^ 2 / 8) * ∏ p ∈ d.primeFactors, (1 - (1 : ℝ) / (p : ℝ) ^ 2)))) := by
    have h1 := (hf_sum.hasSum.tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1)
    have h2 := (hg_has.tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1)
    exact h1.mul h2
  have hprod_one :
      Filter.Tendsto
        (fun N : ℕ => (∑ k ∈ Finset.range (N + 1), f k) * (∑ m ∈ Finset.range (N + 1), g m))
        Filter.atTop (nhds 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (8 * (Real.pi ^ 2 / 6) / ε + 1)
    have hM1 : 1 ≤ M := by
      have : (1 : ℝ) < (M : ℝ) := by
        have hpos : (0 : ℝ) < 8 * (Real.pi ^ 2 / 6) / ε := by positivity
        linarith
      exact_mod_cast le_of_lt this
    refine ⟨M ^ 2 + 1, fun N hN => ?_⟩
    rw [Real.dist_eq]
    have hN1 : 1 ≤ N := by nlinarith
    have hf0 : f 0 = 0 := by simp [f]
    have hg0 : g 0 = 0 := by simp [g]
    have hsum_f : ∑ k ∈ Finset.range (N + 1), f k = ∑ k ∈ Finset.Icc 1 N, f k := by
      have hr : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
        ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hr, Finset.sum_insert (by simp), hf0, zero_add]
    have hsum_g : ∑ m ∈ Finset.range (N + 1), g m = ∑ m ∈ Finset.Icc 1 N, g m := by
      have hr : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
        ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hr, Finset.sum_insert (by simp), hg0, zero_add]
    rw [hsum_f, hsum_g]
    have hexpand :
        (∑ k ∈ Finset.Icc 1 N, f k) * (∑ m ∈ Finset.Icc 1 N, g m) =
          ∑ p ∈ (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N), f p.1 * g p.2 := by
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro k _
      rw [Finset.mul_sum]
    rw [hexpand]
    set S := (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)
    rw [← Finset.sum_filter_add_sum_filter_not S (fun p => p.1 * p.2 ≤ N)]
    have hmain : (∑ p ∈ S.filter (fun p => p.1 * p.2 ≤ N), f p.1 * g p.2) = 1 := by
      have hgroup :
          ∑ p ∈ S.filter (fun p => p.1 * p.2 ≤ N), f p.1 * g p.2 =
            ∑ n ∈ Finset.Icc 1 N,
              ∑ p ∈ (S.filter (fun p => p.1 * p.2 ≤ N)).filter (fun p => p.1 * p.2 = n),
                f p.1 * g p.2 := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 * p.2)
          (t := Finset.Icc 1 N)]
        intro p hp
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
        exact ⟨Nat.mul_pos hp.1.1.1 hp.1.2.1, hp.2⟩
      rw [hgroup]
      have hterm : ∀ n ∈ Finset.Icc 1 N,
          (∑ p ∈ (S.filter (fun p => p.1 * p.2 ≤ N)).filter (fun p => p.1 * p.2 = n),
            f p.1 * g p.2) = if n = 1 then 1 else 0 := by
        intro n hn
        rw [Finset.mem_Icc] at hn
        by_cases hcond : Odd n ∧ Nat.Coprime n d
        · have hbij :
              ∑ p ∈ (S.filter (fun p => p.1 * p.2 ≤ N)).filter (fun p => p.1 * p.2 = n),
                f p.1 * g p.2 =
                ∑ k ∈ n.divisors, (ArithmeticFunction.moebius k : ℝ) / (n : ℝ) ^ 2 := by
            refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
            · intro p hp
              simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
              exact Nat.mem_divisors.mpr ⟨⟨p.2, hp.2.symm⟩, by omega⟩
            · intro p₁ h1 p₂ h2 heq
              simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h1 h2
              have h2eq : p₁.2 = p₂.2 := by
                have hm : p₁.1 * p₁.2 = p₁.1 * p₂.2 := by rw [h1.2, ← h2.2, heq]
                exact Nat.eq_of_mul_eq_mul_left h1.1.1.1.1 hm
              exact Prod.ext heq h2eq
            · intro k hk
              have hkn : k ∣ n := (Nat.mem_divisors.mp hk).1
              rcases hkn with ⟨m, hm⟩
              have hk1 : 1 ≤ k := Nat.pos_of_dvd_of_pos ⟨m, hm⟩ hn.1
              have hm1 : 1 ≤ m := by
                by_contra h
                have : m = 0 := by omega
                rw [this, mul_zero] at hm
                omega
              have hkN : k ≤ N := le_trans (Nat.le_of_dvd hn.1 ⟨m, hm⟩) hn.2
              have hmN : m ≤ N := le_trans (Nat.le_of_dvd hn.1 ⟨k, by rw [mul_comm]; exact hm⟩) hn.2
              refine ⟨(k, m), ?_, rfl⟩
              simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
              exact ⟨⟨⟨⟨hk1, hkN⟩, ⟨hm1, hmN⟩⟩, by rw [← hm]; exact hn.2⟩, hm.symm⟩
            · intro p hp
              simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
              have hodd_p : Odd p.1 ∧ Odd p.2 := Nat.odd_mul.mp (by rw [hp.2]; exact hcond.1)
              have hcop_p : Nat.Coprime p.1 d ∧ Nat.Coprime p.2 d :=
                Nat.coprime_mul_iff_left.mp (by rw [hp.2]; exact hcond.2)
              have hc1 : Odd p.1 ∧ Nat.Coprime p.1 d := ⟨hodd_p.1, hcop_p.1⟩
              have hc2 : Odd p.2 ∧ Nat.Coprime p.2 d := ⟨hodd_p.2, hcop_p.2⟩
              have hf1 : f p.1 = (ArithmeticFunction.moebius p.1 : ℝ) / (p.1 : ℝ) ^ 2 := by simp [f, hc1]
              have hg2 : g p.2 = (1 : ℝ) / (p.2 : ℝ) ^ 2 := by simp [g, hc2]
              rw [hf1, hg2]
              have hcast : ((p.1 : ℝ) * (p.2 : ℝ)) = (n : ℝ) := by exact_mod_cast hp.2
              rw [div_mul_div_comm, mul_one, ← mul_pow, hcast]
          rw [hbij, ← Finset.sum_div, sum_moebius_divisors_real n]
          split_ifs with h1
          · subst h1; norm_num
          · simp
        · have hne1 : n ≠ 1 := fun h1 => hcond (by rw [h1]; exact ⟨odd_one, Nat.coprime_one_left d⟩)
          simp only [hne1, ↓reduceIte]
          refine Finset.sum_eq_zero ?_
          intro p hp
          simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
          have hnot : ¬ ((Odd p.1 ∧ Nat.Coprime p.1 d) ∧ (Odd p.2 ∧ Nat.Coprime p.2 d)) := by
            rintro ⟨⟨ho1, hc1⟩, ⟨ho2, hc2⟩⟩
            exact hcond ⟨by rw [← hp.2]; exact ho1.mul ho2,
              by rw [← hp.2]; exact hc1.mul_left hc2⟩
          by_cases h1 : Odd p.1 ∧ Nat.Coprime p.1 d
          · have h2 : ¬ (Odd p.2 ∧ Nat.Coprime p.2 d) := fun h => hnot ⟨h1, h⟩
            simp [f, g, h2]
          · simp [f, g, h1]
      rw [Finset.sum_congr rfl hterm]
      simp [hN1]
    rw [hmain, add_sub_cancel_left]
    have htail_le :
        |∑ p ∈ S.filter (fun p => ¬ p.1 * p.2 ≤ N), f p.1 * g p.2| ≤
          4 * (Real.pi ^ 2 / 6) / (M : ℝ) := by
      calc
        |∑ p ∈ S.filter (fun p => ¬ p.1 * p.2 ≤ N), f p.1 * g p.2|
            ≤ ∑ p ∈ S.filter (fun p => ¬ p.1 * p.2 ≤ N), |f p.1 * g p.2| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ S.filter (fun p => ¬ p.1 * p.2 ≤ N),
              ((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2) := by
              refine Finset.sum_le_sum ?_
              intro p _
              rw [abs_mul]
              have hf_le : |f p.1| ≤ (1 : ℝ) / (p.1 : ℝ) ^ 2 := by
                dsimp only [f]
                split_ifs
                · rw [abs_div, abs_of_nonneg (sq_nonneg (p.1 : ℝ))]
                  exact div_le_div_of_nonneg_right (abs_moebius_le_one p.1) (sq_nonneg _)
                · simp
              have hg_le : |g p.2| ≤ (1 : ℝ) / (p.2 : ℝ) ^ 2 := by
                dsimp only [g]
                split_ifs
                · rw [abs_of_nonneg (by positivity)]
                · simp
              exact mul_le_mul hf_le hg_le (abs_nonneg _) (by positivity)
        _ ≤ ∑ p ∈ (S.filter (fun p => M < p.1) ∪ S.filter (fun p => M < p.2)),
              ((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
              intro p hp
              simp only [Finset.mem_filter, Finset.mem_union] at hp ⊢
              by_contra h
              push Not at h
              have h1 : p.1 ≤ M := h.1 hp.1
              have h2 : p.2 ≤ M := h.2 hp.1
              have hmul : p.1 * p.2 ≤ M * M := Nat.mul_le_mul h1 h2
              have hleN : p.1 * p.2 ≤ N := le_trans hmul (by nlinarith)
              exact hp.2 hleN
        _ ≤ (∑ p ∈ S.filter (fun p => M < p.1), ((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2)) +
            (∑ p ∈ S.filter (fun p => M < p.2), ((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2)) := by
              have hu := Finset.sum_union_inter
                (s₁ := S.filter (fun p => M < p.1)) (s₂ := S.filter (fun p => M < p.2))
                (f := fun p : ℕ × ℕ => ((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2))
              have hinter : 0 ≤ ∑ p ∈ (S.filter (fun p => M < p.1) ∩ S.filter (fun p => M < p.2)),
                  ((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2) :=
                Finset.sum_nonneg (fun _ _ => by positivity)
              linarith
        _ ≤ (2 / (M : ℝ)) * (Real.pi ^ 2 / 6) + (Real.pi ^ 2 / 6) * (2 / (M : ℝ)) := by
              have hfull : (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2) ≤ Real.pi ^ 2 / 6 := by
                rw [← hasSum_zeta_two.tsum_eq]
                exact summable_one_div_sq.sum_le_tsum (Finset.Icc 1 N) (fun _ _ => by positivity)
              have htail_one : (∑ k ∈ (Finset.Icc 1 N).filter (fun k => M < k), (1 : ℝ) / (k : ℝ) ^ 2) ≤
                  2 / (M : ℝ) := by
                have hsum_t : Summable (fun k : ℕ => if M < k then (1 : ℝ) / (k : ℝ) ^ 2 else 0) :=
                  summable_one_div_sq.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
                    (fun k => by split_ifs <;> [exact le_rfl; positivity])
                calc
                  ∑ k ∈ (Finset.Icc 1 N).filter (fun k => M < k), (1 : ℝ) / (k : ℝ) ^ 2
                      = ∑ k ∈ Finset.Icc 1 N, if M < k then (1 : ℝ) / (k : ℝ) ^ 2 else 0 := by
                        rw [Finset.sum_filter]
                  _ ≤ ∑' k : ℕ, if M < k then (1 : ℝ) / (k : ℝ) ^ 2 else 0 :=
                        hsum_t.sum_le_tsum (Finset.Icc 1 N) (fun _ _ => by split_ifs <;> positivity)
                  _ ≤ 2 / (M : ℝ) := tsum_tail_one_div_sq_le M hM1
              have hpart1 :
                  ∑ p ∈ S.filter (fun p => M < p.1), ((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2) =
                    (∑ k ∈ (Finset.Icc 1 N).filter (fun k => M < k), (1 : ℝ) / (k : ℝ) ^ 2) *
                    (∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) ^ 2) := by
                have hset : S.filter (fun p => M < p.1) =
                    ((Finset.Icc 1 N).filter (fun k => M < k)) ×ˢ (Finset.Icc 1 N) := by
                  ext p; simp only [S, Finset.mem_filter, Finset.mem_product]; tauto
                rw [hset, Finset.sum_product, Finset.sum_mul]
                refine Finset.sum_congr rfl ?_
                intro k _
                rw [Finset.mul_sum]
              have hpart2 :
                  ∑ p ∈ S.filter (fun p => M < p.2), ((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2) =
                    (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2) *
                    (∑ m ∈ (Finset.Icc 1 N).filter (fun m => M < m), (1 : ℝ) / (m : ℝ) ^ 2) := by
                have hset : S.filter (fun p => M < p.2) =
                    (Finset.Icc 1 N) ×ˢ ((Finset.Icc 1 N).filter (fun m => M < m)) := by
                  ext p; simp only [S, Finset.mem_filter, Finset.mem_product]; tauto
                rw [hset, Finset.sum_product, Finset.sum_mul]
                refine Finset.sum_congr rfl ?_
                intro k _
                rw [Finset.mul_sum]
              rw [hpart1, hpart2]
              have h1 := mul_le_mul htail_one hfull (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
              have h2 := mul_le_mul hfull htail_one (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
              linarith
        _ = 4 * (Real.pi ^ 2 / 6) / (M : ℝ) := by ring
    have hlt_eps : 4 * (Real.pi ^ 2 / 6) / (M : ℝ) < ε := by
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hM1)
      rw [div_lt_iff₀ hMpos]
      have h1 : 4 * (Real.pi ^ 2 / 6) / ε < (M : ℝ) := by
        have hpos : (0 : ℝ) < 4 * (Real.pi ^ 2 / 6) / ε := by positivity
        have h8 : 8 * (Real.pi ^ 2 / 6) / ε = 2 * (4 * (Real.pi ^ 2 / 6) / ε) := by ring
        linarith [hM, hpos, h8]
      have h2 := (div_lt_iff₀ hε).mp h1
      linarith
    exact lt_of_le_of_lt htail_le hlt_eps
  have heq : (∑' k, f k) * ((Real.pi ^ 2 / 8) * ∏ p ∈ d.primeFactors, (1 - (1 : ℝ) / (p : ℝ) ^ 2)) = 1 :=
    tendsto_nhds_unique hprod_tendsto hprod_one
  have hprod_ne : (∏ p ∈ d.primeFactors, (1 - (1 : ℝ) / (p : ℝ) ^ 2)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro p hp
    have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    have hsq_gt1 : (1 : ℝ) < (p : ℝ) ^ 2 := by nlinarith
    have hlt1 : (1 : ℝ) / (p : ℝ) ^ 2 < 1 := (div_lt_one (by linarith)).mpr hsq_gt1
    linarith
  have hpi_ne : Real.pi ^ 2 / 8 ≠ 0 := by positivity
  have hval : (∑' k, f k) = (8 / Real.pi ^ 2) * ∏ p ∈ d.primeFactors, (1 - (1 : ℝ) / (p : ℝ) ^ 2)⁻¹ := by
    rw [Finset.prod_inv_distrib]
    have hinv : (∑' k, f k) = ((Real.pi ^ 2 / 8) * ∏ p ∈ d.primeFactors, (1 - (1 : ℝ) / (p : ℝ) ^ 2))⁻¹ :=
      eq_inv_of_mul_eq_one_left heq
    rw [hinv, mul_inv]
    congr 1
    field_simp [Real.pi_ne_zero]
  rw [← hval]
  exact hf_sum.hasSum

/-- Partial sum tail bound for `sum_{k <= K, k odd, gcd(k, d) = 1} mu(k) / k^2`. -/
theorem abs_sum_odd_coprime_moebius_div_sq_sub_le {d : ℕ} (hd : Squarefree d) (hodd : Odd d)
    (K : ℕ) (hK : 1 ≤ K) :
    |(∑ k ∈ (Finset.Icc 1 K).filter (fun k => Odd k ∧ Nat.Coprime k d),
        (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) -
      (8 / Real.pi ^ 2) * ∏ p ∈ d.primeFactors, (1 - (1 : ℝ) / (p : ℝ) ^ 2)⁻¹| ≤ 2 / (K : ℝ) := by
  let f : ℕ → ℝ := fun k => if Odd k ∧ Nat.Coprime k d then
    (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2 else 0
  have hf_has := hasSum_odd_coprime_moebius_div_sq hd hodd
  have hsum_eq :
      (∑ k ∈ (Finset.Icc 1 K).filter (fun k => Odd k ∧ Nat.Coprime k d),
        (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) =
        ∑ k ∈ Finset.range (K + 1), f k := by
    have hr : Finset.range (K + 1) = insert 0 (Finset.Icc 1 K) := by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hr, Finset.sum_insert (by simp)]
    have hf0 : f 0 = 0 := by simp [f]
    rw [hf0, zero_add, ← Finset.sum_filter]
  rw [hsum_eq, ← hf_has.tsum_eq]
  have hsplit :
      (∑' k : ℕ, f k) =
        (∑ k ∈ Finset.range (K + 1), f k) + (∑' k : ℕ, if K < k then f k else 0) := by
    have h1 := hf_has.summable.sum_add_tsum_compl (s := Finset.range (K + 1))
    have hcompl :
        (∑' x : ↥((Finset.range (K + 1) : Set ℕ)ᶜ), f x) =
          ∑' k : ℕ, if K < k then f k else 0 := by
      rw [tsum_subtype (s := (Finset.range (K + 1) : Set ℕ)ᶜ) (f := f)]
      refine tsum_congr ?_
      intro k
      simp only [Set.indicator, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_range, not_lt]
      by_cases hk : K < k
      · have hle : K + 1 ≤ k := by omega
        simp only [hle, hk, ↓reduceIte]
      · have hnot : ¬ K + 1 ≤ k := by omega
        simp only [hnot, hk, ↓reduceIte]
    rw [← hcompl]
    exact h1.symm
  have hdiff : (∑ k ∈ Finset.range (K + 1), f k) - (∑' k : ℕ, f k) =
      -(∑' k : ℕ, if K < k then f k else 0) := by linarith
  rw [hdiff, abs_neg]
  have htail_sum : Summable (fun k : ℕ => if K < k then (1 : ℝ) / (k : ℝ) ^ 2 else 0) :=
    summable_one_div_sq.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
      (fun k => by split_ifs <;> [exact le_rfl; positivity])
  have hftail_sum : Summable (fun k : ℕ => if K < k then f k else 0) := by
    refine Summable.of_norm_bounded htail_sum ?_
    intro k
    split_ifs with hk
    · dsimp only [f]
      split_ifs
      · rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (k : ℝ))]
        exact div_le_div_of_nonneg_right (abs_moebius_le_one k) (sq_nonneg _)
      · simp
    · simp
  have habs_le : |∑' k : ℕ, if K < k then f k else 0| ≤
      ∑' k : ℕ, |if K < k then f k else 0| := by
    simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hftail_sum.norm
  have hle_tail : (∑' k : ℕ, |if K < k then f k else 0|) ≤
      ∑' k : ℕ, if K < k then (1 : ℝ) / (k : ℝ) ^ 2 else 0 := by
    refine hftail_sum.abs.tsum_le_tsum ?_ htail_sum
    intro k
    split_ifs with hk
    · dsimp only [f]
      split_ifs
      · rw [abs_div, abs_of_nonneg (sq_nonneg (k : ℝ))]
        exact div_le_div_of_nonneg_right (abs_moebius_le_one k) (sq_nonneg _)
      · simp
    · simp
  exact le_trans habs_le (le_trans hle_tail (tsum_tail_one_div_sq_le K hK))

/-! ### Congruence count `fiCongCount x d` and its Type I asymptotic -/

/-- Congruence representation count `A_d(x) = sum_{1 <= n <= x, d | n} fiOddRep n`. -/
noncomputable def fiCongCount (x : ℝ) (d : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => d ∣ n), (fiOddRep n : ℝ)

/-- Scaled congruence count for divisor `d` and Mobius parameter `k`. -/
noncomputable def fiScaledCongCount (x : ℝ) (d k : ℕ) : ℕ :=
  ∑ b ∈ (Finset.Icc 1 ⌊Real.sqrt (Real.sqrt x) / (k : ℝ)⌋₊).filter (fun b => Nat.Coprime b d),
    countParityCong (1 - b % 2) (k * b ^ 2) d ⌊Real.sqrt (x - ((k * b : ℕ) : ℝ) ^ 4) / (k : ℝ)⌋₊

/-- Coprime scaled area sum `sum_{b <= x^(1/4)/k, gcd(b, d) = 1} sqrt(x - (k b)^4) / k`. -/
noncomputable def fiScaledCoprimeAreaSum (x : ℝ) (d k : ℕ) : ℝ :=
  ∑ b ∈ (Finset.Icc 1 ⌊Real.sqrt (Real.sqrt x) / (k : ℝ)⌋₊).filter (fun b => Nat.Coprime b d),
    Real.sqrt (x - ((k * b : ℕ) : ℝ) ^ 4) / (k : ℝ)

lemma fiScaledCoprimeAreaSum_eq_mobius {x : ℝ} (hx : 1 ≤ x) {d k : ℕ}
    (hd : Squarefree d) (hk : 1 ≤ k) :
    fiScaledCoprimeAreaSum x d k =
      ∑ e ∈ d.divisors, (ArithmeticFunction.moebius e : ℝ) * ((e : ℝ) * fiScaledAreaSum x (k * e)) := by
  have hx0 : 0 ≤ x := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
  set B : ℕ := ⌊Real.sqrt (Real.sqrt x) / (k : ℝ)⌋₊
  unfold fiScaledCoprimeAreaSum
  rw [Finset.sum_filter]
  have hmob : ∀ b ∈ Finset.Icc 1 B,
      (if Nat.Coprime b d then Real.sqrt (x - ((k * b : ℕ) : ℝ) ^ 4) / (k : ℝ) else 0) =
        ∑ e ∈ d.divisors,
          if e ∣ b then (ArithmeticFunction.moebius e : ℝ) * (Real.sqrt (x - ((k * b : ℕ) : ℝ) ^ 4) / (k : ℝ)) else 0 := by
    intro b _
    have hset : d.divisors.filter (fun e => e ∣ b) = (Nat.gcd b d).divisors := by
      ext e
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hed, hd0⟩, heb⟩
        exact ⟨Nat.dvd_gcd heb hed, Nat.ne_of_gt (Nat.gcd_pos_of_pos_right b (Nat.pos_of_ne_zero hd0))⟩
      · rintro ⟨heg, _⟩
        exact ⟨⟨dvd_trans heg (Nat.gcd_dvd_right b d), hd.ne_zero⟩,
          dvd_trans heg (Nat.gcd_dvd_left b d)⟩
    rw [← Finset.sum_filter, hset, ← Finset.sum_mul, sum_moebius_divisors_real (Nat.gcd b d)]
    by_cases hcop : Nat.Coprime b d
    · simp [hcop]
    · simp [hcop]
  rw [Finset.sum_congr rfl hmob, Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro e he
  have hed : e ∣ d := (Nat.mem_divisors.mp he).1
  have he_pos : 0 < e := Nat.pos_of_dvd_of_pos hed (Nat.pos_of_ne_zero hd.ne_zero)
  have he_rpos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he_pos
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  congr 1
  unfold fiScaledAreaSum
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun b _ => b / e) ?_ ?_ ?_ ?_
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_Icc] at hb ⊢
    rcases hb.2 with ⟨b', rfl⟩
    have hb'_eq : e * b' / e = b' := Nat.mul_div_cancel_left b' he_pos
    rw [hb'_eq]
    have hb'1 : 1 ≤ b' := by
      by_contra h; have : b' = 0 := by omega
      rw [this, mul_zero] at hb; omega
    have hb'2 : b' ≤ ⌊Real.sqrt (Real.sqrt x) / ((k * e : ℕ) : ℝ)⌋₊ := by
      refine Nat.le_floor ?_
      have hke_pos : (0 : ℝ) < ((k * e : ℕ) : ℝ) := by positivity
      rw [le_div_iff₀ hke_pos]
      have h1 : ((e * b' : ℕ) : ℝ) ≤ Real.sqrt (Real.sqrt x) / (k : ℝ) :=
        le_trans (Nat.cast_le.mpr hb.1.2) (Nat.floor_le (div_nonneg (Real.sqrt_nonneg _) (le_of_lt hk_pos)))
      have h2 := (le_div_iff₀ hk_pos).mp h1
      push_cast at h2 ⊢
      nlinarith
    exact ⟨hb'1, hb'2⟩
  · intro b₁ h1 b₂ h2 heq
    simp only [Finset.mem_filter] at h1 h2
    rw [← Nat.mul_div_cancel' h1.2, ← Nat.mul_div_cancel' h2.2, heq]
  · intro b' hb'
    rw [Finset.mem_Icc] at hb'
    refine ⟨e * b', ?_, Nat.mul_div_cancel_left b' he_pos⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have hke_pos : (0 : ℝ) < ((k * e : ℕ) : ℝ) := by positivity
    have h1 : (b' : ℝ) ≤ Real.sqrt (Real.sqrt x) / ((k * e : ℕ) : ℝ) :=
      le_trans (Nat.cast_le.mpr hb'.2) (Nat.floor_le (div_nonneg (Real.sqrt_nonneg _) (le_of_lt hke_pos)))
    have h2 := (le_div_iff₀ hke_pos).mp h1
    have hleB : e * b' ≤ B := by
      refine Nat.le_floor ?_
      rw [le_div_iff₀ hk_pos]
      push_cast at h2 ⊢
      nlinarith
    exact ⟨⟨Nat.mul_pos he_pos hb'.1, hleB⟩, dvd_mul_right e b'⟩
  · intro b hb
    simp only [Finset.mem_filter] at hb
    have hkb : k * b = k * e * (b / e) := by
      rw [mul_assoc, Nat.mul_div_cancel' hb.2]
    rw [hkb]
    have he_ne : (e : ℝ) ≠ 0 := ne_of_gt he_rpos
    have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
    push_cast
    field_simp [he_ne, hk_ne]

/-- Approximation of `fiScaledCoprimeAreaSum x d k` against `(phi(d)/d) * (1/k^2) * fiIntegral * x^(3/4)`. -/
lemma abs_fiScaledCoprimeAreaSum_sub_le {x : ℝ} (hx : 1 ≤ x) {d k : ℕ}
    (hd : Squarefree d) (hk : 1 ≤ k) :
    |fiScaledCoprimeAreaSum x d k -
      ((Nat.totient d : ℝ) / (d : ℝ)) * (1 / (k : ℝ) ^ 2) * fiIntegral * x ^ ((3 : ℝ) / 4)| ≤
      (d.divisors.card : ℝ) * (Real.sqrt x / (k : ℝ)) := by
  rw [fiScaledCoprimeAreaSum_eq_mobius hx hd hk]
  have hmain :
      ((Nat.totient d : ℝ) / (d : ℝ)) * (1 / (k : ℝ) ^ 2) * fiIntegral * x ^ ((3 : ℝ) / 4) =
        ∑ e ∈ d.divisors, (ArithmeticFunction.moebius e : ℝ) *
          ((e : ℝ) * ((1 / ((k * e : ℕ) : ℝ) ^ 2) * fiIntegral * x ^ ((3 : ℝ) / 4))) := by
    rw [← sum_moebius_div_eq_totient_div hd, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro e he
    have he_ne : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt
      (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp he).1 (Nat.pos_of_ne_zero hd.ne_zero)))
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [he_ne, hk_ne]
  rw [hmain, ← Finset.sum_sub_distrib]
  calc
    |∑ e ∈ d.divisors,
        ((ArithmeticFunction.moebius e : ℝ) * ((e : ℝ) * fiScaledAreaSum x (k * e)) -
         (ArithmeticFunction.moebius e : ℝ) * ((e : ℝ) * ((1 / ((k * e : ℕ) : ℝ) ^ 2) * fiIntegral * x ^ ((3 : ℝ) / 4))))|
        ≤ ∑ e ∈ d.divisors,
            |(ArithmeticFunction.moebius e : ℝ) * ((e : ℝ) * fiScaledAreaSum x (k * e)) -
             (ArithmeticFunction.moebius e : ℝ) * ((e : ℝ) * ((1 / ((k * e : ℕ) : ℝ) ^ 2) * fiIntegral * x ^ ((3 : ℝ) / 4)))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _e ∈ d.divisors, (Real.sqrt x / (k : ℝ)) := by
          refine Finset.sum_le_sum ?_
          intro e he
          have he_pos : 0 < e := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp he).1 (Nat.pos_of_ne_zero hd.ne_zero)
          have hke1 : 1 ≤ k * e := Nat.mul_pos (lt_of_lt_of_le Nat.zero_lt_one hk) he_pos
          have hfact :
              (ArithmeticFunction.moebius e : ℝ) * ((e : ℝ) * fiScaledAreaSum x (k * e)) -
              (ArithmeticFunction.moebius e : ℝ) * ((e : ℝ) * ((1 / ((k * e : ℕ) : ℝ) ^ 2) * fiIntegral * x ^ ((3 : ℝ) / 4))) =
              (ArithmeticFunction.moebius e : ℝ) * (e : ℝ) *
                (fiScaledAreaSum x (k * e) - (1 / ((k * e : ℕ) : ℝ) ^ 2) * fiIntegral * x ^ ((3 : ℝ) / 4)) := by
            ring
          rw [hfact, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg e : (0 : ℝ) ≤ (e : ℝ))]
          have hmu : |(ArithmeticFunction.moebius e : ℝ)| ≤ 1 := abs_moebius_le_one e
          have harea := abs_fiScaledAreaSum_sub_le hx hke1
          have heq_rhs : (e : ℝ) * (Real.sqrt x / ((k * e : ℕ) : ℝ)) = Real.sqrt x / (k : ℝ) := by
            have he_ne : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt he_pos)
            have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            push_cast
            field_simp [he_ne, hk_ne]
          have h1 : |(ArithmeticFunction.moebius e : ℝ)| * (e : ℝ) ≤ (e : ℝ) := by
            nlinarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ (e : ℝ))]
          have h2 : |(ArithmeticFunction.moebius e : ℝ)| * (e : ℝ) *
              |fiScaledAreaSum x (k * e) - (1 / ((k * e : ℕ) : ℝ) ^ 2) * fiIntegral * x ^ ((3 : ℝ) / 4)| ≤
              (e : ℝ) * (Real.sqrt x / ((k * e : ℕ) : ℝ)) :=
            mul_le_mul h1 harea (abs_nonneg _) (Nat.cast_nonneg e)
          linarith
    _ = (d.divisors.card : ℝ) * (Real.sqrt x / (k : ℝ)) := by simp

/-- Inner `a'` congruence approximation for `fiScaledCongCount x d k`. -/
lemma abs_fiScaledCongCount_sub_area_le {x : ℝ} (_hx : 1 ≤ x) {d k : ℕ}
    (hd : 0 < d) (hodd : Odd d) (hk : 1 ≤ k) (hcop_kd : Nat.Coprime k d) :
    |(fiScaledCongCount x d k : ℝ) - ((rho d : ℝ) / (2 * (d : ℝ))) * fiScaledCoprimeAreaSum x d k| ≤
      2 * (rho d : ℝ) * (Real.sqrt (Real.sqrt x) / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  set B : ℕ := ⌊Real.sqrt (Real.sqrt x) / (k : ℝ)⌋₊
  unfold fiScaledCongCount fiScaledCoprimeAreaSum
  rw [Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    |∑ b ∈ (Finset.Icc 1 B).filter (fun b => Nat.Coprime b d),
        ((countParityCong (1 - b % 2) (k * b ^ 2) d
            ⌊Real.sqrt (x - ((k * b : ℕ) : ℝ) ^ 4) / (k : ℝ)⌋₊ : ℝ) -
          ((rho d : ℝ) / (2 * (d : ℝ))) * (Real.sqrt (x - ((k * b : ℕ) : ℝ) ^ 4) / (k : ℝ)))|
        ≤ ∑ b ∈ (Finset.Icc 1 B).filter (fun b => Nat.Coprime b d),
            |(countParityCong (1 - b % 2) (k * b ^ 2) d
                ⌊Real.sqrt (x - ((k * b : ℕ) : ℝ) ^ 4) / (k : ℝ)⌋₊ : ℝ) -
              ((rho d : ℝ) / (2 * (d : ℝ))) * (Real.sqrt (x - ((k * b : ℕ) : ℝ) ^ 4) / (k : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b ∈ (Finset.Icc 1 B).filter (fun b => Nat.Coprime b d), (2 * (rho d : ℝ)) := by
          refine Finset.sum_le_sum ?_
          intro b hb
          simp only [Finset.mem_filter, Finset.mem_Icc] at hb
          have hcop_c : Nat.Coprime (k * b ^ 2) d :=
            hcop_kd.mul_left (hb.2.pow_left 2)
          set y : ℝ := Real.sqrt (x - ((k * b : ℕ) : ℝ) ^ 4) / (k : ℝ)
          have hy0 : 0 ≤ y := div_nonneg (Real.sqrt_nonneg _) (le_of_lt hk_pos)
          set M : ℕ := ⌊y⌋₊
          have hM_le : (M : ℝ) ≤ y := Nat.floor_le hy0
          have hy_lt : y < (M : ℝ) + 1 := Nat.lt_floor_add_one y
          have hcong := abs_countParityCong_sub_main_le (par := 1 - b % 2) (c := k * b ^ 2)
            (d := d) (M := M) hd hodd hcop_c
          have hsplit :
              (countParityCong (1 - b % 2) (k * b ^ 2) d M : ℝ) - ((rho d : ℝ) / (2 * (d : ℝ))) * y =
                ((countParityCong (1 - b % 2) (k * b ^ 2) d M : ℝ) - (rho d : ℝ) * (M : ℝ) / (2 * (d : ℝ))) +
                ((rho d : ℝ) / (2 * (d : ℝ))) * ((M : ℝ) - y) := by ring
          rw [hsplit]
          have htri := abs_add_le
            ((countParityCong (1 - b % 2) (k * b ^ 2) d M : ℝ) - (rho d : ℝ) * (M : ℝ) / (2 * (d : ℝ)))
            (((rho d : ℝ) / (2 * (d : ℝ))) * ((M : ℝ) - y))
          have hfloor_err : |((rho d : ℝ) / (2 * (d : ℝ))) * ((M : ℝ) - y)| ≤ (rho d : ℝ) := by
            rw [abs_mul, abs_of_nonneg (by positivity)]
            have hmy : |(M : ℝ) - y| ≤ 1 := by rw [abs_le]; constructor <;> linarith
            have hd1 : (1 : ℝ) ≤ 2 * (d : ℝ) := by
              have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
              linarith
            have hcoef : (rho d : ℝ) / (2 * (d : ℝ)) ≤ (rho d : ℝ) :=
              div_le_self (Nat.cast_nonneg (rho d) : (0 : ℝ) ≤ (rho d : ℝ)) hd1
            nlinarith [abs_nonneg ((M : ℝ) - y)]
          linarith
    _ ≤ ∑ _b ∈ Finset.Icc 1 B, (2 * (rho d : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    _ = (B : ℝ) * (2 * (rho d : ℝ)) := by simp
    _ ≤ 2 * (rho d : ℝ) * (Real.sqrt (Real.sqrt x) / (k : ℝ)) := by
          have hB_le : (B : ℝ) ≤ Real.sqrt (Real.sqrt x) / (k : ℝ) :=
            Nat.floor_le (div_nonneg (Real.sqrt_nonneg _) (le_of_lt hk_pos))
          nlinarith [(Nat.cast_nonneg (rho d) : (0 : ℝ) ≤ (rho d : ℝ))]

private lemma card_P_d_filter_eq_fiScaledCongCount {x : ℝ} (hx0 : 0 ≤ x) {d k : ℕ}
    (hk_pos : 0 < k) (hk_odd : Odd k) (hk_cop : Nat.Coprime k d) :
    ((((Finset.Icc 1 ⌊Real.sqrt x⌋₊) ×ˢ (Finset.Icc 1 ⌊Real.sqrt (Real.sqrt x)⌋₊)).filter
      (fun p => Odd (p.1 ^ 2 + p.2 ^ 4) ∧ d ∣ p.1 ^ 2 + p.2 ^ 4 ∧
        Nat.Coprime p.2 d ∧ ((p.1 ^ 2 + p.2 ^ 4 : ℕ) : ℝ) ≤ x)).filter
      (fun p => k ∣ p.1 ∧ k ∣ p.2)).card = fiScaledCongCount x d k := by
  have hk_rpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  set A : ℕ := ⌊Real.sqrt x⌋₊
  set B : ℕ := ⌊Real.sqrt (Real.sqrt x)⌋₊
  unfold fiScaledCongCount countParityCong
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun (p : ℕ × ℕ) _ => (⟨p.2 / k, p.1 / k⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    rcases hp.2.1 with ⟨a', ha'⟩
    rcases hp.2.2 with ⟨b', hb'⟩
    have ha'_eq : p.1 / k = a' := by rw [ha', Nat.mul_div_cancel_left _ hk_pos]
    have hb'_eq : p.2 / k = b' := by rw [hb', Nat.mul_div_cancel_left _ hk_pos]
    rw [Finset.mem_sigma, ha'_eq, hb'_eq]
    have ha'1 : 1 ≤ a' := by
      by_contra h; have : a' = 0 := by omega
      rw [this, mul_zero] at ha'; omega
    have hb'1 : 1 ≤ b' := by
      by_contra h; have : b' = 0 := by omega
      rw [this, mul_zero] at hb'; omega
    have hle_x : (((k * a') ^ 2 + (k * b') ^ 4 : ℕ) : ℝ) ≤ x := by
      rw [← ha', ← hb']; exact hp.1.2.2.2.2
    have hb'_cop : Nat.Coprime b' d := (Nat.coprime_mul_iff_left.mp (by rw [← hb']; exact hp.1.2.2.2.1)).2
    have hb'_le : b' ≤ ⌊Real.sqrt (Real.sqrt x) / (k : ℝ)⌋₊ := by
      refine Nat.le_floor ?_
      rw [le_div_iff₀ hk_rpos]
      have hkb_le : ((k * b' : ℕ) : ℝ) ≤ Real.sqrt (Real.sqrt x) := by
        have h4 : ((k * b' : ℕ) : ℝ) ^ 4 ≤ x := by
          have : (((k * a') ^ 2 : ℕ) : ℝ) + (((k * b') ^ 4 : ℕ) : ℝ) ≤ x := by exact_mod_cast hle_x
          have h0 : (0 : ℝ) ≤ (((k * a') ^ 2 : ℕ) : ℝ) := Nat.cast_nonneg _
          have hpow : (((k * b') ^ 4 : ℕ) : ℝ) = ((k * b' : ℕ) : ℝ) ^ 4 := by push_cast; rfl
          linarith
        have h2 : ((k * b' : ℕ) : ℝ) ^ 2 ≤ Real.sqrt x := by
          have hsq : (((k * b' : ℕ) : ℝ) ^ 2) ^ 2 ≤ x := by linarith [show (((k * b' : ℕ) : ℝ) ^ 2) ^ 2 = ((k * b' : ℕ) : ℝ) ^ 4 by ring]
          calc
            ((k * b' : ℕ) : ℝ) ^ 2 = Real.sqrt ((((k * b' : ℕ) : ℝ) ^ 2) ^ 2) := (Real.sqrt_sq (sq_nonneg _)).symm
            _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hsq
        calc
          ((k * b' : ℕ) : ℝ) = Real.sqrt (((k * b' : ℕ) : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg _)).symm
          _ ≤ Real.sqrt (Real.sqrt x) := Real.sqrt_le_sqrt h2
      push_cast at hkb_le ⊢
      nlinarith
    have ha'_le : a' ≤ ⌊Real.sqrt (x - ((k * b' : ℕ) : ℝ) ^ 4) / (k : ℝ)⌋₊ := by
      refine Nat.le_floor ?_
      rw [le_div_iff₀ hk_rpos]
      have hka_sq : ((k * a' : ℕ) : ℝ) ^ 2 ≤ x - ((k * b' : ℕ) : ℝ) ^ 4 := by
        have : (((k * a') ^ 2 : ℕ) : ℝ) + (((k * b') ^ 4 : ℕ) : ℝ) ≤ x := by exact_mod_cast hle_x
        push_cast at this ⊢
        linarith
      have hka_le : ((k * a' : ℕ) : ℝ) ≤ Real.sqrt (x - ((k * b' : ℕ) : ℝ) ^ 4) := by
        calc
          ((k * a' : ℕ) : ℝ) = Real.sqrt (((k * a' : ℕ) : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg _)).symm
          _ ≤ Real.sqrt (x - ((k * b' : ℕ) : ℝ) ^ 4) := Real.sqrt_le_sqrt hka_sq
      push_cast at hka_le ⊢
      nlinarith
    have hpar : a' % 2 = (1 - b' % 2) % 2 := by
      have hodd_sum : Odd ((k * a') ^ 2 + (k * b') ^ 4) := by rw [← ha', ← hb']; exact hp.1.2.1
      have hkmod : k % 2 = 1 := Nat.odd_iff.mp hk_odd
      have hsum_mod : ((k * a') ^ 2 + (k * b') ^ 4) % 2 = 1 := Nat.odd_iff.mp hodd_sum
      have hka : (k * a') % 2 = a' % 2 := by rw [Nat.mul_mod, hkmod, one_mul, Nat.mod_mod]
      have hkb : (k * b') % 2 = b' % 2 := by rw [Nat.mul_mod, hkmod, one_mul, Nat.mod_mod]
      have hsq : ((k * a') ^ 2) % 2 = a' % 2 := by
        rw [Nat.pow_mod, hka]
        have : a' % 2 = 0 ∨ a' % 2 = 1 := by omega
        rcases this with h | h <;> simp [h]
      have h4 : ((k * b') ^ 4) % 2 = b' % 2 := by
        rw [Nat.pow_mod, hkb]
        have : b' % 2 = 0 ∨ b' % 2 = 1 := by omega
        rcases this with h | h <;> simp [h]
      rw [Nat.add_mod, hsq, h4] at hsum_mod
      omega
    have hcong : d ∣ a' ^ 2 + (k * b' ^ 2) ^ 2 := by
      have hdvd_full : d ∣ (k * a') ^ 2 + (k * b') ^ 4 := by rw [← ha', ← hb']; exact hp.1.2.2.1
      have hfact : (k * a') ^ 2 + (k * b') ^ 4 = k ^ 2 * (a' ^ 2 + (k * b' ^ 2) ^ 2) := by ring
      rw [hfact] at hdvd_full
      exact (hk_cop.pow_left 2).symm.dvd_of_dvd_mul_left hdvd_full
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb'1, hb'_le⟩, hb'_cop⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha'1, ha'_le⟩, hpar, hcong⟩⟩
  · intro p₁ h1 p₂ h2 heq
    simp only [Finset.mem_filter] at h1 h2
    have h1eq : p₁.2 / k = p₂.2 / k := congrArg Sigma.fst heq
    have h2eq : p₁.1 / k = p₂.1 / k := by
      have := congrArg Sigma.snd heq
      simpa using this
    exact Prod.ext
      (by rw [← Nat.mul_div_cancel' h1.2.1, ← Nat.mul_div_cancel' h2.2.1, h2eq])
      (by rw [← Nat.mul_div_cancel' h1.2.2, ← Nat.mul_div_cancel' h2.2.2, h1eq])
  · intro q hq
    rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Finset.mem_filter, Finset.mem_Icc] at hq
    rcases hq with ⟨⟨⟨hb1, hb2⟩, hb_cop⟩, ⟨⟨ha1, ha2⟩, hpar, hcong⟩⟩
    refine ⟨(k * q.2, k * q.1), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      have hkb_le : ((k * q.1 : ℕ) : ℝ) ≤ Real.sqrt (Real.sqrt x) := by
        have h1 : (q.1 : ℝ) ≤ Real.sqrt (Real.sqrt x) / (k : ℝ) :=
          le_trans (Nat.cast_le.mpr hb2) (Nat.floor_le (div_nonneg (Real.sqrt_nonneg _) (le_of_lt hk_rpos)))
        have h2 := (le_div_iff₀ hk_rpos).mp h1
        push_cast at h2 ⊢
        nlinarith
      have hkb4_le : ((k * q.1 : ℕ) : ℝ) ^ 4 ≤ x := by
        calc
          ((k * q.1 : ℕ) : ℝ) ^ 4 ≤ (Real.sqrt (Real.sqrt x)) ^ 4 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hkb_le 4
          _ = x := sqrt_sqrt_pow_four hx0
      have hka_le : ((k * q.2 : ℕ) : ℝ) ≤ Real.sqrt (x - ((k * q.1 : ℕ) : ℝ) ^ 4) := by
        have h1 : (q.2 : ℝ) ≤ Real.sqrt (x - ((k * q.1 : ℕ) : ℝ) ^ 4) / (k : ℝ) :=
          le_trans (Nat.cast_le.mpr ha2) (Nat.floor_le (div_nonneg (Real.sqrt_nonneg _) (le_of_lt hk_rpos)))
        have h2 := (le_div_iff₀ hk_rpos).mp h1
        push_cast at h2 ⊢
        nlinarith
      have hle_x : (((k * q.2) ^ 2 + (k * q.1) ^ 4 : ℕ) : ℝ) ≤ x := by
        have hsq : ((k * q.2 : ℕ) : ℝ) ^ 2 ≤ x - ((k * q.1 : ℕ) : ℝ) ^ 4 := by
          calc
            ((k * q.2 : ℕ) : ℝ) ^ 2 ≤ (Real.sqrt (x - ((k * q.1 : ℕ) : ℝ) ^ 4)) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hka_le 2
            _ = x - ((k * q.1 : ℕ) : ℝ) ^ 4 := Real.sq_sqrt (by linarith)
        push_cast at hsq ⊢
        linarith
      have hka_A : k * q.2 ≤ A := by
        refine Nat.le_floor ?_
        have hsq : ((k * q.2 : ℕ) : ℝ) ^ 2 ≤ x := by
          have : (((k * q.2) ^ 2 : ℕ) : ℝ) + (((k * q.1) ^ 4 : ℕ) : ℝ) ≤ x := by exact_mod_cast hle_x
          push_cast at this ⊢
          have h4nn : (0 : ℝ) ≤ ((k : ℝ) * (q.1 : ℝ)) ^ 4 := pow_nonneg (by positivity) 4
          linarith
        calc
          ((k * q.2 : ℕ) : ℝ) = Real.sqrt (((k * q.2 : ℕ) : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg _)).symm
          _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hsq
      have hkb_B : k * q.1 ≤ B := Nat.le_floor hkb_le
      have hodd_sum : Odd ((k * q.2) ^ 2 + (k * q.1) ^ 4) := by
        rw [Nat.odd_iff]
        have hkmod : k % 2 = 1 := Nat.odd_iff.mp hk_odd
        have hka : (k * q.2) % 2 = q.2 % 2 := by rw [Nat.mul_mod, hkmod, one_mul, Nat.mod_mod]
        have hkb : (k * q.1) % 2 = q.1 % 2 := by rw [Nat.mul_mod, hkmod, one_mul, Nat.mod_mod]
        have hsq : ((k * q.2) ^ 2) % 2 = q.2 % 2 := by
          rw [Nat.pow_mod, hka]
          have : q.2 % 2 = 0 ∨ q.2 % 2 = 1 := by omega
          rcases this with h | h <;> simp [h]
        have h4 : ((k * q.1) ^ 4) % 2 = q.1 % 2 := by
          rw [Nat.pow_mod, hkb]
          have : q.1 % 2 = 0 ∨ q.1 % 2 = 1 := by omega
          rcases this with h | h <;> simp [h]
        rw [Nat.add_mod, hsq, h4]
        omega
      have hdvd_full : d ∣ (k * q.2) ^ 2 + (k * q.1) ^ 4 := by
        have hfact : (k * q.2) ^ 2 + (k * q.1) ^ 4 = k ^ 2 * (q.2 ^ 2 + (k * q.1 ^ 2) ^ 2) := by ring
        rw [hfact]
        exact dvd_mul_of_dvd_right hcong _
      exact ⟨⟨⟨⟨Nat.mul_pos hk_pos ha1, hka_A⟩, ⟨Nat.mul_pos hk_pos hb1, hkb_B⟩⟩,
        hodd_sum, hdvd_full, hk_cop.mul_left hb_cop, hle_x⟩,
        dvd_mul_right k q.2, dvd_mul_right k q.1⟩
    · rcases q with ⟨b', a'⟩
      dsimp only
      rw [Nat.mul_div_cancel_left b' hk_pos, Nat.mul_div_cancel_left a' hk_pos]

/-- Mobius inversion identity for `fiCongCount x d`. -/
lemma fiCongCount_eq_sum_moebius {x : ℝ} (hx : 1 ≤ x) {d : ℕ} :
    fiCongCount x d =
      ∑ k ∈ (Finset.Icc 1 ⌊Real.sqrt (Real.sqrt x)⌋₊).filter (fun k => Odd k ∧ Nat.Coprime k d),
        (ArithmeticFunction.moebius k : ℝ) * (fiScaledCongCount x d k : ℝ) := by
  have hx0 : 0 ≤ x := by linarith
  set A : ℕ := ⌊Real.sqrt x⌋₊
  set B : ℕ := ⌊Real.sqrt (Real.sqrt x)⌋₊
  set P_d : Finset (ℕ × ℕ) :=
    ((Finset.Icc 1 A) ×ˢ (Finset.Icc 1 B)).filter
      (fun p => Odd (p.1 ^ 2 + p.2 ^ 4) ∧ d ∣ p.1 ^ 2 + p.2 ^ 4 ∧
        Nat.Coprime p.2 d ∧ ((p.1 ^ 2 + p.2 ^ 4 : ℕ) : ℝ) ≤ x)
  have hcount_eq : fiCongCount x d =
      ∑ p ∈ P_d, if Nat.Coprime p.1 p.2 then (1 : ℝ) else 0 := by
    unfold fiCongCount
    have hfib :
        ∑ p ∈ P_d.filter (fun p => Nat.Coprime p.1 p.2), (1 : ℝ) =
          ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => d ∣ n),
            ∑ p ∈ (P_d.filter (fun p => Nat.Coprime p.1 p.2)).filter (fun p => p.1 ^ 2 + p.2 ^ 4 = n),
              (1 : ℝ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 ^ 2 + p.2 ^ 4)
        (t := (Finset.Icc 1 ⌊x⌋₊).filter (fun n => d ∣ n))]
      intro p hp
      simp only [P_d, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
      have hpos : 1 ≤ p.1 ^ 2 + p.2 ^ 4 := by
        have h1 : 1 ≤ p.1 ^ 2 := by nlinarith [hp.1.1.1.1]
        omega
      exact ⟨⟨hpos, Nat.le_floor hp.1.2.2.2.2⟩, hp.1.2.2.1⟩
    rw [← Finset.sum_filter, hfib]
    refine Finset.sum_congr rfl ?_
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    unfold fiOddRep fiOddRepSet
    congr 1
    ext p
    simp only [P_d, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, mem_fiRepSet_iff]
    constructor
    · rintro ⟨⟨ha1, hb1, heq⟩, hcop, hodd_p⟩
      have hnx : (n : ℝ) ≤ x := le_trans (Nat.cast_le.mpr hn.1.2) (Nat.floor_le hx0)
      have hle : ((p.1 ^ 2 + p.2 ^ 4 : ℕ) : ℝ) ≤ x := by rw [heq]; exact hnx
      have hdvd : d ∣ p.1 ^ 2 + p.2 ^ 4 := by rw [heq]; exact hn.2
      have hcop_bd : Nat.Coprime p.2 d := by
        refine Nat.coprime_of_dvd' ?_
        intro q hq hqb hqd
        have hq_b4 : q ∣ p.2 ^ 4 := dvd_pow hqb (by decide)
        have hq_sum : q ∣ p.1 ^ 2 + p.2 ^ 4 := dvd_trans hqd hdvd
        have hq_a2 : q ∣ p.1 ^ 2 := (Nat.dvd_add_left hq_b4).mp hq_sum
        have hq_a : q ∣ p.1 := hq.dvd_of_dvd_pow hq_a2
        have hq_g : q ∣ Nat.gcd p.1 p.2 := Nat.dvd_gcd hq_a hqb
        rw [hcop] at hq_g
        exact hq_g
      have ha2 : p.1 ≤ A := by
        refine Nat.le_floor ?_
        have hsq : ((p.1 : ℝ) ^ 2) ≤ x := by
          have : (p.1 ^ 2 : ℝ) + (p.2 ^ 4 : ℝ) ≤ x := by exact_mod_cast hle
          have h4nn : (0 : ℝ) ≤ (p.2 : ℝ) ^ 4 := pow_nonneg (Nat.cast_nonneg p.2) 4
          linarith
        calc
          (p.1 : ℝ) = Real.sqrt ((p.1 : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg p.1)).symm
          _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hsq
      have hb2 : p.2 ≤ B := by
        refine Nat.le_floor ?_
        have h4 : ((p.2 : ℝ) ^ 4) ≤ x := by
          have : (p.1 ^ 2 : ℝ) + (p.2 ^ 4 : ℝ) ≤ x := by exact_mod_cast hle
          nlinarith [sq_nonneg (p.1 : ℝ)]
        have h2 : (p.2 : ℝ) ^ 2 ≤ Real.sqrt x := by
          have hsq : ((p.2 : ℝ) ^ 2) ^ 2 ≤ x := by linarith [show ((p.2 : ℝ) ^ 2) ^ 2 = (p.2 : ℝ) ^ 4 by ring]
          calc
            (p.2 : ℝ) ^ 2 = Real.sqrt (((p.2 : ℝ) ^ 2) ^ 2) := (Real.sqrt_sq (sq_nonneg _)).symm
            _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hsq
        calc
          (p.2 : ℝ) = Real.sqrt ((p.2 : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg p.2)).symm
          _ ≤ Real.sqrt (Real.sqrt x) := Real.sqrt_le_sqrt h2
      exact ⟨⟨⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, hodd_p, hdvd, hcop_bd, hle⟩, hcop⟩, heq⟩
    · rintro ⟨⟨⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩, hodd_p, _, _, _⟩, hcop⟩, heq⟩
      exact ⟨⟨ha1, hb1, heq⟩, hcop, hodd_p⟩
  rw [hcount_eq]
  have hmob : ∀ p ∈ P_d,
      (if Nat.Coprime p.1 p.2 then (1 : ℝ) else 0) =
        ∑ k ∈ (Finset.Icc 1 B).filter (fun k => Odd k ∧ Nat.Coprime k d),
          if k ∣ p.1 ∧ k ∣ p.2 then (ArithmeticFunction.moebius k : ℝ) else 0 := by
    intro p hp
    simp only [P_d, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    set g := Nat.gcd p.1 p.2
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left p.2 hp.1.1.1
    have hg_odd : Odd g := by
      rw [Nat.odd_iff]
      by_contra h
      have h2g : 2 ∣ g := Nat.dvd_of_mod_eq_zero (by omega)
      have h2a : 2 ∣ p.1 := dvd_trans h2g (Nat.gcd_dvd_left p.1 p.2)
      have h2b : 2 ∣ p.2 := dvd_trans h2g (Nat.gcd_dvd_right p.1 p.2)
      have h2sum : 2 ∣ p.1 ^ 2 + p.2 ^ 4 :=
        dvd_add (dvd_pow h2a (by decide)) (dvd_pow h2b (by decide))
      rcases hp.2.1 with ⟨m, hm⟩
      rcases h2sum with ⟨t, ht⟩
      omega
    have hg_cop : Nat.Coprime g d := hp.2.2.2.1.coprime_dvd_left (Nat.gcd_dvd_right p.1 p.2)
    have hdiv_eq :
        ((Finset.Icc 1 B).filter (fun k => Odd k ∧ Nat.Coprime k d)).filter (fun k => k ∣ p.1 ∧ k ∣ p.2) =
          g.divisors := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨⟨_, _⟩, _⟩, hk1d, hk2d⟩
        exact ⟨Nat.dvd_gcd hk1d hk2d, Nat.ne_of_gt hg_pos⟩
      · rintro ⟨hkg, _⟩
        have hk1d : k ∣ p.1 := dvd_trans hkg (Nat.gcd_dvd_left p.1 p.2)
        have hk2d : k ∣ p.2 := dvd_trans hkg (Nat.gcd_dvd_right p.1 p.2)
        have hk1 : 1 ≤ k := Nat.pos_of_dvd_of_pos hkg hg_pos
        have hkB : k ≤ B := le_trans (Nat.le_of_dvd hp.1.2.1 hk2d) hp.1.2.2
        have hkodd : Odd k := by rcases hkg with ⟨m, hm⟩; exact (Nat.odd_mul.mp (by rwa [← hm])).1
        have hkcop : Nat.Coprime k d := hg_cop.coprime_dvd_left hkg
        exact ⟨⟨⟨hk1, hkB⟩, hkodd, hkcop⟩, hk1d, hk2d⟩
    rw [← Finset.sum_filter, hdiv_eq, sum_moebius_divisors_real g]
  rw [Finset.sum_congr rfl hmob, Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_Icc] at hk
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  exact_mod_cast card_P_d_filter_eq_fiScaledCongCount hx0 hk.1.1 hk.2.1 hk.2.2

private lemma abs_sum_fiScaledCongCount_err_le {x : ℝ} (hx : 4 ≤ x) {d : ℕ}
    (hd : Squarefree d) (hodd : Odd d) :
    let B : ℕ := ⌊Real.sqrt (Real.sqrt x)⌋₊
    let C_d : ℝ := ((rho d : ℝ) / (2 * (d : ℝ))) * ((Nat.totient d : ℝ) / (d : ℝ)) * fiIntegral * x ^ ((3 : ℝ) / 4)
    let Kset : Finset ℕ := (Finset.Icc 1 B).filter (fun k => Odd k ∧ Nat.Coprime k d)
    |∑ k ∈ Kset, (ArithmeticFunction.moebius k : ℝ) *
        ((fiScaledCongCount x d k : ℝ) - C_d * (1 / (k : ℝ) ^ 2))| ≤
      (2 * (rho d : ℝ) * Real.sqrt (Real.sqrt x) +
        (1 / 2) * ((rho d : ℝ) * (d.divisors.card : ℝ) / (d : ℝ)) * Real.sqrt x) * (Real.log x + 1) := by
  intro B C_d Kset
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd.ne_zero
  have hR_ge1 : 1 ≤ Real.sqrt (Real.sqrt x) := by
    have h1 : (1 : ℝ) ≤ Real.sqrt x := by rw [Real.le_sqrt (by norm_num) hx0]; linarith
    rw [Real.le_sqrt (by norm_num) (Real.sqrt_nonneg x)]; linarith
  have hB1 : 1 ≤ B := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have := Nat.lt_floor_add_one (Real.sqrt (Real.sqrt x))
    simp [B, h0] at this
    linarith)
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB1
  calc
    |∑ k ∈ Kset, (ArithmeticFunction.moebius k : ℝ) *
        ((fiScaledCongCount x d k : ℝ) - C_d * (1 / (k : ℝ) ^ 2))|
        ≤ ∑ k ∈ Kset, |(ArithmeticFunction.moebius k : ℝ) *
            ((fiScaledCongCount x d k : ℝ) - C_d * (1 / (k : ℝ) ^ 2))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Kset,
          (2 * (rho d : ℝ) * Real.sqrt (Real.sqrt x) +
            (1 / 2) * ((rho d : ℝ) * (d.divisors.card : ℝ) / (d : ℝ)) * Real.sqrt x) * ((1 : ℝ) / (k : ℝ)) := by
          refine Finset.sum_le_sum ?_
          intro k hk
          simp only [Kset, Finset.mem_filter, Finset.mem_Icc] at hk
          rw [abs_mul]
          have hmu := abs_moebius_le_one k
          have h1 := abs_fiScaledCongCount_sub_area_le hx1 hd_pos hodd hk.1.1 hk.2.2
          have h2 := abs_fiScaledCoprimeAreaSum_sub_le hx1 hd hk.1.1
          have hsplit :
              (fiScaledCongCount x d k : ℝ) - C_d * (1 / (k : ℝ) ^ 2) =
                ((fiScaledCongCount x d k : ℝ) - ((rho d : ℝ) / (2 * (d : ℝ))) * fiScaledCoprimeAreaSum x d k) +
                ((rho d : ℝ) / (2 * (d : ℝ))) *
                  (fiScaledCoprimeAreaSum x d k -
                    ((Nat.totient d : ℝ) / (d : ℝ)) * (1 / (k : ℝ) ^ 2) * fiIntegral * x ^ ((3 : ℝ) / 4)) := by
            dsimp only [C_d]; ring
          have herr :
              |(fiScaledCongCount x d k : ℝ) - C_d * (1 / (k : ℝ) ^ 2)| ≤
                2 * (rho d : ℝ) * (Real.sqrt (Real.sqrt x) / (k : ℝ)) +
                ((rho d : ℝ) / (2 * (d : ℝ))) * ((d.divisors.card : ℝ) * (Real.sqrt x / (k : ℝ))) := by
            rw [hsplit]
            calc
              |((fiScaledCongCount x d k : ℝ) - ((rho d : ℝ) / (2 * (d : ℝ))) * fiScaledCoprimeAreaSum x d k) +
                ((rho d : ℝ) / (2 * (d : ℝ))) *
                  (fiScaledCoprimeAreaSum x d k -
                    ((Nat.totient d : ℝ) / (d : ℝ)) * (1 / (k : ℝ) ^ 2) * fiIntegral * x ^ ((3 : ℝ) / 4))|
                  ≤ |(fiScaledCongCount x d k : ℝ) - ((rho d : ℝ) / (2 * (d : ℝ))) * fiScaledCoprimeAreaSum x d k| +
                    |((rho d : ℝ) / (2 * (d : ℝ))) *
                      (fiScaledCoprimeAreaSum x d k -
                        ((Nat.totient d : ℝ) / (d : ℝ)) * (1 / (k : ℝ) ^ 2) * fiIntegral * x ^ ((3 : ℝ) / 4))| :=
                    abs_add_le _ _
              _ = |(fiScaledCongCount x d k : ℝ) - ((rho d : ℝ) / (2 * (d : ℝ))) * fiScaledCoprimeAreaSum x d k| +
                    ((rho d : ℝ) / (2 * (d : ℝ))) *
                      |fiScaledCoprimeAreaSum x d k -
                        ((Nat.totient d : ℝ) / (d : ℝ)) * (1 / (k : ℝ) ^ 2) * fiIntegral * x ^ ((3 : ℝ) / 4)| := by
                    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (rho d : ℝ) / (2 * (d : ℝ)))]
              _ ≤ 2 * (rho d : ℝ) * (Real.sqrt (Real.sqrt x) / (k : ℝ)) +
                    ((rho d : ℝ) / (2 * (d : ℝ))) * ((d.divisors.card : ℝ) * (Real.sqrt x / (k : ℝ))) := by
                    have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (rho d : ℝ) / (2 * (d : ℝ)))
                    linarith
          have hrew :
              2 * (rho d : ℝ) * (Real.sqrt (Real.sqrt x) / (k : ℝ)) +
                ((rho d : ℝ) / (2 * (d : ℝ))) * ((d.divisors.card : ℝ) * (Real.sqrt x / (k : ℝ))) =
              (2 * (rho d : ℝ) * Real.sqrt (Real.sqrt x) +
                (1 / 2) * ((rho d : ℝ) * (d.divisors.card : ℝ) / (d : ℝ)) * Real.sqrt x) * ((1 : ℝ) / (k : ℝ)) := by
            ring
          rw [hrew] at herr
          nlinarith [abs_nonneg ((fiScaledCongCount x d k : ℝ) - C_d * (1 / (k : ℝ) ^ 2))]
    _ ≤ ∑ k ∈ Finset.Icc 1 B,
          (2 * (rho d : ℝ) * Real.sqrt (Real.sqrt x) +
            (1 / 2) * ((rho d : ℝ) * (d.divisors.card : ℝ) / (d : ℝ)) * Real.sqrt x) * ((1 : ℝ) / (k : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    _ = (2 * (rho d : ℝ) * Real.sqrt (Real.sqrt x) +
          (1 / 2) * ((rho d : ℝ) * (d.divisors.card : ℝ) / (d : ℝ)) * Real.sqrt x) *
          (∑ k ∈ Finset.Icc 1 B, (1 : ℝ) / (k : ℝ)) := by
          rw [← Finset.mul_sum]
    _ ≤ (2 * (rho d : ℝ) * Real.sqrt (Real.sqrt x) +
          (1 / 2) * ((rho d : ℝ) * (d.divisors.card : ℝ) / (d : ℝ)) * Real.sqrt x) * (Real.log (B : ℝ) + 1) := by
          exact mul_le_mul_of_nonneg_left (sum_Icc_one_div_le_log_add_one B hB1) (by positivity)
    _ ≤ (2 * (rho d : ℝ) * Real.sqrt (Real.sqrt x) +
          (1 / 2) * ((rho d : ℝ) * (d.divisors.card : ℝ) / (d : ℝ)) * Real.sqrt x) * (Real.log x + 1) := by
          have hB_le_x : (B : ℝ) ≤ x := by
            have hB_le_R : (B : ℝ) ≤ Real.sqrt (Real.sqrt x) := Nat.floor_le (Real.sqrt_nonneg _)
            have hR_le_s : Real.sqrt (Real.sqrt x) ≤ Real.sqrt x := by
              have h1x : 1 ≤ Real.sqrt x := by rw [Real.le_sqrt (by norm_num) hx0]; linarith
              have hsq : Real.sqrt x ≤ (Real.sqrt x) ^ 2 := by nlinarith
              calc
                Real.sqrt (Real.sqrt x) ≤ Real.sqrt ((Real.sqrt x) ^ 2) := Real.sqrt_le_sqrt hsq
                _ = Real.sqrt x := Real.sqrt_sq (Real.sqrt_nonneg x)
            have hs_le_x : Real.sqrt x ≤ x := by
              have hsq : x ≤ x ^ 2 := by nlinarith
              calc
                Real.sqrt x ≤ Real.sqrt (x ^ 2) := Real.sqrt_le_sqrt hsq
                _ = x := Real.sqrt_sq hx0
            linarith
          have hlog : Real.log (B : ℝ) ≤ Real.log x := Real.log_le_log hB_pos hB_le_x
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Individual Type I congruence error bound for any odd squarefree `d >= 1` and `x >= 4`:
`|fiCongCount x d - fiLocalDensity d * fiMainScale x| <=
  (2 * rho(d) * x^(1/4) + 3 * (rho(d) * tau(d) / d) * x^(1/2)) * (log x + 1)`. -/
theorem abs_fiCongCount_sub_main_le {x : ℝ} (hx : 4 ≤ x) {d : ℕ}
    (hd : Squarefree d) (hodd : Odd d) :
    |fiCongCount x d - fiLocalDensity d * fiMainScale x| ≤
      (2 * (rho d : ℝ) * Real.sqrt (Real.sqrt x) +
        3 * ((rho d : ℝ) * (d.divisors.card : ℝ) / (d : ℝ)) * Real.sqrt x) * (Real.log x + 1) := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd.ne_zero
  have hd_rpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  set B : ℕ := ⌊Real.sqrt (Real.sqrt x)⌋₊
  have hR_ge1 : 1 ≤ Real.sqrt (Real.sqrt x) := by
    have h1 : (1 : ℝ) ≤ Real.sqrt x := by rw [Real.le_sqrt (by norm_num) hx0]; linarith
    rw [Real.le_sqrt (by norm_num) (Real.sqrt_nonneg x)]; linarith
  have hB1 : 1 ≤ B := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have := Nat.lt_floor_add_one (Real.sqrt (Real.sqrt x))
    simp [B, h0] at this
    linarith)
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB1
  have hB_ge_half : Real.sqrt (Real.sqrt x) / 2 ≤ (B : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.sqrt (Real.sqrt x))
    have hB1r : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB1
    linarith
  have hfiInt_le1 : fiIntegral ≤ 1 := by
    unfold fiIntegral
    have h1 : ∫ t in (0 : ℝ)..1, fiKernel t ≤ ∫ _t in (0 : ℝ)..1, (1 : ℝ) := by
      refine intervalIntegral.integral_mono_on (by norm_num) (fiKernel_intervalIntegrable 0 1)
        intervalIntegrable_const ?_
      intro t ht
      unfold fiKernel
      have : 1 - t ^ 4 ≤ 1 := by nlinarith [pow_nonneg ht.1 4]
      calc
        Real.sqrt (1 - t ^ 4) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt this
        _ = 1 := Real.sqrt_one
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    linarith
  have hfiInt_nonneg : 0 ≤ fiIntegral := le_of_lt fiIntegral_pos
  rw [fiCongCount_eq_sum_moebius hx1]
  set C_d : ℝ := ((rho d : ℝ) / (2 * (d : ℝ))) * ((Nat.totient d : ℝ) / (d : ℝ)) * fiIntegral * x ^ ((3 : ℝ) / 4)
  set Kset : Finset ℕ := (Finset.Icc 1 B).filter (fun k => Odd k ∧ Nat.Coprime k d)
  set S_mu : ℝ := ∑ k ∈ Kset, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2
  set L_d : ℝ := (8 / Real.pi ^ 2) * ∏ p ∈ d.primeFactors, (1 - (1 : ℝ) / (p : ℝ) ^ 2)⁻¹
  have hmain_id : fiLocalDensity d * fiMainScale x = C_d * L_d := by
    rw [fiLocalDensity_eq_rho_mul_phi_inv hd hodd]
    unfold fiMainScale
    dsimp only [C_d, L_d]
    ring
  have hdecomp :
      (∑ k ∈ Kset, (ArithmeticFunction.moebius k : ℝ) * (fiScaledCongCount x d k : ℝ)) -
        fiLocalDensity d * fiMainScale x =
      (∑ k ∈ Kset, (ArithmeticFunction.moebius k : ℝ) *
        ((fiScaledCongCount x d k : ℝ) - C_d * (1 / (k : ℝ) ^ 2))) +
      C_d * (S_mu - L_d) := by
    rw [hmain_id]
    dsimp only [S_mu]
    rw [mul_sub, Finset.mul_sum]
    have hsub :
        (∑ k ∈ Kset, (ArithmeticFunction.moebius k : ℝ) *
          ((fiScaledCongCount x d k : ℝ) - C_d * (1 / (k : ℝ) ^ 2))) =
        (∑ k ∈ Kset, (ArithmeticFunction.moebius k : ℝ) * (fiScaledCongCount x d k : ℝ)) -
        (∑ k ∈ Kset, C_d * ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro k _
      ring
    rw [hsub]
    ring
  rw [hdecomp]
  have htri := abs_add_le
    (∑ k ∈ Kset, (ArithmeticFunction.moebius k : ℝ) *
      ((fiScaledCongCount x d k : ℝ) - C_d * (1 / (k : ℝ) ^ 2)))
    (C_d * (S_mu - L_d))
  -- Part 1: sum over k in Kset
  have hpart1 := abs_sum_fiScaledCongCount_err_le hx hd hodd
  -- Part 2: Mobius tail
  have hpart2 : |C_d * (S_mu - L_d)| ≤ 2 * ((rho d : ℝ) * (d.divisors.card : ℝ) / (d : ℝ)) * Real.sqrt x := by
    have hCd_nn : 0 ≤ C_d := by dsimp only [C_d]; positivity
    rw [abs_mul, abs_of_nonneg hCd_nn]
    have htail := abs_sum_odd_coprime_moebius_div_sq_sub_le hd hodd B hB1
    have hphi_le : (Nat.totient d : ℝ) / (d : ℝ) ≤ 1 := by
      rw [div_le_one hd_rpos]
      exact_mod_cast Nat.totient_le d
    have hdiv_ge1 : (1 : ℝ) ≤ (d.divisors.card : ℝ) := by
      have hmem : 1 ∈ d.divisors := Nat.mem_divisors.mpr ⟨one_dvd d, hd.ne_zero⟩
      exact_mod_cast Finset.one_le_card.mpr ⟨1, hmem⟩
    have hCd_le : C_d ≤ ((rho d : ℝ) / (2 * (d : ℝ))) * (Real.sqrt x * Real.sqrt (Real.sqrt x)) := by
      dsimp only [C_d]
      rw [sqrt_mul_sqrt_sqrt_eq_rpow hx0]
      have h1 : ((Nat.totient d : ℝ) / (d : ℝ)) * fiIntegral ≤ 1 := by nlinarith
      have h2 : 0 ≤ ((rho d : ℝ) / (2 * (d : ℝ))) * x ^ ((3 : ℝ) / 4) := by positivity
      calc
        ((rho d : ℝ) / (2 * (d : ℝ))) * ((Nat.totient d : ℝ) / (d : ℝ)) * fiIntegral * x ^ ((3 : ℝ) / 4)
            = (((rho d : ℝ) / (2 * (d : ℝ))) * x ^ ((3 : ℝ) / 4)) * (((Nat.totient d : ℝ) / (d : ℝ)) * fiIntegral) := by ring
        _ ≤ (((rho d : ℝ) / (2 * (d : ℝ))) * x ^ ((3 : ℝ) / 4)) * 1 := mul_le_mul_of_nonneg_left h1 h2
        _ = ((rho d : ℝ) / (2 * (d : ℝ))) * x ^ ((3 : ℝ) / 4) := mul_one _
    have hmul : C_d * |S_mu - L_d| ≤
        (((rho d : ℝ) / (2 * (d : ℝ))) * (Real.sqrt x * Real.sqrt (Real.sqrt x))) * (2 / (B : ℝ)) :=
      mul_le_mul hCd_le htail (abs_nonneg _) (by positivity)
    have hdiv_B : Real.sqrt (Real.sqrt x) / (B : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hB_pos]; linarith
    have hrew :
        (((rho d : ℝ) / (2 * (d : ℝ))) * (Real.sqrt x * Real.sqrt (Real.sqrt x))) * (2 / (B : ℝ)) =
          ((rho d : ℝ) / (d : ℝ)) * Real.sqrt x * (Real.sqrt (Real.sqrt x) / (B : ℝ)) := by ring
    rw [hrew] at hmul
    have hbd1 : ((rho d : ℝ) / (d : ℝ)) * Real.sqrt x * (Real.sqrt (Real.sqrt x) / (B : ℝ)) ≤
        2 * ((rho d : ℝ) / (d : ℝ)) * Real.sqrt x := by
      have hnn : 0 ≤ ((rho d : ℝ) / (d : ℝ)) * Real.sqrt x := by positivity
      nlinarith
    have hbd2 : 2 * ((rho d : ℝ) / (d : ℝ)) * Real.sqrt x ≤
        2 * ((rho d : ℝ) * (d.divisors.card : ℝ) / (d : ℝ)) * Real.sqrt x := by
      have hnn : 0 ≤ 2 * ((rho d : ℝ) / (d : ℝ)) * Real.sqrt x := by positivity
      have hrew2 : 2 * ((rho d : ℝ) * (d.divisors.card : ℝ) / (d : ℝ)) * Real.sqrt x =
          (2 * ((rho d : ℝ) / (d : ℝ)) * Real.sqrt x) * (d.divisors.card : ℝ) := by ring
      rw [hrew2]
      nlinarith
    linarith
  have hlog_ge0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hnn_term : 0 ≤ ((rho d : ℝ) * (d.divisors.card : ℝ) / (d : ℝ)) * Real.sqrt x := by positivity
  nlinarith

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
