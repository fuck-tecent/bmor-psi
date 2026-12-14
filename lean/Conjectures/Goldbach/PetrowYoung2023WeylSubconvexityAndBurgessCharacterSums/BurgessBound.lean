import Conjectures.Goldbach.PetrowYoung2023WeylSubconvexityAndBurgessCharacterSums.WeylPart
import Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars.BurgessAux

namespace Conjectures.Goldbach.PetrowYoungBurgessAux

open Finset BigOperators Real
open PostgrhPolyaVinogradovBurgessShortChars
open scoped Classical

noncomputable section

/- The divisor bound follows the proof in FixedModulusZeroClassSquare, which
   adapts the argument of Eric Naslund in GradedNear/BurgessReduction.lean. -/
private lemma divisor_factor_le {ε : ℝ} (hε : 0 < ε) {K : ℕ} (hK : (2 : ℝ) ^ (1 / ε) ≤ K)
    {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (a : ℝ) + 1 ≤
      (if p < K then max 1 (1 / ((2 : ℝ) ^ ε - 1)) else 1) * ((p : ℝ) ^ ε) ^ a := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  split_ifs with hpK
  · set b : ℝ := (2 : ℝ) ^ ε with hb
    have hb1 : 1 < b := Real.one_lt_rpow (by norm_num) hε
    have hbp : b ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by norm_num) hp2 hε.le
    set M := max 1 (1 / (b - 1)) with hM
    have hM1 : 1 ≤ M := le_max_left _ _
    have hb' : 0 < b - 1 := by linarith
    have hMb : 1 ≤ M * (b - 1) := by
      have h1 : 1 / (b - 1) ≤ M := le_max_right _ _
      calc (1 : ℝ) = 1 / (b - 1) * (b - 1) := by field_simp
        _ ≤ M * (b - 1) := by gcongr
    have hbern : 1 + (a : ℝ) * (b - 1) ≤ b ^ a := by
      have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ b - 1 by linarith) a
      simpa using h
    have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    calc (a : ℝ) + 1 ≤ M * (1 + a * (b - 1)) := by
          nlinarith [mul_nonneg ha (sub_nonneg.mpr hMb)]
      _ ≤ M * b ^ a := by gcongr
      _ ≤ M * ((p : ℝ) ^ ε) ^ a := by gcongr
  · have hpK' : K ≤ p := not_lt.mp hpK
    have h2 : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
      calc (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
            rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one]
        _ ≤ (p : ℝ) ^ ε := by
            apply Real.rpow_le_rpow (by positivity) _ hε.le
            exact hK.trans (by exact_mod_cast hpK')
    calc (a : ℝ) + 1 ≤ 2 ^ a := by
          have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 by norm_num) a
          norm_num at h
          linarith
      _ ≤ ((p : ℝ) ^ ε) ^ a := by gcongr
      _ = 1 * ((p : ℝ) ^ ε) ^ a := (one_mul _).symm

/-- The divisor bound `τ(n) ≪_ε n^ε`. -/
theorem card_divisors_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n ≠ 0 → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  set K : ℕ := ⌈(2 : ℝ) ^ (1 / ε)⌉₊
  have hK : (2 : ℝ) ^ (1 / ε) ≤ K := Nat.le_ceil _
  set M : ℝ := max 1 (1 / ((2 : ℝ) ^ ε - 1)) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  refine ⟨M ^ K, by positivity, fun n hn => ?_⟩
  set g : ℕ → ℝ := fun p => if p < K then M else 1 with hg
  have hτ : (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
    rw [Nat.card_divisors hn]
    push_cast
    rfl
  have hn' : (n : ℝ) ^ ε = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ (n.factorization p) := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn]
    push_cast
    rw [← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Real.rpow_pow_comm (by positivity)]
  have hgK : ∏ p ∈ n.primeFactors, g p ≤ M ^ K := by
    have h1 : ∏ p ∈ n.primeFactors, g p = M ^ (n.primeFactors.filter (· < K)).card := by
      simp only [hg]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    rw [h1]
    apply pow_le_pow_right₀ hM1
    calc (n.primeFactors.filter (· < K)).card ≤ (Finset.range K).card := by
          apply Finset.card_le_card
          intro p hp
          simp only [Finset.mem_filter] at hp
          simpa using hp.2
      _ = K := Finset.card_range K
  calc (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := hτ
    _ ≤ ∏ p ∈ n.primeFactors, (g p * ((p : ℝ) ^ ε) ^ (n.factorization p)) := by
        apply Finset.prod_le_prod₀ (fun p _ => by positivity)
        intro p hp
        exact divisor_factor_le hε hK (Nat.prime_of_mem_primeFactors hp) _
    _ = (∏ p ∈ n.primeFactors, g p) * (n : ℝ) ^ ε := by rw [Finset.prod_mul_distrib, hn']
    _ ≤ M ^ K * (n : ℝ) ^ ε := by gcongr


/- The Möbius decomposition is adapted from PolyaVinogradov.polya_vinogradov. -/
private theorem charSum_conductor_decomposition {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (M N : ℕ) :
    (∑ n ∈ Finset.Icc (M + 1) (M + N), χ (n : ZMod q)) =
      ∑ k ∈ (q / χ.conductor).divisors,
        (ArithmeticFunction.moebius k : ℂ) * χ.primitiveCharacter (k : ZMod χ.conductor) *
          ∑ m ∈ Finset.Icc (M / k + 1) (M / k + ((M + N) / k - M / k)),
            χ.primitiveCharacter (m : ZMod χ.conductor) := by
  set d : ℕ := χ.conductor
  have hd_dvd : d ∣ q := χ.conductor_dvd_level
  have hd_ne0 : d ≠ 0 := χ.conductor_ne_zero
  have : NeZero d := ⟨hd_ne0⟩
  set r : ℕ := q / d
  have hq_eq : q = d * r := (Nat.mul_div_cancel' hd_dvd).symm
  have hr1 : 1 ≤ r := by
    have hq0 : 0 < q := NeZero.pos q
    exact Nat.div_pos (Nat.le_of_dvd hq0 hd_dvd) (by omega)
  set χ₀ : DirichletCharacter ℂ d := χ.primitiveCharacter
  have hmoebius_sum : ∀ m : ℕ, 1 ≤ m →
      ∑ k ∈ m.divisors, (ArithmeticFunction.moebius k : ℂ) = if m = 1 then 1 else 0 := by
    intro m _hm
    have h1 := congrArg (fun f : ArithmeticFunction ℤ => (f m : ℂ)) ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.coe_mul_zeta_apply] at h1
    push_cast at h1
    simpa [ArithmeticFunction.one_apply] using h1
  have hchar_eq : ∀ n : ℕ, χ (n : ZMod q) =
      (∑ k ∈ r.divisors, if k ∣ n then (ArithmeticFunction.moebius k : ℂ) else 0) *
        χ₀ (n : ZMod d) := by
    intro n
    by_cases hcop_q : Nat.Coprime n q
    · have hcop_d : Nat.Coprime n d := hcop_q.coprime_dvd_right hd_dvd
      have hr_dvd : r ∣ q := ⟨d, by rw [hq_eq, mul_comm]⟩
      have hcop_r : Nat.Coprime n r := hcop_q.coprime_dvd_right hr_dvd
      have hχ_eq : χ (n : ZMod q) = χ₀ (n : ZMod d) := by
        rw [← χ.changeLevel_primitiveCharacter]
        simpa [χ₀] using
          DirichletCharacter.changeLevel_eq_cast_of_dvd' χ.primitiveCharacter hd_dvd
            (Nat.isCoprime_iff_coprime.mpr hcop_q)
      have hm_sum : (∑ k ∈ r.divisors,
          if k ∣ n then (ArithmeticFunction.moebius k : ℂ) else 0) = 1 := by
        have hflt : (∑ k ∈ r.divisors, if k ∣ n then (ArithmeticFunction.moebius k : ℂ) else 0) =
            ∑ k ∈ (Nat.gcd n r).divisors, (ArithmeticFunction.moebius k : ℂ) := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext k
          simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
          constructor
          · rintro ⟨⟨hkr, _⟩, hkn⟩
            exact ⟨⟨hkn, hkr⟩, by omega⟩
          · rintro ⟨⟨hkn, hkr⟩, _⟩
            exact ⟨⟨hkr, by omega⟩, hkn⟩
        rw [hflt, hcop_r.gcd_eq_one, Nat.divisors_one, Finset.sum_singleton,
          ArithmeticFunction.moebius_apply_one, Int.cast_one]
      rw [hm_sum, one_mul, hχ_eq]
    · have hnonunit_q : ¬ IsUnit (n : ZMod q) := fun h => hcop_q ((ZMod.isUnit_iff_coprime n q).mp h)
      have hlhs : χ (n : ZMod q) = 0 := MulChar.map_nonunit _ hnonunit_q
      rw [hlhs]
      by_cases hcop_d : Nat.Coprime n d
      · have hnot_r : ¬ Nat.Coprime n r := by
          intro hcop_r
          exact hcop_q (hq_eq ▸ hcop_d.mul_right hcop_r)
        have hgcd_pos : 1 ≤ Nat.gcd n r := Nat.gcd_pos_of_pos_right n (by omega)
        have hgcd_ne1 : Nat.gcd n r ≠ 1 := hnot_r
        have hm_sum : (∑ k ∈ r.divisors,
            if k ∣ n then (ArithmeticFunction.moebius k : ℂ) else 0) = 0 := by
          have hflt : (∑ k ∈ r.divisors, if k ∣ n then (ArithmeticFunction.moebius k : ℂ) else 0) =
              ∑ k ∈ (Nat.gcd n r).divisors, (ArithmeticFunction.moebius k : ℂ) := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext k
            simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
            constructor
            · rintro ⟨⟨hkr, _⟩, hkn⟩
              exact ⟨⟨hkn, hkr⟩, by omega⟩
            · rintro ⟨⟨hkn, hkr⟩, _⟩
              exact ⟨⟨hkr, by omega⟩, hkn⟩
          rw [hflt, hmoebius_sum _ hgcd_pos]
          simp only [hgcd_ne1, ↓reduceIte]
        rw [hm_sum, zero_mul]
      · have hnonunit_d : ¬ IsUnit (n : ZMod d) := fun h => hcop_d ((ZMod.isUnit_iff_coprime n d).mp h)
        have hχ₀_0 : χ₀ (n : ZMod d) = 0 := MulChar.map_nonunit _ hnonunit_d
        rw [hχ₀_0, mul_zero]
  change (∑ n ∈ Finset.Icc (M + 1) (M + N), χ (n : ZMod q)) =
      ∑ k ∈ r.divisors, (ArithmeticFunction.moebius k : ℂ) * χ₀ (k : ZMod d) *
        ∑ m ∈ Finset.Icc (M / k + 1) (M / k + ((M + N) / k - M / k)), χ₀ (m : ZMod d)
  suffices hsum_eq : (∑ n ∈ Finset.Icc (M + 1) (M + N), χ (n : ZMod q)) =
      ∑ k ∈ r.divisors, (ArithmeticFunction.moebius k : ℂ) * χ₀ (k : ZMod d) *
        ∑ m ∈ Finset.Icc (M / k + 1) (M / k + ((M + N) / k - M / k)), χ₀ (m : ZMod d) from hsum_eq
  · simp_rw [hchar_eq, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_pos : 0 < k := Nat.pos_of_mem_divisors hk
    have hite : (∑ x ∈ Finset.Icc (M + 1) (M + N),
        (if k ∣ x then (ArithmeticFunction.moebius k : ℂ) else 0) * χ₀ (x : ZMod d)) =
        ∑ x ∈ (Finset.Icc (M + 1) (M + N)).filter (fun n => k ∣ n),
          (ArithmeticFunction.moebius k : ℂ) * χ₀ (x : ZMod d) := by
      simp_rw [ite_mul, zero_mul, Finset.sum_filter]
    rw [hite]
    have hbij : (Finset.Icc (M + 1) (M + N)).filter (fun n => k ∣ n) =
        (Finset.Icc (M / k + 1) (M / k + ((M + N) / k - M / k))).map
          ⟨fun m => k * m, fun a b h => mul_left_cancel₀ hk_pos.ne' h⟩ := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_map]
      constructor
      · rintro ⟨⟨hn1, hn2⟩, ⟨m, rfl⟩⟩
        have hm1 : M / k + 1 ≤ m := by
          have : M < k * m := by omega
          rw [Nat.add_one_le_iff]
          exact Nat.div_lt_of_lt_mul (by omega)
        have hm2 : m ≤ (M + N) / k := Nat.le_div_iff_mul_le hk_pos |>.mpr (by rw [mul_comm]; omega)
        have hle : M / k ≤ (M + N) / k := Nat.div_le_div_right (by omega)
        exact ⟨m, ⟨hm1, by omega⟩, rfl⟩
      · rintro ⟨m, ⟨hm1, hm2⟩, rfl⟩
        have hle : M / k ≤ (M + N) / k := Nat.div_le_div_right (by omega)
        have hm2' : m ≤ (M + N) / k := by omega
        have hkm2 : k * m ≤ M + N := by
          calc k * m ≤ k * ((M + N) / k) := Nat.mul_le_mul_left k hm2'
            _ ≤ M + N := Nat.mul_div_le (M + N) k
        have hkm1 : M + 1 ≤ k * m := by
          have hlt : M < k * (M / k + 1) := Nat.lt_mul_div_succ M hk_pos
          have : k * (M / k + 1) ≤ k * m := Nat.mul_le_mul_left k hm1
          omega
        exact ⟨⟨hkm1, hkm2⟩, ⟨m, rfl⟩⟩
    rw [hbij, Finset.sum_map, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    change (ArithmeticFunction.moebius k : ℂ) * χ₀ ((k * m : ℕ) : ZMod d) =
      (ArithmeticFunction.moebius k : ℂ) * χ₀ (k : ZMod d) * χ₀ (m : ZMod d)
    rw [Nat.cast_mul, map_mul, mul_assoc]

theorem interval_bound_of_primitive (admissible : ℕ → Prop)
    (hdiv : ∀ {d q : ℕ}, d ∣ q → admissible q → admissible d)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hprim : ∀ δ : ℝ, 0 < δ →
      ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        2 ≤ q → admissible q → χ.IsPrimitive →
        ∀ M H : ℕ, 1 ≤ H →
          ‖∑ n ∈ Finset.Icc (M + 1) (M + H), χ (n : ZMod q)‖ ≤
            C * (H : ℝ) ^ α * (q : ℝ) ^ (β + δ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      admissible q → χ ≠ 1 → ∀ M H : ℕ, 1 ≤ H →
        ‖∑ n ∈ Finset.Icc (M + 1) (M + H), χ (n : ZMod q)‖ ≤
          C * (H : ℝ) ^ α * (q : ℝ) ^ (β + ε) := by
  obtain ⟨C, hC, hCprim⟩ := hprim (ε / 2) (by positivity)
  obtain ⟨D, hD, hDdiv⟩ := card_divisors_le_rpow (show 0 < ε / 2 by positivity)
  refine ⟨D * C, by positivity, ?_⟩
  intro q _ χ hq hχ M H _hH
  set d := χ.conductor
  set s := q / d
  have hd : d ∣ q := χ.conductor_dvd_level
  have hdpos : 0 < d := Nat.pos_of_ne_zero χ.conductor_ne_zero
  have hqpos : 0 < q := NeZero.pos _
  have hdle : d ≤ q := Nat.le_of_dvd hqpos hd
  have hspos : 0 < s := Nat.div_pos hdle hdpos
  have hdne : d ≠ 1 := fun he => hχ ((χ.eq_one_iff_conductor_eq_one).mpr he)
  have hd2 : 2 ≤ d := by omega
  have hsle : s ≤ q := Nat.div_le_self _ _
  have hqr : (0 : ℝ) < q := by exact_mod_cast hqpos
  let : NeZero d := ⟨hdpos.ne'⟩
  rw [charSum_conductor_decomposition]
  change ‖∑ k ∈ s.divisors, (ArithmeticFunction.moebius k : ℂ) *
      χ.primitiveCharacter (k : ZMod d) *
      ∑ m ∈ Finset.Icc (M / k + 1) (M / k + ((M + H) / k - M / k)),
        χ.primitiveCharacter (m : ZMod d)‖ ≤ _
  let B := C * (H : ℝ) ^ α * (q : ℝ) ^ (β + ε / 2)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hterm (k : ℕ) (hk : k ∈ s.divisors) :
      ‖(ArithmeticFunction.moebius k : ℂ) * χ.primitiveCharacter (k : ZMod d) *
        ∑ m ∈ Finset.Icc (M / k + 1) (M / k + ((M + H) / k - M / k)),
          χ.primitiveCharacter (m : ZMod d)‖ ≤ B := by
    let L := (M + H) / k - M / k
    change ‖(ArithmeticFunction.moebius k : ℂ) * χ.primitiveCharacter (k : ZMod d) *
      ∑ m ∈ Finset.Icc (M / k + 1) (M / k + L), χ.primitiveCharacter (m : ZMod d)‖ ≤ B
    have hkpos : 0 < k := Nat.pos_of_mem_divisors hk
    have hL : L ≤ H := by
      have hprod : H ≤ H * k := by simpa using Nat.mul_le_mul_left H hkpos
      have h1 : (M + H) / k ≤ (M + H * k) / k :=
        Nat.div_le_div_right (Nat.add_le_add_left hprod M)
      rw [Nat.add_mul_div_right _ _ hkpos] at h1
      dsimp [L]
      omega
    by_cases hLzero : L = 0
    · have hIcc : Finset.Icc (M / k + 1) (M / k + L) = ∅ := by
        apply Finset.Icc_eq_empty
        omega
      simpa [hIcc] using hB
    have hLpos : 1 ≤ L := by omega
    have hp := hCprim d χ.primitiveCharacter hd2 (hdiv hd hq)
      χ.primitiveCharacter_isPrimitive (M / k) L hLpos
    have hμ : ‖(ArithmeticFunction.moebius k : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := k))
    have hχnorm : ‖χ.primitiveCharacter (k : ZMod d)‖ ≤ 1 :=
      DirichletCharacter.norm_le_one _ _
    rw [norm_mul, norm_mul]
    calc
      _ ≤ 1 * 1 * ‖∑ m ∈ Finset.Icc (M / k + 1) (M / k + L),
          χ.primitiveCharacter (m : ZMod d)‖ := by gcongr
      _ ≤ C * (L : ℝ) ^ α * (d : ℝ) ^ (β + ε / 2) := by simpa using hp
      _ ≤ B := by
        dsimp [B]
        gcongr
  calc
    _ ≤ ∑ k ∈ s.divisors, _ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ s.divisors, B := Finset.sum_le_sum hterm
    _ = (s.divisors.card : ℝ) * B := by simp
    _ ≤ (D * (q : ℝ) ^ (ε / 2)) * B := by
      apply mul_le_mul_of_nonneg_right _ hB
      refine (hDdiv s hspos.ne').trans ?_
      gcongr
    _ = D * C * (H : ℝ) ^ α * (q : ℝ) ^ (β + ε) := by
      dsimp [B]
      rw [show (q : ℝ) ^ (β + ε) = (q : ℝ) ^ (ε / 2) * (q : ℝ) ^ (β + ε / 2) by
        rw [← Real.rpow_add hqr]
        congr 1
        ring]
      ring

theorem burgess_of_primitive {r : ℕ} (hr : 1 ≤ r)
    (moduli : ℕ → Prop)
    (hdiv : ∀ {d q : ℕ}, d ∣ q → moduli q → moduli d)
    (hprim : ∀ δ : ℝ, 0 < δ →
      ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        2 ≤ q → moduli q → χ.IsPrimitive →
        ∀ M H : ℕ, 1 ≤ H →
          ‖∑ n ∈ Finset.Icc (M + 1) (M + H), χ (n : ZMod q)‖ ≤
            C * (H : ℝ) ^ (1 - 1 / (r : ℝ)) *
              (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + δ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q M H : ℕ) (χ : ℕ → ℂ),
      2 ≤ q → 1 ≤ H → moduli q →
      χ 1 = 1 → (∀ n : ℕ, ¬Nat.Coprime n q → χ n = 0) →
      (∀ m n : ℕ, χ (m * n) = χ m * χ n) → (∀ n : ℕ, χ (n + q) = χ n) →
      (∃ n : ℕ, Nat.Coprime n q ∧ χ n ≠ 1) →
      ‖∑ n ∈ Finset.Icc (M + 1) (M + H), χ n‖ ≤
        C * (H : ℝ) ^ (1 - 1 / (r : ℝ)) *
          (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε) := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hrpos : (0 : ℝ) < r := by linarith
  have hα : 0 ≤ 1 - 1 / (r : ℝ) := by
    apply sub_nonneg.mpr
    rw [div_le_iff₀ hrpos, one_mul]
    exact hr1
  have hβ : 0 ≤ ((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) := by positivity
  obtain ⟨C, hC, hbound⟩ := interval_bound_of_primitive moduli (@hdiv) hα hβ hprim hε
  refine ⟨C, hC, ?_⟩
  intro q M H χ hq hH hadm h1 hzero hmul hper hne
  let : NeZero q := ⟨by omega⟩
  let ψ := toChar h1 hzero hmul hper
  have hψ : ψ ≠ 1 := toChar_ne_one h1 hzero hmul hper hne
  simpa only [ψ, toChar_apply] using hbound q ψ hadm hψ M H hH

/- The multiplicity and shift estimates adapt BurgessAux and Burgess from
   PostgrhPolyaVinogradovBurgessShortChars to arbitrary moduli. -/
private def burgessPrimes (q A : ℕ) : Finset ℕ :=
  (Finset.Icc (A / 2 + 1) A).filter (fun p => p.Prime ∧ p.Coprime q)

private lemma composite_prime_density :
    ∃ (A₀ : ℕ) (Q : ℝ), 1000 ≤ A₀ ∧
      ∀ {q A : ℕ}, 2 ≤ q → Q ≤ (q : ℝ) → A₀ ≤ A →
        (q : ℝ) ^ (1 / 8 : ℝ) ≤ (A : ℝ) → A ≤ q →
        (A : ℝ) / (20 * Real.log (q : ℝ)) ≤ (burgessPrimes q A).card := by
  obtain ⟨A₀, hA₀, hP⟩ := exists_dyadic_primes_lower_bound
  obtain ⟨D, hD, hDdiv⟩ := card_divisors_le_rpow (show 0 < (1 / 32 : ℝ) by norm_num)
  refine ⟨A₀, (640 * D) ^ (16 : ℝ), hA₀, ?_⟩
  intro q A hq hQ hA₀A hqA hAq
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hApos : (0 : ℝ) < A := by exact_mod_cast (show 0 < A by omega)
  have hqlog : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < q by omega))
  have hAlog : 0 < Real.log (A : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < A by omega))
  have hlogcmp : Real.log (A : ℝ) ≤ Real.log (q : ℝ) :=
    Real.log_le_log hApos (by exact_mod_cast hAq)
  have hq16 : 640 * D ≤ (q : ℝ) ^ (1 / 16 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hQ (by norm_num : (0 : ℝ) ≤ 1 / 16)
    rwa [← Real.rpow_mul (by positivity), show (16 : ℝ) * (1 / 16) = 1 by norm_num,
      Real.rpow_one] at h
  have hlog : Real.log (q : ℝ) ≤ (q : ℝ) ^ (1 / 32 : ℝ) / (1 / 32 : ℝ) :=
    log_le_rpow_div_of_pos hqpos (by norm_num)
  let P := (Finset.Icc (A / 2 + 1) A).filter Nat.Prime
  let G := burgessPrimes q A
  let B := P.filter (fun p => ¬p.Coprime q)
  have hPG : P = G ∪ B := by
    ext p
    simp only [P, G, B, burgessPrimes, Finset.mem_filter, Finset.mem_union]
    tauto
  have hdis : Disjoint G B := by
    rw [Finset.disjoint_left]
    intro p hg hb
    exact (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp hg).2.2
  have hcards : (P.card : ℝ) = (G.card : ℝ) + (B.card : ℝ) := by
    rw [hPG, Finset.card_union_of_disjoint hdis, Nat.cast_add]
  have hB : (B.card : ℝ) ≤ D * (q : ℝ) ^ (1 / 32 : ℝ) := by
    refine le_trans ?_ (hDdiv q (by omega))
    exact_mod_cast Finset.card_le_card (show B ⊆ q.divisors by
      intro p hp
      have h := Finset.mem_filter.mp hp
      have hprime := (Finset.mem_filter.mp h.1).2
      exact Nat.mem_divisors.mpr ⟨hprime.dvd_iff_not_coprime.mpr h.2, by omega⟩)
  have hBsmall : (B.card : ℝ) ≤ (A : ℝ) / (20 * Real.log (q : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    calc
      (B.card : ℝ) * (20 * Real.log (q : ℝ))
        ≤ D * (q : ℝ) ^ (1 / 32 : ℝ) *
            (20 * ((q : ℝ) ^ (1 / 32 : ℝ) / (1 / 32 : ℝ))) := by gcongr
      _ = (640 * D) * (q : ℝ) ^ (1 / 16 : ℝ) := by
          rw [show (1 / 16 : ℝ) = 1 / 32 + 1 / 32 by norm_num, Real.rpow_add hqpos]
          ring
      _ ≤ (q : ℝ) ^ (1 / 16 : ℝ) * (q : ℝ) ^ (1 / 16 : ℝ) := by gcongr
      _ = (q : ℝ) ^ (1 / 8 : ℝ) := by rw [← Real.rpow_add hqpos]; congr 1; norm_num
      _ ≤ A := hqA
  have hP' : (A : ℝ) / (10 * Real.log (q : ℝ)) ≤ P.card := by
    refine le_trans ?_ (hP A hA₀A)
    gcongr
  have hdouble : (A : ℝ) / (10 * Real.log (q : ℝ)) =
      2 * ((A : ℝ) / (20 * Real.log (q : ℝ))) := by ring
  rw [hdouble, hcards] at hP'
  linarith

private lemma inv_mul_primeShift {q p : ℕ} (hcop : p.Coprime q) :
    (p : ZMod q)⁻¹ * (p : ZMod q) = 1 := by
  rw [mul_comm, ZMod.coe_mul_inv_eq_one _ hcop]

private lemma composite_off_diag_fiber_le {q M N A p₁ p₂ : ℕ} [NeZero q]
    (hc₁ : p₁.Coprime q) (hc₂ : p₂.Coprime q)
    (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂) (hne : p₁ ≠ p₂)
    (hp₁_lo : A / 2 + 1 ≤ p₁) (hp₁_hi : p₁ ≤ A) (hp₂_hi : p₂ ≤ A)
    (h2AN : 2 * A * N < q) (h2A_le_N : 2 * A ≤ N) :
    let F := (Finset.Icc (M + 1) (M + N) ×ˢ Finset.Icc (M + 1) (M + N)).filter fun nn =>
      (nn.1 : ZMod q) * (p₁ : ZMod q)⁻¹ = (nn.2 : ZMod q) * (p₂ : ZMod q)⁻¹
    A * F.card ≤ 3 * N := by
  intro F
  have hcop : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁ hp₂).mpr hne
  by_cases hemp : F.Nonempty
  · obtain ⟨a₀, ha₀⟩ := hemp
    have ha₀_mem := Finset.mem_filter.mp ha₀
    have ha₀_1 := Finset.mem_Icc.mp (Finset.mem_product.mp ha₀_mem.1).1
    have ha₀_2 := Finset.mem_Icc.mp (Finset.mem_product.mp ha₀_mem.1).2
    have hcross : ∀ c ∈ F, (p₂ : ZMod q) * (c.1 : ZMod q) = (p₁ : ZMod q) * (c.2 : ZMod q) := by
      intro c hc
      have h1 := (Finset.mem_filter.mp hc).2
      have hmul := congrArg (fun z => z * ((p₁ : ZMod q) * (p₂ : ZMod q))) h1
      calc
        (p₂ : ZMod q) * (c.1 : ZMod q)
          = (c.1 : ZMod q) * (p₁ : ZMod q)⁻¹ * ((p₁ : ZMod q) * (p₂ : ZMod q)) := by
              rw [← mul_assoc, mul_assoc (c.1 : ZMod q), inv_mul_primeShift hc₁, mul_one, mul_comm]
        _ = (c.2 : ZMod q) * (p₂ : ZMod q)⁻¹ * ((p₁ : ZMod q) * (p₂ : ZMod q)) := hmul
        _ = (p₁ : ZMod q) * (c.2 : ZMod q) := by
              have : (c.2 : ZMod q) * (p₂ : ZMod q)⁻¹ * ((p₁ : ZMod q) * (p₂ : ZMod q)) =
                  (p₁ : ZMod q) * (c.2 : ZMod q) * ((p₂ : ZMod q)⁻¹ * (p₂ : ZMod q)) := by ring
              rw [this, inv_mul_primeShift hc₂, mul_one]
    have hrel : ∀ a ∈ F,
        (p₂ : ℤ) * ((a.1 : ℤ) - (a₀.1 : ℤ)) = (p₁ : ℤ) * ((a.2 : ℤ) - (a₀.2 : ℤ)) := by
      intro a ha
      have ha_mem := Finset.mem_filter.mp ha
      have ha_1 := Finset.mem_Icc.mp (Finset.mem_product.mp ha_mem.1).1
      have ha_2 := Finset.mem_Icc.mp (Finset.mem_product.mp ha_mem.1).2
      have hmod0 : (((p₂ : ℤ) * ((a.1 : ℤ) - (a₀.1 : ℤ)) -
          (p₁ : ℤ) * ((a.2 : ℤ) - (a₀.2 : ℤ)) : ℤ) : ZMod q) = 0 := by
        push_cast
        have hc1 := hcross a ha
        have hc0 := hcross a₀ ha₀
        linear_combination hc1 - hc0
      have hdvd : (q : ℤ) ∣ (p₂ : ℤ) * ((a.1 : ℤ) - (a₀.1 : ℤ)) -
          (p₁ : ℤ) * ((a.2 : ℤ) - (a₀.2 : ℤ)) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hmod0
      have hsmall : |(p₂ : ℤ) * ((a.1 : ℤ) - (a₀.1 : ℤ)) -
          (p₁ : ℤ) * ((a.2 : ℤ) - (a₀.2 : ℤ))| < (q : ℤ) := by
        have hd1 : |(a.1 : ℤ) - (a₀.1 : ℤ)| ≤ (N : ℤ) := by rw [abs_le]; constructor <;> omega
        have hd2 : |(a.2 : ℤ) - (a₀.2 : ℤ)| ≤ (N : ℤ) := by rw [abs_le]; constructor <;> omega
        have hp1A : (p₁ : ℤ) ≤ (A : ℤ) := by exact_mod_cast hp₁_hi
        have hp2A : (p₂ : ℤ) ≤ (A : ℤ) := by exact_mod_cast hp₂_hi
        have h2AN_Z : 2 * (A : ℤ) * (N : ℤ) < (q : ℤ) := by exact_mod_cast h2AN
        calc
          |(p₂ : ℤ) * ((a.1 : ℤ) - (a₀.1 : ℤ)) - (p₁ : ℤ) * ((a.2 : ℤ) - (a₀.2 : ℤ))|
            ≤ |(p₂ : ℤ) * ((a.1 : ℤ) - (a₀.1 : ℤ))| + |(p₁ : ℤ) * ((a.2 : ℤ) - (a₀.2 : ℤ))| :=
              abs_sub _ _
          _ = (p₂ : ℤ) * |(a.1 : ℤ) - (a₀.1 : ℤ)| + (p₁ : ℤ) * |(a.2 : ℤ) - (a₀.2 : ℤ)| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg p₂ : (0 : ℤ) ≤ (p₂ : ℤ)),
                abs_of_nonneg (Nat.cast_nonneg p₁ : (0 : ℤ) ≤ (p₁ : ℤ))]
          _ ≤ (A : ℤ) * (N : ℤ) + (A : ℤ) * (N : ℤ) := by gcongr
          _ < (q : ℤ) := by linarith
      rcases hdvd with ⟨k, hk⟩
      have hk0 : k = 0 := by
        by_contra hkne
        have h1 : 1 ≤ |k| := Int.one_le_abs hkne
        have h2 : (q : ℤ) ≤ |(p₂ : ℤ) * ((a.1 : ℤ) - (a₀.1 : ℤ)) -
            (p₁ : ℤ) * ((a.2 : ℤ) - (a₀.2 : ℤ))| := by
          rw [hk, abs_mul, abs_of_pos (by exact_mod_cast NeZero.pos q)]
          nlinarith
        omega
      rw [hk0, mul_zero] at hk
      linarith
    have hcard_le : F.card ≤ N / p₁ + 1 := by
      let f_idx : ℕ × ℕ → ℕ := fun a => (a.1 - (M + 1)) / p₁
      have hmaps : Set.MapsTo f_idx F (Finset.range (N / p₁ + 1)) := by
        intro a ha
        rw [Finset.mem_coe, Finset.mem_range]
        have ha_1 := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp ha).1).1
        have hdiv : (a.1 - (M + 1)) / p₁ ≤ N / p₁ := Nat.div_le_div_right (by omega)
        dsimp [f_idx]; omega
      have hinj : Set.InjOn f_idx F := by
        intro a ha b hb hab
        have ha_1 := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp ha).1).1
        have hb_1 := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hb).1).1
        have hsub : (p₂ : ℤ) * ((a.1 : ℤ) - (b.1 : ℤ)) =
            (p₁ : ℤ) * ((a.2 : ℤ) - (b.2 : ℤ)) := by linarith [hrel a ha, hrel b hb]
        have hdvd1 : (p₁ : ℤ) ∣ (p₂ : ℤ) * ((a.1 : ℤ) - (b.1 : ℤ)) := ⟨(a.2 : ℤ) - (b.2 : ℤ), hsub⟩
        have hdvd_ab : (p₁ : ℤ) ∣ (a.1 : ℤ) - (b.1 : ℤ) :=
          (Nat.isCoprime_iff_coprime.mpr hcop).dvd_of_dvd_mul_left hdvd1
        have hmod_eq : Nat.mod (a.1 - (M + 1)) p₁ = Nat.mod (b.1 - (M + 1)) p₁ := by
          have ha1 : M + 1 ≤ a.1 := ha_1.1
          have hb1 : M + 1 ≤ b.1 := hb_1.1
          have hdiff : ((a.1 - (M + 1) : ℕ) : ℤ) - ((b.1 - (M + 1) : ℕ) : ℤ) =
              (a.1 : ℤ) - (b.1 : ℤ) := by omega
          rw [← hdiff] at hdvd_ab
          have hZ : ((a.1 - (M + 1) : ℕ) : ZMod p₁) = ((b.1 - (M + 1) : ℕ) : ZMod p₁) := by
            apply sub_eq_zero.mp
            have hcast : (((a.1 - (M + 1) : ℕ) : ZMod p₁) - ((b.1 - (M + 1) : ℕ) : ZMod p₁)) =
                ((((a.1 - (M + 1) : ℕ) : ℤ) - ((b.1 - (M + 1) : ℕ) : ℤ) : ℤ) : ZMod p₁) := by
              push_cast; rfl
            rw [hcast, ZMod.intCast_zmod_eq_zero_iff_dvd]
            exact hdvd_ab
          exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp hZ
        have hn1_eq : a.1 = b.1 := by
          have ha1 : M + 1 ≤ a.1 := ha_1.1
          have hb1 : M + 1 ≤ b.1 := hb_1.1
          have h1 := Nat.div_add_mod (a.1 - (M + 1)) p₁
          have h2 := Nat.div_add_mod (b.1 - (M + 1)) p₁
          change p₁ * ((a.1 - (M + 1)) / p₁) + Nat.mod (a.1 - (M + 1)) p₁ =
            a.1 - (M + 1) at h1
          change p₁ * ((b.1 - (M + 1)) / p₁) + Nat.mod (b.1 - (M + 1)) p₁ =
            b.1 - (M + 1) at h2
          dsimp [f_idx] at hab
          rw [hab, hmod_eq] at h1
          omega
        have hn2_eq : a.2 = b.2 := by
          rw [hn1_eq, sub_self, mul_zero] at hsub
          have hp1_ne : (p₁ : ℤ) ≠ 0 := by exact_mod_cast hp₁.ne_zero
          have : (a.2 : ℤ) - (b.2 : ℤ) = 0 := (mul_eq_zero.mp hsub.symm).resolve_left hp1_ne
          omega
        exact Prod.ext hn1_eq hn2_eq
      have hle := Finset.card_le_card_of_injOn f_idx hmaps hinj
      rwa [Finset.card_range] at hle
    have hA_le_2p : A ≤ 2 * p₁ := by omega
    calc
      A * F.card ≤ (2 * p₁) * (N / p₁ + 1) := Nat.mul_le_mul hA_le_2p hcard_le
      _ = 2 * (p₁ * (N / p₁)) + 2 * p₁ := by ring
      _ ≤ 2 * N + 2 * A := by have := Nat.mul_div_le N p₁; omega
      _ ≤ 3 * N := by omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty, mul_zero]
    exact Nat.zero_le _

private lemma composite_nu_first_and_second_moment {q M N A : ℕ} [NeZero q]
    (hA_pos : 0 < A) (hNq : N < q) (h2AN : 2 * A * N < q) (h2A_le_N : 2 * A ≤ N) :
    let P_set := burgessPrimes q A
    let S := P_set ×ˢ Finset.Icc (M + 1) (M + N)
    let ν : ZMod q → ℕ := fun x => (S.filter fun pn => (pn.2 : ZMod q) * (pn.1 : ZMod q)⁻¹ = x).card
    (∑ x : ZMod q, ν x = P_set.card * N) ∧
    (∑ x : ZMod q, (ν x) ^ 2 ≤ 4 * P_set.card * N) := by
  intro P_set S ν
  have hS_card : S.card = P_set.card * N := by
    dsimp [S]
    rw [Finset.card_product]
    congr 1
    simp [Nat.card_Icc]
  have hsum1 : ∑ x : ZMod q, ν x = P_set.card * N := by
    rw [← hS_card]
    dsimp [ν]
    rw [← Finset.card_eq_sum_card_fiberwise (f := fun pn : ℕ × ℕ => (pn.2 : ZMod q) * (pn.1 : ZMod q)⁻¹)
      (t := (Finset.univ : Finset (ZMod q))) (fun _ _ => Finset.mem_univ _)]
  have hsum2_eq : ∑ x : ZMod q, (ν x) ^ 2 =
      ((S ×ˢ S).filter fun a =>
        (a.1.2 : ZMod q) * (a.1.1 : ZMod q)⁻¹ = (a.2.2 : ZMod q) * (a.2.1 : ZMod q)⁻¹).card := by
    have hsq : ∀ x : ZMod q, (ν x) ^ 2 =
        ((S.filter fun pn => (pn.2 : ZMod q) * (pn.1 : ZMod q)⁻¹ = x) ×ˢ
          (S.filter fun pn => (pn.2 : ZMod q) * (pn.1 : ZMod q)⁻¹ = x)).card := by
      intro x; rw [Finset.card_product, sq]
    simp_rw [hsq]
    rw [← Finset.card_biUnion]
    · congr 1
      ext ⟨a, b⟩
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_filter]
      constructor
      · rintro ⟨x, ⟨haS, hax⟩, ⟨hbS, hbx⟩⟩
        exact ⟨⟨haS, hbS⟩, hax.trans hbx.symm⟩
      · rintro ⟨⟨haS, hbS⟩, hab⟩
        exact ⟨(a.2 : ZMod q) * (a.1 : ZMod q)⁻¹, ⟨haS, rfl⟩, ⟨hbS, hab.symm⟩⟩
    · intro x _ y _ hxy
      rw [Function.onFun, Finset.disjoint_left]
      intro ⟨a, b⟩ h1 h2
      simp only [Finset.mem_product, Finset.mem_filter] at h1 h2
      exact hxy (h1.1.2.symm.trans h2.1.2)
  let Pairs := (S ×ˢ S).filter fun a =>
    (a.1.2 : ZMod q) * (a.1.1 : ZMod q)⁻¹ = (a.2.2 : ZMod q) * (a.2.1 : ZMod q)⁻¹
  let Diag := Pairs.filter fun a => a.1.1 = a.2.1
  let Off := Pairs.filter fun a => a.1.1 ≠ a.2.1
  have hsplit : Pairs.card = Diag.card + Off.card := by
    have hU : Pairs = Diag ∪ Off := by
      ext a; simp only [Diag, Off, Finset.mem_union, Finset.mem_filter]; tauto
    have hD : Disjoint Diag Off := by
      rw [Finset.disjoint_left]; intro a h1 h2
      simp only [Diag, Off, Finset.mem_filter] at h1 h2; exact h2.2 h1.2
    rw [hU, Finset.card_union_of_disjoint hD]
  have hDiag_le : Diag.card ≤ P_set.card * N := by
    rw [← hS_card]
    refine Finset.card_le_card_of_injOn (fun a => a.1) (fun a ha => ?_) (fun a ha b hb hab => ?_)
    · exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).1
    · have hsame : ∀ c ∈ Diag, c.2 = c.1 := by
        intro c hc
        have hcP := Finset.mem_filter.mp (Finset.mem_filter.mp hc).1
        have hc1 : c.1.1 = c.2.1 := (Finset.mem_filter.mp hc).2
        have hp1 : c.1.1 ∈ P_set := (Finset.mem_product.mp (Finset.mem_product.mp hcP.1).1).1
        have hn1 : c.1.2 ∈ Finset.Icc (M + 1) (M + N) :=
          (Finset.mem_product.mp (Finset.mem_product.mp hcP.1).1).2
        have hn2 : c.2.2 ∈ Finset.Icc (M + 1) (M + N) :=
          (Finset.mem_product.mp (Finset.mem_product.mp hcP.1).2).2
        have hcop := (Finset.mem_filter.mp hp1).2.2
        have heq_mod : (c.1.2 : ZMod q) = (c.2.2 : ZMod q) := by
          have h2 : (c.1.2 : ZMod q) * (c.1.1 : ZMod q)⁻¹ = (c.2.2 : ZMod q) * (c.1.1 : ZMod q)⁻¹ := by
            simpa [hc1] using hcP.2
          have he := congrArg (fun z : ZMod q => z * (c.1.1 : ZMod q)) h2
          simpa only [mul_assoc, inv_mul_primeShift hcop, mul_one] using he
        have hdiv : (q : ℤ) ∣ (c.1.2 : ℤ) - (c.2.2 : ℤ) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast; exact sub_eq_zero.mpr heq_mod
        rcases hdiv with ⟨k, hk⟩
        rw [Finset.mem_Icc] at hn1 hn2
        have hlt : |(c.1.2 : ℤ) - (c.2.2 : ℤ)| < (q : ℤ) := by
          rw [abs_lt]; constructor <;> omega
        have hk0 : k = 0 := by
          by_contra hkne
          have h1 : 1 ≤ |k| := Int.one_le_abs hkne
          have h2 : (q : ℤ) ≤ |(c.1.2 : ℤ) - (c.2.2 : ℤ)| := by
            rw [hk, abs_mul, abs_of_pos (by exact_mod_cast NeZero.pos q)]
            nlinarith
          omega
        rw [hk0, mul_zero] at hk
        have hn_eq : c.1.2 = c.2.2 := by omega
        exact Prod.ext hc1.symm hn_eq.symm
      exact Prod.ext hab ((hsame a ha).trans (hab.trans (hsame b hb).symm))
  have hOff_le : Off.card ≤ 3 * P_set.card * N := by
    let P_off := (P_set ×ˢ P_set).filter fun pp => pp.1 ≠ pp.2
    let fiber : ℕ × ℕ → Finset ((ℕ × ℕ) × (ℕ × ℕ)) := fun pp =>
      Off.filter fun a => a.1.1 = pp.1 ∧ a.2.1 = pp.2
    have hOff_sum : Off.card = ∑ pp ∈ P_off, (fiber pp).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext a
        simp only [Finset.mem_biUnion, P_off, fiber, Finset.mem_filter, Finset.mem_product, Off,
          Pairs, S]
        constructor
        · intro ha
          exact ⟨(a.1.1, a.2.1), ⟨⟨ha.1.1.1.1, ha.1.1.2.1⟩, ha.2⟩, ha, rfl, rfl⟩
        · rintro ⟨pp, _, ha, _, _⟩
          exact ha
      · intro x _ y _ hxy
        rw [Function.onFun, Finset.disjoint_left]
        intro a h1 h2
        simp only [fiber, Finset.mem_filter] at h1 h2
        exact hxy (Prod.ext (h1.2.1.symm.trans h2.2.1) (h1.2.2.symm.trans h2.2.2))
    have hfiber_bound : ∀ pp ∈ P_off, A * (fiber pp).card ≤ 3 * N := by
      intro pp hpp
      have hpp_mem := Finset.mem_filter.mp hpp
      have hp1_mem := Finset.mem_filter.mp (Finset.mem_product.mp hpp_mem.1).1
      have hp2_mem := Finset.mem_filter.mp (Finset.mem_product.mp hpp_mem.1).2
      have hp1_bounds := Finset.mem_Icc.mp hp1_mem.1
      have hp2_bounds := Finset.mem_Icc.mp hp2_mem.1
      let F := (Finset.Icc (M + 1) (M + N) ×ˢ Finset.Icc (M + 1) (M + N)).filter fun nn =>
        (nn.1 : ZMod q) * (pp.1 : ZMod q)⁻¹ = (nn.2 : ZMod q) * (pp.2 : ZMod q)⁻¹
      have hcard_le : (fiber pp).card ≤ F.card := by
        refine Finset.card_le_card_of_injOn (fun a => (a.1.2, a.2.2)) (fun a ha => ?_) (fun a ha b hb hab => ?_)
        · have ha_f := Finset.mem_filter.mp ha
          have ha_P := Finset.mem_filter.mp (Finset.mem_filter.mp ha_f.1).1
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
          refine ⟨⟨(Finset.mem_product.mp (Finset.mem_product.mp ha_P.1).1).2,
            (Finset.mem_product.mp (Finset.mem_product.mp ha_P.1).2).2⟩, ?_⟩
          simpa [ha_f.2.1, ha_f.2.2] using ha_P.2
        · have ha_f := Finset.mem_filter.mp ha
          have hb_f := Finset.mem_filter.mp hb
          dsimp at hab
          exact Prod.ext
            (Prod.ext (ha_f.2.1.trans hb_f.2.1.symm) (Prod.mk.inj hab).1)
            (Prod.ext (ha_f.2.2.trans hb_f.2.2.symm) (Prod.mk.inj hab).2)
      exact (Nat.mul_le_mul_left A hcard_le).trans
        (composite_off_diag_fiber_le hp1_mem.2.2 hp2_mem.2.2 hp1_mem.2.1 hp2_mem.2.1 hpp_mem.2 hp1_bounds.1 hp1_bounds.2
          hp2_bounds.2 h2AN h2A_le_N)
    have hP_le_A : P_set.card ≤ A := by
      have h1 : P_set.card ≤ (Finset.Icc (A / 2 + 1) A).card := Finset.card_filter_le _ _
      simp [Nat.card_Icc] at h1
      omega
    have hPoff_le : P_off.card ≤ P_set.card * A := by
      have h1 : P_off.card ≤ (P_set ×ˢ P_set).card := Finset.card_filter_le _ _
      rw [Finset.card_product] at h1
      exact h1.trans (Nat.mul_le_mul_left P_set.card hP_le_A)
    have hmulA : A * Off.card ≤ A * (3 * P_set.card * N) := by
      rw [hOff_sum, Finset.mul_sum]
      calc
        ∑ pp ∈ P_off, A * (fiber pp).card
          ≤ ∑ _pp ∈ P_off, (3 * N) := Finset.sum_le_sum fun pp hpp => hfiber_bound pp hpp
        _ = P_off.card * (3 * N) := by simp
        _ ≤ (P_set.card * A) * (3 * N) := Nat.mul_le_mul_right (3 * N) hPoff_le
        _ = A * (3 * P_set.card * N) := by ring
    exact Nat.le_of_mul_le_mul_left hmulA hA_pos
  refine ⟨hsum1, ?_⟩
  rw [hsum2_eq]
  change Pairs.card ≤ 4 * P_set.card * N
  linarith [hsplit, hDiag_le, hOff_le]


private lemma composite_shift_avg_step {q r M₀ K A B : ℕ} [NeZero q]
    (hr2 : 2 ≤ r) {ε C_B : ℝ} (hC_B_pos : 0 < C_B)
    {χ : DirichletCharacter ℂ q} (hKq : K < q) (hK1 : 1 ≤ K) (hB1 : 1 ≤ B)
    (hAB_le : A * B ≤ K / 64)
    (hp_unit : ∀ p ∈ burgessPrimes q A, IsUnit (p : ZMod q))
    (ih : ∀ m < K, 1 ≤ m → m < q → ∀ M₁ : ℕ,
      ‖∑ n ∈ Finset.Icc (M₁ + 1) (M₁ + m), χ (n : ZMod q)‖ ≤
        C_B * (m : ℝ) ^ (1 - 1 / (r : ℝ)) *
          (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε)) :
    let P_set := burgessPrimes q A
    let S := P_set ×ˢ Finset.Icc (M₀ + 1) (M₀ + K)
    let ν : ZMod q → ℕ := fun x =>
      (S.filter fun pn => (pn.2 : ZMod q) * (pn.1 : ZMod q)⁻¹ = x).card
    (P_set.card : ℝ) * (B : ℝ) *
        ‖∑ n ∈ Finset.Icc (M₀ + 1) (M₀ + K), χ (n : ZMod q)‖ ≤
      (P_set.card : ℝ) * (B : ℝ) *
        ((1 / 4 : ℝ) * C_B * (K : ℝ) ^ (1 - 1 / (r : ℝ)) *
          (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε)) +
      ∑ x : ZMod q, (ν x : ℝ) * ‖∑ b ∈ Finset.Icc 1 B, χ (x + (b : ZMod q))‖ := by
  intro P_set S ν
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hexpN_nn : 0 ≤ 1 - 1 / (r : ℝ) := by
    have : 1 / (r : ℝ) ≤ 1 := by rw [div_le_one hr_pos]; exact_mod_cast (by omega : 1 ≤ r)
    linarith
  have hPB_sum : ((P_set.card : ℝ) * (B : ℝ) : ℂ) *
        (∑ n ∈ Finset.Icc (M₀ + 1) (M₀ + K), χ (n : ZMod q)) =
      (∑ p ∈ P_set, ∑ n ∈ Finset.Icc (M₀ + 1) (M₀ + K),
          ∑ b ∈ Finset.Icc 1 B, χ ((n + p * b : ℕ) : ZMod q)) +
      (∑ p ∈ P_set, ∑ b ∈ Finset.Icc 1 B,
        (∑ n ∈ Finset.Icc (M₀ + 1) (M₀ + p * b), χ (n : ZMod q) -
          ∑ n ∈ Finset.Icc (M₀ + K + 1) (M₀ + K + p * b), χ (n : ZMod q))) := by
    have hcard_PB : ((P_set.card : ℝ) * (B : ℝ) : ℂ) *
        (∑ n ∈ Finset.Icc (M₀ + 1) (M₀ + K), χ (n : ZMod q)) =
        ∑ _p ∈ P_set, ∑ _b ∈ Finset.Icc 1 B,
          ∑ n ∈ Finset.Icc (M₀ + 1) (M₀ + K), χ (n : ZMod q) := by
      simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
      have hBcard : B + 1 - 1 = B := by omega
      rw [hBcard]
      push_cast; ring
    rw [hcard_PB]
    have hterm : ∀ p ∈ P_set, ∀ b ∈ Finset.Icc 1 B,
        ∑ n ∈ Finset.Icc (M₀ + 1) (M₀ + K), χ (n : ZMod q) =
          (∑ n ∈ Finset.Icc (M₀ + 1) (M₀ + K), χ ((n + p * b : ℕ) : ZMod q)) +
            (∑ n ∈ Finset.Icc (M₀ + 1) (M₀ + p * b), χ (n : ZMod q) -
              ∑ n ∈ Finset.Icc (M₀ + K + 1) (M₀ + K + p * b), χ (n : ZMod q)) := by
      intro p hp b hb
      have hp_le : p ≤ A := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
      have hb_le : b ≤ B := (Finset.mem_Icc.mp hb).2
      have hpb_le : p * b ≤ K := by
        have h1 : p * b ≤ A * B := Nat.mul_le_mul hp_le hb_le
        have h2 : K / 64 ≤ K := Nat.div_le_self K 64
        omega
      have hsh := charSum_Icc_shift χ M₀ K (p * b) hpb_le
      linear_combination hsh
    calc
      ∑ p ∈ P_set, ∑ b ∈ Finset.Icc 1 B, ∑ n ∈ Finset.Icc (M₀ + 1) (M₀ + K), χ (n : ZMod q)
        = ∑ p ∈ P_set, ∑ b ∈ Finset.Icc 1 B,
            ((∑ n ∈ Finset.Icc (M₀ + 1) (M₀ + K), χ ((n + p * b : ℕ) : ZMod q)) +
              (∑ n ∈ Finset.Icc (M₀ + 1) (M₀ + p * b), χ (n : ZMod q) -
                ∑ n ∈ Finset.Icc (M₀ + K + 1) (M₀ + K + p * b), χ (n : ZMod q))) :=
          Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun b hb => hterm p hp b hb
      _ = (∑ p ∈ P_set, ∑ b ∈ Finset.Icc 1 B,
            ∑ n ∈ Finset.Icc (M₀ + 1) (M₀ + K), χ ((n + p * b : ℕ) : ZMod q)) +
          (∑ p ∈ P_set, ∑ b ∈ Finset.Icc 1 B,
            (∑ n ∈ Finset.Icc (M₀ + 1) (M₀ + p * b), χ (n : ZMod q) -
              ∑ n ∈ Finset.Icc (M₀ + K + 1) (M₀ + K + p * b), χ (n : ZMod q))) := by
          simp_rw [Finset.sum_add_distrib]
      _ = _ := by
          congr 1
          refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
  have hnorm_LHS : (P_set.card : ℝ) * (B : ℝ) *
      ‖∑ n ∈ Finset.Icc (M₀ + 1) (M₀ + K), χ (n : ZMod q)‖ =
      ‖((P_set.card : ℝ) * (B : ℝ) : ℂ) *
        (∑ n ∈ Finset.Icc (M₀ + 1) (M₀ + K), χ (n : ZMod q))‖ := by
    rw [norm_mul, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hmain_part : ‖∑ p ∈ P_set, ∑ n ∈ Finset.Icc (M₀ + 1) (M₀ + K),
        ∑ b ∈ Finset.Icc 1 B, χ ((n + p * b : ℕ) : ZMod q)‖ ≤
      ∑ x : ZMod q, (ν x : ℝ) * ‖∑ b ∈ Finset.Icc 1 B, χ (x + (b : ZMod q))‖ := by
    have hstep1 : ‖∑ p ∈ P_set, ∑ n ∈ Finset.Icc (M₀ + 1) (M₀ + K),
          ∑ b ∈ Finset.Icc 1 B, χ ((n + p * b : ℕ) : ZMod q)‖ ≤
        ∑ pn ∈ S, ‖∑ b ∈ Finset.Icc 1 B, χ ((pn.2 : ZMod q) * (pn.1 : ZMod q)⁻¹ + (b : ZMod q))‖ := by
      rw [← Finset.sum_product']
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun pn hpn => ?_)
      have hp : pn.1 ∈ P_set := (Finset.mem_product.mp hpn).1
      have hcop := (Finset.mem_filter.mp hp).2.2
      have hfac : ∑ b ∈ Finset.Icc 1 B, χ ((pn.2 + pn.1 * b : ℕ) : ZMod q) =
          χ (pn.1 : ZMod q) *
            ∑ b ∈ Finset.Icc 1 B, χ ((pn.2 : ZMod q) * (pn.1 : ZMod q)⁻¹ + (b : ZMod q)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← map_mul]
        congr 1
        push_cast
        calc
          (pn.2 : ZMod q) + (pn.1 : ZMod q) * (b : ZMod q)
            = (pn.1 : ZMod q) * (pn.1 : ZMod q)⁻¹ * (pn.2 : ZMod q) +
                (pn.1 : ZMod q) * (b : ZMod q) := by
                rw [ZMod.coe_mul_inv_eq_one _ hcop, one_mul]
          _ = (pn.1 : ZMod q) * ((pn.2 : ZMod q) * (pn.1 : ZMod q)⁻¹ + (b : ZMod q)) := by ring
      rw [hfac, norm_mul, dirichlet_norm_eq_one_of_isUnit χ (hp_unit pn.1 hp), one_mul]
    refine hstep1.trans_eq ?_
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun pn : ℕ × ℕ => (pn.2 : ZMod q) * (pn.1 : ZMod q)⁻¹)
      (t := (Finset.univ : Finset (ZMod q))) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hconst : ∑ pn ∈ S.filter (fun pn => (pn.2 : ZMod q) * (pn.1 : ZMod q)⁻¹ = x),
        ‖∑ b ∈ Finset.Icc 1 B, χ ((pn.2 : ZMod q) * (pn.1 : ZMod q)⁻¹ + (b : ZMod q))‖ =
        ∑ _pn ∈ S.filter (fun pn => (pn.2 : ZMod q) * (pn.1 : ZMod q)⁻¹ = x),
          ‖∑ b ∈ Finset.Icc 1 B, χ (x + (b : ZMod q))‖ :=
      Finset.sum_congr rfl fun pn hpn => by rw [(Finset.mem_filter.mp hpn).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  have herr_part : ‖∑ p ∈ P_set, ∑ b ∈ Finset.Icc 1 B,
        (∑ n ∈ Finset.Icc (M₀ + 1) (M₀ + p * b), χ (n : ZMod q) -
          ∑ n ∈ Finset.Icc (M₀ + K + 1) (M₀ + K + p * b), χ (n : ZMod q))‖ ≤
      (P_set.card : ℝ) * (B : ℝ) *
        ((1 / 4 : ℝ) * C_B * (K : ℝ) ^ (1 - 1 / (r : ℝ)) *
          (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε)) := by
    have hterm_err : ∀ p ∈ P_set, ∀ b ∈ Finset.Icc 1 B,
        ‖∑ n ∈ Finset.Icc (M₀ + 1) (M₀ + p * b), χ (n : ZMod q) -
          ∑ n ∈ Finset.Icc (M₀ + K + 1) (M₀ + K + p * b), χ (n : ZMod q)‖ ≤
          (1 / 4 : ℝ) * C_B * (K : ℝ) ^ (1 - 1 / (r : ℝ)) *
            (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε) := by
      intro p hp b hb
      have hp_prime : Nat.Prime p := (Finset.mem_filter.mp hp).2.1
      have hp_le : p ≤ A := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
      have hb_mem := Finset.mem_Icc.mp hb
      have hpb1 : 1 ≤ p * b := Nat.mul_pos hp_prime.pos hb_mem.1
      have hpb_le_64 : p * b ≤ K / 64 := (Nat.mul_le_mul hp_le hb_mem.2).trans hAB_le
      have hpb_lt_K : p * b < K := by omega
      have hih1 := ih (p * b) hpb_lt_K hpb1 (hpb_lt_K.trans hKq) M₀
      have hih2 := ih (p * b) hpb_lt_K hpb1 (hpb_lt_K.trans hKq) (M₀ + K)
      have hpb_pow : ((p * b : ℕ) : ℝ) ^ (1 - 1 / (r : ℝ)) ≤
          (1 / 8 : ℝ) * (K : ℝ) ^ (1 - 1 / (r : ℝ)) := by
        have hpb_R : ((p * b : ℕ) : ℝ) ≤ (1 / 64 : ℝ) * (K : ℝ) := by
          have h64 : 64 * (p * b) ≤ K :=
            (Nat.mul_le_mul_left 64 hpb_le_64).trans (Nat.mul_div_le K 64)
          have h64R : 64 * ((p * b : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast h64
          linarith
        have h64_pow : ((1 / 64 : ℝ) ^ (1 - 1 / (r : ℝ))) ≤ 1 / 8 := by
          have hexp_ge : (1 / 2 : ℝ) ≤ 1 - 1 / (r : ℝ) := by
            have h2r : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
            have : 1 / (r : ℝ) ≤ 1 / 2 := by
              rw [div_le_div_iff₀ hr_pos (by norm_num)]; linarith
            linarith
          calc
            (1 / 64 : ℝ) ^ (1 - 1 / (r : ℝ)) ≤ (1 / 64 : ℝ) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge (by positivity) (by norm_num) hexp_ge
            _ = 1 / 8 := by
              rw [← Real.sqrt_eq_rpow]
              have : (1 / 64 : ℝ) = (1 / 8 : ℝ) ^ 2 := by norm_num
              rw [this, Real.sqrt_sq (by norm_num)]
        calc
          ((p * b : ℕ) : ℝ) ^ (1 - 1 / (r : ℝ))
            ≤ ((1 / 64 : ℝ) * (K : ℝ)) ^ (1 - 1 / (r : ℝ)) :=
                Real.rpow_le_rpow (by positivity) hpb_R hexpN_nn
          _ = (1 / 64 : ℝ) ^ (1 - 1 / (r : ℝ)) * (K : ℝ) ^ (1 - 1 / (r : ℝ)) :=
                Real.mul_rpow (by positivity) hK_pos.le
          _ ≤ (1 / 8 : ℝ) * (K : ℝ) ^ (1 - 1 / (r : ℝ)) := by gcongr
      calc
        ‖∑ n ∈ Finset.Icc (M₀ + 1) (M₀ + p * b), χ (n : ZMod q) -
            ∑ n ∈ Finset.Icc (M₀ + K + 1) (M₀ + K + p * b), χ (n : ZMod q)‖
          ≤ ‖∑ n ∈ Finset.Icc (M₀ + 1) (M₀ + p * b), χ (n : ZMod q)‖ +
              ‖∑ n ∈ Finset.Icc (M₀ + K + 1) (M₀ + K + p * b), χ (n : ZMod q)‖ :=
              norm_sub_le _ _
        _ ≤ 2 * (C_B * ((p * b : ℕ) : ℝ) ^ (1 - 1 / (r : ℝ)) *
              (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε)) := by linarith
        _ ≤ 2 * (C_B * ((1 / 8 : ℝ) * (K : ℝ) ^ (1 - 1 / (r : ℝ))) *
              (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε)) := by gcongr
        _ = (1 / 4 : ℝ) * C_B * (K : ℝ) ^ (1 - 1 / (r : ℝ)) *
              (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε) := by ring
    calc
      ‖∑ p ∈ P_set, ∑ b ∈ Finset.Icc 1 B,
          (∑ n ∈ Finset.Icc (M₀ + 1) (M₀ + p * b), χ (n : ZMod q) -
            ∑ n ∈ Finset.Icc (M₀ + K + 1) (M₀ + K + p * b), χ (n : ZMod q))‖
        ≤ ∑ p ∈ P_set, ‖∑ b ∈ Finset.Icc 1 B,
            (∑ n ∈ Finset.Icc (M₀ + 1) (M₀ + p * b), χ (n : ZMod q) -
              ∑ n ∈ Finset.Icc (M₀ + K + 1) (M₀ + K + p * b), χ (n : ZMod q))‖ :=
            norm_sum_le _ _
      _ ≤ ∑ p ∈ P_set, ∑ b ∈ Finset.Icc 1 B,
            ‖∑ n ∈ Finset.Icc (M₀ + 1) (M₀ + p * b), χ (n : ZMod q) -
              ∑ n ∈ Finset.Icc (M₀ + K + 1) (M₀ + K + p * b), χ (n : ZMod q)‖ :=
            Finset.sum_le_sum fun p _ => norm_sum_le _ _
      _ ≤ ∑ _p ∈ P_set, ∑ _b ∈ Finset.Icc 1 B,
            ((1 / 4 : ℝ) * C_B * (K : ℝ) ^ (1 - 1 / (r : ℝ)) *
              (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε)) :=
            Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun b hb => hterm_err p hp b hb
      _ = (P_set.card : ℝ) * (B : ℝ) *
            ((1 / 4 : ℝ) * C_B * (K : ℝ) ^ (1 - 1 / (r : ℝ)) *
              (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε)) := by
            simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
            have hBcard : B + 1 - 1 = B := by omega
            rw [hBcard]; ring
  rw [hnorm_LHS, hPB_sum]
  exact (norm_add_le _ _).trans (by linarith)


private lemma composite_holder_step {ι : Type*} (s : Finset ι) {r : ℕ} (hr : 2 ≤ r)
    (ν f : ι → ℝ) (hν : ∀ i, 0 ≤ ν i) (hf : ∀ i, 0 ≤ f i) :
    ∑ i ∈ s, ν i * f i ≤
      (∑ i ∈ s, ν i) ^ (1 - 1 / (r : ℝ)) *
        (∑ i ∈ s, ν i ^ 2) ^ (1 / (2 * (r : ℝ))) *
          (∑ i ∈ s, f i ^ (2 * r)) ^ (1 / (2 * (r : ℝ))) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
  have h1 := Real.inner_le_weight_mul_Lp_of_nonneg s hr_ge1 ν f hν hf
  have h2 : ∑ i ∈ s, ν i * f i ^ (r : ℝ) ≤
      (∑ i ∈ s, ν i ^ 2) ^ (1 / (2 : ℝ)) *
        (∑ i ∈ s, f i ^ (2 * r)) ^ (1 / (2 : ℝ)) := by
    have hconj : Real.HolderConjugate (2 : ℝ) 2 := by
      rw [Real.holderConjugate_iff]; norm_num
    have hcs := Real.inner_le_Lp_mul_Lq_of_nonneg (s := s) (f := ν) (g := fun i => f i ^ (r : ℝ))
      hconj (fun i _ => hν i) (fun i _ => Real.rpow_nonneg (hf i) _)
    refine hcs.trans_eq ?_
    congr 1
    · congr 1; refine Finset.sum_congr rfl fun i _ => by rw [Real.rpow_two]
    · congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Real.rpow_mul (hf i), ← Real.rpow_natCast (f i) (2 * r)]
      push_cast; ring_nf
  have hpow : (∑ i ∈ s, ν i * f i ^ (r : ℝ)) ^ ((r : ℝ)⁻¹) ≤
      (∑ i ∈ s, ν i ^ 2) ^ (1 / (2 * (r : ℝ))) *
        (∑ i ∈ s, f i ^ (2 * r)) ^ (1 / (2 * (r : ℝ))) := by
    have hnonneg1 : 0 ≤ ∑ i ∈ s, ν i * f i ^ (r : ℝ) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hν i) (Real.rpow_nonneg (hf i) _)
    have hnonneg2 : 0 ≤ ∑ i ∈ s, ν i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hnonneg3 : 0 ≤ ∑ i ∈ s, f i ^ (2 * r) :=
      Finset.sum_nonneg fun i _ => pow_nonneg (hf i) _
    calc
      (∑ i ∈ s, ν i * f i ^ (r : ℝ)) ^ ((r : ℝ)⁻¹)
        ≤ ((∑ i ∈ s, ν i ^ 2) ^ (1 / (2 : ℝ)) *
            (∑ i ∈ s, f i ^ (2 * r)) ^ (1 / (2 : ℝ))) ^ ((r : ℝ)⁻¹) :=
            Real.rpow_le_rpow hnonneg1 h2 (inv_nonneg.mpr hr_pos.le)
      _ = ((∑ i ∈ s, ν i ^ 2) ^ (1 / (2 : ℝ))) ^ ((r : ℝ)⁻¹) *
            ((∑ i ∈ s, f i ^ (2 * r)) ^ (1 / (2 : ℝ))) ^ ((r : ℝ)⁻¹) :=
            Real.mul_rpow (Real.rpow_nonneg hnonneg2 _) (Real.rpow_nonneg hnonneg3 _)
      _ = (∑ i ∈ s, ν i ^ 2) ^ (1 / (2 * (r : ℝ))) *
            (∑ i ∈ s, f i ^ (2 * r)) ^ (1 / (2 * (r : ℝ))) := by
            rw [← Real.rpow_mul hnonneg2, ← Real.rpow_mul hnonneg3]
            have hexp : (1 / (2 : ℝ)) * (r : ℝ)⁻¹ = 1 / (2 * (r : ℝ)) := by field_simp
            rw [hexp]
  have hsum_nonneg : 0 ≤ (∑ i ∈ s, ν i) ^ (1 - (r : ℝ)⁻¹) :=
    Real.rpow_nonneg (Finset.sum_nonneg fun i _ => hν i) _
  calc
    ∑ i ∈ s, ν i * f i
      ≤ (∑ i ∈ s, ν i) ^ (1 - (r : ℝ)⁻¹) * (∑ i ∈ s, ν i * f i ^ (r : ℝ)) ^ ((r : ℝ)⁻¹) := h1
    _ ≤ (∑ i ∈ s, ν i) ^ (1 - (r : ℝ)⁻¹) *
          ((∑ i ∈ s, ν i ^ 2) ^ (1 / (2 * (r : ℝ))) *
            (∑ i ∈ s, f i ^ (2 * r)) ^ (1 / (2 * (r : ℝ)))) :=
          mul_le_mul_of_nonneg_left hpow hsum_nonneg
    _ = (∑ i ∈ s, ν i) ^ (1 - 1 / (r : ℝ)) *
          (∑ i ∈ s, ν i ^ 2) ^ (1 / (2 * (r : ℝ))) *
            (∑ i ∈ s, f i ^ (2 * r)) ^ (1 / (2 * (r : ℝ))) := by
          simp only [one_div, mul_assoc]

private lemma composite_algebra_step {r : ℕ} (hr : 2 ≤ r) {P_card N B q K_r : ℝ}
    (hP_pos : 0 < P_card) (hN_pos : 0 < N) (hB_pos : 0 < B) (hq_pos : 0 < q) (hK_pos : 0 < K_r)
    (hlog_pos : 0 < Real.log q)
    (hP_lb : N / (2560 * B * Real.log q) ≤ P_card)
    (hB_lb : (1 / 2 : ℝ) * q ^ (1 / (2 * (r : ℝ))) ≤ B)
    (_hB_ub : B ≤ q ^ (1 / (2 * (r : ℝ)))) :
    ((P_card * N) ^ (1 - 1 / (r : ℝ)) * (4 * P_card * N) ^ (1 / (2 * (r : ℝ))) *
        (K_r * B ^ r * q) ^ (1 / (2 * (r : ℝ)))) / (P_card * B) ≤
      (4 * K_r * 2560 * Real.log q) ^ (1 / (2 * (r : ℝ))) * 2 *
        N ^ (1 - 1 / (r : ℝ)) * q ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have h2r_pos : (0 : ℝ) < 2 * (r : ℝ) := by positivity
  have h1 : (P_card * N) ^ (1 - 1 / (r : ℝ)) =
      P_card ^ (1 - 1 / (r : ℝ)) * N ^ (1 - 1 / (r : ℝ)) :=
    Real.mul_rpow hP_pos.le hN_pos.le
  have h2 : (4 * P_card * N) ^ (1 / (2 * (r : ℝ))) =
      (4 : ℝ) ^ (1 / (2 * (r : ℝ))) * P_card ^ (1 / (2 * (r : ℝ))) * N ^ (1 / (2 * (r : ℝ))) := by
    rw [Real.mul_rpow (by positivity) hN_pos.le, Real.mul_rpow (by positivity) hP_pos.le]
  have h3 : (K_r * B ^ r * q) ^ (1 / (2 * (r : ℝ))) =
      K_r ^ (1 / (2 * (r : ℝ))) * B ^ (1 / (2 : ℝ)) * q ^ (1 / (2 * (r : ℝ))) := by
    rw [Real.mul_rpow (by positivity) hq_pos.le, Real.mul_rpow hK_pos.le (by positivity),
      ← Real.rpow_natCast B r, ← Real.rpow_mul hB_pos.le]
    have hexp : (r : ℝ) * (1 / (2 * (r : ℝ))) = 1 / 2 := by field_simp
    rw [hexp]
  have hP_comb : P_card ^ (1 - 1 / (r : ℝ)) * P_card ^ (1 / (2 * (r : ℝ))) / P_card =
      P_card ^ (-(1 / (2 * (r : ℝ)))) := by
    rw [← Real.rpow_add hP_pos, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hP_pos]
    congr 1; field_simp; ring
  have hB_comb : B ^ (1 / (2 : ℝ)) / B = B ^ (-(1 / (2 : ℝ))) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hB_pos]
    congr 1; norm_num
  have hN_comb : N ^ (1 - 1 / (r : ℝ)) * N ^ (1 / (2 * (r : ℝ))) =
      N ^ (1 - 1 / (2 * (r : ℝ))) := by
    rw [← Real.rpow_add hN_pos]
    congr 1; field_simp; ring
  have hP_neg : P_card ^ (-(1 / (2 * (r : ℝ)))) ≤
      (2560 * Real.log q) ^ (1 / (2 * (r : ℝ))) * B ^ (1 / (2 * (r : ℝ))) *
        N ^ (-(1 / (2 * (r : ℝ)))) := by
    have hinv : P_card⁻¹ ≤ (2560 * B * Real.log q) / N := by
      have hpos : 0 < N / (2560 * B * Real.log q) := by positivity
      have := inv_anti₀ hpos hP_lb
      rwa [inv_div] at this
    rw [Real.rpow_neg hP_pos.le, ← Real.inv_rpow hP_pos.le]
    calc
      (P_card⁻¹) ^ (1 / (2 * (r : ℝ)))
        ≤ ((2560 * B * Real.log q) / N) ^ (1 / (2 * (r : ℝ))) :=
            Real.rpow_le_rpow (inv_nonneg.mpr hP_pos.le) hinv (by positivity)
      _ = ((2560 * Real.log q) * B * N⁻¹) ^ (1 / (2 * (r : ℝ))) := by
            congr 1; ring
      _ = (2560 * Real.log q) ^ (1 / (2 * (r : ℝ))) * B ^ (1 / (2 * (r : ℝ))) *
            N ^ (-(1 / (2 * (r : ℝ)))) := by
            rw [Real.mul_rpow (by positivity) (inv_nonneg.mpr hN_pos.le),
              Real.mul_rpow (by positivity) hB_pos.le, Real.inv_rpow hN_pos.le,
              ← Real.rpow_neg hN_pos.le]
  have hB_exp_neg : -(1 / (2 : ℝ)) + 1 / (2 * (r : ℝ)) = -(((r : ℝ) - 1) / (2 * (r : ℝ))) := by
    field_simp; ring
  have hr_sub_pos : (0 : ℝ) < ((r : ℝ) - 1) / (2 * (r : ℝ)) := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    exact div_pos (by linarith) h2r_pos
  have hB_neg : B ^ (-(((r : ℝ) - 1) / (2 * (r : ℝ)))) ≤
      2 * q ^ (-(((r : ℝ) - 1) / (4 * (r : ℝ) ^ 2))) := by
    have hinv : B⁻¹ ≤ 2 * (q ^ (1 / (2 * (r : ℝ))))⁻¹ := by
      have hpos : 0 < (1 / 2 : ℝ) * q ^ (1 / (2 * (r : ℝ))) := by positivity
      have := inv_anti₀ hpos hB_lb
      calc
        B⁻¹ ≤ ((1 / 2 : ℝ) * q ^ (1 / (2 * (r : ℝ))))⁻¹ := this
        _ = 2 * (q ^ (1 / (2 * (r : ℝ))))⁻¹ := by field_simp
    have h2_le : (2 : ℝ) ^ (((r : ℝ) - 1) / (2 * (r : ℝ))) ≤ 2 := by
      have hle1 : ((r : ℝ) - 1) / (2 * (r : ℝ)) ≤ 1 := by
        rw [div_le_one h2r_pos]; linarith
      calc
        (2 : ℝ) ^ (((r : ℝ) - 1) / (2 * (r : ℝ))) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hle1
        _ = 2 := Real.rpow_one 2
    rw [Real.rpow_neg hB_pos.le, ← Real.inv_rpow hB_pos.le]
    calc
      (B⁻¹) ^ (((r : ℝ) - 1) / (2 * (r : ℝ)))
        ≤ (2 * (q ^ (1 / (2 * (r : ℝ))))⁻¹) ^ (((r : ℝ) - 1) / (2 * (r : ℝ))) :=
            Real.rpow_le_rpow (inv_nonneg.mpr hB_pos.le) hinv hr_sub_pos.le
      _ = (2 : ℝ) ^ (((r : ℝ) - 1) / (2 * (r : ℝ))) *
            ((q ^ (1 / (2 * (r : ℝ))))⁻¹) ^ (((r : ℝ) - 1) / (2 * (r : ℝ))) :=
            Real.mul_rpow (by positivity) (inv_nonneg.mpr (Real.rpow_nonneg hq_pos.le _))
      _ ≤ 2 * ((q ^ (1 / (2 * (r : ℝ))))⁻¹) ^ (((r : ℝ) - 1) / (2 * (r : ℝ))) := by gcongr
      _ = 2 * q ^ (-(((r : ℝ) - 1) / (4 * (r : ℝ) ^ 2))) := by
            congr 1
            rw [Real.inv_rpow (Real.rpow_nonneg hq_pos.le _),
              ← Real.rpow_neg (Real.rpow_nonneg hq_pos.le _), ← Real.rpow_mul hq_pos.le]
            congr 1; field_simp; ring
  have hLHS : ((P_card * N) ^ (1 - 1 / (r : ℝ)) * (4 * P_card * N) ^ (1 / (2 * (r : ℝ))) *
      (K_r * B ^ r * q) ^ (1 / (2 * (r : ℝ)))) / (P_card * B) =
      (4 : ℝ) ^ (1 / (2 * (r : ℝ))) * K_r ^ (1 / (2 * (r : ℝ))) *
        P_card ^ (-(1 / (2 * (r : ℝ)))) * N ^ (1 - 1 / (2 * (r : ℝ))) *
          B ^ (-(1 / (2 : ℝ))) * q ^ (1 / (2 * (r : ℝ))) := by
    rw [h1, h2, h3]
    calc
      (P_card ^ (1 - 1 / (r : ℝ)) * N ^ (1 - 1 / (r : ℝ)) *
          ((4 : ℝ) ^ (1 / (2 * (r : ℝ))) * P_card ^ (1 / (2 * (r : ℝ))) * N ^ (1 / (2 * (r : ℝ)))) *
          (K_r ^ (1 / (2 * (r : ℝ))) * B ^ (1 / (2 : ℝ)) * q ^ (1 / (2 * (r : ℝ))))) / (P_card * B)
        = (4 : ℝ) ^ (1 / (2 * (r : ℝ))) * K_r ^ (1 / (2 * (r : ℝ))) *
            (P_card ^ (1 - 1 / (r : ℝ)) * P_card ^ (1 / (2 * (r : ℝ))) / P_card) *
            (N ^ (1 - 1 / (r : ℝ)) * N ^ (1 / (2 * (r : ℝ)))) *
            (B ^ (1 / (2 : ℝ)) / B) * q ^ (1 / (2 * (r : ℝ))) := by ring
      _ = _ := by rw [hP_comb, hN_comb, hB_comb]
  have hC_comb : (4 : ℝ) ^ (1 / (2 * (r : ℝ))) * K_r ^ (1 / (2 * (r : ℝ))) *
      (2560 * Real.log q) ^ (1 / (2 * (r : ℝ))) =
      (4 * K_r * 2560 * Real.log q) ^ (1 / (2 * (r : ℝ))) := by
    rw [← Real.mul_rpow (by positivity) hK_pos.le,
      ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1; ring
  have hN_fin : N ^ (1 - 1 / (2 * (r : ℝ))) * N ^ (-(1 / (2 * (r : ℝ)))) =
      N ^ (1 - 1 / (r : ℝ)) := by
    rw [← Real.rpow_add hN_pos]
    congr 1; field_simp; ring
  have hB_fin : B ^ (-(1 / (2 : ℝ))) * B ^ (1 / (2 * (r : ℝ))) =
      B ^ (-(((r : ℝ) - 1) / (2 * (r : ℝ)))) := by
    rw [← Real.rpow_add hB_pos, hB_exp_neg]
  have hq_fin : q ^ (1 / (2 * (r : ℝ))) * q ^ (-(((r : ℝ) - 1) / (4 * (r : ℝ) ^ 2))) =
      q ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2)) := by
    rw [← Real.rpow_add hq_pos]
    congr 1; field_simp; ring
  rw [hLHS]
  calc
    (4 : ℝ) ^ (1 / (2 * (r : ℝ))) * K_r ^ (1 / (2 * (r : ℝ))) *
        P_card ^ (-(1 / (2 * (r : ℝ)))) * N ^ (1 - 1 / (2 * (r : ℝ))) *
          B ^ (-(1 / (2 : ℝ))) * q ^ (1 / (2 * (r : ℝ)))
      ≤ (4 : ℝ) ^ (1 / (2 * (r : ℝ))) * K_r ^ (1 / (2 * (r : ℝ))) *
          ((2560 * Real.log q) ^ (1 / (2 * (r : ℝ))) * B ^ (1 / (2 * (r : ℝ))) *
            N ^ (-(1 / (2 * (r : ℝ))))) *
          N ^ (1 - 1 / (2 * (r : ℝ))) * B ^ (-(1 / (2 : ℝ))) * q ^ (1 / (2 * (r : ℝ))) := by
          gcongr
    _ = ((4 : ℝ) ^ (1 / (2 * (r : ℝ))) * K_r ^ (1 / (2 * (r : ℝ))) *
          (2560 * Real.log q) ^ (1 / (2 * (r : ℝ)))) *
        (N ^ (1 - 1 / (2 * (r : ℝ))) * N ^ (-(1 / (2 * (r : ℝ))))) *
        (B ^ (-(1 / (2 : ℝ))) * B ^ (1 / (2 * (r : ℝ)))) * q ^ (1 / (2 * (r : ℝ))) := by ring
    _ = (4 * K_r * 2560 * Real.log q) ^ (1 / (2 * (r : ℝ))) * N ^ (1 - 1 / (r : ℝ)) *
          B ^ (-(((r : ℝ) - 1) / (2 * (r : ℝ)))) * q ^ (1 / (2 * (r : ℝ))) := by
          rw [hC_comb, hN_fin, hB_fin]
    _ ≤ (4 * K_r * 2560 * Real.log q) ^ (1 / (2 * (r : ℝ))) * N ^ (1 - 1 / (r : ℝ)) *
          (2 * q ^ (-(((r : ℝ) - 1) / (4 * (r : ℝ) ^ 2)))) * q ^ (1 / (2 * (r : ℝ))) := by
          gcongr
    _ = (4 * K_r * 2560 * Real.log q) ^ (1 / (2 * (r : ℝ))) * 2 * N ^ (1 - 1 / (r : ℝ)) *
          (q ^ (1 / (2 * (r : ℝ))) * q ^ (-(((r : ℝ) - 1) / (4 * (r : ℝ) ^ 2)))) := by ring
    _ = (4 * K_r * 2560 * Real.log q) ^ (1 / (2 * (r : ℝ))) * 2 *
          N ^ (1 - 1 / (r : ℝ)) * q ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2)) := by rw [hq_fin]

private lemma composite_C_eps_step {r : ℕ} (hr2 : 2 ≤ r) {ε K_r q : ℝ}
    (hε : 0 < ε) (hKr_pos : 0 < K_r) (hq_pos : 0 < q) (hlog_nn : 0 ≤ Real.log q)
    (hq_ge_Q2 : (2 * ((4 * K_r * 2560 * (1 / ε)) ^ (1 / (2 * (r : ℝ))) * 2)) ^ (2 / ε) ≤ q) :
    (4 * K_r * 2560 * Real.log q) ^ (1 / (2 * (r : ℝ))) * 2 ≤ (1 / 2 : ℝ) * q ^ ε := by
  let C_log : ℝ := (4 * K_r * 2560 * (1 / ε)) ^ (1 / (2 * (r : ℝ))) * 2
  have hC_log_pos : 0 < C_log := by positivity
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hlog_eps : Real.log q ≤ q ^ (ε * (r : ℝ)) / (ε * (r : ℝ)) :=
    log_le_rpow_div_of_pos hq_pos (by positivity)
  have hlog_le : Real.log q ≤ (1 / ε) * q ^ (ε * (r : ℝ)) := by
    have hr1_le : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
    have hinv : 1 / (ε * (r : ℝ)) ≤ 1 / ε := by
      rw [div_le_div_iff₀ (by positivity) hε]; nlinarith
    calc
      Real.log q ≤ (1 / (ε * (r : ℝ))) * q ^ (ε * (r : ℝ)) := by
        linarith [show q ^ (ε * (r : ℝ)) / (ε * (r : ℝ)) =
          (1 / (ε * (r : ℝ))) * q ^ (ε * (r : ℝ)) by ring]
      _ ≤ (1 / ε) * q ^ (ε * (r : ℝ)) := by gcongr
  have hC_le_half : C_log ≤ (1 / 2 : ℝ) * q ^ (ε / 2) := by
    have hpow := Real.rpow_le_rpow (by positivity) hq_ge_Q2 (show (0 : ℝ) ≤ ε / 2 by positivity)
    rw [← Real.rpow_mul (by positivity)] at hpow
    have hexp : (2 / ε) * (ε / 2) = 1 := by field_simp
    rw [hexp, Real.rpow_one] at hpow
    change 2 * C_log ≤ q ^ (ε / 2) at hpow
    linarith
  calc
    (4 * K_r * 2560 * Real.log q) ^ (1 / (2 * (r : ℝ))) * 2
      ≤ (4 * K_r * 2560 * ((1 / ε) * q ^ (ε * (r : ℝ)))) ^ (1 / (2 * (r : ℝ))) * 2 := by
          gcongr
    _ = C_log * (q ^ (ε * (r : ℝ))) ^ (1 / (2 * (r : ℝ))) := by
          rw [show 4 * K_r * 2560 * ((1 / ε) * q ^ (ε * (r : ℝ))) =
              (4 * K_r * 2560 * (1 / ε)) * q ^ (ε * (r : ℝ)) by ring,
            Real.mul_rpow (by positivity) (by positivity)]
          dsimp [C_log]; ring
    _ = C_log * q ^ (ε / 2) := by
          congr 1; rw [← Real.rpow_mul hq_pos.le]; congr 1; field_simp
    _ ≤ ((1 / 2 : ℝ) * q ^ (ε / 2)) * q ^ (ε / 2) := by gcongr
    _ = (1 / 2 : ℝ) * q ^ ε := by
          rw [mul_assoc, ← Real.rpow_add hq_pos]; congr 2; ring



set_option maxHeartbeats 4000000 in
theorem burgess_of_moment {r : ℕ} (hr2 : 2 ≤ r)
    (admissible : ∀ q : ℕ, DirichletCharacter ℂ q → Prop)
    (hmoment : ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        2 ≤ q → χ ≠ 1 → admissible q χ →
        let B : ℕ := ⌊(q : ℝ) ^ (1 / (2 * (r : ℝ)))⌋₊
        (∑ x : ZMod q, ‖∑ b ∈ Finset.Icc 1 B, χ (x + (b : ZMod q))‖ ^ (2 * r)) ≤
          C * (q : ℝ) ^ ε * (B : ℝ) ^ r * (q : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      2 ≤ q → χ ≠ 1 → admissible q χ → ∀ M H : ℕ, 1 ≤ H →
        ‖∑ n ∈ Finset.Icc (M + 1) (M + H), χ (n : ZMod q)‖ ≤
          C * (H : ℝ) ^ (1 - 1 / (r : ℝ)) *
            (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε) := by
  have hr : 1 ≤ r := by omega
  obtain ⟨C_PV, hC_PV_pos, hPV⟩ := polya_vinogradov
  obtain ⟨K_r, hKr_pos, hmoment⟩ := hmoment ε hε
  have hlog2q : ∀ (q : ℕ), 1 ≤ q →
      Real.log (2 * (q : ℝ)) ≤ ((2 : ℝ) ^ ε / ε) * (q : ℝ) ^ ε := by
    intro q hq1
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    calc
      Real.log (2 * (q : ℝ)) ≤ (2 * (q : ℝ)) ^ ε / ε :=
        log_le_rpow_div_of_pos (by positivity) hε
      _ = ((2 : ℝ) ^ ε / ε) * (q : ℝ) ^ ε := by
        rw [Real.mul_rpow (by positivity) hq_pos.le]
        ring
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  obtain ⟨A₀, Q₃, hA₀_1000, hP_density⟩ := composite_prime_density
  let C_log : ℝ := (4 * K_r * 2560 * (1 / (ε / 2))) ^ (1 / (2 * (r : ℝ))) * 2
  have hC_log_pos : 0 < C_log := by positivity
  let Q₁ : ℝ := (max (4 : ℝ) (2 * (A₀ : ℝ))) ^ (8 * r)
  let Q₂ : ℝ := (2 * C_log) ^ (2 / (ε / 2))
  let Q₀ : ℕ := ⌈max (max Q₁ Q₂) (max Q₃ 16)⌉₊
  let C_PV' : ℝ := C_PV * ((2 : ℝ) ^ ε / ε)
  let C_B : ℝ := max (max (Q₀ : ℝ) 128) (max C_PV' 1)
  have hC_B_pos : 0 < C_B := lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C_B, hC_B_pos, fun q _ χ hq hχ hadm M N hN1 => ?_⟩
  have hqpos : 0 < q := by omega
  have hq1 : 1 ≤ q := by omega
  have hq1lt : 1 < q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
  let K_q := K_r * (q : ℝ) ^ ε
  have hKq_pos : 0 < K_q := by dsimp [K_q]; positivity
  have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hexpN_nn : 0 ≤ 1 - 1 / (r : ℝ) := by
    have : 1 / (r : ℝ) ≤ 1 := by rw [div_le_one hr_pos]; exact_mod_cast (by omega : 1 ≤ r)
    linarith
  have hexpq_pos : 0 < ((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε := by positivity
  by_cases hq_small : q ≤ Q₀
  · have hmod := charSum_Icc_mod hχ M N
    rw [hmod]
    have htriv : ‖∑ n ∈ Finset.Icc (M + 1) (M + HMod.hMod N q), χ (n : ZMod q)‖ ≤ (q : ℝ) := by
      refine (norm_charSum_Icc_le_length χ M (HMod.hMod N q)).trans ?_
      exact_mod_cast (Nat.mod_lt N hqpos).le
    have hNpow : (1 : ℝ) ≤ (N : ℝ) ^ (1 - 1 / (r : ℝ)) :=
      Real.one_le_rpow (by exact_mod_cast hN1) hexpN_nn
    have hqpow : (1 : ℝ) ≤ (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε) :=
      Real.one_le_rpow (by exact_mod_cast hq1) hexpq_pos.le
    have hq_le_CB : (q : ℝ) ≤ C_B :=
      (by exact_mod_cast hq_small : (q : ℝ) ≤ (Q₀ : ℝ)).trans
        ((le_max_left _ _).trans (le_max_left _ _))
    calc
      ‖∑ n ∈ Finset.Icc (M + 1) (M + HMod.hMod N q), χ (n : ZMod q)‖
        ≤ (q : ℝ) := htriv
      _ ≤ C_B * 1 * 1 := by linarith
      _ ≤ C_B * (N : ℝ) ^ (1 - 1 / (r : ℝ)) *
            (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε) := by gcongr
  have hq_gt_Q0 : (Q₀ : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : Q₀ < q)
  have hq_ge_Q1 : Q₁ ≤ (q : ℝ) := by
    have : max (max Q₁ Q₂) (max Q₃ 16) ≤ (Q₀ : ℝ) := Nat.le_ceil _
    linarith [le_max_left Q₁ Q₂, le_max_left (max Q₁ Q₂) (max Q₃ 16)]
  have hq_ge_Q2 : Q₂ ≤ (q : ℝ) := by
    have : max (max Q₁ Q₂) (max Q₃ 16) ≤ (Q₀ : ℝ) := Nat.le_ceil _
    linarith [le_max_right Q₁ Q₂, le_max_left (max Q₁ Q₂) (max Q₃ 16)]
  have hq_ge16 : (16 : ℝ) ≤ (q : ℝ) := by
    have : max (max Q₁ Q₂) (max Q₃ 16) ≤ (Q₀ : ℝ) := Nat.le_ceil _
    linarith [le_max_right (max Q₁ Q₂) (max Q₃ 16), le_max_right Q₃ 16]
  have hq_ge_Q3 : Q₃ ≤ (q : ℝ) := by
    have := Nat.le_ceil (max (max Q₁ Q₂) (max Q₃ 16))
    linarith [le_max_right (max Q₁ Q₂) (max Q₃ 16), le_max_left Q₃ 16]
  have hmain_lt : ∀ K : ℕ, 1 ≤ K → K < q → ∀ M₀ : ℕ,
      ‖∑ n ∈ Finset.Icc (M₀ + 1) (M₀ + K), χ (n : ZMod q)‖ ≤
        C_B * (K : ℝ) ^ (1 - 1 / (r : ℝ)) *
          (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε) := by
    intro K
    induction K using Nat.strong_induction_on with
    | ind K ih =>
      intro hK1 hKq M₀
      have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
      by_cases hK_small : (K : ℝ) ≤ 128 * (q : ℝ) ^ ((1 : ℝ) / 4 + 1 / (4 * (r : ℝ)))
      · have h128_CB : (128 : ℝ) ≤ C_B := (le_max_right _ _).trans (le_max_left _ _)
        have hK_pow : (K : ℝ) ^ (1 / (r : ℝ)) ≤
            128 * (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2)) := by
          have h128_pow : (128 : ℝ) ^ (1 / (r : ℝ)) ≤ 128 := by
            have hle1 : 1 / (r : ℝ) ≤ 1 := by rw [div_le_one hr_pos]; exact_mod_cast (by omega : 1 ≤ r)
            calc (128 : ℝ) ^ (1 / (r : ℝ)) ≤ (128 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) hle1
              _ = 128 := Real.rpow_one 128
          calc
            (K : ℝ) ^ (1 / (r : ℝ))
              ≤ (128 * (q : ℝ) ^ ((1 : ℝ) / 4 + 1 / (4 * (r : ℝ)))) ^ (1 / (r : ℝ)) :=
                  Real.rpow_le_rpow hK_pos.le hK_small (by positivity)
            _ = (128 : ℝ) ^ (1 / (r : ℝ)) *
                  ((q : ℝ) ^ ((1 : ℝ) / 4 + 1 / (4 * (r : ℝ)))) ^ (1 / (r : ℝ)) :=
                  Real.mul_rpow (by positivity) (by positivity)
            _ ≤ 128 * ((q : ℝ) ^ ((1 : ℝ) / 4 + 1 / (4 * (r : ℝ)))) ^ (1 / (r : ℝ)) := by gcongr
            _ = 128 * (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2)) := by
                  congr 1; rw [← Real.rpow_mul hq_pos.le]; congr 1; field_simp
        have hq_eps : (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2)) ≤
            (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq1) (by linarith)
        calc
          ‖∑ n ∈ Finset.Icc (M₀ + 1) (M₀ + K), χ (n : ZMod q)‖
            ≤ (K : ℝ) := norm_charSum_Icc_le_length χ M₀ K
          _ = (K : ℝ) ^ (1 - 1 / (r : ℝ)) * (K : ℝ) ^ (1 / (r : ℝ)) := by
                rw [← Real.rpow_add hK_pos, sub_add_cancel, Real.rpow_one]
          _ ≤ (K : ℝ) ^ (1 - 1 / (r : ℝ)) *
                (128 * (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2))) := by gcongr
          _ ≤ C_B * (K : ℝ) ^ (1 - 1 / (r : ℝ)) *
                (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε) := by
                have h1 : 128 * (K : ℝ) ^ (1 - 1 / (r : ℝ)) *
                    (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2)) ≤
                    C_B * (K : ℝ) ^ (1 - 1 / (r : ℝ)) *
                      (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε) := by gcongr
                linarith
      push Not at hK_small
      by_cases hK_large : (q : ℝ) ^ ((1 : ℝ) / 2 + 1 / (4 * (r : ℝ))) ≤ (K : ℝ)
      · have hCPV_CB : C_PV' ≤ C_B := (le_max_left _ _).trans (le_max_right _ _)
        have h1 := hPV q χ hχ M₀ K
        have h2 := hlog2q q hq1
        have hK_pow : (q : ℝ) ^ (((1 : ℝ) / 2 + 1 / (4 * (r : ℝ))) * (1 - 1 / (r : ℝ))) ≤
            (K : ℝ) ^ (1 - 1 / (r : ℝ)) := by
          rw [Real.rpow_mul hq_pos.le]
          exact Real.rpow_le_rpow (by positivity) hK_large hexpN_nn
        have hexp_eq : ((1 : ℝ) / 2 + 1 / (4 * (r : ℝ))) * (1 - 1 / (r : ℝ)) +
            (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε) = 1 / 2 + ε := by
          field_simp; ring
        calc
          ‖∑ n ∈ Finset.Icc (M₀ + 1) (M₀ + K), χ (n : ZMod q)‖
            ≤ C_PV * Real.sqrt (q : ℝ) * Real.log (2 * (q : ℝ)) := h1
          _ ≤ C_PV * Real.sqrt (q : ℝ) * (((2 : ℝ) ^ ε / ε) * (q : ℝ) ^ ε) := by gcongr
          _ = C_PV' * (q : ℝ) ^ (1 / 2 + ε) := by
                rw [Real.sqrt_eq_rpow, Real.rpow_add hq_pos]; dsimp [C_PV']; ring
          _ = C_PV' * (q : ℝ) ^ (((1 : ℝ) / 2 + 1 / (4 * (r : ℝ))) * (1 - 1 / (r : ℝ))) *
                (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε) := by
                symm; rw [mul_assoc, ← Real.rpow_add hq_pos, hexp_eq]
          _ ≤ C_B * (K : ℝ) ^ (1 - 1 / (r : ℝ)) *
                (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε) := by gcongr
      push Not at hK_large
      let B : ℕ := ⌊(q : ℝ) ^ (1 / (2 * (r : ℝ)))⌋₊
      have hq_2r_ge4 : (4 : ℝ) ≤ (q : ℝ) ^ (1 / (2 * (r : ℝ))) := by
        have h4_le : (4 : ℝ) ^ (8 * r) ≤ (q : ℝ) := by
          have h1 : (4 : ℝ) ≤ max (4 : ℝ) (2 * (A₀ : ℝ)) := le_max_left _ _
          calc (4 : ℝ) ^ (8 * r) ≤ (max (4 : ℝ) (2 * (A₀ : ℝ))) ^ (8 * r) := by gcongr
            _ = Q₁ := rfl
            _ ≤ (q : ℝ) := hq_ge_Q1
        have hpow_le := Real.rpow_le_rpow (by positivity) h4_le (show (0 : ℝ) ≤ 1 / (2 * (r : ℝ)) by positivity)
        rw [← Real.rpow_natCast (4 : ℝ) (8 * r), ← Real.rpow_mul (by positivity)] at hpow_le
        have h4 : (8 * r : ℕ) * (1 / (2 * (r : ℝ))) = (4 : ℝ) := by push_cast; field_simp; ring
        rw [h4] at hpow_le
        have h41 : (4 : ℝ) ≤ (4 : ℝ) ^ (4 : ℝ) := by
          calc (4 : ℝ) = (4 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 4).symm
            _ ≤ (4 : ℝ) ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        exact h41.trans hpow_le
      have hB_ub : (B : ℝ) ≤ (q : ℝ) ^ (1 / (2 * (r : ℝ))) := Nat.floor_le (by positivity)
      have hB_lb : (1 / 2 : ℝ) * (q : ℝ) ^ (1 / (2 * (r : ℝ))) ≤ (B : ℝ) := by
        have hlt := Nat.lt_floor_add_one ((q : ℝ) ^ (1 / (2 * (r : ℝ))))
        change (q : ℝ) ^ (1 / (2 * (r : ℝ))) < (B : ℝ) + 1 at hlt
        linarith
      have hB_ge2 : 2 ≤ B := by
        have : (2 : ℝ) ≤ (B : ℝ) := by linarith
        exact_mod_cast this
      have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
      have _hB_lt_q : B < q := by
        have h1 : (q : ℝ) ^ (1 / (2 * (r : ℝ))) < (q : ℝ) := by
          have hlt1 : 1 / (2 * (r : ℝ)) < 1 := by
            rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < 2 * r)
          calc (q : ℝ) ^ (1 / (2 * (r : ℝ))) < (q : ℝ) ^ (1 : ℝ) :=
              Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hq1lt) hlt1
            _ = (q : ℝ) := Real.rpow_one _
        have : (B : ℝ) < (q : ℝ) := hB_ub.trans_lt h1
        exact_mod_cast this
      let A : ℕ := ⌊(K : ℝ) / (64 * (B : ℝ))⌋₊
      have hA_ratio_ge :
          2 * (A₀ : ℝ) ≤ (K : ℝ) / (64 * (B : ℝ)) ∧
          2 * (q : ℝ) ^ (1 / 8 : ℝ) ≤ (K : ℝ) / (64 * (B : ℝ)) := by
        have hq8_ge : 2 * (A₀ : ℝ) ≤ (q : ℝ) ^ (1 / (8 : ℝ)) := by
          have h1 : (2 * (A₀ : ℝ)) ^ (8 * r) ≤ (q : ℝ) := by
            have : 2 * (A₀ : ℝ) ≤ max (4 : ℝ) (2 * (A₀ : ℝ)) := le_max_right _ _
            calc (2 * (A₀ : ℝ)) ^ (8 * r) ≤ (max (4 : ℝ) (2 * (A₀ : ℝ))) ^ (8 * r) := by gcongr
              _ = Q₁ := rfl
              _ ≤ (q : ℝ) := hq_ge_Q1
          have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / (8 * (r : ℝ)) by positivity)
          rw [← Real.rpow_natCast _ (8 * r), ← Real.rpow_mul (by positivity)] at h2
          have hexp1 : (8 * r : ℕ) * (1 / (8 * (r : ℝ))) = 1 := by push_cast; field_simp
          rw [hexp1, Real.rpow_one] at h2
          have hle8 : 1 / (8 * (r : ℝ)) ≤ 1 / 8 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
            linarith
          exact h2.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq1) hle8)
        have h8_le : (q : ℝ) ^ (1 / (8 : ℝ)) ≤ (q : ℝ) ^ ((1 : ℝ) / 4 - 1 / (4 * (r : ℝ))) := by
          apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq1)
          have h2r : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
          have : 1 / (4 * (r : ℝ)) ≤ 1 / 8 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          linarith
        have hdiv : 2 * (q : ℝ) ^ ((1 : ℝ) / 4 - 1 / (4 * (r : ℝ))) ≤ (K : ℝ) / (64 * (B : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]
          calc
            2 * (q : ℝ) ^ ((1 : ℝ) / 4 - 1 / (4 * (r : ℝ))) * (64 * (B : ℝ))
              ≤ 2 * (q : ℝ) ^ ((1 : ℝ) / 4 - 1 / (4 * (r : ℝ))) *
                  (64 * (q : ℝ) ^ (1 / (2 * (r : ℝ)))) := by gcongr
            _ = 128 * ((q : ℝ) ^ ((1 : ℝ) / 4 - 1 / (4 * (r : ℝ))) *
                  (q : ℝ) ^ (1 / (2 * (r : ℝ)))) := by ring
            _ = 128 * (q : ℝ) ^ ((1 : ℝ) / 4 + 1 / (4 * (r : ℝ))) := by
                  rw [← Real.rpow_add hq_pos]; congr 2; field_simp; ring
            _ ≤ (K : ℝ) := hK_small.le
        constructor <;> linarith [hq8_ge.trans h8_le]
      have hA_ub : (A : ℝ) ≤ (K : ℝ) / (64 * (B : ℝ)) := Nat.floor_le (by positivity)
      have hA_lb : (1 / 2 : ℝ) * ((K : ℝ) / (64 * (B : ℝ))) ≤ (A : ℝ) := by
        have hlt := Nat.lt_floor_add_one ((K : ℝ) / (64 * (B : ℝ)))
        change (K : ℝ) / (64 * (B : ℝ)) < (A : ℝ) + 1 at hlt
        have hA0_pos : (1000 : ℝ) ≤ (A₀ : ℝ) := by exact_mod_cast hA₀_1000
        linarith [hA_ratio_ge.1]
      have hA_ge_A0 : A₀ ≤ A := by
        have : (A₀ : ℝ) ≤ (A : ℝ) := by linarith [hA_ratio_ge.1]
        exact_mod_cast this
      have hA_pos : 0 < A := by omega
      have hAB_le : A * B ≤ K / 64 := by
        have h1 : (A : ℝ) * (B : ℝ) ≤ (K : ℝ) / 64 := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 64 * (B : ℝ))).mp hA_ub
          linarith
        have h2 : 64 * (A * B) ≤ K := by
          have : (64 * (A * B) : ℝ) ≤ (K : ℝ) := by linarith
          exact_mod_cast this
        exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)
      have h2A_le_K : 2 * A ≤ K := by
        have : A * 2 ≤ A * B := Nat.mul_le_mul_left A hB_ge2
        have : K / 64 ≤ K := Nat.div_le_self K 64
        omega
      have h2AK_lt_q : 2 * A * K < q := by
        have h1 : (2 * A * K : ℝ) < (q : ℝ) := by
          have hK2 : (K : ℝ) ^ 2 < (q : ℝ) ^ (1 + 1 / (2 * (r : ℝ))) := by
            calc
              (K : ℝ) ^ 2 < ((q : ℝ) ^ ((1 : ℝ) / 2 + 1 / (4 * (r : ℝ)))) ^ 2 := by gcongr
              _ = (q : ℝ) ^ (1 + 1 / (2 * (r : ℝ))) := by
                    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hq_pos.le]
                    congr 1; push_cast; field_simp; ring
          have hB_inv : (K : ℝ) / (64 * (B : ℝ)) ≤
              (K : ℝ) / (32 * (q : ℝ) ^ (1 / (2 * (r : ℝ)))) := by
            exact div_le_div_of_nonneg_left hK_pos.le (by positivity) (by linarith)
          calc
            (2 * A * K : ℝ) = 2 * (A : ℝ) * (K : ℝ) := by ring
            _ ≤ 2 * ((K : ℝ) / (32 * (q : ℝ) ^ (1 / (2 * (r : ℝ))))) * (K : ℝ) := by
                  gcongr; exact hA_ub.trans hB_inv
            _ = (K : ℝ) ^ 2 / (16 * (q : ℝ) ^ (1 / (2 * (r : ℝ)))) := by ring
            _ < (q : ℝ) ^ (1 + 1 / (2 * (r : ℝ))) / (16 * (q : ℝ) ^ (1 / (2 * (r : ℝ)))) := by
                  gcongr
            _ = (q : ℝ) / 16 := by
                  rw [Real.rpow_add hq_pos, Real.rpow_one]
                  field_simp
            _ < (q : ℝ) := by linarith
        exact_mod_cast h1
      let P_set := burgessPrimes q A
      have hA_ge_q8 : (q : ℝ) ^ (1 / 8 : ℝ) ≤ (A : ℝ) := by
        linarith [hA_ratio_ge.2]
      have hA_le_q : A ≤ q := by omega
      have hP_lb_log : (A : ℝ) / (20 * Real.log (q : ℝ)) ≤ (P_set.card : ℝ) :=
        hP_density hq hq_ge_Q3 hA_ge_A0 hA_ge_q8 hA_le_q
      have hlogq_pos : 0 < Real.log (q : ℝ) :=
        Real.log_pos (by exact_mod_cast hq1lt)
      have hP_lb : (K : ℝ) / (2560 * (B : ℝ) * Real.log (q : ℝ)) ≤ (P_set.card : ℝ) := by
        calc
          (K : ℝ) / (2560 * (B : ℝ) * Real.log (q : ℝ))
            = ((1 / 2 : ℝ) * ((K : ℝ) / (64 * (B : ℝ)))) / (20 * Real.log (q : ℝ)) := by ring
          _ ≤ (A : ℝ) / (20 * Real.log (q : ℝ)) := by gcongr
          _ ≤ (P_set.card : ℝ) := hP_lb_log
      have hP_pos : (0 : ℝ) < (P_set.card : ℝ) :=
        lt_of_lt_of_le (by positivity) hP_lb
      have hp_unit : ∀ p ∈ P_set, IsUnit (p : ZMod q) := by
        intro p hp
        exact (ZMod.isUnit_iff_coprime p q).mpr (Finset.mem_filter.mp hp).2.2
      let S := P_set ×ˢ Finset.Icc (M₀ + 1) (M₀ + K)
      let ν : ZMod q → ℕ := fun x =>
        (S.filter fun pn => (pn.2 : ZMod q) * (pn.1 : ZMod q)⁻¹ = x).card
      have hshift_avg := composite_shift_avg_step (M₀ := M₀) hr2 hC_B_pos hKq hK1
        (by omega : 1 ≤ B) hAB_le hp_unit ih
      have hν_moms := composite_nu_first_and_second_moment (M := M₀) hA_pos hKq h2AK_lt_q h2A_le_K
      have hν1 : ∑ x : ZMod q, (ν x : ℝ) = (P_set.card : ℝ) * (K : ℝ) := by
        have := hν_moms.1; exact_mod_cast this
      have hν2 : ∑ x : ZMod q, (ν x : ℝ) ^ 2 ≤ 4 * (P_set.card : ℝ) * (K : ℝ) := by
        have := hν_moms.2; exact_mod_cast this
      have hmom2r : ∑ x : ZMod q, ‖∑ b ∈ Finset.Icc 1 B, χ (x + (b : ZMod q))‖ ^ (2 * r) ≤
          K_q * (B : ℝ) ^ r * (q : ℝ) := hmoment q χ hq hχ hadm
      have hW_holder := composite_holder_step (Finset.univ : Finset (ZMod q)) hr2
        (fun x => (ν x : ℝ)) (fun x => ‖∑ b ∈ Finset.Icc 1 B, χ (x + (b : ZMod q))‖)
        (fun _ => Nat.cast_nonneg _) (fun _ => norm_nonneg _)
      have hW_bound : (∑ x : ZMod q, (ν x : ℝ) * ‖∑ b ∈ Finset.Icc 1 B, χ (x + (b : ZMod q))‖) /
            ((P_set.card : ℝ) * (B : ℝ)) ≤
          (1 / 2 : ℝ) * (K : ℝ) ^ (1 - 1 / (r : ℝ)) *
            (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε) := by
        have hW_num : ∑ x : ZMod q, (ν x : ℝ) * ‖∑ b ∈ Finset.Icc 1 B, χ (x + (b : ZMod q))‖ ≤
            ((P_set.card : ℝ) * (K : ℝ)) ^ (1 - 1 / (r : ℝ)) *
              (4 * (P_set.card : ℝ) * (K : ℝ)) ^ (1 / (2 * (r : ℝ))) *
              (K_q * (B : ℝ) ^ r * (q : ℝ)) ^ (1 / (2 * (r : ℝ))) := by
          refine hW_holder.trans ?_
          rw [hν1]
          have h1 : (∑ x : ZMod q, (ν x : ℝ) ^ 2) ^ (1 / (2 * (r : ℝ))) ≤
              (4 * (P_set.card : ℝ) * (K : ℝ)) ^ (1 / (2 * (r : ℝ))) :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => sq_nonneg _) hν2 (by positivity)
          have h2 : (∑ x : ZMod q, ‖∑ b ∈ Finset.Icc 1 B, χ (x + (b : ZMod q))‖ ^ (2 * r)) ^
                (1 / (2 * (r : ℝ))) ≤
              (K_q * (B : ℝ) ^ r * (q : ℝ)) ^ (1 / (2 * (r : ℝ))) :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _)
              hmom2r (by positivity)
          have h12 : ((P_set.card : ℝ) * (K : ℝ)) ^ (1 - 1 / (r : ℝ)) *
                (∑ x : ZMod q, (ν x : ℝ) ^ 2) ^ (1 / (2 * (r : ℝ))) ≤
              ((P_set.card : ℝ) * (K : ℝ)) ^ (1 - 1 / (r : ℝ)) *
                (4 * (P_set.card : ℝ) * (K : ℝ)) ^ (1 / (2 * (r : ℝ))) :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (by positivity) _)
          exact mul_le_mul h12 h2
            (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _) _)
            (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _))
        have halg := composite_algebra_step hr2 hP_pos hK_pos hB_pos hq_pos hKq_pos hlogq_pos
          hP_lb hB_lb hB_ub
        have hC_half : (4 * K_r * 2560 * Real.log (q : ℝ)) ^ (1 / (2 * (r : ℝ))) * 2 ≤
            (1 / 2 : ℝ) * (q : ℝ) ^ (ε / 2) :=
          composite_C_eps_step hr2 (show 0 < ε / 2 by positivity) hKr_pos hq_pos hlogq_pos.le hq_ge_Q2
        have hqpow : ((q : ℝ) ^ ε) ^ (1 / (2 * (r : ℝ))) ≤ (q : ℝ) ^ (ε / 2) := by
          rw [← Real.rpow_mul hq_pos.le]
          apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq1)
          have hfrac : 1 / (2 * (r : ℝ)) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
            linarith
          nlinarith
        have hC_eps : (4 * K_q * 2560 * Real.log (q : ℝ)) ^ (1 / (2 * (r : ℝ))) * 2 ≤
            (1 / 2 : ℝ) * (q : ℝ) ^ ε := by
          dsimp [K_q]
          rw [show 4 * (K_r * (q : ℝ) ^ ε) * 2560 * Real.log (q : ℝ) =
            (4 * K_r * 2560 * Real.log (q : ℝ)) * (q : ℝ) ^ ε by ring,
            Real.mul_rpow (by positivity) (by positivity)]
          calc
            _ = ((4 * K_r * 2560 * Real.log (q : ℝ)) ^ (1 / (2 * (r : ℝ))) * 2) *
                ((q : ℝ) ^ ε) ^ (1 / (2 * (r : ℝ))) := by ring
            _ ≤ ((1 / 2 : ℝ) * (q : ℝ) ^ (ε / 2)) * (q : ℝ) ^ (ε / 2) := by gcongr
            _ = (1 / 2 : ℝ) * (q : ℝ) ^ ε := by
                rw [mul_assoc, ← Real.rpow_add hq_pos]
                congr 2
                ring
        calc
          (∑ x : ZMod q, (ν x : ℝ) * ‖∑ b ∈ Finset.Icc 1 B, χ (x + (b : ZMod q))‖) /
              ((P_set.card : ℝ) * (B : ℝ))
            ≤ (((P_set.card : ℝ) * (K : ℝ)) ^ (1 - 1 / (r : ℝ)) *
                (4 * (P_set.card : ℝ) * (K : ℝ)) ^ (1 / (2 * (r : ℝ))) *
                (K_q * (B : ℝ) ^ r * (q : ℝ)) ^ (1 / (2 * (r : ℝ)))) /
                ((P_set.card : ℝ) * (B : ℝ)) := by gcongr
          _ ≤ (4 * K_q * 2560 * Real.log (q : ℝ)) ^ (1 / (2 * (r : ℝ))) * 2 *
                (K : ℝ) ^ (1 - 1 / (r : ℝ)) * (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2)) := halg
          _ ≤ ((1 / 2 : ℝ) * (q : ℝ) ^ ε) *
                (K : ℝ) ^ (1 - 1 / (r : ℝ)) * (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2)) := by
                gcongr
          _ = (1 / 2 : ℝ) * (K : ℝ) ^ (1 - 1 / (r : ℝ)) *
                (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε) := by
                rw [Real.rpow_add hq_pos]; ring
      have hCB_ge1 : (1 : ℝ) ≤ C_B := (le_max_right _ _).trans (le_max_right _ _)
      have hPB_pos : 0 < (P_set.card : ℝ) * (B : ℝ) := mul_pos hP_pos hB_pos
      have hdiv_avg : ‖∑ n ∈ Finset.Icc (M₀ + 1) (M₀ + K), χ (n : ZMod q)‖ ≤
          (1 / 4 : ℝ) * C_B * (K : ℝ) ^ (1 - 1 / (r : ℝ)) *
            (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε) +
          (∑ x : ZMod q, (ν x : ℝ) * ‖∑ b ∈ Finset.Icc 1 B, χ (x + (b : ZMod q))‖) /
            ((P_set.card : ℝ) * (B : ℝ)) := by
        have h1 : (P_set.card : ℝ) * (B : ℝ) *
              ‖∑ n ∈ Finset.Icc (M₀ + 1) (M₀ + K), χ (n : ZMod q)‖ ≤
            (P_set.card : ℝ) * (B : ℝ) *
              ((1 / 4 : ℝ) * C_B * (K : ℝ) ^ (1 - 1 / (r : ℝ)) *
                (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε) +
              (∑ x : ZMod q, (ν x : ℝ) * ‖∑ b ∈ Finset.Icc 1 B, χ (x + (b : ZMod q))‖) /
                ((P_set.card : ℝ) * (B : ℝ))) := by
          rw [mul_add, mul_div_cancel₀ _ hPB_pos.ne']
          exact hshift_avg
        exact le_of_mul_le_mul_left h1 hPB_pos
      have hT_nn : 0 ≤ (K : ℝ) ^ (1 - 1 / (r : ℝ)) *
          (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε) :=
        mul_nonneg (Real.rpow_nonneg hK_pos.le _) (Real.rpow_nonneg hq_pos.le _)
      have hhalf_le : (1 / 2 : ℝ) * ((K : ℝ) ^ (1 - 1 / (r : ℝ)) *
            (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε)) ≤
          (1 / 2 : ℝ) * C_B * ((K : ℝ) ^ (1 - 1 / (r : ℝ)) *
            (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε)) := by
        nlinarith only [hCB_ge1, hT_nn]
      have hCT_nn : 0 ≤ C_B * ((K : ℝ) ^ (1 - 1 / (r : ℝ)) *
          (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε)) :=
        mul_nonneg hC_B_pos.le hT_nn
      linarith only [hdiv_avg, hW_bound, hhalf_le, hCT_nn]
  rw [charSum_Icc_mod hχ M N]
  by_cases hmod0 : HMod.hMod N q = 0
  · rw [hmod0, show Finset.Icc (M + 1) (M + 0) = ∅ by simp, Finset.sum_empty, norm_zero]
    positivity
  · have hmod1 : 1 ≤ HMod.hMod N q := by omega
    have hmod_lt : HMod.hMod N q < q := Nat.mod_lt N hqpos
    have hmod_le : ((HMod.hMod N q : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.mod_le N q
    calc
      ‖∑ n ∈ Finset.Icc (M + 1) (M + HMod.hMod N q), χ (n : ZMod q)‖
        ≤ C_B * ((HMod.hMod N q : ℕ) : ℝ) ^ (1 - 1 / (r : ℝ)) *
            (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε) := hmain_lt (HMod.hMod N q) hmod1 hmod_lt M
      _ ≤ C_B * (N : ℝ) ^ (1 - 1 / (r : ℝ)) *
            (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε) := by gcongr

/-- A primitive short-block moment at the Burgess scale supplies the interval
bound for every character allowed in the theorem, including imprimitive ones. -/
theorem burgess_of_full_moment {r : ℕ} (hr : 2 ≤ r)
    (moduli : ℕ → Prop)
    (hdiv : ∀ {d q : ℕ}, d ∣ q → moduli q → moduli d)
    (hmoment : ∀ δ : ℝ, 0 < δ →
      ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        2 ≤ q → χ.IsPrimitive → χ ≠ 1 →
        moduli q →
        ∀ B : ℕ, B ^ (2 * r) ≤ q →
          (∑ x : ZMod q, ‖∑ b ∈ Finset.Icc 1 B, χ (x + (b : ZMod q))‖ ^ (2 * r)) ≤
            K * (q : ℝ) ^ δ * ((q : ℝ) * (B : ℝ) ^ r + (B : ℝ) ^ (2 * r) * Real.sqrt q))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q M H : ℕ) (χ : ℕ → ℂ),
      2 ≤ q → 1 ≤ H → moduli q →
      χ 1 = 1 → (∀ n : ℕ, ¬Nat.Coprime n q → χ n = 0) →
      (∀ m n : ℕ, χ (m * n) = χ m * χ n) → (∀ n : ℕ, χ (n + q) = χ n) →
      (∃ n : ℕ, Nat.Coprime n q ∧ χ n ≠ 1) →
      ‖∑ n ∈ Finset.Icc (M + 1) (M + H), χ n‖ ≤
        C * (H : ℝ) ^ (1 - 1 / (r : ℝ)) *
          (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε) := by
  let admissible := fun (q : ℕ) (χ : DirichletCharacter ℂ q) =>
    χ.IsPrimitive ∧ moduli q
  have hnormalize (e : ℝ) (he : 0 < e) :
      ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        2 ≤ q → χ ≠ 1 → admissible q χ →
        let B : ℕ := ⌊(q : ℝ) ^ (1 / (2 * (r : ℝ)))⌋₊
        (∑ x : ZMod q, ‖∑ b ∈ Finset.Icc 1 B, χ (x + (b : ZMod q))‖ ^ (2 * r)) ≤
          K * (q : ℝ) ^ e * (B : ℝ) ^ r * (q : ℝ) := by
    obtain ⟨K, hK, hbound⟩ := hmoment e he
    refine ⟨2 * K, by positivity, ?_⟩
    intro q _ χ hq hχ hadm B
    have hq0 : 0 ≤ (q : ℝ) := by positivity
    have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
    have hB : (B : ℝ) ≤ (q : ℝ) ^ (1 / (2 * (r : ℝ))) := Nat.floor_le (by positivity)
    have hBpow : (B : ℝ) ^ (2 * r) ≤ q := by
      calc
        (B : ℝ) ^ (2 * r) ≤ ((q : ℝ) ^ (1 / (2 * (r : ℝ)))) ^ (2 * r) := by gcongr
        _ = q := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hq0, Nat.cast_mul, Nat.cast_ofNat,
            one_div_mul_cancel (by positivity : 2 * (r : ℝ) ≠ 0), Real.rpow_one]
    have hBnat : B ^ (2 * r) ≤ q := by exact_mod_cast hBpow
    have hBr : (B : ℝ) ^ r ≤ Real.sqrt q := by
      rw [← sq_le_sq₀ (by positivity) (by positivity), Real.sq_sqrt hq0, ← pow_mul,
        mul_comm r 2]
      exact hBpow
    have hlarge : (B : ℝ) ^ (2 * r) * Real.sqrt q ≤ (B : ℝ) ^ r * q := by
      rw [two_mul, pow_add, mul_assoc]
      gcongr
      calc
        (B : ℝ) ^ r * Real.sqrt q ≤ Real.sqrt q * Real.sqrt q := by gcongr
        _ = q := Real.mul_self_sqrt hq0
    refine (hbound q χ hq hadm.1 hχ hadm.2 B hBnat).trans ?_
    calc
      _ ≤ K * (q : ℝ) ^ e * ((q : ℝ) * (B : ℝ) ^ r + (B : ℝ) ^ r * q) := by gcongr
      _ = _ := by ring
  refine burgess_of_primitive (by omega) (r := r) moduli (@hdiv) ?_ hε
  intro e he
  obtain ⟨C, hC, hbound⟩ := burgess_of_moment hr admissible hnormalize he
  refine ⟨C, hC, ?_⟩
  intro q _ χ hq hadm hprim M H hH
  exact hbound q χ hq (primitive_ne_one hq hprim) ⟨hprim, hadm⟩ M H hH

end

end Conjectures.Goldbach.PetrowYoungBurgessAux
