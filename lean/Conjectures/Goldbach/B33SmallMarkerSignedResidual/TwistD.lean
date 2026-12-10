import Conjectures.Goldbach.B33SmallMarkerSignedResidual.TwistC

open Complex MeasureTheory Set Filter Topology
namespace TwistedGRH
theorem residue_twisted_bound_of {K : ℝ} (hK : 0 < K) (hb : ∀ (N : ℕ) (η : ℝ), 16 ≤ N → |η| ≤ 1 →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → q ≤ N →
      ‖∑ n ∈ Finset.range N, χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          exo (n * η)‖ ≤ K * Real.log N ^ 2 * (Real.sqrt N + Real.sqrt |η| * N)) :
    ∀ (N : ℕ) (η : ℝ), 16 ≤ N → |η| ≤ 1 →
      ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → q ≤ N →
      ‖(∑ n ∈ (Finset.range N).filter (fun n : ℕ => ((n : ℕ) : ZMod q) = a),
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * exo (n * η)) -
        (1 / (q.totient : ℂ)) * ∑ n ∈ (Finset.range N).filter (fun n : ℕ => IsUnit ((n : ℕ) : ZMod q)),
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * exo (n * η)‖ ≤
        (K) * Real.log N ^ 2 * (Real.sqrt N + Real.sqrt |η| * N) := by
  classical
  intro N η h16 hη q _ a ha hqN
  have hφpos : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  set B := K * Real.log N ^ 2 * (Real.sqrt N + Real.sqrt |η| * N) with hBdef
  have hort : ∀ n : ℕ, (if (n : ZMod q) = a then (1 : ℂ) else 0) =
      (1 / (q.totient : ℂ)) *
        ∑ χ : DirichletCharacter ℂ q, χ (n : ZMod q) * (starRingEnd ℂ) (χ a) := by
    intro n
    have hφ0 : (q.totient : ℂ) ≠ 0 := by exact_mod_cast hφpos.ne'
    rw [TwistedGRHResidue.sum_char_mul_conj _ ha]
    split_ifs
    · field_simp
    · simp
  have hS : ∑ n ∈ (Finset.range N).filter (fun n : ℕ => ((n : ℕ) : ZMod q) = a),
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * exo (n * η) =
      ∑ χ : DirichletCharacter ℂ q, (1 / (q.totient : ℂ)) * ((starRingEnd ℂ) (χ a) *
        ∑ n ∈ Finset.range N, χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          exo (n * η)) := by
    rw [Finset.sum_filter]
    have e1 : ∀ n ∈ Finset.range N, (if (n : ZMod q) = a then
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * exo (n * η) else 0) =
        ∑ χ : DirichletCharacter ℂ q, (1 / (q.totient : ℂ)) * ((starRingEnd ℂ) (χ a) *
          (χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * exo (n * η))) := by
      intro n _
      have h := hort n
      have e2 : (if (n : ZMod q) = a then
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * exo (n * η) else 0) =
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * exo (n * η) *
            (if (n : ZMod q) = a then (1 : ℂ) else 0) := by
        split_ifs <;> ring
      rw [e2, h, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun χ _ => ?_
      ring
    rw [Finset.sum_congr rfl e1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  have hprin : (1 / (q.totient : ℂ)) * ((starRingEnd ℂ) ((1 : DirichletCharacter ℂ q) a) *
      ∑ n ∈ Finset.range N, (1 : DirichletCharacter ℂ q) (n : ZMod q) *
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * exo (n * η)) =
      (1 / (q.totient : ℂ)) * ∑ n ∈ (Finset.range N).filter (fun n : ℕ => IsUnit ((n : ℕ) : ZMod q)),
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * exo (n * η) := by
    rw [MulChar.one_apply ha, map_one, one_mul, Finset.sum_filter]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hu : IsUnit (n : ZMod q)
    · rw [MulChar.one_apply hu, if_pos hu, one_mul]
    · rw [MulChar.map_nonunit _ hu, if_neg hu]; ring
  rw [hS, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ q)), hprin]
  rw [add_sub_cancel_left]
  have hterm : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
      ‖(1 / (q.totient : ℂ)) * ((starRingEnd ℂ) (χ a) *
        ∑ n ∈ Finset.range N, χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          exo (n * η))‖ ≤ (1 / (q.totient : ℝ)) * B := by
    intro χ hχ
    have hχ1 : χ ≠ 1 := Finset.ne_of_mem_erase hχ
    have h1 := hb N η h16 hη q χ hχ1 hqN
    rw [norm_mul, norm_mul, Complex.norm_conj]
    have hn1 : ‖χ a‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
    have hdiv : ‖(1 / (q.totient : ℂ))‖ = 1 / (q.totient : ℝ) := by
      rw [norm_div, norm_one, Complex.norm_natCast]
    rw [hdiv]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc ‖χ a‖ * _ ≤ 1 * B := mul_le_mul hn1 h1 (norm_nonneg _) zero_le_one
      _ = B := one_mul B
  have hB0 : 0 ≤ B := by
    have : 0 ≤ Real.sqrt (N : ℝ) + Real.sqrt |η| * N := by positivity
    rw [hBdef]; positivity
  calc _ ≤ ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
        (1 / (q.totient : ℝ)) * B := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _ = (((Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1).card : ℝ) *
        ((1 / (q.totient : ℝ)) * B) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (q.totient : ℝ) * ((1 / (q.totient : ℝ)) * B) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have := Finset.card_erase_le (s := (Finset.univ : Finset (DirichletCharacter ℂ q))) (a := 1)
        rw [TwistedGRHResidue.card_chars] at this
        exact_mod_cast this
    _ = B := by field_simp

theorem residue_twisted_bound (hGRH : GRHH) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) (η : ℝ), 16 ≤ N → |η| ≤ 1 →
      ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → q ≤ N →
      ‖(∑ n ∈ (Finset.range N).filter (fun n : ℕ => ((n : ℕ) : ZMod q) = a),
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * exo (n * η)) -
        (1 / (q.totient : ℂ)) * ∑ n ∈ (Finset.range N).filter (fun n : ℕ => IsUnit ((n : ℕ) : ZMod q)),
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * exo (n * η)‖ ≤
        K * Real.log N ^ 2 * (Real.sqrt N + Real.sqrt |η| * N) := by
  obtain ⟨K, hK, hb⟩ := sharp_twisted_bound hGRH
  exact ⟨K, hK, residue_twisted_bound_of hK hb⟩

lemma mean_dev_bound {q : ℕ} [NeZero q] (A e : ZMod q → ℂ)
    (he1 : ∀ r, IsUnit r → ‖e r‖ = 1) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ‖∑ r, A r * χ r‖ ≤ B) :
    ‖(∑ r ∈ Finset.univ.filter IsUnit, A r * e r) -
      (∑ r ∈ Finset.univ.filter IsUnit, A r) / (q.totient : ℂ) * ∑ r ∈ Finset.univ.filter IsUnit, e r‖ ≤
      Real.sqrt q.totient * B := by
  classical
  set U : Finset (ZMod q) := Finset.univ.filter IsUnit with hU
  have hUcard : U.card = q.totient := by rw [hU, TwistedGRHResidue.card_units_filter]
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
    calc ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q), ‖∑ r, A' r * χ r‖ ^ 2
        ≤ ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q), B ^ 2 := by
          refine Finset.sum_le_sum fun χ hχ => ?_
          have hχ1 : χ ≠ 1 := Finset.ne_of_mem_erase hχ
          rw [hhat χ hχ1]
          exact pow_le_pow_left₀ (norm_nonneg _) (hB χ hχ1) 2
      _ = ((Finset.univ.erase (1 : DirichletCharacter ℂ q)).card : ℝ) * B ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ q.totient * B ^ 2 := by
          gcongr
          have := Finset.card_erase_le (s := (Finset.univ : Finset (DirichletCharacter ℂ q))) (a := 1)
          rw [TwistedGRHResidue.card_chars] at this
          exact_mod_cast this
  have hvar : ∑ r ∈ U, ‖A' r‖ ^ 2 ≤ B ^ 2 := by
    have hP := TwistedGRHResidue.parseval A'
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
  rw [hS, add_sub_cancel_right]
  exact hdev

lemma decomp_main {q : ℕ} [NeZero q] (a : ℤ) (ha : a.natAbs.Coprime q) (M : ℕ) (g : ℕ → ℂ)
    (hg : ∀ n, ‖g n‖ ≤ 1) (B : ℝ) (hB0 : 0 ≤ B)
    (hchar : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖∑ n ∈ Finset.range M, (χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) * g n‖ ≤ B) :
    ‖(∑ n ∈ Finset.range M, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n *
        TwistedGRHResidue.ex ((n : ℝ) * ((a : ℝ) / (q : ℝ)))) -
      ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ) *
        ∑ n ∈ (Finset.range M).filter (fun n => n.Coprime q),
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n‖ ≤
      Real.sqrt q.totient * B + (Real.log q / Real.log 2) * Real.log M := by
  classical
  set α : ℝ := (a : ℝ) / (q : ℝ) with hα
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hunitn : ∀ n : ℕ, n.Coprime q → IsUnit ((n : ZMod q)) := fun n h =>
    (ZMod.isUnit_iff_coprime n q).mpr h
  have hnotunit : ∀ n : ℕ, ¬ n.Coprime q → ¬ IsUnit ((n : ZMod q)) := fun n h hu =>
    h ((ZMod.isUnit_iff_coprime n q).mp hu)
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range M) (fun n => n.Coprime q)
    (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n * TwistedGRHResidue.ex ((n : ℝ) * α))]
  have hNC : ‖∑ n ∈ (Finset.range M).filter (fun n => ¬ n.Coprime q),
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n * TwistedGRHResidue.ex ((n : ℝ) * α)‖ ≤
        (Real.log q / Real.log 2) * Real.log M := by
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun n _ => ?_) (TwistedGRHResidue.nonunit_part_le hq1 M)
    rw [norm_mul, norm_mul, TwistedGRHResidue.norm_ex, mul_one, norm_vM]
    exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (hg n)
  set A : ZMod q → ℂ := fun r => ∑ n ∈ ((Finset.range M).filter (fun n => n.Coprime q)).filter
      (fun n : ℕ => ((n : ZMod q)) = r), ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n with hA
  set e : ZMod q → ℂ := fun r => TwistedGRHResidue.ex (((r.val : ℕ) : ℝ) * α) with he
  have hunit : ∑ n ∈ (Finset.range M).filter (fun n => n.Coprime q),
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n * TwistedGRHResidue.ex ((n : ℝ) * α) =
        ∑ r ∈ Finset.univ.filter IsUnit, A r * e r := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.range M).filter (fun n => n.Coprime q))
      (t := Finset.univ.filter IsUnit) (g := fun n : ℕ => ((n : ZMod q)))]
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [hA, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hnr : ((n : ZMod q)) = r := (Finset.mem_filter.mp hn).2
      congr 1
      rw [he]
      have hval : r.val = n % q := by rw [← hnr, ZMod.val_natCast]
      have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
      have hdecomp : (n : ℝ) * α = ((r.val : ℕ) : ℝ) * α + ((((n / q : ℕ) : ℤ) * a : ℤ) : ℝ) := by
        rw [hval, hα]
        have hn' : (n : ℝ) = ((n % q : ℕ) : ℝ) + (q : ℝ) * ((n / q : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mod_add_div n q).symm
        rw [Int.cast_mul, Int.cast_natCast]
        conv_lhs => rw [hn']
        field_simp
      rw [hdecomp, TwistedGRHResidue.ex_add_int]
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hunitn n (Finset.mem_filter.mp hn).2
  have hchar' : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ‖∑ r, A r * χ r‖ ≤ B := by
    intro χ hχ
    have h1 : ∑ r, A r * χ r = ∑ n ∈ (Finset.range M).filter (fun n => n.Coprime q),
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n * χ n := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.range M).filter (fun n => n.Coprime q))
        (t := Finset.univ) (g := fun n : ℕ => ((n : ZMod q))) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hA, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [(Finset.mem_filter.mp hn).2]
    have h2 : ∑ n ∈ (Finset.range M).filter (fun n => n.Coprime q),
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n * χ n =
          ∑ n ∈ Finset.range M, (χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) * g n := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hc : n.Coprime q
      · rw [if_pos hc]; ring
      · rw [if_neg hc, MulChar.map_nonunit χ (hnotunit n hc)]; ring
    rw [h1, h2]
    exact hchar χ hχ
  have hdev := mean_dev_bound A e (fun r _ => TwistedGRHResidue.norm_ex _) B hB0 hchar'
  have hram : ∑ r ∈ Finset.univ.filter IsUnit, e r = ((ArithmeticFunction.moebius q : ℤ) : ℂ) := by
    rw [he]; exact TwistedGRHResidue.ramanujan_units_eq_moebius a ha
  have hsumA : ∑ r ∈ Finset.univ.filter IsUnit, A r =
      ∑ n ∈ (Finset.range M).filter (fun n => n.Coprime q),
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n := by
    rw [hA]
    refine Finset.sum_fiberwise_of_maps_to (g := fun n : ℕ => ((n : ZMod q))) ?_ _
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hunitn n (Finset.mem_filter.mp hn).2
  rw [hram, hsumA] at hdev
  rw [hunit]
  set Sc := ∑ n ∈ (Finset.range M).filter (fun n => n.Coprime q),
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n
  set NC := ∑ n ∈ (Finset.range M).filter (fun n => ¬ n.Coprime q),
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n * TwistedGRHResidue.ex ((n : ℝ) * α)
  set U := ∑ r ∈ Finset.univ.filter IsUnit, A r * e r
  have hre : U + NC - ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ) * Sc =
      (U - Sc / (q.totient : ℂ) * ((ArithmeticFunction.moebius q : ℤ) : ℂ)) + NC := by ring
  rw [hre]
  exact (norm_add_le _ _).trans (add_le_add hdev hNC)

lemma mean_part_diff {K : ℝ} (hb : TP K) {N : ℕ} {Hw η : ℝ} (hH : 1 ≤ Hw) (hN : 2 + Hw ≤ N)
    (h16 : 16 ≤ N) (hη : |η| ≤ 1) {q : ℕ} (hq1 : 1 ≤ q) :
    ‖(∑ n ∈ (Finset.range N).filter (fun n => n.Coprime q),
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * (((wt N Hw n : ℝ) : ℂ) * exo (n * η))) -
        Wm N Hw η‖ ≤
      K * Real.log N ^ 2 * (Real.sqrt N + Real.sqrt |η| * N) +
        (Real.log q / Real.log 2) * Real.log N := by
  classical
  have h16' : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h16
  have h1 := hb N Hw η hH hN h16' hη 1 (1 : DirichletCharacter ℂ 1)
    (DirichletCharacter.isPrimitive_one_level_one) (by exact_mod_cast (show 1 ≤ N by omega)) N le_rfl
  rw [if_pos rfl] at h1
  have e1 : ∑ n ∈ Finset.range N, ((1 : DirichletCharacter ℂ 1) (n : ZMod 1) *
      (ArithmeticFunction.vonMangoldt n : ℂ)) * ((wt N Hw n : ℝ) : ℂ) * exo (n * η) =
      ∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        (((wt N Hw n : ℝ) : ℂ) * exo (n * η)) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [MulChar.one_apply (isUnit_of_subsingleton _), one_mul, mul_assoc]
  rw [e1] at h1
  set f : ℕ → ℂ := fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        (((wt N Hw n : ℝ) : ℂ) * exo (n * η)) with hf
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun n => n.Coprime q) f
  have hNC : ‖∑ n ∈ (Finset.range N).filter (fun n => ¬ n.Coprime q), f n‖ ≤
      (Real.log q / Real.log 2) * Real.log N := by
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun n _ => ?_) (TwistedGRHResidue.nonunit_part_le hq1 N)
    rw [hf]; dsimp only
    rw [norm_mul, norm_vM]
    exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (norm_wexo_le N Hw η n)
  set Sc := ∑ n ∈ (Finset.range N).filter (fun n => n.Coprime q), f n
  set Sn := ∑ n ∈ (Finset.range N).filter (fun n => ¬ n.Coprime q), f n
  set Sa := ∑ n ∈ Finset.range N, f n
  have hSc : Sc - Wm N Hw η = (Sa - Wm N Hw η) - Sn := by rw [← hsplit]; ring
  rw [hSc]
  exact (norm_sub_le _ _).trans (add_le_add h1 hNC)

theorem major_arc_smooth {K : ℝ} (hK : 0 < K) (hb : TP K) {N : ℕ} {Hw η : ℝ} (hH : 1 ≤ Hw)
    (hN : 2 + Hw ≤ N) (h16 : 16 ≤ N) (hη : |η| ≤ 1) {q : ℕ} (hq : 0 < q) (hqN : q ≤ N) (a : ℤ)
    (ha : a.natAbs.Coprime q) :
    ‖(∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ((wt N Hw n : ℝ) : ℂ) *
        TwistedGRHResidue.ex ((n : ℝ) * ((a : ℝ) / (q : ℝ) + η))) -
      ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ) * Wm N Hw η‖ ≤
      (K + 2) * (Real.sqrt q + 2) * (Real.log N ^ 2 * (Real.sqrt N + Real.sqrt |η| * N)) := by
  haveI : NeZero q := ⟨hq.ne'⟩
  have hNR : (16 : ℝ) ≤ N := by exact_mod_cast h16
  have hN0 : (0 : ℝ) < N := by linarith
  have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast hq
  set L := Real.log N with hL
  have hL1 : 1 ≤ L := log_ge_one_of_16 hNR
  set E0 := Real.sqrt N + Real.sqrt |η| * N with hE0
  have hsN1 : 1 ≤ Real.sqrt N := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have hE01 : 1 ≤ E0 := by
    have : 0 ≤ Real.sqrt |η| * N := by positivity
    rw [hE0]; linarith
  set c := Real.log q / Real.log 2 with hc
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogq0 : 0 ≤ Real.log q := Real.log_nonneg hq1R
  have hc0 : 0 ≤ c := div_nonneg hlogq0 (by linarith)
  have hc2 : c ≤ 2 * L := by
    have h1 : Real.log q ≤ L := Real.log_le_log (by linarith) (by exact_mod_cast hqN)
    rw [hc, div_le_iff₀ (by linarith)]
    calc Real.log q ≤ L := h1
      _ = L * 1 := (mul_one L).symm
      _ ≤ L * (2 * Real.log 2) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = 2 * L * Real.log 2 := by ring
  set g : ℕ → ℂ := fun n => ((wt N Hw n : ℝ) : ℂ) * exo (n * η) with hg
  have e0 : ∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
      ((wt N Hw n : ℝ) : ℂ) * TwistedGRHResidue.ex ((n : ℝ) * ((a : ℝ) / (q : ℝ) + η)) =
      ∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n *
        TwistedGRHResidue.ex ((n : ℝ) * ((a : ℝ) / (q : ℝ))) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    have : (n : ℝ) * ((a : ℝ) / (q : ℝ) + η) = (n : ℝ) * ((a : ℝ) / (q : ℝ)) + n * η := by ring
    rw [this, TwistedGRHResidue.ex_add]
    simp only [hg, exo_eq_ex]
    ring
  rw [e0]
  have hB0 : 0 ≤ K * L ^ 2 * E0 + c * L := by positivity
  have hdm := decomp_main a ha N g (fun n => norm_wexo_le N Hw η n) (K * L ^ 2 * E0 + c * L) hB0
    (fun χ hχ => char_bound_all hb hH hN h16 hη χ hχ hqN)
  have hmp := mean_part_diff hb hH hN h16 hη hq
  set S := ∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n *
        TwistedGRHResidue.ex ((n : ℝ) * ((a : ℝ) / (q : ℝ)))
  set Sc := ∑ n ∈ (Finset.range N).filter (fun n => n.Coprime q),
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n
  set μq : ℂ := ((ArithmeticFunction.moebius q : ℤ) : ℂ) with hμq
  set φ : ℝ := (q.totient : ℝ) with hφ
  have hφ1 : 1 ≤ φ := by rw [hφ]; exact_mod_cast Nat.totient_pos.mpr hq
  have hφq : φ ≤ q := by rw [hφ]; exact_mod_cast Nat.totient_le q
  have hμ : ‖μq / (q.totient : ℂ)‖ ≤ 1 / φ := by
    rw [norm_div, Complex.norm_natCast, hμq, Complex.norm_intCast]
    apply div_le_div_of_nonneg_right _ (by linarith)
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have hsplit : S - μq / (q.totient : ℂ) * Wm N Hw η =
      (S - μq / (q.totient : ℂ) * Sc) + μq / (q.totient : ℂ) * (Sc - Wm N Hw η) := by ring
  have hT : K * L ^ 2 * E0 + c * L ≤ (K + 2) * (L ^ 2 * E0) := by
    have : c * L ≤ 2 * (L ^ 2 * E0) := by
      have h1 : c * L ≤ 2 * L * L := mul_le_mul_of_nonneg_right hc2 (by linarith)
      have h2 : 2 * L * L ≤ 2 * (L ^ 2 * E0) := by nlinarith
      linarith
    nlinarith
  have hrφ : Real.sqrt φ ≤ Real.sqrt q := Real.sqrt_le_sqrt hφq
  have hY0 : 0 ≤ (K + 2) * (L ^ 2 * E0) := by positivity
  calc ‖S - μq / (q.totient : ℂ) * Wm N Hw η‖
      ≤ ‖S - μq / (q.totient : ℂ) * Sc‖ + ‖μq / (q.totient : ℂ)‖ * ‖Sc - Wm N Hw η‖ := by
        rw [hsplit]; exact (norm_add_le _ _).trans (by rw [norm_mul])
    _ ≤ (Real.sqrt φ * (K * L ^ 2 * E0 + c * L) + c * L) + 1 / φ * (K * L ^ 2 * E0 + c * L) := by
        apply add_le_add hdm
        exact mul_le_mul hμ hmp (norm_nonneg _) (by positivity)
    _ ≤ (Real.sqrt q * ((K + 2) * (L ^ 2 * E0)) + (K + 2) * (L ^ 2 * E0)) +
          1 * ((K + 2) * (L ^ 2 * E0)) := by
        have h1 : Real.sqrt φ * (K * L ^ 2 * E0 + c * L) ≤ Real.sqrt q * ((K + 2) * (L ^ 2 * E0)) :=
          mul_le_mul hrφ hT hB0 (Real.sqrt_nonneg _)
        have h2 : c * L ≤ (K + 2) * (L ^ 2 * E0) := by
          have : 0 ≤ K * L ^ 2 * E0 := by positivity
          linarith
        have h3 : 1 / φ * (K * L ^ 2 * E0 + c * L) ≤ 1 * ((K + 2) * (L ^ 2 * E0)) := by
          apply mul_le_mul _ hT hB0 zero_le_one
          rw [div_le_one (by linarith)]; exact hφ1
        linarith
    _ = (K + 2) * (Real.sqrt q + 2) * (L ^ 2 * E0) := by ring

theorem major_arc_of {K : ℝ} (hK : 0 < K) (hb : TP K) :
    ∀ (N : ℕ) (η : ℝ), 16 ≤ N → |η| ≤ 1 →
      ∀ (q : ℕ), 0 < q → q ≤ N → ∀ (a : ℤ), a.natAbs.Coprime q →
      ‖(∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          TwistedGRHResidue.ex ((n : ℝ) * ((a : ℝ) / (q : ℝ) + η))) -
        ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ) * Wm N (Real.sqrt N) η‖ ≤
        (K + 4) * (Real.sqrt q + 2) * (Real.log N ^ 2 * (Real.sqrt N + Real.sqrt |η| * N)) := by
  intro N η h16 hη q hq hqN a ha
  have hNR : (16 : ℝ) ≤ N := by exact_mod_cast h16
  have hN0 : (0 : ℝ) < N := by linarith
  have hsN : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN0.le
  have hs4 : 4 ≤ Real.sqrt N := by
    have h := Real.sqrt_le_sqrt hNR
    rwa [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
  set H := Real.sqrt (N : ℝ) with hHdef
  have hH1 : 1 ≤ H := by linarith
  have hHN : 2 + H ≤ (N : ℝ) := by nlinarith
  have hsm := major_arc_smooth hK hb hH1 hHN h16 hη hq hqN a ha
  have hss := sharp_smooth hH1 hHN (fun n => TwistedGRHResidue.ex ((n : ℝ) * ((a : ℝ) / (q : ℝ) + η)))
    (fun n => le_of_eq (TwistedGRHResidue.norm_ex _))
  set L := Real.log N with hL
  have hL1 : 1 ≤ L := log_ge_one_of_16 hNR
  set E0 := Real.sqrt N + Real.sqrt |η| * N with hE0
  have hHE : H ≤ E0 := by
    have : 0 ≤ Real.sqrt |η| * N := by positivity
    rw [hE0, hHdef]; linarith
  have hsq0 : 0 ≤ Real.sqrt (q : ℝ) := Real.sqrt_nonneg _
  have hcost : (H + 1) * L ≤ 2 * (Real.sqrt q + 2) * (L ^ 2 * E0) := by
    have h1 : (H + 1) * L ≤ 2 * H * L := by nlinarith
    have h2 : 2 * H * L ≤ 2 * (L ^ 2 * E0) := by nlinarith
    have h3 : 2 * (L ^ 2 * E0) ≤ 2 * (Real.sqrt q + 2) * (L ^ 2 * E0) := by
      have : 0 ≤ L ^ 2 * E0 := by positivity
      nlinarith
    linarith
  set Ss := ∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
      TwistedGRHResidue.ex ((n : ℝ) * ((a : ℝ) / (q : ℝ) + η))
  set Sw := ∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
      ((wt N H n : ℝ) : ℂ) * TwistedGRHResidue.ex ((n : ℝ) * ((a : ℝ) / (q : ℝ) + η))
  set Mt := ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ) * Wm N H η
  calc ‖Ss - Mt‖ = ‖(Ss - Sw) + (Sw - Mt)‖ := by congr 1; ring
    _ ≤ ‖Ss - Sw‖ + ‖Sw - Mt‖ := norm_add_le _ _
    _ ≤ (H + 1) * L + (K + 2) * (Real.sqrt q + 2) * (L ^ 2 * E0) := add_le_add hss hsm
    _ ≤ (K + 4) * (Real.sqrt q + 2) * (L ^ 2 * E0) := by nlinarith

theorem major_arc (hGRH : GRHH) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) (η : ℝ), 16 ≤ N → |η| ≤ 1 →
      ∀ (q : ℕ), 0 < q → q ≤ N → ∀ (a : ℤ), a.natAbs.Coprime q →
      ‖(∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          TwistedGRHResidue.ex ((n : ℝ) * ((a : ℝ) / (q : ℝ) + η))) -
        ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ) * Wm N (Real.sqrt N) η‖ ≤
        K * (Real.sqrt q + 2) * (Real.log N ^ 2 * (Real.sqrt N + Real.sqrt |η| * N)) := by
  obtain ⟨K, hK, hb⟩ := exists_TP hGRH
  exact ⟨K + 4, by linarith, major_arc_of hK hb⟩

theorem all_beta_bound_of {K : ℝ} (hK : 0 < K) (hb : TP K) :
    ∀ (N : ℕ), 16 ≤ N → ∀ β : ℝ, ∃ (q : ℕ) (a : ℤ), 0 < q ∧ q ^ 2 ≤ N ∧
      a.natAbs.Coprime q ∧ |β - a / q| ≤ 1 / (q * Real.sqrt N) ∧
      ‖∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * TwistedGRHResidue.ex (n * β)‖ ≤
        (4 * K + 10) * Real.log N ^ 2 * ((N : ℝ) / Real.sqrt (max (q : ℝ) (q * N * |β - a / q|))) := by
  intro N h16 β
  set n0 := Nat.sqrt N with hn0
  have hn0pos : 0 < n0 := Nat.sqrt_pos.mpr (by omega)
  obtain ⟨j, k, hk0, hkn, hjk⟩ := Real.exists_int_int_abs_mul_sub_le β hn0pos
  set r : ℚ := (j : ℚ) / (k : ℚ) with hr
  have hrR : ((r.num : ℝ) / (r.den : ℝ)) = (j : ℝ) / (k : ℝ) := by
    have h1 : ((r : ℚ) : ℝ) = (r.num : ℝ) / (r.den : ℝ) := Rat.cast_def r
    have h2 : ((r : ℚ) : ℝ) = (j : ℝ) / (k : ℝ) := by rw [hr]; push_cast; ring
    rw [← h1, h2]
  have hden_dvd : (r.den : ℤ) ∣ k := by
    have := Rat.den_dvd j k
    rwa [Rat.divInt_eq_div] at this
  have hden_le : (r.den : ℤ) ≤ k := Int.le_of_dvd hk0 hden_dvd
  have hqk : (r.den : ℝ) ≤ (k : ℝ) := by exact_mod_cast hden_le
  have hq0 : 0 < r.den := r.den_pos
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have hkn' : (k : ℝ) ≤ n0 := by exact_mod_cast hkn
  have hNR : (16 : ℝ) ≤ N := by exact_mod_cast h16
  have hsqN : Real.sqrt N < (n0 : ℝ) + 1 := by
    have h := Nat.lt_succ_sqrt' N
    have h' : (N : ℝ) < ((n0 : ℝ) + 1) ^ 2 := by exact_mod_cast h
    rw [Real.sqrt_lt' (by positivity)]; exact h'
  refine ⟨r.den, r.num, hq0, ?_, r.reduced, ?_, ?_⟩
  · have h1 : r.den ≤ n0 := by
      have : (r.den : ℤ) ≤ (n0 : ℤ) := hden_le.trans (by exact_mod_cast hkn)
      exact_mod_cast this
    calc r.den ^ 2 ≤ n0 ^ 2 := Nat.pow_le_pow_left h1 2
      _ ≤ N := Nat.sqrt_le' N
  · rw [hrR]
    have hqR : (0 : ℝ) < r.den := by exact_mod_cast hq0
    have hsN0 : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have e1 : β - (j : ℝ) / (k : ℝ) = ((k : ℝ) * β - j) / k := by field_simp
    rw [e1, abs_div, abs_of_pos hkR, div_le_div_iff₀ hkR (by positivity)]
    have h2 : |(k : ℝ) * β - j| ≤ 1 / ((n0 : ℝ) + 1) := by exact_mod_cast hjk
    have h3 : 1 / ((n0 : ℝ) + 1) ≤ 1 / Real.sqrt N :=
      one_div_le_one_div_of_le hsN0 hsqN.le
    have h4 : |(k : ℝ) * β - j| * Real.sqrt N ≤ 1 := by
      have := mul_le_mul_of_nonneg_right (h2.trans h3) hsN0.le
      rwa [one_div_mul_cancel hsN0.ne'] at this
    calc |(k : ℝ) * β - j| * ((r.den : ℝ) * Real.sqrt N)
        = (|(k : ℝ) * β - j| * Real.sqrt N) * r.den := by ring
      _ ≤ 1 * r.den := mul_le_mul_of_nonneg_right h4 hqR.le
      _ ≤ 1 * k := by linarith
  · have hcop := r.reduced
    have hqN2 : r.den ^ 2 ≤ N := by
      have h1 : r.den ≤ n0 := by
        have : (r.den : ℤ) ≤ (n0 : ℤ) := hden_le.trans (by exact_mod_cast hkn)
        exact_mod_cast this
      calc r.den ^ 2 ≤ n0 ^ 2 := Nat.pow_le_pow_left h1 2
        _ ≤ N := Nat.sqrt_le' N
    have hβ : |β - (r.num : ℝ) / (r.den : ℝ)| ≤ 1 / ((r.den : ℝ) * Real.sqrt N) := by
      rw [hrR]
      have hqR : (0 : ℝ) < r.den := by exact_mod_cast hq0
      have hsN0 : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by linarith)
      have e1 : β - (j : ℝ) / (k : ℝ) = ((k : ℝ) * β - j) / k := by field_simp
      rw [e1, abs_div, abs_of_pos hkR, div_le_div_iff₀ hkR (by positivity)]
      have h2 : |(k : ℝ) * β - j| ≤ 1 / ((n0 : ℝ) + 1) := by exact_mod_cast hjk
      have h3 : 1 / ((n0 : ℝ) + 1) ≤ 1 / Real.sqrt N :=
        one_div_le_one_div_of_le hsN0 hsqN.le
      have h4 : |(k : ℝ) * β - j| * Real.sqrt N ≤ 1 := by
        have := mul_le_mul_of_nonneg_right (h2.trans h3) hsN0.le
        rwa [one_div_mul_cancel hsN0.ne'] at this
      calc |(k : ℝ) * β - j| * ((r.den : ℝ) * Real.sqrt N)
          = (|(k : ℝ) * β - j| * Real.sqrt N) * r.den := by ring
        _ ≤ 1 * r.den := mul_le_mul_of_nonneg_right h4 hqR.le
        _ ≤ 1 * k := by linarith
    exact main_bound hK hb r.num β h16 hq0 hqN2 hcop hβ

theorem all_beta_bound (hGRH : GRHH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 16 ≤ N → ∀ β : ℝ, ∃ (q : ℕ) (a : ℤ), 0 < q ∧ q ^ 2 ≤ N ∧
      a.natAbs.Coprime q ∧ |β - a / q| ≤ 1 / (q * Real.sqrt N) ∧
      ‖∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * TwistedGRHResidue.ex (n * β)‖ ≤
        C * Real.log N ^ 2 * ((N : ℝ) / Real.sqrt (max (q : ℝ) (q * N * |β - a / q|))) := by
  obtain ⟨K, hK, hb⟩ := exists_TP hGRH
  exact ⟨4 * K + 10, by linarith, all_beta_bound_of hK hb⟩

lemma abel_antitone (a : ℕ → ℂ) (w : ℕ → ℝ) (n : ℕ) (B : ℝ)
    (hw : ∀ i, w (i + 1) ≤ w i) (hw0 : ∀ i, 0 ≤ w i)
    (hA : ∀ m ≤ n, ‖∑ i ∈ Finset.range m, a i‖ ≤ B) :
    ‖∑ i ∈ Finset.range n, (w i : ℂ) * a i‖ ≤ w 0 * B := by
  have hB0 : 0 ≤ B := by
    have := hA 0 (Nat.zero_le _)
    simpa using this
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    simp only [Finset.range_zero, Finset.sum_empty, norm_zero]
    exact mul_nonneg (hw0 0) hB0
  have e : ∑ i ∈ Finset.range n, (w i : ℂ) * a i = ∑ i ∈ Finset.range n, w i • a i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.real_smul]
  rw [e, Finset.sum_range_by_parts]
  have h1 : ‖w (n - 1) • ∑ i ∈ Finset.range n, a i‖ ≤ w (n - 1) * B := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw0 _)]
    exact mul_le_mul_of_nonneg_left (hA n le_rfl) (hw0 _)
  have h2 : ‖∑ i ∈ Finset.range (n - 1),
      (w (i + 1) - w i) • ∑ j ∈ Finset.range (i + 1), a j‖ ≤
      ∑ i ∈ Finset.range (n - 1), (w i - w (i + 1)) * B := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith [hw i]), neg_sub]
    apply mul_le_mul_of_nonneg_left _ (by linarith [hw i])
    exact hA (i + 1) (by have := Finset.mem_range.mp hi; omega)
  have h3 : ∑ i ∈ Finset.range (n - 1), (w i - w (i + 1)) * B = (w 0 - w (n - 1)) * B := by
    rw [← Finset.sum_mul, Finset.sum_range_sub']
  calc _ ≤ ‖w (n - 1) • ∑ i ∈ Finset.range n, a i‖ +
        ‖∑ i ∈ Finset.range (n - 1), (w (i + 1) - w i) • ∑ j ∈ Finset.range (i + 1), a j‖ :=
          norm_sub_le _ _
    _ ≤ w (n - 1) * B + (w 0 - w (n - 1)) * B := by rw [← h3]; exact add_le_add h1 h2
    _ = w 0 * B := by ring

lemma partial_twisted_le {K : ℝ} (hK : 0 < K)
    (hsharp : ∀ (N : ℕ) (η : ℝ), 16 ≤ N → |η| ≤ 1 →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → q ≤ N →
      ‖∑ n ∈ Finset.range N, χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          exo (n * η)‖ ≤ K * Real.log N ^ 2 * (Real.sqrt N + Real.sqrt |η| * N))
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {η : ℝ} (hη : |η| ≤ 1)
    {t : ℕ} (ht : 16 ≤ t) :
    ∀ m ≤ t, ‖∑ n ∈ Finset.range m, χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        exo (n * η)‖ ≤
      K * Real.log t ^ 2 * (Real.sqrt t + Real.sqrt |η| * t) + ((q : ℝ) + 16) * Real.log t := by
  intro m hm
  have htR : (16 : ℝ) ≤ t := by exact_mod_cast ht
  have hLt : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have hmain0 : 0 ≤ K * Real.log t ^ 2 * (Real.sqrt t + Real.sqrt |η| * t) := by positivity
  have hq0 : 0 ≤ ((q : ℝ) + 16) * Real.log t := by positivity
  by_cases hbig : 16 ≤ m ∧ q ≤ m
  · have h := hsharp m η hbig.1 hη q χ hχ hbig.2
    have hmR : (16 : ℝ) ≤ m := by exact_mod_cast hbig.1
    have hmt : (m : ℝ) ≤ t := by exact_mod_cast hm
    have hlog : Real.log m ≤ Real.log t := Real.log_le_log (by linarith) hmt
    have hlogm0 : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
    have hE : Real.sqrt m + Real.sqrt |η| * m ≤ Real.sqrt t + Real.sqrt |η| * t := by
      have h1 := Real.sqrt_le_sqrt hmt
      have h2 : Real.sqrt |η| * m ≤ Real.sqrt |η| * t :=
        mul_le_mul_of_nonneg_left hmt (Real.sqrt_nonneg _)
      linarith
    have hmono : K * Real.log m ^ 2 * (Real.sqrt m + Real.sqrt |η| * m) ≤
        K * Real.log t ^ 2 * (Real.sqrt t + Real.sqrt |η| * t) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogm0 hlog 2) hK.le) hE
        (by positivity) (by positivity)
    linarith
  · have hsmall : m ≤ q + 16 := by
      by_cases h16 : 16 ≤ m
      · have : ¬ q ≤ m := fun h => hbig ⟨h16, h⟩
        omega
      · omega
    have htriv : ‖∑ n ∈ Finset.range m, χ (n : ZMod q) *
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * exo (n * η)‖ ≤ m * Real.log m := by
      refine (norm_sum_le _ _).trans ?_
      refine le_trans (Finset.sum_le_sum fun n _ => ?_) (TwistedGRHResidue.vonMangoldt_sum_le m)
      rw [norm_mul, norm_mul, norm_vM, exo_eq_ex, TwistedGRHResidue.norm_ex, mul_one]
      exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg
        (DirichletCharacter.norm_le_one _ _)
    have hlogm0 : 0 ≤ Real.log m := Real.log_natCast_nonneg m
    have hlogmt : Real.log m ≤ Real.log t := by
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · subst h0; simp only [Nat.cast_zero, Real.log_zero]; exact hLt
      · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hm)
    have hmq : (m : ℝ) ≤ (q : ℝ) + 16 := by exact_mod_cast hsmall
    have : (m : ℝ) * Real.log m ≤ ((q : ℝ) + 16) * Real.log t :=
      mul_le_mul hmq hlogmt hlogm0 (by positivity)
    linarith

lemma sum_inv_succ_sq_le (J : ℕ) :
    ∑ i ∈ Finset.range J, (((i : ℝ) + 1) ^ 2)⁻¹ ≤ 2 := by
  have key : ∀ J : ℕ, 1 ≤ J → ∑ i ∈ Finset.range J, (((i : ℝ) + 1) ^ 2)⁻¹ ≤ (2 : ℝ) - 1 / (J : ℝ) := by
    intro J hJ
    induction J, hJ using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      rw [Finset.sum_range_succ]
      have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hstep : (((n : ℝ) + 1) ^ 2)⁻¹ ≤ 1 / n - 1 / ((n : ℝ) + 1) := by
        rw [div_sub_div _ _ (by positivity) (by positivity)]
        rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      push_cast
      linarith
  rcases Nat.eq_zero_or_pos J with h0 | hpos
  · subst h0; simp
  · have h1 := key J hpos
    have h2 : (0 : ℝ) ≤ 1 / (J : ℝ) := by positivity
    linarith

lemma exp_cube_sum_le (J : ℕ) :
    ∑ j ∈ Finset.range J, Real.exp (-(j : ℝ)) * ((j : ℝ) + 1) ^ 3 ≤ 1921 := by
  have hterm : ∀ j : ℕ, Real.exp (-((j + 1 : ℕ) : ℝ)) * (((j + 1 : ℕ) : ℝ) + 1) ^ 3 ≤
      960 * (((j : ℝ) + 1) ^ 2)⁻¹ := by
    intro j
    set x : ℝ := ((j + 1 : ℕ) : ℝ) with hx
    have hx1 : (1 : ℝ) ≤ x := by rw [hx]; push_cast; linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
    have hxj : x = (j : ℝ) + 1 := by rw [hx]; push_cast; ring
    have hexp : x ^ 5 / 120 ≤ Real.exp x := by
      have := Real.pow_div_factorial_le_exp x (by linarith) 5
      norm_num [Nat.factorial] at this
      linarith
    have hpos : 0 < Real.exp x := Real.exp_pos _
    have hx2 : 0 < x ^ 2 := by positivity
    rw [← hxj, Real.exp_neg]
    have hc : (x + 1) ^ 3 ≤ 8 * x ^ 3 := by
      have : x + 1 ≤ 2 * x := by linarith
      calc (x + 1) ^ 3 ≤ (2 * x) ^ 3 := pow_le_pow_left₀ (by linarith) this 3
        _ = 8 * x ^ 3 := by ring
    have key : (x + 1) ^ 3 * x ^ 2 ≤ 960 * Real.exp x := by
      have h5 : 8 * x ^ 5 ≤ 960 * Real.exp x := by linarith
      nlinarith
    rw [inv_mul_le_iff₀ hpos, mul_comm (Real.exp x)]
    rw [show 960 * (x ^ 2)⁻¹ * Real.exp x = 960 * Real.exp x / x ^ 2 by field_simp]
    rw [le_div_iff₀ hx2]
    exact key
  rcases Nat.eq_zero_or_pos J with h0 | hpos
  · subst h0; simp
  · obtain ⟨J', rfl⟩ : ∃ J', J = J' + 1 := ⟨J - 1, by omega⟩
    rw [Finset.sum_range_succ']
    have h1 : ∑ j ∈ Finset.range J', Real.exp (-((j + 1 : ℕ) : ℝ)) * (((j + 1 : ℕ) : ℝ) + 1) ^ 3 ≤
        ∑ j ∈ Finset.range J', 960 * (((j : ℝ) + 1) ^ 2)⁻¹ := Finset.sum_le_sum fun j _ => hterm j
    rw [← Finset.mul_sum] at h1
    have h2 := sum_inv_succ_sq_le J'
    simp only [Nat.cast_zero, neg_zero, Real.exp_zero, zero_add, one_pow, mul_one]
    push_cast at h1 ⊢
    linarith

lemma sum_range_blocks (f : ℕ → ℂ) (L J : ℕ) :
    ∑ n ∈ Finset.range (J * L), f n =
      ∑ j ∈ Finset.range J, ∑ i ∈ Finset.range L, f (j * L + i) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, ← ih, show (J + 1) * L = J * L + L by ring, Finset.sum_range_add]

lemma scale_bound {K : ℝ} (hK : 0 ≤ K) {L0 : ℕ} (hL0 : 16 ≤ L0) (j : ℕ) (η q : ℝ) (hq : 0 ≤ q) :
    K * Real.log (((j + 1) * L0 : ℕ) : ℝ) ^ 2 *
        (Real.sqrt (((j + 1) * L0 : ℕ) : ℝ) + Real.sqrt |η| * (((j + 1) * L0 : ℕ) : ℝ)) +
      (q + 16) * Real.log (((j + 1) * L0 : ℕ) : ℝ) ≤
    ((j : ℝ) + 1) ^ 3 * (K * Real.log L0 ^ 2 * (Real.sqrt L0 + Real.sqrt |η| * L0) +
      (q + 16) * Real.log L0) := by
  have hL0R : (16 : ℝ) ≤ L0 := by exact_mod_cast hL0
  set y : ℝ := (j : ℝ) + 1 with hy
  have hy1 : 1 ≤ y := by rw [hy]; linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
  have hcast : (((j + 1) * L0 : ℕ) : ℝ) = y * L0 := by rw [hy]; push_cast; ring
  rw [hcast]
  set ℓ := Real.log L0 with hℓ
  have hℓ1 : 1 ≤ ℓ := log_ge_one_of_16 hL0R
  have hlog : Real.log (y * L0) ≤ y * ℓ := by
    rw [Real.log_mul (by linarith) (by linarith)]
    have h1 : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos (by linarith)
    nlinarith
  have hlog0 : 0 ≤ Real.log (y * L0) := Real.log_nonneg (by nlinarith)
  have hsq : Real.sqrt (y * L0) ≤ y * Real.sqrt L0 := by
    rw [Real.sqrt_mul (by linarith)]
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hsL0 : 0 ≤ Real.sqrt (L0 : ℝ) := Real.sqrt_nonneg _
  have hse : 0 ≤ Real.sqrt |η| := Real.sqrt_nonneg _
  have hL2 : Real.log (y * L0) ^ 2 ≤ (y * ℓ) ^ 2 := pow_le_pow_left₀ hlog0 hlog 2
  have hE : Real.sqrt (y * L0) + Real.sqrt |η| * (y * L0) ≤ y * (Real.sqrt L0 + Real.sqrt |η| * L0) := by
    nlinarith
  have hE0 : 0 ≤ Real.sqrt (y * L0) + Real.sqrt |η| * (y * L0) := by positivity
  have t1 : K * Real.log (y * L0) ^ 2 * (Real.sqrt (y * L0) + Real.sqrt |η| * (y * L0)) ≤
      K * (y * ℓ) ^ 2 * (y * (Real.sqrt L0 + Real.sqrt |η| * L0)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hL2 hK) hE hE0 (by positivity)
  have t2 : (q + 16) * Real.log (y * L0) ≤ (q + 16) * (y * ℓ) :=
    mul_le_mul_of_nonneg_left hlog (by linarith)
  have hy3 : y ≤ y ^ 3 := by
    have hy2 : 1 ≤ y ^ 2 := by nlinarith
    calc y = y * 1 := (mul_one y).symm
      _ ≤ y * y ^ 2 := mul_le_mul_of_nonneg_left hy2 (by linarith)
      _ = y ^ 3 := by ring
  have t3 : (q + 16) * (y * ℓ) ≤ y ^ 3 * ((q + 16) * ℓ) := by
    have h0 : 0 ≤ (q + 16) * ℓ := by positivity
    calc (q + 16) * (y * ℓ) = y * ((q + 16) * ℓ) := by ring
      _ ≤ y ^ 3 * ((q + 16) * ℓ) := mul_le_mul_of_nonneg_right hy3 h0
  have t4 : K * (y * ℓ) ^ 2 * (y * (Real.sqrt L0 + Real.sqrt |η| * L0)) =
      y ^ 3 * (K * ℓ ^ 2 * (Real.sqrt L0 + Real.sqrt |η| * L0)) := by ring
  nlinarith

theorem exp_twisted_bound_of {K : ℝ} (hK : 0 < K) (hsharp : ∀ (N : ℕ) (η : ℝ), 16 ≤ N → |η| ≤ 1 →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → q ≤ N →
      ‖∑ n ∈ Finset.range N, χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          exo (n * η)‖ ≤ K * Real.log N ^ 2 * (Real.sqrt N + Real.sqrt |η| * N)) :
    ∀ (X : ℝ) (M : ℕ) (η : ℝ), 16 ≤ X → |η| ≤ 1 →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ‖∑ n ∈ Finset.range M, χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          ((Real.exp (-(n : ℝ) / X) : ℝ) : ℂ) * exo (n * η)‖ ≤
        (2 * 1921 * (8 * K + 34)) * (Real.log X ^ 2 * (Real.sqrt X + Real.sqrt |η| * X) + q * Real.log X) := by
  intro X M η hX hη q _ χ hχ
  set a : ℕ → ℂ := fun n => χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
    exo (n * η) with ha
  set L0 : ℕ := ⌈X⌉₊ with hL0
  have hXL : X ≤ L0 := Nat.le_ceil X
  have hL0X : (L0 : ℝ) < X + 1 := Nat.ceil_lt_add_one (by linarith)
  have hL016 : 16 ≤ L0 := by exact_mod_cast (show (16 : ℝ) ≤ L0 by linarith)
  have hL0pos : 0 < L0 := by omega
  set J := M / L0 + 1 with hJ
  have hJM : M ≤ J * L0 := by
    have := Nat.lt_mul_div_succ M hL0pos
    rw [hJ, mul_comm]; exact this.le
  set w : ℕ → ℝ := fun n => if n < M then Real.exp (-(n : ℝ) / X) else 0 with hw
  have hX0 : 0 < X := by linarith
  have hw_anti : ∀ n, w (n + 1) ≤ w n := by
    intro n
    simp only [hw]
    by_cases h1 : n + 1 < M
    · rw [if_pos h1, if_pos (by omega)]
      apply Real.exp_le_exp.mpr
      rw [div_le_div_iff_of_pos_right hX0]; push_cast; linarith
    · rw [if_neg h1]
      split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl]
  have hw0 : ∀ n, 0 ≤ w n := by
    intro n; simp only [hw]; split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl]

  have e1 : ∑ n ∈ Finset.range M, χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
      ((Real.exp (-(n : ℝ) / X) : ℝ) : ℂ) * exo (n * η) =
      ∑ n ∈ Finset.range (J * L0), (w n : ℂ) * a n := by
    rw [← Finset.sum_range_add_sum_Ico _ hJM]
    have hz : ∑ n ∈ Finset.Ico M (J * L0), (w n : ℂ) * a n = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      have : ¬ n < M := by have := (Finset.mem_Ico.mp hn).1; omega
      simp only [hw, if_neg this, Complex.ofReal_zero, zero_mul]
    rw [hz, add_zero]
    refine Finset.sum_congr rfl fun n hn => ?_
    have : n < M := Finset.mem_range.mp hn
    simp only [hw, ha, if_pos this]
    ring
  rw [e1, sum_range_blocks]

  set B0 := K * Real.log L0 ^ 2 * (Real.sqrt L0 + Real.sqrt |η| * L0) +
    ((q : ℝ) + 16) * Real.log L0 with hB0
  have hblock : ∀ j ∈ Finset.range J, ‖∑ i ∈ Finset.range L0, (w (j * L0 + i) : ℂ) * a (j * L0 + i)‖ ≤
      Real.exp (-(j : ℝ)) * (2 * (((j : ℝ) + 1) ^ 3 * B0)) := by
    intro j _
    have ht : 16 ≤ (j + 1) * L0 := le_trans hL016 (Nat.le_mul_of_pos_left L0 (by omega))
    have hpart := partial_twisted_le hK hsharp χ hχ hη ht
    set Bt := K * Real.log (((j + 1) * L0 : ℕ) : ℝ) ^ 2 *
        (Real.sqrt (((j + 1) * L0 : ℕ) : ℝ) + Real.sqrt |η| * (((j + 1) * L0 : ℕ) : ℝ)) +
      ((q : ℝ) + 16) * Real.log (((j + 1) * L0 : ℕ) : ℝ) with hBt
    have hA : ∀ m ≤ L0, ‖∑ i ∈ Finset.range m, a (j * L0 + i)‖ ≤ 2 * Bt := by
      intro m hm
      have e2 : ∑ i ∈ Finset.range m, a (j * L0 + i) =
          (∑ n ∈ Finset.range (j * L0 + m), a n) - ∑ n ∈ Finset.range (j * L0), a n := by
        rw [Finset.sum_range_add]; ring
      rw [e2]
      have h1 := hpart (j * L0 + m) (by nlinarith)
      have h2 := hpart (j * L0) (by nlinarith)
      calc _ ≤ ‖∑ n ∈ Finset.range (j * L0 + m), a n‖ + ‖∑ n ∈ Finset.range (j * L0), a n‖ :=
            norm_sub_le _ _
        _ ≤ Bt + Bt := add_le_add h1 h2
        _ = 2 * Bt := by ring
    have hab := abel_antitone (fun i => a (j * L0 + i)) (fun i => w (j * L0 + i)) L0 (2 * Bt)
      (fun i => by
        show w (j * L0 + (i + 1)) ≤ w (j * L0 + i)
        rw [← Nat.add_assoc]; exact hw_anti (j * L0 + i)) (fun i => hw0 _) hA
    have hwj : w (j * L0 + 0) ≤ Real.exp (-(j : ℝ)) := by
      show (if j * L0 + 0 < M then Real.exp (-((j * L0 + 0 : ℕ) : ℝ) / X) else 0) ≤ _
      split_ifs
      · apply Real.exp_le_exp.mpr
        rw [neg_div, neg_le_neg_iff, le_div_iff₀ hX0]
        push_cast
        nlinarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
      · exact (Real.exp_pos _).le
    have hsc := scale_bound hK.le hL016 j η q (Nat.cast_nonneg q)
    rw [← hBt] at hsc
    have hBt0 : 0 ≤ Bt := le_trans (norm_nonneg _) (hpart 0 (Nat.zero_le _))
    calc _ ≤ w (j * L0 + 0) * (2 * Bt) := hab
      _ ≤ Real.exp (-(j : ℝ)) * (2 * (((j : ℝ) + 1) ^ 3 * B0)) := by
          apply mul_le_mul hwj _ (by positivity) (Real.exp_pos _).le
          linarith
  have hB00 : 0 ≤ B0 := by
    have : (1 : ℝ) ≤ Real.log L0 := log_ge_one_of_16 (by exact_mod_cast hL016)
    positivity
  have hsum : ∑ j ∈ Finset.range J, Real.exp (-(j : ℝ)) * (2 * (((j : ℝ) + 1) ^ 3 * B0)) ≤
      2 * 1921 * B0 := by
    have : ∑ j ∈ Finset.range J, Real.exp (-(j : ℝ)) * (2 * (((j : ℝ) + 1) ^ 3 * B0)) =
        2 * B0 * ∑ j ∈ Finset.range J, Real.exp (-(j : ℝ)) * ((j : ℝ) + 1) ^ 3 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
    rw [this]
    have := exp_cube_sum_le J
    nlinarith

  have hlogX1 : 1 ≤ Real.log X := log_ge_one_of_16 hX
  have hlogL : Real.log L0 ≤ 2 * Real.log X := by
    have h1 : Real.log L0 ≤ Real.log (2 * X) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at h1
    have h2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hlogL0 : 0 ≤ Real.log L0 := Real.log_nonneg (by linarith)
  have hsqL : Real.sqrt L0 ≤ 2 * Real.sqrt X := by
    have h1 : Real.sqrt L0 ≤ Real.sqrt (4 * X) := Real.sqrt_le_sqrt (by linarith)
    rwa [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h1
  have hsX1 : 1 ≤ Real.sqrt X := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  set A := Real.log X ^ 2 * (Real.sqrt X + Real.sqrt |η| * X) with hAdef
  have hA1 : Real.log X ≤ A := by
    have : 0 ≤ Real.log X ^ 2 * (Real.sqrt |η| * X) := by positivity
    rw [hAdef, mul_add]; nlinarith
  have hB0X : B0 ≤ (8 * K + 34) * (A + q * Real.log X) := by
    have hEL : Real.sqrt L0 + Real.sqrt |η| * L0 ≤ 2 * (Real.sqrt X + Real.sqrt |η| * X) := by
      have : Real.sqrt |η| * L0 ≤ Real.sqrt |η| * (2 * X) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
      linarith
    have hl2 : Real.log L0 ^ 2 ≤ 4 * Real.log X ^ 2 := by
      have := pow_le_pow_left₀ hlogL0 hlogL 2
      nlinarith
    have t1 : K * Real.log L0 ^ 2 * (Real.sqrt L0 + Real.sqrt |η| * L0) ≤ 8 * K * A := by
      have hE0 : 0 ≤ Real.sqrt L0 + Real.sqrt |η| * L0 := by positivity
      calc K * Real.log L0 ^ 2 * (Real.sqrt L0 + Real.sqrt |η| * L0)
          ≤ K * (4 * Real.log X ^ 2) * (2 * (Real.sqrt X + Real.sqrt |η| * X)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hl2 hK.le) hEL hE0 (by positivity)
        _ = 8 * K * A := by rw [hAdef]; ring
    have t2 : ((q : ℝ) + 16) * Real.log L0 ≤ 2 * q * Real.log X + 32 * A := by
      have h1 : ((q : ℝ) + 16) * Real.log L0 ≤ ((q : ℝ) + 16) * (2 * Real.log X) :=
        mul_le_mul_of_nonneg_left hlogL (by positivity)
      nlinarith
    have hqlog : 0 ≤ (q : ℝ) * Real.log X := by positivity
    have hA0 : 0 ≤ A := by linarith
    rw [hB0]; nlinarith
  calc _ ≤ ∑ j ∈ Finset.range J,
        ‖∑ i ∈ Finset.range L0, (w (j * L0 + i) : ℂ) * a (j * L0 + i)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range J, Real.exp (-(j : ℝ)) * (2 * (((j : ℝ) + 1) ^ 3 * B0)) :=
        Finset.sum_le_sum hblock
    _ ≤ 2 * 1921 * B0 := hsum
    _ ≤ 2 * 1921 * ((8 * K + 34) * (A + q * Real.log X)) := by nlinarith
    _ = 2 * 1921 * (8 * K + 34) * (A + q * Real.log X) := by ring

theorem exp_twisted_bound (hGRH : GRHH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ) (M : ℕ) (η : ℝ), 16 ≤ X → |η| ≤ 1 →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ‖∑ n ∈ Finset.range M, χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          ((Real.exp (-(n : ℝ) / X) : ℝ) : ℂ) * exo (n * η)‖ ≤
        C * (Real.log X ^ 2 * (Real.sqrt X + Real.sqrt |η| * X) + q * Real.log X) := by
  obtain ⟨K, hK, hsharp⟩ := sharp_twisted_bound hGRH
  exact ⟨2 * 1921 * (8 * K + 34), by positivity, exp_twisted_bound_of hK hsharp⟩

noncomputable def Kexp : ℝ := 2 * Kc 50000 Czeta

lemma Kexp_pos : 0 < Kexp := by
  unfold Kexp
  have := Kc_pos (by norm_num : (1 : ℝ) ≤ 50000) Czeta_nonneg
  positivity

theorem TP_Kexp (hGRH : GRHH) : TP Kexp :=
  twisted_prim_of (by norm_num) Czeta_nonneg
    (char_twist_bound_of hGRH (by norm_num) S_bound Czeta_nonneg window_count)

lemma TP_mono {K K' : ℝ} (h : K ≤ K') (hb : TP K) : TP K' := by
  intro N H η hH hN h16 hη q _ χ hχ hqN M hM
  refine (hb N H η hH hN h16 hη q χ hχ hqN M hM).trans ?_
  have hE : 0 ≤ Real.sqrt N + Real.sqrt |η| * N := by
    have : (0 : ℝ) ≤ N := by linarith
    positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (sq_nonneg _)) hE

lemma log_le_of_le_pow {x : ℝ} {n : ℕ} (hx : 0 < x) (h : x ≤ (27 / 10 : ℝ) ^ n) :
    Real.log x ≤ n := by
  rw [Real.log_le_iff_le_exp hx]
  refine h.trans ?_
  have he : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  calc (27 / 10 : ℝ) ^ n ≤ Real.exp 1 ^ n := pow_le_pow_left₀ (by norm_num) he n
    _ = Real.exp n := by rw [← Real.exp_nat_mul, mul_one]

lemma Kexp_le : Kexp ≤ 825000 := by
  unfold Kexp Kc Czeta
  have h1 : Real.log (96 * (58368 * (50000 : ℝ) ^ 2 + 2 + 4)) ≤ 38 := by
    have := log_le_of_le_pow (x := 96 * (58368 * (50000 : ℝ) ^ 2 + 2 + 4)) (n := 38)
      (by positivity) (by norm_num)
    exact_mod_cast this
  have h2 : Real.log (58368 * (50000 : ℝ) ^ 2 + 2) ≤ 33 := by
    have := log_le_of_le_pow (x := 58368 * (50000 : ℝ) ^ 2 + 2) (n := 33)
      (by positivity) (by norm_num)
    exact_mod_cast this
  have h3 : Real.log 1600 ≤ 8 := by
    have := log_le_of_le_pow (x := 1600) (n := 8) (by norm_num) (by norm_num)
    exact_mod_cast this
  have l1 : 0 ≤ Real.log (96 * (58368 * (50000 : ℝ) ^ 2 + 2 + 4)) := Real.log_nonneg (by norm_num)
  have l2 : 0 ≤ Real.log (58368 * (50000 : ℝ) ^ 2 + 2) := Real.log_nonneg (by norm_num)
  have l3 : 0 ≤ Real.log 1600 := Real.log_nonneg (by norm_num)
  set a1 := Real.log (96 * (58368 * (50000 : ℝ) ^ 2 + 2 + 4))
  set a2 := Real.log (58368 * (50000 : ℝ) ^ 2 + 2)
  set l := Real.log 1600
  have f1 : 8.2 * (a1 + 5) + 2 * (23 / 5 * l) ≤ 8.2 * (38 + 5) + 2 * (23 / 5 * 8) := by linarith
  have f2 : 2 + 21 * (a2 + 5) + 167 ≤ 2 + 21 * (33 + 5) + 167 := by linarith
  have f10 : 0 ≤ 8.2 * (a1 + 5) + 2 * (23 / 5 * l) := by positivity
  have f20 : 0 ≤ 2 + 21 * (a2 + 5) + 167 := by positivity
  have hp := mul_le_mul f1 f2 f20 (by norm_num)
  nlinarith

theorem twisted_prim_explicit (hGRH : GRHH) : TP 825000 :=
  TP_mono Kexp_le (TP_Kexp hGRH)

theorem sharp_twisted_bound_explicit (hGRH : GRHH) :
    ∀ (N : ℕ) (η : ℝ), 16 ≤ N → |η| ≤ 1 →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → q ≤ N →
      ‖∑ n ∈ Finset.range N, χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          exo (n * η)‖ ≤ (825000 + 4) * Real.log N ^ 2 * (Real.sqrt N + Real.sqrt |η| * N) :=
  sharp_twisted_bound_of (by norm_num) (twisted_prim_explicit hGRH)

theorem residue_twisted_bound_explicit (hGRH : GRHH) :
    ∀ (N : ℕ) (η : ℝ), 16 ≤ N → |η| ≤ 1 →
      ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → q ≤ N →
      ‖(∑ n ∈ (Finset.range N).filter (fun n : ℕ => ((n : ℕ) : ZMod q) = a),
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * exo (n * η)) -
        (1 / (q.totient : ℂ)) * ∑ n ∈ (Finset.range N).filter (fun n : ℕ => IsUnit ((n : ℕ) : ZMod q)),
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * exo (n * η)‖ ≤
        ((825000 + 4)) * Real.log N ^ 2 * (Real.sqrt N + Real.sqrt |η| * N) :=
  residue_twisted_bound_of (by norm_num) (sharp_twisted_bound_explicit hGRH)

theorem major_arc_explicit (hGRH : GRHH) :
    ∀ (N : ℕ) (η : ℝ), 16 ≤ N → |η| ≤ 1 →
      ∀ (q : ℕ), 0 < q → q ≤ N → ∀ (a : ℤ), a.natAbs.Coprime q →
      ‖(∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          TwistedGRHResidue.ex ((n : ℝ) * ((a : ℝ) / (q : ℝ) + η))) -
        ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ) * Wm N (Real.sqrt N) η‖ ≤
        (825000 + 4) * (Real.sqrt q + 2) * (Real.log N ^ 2 * (Real.sqrt N + Real.sqrt |η| * N)) :=
  major_arc_of (by norm_num) (twisted_prim_explicit hGRH)

theorem all_beta_bound_explicit (hGRH : GRHH) :
    ∀ (N : ℕ), 16 ≤ N → ∀ β : ℝ, ∃ (q : ℕ) (a : ℤ), 0 < q ∧ q ^ 2 ≤ N ∧
      a.natAbs.Coprime q ∧ |β - a / q| ≤ 1 / (q * Real.sqrt N) ∧
      ‖∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * TwistedGRHResidue.ex (n * β)‖ ≤
        (4 * 825000 + 10) * Real.log N ^ 2 * ((N : ℝ) / Real.sqrt (max (q : ℝ) (q * N * |β - a / q|))) :=
  all_beta_bound_of (by norm_num) (twisted_prim_explicit hGRH)

theorem exp_twisted_bound_explicit (hGRH : GRHH) :
    ∀ (X : ℝ) (M : ℕ) (η : ℝ), 16 ≤ X → |η| ≤ 1 →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ‖∑ n ∈ Finset.range M, χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          ((Real.exp (-(n : ℝ) / X) : ℝ) : ℂ) * exo (n * η)‖ ≤
        (2 * 1921 * (8 * (825000 + 4) + 34)) * (Real.log X ^ 2 * (Real.sqrt X + Real.sqrt |η| * X) + q * Real.log X) :=
  exp_twisted_bound_of (by norm_num) (sharp_twisted_bound_explicit hGRH)

theorem main_bound_explicit (hGRH : GRHH) {N q : ℕ} (a : ℤ) (β : ℝ) (h16 : 16 ≤ N)
    (hq : 0 < q) (hqN : q ^ 2 ≤ N) (ha : a.natAbs.Coprime q)
    (hβ : |β - a / q| ≤ 1 / (q * Real.sqrt N)) :
    ‖∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * TwistedGRHResidue.ex (n * β)‖ ≤
      (4 * 825000 + 10) * Real.log N ^ 2 *
        ((N : ℝ) / Real.sqrt (max (q : ℝ) (q * N * |β - a / q|))) :=
  main_bound (by norm_num) (twisted_prim_explicit hGRH) a β h16 hq hqN ha hβ
end TwistedGRH
