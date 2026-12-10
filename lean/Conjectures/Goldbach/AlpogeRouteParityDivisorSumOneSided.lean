import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open MeasureTheory Set

-- Lower and upper rectangle sums after rescaling the integration variable.
private lemma scaledIntegralTest (W : ℝ → ℝ) (hW : AntitoneOn W (Ici 0))
    (hW0 : ∀ y : ℝ, 0 ≤ y → 0 ≤ W y) (hWi : IntegrableOn W (Ioi 0))
    (c : ℝ) (hc : 0 < c) :
    let u : ℕ → ℝ := fun k => if k = 0 then 0 else W (c * ↑k)
    Summable u ∧ (∑' k, u k) ≤ c⁻¹ * (∫ y in Ioi 0, W y) ∧
      c⁻¹ * (∫ y in Ioi 0, W y) ≤ W 0 + ∑' k, u k := by
  intro u
  let f : ℝ → ℝ := fun y => W (c * y)
  have hf : AntitoneOn f (Ici 0) := by
    intro a ha b _ hab
    exact hW (mul_nonneg hc.le ha) (mul_nonneg hc.le (le_trans ha hab))
      (mul_le_mul_of_nonneg_left hab hc.le)
  have hf0 : ∀ y ∈ Ioi (0 : ℝ), 0 ≤ f y := fun y hy => hW0 _ (mul_nonneg hc.le hy.le)
  have hfi : IntegrableOn f (Ioi 0) := by
    have h' := (integrable_indicator_iff measurableSet_Ioi).mpr hWi
    have h'' := (integrable_comp_mul_left_iff _ hc.ne').mpr h'
    apply (integrable_indicator_iff measurableSet_Ioi).mp
    apply h''.congr
    filter_upwards with y
    by_cases hy : 0 < y
    · rw [indicator_of_mem (show c * y ∈ Ioi 0 from mul_pos hc hy),
        indicator_of_mem (show y ∈ Ioi 0 from hy)]
    · have hy' : ¬0 < c * y := not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hc.le (le_of_not_gt hy))
      rw [indicator_of_notMem (show c * y ∉ Ioi 0 from hy'),
        indicator_of_notMem (show y ∉ Ioi 0 from hy)]
  have hfull := hf.summable_of_integrableOn_Ioi_zero hfi hf0
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    simpa [u, f] using (summable_nat_add_iff 1).mpr hfull
  have he : (∑' n, f (n + 1 : ℕ)) = ∑' k, u k := by
    rw [hu.tsum_eq_zero_add]
    simp [u, f]
  have hint : (∫ y in Ioi (0 : ℝ), f y) = c⁻¹ * (∫ y in Ioi 0, W y) := by
    simpa [f, smul_eq_mul] using integral_comp_mul_left_Ioi W 0 hc
  have hlo := hf.tsum_add_one_le_integral hfi hf0
  rw [he, hint] at hlo
  have hhi := hf.integral_le_tsum hfull hf0
  rw [hint, hfull.tsum_eq_zero_add, he] at hhi
  exact ⟨hu, hlo, by simpa [f] using hhi⟩

private lemma invSquareTail (D : ℕ) (hD : 0 < D) :
    (∑' k : ℕ, (((k + D + 1 : ℕ) : ℝ) ^ 2)⁻¹) ≤ (D : ℝ)⁻¹ := by
  let f : ℝ → ℝ := fun t => t ^ (-2 : ℝ)
  have hDp : (0 : ℝ) < D := by exact_mod_cast hD
  have hanti : AntitoneOn f (Ici (D : ℝ)) := by
    intro a ha b hb hab
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hDp ha) hab (by norm_num)
  have hfi : IntegrableOn f (Ioi (D : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hDp
  have hf0 : ∀ y ∈ Ioi (D : ℝ), 0 ≤ f y := fun y hy =>
    Real.rpow_nonneg (le_trans hDp.le hy.le) _
  have he : (∫ y in Ioi (D : ℝ), f y) = (D : ℝ)⁻¹ := by
    unfold f
    rw [integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hDp]
    norm_num [Real.rpow_neg_one]
  have hh := hanti.tsum_comp_add_le_integral D hfi hf0
  rw [he] at hh
  have hk (k : ℕ) : f ↑(k + D + 1) = (((↑(k + D + 1) : ℝ) ^ 2)⁻¹) := by
    unfold f
    rw [Real.rpow_neg (Nat.cast_nonneg _)]
    exact congrArg Inv.inv (Real.rpow_natCast _ 2)
  simpa only [hk] using hh

-- A product fiber groups the pairs with the same output integer.
private lemma divisorFiber (W : ℝ → ℝ) (x : ℝ) (n : ℕ) :
    (∑' t : {p : ℕ × ℕ // p.1 * p.2 = n},
      if t.val.2 = 0 then 0 else (t.val.1 : ℝ)⁻¹ * W ((↑(t.val.1 * t.val.2) : ℝ) / x)) =
      (if n = 0 then 0 else (∑ d ∈ n.divisors, (d : ℝ)⁻¹) * W ((n : ℝ) / x)) := by
  classical
  by_cases hn : n = 0
  · subst n
    have he (t : {p : ℕ × ℕ // p.1 * p.2 = 0}) :
        (if t.val.2 = 0 then 0 else (t.val.1 : ℝ)⁻¹ *
          W ((↑(t.val.1 * t.val.2) : ℝ) / x)) = 0 := by
      rcases mul_eq_zero.mp t.property with h | h <;> simp [h]
    simp only [he, tsum_zero, ite_true]
  · rw [ite_eq_right hn]
    let e : {p : ℕ × ℕ // p.1 * p.2 = n} ≃ ↥n.divisorsAntidiagonal :=
      Equiv.subtypeEquivRight (fun p => by simp [Nat.mem_divisorsAntidiagonal, hn])
    rw [← e.symm.tsum_eq]
    rw [tsum_fintype, Finset.sum_mul]
    rw [← Nat.sum_divisorsAntidiagonal (f := fun d _ => (d : ℝ)⁻¹ * W ((n : ℝ) / x))]
    rw [← Finset.sum_attach (s := n.divisorsAntidiagonal)
      (f := fun p => (p.1 : ℝ)⁻¹ * W ((n : ℝ) / x))]
    apply Finset.sum_congr rfl
    intro p _
    obtain ⟨hpN, _⟩ := Nat.mem_divisorsAntidiagonal.mp p.property
    have hp2 := Nat.right_ne_zero_of_mem_divisorsAntidiagonal p.property
    change (if p.val.2 = 0 then 0 else (p.val.1 : ℝ)⁻¹ *
      W ((↑(p.val.1 * p.val.2) : ℝ) / x)) = _
    rw [ite_eq_right hp2, hpN]


theorem Conjectures.Goldbach.AlpogeRouteParityDivisorSumOneSided : (∀ (W : ℝ → ℝ), AntitoneOn W (Set.Ici 0) →
  (∀ y : ℝ, 0 ≤ y → 0 ≤ W y) → MeasureTheory.IntegrableOn W (Set.Ioi 0) →
  ∀ (x : ℝ) (D : ℕ), 0 < x → 1 ≤ D →
  let a : ℕ → ℝ := fun n => ∑ d ∈ n.divisors, (d : ℝ)⁻¹
  let b : ℕ → ℝ := fun n => if n=0 then 0 else a n * W ((n : ℝ)/x)
  let B : ℝ := ∫ y in Set.Ioi (0 : ℝ), W y
  let M : ℝ := x * (∑' d : ℕ, if d=0 then 0 else ((d : ℝ)^2)⁻¹) * B
  Summable b ∧ 0 ≤ M-(∑' n, b n) ∧
    M-(∑' n, b n) ≤
      W 0 * (∑ d ∈ Finset.Icc 1 D, (d : ℝ)⁻¹) + x/(D : ℝ)*B) := by
  intro W hW hW0 hWi x D hx hD a b B M
  classical
  let f : ℕ × ℕ → ℝ := fun p =>
    if p.2 = 0 then 0 else (p.1 : ℝ)⁻¹ * W ((↑(p.1 * p.2) : ℝ) / x)
  let r : ℕ → ℝ := fun d => ∑' k, f (d, k)
  let m : ℕ → ℝ := fun d => (x * B) * (((d : ℝ) ^ 2)⁻¹)
  have hB : 0 ≤ B := by
    apply setIntegral_nonneg measurableSet_Ioi
    exact fun y hy => hW0 y (le_of_lt hy)
  have hf : 0 ≤ f := by
    intro p
    dsimp only [f]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (by positivity) (hW0 _ (by positivity))
  have hrow (d : ℕ) : Summable (fun k => f (d,k)) ∧
      r d ≤ m d ∧ m d - r d ≤ W 0 * (d : ℝ)⁻¹ := by
    by_cases hd : d = 0
    · subst d
      simp [f, r, m]
    · have hdR : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
      let c : ℝ := (d : ℝ) / x
      obtain ⟨hu, hlu, huu⟩ := scaledIntegralTest W hW hW0 hWi c (div_pos hdR hx)
      let u : ℕ → ℝ := fun k => if k = 0 then 0 else W (c * ↑k)
      have eq_row (k : ℕ) : f (d,k) = (d : ℝ)⁻¹ * u k := by
        dsimp [f, u, c]
        split_ifs <;> simp [div_mul_eq_mul_div]
      have hs : Summable (fun k => f (d,k)) := (hu.mul_left ((d : ℝ)⁻¹)).congr (fun k => (eq_row k).symm)
      have hr : r d = (d : ℝ)⁻¹ * ∑' k, u k := by
        simp_rw [r, eq_row]
        rw [tsum_mul_left]
      have hc : (d : ℝ)⁻¹ * (c⁻¹ * B) = m d := by
        dsimp [c, m]
        field_simp [hdR.ne', hx.ne']
      have hn : 0 ≤ (d : ℝ)⁻¹ := by positivity
      refine ⟨hs, ?_, ?_⟩
      · rw [hr, ← hc]
        exact mul_le_mul_of_nonneg_left hlu hn
      · have h := mul_le_mul_of_nonneg_left huu hn
        rw [hc, mul_add, ← hr] at h
        linarith
  have hm : Summable m :=
    (Real.summable_nat_pow_inv.mpr (show 1 < (2 : ℕ) by decide)).mul_left (x * B)
  have hr : Summable r := hm.of_nonneg_of_le
    (fun d => tsum_nonneg (fun k => hf (d,k))) (fun d => (hrow d).2.1)
  have hF : Summable f := (summable_prod_of_nonneg hf).mpr ⟨fun d => (hrow d).1, hr⟩
  let fiber (n : ℕ) : Set (ℕ × ℕ) := (fun p : ℕ × ℕ => p.1 * p.2) ⁻¹' {n}
  have hpart : ∀ p : ℕ × ℕ, ∃! n, p ∈ fiber n := fun p =>
    ⟨p.1 * p.2, rfl, fun _ h => h.symm⟩
  have hfb (n : ℕ) : (∑' p : fiber n, f p) = b n := divisorFiber W x n
  have hb : Summable b := ((summable_partition hf hpart).mp hF).2.congr hfb
  have hbr : (∑' n, b n) = ∑' d, r d := calc
    _ = ∑' n, ∑' p : fiber n, f p := tsum_congr (fun n => (hfb n).symm)
    _ = ∑' p, f p := by
      let eq := Set.sigmaEquiv fiber hpart
      have htot : Summable (fun p : Σ n, fiber n => f (eq p)) :=
        eq.summable_iff.mpr hF
      rw [← eq.tsum_eq, htot.tsum_sigma' ((summable_partition hf hpart).mp hF).1]
      rfl
    _ = ∑' d, r d := hF.tsum_prod'
      (fun d => (hrow d).1)
  have hM : M = ∑' d, m d := by
    simp only [M, m, tsum_mul_left]
    have he (d : ℕ) : (if d = 0 then 0 else (((d : ℝ) ^ 2)⁻¹)) = (((d : ℝ) ^ 2)⁻¹) := by
      by_cases hd : d = 0 <;> simp [hd]
    simp_rw [he]
    ring
  refine ⟨hb, ?_, ?_⟩
  · rw [hM, hbr, sub_nonneg]
    exact hr.tsum_le_tsum (fun d => (hrow d).2.1) hm
  · let e : ℕ → ℝ := fun d => m d - r d
    have heS : Summable e := hm.sub hr
    have heN (d : ℕ) : 0 ≤ e d := sub_nonneg.mpr (hrow d).2.1
    have heU (d : ℕ) : e d ≤ m d := sub_le_self _ (tsum_nonneg (fun k => hf (d,k)))
    have e0 : e 0 = 0 := by simp [e, m, r, f]
    have hsmall : (∑ d ∈ Finset.range (D + 1), e d) ≤
        W 0 * ∑ d ∈ Finset.Icc 1 D, (d : ℝ)⁻¹ := by
      have hsub : Finset.Icc 1 D ⊆ Finset.range (D + 1) := by
        intro d hd
        simp only [Finset.mem_Icc, Finset.mem_range] at *
        omega
      rw [← Finset.sum_subset hsub (fun d hd hnot => by
        have hd0 : d = 0 := by
          simp only [Finset.mem_Icc, Finset.mem_range] at *
          omega
        exact hd0 ▸ e0), Finset.mul_sum]
      exact Finset.sum_le_sum (fun d _ => (hrow d).2.2)
    have htail : (∑' k, e (k + (D + 1))) ≤ x / (D : ℝ) * B := calc
      _ ≤ ∑' k, m (k + (D + 1)) :=
        ((summable_nat_add_iff _).mpr heS).tsum_le_tsum
          (fun k => heU (k + (D + 1))) ((summable_nat_add_iff _).mpr hm)
      _ = (x * B) * ∑' k : ℕ, (((↑(k + D + 1) : ℝ) ^ 2)⁻¹) := by
        simp only [m, ← Nat.add_assoc, tsum_mul_left]
      _ ≤ (x * B) * (D : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left (invSquareTail D (by omega)) (mul_nonneg hx.le hB)
      _ = _ := by ring
    rw [hM, hbr, ← hm.tsum_sub hr, ← heS.sum_add_tsum_nat_add (D+1)]
    exact add_le_add hsmall htail
