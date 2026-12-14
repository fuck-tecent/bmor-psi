import Conjectures.Goldbach.Ogp12DiagonalWeighted.Assembly
import Conjectures.Goldbach.Ogp12DiagonalWeighted.TypeIRange
import Conjectures.Goldbach.Ogp12SmallPrimes.Mertens

/- Uniform versions of the Type I estimates in Ogp12DiagonalWeighted
   (jaan1025, 23bd594d4). The coefficient estimate is transferred from
   Ogp12SmallPrimes by removing the zero root counts. -/
namespace Ogp12WeightedUniform
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
open Conjectures.Goldbach.Ogp12SmallPrimes_aux (modulus_range)
open Conjectures.Goldbach
open Finset Filter MeasureTheory
noncomputable section

def UniformFirst (θ : ℝ) : Prop :=
  ∀ E j : ℕ, ∀ᶠ X : ℝ in atTop, ∀ b : ℕ, 1 ≤ b → (b:ℝ) ≤ Real.log X ^ E →
    ∀ c : ℕ → ℕ, ∑ q ∈ unitModuli X θ c,
      |firstSum 1 b X θ q (c q) - mainTerm 1 b X q (c q)| ≤ X / Real.log X ^ j

def UniformCoeff (θ : ℝ) : Prop :=
  ∀ E j : ℕ, ∀ᶠ X : ℝ in atTop, ∀ b : ℕ, 1 ≤ b → (b:ℝ) ≤ Real.log X ^ E →
    ∀ q ∈ moduli X θ, |logCoeff 1 b (smallCut X θ) (largeCut X) q| +
      |mainCoeff 1 b (smallCut X θ) (largeCut X) q - normalizer 1 b q| ≤
        1 / Real.log X ^ j

private lemma sum_eq_coeff (b U V q : ℕ) (f : ℕ → ℝ) :
    (∑ d ∈ labels 1 b U V q, f d * (roots 1 b d / (d:ℝ))) =
      ∑ d ∈ Ogp12SmallPrimes_aux.labels U V q,
        f d * ((Ogp12SmallPrimes_aux.roots b d).card / (d:ℝ)) := by
  have hs : labels 1 b U V q ⊆ Ogp12SmallPrimes_aux.labels U V q := by
    intro d hd
    obtain ⟨hd, ho, hc⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨hd, ho, hc.of_dvd_right (dvd_mul_left q _)⟩
  apply sum_subset hs
  intro d hd hnot
  have he : Ogp12SmallPrimes_aux.roots b d = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro v hv
    have hroot : (b : ZMod d) * (v : ZMod d) ^ 2 = -1 :=
      eq_neg_of_add_eq_zero_left (by
        rw [add_comm]
        exact ((Ogp12SmallPrimes_aux.Ellipse.root_iff _ _).mp hv).2)
    have hu : IsUnit ((b : ZMod d) * (v : ZMod d)^2) := by
      rw [hroot]
      exact isUnit_one.neg
    have hc : b.Coprime d :=
      (ZMod.isUnit_iff_coprime _ _).mp (isUnit_of_mul_isUnit_left hu)
    obtain ⟨hd, ho, hq⟩ := mem_filter.mp hd
    exact hnot (mem_filter.mpr ⟨hd, ho, by rw [one_mul]; exact hc.symm.mul_right hq⟩)
  change f d * ((Ogp12SmallPrimes_aux.roots b d).card / (d:ℝ)) = 0
  simp [he]

private lemma normalizer_eq {b q : ℕ} (hb : 1 ≤ b) (hq : 1 ≤ q) :
    normalizer 1 b q = Ogp12SmallPrimes_aux.Ellipse.normalizer b q := by
  have h2 : 2 ∈ (b*q).primeFactors ↔ ¬ (Odd b ∧ Odd q) := by
    rw [Nat.mem_primeFactors, and_iff_right Nat.prime_two,
      and_iff_left (Nat.mul_pos hb hq).ne', ← even_iff_two_dvd, Nat.even_mul]
    simp [← Nat.not_even_iff_odd]
    tauto
  change psi 1 b q * (q:ℝ) / ((q.totient:ℝ) * extraDensity 1 b q) =
    (Ogp12SmallPrimes_aux.Ellipse.parityScale b q:ℝ) * psi 1 b q * q / q.totient
  rw [extraDensity_eq_prod, extraPrimes, mul_one, Nat.prime_two.primeFactors]
  unfold Ogp12SmallPrimes_aux.Ellipse.parityScale
  by_cases ho : Odd b ∧ Odd q
  · have he : ({2} : Finset ℕ) \ (b*q).primeFactors = {2} := by
      ext p
      simp only [Finset.mem_sdiff, mem_singleton]
      exact and_iff_left_of_imp fun h => by subst p; exact fun hh => (h2.mp hh) ho
    rw [he, prod_singleton, ite_eq_left ho]
    push_cast
    field_simp
    <;> ring
  · have he : ({2} : Finset ℕ) \ (b*q).primeFactors = ∅ :=
      sdiff_eq_empty_iff_subset.mpr (singleton_subset_iff.mpr (h2.mpr ho))
    simp [he, ho]

lemma uniform_coeff {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1/8) : UniformCoeff θ := by
  intro E j
  have h : Ogp12SmallPrimes_aux.Ellipse.CoefficientSaving θ (E : ℝ) :=
    Ogp12SmallPrimes_aux.Ellipse.typeI_coefficient_saving
      (Ogp12SmallPrimes_aux.Ellipse.series_saving (Nat.cast_nonneg E)
        (Ogp12SmallPrimes_aux.Ellipse.root_mertens _)) hθ hθ'
  filter_upwards [h j, eventually_ge_atTop 1] with X hX hx
  intro b hb hbx q hq
  have hsave := hX b hb (by rwa [Real.rpow_natCast]) q hq
  rw [normalizer_eq hb ((mem_moduli hx).mp hq).1, logCoeff, mainCoeff,
    sum_eq_coeff, sum_eq_coeff]
  exact hsave

lemma first_log_dominate {δ : ℝ} (hd : 0 < δ) (C : ℝ) (k : ℕ) :
    ∀ᶠ X : ℝ in atTop, C * Real.log X ^ k ≤ X ^ δ := by
  filter_upwards [eventually_gt_atTop 0, power_saving (by linarith : 1 - δ < 1) C k 0]
    with X hx h
  rw [pow_zero, div_one, Real.rpow_sub hx, Real.rpow_one, ← mul_div_assoc] at h
  have he := (div_le_iff₀ (by positivity : 0 < X ^ δ)).mp h
  rw [mul_comm X] at he
  exact le_of_mul_le_mul_right he hx

lemma uniform_scalar {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8) (hcoeff : UniformCoeff θ)
    (E j : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ b : ℕ, 1 ≤ b → (b:ℝ) ≤ Real.log X ^ E → ∀ c : ℕ → ℕ,
      ∑ q ∈ unitModuli X θ c, |scalarError 1 b X θ q (c q)| ≤ X / Real.log X ^ j := by
  filter_upwards [eventually_gt_atTop 1, log_large (9 * 2 ^ 64),
    hcoeff E (67 + j)] with X hx hl he'
  intro b hb hbX c
  have he := he' b hb hbX
  have ha : 0 < (1:ℕ) := one_pos
  have hl' : 1 ≤ Real.log X := by linarith
  have hlog := Real.log_pos hx
  have hx' : 0 < X := by linarith
  calc
    _ ≤ ∑ q ∈ unitModuli X θ c, ((primitivePairs 1 b X q (c q)).card : ℝ) *
        Real.log X ^ 2 * (1 / Real.log X ^ (67 + j)) := by
      refine sum_le_sum fun q hq => ?_
      obtain ⟨ha1, hb1⟩ := axis_bounds (b := b) ha hx.le hl' q (c q)
      refine (abs_add_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
        (he q (mem_filter.mp hq).1) (by positivity)))
      rw [abs_mul, abs_mul, mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right hb1 (abs_nonneg _))
        (mul_le_mul_of_nonneg_right ha1 (abs_nonneg _))
    _ ≤ 9 * X * (2 * Real.log X) ^ 64 * Real.log X ^ 2 * (1 / Real.log X ^ (67 + j)) := by
      rw [← sum_mul, ← sum_mul]
      have hh := count_primitive ha hb hx.le hθ hθ' c
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (hh.trans (by gcongr; linarith)) (sq_nonneg _)) (by positivity)
    _ = 9 * 2 ^ 64 * (X / Real.log X ^ (1 + j)) := by
      rw [mul_pow, pow_add, pow_add]; field_simp
    _ ≤ Real.log X * (X / Real.log X ^ (1 + j)) := by gcongr
    _ = _ := by rw [pow_add, pow_one]; field_simp

lemma uniform_high {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8) (E j : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ b : ℕ, 1 ≤ b → (b:ℝ) ≤ Real.log X ^ E → ∀ c : ℕ → ℕ,
      ∑ q ∈ unitModuli X θ c, |highSum 1 b X θ q (c q)| ≤ X / Real.log X ^ j := by
  have hδ := typeIGain_pos hθ'
  filter_upwards [eventually_ge_atTop 4, log_large 2, first_log_dominate hδ 256 (E * 3),
    power_saving (by linarith : 1 - typeIGain θ < 1) 2560000000 (E * 3 + 6) (j + 1),
    power_saving (by linarith : 3 / 4 + θ < 1) (960 * 2 * 4^4) (E * 5 + 8) (j + 1)]
    with X hx hl hA' h1 h2
  intro b hb hbX c
  have ha : 0 < (1:ℕ) := one_pos
  have hab : Nat.Coprime 1 b := Nat.coprime_one_left b
  have hb' : 1 ≤ (b:ℝ) := Nat.one_le_cast.mpr hb
  have hA : 32 * (2 * ((1:ℕ) : ℝ) * b) ^ 3 ≤ X ^ typeIGain θ := by
    rw [Nat.cast_one, mul_one, mul_pow]
    rw [pow_mul] at hA'
    refine le_trans ?_ hA'
    nlinarith only [pow_le_pow_left₀ (by positivity) hbX 3]
  have hx1 : 1 ≤ X := by linarith
  have hx0 : 0 < X := by linarith
  have hl0 : 0 < Real.log X := by linarith
  obtain ⟨hn, hnX⟩ := modulus_range hx1 hθ (by linarith)
  have hsub : unitModuli X θ c ⊆ Icc 1 ⌊X ^ θ⌋₊ := filter_subset _ _
  have ht : ∑ q ∈ unitModuli X θ c, tau q / q ≤ (2 * Real.log X) ^ 2 := by
    have hlog := Real.log_le_log (Nat.cast_pos.mpr hn) hnX
    have hl' := Real.log_nonneg (Nat.one_le_cast.mpr hn)
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by unfold tau; positivity)).trans ?_
    have he : ∑ q ∈ Icc 1 ⌊X ^ θ⌋₊, tau q / q ≤ (1 + Real.log ⌊X ^ θ⌋₊) ^ 2 := by
      simpa using harmonic_majorant hn 1
    exact he.trans (pow_le_pow_left₀ (by positivity) (by linarith) 2)
  have hcard : ((unitModuli X θ c).card : ℝ) ≤ X ^ θ := by
    refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
    rw [Nat.card_Icc, Nat.add_sub_cancel]; exact Nat.floor_le (by positivity)
  refine (sum_le_sum fun q hq => typeI_high_bound ha hb hab hx (by linarith) hθ hθ' hA
    (mem_filter.mp hq).1 (mem_filter.mp hq).2).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  refine le_trans ?_ ((add_le_add h1 h2).trans ?_)

  · rw [Real.rpow_add hx0 (3 / 4) θ]
    apply add_le_add
    · refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans ?_
      rw [Nat.cast_one, pow_add, pow_mul]
      calc
        _ ≤ 640000000 * 1 ^ 3 * (Real.log X ^ E) ^ 3 * Real.log X ^ 4 *
            X ^ (1 - typeIGain θ) * (2 * Real.log X) ^ 2 := by gcongr
        _ = _ := by ring
    · refine (mul_le_mul_of_nonneg_right hcard (by unfold excludedCost; positivity)).trans ?_
      unfold excludedCost
      have hb2 : (1 : ℝ) + b ≤ 2 * Real.log X ^ E := by linarith
      have hb4 : (1 : ℝ) + b + 2 ≤ 4 * Real.log X ^ E := by linarith
      rw [Nat.cast_one, pow_add, pow_mul]
      calc
        _ ≤ X^θ * (960 * (2 * Real.log X ^ E) * (4 * Real.log X ^ E) ^ 4 *
              Real.log X ^ 8 * X ^ (3 / 4 : ℝ)) := by gcongr
        _ = _ := by ring
  · rw [pow_succ]; field_simp; linarith

set_option maxHeartbeats 500000 in
theorem uniform_arc : ∃ A : ℝ, 0 < A ∧ ∀ {a b : ℕ}, 0 < a → 0 < b →
    ∀ {X : ℝ}, 4 ≤ X → 1 ≤ Real.log X →
      ∀ {q u : ℕ}, (q : ℝ) ≤ X → u < q → u.Coprime q →
        |arcMass a b X q u - Real.pi / 4 * X / Real.sqrt ((a : ℝ) * b) / q.totient| ≤
          A * Real.log X ^ 2 * X ^ (7 / 8 : ℝ) := by
  obtain ⟨A, hA, happ⟩ := typeIPrime_bound
  refine ⟨A, hA, ?_⟩
  intro a b ha hb X hx hl q u hq hu hcop
  have hx0 : 0 < X := by linarith
  have ha' : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  let Ra := Real.sqrt (X / (a : ℝ))
  let Rb := Real.sqrt (X / (b : ℝ))
  let S := typeIPrimes X Ra q u
  let layer (n : ℕ) := Set.indicator {t : ℝ | t ≤ arcHeight a b X n} fun _ => Real.log n
  have hanti (n : ℕ) (hn : n ∈ S) : Antitone (layer n) := by
    intro t w htw
    have hn' := (mem_filter.mp hn).2.2.1.two_le
    have hn0 := Real.log_nonneg (Nat.one_le_cast.mpr (by omega : 1 ≤ n) : 1 ≤ (n : ℝ))
    simp only [layer, Set.indicator, Set.mem_ofPred_eq]
    split_ifs <;> first | exact le_rfl | exact hn0 | linarith
  have hsum : Antitone (fun t => ∑ n ∈ S, layer n t) :=
    fun _ _ h => sum_le_sum fun n hn => hanti n hn h
  have hid : arcMass a b X q u = ∫ t in (0 : ℝ)..Rb, ∑ n ∈ S, layer n t := by
    rw [intervalIntegral.integral_finsetSum (fun n hn => (hanti n hn).intervalIntegrable)]
    refine sum_congr rfl fun n _ => ?_
    unfold layer
    rw [intervalIntegral.integral_indicator (show arcHeight a b X n ∈ Set.Icc 0 Rb from
      arcHeight_bounds hb X n), intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
  have hcont : Continuous (fun t => arcHeight b a X t / q.totient) := by
    unfold arcHeight; fun_prop
  have hint : (∫ t in (0 : ℝ)..Rb, arcHeight b a X t) =
      Real.pi / 4 * X / Real.sqrt ((a : ℝ) * b) := by
    rw [arcHeight_integral hb ha hx0.le, mul_comm (b : ℝ) (a : ℝ)]
  rw [hid, ← hint, ← intervalIntegral.integral_div,
    ← intervalIntegral.integral_sub hsum.intervalIntegrable (hcont.intervalIntegrable 0 Rb),
    ← Real.norm_eq_abs]
  have hRb_le : Rb ≤ Real.sqrt X := Real.sqrt_le_sqrt (div_le_self hx0.le (Nat.one_le_cast.mpr hb))
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := A * Real.log X ^ 2 * X ^ (3 / 8 : ℝ)) ?_).trans ?_
  · intro t ht
    rw [Set.uIoc_of_le (Real.sqrt_nonneg _)] at ht
    have ht' : t ∈ Set.Icc 0 Rb := ⟨ht.1.le, ht.2⟩
    have he : S.filter (fun n : ℕ => t ≤ arcHeight a b X n) =
        typeIPrimes X (arcHeight b a X t) q u := by
      ext n
      rw [mem_filter, typeIPrimes_mem (Real.sqrt_nonneg _),
        typeIPrimes_mem (arcHeight_bounds ha X t).1]
      have hsw (hn : (n : ℝ) ≤ Ra) := arcHeight_swap ha hb hx0.le ht' ⟨Nat.cast_nonneg n, hn⟩
      exact ⟨fun h => ⟨(hsw h.1.1).mp h.2, h.1.2⟩, fun h =>
        let hn := h.1.trans (arcHeight_bounds ha X t).2
        ⟨⟨hn, h.2⟩, (hsw hn).mpr h.1⟩⟩
    simp only [Real.norm_eq_abs, layer, Set.indicator, Set.mem_ofPred_eq, ← sum_filter, he]
    exact happ hx hl hq hu hcop _ (arcHeight_bounds ha X t).1 (arcHeight_le_sqrt ha hx0.le t)
  · rw [sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      A * Real.log X ^ 2 * X ^ (3 / 8 : ℝ) * Rb
        ≤ A * Real.log X ^ 2 * X ^ (3 / 8 : ℝ) * Real.sqrt X :=
          mul_le_mul_of_nonneg_left hRb_le (by positivity)
      _ = A * Real.log X ^ 2 * X ^ (7 / 8 : ℝ) := by
          rw [Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add hx0]; norm_num

theorem uniform_axis_discrepancy :
    ∃ A : ℝ, 0 < A ∧ ∀ {a b : ℕ}, 0 < a → 0 < b → a.Coprime b →
      ∀ {X : ℝ}, 4 ≤ X → 1 ≤ Real.log X →
      (2 * a * b : ℝ) ≤ X ^ (3 / 8 : ℝ) →
      ∀ {q c : ℕ}, 1 ≤ q → (q : ℝ) ≤ X ^ (1 / 4 : ℝ) → c.Coprime q →
        |axisSum a b X q c * normalizer a b q - mainTerm a b X q c| ≤

          ((2 * (4 * (a : ℝ) + 4) + 2 * A) * (2 * (a : ℝ) * psi a b 1)) *
            Real.log X ^ 2 * X ^ (7 / 8 : ℝ) * tau q ^ 3 := by
  obtain ⟨A, hA, ha_est'⟩ := uniform_arc
  refine ⟨A, hA, ?_⟩
  intro a b ha hb hab
  have ha_est := @ha_est' a b ha hb
  intro X hx hl hx' q c hq hqX hc
  have hx1 : 1 ≤ X := by linarith
  have hx0 : 0 < X := by linarith
  have hqr : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hqX' := hqX.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1 / 4 : ℝ) ≤ 3 / 8))
  have hqX'' := hqX.trans ((Real.rpow_le_rpow_of_exponent_le hx1
    (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have hrow : 0 ≤ rowScale a b q ∧ rowScale a b q ≤ 2 / (q : ℝ) := by
    rw [rowScale]
    refine ⟨div_nonneg (mul_nonneg (by norm_num) (extraDensity_pos a b q).le) hqr.le,
      div_le_div_of_nonneg_right ?_ hqr.le⟩
    linarith [extraDensity_le_one a b q]
  let E := (2 * (4 * (a : ℝ) + 4) + 2 * A) * Real.log X ^ 2 * X ^ (7 / 8 : ℝ) / (q : ℝ)
  have hone (r : ℕ × ℕ) (hr : r ∈ typeIConic a b q c) :
      |lineMass a b X q r -
        rowScale a b q * (Real.pi / 4 * X / Real.sqrt ((a : ℝ) * b) / (q.totient : ℝ))| ≤ E := by
    obtain ⟨hr, hu, _⟩ := mem_filter.mp hr
    refine (abs_sub_le _ (rowScale a b q * arcMass a b X q r.1) _).trans
      ((add_le_add (lineMass_error ha hb hx hl hq hqX r)
        (show _ ≤ 2 / (q : ℝ) * (A * Real.log X ^ 2 * X ^ (7 / 8 : ℝ)) from ?_)).trans_eq ?_)
    · rw [← mul_sub, abs_mul, abs_of_nonneg hrow.1]
      exact mul_le_mul hrow.2 (ha_est hx hl hqX'' (mem_range.mp (mem_product.mp hr).1) hu)
        (abs_nonneg _) (by positivity)
    · unfold E; ring
  have hs : |axisSum a b X q c - ∑ _r ∈ typeIConic a b q c,
      rowScale a b q * (Real.pi / 4 * X / Real.sqrt ((a : ℝ) * b) / (q.totient : ℝ))| ≤
        tau q * (q : ℝ) * E := by
    rw [axisSum_fibers ha hb hab hx0.le hx' hq hqX' hc, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hone).trans ?_)
    rw [sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by unfold E; positivity)
    unfold tau; exact_mod_cast conic_le ha hb hab hq hc
  have hnb := normalizer_bounds ha hb hab hq
  rw [axis_normalization hq hc, ← sub_mul, abs_mul, abs_of_nonneg hnb.1]
  refine (mul_le_mul hs hnb.2 hnb.1 ((abs_nonneg _).trans hs)).trans_eq ?_
  unfold E; field_simp

theorem uniform_axis {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8)
    (hpsi : ∀ E : ℕ, ∃ k : ℕ, ∀ᶠ X : ℝ in atTop, ∀ b : ℕ,
      1 ≤ b → (b : ℝ) ≤ Real.log X ^ E → psi 1 b 1 ≤ Real.log X ^ k)
    (E j : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ b : ℕ, 1 ≤ b → (b:ℝ) ≤ Real.log X ^ E →
      ∀ c : ℕ → ℕ, ∑ q ∈ unitModuli X θ c,
        |axisSum 1 b X q (c q) * normalizer 1 b q - mainTerm 1 b X q (c q)| ≤
          X / Real.log X ^ j := by
  obtain ⟨A, hA, hmain⟩ := uniform_axis_discrepancy
  obtain ⟨k, hk⟩ := hpsi E
  let C := (2 * (4 * (1:ℝ) + 4) + 2 * A) * 2
  have hC : 0 < C := by unfold C; positivity
  filter_upwards [eventually_ge_atTop 4, log_large 1, hk,
    first_log_dominate (by norm_num : (0:ℝ) < 3/8) 2 E,
    power_saving (by linarith : 7 / 8 + θ < 1) (C * 2 ^ 8) (k+10) j]
    with X hx hl hp hlarge he
  intro b hb hbx c
  have hph := hp b hb hbx
  have ha : 0 < (1:ℕ) := one_pos
  have hab : Nat.Coprime 1 b := Nat.coprime_one_left b
  have hx' : 2 * ((1 : ℕ) : ℝ) * b ≤ X ^ (3 / 8 : ℝ) := by
    rw [Nat.cast_one,mul_one]
    exact (mul_le_mul_of_nonneg_left hbx (by norm_num : (0:ℝ) ≤ 2)).trans hlarge
  have hx1 : 1 ≤ X := by linarith
  have hx0 : 0 < X := by linarith
  have hl' : 0 < Real.log X := by linarith
  let N := ⌊X ^ θ⌋₊
  obtain ⟨hN, hNX⟩ := modulus_range hx1 hθ (by linarith)
  have hmass : ∑ q ∈ unitModuli X θ c, tau q ^ 3 ≤ X ^ θ * (2 * Real.log X) ^ 8 := by
    calc
      _ ≤ ∑ q ∈ unitModuli X θ c, X ^ θ * (tau q ^ 3 / q) := by
        refine sum_le_sum fun q hq => ?_
        obtain ⟨hq, hq'⟩ := (mem_moduli hx1).mp (mem_filter.mp hq).1
        have hqr : (0 : ℝ) < q := Nat.cast_pos.mpr hq
        rw [← mul_div_assoc, le_div_iff₀ hqr, mul_comm]
        exact mul_le_mul_of_nonneg_right hq' (by unfold tau; positivity)
      _ ≤ ∑ q ∈ Icc 1 N, X ^ θ * (tau q ^ 3 / q) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by unfold tau; positivity)
      _ ≤ _ := by
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ((harmonic_majorant hN 3).trans ?_) (by positivity)
        have hn : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
        have hlog := Real.log_nonneg hn
        have he' : Real.log N ≤ Real.log X := Real.log_le_log (zero_lt_one.trans_le hn) hNX
        exact pow_le_pow_left₀ (by positivity) (by linarith) 8

  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hmass (by positivity :
    0 ≤ C * Real.log X ^ k * Real.log X ^ 2 * X ^ (7 / 8 : ℝ))).trans ?_)
  · rw [mul_sum]
    refine sum_le_sum fun q hq => ?_
    obtain ⟨hq, hc⟩ := mem_filter.mp hq
    obtain ⟨hq, hqX⟩ := (mem_moduli hx1).mp hq
    refine (hmain ha hb hab hx hl hx' hq
      (hqX.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))) hc).trans ?_
    have ht : 0 ≤ tau q := by unfold tau; positivity
    unfold C
    rw [Nat.cast_one, mul_one (2:ℝ), mul_assoc (2 * (4 * (1:ℝ) + 4) + 2 * A) 2 (Real.log X ^ k)]
    gcongr
  · rw [Real.rpow_add hx0, pow_add] at he
    exact le_trans (le_of_eq (by ring)) he

theorem uniform_first {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8)
    (hpsi : ∀ E : ℕ, ∃ k : ℕ, ∀ᶠ X : ℝ in atTop, ∀ b : ℕ,
      1 ≤ b → (b : ℝ) ≤ Real.log X ^ E → psi 1 b 1 ≤ Real.log X ^ k) :
    UniformFirst θ := by
  intro E j
  filter_upwards [eventually_ge_atTop 1, log_large 3, uniform_high hθ hθ' E (j + 1),
    uniform_scalar hθ hθ' (uniform_coeff hθ hθ') E (j + 1), uniform_axis hθ hθ' hpsi E (j + 1)]
    with X hx hl hh' hs' ha'
  intro b hb hbx c
  have ha : 0 < (1:ℕ) := one_pos
  have hl' : 0 < Real.log X := by linarith
  have hx' : 0 < X := by linarith
  refine le_trans ?_ ((add_le_add (hh' b hb hbx c) (add_le_add (hs' b hb hbx c) (ha' b hb hbx c))).trans ?_)
  · rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun q hq => ?_
    rw [firstSum_modes ha hx hθ' (mem_filter.mp hq).2]
    refine le_trans ?_ ((abs_add_le (highSum 1 b X θ q (c q))
      (scalarError 1 b X θ q (c q) +
        (axisSum 1 b X q (c q) * normalizer 1 b q - mainTerm 1 b X q (c q)))).trans
      (add_le_add_right (abs_add_le _ _) _))
    unfold scalarError; exact le_of_eq (congrArg abs (by ring))
  · rw [pow_succ]; field_simp; linarith

end
end Ogp12WeightedUniform
