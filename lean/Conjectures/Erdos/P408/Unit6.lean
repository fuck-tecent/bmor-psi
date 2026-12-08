import Conjectures.Erdos.P408.Unit1
import Conjectures.Erdos.P408.Unit2
import Conjectures.Erdos.P408.Unit3
import Conjectures.Erdos.P408.Unit4
import Conjectures.Erdos.P408.Unit5
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Squarefree
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.RingTheory.SimpleRing.Principal

section
namespace Erdos408
open Finset Filter Real
noncomputable section
lemma eventually_coreFactor_le_one {c: ℝ} (hc: 0 < c) (Ch: ℝ): ∀ᶠ x: ℝ in atTop,
    ∀ j : ℕ, 1 ≤ j → ∀ e : ℕ, coreFactor x (presieveExponent c Ch x) j e ≤ 1 := by
  obtain ⟨C₁, hC₁, hprod⟩ := exists_prod_one_sub_ge
  set M := max Ch 0
  have hM : 0 ≤ M := le_max_right _ _
  set K₀ := 4 * (8 * M + 11) / (C₁ * c)
  have hK₀ : 0 ≤ K₀ := by positivity
  filter_upwards [eventually_gt_atTop 1, eventually_le_logLog (K₀ + 1),
    eventually_logLog_rpow_le 25 one_pos] with x hx hT hL25 j hj e
  set T := logLog x
  set L := Real.log x
  set γ := presieveExponent c Ch x
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hL : 0 < L := Real.log_pos hx
  rw [rpow_one, show (25 : ℝ) = ((25 : ℕ) : ℝ) by norm_num, rpow_natCast] at hL25
  have hT25 : 0 < T ^ 25 := by positivity
  have hlogY : Real.log (proxyCutoff x) = L / T ^ 25 := by
    rw [proxyCutoff, log_exp]
  have hlogY1 : 1 ≤ L / T ^ 25 := by rw [le_div_iff₀ hT25]; linarith
  have hY2 : 2 ≤ proxyCutoff x := by
    rw [proxyCutoff]
    have := add_one_le_exp (L / T ^ 25)
    simp only [L, T, logLog] at this hlogY1 ⊢
    linarith
  have hs : logLogLog x ≤ T := by
    have := Real.log_le_sub_one_of_pos hT0
    rw [logLogLog]
    linarith
  have hs0 : 0 ≤ logLogLog x := by rw [logLogLog]; exact Real.log_nonneg hT1
  have hh : (sieveDepth Ch x : ℝ) ≤ 2 * (M * T + 1) := by
    rw [sieveDepth]
    push_cast
    have h1 : (⌈Ch * logLogLog x⌉₊ : ℝ) ≤ M * logLogLog x + 1 := by
      refine (Nat.cast_le.2 (Nat.ceil_mono (show Ch * logLogLog x ≤ M * logLogLog x from
        mul_le_mul_of_nonneg_right (le_max_left _ _) hs0))).trans ?_
      exact (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : M * logLogLog x ≤ M * T := mul_le_mul_of_nonneg_left hs hM
    linarith
  have hden : 4 * (sieveDepth Ch x : ℝ) + 3 ≤ (8 * M + 11) * T := by nlinarith
  have hden0 : 0 < 4 * (sieveDepth Ch x : ℝ) + 3 := by positivity
  have hγT : 1 ≤ C₁ * (γ * T ^ 25) := by
    have hγ : γ * T ^ 25 = c * T ^ 5 / (4 * (4 * (sieveDepth Ch x : ℝ) + 3)) := by
      simp only [γ, presieveExponent, T]
      field_simp
    rw [hγ, mul_div_assoc', le_div_iff₀ (by positivity)]
    have hT4 : T ≤ T ^ 4 := le_self_pow₀ hT1 (by norm_num)
    have hK : K₀ * (C₁ * c) = 4 * (8 * M + 11) := by
      simp only [K₀]
      field_simp
    have h1 : 4 * (8 * M + 11) ≤ C₁ * c * T := by nlinarith
    calc 1 * (4 * (4 * (sieveDepth Ch x : ℝ) + 3)) ≤ 4 * ((8 * M + 11) * T) := by linarith
      _ ≤ C₁ * c * T * T := by nlinarith
      _ ≤ C₁ * c * T ^ 4 * T := by gcongr
      _ = C₁ * (c * T ^ 5) := by ring
  unfold coreFactor
  split_ifs with h
  · obtain ⟨he, -⟩ := h
    have hx0 : 0 < x := by linarith
    have hxγ : 0 < x ^ γ := rpow_pos_of_pos hx0 γ
    have hloge : γ * L < Real.log e := by
      rw [← Real.log_rpow hx0]
      exact Real.log_lt_log hxγ he
    have hγ0 : 0 ≤ γ := by
      simp only [γ, presieveExponent]
      positivity
    have hD : C₁ / (L / T ^ 25) ≤ dampedDensity x j := by
      rw [dampedDensity, ← hlogY]
      calc C₁ / Real.log (proxyCutoff x) ≤ ∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p) :=
            hprod _ hY2
        _ ≤ _ := le_mul_of_one_le_right (le_trans (div_nonneg hC₁.le (by
              rw [hlogY]
              positivity)) (hprod _ hY2)) (one_le_prod_candidate x hj)
    have hD0 : 0 < C₁ / (L / T ^ 25) := by positivity
    rw [div_le_one (mul_pos (hD0.trans_le hD) (by nlinarith [mul_nonneg hγ0 hL.le]))]
    calc (1 : ℝ) ≤ C₁ * (γ * T ^ 25) := hγT
      _ = C₁ / (L / T ^ 25) * (γ * L) := by field_simp
      _ ≤ dampedDensity x j * Real.log e := by
          gcongr
          · nlinarith [mul_nonneg hγ0 hL.le]
  · exact zero_le_one
lemma proxyCore_le_card {x γ: ℝ} {j: ℕ} (hj: 1 ≤ j) (hγ: 1 ≤ x ^ γ)
    (hb : ∀ e, coreFactor x γ j e ≤ 1) (v : ℕ) :
    proxyCore x γ j v ≤ if IsYRough (proxyCutoff x) (candidateStrip x v) then
      ((Nat.finMulAntidiag j (candidateStrip x v)).card : ℝ) else 0 := by
  unfold proxyCore
  split_ifs with hr
  · calc ∑ e ∈ Nat.finMulAntidiag j (candidateStrip x v), ∏ i, coreFactor x γ j (e i)
        ≤ ∑ _e ∈ Nat.finMulAntidiag j (candidateStrip x v), (1 : ℝ) :=
          sum_le_sum fun e _ =>
            prod_le_one₀ (fun i _ => coreFactor_nonneg hj hγ _) fun i _ => hb _
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one]
  · refine le_of_eq (sum_eq_zero fun e he => ?_)
    simp only [IsYRough, not_forall, not_lt] at hr
    obtain ⟨p, hp, hpY⟩ := hr
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ ∏ i, e i := by
      rw [Nat.prod_eq_of_mem_finMulAntidiag he]
      exact Nat.dvd_of_mem_primeFactors hp
    obtain ⟨i, -, hi⟩ := (Prime.dvd_finsetProd_iff hpr.prime _).1 hdvd
    refine prod_eq_zero (mem_univ i) ?_
    unfold coreFactor
    split_ifs with hc
    · have := hc.2 p (Nat.mem_primeFactors.2 ⟨hpr, hi, Nat.ne_zero_of_mem_finMulAntidiag he i⟩)
      linarith
    · rfl
theorem sum_card_finMulAntidiag_le (P: Finset ℕ) (Y: ℝ) (m Z: ℕ) :
    ∑ v ∈ Icc 1 Z, (if IsYRough Y (stripPrimes P v) then
        ((Nat.finMulAntidiag m (stripPrimes P v)).card : ℝ) else 0) ≤
      Z * (∑ c ∈ (Icc 1 Z).filter (· ∈ Nat.factoredNumbers P), (1 : ℝ) / c) *
        (∑ n ∈ (Icc 1 Z).filter (IsYRough Y), (1 : ℝ) / n) ^ m := by
  set C := (Icc 1 Z).filter (· ∈ Nat.factoredNumbers P)
  set A := (Icc 1 Z).filter (IsYRough Y)
  set V := (Icc 1 Z).filter fun v => IsYRough Y (stripPrimes P v)
  set W := (C ×ˢ Fintype.piFinset fun _ : Fin m => A).filter fun t => t.1 * ∏ i, t.2 i ≤ Z
  have h1 : ∑ v ∈ Icc 1 Z, (if IsYRough Y (stripPrimes P v) then
      ((Nat.finMulAntidiag m (stripPrimes P v)).card : ℝ) else 0) =
      ((V.sigma fun v => Nat.finMulAntidiag m (stripPrimes P v)).card : ℝ) := by
    rw [card_sigma, ← sum_filter]
    push_cast
    rfl
  have h2 : (V.sigma fun v => Nat.finMulAntidiag m (stripPrimes P v)).card ≤ W.card := by
    refine card_le_card_of_injOn (fun vf => (keepPrimes P vf.1, vf.2)) (fun vf hvf => ?_) ?_
    · obtain ⟨hv, hf⟩ := mem_sigma.1 (mem_coe.1 hvf)
      obtain ⟨hv, hr⟩ := mem_filter.1 hv
      obtain ⟨hv1, hvZ⟩ := mem_Icc.1 hv
      have hv0 : vf.1 ≠ 0 := by omega
      have hs0 := stripPrimes_ne_zero P vf.1
      have hkv : keepPrimes P vf.1 ∣ vf.1 := ⟨stripPrimes P vf.1, by
        rw [mul_comm, stripPrimes_mul_keepPrimes P hv0]⟩
      have hsv : stripPrimes P vf.1 ∣ vf.1 := ⟨keepPrimes P vf.1, by
        rw [stripPrimes_mul_keepPrimes P hv0]⟩
      refine mem_coe.2 (mem_filter.2 ⟨mem_product.2 ⟨mem_filter.2 ⟨mem_Icc.2 ⟨?_, ?_⟩, ?_⟩,
        Fintype.mem_piFinset.2 fun i => mem_filter.2 ⟨mem_Icc.2 ⟨?_, ?_⟩, ?_⟩⟩, ?_⟩)
      · exact Nat.pos_of_ne_zero (keepPrimes_ne_zero P _)
      · exact (Nat.le_of_dvd (by omega) hkv).trans hvZ
      · exact Nat.mem_factoredNumbers_of_primeFactors_subset (keepPrimes_ne_zero P _)
          fun p hp => mem_of_mem_primeFactors_keepPrimes hp
      · exact Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_finMulAntidiag hf i)
      · exact (Nat.le_of_dvd (by omega) ((Nat.dvd_of_mem_finMulAntidiag hf i).trans hsv)).trans
          hvZ
      · exact hr.of_dvd hs0 (Nat.dvd_of_mem_finMulAntidiag hf i)
      · simp only
        rw [Nat.prod_eq_of_mem_finMulAntidiag hf, mul_comm, stripPrimes_mul_keepPrimes P hv0]
        exact hvZ
    · intro a ha b hb hab
      simp only [Prod.mk.injEq] at hab
      obtain ⟨ha1, haf⟩ := mem_sigma.1 (mem_coe.1 ha)
      obtain ⟨hb1, hbf⟩ := mem_sigma.1 (mem_coe.1 hb)
      have ha0 : a.1 ≠ 0 := by have := (mem_Icc.1 (mem_filter.1 ha1).1).1; omega
      have hb0 : b.1 ≠ 0 := by have := (mem_Icc.1 (mem_filter.1 hb1).1).1; omega
      have hs : stripPrimes P a.1 = stripPrimes P b.1 := by
        rw [← Nat.prod_eq_of_mem_finMulAntidiag haf, ← Nat.prod_eq_of_mem_finMulAntidiag hbf,
          hab.2]
      have h1 : a.1 = b.1 := by
        rw [← stripPrimes_mul_keepPrimes P ha0, ← stripPrimes_mul_keepPrimes P hb0, hs, hab.1]
      exact Sigma.ext h1 (heq_of_eq hab.2)
  have h3 : (W.card : ℝ) ≤ ∑ t ∈ W, (Z : ℝ) / (t.1 * ∏ i, (t.2 i : ℝ)) := by
    rw [card_eq_sum_ones, Nat.cast_sum]
    refine sum_le_sum fun t ht => ?_
    obtain ⟨ht, hle⟩ := mem_filter.1 ht
    obtain ⟨hc, hf⟩ := mem_product.1 ht
    have hc1 : (1 : ℝ) ≤ t.1 := by exact_mod_cast (mem_Icc.1 (mem_filter.1 hc).1).1
    have hf1 : ∀ i, (1 : ℝ) ≤ t.2 i := fun i => by
      exact_mod_cast (mem_Icc.1 (mem_filter.1 (Fintype.mem_piFinset.1 hf i)).1).1
    have hpos : 0 < (t.1 : ℝ) * ∏ i, (t.2 i : ℝ) :=
      mul_pos (by linarith) (prod_pos fun i _ => by linarith [hf1 i])
    rw [Nat.cast_one, le_div_iff₀ hpos, one_mul]
    exact_mod_cast hle
  have h4 : ∑ t ∈ W, (Z : ℝ) / (t.1 * ∏ i, (t.2 i : ℝ)) ≤
      ∑ t ∈ C ×ˢ Fintype.piFinset (fun _ : Fin m => A), (Z : ℝ) / (t.1 * ∏ i, (t.2 i : ℝ)) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun t _ _ => by positivity
  have h5 : ∑ t ∈ C ×ˢ Fintype.piFinset (fun _ : Fin m => A), (Z : ℝ) / (t.1 * ∏ i, (t.2 i : ℝ)) =
      Z * (∑ c ∈ C, (1 : ℝ) / c) * (∑ n ∈ A, (1 : ℝ) / n) ^ m := by
    have hpow : (∑ n ∈ A, (1 : ℝ) / n) ^ m =
        ∑ f ∈ Fintype.piFinset (fun _ : Fin m => A), ∏ i, (1 : ℝ) / (f i) := by
      rw [← prod_univ_sum (t := fun _ => A) (f := fun _ n => (1 : ℝ) / n), prod_const, card_univ,
        Fintype.card_fin]
    rw [hpow, sum_product, mul_assoc, sum_mul, mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun f _ => ?_
    rw [prod_div_distrib, prod_const_one]
    field_simp
  rw [h1]
  calc ((V.sigma fun v => Nat.finMulAntidiag m (stripPrimes P v)).card : ℝ) ≤ W.card := by
        exact_mod_cast h2
    _ ≤ _ := h3.trans (h4.trans h5.le)
lemma proxyCore_sq_le {x γ: ℝ} {j: ℕ} (hj: 1 ≤ j) (hγ: 1 ≤ x ^ γ)
    (hb : ∀ e, coreFactor x γ j e ≤ 1) (v : ℕ) :
    proxyCore x γ j v ^ 2 ≤
      (if IsYRough (proxyCutoff x) (candidateStrip x v) then
        ((Nat.finMulAntidiag (j ^ 2) (candidateStrip x v)).card : ℝ) else 0) +
      (if IsYRough (proxyCutoff x) (candidateStrip x v) ∧ ¬ Squarefree (candidateStrip x v) then
        (j : ℝ) ^ (2 * ArithmeticFunction.cardFactors (candidateStrip x v)) else 0) := by
  have h0 := proxyCore_nonneg hj hγ v
  have hle := proxyCore_le_card hj hγ hb v
  set n := candidateStrip x v
  by_cases hr : IsYRough (proxyCutoff x) n
  · simp only [hr, ↓reduceIte] at hle
    have hsq : proxyCore x γ j v ^ 2 ≤ ((Nat.finMulAntidiag j n).card : ℝ) ^ 2 :=
      pow_le_pow_left₀ h0 hle 2
    by_cases hs : Squarefree n
    · simp only [hr, hs, not_true_eq_false, and_false, ↓reduceIte, add_zero]
      rw [Nat.card_finMulAntidiag_of_squarefree hs] at hsq
      rw [Nat.card_finMulAntidiag_of_squarefree hs]
      push_cast at hsq ⊢
      rw [← pow_mul, mul_comm, pow_mul] at hsq
      exact hsq
    · simp only [hr, hs, not_false_eq_true, and_self, ↓reduceIte]
      have hd : ((Nat.finMulAntidiag j n).card : ℝ) ≤
          (j : ℝ) ^ ArithmeticFunction.cardFactors n := by
        exact_mod_cast card_finMulAntidiag_le j n
      have : ((Nat.finMulAntidiag j n).card : ℝ) ^ 2 ≤
          (j : ℝ) ^ (2 * ArithmeticFunction.cardFactors n) := by
        rw [mul_comm, pow_mul]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) hd 2
      have h1 : (0 : ℝ) ≤ ((Nat.finMulAntidiag (j ^ 2) n).card : ℝ) := Nat.cast_nonneg _
      linarith
  · simp only [hr, ↓reduceIte] at hle
    have : proxyCore x γ j v = 0 := le_antisymm hle h0
    rw [this]
    simp only [hr, false_and, ↓reduceIte, add_zero]
    norm_num
lemma sum_Icc_succ_le {f: ℕ → ℝ} (hf: ∀ n, 0 ≤ f n) (M: ℕ) :
    ∑ w ∈ Icc 1 M, f (w + 1) ≤ ∑ v ∈ Icc 1 (M + 1), f v := by
  rw [← sum_image (g := (· + 1)) (fun a _ b _ h => by simpa using h)]
  refine sum_le_sum_of_subset_of_nonneg (fun v hv => ?_) fun v _ _ => hf v
  obtain ⟨w, hw, rfl⟩ := mem_image.1 hv
  rw [mem_Icc] at hw ⊢
  omega
lemma pow_two_mul_cardFactors_le {Y: ℝ} (hY: 1 < Y) {j n Z: ℕ} (hj: 1 ≤ j) (hn: n ≠ 0)
    (hnZ : n ≤ Z) (hr : IsYRough Y n) :
    (j : ℝ) ^ (2 * ArithmeticFunction.cardFactors n) ≤
      Real.exp (2 * Real.log j * (Real.log Z / Real.log Y)) := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hlY : 0 < Real.log Y := Real.log_pos hY
  have hΩ : (ArithmeticFunction.cardFactors n : ℝ) ≤ Real.log Z / Real.log Y := by
    rw [le_div_iff₀ hlY]
    have h1 := rpow_cardFactors_le hY.le hn hr
    have h2 : (Y : ℝ) ^ ArithmeticFunction.cardFactors n ≤ Z :=
      h1.trans (by exact_mod_cast hnZ)
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at h3
    exact h3
  rw [← exp_log (pow_pos hj0 _), Real.log_pow]
  refine exp_le_exp.2 ?_
  push_cast
  have hlj : 0 ≤ Real.log j := Real.log_nonneg (by exact_mod_cast hj)
  nlinarith
lemma sum_inv_candidateFactored_le {x: ℝ} (hx: 1 ≤ Real.log x) (hg: GroupFacts x) (Z: ℕ) :
    ∑ c ∈ (Icc 1 Z).filter (· ∈ Nat.factoredNumbers (candidatePrimes x)), (1 : ℝ) / c ≤
      Real.exp (12 * logLog x) := by
  have hfp : (candidatePrimes x).filter Nat.Prime = candidatePrimes x :=
    filter_true_of_mem fun p hp => prime_of_mem_candidatePrimes hp
  refine (sum_inv_le_prod_of_factored _ _ fun n hn => (mem_filter.1 hn).2).trans
    ((prod_inv_one_sub_le_exp _).trans (exp_le_exp.2 ?_))
  rw [hfp]
  linarith [sum_one_div_candidatePrimes_le hx hg]
lemma sum_inv_rough_le {E: ℝ}
    (hM : ∀ y z : ℝ, 2 ≤ y → y ≤ z →
      |∑ p ∈ primesIoc y z, (1 : ℝ) / p - Real.log (Real.log z / Real.log y)| ≤ E / Real.log y)
    {Y : ℝ} {Z : ℕ} (hY : 2 ≤ Y) (hYZ : Y ≤ Z) :
    ∑ n ∈ (Icc 1 Z).filter (IsYRough Y), (1 : ℝ) / n ≤
      Real.exp (2 * (Real.log (Real.log Z / Real.log Y) + E / Real.log Y)) := by
  have hfp : (primesIoc Y Z).filter Nat.Prime = primesIoc Y Z :=
    filter_true_of_mem fun p hp => (mem_primesIoc.1 hp).1
  refine (sum_inv_le_prod_of_factored (primesIoc Y Z) _ fun n hn => ?_).trans
    ((prod_inv_one_sub_le_exp _).trans (exp_le_exp.2 ?_))
  · obtain ⟨hn, hr⟩ := mem_filter.1 hn
    obtain ⟨hn1, hnZ⟩ := mem_Icc.1 hn
    refine Nat.mem_factoredNumbers_of_primeFactors_subset (by omega) fun p hp => ?_
    exact mem_primesIoc.2 ⟨Nat.prime_of_mem_primeFactors hp, hr p hp,
      by exact_mod_cast (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).trans hnZ⟩
  · rw [hfp]
    have := (abs_le.1 (hM Y Z hY hYZ)).2
    linarith
lemma card_filter_not_squarefree_le (x: ℝ) (M: ℕ) :
    (((Icc 1 M).filter fun w => IsYRough (proxyCutoff x) (candidateStrip x (w + 1)) ∧
        ¬ Squarefree (candidateStrip x (w + 1))).card : ℝ) ≤
      ∑ p ∈ primesIoc (proxyCutoff x) (M + 1), ((M : ℝ) + 1) / (p * p) := by
  refine le_trans ?_ (card_filter_sq_dvd_le _ M)
  refine Nat.cast_le.2 (card_le_card fun w hw => ?_)
  obtain ⟨hw, hr, hs⟩ := mem_filter.1 hw
  refine mem_filter.2 ⟨hw, ?_⟩
  rw [Nat.squarefree_iff_prime_squarefree] at hs
  push Not at hs
  obtain ⟨p, hp, hpp⟩ := hs
  have hs0 := stripPrimes_ne_zero (candidatePrimes x) (w + 1)
  have hsv : candidateStrip x (w + 1) ∣ w + 1 := ⟨keepPrimes (candidatePrimes x) (w + 1), by
    rw [candidateStrip, stripPrimes_mul_keepPrimes _ (by omega)]⟩
  have hpf : p ∈ (candidateStrip x (w + 1)).primeFactors :=
    Nat.mem_primeFactors.2 ⟨hp, (dvd_mul_right p p).trans hpp, hs0⟩
  refine ⟨p, mem_primesIoc.2 ⟨hp, hr p hpf, ?_⟩, hpp.trans hsv⟩
  have := Nat.le_of_dvd (by omega) ((Nat.dvd_of_mem_primeFactors hpf).trans hsv)
  have hwM := (mem_Icc.1 hw).2
  exact_mod_cast (show p ≤ M + 1 by omega)
lemma core_scale_facts {x κ: ℝ} (hx: 1 < x) (hκ: 1 < κ) (hκL: κ + 1 ≤ Real.log x)
    (hT : 1 ≤ logLog x) (hL25 : logLog x ^ 25 ≤ Real.log x) :
    2 ≤ proxyCutoff x ∧ proxyCutoff x ≤ ((⌊κ * x⌋₊ + 1 : ℕ) : ℝ) ∧
      ((⌊κ * x⌋₊ + 1 : ℕ) : ℝ) ≤ x * Real.log x ∧
      Real.log (proxyCutoff x) = Real.log x / logLog x ^ 25 ∧
      0 < Real.log ((⌊κ * x⌋₊ + 1 : ℕ) : ℝ) / Real.log (proxyCutoff x) ∧
      Real.log ((⌊κ * x⌋₊ + 1 : ℕ) : ℝ) / Real.log (proxyCutoff x) ≤ 2 * logLog x ^ 25 := by
  set L := Real.log x
  set T := logLog x
  have hx0 : 0 < x := by linarith
  have hL : 0 < L := Real.log_pos hx
  have hT25 : 0 < T ^ 25 := by positivity
  have hlogY : Real.log (proxyCutoff x) = L / T ^ 25 := by rw [proxyCutoff, log_exp]
  have hlogY1 : 1 ≤ L / T ^ 25 := by rw [le_div_iff₀ hT25]; linarith
  have hY2 : 2 ≤ proxyCutoff x := by
    rw [proxyCutoff]
    have := add_one_le_exp (L / T ^ 25)
    simp only [L, T, logLog] at this hlogY1 ⊢
    linarith
  have hκx : 0 ≤ κ * x := by positivity
  have hZ1 : κ * x ≤ ((⌊κ * x⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.lt_floor_add_one (κ * x)]
  have hZ2 : ((⌊κ * x⌋₊ + 1 : ℕ) : ℝ) ≤ x * L := by
    push_cast
    have := Nat.floor_le hκx
    nlinarith
  have hYx : proxyCutoff x ≤ x := by
    have h : L / T ^ 25 ≤ L := div_le_self hL.le (one_le_pow₀ hT)
    calc proxyCutoff x = Real.exp (L / T ^ 25) := rfl
      _ ≤ Real.exp L := exp_le_exp.2 h
      _ = x := exp_log hx0
  have hYZ : proxyCutoff x ≤ ((⌊κ * x⌋₊ + 1 : ℕ) : ℝ) := hYx.trans (by nlinarith)
  have hZpos : (1 : ℝ) < ((⌊κ * x⌋₊ + 1 : ℕ) : ℝ) := by linarith
  have hlogZ : Real.log ((⌊κ * x⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * L := by
    calc Real.log ((⌊κ * x⌋₊ + 1 : ℕ) : ℝ) ≤ Real.log (x * L) :=
          Real.log_le_log (by linarith) hZ2
      _ = L + Real.log L := Real.log_mul hx0.ne' hL.ne'
      _ ≤ 2 * L := by linarith [Real.log_le_sub_one_of_pos hL]
  refine ⟨hY2, hYZ, hZ2, hlogY, div_pos (Real.log_pos hZpos) (by rw [hlogY]; positivity), ?_⟩
  rw [hlogY, div_div_eq_mul_div, div_le_iff₀ hL]
  nlinarith
lemma sum_first_le_at {x κ E: ℝ} {j: ℕ}
    (hM : ∀ y z : ℝ, 2 ≤ y → y ≤ z →
      |∑ p ∈ primesIoc y z, (1 : ℝ) / p - Real.log (Real.log z / Real.log y)| ≤ E / Real.log y)
    (hx : 1 < x) (hκ : 1 < κ) (hκL : κ + 1 ≤ Real.log x) (hT : 1 ≤ logLog x)
    (hL25 : logLog x ^ 25 ≤ Real.log x) (hEL : E ≤ Real.log x / logLog x ^ 25)
    (hgroups : GroupFacts x) (hj : 52 * (j : ℝ) ^ 2 * (logLogLog x + 1) ≤ logLog x) :
    ∑ w ∈ Icc 1 ⌊κ * x⌋₊, (if IsYRough (proxyCutoff x) (candidateStrip x (w + 1)) then
        ((Nat.finMulAntidiag (j ^ 2) (candidateStrip x (w + 1))).card : ℝ) else 0) ≤
      x * Real.log x ^ (14 : ℝ) := by
  obtain ⟨hY2, hYZ, hZ, hlogY, hrpos, hratio⟩ := core_scale_facts hx hκ hκL hT hL25
  set L := Real.log x
  set T := logLog x
  set s := logLogLog x
  set Y := proxyCutoff x
  set Z := ⌊κ * x⌋₊ + 1
  have hx0 : 0 < x := by linarith
  have hL : 0 < L := Real.log_pos hx
  have hs0 : 0 ≤ s := Real.log_nonneg hT
  have hlY : 0 < Real.log Y := by rw [hlogY]; positivity
  have hSA : ∑ n ∈ (Icc 1 Z).filter (IsYRough Y), (1 : ℝ) / n ≤ Real.exp (52 * (s + 1)) := by
    refine (sum_inv_rough_le hM hY2 hYZ).trans (exp_le_exp.2 ?_)
    have h1 : Real.log (Real.log Z / Real.log Y) ≤ Real.log 2 + 25 * s := by
      calc Real.log (Real.log Z / Real.log Y) ≤ Real.log (2 * T ^ 25) :=
            Real.log_le_log hrpos hratio
        _ = Real.log 2 + 25 * s := by
            rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
            push_cast
            rfl
    have h2 : E / Real.log Y ≤ 1 := by
      rw [div_le_one hlY, hlogY]
      exact hEL
    have := Real.log_two_lt_d9
    nlinarith
  have hSA0 : 0 ≤ ∑ n ∈ (Icc 1 Z).filter (IsYRough Y), (1 : ℝ) / n :=
    sum_nonneg fun _ _ => by positivity
  have hSC := sum_inv_candidateFactored_le (by
    have := Real.log_le_sub_one_of_pos hL
    simp only [T, logLog] at hT
    linarith) hgroups Z
  have hSC0 : 0 ≤ ∑ c ∈ (Icc 1 Z).filter (· ∈ Nat.factoredNumbers (candidatePrimes x)),
      (1 : ℝ) / c := sum_nonneg fun _ _ => by positivity
  have hpow : (∑ n ∈ (Icc 1 Z).filter (IsYRough Y), (1 : ℝ) / n) ^ (j ^ 2) ≤ Real.exp T := by
    calc (∑ n ∈ (Icc 1 Z).filter (IsYRough Y), (1 : ℝ) / n) ^ (j ^ 2)
        ≤ Real.exp (52 * (s + 1)) ^ (j ^ 2) := pow_le_pow_left₀ hSA0 hSA _
      _ = Real.exp (52 * (j : ℝ) ^ 2 * (s + 1)) := by
          rw [← exp_nat_mul]
          push_cast
          ring_nf
      _ ≤ Real.exp T := exp_le_exp.2 hj
  have hLT : Real.exp T = L := exp_log hL
  have hlogL : Real.log L = T := rfl
  have hL14 : L ^ (14 : ℝ) = L * Real.exp (12 * T) * Real.exp T := by
    rw [rpow_def_of_pos hL, hlogL, mul_assoc, ← exp_add]
    conv_rhs => rw [← hLT]
    rw [← exp_add]
    ring_nf
  calc ∑ w ∈ Icc 1 ⌊κ * x⌋₊, (if IsYRough Y (candidateStrip x (w + 1)) then
        ((Nat.finMulAntidiag (j ^ 2) (candidateStrip x (w + 1))).card : ℝ) else 0)
      ≤ ∑ v ∈ Icc 1 Z, (if IsYRough Y (candidateStrip x v) then
        ((Nat.finMulAntidiag (j ^ 2) (candidateStrip x v)).card : ℝ) else 0) :=
        sum_Icc_succ_le (f := fun v => if IsYRough Y (candidateStrip x v) then
          ((Nat.finMulAntidiag (j ^ 2) (candidateStrip x v)).card : ℝ) else 0)
          (fun n => by split_ifs <;> positivity) _
    _ ≤ Z * (∑ c ∈ (Icc 1 Z).filter (· ∈ Nat.factoredNumbers (candidatePrimes x)),
          (1 : ℝ) / c) * (∑ n ∈ (Icc 1 Z).filter (IsYRough Y), (1 : ℝ) / n) ^ (j ^ 2) :=
        sum_card_finMulAntidiag_le (candidatePrimes x) Y (j ^ 2) Z
    _ ≤ (x * L) * Real.exp (12 * T) * Real.exp T := by
        gcongr
    _ = x * L ^ (14 : ℝ) := by rw [hL14]; ring
lemma sum_second_le_at {x κ E: ℝ} {j: ℕ}
    (hM : ∀ y z : ℝ, 2 ≤ y → y ≤ z →
      |∑ p ∈ primesIoc y z, (1 : ℝ) / p - Real.log (Real.log z / Real.log y)| ≤ E / Real.log y)
    (hx : 1 < x) (hκ : 1 < κ) (hκL : κ + 1 ≤ Real.log x) (hT : 64 ≤ logLog x)
    (hL52 : logLog x ^ 52 ≤ Real.log x) (hEL : E ≤ Real.log x / logLog x ^ 25)
    (hj1 : 1 ≤ j) (hjT : (j : ℝ) ≤ logLog x) :
    ∑ w ∈ Icc 1 ⌊κ * x⌋₊,
      (if IsYRough (proxyCutoff x) (candidateStrip x (w + 1)) ∧
          ¬ Squarefree (candidateStrip x (w + 1)) then
        (j : ℝ) ^ (2 * ArithmeticFunction.cardFactors (candidateStrip x (w + 1))) else 0) ≤ x := by
  have hT1 : 1 ≤ logLog x := by linarith
  have hL25 : logLog x ^ 25 ≤ Real.log x :=
    (pow_le_pow_right₀ hT1 (by norm_num)).trans hL52
  obtain ⟨hY2, hYZ, hZ, hlogY, hrpos, hratio⟩ := core_scale_facts hx hκ hκL hT1 hL25
  set L := Real.log x
  set T := logLog x
  set s := logLogLog x
  set Y := proxyCutoff x
  set M := ⌊κ * x⌋₊
  have hx0 : 0 < x := by linarith
  have hL : 0 < L := Real.log_pos hx
  have hs0 : 0 ≤ s := Real.log_nonneg hT1
  have hsT : s ≤ T := by
    have := Real.log_le_sub_one_of_pos (show 0 < T by linarith)
    simp only [s, logLogLog]
    linarith
  have hlY : 0 < Real.log Y := by rw [hlogY]; positivity
  have hY0 : 0 < Y := by linarith
  set B := Real.exp (4 * T ^ 26)
  have hterm : ∀ w ∈ Icc 1 M,
      (if IsYRough Y (candidateStrip x (w + 1)) ∧ ¬ Squarefree (candidateStrip x (w + 1)) then
        (j : ℝ) ^ (2 * ArithmeticFunction.cardFactors (candidateStrip x (w + 1))) else 0) ≤
      if IsYRough Y (candidateStrip x (w + 1)) ∧ ¬ Squarefree (candidateStrip x (w + 1)) then
        B else 0 := by
    intro w hw
    split_ifs with h
    · have hn0 := stripPrimes_ne_zero (candidatePrimes x) (w + 1)
      have hsv : candidateStrip x (w + 1) ∣ w + 1 :=
        ⟨keepPrimes (candidatePrimes x) (w + 1),
          (stripPrimes_mul_keepPrimes _ (Nat.succ_ne_zero w)).symm⟩
      have hwM := (mem_Icc.1 hw).2
      have hnZ : candidateStrip x (w + 1) ≤ M + 1 :=
        (Nat.le_of_dvd (Nat.succ_pos w) hsv).trans (by omega)
      refine (pow_two_mul_cardFactors_le (by linarith) hj1 hn0 hnZ h.1).trans (exp_le_exp.2 ?_)
      have hlj : Real.log j ≤ T :=
        (Real.log_le_sub_one_of_pos (by exact_mod_cast hj1)).trans (by linarith)
      have hlj0 : 0 ≤ Real.log j := Real.log_nonneg (by exact_mod_cast hj1)
      calc 2 * Real.log j * (Real.log ((M + 1 : ℕ) : ℝ) / Real.log Y)
          ≤ 2 * T * (2 * T ^ 25) := by gcongr
        _ = 4 * T ^ 26 := by ring
    · exact le_rfl
  have hcount := card_filter_not_squarefree_le x M
  push_cast at hYZ hrpos hratio
  have hsum : ∑ p ∈ primesIoc Y ((M : ℝ) + 1), ((M : ℝ) + 1) / (p * p) ≤
      ((M : ℝ) + 1) / Y * (26 * (s + 1)) := by
    have hm := (abs_le.1 (hM Y _ hY2 hYZ)).2
    have h1 : Real.log (Real.log ((M : ℝ) + 1) / Real.log Y) ≤ Real.log 2 + 25 * s := by
      calc Real.log (Real.log ((M : ℝ) + 1) / Real.log Y) ≤ Real.log (2 * T ^ 25) :=
            Real.log_le_log hrpos hratio
        _ = Real.log 2 + 25 * s := by
            rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
            push_cast
            rfl
    have h2 : E / Real.log Y ≤ 1 := by
      rw [div_le_one hlY, hlogY]
      exact hEL
    have hp : ∀ p ∈ primesIoc Y ((M : ℝ) + 1),
        ((M : ℝ) + 1) / (p * p) ≤ ((M : ℝ) + 1) / Y * (1 / p) := by
      intro p hp
      obtain ⟨-, hYp, -⟩ := mem_primesIoc.1 hp
      have hp0 : (0 : ℝ) < p := hY0.trans hYp
      rw [div_mul_div_comm, mul_one]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right hYp.le hp0.le)
    calc ∑ p ∈ primesIoc Y ((M : ℝ) + 1), ((M : ℝ) + 1) / (p * p)
        ≤ ∑ p ∈ primesIoc Y ((M : ℝ) + 1), ((M : ℝ) + 1) / Y * (1 / p) := sum_le_sum hp
      _ = ((M : ℝ) + 1) / Y * ∑ p ∈ primesIoc Y ((M : ℝ) + 1), (1 : ℝ) / p := by rw [mul_sum]
      _ ≤ ((M : ℝ) + 1) / Y * (26 * (s + 1)) := by
          gcongr
          have := Real.log_two_lt_d9
          linarith
  have hgrow : L * (26 * (s + 1)) * B ≤ Y := by
    have hLT : Real.exp T = L := exp_log hL
    have h26 : 26 * (s + 1) ≤ Real.exp (52 * T) := by
      have := add_one_le_exp (52 * T)
      linarith
    have hT27 : T ^ 27 ≤ L / T ^ 25 := by
      rw [le_div_iff₀ (by positivity)]
      calc T ^ 27 * T ^ 25 = T ^ 52 := by ring
        _ ≤ L := hL52
    have hexp : T + 52 * T + 4 * T ^ 26 ≤ T ^ 27 := by
      have h1 : 64 * T ^ 26 ≤ T * T ^ 26 := by gcongr
      have h2 : T ≤ T ^ 26 := le_self_pow₀ hT1 (by norm_num)
      have h3 : T ^ 27 = T * T ^ 26 := by ring
      linarith
    calc L * (26 * (s + 1)) * B ≤ Real.exp T * Real.exp (52 * T) * B := by
          rw [hLT]
          gcongr
      _ = Real.exp (T + 52 * T + 4 * T ^ 26) := by rw [← exp_add, ← exp_add]
      _ ≤ Real.exp (L / T ^ 25) := exp_le_exp.2 (hexp.trans hT27)
      _ = Y := rfl
  have hB0 : 0 ≤ B := (exp_pos _).le
  calc _ ≤ ∑ w ∈ Icc 1 M,
        (if IsYRough Y (candidateStrip x (w + 1)) ∧ ¬ Squarefree (candidateStrip x (w + 1)) then
          B else 0) := sum_le_sum hterm
    _ = (((Icc 1 M).filter fun w => IsYRough Y (candidateStrip x (w + 1)) ∧
          ¬ Squarefree (candidateStrip x (w + 1))).card : ℝ) * B := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ ((M : ℝ) + 1) / Y * (26 * (s + 1)) * B := by
        gcongr
        exact hcount.trans hsum
    _ ≤ x * L / Y * (26 * (s + 1)) * B := by
        gcongr
        push_cast at hZ
        linarith
    _ = x * (L * (26 * (s + 1)) * B) / Y := by ring
    _ ≤ x * Y / Y := by gcongr
    _ = x := by field_simp
theorem eventually_sum_proxyCore_sq_le {c: ℝ} (hc: 0 < c) (Ch Cj κ: ℝ) (hκ: 1 < κ) :
    ∀ᶠ x : ℝ in atTop, ∀ j : ℕ, 2 ≤ j → j ≤ compositeCutoff Cj x →
      ∑ w ∈ Icc 1 ⌊κ * x⌋₊, proxyCore x (presieveExponent c Ch x) j (w + 1) ^ 2 ≤
        x * Real.log x ^ (15 : ℝ) := by
  obtain ⟨E, hE, hM⟩ := mertens_second
  filter_upwards [eventually_coreFactor_le_one hc Ch, eventually_candidateGroups,
    eventually_gt_atTop 1, eventually_le_log (κ + 1), eventually_le_logLog (64 + E),
    eventually_logLog_rpow_le 52 one_pos,
    eventually_mul_logLogLog_cube_le (52 * (|Cj| + 1) ^ 2)]
    with x hb hgroups hx hκL hT hL52 hcube j hj2 hjJ
  set L := Real.log x
  set T := logLog x
  set s := logLogLog x
  set γ := presieveExponent c Ch x
  have hT64 : 64 ≤ T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hL : 0 < L := Real.log_pos hx
  rw [rpow_one, show (52 : ℝ) = ((52 : ℕ) : ℝ) by norm_num, rpow_natCast] at hL52
  have hL25 : T ^ 25 ≤ L := (pow_le_pow_right₀ hT1 (by norm_num)).trans hL52
  have hEL : E ≤ L / T ^ 25 := by
    rw [le_div_iff₀ (by positivity)]
    calc E * T ^ 25 ≤ T * T ^ 25 := by gcongr; linarith
      _ = T ^ 26 := by ring
      _ ≤ T ^ 52 := pow_le_pow_right₀ hT1 (by norm_num)
      _ ≤ L := hL52
  have hγ0 : 0 ≤ γ := by
    simp only [γ, presieveExponent]
    positivity
  have hγ : 1 ≤ x ^ γ := one_le_rpow hx.le hγ0
  have hj1 : 1 ≤ j := by omega
  have hs0 : 0 ≤ s := Real.log_nonneg hT1
  have hjs : (j : ℝ) ≤ (|Cj| + 1) * (s + 1) := by
    have h1 : (j : ℝ) ≤ ⌈Cj * s⌉₊ := by exact_mod_cast hjJ
    have h2 : (⌈Cj * s⌉₊ : ℝ) ≤ max (Cj * s) 0 + 1 :=
      (Nat.cast_le.2 (Nat.ceil_mono (le_max_left _ 0))).trans
        (Nat.ceil_lt_add_one (le_max_right _ _)).le
    have h3 : max (Cj * s) 0 ≤ |Cj| * s :=
      max_le ((le_abs_self (Cj * s)).trans (by rw [abs_mul, abs_of_nonneg hs0]))
        (by positivity)
    nlinarith [abs_nonneg Cj]
  have hj52 : 52 * (j : ℝ) ^ 2 * (s + 1) ≤ T := by
    refine le_trans ?_ hcube
    have h1 : (j : ℝ) ^ 2 ≤ ((|Cj| + 1) * (s + 1)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hjs 2
    nlinarith
  have hjT : (j : ℝ) ≤ T := by
    have h1 : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    nlinarith
  have hpt : ∀ w ∈ Icc 1 ⌊κ * x⌋₊, proxyCore x γ j (w + 1) ^ 2 ≤
      (if IsYRough (proxyCutoff x) (candidateStrip x (w + 1)) then
        ((Nat.finMulAntidiag (j ^ 2) (candidateStrip x (w + 1))).card : ℝ) else 0) +
      (if IsYRough (proxyCutoff x) (candidateStrip x (w + 1)) ∧
          ¬ Squarefree (candidateStrip x (w + 1)) then
        (j : ℝ) ^ (2 * ArithmeticFunction.cardFactors (candidateStrip x (w + 1))) else 0) :=
    fun w _ => proxyCore_sq_le hj1 hγ (hb j hj1) (w + 1)
  have h1 := sum_first_le_at (j := j) hM hx hκ hκL hT1 hL25 hEL hgroups hj52
  have h2 := sum_second_le_at (j := j) hM hx hκ hκL hT64 hL52 hEL hj1 hjT
  have hL15 : L ^ (14 : ℝ) + 1 ≤ L ^ (15 : ℝ) := by
    have hL2 : 2 ≤ L := by
      have := Real.log_le_sub_one_of_pos hL
      simp only [T, logLog] at hT
      linarith
    have h14 : 1 ≤ L ^ (14 : ℝ) := one_le_rpow (by linarith) (by norm_num)
    rw [show (15 : ℝ) = 14 + 1 by norm_num, rpow_add hL, rpow_one]
    nlinarith
  calc ∑ w ∈ Icc 1 ⌊κ * x⌋₊, proxyCore x γ j (w + 1) ^ 2
      ≤ ∑ w ∈ Icc 1 ⌊κ * x⌋₊, ((if IsYRough (proxyCutoff x) (candidateStrip x (w + 1)) then
          ((Nat.finMulAntidiag (j ^ 2) (candidateStrip x (w + 1))).card : ℝ) else 0) +
        (if IsYRough (proxyCutoff x) (candidateStrip x (w + 1)) ∧
            ¬ Squarefree (candidateStrip x (w + 1)) then
          (j : ℝ) ^ (2 * ArithmeticFunction.cardFactors (candidateStrip x (w + 1))) else 0)) :=
        sum_le_sum hpt
    _ ≤ x * L ^ (14 : ℝ) + x := by
        rw [sum_add_distrib]
        exact add_le_add h1 h2
    _ ≤ x * L ^ (15 : ℝ) := by nlinarith
end
end Erdos408
end

section
namespace Erdos408
open Finset
noncomputable section
lemma prod_zpow_eq_zpow_sum {ι: Type*} (s: Finset ι) {q: ℝ} (hq: q ≠ 0) (f: ι → ℤ) :
    ∏ i ∈ s, q ^ f i = q ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [prod_insert ha, sum_insert ha, ih, zpow_add₀ hq]
lemma markedWeight_eq_prod {ι: Type*} (s: Finset ι) {q: ℝ} (hq: q ≠ 0)
    (G : ι → Finset ℕ) (n : ℕ) :
    markedWeight s q G n = ∏ i ∈ s, markedWeight {i} q G n := by
  simp only [markedWeight, sum_singleton, card_singleton, prod_singleton]
  rw [prod_mul_distrib, prod_zpow_eq_zpow_sum s hq]
  congr 2
  push_cast
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
lemma bandWeight_eq (q x a: ℝ) (n: ℕ) {ι: Type*} (i: ι) (G: ι → Finset ℕ)
    (hG : G i = band x a) : bandWeight q x a n = markedWeight {i} q G n := by
  simp [bandWeight, markedWeight, hG]
lemma prod_one_sub_eq_sum {ι: Type*} [DecidableEq ι] (s: Finset ι) (y: ι → ℝ) :
    ∏ i ∈ s, (1 - y i) = ∑ t ∈ s.powerset, (-1) ^ t.card * ∏ i ∈ t, y i := by
  have h := prod_add (fun i => -y i) (fun _ => (1 : ℝ)) s
  simp only [prod_const_one, mul_one, prod_neg] at h
  rw [← h]
  exact prod_congr rfl fun i _ => by ring
def successCoin (c₁: ℝ) (g: Finset ℕ) (w: ℕ): ℝ :=
  c₁ * markedWeight {g} (1 / 2) id w * markedWeight {g} (1 / 2) id (w + 1)
def ManySuccesses (c₂ x: ℝ) (P: Finset (Finset ℕ)): Prop :=
  c₂ * logLog x ≤ (P ∩ smallGroups x).card ∧ c₂ * logLog x ≤ (P ∩ bigGroups x).card
noncomputable instance (c₂ x : ℝ) : DecidablePred (ManySuccesses c₂ x) :=
  fun _ => Classical.dec _
def patternWeight (c₁ x: ℝ) (P: Finset (Finset ℕ)) (w: ℕ): ℝ :=
  (∏ g ∈ P, successCoin c₁ g w) * ∏ g ∈ candidateGroups x \ P, (1 - successCoin c₁ g w)
def successProb (c₁ c₂ x: ℝ) (w: ℕ): ℝ :=
  ∑ P ∈ (candidateGroups x).powerset with ManySuccesses c₂ x P, patternWeight c₁ x P w
def failureProb (c₁ c₂ x: ℝ) (w: ℕ): ℝ :=
  ∑ P ∈ (candidateGroups x).powerset with ¬ ManySuccesses c₂ x P, patternWeight c₁ x P w
lemma successProb_add_failureProb (c₁ c₂ x: ℝ) (w: ℕ) :
    successProb c₁ c₂ x w + failureProb c₁ c₂ x w = 1 := by
  rw [successProb, failureProb, sum_filter_add_sum_filter_not]
  have h := prod_add (fun g => successCoin c₁ g w) (fun g => 1 - successCoin c₁ g w)
    (candidateGroups x)
  simp only [add_sub_cancel, prod_const_one] at h
  exact h.symm
lemma patternWeight_nonneg {c₁ x: ℝ} {w: ℕ}
    (hs : ∀ g ∈ candidateGroups x, 0 ≤ successCoin c₁ g w ∧ successCoin c₁ g w ≤ 1)
    {P : Finset (Finset ℕ)} (hP : P ⊆ candidateGroups x) : 0 ≤ patternWeight c₁ x P w :=
  mul_nonneg (prod_nonneg fun g hg => (hs g (hP hg)).1)
    (prod_nonneg fun g hg => sub_nonneg.2 (hs g (mem_sdiff.1 hg).1).2)
lemma successProb_mem_Icc {c₁ c₂ x: ℝ} {w: ℕ}
    (hs : ∀ g ∈ candidateGroups x, 0 ≤ successCoin c₁ g w ∧ successCoin c₁ g w ≤ 1) :
    0 ≤ successProb c₁ c₂ x w ∧ successProb c₁ c₂ x w ≤ 1 := by
  have h₁ : 0 ≤ successProb c₁ c₂ x w :=
    sum_nonneg fun _ hP => patternWeight_nonneg hs (mem_powerset.1 (mem_filter.1 hP).1)
  have h₂ : 0 ≤ failureProb c₁ c₂ x w :=
    sum_nonneg fun _ hP => patternWeight_nonneg hs (mem_powerset.1 (mem_filter.1 hP).1)
  have := successProb_add_failureProb c₁ c₂ x w
  exact ⟨h₁, by linarith⟩
lemma failureProb_nonneg {c₁ c₂ x: ℝ} {w: ℕ}
    (hs : ∀ g ∈ candidateGroups x, 0 ≤ successCoin c₁ g w ∧ successCoin c₁ g w ≤ 1) :
    0 ≤ failureProb c₁ c₂ x w :=
  sum_nonneg fun _ hP => patternWeight_nonneg hs (mem_powerset.1 (mem_filter.1 hP).1)
lemma prod_successCoin (c₁: ℝ) (S: Finset (Finset ℕ)) (w: ℕ) :
    ∏ g ∈ S, successCoin c₁ g w =
      c₁ ^ S.card * markedWeight S (1 / 2) id w * markedWeight S (1 / 2) id (w + 1) := by
  rw [markedWeight_eq_prod S (by norm_num) id w, markedWeight_eq_prod S (by norm_num) id (w + 1),
    ← prod_const, ← prod_mul_distrib, ← prod_mul_distrib]
  rfl
lemma successProb_eq (c₁ c₂ x: ℝ) (w: ℕ) :
    successProb c₁ c₂ x w =
      ∑ P ∈ (candidateGroups x).powerset with ManySuccesses c₂ x P,
        ∑ Q ∈ (candidateGroups x \ P).powerset, (-1) ^ Q.card * c₁ ^ (P ∪ Q).card *
          (markedWeight (P ∪ Q) (1 / 2) id w * markedWeight (P ∪ Q) (1 / 2) id (w + 1)) := by
  refine sum_congr rfl fun P _ => ?_
  rw [patternWeight, prod_one_sub_eq_sum, mul_sum]
  refine sum_congr rfl fun Q hQ => ?_
  have hPQ : Disjoint P Q := disjoint_of_subset_right (mem_powerset.1 hQ) disjoint_sdiff
  rw [show ∀ a b c d : ℝ, a * b * (c * d) = a * (b * c * d) by intros; ring,
    ← prod_successCoin, prod_union hPQ]
  ring
def inertMonomial (q: ℝ) (K: ℕ) (x: ℝ) (S: Finset (ℕ × ℕ)) (n: ℕ): ℝ :=
  ∏ p ∈ S, bandWeight q x (inertExponent K x p.1 p.2) n
lemma inertPoly_eq_sum (q cw: ℝ) (K: ℕ) (CN x: ℝ) (n: ℕ) :
    inertPoly q cw K CN x n =
      ∑ U ∈ (range K).powerset, ∑ S ∈ (U ×ˢ range (inertPerCluster K CN x)).powerset,
        (-1) ^ (U.card + S.card) * cw ^ S.card * inertMonomial q K x S n := by
  rw [inertPoly, prod_one_sub_eq_sum]
  refine sum_congr rfl fun U _ => ?_
  rw [← prod_product' (f := fun c i => 1 - cw * bandWeight q x (inertExponent K x c i) n),
    prod_one_sub_eq_sum, mul_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [inertMonomial, prod_mul_distrib, prod_const, pow_add]
  ring
lemma inertMonomial_eq (q: ℝ) (hq: q ≠ 0) (K: ℕ) (x: ℝ) (S: Finset (ℕ × ℕ)) (n: ℕ) :
    inertMonomial q K x S n =
      markedWeight Finset.univ q (fun i : Fin S.card =>
        band x (inertExponent K x (S.equivFin.symm i).1.1 (S.equivFin.symm i).1.2)) n := by
  rw [markedWeight_eq_prod _ hq, inertMonomial, ← prod_coe_sort S]
  rw [← (S.equivFin.symm).prod_comp]
  exact prod_congr rfl fun i _ => bandWeight_eq q x _ n i _ rfl
end
end Erdos408
end

section
namespace Erdos408
open Finset Filter Real
lemma harmonicMass_dyadicGroup_le: ∃ Y₀: ℝ, ∀ y: ℝ, Y₀ ≤ y →
    harmonicMass (dyadicGroup y) ≤ 4 / 5 := by
  obtain ⟨E, hE, hM⟩ := mertens_second
  refine ⟨10 * (E + 1) + 4, fun y hy => ?_⟩
  have hy4 : 4 ≤ y := by linarith
  have hey : 2 ≤ Real.exp y - 1 := by
    have := add_one_le_exp y
    linarith
  have hlog1 : y - 1 ≤ Real.log (Real.exp y - 1) := by
    rw [← log_exp (y - 1)]
    refine log_le_log (exp_pos _) ?_
    rw [exp_sub]
    have he : 2 ≤ Real.exp 1 := by linarith [exp_one_gt_d9]
    rw [div_le_iff₀ (exp_pos 1)]
    nlinarith [exp_pos y]
  have hsub : dyadicGroup y ⊆ primesIoc (Real.exp y - 1) (Real.exp (2 * y)) := by
    intro q hq
    obtain ⟨hp, h1, h2⟩ := mem_dyadicGroup.1 hq
    exact mem_primesIoc.2 ⟨hp, by linarith, h2.le⟩
  have hS := sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ => (1 : ℝ) / q) hsub
    fun q _ _ => by positivity
  have hexp : Real.exp y - 1 ≤ Real.exp (2 * y) := by
    have := exp_le_exp.2 (show y ≤ 2 * y by linarith)
    linarith
  have hm := (abs_le.1 (hM (Real.exp y - 1) (Real.exp (2 * y)) hey hexp)).2
  rw [log_exp] at hm
  have hl0 : 0 < y - 1 := by linarith
  have hl : Real.log (2 * y / Real.log (Real.exp y - 1)) ≤ Real.log 2 + 1 / (y - 1) := by
    have h1 : 2 * y / Real.log (Real.exp y - 1) ≤ 2 * (1 + 1 / (y - 1)) := by
      rw [div_le_iff₀ (by linarith)]
      have : 2 * (1 + 1 / (y - 1)) * (y - 1) = 2 * y := by field_simp; ring
      nlinarith
    calc Real.log (2 * y / Real.log (Real.exp y - 1)) ≤ Real.log (2 * (1 + 1 / (y - 1))) :=
          log_le_log (div_pos (by linarith) (by linarith)) h1
      _ = Real.log 2 + Real.log (1 + 1 / (y - 1)) := log_mul (by norm_num) (by positivity)
      _ ≤ Real.log 2 + 1 / (y - 1) := by
          have := log_le_sub_one_of_pos (show 0 < 1 + 1 / (y - 1) by positivity)
          linarith
  have hE' : E / Real.log (Real.exp y - 1) ≤ E / (y - 1) :=
    div_le_div_of_nonneg_left hE hl0 hlog1
  have hsmall : 1 / (y - 1) + E / (y - 1) ≤ 1 / 10 := by
    rw [← add_div, div_le_iff₀ hl0]
    linarith
  have := log_two_lt_d9
  unfold harmonicMass
  linarith
lemma eventually_harmonicMass_le: ∀ᶠ x: ℝ in atTop,
    ∀ g ∈ candidateGroups x, harmonicMass g ≤ 4 / 5 := by
  obtain ⟨Y₀, hY₀⟩ := harmonicMass_dyadicGroup_le
  have hL : Tendsto (fun x : ℝ => Real.log x ^ (28 / 100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_log_atTop
  filter_upwards [hL.eventually_ge_atTop Y₀, eventually_le_log 1] with x hY hx g hg
  obtain ⟨y, rfl, h1, -⟩ := exists_scale_of_mem_candidateGroups hx hg
  exact hY₀ y (hY.trans h1)
lemma card_doublingGroups_ge {x: ℝ} (hx: 1 ≤ Real.log x) {a b: ℝ} (hab: a ≤ b)
    (hne : ∀ i : ℕ, 2 ^ (i + 1) * Real.log x ^ a ≤ Real.log x ^ b →
      (dyadicGroup (2 ^ i * Real.log x ^ a)).Nonempty) :
    (b - a) * logLog x / Real.log 2 - 1 ≤ ((doublingGroups x a b).card : ℝ) := by
  set z := Real.logb 2 (Real.log x ^ (b - a)) with hz
  have hL0 : 0 < Real.log x := by linarith
  have hlog : z = (b - a) * logLog x / Real.log 2 := by
    rw [hz, Real.logb, Real.log_rpow hL0, logLog]
  have hz0 : 0 ≤ z := Real.logb_nonneg (by norm_num) (Real.one_le_rpow hx (by linarith))
  have hfilt : (range ⌊z⌋₊).filter (fun i => 2 ^ (i + 1) * Real.log x ^ a ≤ Real.log x ^ b) =
      range ⌊z⌋₊ := by
    refine filter_true_of_mem fun i hi => ?_
    have hi' : ((i + 1 : ℕ) : ℝ) ≤ z := by
      have := mem_range.1 hi
      have h1 : ((i + 1 : ℕ) : ℝ) ≤ (⌊z⌋₊ : ℝ) := by exact_mod_cast this
      exact h1.trans (Nat.floor_le hz0)
    have h2 : (2 : ℝ) ^ (i + 1) ≤ Real.log x ^ (b - a) := by
      have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) hi'
      rw [Real.rpow_natCast, hz, Real.rpow_logb (by norm_num) (by norm_num)
        (Real.rpow_pos_of_pos hL0 _)] at this
      exact this
    have h3 : Real.log x ^ b = Real.log x ^ (b - a) * Real.log x ^ a := by
      rw [← Real.rpow_add hL0]
      ring_nf
    rw [h3]
    exact mul_le_mul_of_nonneg_right h2 (Real.rpow_pos_of_pos hL0 a).le
  have hinj : Set.InjOn (fun i : ℕ => dyadicGroup (2 ^ i * Real.log x ^ a))
      ((range ⌊z⌋₊).filter (fun i => 2 ^ (i + 1) * Real.log x ^ a ≤ Real.log x ^ b)) := by
    intro i hi i' hi' h
    by_contra hii'
    have hLa : 0 < Real.log x ^ a := Real.rpow_pos_of_pos hL0 a
    have key : ∀ i i' : ℕ, i < i' → 2 * (2 ^ i * Real.log x ^ a) ≤ 2 ^ i' * Real.log x ^ a := by
      intro i i' hlt
      rw [← mul_assoc, ← pow_succ']
      gcongr
      · norm_num
      · exact hlt
    have hdisj : Disjoint (dyadicGroup (2 ^ i * Real.log x ^ a))
        (dyadicGroup (2 ^ i' * Real.log x ^ a)) := by
      rcases lt_or_gt_of_ne hii' with hlt | hlt
      · exact disjoint_dyadicGroup (key i i' hlt)
      · exact (disjoint_dyadicGroup (key i' i hlt)).symm
    simp only at h
    rw [h, disjoint_self, bot_eq_empty] at hdisj
    have := hne i' (mem_filter.1 hi').2
    rw [hdisj] at this
    exact not_nonempty_empty this
  have hcard : (doublingGroups x a b).card = ⌊z⌋₊ := by
    rw [doublingGroups, card_image_of_injOn hinj, hfilt, card_range]
  rw [hcard, ← hlog]
  have := Nat.lt_floor_add_one z
  linarith
lemma eventually_card_families_ge: ∀ᶠ x: ℝ in atTop,
    logLog x / 15 ≤ ((smallGroups x).card : ℝ) ∧ logLog x / 15 ≤ ((bigGroups x).card : ℝ) := by
  obtain ⟨Y₀, hY₀⟩ := harmonicMass_dyadicGroup
  have hL : Tendsto (fun x : ℝ => Real.log x ^ (28 / 100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_log_atTop
  filter_upwards [hL.eventually_ge_atTop Y₀, eventually_le_log 1, eventually_le_logLog 200]
    with x hY hx hT
  have hL0 : 0 < Real.log x := by linarith
  have hne : ∀ a : ℝ, 28 / 100 ≤ a → ∀ i : ℕ, (dyadicGroup (2 ^ i * Real.log x ^ a)).Nonempty := by
    intro a ha i
    have h1 : Real.log x ^ (28 / 100 : ℝ) ≤ 2 ^ i * Real.log x ^ a := by
      have : Real.log x ^ (28 / 100 : ℝ) ≤ Real.log x ^ a := Real.rpow_le_rpow_of_exponent_le hx ha
      have h2 : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
      nlinarith [Real.rpow_pos_of_pos hL0 a]
    have hm := (hY₀ _ (hY.trans h1)).1
    rw [nonempty_iff_ne_empty]
    intro h
    rw [h, harmonicMass, sum_empty] at hm
    linarith
  have hlog2 := log_two_lt_d9
  have hlog2' := log_two_gt_d9
  have hT0 : 0 ≤ logLog x := by linarith
  constructor
  · have h := card_doublingGroups_ge hx (show (28 / 100 : ℝ) ≤ 35 / 100 by norm_num)
      fun i _ => hne _ (by norm_num) i
    refine le_trans ?_ h
    rw [le_sub_iff_add_le, le_div_iff₀ (by linarith)]
    nlinarith
  · have h := card_doublingGroups_ge hx (show (40 / 100 : ℝ) ≤ 45 / 100 by norm_num)
      fun i _ => hne _ (by norm_num) i
    refine le_trans ?_ h
    rw [le_sub_iff_add_le, le_div_iff₀ (by linarith)]
    nlinarith
end Erdos408
end

section
namespace Erdos408
open Finset Filter Real
noncomputable section
lemma natCast_mul_zpow_le {q: ℝ} (hq: 0 < q) (hq₁: q < 1) (n: ℕ) :
    (n : ℝ) * q ^ ((n : ℤ) - 1) ≤ 1 / (1 - q) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, zero_mul]
    exact (one_div_pos.2 (by linarith)).le
  have he : q ^ ((n : ℤ) - 1) = q ^ (n - 1) := by
    rw [show ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) by omega, zpow_natCast]
  rw [he]
  calc (n : ℝ) * q ^ (n - 1) = ∑ _k ∈ range n, q ^ (n - 1) := by simp
    _ ≤ ∑ k ∈ range n, q ^ k := sum_le_sum fun k hk =>
        pow_le_pow_of_le_one hq.le hq₁.le (by have := mem_range.1 hk; omega)
    _ = (1 - q ^ n) / (1 - q) := by
        rw [geom_sum_eq hq₁.ne, ← neg_div_neg_eq]
        ring_nf
    _ ≤ 1 / (1 - q) :=
        div_le_div_of_nonneg_right (by linarith [pow_pos hq n]) (by linarith)
lemma natCast_mul_half_zpow_le (n: ℕ): (n: ℝ) * (1 / 2: ℝ) ^ ((n: ℤ) - 1) ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have he : (1 / 2 : ℝ) ^ ((n : ℤ) - 1) = 1 / 2 ^ (n - 1) := by
    rw [show ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) by omega, zpow_natCast, one_div_pow]
  rw [he, mul_one_div, div_le_one (by positivity)]
  have : n ≤ 2 ^ (n - 1) := by
    have := Nat.lt_two_pow_self (n := n - 1)
    omega
  exact_mod_cast this
lemma markedWeight_singleton {ι: Type*} (i: ι) (q: ℝ) (G: ι → Finset ℕ) (n: ℕ) :
    markedWeight {i} q G n =
      (primeCount (G i) n : ℝ) * q ^ ((primeCount (G i) n : ℤ) - 1) / harmonicMass (G i) := by
  simp only [markedWeight, sum_singleton, card_singleton, prod_singleton, Nat.cast_one]
  ring
lemma markedWeight_half_mem {g: Finset ℕ} (hg: 1 / 2 ≤ harmonicMass g) (n: ℕ) :
    0 ≤ markedWeight {g} (1 / 2) id n ∧ markedWeight {g} (1 / 2) id n ≤ 2 := by
  rw [markedWeight_singleton]
  simp only [id]
  have hV : 0 < harmonicMass g := by linarith
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hV]
  have := natCast_mul_half_zpow_le (primeCount g n)
  linarith
lemma successCoin_mem {c₁: ℝ} (hc₁: 0 ≤ c₁) (hc₁' : c₁ ≤ 1 / 4) {g: Finset ℕ}
    (hg : 1 / 2 ≤ harmonicMass g) (w : ℕ) :
    0 ≤ successCoin c₁ g w ∧ successCoin c₁ g w ≤ 1 := by
  obtain ⟨h₁, h₂⟩ := markedWeight_half_mem hg w
  obtain ⟨h₃, h₄⟩ := markedWeight_half_mem hg (w + 1)
  refine ⟨by unfold successCoin; positivity, ?_⟩
  unfold successCoin
  calc c₁ * markedWeight {g} (1 / 2) id w * markedWeight {g} (1 / 2) id (w + 1)
      ≤ (1 / 4) * 2 * 2 := by gcongr
    _ = 1 := by norm_num
lemma inertPoly_mem {q cw: ℝ} (hq: 0 < q) (hq₁: q < 1) (hcw: 0 ≤ cw)
    (hcw₁ : cw ≤ (1 - q) ^ 2 / 3) {K : ℕ} {CN x : ℝ}
    (hband : ∀ c ∈ range K, ∀ i ∈ range (inertPerCluster K CN x),
      1 / 2 ≤ harmonicMass (band x (inertExponent K x c i))) (n : ℕ) :
    0 ≤ inertPoly q cw K CN x n ∧ inertPoly q cw K CN x n ≤ 1 := by
  have hf : ∀ c ∈ range K, ∀ i ∈ range (inertPerCluster K CN x),
      0 ≤ 1 - cw * bandWeight q x (inertExponent K x c i) n ∧
        1 - cw * bandWeight q x (inertExponent K x c i) n ≤ 1 := by
    intro c hc i hi
    have hV := hband c hc i hi
    rw [bandWeight, Finset.univ_unique, markedWeight_singleton]
    set V := harmonicMass (band x (inertExponent K x c i))
    set ω := primeCount (band x (inertExponent K x c i)) n
    have hV0 : 0 < V := by linarith
    have hw0 : 0 ≤ (ω : ℝ) * q ^ ((ω : ℤ) - 1) / V := by positivity
    have hw : (ω : ℝ) * q ^ ((ω : ℤ) - 1) / V ≤ 2 / (1 - q) := by
      rw [div_le_iff₀ hV0]
      have := natCast_mul_zpow_le hq hq₁ ω
      have h1 : 1 / (1 - q) ≤ 2 / (1 - q) * V := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith), one_div_mul_cancel (by linarith)]
        linarith
      linarith
    have h1q : 0 < 1 - q := by linarith
    have : cw * (2 / (1 - q)) ≤ 1 := by
      rw [mul_div_assoc', div_le_one h1q]
      nlinarith
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hw hcw]
    · nlinarith [mul_nonneg hcw hw0]
  have hc : ∀ c ∈ range K,
      0 ≤ 1 - ∏ i ∈ range (inertPerCluster K CN x),
        (1 - cw * bandWeight q x (inertExponent K x c i) n) ∧
      1 - ∏ i ∈ range (inertPerCluster K CN x),
        (1 - cw * bandWeight q x (inertExponent K x c i) n) ≤ 1 := by
    intro c hc
    have h0 := prod_nonneg fun i hi => (hf c hc i hi).1
    have h1 := prod_le_one₀ (fun i hi => (hf c hc i hi).1) fun i hi => (hf c hc i hi).2
    constructor <;> linarith
  exact ⟨prod_nonneg fun c hc' => (hc c hc').1,
    prod_le_one₀ (fun c hc' => (hc c hc').1) fun c hc' => (hc c hc').2⟩
lemma mem_slotTuples {x: ℝ} (hx: 1 ≤ x) {k: ℕ} {u v: Fin k → ℝ} {Q: Fin k → ℕ}
    (hQ : Q ∈ slotTuples x u v) : ∀ i, (Q i).Prime ∧ x ^ u i < Q i ∧ (Q i : ℝ) ≤ x ^ v i := by
  intro i
  have h := (Fintype.mem_piFinset.1 (mem_filter.1 hQ).1) i
  simp only [mem_filter, mem_Iic] at h
  exact ⟨h.2.1, h.2.2, (Nat.le_floor_iff (rpow_nonneg (by linarith) _)).1 h.1⟩
lemma abs_slotCount_sub_slotMean_le {x κ ε H: ℝ} (hx: 1 < x) (hκ: Real.log κ ≤ Real.log x)
    (hκ0 : 0 < κ) (hε : 0 < ε) (hH : ∑ p ∈ primesIoc (x ^ ε) x, (1 : ℝ) / p ≤ H) (hH1 : 1 ≤ H)
    {k : ℕ} (hk : k ≤ 2) {u v : Fin (k + 1) → ℝ} (hu : ∀ i, ε ≤ u i) (hv : ∑ i, v i ≤ 1)
    {B : (Fin k → ℕ) → ℝ} (hB : ∀ Q, 0 ≤ B Q ∧ B Q ≤ 1) {n : ℕ} (hn : 1 ≤ n)
    (hnx : (n : ℝ) ≤ κ * x) :
    |slotCount x u v B n - slotMean x u v B| ≤ (2 / ε + 1) ^ 3 + H ^ 3 := by
  have hx0 : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos hx
  have hn0 : n ≠ 0 := by omega
  set D := n.primeFactors.filter fun p : ℕ => x ^ ε < (p : ℝ)
  have hD : (D.card : ℝ) ≤ 2 / ε := by
    have hprod : ∏ p ∈ D, p ∣ n :=
      (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd n)
    have hle : ((x ^ ε) ^ D.card : ℝ) ≤ n := by
      calc ((x ^ ε) ^ D.card : ℝ) = ∏ _p ∈ D, x ^ ε := by rw [prod_const]
        _ ≤ ∏ p ∈ D, (p : ℝ) :=
            prod_le_prod₀ (fun _ _ => by positivity) fun p hp => (mem_filter.1 hp).2.le
        _ = ((∏ p ∈ D, p : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ n := by exact_mod_cast Nat.le_of_dvd (by omega) hprod
    have hlog := Real.log_le_log (by positivity) (hle.trans hnx)
    rw [Real.log_pow, Real.log_rpow hx0, Real.log_mul hκ0.ne' hx0.ne'] at hlog
    rw [le_div_iff₀ hε]
    nlinarith
  have hf0 : 0 ≤ slotCount x u v B n := sum_nonneg fun Q _ => (hB _).1
  have hf : slotCount x u v B n ≤ (2 / ε + 1) ^ 3 := by
    calc slotCount x u v B n
        ≤ ((slotTuples x u v).filter fun Q => ∏ i, Q i ∣ n).card := by
          rw [slotCount, card_eq_sum_ones, Nat.cast_sum]
          exact sum_le_sum fun Q _ => by simpa using (hB _).2
      _ ≤ ((Fintype.piFinset fun _ : Fin (k + 1) => D).card : ℝ) := by
          refine Nat.cast_le.2 (card_le_card fun Q hQ => ?_)
          obtain ⟨hQ, hdvd⟩ := mem_filter.1 hQ
          refine Fintype.mem_piFinset.2 fun i => mem_filter.2 ⟨?_, ?_⟩
          · exact Nat.mem_primeFactors.2 ⟨(mem_slotTuples hx.le hQ i).1,
              (dvd_prod_of_mem _ (mem_univ i)).trans hdvd, hn0⟩
          · exact lt_of_le_of_lt (rpow_le_rpow_of_exponent_le hx.le (hu i))
              (mem_slotTuples hx.le hQ i).2.1
      _ = (D.card : ℝ) ^ (k + 1) := by simp
      _ ≤ (2 / ε + 1) ^ (k + 1) := by gcongr; linarith
      _ ≤ (2 / ε + 1) ^ 3 := pow_le_pow_right₀ (by linarith [div_pos two_pos hε])
          (by omega)
  have hC0 : 0 ≤ slotMean x u v B :=
    sum_nonneg fun Q hQ => div_nonneg (hB _).1 (prod_nonneg fun i _ => Nat.cast_nonneg _)
  have hC : slotMean x u v B ≤ H ^ 3 := by
    calc slotMean x u v B
        ≤ ∑ Q ∈ slotTuples x u v, ∏ i, (1 : ℝ) / Q i := by
          refine sum_le_sum fun Q hQ => ?_
          rw [prod_div_distrib, prod_const_one]
          have : 0 < ∏ i, (Q i : ℝ) :=
            prod_pos fun i _ => by exact_mod_cast (mem_slotTuples hx.le hQ i).1.pos
          exact div_le_div_of_nonneg_right (hB _).2 this.le
      _ ≤ ∑ Q ∈ Fintype.piFinset fun _ : Fin (k + 1) => primesIoc (x ^ ε) x,
            ∏ i, (1 : ℝ) / Q i := by
          refine sum_le_sum_of_subset_of_nonneg (fun Q hQ => Fintype.mem_piFinset.2 fun i => ?_)
            fun Q _ _ => prod_nonneg fun i _ => by positivity
          obtain ⟨hp, hlo, hhi⟩ := mem_slotTuples hx.le hQ i
          have hvl : ∀ l, 0 ≤ v l := by
            intro l
            obtain ⟨-, hlo', hhi'⟩ := mem_slotTuples hx.le hQ l
            have := hlo'.trans_le hhi'
            have := (rpow_lt_rpow_left_iff hx).1 this
            linarith [hu l]
          have hvi : v i ≤ 1 := (single_le_sum (fun l _ => hvl l) (mem_univ i)).trans hv
          refine mem_primesIoc.2 ⟨hp, ?_, hhi.trans ?_⟩
          · exact lt_of_le_of_lt (rpow_le_rpow_of_exponent_le hx.le (hu i)) hlo
          · simpa using rpow_le_rpow_of_exponent_le hx.le hvi
      _ = (∑ p ∈ primesIoc (x ^ ε) x, (1 : ℝ) / p) ^ (k + 1) := by
          rw [← prod_univ_sum (t := fun _ => primesIoc (x ^ ε) x) (f := fun _ p => (1 : ℝ) / p),
            prod_const, card_univ, Fintype.card_fin]
      _ ≤ H ^ (k + 1) := by gcongr
      _ ≤ H ^ 3 := pow_le_pow_right₀ hH1 (by omega)
  rw [abs_le]
  constructor <;> nlinarith
end
lemma eventually_sum_primesIoc_le {c: ℝ} (hc: 0 < c): ∀ᶠ x: ℝ in atTop,
    ∑ p ∈ primesIoc (x ^ (c / logLog x ^ 20)) x, (1 : ℝ) / p ≤ logLog x := by
  obtain ⟨E, hE, hM⟩ := mertens_second
  filter_upwards [eventually_logLog_rpow_le 22 one_pos, eventually_le_logLog (max (1 / c) 1),
    eventually_le_logLog (4 * |Real.log c| + 4 * (E + 1) + c + 1),
    eventually_mul_logLogLog_le 20 (show (0 : ℝ) < 1 / 2 by norm_num), eventually_gt_atTop 1]
    with x hL hT hT' hs hx
  have hT1 : 1 ≤ logLog x := (le_max_right _ _).trans hT
  have hT0 : 0 < logLog x := by linarith
  have hx0 : 0 < x := by linarith
  have hLpos : 0 < Real.log x := Real.log_pos hx
  rw [rpow_one, show (22 : ℝ) = ((22 : ℕ) : ℝ) by norm_num, rpow_natCast] at hL
  set T := logLog x
  set ε := c / T ^ 20
  have hT20 : 0 < T ^ 20 := by positivity
  have hε : 0 < ε := div_pos hc hT20
  have hεL : T ≤ ε * Real.log x := by
    have hcT : 1 / c ≤ T := (le_max_left _ _).trans hT
    rw [div_le_iff₀ hc] at hcT
    rw [show ε * Real.log x = c * Real.log x / T ^ 20 by ring, le_div_iff₀ hT20]
    calc T * T ^ 20 = T ^ 20 * T * 1 := by ring
      _ ≤ T ^ 20 * T * (T * c) := by gcongr
      _ = c * T ^ 22 := by ring
      _ ≤ c * Real.log x := by gcongr
  have hεx : Real.log (x ^ ε) = ε * Real.log x := Real.log_rpow hx0 ε
  have h2 : 2 ≤ x ^ ε := by
    rw [← exp_log (rpow_pos_of_pos hx0 ε), hεx]
    have := add_one_le_exp (ε * Real.log x)
    linarith
  have hε1 : ε ≤ 1 := by
    rw [div_le_one hT20]
    have := le_self_pow₀ hT1 (show (20 : ℕ) ≠ 0 by norm_num)
    have := abs_nonneg (Real.log c)
    linarith
  have hxε : x ^ ε ≤ x := by
    simpa using rpow_le_rpow_of_exponent_le hx.le hε1
  have hm := (abs_le.1 (hM _ _ h2 hxε)).2
  rw [hεx, show Real.log x / (ε * Real.log x) = 1 / ε by field_simp] at hm
  have hlog : Real.log (1 / ε) = 20 * logLogLog x - Real.log c := by
    rw [one_div, Real.log_inv, Real.log_div hc.ne' hT20.ne', Real.log_pow, logLogLog]
    push_cast
    ring
  have hEL : E / (ε * Real.log x) ≤ (E + 1) / T :=
    div_le_div₀ (by linarith) (by linarith) hT0 hεL
  have hET : (E + 1) / T ≤ T / 4 := by
    rw [div_le_iff₀ hT0]
    have := abs_nonneg (Real.log c)
    nlinarith
  have hlc : -Real.log c ≤ T / 4 := by
    have h1 := neg_abs_le (Real.log c)
    have h2 : 0 ≤ E := hE
    linarith
  rw [hlog] at hm
  linarith
end Erdos408
end

section
namespace Erdos408
open Finset Real
noncomputable section
def chernoffTheta: ℝ := 1 - Real.exp (-1)
lemma chernoffTheta_pos: 0 < chernoffTheta := by
  rw [chernoffTheta, sub_pos]
  linarith [Real.exp_neg_one_lt_d9]
lemma chernoffTheta_le_one: chernoffTheta ≤ 1 := by
  rw [chernoffTheta]
  linarith [exp_pos (-1)]
lemma sum_patternWeight_mul_exp_eq (c₁ x: ℝ) (w: ℕ) {F: Finset (Finset ℕ)}
    (hF : F ⊆ candidateGroups x) :
    ∑ P ∈ (candidateGroups x).powerset,
        patternWeight c₁ x P w * Real.exp (-((P ∩ F).card : ℝ)) =
      ∏ g ∈ F, (1 - chernoffTheta * successCoin c₁ g w) := by
  have hε : ∀ P : Finset (Finset ℕ), Real.exp (-((P ∩ F).card : ℝ)) =
      ∏ g ∈ P, (if g ∈ F then Real.exp (-1) else 1) := by
    intro P
    rw [prod_ite_mem, prod_const, ← Real.exp_nat_mul]
    ring_nf
  have h := prod_add (fun g => successCoin c₁ g w * (if g ∈ F then Real.exp (-1) else 1))
    (fun g => 1 - successCoin c₁ g w) (candidateGroups x)
  have hl : ∏ g ∈ candidateGroups x,
      (successCoin c₁ g w * (if g ∈ F then Real.exp (-1) else 1) + (1 - successCoin c₁ g w)) =
      ∏ g ∈ candidateGroups x, (if g ∈ F then 1 - chernoffTheta * successCoin c₁ g w else 1) :=
    prod_congr rfl fun g _ => by
      unfold chernoffTheta
      split_ifs <;> ring
  rw [hl, prod_ite_mem, inter_eq_right.2 hF] at h
  rw [h]
  refine sum_congr rfl fun P _ => ?_
  rw [patternWeight, hε, prod_mul_distrib]
  ring
theorem failureProb_le_exp_mul {c₁ c₂ x: ℝ} {w: ℕ}
    (hs : ∀ g ∈ candidateGroups x, 0 ≤ successCoin c₁ g w ∧ successCoin c₁ g w ≤ 1) :
    failureProb c₁ c₂ x w ≤ Real.exp (c₂ * logLog x) *
      (∏ g ∈ smallGroups x, (1 - chernoffTheta * successCoin c₁ g w) +
        ∏ g ∈ bigGroups x, (1 - chernoffTheta * successCoin c₁ g w)) := by
  set τ := c₂ * logLog x
  have hpw : ∀ P ∈ (candidateGroups x).powerset, 0 ≤ patternWeight c₁ x P w :=
    fun P hP => patternWeight_nonneg hs (mem_powerset.1 hP)
  have hpt : ∀ P : Finset (Finset ℕ), ¬ ManySuccesses c₂ x P →
      1 ≤ Real.exp (τ - ((P ∩ smallGroups x).card : ℝ)) +
        Real.exp (τ - ((P ∩ bigGroups x).card : ℝ)) := by
    intro P hP
    rw [ManySuccesses, not_and_or] at hP
    rcases hP with h | h <;> push Not at h
    · have := one_le_exp (show 0 ≤ τ - ((P ∩ smallGroups x).card : ℝ) by linarith)
      linarith [exp_pos (τ - ((P ∩ bigGroups x).card : ℝ))]
    · have := one_le_exp (show 0 ≤ τ - ((P ∩ bigGroups x).card : ℝ) by linarith)
      linarith [exp_pos (τ - ((P ∩ smallGroups x).card : ℝ))]
  calc failureProb c₁ c₂ x w
      ≤ ∑ P ∈ (candidateGroups x).powerset with ¬ ManySuccesses c₂ x P, patternWeight c₁ x P w *
          (Real.exp (τ - ((P ∩ smallGroups x).card : ℝ)) +
            Real.exp (τ - ((P ∩ bigGroups x).card : ℝ))) :=
        sum_le_sum fun P hP => le_mul_of_one_le_right (hpw P (mem_filter.1 hP).1)
          (hpt P (mem_filter.1 hP).2)
    _ ≤ ∑ P ∈ (candidateGroups x).powerset, patternWeight c₁ x P w *
          (Real.exp (τ - ((P ∩ smallGroups x).card : ℝ)) +
            Real.exp (τ - ((P ∩ bigGroups x).card : ℝ))) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun P hP _ =>
          mul_nonneg (hpw P hP) (by positivity)
    _ = Real.exp τ * (∑ P ∈ (candidateGroups x).powerset,
            patternWeight c₁ x P w * Real.exp (-((P ∩ smallGroups x).card : ℝ)) +
          ∑ P ∈ (candidateGroups x).powerset,
            patternWeight c₁ x P w * Real.exp (-((P ∩ bigGroups x).card : ℝ))) := by
        rw [mul_add, mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun P _ => ?_
        rw [sub_eq_add_neg, sub_eq_add_neg, exp_add, exp_add]
        ring
    _ = _ := by
        rw [sum_patternWeight_mul_exp_eq c₁ x w subset_union_left,
          sum_patternWeight_mul_exp_eq c₁ x w subset_union_right]
def ell (n: ℕ): ℝ := n - (n.choose 2: ℝ)
lemma ell_le_one (n: ℕ): ell n ≤ 1 := by
  unfold ell
  rcases Nat.lt_or_ge n 3 with h | h
  · interval_cases n <;> norm_num [Nat.choose]
  · rw [Nat.choose_two_right]
    have h2 : (n : ℝ) * (n - 1) / 2 ≤ ((n * (n - 1) / 2 : ℕ) : ℝ) + 1 := by
      have := Nat.div_add_mod (n * (n - 1)) 2
      have hm := Nat.mod_lt (n * (n - 1)) (show 0 < 2 by norm_num)
      have : ((n * (n - 1) : ℕ) : ℝ) = 2 * ((n * (n - 1) / 2 : ℕ) : ℝ) +
          ((n * (n - 1) % 2 : ℕ) : ℝ) := by exact_mod_cast this.symm
      have hm' : ((n * (n - 1) % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega)
      rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one] at this
      linarith
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast h
    nlinarith
lemma ell_le_natCast_mul_zpow (n: ℕ): ell n ≤ (n: ℝ) * (1 / 2: ℝ) ^ ((n: ℤ) - 1) := by
  unfold ell
  rcases Nat.lt_or_ge n 3 with h | h
  · interval_cases n <;> norm_num [Nat.choose]
  · have h0 : 0 ≤ (n : ℝ) * (1 / 2 : ℝ) ^ ((n : ℤ) - 1) := by positivity
    have : (n : ℝ) ≤ (n.choose 2 : ℝ) := by
      rw [Nat.choose_two_right]
      have : n ≤ n * (n - 1) / 2 := by
        rw [Nat.le_div_iff_mul_le (by norm_num)]
        have : 2 ≤ n - 1 := by omega
        exact Nat.mul_le_mul_left n this
      exact_mod_cast this
    linarith
lemma ell_div_le_markedWeight {g: Finset ℕ} (hg: 0 < harmonicMass g) (n: ℕ) :
    ell (primeCount g n) / harmonicMass g ≤ markedWeight {g} (1 / 2) id n := by
  rw [markedWeight_singleton]
  exact div_le_div_of_nonneg_right (ell_le_natCast_mul_zpow _) hg.le
lemma one_sub_mul_successCoin_le {c₁: ℝ} (hc₁: 0 ≤ c₁) {g: Finset ℕ}
    (hg : 0 < harmonicMass g) (w : ℕ) :
    1 - chernoffTheta * successCoin c₁ g w ≤
      1 - chernoffTheta * c₁ * markedWeight {g} (1 / 2) id (w + 1) / harmonicMass g *
        ell (primeCount g w) := by
  have hmw : 0 ≤ markedWeight {g} (1 / 2) id (w + 1) := by
    rw [markedWeight_singleton]
    exact div_nonneg (by positivity) hg.le
  have h := ell_div_le_markedWeight hg w
  have hθ := chernoffTheta_pos.le
  unfold successCoin
  have : chernoffTheta * c₁ * markedWeight {g} (1 / 2) id (w + 1) / harmonicMass g *
      ell (primeCount g w) = chernoffTheta * c₁ * markedWeight {g} (1 / 2) id (w + 1) *
        (ell (primeCount g w) / harmonicMass g) := by ring
  rw [this]
  have := mul_le_mul_of_nonneg_left h (by positivity :
    0 ≤ chernoffTheta * c₁ * markedWeight {g} (1 / 2) id (w + 1))
  nlinarith
def lowSubsets (g: Finset ℕ): Finset (Finset ℕ) :=
  g.powerset.filter (·.card ≤ 2)
def lowCoeff (α: ℝ) (k: ℕ): ℝ :=
  if k = 0 then 1 else if k = 1 then -α else α
private lemma sum_range_choose_mul_eq (n: ℕ) (f: ℕ → ℝ) (hf: ∀ m, 2 < m → f m = 0) :
    ∑ m ∈ range (n + 1), (n.choose m : ℝ) * f m = f 0 + n * f 1 + (n.choose 2 : ℝ) * f 2 := by
  have h1 : ∑ m ∈ range (n + 1), (n.choose m : ℝ) * f m =
      ∑ m ∈ range (n + 3), (n.choose m : ℝ) * f m := by
    refine sum_subset (range_subset_range.2 (by omega)) fun m hm hm' => ?_
    rw [mem_range] at hm'
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
  have h2 : ∑ m ∈ range 3, (n.choose m : ℝ) * f m =
      ∑ m ∈ range (n + 3), (n.choose m : ℝ) * f m := by
    refine sum_subset (range_subset_range.2 (by omega)) fun m hm hm' => ?_
    rw [mem_range] at hm'
    rw [hf m (by omega), mul_zero]
  rw [h1, ← h2]
  simp [sum_range_succ]
lemma sum_lowSubsets_eq (g: Finset ℕ) (α: ℝ) (w: ℕ) :
    ∑ K ∈ lowSubsets g, lowCoeff α K.card * (if ∀ p ∈ K, p ∣ w then 1 else 0) =
      1 - α * ell (primeCount g w) := by
  set s := g.filter (· ∣ w)
  have hfilt : (lowSubsets g).filter (fun K => ∀ p ∈ K, p ∣ w) =
      s.powerset.filter (·.card ≤ 2) := by
    ext K
    simp only [lowSubsets, mem_filter, mem_powerset, s, subset_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨fun p hp => ⟨h1 hp, h3 p hp⟩, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨fun p hp => (h1 hp).1, h2⟩, fun p hp => (h1 hp).2⟩
  have : ∑ K ∈ lowSubsets g, lowCoeff α K.card * (if ∀ p ∈ K, p ∣ w then 1 else 0) =
      ∑ K ∈ (lowSubsets g).filter (fun K => ∀ p ∈ K, p ∣ w), lowCoeff α K.card := by
    rw [sum_filter]
    exact sum_congr rfl fun K _ => by split_ifs <;> ring
  rw [this, hfilt, sum_filter,
    sum_powerset_apply_card (fun m => if m ≤ 2 then lowCoeff α m else 0)]
  simp only [nsmul_eq_mul]
  rw [sum_range_choose_mul_eq _ _ fun m hm => by simp [show ¬ m ≤ 2 by omega]]
  simp only [lowCoeff, ell, primeCount, s]
  norm_num
  ring
theorem prod_one_sub_mul_ell_eq (F: Finset (Finset ℕ)) (α: Finset ℕ → ℝ) (w: ℕ) :
    ∏ g ∈ F, (1 - α g * ell (primeCount g w)) =
      ∑ κ ∈ Fintype.piFinset (fun g : F => lowSubsets g.1),
        (∏ g, lowCoeff (α g.1) (κ g).card) *
          (if ∀ p ∈ (Finset.univ : Finset F).biUnion κ, p ∣ w then 1 else 0) := by
  rw [← prod_coe_sort F]
  simp_rw [← sum_lowSubsets_eq]
  rw [prod_univ_sum]
  refine sum_congr rfl fun κ _ => ?_
  rw [prod_mul_distrib]
  congr 1
  rw [prod_ite_zero, prod_const_one]
  congr 1
  apply propext
  simp only [mem_biUnion, mem_univ, true_and, forall_exists_index]
  exact ⟨fun h p g hp => h g trivial p hp, fun h g _ p hp => h p g hp⟩
end
end Erdos408
end

section
namespace Erdos408
open Finset
variable {α: Type*} [DecidableEq α]
private lemma sum_range_choose_ite_eq (n R: ℕ) :
    ∑ m ∈ range (n + 1), (n.choose m : ℝ) * (if m ≤ R then (-1 : ℝ) ^ m else 0) =
      ∑ m ∈ range (R + 1), (-1 : ℝ) ^ m * n.choose m := by
  have h1 : ∑ m ∈ range (n + 1), (n.choose m : ℝ) * (if m ≤ R then (-1 : ℝ) ^ m else 0) =
      ∑ m ∈ range (n + R + 2), (n.choose m : ℝ) * (if m ≤ R then (-1 : ℝ) ^ m else 0) := by
    refine sum_subset (range_subset_range.2 (by omega)) fun m hm hm' => ?_
    rw [mem_range] at hm hm'
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
  have h2 : ∑ m ∈ range (R + 1), (-1 : ℝ) ^ m * n.choose m =
      ∑ m ∈ range (n + R + 2), (n.choose m : ℝ) * (if m ≤ R then (-1 : ℝ) ^ m else 0) := by
    refine (sum_congr rfl fun m hm => ?_).trans
      (sum_subset (range_subset_range.2 (by omega)) fun m hm hm' => ?_)
    · rw [mem_range] at hm
      rw [ite_eq_left (by omega)]
      ring
    · rw [mem_range] at hm'
      rw [ite_eq_right (by omega), mul_zero]
  rw [h1, h2]
lemma abs_ite_sub_sum_powerset_le (s: Finset α) (R: ℕ) :
    |(if s = ∅ then (1 : ℝ) else 0) - ∑ u ∈ s.powerset with u.card ≤ R, (-1 : ℝ) ^ u.card| ≤
      (s.powersetCard (R + 1)).card := by
  rw [sum_filter, sum_powerset_apply_card (fun m => if m ≤ R then (-1 : ℝ) ^ m else 0)]
  simp only [nsmul_eq_mul]
  rw [sum_range_choose_ite_eq, card_powersetCard]
  rcases Nat.eq_zero_or_pos s.card with h | h
  · rw [card_eq_zero.1 h, ite_eq_left rfl, card_empty, sum_range_succ']
    simp [Nat.choose_zero_succ]
  · obtain ⟨n, hn⟩ : ∃ n, s.card = n + 1 := ⟨s.card - 1, by omega⟩
    rw [ite_eq_right (by rw [← card_eq_zero]; omega), hn]
    have h := Int.alternating_sum_range_choose_eq_choose (n := n) (m := R)
    have h' : ∑ m ∈ range (R + 1), (-1 : ℝ) ^ m * ((n + 1).choose m : ℝ) =
        (-1 : ℝ) ^ R * n.choose R := by exact_mod_cast h
    rw [h', zero_sub, abs_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      Nat.abs_cast, Nat.choose_succ_succ]
    push_cast
    linarith [(Nat.cast_nonneg (n.choose (R + 1)) : (0 : ℝ) ≤ _)]
lemma sum_powerset_prod_mul_ite_subset (S u: Finset α) (hu: u ⊆ S) (x: α → ℝ) :
    ∑ T ∈ S.powerset, (∏ i ∈ T, x i) * (∏ i ∈ S \ T, (1 - x i)) * (if u ⊆ T then 1 else 0) =
      ∏ i ∈ u, x i := by
  have h := prod_add (fun i => x i) (fun i => (1 - x i) * (if i ∈ u then 0 else 1)) S
  have hl : ∏ i ∈ S, (x i + (1 - x i) * (if i ∈ u then 0 else 1)) =
      ∏ i ∈ S, (if i ∈ u then x i else 1) :=
    prod_congr rfl fun i _ => by split_ifs <;> ring
  rw [hl, prod_ite_mem, inter_eq_right.2 hu] at h
  rw [h]
  refine sum_congr rfl fun T hT => ?_
  rw [prod_mul_distrib, mul_assoc]
  congr 2
  rw [show (∏ i ∈ S \ T, if i ∈ u then (0 : ℝ) else 1) =
      ∏ i ∈ S \ T, if i ∉ u then (1 : ℝ) else 0 from prod_congr rfl fun i _ => by
        split_ifs <;> simp_all, prod_ite_zero, prod_const_one]
  congr 1
  apply propext
  constructor
  · intro h' i hi hiu
    exact (mem_sdiff.1 hi).2 (h' hiu)
  · intro h' i hi
    by_contra hiT
    exact h' i (mem_sdiff.2 ⟨hu hi, hiT⟩) hi
lemma abs_prod_one_sub_sub_sum_le (S: Finset α) (R: ℕ) (x: α → ℝ)
    (hx : ∀ i ∈ S, 0 ≤ x i ∧ x i ≤ 1) :
    |∏ i ∈ S, (1 - x i) - ∑ u ∈ S.powerset with u.card ≤ R, (-1 : ℝ) ^ u.card * ∏ i ∈ u, x i| ≤
      ∑ u ∈ S.powersetCard (R + 1), ∏ i ∈ u, x i := by
  set w : Finset α → ℝ := fun T => (∏ i ∈ T, x i) * ∏ i ∈ S \ T, (1 - x i) with hw
  have hw0 : ∀ T ∈ S.powerset, 0 ≤ w T := fun T hT =>
    mul_nonneg (prod_nonneg fun i hi => (hx i (mem_powerset.1 hT hi)).1)
      (prod_nonneg fun i hi => sub_nonneg.2 (hx i (mem_sdiff.1 hi).1).2)
  have hav : ∀ u ∈ S.powerset, ∏ i ∈ u, x i =
      ∑ T ∈ S.powerset, w T * (if u ⊆ T then 1 else 0) := fun u hu =>
    (sum_powerset_prod_mul_ite_subset S u (mem_powerset.1 hu) x).symm
  have h1 : ∏ i ∈ S, (1 - x i) = ∑ T ∈ S.powerset, w T * (if T = ∅ then 1 else 0) := by
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_powerset, empty_subset, ite_true, hw,
      prod_empty, one_mul, sdiff_empty]
  have hswap : ∀ (P : Finset α → Prop) [DecidablePred P] (f : Finset α → ℝ),
      ∑ u ∈ S.powerset with P u, f u * ∏ i ∈ u, x i =
        ∑ T ∈ S.powerset, w T * ∑ u ∈ T.powerset with P u, f u := by
    intro P _ f
    calc ∑ u ∈ S.powerset with P u, f u * ∏ i ∈ u, x i
        = ∑ u ∈ S.powerset with P u, ∑ T ∈ S.powerset,
            f u * (w T * (if u ⊆ T then 1 else 0)) :=
          sum_congr rfl fun u hu => by rw [hav u (mem_filter.1 hu).1, mul_sum]
      _ = ∑ T ∈ S.powerset, ∑ u ∈ S.powerset with P u,
            f u * (w T * (if u ⊆ T then 1 else 0)) := sum_comm
      _ = _ := sum_congr rfl fun T hT => by
          have hTS := mem_powerset.1 hT
          have hfilt : (S.powerset.filter P).filter (· ⊆ T) = T.powerset.filter P := by
            ext u
            simp only [mem_filter, mem_powerset]
            exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans hTS, h.2⟩, h.1⟩⟩
          rw [← hfilt, Finset.sum_filter (fun u : Finset α => u ⊆ T), mul_sum]
          refine sum_congr rfl fun u _ => ?_
          split_ifs <;> ring
  have h2 := hswap (fun u => u.card ≤ R) fun u => (-1 : ℝ) ^ u.card
  have h3 := hswap (fun u => u.card = R + 1) fun _ => (1 : ℝ)
  simp only [one_mul, sum_const] at h3
  rw [powersetCard_eq_filter, h3, h1, h2, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun T hT => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (hw0 T hT), nsmul_eq_mul, mul_one]
  refine mul_le_mul_of_nonneg_left ?_ (hw0 T hT)
  have := abs_ite_sub_sum_powerset_le T R
  rwa [powersetCard_eq_filter] at this
omit [DecidableEq α] in
lemma sum_powersetCard_prod_le (S: Finset α) (k: ℕ) {x: α → ℝ} (hx: ∀ i ∈ S, 0 ≤ x i)
    {z : ℝ} (hz : 0 < z) :
    ∑ u ∈ S.powersetCard k, ∏ i ∈ u, x i ≤ (∏ i ∈ S, (1 + z * x i)) / z ^ k := by
  rw [le_div_iff₀ (pow_pos hz k), prod_one_add, sum_mul]
  calc ∑ u ∈ S.powersetCard k, (∏ i ∈ u, x i) * z ^ k
      = ∑ u ∈ S.powersetCard k, ∏ i ∈ u, z * x i := by
        refine sum_congr rfl fun u hu => ?_
        rw [prod_mul_distrib, prod_const, (mem_powersetCard.1 hu).2, mul_comm]
    _ ≤ ∑ u ∈ S.powerset, ∏ i ∈ u, z * x i :=
        sum_le_sum_of_subset_of_nonneg (fun u hu => mem_powerset.2 (mem_powersetCard.1 hu).1)
          fun u hu _ =>
          prod_nonneg fun i hi => mul_nonneg hz.le (hx i (mem_powerset.1 hu hi))
lemma sum_powersetCard_two_prod_le (S: Finset α) {x: α → ℝ} (hx: ∀ i ∈ S, 0 ≤ x i) :
    ∑ u ∈ S.powersetCard 2, ∏ i ∈ u, x i ≤ (∑ i ∈ S, x i) ^ 2 / 2 := by
  induction S using Finset.induction_on with
  | empty =>
    rw [powersetCard_eq_empty.2 (by simp)]
    simp
  | insert a S ha ih =>
    have hxS : ∀ i ∈ S, 0 ≤ x i := fun i hi => hx i (mem_insert_of_mem hi)
    have hxa : 0 ≤ x a := hx a (mem_insert_self a S)
    have hS0 : 0 ≤ ∑ i ∈ S, x i := sum_nonneg hxS
    rw [powersetCard_succ_insert ha, sum_insert ha]
    have hu := sum_union_inter (s₁ := S.powersetCard 2)
      (s₂ := (S.powersetCard 1).image (insert a)) (f := fun u => ∏ i ∈ u, x i)
    have hnn : ∀ u ∈ (insert a S).powerset, 0 ≤ ∏ i ∈ u, x i := fun u hu =>
      prod_nonneg fun i hi => hx i (mem_powerset.1 hu hi)
    have hinter : 0 ≤ ∑ u ∈ S.powersetCard 2 ∩ (S.powersetCard 1).image (insert a),
        ∏ i ∈ u, x i := sum_nonneg fun u hu => by
      obtain ⟨-, hu⟩ := mem_inter.1 hu
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hu
      exact hnn _ (mem_powerset.2 (insert_subset_insert a
        (mem_powersetCard.1 hv).1))
    have himg : ∑ u ∈ (S.powersetCard 1).image (insert a), ∏ i ∈ u, x i ≤
        x a * ∑ i ∈ S, x i := by
      refine (sum_image_le_of_nonneg fun u hu => ?_).trans (le_of_eq ?_)
      · obtain ⟨v, hv, rfl⟩ := mem_image.1 hu
        exact hnn _ (mem_powerset.2 (insert_subset_insert a
          (mem_powersetCard.1 hv).1))
      · rw [powersetCard_one, sum_map, mul_sum]
        refine sum_congr rfl fun i hi => ?_
        simp only [Function.Embedding.coeFn_mk]
        rw [prod_insert fun h => ha (by rwa [← mem_singleton.1 h] at hi), prod_singleton]
    nlinarith [ih hxS]
lemma card_filter_powerset_card_le (S: Finset α) (m: ℕ) :
    (S.powerset.filter (·.card ≤ m)).card ≤ (S.card + 1) ^ m := by
  have hsub : S.powerset.filter (·.card ≤ m) ⊆ (range (m + 1)).biUnion (S.powersetCard ·) := by
    intro u hu
    obtain ⟨hu, hm⟩ := mem_filter.1 hu
    exact mem_biUnion.2 ⟨u.card, mem_range.2 (by omega),
      mem_powersetCard.2 ⟨mem_powerset.1 hu, rfl⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  rw [add_pow]
  refine sum_le_sum fun k hk => ?_
  rw [card_powersetCard, one_pow, mul_one]
  have h1 : 1 ≤ m.choose k := Nat.choose_pos (by have := mem_range.1 hk; omega)
  calc S.card.choose k ≤ S.card ^ k := Nat.choose_le_pow _ _
    _ ≤ S.card ^ k * m.choose k := Nat.le_mul_of_pos_right _ h1
end Erdos408
end

section
namespace Erdos408
open Finset
lemma exists_forall_modEq_iff (V: Finset ℕ) (hV: ∀ p ∈ V, p.Prime) (a: ℕ → ℕ) :
    ∃ k : ℕ, ∀ e : ℕ, (∀ p ∈ V, e ≡ a p [MOD p]) ↔ e ≡ k [MOD ∏ p ∈ V, p] := by
  induction V using Finset.induction_on with
  | empty => exact ⟨0, fun e => by simp [Nat.modEq_one]⟩
  | insert q V hq ih =>
    obtain ⟨k, hk⟩ := ih fun p hp => hV p (mem_insert_of_mem hp)
    have hqp := hV q (mem_insert_self q V)
    have hco : q.Coprime (∏ p ∈ V, p) := Nat.Coprime.prod_right fun p hp =>
      (Nat.coprime_primes hqp (hV p (mem_insert_of_mem hp))).2 fun h => hq (h ▸ hp)
    obtain ⟨k', hk'q, hk'M⟩ := Nat.chineseRemainder hco (a q) k
    refine ⟨k', fun e => ?_⟩
    rw [prod_insert hq, ← Nat.modEq_and_modEq_iff_modEq_mul hco, forall_mem_insert, hk]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1.trans hk'q.symm, h2.trans hk'M.symm⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1.trans hk'q, h2.trans hk'M⟩
lemma abs_card_filter_modEq_sub_le {M: ℕ} (hM: 0 < M) {A t: ℕ} (hAt: A ≤ t) (k: ℕ) :
    |((((Ioc A t).filter (· ≡ k [MOD M])).card : ℕ) : ℝ) - ((t : ℝ) - A) / M| ≤ 1 := by
  have h := Nat.Ioc_filter_modEq_card A t hM k
  set α : ℚ := ((A : ℚ) - k) / M
  set β : ℚ := ((t : ℚ) - k) / M
  have hαβ : α ≤ β := by
    simp only [α, β]
    gcongr
  have hfl : ⌊α⌋ ≤ ⌊β⌋ := Int.floor_mono hαβ
  rw [max_eq_left (by omega)] at h
  have hc : (((Ioc A t).filter (· ≡ k [MOD M])).card : ℝ) = ((⌊β⌋ - ⌊α⌋ : ℤ) : ℝ) := by
    exact_mod_cast h
  have hdiff : ((t : ℝ) - A) / M = ((β - α : ℚ) : ℝ) := by
    simp only [α, β]
    push_cast
    field_simp
    ring
  rw [hc, hdiff, abs_le]
  have h1 := Int.floor_le α
  have h2 := Int.lt_floor_add_one α
  have h3 := Int.floor_le β
  have h4 := Int.lt_floor_add_one β
  have e1 : ((⌊α⌋ : ℚ) : ℝ) ≤ (α : ℝ) := by exact_mod_cast h1
  have e2 : (α : ℝ) < ((⌊α⌋ : ℚ) : ℝ) + 1 := by exact_mod_cast h2
  have e3 : ((⌊β⌋ : ℚ) : ℝ) ≤ (β : ℝ) := by exact_mod_cast h3
  have e4 : (β : ℝ) < ((⌊β⌋ : ℚ) : ℝ) + 1 := by exact_mod_cast h4
  push_cast at e1 e2 e3 e4 ⊢
  constructor <;> linarith
lemma abs_card_filter_forall_modEq_sub_le (V: Finset ℕ) (hV: ∀ p ∈ V, p.Prime) (a: ℕ → ℕ)
    {A t : ℕ} (hAt : A ≤ t) :
    |((((Ioc A t).filter fun e => ∀ p ∈ V, e ≡ a p [MOD p]).card : ℕ) : ℝ) -
        ((t : ℝ) - A) / ∏ p ∈ V, (p : ℝ)| ≤ 1 := by
  obtain ⟨k, hk⟩ := exists_forall_modEq_iff V hV a
  have hM : 0 < ∏ p ∈ V, p := prod_pos fun p hp => (hV p hp).pos
  have h := abs_card_filter_modEq_sub_le hM hAt k
  have hfilt : ((Ioc A t).filter fun e => ∀ p ∈ V, e ≡ a p [MOD p]) =
      (Ioc A t).filter (· ≡ k [MOD ∏ p ∈ V, p]) := filter_congr fun e _ => hk e
  rw [hfilt]
  push_cast at h
  exact h
end Erdos408
end

section
namespace Erdos408
open Finset
private lemma sum_ite_sum_powerset_filter_dvd (s P: Finset ℕ) (Q: ℕ → Prop) [DecidablePred Q]
    (B : Finset ℕ → Prop) [DecidablePred B] (F : Finset ℕ → ℝ) :
    ∑ e ∈ s, (if Q e then ∑ u ∈ (P.filter (· ∣ e)).powerset with B u, F u else 0) =
      ∑ u ∈ P.powerset with B u, F u * ((s.filter fun e => Q e ∧ ∀ p ∈ u, p ∣ e).card : ℝ) := by
  have hpow : ∀ e, (P.filter (· ∣ e)).powerset = P.powerset.filter fun u => ∀ p ∈ u, p ∣ e := by
    intro e
    ext u
    simp only [mem_powerset, mem_filter, subset_iff]
    exact ⟨fun h => ⟨fun p hp => (h hp).1, fun p hp => (h hp).2⟩,
      fun h p hp => ⟨h.1 hp, h.2 p hp⟩⟩
  have hL : ∀ e ∈ s, (if Q e then ∑ u ∈ (P.filter (· ∣ e)).powerset with B u, F u else 0) =
      ∑ u ∈ P.powerset, (if Q e ∧ (∀ p ∈ u, p ∣ e) ∧ B u then F u else 0) := by
    intro e _
    rw [hpow, filter_filter, sum_filter]
    split_ifs with hQ
    · refine sum_congr rfl fun u _ => ?_
      by_cases hB : B u <;> by_cases hd : ∀ p ∈ u, p ∣ e <;> simp [hB, hd, hQ]
    · exact (sum_eq_zero fun u _ => by simp [hQ]).symm
  have hR : ∀ u ∈ P.powerset.filter B,
      F u * ((s.filter fun e => Q e ∧ ∀ p ∈ u, p ∣ e).card : ℝ) =
        ∑ e ∈ s, (if Q e ∧ (∀ p ∈ u, p ∣ e) ∧ B u then F u else 0) := by
    intro u hu
    have hB := (mem_filter.1 hu).2
    rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, mul_sum, sum_filter]
    refine sum_congr rfl fun e _ => ?_
    by_cases hQ : Q e <;> by_cases hd : ∀ p ∈ u, p ∣ e <;> simp [hB, hd, hQ]
  rw [sum_congr rfl hL, sum_congr rfl hR, sum_comm, sum_filter]
  refine sum_congr rfl fun u _ => ?_
  split_ifs with hB
  · rfl
  · exact sum_eq_zero fun e _ => by simp [hB]
private lemma abs_card_cong_dvd_sub_le {U u: Finset ℕ} (hU: ∀ p ∈ U, p.Prime)
    (hu : ∀ p ∈ u, p.Prime) (hUu : Disjoint U u) {c : ℕ} (hc : ∀ p ∈ U, ¬ p ∣ c)
    {A t : ℕ} (hAt : A ≤ t) :
    |((((Ioc A t).filter fun e => (∀ p ∈ U, e * c ≡ 1 [MOD p]) ∧ ∀ p ∈ u, p ∣ e).card : ℕ) : ℝ) -
        ((t : ℝ) - A) / ((∏ p ∈ U, (p : ℝ)) * ∏ p ∈ u, (p : ℝ))| ≤ 1 := by
  have hinv : ∀ p ∈ U, ∃ m, c * m ≡ 1 [MOD p] := by
    intro p hp
    obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime
      (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (hU p hp)).2 (hc p hp)))
      (hU p hp).one_lt
    exact ⟨m, by rw [Nat.ModEq, hm, Nat.mod_eq_of_lt (hU p hp).one_lt]⟩
  choose! m hm using hinv
  set a : ℕ → ℕ := fun p => if p ∈ U then m p else 0
  have hV : ∀ p ∈ U ∪ u, p.Prime := fun p hp => (mem_union.1 hp).elim (hU p) (hu p)
  have h := abs_card_filter_forall_modEq_sub_le (U ∪ u) hV a hAt
  have hfilt : ((Ioc A t).filter fun e => (∀ p ∈ U, e * c ≡ 1 [MOD p]) ∧ ∀ p ∈ u, p ∣ e) =
      (Ioc A t).filter fun e => ∀ p ∈ U ∪ u, e ≡ a p [MOD p] := by
    refine filter_congr fun e _ => ?_
    rw [forall_mem_union]
    refine and_congr (forall₂_congr fun p hp => ?_) (forall₂_congr fun p hp => ?_)
    · simp only [a, hp, ↓reduceIte]
      constructor
      · intro h
        calc e ≡ e * (c * m p) [MOD p] := by
              simpa using (Nat.ModEq.mul_left e (hm p hp)).symm
          _ = e * c * m p := by ring
          _ ≡ 1 * m p [MOD p] := Nat.ModEq.mul_right _ h
          _ = m p := one_mul _
      · intro h
        calc e * c ≡ m p * c [MOD p] := Nat.ModEq.mul_right _ h
          _ = c * m p := mul_comm _ _
          _ ≡ 1 [MOD p] := hm p hp
    · have hpU : p ∉ U := fun h => disjoint_left.1 hUu h hp
      simp only [a, hpU, ↓reduceIte]
      exact Nat.modEq_zero_iff_dvd.symm
  rw [hfilt, ← prod_union hUu]
  exact h
theorem abs_card_rough_cong_sub_le (S U: Finset ℕ) (hS: ∀ p ∈ S, p.Prime) (hUS: U ⊆ S)
    {c : ℕ} (hc : ∀ p ∈ U, ¬ p ∣ c) (R : ℕ) {A t : ℕ} (hAt : A ≤ t) :
    |((((Ioc A t).filter fun e => (∀ p ∈ S, ¬ p ∣ e) ∧ ∀ p ∈ U, e * c ≡ 1 [MOD p]).card : ℕ) : ℝ) -
        ((t : ℝ) - A) * (∏ p ∈ S, (1 - (1 : ℝ) / p)) / ∏ p ∈ U, ((p : ℝ) - 1)| ≤
      2 * ((t : ℝ) - A) * (∑ u ∈ S.powersetCard (R + 1), ∏ p ∈ u, (1 : ℝ) / p) /
          (∏ p ∈ U, ((p : ℝ) - 1)) +
        ((S.powerset.filter (·.card ≤ R + 1)).card : ℝ) := by
  classical
  set P' := S \ U with hP'
  have hU : ∀ p ∈ U, p.Prime := fun p hp => hS p (hUS hp)
  have hP'pr : ∀ p ∈ P', p.Prime := fun p hp => hS p (mem_sdiff.1 hp).1
  set cong : ℕ → Prop := fun e => ∀ p ∈ U, e * c ≡ 1 [MOD p] with hcong
  set tA : ℝ := (t : ℝ) - A with htA
  have htA0 : 0 ≤ tA := by rw [htA, sub_nonneg]; exact_mod_cast hAt
  set qU : ℝ := ∏ p ∈ U, (p : ℝ) with hqU
  set φU : ℝ := ∏ p ∈ U, ((p : ℝ) - 1) with hφU
  have hφU1 : 1 ≤ φU := one_le_prod₀ fun p hp => by
    have := (hU p hp).two_le
    have : (2 : ℝ) ≤ p := by exact_mod_cast this
    linarith
  have hqφ : φU ≤ qU := prod_le_prod₀ (fun p hp => by
      have : (2 : ℝ) ≤ p := by exact_mod_cast (hU p hp).two_le
      linarith) fun p _ => by linarith
  have hqU0 : 0 < qU := by linarith
  have hrough : ∀ e, cong e → ((∀ p ∈ S, ¬ p ∣ e) ↔ P'.filter (· ∣ e) = ∅) := by
    intro e he
    rw [filter_eq_empty_iff]
    constructor
    · exact fun h p hp => h p (mem_sdiff.1 hp).1
    · intro h p hp hpe
      by_cases hpU : p ∈ U
      · have h1 : e * c ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.2 (dvd_mul_of_dvd_left hpe c)
        have h2 := (he p hpU).symm.trans h1
        rw [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt (hU p hpU).one_lt] at h2
        exact one_ne_zero h2
      · exact h (mem_sdiff.2 ⟨hp, hpU⟩) hpe
  set Cu : Finset ℕ → ℝ := fun u =>
    ((((Ioc A t).filter fun e => cong e ∧ ∀ p ∈ u, p ∣ e).card : ℕ) : ℝ) with hCu
  have hcount : ((((Ioc A t).filter fun e => (∀ p ∈ S, ¬ p ∣ e) ∧ cong e).card : ℕ) : ℝ) =
      ∑ e ∈ Ioc A t, (if cong e then (if P'.filter (· ∣ e) = ∅ then (1 : ℝ) else 0) else 0) := by
    rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
    refine sum_congr rfl fun e _ => ?_
    by_cases he : cong e
    · simp only [he, and_true, ↓reduceIte, hrough e he, Nat.cast_one]
    · simp [he]
  have hmain : ∑ e ∈ Ioc A t, (if cong e then
      ∑ u ∈ (P'.filter (· ∣ e)).powerset with u.card ≤ R, (-1 : ℝ) ^ u.card else 0) =
      ∑ u ∈ P'.powerset with u.card ≤ R, (-1 : ℝ) ^ u.card * Cu u :=
    sum_ite_sum_powerset_filter_dvd _ _ _ _ _
  have henv : ∑ e ∈ Ioc A t, (if cong e then
      ∑ u ∈ (P'.filter (· ∣ e)).powerset with u.card = R + 1, (1 : ℝ) else 0) =
      ∑ u ∈ P'.powerset with u.card = R + 1, 1 * Cu u :=
    sum_ite_sum_powerset_filter_dvd _ _ _ _ _
  have hbon : |((((Ioc A t).filter fun e => (∀ p ∈ S, ¬ p ∣ e) ∧ cong e).card : ℕ) : ℝ) -
      ∑ u ∈ P'.powerset with u.card ≤ R, (-1 : ℝ) ^ u.card * Cu u| ≤
      ∑ u ∈ P'.powersetCard (R + 1), Cu u := by
    rw [hcount, ← hmain, powersetCard_eq_filter]
    have : ∑ u ∈ P'.powerset with u.card = R + 1, Cu u =
        ∑ u ∈ P'.powerset with u.card = R + 1, 1 * Cu u := by simp
    rw [this, ← henv, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
    by_cases he : cong e
    · simp only [he, ↓reduceIte, sum_const, nsmul_eq_mul, mul_one]
      have := abs_ite_sub_sum_powerset_le (P'.filter (· ∣ e)) R
      rwa [powersetCard_eq_filter] at this
    · simp [he]
  have hCu_approx : ∀ u ∈ P'.powerset, |Cu u - tA / (qU * ∏ p ∈ u, (p : ℝ))| ≤ 1 := by
    intro u hu
    have hu' := mem_powerset.1 hu
    exact abs_card_cong_dvd_sub_le hU (fun p hp => hP'pr p (hu' hp))
      (disjoint_left.2 fun p hpU hpu => (mem_sdiff.1 (hu' hpu)).2 hpU) hc hAt
  have hrecip : ∀ u : Finset ℕ, tA / (qU * ∏ p ∈ u, (p : ℝ)) = tA / qU * ∏ p ∈ u, (1 : ℝ) / p := by
    intro u
    rw [prod_div_distrib, prod_const_one]
    field_simp
  set ε' := ∑ u ∈ P'.powersetCard (R + 1), ∏ p ∈ u, (1 : ℝ) / p with hε'
  have hx : ∀ p ∈ P', 0 ≤ (1 : ℝ) / p ∧ (1 : ℝ) / p ≤ 1 := fun p hp => by
    have : (1 : ℝ) ≤ p := by exact_mod_cast (hP'pr p hp).one_lt.le
    exact ⟨by positivity, by rw [div_le_one (by linarith)]; exact this⟩
  have hprod := abs_prod_one_sub_sub_sum_le P' R (fun p => (1 : ℝ) / p) hx
  have hround : |∑ u ∈ P'.powerset with u.card ≤ R, (-1 : ℝ) ^ u.card * Cu u -
      tA / qU * ∑ u ∈ P'.powerset with u.card ≤ R, (-1 : ℝ) ^ u.card * ∏ p ∈ u, (1 : ℝ) / p| ≤
      ((P'.powerset.filter (·.card ≤ R)).card : ℝ) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    refine sum_le_sum fun u hu => ?_
    rw [show tA / qU * ((-1 : ℝ) ^ u.card * ∏ p ∈ u, (1 : ℝ) / p) =
      (-1 : ℝ) ^ u.card * (tA / (qU * ∏ p ∈ u, (p : ℝ))) by rw [hrecip]; ring, ← mul_sub,
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact hCu_approx u (mem_filter.1 hu).1
  have henv' : ∑ u ∈ P'.powersetCard (R + 1), Cu u ≤
      tA / qU * ε' + ((P'.powersetCard (R + 1)).card : ℝ) := by
    rw [hε', mul_sum, card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, ← sum_add_distrib]
    refine sum_le_sum fun u hu => ?_
    have := (abs_le.1 (hCu_approx u (mem_powerset.2 (mem_powersetCard.1 hu).1))).2
    rw [hrecip] at this
    linarith
  have hPi : tA / qU * ∏ p ∈ P', (1 - (1 : ℝ) / p) = tA * (∏ p ∈ S, (1 - (1 : ℝ) / p)) / φU := by
    rw [← prod_sdiff hUS, hφU, hqU]
    have hφ0 : ∏ p ∈ U, ((p : ℝ) - 1) ≠ 0 := by linarith
    have hq0 : ∏ p ∈ U, (p : ℝ) ≠ 0 := by linarith
    have hloc : (∏ p ∈ U, (1 - (1 : ℝ) / p)) * ∏ p ∈ U, (p : ℝ) = ∏ p ∈ U, ((p : ℝ) - 1) := by
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun p hp => ?_
      have : (p : ℝ) ≠ 0 := by exact_mod_cast (hU p hp).ne_zero
      field_simp
    have hne : ∏ p ∈ U, (1 - (1 : ℝ) / p) ≠ 0 := prod_ne_zero_iff.2 fun p hp => by
      have : (2 : ℝ) ≤ p := by exact_mod_cast (hU p hp).two_le
      have : (1 : ℝ) / p < 1 := by rw [div_lt_one (by linarith)]; linarith
      linarith
    rw [← hloc]
    field_simp
    rfl
  have hε'ε : ε' ≤ ∑ u ∈ S.powersetCard (R + 1), ∏ p ∈ u, (1 : ℝ) / p :=
    sum_le_sum_of_subset_of_nonneg (powersetCard_mono sdiff_subset) fun u hu _ =>
      prod_nonneg fun p _ => by positivity
  have hε'0 : 0 ≤ ε' := sum_nonneg fun u _ => prod_nonneg fun p _ => by positivity
  have hcards : ((P'.powerset.filter (·.card ≤ R)).card : ℝ) +
      ((P'.powersetCard (R + 1)).card : ℝ) ≤ ((S.powerset.filter (·.card ≤ R + 1)).card : ℝ) := by
    rw [← Nat.cast_add, ← card_union_of_disjoint]
    · refine Nat.cast_le.2 (card_le_card fun u hu => ?_)
      rcases mem_union.1 hu with hu | hu
      · obtain ⟨hu, hc⟩ := mem_filter.1 hu
        exact mem_filter.2 ⟨mem_powerset.2 ((mem_powerset.1 hu).trans sdiff_subset), by omega⟩
      · obtain ⟨hu, hc⟩ := mem_powersetCard.1 hu
        exact mem_filter.2 ⟨mem_powerset.2 (hu.trans sdiff_subset), by omega⟩
    · rw [disjoint_left]
      intro u hu hu'
      have := (mem_filter.1 hu).2
      have := (mem_powersetCard.1 hu').2
      omega
  have hqε : tA / qU * ε' ≤ tA * (∑ u ∈ S.powersetCard (R + 1), ∏ p ∈ u, (1 : ℝ) / p) / φU := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hqU0 (by linarith)]
    have := mul_le_mul hε'ε hqφ (by linarith) (sum_nonneg fun u _ => prod_nonneg fun p _ =>
      by positivity)
    nlinarith
  have hfin := abs_sub_le (((((Ioc A t).filter fun e => (∀ p ∈ S, ¬ p ∣ e) ∧ cong e).card : ℕ) :
    ℝ)) (∑ u ∈ P'.powerset with u.card ≤ R, (-1 : ℝ) ^ u.card * Cu u)
    (tA / qU * ∏ p ∈ P', (1 - (1 : ℝ) / p))
  have hfin2 := abs_sub_le (∑ u ∈ P'.powerset with u.card ≤ R, (-1 : ℝ) ^ u.card * Cu u)
    (tA / qU * ∑ u ∈ P'.powerset with u.card ≤ R, (-1 : ℝ) ^ u.card * ∏ p ∈ u, (1 : ℝ) / p)
    (tA / qU * ∏ p ∈ P', (1 - (1 : ℝ) / p))
  have hfin3 : |tA / qU * ∑ u ∈ P'.powerset with u.card ≤ R, (-1 : ℝ) ^ u.card *
      ∏ p ∈ u, (1 : ℝ) / p - tA / qU * ∏ p ∈ P', (1 - (1 : ℝ) / p)| ≤ tA / qU * ε' := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity), abs_sub_comm]
    exact mul_le_mul_of_nonneg_left hprod (by positivity)
  rw [← hPi]
  have h2 : 2 * tA * (∑ u ∈ S.powersetCard (R + 1), ∏ p ∈ u, (1 : ℝ) / p) / φU =
      2 * (tA * (∑ u ∈ S.powersetCard (R + 1), ∏ p ∈ u, (1 : ℝ) / p) / φU) := by ring
  rw [h2]
  linarith
lemma Ioc_succ_right_eq_insert {A n: ℕ} (h: A ≤ n) :
    Ioc A (n + 1) = insert (n + 1) (Ioc A n) := by
  ext e
  simp only [mem_Ioc, mem_insert]
  omega
lemma abs_sum_Ioc_mul_le {f w: ℕ → ℝ} {A B: ℕ} (hAB: A ≤ B) {η: ℝ}
    (hf : ∀ t, A ≤ t → t ≤ B → |∑ e ∈ Ioc A t, f e| ≤ η)
    (hw0 : ∀ e, A < e → 0 ≤ w e) (hw : ∀ e, A < e → w (e + 1) ≤ w e) :
    |∑ e ∈ Ioc A B, f e * w e| ≤ η * w (A + 1) := by
  set F : ℕ → ℝ := fun t => ∑ e ∈ Ioc A t, f e
  have key : ∀ n, A + n ≤ B → |∑ e ∈ Ioc A (A + n), f e * w e - F (A + n) * w (A + n + 1)| ≤
      η * (w (A + 1) - w (A + n + 1)) := by
    intro n
    induction n with
    | zero => intro _; simp [F, Finset.Ioc_self]
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      have hF : F (A + (n + 1)) = F (A + n) + f (A + n + 1) := by
        simp only [F, ← add_assoc]
        rw [Ioc_succ_right_eq_insert (by omega), sum_insert (by simp)]
        ring
      have hS : ∑ e ∈ Ioc A (A + (n + 1)), f e * w e =
          ∑ e ∈ Ioc A (A + n), f e * w e + f (A + n + 1) * w (A + n + 1) := by
        rw [← add_assoc, Ioc_succ_right_eq_insert (by omega), sum_insert (by simp)]
        ring
      have hFb := hf (A + (n + 1)) (by omega) hn
      have hdec := hw (A + n + 1) (by omega)
      have hsplit : ∑ e ∈ Ioc A (A + (n + 1)), f e * w e - F (A + (n + 1)) * w (A + (n + 1) + 1) =
          (∑ e ∈ Ioc A (A + n), f e * w e - F (A + n) * w (A + n + 1)) +
            F (A + (n + 1)) * (w (A + n + 1) - w (A + n + 1 + 1)) := by
        rw [hS, hF, show A + (n + 1) + 1 = A + n + 1 + 1 by ring]
        ring
      rw [hsplit]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hdec)]
      have : |F (A + (n + 1))| * (w (A + n + 1) - w (A + n + 1 + 1)) ≤
          η * (w (A + n + 1) - w (A + n + 1 + 1)) :=
        mul_le_mul_of_nonneg_right hFb (sub_nonneg.2 hdec)
      rw [show A + (n + 1) + 1 = A + n + 1 + 1 by ring]
      linarith
  obtain ⟨n, rfl⟩ : ∃ n, B = A + n := ⟨B - A, by omega⟩
  have h1 := key n le_rfl
  have hη : 0 ≤ η := by simpa [Finset.Ioc_self] using hf A le_rfl (by omega)
  have hFB := hf (A + n) (by omega) le_rfl
  have hwB := hw0 (A + n + 1) (by omega)
  calc |∑ e ∈ Ioc A (A + n), f e * w e|
      ≤ |∑ e ∈ Ioc A (A + n), f e * w e - F (A + n) * w (A + n + 1)| +
          |F (A + n) * w (A + n + 1)| := by
        have := abs_add_le (∑ e ∈ Ioc A (A + n), f e * w e - F (A + n) * w (A + n + 1))
          (F (A + n) * w (A + n + 1))
        simpa using this
    _ ≤ η * (w (A + 1) - w (A + n + 1)) + η * w (A + n + 1) := by
        rw [abs_mul, abs_of_nonneg hwB]
        exact add_le_add h1 (mul_le_mul_of_nonneg_right hFB hwB)
    _ = η * w (A + 1) := by ring
lemma abs_weighted_sub_le (S U: Finset ℕ) (hS: ∀ p ∈ S, p.Prime) (hUS: U ⊆ S)
    {c : ℕ} (hc : ∀ p ∈ U, ¬ p ∣ c) (R : ℕ) {A B : ℕ} (hAB : A ≤ B) {w : ℕ → ℝ}
    (hw0 : ∀ e, A < e → 0 ≤ w e) (hw : ∀ e, A < e → w (e + 1) ≤ w e) {K : ℝ}
    (hK : ∀ e ∈ Ioc A B, w (A + 1) ≤ K * w e) :
    |∑ e ∈ Ioc A B, (if (∀ p ∈ S, ¬ p ∣ e) ∧ ∀ p ∈ U, e * c ≡ 1 [MOD p] then w e else 0) -
        (∏ p ∈ S, (1 - (1 : ℝ) / p)) / (∏ p ∈ U, ((p : ℝ) - 1)) * ∑ e ∈ Ioc A B, w e| ≤
      2 * (∑ u ∈ S.powersetCard (R + 1), ∏ p ∈ u, (1 : ℝ) / p) * K / (∏ p ∈ U, ((p : ℝ) - 1)) *
          ∑ e ∈ Ioc A B, w e +
        ((S.powerset.filter (·.card ≤ R + 1)).card : ℝ) * w (A + 1) := by
  classical
  set Pi := ∏ p ∈ S, (1 - (1 : ℝ) / p)
  set φU := ∏ p ∈ U, ((p : ℝ) - 1)
  set ε := ∑ u ∈ S.powersetCard (R + 1), ∏ p ∈ u, (1 : ℝ) / p
  set N := ((S.powerset.filter (·.card ≤ R + 1)).card : ℝ)
  set cond : ℕ → Prop := fun e => (∀ p ∈ S, ¬ p ∣ e) ∧ ∀ p ∈ U, e * c ≡ 1 [MOD p]
  have hφU0 : 0 < φU := prod_pos fun p hp => by
    have : (2 : ℝ) ≤ p := by exact_mod_cast (hS p (hUS hp)).two_le
    linarith
  have hε0 : 0 ≤ ε := sum_nonneg fun u _ => prod_nonneg fun p _ => by positivity
  set f : ℕ → ℝ := fun e => (if cond e then 1 else 0) - Pi / φU
  have hpart : ∀ t, A ≤ t → t ≤ B → |∑ e ∈ Ioc A t, f e| ≤ 2 * ((B : ℝ) - A) * ε / φU + N := by
    intro t hAt htB
    have h := abs_card_rough_cong_sub_le S U hS hUS hc R hAt
    have heq : ∑ e ∈ Ioc A t, f e = ((((Ioc A t).filter cond).card : ℕ) : ℝ) -
        ((t : ℝ) - A) * Pi / φU := by
      simp only [f, sum_sub_distrib, sum_const, Nat.card_Ioc, nsmul_eq_mul]
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, Nat.cast_sub hAt]
      ring
    rw [heq]
    refine h.trans (add_le_add ?_ le_rfl)
    have htB' : (t : ℝ) - A ≤ (B : ℝ) - A := by
      have : (t : ℝ) ≤ B := by exact_mod_cast htB
      linarith
    gcongr
  have habel := abs_sum_Ioc_mul_le hAB hpart hw0 hw
  have hsum : ∑ e ∈ Ioc A B, f e * w e =
      ∑ e ∈ Ioc A B, (if cond e then w e else 0) - Pi / φU * ∑ e ∈ Ioc A B, w e := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun e _ => ?_
    simp only [f]
    split_ifs <;> ring
  rw [hsum] at habel
  refine habel.trans ?_
  have hBA : ((B : ℝ) - A) * w (A + 1) ≤ K * ∑ e ∈ Ioc A B, w e := by
    have : ((B : ℝ) - A) * w (A + 1) = ∑ _e ∈ Ioc A B, w (A + 1) := by
      rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.cast_sub hAB]
    rw [this, mul_sum]
    exact sum_le_sum hK
  have hwA := hw0 (A + 1) (by omega)
  calc (2 * ((B : ℝ) - A) * ε / φU + N) * w (A + 1)
      = 2 * ε / φU * (((B : ℝ) - A) * w (A + 1)) + N * w (A + 1) := by ring
    _ ≤ 2 * ε / φU * (K * ∑ e ∈ Ioc A B, w e) + N * w (A + 1) := by gcongr
    _ = 2 * ε * K / φU * ∑ e ∈ Ioc A B, w e + N * w (A + 1) := by ring
theorem abs_weighted_cong_sub_le (S U: Finset ℕ) (hS: ∀ p ∈ S, p.Prime) (hUS: U ⊆ S)
    {c : ℕ} (hc : ∀ p ∈ U, ¬ p ∣ c) (R : ℕ) {A B : ℕ} (hAB : A ≤ B) {w : ℕ → ℝ}
    (hw0 : ∀ e, A < e → 0 ≤ w e) (hw : ∀ e, A < e → w (e + 1) ≤ w e) {K : ℝ}
    (hK0 : 0 ≤ K) (hK : ∀ e ∈ Ioc A B, w (A + 1) ≤ K * w e)
    (hδ : 2 * (∑ u ∈ S.powersetCard (R + 1), ∏ p ∈ u, (1 : ℝ) / p) * K /
      ∏ p ∈ S, (1 - (1 : ℝ) / p) ≤ 1 / 2) :
    |∑ e ∈ Ioc A B, (if (∀ p ∈ S, ¬ p ∣ e) ∧ ∀ p ∈ U, e * c ≡ 1 [MOD p] then w e else 0) -
        (∑ e ∈ Ioc A B, (if ∀ p ∈ S, ¬ p ∣ e then w e else 0)) / ∏ p ∈ U, ((p : ℝ) - 1)| ≤
      8 * (∑ u ∈ S.powersetCard (R + 1), ∏ p ∈ u, (1 : ℝ) / p) * K /
            (∏ p ∈ S, (1 - (1 : ℝ) / p)) *
          ((∑ e ∈ Ioc A B, (if ∀ p ∈ S, ¬ p ∣ e then w e else 0)) / ∏ p ∈ U, ((p : ℝ) - 1)) +
        4 * ((S.powerset.filter (·.card ≤ R + 1)).card : ℝ) * w (A + 1) := by
  classical
  set Pi := ∏ p ∈ S, (1 - (1 : ℝ) / p)
  set φU := ∏ p ∈ U, ((p : ℝ) - 1)
  set ε := ∑ u ∈ S.powersetCard (R + 1), ∏ p ∈ u, (1 : ℝ) / p
  set N := ((S.powerset.filter (·.card ≤ R + 1)).card : ℝ)
  set W := ∑ e ∈ Ioc A B, w e
  set SU := ∑ e ∈ Ioc A B, (if (∀ p ∈ S, ¬ p ∣ e) ∧ ∀ p ∈ U, e * c ≡ 1 [MOD p] then w e else 0)
  set S0 := ∑ e ∈ Ioc A B, (if ∀ p ∈ S, ¬ p ∣ e then w e else 0)
  have hPi0 : 0 < Pi := prod_pos fun p hp => by
    have : (2 : ℝ) ≤ p := by exact_mod_cast (hS p hp).two_le
    have : (1 : ℝ) / p < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have hφU1 : 1 ≤ φU := one_le_prod₀ fun p hp => by
    have : (2 : ℝ) ≤ p := by exact_mod_cast (hS p (hUS hp)).two_le
    linarith
  have hφU0 : 0 < φU := by linarith
  have hW0 : 0 ≤ W := sum_nonneg fun e he => hw0 e (mem_Ioc.1 he).1
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hwA := hw0 (A + 1) (by omega)
  have hε0 : 0 ≤ ε := sum_nonneg fun u _ => prod_nonneg fun p _ => by positivity
  have h1 : |SU - Pi / φU * W| ≤ 2 * ε * K / φU * W + N * w (A + 1) :=
    abs_weighted_sub_le S U hS hUS hc R hAB hw0 hw hK
  have h2 : |S0 - Pi * W| ≤ 2 * ε * K * W + N * w (A + 1) := by
    have := abs_weighted_sub_le S ∅ hS (empty_subset S) (by simp) R hAB hw0 hw hK (c := c)
    simp only [prod_empty, div_one, notMem_empty, IsEmpty.forall_iff, implies_true, and_true]
      at this
    exact this
  set δ₁ := 2 * ε * K / Pi with hδ₁
  have hδ₁0 : 0 ≤ δ₁ := by positivity
  have e1 : 2 * ε * K / φU * W = δ₁ * (Pi * W) / φU := by
    rw [hδ₁]; field_simp
  have e2 : 2 * ε * K * W = δ₁ * (Pi * W) := by
    rw [hδ₁]; field_simp
  rw [e1] at h1
  rw [e2] at h2
  have hPW0 : 0 ≤ Pi * W := by positivity
  have hPW : Pi * W ≤ 2 * (S0 + N * w (A + 1)) := by
    have := (abs_le.1 h2).1
    nlinarith [mul_nonneg (sub_nonneg.2 hδ) hPW0]
  have hsplit : SU - S0 / φU = (SU - Pi / φU * W) + (Pi * W - S0) / φU := by
    field_simp
    ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_of_pos hφU0, abs_sub_comm (Pi * W) S0]
  have h3 : |S0 - Pi * W| / φU ≤ δ₁ * (Pi * W) / φU + N * w (A + 1) := by
    rw [div_le_iff₀ hφU0]
    have : N * w (A + 1) ≤ N * w (A + 1) * φU := le_mul_of_one_le_right (by positivity) hφU1
    have h2' : |S0 - Pi * W| ≤ δ₁ * (Pi * W) + N * w (A + 1) := h2
    calc |S0 - Pi * W| ≤ δ₁ * (Pi * W) + N * w (A + 1) := h2'
      _ ≤ δ₁ * (Pi * W) / φU * φU + N * w (A + 1) * φU := by
          rw [div_mul_cancel₀ _ hφU0.ne']
          linarith
      _ = (δ₁ * (Pi * W) / φU + N * w (A + 1)) * φU := by ring
  have h4 : 2 * (δ₁ * (Pi * W) / φU) ≤ 4 * δ₁ * (S0 / φU) + 2 * N * w (A + 1) := by
    have : δ₁ * (Pi * W) ≤ δ₁ * (2 * (S0 + N * w (A + 1))) :=
      mul_le_mul_of_nonneg_left hPW hδ₁0
    have h5 : 4 * δ₁ * (N * w (A + 1)) / φU ≤ 2 * N * w (A + 1) := by
      rw [div_le_iff₀ hφU0]
      have : 4 * δ₁ ≤ 2 := by linarith
      have hNw : 0 ≤ N * w (A + 1) := by positivity
      nlinarith
    calc 2 * (δ₁ * (Pi * W) / φU) ≤ 2 * (δ₁ * (2 * (S0 + N * w (A + 1))) / φU) := by gcongr
      _ = 4 * δ₁ * (S0 / φU) + 4 * δ₁ * (N * w (A + 1)) / φU := by ring
      _ ≤ _ := by linarith
  have h6 : 8 * ε * K / Pi = 4 * δ₁ := by rw [hδ₁]; ring
  rw [h6]
  linarith
end Erdos408
end

section
namespace Erdos408
open Finset
noncomputable section
lemma sum_lowSubsets_eq_add (g: Finset ℕ) (f: Finset ℕ → ℝ) :
    ∑ K ∈ lowSubsets g, f K = f ∅ + ∑ p ∈ g, f {p} + ∑ K ∈ g.powersetCard 2, f K := by
  have hsplit : lowSubsets g = (g.powersetCard 0 ∪ g.powersetCard 1) ∪ g.powersetCard 2 := by
    ext K
    simp only [lowSubsets, mem_filter, mem_powerset, mem_union, mem_powersetCard]
    by_cases h : K ⊆ g
    · simp only [h, true_and]
      omega
    · simp [h]
  have hd1 : Disjoint (g.powersetCard 0) (g.powersetCard 1) := by
    rw [disjoint_left]
    intro K h1 h2
    have := (mem_powersetCard.1 h1).2
    have := (mem_powersetCard.1 h2).2
    omega
  have hd2 : Disjoint (g.powersetCard 0 ∪ g.powersetCard 1) (g.powersetCard 2) := by
    rw [disjoint_left]
    intro K h1 h2
    have := (mem_powersetCard.1 h2).2
    rcases mem_union.1 h1 with h | h <;> have := (mem_powersetCard.1 h).2 <;> omega
  rw [hsplit, sum_union hd2, sum_union hd1, powersetCard_zero, sum_singleton, powersetCard_one,
    sum_map]
  rfl
def modelWeight (c p: ℕ): ℝ :=
  if p ∣ c then 0 else 1 / ((p : ℝ) - 1)
lemma modelWeight_nonneg {c p: ℕ} (hp: p.Prime): 0 ≤ modelWeight c p := by
  unfold modelWeight
  have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  split_ifs
  · exact le_rfl
  · exact one_div_nonneg.2 (by linarith)
lemma sum_lowSubsets_lowCoeff_mul_prod (g: Finset ℕ) (α: ℝ) (π: ℕ → ℝ) :
    ∑ K ∈ lowSubsets g, lowCoeff α K.card * ∏ p ∈ K, π p =
      1 - α * (∑ p ∈ g, π p - ∑ K ∈ g.powersetCard 2, ∏ p ∈ K, π p) := by
  rw [sum_lowSubsets_eq_add]
  have h2 : ∀ K ∈ g.powersetCard 2, lowCoeff α K.card * ∏ p ∈ K, π p = α * ∏ p ∈ K, π p := by
    intro K hK
    rw [(mem_powersetCard.1 hK).2]
    simp [lowCoeff]
  rw [sum_congr rfl h2, ← mul_sum]
  simp [lowCoeff, ← mul_sum]
  ring
lemma sum_lowSubsets_abs_lowCoeff_mul_prod (g: Finset ℕ) (α: ℝ) (π: ℕ → ℝ) :
    ∑ K ∈ lowSubsets g, |lowCoeff α K.card| * ∏ p ∈ K, π p =
      1 + |α| * (∑ p ∈ g, π p + ∑ K ∈ g.powersetCard 2, ∏ p ∈ K, π p) := by
  rw [sum_lowSubsets_eq_add]
  have h2 : ∀ K ∈ g.powersetCard 2, |lowCoeff α K.card| * ∏ p ∈ K, π p =
      |α| * ∏ p ∈ K, π p := by
    intro K hK
    rw [(mem_powersetCard.1 hK).2]
    simp [lowCoeff]
  rw [sum_congr rfl h2, ← mul_sum]
  simp [lowCoeff, ← mul_sum, abs_neg]
  ring
lemma abs_lowCoeff_le {α: ℝ} (hα: |α| ≤ 1) (k: ℕ): |lowCoeff α k| ≤ 1 := by
  unfold lowCoeff
  split_ifs <;> simp [abs_neg, hα]
theorem sum_rough_mul_prod_le (S: Finset ℕ) (hS: ∀ p ∈ S, p.Prime) (F: Finset (Finset ℕ))
    (hFS : ∀ g ∈ F, g ⊆ S) (hdisj : (F : Set (Finset ℕ)).PairwiseDisjoint id)
    (α : Finset ℕ → ℝ) (hα : ∀ g ∈ F, |α g| ≤ 1) {c : ℕ} (hc : 1 ≤ c) {A B : ℕ} (hA : 1 ≤ A)
    {w : ℕ → ℝ} (hw0 : ∀ e, 0 ≤ w e) {δ E : ℝ} (hE : 0 ≤ E)
    (hstar : ∀ U ⊆ S, (∀ p ∈ U, ¬ p ∣ c) →
      |∑ e ∈ Ioc A B, (if (∀ p ∈ S, ¬ p ∣ e) ∧ ∀ p ∈ U, e * c ≡ 1 [MOD p] then w e else 0) -
          (∑ e ∈ Ioc A B, (if ∀ p ∈ S, ¬ p ∣ e then w e else 0)) / ∏ p ∈ U, ((p : ℝ) - 1)| ≤
        δ * ((∑ e ∈ Ioc A B, (if ∀ p ∈ S, ¬ p ∣ e then w e else 0)) /
          ∏ p ∈ U, ((p : ℝ) - 1)) + E) :
    ∑ e ∈ Ioc A B, (if ∀ p ∈ S, ¬ p ∣ e then w e else 0) *
        ∏ g ∈ F, (1 - α g * ell (primeCount g (e * c - 1))) ≤
      (∑ e ∈ Ioc A B, (if ∀ p ∈ S, ¬ p ∣ e then w e else 0)) *
          ∏ g ∈ F, (1 - α g * (∑ p ∈ g, modelWeight c p -
            ∑ K ∈ g.powersetCard 2, ∏ p ∈ K, modelWeight c p)) +
        δ * (∑ e ∈ Ioc A B, (if ∀ p ∈ S, ¬ p ∣ e then w e else 0)) *
          ∏ g ∈ F, (1 + |α g| * (∑ p ∈ g, modelWeight c p +
            ∑ K ∈ g.powersetCard 2, ∏ p ∈ K, modelWeight c p)) +
        E * ∏ g ∈ F, ((lowSubsets g).card : ℝ) := by
  classical
  set S0 := ∑ e ∈ Ioc A B, (if ∀ p ∈ S, ¬ p ∣ e then w e else 0) with hS0
  have hS00 : 0 ≤ S0 := sum_nonneg fun e _ => by split_ifs <;> simp [hw0 e]
  clear_value S0
  set SU : Finset ℕ → ℝ := fun U =>
    ∑ e ∈ Ioc A B, (if (∀ p ∈ S, ¬ p ∣ e) ∧ ∀ p ∈ U, e * c ≡ 1 [MOD p] then w e else 0)
  set π : ℕ → ℝ := fun p => modelWeight c p
  set ι := Fintype.piFinset (fun g : F => lowSubsets g.1)
  have hUS : ∀ κ ∈ ι, (Finset.univ : Finset F).biUnion κ ⊆ S := by
    intro κ hκ p hp
    obtain ⟨g, -, hpg⟩ := mem_biUnion.1 hp
    have := Fintype.mem_piFinset.1 hκ g
    exact hFS g.1 g.2 (mem_powerset.1 (mem_filter.1 this).1 hpg)
  have hcomp : ∀ κ ∈ ι, |SU ((Finset.univ : Finset F).biUnion κ) -
      (∏ p ∈ (Finset.univ : Finset F).biUnion κ, π p) * S0| ≤
        δ * ((∏ p ∈ (Finset.univ : Finset F).biUnion κ, π p) * S0) + E := by
    intro κ hκ
    by_cases hdv : ∃ p ∈ (Finset.univ : Finset F).biUnion κ, p ∣ c
    · obtain ⟨p, hp, hpc⟩ := hdv
      have hπ0 : ∏ p ∈ (Finset.univ : Finset F).biUnion κ, π p = 0 :=
        prod_eq_zero hp (by simp [π, modelWeight, hpc])
      have hSU0 : SU ((Finset.univ : Finset F).biUnion κ) = 0 := by
        refine sum_eq_zero fun e _ => ?_
        rw [ite_eq_right]
        rintro ⟨-, h⟩
        have h1 := h p hp
        have h2 : e * c ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.2 (dvd_mul_of_dvd_right hpc e)
        have h3 := h1.symm.trans h2
        have hp1 := (hS p (hUS κ hκ hp)).one_lt
        rw [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt hp1] at h3
        exact one_ne_zero h3
      rw [hπ0, hSU0]
      simpa using hE
    · push Not at hdv
      have hπ : ∏ p ∈ (Finset.univ : Finset F).biUnion κ, π p =
          1 / ∏ p ∈ (Finset.univ : Finset F).biUnion κ, ((p : ℝ) - 1) := by
        rw [one_div, ← prod_inv_distrib]
        exact prod_congr rfl fun p hp => by simp [π, modelWeight, hdv p hp]
      have h := hstar ((Finset.univ : Finset F).biUnion κ) (hUS κ hκ) hdv
      rw [hπ]
      rw [div_mul_eq_mul_div, one_mul]
      exact h
  have hexp : ∀ e ∈ Ioc A B, (if ∀ p ∈ S, ¬ p ∣ e then w e else 0) *
      ∏ g ∈ F, (1 - α g * ell (primeCount g (e * c - 1))) =
      ∑ κ ∈ ι, (∏ g, lowCoeff (α g.1) (κ g).card) *
        (if (∀ p ∈ S, ¬ p ∣ e) ∧ ∀ p ∈ (Finset.univ : Finset F).biUnion κ, e * c ≡ 1 [MOD p]
          then w e else 0) := by
    intro e he
    have he1 : 1 ≤ e * c := one_le_mul (by have := (mem_Ioc.1 he).1; omega) hc
    rw [prod_one_sub_mul_ell_eq, mul_sum]
    refine sum_congr rfl fun κ _ => ?_
    have hcong : (∀ p ∈ (Finset.univ : Finset F).biUnion κ, p ∣ e * c - 1) ↔
        ∀ p ∈ (Finset.univ : Finset F).biUnion κ, e * c ≡ 1 [MOD p] :=
      forall₂_congr fun p _ => ((Nat.modEq_iff_dvd' he1).symm.trans ⟨Nat.ModEq.symm,
        Nat.ModEq.symm⟩)
    by_cases hr : ∀ p ∈ S, ¬ p ∣ e
    · by_cases hd0 : ∀ p ∈ (Finset.univ : Finset F).biUnion κ, p ∣ e * c - 1
      · rw [ite_eq_left hr, ite_eq_left hd0, ite_eq_left ⟨hr, hcong.1 hd0⟩]
        ring
      · rw [ite_eq_left hr, ite_eq_right hd0, ite_eq_right fun h => hd0 (hcong.2 h.2)]
        ring
    · rw [ite_eq_right hr, zero_mul, ite_eq_right (show ¬((∀ p ∈ S, ¬ p ∣ e) ∧
        ∀ p ∈ (Finset.univ : Finset F).biUnion κ, e * c ≡ 1 [MOD p]) from fun h => hr h.1),
        mul_zero]
  rw [sum_congr rfl hexp, sum_comm]
  have hdisjκ : ∀ κ ∈ ι, ((Finset.univ : Finset F) : Set F).PairwiseDisjoint κ := by
    intro κ hκ g _ g' _ hgg'
    have h1 := mem_powerset.1 (mem_filter.1 (Fintype.mem_piFinset.1 hκ g)).1
    have h2 := mem_powerset.1 (mem_filter.1 (Fintype.mem_piFinset.1 hκ g')).1
    exact disjoint_of_subset_left h1 (disjoint_of_subset_right h2
      (hdisj g.2 g'.2 fun h => hgg' (Subtype.ext h)))
  have hmodel : ∑ κ ∈ ι, (∏ g, lowCoeff (α g.1) (κ g).card) *
      ∏ p ∈ (Finset.univ : Finset F).biUnion κ, π p =
      ∏ g ∈ F, (1 - α g * (∑ p ∈ g, π p - ∑ K ∈ g.powersetCard 2, ∏ p ∈ K, π p)) := by
    rw [← prod_coe_sort F]
    simp_rw [← sum_lowSubsets_lowCoeff_mul_prod]
    rw [prod_univ_sum]
    refine sum_congr rfl fun κ hκ => ?_
    rw [prod_mul_distrib, prod_biUnion (hdisjκ κ hκ)]
  have habs : ∑ κ ∈ ι, |(∏ g, lowCoeff (α g.1) (κ g).card)| *
      ∏ p ∈ (Finset.univ : Finset F).biUnion κ, π p =
      ∏ g ∈ F, (1 + |α g| * (∑ p ∈ g, π p + ∑ K ∈ g.powersetCard 2, ∏ p ∈ K, π p)) := by
    rw [← prod_coe_sort F]
    simp_rw [← sum_lowSubsets_abs_lowCoeff_mul_prod]
    rw [prod_univ_sum]
    refine sum_congr rfl fun κ hκ => ?_
    rw [prod_mul_distrib, prod_biUnion (hdisjκ κ hκ), abs_prod]
  have hcard : ∑ κ ∈ ι, |∏ g, lowCoeff (α g.1) (κ g).card| ≤
      ∏ g ∈ F, ((lowSubsets g).card : ℝ) := by
    have h : ∑ κ ∈ ι, |∏ g, lowCoeff (α g.1) (κ g).card| =
        ∏ g : F, ∑ K ∈ lowSubsets g.1, |lowCoeff (α g.1) K.card| := by
      rw [prod_univ_sum]
      exact sum_congr rfl fun κ _ => abs_prod _ _
    rw [h, ← prod_coe_sort F]
    refine prod_le_prod₀ (fun g _ => sum_nonneg fun K _ => abs_nonneg _) fun g _ => ?_
    calc ∑ K ∈ lowSubsets g.1, |lowCoeff (α g.1) K.card| ≤ ∑ _K ∈ lowSubsets g.1, (1 : ℝ) :=
          sum_le_sum fun K _ => abs_lowCoeff_le (hα g.1 g.2) _
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one]
  have hπ0 : ∀ κ ∈ ι, 0 ≤ ∏ p ∈ (Finset.univ : Finset F).biUnion κ, π p := fun κ hκ =>
    prod_nonneg fun p hp => modelWeight_nonneg (hS p (hUS κ hκ hp))
  calc ∑ κ ∈ ι, ∑ e ∈ Ioc A B, (∏ g, lowCoeff (α g.1) (κ g).card) *
        (if (∀ p ∈ S, ¬ p ∣ e) ∧ ∀ p ∈ (Finset.univ : Finset F).biUnion κ,
          e * c ≡ 1 [MOD p] then w e else 0)
      = ∑ κ ∈ ι, (∏ g, lowCoeff (α g.1) (κ g).card) *
          SU ((Finset.univ : Finset F).biUnion κ) := sum_congr rfl fun κ _ => by rw [mul_sum]
    _ ≤ ∑ κ ∈ ι, ((∏ g, lowCoeff (α g.1) (κ g).card) *
          ((∏ p ∈ (Finset.univ : Finset F).biUnion κ, π p) * S0) +
          |(∏ g, lowCoeff (α g.1) (κ g).card)| *
            (δ * ((∏ p ∈ (Finset.univ : Finset F).biUnion κ, π p) * S0) + E)) := by
        refine sum_le_sum fun κ hκ => ?_
        have h := hcomp κ hκ
        have : (∏ g, lowCoeff (α g.1) (κ g).card) * SU ((Finset.univ : Finset F).biUnion κ) -
            (∏ g, lowCoeff (α g.1) (κ g).card) *
              ((∏ p ∈ (Finset.univ : Finset F).biUnion κ, π p) * S0) ≤
            |(∏ g, lowCoeff (α g.1) (κ g).card)| *
              (δ * ((∏ p ∈ (Finset.univ : Finset F).biUnion κ, π p) * S0) + E) := by
          rw [← mul_sub]
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
        linarith
    _ = S0 * (∑ κ ∈ ι, (∏ g, lowCoeff (α g.1) (κ g).card) *
            ∏ p ∈ (Finset.univ : Finset F).biUnion κ, π p) +
          δ * S0 * (∑ κ ∈ ι, |(∏ g, lowCoeff (α g.1) (κ g).card)| *
            ∏ p ∈ (Finset.univ : Finset F).biUnion κ, π p) +
          E * ∑ κ ∈ ι, |(∏ g, lowCoeff (α g.1) (κ g).card)| := by
        simp only [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun κ _ => by ring
    _ ≤ _ := by
        rw [hmodel, habs]
        have := mul_le_mul_of_nonneg_left hcard hE
        linarith
end
end Erdos408
end

section
namespace Erdos408
open Finset Real
noncomputable section
def sideAlpha (c₁: ℝ) (g: Finset ℕ) (d: ℕ): ℝ :=
  chernoffTheta * c₁ * markedWeight {g} (1 / 2) id d / harmonicMass g
def sideModel (g: Finset ℕ) (c: ℕ): ℝ :=
  ∑ p ∈ g, modelWeight c p - ∑ K ∈ g.powersetCard 2, ∏ p ∈ K, modelWeight c p
def sideModelAbs (g: Finset ℕ) (c: ℕ): ℝ :=
  ∑ p ∈ g, modelWeight c p + ∑ K ∈ g.powersetCard 2, ∏ p ∈ K, modelWeight c p
structure SideGroup (g : Finset ℕ) : Prop where
  mass_ge : 1 / 2 ≤ harmonicMass g
  mass_le : harmonicMass g ≤ 4 / 5
  prime : ∀ p ∈ g, p.Prime
  large : ∀ p ∈ g, 100 ≤ p
section Group
variable {g: Finset ℕ} (hg: SideGroup g)
include hg
lemma SideGroup.sum_modelWeight_le (c: ℕ): ∑ p ∈ g, modelWeight c p ≤ 1 := by
  have h : ∀ p ∈ g, modelWeight c p ≤ 100 / 99 * ((1 : ℝ) / p) := by
    intro p hp
    have h100 : (100 : ℝ) ≤ p := by exact_mod_cast hg.large p hp
    unfold modelWeight
    split_ifs
    · positivity
    · rw [div_le_iff₀ (by linarith)]
      field_simp
      linarith
  calc ∑ p ∈ g, modelWeight c p ≤ ∑ p ∈ g, 100 / 99 * ((1 : ℝ) / p) := sum_le_sum h
    _ = 100 / 99 * harmonicMass g := by rw [← mul_sum]; rfl
    _ ≤ 1 := by have := hg.mass_le; linarith
lemma SideGroup.modelWeight_nonneg (c: ℕ): ∀ p ∈ g, 0 ≤ modelWeight c p :=
  fun p hp => Erdos408.modelWeight_nonneg (hg.prime p hp)
lemma SideGroup.sideModel_mem (c: ℕ) :
    0 ≤ sideModel g c ∧ sideModel g c ≤ 1 ∧ (∑ p ∈ g, modelWeight c p) / 2 ≤ sideModel g c := by
  have hμ := hg.sum_modelWeight_le c
  have hμ0 : 0 ≤ ∑ p ∈ g, modelWeight c p := sum_nonneg (hg.modelWeight_nonneg c)
  have he2 := sum_powersetCard_two_prod_le g (hg.modelWeight_nonneg c)
  have he20 : 0 ≤ ∑ K ∈ g.powersetCard 2, ∏ p ∈ K, modelWeight c p :=
    sum_nonneg fun K hK => prod_nonneg fun p hp =>
      hg.modelWeight_nonneg c p ((mem_powersetCard.1 hK).1 hp)
  unfold sideModel
  refine ⟨by nlinarith, by linarith, by nlinarith⟩
lemma SideGroup.sideModelAbs_le (c: ℕ): sideModelAbs g c ≤ 3 / 2 := by
  have hμ := hg.sum_modelWeight_le c
  have hμ0 : 0 ≤ ∑ p ∈ g, modelWeight c p := sum_nonneg (hg.modelWeight_nonneg c)
  have he2 := sum_powersetCard_two_prod_le g (hg.modelWeight_nonneg c)
  unfold sideModelAbs
  nlinarith
lemma SideGroup.sideAlpha_mem {c₁: ℝ} (hc₁: 0 ≤ c₁) (hc₁' : c₁ ≤ 1 / 4) (d: ℕ) :
    0 ≤ sideAlpha c₁ g d ∧ sideAlpha c₁ g d ≤ 1 := by
  obtain ⟨h1, h2⟩ := markedWeight_half_mem hg.mass_ge d
  have hV := hg.mass_ge
  have hθ := chernoffTheta_pos
  have hθ1 := chernoffTheta_le_one
  unfold sideAlpha
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by linarith)]
  calc chernoffTheta * c₁ * markedWeight {g} (1 / 2) id d ≤ 1 * (1 / 4) * 2 := by gcongr
    _ ≤ harmonicMass g := by linarith
lemma SideGroup.one_sub_sideAlpha_mul_le {c₁: ℝ} (hc₁: 0 ≤ c₁) (hc₁' : c₁ ≤ 1 / 4) {c d: ℕ}
    (hcd : ∀ p ∈ g, p ∣ c ↔ p ∣ d) :
    0 ≤ 1 - sideAlpha c₁ g d * sideModel g c ∧
      1 - sideAlpha c₁ g d * sideModel g c ≤
        1 - chernoffTheta * c₁ / 5 * (if primeCount g d = 1 then 1 else 0) := by
  obtain ⟨hα0, hα1⟩ := hg.sideAlpha_mem hc₁ hc₁' d
  obtain ⟨hm0, hm1, hm2⟩ := hg.sideModel_mem c
  refine ⟨by nlinarith, ?_⟩
  split_ifs with h1
  ·
    have hV := hg.mass_le
    have hV' := hg.mass_ge
    have hθ := chernoffTheta_pos
    have hmw : markedWeight {g} (1 / 2) id d = 1 / harmonicMass g := by
      rw [markedWeight_singleton]
      simp only [id, h1]
      norm_num
    have hα : chernoffTheta * c₁ ≤ sideAlpha c₁ g d := by
      have he : sideAlpha c₁ g d = chernoffTheta * c₁ * (1 / harmonicMass g ^ 2) := by
        unfold sideAlpha
        rw [hmw]
        field_simp
      rw [he]
      refine le_mul_of_one_le_right (by positivity) ?_
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hμ : 2 / 5 ≤ ∑ p ∈ g, modelWeight c p := by
      obtain ⟨p₀, hp₀⟩ := card_eq_one.1 h1
      have hp₀g : p₀ ∈ g := (mem_filter.1 (hp₀ ▸ mem_singleton_self p₀)).1
      have hlow : ∀ p ∈ g, (1 : ℝ) / p - (if p = p₀ then (1 : ℝ) / p else 0) ≤
          modelWeight c p := by
        intro p hp
        have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hg.prime p hp).two_le
        by_cases hpp : p = p₀
        · simp only [hpp, ↓reduceIte, sub_self]
          exact hg.modelWeight_nonneg c p₀ hp₀g
        · have hnd : ¬ p ∣ d := by
            intro hpd
            have : p ∈ g.filter (· ∣ d) := mem_filter.2 ⟨hp, hpd⟩
            rw [hp₀] at this
            exact hpp (mem_singleton.1 this)
          have hnc : ¬ p ∣ c := fun h => hnd ((hcd p hp).1 h)
          simp only [hpp, ↓reduceIte, sub_zero, modelWeight, hnc]
          exact one_div_le_one_div_of_le (by linarith) (by linarith)
      have := sum_le_sum hlow
      rw [sum_sub_distrib, sum_ite_eq' g p₀, ite_eq_left hp₀g] at this
      have h100 : (100 : ℝ) ≤ p₀ := by exact_mod_cast hg.large p₀ hp₀g
      have : (1 : ℝ) / p₀ ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) h100
      unfold harmonicMass at hV'
      linarith
    have hm : 1 / 5 ≤ sideModel g c := by linarith
    have := mul_le_mul hα hm (by norm_num) hα0
    linarith
  · nlinarith
end Group
lemma prod_keepPrimes_eq {𝒢: Finset (Finset ℕ)} (hdisj: (𝒢: Set (Finset ℕ)).PairwiseDisjoint id)
    {d : ℕ} (hd : d ≠ 0) (hdP : ∀ p ∈ d.primeFactors, p ∈ 𝒢.biUnion id) :
    ∏ g ∈ 𝒢, keepPrimes g d = d := by
  refine Nat.eq_of_factorization_eq (prod_ne_zero_iff.2 fun g _ => keepPrimes_ne_zero g d) hd
    fun p => ?_
  rw [Nat.factorization_prod fun g _ => keepPrimes_ne_zero g d, Finsupp.coe_finsetSum,
    Finset.sum_apply]
  simp only [factorization_keepPrimes, Finsupp.filter_apply]
  by_cases hp : p ∈ d.primeFactors
  · obtain ⟨g₀, hg₀, hpg₀⟩ := mem_biUnion.1 (hdP p hp)
    rw [sum_eq_single g₀]
    · simp [show p ∈ g₀ from hpg₀]
    · intro g hg hne
      have : p ∉ g := fun hpg => disjoint_left.1 (hdisj hg hg₀ hne) hpg hpg₀
      simp [this]
    · exact fun h => absurd hg₀ h
  · have : d.factorization p = 0 := Finsupp.notMem_support_iff.1 (by
      rwa [Nat.support_factorization])
    rw [this]
    exact sum_eq_zero fun g _ => by split_ifs <;> rfl
lemma sum_prod_keepPrimes_le {𝒢: Finset (Finset ℕ)}
    (hdisj : (𝒢 : Set (Finset ℕ)).PairwiseDisjoint id) {D : Finset ℕ}
    (hD : ∀ d ∈ D, d ≠ 0 ∧ ∀ p ∈ d.primeFactors, p ∈ 𝒢.biUnion id) (Dg : Finset ℕ → Finset ℕ)
    (hDg : ∀ d ∈ D, ∀ g ∈ 𝒢, keepPrimes g d ∈ Dg g) (h : Finset ℕ → ℕ → ℝ)
    (hh : ∀ g ∈ 𝒢, ∀ m ∈ Dg g, 0 ≤ h g m) :
    ∑ d ∈ D, ∏ g ∈ 𝒢, h g (keepPrimes g d) ≤ ∏ g ∈ 𝒢, ∑ m ∈ Dg g, h g m := by
  classical
  rw [← prod_coe_sort 𝒢 (fun g => ∑ m ∈ Dg g, h g m), prod_univ_sum]
  set ι : ℕ → (𝒢 → ℕ) := fun d g => keepPrimes g.1 d
  have hinj : Set.InjOn ι D := by
    intro d hd d' hd' hdd
    rw [← prod_keepPrimes_eq hdisj (hD d hd).1 (hD d hd).2,
      ← prod_keepPrimes_eq hdisj (hD d' hd').1 (hD d' hd').2, ← prod_coe_sort 𝒢,
      ← prod_coe_sort 𝒢]
    exact prod_congr rfl fun g _ => congrFun hdd g
  calc ∑ d ∈ D, ∏ g ∈ 𝒢, h g (keepPrimes g d) = ∑ d ∈ D, ∏ g : 𝒢, h g.1 (ι d g) :=
        sum_congr rfl fun d _ => (prod_coe_sort 𝒢 _).symm
    _ = ∑ κ ∈ D.image ι, ∏ g : 𝒢, h g.1 (κ g) :=
        (sum_image (f := fun κ => ∏ g : 𝒢, h g.1 (κ g)) hinj).symm
    _ ≤ ∑ κ ∈ Fintype.piFinset (fun g : 𝒢 => Dg g.1), ∏ g : 𝒢, h g.1 (κ g) := by
        refine sum_le_sum_of_subset_of_nonneg (fun κ hκ => ?_) fun κ hκ _ =>
          prod_nonneg fun g _ => hh g.1 g.2 _ (Fintype.mem_piFinset.1 hκ g)
        obtain ⟨d, hd, rfl⟩ := mem_image.1 hκ
        exact Fintype.mem_piFinset.2 fun g => hDg d hd g.1 g.2
lemma primeCount_keepPrimes {g: Finset ℕ} (hg: ∀ p ∈ g, p.Prime) {d: ℕ} (hd: d ≠ 0) :
    primeCount g (keepPrimes g d) = primeCount g d := by
  unfold primeCount
  congr 1
  refine filter_congr fun p hp => ?_
  rw [(hg p hp).dvd_iff_one_le_factorization (keepPrimes_ne_zero g d),
    (hg p hp).dvd_iff_one_le_factorization hd, factorization_keepPrimes,
    Finsupp.filter_apply_pos _ _ hp]
end
end Erdos408
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.S2
theorem performed_value_preserving_sign_sum {α: Type*} [Fintype α] [DecidableEq α]
    (performed : Finset α) (value : α → ℕ) :
    (if Set.InjOn value performed then (1 : ℤ) else 0) =
      ∑ σ : Equiv.Perm α,
        if σ.support ⊆ performed ∧ ∀ i, value (σ i) = value i
          then (Equiv.Perm.sign σ : ℤ) else 0 := by
  classical
  let M : Matrix α α ℤ := fun r c =>
    if c ∈ performed then (if r ∈ performed ∧ value r = value c then 1 else 0)
    else if r = c then 1 else 0
  have hdet : (if Set.InjOn value performed then (1 : ℤ) else 0) = M.det := by
    by_cases hv : Set.InjOn value performed
    · have hM : M = 1 := by
        ext r c
        by_cases hc : c ∈ performed
        · have he : (r ∈ performed ∧ value r = value c) ↔ r = c := by
            constructor
            · rintro ⟨hr, he⟩
              exact hv hr hc he
            · rintro rfl
              exact ⟨hc, rfl⟩
          simp only [M, ite_eq_left hc, he, Matrix.one_apply]
        · simp only [M, ite_eq_right hc, Matrix.one_apply]
      simp [hv, hM]
    · change ¬ (∀ r ∈ performed, ∀ c ∈ performed, value r = value c → r = c) at hv
      push Not at hv
      obtain ⟨r, hr, c, hc, he, hrc⟩ := hv
      have hrows : M r = M c := by
        funext k
        by_cases hk : k ∈ performed
        · simp [M, hk, hr, hc, he]
        · have hrk : r ≠ k := by rintro rfl; exact hk hr
          have hck : c ≠ k := by rintro rfl; exact hk hc
          simp [M, hk, hrk, hck]
      simp only [show ¬ Set.InjOn value performed from by
        intro h; exact hrc (h hr hc he), ↓reduceIte]
      exact (Matrix.det_zero_of_row_eq hrc hrows).symm
  let cond (σ : Equiv.Perm α) (i : α) : Prop :=
    if i ∈ performed then σ i ∈ performed ∧ value (σ i) = value i else σ i = i
  have hcond (σ : Equiv.Perm α) : (∀ i, cond σ i) ↔
      σ.support ⊆ performed ∧ ∀ i, value (σ i) = value i := by
    constructor
    · intro h
      constructor
      · intro i hi
        by_contra hn
        have hfix : σ i = i := by simpa only [cond, ite_eq_right hn] using h i
        exact Equiv.Perm.mem_support.mp hi hfix
      · intro i
        by_cases hi : i ∈ performed
        · exact (show σ i ∈ performed ∧ value (σ i) = value i from by
            simpa only [cond, ite_eq_left hi] using h i).2
        · have hfix : σ i = i := by simpa only [cond, ite_eq_right hi] using h i
          rw [hfix]
    · rintro ⟨hs, hv⟩ i
      by_cases hi : i ∈ performed
      · have ho : σ i ∈ performed := by
          by_cases hfix : σ i = i
          · simpa only [hfix] using hi
          · exact hs (Equiv.Perm.apply_mem_support.mpr (Equiv.Perm.mem_support.mpr hfix))
        exact (show cond σ i from by simpa only [cond, ite_eq_left hi] using And.intro ho (hv i))
      · have hfix : σ i = i := Equiv.Perm.notMem_support.mp (fun h => hi (hs h))
        simpa only [cond, ite_eq_right hi] using hfix
  have hentry (σ : Equiv.Perm α) (i : α) :
      M (σ i) i = if cond σ i then (1 : ℤ) else 0 := by
    by_cases hi : i ∈ performed <;> simp only [M, cond, hi, ↓reduceIte]
  have hprod (σ : Equiv.Perm α) :
      (∏ i, M (σ i) i) =
        if σ.support ⊆ performed ∧ ∀ i, value (σ i) = value i then (1 : ℤ) else 0 := by
    by_cases he : σ.support ⊆ performed ∧ ∀ i, value (σ i) = value i
    · have hc := (hcond σ).mpr he
      rw [ite_eq_left he]
      apply Finset.prod_eq_one
      intro i _
      rw [hentry]
      exact ite_eq_left (hc i)
    · have hc : ¬ ∀ i, cond σ i := fun h => he ((hcond σ).mp h)
      obtain ⟨i, hi⟩ := not_forall.mp hc
      rw [ite_eq_right he]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [hentry]
      exact ite_eq_right hi
  calc
    _ = M.det := hdet
    _ = _ := by
      rw [Matrix.det_apply']
      apply Finset.sum_congr rfl
      intro σ _
      rw [hprod]
      split_ifs <;> simp
end Erdos821.S2
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.S2
lemma birthMobius_eq_sign_mul_factorials {a: ℕ} (π: Finset (Finset (Fin a))) :
    birthMobius π = (-1 : ℤ) ^ birthRank π *
      ∏ B ∈ π, ((B.card - 1).factorial : ℤ) := by
  simp only [birthMobius, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, birthRank]
lemma permutationsWithBlocks_sign_sum {a: ℕ} (π: Finset (Finset (Fin a)))
    (hπ : BirthCollection π) :
    (∑ σ ∈ permutationsWithBlocks π, (Equiv.Perm.sign σ : ℤ)) = birthMobius π := by
  have hs (σ : Equiv.Perm (Fin a)) (hσ : σ ∈ permutationsWithBlocks π) :
      (Equiv.Perm.sign σ : ℤ) = (-1 : ℤ) ^ birthRank π := by
    rw [cycleBirthBlocks_sign, (Finset.mem_filter.mp hσ).2]
  calc
    _ = ∑ σ ∈ permutationsWithBlocks π, (-1 : ℤ) ^ birthRank π :=
      Finset.sum_congr rfl hs
    _ = (permutationsWithBlocks π).card * (-1 : ℤ) ^ birthRank π := by simp
    _ = birthMobius π := by
      rw [permutationsWithBlocks_card π hπ, birthMobius_eq_sign_mul_factorials]
      simp only [Nat.cast_prod]
      exact mul_comm _ _
theorem distinct_birth_expansion (a: ℕ) (performed: Finset (Fin a)) (value: Fin a → ℕ) :
    (if Set.InjOn value performed then (1 : ℤ) else 0) =
      ∑ π ∈ Finset.univ.powerset.powerset.filter BirthCollection,
        if birthEvent performed value π then birthMobius π else 0 := by
  let C : Finset (Finset (Finset (Fin a))) :=
    Finset.univ.powerset.powerset.filter BirthCollection
  let term (σ : Equiv.Perm (Fin a)) : ℤ :=
    if σ.support ⊆ performed ∧ ∀ i, value (σ i) = value i
      then (Equiv.Perm.sign σ : ℤ) else 0
  have hmap : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin a))), cycleBirthBlocks σ ∈ C := by
    intro σ _
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr ?_, cycleBirthBlocks_collection σ⟩
    intro B _
    exact Finset.mem_powerset.mpr (Finset.subset_univ _)
  have hterm (π : Finset (Finset (Fin a))) (σ : Equiv.Perm (Fin a))
      (hσ : σ ∈ permutationsWithBlocks π) :
      term σ = if birthEvent performed value π then (Equiv.Perm.sign σ : ℤ) else 0 := by
    have he := cycleBirthBlocks_event σ performed value
    rw [(Finset.mem_filter.mp hσ).2] at he
    simp only [term, ← he]
  have hfiber (π : Finset (Finset (Fin a))) (hπ : π ∈ C) :
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin a) => cycleBirthBlocks σ = π), term σ) =
        if birthEvent performed value π then birthMobius π else 0 := by
    change (∑ σ ∈ permutationsWithBlocks π, term σ) = _
    have hp : BirthCollection π := (Finset.mem_filter.mp hπ).2
    calc
      _ = ∑ σ ∈ permutationsWithBlocks π,
          if birthEvent performed value π then (Equiv.Perm.sign σ : ℤ) else 0 :=
        Finset.sum_congr rfl (hterm π)
      _ = _ := by
        by_cases he : birthEvent performed value π
        · simp only [ite_eq_left he]
          exact permutationsWithBlocks_sign_sum π hp
        · simp only [ite_eq_right he, Finset.sum_const_zero]
  calc
    _ = ∑ σ : Equiv.Perm (Fin a), term σ := by
      refine (performed_value_preserving_sign_sum performed value).trans ?_
      apply Finset.sum_congr rfl
      intro σ _
      by_cases h : σ.support ⊆ performed ∧ ∀ i, value (σ i) = value i
      · simp only [term, ite_eq_left h]
      · simp only [term, ite_eq_right h]
    _ = ∑ π ∈ C,
        ∑ σ ∈ Finset.univ.filter (fun σ => cycleBirthBlocks σ = π), term σ :=
      (Finset.sum_fiberwise_of_maps_to hmap term).symm
    _ = _ := Finset.sum_congr rfl hfiber
end Erdos821.S2
end
end

-- Adapted for Erdős problem 408 from Plasma AI and the authors credited in P408.lean. Distributed under the Apache License, Version 2.0.
