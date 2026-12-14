import Mathlib
import Conjectures.Goldbach.Hildebrand1986SmoothNumbersUniformDickman.DickmanAbel

namespace Conjectures.Goldbach.Hildebrand1986Aux

open Filter MeasureTheory Set Topology
open scoped BigOperators Classical
open OAI.Erdos970.NumberTheoryLean.Dickman

/-! ### Part 3: Smooth counting function, base case y <= x <= y^2, and Hildebrand identity -/

noncomputable def smoothSet (y : ℕ) (x : ℝ) : Finset ℕ :=
  letI := Classical.propDecidable
  (Finset.Icc 1 (Nat.floor x)).filter (fun n : ℕ => ∀ p : ℕ, Nat.Prime p → p ∣ n → p ≤ y)

noncomputable def psiSmooth (y : ℕ) (x : ℝ) : ℝ :=
  ((smoothSet y x).card : ℝ)

lemma psiSmooth_mono (y : ℕ) : Monotone (psiSmooth y) := by
  intro a b hab
  unfold psiSmooth smoothSet
  exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _
    (Finset.Icc_subset_Icc_right (Nat.floor_mono hab)))

lemma psiSmooth_le_self {y : ℕ} {x : ℝ} (hx : 0 ≤ x) : psiSmooth y x ≤ x := by
  have h1 : (smoothSet y x).card ≤ Nat.floor x := by
    calc
      (smoothSet y x).card ≤ (Finset.Icc 1 (Nat.floor x)).card := Finset.card_filter_le _ _
      _ = Nat.floor x := by rw [Nat.card_Icc]; omega
  have h2 : psiSmooth y x ≤ (Nat.floor x : ℝ) := by
    unfold psiSmooth
    exact_mod_cast h1
  exact h2.trans (Nat.floor_le hx)

lemma psiSmooth_nonneg (y : ℕ) (x : ℝ) : 0 ≤ psiSmooth y x :=
  Nat.cast_nonneg _

lemma psiSmooth_first_interval {y : ℕ} {x : ℝ} (hx : (y : ℝ) ≤ x) (hxy2 : x ≤ (y : ℝ) ^ 2) :
    psiSmooth y x =
      (Nat.floor x : ℝ) -
        ∑ p ∈ (Finset.Ioc y (Nat.floor x)).filter Nat.Prime, (Nat.floor (x / (p : ℝ)) : ℝ) := by
  classical
  have hx0 : 0 ≤ x := by linarith [Nat.cast_nonneg (α := ℝ) y]
  let allN : Finset ℕ := Finset.Icc 1 (Nat.floor x)
  let badN : Finset ℕ := allN \ smoothSet y x
  let primes : Finset ℕ := (Finset.Ioc y (Nat.floor x)).filter Nat.Prime
  have hsub : smoothSet y x ⊆ allN := Finset.filter_subset _ _
  have hcard_split : (smoothSet y x).card + badN.card = Nat.floor x := by
    have h : badN.card + (smoothSet y x).card = allN.card := Finset.card_sdiff_add_card_eq_card hsub
    have hall : allN.card = Nat.floor x := by dsimp only [allN]; rw [Nat.card_Icc]; omega
    omega
  let mults : ℕ → Finset ℕ := fun p => (Finset.Icc 1 (Nat.floor (x / (p : ℝ)))).image (fun m => p * m)
  have hbad_eq : badN = primes.biUnion mults := by
    ext n
    simp only [badN, allN, smoothSet, primes, mults, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_Ioc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hn1, hnX⟩, hnot⟩
      have hex : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ y < p := by
        by_contra h
        apply hnot
        refine ⟨⟨hn1, hnX⟩, fun p hp hdvd => ?_⟩
        by_contra hgt
        exact h ⟨p, hp, hdvd, by omega⟩
      obtain ⟨p, hp, ⟨m, rfl⟩, hpy⟩ := hex
      have hm1 : 1 ≤ m := by
        by_contra h0
        have : m = 0 := by omega
        subst this
        omega
      have hp_le : p ≤ Nat.floor x := (Nat.le_mul_of_pos_right p (by omega : 0 < m)).trans hnX
      have hm_le : m ≤ Nat.floor (x / (p : ℝ)) := by
        rw [Nat.le_floor_iff (div_nonneg hx0 (Nat.cast_nonneg p)), le_div_iff₀ (by exact_mod_cast hp.pos)]
        have hpm : ((p * m : ℕ) : ℝ) ≤ x := (Nat.le_floor_iff hx0).mp hnX
        push_cast at hpm
        linarith
      exact ⟨p, ⟨⟨hpy, hp_le⟩, hp⟩, m, ⟨hm1, hm_le⟩, rfl⟩
    · rintro ⟨p, ⟨⟨hpy, _⟩, hp⟩, m, ⟨hm1, hm_le⟩, rfl⟩
      have hpm_le : p * m ≤ Nat.floor x := by
        rw [Nat.le_floor_iff hx0]
        have h1 : (m : ℝ) ≤ x / (p : ℝ) := (Nat.le_floor_iff (div_nonneg hx0 (Nat.cast_nonneg p))).mp hm_le
        have h2 := (le_div_iff₀ (by exact_mod_cast hp.pos : (0 : ℝ) < p)).mp h1
        push_cast
        linarith
      refine ⟨⟨Nat.mul_pos hp.pos (by omega), hpm_le⟩, fun h => ?_⟩
      have hle := h.2 p hp (dvd_mul_right p m)
      omega
  have hdisj : Set.PairwiseDisjoint (primes : Set ℕ) mults := by
    intro p₁ hp₁ p₂ hp₂ hne
    change Disjoint (mults p₁) (mults p₂)
    rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    obtain ⟨h1_ioc, h1_pr⟩ := Finset.mem_filter.mp hp₁
    obtain ⟨h2_ioc, h2_pr⟩ := Finset.mem_filter.mp hp₂
    obtain ⟨m₁, hm₁, rfl⟩ := Finset.mem_image.mp hn₁
    obtain ⟨m₂, hm₂, heq⟩ := Finset.mem_image.mp hn₂
    have hcop : Nat.Coprime p₁ p₂ := (Nat.coprime_primes h1_pr h2_pr).mpr hne
    have hp₂_dvd : p₂ ∣ p₁ * m₁ := ⟨m₂, heq.symm⟩
    have hp₁p₂_dvd : p₁ * p₂ ∣ p₁ * m₁ := hcop.mul_dvd_of_dvd_of_dvd (dvd_mul_right p₁ m₁) hp₂_dvd
    have hm1_pos : 0 < m₁ := (Finset.mem_Icc.mp hm₁).1
    have hle_prod : p₁ * p₂ ≤ p₁ * m₁ := Nat.le_of_dvd (Nat.mul_pos h1_pr.pos hm1_pos) hp₁p₂_dvd
    have hpm_le_x : ((p₁ * m₁ : ℕ) : ℝ) ≤ x := by
      have hm_le := (Nat.le_floor_iff (div_nonneg hx0 (Nat.cast_nonneg p₁))).mp (Finset.mem_Icc.mp hm₁).2
      have := (le_div_iff₀ (by exact_mod_cast h1_pr.pos : (0 : ℝ) < p₁)).mp hm_le
      push_cast
      linarith
    have hy_lt1 : y < p₁ := (Finset.mem_Ioc.mp h1_ioc).1
    have hy_lt2 : y < p₂ := (Finset.mem_Ioc.mp h2_ioc).1
    have hy2_lt : y ^ 2 < p₁ * p₂ := by
      rw [sq]
      exact Nat.mul_lt_mul'' hy_lt1 hy_lt2
    have hreal_lt : (y : ℝ) ^ 2 < ((p₁ * p₂ : ℕ) : ℝ) := by exact_mod_cast hy2_lt
    have hreal_le : ((p₁ * p₂ : ℕ) : ℝ) ≤ ((p₁ * m₁ : ℕ) : ℝ) := by exact_mod_cast hle_prod
    linarith
  have hbad_card : badN.card = ∑ p ∈ primes, Nat.floor (x / (p : ℝ)) := by
    rw [hbad_eq, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_pr := (Finset.mem_filter.mp hp).2
    dsimp only [mults]
    rw [Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hp_pr.pos h), Nat.card_Icc]
    omega
  have hcast : psiSmooth y x + (∑ p ∈ primes, (Nat.floor (x / (p : ℝ)) : ℝ)) = (Nat.floor x : ℝ) := by
    unfold psiSmooth
    rw [← Nat.cast_sum, ← hbad_card]
    exact_mod_cast hcard_split
  linarith

lemma geom_tail_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 3 / 4) (M : ℕ) :
    ∑ m ∈ Finset.Icc 2 M, r ^ m ≤ 4 * r ^ 2 := by
  have hlt1 : r < 1 := by linarith
  have hsub : Finset.Icc 2 M ⊆ (Finset.range (M + 1)).image (fun j => j + 2) := by
    intro m hm
    obtain ⟨h2, hM⟩ := Finset.mem_Icc.mp hm
    exact Finset.mem_image.mpr ⟨m - 2, Finset.mem_range.mpr (by omega), by omega⟩
  have h1 : (∑ m ∈ Finset.Icc 2 M, r ^ m) ≤ ∑ j ∈ Finset.range (M + 1), r ^ (j + 2) := by
    calc
      ∑ m ∈ Finset.Icc 2 M, r ^ m
          ≤ ∑ m ∈ (Finset.range (M + 1)).image (fun j => j + 2), r ^ m :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => pow_nonneg hr0 _)
      _ = ∑ j ∈ Finset.range (M + 1), r ^ (j + 2) :=
            Finset.sum_image (fun _ _ _ _ h => by omega)
  have h2 : (∑ j ∈ Finset.range (M + 1), r ^ (j + 2)) = r ^ 2 * ∑ j ∈ Finset.range (M + 1), r ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add, mul_comm]
  have hgeom : (∑ j ∈ Finset.range (M + 1), r ^ j) ≤ 1 / (1 - r) := by
    rw [geom_sum_eq hlt1.ne]
    have hden : 0 < 1 - r := by linarith
    have hrew : (r ^ (M + 1) - 1) / (r - 1) = (1 - r ^ (M + 1)) / (1 - r) := by
      have : r - 1 ≠ 0 := by linarith
      field_simp [this, hden.ne']
      ring
    rw [hrew]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 (M + 1)]) hden.le
  have hinv : 1 / (1 - r) ≤ 4 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  calc
    ∑ m ∈ Finset.Icc 2 M, r ^ m ≤ r ^ 2 * ∑ j ∈ Finset.range (M + 1), r ^ j := h1.trans_eq h2
    _ ≤ r ^ 2 * 4 := mul_le_mul_of_nonneg_left (hgeom.trans hinv) (sq_nonneg r)
    _ = 4 * r ^ 2 := by ring

lemma sum_nat_rpow_neg_nine_eighths_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 2 N, (n : ℝ) ^ (-(9 / 8 : ℝ)) ≤ 8 := by
  have hstep : ∀ n : ℕ, 2 ≤ n →
      (n : ℝ) ^ (-(9 / 8 : ℝ)) ≤ ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), t ^ (-(9 / 8 : ℝ)) := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - 1)
    have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : n - 1 ≤ n)
    have hcont : ContinuousOn (fun t : ℝ => t ^ (-(9 / 8 : ℝ))) (Set.uIcc ((n - 1 : ℕ) : ℝ) (n : ℝ)) := by
      rw [Set.uIcc_of_le hle]
      exact ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (by linarith [ht.1])
    have hmono : ∫ _t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), (n : ℝ) ^ (-(9 / 8 : ℝ)) ≤
        ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), t ^ (-(9 / 8 : ℝ)) := by
      refine intervalIntegral.integral_mono_on hle intervalIntegrable_const hcont.intervalIntegrable fun t ht => ?_
      exact Real.rpow_le_rpow_of_nonpos (by linarith [ht.1]) ht.2 (by norm_num)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hsub : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      ring
    rwa [hsub, one_mul] at hmono
  have hsum_int : ∀ m : ℕ,
      (∑ n ∈ Finset.Icc 2 (m + 1), (n : ℝ) ^ (-(9 / 8 : ℝ))) ≤
        ∫ t in (1 : ℝ)..((m + 1 : ℕ) : ℝ), t ^ (-(9 / 8 : ℝ)) := by
    intro m
    induction m with
    | zero =>
      simp
    | succ m ih =>
      have hsplit : Finset.Icc 2 (m + 2) = insert (m + 2) (Finset.Icc 2 (m + 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 2 ∉ Finset.Icc 2 (m + 1) := by simp
      rw [hsplit, Finset.sum_insert hnot]
      have hlast := hstep (m + 2) (by omega)
      have hsub1 : (m + 2 - 1 : ℕ) = m + 1 := by omega
      rw [hsub1] at hlast
      have hc1 : ContinuousOn (fun t : ℝ => t ^ (-(9 / 8 : ℝ))) (Set.uIcc (1 : ℝ) ((m + 1 : ℕ) : ℝ)) := by
        rw [Set.uIcc_of_le (by exact_mod_cast (by omega : 1 ≤ m + 1))]
        exact ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (by linarith [ht.1])
      have hc2 : ContinuousOn (fun t : ℝ => t ^ (-(9 / 8 : ℝ))) (Set.uIcc ((m + 1 : ℕ) : ℝ) ((m + 2 : ℕ) : ℝ)) := by
        rw [Set.uIcc_of_le (by exact_mod_cast (by omega : m + 1 ≤ m + 2))]
        exact ContinuousOn.rpow_const continuousOn_id fun t ht => by
          have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
          exact Or.inl (by linarith [ht.1])
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hc1.intervalIntegrable (μ := volume)) (hc2.intervalIntegrable (μ := volume))
      linarith
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · simp
  · have hN_eq : N = (N - 1) + 1 := by omega
    have hle_int : (∑ n ∈ Finset.Icc 2 N, (n : ℝ) ^ (-(9 / 8 : ℝ))) ≤
        ∫ t in (1 : ℝ)..(N : ℝ), t ^ (-(9 / 8 : ℝ)) := by
      have h := hsum_int (N - 1)
      rwa [← hN_eq] at h
    have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
    have hint_val : (∫ t in (1 : ℝ)..(N : ℝ), t ^ (-(9 / 8 : ℝ))) = 8 * (1 - (N : ℝ) ^ (-(1 / 8 : ℝ))) := by
      let G : ℝ → ℝ := fun t => -8 * t ^ (-(1 / 8 : ℝ))
      have hd : ∀ t ∈ Set.uIcc (1 : ℝ) (N : ℝ), HasDerivAt G (t ^ (-(9 / 8 : ℝ))) t := by
        intro t ht
        rw [Set.uIcc_of_le h1N] at ht
        have ht0 : 0 < t := by linarith [ht.1]
        have h := (Real.hasDerivAt_rpow_const (p := -(1 / 8 : ℝ)) (Or.inl ht0.ne')).const_mul (-8)
        have hval : -8 * (-(1 / 8 : ℝ) * t ^ (-(1 / 8 : ℝ) - 1)) = t ^ (-(9 / 8 : ℝ)) := by
          have : -(1 / 8 : ℝ) - 1 = -(9 / 8 : ℝ) := by norm_num
          rw [this]; ring
        rwa [hval] at h
      have hc : ContinuousOn (fun t : ℝ => t ^ (-(9 / 8 : ℝ))) (Set.uIcc (1 : ℝ) (N : ℝ)) := by
        rw [Set.uIcc_of_le h1N]
        exact ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (by linarith [ht.1])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
      dsimp only [G]
      rw [Real.one_rpow]
      ring
    have hnn : 0 ≤ (N : ℝ) ^ (-(1 / 8 : ℝ)) := Real.rpow_nonneg (by positivity) _
    linarith

lemma sum_proper_prime_powers_rpow_le (X : ℕ) :
    ∑ k ∈ (Finset.Icc 1 X).filter (fun k => ¬ k.Prime ∧ ArithmeticFunction.vonMangoldt k ≠ 0),
        (k : ℝ) ^ (-(9 / 16 : ℝ)) ≤ 32 := by
  classical
  let badK : Finset ℕ := (Finset.Icc 1 X).filter (fun k => ¬ k.Prime ∧ ArithmeticFunction.vonMangoldt k ≠ 0)
  let M : ℕ := max 2 (Nat.log 2 X + 1)
  let box : Finset (ℕ × ℕ) := Finset.Icc 2 X ×ˢ Finset.Icc 2 M
  let powMap : ℕ × ℕ → ℕ := fun pm => pm.1 ^ pm.2
  have hsub : badK ⊆ box.image powMap := by
    intro k hk
    obtain ⟨hi, hnp, hne⟩ := Finset.mem_filter.mp hk
    obtain ⟨_, hkX⟩ := Finset.mem_Icc.mp hi
    have hpp : IsPrimePow k := by
      by_contra h
      exact hne (ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h)
    obtain ⟨p, m, hp_nat, hm_pos, hpm⟩ := hpp
    have hp : p.Prime := Nat.prime_iff.mpr hp_nat
    have hm2 : 2 ≤ m := by
      by_contra hlt
      have hm1 : m = 1 := by omega
      rw [hm1, pow_one] at hpm
      exact hnp (hpm ▸ hp)
    have hp_le : p ≤ X := by
      calc
        p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ m := Nat.pow_le_pow_right hp.pos (by omega)
        _ = k := hpm
        _ ≤ X := hkX
    have hm_le : m ≤ M := by
      have h2m : 2 ^ m ≤ X := by
        calc
          2 ^ m ≤ p ^ m := Nat.pow_le_pow_left hp.two_le m
          _ = k := hpm
          _ ≤ X := hkX
      have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2) h2m
      dsimp only [M]
      omega
    exact Finset.mem_image.mpr
      ⟨(p, m), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hp_le⟩, Finset.mem_Icc.mpr ⟨hm2, hm_le⟩⟩, hpm⟩
  have hstep1 : (∑ k ∈ badK, (k : ℝ) ^ (-(9 / 16 : ℝ))) ≤
      ∑ pm ∈ box, ((pm.1 : ℝ) ^ (-(9 / 16 : ℝ))) ^ pm.2 := by
    calc
      ∑ k ∈ badK, (k : ℝ) ^ (-(9 / 16 : ℝ))
          ≤ ∑ k ∈ box.image powMap, (k : ℝ) ^ (-(9 / 16 : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ ≤ ∑ pm ∈ box, (powMap pm : ℝ) ^ (-(9 / 16 : ℝ)) :=
            Finset.sum_image_le_of_nonneg (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = ∑ pm ∈ box, ((pm.1 : ℝ) ^ (-(9 / 16 : ℝ))) ^ pm.2 := by
            refine Finset.sum_congr rfl fun pm _ => ?_
            have h1 : (powMap pm : ℝ) = (pm.1 : ℝ) ^ (pm.2 : ℕ) := Nat.cast_pow pm.1 pm.2
            rw [h1, ← Real.rpow_natCast (pm.1 : ℝ) pm.2, ← Real.rpow_mul (Nat.cast_nonneg pm.1),
              mul_comm (pm.2 : ℝ), Real.rpow_mul (Nat.cast_nonneg pm.1), Real.rpow_natCast]
  rw [Finset.sum_product] at hstep1
  have hinner : ∀ n ∈ Finset.Icc 2 X,
      (∑ m ∈ Finset.Icc 2 M, ((n : ℝ) ^ (-(9 / 16 : ℝ))) ^ m) ≤ 4 * (n : ℝ) ^ (-(9 / 8 : ℝ)) := by
    intro n hn
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    have hr0 : 0 ≤ (n : ℝ) ^ (-(9 / 16 : ℝ)) := Real.rpow_nonneg hn0.le _
    have hr_le : (n : ℝ) ^ (-(9 / 16 : ℝ)) ≤ 3 / 4 := by
      have h1 : (n : ℝ) ^ (-(9 / 16 : ℝ)) ≤ (2 : ℝ) ^ (-(9 / 16 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hn2 (by norm_num)
      have h2 : (2 : ℝ) ^ (-(9 / 16 : ℝ)) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have h3 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
        have hsq : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(1 / 2 : ℝ))]
      exact h1.trans (h2.trans h3)
    have hgeom := geom_tail_sum_le hr0 hr_le M
    have hsq : ((n : ℝ) ^ (-(9 / 16 : ℝ))) ^ 2 = (n : ℝ) ^ (-(9 / 8 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
      norm_num
    rwa [hsq] at hgeom
  have hstep2 : (∑ n ∈ Finset.Icc 2 X, ∑ m ∈ Finset.Icc 2 M, ((n : ℝ) ^ (-(9 / 16 : ℝ))) ^ m) ≤
      4 * ∑ n ∈ Finset.Icc 2 X, (n : ℝ) ^ (-(9 / 8 : ℝ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hinner
  have hstep3 := sum_nat_rpow_neg_nine_eighths_le X
  linarith

lemma prime_powers_recip_tail {y : ℕ} (hy : 16 ≤ y) (X : ℕ) :
    ∑ k ∈ (Finset.Ioc y X).filter (fun k => ¬ k.Prime),
        ArithmeticFunction.vonMangoldt k * (1 / ((k : ℝ) * Real.log (k : ℝ))) ≤
      96 / Real.log (y : ℝ) := by
  classical
  let badK : Finset ℕ := (Finset.Icc 1 X).filter (fun k => ¬ k.Prime ∧ ArithmeticFunction.vonMangoldt k ≠ 0)
  have hyR : (16 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  have hy0 : (0 : ℝ) < (y : ℝ) := by linarith
  have hly : 0 < Real.log (y : ℝ) := Real.log_pos (by linarith)
  have hpow_le : (y : ℝ) ^ (-(7 / 16 : ℝ)) ≤ 3 / Real.log (y : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy0 (7 / 16 : ℝ))
    rw [Real.log_rpow hy0] at h1
    have h2 : Real.log (y : ℝ) ≤ 3 * (y : ℝ) ^ (7 / 16 : ℝ) := by linarith
    rw [Real.rpow_neg hy0.le, ← one_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hy0 _) hly]
    linarith
  have hsum_eq :
      (∑ k ∈ (Finset.Ioc y X).filter (fun k => ¬ k.Prime),
        ArithmeticFunction.vonMangoldt k * (1 / ((k : ℝ) * Real.log (k : ℝ)))) ≤
      ∑ k ∈ badK, (y : ℝ) ^ (-(7 / 16 : ℝ)) * (k : ℝ) ^ (-(9 / 16 : ℝ)) := by
    let S1 : Finset ℕ := (Finset.Ioc y X).filter (fun k => ¬ k.Prime ∧ ArithmeticFunction.vonMangoldt k ≠ 0)
    have h1 : (∑ k ∈ (Finset.Ioc y X).filter (fun k => ¬ k.Prime),
          ArithmeticFunction.vonMangoldt k * (1 / ((k : ℝ) * Real.log (k : ℝ)))) =
        ∑ k ∈ S1, ArithmeticFunction.vonMangoldt k * (1 / ((k : ℝ) * Real.log (k : ℝ))) := by
      refine (Finset.sum_subset ?_ ?_).symm
      · intro k hk
        obtain ⟨hi, hnp, _⟩ := Finset.mem_filter.mp hk
        exact Finset.mem_filter.mpr ⟨hi, hnp⟩
      · intro k hk hnot
        obtain ⟨hi, hnp⟩ := Finset.mem_filter.mp hk
        have h0 : ArithmeticFunction.vonMangoldt k = 0 := by
          by_contra hne
          exact hnot (Finset.mem_filter.mpr ⟨hi, hnp, hne⟩)
        rw [h0, zero_mul]
    rw [h1]
    have hsub : S1 ⊆ badK := by
      intro k hk
      obtain ⟨hi, hnp, hne⟩ := Finset.mem_filter.mp hk
      obtain ⟨hky, hkX⟩ := Finset.mem_Ioc.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hkX⟩, hnp, hne⟩
    have h2 : (∑ k ∈ S1, ArithmeticFunction.vonMangoldt k * (1 / ((k : ℝ) * Real.log (k : ℝ)))) ≤
        ∑ k ∈ S1, (y : ℝ) ^ (-(7 / 16 : ℝ)) * (k : ℝ) ^ (-(9 / 16 : ℝ)) := by
      refine Finset.sum_le_sum fun k hk => ?_
      obtain ⟨hi, _, _⟩ := Finset.mem_filter.mp hk
      have hky : y < k := (Finset.mem_Ioc.mp hi).1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hlogk : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
      have hle1 : ArithmeticFunction.vonMangoldt k * (1 / ((k : ℝ) * Real.log (k : ℝ))) ≤ 1 / (k : ℝ) := by
        calc
          ArithmeticFunction.vonMangoldt k * (1 / ((k : ℝ) * Real.log (k : ℝ)))
              ≤ Real.log (k : ℝ) * (1 / ((k : ℝ) * Real.log (k : ℝ))) :=
                mul_le_mul_of_nonneg_right ArithmeticFunction.vonMangoldt_le_log (by positivity)
          _ = 1 / (k : ℝ) := by field_simp [hk_pos.ne', hlogk.ne']
      have hle2 : 1 / (k : ℝ) = (k : ℝ) ^ (-(7 / 16 : ℝ)) * (k : ℝ) ^ (-(9 / 16 : ℝ)) := by
        rw [← Real.rpow_add hk_pos]
        have : -(7 / 16 : ℝ) + -(9 / 16 : ℝ) = -1 := by norm_num
        rw [this, Real.rpow_neg_one, one_div]
      have hle3 : (k : ℝ) ^ (-(7 / 16 : ℝ)) ≤ (y : ℝ) ^ (-(7 / 16 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hy0 (by exact_mod_cast hky.le) (by norm_num)
      calc
        ArithmeticFunction.vonMangoldt k * (1 / ((k : ℝ) * Real.log (k : ℝ)))
            ≤ 1 / (k : ℝ) := hle1
        _ = (k : ℝ) ^ (-(7 / 16 : ℝ)) * (k : ℝ) ^ (-(9 / 16 : ℝ)) := hle2
        _ ≤ (y : ℝ) ^ (-(7 / 16 : ℝ)) * (k : ℝ) ^ (-(9 / 16 : ℝ)) :=
              mul_le_mul_of_nonneg_right hle3 (Real.rpow_nonneg hk_pos.le _)
    exact h2.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
  rw [← Finset.mul_sum] at hsum_eq
  have h32 := sum_proper_prime_powers_rpow_le X
  calc
    _ ≤ (y : ℝ) ^ (-(7 / 16 : ℝ)) * ∑ k ∈ badK, (k : ℝ) ^ (-(9 / 16 : ℝ)) := hsum_eq
    _ ≤ (3 / Real.log (y : ℝ)) * 32 := mul_le_mul hpow_le h32 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    _ = 96 / Real.log (y : ℝ) := by ring

lemma prime_powers_three_quarters_tail (X : ℕ) :
    ∑ k ∈ (Finset.Icc 1 X).filter (fun k => ¬ k.Prime),
        ArithmeticFunction.vonMangoldt k * (k : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 512 := by
  classical
  let badK : Finset ℕ := (Finset.Icc 1 X).filter (fun k => ¬ k.Prime ∧ ArithmeticFunction.vonMangoldt k ≠ 0)
  have h1 : (∑ k ∈ (Finset.Icc 1 X).filter (fun k => ¬ k.Prime),
        ArithmeticFunction.vonMangoldt k * (k : ℝ) ^ (-(3 / 4 : ℝ))) =
      ∑ k ∈ badK, ArithmeticFunction.vonMangoldt k * (k : ℝ) ^ (-(3 / 4 : ℝ)) := by
    refine (Finset.sum_subset ?_ ?_).symm
    · intro k hk
      obtain ⟨hi, hnp, _⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨hi, hnp⟩
    · intro k hk hnot
      obtain ⟨hi, hnp⟩ := Finset.mem_filter.mp hk
      have h0 : ArithmeticFunction.vonMangoldt k = 0 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨hi, hnp, hne⟩)
      rw [h0, zero_mul]
  rw [h1]
  have h2 : (∑ k ∈ badK, ArithmeticFunction.vonMangoldt k * (k : ℝ) ^ (-(3 / 4 : ℝ))) ≤
      16 * ∑ k ∈ badK, (k : ℝ) ^ (-(9 / 16 : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    obtain ⟨hi, _, _⟩ := Finset.mem_filter.mp hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hi).1
    have hlog_le : Real.log (k : ℝ) ≤ 16 * (k : ℝ) ^ (3 / 16 : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hk_pos (3 / 16 : ℝ))
      rw [Real.log_rpow hk_pos] at h
      have hnn : 0 ≤ (k : ℝ) ^ (3 / 16 : ℝ) := Real.rpow_nonneg hk_pos.le _
      linarith only [h, hnn]
    calc
      ArithmeticFunction.vonMangoldt k * (k : ℝ) ^ (-(3 / 4 : ℝ))
          ≤ Real.log (k : ℝ) * (k : ℝ) ^ (-(3 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_right ArithmeticFunction.vonMangoldt_le_log (Real.rpow_nonneg hk_pos.le _)
      _ ≤ (16 * (k : ℝ) ^ (3 / 16 : ℝ)) * (k : ℝ) ^ (-(3 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_right hlog_le (Real.rpow_nonneg hk_pos.le _)
      _ = 16 * ((k : ℝ) ^ (3 / 16 : ℝ) * (k : ℝ) ^ (-(3 / 4 : ℝ))) := by ring
      _ = 16 * (k : ℝ) ^ (-(9 / 16 : ℝ)) := by rw [← Real.rpow_add hk_pos]; norm_num
  have h32 := sum_proper_prime_powers_rpow_le X
  linarith

lemma base_case_alpha_error {C₁ : ℝ}
    (hC₁ : 1 ≤ C₁) (hpsi : ∀ t : ℝ, 1 ≤ t → |psiReal t - t| ≤ C₁ * t ^ (5 / 8 : ℝ)) :
    ∀ y : ℕ, 16 ≤ y → ∀ x : ℝ, (y : ℝ) ≤ x → x ≤ (y : ℝ) ^ 2 →
      |psiSmooth y x / (x * rho (Real.log x / Real.log (y : ℝ))) - 1| ≤
        (50 * C₁ + 400) / Real.log (y : ℝ) := by
  classical
  intro y hy x hx hxy2
  have hyR : (16 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  have hy0 : (0 : ℝ) < (y : ℝ) := by linarith
  have hx0 : 0 < x := by linarith
  have hly : 0 < Real.log (y : ℝ) := Real.log_pos (by linarith)
  have hly1 : (1 : ℝ) ≤ Real.log (y : ℝ) := by
    have he : Real.exp 1 ≤ (y : ℝ) := by linarith [Real.exp_one_lt_d9]
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
  let u : ℝ := Real.log x / Real.log (y : ℝ)
  have hu1 : 1 ≤ u := (one_le_div hly).mpr (Real.log_le_log hy0 hx)
  have hu2 : u ≤ 2 := by
    rw [div_le_iff₀ hly]
    have h1 := Real.log_le_log hx0 hxy2
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  have hrho_eq : rho u = 1 - Real.log u := rho_first_interval hu1 hu2
  have hrho_ge : (3 / 10 : ℝ) ≤ rho u := by
    rw [hrho_eq]
    have hlu : Real.log u ≤ Real.log 2 := Real.log_le_log (by linarith) hu2
    linarith [Real.log_two_lt_d9]
  let primes : Finset ℕ := (Finset.Ioc y (Nat.floor x)).filter Nat.Prime
  have hbuch := psiSmooth_first_interval hx hxy2
  have hpi_le : (primes.card : ℝ) ≤ (C₁ + 1) * x / Real.log (y : ℝ) := by
    have hlog_sum : (primes.card : ℝ) * Real.log (y : ℝ) ≤ psiReal x := by
      have h1 : (primes.card : ℝ) * Real.log (y : ℝ) ≤
          ∑ p ∈ primes, ArithmeticFunction.vonMangoldt p := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨hi, hpr⟩ := Finset.mem_filter.mp hp
        have hpy : y < p := (Finset.mem_Ioc.mp hi).1
        rw [ArithmeticFunction.vonMangoldt_apply_prime hpr]
        exact Real.log_le_log hy0 (by exact_mod_cast hpy.le)
      have hsub : primes ⊆ Finset.range (Nat.floor x + 1) := by
        intro p hp
        have hle := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
        exact Finset.mem_range.mpr (by omega)
      exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg))
    have hpsi_ub : psiReal x ≤ (C₁ + 1) * x := by
      have h := (abs_le.mp (hpsi x (by linarith))).2
      have hpow : x ^ (5 / 8 : ℝ) ≤ x :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num : (5 / 8 : ℝ) ≤ 1)).trans_eq (Real.rpow_one x)
      nlinarith
    exact (le_div_iff₀ hly).mpr (hlog_sum.trans hpsi_ub)
  have hfloor_err :
      |(∑ p ∈ primes, (Nat.floor (x / (p : ℝ)) : ℝ)) - x * ∑ p ∈ primes, 1 / (p : ℝ)| ≤ (primes.card : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ p ∈ primes, |(Nat.floor (x / (p : ℝ)) : ℝ) - x * (1 / (p : ℝ))|
          ≤ ∑ _p ∈ primes, (1 : ℝ) := by
            refine Finset.sum_le_sum fun p _ => ?_
            have h1 : (Nat.floor (x / (p : ℝ)) : ℝ) ≤ x / (p : ℝ) := Nat.floor_le (by positivity)
            have h2 : x / (p : ℝ) - 1 < (Nat.floor (x / (p : ℝ)) : ℝ) := by linarith [Nat.lt_floor_add_one (x / (p : ℝ))]
            rw [mul_one_div, abs_le]
            constructor <;> linarith
      _ = (primes.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hrecip_eq : (∑ p ∈ primes, 1 / (p : ℝ)) =
      (∑ k ∈ Finset.Ioc y (Nat.floor x),
        ArithmeticFunction.vonMangoldt k * (1 / ((k : ℝ) * Real.log (k : ℝ)))) -
      (∑ k ∈ (Finset.Ioc y (Nat.floor x)).filter (fun k => ¬ k.Prime),
        ArithmeticFunction.vonMangoldt k * (1 / ((k : ℝ) * Real.log (k : ℝ)))) := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.Ioc y (Nat.floor x)) Nat.Prime
      (fun k => ArithmeticFunction.vonMangoldt k * (1 / ((k : ℝ) * Real.log (k : ℝ))))).symm
    have hpr_eq : (∑ k ∈ primes, ArithmeticFunction.vonMangoldt k * (1 / ((k : ℝ) * Real.log (k : ℝ)))) =
        ∑ p ∈ primes, 1 / (p : ℝ) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpr := (Finset.mem_filter.mp hp).2
      have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
      have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hpr.one_lt)
      rw [ArithmeticFunction.vonMangoldt_apply_prime hpr]
      field_simp [hp0.ne', hlp.ne']
    dsimp only [primes] at hpr_eq ⊢
    linarith
  have habel := abel_inv_t_log_error hC₁ hpsi hyR hx
  rw [Nat.floor_natCast] at habel
  have hpp := prime_powers_recip_tail hy (Nat.floor x)
  have hpp_nn : 0 ≤ ∑ k ∈ (Finset.Ioc y (Nat.floor x)).filter (fun k => ¬ k.Prime),
      ArithmeticFunction.vonMangoldt k * (1 / ((k : ℝ) * Real.log (k : ℝ))) :=
    Finset.sum_nonneg fun k hk => by
      have hk2 : 1 < k := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hk).1).1; omega
      have hlk : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk2.le)
      exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  have hrecip_err : |(∑ p ∈ primes, 1 / (p : ℝ)) - Real.log u| ≤ (12 * C₁ + 96) / Real.log (y : ℝ) := by
    rw [hrecip_eq]
    have htri := abs_sub
      ((∑ k ∈ Finset.Ioc y (Nat.floor x),
          ArithmeticFunction.vonMangoldt k * (1 / ((k : ℝ) * Real.log (k : ℝ)))) - Real.log u)
      (∑ k ∈ (Finset.Ioc y (Nat.floor x)).filter (fun k => ¬ k.Prime),
        ArithmeticFunction.vonMangoldt k * (1 / ((k : ℝ) * Real.log (k : ℝ))))
    have hrew : (∑ k ∈ Finset.Ioc y (Nat.floor x),
          ArithmeticFunction.vonMangoldt k * (1 / ((k : ℝ) * Real.log (k : ℝ)))) -
        (∑ k ∈ (Finset.Ioc y (Nat.floor x)).filter (fun k => ¬ k.Prime),
          ArithmeticFunction.vonMangoldt k * (1 / ((k : ℝ) * Real.log (k : ℝ)))) - Real.log u =
        ((∑ k ∈ Finset.Ioc y (Nat.floor x),
          ArithmeticFunction.vonMangoldt k * (1 / ((k : ℝ) * Real.log (k : ℝ)))) - Real.log u) -
        (∑ k ∈ (Finset.Ioc y (Nat.floor x)).filter (fun k => ¬ k.Prime),
          ArithmeticFunction.vonMangoldt k * (1 / ((k : ℝ) * Real.log (k : ℝ)))) := by ring
    rw [abs_of_nonneg hpp_nn] at htri
    rw [hrew]
    dsimp only [u] at htri ⊢
    have hsum12 : 12 * C₁ / Real.log (y : ℝ) + 96 / Real.log (y : ℝ) = (12 * C₁ + 96) / Real.log (y : ℝ) := by ring
    linarith only [htri, habel, hpp, hsum12]
  have hpsi_main_err : |psiSmooth y x - x * rho u| ≤ (13 * C₁ + 98) * x / Real.log (y : ℝ) := by
    rw [hbuch, hrho_eq]
    have hrew : ((Nat.floor x : ℝ) - ∑ p ∈ primes, (Nat.floor (x / (p : ℝ)) : ℝ)) - x * (1 - Real.log u) =
        ((Nat.floor x : ℝ) - x) -
          ((∑ p ∈ primes, (Nat.floor (x / (p : ℝ)) : ℝ)) - x * ∑ p ∈ primes, 1 / (p : ℝ)) -
          x * ((∑ p ∈ primes, 1 / (p : ℝ)) - Real.log u) := by ring
    rw [hrew]
    have hflx : |(Nat.floor x : ℝ) - x| ≤ 1 := by
      have h1 : (Nat.floor x : ℝ) ≤ x := Nat.floor_le hx0.le
      have h2 : x - 1 < (Nat.floor x : ℝ) := by linarith [Nat.lt_floor_add_one x]
      rw [abs_le]
      constructor <;> linarith
    have h1_le : (1 : ℝ) ≤ x / Real.log (y : ℝ) := by
      rw [one_le_div hly]
      have hly_le : Real.log (y : ℝ) ≤ (y : ℝ) := by linarith [Real.log_le_sub_one_of_pos hy0]
      linarith
    have hx_err : |x * ((∑ p ∈ primes, 1 / (p : ℝ)) - Real.log u)| ≤ (12 * C₁ + 96) * x / Real.log (y : ℝ) := by
      rw [abs_mul, abs_of_pos hx0]
      have h := mul_le_mul_of_nonneg_left hrecip_err hx0.le
      have heq : x * ((12 * C₁ + 96) / Real.log (y : ℝ)) = (12 * C₁ + 96) * x / Real.log (y : ℝ) := by ring
      linarith
    have ht1 := abs_sub (((Nat.floor x : ℝ) - x) -
        ((∑ p ∈ primes, (Nat.floor (x / (p : ℝ)) : ℝ)) - x * ∑ p ∈ primes, 1 / (p : ℝ)))
      (x * ((∑ p ∈ primes, 1 / (p : ℝ)) - Real.log u))
    have ht2 := abs_sub ((Nat.floor x : ℝ) - x)
      ((∑ p ∈ primes, (Nat.floor (x / (p : ℝ)) : ℝ)) - x * ∑ p ∈ primes, 1 / (p : ℝ))
    have hsum_coef : (1 : ℝ) * (x / Real.log (y : ℝ)) + (C₁ + 1) * x / Real.log (y : ℝ) +
        (12 * C₁ + 96) * x / Real.log (y : ℝ) = (13 * C₁ + 98) * x / Real.log (y : ℝ) := by ring
    linarith [ht1, ht2, hflx, h1_le, hfloor_err, hpi_le, hx_err, hsum_coef]
  have hden_pos : 0 < x * rho u := mul_pos hx0 (rho_pos u)
  have hdiv_eq : psiSmooth y x / (x * rho u) - 1 = (psiSmooth y x - x * rho u) / (x * rho u) := by
    field_simp [hden_pos.ne']
  rw [hdiv_eq, abs_div, abs_of_pos hden_pos]
  calc
    |psiSmooth y x - x * rho u| / (x * rho u)
        ≤ ((13 * C₁ + 98) * x / Real.log (y : ℝ)) / (x * (3 / 10 : ℝ)) := by
          have hnum := hpsi_main_err
          have hden : x * (3 / 10 : ℝ) ≤ x * rho u := mul_le_mul_of_nonneg_left hrho_ge hx0.le
          exact div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = ((130 * C₁ + 980) / 3) / Real.log (y : ℝ) := by field_simp [hx0.ne', hly.ne']; ring
    _ ≤ (50 * C₁ + 400) / Real.log (y : ℝ) := by
          apply div_le_div_of_nonneg_right _ hly.le
          linarith

/-! ### Part 4: Hildebrand's exact identity -/

lemma hildebrand_log_sum_integral {y : ℕ} {x : ℝ} (hx : 1 ≤ x) :
    IntervalIntegrable (fun t : ℝ => psiSmooth y t / t) volume 1 x ∧
    (∑ n ∈ smoothSet y x, Real.log (n : ℝ)) =
      psiSmooth y x * Real.log x - ∫ t in (1 : ℝ)..x, psiSmooth y t / t := by
  have hdecomp : ∀ t ∈ Set.Icc (1 : ℝ) x,
      psiSmooth y t = ∑ n ∈ smoothSet y x, if (n : ℝ) ≤ t then (1 : ℝ) else 0 := by
    intro t ht
    have hsub : smoothSet y t = (smoothSet y x).filter (fun n : ℕ => (n : ℝ) ≤ t) := by
      ext n
      unfold smoothSet
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hn1, hnt⟩, hsm⟩
        have hntR : (n : ℝ) ≤ t := (Nat.le_floor_iff (by linarith [ht.1])).mp hnt
        have hnx : n ≤ Nat.floor x := (Nat.le_floor_iff (by linarith)).mpr (hntR.trans ht.2)
        exact ⟨⟨⟨hn1, hnx⟩, hsm⟩, hntR⟩
      · rintro ⟨⟨⟨hn1, _⟩, hsm⟩, hntR⟩
        exact ⟨⟨hn1, (Nat.le_floor_iff (by linarith [ht.1])).mpr hntR⟩, hsm⟩
    unfold psiSmooth
    rw [hsub, Finset.sum_boole]
  have hinv_int : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / t) volume 1 x := by
    have hc : ContinuousOn (fun t : ℝ => (1 : ℝ) / t) (Set.Icc 1 x) :=
      continuousOn_const.div continuousOn_id (fun t ht => by linarith [ht.1])
    exact hc.intervalIntegrable_of_Icc hx
  have hterm : ∀ n ∈ smoothSet y x,
      IntervalIntegrable (fun t : ℝ => (if (n : ℝ) ≤ t then (1 : ℝ) else 0) / t) volume 1 x ∧
      (∫ t in (1 : ℝ)..x, (if (n : ℝ) ≤ t then (1 : ℝ) else 0) / t) = Real.log x - Real.log (n : ℝ) := by
    intro n hn
    have hni := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hni.1
    have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff (by linarith)).mp hni.2
    have h1 := integral_indicator_mul hn1 hnx hinv_int
    have hrew : (fun t : ℝ => (if (n : ℝ) ≤ t then (1 : ℝ) else 0) / t) =
        fun t : ℝ => if (n : ℝ) ≤ t then (1 : ℝ) / t else 0 := by
      ext t; split_ifs <;> simp
    rw [hrew]
    refine ⟨h1.1, ?_⟩
    rw [h1.2, integral_one_div_of_pos (by linarith) (by linarith), Real.log_div (by linarith) (by linarith)]
  have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc 1 x →
      psiSmooth y t / t = ∑ n ∈ smoothSet y x, (if (n : ℝ) ≤ t then (1 : ℝ) else 0) / t := by
    refine Filter.Eventually.of_forall fun t hmem => ?_
    rw [Set.uIoc_of_le hx] at hmem
    rw [hdecomp t ⟨hmem.1.le, hmem.2⟩, Finset.sum_div]
  have hfin_sum := intervalIntegral_finset_sum_loc (smoothSet y x)
    (fun n t => (if (n : ℝ) ≤ t then (1 : ℝ) else 0) / t) (fun n hn => (hterm n hn).1)
  have hpsi_int : IntervalIntegrable (fun t : ℝ => psiSmooth y t / t) volume 1 x := by
    have hsum_int := hfin_sum.1
    rw [intervalIntegrable_iff] at hsum_int ⊢
    exact hsum_int.congr (by
      filter_upwards [(ae_restrict_iff' measurableSet_uIoc).mpr hae] with t ht
      exact ht.symm)
  refine ⟨hpsi_int, ?_⟩
  rw [intervalIntegral.integral_congr_ae hae, hfin_sum.2]
  have hsum_eq : (∑ n ∈ smoothSet y x, ∫ t in (1 : ℝ)..x, (if (n : ℝ) ≤ t then (1 : ℝ) else 0) / t) =
      psiSmooth y x * Real.log x - ∑ n ∈ smoothSet y x, Real.log (n : ℝ) := by
    calc
      (∑ n ∈ smoothSet y x, ∫ t in (1 : ℝ)..x, (if (n : ℝ) ≤ t then (1 : ℝ) else 0) / t)
          = ∑ n ∈ smoothSet y x, (Real.log x - Real.log (n : ℝ)) :=
            Finset.sum_congr rfl fun n hn => (hterm n hn).2
      _ = (∑ _n ∈ smoothSet y x, Real.log x) - ∑ n ∈ smoothSet y x, Real.log (n : ℝ) :=
            Finset.sum_sub_distrib _ _
      _ = psiSmooth y x * Real.log x - ∑ n ∈ smoothSet y x, Real.log (n : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; rfl
  linarith

lemma hildebrand_log_sum_divisors {y : ℕ} {x : ℝ} (hy : 2 ≤ y) (hx : (y : ℝ) ≤ x) :
    (∑ n ∈ smoothSet y x, Real.log (n : ℝ)) =
      (∑ k ∈ Finset.Ioc 1 y, ArithmeticFunction.vonMangoldt k * psiSmooth y (x / (k : ℝ))) +
      (∑ k ∈ (Finset.Ioc y (Nat.floor x)).filter (fun k => ¬ k.Prime),
        (if ∀ p : ℕ, Nat.Prime p → p ∣ k → p ≤ y then ArithmeticFunction.vonMangoldt k else 0) *
          psiSmooth y (x / (k : ℝ))) := by
  classical
  have hx0 : 0 ≤ x := by linarith [Nat.cast_nonneg (α := ℝ) y]
  have hy_le_fl : y ≤ Nat.floor x := (Nat.le_floor_iff hx0).mpr hx
  have hstep1 : (∑ n ∈ smoothSet y x, Real.log (n : ℝ)) =
      ∑ k ∈ Finset.Icc 1 (Nat.floor x),
        ArithmeticFunction.vonMangoldt k *
          (((smoothSet y x).filter (fun n => k ∣ n)).card : ℝ) := by
    have h1 : (∑ n ∈ smoothSet y x, Real.log (n : ℝ)) =
        ∑ n ∈ smoothSet y x, ∑ k ∈ Finset.Icc 1 (Nat.floor x),
          if k ∣ n then ArithmeticFunction.vonMangoldt k else 0 := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hni := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
      rw [← ArithmeticFunction.vonMangoldt_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext k
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hdvd, hn0⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd (by omega), (Nat.le_of_dvd (by omega) hdvd).trans hni.2⟩, hdvd⟩
      · rintro ⟨⟨_, _⟩, hdvd⟩
        exact ⟨hdvd, by omega⟩
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcard_k : ∀ k ∈ Finset.Icc 1 (Nat.floor x),
      (((smoothSet y x).filter (fun n => k ∣ n)).card : ℝ) =
        if ∀ p : ℕ, Nat.Prime p → p ∣ k → p ≤ y then psiSmooth y (x / (k : ℝ)) else 0 := by
    intro k hk
    have hk_pos : 0 < k := (Finset.mem_Icc.mp hk).1
    have hkR_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
    by_cases hsm : ∀ p : ℕ, Nat.Prime p → p ∣ k → p ≤ y
    · rw [ite_eq_left_iff.mpr (fun h => absurd hsm h)]
      unfold psiSmooth
      congr 1
      have heq : (smoothSet y x).filter (fun n => k ∣ n) = (smoothSet y (x / (k : ℝ))).image (fun m => k * m) := by
        ext n
        simp only [smoothSet, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
        constructor
        · rintro ⟨⟨⟨hn1, hnX⟩, hnsm⟩, ⟨m, rfl⟩⟩
          have hm1 : 1 ≤ m := by
            by_contra h0
            have : m = 0 := by omega
            subst this; omega
          have hm_le : m ≤ Nat.floor (x / (k : ℝ)) := by
            rw [Nat.le_floor_iff (div_nonneg hx0 hkR_pos.le), le_div_iff₀ hkR_pos]
            have hkm : ((k * m : ℕ) : ℝ) ≤ x := (Nat.le_floor_iff hx0).mp hnX
            push_cast at hkm
            linarith
          refine ⟨m, ⟨⟨hm1, hm_le⟩, fun p hp hdvd => hnsm p hp (dvd_mul_of_dvd_right hdvd k)⟩, rfl⟩
        · rintro ⟨m, ⟨⟨hm1, hm_le⟩, hmsm⟩, rfl⟩
          have hkm_le : k * m ≤ Nat.floor x := by
            rw [Nat.le_floor_iff hx0]
            have h1 := (le_div_iff₀ hkR_pos).mp ((Nat.le_floor_iff (div_nonneg hx0 hkR_pos.le)).mp hm_le)
            push_cast
            linarith
          refine ⟨⟨⟨Nat.mul_pos hk_pos hm1, hkm_le⟩, fun p hp hdvd => ?_⟩, dvd_mul_right k m⟩
          rcases hp.dvd_mul.mp hdvd with h1 | h2
          · exact hsm p hp h1
          · exact hmsm p hp h2
      rw [heq, Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hk_pos h)]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hsm)]
      have hempty : (smoothSet y x).filter (fun n => k ∣ n) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro n hn
        obtain ⟨hns, hdvd⟩ := Finset.mem_filter.mp hn
        have hnsm := (Finset.mem_filter.mp hns).2
        exact hsm (fun p hp hpk => hnsm p hp (dvd_trans hpk hdvd))
      rw [hempty, Finset.card_empty, Nat.cast_zero]
  rw [hstep1]
  have hstep2 :
      (∑ k ∈ Finset.Icc 1 (Nat.floor x),
        ArithmeticFunction.vonMangoldt k * (((smoothSet y x).filter (fun n => k ∣ n)).card : ℝ)) =
      ∑ k ∈ Finset.Icc 1 (Nat.floor x),
        (if ∀ p : ℕ, Nat.Prime p → p ∣ k → p ≤ y then ArithmeticFunction.vonMangoldt k else 0) *
          psiSmooth y (x / (k : ℝ)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hcard_k k hk]
    split_ifs <;> ring
  rw [hstep2]
  have hunion : Finset.Icc 1 (Nat.floor x) =
      {1} ∪ (Finset.Ioc 1 y ∪ Finset.Ioc y (Nat.floor x)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ioc]
    omega
  have hd1 : Disjoint ({1} : Finset ℕ) (Finset.Ioc 1 y ∪ Finset.Ioc y (Nat.floor x)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rw [Finset.mem_singleton] at hk1
    subst hk1
    simp only [Finset.mem_union, Finset.mem_Ioc] at hk2
    omega
  have hd2 : Disjoint (Finset.Ioc 1 y) (Finset.Ioc y (Nat.floor x)) := by
    rw [Finset.disjoint_left]
    intro k h1 h2
    simp only [Finset.mem_Ioc] at h1 h2
    omega
  rw [hunion, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton]
  have h1zero : (if ∀ p : ℕ, Nat.Prime p → p ∣ 1 → p ≤ y then ArithmeticFunction.vonMangoldt 1 else 0) *
      psiSmooth y (x / ((1 : ℕ) : ℝ)) = 0 := by
    simp
  rw [h1zero, zero_add]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hky : k ≤ y := (Finset.mem_Ioc.mp hk).2
    have hpos : 0 < k := by have := (Finset.mem_Ioc.mp hk).1; omega
    have hsm : ∀ p : ℕ, Nat.Prime p → p ∣ k → p ≤ y :=
      fun p _ hdvd => (Nat.le_of_dvd hpos hdvd).trans hky
    rw [ite_eq_left_iff.mpr (fun h => absurd hsm h)]
  · refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro k hk hnot
    have hk_pr : k.Prime := by
      by_contra hnp
      exact hnot (Finset.mem_filter.mpr ⟨hk, hnp⟩)
    have hky : y < k := (Finset.mem_Ioc.mp hk).1
    have hnsm : ¬ ∀ p : ℕ, Nat.Prime p → p ∣ k → p ≤ y := by
      intro hall
      have := hall k hk_pr dvd_rfl
      omega
    rw [ite_eq_right_iff.mpr (fun h => absurd h hnsm), zero_mul]


end Conjectures.Goldbach.Hildebrand1986Aux
