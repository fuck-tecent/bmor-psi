import Mathlib
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.Defs
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.RosserProfiles
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.ProfileDecomp

open Finset BigOperators MeasureTheory
open GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens

namespace IwaniecLaborde

noncomputable section

/-! ### Mertens discrete-to-integral prime summation -/

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s t : Finset α} {f : α → ℝ}
    (hf : ∀ x ∈ s ∩ t, 0 ≤ f x) :
    (∑ x ∈ s ∪ t, f x) ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg hf
  linarith

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α] {s : Finset ι}
    {t : ι → Finset α} {f : α → ℝ} (hf : ∀ x ∈ s.biUnion t, 0 ≤ f x) :
    (∑ x ∈ s.biUnion t, f x) ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert has]
    have h1 : (∑ x ∈ t a ∪ s.biUnion t, f x) ≤
        (∑ x ∈ t a, f x) + ∑ x ∈ s.biUnion t, f x :=
      sum_union_le_of_nonneg fun x hx =>
        hf x (Finset.mem_biUnion.mpr ⟨a, Finset.mem_insert_self a s, (Finset.mem_inter.mp hx).1⟩)
    have h2 : (∑ x ∈ s.biUnion t, f x) ≤ ∑ i ∈ s, ∑ x ∈ t i, f x :=
      ih fun x hx => by
        obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
        exact hf x (Finset.mem_biUnion.mpr ⟨i, Finset.mem_insert_of_mem hi, hxi⟩)
    linarith

/-- Prime reciprocal sum on a power interval `[D^a, D^b]` via Mertens' second theorem. -/
lemma prime_reciprocal_interval_le :
    ∃ C_mert : ℝ, 1 ≤ C_mert ∧
      ∀ {D a b : ℝ}, 1 < D → 0 < a → a ≤ b → 2 ≤ D ^ a →
        (∑ p ∈ (Finset.Icc 1 ⌊D ^ b⌋₊).filter
            (fun p : ℕ => p.Prime ∧ D ^ a ≤ (p : ℝ) ∧ (p : ℝ) ≤ D ^ b),
          (1 : ℝ) / (p : ℝ)) ≤
        Real.log (b / a) + C_mert / (a * Real.log D) := by
  obtain ⟨C, hCpos, hM⟩ := mertensSecond
  refine ⟨2 * C + 1, by linarith, ?_⟩
  intro D a b hD ha hab hDa2
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hDa_le_Db : D ^ a ≤ D ^ b := Real.rpow_le_rpow_of_exponent_le hD.le hab
  have hDb2 : 2 ≤ D ^ b := hDa2.trans hDa_le_Db
  have hfloor_le : ⌊D ^ a⌋₊ ≤ ⌊D ^ b⌋₊ := Nat.floor_mono hDa_le_Db
  set S : Finset ℕ := (Finset.Icc 1 ⌊D ^ b⌋₊).filter
    (fun p : ℕ => p.Prime ∧ D ^ a ≤ (p : ℝ) ∧ (p : ℝ) ≤ D ^ b)
  set Sdiff : Finset ℕ := primesUpTo ⌊D ^ b⌋₊ \ primesUpTo ⌊D ^ a⌋₊
  have hsub : S ⊆ Sdiff ∪ (if ⌊D ^ a⌋₊ ∈ S then {⌊D ^ a⌋₊} else ∅) := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hp_prime : p.Prime := hp'.2.1
    have hp_le_b : p ≤ ⌊D ^ b⌋₊ := (Finset.mem_Icc.mp hp'.1).2
    have hp_mem_b : p ∈ primesUpTo ⌊D ^ b⌋₊ := mem_primesUpTo.mpr ⟨hp_prime, hp_le_b⟩
    by_cases hgt : ⌊D ^ a⌋₊ < p
    · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp_mem_b, ?_⟩)
      rw [mem_primesUpTo]; intro h; omega
    · push Not at hgt
      have hp_eq : p = ⌊D ^ a⌋₊ := by
        have h1 : (p : ℝ) ≤ (⌊D ^ a⌋₊ : ℝ) := by exact_mod_cast hgt
        have h2 : (⌊D ^ a⌋₊ : ℝ) ≤ D ^ a := Nat.floor_le (by positivity)
        have h3 : D ^ a ≤ (p : ℝ) := hp'.2.2.1
        have hEq : (p : ℝ) = (⌊D ^ a⌋₊ : ℝ) := le_antisymm h1 (h2.trans h3)
        exact_mod_cast hEq
      subst hp_eq
      refine Finset.mem_union_right _ ?_
      split_ifs
      exact Finset.mem_singleton_self _
  have hsum_le : (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ≤
      (∑ p ∈ Sdiff, (1 : ℝ) / (p : ℝ)) +
      (∑ p ∈ (if ⌊D ^ a⌋₊ ∈ S then {⌊D ^ a⌋₊} else ∅), (1 : ℝ) / (p : ℝ)) := by
    calc (∑ p ∈ S, (1 : ℝ) / (p : ℝ))
        ≤ ∑ p ∈ Sdiff ∪ (if ⌊D ^ a⌋₊ ∈ S then {⌊D ^ a⌋₊} else ∅), (1 : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => by positivity
      _ ≤ _ := sum_union_le_of_nonneg fun p _ => by positivity
  have hSdiff_eq : (∑ p ∈ Sdiff, (1 : ℝ) / (p : ℝ)) =
      primeReciprocalSum ⌊D ^ b⌋₊ - primeReciprocalSum ⌊D ^ a⌋₊ := by
    have hsub_p : primesUpTo ⌊D ^ a⌋₊ ⊆ primesUpTo ⌊D ^ b⌋₊ := by
      intro p hp
      rw [mem_primesUpTo] at hp ⊢
      exact ⟨hp.1, hp.2.trans hfloor_le⟩
    have hs := Finset.sum_sdiff hsub_p (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
    unfold primeReciprocalSum Sdiff
    linarith
  have hbd_le : (∑ p ∈ (if ⌊D ^ a⌋₊ ∈ S then {⌊D ^ a⌋₊} else ∅), (1 : ℝ) / (p : ℝ)) ≤
      1 / (a * Real.log D) := by
    split_ifs with hmem
    · rw [Finset.sum_singleton]
      have hDa_le : D ^ a ≤ (⌊D ^ a⌋₊ : ℝ) := (Finset.mem_filter.mp hmem).2.2.1
      have haL_pos : 0 < a * Real.log D := mul_pos ha hlogD
      have hlog_le : a * Real.log D ≤ D ^ a := by
        have h1 : Real.log (D ^ a) ≤ D ^ a - 1 := Real.log_le_sub_one_of_pos (by positivity)
        rw [Real.log_rpow (by linarith)] at h1
        linarith
      exact one_div_le_one_div_of_le haL_pos (hlog_le.trans hDa_le)
    · rw [Finset.sum_empty]
      have haL_pos : 0 < a * Real.log D := mul_pos ha hlogD
      positivity
  have hMa := abs_le.mp (hM (D ^ a) hDa2)
  have hMb := abs_le.mp (hM (D ^ b) hDb2)
  have hlogDa : Real.log (D ^ a) = a * Real.log D := Real.log_rpow (by linarith) a
  have hlogDb : Real.log (D ^ b) = b * Real.log D := Real.log_rpow (by linarith) b
  rw [hlogDa] at hMa
  rw [hlogDb] at hMb
  have hlog_sub : Real.log (b * Real.log D) - Real.log (a * Real.log D) = Real.log (b / a) := by
    rw [← Real.log_div (mul_pos (by linarith) hlogD).ne' (mul_pos ha hlogD).ne']
    congr 1; field_simp [hlogD.ne']
  have hC_cmp : C / (b * Real.log D) ≤ C / (a * Real.log D) :=
    div_le_div_of_nonneg_left hCpos.le (mul_pos ha hlogD) (mul_le_mul_of_nonneg_right hab hlogD.le)
  have hdiff_le : primeReciprocalSum ⌊D ^ b⌋₊ - primeReciprocalSum ⌊D ^ a⌋₊ ≤
      Real.log (b / a) + 2 * C / (a * Real.log D) := by
    linarith [hMa.1, hMb.2, hlog_sub, hC_cmp,
      show 2 * C / (a * Real.log D) = C / (a * Real.log D) + C / (a * Real.log D) by ring]
  have hcomb : (2 * C + 1) / (a * Real.log D) =
      2 * C / (a * Real.log D) + 1 / (a * Real.log D) := by ring
  linarith [hsum_le, hSdiff_eq, hbd_le, hdiff_le, hcomb]

private lemma integral_const_div_id {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in a..b, c / x) = c * Real.log (b / a) := by
  have hint : IntervalIntegrable (fun x : ℝ => c / x) volume a b := by
    refine ContinuousOn.intervalIntegrable_of_Icc hab ?_
    exact continuousOn_const.div continuousOn_id fun x hx => show x ≠ 0 by linarith [hx.1]
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun t : ℝ => c * Real.log t) (c / x) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    convert (Real.hasDerivAt_log hx0).const_mul c using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    ← mul_sub, ← Real.log_div (by linarith) ha.ne']

/-- Uniform Mertens discrete-to-integral upper bound for continuous nonnegative weights
on subintervals `[α, β] ⊆ [α₀, β₀]`. -/
theorem prime_sum_continuous_upper_uniform
    {α₀ β₀ M δ η : ℝ} (hα₀ : 0 < α₀) (hαβ₀ : α₀ < β₀)
    (hM : 0 ≤ M) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ D₀ : ℝ, 1 < D₀ ∧
      ∀ D : ℝ, D₀ ≤ D →
      ∀ α β : ℝ, α₀ ≤ α → α ≤ β → β ≤ β₀ →
      ∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc α β) →
        (∀ t ∈ Set.Icc α β, 0 ≤ g t ∧ g t ≤ M) →
        (∀ x ∈ Set.Icc α β, ∀ y ∈ Set.Icc α β,
          |x - y| ≤ δ → |g x - g y| ≤ η / (4 * Real.log (β₀ / α₀))) →
        (∑ p ∈ (Finset.Icc 1 ⌊D ^ β⌋₊).filter
            (fun p : ℕ => p.Prime ∧ D ^ α ≤ (p : ℝ) ∧ (p : ℝ) ≤ D ^ β),
          g (Real.log (p : ℝ) / Real.log D) / (p : ℝ)) ≤
        (∫ t in α..β, g t / t) + η := by
  let δ_val : ℝ := η / (4 * Real.log (β₀ / α₀))
  have hlog_pos : 0 < Real.log (β₀ / α₀) := Real.log_pos (by rw [one_lt_div hα₀]; linarith)
  have hδ_val : 0 < δ_val := by dsimp [δ_val]; positivity
  obtain ⟨C_mert, hC1, hMert⟩ := prime_reciprocal_interval_le
  let K : ℕ := ⌈(β₀ - α₀) / δ⌉₊ + 1
  have hK_pos : (0 : ℝ) < (K : ℝ) := by dsimp [K]; positivity
  have hstep_le : (β₀ - α₀) / (K : ℝ) ≤ δ := by
    rw [div_le_iff₀ hK_pos]
    have h1 : (β₀ - α₀) / δ ≤ (⌈(β₀ - α₀) / δ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈(β₀ - α₀) / δ⌉₊ : ℝ) ≤ (K : ℝ) := by dsimp [K]; push_cast; linarith
    have h3 := h1.trans h2
    rwa [div_le_iff₀ hδ, mul_comm] at h3
  let B_log : ℝ := max (Real.log 2 / α₀) (2 * (K : ℝ) * (M + δ_val) * C_mert / (α₀ * η))
  let D₀ : ℝ := Real.exp B_log + 1
  have hD₀_gt1 : 1 < D₀ := by dsimp [D₀]; linarith [Real.exp_pos B_log]
  refine ⟨D₀, hD₀_gt1, ?_⟩
  intro D hD α β hα₀α hαβ hββ₀ g hg_cont hg_bd hg_osc
  have hD1 : 1 < D := lt_of_lt_of_le hD₀_gt1 hD
  have hlogD : 0 < Real.log D := Real.log_pos hD1
  have hBlog_le : B_log ≤ Real.log D := by
    have h1 : Real.exp B_log ≤ D := by dsimp [D₀] at hD; linarith
    have h2 := Real.log_le_log (Real.exp_pos B_log) h1
    rwa [Real.log_exp] at h2
  have hDa2 : ∀ a : ℝ, α₀ ≤ a → 2 ≤ D ^ a := by
    intro a ha
    have h1 : Real.log 2 / α₀ ≤ Real.log D := (le_max_left _ _).trans hBlog_le
    have h2 : Real.log 2 ≤ α₀ * Real.log D := by linarith [(div_le_iff₀ hα₀).mp h1]
    have h3 : α₀ * Real.log D ≤ a * Real.log D := mul_le_mul_of_nonneg_right ha hlogD.le
    have h4 : Real.log 2 ≤ Real.log (D ^ a) := by rw [Real.log_rpow (by linarith)]; linarith
    exact (Real.log_le_log_iff (by norm_num) (by positivity)).mp h4
  have herr_le : (K : ℝ) * (M + δ_val) * (C_mert / (α₀ * Real.log D)) ≤ η / 2 := by
    have h1 : 2 * (K : ℝ) * (M + δ_val) * C_mert / (α₀ * η) ≤ Real.log D :=
      (le_max_right _ _).trans hBlog_le
    have h2 : 2 * (K : ℝ) * (M + δ_val) * C_mert ≤ (α₀ * η) * Real.log D := by
      linarith [(div_le_iff₀ (mul_pos hα₀ hη)).mp h1]
    rw [show (K : ℝ) * (M + δ_val) * (C_mert / (α₀ * Real.log D)) =
        ((K : ℝ) * (M + δ_val) * C_mert) / (α₀ * Real.log D) by ring,
      div_le_iff₀ (mul_pos hα₀ hlogD)]
    linarith
  rcases eq_or_lt_of_le hαβ with rfl | hαβ_lt
  · -- Degenerate interval α = β: at most one prime contributes
    rw [intervalIntegral.integral_same, zero_add]
    have hle1 : (∑ p ∈ (Finset.Icc 1 ⌊D ^ α⌋₊).filter
          (fun p : ℕ => p.Prime ∧ D ^ α ≤ (p : ℝ) ∧ (p : ℝ) ≤ D ^ α),
        g (Real.log (p : ℝ) / Real.log D) / (p : ℝ)) ≤
        M * (∑ p ∈ (Finset.Icc 1 ⌊D ^ α⌋₊).filter
          (fun p : ℕ => p.Prime ∧ D ^ α ≤ (p : ℝ) ∧ (p : ℝ) ≤ D ^ α),
          (1 : ℝ) / (p : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      have hp' := Finset.mem_filter.mp hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp'.2.1.pos
      have hxp : Real.log (p : ℝ) / Real.log D = α := by
        have hpeq : (p : ℝ) = D ^ α := le_antisymm hp'.2.2.2 hp'.2.2.1
        rw [hpeq, Real.log_rpow (by linarith), mul_div_cancel_right₀ _ hlogD.ne']
      have hgp : g (Real.log (p : ℝ) / Real.log D) ≤ M := by
        rw [hxp]; exact (hg_bd α ⟨le_rfl, le_rfl⟩).2
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right hgp hp_pos.le
    have hm := hMert hD1 (by linarith) le_rfl (hDa2 α hα₀α)
    rw [div_self (by linarith : α ≠ 0), Real.log_one, zero_add] at hm
    have hCα : C_mert / (α * Real.log D) ≤ C_mert / (α₀ * Real.log D) :=
      div_le_div_of_nonneg_left (by linarith) (mul_pos hα₀ hlogD)
        (mul_le_mul_of_nonneg_right hα₀α hlogD.le)
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by dsimp [K]; push_cast; linarith
    have hstep1 : M * (C_mert / (α₀ * Real.log D)) ≤
        (K : ℝ) * (M + δ_val) * (C_mert / (α₀ * Real.log D)) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      nlinarith
    calc _ ≤ M * (C_mert / (α * Real.log D)) := hle1.trans (mul_le_mul_of_nonneg_left hm hM)
      _ ≤ M * (C_mert / (α₀ * Real.log D)) := mul_le_mul_of_nonneg_left hCα hM
      _ ≤ (K : ℝ) * (M + δ_val) * (C_mert / (α₀ * Real.log D)) := hstep1
      _ ≤ η / 2 := herr_le
      _ ≤ η := by linarith
  · -- Main case α < β: partition [α, β] into K equal subintervals
    let h : ℝ := (β - α) / (K : ℝ)
    have hh_pos : 0 < h := div_pos (by linarith) hK_pos
    have hh_le : h ≤ δ := by
      calc h = (β - α) / (K : ℝ) := rfl
        _ ≤ (β₀ - α₀) / (K : ℝ) := div_le_div_of_nonneg_right (by linarith) hK_pos.le
        _ ≤ δ := hstep_le
    let t : ℕ → ℝ := fun i => α + (i : ℝ) * h
    have ht0 : t 0 = α := by dsimp [t]; ring
    have htK : t K = β := by
      dsimp [t, h]; field_simp [hK_pos.ne']; ring
    have ht_mono : ∀ i j : ℕ, i ≤ j → t i ≤ t j := by
      intro i j hij
      dsimp [t]
      have hij' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
      nlinarith
    have ht_mem : ∀ i : ℕ, i ≤ K → t i ∈ Set.Icc α β := by
      intro i hi
      exact ⟨ht0 ▸ ht_mono 0 i (Nat.zero_le i), htK ▸ ht_mono i K hi⟩
    let S : Finset ℕ := (Finset.Icc 1 ⌊D ^ β⌋₊).filter
      (fun p : ℕ => p.Prime ∧ D ^ α ≤ (p : ℝ) ∧ (p : ℝ) ≤ D ^ β)
    let Ssub : ℕ → Finset ℕ := fun i =>
      (Finset.Icc 1 ⌊D ^ (t (i + 1))⌋₊).filter
        (fun p : ℕ => p.Prime ∧ D ^ (t i) ≤ (p : ℝ) ∧ (p : ℝ) ≤ D ^ (t (i + 1)))
    have hcover : S ⊆ (Finset.range K).biUnion Ssub := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hp_prime : p.Prime := hp'.2.1
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
      set x : ℝ := Real.log (p : ℝ) / Real.log D
      have hx_lo : α ≤ x := by
        dsimp [x]; rw [le_div_iff₀ hlogD]
        have := Real.log_le_log (by positivity) hp'.2.2.1
        rwa [Real.log_rpow (by linarith)] at this
      have hx_hi : x ≤ β := by
        dsimp [x]; rw [div_le_iff₀ hlogD]
        have := Real.log_le_log hp_pos hp'.2.2.2
        rwa [Real.log_rpow (by linarith)] at this
      let i : ℕ := min (K - 1) ⌊(x - α) / h⌋₊
      have hi_lt : i < K := by
        have hK1 : 1 ≤ K := by dsimp [K]; omega
        exact lt_of_le_of_lt (min_le_left _ _) (by omega)
      have hti_le : t i ≤ x := by
        dsimp [t]
        have hi_le_fl : (i : ℝ) ≤ (⌊(x - α) / h⌋₊ : ℝ) := by exact_mod_cast min_le_right _ _
        have hfl_le : (⌊(x - α) / h⌋₊ : ℝ) ≤ (x - α) / h := Nat.floor_le (div_nonneg (by linarith) hh_pos.le)
        have hmul := mul_le_mul_of_nonneg_right (hi_le_fl.trans hfl_le) hh_pos.le
        rw [div_mul_cancel₀ _ hh_pos.ne'] at hmul
        linarith
      have hx_le_ti1 : x ≤ t (i + 1) := by
        by_cases hcase : K - 1 ≤ ⌊(x - α) / h⌋₊
        · have hi_eq : i = K - 1 := min_eq_left hcase
          have hK1 : 1 ≤ K := by dsimp [K]; omega
          rw [hi_eq, show K - 1 + 1 = K by omega, htK]
          exact hx_hi
        · push Not at hcase
          have hi_eq : i = ⌊(x - α) / h⌋₊ := min_eq_right hcase.le
          dsimp [t]
          rw [hi_eq]
          have hlt : (x - α) / h < (⌊(x - α) / h⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
          have hmul := mul_lt_mul_of_pos_right hlt hh_pos
          rw [div_mul_cancel₀ _ hh_pos.ne'] at hmul
          push_cast
          linarith
      have hp_lo_i : D ^ (t i) ≤ (p : ℝ) := by
        have h1 : t i * Real.log D ≤ Real.log (p : ℝ) := (le_div_iff₀ hlogD).mp hti_le
        rw [← Real.log_rpow (by linarith)] at h1
        exact (Real.log_le_log_iff (by positivity) hp_pos).mp h1
      have hp_hi_i : (p : ℝ) ≤ D ^ (t (i + 1)) := by
        have h1 : Real.log (p : ℝ) ≤ t (i + 1) * Real.log D := (div_le_iff₀ hlogD).mp hx_le_ti1
        rw [← Real.log_rpow (by linarith)] at h1
        exact (Real.log_le_log_iff hp_pos (by positivity)).mp h1
      refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi_lt, Finset.mem_filter.mpr ?_⟩
      exact ⟨Finset.mem_Icc.mpr ⟨hp_prime.one_le, Nat.le_floor hp_hi_i⟩, hp_prime, hp_lo_i, hp_hi_i⟩
    have hsum_nonneg : ∀ p ∈ (Finset.range K).biUnion Ssub,
        0 ≤ g (Real.log (p : ℝ) / Real.log D) / (p : ℝ) := by
      intro p hp
      obtain ⟨i, hi, hp_i⟩ := Finset.mem_biUnion.mp hp
      have hi_lt : i < K := Finset.mem_range.mp hi
      have hp' := Finset.mem_filter.mp hp_i
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp'.2.1.pos
      have hx_lo : t i ≤ Real.log (p : ℝ) / Real.log D := by
        rw [le_div_iff₀ hlogD, ← Real.log_rpow (by linarith)]
        exact Real.log_le_log (by positivity) hp'.2.2.1
      have hx_hi : Real.log (p : ℝ) / Real.log D ≤ t (i + 1) := by
        rw [div_le_iff₀ hlogD, ← Real.log_rpow (by linarith)]
        exact Real.log_le_log hp_pos hp'.2.2.2
      have hmem : Real.log (p : ℝ) / Real.log D ∈ Set.Icc α β :=
        ⟨(ht_mem i hi_lt.le).1.trans hx_lo, hx_hi.trans (ht_mem (i + 1) hi_lt).2⟩
      exact div_nonneg (hg_bd _ hmem).1 hp_pos.le
    have hsplit_sum : (∑ p ∈ S, g (Real.log (p : ℝ) / Real.log D) / (p : ℝ)) ≤
        ∑ i ∈ Finset.range K, ∑ p ∈ Ssub i, g (Real.log (p : ℝ) / Real.log D) / (p : ℝ) := by
      calc (∑ p ∈ S, g (Real.log (p : ℝ) / Real.log D) / (p : ℝ))
          ≤ ∑ p ∈ (Finset.range K).biUnion Ssub, g (Real.log (p : ℝ) / Real.log D) / (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hcover fun p hp _ => hsum_nonneg p hp
        _ ≤ _ := sum_biUnion_le_of_nonneg (fun p hp => hsum_nonneg p hp)
    -- Bound each bucket i
    have hbucket : ∀ i ∈ Finset.range K,
        (∑ p ∈ Ssub i, g (Real.log (p : ℝ) / Real.log D) / (p : ℝ)) ≤
          (∫ x in (t i)..(t (i + 1)), g x / x) +
          (2 * δ_val) * Real.log (t (i + 1) / t i) +
          (M + δ_val) * (C_mert / (α₀ * Real.log D)) := by
      intro i hi
      have hi_lt : i < K := Finset.mem_range.mp hi
      have hti_mem : t i ∈ Set.Icc α β := ht_mem i hi_lt.le
      have hti1_mem : t (i + 1) ∈ Set.Icc α β := ht_mem (i + 1) hi_lt
      have hti_le : t i ≤ t (i + 1) := ht_mono i (i + 1) (Nat.le_succ i)
      have hti_pos : 0 < t i := lt_of_lt_of_le hα₀ (hα₀α.trans hti_mem.1)
      have htdiff : t (i + 1) - t i = h := by dsimp [t]; push_cast; ring
      let Mi : ℝ := g (t i) + δ_val
      have hMi_nn : 0 ≤ Mi := by dsimp [Mi]; linarith [(hg_bd (t i) hti_mem).1]
      have hMi_le : Mi ≤ M + δ_val := by dsimp [Mi]; linarith [(hg_bd (t i) hti_mem).2]
      have hsub_le : (∑ p ∈ Ssub i, g (Real.log (p : ℝ) / Real.log D) / (p : ℝ)) ≤
          Mi * ∑ p ∈ Ssub i, (1 : ℝ) / (p : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun p hp => ?_
        have hp' := Finset.mem_filter.mp hp
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp'.2.1.pos
        set x : ℝ := Real.log (p : ℝ) / Real.log D
        have hx_lo : t i ≤ x := by
          dsimp [x]; rw [le_div_iff₀ hlogD, ← Real.log_rpow (by linarith)]
          exact Real.log_le_log (by positivity) hp'.2.2.1
        have hx_hi : x ≤ t (i + 1) := by
          dsimp [x]; rw [div_le_iff₀ hlogD, ← Real.log_rpow (by linarith)]
          exact Real.log_le_log hp_pos hp'.2.2.2
        have hx_mem : x ∈ Set.Icc α β := ⟨hti_mem.1.trans hx_lo, hx_hi.trans hti1_mem.2⟩
        have hdist : |x - t i| ≤ δ := by
          rw [abs_of_nonneg (by linarith)]; linarith
        have hgx : g x ≤ Mi := by
          have := (abs_le.mp (hg_osc x hx_mem (t i) hti_mem hdist)).2
          dsimp [Mi]; linarith
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right hgx hp_pos.le
      have hm := hMert hD1 hti_pos hti_le (hDa2 (t i) (hα₀α.trans hti_mem.1))
      have hC_cmp : C_mert / (t i * Real.log D) ≤ C_mert / (α₀ * Real.log D) :=
        div_le_div_of_nonneg_left (by linarith) (mul_pos hα₀ hlogD)
          (mul_le_mul_of_nonneg_right (hα₀α.trans hti_mem.1) hlogD.le)
      have hint_Mi : Mi * Real.log (t (i + 1) / t i) ≤
          (∫ x in (t i)..(t (i + 1)), g x / x) + (2 * δ_val) * Real.log (t (i + 1) / t i) := by
        rw [← integral_const_div_id hti_pos hti_le, ← integral_const_div_id hti_pos hti_le]
        have hg_int : IntervalIntegrable (fun x : ℝ => g x / x) volume (t i) (t (i + 1)) := by
          refine ContinuousOn.intervalIntegrable_of_Icc hti_le ?_
          have hsub_icc : Set.Icc (t i) (t (i + 1)) ⊆ Set.Icc α β :=
            fun x hx => ⟨hti_mem.1.trans hx.1, hx.2.trans hti1_mem.2⟩
          exact (hg_cont.mono hsub_icc).div continuousOn_id fun x hx => show x ≠ 0 by linarith [hx.1]
        have hc_int : IntervalIntegrable (fun x : ℝ => (2 * δ_val) / x) volume (t i) (t (i + 1)) := by
          refine ContinuousOn.intervalIntegrable_of_Icc hti_le ?_
          exact continuousOn_const.div continuousOn_id fun x hx => show x ≠ 0 by linarith [hx.1]
        have hMi_int : IntervalIntegrable (fun x : ℝ => Mi / x) volume (t i) (t (i + 1)) := by
          refine ContinuousOn.intervalIntegrable_of_Icc hti_le ?_
          exact continuousOn_const.div continuousOn_id fun x hx => show x ≠ 0 by linarith [hx.1]
        rw [← intervalIntegral.integral_add hg_int hc_int]
        refine intervalIntegral.integral_mono_on hti_le hMi_int (hg_int.add hc_int) fun x hx => ?_
        have hx_pos : 0 < x := lt_of_lt_of_le hti_pos hx.1
        have hx_mem : x ∈ Set.Icc α β := ⟨hti_mem.1.trans hx.1, hx.2.trans hti1_mem.2⟩
        have hdist : |x - t i| ≤ δ := by
          rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2]
        have hosc := (abs_le.mp (hg_osc x hx_mem (t i) hti_mem hdist)).1
        have hMi_ub : Mi ≤ g x + 2 * δ_val := by dsimp [Mi]; linarith
        rw [← add_div]
        exact div_le_div_of_nonneg_right hMi_ub hx_pos.le
      calc (∑ p ∈ Ssub i, g (Real.log (p : ℝ) / Real.log D) / (p : ℝ))
          ≤ Mi * (Real.log (t (i + 1) / t i) + C_mert / (t i * Real.log D)) :=
            hsub_le.trans (mul_le_mul_of_nonneg_left hm hMi_nn)
        _ = Mi * Real.log (t (i + 1) / t i) + Mi * (C_mert / (t i * Real.log D)) := by ring
        _ ≤ Mi * Real.log (t (i + 1) / t i) + (M + δ_val) * (C_mert / (α₀ * Real.log D)) := by
            gcongr
        _ ≤ (∫ x in (t i)..(t (i + 1)), g x / x) + (2 * δ_val) * Real.log (t (i + 1) / t i) +
            (M + δ_val) * (C_mert / (α₀ * Real.log D)) := by linarith
    -- Sum bucket bounds over i = 0 .. K-1
    have hsum_int : (∑ i ∈ Finset.range K, ∫ x in (t i)..(t (i + 1)), g x / x) =
        ∫ x in α..β, g x / x := by
      rw [← ht0, ← htK]
      refine intervalIntegral.sum_integral_adjacent_intervals fun i hi => ?_
      have hti_mem := ht_mem i hi.le
      have hti1_mem := ht_mem (i + 1) hi
      have hti_le := ht_mono i (i + 1) (Nat.le_succ i)
      refine ContinuousOn.intervalIntegrable_of_Icc hti_le ?_
      have hsub_icc : Set.Icc (t i) (t (i + 1)) ⊆ Set.Icc α β :=
        fun x hx => ⟨hti_mem.1.trans hx.1, hx.2.trans hti1_mem.2⟩
      exact (hg_cont.mono hsub_icc).div continuousOn_id
        fun x hx => show x ≠ 0 by linarith [hα₀, hα₀α, hti_mem.1, hx.1]
    have hsum_log : (∑ i ∈ Finset.range K, Real.log (t (i + 1) / t i)) = Real.log (β / α) := by
      have hrew : ∀ i ∈ Finset.range K,
          Real.log (t (i + 1) / t i) = Real.log (t (i + 1)) - Real.log (t i) := by
        intro i hi
        have hti_pos : 0 < t i := lt_of_lt_of_le hα₀ (hα₀α.trans (ht_mem i (Finset.mem_range.mp hi).le).1)
        have hti1_pos : 0 < t (i + 1) := lt_of_lt_of_le hti_pos (ht_mono i (i + 1) (Nat.le_succ i))
        exact Real.log_div hti1_pos.ne' hti_pos.ne'
      rw [Finset.sum_congr rfl hrew, Finset.sum_range_sub (fun i => Real.log (t i)), htK, ht0,
        Real.log_div (by linarith) (by linarith)]
    have hlog_cmp : Real.log (β / α) ≤ Real.log (β₀ / α₀) := by
      refine Real.log_le_log (div_pos (by linarith) (by linarith)) ?_
      exact div_le_div₀ (by linarith) hββ₀ (by linarith) hα₀α
    have hosc_tot : (2 * δ_val) * Real.log (β / α) ≤ η / 2 := by
      have h1 : (2 * δ_val) * Real.log (β₀ / α₀) = η / 2 := by
        dsimp [δ_val]; field_simp [hlog_pos.ne']; ring
      nlinarith [hδ_val, hlog_cmp, h1]
    calc (∑ p ∈ S, g (Real.log (p : ℝ) / Real.log D) / (p : ℝ))
        ≤ ∑ i ∈ Finset.range K, ∑ p ∈ Ssub i, g (Real.log (p : ℝ) / Real.log D) / (p : ℝ) :=
          hsplit_sum
      _ ≤ ∑ i ∈ Finset.range K,
            ((∫ x in (t i)..(t (i + 1)), g x / x) +
              (2 * δ_val) * Real.log (t (i + 1) / t i) +
              (M + δ_val) * (C_mert / (α₀ * Real.log D))) :=
          Finset.sum_le_sum hbucket
      _ = (∑ i ∈ Finset.range K, ∫ x in (t i)..(t (i + 1)), g x / x) +
            (2 * δ_val) * (∑ i ∈ Finset.range K, Real.log (t (i + 1) / t i)) +
            (K : ℝ) * (M + δ_val) * (C_mert / (α₀ * Real.log D)) := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
          ring
      _ = (∫ x in α..β, g x / x) + (2 * δ_val) * Real.log (β / α) +
            (K : ℝ) * (M + δ_val) * (C_mert / (α₀ * Real.log D)) := by
          rw [hsum_int, hsum_log]
      _ ≤ (∫ x in α..β, g x / x) + η := by linarith

/-- Mertens discrete-to-integral prime summation upper bound for any continuous nonnegative
weight `g` on `[α, β]` (`0 < α < β`). -/
theorem prime_sum_continuous_upper
    {α β η : ℝ} (hα : 0 < α) (hαβ : α < β) (hη : 0 < η)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Icc α β))
    (hg_nonneg : ∀ t ∈ Set.Icc α β, 0 ≤ g t) :
    ∃ D₀ : ℝ, 1 < D₀ ∧
      ∀ D : ℝ, D₀ ≤ D →
        (∑ p ∈ (Finset.Icc 1 ⌊D ^ β⌋₊).filter
            (fun p : ℕ => p.Prime ∧ D ^ α ≤ (p : ℝ) ∧ (p : ℝ) ≤ D ^ β),
          g (Real.log (p : ℝ) / Real.log D) / (p : ℝ)) ≤
        (∫ t in α..β, g t / t) + η := by
  have hlog_pos : 0 < Real.log (β / α) := Real.log_pos (by rw [one_lt_div hα]; linarith)
  set δ_val : ℝ := η / (4 * Real.log (β / α))
  have hδ_val : 0 < δ_val := by dsimp [δ_val]; positivity
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  let M : ℝ := max 0 M0
  have hM : 0 ≤ M := le_max_left _ _
  have huc : UniformContinuousOn g (Set.Icc α β) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg_cont
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ', hδ'_pos, hδ'⟩ := huc δ_val hδ_val
  obtain ⟨D₀, hD₀, hU⟩ := prime_sum_continuous_upper_uniform hα hαβ hM (half_pos hδ'_pos) hη
  refine ⟨D₀, hD₀, fun D hD => ?_⟩
  refine hU D hD α β le_rfl hαβ.le le_rfl g hg_cont ?_ ?_
  · intro t ht
    refine ⟨hg_nonneg t ht, ?_⟩
    have hnorm := hM0 t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg t ht)] at hnorm
    exact hnorm.trans (le_max_right _ _)
  · intro x hx y hy hxy
    have hlt : dist x y < δ' := by rw [Real.dist_eq]; linarith
    have hd := hδ' x hx y hy hlt
    rw [Real.dist_eq] at hd
    exact hd.le

/-- Strict upper-endpoint variant (`D^α ≤ p < D^β`) of `prime_sum_continuous_upper`. -/
theorem prime_sum_continuous_upper_lt
    {α β η : ℝ} (hα : 0 < α) (hαβ : α < β) (hη : 0 < η)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Icc α β))
    (hg_nonneg : ∀ t ∈ Set.Icc α β, 0 ≤ g t) :
    ∃ D₀ : ℝ, 1 < D₀ ∧
      ∀ D : ℝ, D₀ ≤ D →
        (∑ p ∈ (Finset.Icc 1 ⌊D ^ β⌋₊).filter
            (fun p : ℕ => p.Prime ∧ D ^ α ≤ (p : ℝ) ∧ (p : ℝ) < D ^ β),
          g (Real.log (p : ℝ) / Real.log D) / (p : ℝ)) ≤
        (∫ t in α..β, g t / t) + η := by
  obtain ⟨D₀, hD₀, hU⟩ := prime_sum_continuous_upper hα hαβ hη hg_cont hg_nonneg
  refine ⟨D₀, hD₀, fun D hD => ?_⟩
  have hD1 : 1 < D := lt_of_lt_of_le hD₀ hD
  have hlogD : 0 < Real.log D := Real.log_pos hD1
  refine le_trans ?_ (hU D hD)
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro p hp
    have hp' := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hp'.1, hp'.2.1, hp'.2.2.1, hp'.2.2.2.le⟩
  · intro p hp _
    have hp' := Finset.mem_filter.mp hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp'.2.1.pos
    have hx_lo : α ≤ Real.log (p : ℝ) / Real.log D := by
      rw [le_div_iff₀ hlogD, ← Real.log_rpow (by linarith)]
      exact Real.log_le_log (by positivity) hp'.2.2.1
    have hx_hi : Real.log (p : ℝ) / Real.log D ≤ β := by
      rw [div_le_iff₀ hlogD, ← Real.log_rpow (by linarith)]
      exact Real.log_le_log hp_pos hp'.2.2.2
    exact div_nonneg (hg_nonneg _ ⟨hx_lo, hx_hi⟩) hp_pos.le

private lemma exists_uniform_bound_and_osc_I2
    {b δ_val : ℝ} (_hb3 : 3 ≤ b) (hb5 : b < 5) (hδ_val : 0 < δ_val)
    {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc ((1 - ((b + 1) / 6 - 1 / 6)) / ((b + 1) / 12)) 5))
    (hf_nn : ∀ u : ℝ, 0 < u → 0 ≤ f u) :
    ∃ M : ℝ, 0 ≤ M ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ s ∈ Set.Icc (1 / 6 : ℝ) ((b + 1) / 12),
        ContinuousOn (fun t : ℝ => f ((1 - t) / s)) (Set.Icc s ((b + 1) / 6 - s)) ∧
        (∀ t ∈ Set.Icc s ((b + 1) / 6 - s), 0 ≤ f ((1 - t) / s) ∧ f ((1 - t) / s) ≤ M) ∧
        (∀ x ∈ Set.Icc s ((b + 1) / 6 - s), ∀ y ∈ Set.Icc s ((b + 1) / 6 - s),
          |x - y| ≤ δ → |f ((1 - x) / s) - f ((1 - y) / s)| ≤ δ_val) := by
  have hB1_hi : (b + 1) / 6 < 1 := by linarith
  let R : Set (ℝ × ℝ) :=
    Set.Icc (1 / 6 : ℝ) ((b + 1) / 12) ×ˢ Set.Icc (1 / 6 : ℝ) ((b + 1) / 6 - 1 / 6)
  have hR_comp : IsCompact R := isCompact_Icc.prod isCompact_Icc
  have hH_cont : ContinuousOn (fun p : ℝ × ℝ => f ((1 - p.2) / p.1)) R := by
    have hquot : ContinuousOn (fun p : ℝ × ℝ => (1 - p.2) / p.1) R :=
      (continuous_const.sub continuous_snd).continuousOn.div continuous_fst.continuousOn
        fun p hp => show p.1 ≠ 0 by linarith [hp.1.1]
    have hmaps : Set.MapsTo (fun p : ℝ × ℝ => (1 - p.2) / p.1) R
        (Set.Icc ((1 - ((b + 1) / 6 - 1 / 6)) / ((b + 1) / 12)) 5) := by
      intro p hp
      constructor
      · exact div_le_div₀ (by linarith [hp.2.2]) (by linarith [hp.2.2])
          (by linarith [hp.1.1]) hp.1.2
      · rw [div_le_iff₀ (by linarith [hp.1.1])]; linarith [hp.1.1, hp.2.1]
    exact hf_cont.comp hquot hmaps
  obtain ⟨M0, hM0⟩ := hR_comp.exists_bound_of_continuousOn hH_cont
  have huc : UniformContinuousOn (fun p : ℝ × ℝ => f ((1 - p.2) / p.1)) R :=
    hR_comp.uniformContinuousOn_of_continuous hH_cont
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ', hδ'_pos, hδ'⟩ := huc δ_val hδ_val
  refine ⟨max 0 M0, le_max_left _ _, δ' / 2, half_pos hδ'_pos, fun s hs => ?_⟩
  have hBs_le : (b + 1) / 6 - s ≤ (b + 1) / 6 - 1 / 6 := by linarith [hs.1]
  have hsub_R : ∀ t ∈ Set.Icc s ((b + 1) / 6 - s), (s, t) ∈ R := fun t ht =>
    ⟨hs, ⟨hs.1.trans ht.1, ht.2.trans hBs_le⟩⟩
  have hg_cont : ContinuousOn (fun t : ℝ => f ((1 - t) / s)) (Set.Icc s ((b + 1) / 6 - s)) := by
    have hq : ContinuousOn (fun t : ℝ => (1 - t) / s) (Set.Icc s ((b + 1) / 6 - s)) :=
      (continuous_const.sub continuous_id).continuousOn.div_const s
    refine hf_cont.comp hq fun t ht => ?_
    constructor
    · exact div_le_div₀ (by linarith [ht.2, hBs_le]) (by linarith [ht.2, hBs_le])
        (by linarith [hs.1]) hs.2
    · rw [div_le_iff₀ (by linarith [hs.1])]; linarith [hs.1, ht.1]
  refine ⟨hg_cont, ?_, ?_⟩
  · intro t ht
    have hnn : 0 ≤ f ((1 - t) / s) :=
      hf_nn _ (div_pos (by linarith [ht.2, hB1_hi, hs.1]) (by linarith [hs.1]))
    have hnorm := hM0 (s, t) (hsub_R t ht)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn] at hnorm
    exact ⟨hnn, hnorm.trans (le_max_right _ _)⟩
  · intro x hx y hy hxy
    have hdist : dist (s, x) (s, y) < δ' := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _)]
      linarith
    have hd := hδ' (s, x) (hsub_R x hx) (s, y) (hsub_R y hy) hdist
    rw [Real.dist_eq] at hd
    exact hd.le

/-- Uniform Mertens prime-sum bound for the inner sum of `idealI2 b` across all
`s ∈ [1/6, (b+1)/12]`. -/
theorem prime_sum_idealI2_inner_uniform
    {b η : ℝ} (hb3 : 3 ≤ b) (hb5 : b < 5) (hη : 0 < η) :
    ∃ D₀ : ℝ, 1 < D₀ ∧
      ∀ D : ℝ, D₀ ≤ D →
      ∀ s ∈ Set.Icc (1 / 6 : ℝ) ((b + 1) / 12),
        (∑ p ∈ (Finset.Icc 1 ⌊D ^ ((b + 1) / 6 - s)⌋₊).filter
            (fun p : ℕ => p.Prime ∧ D ^ s ≤ (p : ℝ) ∧ (p : ℝ) ≤ D ^ ((b + 1) / 6 - s)),
          Fnorm ((1 - Real.log (p : ℝ) / Real.log D) / s) / (p : ℝ)) ≤
        (∫ t in s..((b + 1) / 6 - s), Fnorm ((1 - t) / s) / t) + η := by
  have hαβ₀ : (1 / 6 : ℝ) < (b + 1) / 6 - 1 / 6 := by linarith
  have hlog_pos : 0 < Real.log (((b + 1) / 6 - 1 / 6) / (1 / 6)) :=
    Real.log_pos (by rw [one_lt_div (by norm_num)]; linarith)
  have hδ_val : 0 < η / (4 * Real.log (((b + 1) / 6 - 1 / 6) / (1 / 6))) := by positivity
  obtain ⟨M, hM, δ, hδ, hprops⟩ := exists_uniform_bound_and_osc_I2 hb3 hb5 hδ_val
    (continuousOn_Fnorm (div_pos (by linarith) (by linarith))) (fun _ hu => Fnorm_nonneg hu)
  obtain ⟨D₀, hD₀, hU⟩ := prime_sum_continuous_upper_uniform
    (by norm_num : (0 : ℝ) < 1 / 6) hαβ₀ hM hδ hη
  refine ⟨D₀, hD₀, ?_⟩
  intro D hD s hs
  obtain ⟨hcont, hbd, hosc⟩ := hprops s hs
  exact hU D hD s ((b + 1) / 6 - s) hs.1 (by linarith [hs.2]) (by linarith [hs.1])
    (fun t => Fnorm ((1 - t) / s)) hcont hbd hosc

end

end IwaniecLaborde
