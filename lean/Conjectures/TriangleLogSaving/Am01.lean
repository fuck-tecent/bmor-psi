import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Common
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

open scoped BigOperators
open Finset

namespace Conjectures.TriangleLogSaving.Am01Aux

noncomputable def osc (θ u : ℝ) : ℂ :=
  Complex.exp (-(θ : ℂ) * Complex.I * (u : ℂ))

lemma norm_osc (θ u : ℝ) : ‖osc θ u‖ = 1 := by
  unfold osc
  have h : -(θ : ℂ) * Complex.I * (u : ℂ) = (-(θ * u) : ℝ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma osc_zero (u : ℝ) : osc 0 u = 1 := by
  simp [osc]

lemma star_osc (θ u : ℝ) : starRingEnd ℂ (osc θ u) = osc (-θ) u := by
  unfold osc
  rw [← Complex.exp_conj]
  congr 1
  simp

lemma osc_mul_osc (θ₁ θ₂ u : ℝ) : osc θ₁ u * osc θ₂ u = osc (θ₁ + θ₂) u := by
  unfold osc
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma norm_sum_sq_eq {m : ℕ} (γ : Fin m → ℝ) (x : Fin m → ℂ) (u : ℝ) :
    ‖∑ k : Fin m, x k * osc (γ k) u‖ ^ 2 =
      ∑ j : Fin m, ∑ k : Fin m, (x j * starRingEnd ℂ (x k) * osc (γ j - γ k) u).re := by
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = (z * starRingEnd ℂ z).re := by
    intro z
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hsq, map_sum, Finset.sum_mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  rw [map_mul, star_osc]
  calc
    x j * osc (γ j) u * (starRingEnd ℂ (x k) * osc (-γ k) u)
        = x j * starRingEnd ℂ (x k) * (osc (γ j) u * osc (-γ k) u) := by ring
    _ = x j * starRingEnd ℂ (x k) * osc (γ j - γ k) u := by
        rw [osc_mul_osc, sub_eq_add_neg]

lemma hasDerivAt_osc (θ u : ℝ) :
    HasDerivAt (fun t : ℝ => osc θ t) ((-(θ : ℂ) * Complex.I) * osc θ u) u := by
  unfold osc
  have h1 : HasDerivAt (fun t : ℝ => (-(θ : ℂ) * Complex.I) * (t : ℂ))
      (-(θ : ℂ) * Complex.I) u := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (-(θ : ℂ) * Complex.I)
  simpa [mul_comm, mul_left_comm, mul_assoc] using h1.cexp

lemma continuous_osc (θ : ℝ) : Continuous (fun u : ℝ => osc θ u) := by
  unfold osc
  fun_prop

lemma integral_finset_sum_real {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ u in a..b, ∑ i ∈ s, f i u) = ∑ i ∈ s, ∫ u in a..b, f i u := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have hfi : IntervalIntegrable (f i) MeasureTheory.volume a b :=
      hf i (Finset.mem_insert_self i s)
    have hfs : IntervalIntegrable (fun u => ∑ j ∈ s, f j u) MeasureTheory.volume a b := by
      have : ∀ t : Finset ι, (∀ j ∈ t, IntervalIntegrable (f j) MeasureTheory.volume a b) →
          IntervalIntegrable (fun u => ∑ j ∈ t, f j u) MeasureTheory.volume a b := by
        intro t
        induction t using Finset.induction_on with
        | empty =>
          intro _
          simp [intervalIntegrable_const]
        | insert x t hx iht =>
          intro ht
          simp_rw [Finset.sum_insert hx]
          exact (ht x (Finset.mem_insert_self x t)).add
            (iht fun j hj => ht j (Finset.mem_insert_of_mem hj))
      exact this s (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    rw [intervalIntegral.integral_add hfi hfs, ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

lemma sum_sq_cs {m : ℕ} (f : Fin m → ℝ) :
    (∑ k : Fin m, f k) ^ 2 ≤ (m : ℝ) * ∑ k : Fin m, f k ^ 2 := by
  have hnn : 0 ≤ ∑ j : Fin m, ∑ k : Fin m, (f j - f k) ^ 2 :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => sq_nonneg _
  have hexp : ∑ j : Fin m, ∑ k : Fin m, (f j - f k) ^ 2 =
      2 * (m : ℝ) * (∑ k : Fin m, f k ^ 2) - 2 * (∑ k : Fin m, f k) ^ 2 := by
    have hinner : ∀ j : Fin m, ∑ k : Fin m, (f j - f k) ^ 2 =
        (m : ℝ) * f j ^ 2 - 2 * f j * (∑ k : Fin m, f k) + ∑ k : Fin m, f k ^ 2 := by
      intro j
      have h1 : ∀ k : Fin m, (f j - f k) ^ 2 = f j ^ 2 - 2 * f j * f k + f k ^ 2 := fun k => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h2 : ∑ j : Fin m, 2 * f j * ∑ k : Fin m, f k = 2 * (∑ k : Fin m, f k) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      ring
    rw [h2]
    ring
  linarith

lemma sum_inv_sq_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, ((n : ℝ) ^ 2)⁻¹ ≤ 2 - (N : ℝ)⁻¹ := by
  induction N, hN using Nat.le_induction with
  | base =>
    norm_num
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have hstep : (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ (k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹ := by
      push_cast
      have hdiff : (k : ℝ)⁻¹ - ((k : ℝ) + 1)⁻¹ = ((k : ℝ) * ((k : ℝ) + 1))⁻¹ := by
        field_simp
        ring
      rw [hdiff]
      have hmul : (k : ℝ) * ((k : ℝ) + 1) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
      exact inv_anti₀ (mul_pos hk_pos hk1_pos) hmul
    linarith

lemma separated_sum_pos {m : ℕ} {δ : ℝ} (hδ : 0 < δ) (γ : Fin m → ℝ)
    (hsep : ∀ i j : Fin m, i ≠ j → δ ≤ |γ i - γ j|) (j : Fin m) :
    ∑ k ∈ Finset.univ.filter (fun k => γ j < γ k), ((γ j - γ k) ^ 2)⁻¹ ≤ 2 / δ ^ 2 := by
  set S := Finset.univ.filter (fun k : Fin m => γ j < γ k)
  let r : Fin m → ℕ := fun k => ⌊(γ k - γ j) / δ⌋₊
  have hr_ge1 : ∀ k ∈ S, 1 ≤ r k := by
    intro k hk
    have hlt : γ j < γ k := (Finset.mem_filter.mp hk).2
    have hne : k ≠ j := fun h => by subst h; exact lt_irrefl _ hlt
    have hge : δ ≤ |γ k - γ j| := hsep k j hne
    rw [abs_of_pos (sub_pos.mpr hlt)] at hge
    have hdiv : (1 : ℝ) ≤ (γ k - γ j) / δ := (one_le_div hδ).mpr hge
    exact Nat.le_floor hdiv
  have hr_inj : Set.InjOn r S := by
    intro k₁ hk₁ k₂ hk₂ heq
    by_contra hne
    have hlt1 : γ j < γ k₁ := (Finset.mem_filter.mp hk₁).2
    have hlt2 : γ j < γ k₂ := (Finset.mem_filter.mp hk₂).2
    have h1_nonneg : 0 ≤ (γ k₁ - γ j) / δ := div_nonneg (sub_nonneg.mpr (le_of_lt hlt1)) (le_of_lt hδ)
    have h2_nonneg : 0 ≤ (γ k₂ - γ j) / δ := div_nonneg (sub_nonneg.mpr (le_of_lt hlt2)) (le_of_lt hδ)
    have h1_lo : (r k₁ : ℝ) ≤ (γ k₁ - γ j) / δ := Nat.floor_le h1_nonneg
    have h1_hi : (γ k₁ - γ j) / δ < (r k₁ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2_lo : (r k₂ : ℝ) ≤ (γ k₂ - γ j) / δ := Nat.floor_le h2_nonneg
    have h2_hi : (γ k₂ - γ j) / δ < (r k₂ : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [heq] at h1_lo h1_hi
    have habs : |(γ k₁ - γ j) / δ - (γ k₂ - γ j) / δ| < 1 := by
      rw [abs_lt]
      constructor <;> linarith
    have hsep12 : δ ≤ |γ k₁ - γ k₂| := hsep k₁ k₂ hne
    have hge1 : 1 ≤ |(γ k₁ - γ j) / δ - (γ k₂ - γ j) / δ| := by
      have hrew : (γ k₁ - γ j) / δ - (γ k₂ - γ j) / δ = (γ k₁ - γ k₂) / δ := by ring
      rw [hrew, abs_div, abs_of_pos hδ]
      exact (one_le_div hδ).mpr hsep12
    linarith
  have hterm : ∀ k ∈ S, ((γ j - γ k) ^ 2)⁻¹ ≤ (δ ^ 2)⁻¹ * ((r k : ℝ) ^ 2)⁻¹ := by
    intro k hk
    have hlt : γ j < γ k := (Finset.mem_filter.mp hk).2
    have hr1 : (1 : ℝ) ≤ r k := Nat.one_le_cast.mpr (hr_ge1 k hk)
    have hle : (r k : ℝ) * δ ≤ γ k - γ j := by
      have := Nat.floor_le (div_nonneg (sub_nonneg.mpr (le_of_lt hlt)) (le_of_lt hδ))
      exact (le_div_iff₀ hδ).mp this
    have hsq : ((r k : ℝ) * δ) ^ 2 ≤ (γ j - γ k) ^ 2 := by
      have hpos : 0 ≤ (r k : ℝ) * δ := by positivity
      have h1 : ((r k : ℝ) * δ) ^ 2 ≤ (γ k - γ j) ^ 2 := by nlinarith
      linarith [show (γ k - γ j) ^ 2 = (γ j - γ k) ^ 2 by ring]
    have hpos_sq : 0 < ((r k : ℝ) * δ) ^ 2 := by positivity
    have hinv := inv_anti₀ hpos_sq hsq
    calc
      ((γ j - γ k) ^ 2)⁻¹ ≤ (((r k : ℝ) * δ) ^ 2)⁻¹ := hinv
      _ = (δ ^ 2)⁻¹ * ((r k : ℝ) ^ 2)⁻¹ := by ring
  set N := max 1 (S.sup r)
  have hsub : S.image r ⊆ Finset.Icc 1 N := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨k, hk, rfl⟩
    refine Finset.mem_Icc.mpr ⟨hr_ge1 k hk, le_trans (Finset.le_sup hk) (le_max_right _ _)⟩
  calc
    ∑ k ∈ S, ((γ j - γ k) ^ 2)⁻¹
        ≤ ∑ k ∈ S, (δ ^ 2)⁻¹ * ((r k : ℝ) ^ 2)⁻¹ := Finset.sum_le_sum hterm
    _ = (δ ^ 2)⁻¹ * ∑ k ∈ S, ((r k : ℝ) ^ 2)⁻¹ := by rw [← Finset.mul_sum]
    _ = (δ ^ 2)⁻¹ * ∑ n ∈ S.image r, ((n : ℝ) ^ 2)⁻¹ := by
        rw [Finset.sum_image (fun a ha b hb hab => hr_inj ha hb hab)]
    _ ≤ (δ ^ 2)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ((n : ℝ) ^ 2)⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ (δ ^ 2)⁻¹ * (2 - (N : ℝ)⁻¹) := by
        refine mul_le_mul_of_nonneg_left (sum_inv_sq_le N (le_max_left _ _)) (by positivity)
    _ ≤ (δ ^ 2)⁻¹ * 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
        linarith
    _ = 2 / δ ^ 2 := by ring

lemma separated_sum_all {m : ℕ} {δ : ℝ} (hδ : 0 < δ) (γ : Fin m → ℝ)
    (hsep : ∀ i j : Fin m, i ≠ j → δ ≤ |γ i - γ j|) (j : Fin m) :
    ∑ k ∈ Finset.univ.erase j, ((γ j - γ k) ^ 2)⁻¹ ≤ 4 / δ ^ 2 := by
  let Spos := Finset.univ.filter (fun k : Fin m => γ j < γ k)
  let Sneg := Finset.univ.filter (fun k : Fin m => γ k < γ j)
  have hdisj : Disjoint Spos Sneg := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    have h1 : γ j < γ k := (Finset.mem_filter.mp hk1).2
    have h2 : γ k < γ j := (Finset.mem_filter.mp hk2).2
    linarith
  have hunion : Finset.univ.erase j = Spos ∪ Sneg := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_filter, true_and, Spos, Sneg]
    constructor
    · intro hne
      have hge : δ ≤ |γ k - γ j| := hsep k j hne
      have hneγ : γ k ≠ γ j := by
        intro heq
        rw [heq, sub_self, abs_zero] at hge
        linarith
      rcases lt_or_gt_of_ne hneγ with h | h
      · exact Or.inr h
      · exact Or.inl h
    · intro h
      rcases h with h | h <;> intro heq <;> subst heq <;> exact lt_irrefl _ h
  rw [hunion, Finset.sum_union hdisj]
  have hpos_bound : ∑ k ∈ Spos, ((γ j - γ k) ^ 2)⁻¹ ≤ 2 / δ ^ 2 :=
    separated_sum_pos hδ γ hsep j
  have hsep_neg : ∀ i₁ i₂ : Fin m, i₁ ≠ i₂ → δ ≤ |(-γ i₁) - (-γ i₂)| := by
    intro i₁ i₂ hne
    have h : (-γ i₁) - (-γ i₂) = -(γ i₁ - γ i₂) := by ring
    rw [h, abs_neg]
    exact hsep i₁ i₂ hne
  have hneg_bound := separated_sum_pos hδ (fun k => -γ k) hsep_neg j
  have hneg_eq : ∑ k ∈ Sneg, ((γ j - γ k) ^ 2)⁻¹ =
      ∑ k ∈ Finset.univ.filter (fun k => -γ j < -γ k), ((-γ j - -γ k) ^ 2)⁻¹ := by
    refine Finset.sum_congr ?_ (fun k _ => by ring)
    ext k
    simp [Sneg, neg_lt_neg_iff]
  rw [hneg_eq]
  exact (add_le_add hpos_bound hneg_bound).trans_eq (by ring)

noncomputable def hatW (T a θ : ℝ) : ℂ :=
  (∫ u in (-a)..(0 : ℝ), ((1 + u / a : ℝ) : ℂ) * osc θ u) +
  (∫ u in (0 : ℝ)..T, osc θ u) +
  (∫ u in T..(T + a), ((1 - (u - T) / a : ℝ) : ℂ) * osc θ u)

lemma hatW_zero (T a : ℝ) (ha : a ≠ 0) : hatW T a 0 = ((T + a : ℝ) : ℂ) := by
  unfold hatW
  simp only [osc_zero, mul_one, intervalIntegral.integral_ofReal]
  have h2 : (∫ u in (0 : ℝ)..T, (1 : ℂ)) = ((T : ℝ) : ℂ) := by simp
  have hr1 : ∫ u in (-a)..(0 : ℝ), (1 + u / a : ℝ) = a / 2 := by
    have hd : ∀ u ∈ Set.uIcc (-a) 0,
        HasDerivAt (fun t : ℝ => t + t ^ 2 / (2 * a)) (1 + u / a) u := by
      intro u _
      have h_id := hasDerivAt_id u
      have h_sq : HasDerivAt (fun t : ℝ => t ^ 2 / (2 * a)) (u / a) u := by
        have := (hasDerivAt_pow 2 u).div_const (2 * a)
        convert this using 1
        field_simp
        ring
      exact h_id.add h_sq
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous (fun t : ℝ => 1 + t / a)).intervalIntegrable _ _)]
    field_simp
    ring
  have hr3 : ∫ u in T..(T + a), (1 - (u - T) / a : ℝ) = a / 2 := by
    have hd : ∀ u ∈ Set.uIcc T (T + a),
        HasDerivAt (fun t : ℝ => t - (t - T) ^ 2 / (2 * a)) (1 - (u - T) / a) u := by
      intro u _
      have h_id := hasDerivAt_id u
      have h_sub : HasDerivAt (fun t : ℝ => t - T) 1 u := by
        simpa using (hasDerivAt_id u).sub_const T
      have h_sq : HasDerivAt (fun t : ℝ => (t - T) ^ 2 / (2 * a)) ((u - T) / a) u := by
        have := (h_sub.pow 2).div_const (2 * a)
        convert this using 1
        field_simp
        ring
      exact h_id.sub h_sq
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous (fun t : ℝ => 1 - (t - T) / a)).intervalIntegrable _ _)]
    field_simp
    ring
  rw [h2, hr1, hr3]
  push_cast
  ring

lemma norm_hatW_le (T a θ : ℝ) (ha : 0 < a) (hθ : θ ≠ 0) :
    ‖hatW T a θ‖ ≤ 4 / (a * θ ^ 2) := by
  let c : ℂ := -(θ : ℂ) * Complex.I
  have hc : c ≠ 0 := by
    simp [c, hθ, Complex.I_ne_zero]
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ha)
  have hθC : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ
  have hosc_d : ∀ u : ℝ, HasDerivAt (fun t : ℝ => osc θ t / c) (osc θ u) u := by
    intro u
    have := (hasDerivAt_osc θ u).div_const c
    convert this using 1
    dsimp only [c]
    field_simp [hθC, Complex.I_ne_zero]
  have hosc_d2 : ∀ u : ℝ,
      HasDerivAt (fun t : ℝ => osc θ t / ((a : ℂ) * c ^ 2)) (osc θ u / ((a : ℂ) * c)) u := by
    intro u
    have := (hasDerivAt_osc θ u).div_const ((a : ℂ) * c ^ 2)
    convert this using 1
    dsimp only [c]
    field_simp [haC, hθC, Complex.I_ne_zero]
  have h1 : ∫ u in (-a)..(0 : ℝ), ((1 + u / a : ℝ) : ℂ) * osc θ u =
      1 / c - (1 - osc θ (-a)) / ((a : ℂ) * c ^ 2) := by
    have hd : ∀ u ∈ Set.uIcc (-a) 0,
        HasDerivAt (fun t : ℝ =>
          ((1 + t / a : ℝ) : ℂ) * (osc θ t / c) - osc θ t / ((a : ℂ) * c ^ 2))
          (((1 + u / a : ℝ) : ℂ) * osc θ u) u := by
      intro u _
      have htr : HasDerivAt (fun t : ℝ => 1 + t / a) (1 / a) u := by
        simpa using ((hasDerivAt_id u).div_const a).const_add 1
      have hl : HasDerivAt (fun t : ℝ => ((1 + t / a : ℝ) : ℂ)) (1 / (a : ℂ)) u := by
        simpa using htr.ofReal_comp
      have hprod := hl.mul (hosc_d u)
      convert hprod.sub (hosc_d2 u) using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (((by fun_prop : Continuous (fun t : ℝ => ((1 + t / a : ℝ) : ℂ))).mul
        (continuous_osc θ)).intervalIntegrable _ _)]
    have h0 : osc θ 0 = 1 := by simp [osc]
    rw [h0]
    have ha_div : -a / a = -1 := by field_simp [ne_of_gt ha]
    rw [ha_div]
    push_cast
    field_simp [haC, hc]
    ring
  have h2 : ∫ u in (0 : ℝ)..T, osc θ u = (osc θ T - 1) / c := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hosc_d u)
      ((continuous_osc θ).intervalIntegrable _ _)]
    have h0 : osc θ 0 = 1 := by simp [osc]
    rw [h0]
    ring
  have h3 : ∫ u in T..(T + a), ((1 - (u - T) / a : ℝ) : ℂ) * osc θ u =
      -osc θ T / c + (osc θ (T + a) - osc θ T) / ((a : ℂ) * c ^ 2) := by
    have hd : ∀ u ∈ Set.uIcc T (T + a),
        HasDerivAt (fun t : ℝ =>
          ((1 - (t - T) / a : ℝ) : ℂ) * (osc θ t / c) + osc θ t / ((a : ℂ) * c ^ 2))
          (((1 - (u - T) / a : ℝ) : ℂ) * osc θ u) u := by
      intro u _
      have htr : HasDerivAt (fun t : ℝ => 1 - (t - T) / a) (-1 / a) u := by
        have hs : HasDerivAt (fun t : ℝ => t - T) 1 u := by
          simpa using (hasDerivAt_id u).sub_const T
        have := (hs.div_const a).const_sub 1
        convert this using 1
        ring
      have hl : HasDerivAt (fun t : ℝ => ((1 - (t - T) / a : ℝ) : ℂ)) (-1 / (a : ℂ)) u := by
        simpa using htr.ofReal_comp
      have hprod := hl.mul (hosc_d u)
      convert hprod.add (hosc_d2 u) using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (((by fun_prop : Continuous (fun t : ℝ => ((1 - (t - T) / a : ℝ) : ℂ))).mul
        (continuous_osc θ)).intervalIntegrable _ _)]
    have hta : T + a - T = a := by ring
    have ha_div : a / a = 1 := div_self (ne_of_gt ha)
    have hts : T - T = 0 := sub_self T
    rw [hta, ha_div, hts, zero_div]
    push_cast
    field_simp [haC, hc]
    ring
  have hW : hatW T a θ = (osc θ (-a) - 1 + osc θ (T + a) - osc θ T) / ((a : ℂ) * c ^ 2) := by
    unfold hatW
    rw [h1, h2, h3]
    field_simp [haC, hc]
    ring
  rw [hW, norm_div]
  have hnum : ‖osc θ (-a) - 1 + osc θ (T + a) - osc θ T‖ ≤ 4 := by
    calc
      ‖osc θ (-a) - 1 + osc θ (T + a) - osc θ T‖
          ≤ ‖osc θ (-a) - 1 + osc θ (T + a)‖ + ‖osc θ T‖ := norm_sub_le _ _
      _ ≤ (‖osc θ (-a) - 1‖ + ‖osc θ (T + a)‖) + ‖osc θ T‖ := by
          gcongr
          exact norm_add_le _ _
      _ ≤ ((‖osc θ (-a)‖ + ‖(1 : ℂ)‖) + ‖osc θ (T + a)‖) + ‖osc θ T‖ := by
          gcongr
          exact norm_sub_le _ _
      _ = 4 := by
          rw [norm_osc, norm_osc, norm_osc, norm_one]
          norm_num
  have hden : ‖(a : ℂ) * c ^ 2‖ = a * θ ^ 2 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ha)]
    have hc_norm : ‖c‖ = |θ| := by simp [c]
    rw [hc_norm, sq_abs]
  rw [hden]
  exact div_le_div_of_nonneg_right hnum (by positivity)

lemma integral_weight_norm_sq {m : ℕ} (γ : Fin m → ℝ) (x : Fin m → ℂ)
    (w : ℝ → ℝ) (hw : Continuous w) (a b : ℝ) :
    (∫ u in a..b, w u * ‖∑ k : Fin m, x k * osc (γ k) u‖ ^ 2) =
      ∑ j : Fin m, ∑ k : Fin m,
        (x j * starRingEnd ℂ (x k) * ∫ u in a..b, ((w u : ℝ) : ℂ) * osc (γ j - γ k) u).re := by
  have hpw : ∀ u : ℝ, w u * ‖∑ k : Fin m, x k * osc (γ k) u‖ ^ 2 =
      ∑ j : Fin m, ∑ k : Fin m,
        (x j * starRingEnd ℂ (x k) * (((w u : ℝ) : ℂ) * osc (γ j - γ k) u)).re := by
    intro u
    rw [norm_sum_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hre : ∀ (r : ℝ) (z : ℂ), r * z.re = (z * (r : ℂ)).re := by
      intro r z; simp [mul_comm]
    rw [hre]
    congr 1
    ring
  simp_rw [hpw]
  have hterm_cont : ∀ j k : Fin m, Continuous (fun u : ℝ =>
      x j * starRingEnd ℂ (x k) * (((w u : ℝ) : ℂ) * osc (γ j - γ k) u)) := fun j k =>
    continuous_const.mul ((Complex.continuous_ofReal.comp hw).mul (continuous_osc _))
  rw [integral_finset_sum_real]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finset_sum_real]
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hint : IntervalIntegrable
          (fun u : ℝ => x j * starRingEnd ℂ (x k) * (((w u : ℝ) : ℂ) * osc (γ j - γ k) u))
          MeasureTheory.volume a b := (hterm_cont j k).intervalIntegrable a b
      have hcomm := Complex.reCLM.intervalIntegral_comp_comm hint
      simp only [Complex.reCLM_apply] at hcomm
      rw [hcomm, intervalIntegral.integral_const_mul]
    · intro k _
      exact (Complex.continuous_re.comp (hterm_cont j k)).intervalIntegrable a b
  · intro j _
    have hc : Continuous (fun u : ℝ => ∑ k : Fin m,
        (x j * starRingEnd ℂ (x k) * (((w u : ℝ) : ℂ) * osc (γ j - γ k) u)).re) := by
      have : ∀ k : Fin m, Continuous (fun u : ℝ =>
          (x j * starRingEnd ℂ (x k) * (((w u : ℝ) : ℂ) * osc (γ j - γ k) u)).re) :=
        fun k => Complex.continuous_re.comp (hterm_cont j k)
      fun_prop
    exact hc.intervalIntegrable a b

lemma continuous_large_sieve {m : ℕ} {δ T : ℝ} (hδ : 0 < δ) (_hT : 0 ≤ T)
    (γ : Fin m → ℝ) (x : Fin m → ℂ)
    (hsep : ∀ i j : Fin m, i ≠ j → δ ≤ |γ i - γ j|) :
    (∫ u in (0 : ℝ)..T, ‖∑ k : Fin m, x k * osc (γ k) u‖ ^ 2) ≤
      (T + 3 * Real.pi / δ) * ∑ k : Fin m, ‖x k‖ ^ 2 := by
  set a : ℝ := 4 / δ
  have ha : 0 < a := div_pos (by norm_num) hδ
  set P : ℝ → ℂ := fun u => ∑ k : Fin m, x k * osc (γ k) u
  have h1_nonneg : 0 ≤ ∫ u in (-a)..(0 : ℝ), (1 + u / a) * ‖P u‖ ^ 2 := by
    refine intervalIntegral.integral_nonneg (by linarith) fun u hu => ?_
    have hlin : 0 ≤ 1 + u / a := by
      have : -1 ≤ u / a := (le_div_iff₀ ha).mpr (by linarith [hu.1])
      linarith
    exact mul_nonneg hlin (sq_nonneg _)
  have h3_nonneg : 0 ≤ ∫ u in T..(T + a), (1 - (u - T) / a) * ‖P u‖ ^ 2 := by
    refine intervalIntegral.integral_nonneg (by linarith) fun u hu => ?_
    have hlin : 0 ≤ 1 - (u - T) / a := by
      have : (u - T) / a ≤ 1 := (div_le_iff₀ ha).mpr (by linarith [hu.2])
      linarith
    exact mul_nonneg hlin (sq_nonneg _)
  set J : ℝ :=
    (∫ u in (-a)..(0 : ℝ), (1 + u / a) * ‖P u‖ ^ 2) +
    (∫ u in (0 : ℝ)..T, ‖P u‖ ^ 2) +
    (∫ u in T..(T + a), (1 - (u - T) / a) * ‖P u‖ ^ 2)
  have hleJ : (∫ u in (0 : ℝ)..T, ‖P u‖ ^ 2) ≤ J := by
    dsimp only [J]
    linarith
  have hJ_eq : J = ∑ j : Fin m, ∑ k : Fin m,
      (x j * starRingEnd ℂ (x k) * hatW T a (γ j - γ k)).re := by
    have he1 := integral_weight_norm_sq γ x (fun u => 1 + u / a) (by fun_prop) (-a) 0
    have he2 := integral_weight_norm_sq γ x (fun _ => 1) continuous_const 0 T
    simp only [one_mul, Complex.ofReal_one] at he2
    have he3 := integral_weight_norm_sq γ x (fun u => 1 - (u - T) / a) (by fun_prop) T (T + a)
    dsimp only [J, P]
    rw [he1, he2, he3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold hatW
    simp only [mul_add, Complex.add_re]
  have hJ_bound : J ≤ (T + a + 4 / (a * δ ^ 2) * 4) * ∑ k : Fin m, ‖x k‖ ^ 2 := by
    rw [hJ_eq]
    have hsplit : ∀ j : Fin m,
        ∑ k : Fin m, (x j * starRingEnd ℂ (x k) * hatW T a (γ j - γ k)).re =
          (T + a) * ‖x j‖ ^ 2 +
            ∑ k ∈ Finset.univ.erase j, (x j * starRingEnd ℂ (x k) * hatW T a (γ j - γ k)).re := by
      intro j
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      congr 1
      rw [sub_self, hatW_zero T a (ne_of_gt ha)]
      have h1 : x j * starRingEnd ℂ (x j) = ((‖x j‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [h1]
      norm_cast
      ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hoff : ∑ j : Fin m, ∑ k ∈ Finset.univ.erase j,
          (x j * starRingEnd ℂ (x k) * hatW T a (γ j - γ k)).re ≤
        (4 / (a * δ ^ 2) * 4) * ∑ k : Fin m, ‖x k‖ ^ 2 := by
      have h1 : ∑ j : Fin m, ∑ k ∈ Finset.univ.erase j,
            (x j * starRingEnd ℂ (x k) * hatW T a (γ j - γ k)).re ≤
          ∑ j : Fin m, ∑ k ∈ Finset.univ.erase j,
            ‖x j‖ * ‖x k‖ * (4 / (a * (γ j - γ k) ^ 2)) := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k hk => ?_
        have hne : j ≠ k := (Finset.mem_erase.mp hk).1.symm
        have hγne : γ j - γ k ≠ 0 := by
          intro heq
          have hge := hsep j k hne
          rw [heq, abs_zero] at hge
          linarith
        calc
          (x j * starRingEnd ℂ (x k) * hatW T a (γ j - γ k)).re
              ≤ ‖x j * starRingEnd ℂ (x k) * hatW T a (γ j - γ k)‖ := Complex.re_le_norm _
          _ = ‖x j‖ * ‖x k‖ * ‖hatW T a (γ j - γ k)‖ := by
              rw [norm_mul, norm_mul, Complex.norm_conj]
          _ ≤ ‖x j‖ * ‖x k‖ * (4 / (a * (γ j - γ k) ^ 2)) := by
              refine mul_le_mul_of_nonneg_left (norm_hatW_le T a (γ j - γ k) ha hγne) (by positivity)
      have h2 : ∑ j : Fin m, ∑ k ∈ Finset.univ.erase j,
            ‖x j‖ * ‖x k‖ * (4 / (a * (γ j - γ k) ^ 2)) ≤
          ∑ j : Fin m, ∑ k ∈ Finset.univ.erase j,
            ((‖x j‖ ^ 2 + ‖x k‖ ^ 2) / 2) * (4 / (a * (γ j - γ k) ^ 2)) := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        nlinarith [sq_nonneg (‖x j‖ - ‖x k‖)]
      have h3 : ∑ j : Fin m, ∑ k ∈ Finset.univ.erase j,
            ((‖x j‖ ^ 2 + ‖x k‖ ^ 2) / 2) * (4 / (a * (γ j - γ k) ^ 2)) =
          ∑ j : Fin m, ‖x j‖ ^ 2 * ∑ k ∈ Finset.univ.erase j, (4 / (a * (γ j - γ k) ^ 2)) := by
        have hsym : ∑ j : Fin m, ∑ k ∈ Finset.univ.erase j,
              (‖x k‖ ^ 2 / 2) * (4 / (a * (γ j - γ k) ^ 2)) =
            ∑ j : Fin m, ∑ k ∈ Finset.univ.erase j,
              (‖x j‖ ^ 2 / 2) * (4 / (a * (γ j - γ k) ^ 2)) := by
          have hpair : ∀ (g : Fin m → Fin m → ℝ),
              ∑ j : Fin m, ∑ k ∈ Finset.univ.erase j, g j k =
                ∑ k : Fin m, ∑ j ∈ Finset.univ.erase k, g j k := by
            intro g
            have h1' : ∀ j : Fin m, ∑ k ∈ Finset.univ.erase j, g j k =
                ∑ k : Fin m, if k ≠ j then g j k else 0 := by
              intro j
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ (fun _ _ => rfl)
              ext k; simp
            have h2' : ∀ k : Fin m, ∑ j ∈ Finset.univ.erase k, g j k =
                ∑ j : Fin m, if k ≠ j then g j k else 0 := by
              intro k
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ (fun _ _ => rfl)
              ext j; simp [ne_comm]
            simp_rw [h1', h2']
            exact Finset.sum_comm
          rw [hpair]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          have hsq : (γ k - γ j) ^ 2 = (γ j - γ k) ^ 2 := by ring
          rw [hsq]
        have hsplit2 : ∑ j : Fin m, ∑ k ∈ Finset.univ.erase j,
              ((‖x j‖ ^ 2 + ‖x k‖ ^ 2) / 2) * (4 / (a * (γ j - γ k) ^ 2)) =
            (∑ j : Fin m, ∑ k ∈ Finset.univ.erase j,
              (‖x j‖ ^ 2 / 2) * (4 / (a * (γ j - γ k) ^ 2))) +
            (∑ j : Fin m, ∑ k ∈ Finset.univ.erase j,
              (‖x k‖ ^ 2 / 2) * (4 / (a * (γ j - γ k) ^ 2))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hsplit2, hsym, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      have h4 : ∑ j : Fin m, ‖x j‖ ^ 2 * ∑ k ∈ Finset.univ.erase j, (4 / (a * (γ j - γ k) ^ 2)) ≤
          (4 / (a * δ ^ 2) * 4) * ∑ j : Fin m, ‖x j‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        have hinner : ∑ k ∈ Finset.univ.erase j, (4 / (a * (γ j - γ k) ^ 2)) ≤
            4 / (a * δ ^ 2) * 4 := by
          have hrew : ∀ k : Fin m, 4 / (a * (γ j - γ k) ^ 2) = (4 / a) * ((γ j - γ k) ^ 2)⁻¹ := by
            intro k
            rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]
            ring
          simp_rw [hrew]
          rw [← Finset.mul_sum]
          have hsep_j := separated_sum_all hδ γ hsep j
          have := mul_le_mul_of_nonneg_left hsep_j (by positivity : (0 : ℝ) ≤ 4 / a)
          calc
            4 / a * ∑ k ∈ Finset.univ.erase j, ((γ j - γ k) ^ 2)⁻¹
                ≤ 4 / a * (4 / δ ^ 2) := this
            _ = 4 / (a * δ ^ 2) * 4 := by ring
        calc
          ‖x j‖ ^ 2 * ∑ k ∈ Finset.univ.erase j, (4 / (a * (γ j - γ k) ^ 2))
              ≤ ‖x j‖ ^ 2 * (4 / (a * δ ^ 2) * 4) :=
                mul_le_mul_of_nonneg_left hinner (sq_nonneg _)
          _ = 4 / (a * δ ^ 2) * 4 * ‖x j‖ ^ 2 := by ring
      linarith
    linarith
  have hconst : T + a + 4 / (a * δ ^ 2) * 4 ≤ T + 3 * Real.pi / δ := by
    have hval : a + 4 / (a * δ ^ 2) * 4 = 8 / δ := by
      dsimp only [a]
      field_simp [ne_of_gt hδ]
      ring
    have hpi : (8 : ℝ) ≤ 3 * Real.pi := by linarith [Real.pi_gt_three]
    have hdiv : 8 / δ ≤ 3 * Real.pi / δ := div_le_div_of_nonneg_right hpi (le_of_lt hδ)
    linarith
  calc
    (∫ u in (0 : ℝ)..T, ‖P u‖ ^ 2) ≤ J := hleJ
    _ ≤ (T + a + 4 / (a * δ ^ 2) * 4) * ∑ k : Fin m, ‖x k‖ ^ 2 := hJ_bound
    _ ≤ (T + 3 * Real.pi / δ) * ∑ k : Fin m, ‖x k‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_right hconst ?_
        exact Finset.sum_nonneg fun k _ => sq_nonneg _

noncomputable def fTerm (θ : ℝ) (t : ℝ) : ℂ :=
  ((t⁻¹ : ℝ) : ℂ) * osc θ (Real.log t)

lemma hasDerivAt_fTerm (θ t : ℝ) (ht : 0 < t) :
    HasDerivAt (fTerm θ)
      ((-(1 : ℂ) - (θ : ℂ) * Complex.I) * (((t ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) * osc θ (Real.log t)) t := by
  unfold fTerm
  have hinv : HasDerivAt (fun s : ℝ => ((s⁻¹ : ℝ) : ℂ)) (((-(t ^ 2)⁻¹ : ℝ) : ℂ)) t :=
    (hasDerivAt_inv (ne_of_gt ht)).ofReal_comp
  have hlog : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log (ne_of_gt ht)
  have hosc : HasDerivAt (fun s : ℝ => osc θ (Real.log s))
      ((-(θ : ℂ) * Complex.I) * osc θ (Real.log t) * ((t⁻¹ : ℝ) : ℂ)) t := by
    have h1 := (hasDerivAt_osc θ (Real.log t)).scomp t hlog
    refine h1.congr_deriv ?_
    rw [Complex.real_smul]
    ring
  have hmul := hinv.mul hosc
  convert hmul using 1
  push_cast
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
  field_simp [htC]
  ring

lemma integral_fTerm_eq_integral_osc (θ : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in a..b, fTerm θ t = ∫ u in Real.log a..Real.log b, osc θ u := by
  by_cases hθ : θ = 0
  · subst hθ
    simp only [fTerm, osc_zero, mul_one, intervalIntegral.integral_ofReal]
    rw [integral_inv_of_pos ha hb, Real.log_div (ne_of_gt hb) (ne_of_gt ha)]
    simp
  · let c : ℂ := -(θ : ℂ) * Complex.I
    have hθC : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ
    have hc : c ≠ 0 := by simp [c, hθ, Complex.I_ne_zero]
    have hd1 : ∀ t ∈ Set.uIcc a b,
        HasDerivAt (fun s : ℝ => osc θ (Real.log s) / c) (fTerm θ t) t := by
      intro t ht
      have ht_pos : 0 < t := by
        rcases Set.mem_uIcc.mp ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
      have hlog : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log (ne_of_gt ht_pos)
      have h1 := ((hasDerivAt_osc θ (Real.log t)).scomp t hlog).div_const c
      refine h1.congr_deriv ?_
      unfold fTerm
      dsimp only [c]
      rw [Complex.real_smul]
      field_simp [hθC, Complex.I_ne_zero]
    have hint1 : IntervalIntegrable (fTerm θ) MeasureTheory.volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      intro t ht
      have ht_pos : 0 < t := by
        rcases Set.mem_uIcc.mp ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
      exact (hasDerivAt_fTerm θ t ht_pos).continuousAt.continuousWithinAt
    have hd2 : ∀ u ∈ Set.uIcc (Real.log a) (Real.log b),
        HasDerivAt (fun s : ℝ => osc θ s / c) (osc θ u) u := by
      intro u _
      have := (hasDerivAt_osc θ u).div_const c
      convert this using 1
      dsimp only [c]
      field_simp [hθC, Complex.I_ne_zero]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd1 hint1,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hd2
          ((continuous_osc θ).intervalIntegrable _ _)]

lemma trap_step_bound (θ : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    ‖(fTerm θ (n : ℝ) + fTerm θ ((n + 1 : ℕ) : ℝ)) / 2 -
        ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), fTerm θ t‖ ≤
      ((1 + |θ|) / 2) * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let fp : ℝ → ℂ := fun t =>
    (-(1 : ℂ) - (θ : ℂ) * Complex.I) * (((t ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) * osc θ (Real.log t)
  have ht_pos_uIcc : ∀ t ∈ Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ), 0 < t := by
    intro t ht
    rcases Set.mem_uIcc.mp ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  have hcont_f : ContinuousOn (fTerm θ) (Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ)) :=
    fun t ht => (hasDerivAt_fTerm θ t (ht_pos_uIcc t ht)).continuousAt.continuousWithinAt
  have hcont_fp : ContinuousOn fp (Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
    intro t ht
    have ht_ne : t ≠ 0 := ne_of_gt (ht_pos_uIcc t ht)
    have h1 : ContinuousAt (fun s : ℝ => (((s ^ 2 : ℝ)⁻¹ : ℝ) : ℂ)) t :=
      Complex.continuous_ofReal.continuousAt.comp
        ((continuous_pow 2).continuousAt.inv₀ (pow_ne_zero 2 ht_ne))
    have h2 : ContinuousAt (fun s : ℝ => osc θ (Real.log s)) t :=
      (continuous_osc θ).continuousAt.comp (Real.continuousAt_log ht_ne)
    exact ((continuousAt_const.mul h1).mul h2).continuousWithinAt
  have hIBP : (fTerm θ (n : ℝ) + fTerm θ ((n + 1 : ℕ) : ℝ)) / 2 -
        ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), fTerm θ t =
      ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ),
        (((t - (n : ℝ) - 1 / 2 : ℝ) : ℂ) * fp t) := by
    have hd : ∀ t ∈ Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ),
        HasDerivAt (fun s : ℝ => ((s - (n : ℝ) - 1 / 2 : ℝ) : ℂ) * fTerm θ s)
          (fTerm θ t + ((t - (n : ℝ) - 1 / 2 : ℝ) : ℂ) * fp t) t := by
      intro t ht
      have hr : HasDerivAt (fun s : ℝ => s - (n : ℝ) - 1 / 2) 1 t := by
        simpa using ((hasDerivAt_id t).sub_const (n : ℝ)).sub_const (1 / 2 : ℝ)
      have hl : HasDerivAt (fun s : ℝ => ((s - (n : ℝ) - 1 / 2 : ℝ) : ℂ)) 1 t := by
        simpa using hr.ofReal_comp
      have hf := hasDerivAt_fTerm θ t (ht_pos_uIcc t ht)
      exact (hl.mul hf).congr_deriv (by simp [fp])
    have hint_lin : IntervalIntegrable
        (fun t : ℝ => ((t - (n : ℝ) - 1 / 2 : ℝ) : ℂ) * fp t)
        MeasureTheory.volume (n : ℝ) ((n + 1 : ℕ) : ℝ) := by
      refine ContinuousOn.intervalIntegrable ?_
      have hlin : ContinuousOn (fun t : ℝ => ((t - (n : ℝ) - 1 / 2 : ℝ) : ℂ))
          (Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by fun_prop
      exact hlin.mul hcont_fp
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hcont_f.intervalIntegrable.add hint_lin)
    rw [intervalIntegral.integral_add hcont_f.intervalIntegrable hint_lin] at hftc
    have hval : ((((n + 1 : ℕ) : ℝ) - (n : ℝ) - 1 / 2 : ℝ) : ℂ) * fTerm θ ((n + 1 : ℕ) : ℝ) -
        (((n : ℝ) - (n : ℝ) - 1 / 2 : ℝ) : ℂ) * fTerm θ (n : ℝ) =
        (fTerm θ (n : ℝ) + fTerm θ ((n + 1 : ℕ) : ℝ)) / 2 := by
      push_cast
      ring
    rw [hval] at hftc
    linear_combination -hftc
  rw [hIBP]
  have hle_ab : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hnorm_le : ‖∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ),
        (((t - (n : ℝ) - 1 / 2 : ℝ) : ℂ) * fp t)‖ ≤
      ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), ((1 + |θ|) / 2) * (t ^ 2)⁻¹ := by
    have h1 := intervalIntegral.norm_integral_le_integral_norm
      (μ := MeasureTheory.volume) hle_ab
      (f := fun t : ℝ => ((t - (n : ℝ) - 1 / 2 : ℝ) : ℂ) * fp t)
    refine le_trans h1 ?_
    refine intervalIntegral.integral_mono_on hle_ab ?_ ?_ ?_
    · refine (ContinuousOn.norm ?_).intervalIntegrable
      have hlin : ContinuousOn (fun t : ℝ => ((t - (n : ℝ) - 1 / 2 : ℝ) : ℂ))
          (Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by fun_prop
      exact hlin.mul hcont_fp
    · refine ContinuousOn.intervalIntegrable ?_
      intro t ht
      have ht_ne : t ≠ 0 := ne_of_gt (ht_pos_uIcc t ht)
      exact (continuousAt_const.mul
        ((continuous_pow 2).continuousAt.inv₀ (pow_ne_zero 2 ht_ne))).continuousWithinAt
    · intro t ht
      have hmid : |t - (n : ℝ) - 1 / 2| ≤ 1 / 2 := by
        rw [abs_le]
        have h1 : (n : ℝ) ≤ t := ht.1
        have h2 : t ≤ (n : ℝ) + 1 := by simpa using ht.2
        constructor <;> linarith
      have hcoef : ‖-(1 : ℂ) - (θ : ℂ) * Complex.I‖ ≤ 1 + |θ| := by
        calc
          ‖-(1 : ℂ) - (θ : ℂ) * Complex.I‖
              ≤ ‖-(1 : ℂ)‖ + ‖(θ : ℂ) * Complex.I‖ := norm_sub_le _ _
          _ = 1 + |θ| := by simp
      have hfp : ‖fp t‖ ≤ (1 + |θ|) * (t ^ 2)⁻¹ := by
        dsimp only [fp]
        rw [norm_mul, norm_mul, norm_osc, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right hcoef (by positivity)
      calc
        ‖((t - (n : ℝ) - 1 / 2 : ℝ) : ℂ) * fp t‖
            = |t - (n : ℝ) - 1 / 2| * ‖fp t‖ := by
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ (1 / 2) * ((1 + |θ|) * (t ^ 2)⁻¹) :=
                mul_le_mul hmid hfp (norm_nonneg _) (by norm_num)
        _ = ((1 + |θ|) / 2) * (t ^ 2)⁻¹ := by ring
  have hint_eval : ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), ((1 + |θ|) / 2) * (t ^ 2)⁻¹ =
      ((1 + |θ|) / 2) * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have hd : ∀ t ∈ Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ),
        HasDerivAt (fun s : ℝ => -s⁻¹) (t ^ 2)⁻¹ t := by
      intro t ht
      have hneg := (hasDerivAt_inv (ne_of_gt (ht_pos_uIcc t ht))).neg
      convert hneg using 1
      ring
    have hint_inv : IntervalIntegrable (fun t : ℝ => (t ^ 2)⁻¹)
        MeasureTheory.volume (n : ℝ) ((n + 1 : ℕ) : ℝ) := by
      refine ContinuousOn.intervalIntegrable ?_
      intro t ht
      have ht_ne : t ≠ 0 := ne_of_gt (ht_pos_uIcc t ht)
      exact ((continuous_pow 2).continuousAt.inv₀ (pow_ne_zero 2 ht_ne)).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_inv]
    ring
  linarith

lemma tel_inv_sum (K : ℕ) (hK : 1 ≤ K) :
    ∑ n ∈ Finset.Ico 1 K, ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) = 1 - (K : ℝ)⁻¹ := by
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ih]
    ring

lemma tel_fTerm_sum (K : ℕ) (hK : 1 ≤ K) (θ : ℝ) :
    ∑ n ∈ Finset.Ico 1 K,
        (fTerm θ (n : ℝ) + fTerm θ ((n + 1 : ℕ) : ℝ)) / 2 =
      (∑ n ∈ Finset.Icc 1 K, fTerm θ (n : ℝ)) -
        (fTerm θ (1 : ℝ) + fTerm θ (K : ℝ)) / 2 := by
  induction K, hK using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ih, Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    ring

lemma tel_fTerm_int (K : ℕ) (hK : 1 ≤ K) (θ : ℝ) :
    ∑ n ∈ Finset.Ico 1 K,
        ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), fTerm θ t =
      ∫ u in (0 : ℝ)..Real.log (K : ℝ), osc θ u := by
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ih]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [integral_fTerm_eq_integral_osc θ hk_pos hk1_pos]
    exact intervalIntegral.integral_add_adjacent_intervals
      ((continuous_osc θ).intervalIntegrable _ _)
      ((continuous_osc θ).intervalIntegrable _ _)

lemma sum_sub_integral_bound (K : ℕ) (hK : 1 ≤ K) (θ : ℝ) :
    ‖(∑ n ∈ Finset.Icc 1 K, fTerm θ (n : ℝ)) -
        ∫ u in (0 : ℝ)..Real.log (K : ℝ), osc θ u‖ ≤ 2 + |θ| / 2 := by
  have htel_sum := tel_fTerm_sum K hK θ
  have htel_int := tel_fTerm_int K hK θ
  have hdiff : (∑ n ∈ Finset.Icc 1 K, fTerm θ (n : ℝ)) -
        ∫ u in (0 : ℝ)..Real.log (K : ℝ), osc θ u =
      (fTerm θ (1 : ℝ) + fTerm θ (K : ℝ)) / 2 +
        ∑ n ∈ Finset.Ico 1 K,
          ((fTerm θ (n : ℝ) + fTerm θ ((n + 1 : ℕ) : ℝ)) / 2 -
            ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), fTerm θ t) := by
    rw [Finset.sum_sub_distrib, htel_sum, htel_int]
    ring
  rw [hdiff]
  have hend : ‖(fTerm θ (1 : ℝ) + fTerm θ (K : ℝ)) / 2‖ ≤ 1 := by
    have hf1 : ‖fTerm θ (1 : ℝ)‖ = 1 := by simp [fTerm, norm_osc]
    have hfK : ‖fTerm θ (K : ℝ)‖ ≤ 1 := by
      unfold fTerm
      rw [norm_mul, norm_osc, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hK)
    calc
      ‖(fTerm θ (1 : ℝ) + fTerm θ (K : ℝ)) / 2‖
          = ‖fTerm θ (1 : ℝ) + fTerm θ (K : ℝ)‖ / 2 := by rw [norm_div]; norm_num
      _ ≤ (‖fTerm θ (1 : ℝ)‖ + ‖fTerm θ (K : ℝ)‖) / 2 := by gcongr; exact norm_add_le _ _
      _ ≤ (1 + 1) / 2 := by linarith
      _ = 1 := by norm_num
  have hsum_err : ‖∑ n ∈ Finset.Ico 1 K,
        ((fTerm θ (n : ℝ) + fTerm θ ((n + 1 : ℕ) : ℝ)) / 2 -
          ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), fTerm θ t)‖ ≤ (1 + |θ|) / 2 := by
    calc
      ‖∑ n ∈ Finset.Ico 1 K,
            ((fTerm θ (n : ℝ) + fTerm θ ((n + 1 : ℕ) : ℝ)) / 2 -
              ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), fTerm θ t)‖
          ≤ ∑ n ∈ Finset.Ico 1 K,
              ‖(fTerm θ (n : ℝ) + fTerm θ ((n + 1 : ℕ) : ℝ)) / 2 -
                ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), fTerm θ t‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Ico 1 K,
              ((1 + |θ|) / 2) * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) :=
              Finset.sum_le_sum fun n hn => trap_step_bound θ n (Finset.mem_Ico.mp hn).1
      _ = ((1 + |θ|) / 2) * ∑ n ∈ Finset.Ico 1 K, ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) := by
              rw [← Finset.mul_sum]
      _ = ((1 + |θ|) / 2) * (1 - (K : ℝ)⁻¹) := by rw [tel_inv_sum K hK]
      _ ≤ ((1 + |θ|) / 2) * 1 := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have : (0 : ℝ) ≤ (K : ℝ)⁻¹ := by positivity
              linarith
      _ = (1 + |θ|) / 2 := mul_one _
  calc
    ‖(fTerm θ (1 : ℝ) + fTerm θ (K : ℝ)) / 2 +
        ∑ n ∈ Finset.Ico 1 K,
          ((fTerm θ (n : ℝ) + fTerm θ ((n + 1 : ℕ) : ℝ)) / 2 -
            ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), fTerm θ t)‖
        ≤ ‖(fTerm θ (1 : ℝ) + fTerm θ (K : ℝ)) / 2‖ +
          ‖∑ n ∈ Finset.Ico 1 K,
            ((fTerm θ (n : ℝ) + fTerm θ ((n + 1 : ℕ) : ℝ)) / 2 -
              ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), fTerm θ t)‖ := norm_add_le _ _
    _ ≤ 1 + (1 + |θ|) / 2 := by linarith
    _ ≤ 2 + |θ| / 2 := by linarith

end Conjectures.TriangleLogSaving.Am01Aux

open Conjectures.TriangleLogSaving.Am01Aux in
theorem Conjectures.TriangleLogSaving.Am01 : (∀ (K m : ℕ) (δ lam : ℝ) (γ : Fin m → ℝ) (x : Fin m → ℂ),
  1 ≤ K → 0 < δ →
  (∀ i j : Fin m, i ≠ j → δ ≤ |γ i - γ j|) →
  (∀ i j : Fin m, |γ i - γ j| ≤ lam) →
  (∑ n ∈ Finset.Icc 1 K,
    (n : ℝ)⁻¹ *
      ‖∑ k : Fin m,
        x k * Complex.exp (-(γ k : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))‖ ^ 2) ≤
  ((∑ n ∈ Finset.Icc 1 K, (n : ℝ)⁻¹) + 3 * Real.pi / δ +
      (2 + lam / 2) * (m : ℝ)) * ∑ k : Fin m, ‖x k‖ ^ 2) := by
  intro K m δ lam γ x hK hδ hsep hdiam
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hlam : 0 ≤ lam := by
    have h0 := hdiam ⟨0, hm⟩ ⟨0, hm⟩
    simp at h0
    exact h0
  set T : ℝ := Real.log (K : ℝ)
  have hT : 0 ≤ T := Real.log_nonneg (Nat.one_le_cast.mpr hK)
  set S : ℝ → ℂ := fun θ => ∑ n ∈ Finset.Icc 1 K, fTerm θ (n : ℝ)
  set Iint : ℝ → ℂ := fun θ => ∫ u in (0 : ℝ)..T, osc θ u
  have hLHS : (∑ n ∈ Finset.Icc 1 K,
        (n : ℝ)⁻¹ *
          ‖∑ k : Fin m,
            x k * Complex.exp (-(γ k : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))‖ ^ 2) =
      ∑ j : Fin m, ∑ k : Fin m, (x j * starRingEnd ℂ (x k) * S (γ j - γ k)).re := by
    have hpw : ∀ n ∈ Finset.Icc 1 K,
        (n : ℝ)⁻¹ * ‖∑ k : Fin m,
            x k * Complex.exp (-(γ k : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))‖ ^ 2 =
          ∑ j : Fin m, ∑ k : Fin m,
            (x j * starRingEnd ℂ (x k) * fTerm (γ j - γ k) (n : ℝ)).re := by
      intro n _
      change (n : ℝ)⁻¹ * ‖∑ k : Fin m, x k * osc (γ k) (Real.log (n : ℝ))‖ ^ 2 = _
      rw [norm_sum_sq_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hre : ∀ (r : ℝ) (z : ℂ), r * z.re = (z * (r : ℂ)).re := by
        intro r z; simp [mul_comm]
      rw [hre]
      congr 1
      unfold fTerm
      ring
    rw [Finset.sum_congr rfl hpw, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Complex.re_sum, ← Finset.mul_sum]
  have hINT : (∫ u in (0 : ℝ)..T, ‖∑ k : Fin m, x k * osc (γ k) u‖ ^ 2) =
      ∑ j : Fin m, ∑ k : Fin m, (x j * starRingEnd ℂ (x k) * Iint (γ j - γ k)).re := by
    have := integral_weight_norm_sq γ x (fun _ => 1) continuous_const 0 T
    simpa only [one_mul, Complex.ofReal_one] using this
  have hdiff : (∑ n ∈ Finset.Icc 1 K,
        (n : ℝ)⁻¹ *
          ‖∑ k : Fin m,
            x k * Complex.exp (-(γ k : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))‖ ^ 2) -
      (∫ u in (0 : ℝ)..T, ‖∑ k : Fin m, x k * osc (γ k) u‖ ^ 2) =
      ((∑ n ∈ Finset.Icc 1 K, (n : ℝ)⁻¹) - T) * (∑ k : Fin m, ‖x k‖ ^ 2) +
        ∑ j : Fin m, ∑ k ∈ Finset.univ.erase j,
          (x j * starRingEnd ℂ (x k) * (S (γ j - γ k) - Iint (γ j - γ k))).re := by
    rw [hLHS, hINT, ← Finset.sum_sub_distrib]
    have h1 : ∀ j : Fin m,
        (∑ k : Fin m, (x j * starRingEnd ℂ (x k) * S (γ j - γ k)).re) -
          (∑ k : Fin m, (x j * starRingEnd ℂ (x k) * Iint (γ j - γ k)).re) =
        ((∑ n ∈ Finset.Icc 1 K, (n : ℝ)⁻¹) - T) * ‖x j‖ ^ 2 +
          ∑ k ∈ Finset.univ.erase j,
            (x j * starRingEnd ℂ (x k) * (S (γ j - γ k) - Iint (γ j - γ k))).re := by
      intro j
      rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      congr 1
      · rw [sub_self]
        have hS0 : S 0 = ((∑ n ∈ Finset.Icc 1 K, (n : ℝ)⁻¹ : ℝ) : ℂ) := by
          simp [S, fTerm, osc_zero]
        have hI0 : Iint 0 = (T : ℂ) := by
          simp [Iint, osc_zero]
        have hxx : x j * starRingEnd ℂ (x j) = ((‖x j‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [hS0, hI0, hxx]
        norm_cast
        ring
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Complex.sub_re, ← mul_sub]
    simp_rw [h1]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hoff_err : ∑ j : Fin m, ∑ k ∈ Finset.univ.erase j,
        (x j * starRingEnd ℂ (x k) * (S (γ j - γ k) - Iint (γ j - γ k))).re ≤
      (2 + lam / 2) * (m : ℝ) * ∑ k : Fin m, ‖x k‖ ^ 2 := by
    have h1 : ∑ j : Fin m, ∑ k ∈ Finset.univ.erase j,
          (x j * starRingEnd ℂ (x k) * (S (γ j - γ k) - Iint (γ j - γ k))).re ≤
        ∑ j : Fin m, ∑ k : Fin m, (2 + lam / 2) * (‖x j‖ * ‖x k‖) := by
      refine Finset.sum_le_sum fun j _ => ?_
      calc
        ∑ k ∈ Finset.univ.erase j,
            (x j * starRingEnd ℂ (x k) * (S (γ j - γ k) - Iint (γ j - γ k))).re
            ≤ ∑ k ∈ Finset.univ.erase j, (2 + lam / 2) * (‖x j‖ * ‖x k‖) := by
              refine Finset.sum_le_sum fun k _ => ?_
              have hE := sum_sub_integral_bound K hK (γ j - γ k)
              have hd := hdiam j k
              have hE2 : ‖S (γ j - γ k) - Iint (γ j - γ k)‖ ≤ 2 + lam / 2 := by
                change ‖(∑ n ∈ Finset.Icc 1 K, fTerm (γ j - γ k) (n : ℝ)) -
                    ∫ u in (0 : ℝ)..Real.log (K : ℝ), osc (γ j - γ k) u‖ ≤ 2 + lam / 2
                linarith
              calc
                (x j * starRingEnd ℂ (x k) * (S (γ j - γ k) - Iint (γ j - γ k))).re
                    ≤ ‖x j * starRingEnd ℂ (x k) * (S (γ j - γ k) - Iint (γ j - γ k))‖ :=
                      Complex.re_le_norm _
                _ = ‖x j‖ * ‖x k‖ * ‖S (γ j - γ k) - Iint (γ j - γ k)‖ := by
                      rw [norm_mul, norm_mul, Complex.norm_conj]
                _ ≤ ‖x j‖ * ‖x k‖ * (2 + lam / 2) :=
                      mul_le_mul_of_nonneg_left hE2 (by positivity)
                _ = (2 + lam / 2) * (‖x j‖ * ‖x k‖) := by ring
        _ ≤ ∑ k : Fin m, (2 + lam / 2) * (‖x j‖ * ‖x k‖) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j _) ?_
              intro k _ _
              positivity
    have h2 : ∑ j : Fin m, ∑ k : Fin m, (2 + lam / 2) * (‖x j‖ * ‖x k‖) =
        (2 + lam / 2) * (∑ k : Fin m, ‖x k‖) ^ 2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
    have hcs := sum_sq_cs (fun k : Fin m => ‖x k‖)
    have h3 : (2 + lam / 2) * (∑ k : Fin m, ‖x k‖) ^ 2 ≤
        (2 + lam / 2) * (m : ℝ) * ∑ k : Fin m, ‖x k‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hcs (by linarith : (0 : ℝ) ≤ 2 + lam / 2)
      linarith
    linarith
  have hLS := continuous_large_sieve hδ hT γ x hsep
  linarith
