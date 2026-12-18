import Mathlib
import Conjectures.ArxivProblems.CrossingPower.CrossingPowerGeometry

/-!
# Sub-Quartic `(5 + √33)/4` Upper Bound for 8-Way Octagon Crossing (`CrossingPowerOctagonUpper`)

Milestone 4A downstream proof reusing the cached
`Conjectures.ArxivProblems.CrossingPower.CrossingPowerGeometry` engine (`Crossing.shifted`).
-/

noncomputable section
open scoped BigOperators Classical
open Filter Topology
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

namespace CharPTensorPrice.OctagonUpperTask
open CharPTensorPrice

/-! ## 1. Universal Finite-Index Shifted Crossing Upper Bound -/

/-- Helper: convert a base-2 bit bound `logb 2 (c : ℝ) ≤ e * logb 2 (N : ℝ)` (for `N ≥ 2`)
into `(c : ℝ) ≤ (N : ℝ) ^ e`. -/
private lemma nat_le_rpow_of_logb_le {c N : ℕ} {e : ℝ} (hN : 2 ≤ N)
    (hbits : Real.logb 2 (c : ℝ) ≤ e * Real.logb 2 (N : ℝ)) :
    (c : ℝ) ≤ (N : ℝ) ^ e := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  by_cases hc : c = 0
  · subst hc
    simp only [Nat.cast_zero]
    exact (Real.rpow_pos_of_pos hN_pos e).le
  · have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hc
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog : Real.log (c : ℝ) ≤ Real.log ((N : ℝ) ^ e) := by
      rw [Real.log_rpow hN_pos]
      have hmul := mul_le_mul_of_nonneg_right hbits hlog2.le
      simp only [Real.logb] at hmul
      have h1 : Real.log (c : ℝ) / Real.log 2 * Real.log 2 = Real.log (c : ℝ) :=
        div_mul_cancel₀ _ hlog2.ne'
      have h2 : e * (Real.log (N : ℝ) / Real.log 2) * Real.log 2 = e * Real.log (N : ℝ) := by
        rw [mul_assoc, div_mul_cancel₀ _ hlog2.ne']
      linarith
    exact (Real.log_le_log_iff hc_pos (Real.rpow_pos_of_pos hN_pos e)).mp hlog

/-- Helper: from `0 < bits X`, `(n : ℝ) ≤ (N : ℝ) ^ t`, and `t * logb 2 N ≤ bits X`,
deduce `n ≤ Fintype.card X`. -/
private lemma le_card_of_rpow_le_bits {X : Type} [Fintype X] {n N : ℕ} {t : ℝ}
    (hN : 2 ≤ N) (hbits_pos : 0 < bits X) (hn : (n : ℝ) ≤ (N : ℝ) ^ t)
    (ht_le : t * Real.logb 2 (N : ℝ) ≤ bits X) :
    n ≤ Fintype.card X := by
  by_cases hn0 : n = 0
  · subst hn0; exact Nat.zero_le _
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hcard_ne : Fintype.card X ≠ 0 := by
      intro h0
      have hb0 : bits X = 0 := by simp [bits, Nat.card_eq_fintype_card, h0]
      linarith
    have hcard_pos : (0 : ℝ) < (Fintype.card X : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hcard_ne
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_n : Real.log (n : ℝ) ≤ t * Real.log (N : ℝ) := by
      rw [← Real.log_rpow hN_pos]
      exact Real.log_le_log hn_pos hn
    have hlog_le : Real.log (n : ℝ) ≤ Real.log (Fintype.card X : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right ht_le hlog2.le
      simp only [bits, Nat.card_eq_fintype_card, Real.logb] at hmul
      have h1 : t * (Real.log (N : ℝ) / Real.log 2) * Real.log 2 = t * Real.log (N : ℝ) := by
        rw [mul_assoc, div_mul_cancel₀ _ hlog2.ne']
      have h2 : Real.log (Fintype.card X : ℝ) / Real.log 2 * Real.log 2 =
          Real.log (Fintype.card X : ℝ) := div_mul_cancel₀ _ hlog2.ne'
      linarith
    have hreal : (n : ℝ) ≤ (Fintype.card X : ℝ) :=
      (Real.log_le_log_iff hn_pos hcard_pos).mp hlog_le
    exact_mod_cast hreal

/-- **Universal Finite-Index Shifted Crossing Upper Bound**:
For every field `F`, admissible parameters `(t, u, δ)` with `0 < t`, `0 < u`,
`-(t² + u²) < δ < t² + u²`, and every tolerance `η > 0`, eventually for all large `N : ℕ`
and all `n₁ ≤ N^t`, `n₂ ≤ N^u`, the `n₁ × n₂` crossing tensor admits an exact decomposition
into two cuts of ranks `r ≤ N^(√(t² + u² + δ) + η)` and `s ≤ N^(√(t² + u² - δ) + η)`. -/
theorem crossing_upper_of_shifted
    (F : Type) [Field F] (t u δ η : ℝ)
    (ht : 0 < t) (hu : 0 < u)
    (hl : -(t ^ 2 + u ^ 2) < δ) (hr : δ < t ^ 2 + u ^ 2)
    (hη : 0 < η) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∀ n₁ n₂ : ℕ, (n₁ : ℝ) ≤ (N : ℝ) ^ t → (n₂ : ℝ) ≤ (N : ℝ) ^ u →
        ∃ (r s : ℕ)
          (a b : Fin r → Fin n₁ → Fin n₂ → F)
          (u' v' : Fin s → Fin n₁ → Fin n₂ → F),
          (r : ℝ) ≤ (N : ℝ) ^ (Real.sqrt (t ^ 2 + u ^ 2 + δ) + η) ∧
          (s : ℝ) ≤ (N : ℝ) ^ (Real.sqrt (t ^ 2 + u ^ 2 - δ) + η) ∧
          ∀ i j : Fin n₁, ∀ k l : Fin n₂,
            (if i = j ∧ k = l then (1 : F) else 0) =
              (∑ p : Fin r, a p i k * b p j l) + (∑ p : Fin s, u' p i l * v' p j k) := by
  set A : ℝ := Real.sqrt (t ^ 2 + u ^ 2 + δ)
  set B : ℝ := Real.sqrt (t ^ 2 + u ^ 2 - δ)
  -- Choose a tiny shift `τ > 0` so `(t + τ, u + τ)` stays within `η / 4` of `(A, B)`.
  have hcont₁ : ContinuousAt (fun τ : ℝ => Real.sqrt ((t + τ) ^ 2 + (u + τ) ^ 2 + δ)) 0 := by
    fun_prop
  have hcont₂ : ContinuousAt (fun τ : ℝ => Real.sqrt ((t + τ) ^ 2 + (u + τ) ^ 2 - δ)) 0 := by
    fun_prop
  obtain ⟨d₁, hd₁_pos, hd₁⟩ := Metric.continuousAt_iff.mp hcont₁ (η / 4) (by linarith)
  obtain ⟨d₂, hd₂_pos, hd₂⟩ := Metric.continuousAt_iff.mp hcont₂ (η / 4) (by linarith)
  set τ : ℝ := min d₁ d₂ / 2
  have hτ_pos : 0 < τ := by positivity
  have hτ_d₁ : dist τ 0 < d₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hτ_pos]
    have : min d₁ d₂ ≤ d₁ := min_le_left _ _
    dsimp [τ]; linarith
  have hτ_d₂ : dist τ 0 < d₂ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hτ_pos]
    have : min d₁ d₂ ≤ d₂ := min_le_right _ _
    dsimp [τ]; linarith
  set t' : ℝ := t + τ
  set u' : ℝ := u + τ
  have ht' : 0 < t' := by linarith
  have hu' : 0 < u' := by linarith
  have hsq_gt : t ^ 2 + u ^ 2 < t' ^ 2 + u' ^ 2 := by
    dsimp [t', u']
    nlinarith
  have hl' : -(t' ^ 2 + u' ^ 2) < δ := by linarith
  have hr' : δ < t' ^ 2 + u' ^ 2 := by linarith
  have hA'_lt : Real.sqrt (t' ^ 2 + u' ^ 2 + δ) < A + η / 2 := by
    have h := hd₁ hτ_d₁
    rw [Real.dist_eq] at h
    have h0 : (t + 0) ^ 2 + (u + 0) ^ 2 + δ = t ^ 2 + u ^ 2 + δ := by ring
    rw [h0] at h
    have habs := (abs_lt.mp h).2
    linarith
  have hB'_lt : Real.sqrt (t' ^ 2 + u' ^ 2 - δ) < B + η / 2 := by
    have h := hd₂ hτ_d₂
    rw [Real.dist_eq] at h
    have h0 : (t + 0) ^ 2 + (u + 0) ^ 2 - δ = t ^ 2 + u ^ 2 - δ := by ring
    rw [h0] at h
    have habs := (abs_lt.mp h).2
    linarith
  -- Invoke `Crossing.shifted` at `(t', u', δ)`.
  obtain ⟨x, y, rseq, r'seq, hx, hy, hr_lim, hr'_lim, hcut⟩ :=
    Crossing.shifted F t' u' δ ht' hu' hl' hr'
  have hx_ev : ∀ᶠ m in atTop, t ≤ x m := by
    have hmem : Set.Ioi t ∈ 𝓝 t' := Ioi_mem_nhds (by linarith : t < t')
    exact (hx.eventually hmem).mono fun _ hm => le_of_lt hm
  have hy_ev : ∀ᶠ m in atTop, u ≤ y m := by
    have hmem : Set.Ioi u ∈ 𝓝 u' := Ioi_mem_nhds (by linarith : u < u')
    exact (hy.eventually hmem).mono fun _ hm => le_of_lt hm
  have hr_ev : ∀ᶠ m in atTop, rseq m ≤ A + η / 2 := by
    have hmem : Set.Iio (A + η / 2) ∈ 𝓝 (Real.sqrt (t' ^ 2 + u' ^ 2 + δ)) := Iio_mem_nhds hA'_lt
    exact (hr_lim.eventually hmem).mono fun _ hm => le_of_lt hm
  have hr'_ev : ∀ᶠ m in atTop, r'seq m ≤ B + η / 2 := by
    have hmem : Set.Iio (B + η / 2) ∈ 𝓝 (Real.sqrt (t' ^ 2 + u' ^ 2 - δ)) := Iio_mem_nhds hB'_lt
    exact (hr'_lim.eventually hmem).mono fun _ hm => le_of_lt hm
  have hall_ev : ∀ᶠ m in atTop,
      t ≤ x m ∧ u ≤ y m ∧ rseq m ≤ A + η / 2 ∧ r'seq m ≤ B + η / 2 ∧
        Crossing.CutSizes F (x m) (y m) (rseq m) (r'seq m) m :=
    hx_ev.and (hy_ev.and (hr_ev.and (hr'_ev.and hcut)))
  rw [Filter.eventually_atTop] at hall_ev
  obtain ⟨M₀, hM₀⟩ := hall_ev
  -- Choose threshold `N₀` large enough so `m = ⌈log₂ N⌉ ≥ M₀` and the `+1` ceiling slack is
  -- absorbed into `η / 2`.
  set Lreq : ℝ := max (max (M₀ : ℝ) 1) (max ((A + η / 2) / (η / 2)) ((B + η / 2) / (η / 2)))
  set N₀ : ℕ := max 2 (Nat.ceil ((2 : ℝ) ^ Lreq))
  filter_upwards [Filter.eventually_ge_atTop N₀] with N hN n₁ n₂ hn₁ hn₂
  have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL_ge : Lreq ≤ Real.logb 2 (N : ℝ) := by
    have hpow : (2 : ℝ) ^ Lreq ≤ (N : ℝ) := by
      have hceil : (Nat.ceil ((2 : ℝ) ^ Lreq) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (le_trans (le_max_right _ _) hN)
      exact (Nat.le_ceil _).trans hceil
    rw [Real.logb, le_div_iff₀ hlog2, ← Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    exact Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hpow
  have hL_ge1 : 1 ≤ Real.logb 2 (N : ℝ) :=
    (le_trans (le_max_right (M₀ : ℝ) 1) (le_max_left _ _)).trans hL_ge
  have hL_pos : 0 < Real.logb 2 (N : ℝ) := by linarith
  set m : ℕ := Nat.ceil (Real.logb 2 (N : ℝ))
  have hm_ge_L : Real.logb 2 (N : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
  have hm_lt_L1 : (m : ℝ) < Real.logb 2 (N : ℝ) + 1 := Nat.ceil_lt_add_one hL_pos.le
  have hm_ge_M₀ : M₀ ≤ m := by
    have h1 : (M₀ : ℝ) ≤ (m : ℝ) :=
      ((le_trans (le_max_left (M₀ : ℝ) 1) (le_max_left _ _)).trans hL_ge).trans hm_ge_L
    exact_mod_cast h1
  obtain ⟨hxm, hym, hrm, hr'm, hcs⟩ := hM₀ m hm_ge_M₀
  obtain ⟨X, Y, R, R', hFX, hFY, hFR, hFR', f, g, hbitsX, hbitsY, hbitsR, hbitsR', hworks⟩ := hcs
  let _ := hFX; let _ := hFY; let _ := hFR; let _ := hFR'
  -- Deduce `n₁ ≤ Fintype.card X` and `n₂ ≤ Fintype.card Y`.
  have hn₁_le : n₁ ≤ Fintype.card X := by
    have hmul : t * Real.logb 2 (N : ℝ) ≤ x m * (m : ℝ) :=
      mul_le_mul hxm hm_ge_L hL_pos.le (by linarith)
    have hX_pos : 0 < bits X := by
      rw [hbitsX]
      exact lt_of_lt_of_le (mul_pos ht hL_pos) hmul
    exact le_card_of_rpow_le_bits hN2 hX_pos hn₁ (hbitsX ▸ hmul)
  have hn₂_le : n₂ ≤ Fintype.card Y := by
    have hmul : u * Real.logb 2 (N : ℝ) ≤ y m * (m : ℝ) :=
      mul_le_mul hym hm_ge_L hL_pos.le (by linarith)
    have hY_pos : 0 < bits Y := by
      rw [hbitsY]
      exact lt_of_lt_of_le (mul_pos hu hL_pos) hmul
    exact le_card_of_rpow_le_bits hN2 hY_pos hn₂ (hbitsY ▸ hmul)
  -- Deduce `Fintype.card R ≤ N^(A + η)` and `Fintype.card R' ≤ N^(B + η)`.
  have hA_nn : 0 ≤ A := Real.sqrt_nonneg _
  have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
  have hR_le : (Fintype.card R : ℝ) ≤ (N : ℝ) ^ (A + η) := by
    refine nat_le_rpow_of_logb_le hN2 ?_
    have hA_slack : A + η / 2 ≤ (η / 2) * Real.logb 2 (N : ℝ) := by
      have h1 : (A + η / 2) / (η / 2) ≤ Real.logb 2 (N : ℝ) :=
        (le_trans (le_max_left _ _) (le_max_right _ _)).trans hL_ge
      have h2 := (div_le_iff₀ (show 0 < η / 2 by linarith)).mp h1
      linarith
    have hstep : rseq m * (m : ℝ) ≤ (A + η) * Real.logb 2 (N : ℝ) := by
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have h1 : rseq m * (m : ℝ) ≤ (A + η / 2) * (m : ℝ) :=
        mul_le_mul_of_nonneg_right hrm hm_nn
      have h2 : (A + η / 2) * (m : ℝ) ≤ (A + η / 2) * (Real.logb 2 (N : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hm_lt_L1.le (by linarith)
      linarith
    have hbR : Real.logb 2 (Fintype.card R : ℝ) = rseq m * (m : ℝ) := by
      simpa [bits, Nat.card_eq_fintype_card] using hbitsR
    linarith
  have hR'_le : (Fintype.card R' : ℝ) ≤ (N : ℝ) ^ (B + η) := by
    refine nat_le_rpow_of_logb_le hN2 ?_
    have hB_slack : B + η / 2 ≤ (η / 2) * Real.logb 2 (N : ℝ) := by
      have h1 : (B + η / 2) / (η / 2) ≤ Real.logb 2 (N : ℝ) :=
        (le_trans (le_max_right _ _) (le_max_right _ _)).trans hL_ge
      have h2 := (div_le_iff₀ (show 0 < η / 2 by linarith)).mp h1
      linarith
    have hstep : r'seq m * (m : ℝ) ≤ (B + η) * Real.logb 2 (N : ℝ) := by
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have h1 : r'seq m * (m : ℝ) ≤ (B + η / 2) * (m : ℝ) :=
        mul_le_mul_of_nonneg_right hr'm hm_nn
      have h2 : (B + η / 2) * (m : ℝ) ≤ (B + η / 2) * (Real.logb 2 (N : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hm_lt_L1.le (by linarith)
      linarith
    have hbR' : Real.logb 2 (Fintype.card R' : ℝ) = r'seq m * (m : ℝ) := by
      simpa [bits, Nat.card_eq_fintype_card] using hbitsR'
    linarith
  -- Restrict `f, g` to `Fin n₁`, `Fin n₂`, `Fin (Fintype.card R)`, `Fin (Fintype.card R')`.
  let eX : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
  let eY : Y ≃ Fin (Fintype.card Y) := Fintype.equivFin Y
  let eR : R ≃ Fin (Fintype.card R) := Fintype.equivFin R
  let eR' : R' ≃ Fin (Fintype.card R') := Fintype.equivFin R'
  let ιX : Fin n₁ → X := fun i => eX.symm (Fin.castLE hn₁_le i)
  let ιY : Fin n₂ → Y := fun k => eY.symm (Fin.castLE hn₂_le k)
  have hιX_inj : Function.Injective ιX :=
    eX.symm.injective.comp (Fin.castLE_injective hn₁_le)
  have hιY_inj : Function.Injective ιY :=
    eY.symm.injective.comp (Fin.castLE_injective hn₂_le)
  refine ⟨Fintype.card R, Fintype.card R',
    fun p i k => f.left (ιX i) (ιY k) (eR.symm p),
    fun p j l => f.right (ιX j) (ιY l) (eR.symm p),
    fun p i l => g.left (ιX i) (ιY l) (eR'.symm p),
    fun p j k => g.right (ιX j) (ιY k) (eR'.symm p),
    hR_le, hR'_le, ?_⟩
  intro i j k l
  have hpt := congrFun hworks ((ιX i, ιX j), (ιY k, ιY l))
  simp only [Pi.add_apply, Function.comp_apply, Crossing.W, Crossing.Cut.eval, Crossing.rev,
    Prod.swap, tmul, wire] at hpt
  have hlhs : (if ιX i = ιX j then (1 : F) else 0) * (if ιY k = ιY l then (1 : F) else 0) =
      if i = j ∧ k = l then (1 : F) else 0 := by
    rw [hιX_inj.eq_iff, hιY_inj.eq_iff]
    by_cases hij : i = j <;> by_cases hkl : k = l <;> simp [hij, hkl]
  rw [hlhs] at hpt
  rw [hpt]
  congr 1
  · exact Fintype.sum_equiv eR _ _ (fun _ => by simp)
  · exact Fintype.sum_equiv eR' _ _ (fun _ => by simp)

/-! ## 2. Algebraic Contraction & Diagonal-Padding Combinators -/

/-- Contracting an intermediate index `α : Fin R` against a crossing decomposition of
`Fin R × Fin n` splits `δ_{k=l} · ∑ α, P α * Q α` into two contracted bilinear sums. -/
private lemma crossing_contract_compose
    {F : Type} [CommSemiring F] {R n r₁ r₂ : ℕ}
    (P Q : Fin R → F)
    (c₁ d₁ : Fin r₁ → Fin R → Fin n → F)
    (c₂ d₂ : Fin r₂ → Fin R → Fin n → F)
    (k l : Fin n)
    (hcross : ∀ α γ : Fin R, ∀ k' l' : Fin n,
      (if α = γ ∧ k' = l' then (1 : F) else 0) =
        (∑ t : Fin r₁, c₁ t α k' * d₁ t γ l') + (∑ t : Fin r₂, c₂ t α l' * d₂ t γ k')) :
    (if k = l then (1 : F) else 0) * (∑ α : Fin R, P α * Q α) =
      (∑ t : Fin r₁, (∑ α : Fin R, P α * c₁ t α k) * (∑ γ : Fin R, Q γ * d₁ t γ l)) +
      (∑ t : Fin r₂, (∑ γ : Fin R, Q γ * d₂ t γ k) * (∑ α : Fin R, P α * c₂ t α l)) := by
  have h1 :
      (∑ t : Fin r₁, (∑ α : Fin R, P α * c₁ t α k) * (∑ γ : Fin R, Q γ * d₁ t γ l)) =
      ∑ α : Fin R, ∑ γ : Fin R, P α * Q γ * (∑ t : Fin r₁, c₁ t α k * d₁ t γ l) := by
    trans (∑ t : Fin r₁, ∑ α : Fin R, ∑ γ : Fin R, P α * Q γ * (c₁ t α k * d₁ t γ l))
    · refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ => by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [Finset.mul_sum]
  have h2 :
      (∑ t : Fin r₂, (∑ γ : Fin R, Q γ * d₂ t γ k) * (∑ α : Fin R, P α * c₂ t α l)) =
      ∑ α : Fin R, ∑ γ : Fin R, P α * Q γ * (∑ t : Fin r₂, c₂ t α l * d₂ t γ k) := by
    trans (∑ t : Fin r₂, ∑ α : Fin R, ∑ γ : Fin R, P α * Q γ * (c₂ t α l * d₂ t γ k))
    · refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_mul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ => by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [Finset.mul_sum]
  rw [h1, h2, ← Finset.sum_add_distrib]
  trans (∑ α : Fin R, ∑ γ : Fin R, P α * Q γ * (if α = γ ∧ k = l then (1 : F) else 0))
  · by_cases hkl : k = l
    · simp only [hkl, ↓reduceIte, one_mul, and_true]
      refine Finset.sum_congr rfl fun α _ => ?_
      simp
    · simp [hkl]
  · refine Finset.sum_congr rfl fun α _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [← mul_add, ← hcross α γ k l]

/-- Multiplying a rank-`R` bilinear sum by a single diagonal wire `δ_{k=l}` yields a rank-`R * n`
sum indexed via `finProdFinEquiv`. -/
private lemma crossing_pad_diag
    {F : Type} [CommSemiring F] {R n : ℕ}
    (W Z : Fin R → F) (k l : Fin n) :
    (if k = l then (1 : F) else 0) * (∑ β : Fin R, W β * Z β) =
      ∑ t : Fin (R * n),
        (if k = (finProdFinEquiv.symm t).2 then Z (finProdFinEquiv.symm t).1 else 0) *
        (if l = (finProdFinEquiv.symm t).2 then W (finProdFinEquiv.symm t).1 else 0) := by
  rw [Fintype.sum_equiv finProdFinEquiv.symm _
    (fun p : Fin R × Fin n => (if k = p.2 then Z p.1 else 0) * (if l = p.2 then W p.1 else 0))
    (fun _ => rfl)]
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  by_cases hkl : k = l
  · subst hkl
    simp [mul_comm]
  · simp only [hkl, ↓reduceIte, zero_mul]
    symm
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hkc : k = c
    · subst hkc
      have hlc : l ≠ k := Ne.symm hkl
      simp [hlc]
    · simp [hkc]

/-- Multiplying a rank-`R` bilinear sum by two diagonal wires `δ_{k₁=l₁} δ_{k₂=l₂}` yields a
rank-`R * (n * n)` sum indexed via `finProdFinEquiv`. -/
private lemma crossing_pad_diag2
    {F : Type} [CommSemiring F] {R n : ℕ}
    (W Z : Fin R → F) (k₁ l₁ k₂ l₂ : Fin n) :
    (if k₁ = l₁ ∧ k₂ = l₂ then (1 : F) else 0) * (∑ β : Fin R, W β * Z β) =
      ∑ t : Fin (R * (n * n)),
        (if k₁ = (finProdFinEquiv.symm (finProdFinEquiv.symm t).2).1 ∧
            k₂ = (finProdFinEquiv.symm (finProdFinEquiv.symm t).2).2
          then Z (finProdFinEquiv.symm t).1 else 0) *
        (if l₁ = (finProdFinEquiv.symm (finProdFinEquiv.symm t).2).1 ∧
            l₂ = (finProdFinEquiv.symm (finProdFinEquiv.symm t).2).2
          then W (finProdFinEquiv.symm t).1 else 0) := by
  let e : Fin (R * (n * n)) ≃ Fin R × (Fin n × Fin n) :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm)
  have hsum_eq :
      (∑ t : Fin (R * (n * n)),
        (if k₁ = (finProdFinEquiv.symm (finProdFinEquiv.symm t).2).1 ∧
            k₂ = (finProdFinEquiv.symm (finProdFinEquiv.symm t).2).2
          then Z (finProdFinEquiv.symm t).1 else 0) *
        (if l₁ = (finProdFinEquiv.symm (finProdFinEquiv.symm t).2).1 ∧
            l₂ = (finProdFinEquiv.symm (finProdFinEquiv.symm t).2).2
          then W (finProdFinEquiv.symm t).1 else 0)) =
      ∑ p : Fin R × (Fin n × Fin n),
        (if k₁ = p.2.1 ∧ k₂ = p.2.2 then Z p.1 else 0) *
        (if l₁ = p.2.1 ∧ l₂ = p.2.2 then W p.1 else 0) :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [hsum_eq]
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Fintype.sum_prod_type]
  by_cases h12 : k₁ = l₁ ∧ k₂ = l₂
  · rcases h12 with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte, one_mul]
    symm
    rw [Finset.sum_eq_single k₁]
    · rw [Finset.sum_eq_single k₂]
      · simp [mul_comm]
      · intro c₂ _ hc₂; simp [Ne.symm hc₂]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro c₁ _ hc₁
      refine Finset.sum_eq_zero fun c₂ _ => ?_
      simp [Ne.symm hc₁]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [h12, ↓reduceIte, zero_mul]
    symm
    refine Finset.sum_eq_zero fun c₁ _ => Finset.sum_eq_zero fun c₂ _ => ?_
    by_cases hk : k₁ = c₁ ∧ k₂ = c₂
    · rcases hk with ⟨rfl, rfl⟩
      have hl : ¬ (l₁ = k₁ ∧ l₂ = k₂) := fun ⟨h1, h2⟩ => h12 ⟨h1.symm, h2.symm⟩
      simp [hl]
    · simp [hk]

/-! ## 4. Bonus: Sub-Quartic `(5 + √33) / 4` Upper Bound for the 8-Way Octagon Crossing Problem -/

/-- Exact algebraic parameter bundle for the 3-step Octagon 8-way crossing construction:
produces `(a, b, δ₁, δ₂, η)` with `0 < η`, all shifted crossing preconditions met, and
all four cut exponents bounded by `(5 + √33) / 4 + ε / 2`. -/
private lemma octagon_params_exists {ε : ℝ} (hε : 0 < ε) :
    let E : ℝ := (5 + Real.sqrt 33) / 4
    ∃ a b δ₁ δ₂ η : ℝ,
      0 < a ∧ 0 < b ∧ 0 < η ∧
      -(1 ^ 2 + 1 ^ 2 : ℝ) < δ₁ ∧ δ₁ < (1 ^ 2 + 1 ^ 2 : ℝ) ∧
      Real.sqrt ((1 : ℝ) ^ 2 + 1 ^ 2 + δ₁) = a ∧
      Real.sqrt ((1 : ℝ) ^ 2 + 1 ^ 2 - δ₁) = b ∧
      -((a + η) ^ 2 + 1 ^ 2) < δ₂ ∧ δ₂ < (a + η) ^ 2 + 1 ^ 2 ∧
      (b + η) + 2 ≤ E + ε / 2 ∧
      Real.sqrt ((a + η) ^ 2 + 1 ^ 2 - δ₂) + η + 1 ≤ E + ε / 2 ∧
      Real.sqrt ((Real.sqrt ((a + η) ^ 2 + 1 ^ 2 + δ₂) + η) ^ 2 + 1 ^ 2 + 0) + η ≤ E + ε / 2 := by
  intro E
  have hsq33 : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  have h33_gt5 : (5 : ℝ) < Real.sqrt 33 := by
    have h : Real.sqrt 25 < Real.sqrt 33 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h25 : Real.sqrt 25 = 5 := by
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hE_quad : 2 * E ^ 2 - 5 * E - 1 = 0 := by
    dsimp [E]
    nlinarith [hsq33]
  let b : ℝ := E - 2
  have hb_pos : 0 < b := by dsimp [b, E]; linarith
  have hb_sq_lt2 : b ^ 2 < 2 := by dsimp [b, E]; nlinarith [hsq33, h33_gt5]
  let δ₁ : ℝ := 2 - b ^ 2
  have hδ₁_pos : 0 < δ₁ := by dsimp [δ₁]; linarith
  have hδ₁_lt2 : δ₁ < 2 := by dsimp [δ₁]; nlinarith [hb_pos]
  let a : ℝ := Real.sqrt (1 ^ 2 + 1 ^ 2 + δ₁)
  have ha_sq : a ^ 2 = 4 - b ^ 2 := by
    dsimp [a, δ₁]
    rw [Real.sq_sqrt (by linarith)]
    ring
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by linarith)
  let d : ℝ := E - 1
  have hd_pos : 0 < d := by dsimp [d, E]; linarith
  let δ₂ : ℝ := d
  have hδ₂_pos : 0 < δ₂ := hd_pos
  have ha1_sub_δ₂ : a ^ 2 + 1 ^ 2 - δ₂ = d ^ 2 := by
    have hEq : (4 - b ^ 2) + 1 - d = d ^ 2 := by
      dsimp [b, d]
      linarith [hE_quad]
    dsimp [δ₂]
    linarith [ha_sq]
  have ha1_add_δ₂_add1 : (a ^ 2 + 1 ^ 2 + δ₂) + 1 ^ 2 = E ^ 2 := by
    have hEq : (4 - b ^ 2) + 1 + d + 1 = E ^ 2 := by
      dsimp [b, d]
      linarith [hE_quad]
    dsimp [δ₂]
    linarith [ha_sq]
  let f₂ : ℝ → ℝ := fun η => Real.sqrt ((a + η) ^ 2 + 1 ^ 2 - δ₂) + η + 1
  let f₃ : ℝ → ℝ := fun η =>
    Real.sqrt ((Real.sqrt ((a + η) ^ 2 + 1 ^ 2 + δ₂) + η) ^ 2 + 1 ^ 2 + 0) + η
  have hcont₂ : ContinuousAt f₂ 0 := by fun_prop
  have hcont₃ : ContinuousAt f₃ 0 := by fun_prop
  have hf₂_zero : f₂ 0 = E := by
    change Real.sqrt ((a + 0) ^ 2 + 1 ^ 2 - δ₂) + 0 + 1 = E
    rw [add_zero, add_zero, ha1_sub_δ₂, Real.sqrt_sq hd_pos.le]
    dsimp [d]; ring
  have hf₃_zero : f₃ 0 = E := by
    change Real.sqrt ((Real.sqrt ((a + 0) ^ 2 + 1 ^ 2 + δ₂) + 0) ^ 2 + 1 ^ 2 + 0) + 0 = E
    rw [add_zero, add_zero, add_zero, add_zero]
    rw [Real.sq_sqrt (by nlinarith [ha_pos, hδ₂_pos])]
    rw [ha1_add_δ₂_add1, Real.sqrt_sq (by dsimp [E]; linarith)]
  obtain ⟨r₂_ball, hr₂_ball_pos, hr₂_ball⟩ := Metric.continuousAt_iff.mp hcont₂ (ε / 2) (by linarith)
  obtain ⟨r₃_ball, hr₃_ball_pos, hr₃_ball⟩ := Metric.continuousAt_iff.mp hcont₃ (ε / 2) (by linarith)
  let η : ℝ := min (ε / 4) (min r₂_ball r₃_ball / 2)
  have hη_pos : 0 < η := by positivity
  have hη_le_ε : η ≤ ε / 4 := min_le_left _ _
  have hη_r₂ : dist η 0 < r₂_ball := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]
    have h1 : η ≤ min r₂_ball r₃_ball / 2 := min_le_right _ _
    have h2 : min r₂_ball r₃_ball ≤ r₂_ball := min_le_left _ _
    linarith
  have hη_r₃ : dist η 0 < r₃_ball := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]
    have h1 : η ≤ min r₂_ball r₃_ball / 2 := min_le_right _ _
    have h2 : min r₂_ball r₃_ball ≤ r₃_ball := min_le_right _ _
    linarith
  refine ⟨a, b, δ₁, δ₂, η, ha_pos, hb_pos, hη_pos, by linarith, by linarith, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : (1 : ℝ) ^ 2 + 1 ^ 2 - δ₁ = b ^ 2 := by dsimp [δ₁]; ring
    rw [this, Real.sqrt_sq hb_pos.le]
  · nlinarith [ha_pos, hη_pos, hδ₂_pos]
  · have : d ^ 2 > 0 := sq_pos_of_pos hd_pos
    nlinarith [ha1_sub_δ₂, ha_pos, hη_pos]
  · dsimp [b]; linarith
  · have h := hr₂_ball hη_r₂
    rw [Real.dist_eq, hf₂_zero] at h
    exact (by linarith [(abs_lt.mp h).2] : f₂ η ≤ E + ε / 2)
  · have h := hr₃_ball hη_r₃
    rw [Real.dist_eq, hf₃_zero] at h
    exact (by linarith [(abs_lt.mp h).2] : f₃ η ≤ E + ε / 2)

/-- **Milestone 4A Bonus (Octagon 8-Way Crossing Sub-Quartic Upper Bound, arbitrary field `F`)**:
Composing `crossing_upper_of_shifted` three times with optimal shifts produces an exact
8-way crossing decomposition across the 4 cyclic half-octagon cuts
`(0123|4567)`, `(1234|5670)`, `(2345|6701)`, `(3456|7012)` with total rank
`r₀ + r₁ + r₂ + r₃ ≤ n^((5 + √33) / 4 + ε)` (`(5 + √33) / 4 ≈ 2.68614`, closely tracking the
Milestone 3B lower bound `1 / sin(π / 8) = √(4 + 2√2) ≈ 2.61313`). -/
theorem octagon_crossing_upper_bound (F : Type) [Field F] :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
      ∃ (r₀ r₁ r₂ r₃ : ℕ)
        (a₀ b₀ : Fin r₀ → Fin n → Fin n → Fin n → Fin n → F)
        (a₁ b₁ : Fin r₁ → Fin n → Fin n → Fin n → Fin n → F)
        (a₂ b₂ : Fin r₂ → Fin n → Fin n → Fin n → Fin n → F)
        (a₃ b₃ : Fin r₃ → Fin n → Fin n → Fin n → Fin n → F),
        (r₀ : ℝ) + (r₁ : ℝ) + (r₂ : ℝ) + (r₃ : ℝ) ≤
          (n : ℝ) ^ ((5 + Real.sqrt 33) / 4 + ε) ∧
        ∀ i₀ i₁ i₂ i₃ i₄ i₅ i₆ i₇ : Fin n,
          (if i₀ = i₄ ∧ i₁ = i₅ ∧ i₂ = i₆ ∧ i₃ = i₇ then (1 : F) else 0) =
            (∑ t, a₀ t i₀ i₁ i₂ i₃ * b₀ t i₄ i₅ i₆ i₇) +
            (∑ t, a₁ t i₁ i₂ i₃ i₄ * b₁ t i₅ i₆ i₇ i₀) +
            (∑ t, a₂ t i₂ i₃ i₄ i₅ * b₂ t i₆ i₇ i₀ i₁) +
            (∑ t, a₃ t i₃ i₄ i₅ i₆ * b₃ t i₇ i₀ i₁ i₂) := by
  intro ε hε
  obtain ⟨a, b, δ₁, δ₂, η, ha_pos, _hb_pos, hη_pos, hδ₁_l, hδ₁_r, ha_eq, hb_eq,
    hδ₂_l, hδ₂_r, hcut1_exp, hcut2_exp, hcut03_exp⟩ := octagon_params_exists hε
  set E : ℝ := (5 + Real.sqrt 33) / 4
  set cVal : ℝ := Real.sqrt ((a + η) ^ 2 + 1 ^ 2 + δ₂) + η
  -- Three shifted crossing calls:
  have hcall1 := crossing_upper_of_shifted F 1 1 δ₁ η
    (by norm_num) (by norm_num) hδ₁_l hδ₁_r hη_pos
  have haη_pos : 0 < a + η := by linarith
  have hcall2 := crossing_upper_of_shifted F (a + η) 1 δ₂ η
    haη_pos (by norm_num) hδ₂_l hδ₂_r hη_pos
  have hcη_pos : 0 < cVal := by
    have : 0 ≤ Real.sqrt ((a + η) ^ 2 + 1 ^ 2 + δ₂) := Real.sqrt_nonneg _
    linarith
  have hcall3 := crossing_upper_of_shifted F cVal 1 0 η
    hcη_pos (by norm_num) (by nlinarith) (by nlinarith) hη_pos
  -- Threshold so `4 ≤ n^(ε/2)`.
  set N₄ : ℕ := max 2 (Nat.ceil ((4 : ℝ) ^ (2 / ε)))
  filter_upwards [hcall1, hcall2, hcall3, Filter.eventually_ge_atTop N₄] with n h1 h2 h3 hnN
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hnN
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  -- Call 1 on `δ(i₀=i₄) δ(i₁=i₅)`:
  obtain ⟨R_A, R_B, p, q, w, z, hRA, hRB, hident1⟩ := h1 n n (by simp) (by simp)
  rw [ha_eq] at hRA
  rw [hb_eq] at hRB
  -- Call 2 on `δ(α=γ) δ(i₂=i₆)`:
  obtain ⟨R_C, R_D, fC, gC, fD, gD, hRC, hRD, hident2⟩ := h2 R_A n hRA (by simp)
  -- Call 3 on `δ(μ=μ') δ(i₃=i₇)`:
  obtain ⟨r₀, r₃, h₀, k₀, h₃, k₃, hr₀, hr₃, hident3⟩ := h3 R_C n hRC (by simp)
  -- Intermediate contracted factors for Branch C and Branch D:
  let PC : Fin R_C → Fin n → Fin n → Fin n → F :=
    fun μ i₀ i₁ i₂ => ∑ α : Fin R_A, p α i₀ i₁ * fC μ α i₂
  let QC : Fin R_C → Fin n → Fin n → Fin n → F :=
    fun μ i₄ i₅ i₆ => ∑ γ : Fin R_A, q γ i₄ i₅ * gC μ γ i₆
  let PD : Fin R_D → Fin n → Fin n → Fin n → F :=
    fun ν i₂ i₄ i₅ => ∑ γ : Fin R_A, q γ i₄ i₅ * gD ν γ i₂
  let QD : Fin R_D → Fin n → Fin n → Fin n → F :=
    fun ν i₆ i₀ i₁ => ∑ α : Fin R_A, p α i₀ i₁ * fD ν α i₆
  -- Assemble the 4 cyclic half-octagon cuts:
  refine ⟨r₀, R_B * (n * n), R_D * n, r₃,
    fun t i₀ i₁ i₂ i₃ => ∑ μ : Fin R_C, PC μ i₀ i₁ i₂ * h₀ t μ i₃,
    fun t i₄ i₅ i₆ i₇ => ∑ μ' : Fin R_C, QC μ' i₄ i₅ i₆ * k₀ t μ' i₇,
    fun t i₁ i₂ i₃ i₄ =>
      if i₂ = (finProdFinEquiv.symm (finProdFinEquiv.symm t).2).1 ∧
         i₃ = (finProdFinEquiv.symm (finProdFinEquiv.symm t).2).2
        then z (finProdFinEquiv.symm t).1 i₄ i₁ else 0,
    fun t i₅ i₆ i₇ i₀ =>
      if i₆ = (finProdFinEquiv.symm (finProdFinEquiv.symm t).2).1 ∧
         i₇ = (finProdFinEquiv.symm (finProdFinEquiv.symm t).2).2
        then w (finProdFinEquiv.symm t).1 i₀ i₅ else 0,
    fun t i₂ i₃ i₄ i₅ =>
      if i₃ = (finProdFinEquiv.symm t).2 then PD (finProdFinEquiv.symm t).1 i₂ i₄ i₅ else 0,
    fun t i₆ i₇ i₀ i₁ =>
      if i₇ = (finProdFinEquiv.symm t).2 then QD (finProdFinEquiv.symm t).1 i₆ i₀ i₁ else 0,
    fun t i₃ i₄ i₅ i₆ => ∑ μ' : Fin R_C, QC μ' i₄ i₅ i₆ * k₃ t μ' i₃,
    fun t i₇ i₀ i₁ i₂ => ∑ μ : Fin R_C, PC μ i₀ i₁ i₂ * h₃ t μ i₇,
    ?_, ?_⟩
  · -- Total rank bound `r₀ + R_B * n² + R_D * n + r₃ ≤ 4 * n^(E + ε/2) ≤ n^(E + ε)`.
    have hr₀_le : (r₀ : ℝ) ≤ (n : ℝ) ^ (E + ε / 2) :=
      hr₀.trans (Real.rpow_le_rpow_of_exponent_le hn1 hcut03_exp)
    have hr₃_le : (r₃ : ℝ) ≤ (n : ℝ) ^ (E + ε / 2) := by
      have hsub : cVal ^ 2 + 1 ^ 2 - 0 = cVal ^ 2 + 1 ^ 2 + 0 := by ring
      rw [hsub] at hr₃
      exact hr₃.trans (Real.rpow_le_rpow_of_exponent_le hn1 hcut03_exp)
    have hr₁_le : ((R_B * (n * n) : ℕ) : ℝ) ≤ (n : ℝ) ^ (E + ε / 2) := by
      push_cast
      calc (R_B : ℝ) * ((n : ℝ) * (n : ℝ))
          ≤ (n : ℝ) ^ (b + η) * (n : ℝ) ^ (2 : ℝ) := by
            rw [Real.rpow_two, sq]
            exact mul_le_mul_of_nonneg_right hRB (mul_nonneg hn_pos.le hn_pos.le)
        _ = (n : ℝ) ^ ((b + η) + 2) := (Real.rpow_add hn_pos _ _).symm
        _ ≤ (n : ℝ) ^ (E + ε / 2) := Real.rpow_le_rpow_of_exponent_le hn1 hcut1_exp
    have hr₂_le : ((R_D * n : ℕ) : ℝ) ≤ (n : ℝ) ^ (E + ε / 2) := by
      push_cast
      calc (R_D : ℝ) * (n : ℝ)
          ≤ (n : ℝ) ^ (Real.sqrt ((a + η) ^ 2 + 1 ^ 2 - δ₂) + η) * (n : ℝ) ^ (1 : ℝ) := by
            rw [Real.rpow_one]
            exact mul_le_mul_of_nonneg_right hRD hn_pos.le
        _ = (n : ℝ) ^ (Real.sqrt ((a + η) ^ 2 + 1 ^ 2 - δ₂) + η + 1) :=
            (Real.rpow_add hn_pos _ _).symm
        _ ≤ (n : ℝ) ^ (E + ε / 2) := Real.rpow_le_rpow_of_exponent_le hn1 hcut2_exp
    have h4_le : (4 : ℝ) ≤ (n : ℝ) ^ (ε / 2) := by
      have hpow : (4 : ℝ) ^ (2 / ε) ≤ (n : ℝ) := by
        have hceil : (Nat.ceil ((4 : ℝ) ^ (2 / ε)) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (le_trans (le_max_right _ _) hnN)
        exact (Nat.le_ceil _).trans hceil
      calc (4 : ℝ) = ((4 : ℝ) ^ (2 / ε)) ^ (ε / 2) := by
            rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
            have hcancel : (2 / ε) * (ε / 2) = 1 := by field_simp [hε.ne']
            rw [hcancel, Real.rpow_one]
        _ ≤ (n : ℝ) ^ (ε / 2) := Real.rpow_le_rpow (by positivity) hpow (by positivity)
    calc (r₀ : ℝ) + ((R_B * (n * n) : ℕ) : ℝ) + ((R_D * n : ℕ) : ℝ) + (r₃ : ℝ)
        ≤ 4 * (n : ℝ) ^ (E + ε / 2) := by linarith
      _ ≤ (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (E + ε / 2) :=
          mul_le_mul_of_nonneg_right h4_le (Real.rpow_pos_of_pos hn_pos _).le
      _ = (n : ℝ) ^ (E + ε) := by
          rw [← Real.rpow_add hn_pos]
          congr 1; ring
  · -- Exact algebraic verification of the 8-way crossing tensor identity.
    intro i₀ i₁ i₂ i₃ i₄ i₅ i₆ i₇
    have hstepA := crossing_contract_compose (fun α => p α i₀ i₁) (fun γ => q γ i₄ i₅)
      fC gC fD gD i₂ i₆ hident2
    have hstepC := crossing_contract_compose (fun μ => PC μ i₀ i₁ i₂) (fun μ' => QC μ' i₄ i₅ i₆)
      h₀ k₀ h₃ k₃ i₃ i₇ hident3
    have hstepD := crossing_pad_diag (fun ν => QD ν i₆ i₀ i₁) (fun ν => PD ν i₂ i₄ i₅) i₃ i₇
    have hstepB := crossing_pad_diag2 (fun β => w β i₀ i₅) (fun β => z β i₄ i₁) i₂ i₆ i₃ i₇
    have hD_comm : (∑ ν : Fin R_D, PD ν i₂ i₄ i₅ * QD ν i₆ i₀ i₁) =
        ∑ ν : Fin R_D, QD ν i₆ i₀ i₁ * PD ν i₂ i₄ i₅ :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have hsplit : (if i₀ = i₄ ∧ i₁ = i₅ ∧ i₂ = i₆ ∧ i₃ = i₇ then (1 : F) else 0) =
        (if i₂ = i₆ ∧ i₃ = i₇ then (1 : F) else 0) * (if i₀ = i₄ ∧ i₁ = i₅ then (1 : F) else 0) := by
      by_cases h0 : i₀ = i₄ <;> by_cases h1' : i₁ = i₅ <;>
        by_cases h2' : i₂ = i₆ <;> by_cases h3' : i₃ = i₇ <;>
        simp [h0, h1', h2', h3']
    have hsplit23 : (if i₂ = i₆ ∧ i₃ = i₇ then (1 : F) else 0) =
        (if i₃ = i₇ then (1 : F) else 0) * (if i₂ = i₆ then (1 : F) else 0) := by
      by_cases h2' : i₂ = i₆ <;> by_cases h3' : i₃ = i₇ <;> simp [h2', h3']
    rw [hsplit, hident1 i₀ i₄ i₁ i₅, mul_add, hstepB, hsplit23, mul_assoc]
    rw [hstepA]
    change (if i₃ = i₇ then (1 : F) else 0) *
        ((∑ μ : Fin R_C, PC μ i₀ i₁ i₂ * QC μ i₄ i₅ i₆) +
         (∑ ν : Fin R_D, PD ν i₂ i₄ i₅ * QD ν i₆ i₀ i₁)) + _ = _
    rw [mul_add, hstepC, hD_comm, hstepD]
    ring

end CharPTensorPrice.OctagonUpperTask

theorem Conjectures.ArxivProblems.CrossingPowerOctagonUpper : (by
  classical
  exact
    ∀ (F : Type) [Field F] (ε : ℝ), 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
      ∃ (r₀ r₁ r₂ r₃ : ℕ)
        (a₀ b₀ : Fin r₀ → Fin n → Fin n → Fin n → Fin n → F)
        (a₁ b₁ : Fin r₁ → Fin n → Fin n → Fin n → Fin n → F)
        (a₂ b₂ : Fin r₂ → Fin n → Fin n → Fin n → Fin n → F)
        (a₃ b₃ : Fin r₃ → Fin n → Fin n → Fin n → Fin n → F),
        (r₀ : ℝ) + (r₁ : ℝ) + (r₂ : ℝ) + (r₃ : ℝ) ≤
          (n : ℝ) ^ ((5 + Real.sqrt 33) / 4 + ε) ∧
        ∀ i₀ i₁ i₂ i₃ i₄ i₅ i₆ i₇ : Fin n,
          (if i₀ = i₄ ∧ i₁ = i₅ ∧ i₂ = i₆ ∧ i₃ = i₇ then (1 : F) else 0) =
            (∑ t, a₀ t i₀ i₁ i₂ i₃ * b₀ t i₄ i₅ i₆ i₇) +
            (∑ t, a₁ t i₁ i₂ i₃ i₄ * b₁ t i₅ i₆ i₇ i₀) +
            (∑ t, a₂ t i₂ i₃ i₄ i₅ * b₂ t i₆ i₇ i₀ i₁) +
            (∑ t, a₃ t i₃ i₄ i₅ i₆ * b₃ t i₇ i₀ i₁ i₂)) := by
  intro F _ ε hε
  exact CharPTensorPrice.OctagonUpperTask.octagon_crossing_upper_bound F ε hε
