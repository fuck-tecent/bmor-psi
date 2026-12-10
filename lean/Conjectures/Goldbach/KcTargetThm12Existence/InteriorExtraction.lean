import Mathlib

open scoped BigOperators

namespace KcSevenFactors

def ZeroFree : Prop :=
  ∃ β₀ : ℝ, β₀ < 1 ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      β₀ < s.re → DirichletCharacter.LFunction χ s ≠ 0

noncomputable def markSize (ε : ℝ) (N : ℕ) (i : Fin 7) : ℝ :=
  (7 : ℝ) ^ ((i : ℕ) : ℝ) * Real.log (N : ℝ) ^ (ε / 2)

noncomputable def markSet (ε : ℝ) (N : ℕ) (i : Fin 7) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter (fun ℓ : ℕ => ℓ.Prime ∧ ¬ (ℓ ∣ N) ∧
    Real.exp (markSize ε N i) < (ℓ : ℝ) ∧
    (ℓ : ℝ) ≤ Real.exp (2 * markSize ε N i))

def IsMultiplier (ε : ℝ) (N a : ℕ) : Prop :=
  Squarefree a ∧ a.primeFactors.card = 7 ∧
   ∀ i : Fin 7, (a.primeFactors.filter (fun ℓ => ℓ ∈ markSet ε N i)).card = 1

noncomputable def multipliers (ε : ℝ) (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter (IsMultiplier ε N)

noncomputable def summandPrimes (N a : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ 0 ≤ (p : ℝ) ∧
    (p : ℝ) ≤ (N : ℝ) ∧ a ∣ (N - p) ∧ ((N - p) / a).Prime)

noncomputable def weightedCount (ε : ℝ) (N : ℕ) : ℝ :=
  ∑ a ∈ multipliers ε N, ∑ p ∈ summandPrimes N a,
    Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)

def SevenPositivity : Prop :=
  ZeroFree → ∀ ε : ℝ, 0 < ε → ε < 1 / 9 →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → 0 < weightedCount ε N

private theorem summand_weight_nonneg (N a p : ℕ) :
    0 ≤ Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ) :=
  mul_nonneg (Real.log_natCast_nonneg p) (Real.log_natCast_nonneg _)

private theorem witnesses_of_weightedCount_pos {ε : ℝ} {N : ℕ}
    (hpos : 0 < weightedCount ε N) :
    ∃ a ∈ multipliers ε N, ∃ p, p ∈ summandPrimes N a := by
  unfold weightedCount at hpos
  obtain ⟨a, ha, ht⟩ := (Finset.sum_pos_iff_of_nonneg
    (fun a _ => Finset.sum_nonneg (fun p _ => summand_weight_nonneg N a p))).mp hpos
  obtain ⟨p, hp, _⟩ := (Finset.sum_pos_iff_of_nonneg
    (fun p _ => summand_weight_nonneg N a p)).mp ht
  exact ⟨a, ha, p, hp⟩

private theorem markSize_sep {ε : ℝ} {N : ℕ} (hN : 0 ≤ Real.log (N : ℝ))
    {i j : Fin 7} (hij : i < j) :
    2 * markSize ε N i ≤ markSize ε N j := by
  have hj : (i : ℕ) + 1 ≤ j := Nat.succ_le_of_lt hij
  have hpow : (7 : ℝ) ^ ((i : ℕ) + 1) ≤ (7 : ℝ) ^ (j : ℕ) :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 7) hj
  rw [pow_succ] at hpow
  have hpow' : 2 * (7 : ℝ) ^ (i : ℕ) ≤ (7 : ℝ) ^ (j : ℕ) := by
    nlinarith only [hpow, show 0 ≤ (7 : ℝ) ^ (i : ℕ) by positivity]
  simp only [markSize, Real.rpow_natCast, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hpow' (Real.rpow_nonneg hN _)

private theorem factors_of_multiplier {ε : ℝ} {N a : ℕ} (hN : 0 ≤ Real.log (N : ℝ))
    (ha : IsMultiplier ε N a) :
    ∃ r : Fin 7 → ℕ, (∀ i, r i ∈ markSet ε N i) ∧ (∏ i : Fin 7, r i) = a := by
  classical
  have hf : ∀ i : Fin 7, ∃ ℓ, ℓ ∈ a.primeFactors.filter (fun ℓ => ℓ ∈ markSet ε N i) := by
    intro i
    have h := ha.2.2 i
    obtain ⟨ℓ, hℓ⟩ := Finset.card_eq_one.mp h
    exact ⟨ℓ, by rw [hℓ]; exact Finset.mem_singleton_self ℓ⟩
  choose r hr using hf
  have hm : ∀ i, r i ∈ markSet ε N i := fun i => (Finset.mem_filter.mp (hr i)).2
  have hb : ∀ i : Fin 7, Real.exp (markSize ε N i) < (r i : ℝ) ∧
      (r i : ℝ) ≤ Real.exp (2 * markSize ε N i) := by
    intro i
    exact (Finset.mem_filter.mp (hm i)).2.2.2
  have hrmono : StrictMono r := by
    intro i j hij
    exact_mod_cast ((hb i).2.trans (Real.exp_le_exp.mpr (markSize_sep hN hij))).trans_lt (hb j).1
  have hsubset : Finset.univ.image r ⊆ a.primeFactors := by
    intro ℓ hℓ
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hℓ
    exact (Finset.mem_filter.mp (hr i)).1
  have himage : Finset.univ.image r = a.primeFactors := by
    apply Finset.eq_of_subset_of_card_le hsubset
    rw [Finset.card_image_of_injective _ hrmono.injective, Finset.card_univ, Fintype.card_fin]
    exact ha.2.1.le
  refine ⟨r, hm, ?_⟩
  calc
    (∏ i : Fin 7, r i) = ∏ ℓ ∈ Finset.univ.image r, ℓ := by
      rw [Finset.prod_image hrmono.injective.injOn]
    _ = a := by
      rw [himage]
      exact Nat.prod_primeFactors_of_squarefree ha.1

private theorem mark_product_bound {ε : ℝ} {N : ℕ}
    (hlog : 0 < Real.log (N : ℝ))
    (hbudget : 2 * (∑ i : Fin 7, (7 : ℝ) ^ ((i : ℕ) : ℝ)) ≤
      Real.log (N : ℝ) ^ (ε / 2))
    {r : Fin 7 → ℕ} (hr : ∀ i, r i ∈ markSet ε N i) :
    (∏ i : Fin 7, (r i : ℝ)) ≤ Real.exp (Real.log (N : ℝ) ^ ε) := by
  calc
    (∏ i : Fin 7, (r i : ℝ)) ≤ ∏ i : Fin 7, Real.exp (2 * markSize ε N i) :=
      Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ =>
        (Finset.mem_filter.mp (hr i)).2.2.2.2)
    _ = Real.exp (∑ i : Fin 7, 2 * markSize ε N i) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (Real.log (N : ℝ) ^ ε) := by
      apply Real.exp_le_exp.mpr
      calc
        _ = (2 * ∑ i : Fin 7, (7 : ℝ) ^ ((i : ℕ) : ℝ)) *
            Real.log (N : ℝ) ^ (ε / 2) := by
          simp only [markSize, Finset.mul_sum, Finset.sum_mul, mul_assoc]
        _ ≤ Real.log (N : ℝ) ^ (ε / 2) * Real.log (N : ℝ) ^ (ε / 2) :=
          mul_le_mul_of_nonneg_right hbudget (Real.rpow_nonneg hlog.le _)
        _ = _ := by
          rw [← Real.rpow_add hlog, add_halves]

theorem exists_of_positivity (h : SevenPositivity) :
    (∃ β₀ : ℝ, β₀ < 1 ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ), β₀ < s.re → DirichletCharacter.LFunction χ s ≠ 0) →
∀ ε : ℝ, 0 < ε → ε < 1 / 9 → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
  ∃ (p q : ℕ) (r : Fin 7 → ℕ),
    Nat.Prime p ∧ Nat.Prime q ∧
    (∀ i : Fin 7, Nat.Prime (r i) ∧ ¬ (r i ∣ N) ∧
      Real.exp ((7 : ℝ) ^ ((i : ℕ) : ℝ) * (Real.log (N : ℝ)) ^ (ε / 2)) < (r i : ℝ) ∧
      (r i : ℝ) ≤ Real.exp (2 * ((7 : ℝ) ^ ((i : ℕ) : ℝ) * (Real.log (N : ℝ)) ^ (ε / 2)))) ∧
    (∏ i : Fin 7, (r i : ℝ)) ≤ Real.exp ((Real.log (N : ℝ)) ^ ε) ∧
    N = p + (∏ i : Fin 7, r i) * q := by
  classical
  intro hZF ε hε hεmax
  obtain ⟨N₀, hN₀⟩ := h hZF ε hε hεmax
  have hlarge : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ (ε / 2))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (half_pos hε)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp
    (hlarge.eventually_ge_atTop (2 * (∑ i : Fin 7, (7 : ℝ) ^ ((i : ℕ) : ℝ))))
  refine ⟨max 3 (max N₀ B), fun N hN hEven => ?_⟩
  have hN3 : 3 ≤ N := (le_max_left _ _).trans hN
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hNB : B ≤ N := ((le_max_right N₀ B).trans (le_max_right 3 _)).trans hN
  have hNN₀ : N₀ ≤ N := ((le_max_left N₀ B).trans (le_max_right 3 _)).trans hN
  obtain ⟨a, ha, p, hp⟩ := witnesses_of_weightedCount_pos (hN₀ N hNN₀ hEven)
  have haA : IsMultiplier ε N a := (Finset.mem_filter.mp ha).2
  obtain ⟨r, hr, hprod⟩ := factors_of_multiplier hlog.le haA
  have hPr := (Finset.mem_filter.mp hp).2
  have hpN : p ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
  refine ⟨p, (N - p) / a, r, hPr.1, hPr.2.2.2.2,
    fun i => (Finset.mem_filter.mp (hr i)).2, mark_product_bound hlog (hB N hNB) hr, ?_⟩
  rw [hprod, Nat.mul_div_cancel' hPr.2.2.2.1, Nat.add_sub_of_le hpN]

private noncomputable def twinDelta (p : ℕ) : ℝ :=
  if Nat.Prime p ∧ 2 < p then -(1 / ((p : ℝ) - 1) ^ 2) else 0

private theorem one_add_twinDelta_pos (p : ℕ) : 0 < 1 + twinDelta p := by
  unfold twinDelta
  split_ifs with hp
  · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
    have hden : 0 < ((p : ℝ) - 1)^2 := pow_pos (by linarith only [hp3]) 2
    have hbound : 1 / ((p : ℝ) - 1)^2 ≤ (1 / 4 : ℝ) := by
      rw [div_le_div_iff₀ hden (by norm_num)]
      nlinarith
    linarith
  · norm_num

private theorem twinDelta_summable : Summable (fun p : ℕ => ‖twinDelta p‖) := by
  refine Summable.of_norm_bounded
    ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left 4) ?_
  intro p
  rw [norm_norm]
  unfold twinDelta
  split_ifs with hp
  · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
    have hden : 0 < ((p : ℝ) - 1)^2 := pow_pos (by linarith only [hp3]) 2
    have hpos : 0 < (p : ℝ)^2 := pow_pos (by linarith only [hp3]) 2
    rw [norm_neg, Real.norm_of_nonneg (by positivity), mul_one_div, div_le_div_iff₀ hden hpos]
    nlinarith
  · rw [norm_zero]
    positivity

private theorem twinProduct_pos :
    0 < ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1 := by
  have heq (p : ℕ) :
      1 + twinDelta p = if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1 := by
    unfold twinDelta
    split_ifs <;> simp [sub_eq_add_neg]
  simp_rw [← heq]
  exact lt_of_le_of_ne (tprod_nonneg (fun p => (one_add_twinDelta_pos p).le))
    (tprod_one_add_ne_zero_of_summable (fun p => (one_add_twinDelta_pos p).ne')
      twinDelta_summable).symm

noncomputable def singularSeries (N : ℕ) : ℝ :=
  2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
    ∏ p ∈ N.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1

noncomputable def mainTerm (N : ℕ) : ℝ :=
  Real.log 2 ^ (7 : ℕ) * singularSeries N * (N : ℝ)

private theorem mainTerm_pos {N : ℕ} (hN : 0 < N) : 0 < mainTerm N := by
  unfold mainTerm singularSeries
  refine mul_pos (mul_pos (pow_pos (Real.log_pos (by norm_num)) 7) ?_)
    (by exact_mod_cast hN)
  refine mul_pos (mul_pos two_pos twinProduct_pos) (Finset.prod_pos (fun p _ => ?_))
  split_ifs with hp
  · have hp' : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    exact div_pos (by linarith) (by linarith)
  · exact one_pos

def SevenHalfAsymptotic : Prop :=
  ZeroFree → ∀ ε : ℝ, 0 < ε → ε < 1 / 9 →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      |weightedCount ε N - mainTerm N| ≤ (1 / 2 : ℝ) * mainTerm N

theorem positivity_of_halfAsymptotic (h : SevenHalfAsymptotic) : SevenPositivity := by
  intro hZF ε hε hεmax
  obtain ⟨N₀, hN₀⟩ := h hZF ε hε hεmax
  refine ⟨max 1 N₀, fun N hN hEven => ?_⟩
  have hm : 0 < mainTerm N := mainTerm_pos ((by norm_num : 0 < (1 : ℕ)).trans_le
    ((le_max_left 1 N₀).trans hN))
  have hb := (abs_le.mp (hN₀ N ((le_max_right 1 N₀).trans hN) hEven)).1
  linarith

end KcSevenFactors
