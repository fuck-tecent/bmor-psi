import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.EfficientDifferencingAux

/-!
# Wooley (1992): Main One-Step Efficient Differencing Inequality

Provides `nextParamSet`, `card_nextParamSet_le`, and `auxMeanValue_step`, implementing
the Class A (small coprime-to-derivative part) and Class B (smooth divisor extraction +
non-singular congruence splitting) decomposition for Wooley (1992), Ann. of Math. 135.
-/

namespace Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound

open scoped BigOperators
open Real Finset

/-- Parameter set after one efficient-differencing step: prepends `(h, m)` with
`h ∈ [1, P / M^k]` and `m ∈ (M, M * R]`. -/
def nextParamSet (k P M R : ℕ) (U : Finset (List (ℕ × ℕ))) : Finset (List (ℕ × ℕ)) :=
  ((Finset.Icc 1 (P / M ^ k) ×ˢ Finset.Ioc M (M * R)) ×ˢ U).image (fun p => p.1 :: p.2)

theorem card_nextParamSet_le (k P M R : ℕ) (U : Finset (List (ℕ × ℕ))) :
    (nextParamSet k P M R U).card ≤ (P / M ^ k) * (M * R) * U.card := by
  unfold nextParamSet
  calc (((Finset.Icc 1 (P / M ^ k) ×ˢ Finset.Ioc M (M * R)) ×ˢ U).image
        (fun p => p.1 :: p.2)).card
      ≤ ((Finset.Icc 1 (P / M ^ k) ×ˢ Finset.Ioc M (M * R)) ×ˢ U).card :=
        Finset.card_image_le
    _ = (Finset.Icc 1 (P / M ^ k)).card * (Finset.Ioc M (M * R)).card * U.card := by
        simp [Finset.card_product]
    _ ≤ (P / M ^ k) * (M * R) * U.card := by
        have h1 : (Finset.Icc 1 (P / M ^ k)).card = P / M ^ k := by simp
        have h2 : (Finset.Ioc M (M * R)).card ≤ M * R := by simp
        rw [h1]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2)

theorem nextParamSet_len (k P M R j : ℕ) (U : Finset (List (ℕ × ℕ)))
    (hlen : ∀ u ∈ U, u.length = j) :
    ∀ u ∈ nextParamSet k P M R U, u.length = j + 1 := by
  intro u hu
  simp only [nextParamSet, Finset.mem_image, Finset.mem_product] at hu
  rcases hu with ⟨⟨⟨h, m⟩, u0⟩, ⟨_, hu0⟩, rfl⟩
  simp [hlen u0 hu0]

theorem nextParamSet_pos (k P M R : ℕ) (U : Finset (List (ℕ × ℕ)))
    (hpos : ∀ u ∈ U, ∀ p ∈ u, 1 ≤ p.1) :
    ∀ u ∈ nextParamSet k P M R U, ∀ p ∈ u, 1 ≤ p.1 := by
  intro u hu p hp
  simp only [nextParamSet, Finset.mem_image, Finset.mem_product, Finset.mem_Icc] at hu
  rcases hu with ⟨⟨⟨h, m⟩, u0⟩, ⟨⟨hh, _⟩, hu0⟩, rfl⟩
  rcases List.mem_cons.mp hp with rfl | hp'
  · exact hh.1
  · exact hpos u0 hu0 p hp'

theorem card_nextParamSet_snd_le (k P M R : ℕ) (U : Finset (List (ℕ × ℕ))) :
    ((nextParamSet k P M R U).image (List.map Prod.snd)).card ≤
      (M * R) * (U.image (List.map Prod.snd)).card := by
  have hsub : (nextParamSet k P M R U).image (List.map Prod.snd) ⊆
      (Finset.Ioc M (M * R) ×ˢ U.image (List.map Prod.snd)).image (fun p => p.1 :: p.2) := by
    intro l hl
    simp only [Finset.mem_image, nextParamSet, Finset.mem_product] at hl
    rcases hl with ⟨u, ⟨⟨⟨h, m⟩, u0⟩, ⟨⟨_, hm⟩, hu0⟩, rfl⟩, rfl⟩
    simp only [Finset.mem_image, Finset.mem_product]
    exact ⟨(m, u0.map Prod.snd), ⟨hm, ⟨u0, hu0, rfl⟩⟩, rfl⟩
  calc ((nextParamSet k P M R U).image (List.map Prod.snd)).card
      ≤ ((Finset.Ioc M (M * R) ×ˢ U.image (List.map Prod.snd)).image
          (fun p => p.1 :: p.2)).card := Finset.card_le_card hsub
    _ ≤ (Finset.Ioc M (M * R) ×ˢ U.image (List.map Prod.snd)).card := Finset.card_image_le
    _ = (Finset.Ioc M (M * R)).card * (U.image (List.map Prod.snd)).card :=
        Finset.card_product _ _
    _ ≤ (M * R) * (U.image (List.map Prod.snd)).card :=
        Nat.mul_le_mul_right _ (by simp)

/-- Helper: cardinality of the set of `x ∈ smoothSet Q R` whose `q`-coprime part is `≤ M`. -/
private theorem card_smooth_coprimePart_le (Q R M q : ℕ) :
    ((smoothSet Q R).filter (fun x => coprimePart x q ≤ M)).card ≤
      (qFriableSet Q q).card * M := by
  have hle : ((smoothSet Q R).filter (fun x => coprimePart x q ≤ M)).card ≤
      (qFriableSet Q q ×ˢ Finset.Icc 1 M).card := by
    refine Finset.card_le_card_of_injOn (fun x => (friablePart x q, coprimePart x q)) ?_ ?_
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx ⊢
      have hx1 : 1 ≤ x := (mem_smoothSet.mp hx.1).1
      have hxQ : x ≤ Q := (mem_smoothSet.mp hx.1).2.1
      have hx0 : x ≠ 0 := by omega
      exact ⟨friablePart_mem_qFriableSet hx1 hxQ, coprimePart_pos hx0 q, hx.2⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hx₁ hx₂
      have h1 : x₁ ≠ 0 := by have := (mem_smoothSet.mp hx₁.1).1; omega
      have h2 : x₂ ≠ 0 := by have := (mem_smoothSet.mp hx₂.1).1; omega
      simp only [Prod.mk.injEq] at heq
      rw [← friablePart_mul_coprimePart h1 q, ← friablePart_mul_coprimePart h2 q, heq.1, heq.2]
  simpa [Finset.card_product] using hle

/-- Helper: for a fixed index `i₀ : Fin s` and target `C : ℤ`, the number of tuples
`(x', (u₂, z₂), y)` with `x' : {j : Fin s // j ≠ i₀} → smoothSet Q R`,
`(u₂, z₂) ∈ U ×ˢ Icc 1 P`, `y : Fin s → smoothSet Q R`, satisfying
`psiVal k u₂ z₂ + ∑ y^k - ∑ x'^k = C`, is bounded by
`Real.sqrt (auxMeanValue k s P Q R U) * Real.sqrt (smoothMeanValue k (s - 1) Q R)`. -/
private theorem card_classA_fiber_le (k s P Q R : ℕ) (_hs : 1 ≤ s)
    (U : Finset (List (ℕ × ℕ))) (i₀ : Fin s) (C : ℤ) :
    let S_Q := Fintype.piFinset (fun _ : Fin s => smoothSet Q R)
    let S_rem := Fintype.piFinset (fun _ : {j : Fin s // j ≠ i₀} => smoothSet Q R)
    ((((S_rem ×ˢ ((U ×ˢ Finset.Icc 1 P) ×ˢ S_Q)).filter (fun t =>
        C + (∑ j : {j : Fin s // j ≠ i₀}, ((t.1 j) ^ k : ℤ)) =
        psiVal k t.2.1.1 t.2.1.2 + (∑ j : Fin s, ((t.2.2 j) ^ k : ℤ)))).card) : ℝ) ≤
      Real.sqrt (auxMeanValue k s P Q R U) * Real.sqrt (smoothMeanValue k (s - 1) Q R) := by
  classical
  set S_Q := Fintype.piFinset (fun _ : Fin s => smoothSet Q R)
  set S_rem := Fintype.piFinset (fun _ : {j : Fin s // j ≠ i₀} => smoothSet Q R)
  set A_set := (U ×ˢ Finset.Icc 1 P) ×ˢ S_Q
  set φ_A : (List (ℕ × ℕ) × ℕ) × (Fin s → ℕ) → ℤ :=
    fun t => psiVal k t.1.1 t.1.2 + ∑ j : Fin s, ((t.2 j) ^ k : ℤ)
  set ψ_B : ({j : Fin s // j ≠ i₀} → ℕ) → ℤ :=
    fun x => C + ∑ j : {j : Fin s // j ≠ i₀}, ((x j) ^ k : ℤ)
  have hcard_eq :
      ((((S_rem ×ˢ A_set).filter (fun t => ψ_B t.1 = φ_A t.2)).card) : ℝ) =
      (∫ α in (0 : ℝ)..1,
        (∑ t ∈ A_set, eAdd (α * (φ_A t : ℝ))) *
        starRingEnd ℂ (∑ x ∈ S_rem, eAdd (α * (ψ_B x : ℝ)))).re := by
    have h1 := integral_mul_conj_expSum A_set S_rem φ_A ψ_B
    have hre := congr_arg Complex.re h1
    have hbij : ((S_rem ×ˢ A_set).filter (fun t => ψ_B t.1 = φ_A t.2)).card =
        ((A_set ×ˢ S_rem).filter (fun t => φ_A t.1 = ψ_B t.2)).card := by
      refine Finset.card_bij (fun t _ => (t.2, t.1)) ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_product] at ht ⊢
        exact ⟨⟨ht.1.2, ht.1.1⟩, ht.2.symm⟩
      · intro t₁ _ t₂ _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.2 h.1
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_product] at ht
        exact ⟨(t.2, t.1), by simp [Finset.mem_filter, Finset.mem_product, ht.1.1, ht.1.2, ht.2.symm], rfl⟩
    rw [hbij]
    simpa using hre.symm
  have hsum_A : ∀ α : ℝ, (∑ t ∈ A_set, eAdd (α * (φ_A t : ℝ))) =
      auxExpSum k P U α * (smoothWeylSum k Q R α) ^ s := by
    intro α
    rw [auxExpSum, smoothWeylSum_pow, Finset.sum_mul]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [← Finset.sum_product']
    have h1 : (∑ p ∈ U ×ˢ Finset.Icc 1 P,
        ∑ y ∈ S_Q, eAdd (α * (psiVal k p.1 p.2 : ℝ)) *
          eAdd (α * ((∑ j : Fin s, (y j) ^ k : ℕ) : ℝ))) =
        ∑ t ∈ A_set, eAdd (α * (φ_A t : ℝ)) := by
      rw [← Finset.sum_product']
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← eAdd_add]; congr 1; dsimp only [φ_A]; push_cast; ring
    exact h1.symm
  have hcard_rem : Fintype.card {j : Fin s // j ≠ i₀} = s - 1 := by
    simp [Fintype.card_subtype_compl, Fintype.card_fin]
  have hsum_B : ∀ α : ℝ, ‖∑ x ∈ S_rem, eAdd (α * (ψ_B x : ℝ))‖ =
      ‖smoothWeylSum k Q R α‖ ^ (s - 1) := by
    intro α
    have hfact : (∑ x ∈ S_rem, eAdd (α * (ψ_B x : ℝ))) =
        eAdd (α * (C : ℝ)) * ∏ _j : {j : Fin s // j ≠ i₀}, smoothWeylSum k Q R α := by
      simp only [smoothWeylSum]
      rw [Finset.prod_univ_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hprod : (∏ j : {j : Fin s // j ≠ i₀}, eAdd (α * (((x j) ^ k : ℕ) : ℝ))) =
          eAdd (α * ((∑ j : {j : Fin s // j ≠ i₀}, ((x j) ^ k : ℤ)) : ℝ)) := by
        have haux : ∀ (T : Finset {j : Fin s // j ≠ i₀}),
            (∏ j ∈ T, eAdd (α * (((x j) ^ k : ℕ) : ℝ))) =
            eAdd (α * ((∑ j ∈ T, ((x j) ^ k : ℤ)) : ℝ)) := by
          intro T
          refine Finset.induction_on T ?_ ?_
          · simp [eAdd_zero]
          · intro a T ha ih
            rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ← eAdd_add]
            congr 1; push_cast; ring
        exact haux Finset.univ
      rw [hprod, ← eAdd_add]
      congr 1; dsimp only [ψ_B]; push_cast; ring
    rw [hfact, norm_mul, norm_eAdd, one_mul, Finset.prod_const, Finset.card_univ,
      hcard_rem, norm_pow]
  have hle_int : ((((S_rem ×ˢ A_set).filter (fun t => ψ_B t.1 = φ_A t.2)).card) : ℝ) ≤
      ∫ α in (0 : ℝ)..1,
        (‖auxExpSum k P U α‖ * ‖smoothWeylSum k Q R α‖ ^ s) *
        (‖smoothWeylSum k Q R α‖ ^ (s - 1)) := by
    rw [hcard_eq]
    refine le_trans (Complex.re_le_norm _)
      (le_trans (intervalIntegral.norm_integral_le_integral_norm zero_le_one) (le_of_eq ?_))
    refine intervalIntegral.integral_congr (fun α _ => ?_)
    rw [norm_mul, RCLike.norm_conj, hsum_A α, hsum_B α, norm_mul, norm_pow]
  have hcs := integral_mul_le_sqrt_mul_sqrt
    (f := fun α => ‖auxExpSum k P U α‖ * ‖smoothWeylSum k Q R α‖ ^ s)
    (g := fun α => ‖smoothWeylSum k Q R α‖ ^ (s - 1))
    (((continuous_auxExpSum k P U).norm).mul ((continuous_smoothWeylSum k Q R).norm.pow s))
    ((continuous_smoothWeylSum k Q R).norm.pow (s - 1))
    (fun _ => by positivity) (fun _ => by positivity)
  have hI1 : (∫ α in (0 : ℝ)..1, (‖auxExpSum k P U α‖ * ‖smoothWeylSum k Q R α‖ ^ s) ^ 2) =
      auxMeanValue k s P Q R U := by
    unfold auxMeanValue
    refine intervalIntegral.integral_congr (fun α _ => ?_)
    rw [mul_pow, ← pow_mul, mul_comm s 2]
  have hI2 : (∫ α in (0 : ℝ)..1, (‖smoothWeylSum k Q R α‖ ^ (s - 1)) ^ 2) =
      smoothMeanValue k (s - 1) Q R := by
    unfold smoothMeanValue
    refine intervalIntegral.integral_congr (fun α _ => ?_)
    rw [← pow_mul, mul_comm (s - 1) 2]
  rw [hI1, hI2] at hcs
  exact le_trans hle_int hcs

set_option maxHeartbeats 800000 in
/-- Main one-step efficient differencing inequality (Wooley 1992, Lemma 2.1):
splits `auxMeanValue k s P Q R U` into Class A (small coprime part) and Class B
(smooth divisor extraction + non-singular congruence splitting). -/
theorem auxMeanValue_step (k s P Q R M : ℕ) (U : Finset (List (ℕ × ℕ)))
    (hk : 1 ≤ k) (hs : 1 ≤ s) (hM : 1 ≤ M)
    (hlen : ∀ u ∈ U, u.length < k)
    (hu_pos : ∀ u ∈ U, ∀ p ∈ u, 1 ≤ p.1)
    {Fmax Nmax : ℝ} (_hFmax0 : 0 ≤ Fmax) (hNmax0 : 0 ≤ Nmax)
    (hFmax : ∀ u ∈ U, ∀ z ∈ Finset.Icc 1 P,
      ((qFriableSet Q (psiDerivNat k u z)).card : ℝ) ≤ Fmax)
    (hNmax : ∀ m ∈ Finset.Ioc M (M * R),
      ((k ^ m.primeFactors.card : ℕ) : ℝ) ≤ Nmax) :
    auxMeanValue k s P Q R U ≤
      2 * (s : ℝ) * (U.card : ℝ) * (P : ℝ) * Fmax * (M : ℝ) *
        Real.sqrt (auxMeanValue k s P Q R U) * Real.sqrt (smoothMeanValue k (s - 1) Q R) +
      ((M * R : ℕ) : ℝ) ^ (2 * s - 1) * (U.card : ℝ) * Nmax *
        (((M * R : ℕ) : ℝ) * (U.card : ℝ) * (P : ℝ) * smoothMeanValue k s (Q / M) R +
         2 * Real.sqrt (auxMeanValue k s P (Q / M) R (nextParamSet k P M R U)) *
             Real.sqrt (smoothMeanValue k s (Q / M) R)) := by
  classical
  set S_Q := Fintype.piFinset (fun _ : Fin s => smoothSet Q R)
  set S_q := Fintype.piFinset (fun _ : Fin s => smoothSet (Q / M) R)
  set S_all := (U ×ˢ Finset.Icc 1 P) ×ˢ S_Q
  set φ : ((List (ℕ × ℕ) × ℕ) × (Fin s → ℕ)) → ℤ :=
    fun t => psiVal k t.1.1 t.1.2 + ∑ i : Fin s, ((t.2 i) ^ k : ℤ)
  set Sol := (S_all ×ˢ S_all).filter (fun p => φ p.1 = φ p.2)
  have hSol_eq : auxMeanValue k s P Q R U = (Sol.card : ℝ) := by
    simpa [Sol, S_all, S_Q, φ] using auxMeanValue_eq_card k s P Q R U
  set S_B := S_all.filter (fun t => ∀ i : Fin s, M < coprimePart (t.2 i) (psiDerivNat k t.1.1 t.1.2))
  set SolA := Sol.filter (fun p =>
    (∃ i : Fin s, coprimePart (p.1.2 i) (psiDerivNat k p.1.1.1 p.1.1.2) ≤ M) ∨
    (∃ i : Fin s, coprimePart (p.2.2 i) (psiDerivNat k p.2.1.1 p.2.1.2) ≤ M))
  set SolB := Sol.filter (fun p =>
    (∀ i : Fin s, M < coprimePart (p.1.2 i) (psiDerivNat k p.1.1.1 p.1.1.2)) ∧
    (∀ i : Fin s, M < coprimePart (p.2.2 i) (psiDerivNat k p.2.1.1 p.2.1.2)))
  have hSol_le : Sol.card ≤ SolA.card + SolB.card := by
    have hsub : Sol ⊆ SolA ∪ SolB := by
      intro p hp
      rw [Finset.mem_union]
      by_cases h1 : ∀ i : Fin s, M < coprimePart (p.1.2 i) (psiDerivNat k p.1.1.1 p.1.1.2)
      · by_cases h2 : ∀ i : Fin s, M < coprimePart (p.2.2 i) (psiDerivNat k p.2.1.1 p.2.1.2)
        · exact Or.inr (Finset.mem_filter.mpr ⟨hp, h1, h2⟩)
        · push Not at h2
          exact Or.inl (Finset.mem_filter.mpr ⟨hp, Or.inr h2⟩)
      · push Not at h1
        exact Or.inl (Finset.mem_filter.mpr ⟨hp, Or.inl h1⟩)
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hSolA_bound : (SolA.card : ℝ) ≤
      2 * (s : ℝ) * (U.card : ℝ) * (P : ℝ) * Fmax * (M : ℝ) *
        Real.sqrt (auxMeanValue k s P Q R U) * Real.sqrt (smoothMeanValue k (s - 1) Q R) := by
    set SolA1 := Sol.filter (fun p =>
      ∃ i : Fin s, coprimePart (p.1.2 i) (psiDerivNat k p.1.1.1 p.1.1.2) ≤ M)
    set SolA2 := Sol.filter (fun p =>
      ∃ i : Fin s, coprimePart (p.2.2 i) (psiDerivNat k p.2.1.1 p.2.1.2) ≤ M)
    have hA_le : SolA.card ≤ SolA1.card + SolA2.card := by
      have hsub : SolA ⊆ SolA1 ∪ SolA2 := by
        intro p hp
        simp only [SolA, Finset.mem_filter, Finset.mem_union, SolA1, SolA2] at hp ⊢
        rcases hp.2 with h1 | h2
        · exact Or.inl ⟨hp.1, h1⟩
        · exact Or.inr ⟨hp.1, h2⟩
      exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hA2_eq : SolA2.card = SolA1.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        simp only [SolA2, SolA1, Sol, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, hp.1.2.symm⟩, hp.2⟩
      · intro p₁ _ p₂ _ heq
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext heq.2 heq.1
      · intro p hp
        simp only [SolA1, Sol, Finset.mem_filter, Finset.mem_product] at hp
        exact ⟨(p.2, p.1), by simp [SolA2, Sol, Finset.mem_filter, Finset.mem_product,
          hp.1.1.1, hp.1.1.2, hp.1.2.symm, hp.2], rfl⟩
    have hA1_le : (SolA1.card : ℝ) ≤
        (s : ℝ) * (U.card : ℝ) * (P : ℝ) * Fmax * (M : ℝ) *
          Real.sqrt (auxMeanValue k s P Q R U) * Real.sqrt (smoothMeanValue k (s - 1) Q R) := by
      have hbi : SolA1 ⊆ Finset.univ.biUnion (fun i : Fin s =>
          Sol.filter (fun p => coprimePart (p.1.2 i) (psiDerivNat k p.1.1.1 p.1.1.2) ≤ M)) := by
        intro p hp
        simp only [SolA1, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and] at hp ⊢
        rcases hp.2 with ⟨i, hi⟩
        exact ⟨i, hp.1, hi⟩
      have hcard_bi : (SolA1.card : ℝ) ≤ ∑ i : Fin s,
          ((Sol.filter (fun p => coprimePart (p.1.2 i) (psiDerivNat k p.1.1.1 p.1.1.2) ≤ M)).card : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card hbi) Finset.card_biUnion_le
      refine le_trans hcard_bi ?_
      have hper_i : ∀ i : Fin s,
          ((Sol.filter (fun p => coprimePart (p.1.2 i) (psiDerivNat k p.1.1.1 p.1.1.2) ≤ M)).card : ℝ) ≤
          (U.card : ℝ) * (P : ℝ) * Fmax * (M : ℝ) *
            Real.sqrt (auxMeanValue k s P Q R U) * Real.sqrt (smoothMeanValue k (s - 1) Q R) := by
        intro i
        set Sol_i := Sol.filter (fun p => coprimePart (p.1.2 i) (psiDerivNat k p.1.1.1 p.1.1.2) ≤ M)
        set B_i := (U ×ˢ Finset.Icc 1 P).sigma (fun uz =>
          (smoothSet Q R).filter (fun x => coprimePart x (psiDerivNat k uz.1 uz.2) ≤ M))
        have hfib_i : Sol_i.card = ∑ b ∈ B_i,
            (Sol_i.filter (fun p => (⟨p.1.1, p.1.2 i⟩ : (List (ℕ × ℕ) × ℕ) × ℕ) = ⟨b.1, b.2⟩)).card := by
          have h1 := Finset.sum_fiberwise_of_maps_to
            (s := Sol_i) (t := B_i)
            (g := fun p => (⟨p.1.1, p.1.2 i⟩ : Sigma (fun _ : List (ℕ × ℕ) × ℕ => ℕ)))
            (f := fun _ => (1 : ℕ))
            (fun p hp => by
              simp only [Sol_i, Sol, S_all, S_Q, Finset.mem_filter, Finset.mem_product,
                B_i, Finset.mem_sigma, Fintype.mem_piFinset] at hp ⊢
              exact ⟨hp.1.1.1.1, hp.1.1.1.2 i, hp.2⟩)
          have h2 : ∑ b ∈ B_i, (Sol_i.filter (fun p => (⟨p.1.1, p.1.2 i⟩ : Sigma _) = b)).card =
              Sol_i.card := by
            simpa [Finset.sum_const, smul_eq_mul] using h1
          rw [← h2]
          refine Finset.sum_congr rfl fun b _ => ?_
          congr 1; ext p; simp [Sigma.ext_iff]
        have hper_b : ∀ b ∈ B_i,
            ((Sol_i.filter (fun p => (⟨p.1.1, p.1.2 i⟩ : (List (ℕ × ℕ) × ℕ) × ℕ) = ⟨b.1, b.2⟩)).card : ℝ) ≤
            Real.sqrt (auxMeanValue k s P Q R U) * Real.sqrt (smoothMeanValue k (s - 1) Q R) := by
          intro b _
          set S_rem := Fintype.piFinset (fun _ : {j : Fin s // j ≠ i} => smoothSet Q R)
          set C : ℤ := psiVal k b.1.1 b.1.2 + ((b.2) ^ k : ℤ)
          have hle_fib : (Sol_i.filter (fun p => (⟨p.1.1, p.1.2 i⟩ : (List (ℕ × ℕ) × ℕ) × ℕ) = ⟨b.1, b.2⟩)).card ≤
              ((S_rem ×ˢ S_all).filter (fun t =>
                C + (∑ j : {j : Fin s // j ≠ i}, ((t.1 j) ^ k : ℤ)) =
                psiVal k t.2.1.1 t.2.1.2 + (∑ j : Fin s, ((t.2.2 j) ^ k : ℤ)))).card := by
            refine Finset.card_le_card_of_injOn (fun p => (fun j : {j : Fin s // j ≠ i} => p.1.2 j.1, p.2)) ?_ ?_
            · intro p hp
              simp only [Finset.mem_coe, Finset.mem_filter, Prod.mk.injEq, Sol_i, Sol, S_all, S_Q,
                Finset.mem_product, Fintype.mem_piFinset, S_rem] at hp ⊢
              refine ⟨⟨fun j => hp.1.1.1.1.2 j.1, hp.1.1.1.2⟩, ?_⟩
              have heq_p := hp.1.1.2
              dsimp only [φ] at heq_p
              have hsplit : (∑ j : Fin s, ((p.1.2 j) ^ k : ℤ)) =
                  ((p.1.2 i) ^ k : ℤ) + ∑ j : {j : Fin s // j ≠ i}, ((p.1.2 j.1) ^ k : ℤ) := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
                congr 1
                refine Finset.sum_bij (fun j hj => ⟨j, (Finset.mem_erase.mp hj).1⟩) ?_ ?_ ?_ ?_
                · intro _ _; exact Finset.mem_univ _
                · intro _ _ _ _ h; exact congr_arg Subtype.val h
                · intro j _; exact ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩
                · intro _ _; rfl
              rw [hsplit] at heq_p
              have hb1 : p.1.1 = b.1 := hp.2.1
              have hb2 : p.1.2 i = b.2 := hp.2.2
              dsimp only [C]
              rw [← hb1, ← hb2]
              linarith
            · intro p₁ hp₁ p₂ hp₂ heq
              simp only [Finset.mem_coe, Finset.mem_filter, Prod.mk.injEq] at hp₁ hp₂ heq
              have h11 : p₁.1.1 = p₂.1.1 := hp₁.2.1.trans hp₂.2.1.symm
              have h12 : p₁.1.2 = p₂.1.2 := by
                funext j
                by_cases hj : j = i
                · subst hj; exact hp₁.2.2.trans hp₂.2.2.symm
                · exact congr_fun heq.1 ⟨j, hj⟩
              exact Prod.ext (Prod.ext h11 h12) heq.2
          exact le_trans (by exact_mod_cast hle_fib) (card_classA_fiber_le k s P Q R hs U i C)
        have hBi_card : (B_i.card : ℝ) ≤ (U.card : ℝ) * (P : ℝ) * Fmax * (M : ℝ) := by
          have h1 : (B_i.card : ℝ) = ∑ uz ∈ U ×ˢ Finset.Icc 1 P,
              (((smoothSet Q R).filter (fun x => coprimePart x (psiDerivNat k uz.1 uz.2) ≤ M)).card : ℝ) := by
            simp only [B_i, Finset.card_sigma, Nat.cast_sum]
          rw [h1]
          calc ∑ uz ∈ U ×ˢ Finset.Icc 1 P,
                (((smoothSet Q R).filter (fun x => coprimePart x (psiDerivNat k uz.1 uz.2) ≤ M)).card : ℝ)
              ≤ ∑ uz ∈ U ×ˢ Finset.Icc 1 P, (Fmax * (M : ℝ)) := by
                refine Finset.sum_le_sum fun uz huz => ?_
                rw [Finset.mem_product] at huz
                have hle : (((smoothSet Q R).filter (fun x => coprimePart x (psiDerivNat k uz.1 uz.2) ≤ M)).card : ℝ) ≤
                    ((qFriableSet Q (psiDerivNat k uz.1 uz.2)).card : ℝ) * (M : ℝ) := by
                  exact_mod_cast card_smooth_coprimePart_le Q R M (psiDerivNat k uz.1 uz.2)
                exact le_trans hle (mul_le_mul_of_nonneg_right (hFmax uz.1 huz.1 uz.2 huz.2) (Nat.cast_nonneg _))
            _ = ((U ×ˢ Finset.Icc 1 P).card : ℝ) * (Fmax * (M : ℝ)) := by
                simp [Finset.sum_const, nsmul_eq_mul]
            _ = (U.card : ℝ) * (P : ℝ) * Fmax * (M : ℝ) := by
                simp only [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_mul]
                ring
        calc (Sol_i.card : ℝ)
            = ∑ b ∈ B_i,
                ((Sol_i.filter (fun p => (⟨p.1.1, p.1.2 i⟩ : (List (ℕ × ℕ) × ℕ) × ℕ) = ⟨b.1, b.2⟩)).card : ℝ) := by
              exact_mod_cast hfib_i
          _ ≤ ∑ _b ∈ B_i,
                (Real.sqrt (auxMeanValue k s P Q R U) * Real.sqrt (smoothMeanValue k (s - 1) Q R)) :=
              Finset.sum_le_sum hper_b
          _ = (B_i.card : ℝ) *
                (Real.sqrt (auxMeanValue k s P Q R U) * Real.sqrt (smoothMeanValue k (s - 1) Q R)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((U.card : ℝ) * (P : ℝ) * Fmax * (M : ℝ)) *
                (Real.sqrt (auxMeanValue k s P Q R U) * Real.sqrt (smoothMeanValue k (s - 1) Q R)) :=
              mul_le_mul_of_nonneg_right hBi_card (by positivity)
          _ = (U.card : ℝ) * (P : ℝ) * Fmax * (M : ℝ) *
                Real.sqrt (auxMeanValue k s P Q R U) * Real.sqrt (smoothMeanValue k (s - 1) Q R) := by
              ring
      calc ∑ i : Fin s,
            ((Sol.filter (fun p => coprimePart (p.1.2 i) (psiDerivNat k p.1.1.1 p.1.1.2) ≤ M)).card : ℝ)
          ≤ ∑ _i : Fin s,
              ((U.card : ℝ) * (P : ℝ) * Fmax * (M : ℝ) *
                Real.sqrt (auxMeanValue k s P Q R U) * Real.sqrt (smoothMeanValue k (s - 1) Q R)) :=
            Finset.sum_le_sum (fun i _ => hper_i i)
        _ = (s : ℝ) * (U.card : ℝ) * (P : ℝ) * Fmax * (M : ℝ) *
              Real.sqrt (auxMeanValue k s P Q R U) * Real.sqrt (smoothMeanValue k (s - 1) Q R) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have hcastA : (SolA.card : ℝ) ≤ (SolA1.card : ℝ) + (SolA2.card : ℝ) := by exact_mod_cast hA_le
    rw [hA2_eq] at hcastA
    linarith
  have hSolB_bound : (SolB.card : ℝ) ≤
      ((M * R : ℕ) : ℝ) ^ (2 * s - 1) * (U.card : ℝ) * Nmax *
        (((M * R : ℕ) : ℝ) * (U.card : ℝ) * (P : ℝ) * smoothMeanValue k s (Q / M) R +
         2 * Real.sqrt (auxMeanValue k s P (Q / M) R (nextParamSet k P M R U)) *
             Real.sqrt (smoothMeanValue k s (Q / M) R)) := by
    set I_m := Fintype.piFinset (fun _ : Fin s => Finset.Ioc M (M * R))
    have hsum_ml : (SolB.card : ℝ) ≤ ((M * R : ℕ) : ℝ) ^ (2 * s - 1) *
        ∑ m ∈ Finset.Ioc M (M * R), ∫ α in (0 : ℝ)..1,
          ‖coprimeAuxExpSum k P U m α‖ ^ 2 *
            ‖smoothWeylSum k (Q / M) R (α * ((m : ℝ) ^ k))‖ ^ (2 * s) := by
      have hSolB_int : (SolB.card : ℝ) = ∫ α in (0 : ℝ)..1, ‖∑ t ∈ S_B, eAdd (α * (φ t : ℝ))‖ ^ 2 := by
        have h1 := integral_norm_sq_expSum S_B φ
        have heq : SolB = (S_B ×ˢ S_B).filter (fun p => φ p.1 = φ p.2) := by
          ext p
          simp only [SolB, Sol, S_B, Finset.mem_filter, Finset.mem_product]
          tauto
        rw [heq, h1]
      set d_of : ((List (ℕ × ℕ) × ℕ) × (Fin s → ℕ)) → (Fin s → ℕ) :=
        fun t i => smoothDivisor M (coprimePart (t.2 i) (psiDerivNat k t.1.1 t.1.2))
      have hd_mem : ∀ t ∈ S_B, d_of t ∈ I_m := by
        intro t ht
        simp only [S_B, S_all, S_Q, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset] at ht
        simp only [I_m, Fintype.mem_piFinset, Finset.mem_Ioc]
        intro i
        have hcp_sm : coprimePart (t.2 i) (psiDerivNat k t.1.1 t.1.2) ∈ smoothSet Q R :=
          coprimePart_mem_smoothSet (ht.1.2 i)
        have hcp_gt : M < coprimePart (t.2 i) (psiDerivNat k t.1.1 t.1.2) := ht.2 i
        have hcp_pos : 0 < coprimePart (t.2 i) (psiDerivNat k t.1.1 t.1.2) := by omega
        exact ⟨(smoothDivisor_spec hcp_pos hcp_gt).2.1, smoothDivisor_le_mul hcp_sm hM hcp_gt⟩
      have hpart : ∀ α : ℝ, (∑ t ∈ S_B, eAdd (α * (φ t : ℝ))) =
          ∑ d ∈ I_m, ∑ t ∈ S_B.filter (fun t => d_of t = d), eAdd (α * (φ t : ℝ)) := by
        intro α
        exact (Finset.sum_fiberwise_of_maps_to hd_mem _).symm
      have h1 : (SolB.card : ℝ) ≤ (I_m.card : ℝ) * ∑ d ∈ I_m,
          ∫ α in (0 : ℝ)..1, ‖coprimeAuxExpSum k P U (∏ i : Fin s, d i) α‖ ^ 2 *
            ∏ i : Fin s, ‖smoothWeylSum k (Q / M) R (α * ((d i : ℝ) ^ k))‖ ^ 2 := by
        rw [hSolB_int]
        have hcs_int : (∫ α in (0 : ℝ)..1, ‖∑ t ∈ S_B, eAdd (α * (φ t : ℝ))‖ ^ 2) ≤
            (I_m.card : ℝ) * ∑ d ∈ I_m,
              ∫ α in (0 : ℝ)..1, ‖∑ t ∈ S_B.filter (fun t => d_of t = d), eAdd (α * (φ t : ℝ))‖ ^ 2 := by
          have hmono : (∫ α in (0 : ℝ)..1, ‖∑ t ∈ S_B, eAdd (α * (φ t : ℝ))‖ ^ 2) ≤
              ∫ α in (0 : ℝ)..1, (I_m.card : ℝ) * ∑ d ∈ I_m,
                ‖∑ t ∈ S_B.filter (fun t => d_of t = d), eAdd (α * (φ t : ℝ))‖ ^ 2 := by
            refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ (fun α _ => ?_)
            · exact ((continuous_finset_sum_complex S_B _ (fun _ _ => continuous_eAdd_mul _)).norm.pow 2).intervalIntegrable _ _
            · exact (continuous_const.mul (continuous_finset_sum_real _ _ fun _ _ =>
                (continuous_finset_sum_complex _ _ (fun _ _ => continuous_eAdd_mul _)).norm.pow 2)).intervalIntegrable _ _
            · rw [hpart α]
              exact norm_sum_sq_le_card_mul_sum_norm_sq I_m _
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral_finset_sum_real I_m
              (fun d α => ‖∑ t ∈ S_B.filter (fun t => d_of t = d), eAdd (α * (φ t : ℝ))‖ ^ 2)
              (fun _ _ =>
                (continuous_finset_sum_complex _ _ (fun _ _ => continuous_eAdd_mul _)).norm.pow 2)] at hmono
          exact hmono
        refine le_trans hcs_int (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d hd => ?_) (Nat.cast_nonneg _))
        set S_d := S_B.filter (fun t => d_of t = d)
        set m_d := ∏ i : Fin s, d i
        set A_d := (U ×ˢ Finset.Icc 1 P).filter (fun p => Nat.Coprime m_d (psiDerivNat k p.1 p.2))
        set T_d := A_d ×ˢ S_q
        set φ_d : ((List (ℕ × ℕ) × ℕ) × (Fin s → ℕ)) → ℤ :=
          fun t => psiVal k t.1.1 t.1.2 + ∑ i : Fin s, (((d i * t.2 i) ^ k : ℕ) : ℤ)
        have hT_int : (∫ α in (0 : ℝ)..1, ‖coprimeAuxExpSum k P U m_d α‖ ^ 2 *
            ∏ i : Fin s, ‖smoothWeylSum k (Q / M) R (α * ((d i : ℝ) ^ k))‖ ^ 2) =
            ((((T_d ×ˢ T_d).filter (fun p => φ_d p.1 = φ_d p.2)).card) : ℝ) := by
          have hprod_d : ∀ α : ℝ,
              coprimeAuxExpSum k P U m_d α * (∏ i : Fin s, smoothWeylSum k (Q / M) R (α * ((d i : ℝ) ^ k))) =
              ∑ t ∈ T_d, eAdd (α * (φ_d t : ℝ)) := by
            intro α
            have hA : coprimeAuxExpSum k P U m_d α = ∑ p ∈ A_d, eAdd (α * (psiVal k p.1 p.2 : ℝ)) := by
              unfold coprimeAuxExpSum
              refine Finset.sum_congr ?_ (fun _ _ => rfl)
              ext p; simp [A_d]
            have hW : (∏ i : Fin s, smoothWeylSum k (Q / M) R (α * ((d i : ℝ) ^ k))) =
                ∑ w ∈ S_q, eAdd (α * ((∑ i : Fin s, ((d i * w i) ^ k : ℕ)) : ℝ)) := by
              simp only [smoothWeylSum]
              rw [Finset.prod_univ_sum]
              refine Finset.sum_congr rfl fun w _ => ?_
              have haux : ∀ (F : Finset (Fin s)),
                  (∏ i ∈ F, eAdd (α * ((d i : ℝ) ^ k) * ((w i ^ k : ℕ) : ℝ))) =
                  eAdd (α * ((∑ i ∈ F, ((d i * w i) ^ k : ℕ)) : ℝ)) := by
                intro F
                refine Finset.induction_on F ?_ ?_
                · simp [eAdd_zero]
                · intro a F ha ih
                  rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ← eAdd_add]
                  congr 1; push_cast; rw [mul_pow]; ring
              exact haux Finset.univ
            rw [hA, hW, Finset.sum_mul]
            simp_rw [Finset.mul_sum]
            rw [← Finset.sum_product']
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [← eAdd_add]; congr 1; dsimp only [φ_d]; push_cast
            rw [mul_add, Finset.mul_sum]
          have hnorm_d : ∀ α : ℝ,
              ‖coprimeAuxExpSum k P U m_d α‖ ^ 2 *
                ∏ i : Fin s, ‖smoothWeylSum k (Q / M) R (α * ((d i : ℝ) ^ k))‖ ^ 2 =
              ‖∑ t ∈ T_d, eAdd (α * (φ_d t : ℝ))‖ ^ 2 := by
            intro α
            rw [← hprod_d α, norm_mul, mul_pow, norm_prod, Finset.prod_pow]
          simp_rw [hnorm_d]
          exact integral_norm_sq_expSum T_d φ_d
        rw [integral_norm_sq_expSum S_d φ, hT_int]
        have hmap_S : ∀ t ∈ S_d,
            (t.1, fun i : Fin s => t.2 i / d i) ∈ T_d ∧
            (∀ i : Fin s, d i * (t.2 i / d i) = t.2 i) := by
          intro t ht
          simp only [S_d, S_B, S_all, S_Q, Finset.mem_filter, Finset.mem_product,
            Fintype.mem_piFinset] at ht
          have hd_eq : ∀ i, d i = smoothDivisor M (coprimePart (t.2 i) (psiDerivNat k t.1.1 t.1.2)) :=
            fun i => (congr_fun ht.2 i).symm
          have hd_dvd : ∀ i, d i ∣ t.2 i := by
            intro i
            have hcp_gt := ht.1.2 i
            have hcp_pos : 0 < coprimePart (t.2 i) (psiDerivNat k t.1.1 t.1.2) := by omega
            have h1 : d i ∣ coprimePart (t.2 i) (psiDerivNat k t.1.1 t.1.2) := by
              rw [hd_eq i]; exact (smoothDivisor_spec hcp_pos hcp_gt).1
            have ht0 : t.2 i ≠ 0 := by have := (mem_smoothSet.mp (ht.1.1.2 i)).1; omega
            have h2 : coprimePart (t.2 i) (psiDerivNat k t.1.1 t.1.2) ∣ t.2 i :=
              ⟨friablePart (t.2 i) (psiDerivNat k t.1.1 t.1.2), by
                rw [mul_comm]; exact (friablePart_mul_coprimePart ht0 _).symm⟩
            exact dvd_trans h1 h2
          have hcop : Nat.Coprime m_d (psiDerivNat k t.1.1 t.1.2) := by
            refine Nat.Coprime.prod_left (fun i _ => ?_)
            have hcp_gt := ht.1.2 i
            have hcp_pos : 0 < coprimePart (t.2 i) (psiDerivNat k t.1.1 t.1.2) := by omega
            have h1 : d i ∣ coprimePart (t.2 i) (psiDerivNat k t.1.1 t.1.2) := by
              rw [hd_eq i]; exact (smoothDivisor_spec hcp_pos hcp_gt).1
            exact (coprime_coprimePart (t.2 i) (psiDerivNat k t.1.1 t.1.2)).coprime_dvd_left h1
          have hw_mem : (fun i : Fin s => t.2 i / d i) ∈ S_q := by
            simp only [S_q, Fintype.mem_piFinset]
            intro i
            have hdi_gt : M < d i := (Finset.mem_Ioc.mp ((Fintype.mem_piFinset.mp hd) i)).1
            have hdi_pos : 0 < d i := by omega
            have hmem_sm := ht.1.1.2 i
            have hmul : d i * (t.2 i / d i) = t.2 i := Nat.mul_div_cancel' (hd_dvd i)
            have hw1 : 1 ≤ t.2 i / d i := by
              have ht1 : 1 ≤ t.2 i := (mem_smoothSet.mp hmem_sm).1
              have hne : t.2 i / d i ≠ 0 := fun hz => by rw [hz, mul_zero] at hmul; omega
              exact Nat.pos_of_ne_zero hne
            have hw_le : t.2 i / d i ≤ Q / M := by
              have htQ : t.2 i ≤ Q := (mem_smoothSet.mp hmem_sm).2.1
              have hM_mul : M * (t.2 i / d i) ≤ Q := by
                calc M * (t.2 i / d i) ≤ d i * (t.2 i / d i) := Nat.mul_le_mul_right _ (le_of_lt hdi_gt)
                  _ = t.2 i := hmul
                  _ ≤ Q := htQ
              exact (Nat.le_div_iff_mul_le (by omega : 0 < M)).mpr (by rw [mul_comm]; exact hM_mul)
            have hw_dvd : t.2 i / d i ∣ t.2 i := ⟨d i, by rw [mul_comm]; exact hmul.symm⟩
            have hsm_Q := dvd_mem_smoothSet hmem_sm hw_dvd hw1
            rw [mem_smoothSet] at hsm_Q ⊢
            exact ⟨hw1, hw_le, hsm_Q.2.2⟩
          exact ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ht.1.1.1, hcop⟩, hw_mem⟩,
            fun i => Nat.mul_div_cancel' (hd_dvd i)⟩
        have hcard_le : ((S_d ×ˢ S_d).filter (fun p => φ p.1 = φ p.2)).card ≤
            ((T_d ×ˢ T_d).filter (fun p => φ_d p.1 = φ_d p.2)).card := by
          refine Finset.card_le_card_of_injOn
            (fun p => ((p.1.1, fun i => p.1.2 i / d i), (p.2.1, fun i => p.2.2 i / d i))) ?_ ?_
          · intro p hp
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp ⊢
            have hm1 := hmap_S p.1 hp.1.1
            have hm2 := hmap_S p.2 hp.1.2
            refine ⟨⟨hm1.1, hm2.1⟩, ?_⟩
            dsimp only [φ_d]
            simp_rw [hm1.2, hm2.2]
            exact hp.2
          · intro p₁ hp₁ p₂ hp₂ heq
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
            simp only [Prod.mk.injEq] at heq
            have hm1₁ := (hmap_S p₁.1 hp₁.1.1).2
            have hm2₁ := (hmap_S p₁.2 hp₁.1.2).2
            have hm1₂ := (hmap_S p₂.1 hp₂.1.1).2
            have hm2₂ := (hmap_S p₂.2 hp₂.1.2).2
            have h12 : p₁.1.2 = p₂.1.2 := by
              funext i
              rw [← hm1₁ i, ← hm1₂ i, congr_fun heq.1.2 i]
            have h22 : p₁.2.2 = p₂.2.2 := by
              funext i
              rw [← hm2₁ i, ← hm2₂ i, congr_fun heq.2.2 i]
            exact Prod.ext (Prod.ext heq.1.1 h12) (Prod.ext heq.2.1 h22)
        exact_mod_cast hcard_le
      have h3 : (∑ d ∈ I_m, ∫ α in (0 : ℝ)..1,
            ‖coprimeAuxExpSum k P U (∏ i : Fin s, d i) α‖ ^ 2 *
              ∏ i : Fin s, ‖smoothWeylSum k (Q / M) R (α * ((d i : ℝ) ^ k))‖ ^ 2) ≤
          ((Finset.Ioc M (M * R)).card : ℝ) ^ (s - 1) *
            ∑ d ∈ Finset.Ioc M (M * R), ∫ α in (0 : ℝ)..1,
              ‖coprimeAuxExpSum k P U d α‖ ^ 2 *
                ‖smoothWeylSum k (Q / M) R (α * ((d : ℝ) ^ k))‖ ^ (2 * s) := by
        set G : ℕ → ℝ := fun m => ∫ α in (0 : ℝ)..1,
          ‖coprimeAuxExpSum k P U m α‖ ^ 2 *
            ‖smoothWeylSum k (Q / M) R (α * ((m : ℝ) ^ k))‖ ^ (2 * s)
        have hper_d : ∀ d ∈ I_m,
            (∫ α in (0 : ℝ)..1, ‖coprimeAuxExpSum k P U (∏ i : Fin s, d i) α‖ ^ 2 *
              ∏ i : Fin s, ‖smoothWeylSum k (Q / M) R (α * ((d i : ℝ) ^ k))‖ ^ 2) ≤
            (1 / (s : ℝ)) * ∑ i : Fin s, G (d i) := by
          intro d _
          have hpw : ∀ α : ℝ,
              ‖coprimeAuxExpSum k P U (∏ i : Fin s, d i) α‖ ^ 2 *
                ∏ i : Fin s, ‖smoothWeylSum k (Q / M) R (α * ((d i : ℝ) ^ k))‖ ^ 2 ≤
              (1 / (s : ℝ)) * ∑ i : Fin s,
                ‖coprimeAuxExpSum k P U (∏ j : Fin s, d j) α‖ ^ 2 *
                  ‖smoothWeylSum k (Q / M) R (α * ((d i : ℝ) ^ k))‖ ^ (2 * s) := by
            intro α
            have ham := prod_le_div_sum_pow hs
              (fun i : Fin s => ‖smoothWeylSum k (Q / M) R (α * ((d i : ℝ) ^ k))‖ ^ 2)
              (fun _ => by positivity)
            have hpow : ∀ i : Fin s,
                (‖smoothWeylSum k (Q / M) R (α * ((d i : ℝ) ^ k))‖ ^ 2) ^ s =
                ‖smoothWeylSum k (Q / M) R (α * ((d i : ℝ) ^ k))‖ ^ (2 * s) :=
              fun i => by rw [← pow_mul]
            simp_rw [hpow] at ham
            calc ‖coprimeAuxExpSum k P U (∏ i : Fin s, d i) α‖ ^ 2 *
                  ∏ i : Fin s, ‖smoothWeylSum k (Q / M) R (α * ((d i : ℝ) ^ k))‖ ^ 2
                ≤ ‖coprimeAuxExpSum k P U (∏ i : Fin s, d i) α‖ ^ 2 *
                    ((1 / (s : ℝ)) * ∑ i : Fin s, ‖smoothWeylSum k (Q / M) R (α * ((d i : ℝ) ^ k))‖ ^ (2 * s)) :=
                  mul_le_mul_of_nonneg_left ham (by positivity)
              _ = (1 / (s : ℝ)) * ∑ i : Fin s,
                    ‖coprimeAuxExpSum k P U (∏ j : Fin s, d j) α‖ ^ 2 *
                      ‖smoothWeylSum k (Q / M) R (α * ((d i : ℝ) ^ k))‖ ^ (2 * s) := by
                  rw [← Finset.mul_sum]; ring
          have hmono : (∫ α in (0 : ℝ)..1, ‖coprimeAuxExpSum k P U (∏ i : Fin s, d i) α‖ ^ 2 *
                ∏ i : Fin s, ‖smoothWeylSum k (Q / M) R (α * ((d i : ℝ) ^ k))‖ ^ 2) ≤
              (1 / (s : ℝ)) * ∑ i : Fin s, ∫ α in (0 : ℝ)..1,
                ‖coprimeAuxExpSum k P U (∏ j : Fin s, d j) α‖ ^ 2 *
                  ‖smoothWeylSum k (Q / M) R (α * ((d i : ℝ) ^ k))‖ ^ (2 * s) := by
            have hint1 : IntervalIntegrable (fun α => ‖coprimeAuxExpSum k P U (∏ i : Fin s, d i) α‖ ^ 2 *
                ∏ i : Fin s, ‖smoothWeylSum k (Q / M) R (α * ((d i : ℝ) ^ k))‖ ^ 2) MeasureTheory.volume 0 1 :=
              (((continuous_coprimeAuxExpSum k P U _).norm.pow 2).mul
                (continuous_finset_prod_real _ _ fun i _ =>
                  ((continuous_smoothWeylSum k (Q / M) R).comp
                    (continuous_id.mul continuous_const)).norm.pow 2)).intervalIntegrable _ _
            have hcont2 : ∀ i : Fin s, Continuous (fun α =>
                ‖coprimeAuxExpSum k P U (∏ j : Fin s, d j) α‖ ^ 2 *
                  ‖smoothWeylSum k (Q / M) R (α * ((d i : ℝ) ^ k))‖ ^ (2 * s)) :=
              fun i => ((continuous_coprimeAuxExpSum k P U _).norm.pow 2).mul
                (((continuous_smoothWeylSum k (Q / M) R).comp
                  (continuous_id.mul continuous_const)).norm.pow (2 * s))
            have hcont_rhs : Continuous (fun α => (1 / (s : ℝ)) * ∑ i : Fin s,
                ‖coprimeAuxExpSum k P U (∏ j : Fin s, d j) α‖ ^ 2 *
                  ‖smoothWeylSum k (Q / M) R (α * ((d i : ℝ) ^ k))‖ ^ (2 * s)) :=
              continuous_const.mul (continuous_finset_sum_real Finset.univ _ fun i _ => hcont2 i)
            have hle := intervalIntegral.integral_mono_on zero_le_one hint1
              (hcont_rhs.intervalIntegrable _ _)
              (fun α _ => hpw α)
            rw [intervalIntegral.integral_const_mul,
              intervalIntegral_finset_sum_real Finset.univ _ (fun i _ => hcont2 i)] at hle
            exact hle
          refine le_trans hmono (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity))
          exact integral_coprimeAuxExpSum_mono_dvd k s P (Q / M) R (∏ j : Fin s, d j) (d i) U
            (Finset.dvd_prod_of_mem d (Finset.mem_univ i))
        have hsum_i : ∀ i : Fin s,
            (∑ d ∈ I_m, G (d i)) =
            ((Finset.Ioc M (M * R)).card : ℝ) ^ (s - 1) * ∑ m ∈ Finset.Ioc M (M * R), G m := by
          intro i
          have hfib : (∑ d ∈ I_m, G (d i)) =
              ∑ m ∈ Finset.Ioc M (M * R), ∑ d ∈ I_m.filter (fun d => d i = m), G (d i) := by
            exact (Finset.sum_fiberwise_of_maps_to (fun d hd => (Fintype.mem_piFinset.mp hd) i) _).symm
          rw [hfib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hcongr : (∑ d ∈ I_m.filter (fun d => d i = m), G (d i)) =
              ((I_m.filter (fun d => d i = m)).card : ℝ) * G m := by
            rw [Finset.sum_congr rfl (fun d hd => by rw [(Finset.mem_filter.mp hd).2])]
            simp [Finset.sum_const, nsmul_eq_mul]
          rw [hcongr]
          congr 1
          have hcard_fib : (I_m.filter (fun d => d i = m)).card =
              (Finset.Ioc M (M * R)).card ^ (s - 1) := by
            set S_rest := Fintype.piFinset (fun _ : {j : Fin s // j ≠ i} => Finset.Ioc M (M * R))
            have hbij : (I_m.filter (fun d => d i = m)).card = S_rest.card := by
              refine Finset.card_bij (fun d _ => fun j : {j : Fin s // j ≠ i} => d j.1) ?_ ?_ ?_
              · intro d hd
                simp only [Finset.mem_filter, I_m, Fintype.mem_piFinset, S_rest] at hd ⊢
                intro j; exact hd.1 j.1
              · intro d₁ hd₁ d₂ hd₂ heq
                simp only [Finset.mem_filter] at hd₁ hd₂
                funext j
                by_cases hj : j = i
                · subst hj; exact hd₁.2.trans hd₂.2.symm
                · exact congr_fun heq ⟨j, hj⟩
              · intro f hf
                simp only [S_rest, Fintype.mem_piFinset] at hf
                refine ⟨fun j => if h : j = i then m else f ⟨j, h⟩, ?_, ?_⟩
                · simp only [Finset.mem_filter, I_m, Fintype.mem_piFinset]
                  refine ⟨fun j => ?_, by simp⟩
                  by_cases hj : j = i
                  · simp [hj, hm]
                  · simp [hj, hf ⟨j, hj⟩]
                · funext j; simp [j.2]
            rw [hbij]
            simp [S_rest, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
              Fintype.card_subtype_compl, Fintype.card_fin]
          exact_mod_cast hcard_fib
        calc ∑ d ∈ I_m, _
            ≤ ∑ d ∈ I_m, ((1 / (s : ℝ)) * ∑ i : Fin s, G (d i)) := Finset.sum_le_sum hper_d
          _ = (1 / (s : ℝ)) * ∑ i : Fin s, ∑ d ∈ I_m, G (d i) := by
              rw [← Finset.mul_sum, Finset.sum_comm]
          _ = (1 / (s : ℝ)) * ∑ _i : Fin s,
                (((Finset.Ioc M (M * R)).card : ℝ) ^ (s - 1) * ∑ m ∈ Finset.Ioc M (M * R), G m) := by
              congr 1; exact Finset.sum_congr rfl fun i _ => hsum_i i
          _ = ((Finset.Ioc M (M * R)).card : ℝ) ^ (s - 1) * ∑ m ∈ Finset.Ioc M (M * R), G m := by
              have hs_ne : (s : ℝ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [hs_ne]
      have hpow_le : (I_m.card : ℝ) * ((Finset.Ioc M (M * R)).card : ℝ) ^ (s - 1) ≤
          ((M * R : ℕ) : ℝ) ^ (2 * s - 1) := by
        have hI : I_m.card = (Finset.Ioc M (M * R)).card ^ s := by
          simp [I_m, Fintype.card_piFinset, Finset.prod_const, Fintype.card_fin]
        have hIoc : (Finset.Ioc M (M * R)).card ≤ M * R := by simp
        have hnat : I_m.card * (Finset.Ioc M (M * R)).card ^ (s - 1) ≤ (M * R) ^ (2 * s - 1) := by
          rw [hI, ← pow_add, show s + (s - 1) = 2 * s - 1 by omega]
          exact Nat.pow_le_pow_left hIoc _
        exact_mod_cast hnat
      have hG_nn : 0 ≤ ∑ d ∈ Finset.Ioc M (M * R), ∫ α in (0 : ℝ)..1,
          ‖coprimeAuxExpSum k P U d α‖ ^ 2 *
            ‖smoothWeylSum k (Q / M) R (α * ((d : ℝ) ^ k))‖ ^ (2 * s) :=
        Finset.sum_nonneg (fun _ _ => intervalIntegral.integral_nonneg zero_le_one (fun _ _ => by positivity))
      calc (SolB.card : ℝ)
          ≤ (I_m.card : ℝ) * (((Finset.Ioc M (M * R)).card : ℝ) ^ (s - 1) *
              ∑ d ∈ Finset.Ioc M (M * R), ∫ α in (0 : ℝ)..1,
                ‖coprimeAuxExpSum k P U d α‖ ^ 2 *
                  ‖smoothWeylSum k (Q / M) R (α * ((d : ℝ) ^ k))‖ ^ (2 * s)) :=
            le_trans h1 (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))
        _ = ((I_m.card : ℝ) * ((Finset.Ioc M (M * R)).card : ℝ) ^ (s - 1)) * _ := by ring
        _ ≤ ((M * R : ℕ) : ℝ) ^ (2 * s - 1) * _ := mul_le_mul_of_nonneg_right hpow_le hG_nn
    set OffSum : ℝ :=
      ∑ m ∈ Finset.Ioc M (M * R), ∑ u ∈ U,
        ((((Finset.Icc 1 (P / m ^ k) ×ˢ Finset.Icc 1 P) ×ˢ
            (S_q ×ˢ S_q)).filter
          (fun t =>
            psiVal k ((t.1.1, m) :: u) t.1.2 +
              (∑ i : Fin s, ((t.2.1 i) ^ k : ℤ)) =
            (∑ i : Fin s, ((t.2.2 i) ^ k : ℤ)))).card : ℝ)
    have hsum_m_bound :
        (∑ m ∈ Finset.Ioc M (M * R),
          ∫ α in (0 : ℝ)..1,
            ‖coprimeAuxExpSum k P U m α‖ ^ 2 *
              ‖smoothWeylSum k (Q / M) R (α * ((m : ℝ) ^ k))‖ ^ (2 * s)) ≤
        (U.card : ℝ) * Nmax *
          (((M * R : ℕ) : ℝ) * (U.card : ℝ) * (P : ℝ) * smoothMeanValue k s (Q / M) R +
           2 * OffSum) := by
      have hper_m : ∀ m ∈ Finset.Ioc M (M * R),
          (∫ α in (0 : ℝ)..1,
            ‖coprimeAuxExpSum k P U m α‖ ^ 2 *
              ‖smoothWeylSum k (Q / M) R (α * ((m : ℝ) ^ k))‖ ^ (2 * s)) ≤
          (U.card : ℝ) * Nmax *
            ((U.card : ℝ) * (P : ℝ) * smoothMeanValue k s (Q / M) R +
             2 * ∑ u ∈ U,
              ((((Finset.Icc 1 (P / m ^ k) ×ˢ Finset.Icc 1 P) ×ˢ
                  (S_q ×ˢ S_q)).filter
                (fun t =>
                  psiVal k ((t.1.1, m) :: u) t.1.2 +
                    (∑ i : Fin s, ((t.2.1 i) ^ k : ℤ)) =
                  (∑ i : Fin s, ((t.2.2 i) ^ k : ℤ)))).card : ℝ)) := by
        intro m hm
        have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
        have hcs_u : ∀ α : ℝ,
            ‖coprimeAuxExpSum k P U m α‖ ^ 2 ≤
            (U.card : ℝ) * ∑ u ∈ U,
              ‖∑ z ∈ (Finset.Icc 1 P).filter (fun z => Nat.Coprime m (psiDerivNat k u z)),
                eAdd (α * (psiVal k u z : ℝ))‖ ^ 2 := by
          intro α
          have hrew : coprimeAuxExpSum k P U m α =
              ∑ u ∈ U, ∑ z ∈ (Finset.Icc 1 P).filter (fun z => Nat.Coprime m (psiDerivNat k u z)),
                eAdd (α * (psiVal k u z : ℝ)) := by
            unfold coprimeAuxExpSum
            rw [Finset.sum_filter, Finset.sum_product]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun z _ => ?_
            split_ifs <;> rfl
          rw [hrew]
          exact norm_sum_sq_le_card_mul_sum_norm_sq U _
        have hint_u : (∫ α in (0 : ℝ)..1,
            ‖coprimeAuxExpSum k P U m α‖ ^ 2 *
              ‖smoothWeylSum k (Q / M) R (α * ((m : ℝ) ^ k))‖ ^ (2 * s)) ≤
            (U.card : ℝ) * ∑ u ∈ U, ∫ α in (0 : ℝ)..1,
              ‖∑ z ∈ (Finset.Icc 1 P).filter (fun z => Nat.Coprime m (psiDerivNat k u z)),
                eAdd (α * (psiVal k u z : ℝ))‖ ^ 2 *
              ‖smoothWeylSum k (Q / M) R (α * ((m : ℝ) ^ k))‖ ^ (2 * s) := by
          have hcont_u : ∀ u ∈ U, Continuous (fun α =>
              ‖∑ z ∈ (Finset.Icc 1 P).filter (fun z => Nat.Coprime m (psiDerivNat k u z)),
                eAdd (α * (psiVal k u z : ℝ))‖ ^ 2 *
              ‖smoothWeylSum k (Q / M) R (α * ((m : ℝ) ^ k))‖ ^ (2 * s)) := by
            intro u _
            exact ((continuous_finset_sum_complex _ _ fun _ _ => continuous_eAdd_mul _).norm.pow 2).mul
              (((continuous_smoothWeylSum k (Q / M) R).comp
                (continuous_id.mul continuous_const)).norm.pow (2 * s))
          have hmono : (∫ α in (0 : ℝ)..1,
              ‖coprimeAuxExpSum k P U m α‖ ^ 2 *
                ‖smoothWeylSum k (Q / M) R (α * ((m : ℝ) ^ k))‖ ^ (2 * s)) ≤
              ∫ α in (0 : ℝ)..1,
                (U.card : ℝ) * ∑ u ∈ U,
                  ‖∑ z ∈ (Finset.Icc 1 P).filter (fun z => Nat.Coprime m (psiDerivNat k u z)),
                    eAdd (α * (psiVal k u z : ℝ))‖ ^ 2 *
                  ‖smoothWeylSum k (Q / M) R (α * ((m : ℝ) ^ k))‖ ^ (2 * s) := by
            refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ (fun α _ => ?_)
            · exact (((continuous_coprimeAuxExpSum k P U m).norm.pow 2).mul
                (((continuous_smoothWeylSum k (Q / M) R).comp
                  (continuous_id.mul continuous_const)).norm.pow (2 * s))).intervalIntegrable _ _
            · exact (continuous_const.mul (continuous_finset_sum_real U _ hcont_u)).intervalIntegrable _ _
            · rw [← Finset.sum_mul, ← mul_assoc]
              exact mul_le_mul_of_nonneg_right (hcs_u α) (by positivity)
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral_finset_sum_real U _ hcont_u] at hmono
          exact hmono
        refine le_trans hint_u ?_
        have hsum_u : (∑ u ∈ U, ∫ α in (0 : ℝ)..1,
            ‖∑ z ∈ (Finset.Icc 1 P).filter (fun z => Nat.Coprime m (psiDerivNat k u z)),
              eAdd (α * (psiVal k u z : ℝ))‖ ^ 2 *
            ‖smoothWeylSum k (Q / M) R (α * ((m : ℝ) ^ k))‖ ^ (2 * s)) ≤
            Nmax * ((U.card : ℝ) * (P : ℝ) * smoothMeanValue k s (Q / M) R +
             2 * ∑ u ∈ U,
              ((((Finset.Icc 1 (P / m ^ k) ×ˢ Finset.Icc 1 P) ×ˢ
                  (S_q ×ˢ S_q)).filter
                (fun t =>
                  psiVal k ((t.1.1, m) :: u) t.1.2 +
                    (∑ i : Fin s, ((t.2.1 i) ^ k : ℤ)) =
                  (∑ i : Fin s, ((t.2.2 i) ^ k : ℤ)))).card : ℝ)) := by
          have hstep1 : (∑ u ∈ U, ∫ α in (0 : ℝ)..1,
              ‖∑ z ∈ (Finset.Icc 1 P).filter (fun z => Nat.Coprime m (psiDerivNat k u z)),
                eAdd (α * (psiVal k u z : ℝ))‖ ^ 2 *
              ‖smoothWeylSum k (Q / M) R (α * ((m : ℝ) ^ k))‖ ^ (2 * s)) ≤
              ∑ u ∈ U, ((k ^ m.primeFactors.card : ℕ) : ℝ) *
                ((P : ℝ) * smoothMeanValue k s (Q / M) R +
                 2 * ((((Finset.Icc 1 (P / m ^ k) ×ˢ Finset.Icc 1 P) ×ˢ
                      (S_q ×ˢ S_q)).filter
                    (fun t =>
                      psiVal k ((t.1.1, m) :: u) t.1.2 +
                        (∑ i : Fin s, ((t.2.1 i) ^ k : ℤ)) =
                      (∑ i : Fin s, ((t.2.2 i) ^ k : ℤ)))).card : ℝ)) :=
            Finset.sum_le_sum fun u hu =>
              fixed_mu_congruence_bound k s P (Q / M) R m (by omega) hm1 u (hlen u hu) (hu_pos u hu)
          refine le_trans hstep1 ?_
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            ← Finset.mul_sum]
          have hrew_rhs : (U.card : ℝ) * ((P : ℝ) * smoothMeanValue k s (Q / M) R) =
              (U.card : ℝ) * (P : ℝ) * smoothMeanValue k s (Q / M) R := by ring
          rw [hrew_rhs]
          refine mul_le_mul_of_nonneg_right (hNmax m hm) ?_
          have hsm_nn := smoothMeanValue_nonneg k s (Q / M) R
          have hnn : 0 ≤ ∑ u ∈ U,
              ((((Finset.Icc 1 (P / m ^ k) ×ˢ Finset.Icc 1 P) ×ˢ (S_q ×ˢ S_q)).filter (fun t =>
                psiVal k ((t.1.1, m) :: u) t.1.2 +
                  (∑ i : Fin s, ((t.2.1 i) ^ k : ℤ)) =
                (∑ i : Fin s, ((t.2.2 i) ^ k : ℤ)))).card : ℝ) :=
            Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
          exact add_nonneg
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hsm_nn)
            (mul_nonneg (by norm_num) hnn)
        calc (U.card : ℝ) * (∑ u ∈ U, _)
            ≤ (U.card : ℝ) * (Nmax * _) := mul_le_mul_of_nonneg_left hsum_u (Nat.cast_nonneg _)
          _ = (U.card : ℝ) * Nmax * _ := by ring
      calc (∑ m ∈ Finset.Ioc M (M * R), _)
          ≤ ∑ m ∈ Finset.Ioc M (M * R), (U.card : ℝ) * Nmax *
              ((U.card : ℝ) * (P : ℝ) * smoothMeanValue k s (Q / M) R +
               2 * ∑ u ∈ U, _) := Finset.sum_le_sum hper_m
        _ = (U.card : ℝ) * Nmax *
              (((Finset.Ioc M (M * R)).card : ℝ) * (U.card : ℝ) * (P : ℝ) * smoothMeanValue k s (Q / M) R +
               2 * OffSum) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
              ← Finset.mul_sum]
            dsimp only [OffSum]; ring
        _ ≤ (U.card : ℝ) * Nmax *
              (((M * R : ℕ) : ℝ) * (U.card : ℝ) * (P : ℝ) * smoothMeanValue k s (Q / M) R +
               2 * OffSum) := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Nat.cast_nonneg _) hNmax0)
            have hIoc_le : ((Finset.Ioc M (M * R)).card : ℝ) ≤ ((M * R : ℕ) : ℝ) := by
              have : (Finset.Ioc M (M * R)).card ≤ M * R := by simp
              exact_mod_cast this
            have hnn := smoothMeanValue_nonneg k s (Q / M) R
            have hmul : ((Finset.Ioc M (M * R)).card : ℝ) * (U.card : ℝ) * (P : ℝ) * smoothMeanValue k s (Q / M) R ≤
                ((M * R : ℕ) : ℝ) * (U.card : ℝ) * (P : ℝ) * smoothMeanValue k s (Q / M) R :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hIoc_le (Nat.cast_nonneg _))
                  (Nat.cast_nonneg _)) hnn
            linarith
    have hOff_bound : OffSum ≤
        Real.sqrt (auxMeanValue k s P (Q / M) R (nextParamSet k P M R U)) *
        Real.sqrt (smoothMeanValue k s (Q / M) R) := by
      set U_next := nextParamSet k P M R U
      set NextSol :=
        (((U_next ×ˢ Finset.Icc 1 P) ×ˢ S_q) ×ˢ S_q).filter (fun t =>
          psiVal k t.1.1.1 t.1.1.2 +
            (∑ i : Fin s, ((t.1.2 i) ^ k : ℤ)) =
          (∑ i : Fin s, ((t.2 i) ^ k : ℤ)))
      have hOff_le_card : OffSum ≤ (NextSol.card : ℝ) := by
        let BigOff := (Finset.Ioc M (M * R) ×ˢ U).sigma (fun mu =>
          ((Finset.Icc 1 (P / mu.1 ^ k) ×ˢ Finset.Icc 1 P) ×ˢ (S_q ×ˢ S_q)).filter (fun t =>
            psiVal k ((t.1.1, mu.1) :: mu.2) t.1.2 +
              (∑ i : Fin s, ((t.2.1 i) ^ k : ℤ)) =
            (∑ i : Fin s, ((t.2.2 i) ^ k : ℤ))))
        have hBigOff : (BigOff.card : ℝ) = OffSum := by
          have : BigOff.card = ∑ m ∈ Finset.Ioc M (M * R), ∑ u ∈ U,
              (((Finset.Icc 1 (P / m ^ k) ×ˢ Finset.Icc 1 P) ×ˢ (S_q ×ˢ S_q)).filter (fun t =>
                psiVal k ((t.1.1, m) :: u) t.1.2 +
                  (∑ i : Fin s, ((t.2.1 i) ^ k : ℤ)) =
                (∑ i : Fin s, ((t.2.2 i) ^ k : ℤ)))).card := by
            simp only [BigOff, Finset.card_sigma]
            rw [Finset.sum_product]
          dsimp only [OffSum]
          exact_mod_cast this
        rw [← hBigOff]
        have hnat : BigOff.card ≤ NextSol.card := by
          refine Finset.card_le_card_of_injOn (fun p =>
            ((((p.2.1.1, p.1.1) :: p.1.2, p.2.1.2), p.2.2.1), p.2.2.2)) ?_ ?_
          · intro p hp
            simp only [Finset.mem_coe, BigOff, Finset.mem_sigma, Finset.mem_filter,
              Finset.mem_product, Finset.mem_Icc] at hp
            simp only [Finset.mem_coe, NextSol, Finset.mem_filter, Finset.mem_product,
              Finset.mem_Icc]
            have hm_gt : M < p.1.1 := (Finset.mem_Ioc.mp hp.1.1).1
            have hdiv_le : P / p.1.1 ^ k ≤ P / M ^ k :=
              Nat.div_le_div_left (Nat.pow_le_pow_left (le_of_lt hm_gt) k) (pow_pos (by omega) k)
            have hu_next : (p.2.1.1, p.1.1) :: p.1.2 ∈ U_next := by
              simp only [U_next, nextParamSet, Finset.mem_image, Finset.mem_product,
                Finset.mem_Icc]
              exact ⟨((p.2.1.1, p.1.1), p.1.2),
                ⟨⟨⟨hp.2.1.1.1.1, le_trans hp.2.1.1.1.2 hdiv_le⟩, hp.1.1⟩, hp.1.2⟩, rfl⟩
            exact ⟨⟨⟨⟨hu_next, hp.2.1.1.2⟩, hp.2.1.2.1⟩, hp.2.1.2.2⟩, hp.2.2⟩
          · intro p₁ _ p₂ _ heq
            simp only [Prod.mk.injEq, List.cons.injEq] at heq
            have h11 : p₁.1.1 = p₂.1.1 := heq.1.1.1.1.2
            have h12 : p₁.1.2 = p₂.1.2 := heq.1.1.1.2
            have hfst : p₁.1 = p₂.1 := Prod.ext h11 h12
            have hsnd : p₁.2 = p₂.2 :=
              Prod.ext (Prod.ext heq.1.1.1.1.1 heq.1.1.2) (Prod.ext heq.1.2 heq.2)
            exact Sigma.ext hfst (heq_of_eq hsnd)
        exact_mod_cast hnat
      set A_next := (U_next ×ˢ Finset.Icc 1 P) ×ˢ S_q
      set φ_next : ((List (ℕ × ℕ) × ℕ) × (Fin s → ℕ)) → ℤ :=
        fun t => psiVal k t.1.1 t.1.2 + ∑ i : Fin s, ((t.2 i) ^ k : ℤ)
      set ψ_next : (Fin s → ℕ) → ℤ := fun y => ∑ i : Fin s, ((y i) ^ k : ℤ)
      have hNext_int : (NextSol.card : ℝ) =
          (∫ α in (0 : ℝ)..1,
            (∑ t ∈ A_next, eAdd (α * (φ_next t : ℝ))) *
            starRingEnd ℂ (∑ y ∈ S_q, eAdd (α * (ψ_next y : ℝ)))).re := by
        have h := integral_mul_conj_expSum A_next S_q φ_next ψ_next
        have hre := congr_arg Complex.re h
        simpa [NextSol] using hre.symm
      have hsum_A : ∀ α : ℝ, (∑ t ∈ A_next, eAdd (α * (φ_next t : ℝ))) =
          auxExpSum k P U_next α * (smoothWeylSum k (Q / M) R α) ^ s := by
        intro α
        rw [auxExpSum, smoothWeylSum_pow, Finset.sum_mul]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [← Finset.sum_product', ← Finset.sum_product']
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← eAdd_add]; congr 1; dsimp only [φ_next]; push_cast; ring
      have hsum_B : ∀ α : ℝ, (∑ y ∈ S_q, eAdd (α * (ψ_next y : ℝ))) =
          (smoothWeylSum k (Q / M) R α) ^ s := by
        intro α
        rw [smoothWeylSum_pow]
        refine Finset.sum_congr rfl fun y _ => ?_
        congr 1; dsimp only [ψ_next]; push_cast; rfl
      have hNext_le : (NextSol.card : ℝ) ≤
          ∫ α in (0 : ℝ)..1,
            (‖auxExpSum k P U_next α‖ * ‖smoothWeylSum k (Q / M) R α‖ ^ s) *
            (‖smoothWeylSum k (Q / M) R α‖ ^ s) := by
        rw [hNext_int]
        refine le_trans (Complex.re_le_norm _)
          (le_trans (intervalIntegral.norm_integral_le_integral_norm zero_le_one) (le_of_eq ?_))
        refine intervalIntegral.integral_congr (fun α _ => ?_)
        rw [norm_mul, RCLike.norm_conj, hsum_A α, hsum_B α, norm_mul, norm_pow]
      have hcs := integral_mul_le_sqrt_mul_sqrt
        (f := fun α => ‖auxExpSum k P U_next α‖ * ‖smoothWeylSum k (Q / M) R α‖ ^ s)
        (g := fun α => ‖smoothWeylSum k (Q / M) R α‖ ^ s)
        (((continuous_auxExpSum k P U_next).norm).mul ((continuous_smoothWeylSum k (Q / M) R).norm.pow s))
        ((continuous_smoothWeylSum k (Q / M) R).norm.pow s)
        (fun _ => by positivity) (fun _ => by positivity)
      have hI1 : (∫ α in (0 : ℝ)..1, (‖auxExpSum k P U_next α‖ * ‖smoothWeylSum k (Q / M) R α‖ ^ s) ^ 2) =
          auxMeanValue k s P (Q / M) R U_next := by
        unfold auxMeanValue
        refine intervalIntegral.integral_congr (fun α _ => ?_)
        rw [mul_pow, ← pow_mul, mul_comm s 2]
      have hI2 : (∫ α in (0 : ℝ)..1, (‖smoothWeylSum k (Q / M) R α‖ ^ s) ^ 2) =
          smoothMeanValue k s (Q / M) R := by
        unfold smoothMeanValue
        refine intervalIntegral.integral_congr (fun α _ => ?_)
        rw [← pow_mul, mul_comm s 2]
      rw [hI1, hI2] at hcs
      exact le_trans hOff_le_card (le_trans hNext_le hcs)
    calc (SolB.card : ℝ)
        ≤ ((M * R : ℕ) : ℝ) ^ (2 * s - 1) *
          ((U.card : ℝ) * Nmax *
            (((M * R : ℕ) : ℝ) * (U.card : ℝ) * (P : ℝ) * smoothMeanValue k s (Q / M) R +
             2 * OffSum)) :=
          le_trans hsum_ml (mul_le_mul_of_nonneg_left hsum_m_bound (by positivity))
      _ ≤ ((M * R : ℕ) : ℝ) ^ (2 * s - 1) * (U.card : ℝ) * Nmax *
          (((M * R : ℕ) : ℝ) * (U.card : ℝ) * (P : ℝ) * smoothMeanValue k s (Q / M) R +
           2 * Real.sqrt (auxMeanValue k s P (Q / M) R (nextParamSet k P M R U)) *
               Real.sqrt (smoothMeanValue k s (Q / M) R)) := by
          rw [← mul_assoc, ← mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_
            (mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) hNmax0)
          linarith
  have hcast : (Sol.card : ℝ) ≤ (SolA.card : ℝ) + (SolB.card : ℝ) := by exact_mod_cast hSol_le
  calc auxMeanValue k s P Q R U
      = (Sol.card : ℝ) := hSol_eq
    _ ≤ (SolA.card : ℝ) + (SolB.card : ℝ) := hcast
    _ ≤ _ := add_le_add hSolA_bound hSolB_bound

/-- Eliminated form of `auxMeanValue_step`: removes `Real.sqrt (auxMeanValue k s P Q R U)`
from the right-hand side via `a * sqrt X ≤ X / 2 + a^2 / 2`. -/
theorem auxMeanValue_step_elim (k s P Q R M : ℕ) (U : Finset (List (ℕ × ℕ)))
    (hk : 1 ≤ k) (hs : 1 ≤ s) (hM : 1 ≤ M)
    (hlen : ∀ u ∈ U, u.length < k)
    (hu_pos : ∀ u ∈ U, ∀ p ∈ u, 1 ≤ p.1)
    {Fmax Nmax : ℝ} (hFmax0 : 0 ≤ Fmax) (hNmax0 : 0 ≤ Nmax)
    (hFmax : ∀ u ∈ U, ∀ z ∈ Finset.Icc 1 P,
      ((qFriableSet Q (psiDerivNat k u z)).card : ℝ) ≤ Fmax)
    (hNmax : ∀ m ∈ Finset.Ioc M (M * R),
      ((k ^ m.primeFactors.card : ℕ) : ℝ) ≤ Nmax) :
    auxMeanValue k s P Q R U ≤
      4 * (s : ℝ) ^ 2 * (U.card : ℝ) ^ 2 * (P : ℝ) ^ 2 * Fmax ^ 2 * (M : ℝ) ^ 2 *
        smoothMeanValue k (s - 1) Q R +
      2 * ((M * R : ℕ) : ℝ) ^ (2 * s - 1) * (U.card : ℝ) * Nmax *
        (((M * R : ℕ) : ℝ) * (U.card : ℝ) * (P : ℝ) * smoothMeanValue k s (Q / M) R +
         2 * Real.sqrt (auxMeanValue k s P (Q / M) R (nextParamSet k P M R U)) *
             Real.sqrt (smoothMeanValue k s (Q / M) R)) := by
  have h := auxMeanValue_step k s P Q R M U hk hs hM hlen hu_pos hFmax0 hNmax0 hFmax hNmax
  set X := auxMeanValue k s P Q R U
  set A := 2 * (s : ℝ) * (U.card : ℝ) * (P : ℝ) * Fmax * (M : ℝ) *
    Real.sqrt (smoothMeanValue k (s - 1) Q R)
  have hX0 : 0 ≤ X := auxMeanValue_nonneg k s P Q R U
  have hsq : (Real.sqrt X) ^ 2 = X := Real.sq_sqrt hX0
  have hsqS : (Real.sqrt (smoothMeanValue k (s - 1) Q R)) ^ 2 = smoothMeanValue k (s - 1) Q R :=
    Real.sq_sqrt (smoothMeanValue_nonneg k (s - 1) Q R)
  have ham : A * Real.sqrt X ≤ X / 2 + A ^ 2 / 2 := by
    have : 0 ≤ (Real.sqrt X - A) ^ 2 := sq_nonneg _
    nlinarith [hsq]
  have hA2 : A ^ 2 = 4 * (s : ℝ) ^ 2 * (U.card : ℝ) ^ 2 * (P : ℝ) ^ 2 * Fmax ^ 2 * (M : ℝ) ^ 2 *
      smoothMeanValue k (s - 1) Q R := by
    dsimp only [A]
    calc (2 * (s : ℝ) * (U.card : ℝ) * (P : ℝ) * Fmax * (M : ℝ) *
            Real.sqrt (smoothMeanValue k (s - 1) Q R)) ^ 2
        = 4 * (s : ℝ) ^ 2 * (U.card : ℝ) ^ 2 * (P : ℝ) ^ 2 * Fmax ^ 2 * (M : ℝ) ^ 2 *
            (Real.sqrt (smoothMeanValue k (s - 1) Q R)) ^ 2 := by ring
      _ = _ := by rw [hsqS]
  have h1 : X ≤ A * Real.sqrt X +
      ((M * R : ℕ) : ℝ) ^ (2 * s - 1) * (U.card : ℝ) * Nmax *
        (((M * R : ℕ) : ℝ) * (U.card : ℝ) * (P : ℝ) * smoothMeanValue k s (Q / M) R +
         2 * Real.sqrt (auxMeanValue k s P (Q / M) R (nextParamSet k P M R U)) *
             Real.sqrt (smoothMeanValue k s (Q / M) R)) := by
    dsimp only [X, A]
    linarith
  linarith

end Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound
