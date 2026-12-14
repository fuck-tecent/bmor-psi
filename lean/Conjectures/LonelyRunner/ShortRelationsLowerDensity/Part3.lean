import Conjectures.LonelyRunner.ShortRelationsLowerDensity.Part2

open scoped BigOperators Classical
open MeasureTheory

namespace Conjectures.LonelyRunner.ShortRelationsLowerDensityProof

/-! ### Section 4: Linear Algebra — Orthogonal Integer Matrix from Short Relations -/

lemma rat_clear_den {ι : Type*} [Fintype ι] (x : ι → ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∀ i : ι, ∃ z : ℤ, (z : ℚ) = (D : ℚ) * x i := by
  let D : ℕ := ∏ i : ι, (x i).den
  have hD : 0 < D := Finset.prod_pos fun i _ => (x i).pos
  refine ⟨D, hD, fun i => ?_⟩
  have hdvd : (x i).den ∣ D := Finset.dvd_prod_of_mem (fun j => (x j).den) (Finset.mem_univ i)
  obtain ⟨k, hk⟩ := hdvd
  refine ⟨(x i).num * (k : ℤ), ?_⟩
  rw [hk]; push_cast
  have hmul : ((x i).den : ℚ) * x i = ((x i).num : ℚ) := by
    rw [mul_comm, Rat.mul_den_eq_num]
  calc ((x i).num : ℚ) * (k : ℚ)
      = ((x i).den : ℚ) * x i * (k : ℚ) := by rw [hmul]
    _ = ((x i).den : ℚ) * (k : ℚ) * x i := by ring

lemma exists_orth_matrix (v : Fin 19 → ℝ) (hv : ∀ i, v i ≠ 0) (H : ℕ) :
    let S : Set (Fin 19 → ℤ) :=
      {h : Fin 19 → ℤ | (∀ i, (h i).natAbs ≤ H) ∧ (∑ i, (h i : ℝ) * v i) = 0}
    let W : Submodule ℚ (Fin 19 → ℚ) :=
      Submodule.span ℚ ((fun h : Fin 19 → ℤ => fun i => (h i : ℚ)) '' S)
    let d : ℕ := 19 - Module.finrank ℚ W
    ∃ A : Fin 19 → Fin d → ℤ,
      (∀ h : Fin 19 → ℤ, (∀ i, (h i).natAbs ≤ H) →
        ((∀ j : Fin d, ∑ i : Fin 19, h i * A i j = 0) ↔ (∑ i : Fin 19, (h i : ℝ) * v i = 0))) ∧
      (∀ i : Fin 19, (fun j : Fin d => A i j) ≠ 0) ∧
      Module.finrank ℚ
        (Submodule.span ℚ (Set.range (fun i : Fin 19 => fun j : Fin d => (A i j : ℚ)))) = d := by
  intro S W d
  set r : ℕ := Module.finrank ℚ W
  have hr_le : r ≤ 19 := by
    have := Submodule.finrank_le W
    simpa [Module.finrank_fin_fun] using this
  let bW : Module.Basis (Fin r) ℚ W := Module.finBasis ℚ W
  let M : Matrix (Fin r) (Fin 19) ℚ := fun k i => (bW k : Fin 19 → ℚ) i
  have hMT_inj : Function.Injective (Matrix.mulVecLin M.transpose) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    have h0 : ∑ k : Fin r, c k • (bW k : Fin 19 → ℚ) = 0 := by
      ext i
      have hi : ∑ k : Fin r, (bW k : Fin 19 → ℚ) i * c k = 0 := congrFun hc i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      convert hi using 1
      apply Finset.sum_congr rfl; intro k _; ring
    have h0W : ∑ k : Fin r, c k • bW k = 0 := by
      apply Subtype.ext
      simpa [Submodule.coe_sum, Submodule.coe_smul] using h0
    have := Fintype.linearIndependent_iff.mp bW.linearIndependent c h0W
    exact funext this
  have hM_rank : M.rank = r := by
    rw [← Matrix.rank_transpose]
    unfold Matrix.rank
    rw [LinearMap.finrank_range_of_inj hMT_inj, Module.finrank_fin_fun]
  have hker_dim : Module.finrank ℚ (LinearMap.ker (Matrix.mulVecLin M)) = d := by
    have h := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin M)
    rw [Module.finrank_fin_fun] at h
    have hr' : Module.finrank ℚ (LinearMap.range (Matrix.mulVecLin M)) = r := hM_rank
    omega
  let bK : Module.Basis (Fin d) ℚ (LinearMap.ker (Matrix.mulVecLin M)) :=
    Module.finBasisOfFinrankEq ℚ _ hker_dim
  have hclear : ∀ j : Fin d, ∃ D : ℕ, 0 < D ∧
      ∃ col : Fin 19 → ℤ, ∀ i : Fin 19, (col i : ℚ) = (D : ℚ) * (bK j : Fin 19 → ℚ) i := by
    intro j
    obtain ⟨D, hD, hcol⟩ := rat_clear_den (bK j : Fin 19 → ℚ)
    choose col hcol using hcol
    exact ⟨D, hD, col, hcol⟩
  choose D hD Acol hAcol using hclear
  let A : Fin 19 → Fin d → ℤ := fun i j => Acol j i
  let N : Matrix (Fin d) (Fin 19) ℚ := fun j i => (A i j : ℚ)
  have hNT_inj : Function.Injective (Matrix.mulVecLin N.transpose) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    have h0 : ∑ j : Fin d, (c j * (D j : ℚ)) • (bK j : Fin 19 → ℚ) = 0 := by
      ext i
      have hi : ∑ j : Fin d, (A i j : ℚ) * c j = 0 := congrFun hc i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      convert hi using 1
      apply Finset.sum_congr rfl; intro j _
      have hAj : (A i j : ℚ) = (D j : ℚ) * (bK j : Fin 19 → ℚ) i := hAcol j i
      rw [hAj]; ring
    have h0K : ∑ j : Fin d, (c j * (D j : ℚ)) • bK j = 0 := by
      apply Subtype.ext
      simpa [Submodule.coe_sum, Submodule.coe_smul] using h0
    have hlin := Fintype.linearIndependent_iff.mp bK.linearIndependent _ h0K
    ext j
    have hDj : (D j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hD j).ne'
    have := hlin j
    exact (mul_eq_zero.mp this).resolve_right hDj
  have hN_rank : N.rank = d := by
    rw [← Matrix.rank_transpose]
    unfold Matrix.rank
    rw [LinearMap.finrank_range_of_inj hNT_inj, Module.finrank_fin_fun]
  have hW_le_kerN : W ≤ LinearMap.ker (Matrix.mulVecLin N) := by
    intro x hx
    rw [LinearMap.mem_ker]
    have hxrep : x = ∑ k : Fin r, (bW.repr ⟨x, hx⟩ k) • (bW k : Fin 19 → ℚ) := by
      have h1 : (↑(∑ k : Fin r, (bW.repr ⟨x, hx⟩ k) • bW k) : Fin 19 → ℚ) = x :=
        congrArg Subtype.val (bW.sum_repr ⟨x, hx⟩)
      rw [Submodule.coe_sum] at h1
      simp_rw [Submodule.coe_smul] at h1
      exact h1.symm
    ext j
    change ∑ i : Fin 19, (A i j : ℚ) * x i = 0
    have hAij : ∀ i : Fin 19, (A i j : ℚ) = (D j : ℚ) * (bK j : Fin 19 → ℚ) i := fun i => hAcol j i
    simp_rw [hAij]
    rw [hxrep]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hcomm : ∑ i : Fin 19, ((D j : ℚ) * (bK j : Fin 19 → ℚ) i) *
          (∑ k : Fin r, bW.repr ⟨x, hx⟩ k * (bW k : Fin 19 → ℚ) i) =
        (D j : ℚ) * ∑ k : Fin r, bW.repr ⟨x, hx⟩ k *
          (∑ i : Fin 19, (bW k : Fin 19 → ℚ) i * (bK j : Fin 19 → ℚ) i) := by
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro k _
      apply Finset.sum_congr rfl; intro i _; ring
    rw [hcomm]
    have hzero : ∀ k : Fin r, ∑ i : Fin 19, (bW k : Fin 19 → ℚ) i * (bK j : Fin 19 → ℚ) i = 0 := by
      intro k
      exact congrFun (LinearMap.mem_ker.mp (bK j).2) k
    simp [hzero]
  have hkerN_dim : Module.finrank ℚ (LinearMap.ker (Matrix.mulVecLin N)) = r := by
    have h := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin N)
    rw [Module.finrank_fin_fun] at h
    have hd' : Module.finrank ℚ (LinearMap.range (Matrix.mulVecLin N)) = d := hN_rank
    omega
  have hW_eq_kerN : W = LinearMap.ker (Matrix.mulVecLin N) :=
    Submodule.eq_of_le_of_finrank_eq hW_le_kerN hkerN_dim.symm
  have hW_orth_v : ∀ x ∈ W, (∑ i : Fin 19, (x i : ℝ) * v i) = 0 := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro y ⟨h, hh, rfl⟩
      simpa using hh.2
    · simp
    · intro x₁ x₂ _ _ h1 h2
      simp only [Pi.add_apply, Rat.cast_add, add_mul, Finset.sum_add_distrib, h1, h2, add_zero]
    · intro q y _ hy
      simp only [Pi.smul_apply, smul_eq_mul, Rat.cast_mul, mul_assoc, ← Finset.mul_sum, hy, mul_zero]
  refine ⟨A, ?_, ?_, ?_⟩
  · intro h hh
    constructor
    · intro horth
      have hmem : (fun i : Fin 19 => (h i : ℚ)) ∈ W := by
        rw [hW_eq_kerN, LinearMap.mem_ker]
        ext j
        change ∑ i : Fin 19, (A i j : ℚ) * (h i : ℚ) = 0
        have : ∑ i : Fin 19, (A i j : ℚ) * (h i : ℚ) = ((∑ i : Fin 19, h i * A i j : ℤ) : ℚ) := by
          push_cast; apply Finset.sum_congr rfl; intro i _; ring
        rw [this, horth j, Int.cast_zero]
      have := hW_orth_v _ hmem
      simpa using this
    · intro hv0 j
      have hmem : (fun i : Fin 19 => (h i : ℚ)) ∈ W :=
        Submodule.subset_span ⟨h, ⟨hh, hv0⟩, rfl⟩
      rw [hW_eq_kerN, LinearMap.mem_ker] at hmem
      have hj : ∑ i : Fin 19, (A i j : ℚ) * (h i : ℚ) = 0 := congrFun hmem j
      have : ((∑ i : Fin 19, h i * A i j : ℤ) : ℚ) = 0 := by
        convert hj using 1
        push_cast; apply Finset.sum_congr rfl; intro i _; ring
      exact_mod_cast this
  · intro i hrow0
    have hmem : (Pi.single i (1 : ℚ) : Fin 19 → ℚ) ∈ W := by
      rw [hW_eq_kerN, LinearMap.mem_ker]
      ext j
      change ∑ k : Fin 19, (A k j : ℚ) * (Pi.single i (1 : ℚ) : Fin 19 → ℚ) k = 0
      rw [Finset.sum_eq_single i]
      · have hj0 : A i j = 0 := congrFun hrow0 j
        simp [hj0]
      · intro k _ hne; simp [Pi.single_eq_of_ne hne]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hv0 := hW_orth_v _ hmem
    rw [Finset.sum_eq_single i] at hv0
    · simp at hv0; exact hv i hv0
    · intro k _ hne; simp [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ i) h
  · have hspan : Submodule.span ℚ (Set.range (fun i : Fin 19 => fun j : Fin d => (A i j : ℚ))) =
        LinearMap.range (Matrix.mulVecLin N) := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro y ⟨i, rfl⟩
        refine ⟨Pi.single i (1 : ℚ), ?_⟩
        ext j
        change ∑ k : Fin 19, (A k j : ℚ) * (Pi.single i (1 : ℚ) : Fin 19 → ℚ) k = (A i j : ℚ)
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hne; simp [Pi.single_eq_of_ne hne]
        · intro h; exact absurd (Finset.mem_univ i) h
      · rintro y ⟨x, rfl⟩
        have hsum : Matrix.mulVecLin N x =
            ∑ i : Fin 19, x i • (fun j : Fin d => (A i j : ℚ)) := by
          ext j
          change ∑ i : Fin 19, (A i j : ℚ) * x i =
            (∑ i : Fin 19, x i • (fun j : Fin d => (A i j : ℚ))) j
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          apply Finset.sum_congr rfl; intro i _; ring
        rw [hsum]
        exact Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    rw [hspan]; exact hN_rank

/-! ### Section 5: Flag Peeling and Arbitrary-Phase Subtorus Lower Bound -/

lemma peel_step {ι : Type*} {N : ℕ} (R R₀ R₁ : Finset ι)
    (r : ι → Fin N → ℤ) (b : ι → T1) (w : Fin N → ℤ)
    (hU : R ⊆ R₀ ∪ R₁)
    (h0 : ∀ i ∈ R₀, ∑ j : Fin N, r i j * w j = 0)
    (h1 : ∀ i ∈ R₁, ∑ j : Fin N, r i j * w j ≠ 0) :
    (1 - (R₁.card : ℝ) / 10) * goodProb R₀ r b ≤ goodProb R r b := by
  let shift : T1 → Td N → Td N := fun s u j => u j + w j • s
  have hshift : ∀ s : T1, goodProb R r b =
      ∫ u : Td N, (goodEvent R r b).indicator (fun _ => (1 : ℝ)) (shift s u) := by
    intro s
    unfold goodProb
    exact (integral_add_right_eq_self (μ := (volume : Measure (Td N)))
      ((goodEvent R r b).indicator (fun _ => (1 : ℝ))) (fun j => w j • s)).symm
  have havg : goodProb R r b =
      ∫ s : T1, ∫ u : Td N, (goodEvent R r b).indicator (fun _ => (1 : ℝ)) (shift s u) := by
    have hconst : ∫ _ : T1, goodProb R r b = goodProb R r b := by simp
    rw [← hconst]
    exact integral_congr_ae (Filter.Eventually.of_forall hshift)
  have hshift_cont : Continuous (fun p : T1 × Td N => shift p.1 p.2) := by
    refine continuous_pi fun j => ?_
    change Continuous (fun p : T1 × Td N => p.2 j + w j • p.1)
    fun_prop
  have hS_prod : MeasurableSet {p : T1 × Td N | shift p.1 p.2 ∈ goodEvent R r b} :=
    (measurableSet_goodEvent R r b).preimage hshift_cont.measurable
  have hint_prod : Integrable (Function.uncurry fun (s : T1) (u : Td N) =>
      (goodEvent R r b).indicator (fun _ => (1 : ℝ)) (shift s u))
      ((volume : Measure T1).prod (volume : Measure (Td N))) := by
    have heq : (Function.uncurry fun (s : T1) (u : Td N) =>
        (goodEvent R r b).indicator (fun _ => (1 : ℝ)) (shift s u)) =
        ({p : T1 × Td N | shift p.1 p.2 ∈ goodEvent R r b}).indicator (fun _ => (1 : ℝ)) := by
      ext ⟨s, u⟩; by_cases h : shift s u ∈ goodEvent R r b <;> simp [h]
    rw [heq]
    exact (integrable_const (1 : ℝ)).indicator hS_prod
  rw [havg, integral_integral_swap hint_prod]
  have hdot_add : ∀ (i : ι) (u : Td N) (s : T1),
      ∑ j : Fin N, r i j • (u j + w j • s) =
        (∑ j : Fin N, r i j • u j) + (∑ j : Fin N, r i j * w j) • s := by
    intro i u s
    simp_rw [smul_add, Finset.sum_add_distrib, ← mul_zsmul]
    rw [Finset.sum_smul]
  have hinner : ∀ u : Td N,
      (1 - (R₁.card : ℝ) / 10) * (goodEvent R₀ r b).indicator (fun _ => (1 : ℝ)) u ≤
      ∫ s : T1, (goodEvent R r b).indicator (fun _ => (1 : ℝ)) (shift s u) := by
    intro u
    by_cases hu : u ∈ goodEvent R₀ r b
    · rw [Set.indicator_of_mem hu, mul_one]
      have hpt : ∀ s : T1,
          (1 : ℝ) - ∑ i ∈ R₁,
            badSetT.indicator (fun _ => (1 : ℝ))
              (((∑ j : Fin N, r i j • u j) + b i) + (∑ j : Fin N, r i j * w j) • s) ≤
          (goodEvent R r b).indicator (fun _ => (1 : ℝ)) (shift s u) := by
        intro s
        by_cases hgood : shift s u ∈ goodEvent R r b
        · rw [Set.indicator_of_mem hgood]
          have hnn : 0 ≤ ∑ i ∈ R₁, badSetT.indicator (fun _ => (1 : ℝ))
              (((∑ j : Fin N, r i j • u j) + b i) + (∑ j : Fin N, r i j * w j) • s) :=
            Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
          linarith
        · rw [Set.indicator_of_notMem hgood]
          have hgood' : ¬ ∀ i ∈ R, (∑ j : Fin N, r i j • (u j + w j • s)) + b i ∈ goodSetT := hgood
          push Not at hgood'
          obtain ⟨i₀, hi₀R, hi₀bad⟩ := hgood'
          have hi₀R₁ : i₀ ∈ R₁ := by
            rcases Finset.mem_union.mp (hU hi₀R) with hi₀0 | hi₀1
            · exfalso
              rw [hdot_add, h0 i₀ hi₀0, zero_zsmul, add_zero] at hi₀bad
              exact hi₀bad (hu i₀ hi₀0)
            · exact hi₀1
          have hmem_bad : ((∑ j : Fin N, r i₀ j • u j) + b i₀) +
              (∑ j : Fin N, r i₀ j * w j) • s ∈ badSetT := by
            rw [hdot_add] at hi₀bad
            have heq : ((∑ j : Fin N, r i₀ j • u j) + b i₀) + (∑ j : Fin N, r i₀ j * w j) • s =
                (∑ j : Fin N, r i₀ j • u j) + (∑ j : Fin N, r i₀ j * w j) • s + b i₀ := by abel
            rw [heq]
            change rhoC _ < 1 / 20
            exact not_le.mp hi₀bad
          have hge1 : (1 : ℝ) ≤ ∑ i ∈ R₁, badSetT.indicator (fun _ => (1 : ℝ))
              (((∑ j : Fin N, r i j • u j) + b i) + (∑ j : Fin N, r i j * w j) • s) := by
            calc (1 : ℝ) = badSetT.indicator (fun _ => (1 : ℝ))
                  (((∑ j : Fin N, r i₀ j • u j) + b i₀) + (∑ j : Fin N, r i₀ j * w j) • s) :=
                  (Set.indicator_of_mem hmem_bad (fun _ => (1 : ℝ))).symm
              _ ≤ _ := Finset.single_le_sum
                  (f := fun i => badSetT.indicator (fun _ => (1 : ℝ))
                    (((∑ j : Fin N, r i j • u j) + b i) + (∑ j : Fin N, r i j * w j) • s))
                  (fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _) hi₀R₁
          linarith
      have hint_term : ∀ i ∈ R₁, Integrable (fun s : T1 => badSetT.indicator (fun _ => (1 : ℝ))
          (((∑ j : Fin N, r i j • u j) + b i) + (∑ j : Fin N, r i j * w j) • s)) volume := by
        intro i _
        have hm : Measurable (fun s : T1 =>
            ((∑ j : Fin N, r i j • u j) + b i) + (∑ j : Fin N, r i j * w j) • s) := by fun_prop
        have heq : (fun s : T1 => badSetT.indicator (fun _ => (1 : ℝ))
            (((∑ j : Fin N, r i j • u j) + b i) + (∑ j : Fin N, r i j * w j) • s)) =
            ({s : T1 | ((∑ j : Fin N, r i j • u j) + b i) + (∑ j : Fin N, r i j * w j) • s ∈ badSetT}).indicator
              (fun _ => (1 : ℝ)) := by
          ext s; by_cases h : (((∑ j : Fin N, r i j • u j) + b i) + (∑ j : Fin N, r i j * w j) • s) ∈ badSetT <;> simp [h]
        rw [heq]
        exact integrable_indicator_one (measurableSet_badSetT.preimage hm)
      have hint_rhs : Integrable (fun s : T1 =>
          (goodEvent R r b).indicator (fun _ => (1 : ℝ)) (shift s u)) volume := by
        have hcont_s : Continuous (fun s : T1 => shift s u) :=
          hshift_cont.comp (continuous_id.prodMk continuous_const)
        have heq : (fun s : T1 => (goodEvent R r b).indicator (fun _ => (1 : ℝ)) (shift s u)) =
            ({s : T1 | shift s u ∈ goodEvent R r b}).indicator (fun _ => (1 : ℝ)) := by
          ext s; by_cases h : shift s u ∈ goodEvent R r b <;> simp [h]
        rw [heq]
        exact integrable_indicator_one ((measurableSet_goodEvent R r b).preimage hcont_s.measurable)
      have hint_sum := integrable_sum_finset R₁ _ hint_term
      have hint_lhs_s : Integrable (fun s : T1 => (1 : ℝ) - ∑ i ∈ R₁,
          badSetT.indicator (fun _ => (1 : ℝ))
            (((∑ j : Fin N, r i j • u j) + b i) + (∑ j : Fin N, r i j * w j) • s)) volume :=
        (integrable_const (1 : ℝ)).sub hint_sum
      have hmono := integral_mono hint_lhs_s hint_rhs hpt
      rw [integral_sub (integrable_const (1 : ℝ)) hint_sum,
        integral_const, smul_eq_mul, integral_sum_finset R₁ _ hint_term] at hmono
      have hsum_eq : ∑ i ∈ R₁, ∫ s : T1, badSetT.indicator (fun _ => (1 : ℝ))
            (((∑ j : Fin N, r i j • u j) + b i) + (∑ j : Fin N, r i j * w j) • s) =
          (R₁.card : ℝ) / 10 := by
        have hterm : ∀ i ∈ R₁, ∫ s : T1, badSetT.indicator (fun _ => (1 : ℝ))
            (((∑ j : Fin N, r i j • u j) + b i) + (∑ j : Fin N, r i j * w j) • s) = 1 / 10 := by
          intro i hi
          have hmp := measurePreserving_zsmul (∑ j : Fin N, r i j * w j) (h1 i hi)
          have hfm : AEStronglyMeasurable (fun z : T1 =>
              badSetT.indicator (fun _ => (1 : ℝ)) (((∑ j : Fin N, r i j • u j) + b i) + z)) volume :=
            ((measurable_const.indicator measurableSet_badSetT).comp (measurable_const.add measurable_id)).aestronglyMeasurable
          have hmap := integral_map (f := fun z : T1 =>
              badSetT.indicator (fun _ => (1 : ℝ)) (((∑ j : Fin N, r i j • u j) + b i) + z))
            hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hfm)
          rw [hmp.map_eq] at hmap
          rw [← hmap, integral_add_left_eq_self, integral_badSetT]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]; ring
      simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_mul] at hmono
      linarith
    · rw [Set.indicator_of_notMem hu, mul_zero]
      exact integral_nonneg fun s => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hint_lhs : Integrable (fun u : Td N =>
      (1 - (R₁.card : ℝ) / 10) * (goodEvent R₀ r b).indicator (fun _ => (1 : ℝ)) u) volume :=
    (integrable_indicator_one (measurableSet_goodEvent R₀ r b)).const_mul _
  have hint_rhs_u : Integrable (fun u : Td N =>
      ∫ s : T1, (goodEvent R r b).indicator (fun _ => (1 : ℝ)) (shift s u)) volume :=
    hint_prod.integral_prod_right
  have hfinal := integral_mono hint_lhs hint_rhs_u hinner
  rw [integral_const_mul] at hfinal
  exact hfinal

lemma exists_dual_int_vec {N : ℕ} (H : Submodule ℚ (Fin N → ℚ))
    {x : Fin N → ℚ} (hx : x ∉ H) :
    ∃ w : Fin N → ℤ,
      (∀ y ∈ H, ∑ j : Fin N, y j * (w j : ℚ) = 0) ∧
      (∑ j : Fin N, x j * (w j : ℚ) ≠ 0) := by
  have hx0 : Submodule.Quotient.mk (p := H) x ≠ 0 := by
    intro h; exact hx ((Submodule.Quotient.mk_eq_zero H).mp h)
  let f : ℚ →ₗ[ℚ] ((Fin N → ℚ) ⧸ H) := LinearMap.toSpanSingleton ℚ _ (Submodule.Quotient.mk (p := H) x)
  have hf_ker : LinearMap.ker f = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker] at hc
    change c • Submodule.Quotient.mk (p := H) x = 0 at hc
    exact (smul_eq_zero.mp hc).resolve_right hx0
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_leftInverse_of_injective f hf_ker
  let φ : (Fin N → ℚ) →ₗ[ℚ] ℚ := ψ.comp H.mkQ
  have hφH : ∀ y ∈ H, φ y = 0 := fun y hy => by
    simp [φ, (Submodule.Quotient.mk_eq_zero H).mpr hy]
  have hφx : φ x = 1 := by
    have h1 := LinearMap.congr_fun hψ 1
    simpa [φ, f, LinearMap.toSpanSingleton_apply] using h1
  let q : Fin N → ℚ := fun j => φ (Pi.single j 1)
  have hφ_eq : ∀ y : Fin N → ℚ, φ y = ∑ j : Fin N, y j * q j := by
    intro y
    have hy : y = ∑ j : Fin N, y j • (Pi.single j (1 : ℚ) : Fin N → ℚ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hy]
    rw [map_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [map_smul, smul_eq_mul]
  obtain ⟨D, hD, hclear⟩ := rat_clear_den q
  choose w hw using hclear
  refine ⟨w, fun y hy => ?_, ?_⟩
  · have : ∑ j : Fin N, y j * (w j : ℚ) = (D : ℚ) * ∑ j : Fin N, y j * q j := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; rw [hw j]; ring
    rw [this, ← hφ_eq y, hφH y hy, mul_zero]
  · have : ∑ j : Fin N, x j * (w j : ℚ) = (D : ℚ) * ∑ j : Fin N, x j * q j := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; rw [hw j]; ring
    rw [this, ← hφ_eq x, hφx, mul_one]
    exact Nat.cast_ne_zero.mpr hD.ne'

lemma exists_fin_basis_subset {ι : Type*} {N : ℕ} (R : Finset ι) (r : ι → Fin N → ℤ) :
    let V : Submodule ℚ (Fin N → ℚ) :=
      Submodule.span ℚ ((fun i => fun j : Fin N => (r i j : ℚ)) '' (R : Set ι))
    let d : ℕ := Module.finrank ℚ V
    ∃ idx : Fin d → ι,
      (∀ k : Fin d, idx k ∈ R) ∧
      LinearIndependent ℚ (fun k : Fin d => (fun j : Fin N => (r (idx k) j : ℚ))) ∧
      Submodule.span ℚ (Set.range (fun k : Fin d => (fun j : Fin N => (r (idx k) j : ℚ)))) = V := by
  intro V d
  let f : ι → (Fin N → ℚ) := fun i j => (r i j : ℚ)
  obtain ⟨B, hBsub, hBspan, hBind⟩ := exists_linearIndependent ℚ (f '' (R : Set ι))
  have hBfin : B.Finite := (R.finite_toSet.image f).subset hBsub
  let : Fintype B := hBfin.fintype
  have hBmem : ∀ x : B, (x : Fin N → ℚ) ∈ V := by
    intro x
    change (x : Fin N → ℚ) ∈ Submodule.span ℚ (f '' (R : Set ι))
    rw [← hBspan]
    exact Submodule.subset_span x.2
  have hcard : Fintype.card B = d := by
    have hsp : ∀ z ∈ Submodule.span ℚ B, ∀ hz : z ∈ V,
        (⟨z, hz⟩ : V) ∈ Submodule.span ℚ (Set.range fun x : B => (⟨x.1, hBmem x⟩ : V)) := by
      intro z hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · intro w hw _
        exact Submodule.subset_span ⟨⟨w, hw⟩, rfl⟩
      · intro _; exact Submodule.zero_mem _
      · intro a b ha hb iha ihb hab
        have haV : a ∈ V := by change a ∈ Submodule.span ℚ (f '' (R : Set ι)); rw [← hBspan]; exact ha
        have hbV : b ∈ V := by change b ∈ Submodule.span ℚ (f '' (R : Set ι)); rw [← hBspan]; exact hb
        exact Submodule.add_mem _ (iha haV) (ihb hbV)
      · intro q a ha iha _
        have haV : a ∈ V := by change a ∈ Submodule.span ℚ (f '' (R : Set ι)); rw [← hBspan]; exact ha
        exact Submodule.smul_mem _ q (iha haV)
    have hb : Module.Basis B ℚ V :=
      Module.Basis.mk (v := fun x : B => (⟨x.1, hBmem x⟩ : V))
        (by
          have h1 : LinearIndependent ℚ (V.subtype ∘ fun x : B => (⟨x.1, hBmem x⟩ : V)) := hBind
          exact LinearIndependent.of_comp V.subtype h1)
        (by
          intro ⟨y, hy⟩ _
          have hy' : y ∈ Submodule.span ℚ B := by rwa [hBspan]
          exact hsp y hy' hy)
    exact (Module.finrank_eq_card_basis hb).symm
  let e : Fin d ≃ B := (Fintype.equivFinOfCardEq hcard).symm
  have hex : ∀ k : Fin d, ∃ i ∈ R, f i = (e k : Fin N → ℚ) := by
    intro k
    have hmem : (e k : Fin N → ℚ) ∈ f '' (R : Set ι) := hBsub (e k).2
    rcases hmem with ⟨i, hi, heq⟩
    exact ⟨i, hi, heq⟩
  choose idx hidxR hidxEq using hex
  refine ⟨idx, hidxR, ?_, ?_⟩
  · have heq : (fun k : Fin d => f (idx k)) = (fun x : B => (x : Fin N → ℚ)) ∘ e := by
      ext k j; exact congrFun (hidxEq k) j
    rw [heq]
    exact hBind.comp e e.injective
  · have hrange : Set.range (fun k : Fin d => f (idx k)) = B := by
      ext y
      constructor
      · rintro ⟨k, rfl⟩; dsimp only; rw [hidxEq k]; exact (e k).2
      · intro hy; refine ⟨e.symm ⟨y, hy⟩, ?_⟩; dsimp only; rw [hidxEq]; simp
    rw [hrange, hBspan]

lemma arbitrary_phase_flag_bound {ι : Type*} {N : ℕ} :
    ∀ (d : ℕ) (R : Finset ι) (r : ι → Fin N → ℤ) (b : ι → T1),
      1 ≤ d →
      (∀ i ∈ R, r i ≠ 0) →
      Module.finrank ℚ
        (Submodule.span ℚ ((fun i => fun j : Fin N => (r i j : ℚ)) '' (R : Set ι))) = d →
      R.card ≤ d + 8 →
      (9 / 10 : ℝ) ^ (d - 1) * (((9 + d : ℝ) - (R.card : ℝ)) / 10) ≤ goodProb R r b := by
  intro d
  induction d with
  | zero => intro _ _ _ h; omega
  | succ d ih =>
    intro R r b _ hne hdim hcard
    set V : Submodule ℚ (Fin N → ℚ) :=
      Submodule.span ℚ ((fun i => fun j : Fin N => (r i j : ℚ)) '' (R : Set ι))
    obtain ⟨idx0, hidxR0, hidxInd0, hidxSpan0⟩ := exists_fin_basis_subset R r
    let idx : Fin (d + 1) → ι := fun k => idx0 (Fin.cast hdim.symm k)
    have hidxR : ∀ k : Fin (d + 1), idx k ∈ R := fun k => hidxR0 _
    have hidxInd : LinearIndependent ℚ (fun k : Fin (d + 1) => (fun j : Fin N => (r (idx k) j : ℚ))) :=
      hidxInd0.comp (Fin.cast hdim.symm) (Fin.cast_injective _)
    have hidxSpan : Submodule.span ℚ (Set.range (fun k : Fin (d + 1) => (fun j : Fin N => (r (idx k) j : ℚ)))) = V := by
      have hrange : Set.range (fun k : Fin (d + 1) => (fun j : Fin N => (r (idx k) j : ℚ))) =
          Set.range (fun k => (fun j : Fin N => (r (idx0 k) j : ℚ))) := by
        ext y; constructor
        · rintro ⟨k, rfl⟩; exact ⟨Fin.cast hdim.symm k, rfl⟩
        · rintro ⟨k, rfl⟩; exact ⟨Fin.cast hdim k, by simp [idx]⟩
      rw [hrange]; exact hidxSpan0
    by_cases hd0 : d = 0
    · subst hd0
      have hpow0 : (9 / 10 : ℝ) ^ (0 + 1 - 1) = 1 := by norm_num
      rw [hpow0, one_mul]
      have hi0 : idx 0 ∈ R := hidxR 0
      have hne0 : r (idx 0) ≠ 0 := hne _ hi0
      have hexj : ∃ j₀ : Fin N, r (idx 0) j₀ ≠ 0 := by
        by_contra h; push Not at h; exact hne0 (funext h)
      obtain ⟨j₀, hj₀⟩ := hexj
      let w : Fin N → ℤ := Pi.single j₀ 1
      have h1 : ∀ i ∈ R, ∑ j : Fin N, r i j * w j ≠ 0 := by
        intro i hi
        have hmem : (fun j : Fin N => (r i j : ℚ)) ∈ V := Submodule.subset_span ⟨i, hi, rfl⟩
        rw [← hidxSpan] at hmem
        have hrange1 : Set.range (fun k : Fin 1 => (fun j : Fin N => (r (idx k) j : ℚ))) =
            {(fun j : Fin N => (r (idx 0) j : ℚ))} := by
          ext y; simp [Fin.exists_fin_one, eq_comm]
        rw [hrange1, Submodule.mem_span_singleton] at hmem
        rcases hmem with ⟨q, hq⟩
        have hq0 : q ≠ 0 := by
          intro hq0; subst hq0; simp only [zero_smul] at hq
          exact hne i hi (funext fun j => by
            have := congrFun hq j; simp only [Pi.zero_apply] at this; exact_mod_cast this.symm)
        have hdot : ∑ j : Fin N, r i j * w j = r i j₀ := by
          rw [Finset.sum_eq_single j₀]
          · simp [w]
          · intro j _ hne'; simp [w, Pi.single_eq_of_ne hne']
          · intro h; exact absurd (Finset.mem_univ j₀) h
        rw [hdot]
        have hrij : (r i j₀ : ℚ) = q * (r (idx 0) j₀ : ℚ) := by
          have := congrFun hq j₀; simpa using this.symm
        intro hzero
        have : q * (r (idx 0) j₀ : ℚ) = 0 := by rw [← hrij, hzero, Int.cast_zero]
        exact (mul_eq_zero.mp this).elim hq0 (fun h => hj₀ (by exact_mod_cast h))
      have hpeel := peel_step R ∅ R r b w (by simp) (by simp) h1
      rw [goodProb_empty, mul_one] at hpeel
      have hlin : ((9 + ((0 + 1 : ℕ) : ℝ)) - (R.card : ℝ)) / 10 = 1 - (R.card : ℝ) / 10 := by
        push_cast; ring
      linarith
    · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
      let last : Fin (d + 1) := Fin.last d
      let init : Fin d → Fin (d + 1) := Fin.castSucc
      let H : Submodule ℚ (Fin N → ℚ) :=
        Submodule.span ℚ (Set.range fun k : Fin d => (fun j : Fin N => (r (idx (init k)) j : ℚ)))
      have hnotMem : (fun j : Fin N => (r (idx last) j : ℚ)) ∉ H := by
        intro hmem
        have hlin := hidxInd
        rw [Fintype.linearIndependent_iff] at hlin
        have hspanH := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
        rcases hspanH with ⟨c, hc⟩
        let g : Fin (d + 1) → ℚ := fun m =>
          if hm : m.val < d then c ⟨m.val, hm⟩ else -1
        have hsum : ∑ m : Fin (d + 1), g m • (fun j : Fin N => (r (idx m) j : ℚ)) = 0 := by
          rw [Fin.sum_univ_castSucc]
          have h1 : ∑ k : Fin d, g (Fin.castSucc k) • (fun j : Fin N => (r (idx (Fin.castSucc k)) j : ℚ)) =
              ∑ k : Fin d, c k • (fun j : Fin N => (r (idx (init k)) j : ℚ)) := by
            apply Finset.sum_congr rfl; intro k _
            simp [g, k.isLt, init]
          have h2 : g last = -1 := by simp [g, last]
          rw [h1, h2, neg_one_smul]
          have hc' : ∑ k : Fin d, c k • (fun j : Fin N => (r (idx (init k)) j : ℚ)) =
              (fun j : Fin N => (r (idx last) j : ℚ)) := by
            simpa [Finsupp.sum_fintype] using hc
          rw [hc', add_neg_cancel]
        have hglast := hlin g hsum last
        simp [g, last] at hglast
      obtain ⟨w, hwH, hwLast⟩ := exists_dual_int_vec H hnotMem
      let R₀ : Finset ι := R.filter fun i => (fun j : Fin N => (r i j : ℚ)) ∈ H
      let R₁ : Finset ι := R \ R₀
      have hU : R ⊆ R₀ ∪ R₁ := by
        intro i hi
        by_cases h : i ∈ R₀
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi, h⟩)
      have h0 : ∀ i ∈ R₀, ∑ j : Fin N, r i j * w j = 0 := by
        intro i hi
        have hmem : (fun j : Fin N => (r i j : ℚ)) ∈ H := (Finset.mem_filter.mp hi).2
        have hq := hwH _ hmem
        exact_mod_cast hq
      have h1 : ∀ i ∈ R₁, ∑ j : Fin N, r i j * w j ≠ 0 := by
        intro i hi
        have hiR : i ∈ R := (Finset.mem_sdiff.mp hi).1
        have hinot : (fun j : Fin N => (r i j : ℚ)) ∉ H := by
          intro hmem; exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨hiR, hmem⟩)
        have hmemV : (fun j : Fin N => (r i j : ℚ)) ∈ V := Submodule.subset_span ⟨i, hiR, rfl⟩
        rw [← hidxSpan] at hmemV
        rcases Finsupp.mem_span_range_iff_exists_finsupp.mp hmemV with ⟨c, hc⟩
        have hceq : (fun j : Fin N => (r i j : ℚ)) =
            (∑ k : Fin d, c (init k) • (fun j : Fin N => (r (idx (init k)) j : ℚ))) +
              c last • (fun j : Fin N => (r (idx last) j : ℚ)) := by
          have hc' : ∑ m : Fin (d + 1), c m • (fun j : Fin N => (r (idx m) j : ℚ)) =
              (fun j : Fin N => (r i j : ℚ)) := by
            simpa [Finsupp.sum_fintype] using hc
          rw [← hc', Fin.sum_univ_castSucc]
        have hclast : c last ≠ 0 := by
          intro hc0; rw [hc0, zero_smul, add_zero] at hceq
          apply hinot; rw [hceq]
          exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
        have hsum_in_H : (∑ k : Fin d, c (init k) • (fun j : Fin N => (r (idx (init k)) j : ℚ))) ∈ H :=
          Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
        have hdotQ : ∑ j : Fin N, (r i j : ℚ) * (w j : ℚ) =
            c last * ∑ j : Fin N, (r (idx last) j : ℚ) * (w j : ℚ) := by
          have hstep : ∀ j : Fin N, (r i j : ℚ) =
              (∑ k : Fin d, c (init k) • (fun j : Fin N => (r (idx (init k)) j : ℚ))) j +
                c last * (r (idx last) j : ℚ) := fun j => congrFun hceq j
          simp_rw [hstep, add_mul, Finset.sum_add_distrib, hwH _ hsum_in_H, zero_add,
            mul_assoc, ← Finset.mul_sum]
        intro hzero
        have hzeroQ : ∑ j : Fin N, (r i j : ℚ) * (w j : ℚ) = 0 := by exact_mod_cast hzero
        rw [hdotQ] at hzeroQ
        exact (mul_eq_zero.mp hzeroQ).elim hclast hwLast
      have hpeel := peel_step R R₀ R₁ r b w hU h0 h1
      have hspanR0 : Submodule.span ℚ ((fun i => fun j : Fin N => (r i j : ℚ)) '' (R₀ : Set ι)) = H := by
        apply le_antisymm
        · rw [Submodule.span_le]
          rintro y ⟨i, hi, rfl⟩
          exact (Finset.mem_filter.mp hi).2
        · rw [Submodule.span_le]
          rintro y ⟨k, rfl⟩
          refine Submodule.subset_span ⟨idx (init k), ?_, rfl⟩
          exact Finset.mem_filter.mpr ⟨hidxR (init k), Submodule.subset_span ⟨k, rfl⟩⟩
      have hdimR0 : Module.finrank ℚ
          (Submodule.span ℚ ((fun i => fun j : Fin N => (r i j : ℚ)) '' (R₀ : Set ι))) = d := by
        rw [hspanR0]
        have hindH : LinearIndependent ℚ (fun k : Fin d => (fun j : Fin N => (r (idx (init k)) j : ℚ))) :=
          hidxInd.comp init (Fin.castSucc_injective d)
        have hspH : ∀ z (hz : z ∈ H), (⟨z, hz⟩ : H) ∈
            Submodule.span ℚ (Set.range fun k : Fin d => (⟨fun j => (r (idx (init k)) j : ℚ), Submodule.subset_span ⟨k, rfl⟩⟩ : H)) := by
          intro z hz
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
          · rintro w ⟨k, rfl⟩; exact Submodule.subset_span ⟨k, rfl⟩
          · exact Submodule.zero_mem _
          · intro a b ha hb iha ihb; exact Submodule.add_mem _ iha ihb
          · intro q a ha iha; exact Submodule.smul_mem _ q iha
        have hbH : Module.Basis (Fin d) ℚ H :=
          Module.Basis.mk (v := fun k : Fin d => (⟨fun j => (r (idx (init k)) j : ℚ), Submodule.subset_span ⟨k, rfl⟩⟩ : H))
            (LinearIndependent.of_comp H.subtype hindH)
            (fun ⟨y, hy⟩ _ => hspH y hy)
        simpa using (Module.finrank_eq_card_basis hbH)
      have hR0sub : R₀ ⊆ R := Finset.filter_subset _ R
      have hcard_sum : R₀.card + R₁.card = R.card := by
        have := Finset.card_sdiff_add_card_eq_card hR0sub
        change R₁.card + R₀.card = R.card at this
        omega
      have hR1_pos : 1 ≤ R₁.card := by
        have hmem : idx last ∈ R₁ := Finset.mem_sdiff.mpr ⟨hidxR last, fun h => hnotMem (Finset.mem_filter.mp h).2⟩
        exact Finset.card_pos.mpr ⟨idx last, hmem⟩
      have hR0_ge : d ≤ R₀.card := by
        have hinj : Function.Injective (fun k : Fin d => idx (init k)) := by
          intro k₁ k₂ heq
          dsimp only at heq
          have hfun : (fun j : Fin N => (r (idx (init k₁)) j : ℚ)) =
              (fun j : Fin N => (r (idx (init k₂)) j : ℚ)) := by rw [heq]
          exact Fin.castSucc_injective d (hidxInd.injective hfun)
        have hsub : Finset.univ.image (fun k : Fin d => idx (init k)) ⊆ R₀ := by
          intro i hi
          rcases Finset.mem_image.mp hi with ⟨k, _, rfl⟩
          exact Finset.mem_filter.mpr ⟨hidxR (init k), Submodule.subset_span ⟨k, rfl⟩⟩
        calc d = (Finset.univ : Finset (Fin d)).card := (Finset.card_fin d).symm
          _ = (Finset.univ.image (fun k : Fin d => idx (init k))).card := (Finset.card_image_of_injective _ hinj).symm
          _ ≤ R₀.card := Finset.card_le_card hsub
      have hR0_le : R₀.card ≤ d + 8 := by omega
      have hR1_le : R₁.card ≤ 9 := by omega
      have hih := ih R₀ r b hd1 (fun i hi => hne i (hR0sub hi)) hdimR0 hR0_le
      have hfac_nn : 0 ≤ 1 - (R₁.card : ℝ) / 10 := by
        have : (R₁.card : ℝ) ≤ 9 := by exact_mod_cast hR1_le
        linarith
      have hcomb := mul_le_mul_of_nonneg_left hih hfac_nn
      have hpow : (9 / 10 : ℝ) ^ (d + 1 - 1) = (9 / 10 : ℝ) ^ (d - 1) * (9 / 10 : ℝ) := by
        rw [show d + 1 - 1 = (d - 1) + 1 by omega, pow_succ]
      rw [hpow]
      have halg : (9 / 10 : ℝ) * (((9 + ((d + 1 : ℕ) : ℝ)) - (R.card : ℝ)) / 10) ≤
          (1 - (R₁.card : ℝ) / 10) * (((9 + (d : ℝ)) - (R₀.card : ℝ)) / 10) := by
        have ha : (1 : ℝ) ≤ (R₀.card : ℝ) - (d : ℝ) + 1 := by
          have : (d : ℝ) ≤ (R₀.card : ℝ) := by exact_mod_cast hR0_ge
          linarith
        have hb : (1 : ℝ) ≤ (R₁.card : ℝ) := by exact_mod_cast hR1_pos
        have hsumR : (R.card : ℝ) = (R₀.card : ℝ) + (R₁.card : ℝ) := by exact_mod_cast hcard_sum.symm
        push_cast; rw [hsumR]
        nlinarith
      have hpow_nn : 0 ≤ (9 / 10 : ℝ) ^ (d - 1) := by positivity
      calc (9 / 10 : ℝ) ^ (d - 1) * (9 / 10 : ℝ) * (((9 + ((d + 1 : ℕ) : ℝ)) - (R.card : ℝ)) / 10)
          = (9 / 10 : ℝ) ^ (d - 1) * ((9 / 10 : ℝ) * (((9 + ((d + 1 : ℕ) : ℝ)) - (R.card : ℝ)) / 10)) := by ring
        _ ≤ (9 / 10 : ℝ) ^ (d - 1) * ((1 - (R₁.card : ℝ) / 10) * (((9 + (d : ℝ)) - (R₀.card : ℝ)) / 10)) :=
            mul_le_mul_of_nonneg_left halg hpow_nn
        _ = (1 - (R₁.card : ℝ) / 10) * ((9 / 10 : ℝ) ^ (d - 1) * (((9 + (d : ℝ)) - (R₀.card : ℝ)) / 10)) := by ring
        _ ≤ (1 - (R₁.card : ℝ) / 10) * goodProb R₀ r b := hcomb
        _ ≤ goodProb R r b := hpeel

lemma case1_subtorus_bound {d : ℕ} (hd11 : 11 ≤ d) (hd19 : d ≤ 19)
    (A : Fin 19 → Fin d → ℤ) (hrows : ∀ i : Fin 19, (fun j => A i j) ≠ 0)
    (hrank : Module.finrank ℚ (Submodule.span ℚ (Set.range (fun i : Fin 19 => fun j : Fin d => (A i j : ℚ)))) = d)
    (b : Fin 19 → T1) :
    (9 / 10 : ℝ) ^ 10 * (1 / 10 : ℝ) ≤ goodProb Finset.univ A b := by
  have hdim : Module.finrank ℚ
      (Submodule.span ℚ ((fun i : Fin 19 => fun j : Fin d => (A i j : ℚ)) '' ((Finset.univ : Finset (Fin 19)) : Set (Fin 19)))) = d := by
    rw [Finset.coe_univ, Set.image_univ]; exact hrank
  have hflag := arbitrary_phase_flag_bound d Finset.univ A b (by omega) (fun i _ => hrows i) hdim (by simp; omega)
  simp only [Finset.card_univ, Fintype.card_fin] at hflag
  have hmono : ∀ k : ℕ, 1 ≤ k → k ≤ 9 →
      (9 / 10 : ℝ) ^ 10 * (1 / 10 : ℝ) ≤ (9 / 10 : ℝ) ^ (k + 9) * ((k : ℝ) / 10) := by
    intro k hk1 hk9
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; norm_num
      · have hprev := ih (by omega) (by omega)
        have hstep : (9 / 10 : ℝ) ^ (k + 9) * ((k : ℝ) / 10) ≤
            (9 / 10 : ℝ) ^ (k + 1 + 9) * (((k + 1 : ℕ) : ℝ) / 10) := by
          rw [show k + 1 + 9 = (k + 9) + 1 by omega, pow_succ]
          have hnn : 0 ≤ (9 / 10 : ℝ) ^ (k + 9) := by positivity
          have hkR : (k : ℝ) ≤ 9 := by exact_mod_cast (by omega : k ≤ 9)
          have h0 : (k : ℝ) / 10 ≤ (9 / 10 : ℝ) * ((((k + 1 : ℕ) : ℝ)) / 10) := by
            push_cast; linarith
          calc (9 / 10 : ℝ) ^ (k + 9) * ((k : ℝ) / 10)
              ≤ (9 / 10 : ℝ) ^ (k + 9) * ((9 / 10 : ℝ) * ((((k + 1 : ℕ) : ℝ)) / 10)) :=
                mul_le_mul_of_nonneg_left h0 hnn
            _ = (9 / 10 : ℝ) ^ (k + 9) * (9 / 10 : ℝ) * ((((k + 1 : ℕ) : ℝ)) / 10) := by ring
        exact le_trans hprev hstep
  have hsub := hmono (d - 10) (by omega) (by omega)
  have heq1 : (d - 10) + 9 = d - 1 := by omega
  have heq2 : ((d - 10 : ℕ) : ℝ) = (9 + (d : ℝ)) - 19 := by
    rw [Nat.cast_sub (by omega : 10 ≤ d)]; push_cast; ring
  rw [heq1, heq2] at hsub
  exact le_trans hsub hflag

/-! ### Section 6: Base Case `d = 1` (10 Rows at Zero Phase via Tent Overlap) -/

lemma pairwise_bad_overlap (c₁ c₂ : ℤ) :
    (1 / 400 : ℝ) ≤ ∫ t : T1, badSetT.indicator (fun _ => (1 : ℝ)) (c₁ • t) *
      badSetT.indicator (fun _ => (1 : ℝ)) (c₂ • t) := by
  let J := halfBadSetT
  let h : T1 → T1 → ℝ := fun u v =>
    ∫ t : T1, J.indicator (fun _ => (1 : ℝ)) (u - c₁ • t) *
      J.indicator (fun _ => (1 : ℝ)) (v - c₂ • t)
  let f1_3 : (T1 × T1) × T1 → T1 := fun p => p.1.1 - c₁ • p.2
  let f2_3 : (T1 × T1) × T1 → T1 := fun p => p.1.2 - c₂ • p.2
  have hm1_3 : Measurable f1_3 := by fun_prop
  have hm2_3 : Measurable f2_3 := by fun_prop
  have hmeas_prod : Measurable (fun p : (T1 × T1) × T1 =>
      J.indicator (fun _ => (1 : ℝ)) (p.1.1 - c₁ • p.2) *
        J.indicator (fun _ => (1 : ℝ)) (p.1.2 - c₂ • p.2)) :=
    ((measurable_const.indicator measurableSet_halfBadSetT).comp hm1_3).mul
      ((measurable_const.indicator measurableSet_halfBadSetT).comp hm2_3)
  have hint_3 : Integrable (fun p : (T1 × T1) × T1 =>
      J.indicator (fun _ => (1 : ℝ)) (p.1.1 - c₁ • p.2) *
        J.indicator (fun _ => (1 : ℝ)) (p.1.2 - c₂ • p.2))
      (((volume : Measure T1).prod (volume : Measure T1)).prod (volume : Measure T1)) := by
    have heq : (fun p : (T1 × T1) × T1 =>
        J.indicator (fun _ => (1 : ℝ)) (p.1.1 - c₁ • p.2) *
          J.indicator (fun _ => (1 : ℝ)) (p.1.2 - c₂ • p.2)) =
        ((f1_3 ⁻¹' J) ∩ (f2_3 ⁻¹' J)).indicator (fun _ => (1 : ℝ)) := by
      ext p; by_cases h1 : f1_3 p ∈ J <;> by_cases h2 : f2_3 p ∈ J <;>
        simp [h1, h2, f1_3, f2_3]
    rw [heq]
    exact (integrable_const (1 : ℝ)).indicator
      ((measurableSet_halfBadSetT.preimage hm1_3).inter (measurableSet_halfBadSetT.preimage hm2_3))
  have havg_h : ∫ p : T1 × T1, h p.1 p.2 = 1 / 400 := by
    change ∫ p : T1 × T1, ∫ t : T1,
      (fun q : (T1 × T1) × T1 => J.indicator (fun _ => (1 : ℝ)) (q.1.1 - c₁ • q.2) *
        J.indicator (fun _ => (1 : ℝ)) (q.1.2 - c₂ • q.2)) (p, t) = 1 / 400
    rw [integral_integral_swap hint_3]
    have hinner : ∀ t : T1, ∫ p : T1 × T1,
        J.indicator (fun _ => (1 : ℝ)) (p.1 - c₁ • t) *
          J.indicator (fun _ => (1 : ℝ)) (p.2 - c₂ • t) = 1 / 400 := by
      intro t
      have hmul := integral_prod_mul
        (μ := (volume : Measure T1)) (ν := (volume : Measure T1))
        (fun u : T1 => J.indicator (fun _ => (1 : ℝ)) (u - c₁ • t))
        (fun v : T1 => J.indicator (fun _ => (1 : ℝ)) (v - c₂ • t))
      refine hmul.trans ?_
      have h1 : ∫ u : T1, J.indicator (fun _ => (1 : ℝ)) (u - c₁ • t) = 1 / 20 := by
        simpa [sub_eq_add_neg] using
          (integral_add_right_eq_self (μ := (volume : Measure T1))
            (J.indicator (fun _ => (1 : ℝ))) (-(c₁ • t))).trans integral_halfBadSetT
      have h2 : ∫ v : T1, J.indicator (fun _ => (1 : ℝ)) (v - c₂ • t) = 1 / 20 := by
        simpa [sub_eq_add_neg] using
          (integral_add_right_eq_self (μ := (volume : Measure T1))
            (J.indicator (fun _ => (1 : ℝ))) (-(c₂ • t))).trans integral_halfBadSetT
      rw [h1, h2]; norm_num
    simp_rw [hinner]; simp
  have hh_meas : Measurable (fun p : T1 × T1 => h p.1 p.2) :=
    hmeas_prod.stronglyMeasurable.integral_prod_right'.measurable
  have hh_bd : ∀ p : T1 × T1, 0 ≤ h p.1 p.2 ∧ h p.1 p.2 ≤ 1 := by
    intro p
    constructor
    · exact integral_nonneg fun t => mul_nonneg
        (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
        (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    · calc h p.1 p.2 ≤ ∫ _ : T1, (1 : ℝ) := integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun t => mul_nonneg
              (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
              (Set.indicator_nonneg (fun _ _ => zero_le_one) _))
            (integrable_const 1)
            (Filter.Eventually.of_forall fun t => by
              have h1 : J.indicator (fun _ => (1 : ℝ)) (p.1 - c₁ • t) ≤ 1 := by
                by_cases hx : p.1 - c₁ • t ∈ J <;> simp [hx]
              have h2 : J.indicator (fun _ => (1 : ℝ)) (p.2 - c₂ • t) ≤ 1 := by
                by_cases hx : p.2 - c₂ • t ∈ J <;> simp [hx]
              nlinarith [Set.indicator_nonneg (fun _ _ => (zero_le_one : (0 : ℝ) ≤ 1)) (p.1 - c₁ • t) (s := J),
                Set.indicator_nonneg (fun _ _ => (zero_le_one : (0 : ℝ) ≤ 1)) (p.2 - c₂ • t) (s := J)])
        _ = 1 := by simp
  have hcs : (1 / 400 : ℝ) ^ 2 ≤ ∫ p : T1 × T1, (h p.1 p.2) ^ 2 := by
    have hnn : 0 ≤ ∫ p : T1 × T1, (h p.1 p.2 - 1 / 400) ^ 2 :=
      integral_nonneg fun _ => sq_nonneg _
    have hexp : (fun p : T1 × T1 => (h p.1 p.2 - 1 / 400) ^ 2) =
        fun p => ((h p.1 p.2) ^ 2 - (2 / 400) * h p.1 p.2) + (1 / 400) ^ 2 := by
      ext p; ring
    rw [hexp] at hnn
    have hi1 : Integrable (fun p : T1 × T1 => (h p.1 p.2) ^ 2) volume :=
      Integrable.of_bound (hh_meas.pow_const 2).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [(hh_bd p).1, (hh_bd p).2])
    have hi2 : Integrable (fun p : T1 × T1 => (2 / 400 : ℝ) * h p.1 p.2) volume :=
      Integrable.const_mul (Integrable.of_bound hh_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hh_bd p).1]; exact (hh_bd p).2)) _
    have hi12 : Integrable (fun p : T1 × T1 => (h p.1 p.2) ^ 2 - (2 / 400 : ℝ) * h p.1 p.2) volume :=
      hi1.sub hi2
    have hi3 : Integrable (fun _ : T1 × T1 => (1 / 400 : ℝ) ^ 2) volume := integrable_const _
    rw [integral_add hi12 hi3, integral_sub hi1 hi2, integral_const_mul, havg_h,
      integral_const, smul_eq_mul] at hnn
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_mul] at hnn
    linarith
  have hsq_eq : ∫ p : T1 × T1, (h p.1 p.2) ^ 2 =
      ∫ q : T1 × T1,
        (∫ u : T1, J.indicator (fun _ => (1 : ℝ)) (u - c₁ • q.1) *
          J.indicator (fun _ => (1 : ℝ)) (u - c₁ • q.2)) *
        (∫ v : T1, J.indicator (fun _ => (1 : ℝ)) (v - c₂ • q.1) *
          J.indicator (fun _ => (1 : ℝ)) (v - c₂ • q.2)) := by
    have hpt_sq : ∀ p : T1 × T1, (h p.1 p.2) ^ 2 =
        ∫ q : T1 × T1,
          (J.indicator (fun _ => (1 : ℝ)) (p.1 - c₁ • q.1) *
            J.indicator (fun _ => (1 : ℝ)) (p.1 - c₁ • q.2)) *
          (J.indicator (fun _ => (1 : ℝ)) (p.2 - c₂ • q.1) *
            J.indicator (fun _ => (1 : ℝ)) (p.2 - c₂ • q.2)) := by
      intro p
      have hmul := (integral_prod_mul
        (μ := (volume : Measure T1)) (ν := (volume : Measure T1))
        (fun s : T1 => J.indicator (fun _ => (1 : ℝ)) (p.1 - c₁ • s) * J.indicator (fun _ => (1 : ℝ)) (p.2 - c₂ • s))
        (fun t : T1 => J.indicator (fun _ => (1 : ℝ)) (p.1 - c₁ • t) * J.indicator (fun _ => (1 : ℝ)) (p.2 - c₂ • t))).symm
      rw [sq]; refine hmul.trans ?_
      refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_); ring
    simp_rw [hpt_sq]
    let f1_4 : (T1 × T1) × (T1 × T1) → T1 := fun x => x.1.1 - c₁ • x.2.1
    let f2_4 : (T1 × T1) × (T1 × T1) → T1 := fun x => x.1.1 - c₁ • x.2.2
    let f3_4 : (T1 × T1) × (T1 × T1) → T1 := fun x => x.1.2 - c₂ • x.2.1
    let f4_4 : (T1 × T1) × (T1 × T1) → T1 := fun x => x.1.2 - c₂ • x.2.2
    have h1_4 : Measurable f1_4 := by fun_prop
    have h2_4 : Measurable f2_4 := by fun_prop
    have h3_4 : Measurable f3_4 := by fun_prop
    have h4_4 : Measurable f4_4 := by fun_prop
    have hint_4 : Integrable (Function.uncurry fun (p q : T1 × T1) =>
        (J.indicator (fun _ => (1 : ℝ)) (p.1 - c₁ • q.1) *
          J.indicator (fun _ => (1 : ℝ)) (p.1 - c₁ • q.2)) *
        (J.indicator (fun _ => (1 : ℝ)) (p.2 - c₂ • q.1) *
          J.indicator (fun _ => (1 : ℝ)) (p.2 - c₂ • q.2)))
        ((volume : Measure (T1 × T1)).prod (volume : Measure (T1 × T1))) := by
      have heq : (Function.uncurry fun (p q : T1 × T1) =>
          (J.indicator (fun _ => (1 : ℝ)) (p.1 - c₁ • q.1) *
            J.indicator (fun _ => (1 : ℝ)) (p.1 - c₁ • q.2)) *
          (J.indicator (fun _ => (1 : ℝ)) (p.2 - c₂ • q.1) *
            J.indicator (fun _ => (1 : ℝ)) (p.2 - c₂ • q.2))) =
          (((f1_4 ⁻¹' J) ∩ (f2_4 ⁻¹' J)) ∩ ((f3_4 ⁻¹' J) ∩ (f4_4 ⁻¹' J))).indicator (fun _ => (1 : ℝ)) := by
        ext x
        have hcomp : ∀ (f : (T1 × T1) × (T1 × T1) → T1),
            J.indicator (fun _ => (1 : ℝ)) (f x) = (f ⁻¹' J).indicator (fun _ => (1 : ℝ)) x := fun f => by
          by_cases h : f x ∈ J <;> simp [h]
        change (J.indicator (fun _ => (1 : ℝ)) (f1_4 x) * J.indicator (fun _ => (1 : ℝ)) (f2_4 x)) *
            (J.indicator (fun _ => (1 : ℝ)) (f3_4 x) * J.indicator (fun _ => (1 : ℝ)) (f4_4 x)) = _
        rw [hcomp f1_4, hcomp f2_4, hcomp f3_4, hcomp f4_4,
          indicator_mul_indicator_one, indicator_mul_indicator_one, indicator_mul_indicator_one]
      rw [heq]
      exact (integrable_const (1 : ℝ)).indicator
        (((measurableSet_halfBadSetT.preimage h1_4).inter (measurableSet_halfBadSetT.preimage h2_4)).inter
          ((measurableSet_halfBadSetT.preimage h3_4).inter (measurableSet_halfBadSetT.preimage h4_4)))
    rw [integral_integral_swap hint_4]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    exact integral_prod_mul (μ := (volume : Measure T1)) (ν := (volume : Measure T1))
      (fun u : T1 => J.indicator (fun _ => (1 : ℝ)) (u - c₁ • q.1) * J.indicator (fun _ => (1 : ℝ)) (u - c₁ • q.2))
      (fun v : T1 => J.indicator (fun _ => (1 : ℝ)) (v - c₂ • q.1) * J.indicator (fun _ => (1 : ℝ)) (v - c₂ • q.2))
  have hconv_le : ∀ x y : T1,
      ∫ u : T1, J.indicator (fun _ => (1 : ℝ)) (u - x) * J.indicator (fun _ => (1 : ℝ)) (u - y) ≤
      (1 / 20 : ℝ) * badSetT.indicator (fun _ => (1 : ℝ)) (y - x) := by
    intro x y
    by_cases hmem : y - x ∈ badSetT
    · rw [Set.indicator_of_mem hmem, mul_one]
      calc ∫ u : T1, J.indicator (fun _ => (1 : ℝ)) (u - x) * J.indicator (fun _ => (1 : ℝ)) (u - y)
          ≤ ∫ u : T1, J.indicator (fun _ => (1 : ℝ)) (u - x) := by
            apply integral_mono_of_nonneg
            · exact Filter.Eventually.of_forall fun u => mul_nonneg
                (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
                (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
            · exact ((integrable_const (1 : ℝ)).indicator measurableSet_halfBadSetT).comp_sub_right x
            · exact Filter.Eventually.of_forall fun u => by
                have h2 : J.indicator (fun _ => (1 : ℝ)) (u - y) ≤ 1 := by
                  by_cases hu : u - y ∈ J <;> simp [hu]
                nlinarith [Set.indicator_nonneg (fun _ _ => (zero_le_one : (0 : ℝ) ≤ 1)) (u - x) (s := J)]
        _ = 1 / 20 := by
            simpa [sub_eq_add_neg] using
              (integral_add_right_eq_self (μ := (volume : Measure T1))
                (J.indicator (fun _ => (1 : ℝ))) (-x)).trans integral_halfBadSetT
    · rw [Set.indicator_of_notMem hmem, mul_zero]
      have hzero : ∀ u : T1, J.indicator (fun _ => (1 : ℝ)) (u - x) *
          J.indicator (fun _ => (1 : ℝ)) (u - y) = 0 := by
        intro u
        by_cases h1 : u - x ∈ J
        · by_cases h2 : u - y ∈ J
          · exfalso
            have hge : 1 / 20 ≤ rhoC (y - x) := not_lt.mp hmem
            have htri : rhoC (y - x) ≤ rhoC (u - x) + rhoC (u - y) := by
              have heq : y - x = (u - x) - (u - y) := by abel
              rw [heq]; exact rhoC_sub_le _ _
            have hlt1 : rhoC (u - x) < 1 / 40 := h1
            have hlt2 : rhoC (u - y) < 1 / 40 := h2
            linarith
          · rw [Set.indicator_of_notMem h2, mul_zero]
        · rw [Set.indicator_of_notMem h1, zero_mul]
      simp [hzero]
  have hupper : ∫ p : T1 × T1, (h p.1 p.2) ^ 2 ≤
      (1 / 400 : ℝ) * ∫ t : T1, badSetT.indicator (fun _ => (1 : ℝ)) (c₁ • t) *
        badSetT.indicator (fun _ => (1 : ℝ)) (c₂ • t) := by
    rw [hsq_eq]
    have hle_q : ∀ q : T1 × T1,
        (∫ u : T1, J.indicator (fun _ => (1 : ℝ)) (u - c₁ • q.1) *
          J.indicator (fun _ => (1 : ℝ)) (u - c₁ • q.2)) *
        (∫ v : T1, J.indicator (fun _ => (1 : ℝ)) (v - c₂ • q.1) *
          J.indicator (fun _ => (1 : ℝ)) (v - c₂ • q.2)) ≤
        (1 / 400 : ℝ) * (badSetT.indicator (fun _ => (1 : ℝ)) (c₁ • (q.2 - q.1)) *
          badSetT.indicator (fun _ => (1 : ℝ)) (c₂ • (q.2 - q.1))) := by
      intro q
      have h1 := hconv_le (c₁ • q.1) (c₁ • q.2)
      have h2 := hconv_le (c₂ • q.1) (c₂ • q.2)
      rw [← smul_sub] at h1 h2
      have hnn1 : 0 ≤ ∫ u : T1, J.indicator (fun _ => (1 : ℝ)) (u - c₁ • q.1) *
          J.indicator (fun _ => (1 : ℝ)) (u - c₁ • q.2) :=
        integral_nonneg fun _ => mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
          (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      have hnn2 : 0 ≤ ∫ v : T1, J.indicator (fun _ => (1 : ℝ)) (v - c₂ • q.1) *
          J.indicator (fun _ => (1 : ℝ)) (v - c₂ • q.2) :=
        integral_nonneg fun _ => mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
          (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      calc _ ≤ ((1 / 20 : ℝ) * badSetT.indicator (fun _ => (1 : ℝ)) (c₁ • (q.2 - q.1))) *
              ((1 / 20 : ℝ) * badSetT.indicator (fun _ => (1 : ℝ)) (c₂ • (q.2 - q.1))) :=
            mul_le_mul h1 h2 hnn2 (mul_nonneg (by norm_num) (Set.indicator_nonneg (fun _ _ => zero_le_one) _))
        _ = (1 / 400 : ℝ) * (badSetT.indicator (fun _ => (1 : ℝ)) (c₁ • (q.2 - q.1)) *
              badSetT.indicator (fun _ => (1 : ℝ)) (c₂ • (q.2 - q.1))) := by ring
    let g1 : T1 × T1 → T1 := fun q => c₁ • (q.2 - q.1)
    let g2 : T1 × T1 → T1 := fun q => c₂ • (q.2 - q.1)
    have hm1 : Measurable g1 := by fun_prop
    have hm2 : Measurable g2 := by fun_prop
    have hint_pair : Integrable (fun q : T1 × T1 =>
        badSetT.indicator (fun _ => (1 : ℝ)) (c₁ • (q.2 - q.1)) *
          badSetT.indicator (fun _ => (1 : ℝ)) (c₂ • (q.2 - q.1)))
        ((volume : Measure T1).prod (volume : Measure T1)) := by
      have heq : (fun q : T1 × T1 =>
          badSetT.indicator (fun _ => (1 : ℝ)) (c₁ • (q.2 - q.1)) *
            badSetT.indicator (fun _ => (1 : ℝ)) (c₂ • (q.2 - q.1))) =
          ((g1 ⁻¹' badSetT) ∩ (g2 ⁻¹' badSetT)).indicator (fun _ => (1 : ℝ)) := by
        ext q; by_cases h1 : g1 q ∈ badSetT <;> by_cases h2 : g2 q ∈ badSetT <;>
          simp [h1, h2, g1, g2]
      rw [heq]
      exact (integrable_const (1 : ℝ)).indicator
        ((measurableSet_badSetT.preimage hm1).inter (measurableSet_badSetT.preimage hm2))
    have hint_rhs : Integrable (fun q : T1 × T1 =>
        (1 / 400 : ℝ) * (badSetT.indicator (fun _ => (1 : ℝ)) (c₁ • (q.2 - q.1)) *
          badSetT.indicator (fun _ => (1 : ℝ)) (c₂ • (q.2 - q.1)))) volume :=
      hint_pair.const_mul _
    calc ∫ q : T1 × T1,
          (∫ u : T1, J.indicator (fun _ => (1 : ℝ)) (u - c₁ • q.1) *
            J.indicator (fun _ => (1 : ℝ)) (u - c₁ • q.2)) *
          (∫ v : T1, J.indicator (fun _ => (1 : ℝ)) (v - c₂ • q.1) *
            J.indicator (fun _ => (1 : ℝ)) (v - c₂ • q.2))
        ≤ ∫ q : T1 × T1, (1 / 400 : ℝ) *
            (badSetT.indicator (fun _ => (1 : ℝ)) (c₁ • (q.2 - q.1)) *
              badSetT.indicator (fun _ => (1 : ℝ)) (c₂ • (q.2 - q.1))) :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun q => mul_nonneg
            (integral_nonneg fun _ => mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
              (Set.indicator_nonneg (fun _ _ => zero_le_one) _))
            (integral_nonneg fun _ => mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
              (Set.indicator_nonneg (fun _ _ => zero_le_one) _)))
            hint_rhs (Filter.Eventually.of_forall hle_q)
      _ = (1 / 400 : ℝ) * ∫ q : T1 × T1,
            badSetT.indicator (fun _ => (1 : ℝ)) (c₁ • (q.2 - q.1)) *
              badSetT.indicator (fun _ => (1 : ℝ)) (c₂ • (q.2 - q.1)) := integral_const_mul _ _
      _ = (1 / 400 : ℝ) * ∫ t : T1, badSetT.indicator (fun _ => (1 : ℝ)) (c₁ • t) *
            badSetT.indicator (fun _ => (1 : ℝ)) (c₂ • t) := by
          congr 1
          change ∫ q : T1 × T1,
            badSetT.indicator (fun _ => (1 : ℝ)) (c₁ • (q.2 - q.1)) *
              badSetT.indicator (fun _ => (1 : ℝ)) (c₂ • (q.2 - q.1)) ∂(volume.prod volume) = _
          rw [MeasureTheory.integral_prod _ hint_pair]
          have hsh : ∀ x : T1, ∫ y : T1,
              badSetT.indicator (fun _ => (1 : ℝ)) (c₁ • (y - x)) *
                badSetT.indicator (fun _ => (1 : ℝ)) (c₂ • (y - x)) =
              ∫ t : T1, badSetT.indicator (fun _ => (1 : ℝ)) (c₁ • t) *
                badSetT.indicator (fun _ => (1 : ℝ)) (c₂ • t) := fun x => by
            simpa [sub_eq_add_neg] using integral_add_right_eq_self (μ := (volume : Measure T1))
              (fun t : T1 => badSetT.indicator (fun _ => (1 : ℝ)) (c₁ • t) *
                badSetT.indicator (fun _ => (1 : ℝ)) (c₂ • t)) (-x)
          simp_rw [hsh]; simp
  nlinarith

lemma ten_rows_dim1_zero_phase (c : Fin 10 → ℤ) (hc : ∀ i, c i ≠ 0) :
    (9 / 400 : ℝ) ≤ ∫ t : T1, ({t : T1 | ∀ i : Fin 10, c i • t ∈ goodSetT}).indicator (fun _ => (1 : ℝ)) t := by
  let G10 : Set T1 := {t : T1 | ∀ i : Fin 10, c i • t ∈ goodSetT}
  let b : Fin 10 → T1 → ℝ := fun i t => badSetT.indicator (fun _ => (1 : ℝ)) (c i • t)
  have hpt : ∀ t : T1,
      ((10 : ℝ) - 10 * (∑ i : Fin 10, b i t)) +
        ∑ i : Fin 10, ∑ j ∈ Finset.univ.erase i, b i t * b j t ≤
      10 * G10.indicator (fun _ => (1 : ℝ)) t := by
    intro t
    set n : ℕ := (Finset.univ.filter fun i : Fin 10 => c i • t ∈ badSetT).card
    have hsum_eq : ∑ i : Fin 10, b i t = (n : ℝ) := by
      simp only [b, n]
      rw [Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl; intro i _
      by_cases h : c i • t ∈ badSetT <;> simp [h]
    have hpair_eq : ∑ i : Fin 10, ∑ j ∈ Finset.univ.erase i, b i t * b j t =
        (n : ℝ) * ((n : ℝ) - 1) := by
      have hsq : (∑ i : Fin 10, b i t) ^ 2 =
          (∑ i : Fin 10, (b i t) ^ 2) + ∑ i : Fin 10, ∑ j ∈ Finset.univ.erase i, b i t * b j t := by
        rw [sq, Finset.sum_mul]
        have hsplit : ∀ i : Fin 10, b i t * ∑ j : Fin 10, b j t =
            (b i t) ^ 2 + ∑ j ∈ Finset.univ.erase i, b i t * b j t := by
          intro i
          rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), sq]
        simp_rw [hsplit, Finset.sum_add_distrib]
      have hbi2 : ∀ i : Fin 10, (b i t) ^ 2 = b i t := by
        intro i; simp only [b]
        by_cases h : c i • t ∈ badSetT <;> simp [h]
      simp_rw [hbi2, hsum_eq] at hsq
      linarith
    rw [hsum_eq, hpair_eq]
    have hn10 : n ≤ 10 := by
      calc n ≤ (Finset.univ : Finset (Fin 10)).card := Finset.card_filter_le _ _
        _ = 10 := Finset.card_fin 10
    by_cases hn0 : n = 0
    · have hgood : t ∈ G10 := by
        intro i
        have hnot : c i • t ∉ badSetT := by
          intro hbad
          have hpos : 0 < n := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hbad⟩⟩
          omega
        change 1 / 20 ≤ rhoC (c i • t)
        exact not_lt.mp hnot
      rw [Set.indicator_of_mem hgood, hn0]; norm_num
    · have hngood : t ∉ G10 := by
        intro hgood
        have hemp : (Finset.univ.filter fun i : Fin 10 => c i • t ∈ badSetT) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro i _
          have hge : 1 / 20 ≤ rhoC (c i • t) := hgood i
          exact not_lt.mpr hge
        exact hn0 (by simp [n, hemp])
      rw [Set.indicator_of_notMem hngood, mul_zero]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hn10R : (n : ℝ) ≤ 10 := by exact_mod_cast hn10
      nlinarith
  have hi_b : ∀ i : Fin 10, Integrable (b i) volume := fun i => by
    have heq : b i = ((fun t : T1 => c i • t) ⁻¹' badSetT).indicator (fun _ => (1 : ℝ)) := by
      ext t; simp only [b]; by_cases h : c i • t ∈ badSetT <;> simp [h]
    rw [heq]
    exact integrable_indicator_one (measurableSet_badSetT.preimage (continuous_zsmul (c i)).measurable)
  have hi_bb : ∀ i j : Fin 10, Integrable (fun t => b i t * b j t) volume := fun i j => by
    have heq : (fun t : T1 => b i t * b j t) =
        (((fun t : T1 => c i • t) ⁻¹' badSetT) ∩ ((fun t : T1 => c j • t) ⁻¹' badSetT)).indicator
          (fun _ => (1 : ℝ)) := by
      ext t; simp only [b]
      by_cases h1 : c i • t ∈ badSetT <;> by_cases h2 : c j • t ∈ badSetT <;> simp [h1, h2]
    rw [heq]
    exact integrable_indicator_one
      ((measurableSet_badSetT.preimage (continuous_zsmul (c i)).measurable).inter
        (measurableSet_badSetT.preimage (continuous_zsmul (c j)).measurable))
  have hS : MeasurableSet G10 := by
    have heq : G10 = ⋂ i : Fin 10, {t : T1 | c i • t ∈ goodSetT} := by ext t; simp [G10]
    rw [heq]
    exact MeasurableSet.iInter fun i => measurableSet_goodSetT.preimage (continuous_zsmul (c i)).measurable
  have hi_rhs : Integrable (fun t : T1 => 10 * G10.indicator (fun _ => (1 : ℝ)) t) volume :=
    (integrable_indicator_one hS).const_mul 10
  have hi_sum_b : Integrable (fun t : T1 => 10 * ∑ i : Fin 10, b i t) volume :=
    (integrable_sum_finset Finset.univ b fun i _ => hi_b i).const_mul 10
  have hi_lhs1 : Integrable (fun t : T1 => (10 : ℝ) - 10 * ∑ i : Fin 10, b i t) volume :=
    (integrable_const (10 : ℝ)).sub hi_sum_b
  have hi_lhs2 : Integrable (fun t : T1 => ∑ i : Fin 10, ∑ j ∈ Finset.univ.erase i, b i t * b j t) volume :=
    integrable_sum_finset _ _ fun i _ => integrable_sum_finset _ _ fun j _ => hi_bb i j
  have hi_lhs : Integrable (fun t : T1 =>
      ((10 : ℝ) - 10 * ∑ i : Fin 10, b i t) + ∑ i : Fin 10, ∑ j ∈ Finset.univ.erase i, b i t * b j t) volume :=
    hi_lhs1.add hi_lhs2
  have hmono := integral_mono hi_lhs hi_rhs hpt
  rw [integral_add hi_lhs1 hi_lhs2, integral_sub (integrable_const (10 : ℝ)) hi_sum_b,
    integral_const, smul_eq_mul, integral_const_mul, integral_const_mul,
    integral_sum_finset Finset.univ b fun i _ => hi_b i,
    integral_sum_finset Finset.univ _ fun i _ => integrable_sum_finset _ _ fun j _ => hi_bb i j] at hmono
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_mul] at hmono
  have hsum_b : ∑ i : Fin 10, ∫ t : T1, b i t = 1 := by
    have hterm : ∀ i : Fin 10, ∫ t : T1, b i t = 1 / 10 := by
      intro i
      have hmp := measurePreserving_zsmul (c i) (hc i)
      have hmap := integral_map (f := badSetT.indicator (fun _ => (1 : ℝ)))
        hmp.measurable.aemeasurable
        (by rw [hmp.map_eq]; exact (measurable_const.indicator measurableSet_badSetT).aestronglyMeasurable)
      rw [hmp.map_eq] at hmap
      exact hmap.symm.trans integral_badSetT
    rw [Finset.sum_congr rfl fun i _ => hterm i]; norm_num
  have hsum_pair : (9 / 40 : ℝ) ≤
      ∑ i : Fin 10, ∫ t : T1, ∑ j ∈ Finset.univ.erase i, b i t * b j t := by
    have hterm : ∀ i : Fin 10,
        (9 / 400 : ℝ) ≤ ∫ t : T1, ∑ j ∈ Finset.univ.erase i, b i t * b j t := by
      intro i
      rw [integral_sum_finset _ _ fun j _ => hi_bb i j]
      calc (9 / 400 : ℝ) = ∑ _j ∈ Finset.univ.erase i, (1 / 400 : ℝ) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
            norm_num
        _ ≤ ∑ j ∈ Finset.univ.erase i, ∫ t : T1, b i t * b j t :=
            Finset.sum_le_sum fun j _ => pairwise_bad_overlap (c i) (c j)
    calc (9 / 40 : ℝ) = ∑ _i : Fin 10, (9 / 400 : ℝ) := by norm_num
      _ ≤ _ := Finset.sum_le_sum fun i _ => hterm i
  linarith

lemma ten_rows_dim1_subtorus {ι : Type*} {N : ℕ} (R : Finset ι) (r : ι → Fin N → ℤ)
    (hcard : R.card = 10) (hne : ∀ i ∈ R, r i ≠ 0)
    (hdim : Module.finrank ℚ
      (Submodule.span ℚ ((fun i => fun j : Fin N => (r i j : ℚ)) '' (R : Set ι))) = 1) :
    (9 / 400 : ℝ) ≤ goodProb R r (fun _ => 0) := by
  have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i₀, hi₀⟩ := hRne
  have hne0 : r i₀ ≠ 0 := hne i₀ hi₀
  let g : ℕ := Finset.univ.gcd fun j : Fin N => (r i₀ j).natAbs
  have hg_pos : 0 < g := by
    have hex : ∃ j₀ : Fin N, r i₀ j₀ ≠ 0 := by
      by_contra h; push Not at h; exact hne0 (funext h)
    obtain ⟨j₀, hj₀⟩ := hex
    have hdvd : g ∣ (r i₀ j₀).natAbs := Finset.gcd_dvd (Finset.mem_univ j₀)
    have hpos : 0 < (r i₀ j₀).natAbs := Int.natAbs_pos.mpr hj₀
    exact Nat.pos_of_dvd_of_pos hdvd hpos
  let v₀ : Fin N → ℤ := fun j => r i₀ j / (g : ℤ)
  have hv₀_mul : ∀ j : Fin N, (g : ℤ) * v₀ j = r i₀ j := fun j => by
    have hdvd : (g : ℤ) ∣ r i₀ j := Int.ofNat_dvd_left.mpr (Finset.gcd_dvd (Finset.mem_univ j))
    exact Int.mul_ediv_cancel' hdvd
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0; apply hne0; ext j
    rw [← hv₀_mul j, h0]; simp
  have hv₀_prim : Finset.univ.gcd (fun j : Fin N => (v₀ j).natAbs) = 1 := by
    set g' := Finset.univ.gcd (fun j : Fin N => (v₀ j).natAbs)
    have hmul_dvd : g * g' ∣ g := by
      apply Finset.dvd_gcd; intro j _
      have h1 : g' ∣ (v₀ j).natAbs := Finset.gcd_dvd (Finset.mem_univ j)
      have h2 : (r i₀ j).natAbs = g * (v₀ j).natAbs := by
        rw [← hv₀_mul j, Int.natAbs_mul, Int.natAbs_natCast]
      rw [h2]; exact Nat.mul_dvd_mul_left g h1
    have hle : g * g' ≤ g := Nat.le_of_dvd hg_pos hmul_dvd
    have hg'_pos : 0 < g' := by
      have hex : ∃ j₀ : Fin N, v₀ j₀ ≠ 0 := by
        by_contra h; push Not at h; exact hv₀_ne (funext h)
      obtain ⟨j₀, hj₀⟩ := hex
      exact Nat.pos_of_dvd_of_pos (Finset.gcd_dvd (Finset.mem_univ j₀)) (Int.natAbs_pos.mpr hj₀)
    nlinarith
  have hspan_eq : Submodule.span ℚ ((fun i => fun j : Fin N => (r i j : ℚ)) '' (R : Set ι)) =
      Submodule.span ℚ {(fun j : Fin N => (v₀ j : ℚ))} := by
    have hv₀_in : (fun j : Fin N => (v₀ j : ℚ)) ∈
        Submodule.span ℚ ((fun i => fun j : Fin N => (r i j : ℚ)) '' (R : Set ι)) := by
      have hscale : (fun j : Fin N => (v₀ j : ℚ)) = (g : ℚ)⁻¹ • (fun j : Fin N => (r i₀ j : ℚ)) := by
        ext j; simp only [Pi.smul_apply, smul_eq_mul]
        have hq : (g : ℚ) * (v₀ j : ℚ) = (r i₀ j : ℚ) := by exact_mod_cast hv₀_mul j
        have hgQ : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
        rw [← hq]; field_simp [hgQ]
      rw [hscale]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i₀, hi₀, rfl⟩)
    have hle : Submodule.span ℚ {(fun j : Fin N => (v₀ j : ℚ))} ≤
        Submodule.span ℚ ((fun i => fun j : Fin N => (r i j : ℚ)) '' (R : Set ι)) := by
      rw [Submodule.span_le, Set.singleton_subset_iff]; exact hv₀_in
    have hdim1 : Module.finrank ℚ (Submodule.span ℚ {(fun j : Fin N => (v₀ j : ℚ))}) = 1 := by
      apply finrank_span_singleton
      intro h0; apply hv₀_ne; ext j
      have := congrFun h0 j; simp only [Pi.zero_apply] at this; exact_mod_cast this
    exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [hdim1, hdim])).symm
  have hmult : ∀ i ∈ R, ∃ c : ℤ, c ≠ 0 ∧ r i = fun j => c * v₀ j := by
    intro i hi
    have hmem : (fun j : Fin N => (r i j : ℚ)) ∈ Submodule.span ℚ {(fun j : Fin N => (v₀ j : ℚ))} := by
      rw [← hspan_eq]; exact Submodule.subset_span ⟨i, hi, rfl⟩
    rcases Submodule.mem_span_singleton.mp hmem with ⟨q, hq⟩
    have hden_dvd : ∀ j : Fin N, q.den ∣ (v₀ j).natAbs := by
      intro j
      have hj : q * (v₀ j : ℚ) = (r i j : ℚ) := congrFun hq j
      have hmul_den : ((q.num : ℤ) * v₀ j : ℤ) = r i j * (q.den : ℤ) := by
        have hq' : (q.num : ℚ) * (v₀ j : ℚ) = (r i j : ℚ) * (q.den : ℚ) := by
          have := congrArg (· * (q.den : ℚ)) hj
          have hd : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
          calc (q.num : ℚ) * (v₀ j : ℚ) = q * (q.den : ℚ) * (v₀ j : ℚ) := by rw [hd]
            _ = q * (v₀ j : ℚ) * (q.den : ℚ) := by ring
            _ = (r i j : ℚ) * (q.den : ℚ) := this
        exact_mod_cast hq'
      have hdvdZ : (q.den : ℤ) ∣ (q.num : ℤ) * v₀ j := ⟨r i j, by linarith⟩
      have hdvdN : q.den ∣ q.num.natAbs * (v₀ j).natAbs := by
        rw [← Int.natAbs_mul]; exact Int.ofNat_dvd_left.mp hdvdZ
      exact (q.reduced.symm.dvd_of_dvd_mul_left hdvdN)
    have hden1 : q.den = 1 := by
      have h1 : q.den ∣ Finset.univ.gcd (fun j : Fin N => (v₀ j).natAbs) :=
        Finset.dvd_gcd fun j _ => hden_dvd j
      rw [hv₀_prim] at h1
      exact Nat.eq_one_of_dvd_one h1
    refine ⟨q.num, ?_, ?_⟩
    · intro h0
      have hq0 : q = 0 := Rat.num_eq_zero.mp h0
      rw [hq0, zero_smul] at hq
      exact hne i hi (funext fun j => by
        have := congrFun hq j; simp only [Pi.zero_apply] at this; exact_mod_cast this.symm)
    · ext j
      have hj : q * (v₀ j : ℚ) = (r i j : ℚ) := congrFun hq j
      have hqnum : q = (q.num : ℚ) := by
        rw [← Rat.num_div_den q, hden1]; simp
      rw [hqnum] at hj
      exact_mod_cast hj.symm
  let e : Fin 10 ≃ R := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
  choose c hc_ne hc_eq using fun k : Fin 10 => hmult (e k).1 (e k).2
  have hmp := measurePreserving_dot v₀ hv₀_ne
  have heq_int : goodProb R r (fun _ => 0) =
      ∫ t : T1, ({t : T1 | ∀ k : Fin 10, c k • t ∈ goodSetT}).indicator (fun _ => (1 : ℝ)) t := by
    unfold goodProb
    have hpt : ∀ u : Td N,
        (goodEvent R r (fun _ => 0)).indicator (fun _ => (1 : ℝ)) u =
        ({t : T1 | ∀ k : Fin 10, c k • t ∈ goodSetT}).indicator (fun _ => (1 : ℝ))
          (∑ j : Fin N, v₀ j • u j) := by
      intro u
      have hiff : u ∈ goodEvent R r (fun _ => 0) ↔
          (∀ k : Fin 10, c k • (∑ j : Fin N, v₀ j • u j) ∈ goodSetT) := by
        constructor
        · intro h k
          have hk := h (e k).1 (e k).2
          rw [add_zero, hc_eq k] at hk
          simpa [mul_zsmul, Finset.smul_sum] using hk
        · intro h i hi
          have hk := h (e.symm ⟨i, hi⟩)
          have hek : (e (e.symm ⟨i, hi⟩)).1 = i := by simp
          have hri : r i = fun j => c (e.symm ⟨i, hi⟩) * v₀ j := by
            have := hc_eq (e.symm ⟨i, hi⟩)
            rwa [hek] at this
          rw [add_zero, hri]
          simpa [mul_zsmul, Finset.smul_sum] using hk
      by_cases h1 : u ∈ goodEvent R r (fun _ => 0)
      · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (hiff.mp h1)]
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (fun h => h1 (hiff.mpr h))]
    simp_rw [hpt]
    have hS : MeasurableSet {t : T1 | ∀ k : Fin 10, c k • t ∈ goodSetT} := by
      have : {t : T1 | ∀ k : Fin 10, c k • t ∈ goodSetT} =
          ⋂ k : Fin 10, {t : T1 | c k • t ∈ goodSetT} := by ext t; simp
      rw [this]
      exact MeasurableSet.iInter fun k => measurableSet_goodSetT.preimage (continuous_zsmul (c k)).measurable
    have hmap := integral_map
      (f := ({t : T1 | ∀ k : Fin 10, c k • t ∈ goodSetT}).indicator (fun _ => (1 : ℝ)))
      hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact (measurable_const.indicator hS).aestronglyMeasurable)
    rw [hmp.map_eq] at hmap
    exact hmap.symm
  rw [heq_int]
  exact ten_rows_dim1_zero_phase c hc_ne


end Conjectures.LonelyRunner.ShortRelationsLowerDensityProof
