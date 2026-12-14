import Mathlib

namespace MinkowskiLinearForms

open MeasureTheory Submodule in
lemma core (d : ℕ) (hd : 1 ≤ d) (K : Set (Fin d → ℝ)) (hconv : Convex ℝ K)
    (hsymm : ∀ x ∈ K, -x ∈ K)
    (h : (IsCompact K ∧ (2 : ENNReal) ^ d ≤ volume K) ∨ (2 : ENNReal) ^ d < volume K) :
    ∃ v : Fin d → ℤ, v ≠ 0 ∧ (fun i => (v i : ℝ)) ∈ K := by
  have : NeZero d := ⟨by omega⟩
  let b : Module.Basis (Fin d) ℝ (Fin d → ℝ) := Pi.basisFun ℝ (Fin d)
  let L : AddSubgroup (Fin d → ℝ) := (span ℤ (Set.range b)).toAddSubgroup
  have hfund : IsAddFundamentalDomain L (ZSpan.fundamentalDomain b) volume :=
    ZSpan.isAddFundamentalDomain' b volume
  have : Countable L := by
    change Countable (span ℤ (Set.range b))
    infer_instance
  have : DiscreteTopology L := by
    change DiscreteTopology (span ℤ (Set.range b))
    infer_instance
  have hF : volume (ZSpan.fundamentalDomain b) = 1 := by
    rw [ZSpan.fundamentalDomain_pi_basisFun, volume_pi, Measure.pi_pi]
    simp [Real.volume_Ico]
  have hx : ∃ x : L, x ≠ 0 ∧ ((x : L) : Fin d → ℝ) ∈ K := by
    rcases h with ⟨hc, h⟩ | h
    · exact exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure hfund hsymm hconv hc
        (by rw [hF, one_mul, Module.finrank_fin_fun]; exact h)
    · exact exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure hfund hsymm hconv
        (by rw [hF, one_mul, Module.finrank_fin_fun]; exact h)
  obtain ⟨x, hx0, hxK⟩ := hx
  have hmem : ((x : L) : Fin d → ℝ) ∈ span ℤ (Set.range b) :=
    (Submodule.mem_toAddSubgroup _).mp x.2
  have hint : ∀ i, ∃ y : ℤ, (y : ℝ) = ((x : L) : Fin d → ℝ) i := by
    intro i
    obtain ⟨y, hy⟩ := (b.mem_span_iff_repr_mem ℤ _).mp hmem i
    refine ⟨y, ?_⟩
    simpa [b, Pi.basisFun_repr] using hy
  choose v hv using hint
  refine ⟨v, ?_, ?_⟩
  · intro hv0
    apply hx0
    apply Subtype.ext
    funext i
    rw [← hv i, hv0]
    simp
  · have hfun : (fun i => (v i : ℝ)) = ((x : L) : Fin d → ℝ) := funext hv
    rw [hfun]
    exact hxK

open MeasureTheory in
lemma main (n : ℕ) (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (hc : ∀ i, 0 < c i) (hdet : |A.det| ≤ ∏ i, c i) :
    ∃ x : Fin n → ℤ, (∃ i, x i ≠ 0) ∧ ∀ i, |∑ j, A i j * (x j : ℝ)| ≤ c i := by
  set f : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := Matrix.toLin' A with hf
  set box : Set (Fin n → ℝ) := Set.pi Set.univ (fun i => Set.Icc (-c i) (c i)) with hbox
  have hmem : ∀ x : Fin n → ℝ, x ∈ f ⁻¹' box ↔ ∀ i, |∑ j, A i j * x j| ≤ c i := by
    intro x
    simp only [Set.mem_preimage, hbox, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc, hf,
      Matrix.toLin'_apply, Matrix.mulVec, dotProduct, abs_le]
  have hconv : Convex ℝ (f ⁻¹' box) := (convex_pi fun i _ => convex_Icc _ _).linear_preimage f
  have hsymm : ∀ x ∈ f ⁻¹' box, -x ∈ f ⁻¹' box := by
    intro x hx
    rw [hmem] at hx ⊢
    intro i
    have := hx i
    simpa [Finset.sum_neg_distrib] using this
  have hcont : Continuous f := f.continuous_of_finiteDimensional
  have key : ∃ v : Fin n → ℤ, v ≠ 0 ∧ (fun i => (v i : ℝ)) ∈ f ⁻¹' box := by
    apply core n hn _ hconv hsymm
    by_cases h0 : A.det = 0
    · right
      obtain ⟨v, hv0, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
      have hfv : f v = 0 := by rw [hf, Matrix.toLin'_apply]; exact hAv
      have hnhds : f ⁻¹' box ∈ nhds (0 : Fin n → ℝ) := by
        apply hcont.continuousAt.preimage_mem_nhds
        rw [map_zero]
        apply set_pi_mem_nhds Set.finite_univ
        intro i _
        exact Icc_mem_nhds (by simpa using hc i) (by simpa using hc i)
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
      have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      set δ := min ε (‖v‖ / 2) with hδ
      have hδpos : 0 < δ := lt_min hε (by positivity)
      have hsub : ∀ k : ℕ, Metric.ball ((k : ℝ) • v) δ ⊆ f ⁻¹' box := by
        intro k x hx
        have hx' : x - (k : ℝ) • v ∈ f ⁻¹' box := by
          apply hball
          rw [mem_ball_zero_iff, ← dist_eq_norm]
          exact lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_left _ _)
        have hfx : f (x - (k : ℝ) • v) = f x := by
          rw [map_sub, map_smul, hfv, smul_zero, sub_zero]
        rw [Set.mem_preimage] at hx' ⊢
        rwa [hfx] at hx'
      have hdisj : Pairwise (Function.onFun Disjoint
          fun k : ℕ => Metric.ball ((k : ℝ) • v) δ) := by
        intro k l hkl
        apply Metric.ball_disjoint_ball
        rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
        have h1 : (1 : ℝ) ≤ |(k : ℝ) - l| := by
          have h := Int.one_le_abs (sub_ne_zero.mpr (Nat.cast_injective.ne hkl : (k : ℤ) ≠ l))
          exact_mod_cast h
        have h2 : δ ≤ ‖v‖ / 2 := min_le_right _ _
        calc δ + δ ≤ 1 * ‖v‖ := by linarith
          _ ≤ |(k : ℝ) - l| * ‖v‖ := mul_le_mul_of_nonneg_right h1 hvn.le
      calc (2 : ENNReal) ^ n < ⊤ := by simp
        _ = ∑' _ : ℕ, volume (Metric.ball (0 : Fin n → ℝ) δ) :=
          (ENNReal.tsum_const_eq_top_of_ne_zero
            (Metric.measure_ball_pos volume _ hδpos).ne').symm
        _ = ∑' k : ℕ, volume (Metric.ball ((k : ℝ) • v) δ) := by
          simp only [Measure.addHaar_ball_center]
        _ = volume (⋃ k : ℕ, Metric.ball ((k : ℝ) • v) δ) :=
          (measure_iUnion hdisj fun k => Metric.isOpen_ball.measurableSet).symm
        _ ≤ volume (f ⁻¹' box) := measure_mono (Set.iUnion_subset hsub)
    · left
      have hboxc : IsCompact box := isCompact_univ_pi fun i => isCompact_Icc
      refine ⟨?_, ?_⟩
      · have hclosed : IsClosed (f ⁻¹' box) := hboxc.isClosed.preimage hcont
        have hg : Continuous (Matrix.toLin' A⁻¹) :=
          (Matrix.toLin' A⁻¹).continuous_of_finiteDimensional
        refine (hboxc.image hg).of_isClosed_subset hclosed ?_
        intro x hx
        refine ⟨f x, hx, ?_⟩
        simp only [hf, Matrix.toLin'_apply, Matrix.mulVec_mulVec]
        rw [Matrix.nonsing_inv_mul A (Ne.isUnit h0), Matrix.one_mulVec]
      · rw [Measure.addHaar_preimage_linearMap volume
          (by rw [hf, LinearMap.det_toLin']; exact h0), hf, LinearMap.det_toLin', hbox,
          Set.pi_univ_Icc, Real.volume_Icc_pi]
        have h1 : ∀ i, ENNReal.ofReal (c i - -c i) = ENNReal.ofReal (2 * c i) :=
          fun i => by ring_nf
        simp only [h1]
        rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by have := hc i; positivity),
          ← ENNReal.ofReal_mul (abs_nonneg _)]
        have h2 : (2 : ENNReal) ^ n = ENNReal.ofReal (2 ^ n) := by
          rw [ENNReal.ofReal_pow (by norm_num)]; simp
        rw [h2]
        apply ENNReal.ofReal_le_ofReal
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          abs_inv]
        have hpos : 0 < |A.det| := abs_pos.mpr h0
        rw [inv_mul_eq_div, le_div_iff₀ hpos]
        exact mul_le_mul_of_nonneg_left hdet (by positivity)
  obtain ⟨v, hv0, hvK⟩ := key
  refine ⟨v, ?_, (hmem _).mp hvK⟩
  by_contra hne
  push Not at hne
  exact hv0 (funext hne)

end MinkowskiLinearForms
theorem Conjectures.Goldbach.Minkowski1896LinearFormsTheorem : (letI := Classical.propDecidable;
∀ (n : ℕ), 1 ≤ n →
  ∀ (A : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ),
    (∀ i : Fin n, 0 < c i) →
    |Matrix.det A| ≤ Finset.prod Finset.univ c →
    ∃ x : Fin n → ℤ, (∃ i : Fin n, x i ≠ 0) ∧
      ∀ i : Fin n, |Finset.sum Finset.univ (fun j : Fin n => A i j * (x j : ℝ))| ≤ c i) := by
  intro n hn A c hc hdet
  exact MinkowskiLinearForms.main n hn A c hc (by convert hdet)
