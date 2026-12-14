import Mathlib

open MeasureTheory Submodule in
theorem Conjectures.Goldbach.Minkowski1896ConvexBodyLatticePointTheorem : (letI := Classical.propDecidable;
∀ d : ℕ, d ≥ 1 → ∀ K : Set (Fin d → ℝ),
  Convex ℝ K → (∀ x ∈ K, -x ∈ K) →
  MeasureTheory.volume K > ENNReal.ofReal ((2 : ℝ) ^ d) →
  ∃ v : Fin d → ℤ, v ≠ 0 ∧ (fun i => (v i : ℝ)) ∈ K) := by
  try dsimp only
  intro d _hd K hconv hsymm hvol
  let b : Module.Basis (Fin d) ℝ (Fin d → ℝ) := Pi.basisFun ℝ (Fin d)
  let L : AddSubgroup (Fin d → ℝ) := (span ℤ (Set.range b)).toAddSubgroup
  have hfund : IsAddFundamentalDomain L (ZSpan.fundamentalDomain b) volume :=
    ZSpan.isAddFundamentalDomain' b volume
  haveI : Countable L := by
    change Countable (span ℤ (Set.range b))
    infer_instance
  have hF : volume (ZSpan.fundamentalDomain b) = 1 := by
    rw [ZSpan.fundamentalDomain_pi_basisFun, volume_pi, Measure.pi_pi]
    simp [Real.volume_Ico]
  have h2 : ENNReal.ofReal ((2 : ℝ) ^ d) = (2 : ENNReal) ^ d := by
    rw [ENNReal.ofReal_pow (by norm_num)]
    simp
  have h : volume (ZSpan.fundamentalDomain b) * 2 ^ Module.finrank ℝ (Fin d → ℝ)
      < volume K := by
    rw [hF, one_mul, Module.finrank_fin_fun, ← h2]
    exact hvol
  obtain ⟨x, hx0, hxK⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure hfund hsymm hconv h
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
