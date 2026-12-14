import Conjectures.Erdos.ProgressionsPort.G0170
import Conjectures.Erdos.ProgressionsPort.G0171
import Conjectures.Erdos.ProgressionsPort.G0172

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Probability.ActualFixedSpatialUnchargedDensity
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G : Type} [Fintype G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable {U : ∀ j, Submodule ℝ (J j → ℝ)}
variable {b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
variable {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
variable {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
variable {X : Type} [Fintype X] [DecidableEq X]
variable {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable {Dmod Lrank : ℕ}
variable {spatial : Fin Lrank ↪ G}
variable {kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G}
variable {block : ∀ j, ∀ a : AllocatedDegreeActiveAxis
  (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j,a.val⟩}
variable {Tsp : Type} [Fintype Tsp]
variable {spatialEquiv : G ≃ X ⊕ (X ⊕ Tsp)} {Wsp Lsp : ℝ}
variable {physicalN : X → ℕ} {τ δslice P Pbad Ppres : ℝ}

namespace ActualFixedSpatialForecastPath

variable (path : ActualFixedSpatialForecastPath (Eout := Eout) B U b S hR hσ
  Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice P Pbad Ppres)

noncomputable def localReferencePolynomial
    (raw : PrincipalTupleIndex B (layerSamplerDegree I n) × Option Empty → ℤ)
    (j : Fin m) : AllocatedCongruenceRankOutput X Eout
      (allocatedShortAxis (I := I) U b S.value) j →
      MvPolynomial (LayerSamplerLongVariables (allocatedShortAxis (I := I) U b S.value) G B) ℤ :=
  allocatedCongruenceIntegerPolynomial (allocatedShortAxis (I := I) U b S.value) j
    path.base path.noise (allocatedReadDeck path.read)
    (fun a => allocatedReadProjection path.read ⟨j, a.val⟩)
    (samplerFrozenRaw (layerSamplerDegree I n) raw)

noncomputable def referenceBadDepth (p : ℕ) : ℕ := by
  letI := path.primeNeZero
  exact allocatedCongruenceBadDepth (allocatedShortAxis (I := I) U b S.value)
    path.noise (allocatedReadDeck path.read)
    (fun j a => allocatedReadProjection path.read ⟨j, a.val⟩)
    spatial kernel block path.primes path.exponent
    (modularForecastRankConstant m Dmod : ℝ) p

omit [Fintype Tsp] in

theorem referenceBadDepth_product_le :
    (∏ p : path.primes, p.val ^ path.referenceBadDepth p.val) ≤ path.Rbad := by
  exact path.hbad

omit [Fintype Tsp] in
theorem localReference_degree
    (raw : PrincipalTupleIndex B (layerSamplerDegree I n) × Option Empty → ℤ)
    (j : Fin m) (o : AllocatedCongruenceRankOutput X Eout
      (allocatedShortAxis (I := I) U b S.value) j) :
    (path.localReferencePolynomial raw j o).totalDegree ≤ j.val + 1 :=
  allocatedCongruenceIntegerPolynomial_degree (allocatedShortAxis (I := I) U b S.value)
    j path.base path.noise (allocatedReadDeck path.read)
    (fun a => allocatedReadProjection path.read ⟨j, a.val⟩)
    (samplerFrozenRaw (layerSamplerDegree I n) raw) o

omit [Fintype Tsp] in

theorem localReference_rank
    (raw : PrincipalTupleIndex B (layerSamplerDegree I n) × Option Empty → ℤ)
    (p : path.primes) (a : ℕ) (ha : path.referenceBadDepth p.val < a)
    (hA : a ≤ path.exponent p.val) (j : Fin m)
    (row : AllocatedCongruenceRankOutput X Eout
      (allocatedShortAxis (I := I) U b S.value) j → ZMod (p.val ^ a))
    (hunit : ∃ o, IsUnit (row o)) :
    letI := path.primeNeZero
    integerPolynomialRankProbability p.val a j.val
      (path.localReferencePolynomial raw j) row ≤
      (p.val : ℝ) ^ (-(modularForecastRankConstant m Dmod : ℝ) * a) := by
  let := path.primeNeZero
  exact allocatedCongruenceIntegerPolynomial_rank_of_good
    (allocatedShortAxis (I := I) U b S.value) path.noise (allocatedReadDeck path.read)
    (fun j a => allocatedReadProjection path.read ⟨j, a.val⟩)
    spatial kernel block path.primes (modularForecastRankConstant m Dmod : ℝ) p a
    (allocatedCongruence_largest_bad_depth_good
      (allocatedShortAxis (I := I) U b S.value) path.noise (allocatedReadDeck path.read)
      (fun j a => allocatedReadProjection path.read ⟨j, a.val⟩)
      spatial kernel block path.primes path.exponent
      (modularForecastRankConstant m Dmod : ℝ) p a ha hA)
    path.base (samplerFrozenRaw (layerSamplerDegree I n) raw) j row hunit

omit [Fintype Tsp] in

theorem localReference_integerOutput_eq
    (raw : PrincipalTupleIndex B (layerSamplerDegree I n) × Option Empty → ℤ)
    (p : path.primes)
    (x : LayerSamplerLongVariables (allocatedShortAxis (I := I) U b S.value) G B →
      ZMod (p.val ^ path.exponent p.val)) :
    integerLongPolynomialOutput path.referencePolynomial raw (p.val ^ path.exponent p.val)
      (fun v => path.origin p v + (p.val : ZMod (p.val ^ path.exponent p.val)) ^
        path.prescribed p.val * x v) =
    localPrimePowerIntegerPolynomialOutput p.val (path.exponent p.val) (path.prescribed p.val)
      (path.localReferencePolynomial raw) (path.origin p) x := by
  funext o
  exact allocatedSeparatedCongruencePolynomial_integerLongOutput
    (allocatedShortAxis (I := I) U b S.value) o.1 path.base path.noise
    (allocatedReadDeck path.read) (fun a => allocatedReadProjection path.read ⟨o.1, a.val⟩)
    o.2 raw (p.val ^ path.exponent p.val) _

omit [Fintype Tsp] in

theorem localReference_uncharged_density
    (hm : 0 < m)
    (hD : Fintype.card X + ∑ j : Fin m, (Fintype.card (Eout j) + n j) ≤ Dmod)
    (raw : PrincipalTupleIndex B (layerSamplerDegree I n) × Option Empty → ℤ)
    (p : path.primes) (hbad : path.referenceBadDepth p.val = 0)
    (hpres : path.prescribed p.val = 0)
    (z : Sigma (AllocatedCongruenceRankOutput X Eout
      (allocatedShortAxis (I := I) U b S.value)) → ZMod (p.val ^ path.exponent p.val)) :
    letI := path.primeNeZero
    let density := rationalOutputDensity
      (FiniteProbabilityWeights.uniform
        (LayerSamplerLongVariables (allocatedShortAxis (I := I) U b S.value) G B →
          ZMod (p.val ^ path.exponent p.val)))
      (localPrimePowerIntegerPolynomialOutput p.val (path.exponent p.val) (path.prescribed p.val)
        (path.localReferencePolynomial raw) (path.origin p))
      (p.val ^ path.exponent p.val) z
    |density - 1| ≤ 2 / (p.val : ℝ) ^ 2 ∧ density ≤ 1 + 2 / (p.val : ℝ) ^ 2 := by
  let := path.primeNeZero
  have hdim :
      ((Fintype.card (Sigma (AllocatedCongruenceRankOutput X Eout
        (allocatedShortAxis (I := I) U b S.value))) + 2 : ℕ) : ℝ) ≤
      modularRankDecayExponent m (modularForecastRankConstant m Dmod : ℝ) :=
    allocatedCongruenceForecastRankConstant_dimension
      (allocatedShortAxis (I := I) U b S.value) hm Dmod hD
  have hrank (a : ℕ) (ha : 0 < a) (hA : a ≤ path.exponent p.val) (j : Fin m)
      (row : AllocatedCongruenceRankOutput X Eout
        (allocatedShortAxis (I := I) U b S.value) j → ZMod (p.val ^ a))
      (hunit : ∃ o, IsUnit (row o)) :
      integerPolynomialRankProbability p.val a j.val (path.localReferencePolynomial raw j) row ≤
        (p.val : ℝ) ^ (-(modularForecastRankConstant m Dmod : ℝ) * a) :=
    path.localReference_rank raw p a (by simpa only [hbad] using ha) hA j row hunit
  have hdensity := localPrimePowerIntegerPolynomialOutput_uncharged_density hm p.val
    (path.exponent p.val) (path.prime p.val p.property)
    (modularForecastRankConstant m Dmod : ℝ) (Nat.cast_nonneg _) hdim
    (path.localReferencePolynomial raw) (path.localReference_degree raw) hrank (path.origin p) z
  simpa only [hpres, rationalOutputDensity, ← Nat.card_eq_fintype_card] using hdensity

end ActualFixedSpatialForecastPath
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.ActualFixedSpatialGoodPrimeDeletion
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

theorem retainedPrimeProduct_le_chargedProduct_mul_smallProduct
    {L : Type*} [Fintype L] (p b e : L → ℕ) (cutoff : ℕ)
    (hp : ∀ l, 1 ≤ p l) (retained : Finset L)
    (hretained : ∀ l ∈ retained, b l ≠ 0 ∨ e l ≠ 0 ∨ p l ≤ cutoff) :
    (∏ l ∈ retained, p l) ≤
      ((∏ l, p l ^ b l) * (∏ l, p l ^ e l)) *
        ∏ l ∈ Finset.univ.filter (fun l => p l ≤ cutoff), p l := by
  let w (l : L) := (p l ^ b l * p l ^ e l) * (if p l ≤ cutoff then p l else 1)
  have hw (l : L) : 1 ≤ w l := by
    dsimp only [w]
    apply one_le_mul
    · exact one_le_mul (one_le_pow₀ (hp l)) (one_le_pow₀ (hp l))
    · split_ifs
      · exact hp l
      · exact le_rfl
  have hpoint (l : L) (hl : l ∈ retained) : p l ≤ w l := by
    have hb1 : 1 ≤ p l ^ b l := one_le_pow₀ (hp l)
    have he1 : 1 ≤ p l ^ e l := one_le_pow₀ (hp l)
    dsimp only [w]
    by_cases hsmall : p l ≤ cutoff
    · simp only [hsmall, ite_true]
      exact le_mul_of_one_le_left' (one_le_mul hb1 he1)
    · simp only [hsmall, ite_false, mul_one]
      rcases hretained l hl with hb | he | hs
      · exact (le_self_pow (hp l) hb).trans (le_mul_of_one_le_right' he1)
      · exact (le_self_pow (hp l) he).trans (le_mul_of_one_le_left' hb1)
      · exact (hsmall hs).elim
  calc
    (∏ l ∈ retained, p l) ≤ ∏ l ∈ retained, w l :=
      Finset.prod_le_prod hpoint
    _ ≤ ∏ l, w l := Finset.prod_le_prod_of_subset_of_one_le
      (Finset.subset_univ _) (fun l _ _ => hw l)
    _ = ((∏ l, p l ^ b l) * (∏ l, p l ^ e l)) *
        ∏ l ∈ Finset.univ.filter (fun l => p l ≤ cutoff), p l := by
      simp only [w, Finset.prod_mul_distrib, Finset.prod_filter]

theorem retainedPrimePowerModulus_le_power_of_primeProduct
    {L : Type*} [Fintype L] (p A : L → ℕ) (retained : Finset L)
    (depth : ℕ) (hp : ∀ l, 1 ≤ p l) (hA : ∀ l ∈ retained, A l ≤ depth) :
    (∏ l ∈ retained, p l ^ A l) ≤ (∏ l ∈ retained, p l) ^ depth := by
  calc
    (∏ l ∈ retained, p l ^ A l) ≤ ∏ l ∈ retained, p l ^ depth :=
      Finset.prod_le_prod (fun l hl => pow_le_pow_right' (hp l) (hA l hl))
    _ = (∏ l ∈ retained, p l) ^ depth := Finset.prod_pow _ _ _

theorem retainedPrimePowerModulus_le_charged_cutoff
    {L : Type*} [Fintype L] (p A b e : L → ℕ) (cutoff depth : ℕ)
    (hp : ∀ l, 1 ≤ p l) (hinj : Function.Injective p)
    (retained : Finset L)
    (hretained : ∀ l ∈ retained, b l ≠ 0 ∨ e l ≠ 0 ∨ p l ≤ cutoff)
    (hA : ∀ l ∈ retained, A l ≤ depth) :
    (∏ l ∈ retained, p l ^ A l) ≤
      ((∏ l, p l ^ b l) * (∏ l, p l ^ e l) *
        (cutoff + 1) ^ (cutoff + 1)) ^ depth := by
  have hprime : (∏ l ∈ retained, p l) ≤
      (∏ l, p l ^ b l) * (∏ l, p l ^ e l) * (cutoff + 1) ^ (cutoff + 1) :=
    (retainedPrimeProduct_le_chargedProduct_mul_smallProduct
      p b e cutoff hp retained hretained).trans
        (Nat.mul_le_mul_left _ (prod_filter_le_cutoff_pow_of_injective p hinj cutoff))
  exact (retainedPrimePowerModulus_le_power_of_primeProduct
    p A retained depth hp hA).trans (pow_le_pow_left' hprime depth)

theorem retainedPrimePowerModulus_filter_le_charged_cutoff
    {L : Type*} [Fintype L] (p A b e : L → ℕ) (cutoff depth : ℕ)
    (hp : ∀ l, 1 ≤ p l) (hinj : Function.Injective p)
    (hA : ∀ l, A l ≤ depth) :
    (∏ l ∈ Finset.univ.filter (fun l => b l ≠ 0 ∨ e l ≠ 0 ∨ p l ≤ cutoff),
      p l ^ A l) ≤
      ((∏ l, p l ^ b l) * (∏ l, p l ^ e l) *
        (cutoff + 1) ^ (cutoff + 1)) ^ depth := by
  apply retainedPrimePowerModulus_le_charged_cutoff p A b e cutoff depth hp hinj
  · intro l hl
    exact (Finset.mem_filter.mp hl).2
  · intro l _
    exact hA l

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem retainedPrimePowerModulus_le_exp_charged_cutoff
    {L : Type*} [Fintype L] (p A b e : L → ℕ) (cutoff depth : ℕ)
    (hp : ∀ l, 1 ≤ p l) (hinj : Function.Injective p)
    (retained : Finset L)
    (hretained : ∀ l ∈ retained, b l ≠ 0 ∨ e l ≠ 0 ∨ p l ≤ cutoff)
    (hA : ∀ l ∈ retained, A l ≤ depth) (Pbad Ppres : ℝ)
    (hbad : ((∏ l, p l ^ b l : ℕ) : ℝ) ≤ Real.exp Pbad)
    (hpres : ((∏ l, p l ^ e l : ℕ) : ℝ) ≤ Real.exp Ppres) :
    ((∏ l ∈ retained, p l ^ A l : ℕ) : ℝ) ≤
      Real.exp ((depth : ℝ) *
        (Pbad + Ppres + ((cutoff + 1 : ℕ) : ℝ) * Real.log (cutoff + 1))) := by
  have hcharged :
      (((∏ l, p l ^ b l) * (∏ l, p l ^ e l) *
        (cutoff + 1) ^ (cutoff + 1) : ℕ) : ℝ) ≤
      Real.exp (Pbad + Ppres +
        ((cutoff + 1 : ℕ) : ℝ) * Real.log (cutoff + 1)) := by
    calc
      _ = ((∏ l, p l ^ b l : ℕ) : ℝ) * ((∏ l, p l ^ e l : ℕ) : ℝ) *
          ((cutoff + 1 : ℕ) : ℝ) ^ (cutoff + 1) := by norm_cast
      _ ≤ Real.exp Pbad * Real.exp Ppres *
          ((cutoff + 1 : ℕ) : ℝ) ^ (cutoff + 1) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hbad hpres (Nat.cast_nonneg _) (Real.exp_nonneg _))
          (by positivity)
      _ = _ := by
        rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul,
          Real.exp_log (by positivity)]
        simp only [Nat.cast_add, Nat.cast_one]
  have hnat := retainedPrimePowerModulus_le_charged_cutoff
    p A b e cutoff depth hp hinj retained hretained hA
  calc
    _ ≤ (((∏ l, p l ^ b l) * (∏ l, p l ^ e l) *
          (cutoff + 1) ^ (cutoff + 1) : ℕ) : ℝ) ^ depth := by
      exact_mod_cast hnat
    _ ≤ Real.exp (Pbad + Ppres +
          ((cutoff + 1 : ℕ) : ℝ) * Real.log (cutoff + 1)) ^ depth :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hcharged depth
    _ = _ := (Real.exp_nat_mul _ depth).symm

theorem retainedPrimePowerModulus_filter_le_exp_charged_cutoff
    {L : Type*} [Fintype L] (p A b e : L → ℕ) (cutoff depth : ℕ)
    (hp : ∀ l, 1 ≤ p l) (hinj : Function.Injective p)
    (hA : ∀ l, A l ≤ depth) (Pbad Ppres : ℝ)
    (hbad : ((∏ l, p l ^ b l : ℕ) : ℝ) ≤ Real.exp Pbad)
    (hpres : ((∏ l, p l ^ e l : ℕ) : ℝ) ≤ Real.exp Ppres) :
    ((∏ l ∈ Finset.univ.filter (fun l => b l ≠ 0 ∨ e l ≠ 0 ∨ p l ≤ cutoff),
      p l ^ A l : ℕ) : ℝ) ≤
      Real.exp ((depth : ℝ) *
        (Pbad + Ppres + ((cutoff + 1 : ℕ) : ℝ) * Real.log (cutoff + 1))) := by
  apply retainedPrimePowerModulus_le_exp_charged_cutoff
    p A b e cutoff depth hp hinj _ _ _ Pbad Ppres hbad hpres
  · intro l hl
    exact (Finset.mem_filter.mp hl).2
  · intro l _
    exact hA l

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem primePowerProduct_expBudget_nonneg
    {L : Type*} [Fintype L] (p b : L → ℕ) (hp : ∀ l, 1 ≤ p l)
    (P : ℝ) (hP : ((∏ l, p l ^ b l : ℕ) : ℝ) ≤ Real.exp P) : 0 ≤ P := by
  have hnat : 1 ≤ ∏ l, p l ^ b l :=
    Finset.one_le_prod (fun l _ => one_le_pow₀ (hp l))
  have hreal : (1 : ℝ) ≤ ((∏ l, p l ^ b l : ℕ) : ℝ) := by exact_mod_cast hnat
  exact Real.one_le_exp_iff.mp (hreal.trans hP)

theorem retainedPrimePower_cutoff_logCost_nonneg (cutoff : ℕ) :
    0 ≤ ((cutoff + 1 : ℕ) : ℝ) * Real.log (cutoff + 1) := by
  apply mul_nonneg (Nat.cast_nonneg _)
  apply Real.log_nonneg
  have hc : (0 : ℝ) ≤ cutoff := Nat.cast_nonneg cutoff
  linarith

theorem retainedPrimePowerModulus_le_exp_depthBudget
    {L : Type*} [Fintype L] (p A b e : L → ℕ) (cutoff depth : ℕ)
    (hp : ∀ l, 1 ≤ p l) (hinj : Function.Injective p)
    (retained : Finset L)
    (hretained : ∀ l ∈ retained, b l ≠ 0 ∨ e l ≠ 0 ∨ p l ≤ cutoff)
    (hA : ∀ l ∈ retained, A l ≤ depth) (Pbad Ppres Pdepth : ℝ)
    (hbad : ((∏ l, p l ^ b l : ℕ) : ℝ) ≤ Real.exp Pbad)
    (hpres : ((∏ l, p l ^ e l : ℕ) : ℝ) ≤ Real.exp Ppres)
    (hdepth : (depth : ℝ) ≤ Pdepth) :
    ((∏ l ∈ retained, p l ^ A l : ℕ) : ℝ) ≤
      Real.exp (Pdepth *
        (Pbad + Ppres + ((cutoff + 1 : ℕ) : ℝ) * Real.log (cutoff + 1))) := by
  have hcost : 0 ≤ Pbad + Ppres +
      ((cutoff + 1 : ℕ) : ℝ) * Real.log (cutoff + 1) :=
    add_nonneg (add_nonneg (primePowerProduct_expBudget_nonneg p b hp Pbad hbad)
      (primePowerProduct_expBudget_nonneg p e hp Ppres hpres))
      (retainedPrimePower_cutoff_logCost_nonneg cutoff)
  exact (retainedPrimePowerModulus_le_exp_charged_cutoff
    p A b e cutoff depth hp hinj retained hretained hA Pbad Ppres hbad hpres).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hdepth hcost))

theorem log_retainedPrimePowerModulus_le_depthBudget
    {L : Type*} [Fintype L] (p A b e : L → ℕ) (cutoff depth : ℕ)
    (hp : ∀ l, 1 ≤ p l) (hinj : Function.Injective p)
    (retained : Finset L)
    (hretained : ∀ l ∈ retained, b l ≠ 0 ∨ e l ≠ 0 ∨ p l ≤ cutoff)
    (hA : ∀ l ∈ retained, A l ≤ depth) (Pbad Ppres Pdepth : ℝ)
    (hbad : ((∏ l, p l ^ b l : ℕ) : ℝ) ≤ Real.exp Pbad)
    (hpres : ((∏ l, p l ^ e l : ℕ) : ℝ) ≤ Real.exp Ppres)
    (hdepth : (depth : ℝ) ≤ Pdepth) :
    Real.log ((∏ l ∈ retained, p l ^ A l : ℕ) : ℝ) ≤
      Pdepth * (Pbad + Ppres +
        ((cutoff + 1 : ℕ) : ℝ) * Real.log (cutoff + 1)) := by
  have hnat : 1 ≤ ∏ l ∈ retained, p l ^ A l :=
    Finset.one_le_prod (fun l _ => one_le_pow₀ (hp l))
  have hreal : (1 : ℝ) ≤ ((∏ l ∈ retained, p l ^ A l : ℕ) : ℝ) := by
    exact_mod_cast hnat
  apply (Real.log_le_iff_le_exp (zero_lt_one.trans_le hreal)).mpr
  exact retainedPrimePowerModulus_le_exp_depthBudget
    p A b e cutoff depth hp hinj retained hretained hA Pbad Ppres Pdepth hbad hpres hdepth

theorem log_retainedPrimePowerModulus_filter_le_depthBudget
    {L : Type*} [Fintype L] (p A b e : L → ℕ) (cutoff depth : ℕ)
    (hp : ∀ l, 1 ≤ p l) (hinj : Function.Injective p)
    (hA : ∀ l, A l ≤ depth) (Pbad Ppres Pdepth : ℝ)
    (hbad : ((∏ l, p l ^ b l : ℕ) : ℝ) ≤ Real.exp Pbad)
    (hpres : ((∏ l, p l ^ e l : ℕ) : ℝ) ≤ Real.exp Ppres)
    (hdepth : (depth : ℝ) ≤ Pdepth) :
    Real.log ((∏ l ∈ Finset.univ.filter
        (fun l => b l ≠ 0 ∨ e l ≠ 0 ∨ p l ≤ cutoff), p l ^ A l : ℕ) : ℝ) ≤
      Pdepth * (Pbad + Ppres +
        ((cutoff + 1 : ℕ) : ℝ) * Real.log (cutoff + 1)) := by
  apply log_retainedPrimePowerModulus_le_depthBudget
    p A b e cutoff depth hp hinj _ _ _ Pbad Ppres Pdepth hbad hpres hdepth
  · intro l hl
    exact (Finset.mem_filter.mp hl).2
  · intro l _
    exact hA l

end Erdos3

end

section

namespace Erdos3.VectorPolynomial
open _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G : Type} [Fintype G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable {U : ∀ j, Submodule ℝ (J j → ℝ)}
variable {b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
variable {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
variable {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
variable {X : Type} [Fintype X] [DecidableEq X]
variable {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable {Dmod Lrank : ℕ}
variable {spatial : Fin Lrank ↪ G}
variable {kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G}
variable {block : ∀ j, ∀ a : AllocatedDegreeActiveAxis
  (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j,a.val⟩}
variable {Tsp : Type} [Fintype Tsp]
variable {spatialEquiv : G ≃ X ⊕ (X ⊕ Tsp)} {Wsp Lsp : ℝ}
variable {physicalN : X → ℕ} {τ δslice P Pbad Ppres : ℝ}

namespace ActualFixedSpatialForecastPath

variable (path : ActualFixedSpatialForecastPath (Eout := Eout) B U b S hR hσ
  Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice P Pbad Ppres)

local instance retainedReferencePrimeNeZero : ∀ p : path.primes, NeZero p.val :=
  path.primeNeZero

local instance retainedReferenceModulusNeZero : NeZero path.referenceModulus :=
  ⟨path.referenceModulus_pos.ne'⟩

noncomputable def referenceRetainedPrimes (cutoff : ℕ) : Finset path.primes :=
  Finset.univ.filter (fun p => path.referenceBadDepth p.val ≠ 0 ∨
    path.prescribed p.val ≠ 0 ∨ p.val ≤ cutoff)

omit [Fintype Tsp] in
theorem referenceRetainedPrimes_omitted (cutoff : ℕ) (p : path.primes)
    (hp : p ∉ path.referenceRetainedPrimes cutoff) :
    cutoff < p.val ∧ path.referenceBadDepth p.val = 0 ∧ path.prescribed p.val = 0 := by
  simp only [referenceRetainedPrimes, Finset.mem_filter, Finset.mem_univ, true_and,
    not_or, not_not] at hp
  exact ⟨Nat.lt_of_not_ge hp.2.2, hp.1, hp.2.1⟩

noncomputable def referenceLocalDensity
    (raw : PrincipalTupleIndex B (layerSamplerDegree I n) × Option Empty → ℤ)
    (β : Sigma (AllocatedCongruenceRankOutput X Eout
      (allocatedShortAxis (I := I) U b S.value)) → ZMod path.referenceModulus)
    (p : path.primes) : ℝ :=
  rationalOutputDensity
    (FiniteProbabilityWeights.uniform
      (LayerSamplerLongVariables (allocatedShortAxis (I := I) U b S.value) G B →
        ZMod (p.val ^ path.exponent p.val)))
    (localPrimePowerIntegerPolynomialOutput p.val (path.exponent p.val) (path.prescribed p.val)
      (path.localReferencePolynomial raw) (path.origin p)) (p.val ^ path.exponent p.val)
    (fun j => ZMod.castHom (Finset.dvd_prod_of_mem
      (fun p : path.primes => p.val ^ path.exponent p.val) (Finset.mem_univ p))
      (ZMod (p.val ^ path.exponent p.val)) (β j))

omit [Fintype Tsp] in
theorem referenceLocalDensity_nonneg
    (raw : PrincipalTupleIndex B (layerSamplerDegree I n) × Option Empty → ℤ)
    (β : Sigma (AllocatedCongruenceRankOutput X Eout
      (allocatedShortAxis (I := I) U b S.value)) → ZMod path.referenceModulus)
    (p : path.primes) : 0 ≤ path.referenceLocalDensity raw β p :=
  rationalOutputDensity_nonneg _ _ _ _

omit [Fintype Tsp] in

theorem reference_rational_density_product
    (raw : PrincipalTupleIndex B (layerSamplerDegree I n) × Option Empty → ℤ)
    (β : Sigma (AllocatedCongruenceRankOutput X Eout
      (allocatedShortAxis (I := I) U b S.value)) → ZMod path.referenceModulus) :
    rationalOutputDensity path.referenceInputLaw
      (integerLongPolynomialOutput path.referencePolynomial raw path.referenceModulus)
      path.referenceModulus β = ∏ p : path.primes, path.referenceLocalDensity raw β p := by
  dsimp only [referenceInputLaw, referenceLocalDensity, referencePolynomial,
    localReferencePolynomial, referenceModulus]
  have h := allocatedForecastPolynomial_rational_density_product
    (allocatedShortAxis (I := I) U b S.value) path.noise (allocatedReadDeck path.read)
    (fun j a => allocatedReadProjection path.read ⟨j, a.val⟩)
    path.primes path.exponent path.prescribed path.prime path.base path.origin raw β
  simp only [rationalOutputDensity, ← Nat.card_eq_fintype_card] at h ⊢
  exact h

noncomputable def retainedReferenceForecast {Ω Z : Type*} [Fintype Ω]
    (inactive : FiniteProbabilityWeights Ω) (gridPoint : Ω → Z)
    (raw : Ω → PrincipalTupleIndex B (layerSamplerDegree I n) × Option Empty → ℤ)
    (cutoff : ℕ) (gridVolume : ℝ) (z : Z)
    (β : Sigma (AllocatedCongruenceRankOutput X Eout
      (allocatedShortAxis (I := I) U b S.value)) → ZMod path.referenceModulus) : ℝ :=
  gridVolume * inactive.fiberMean gridPoint z (fun i =>
    ∏ p ∈ path.referenceRetainedPrimes cutoff, path.referenceLocalDensity (raw i) β p)

omit [Fintype Tsp] in
theorem reference_inactive_density_product {Ω Z : Type*} [Fintype Ω]
    (inactive : FiniteProbabilityWeights Ω) (gridPoint : Ω → Z)
    (raw : Ω → PrincipalTupleIndex B (layerSamplerDegree I n) × Option Empty → ℤ)
    (gridVolume : ℝ) (z : Z)
    (β : Sigma (AllocatedCongruenceRankOutput X Eout
      (allocatedShortAxis (I := I) U b S.value)) → ZMod path.referenceModulus) :
    rationalInactiveForecast inactive (fun _ => path.referenceInputLaw) gridPoint
      (fun i => integerLongPolynomialOutput path.referencePolynomial (raw i) path.referenceModulus)
      path.referenceModulus gridVolume z β =
    gridVolume * inactive.fiberMean gridPoint z
      (fun i => ∏ p : path.primes, path.referenceLocalDensity (raw i) β p) := by
  unfold rationalInactiveForecast
  simp_rw [path.reference_rational_density_product]

omit [Fintype Tsp] in

theorem reference_inactive_goodPrimeDeletion {Ω Z : Type*} [Fintype Ω]
    (hm : 0 < m)
    (hD : Fintype.card X + ∑ j : Fin m, (Fintype.card (Eout j) + n j) ≤ Dmod)
    (inactive : FiniteProbabilityWeights Ω) (gridPoint : Ω → Z)
    (raw : Ω → PrincipalTupleIndex B (layerSamplerDegree I n) × Option Empty → ℤ)
    (cutoff : ℕ) (hcutoff : 0 < cutoff) (hsmall : 2 / (cutoff : ℝ) ≤ 1 / 2)
    {δ : ℝ} (hδ : 0 ≤ δ) (haccuracy : 4 / (cutoff : ℝ) ≤ δ)
    (gridVolume : ℝ) (hvolume : 0 ≤ gridVolume) (z : Z)
    (β : Sigma (AllocatedCongruenceRankOutput X Eout
      (allocatedShortAxis (I := I) U b S.value)) → ZMod path.referenceModulus) :
    let full := rationalInactiveForecast inactive (fun _ => path.referenceInputLaw) gridPoint
      (fun i => integerLongPolynomialOutput path.referencePolynomial (raw i) path.referenceModulus)
      path.referenceModulus gridVolume z β
    let truncated := path.retainedReferenceForecast inactive gridPoint raw cutoff gridVolume z β
    (1 - δ) * truncated ≤ full ∧ full ≤ (1 + δ) * truncated := by
  dsimp only
  rw [path.reference_inactive_density_product]
  unfold retainedReferenceForecast
  apply inactive.fiberMean_prod_bounds_of_omitted_prod_sub_one_le gridPoint z
    gridVolume δ hvolume hδ (path.referenceRetainedPrimes cutoff)
    (fun i p => path.referenceLocalDensity (raw i) β p)
    (fun i p => path.referenceLocalDensity_nonneg (raw i) β p)
  intro i
  apply (indexed_good_prime_product_tail (fun p : path.primes => p.val) Subtype.val_injective
    (Finset.univ \ path.referenceRetainedPrimes cutoff)
    (fun p => path.referenceLocalDensity (raw i) β p) cutoff hcutoff hsmall ?_
    (fun p _ => path.referenceLocalDensity_nonneg (raw i) β p) ?_).trans haccuracy
  · intro p hp
    exact (path.referenceRetainedPrimes_omitted cutoff p (Finset.mem_sdiff.mp hp).2).1
  · intro p hp
    obtain ⟨_, hbad, hpres⟩ :=
      path.referenceRetainedPrimes_omitted cutoff p (Finset.mem_sdiff.mp hp).2
    exact (path.localReference_uncharged_density hm hD (raw i) p hbad hpres _).1

noncomputable def referenceRetainedModulus (cutoff : ℕ) : ℕ :=
  ∏ p ∈ path.referenceRetainedPrimes cutoff, p.val ^ path.exponent p.val

omit [Fintype Tsp] in
theorem referenceRetainedModulus_le (cutoff depth : ℕ)
    (hdepth : ∀ p : path.primes, path.exponent p.val ≤ depth) :
    path.referenceRetainedModulus cutoff ≤
      (path.Rbad * (∏ p : path.primes, p.val ^ path.prescribed p.val) *
        (cutoff + 1) ^ (cutoff + 1)) ^ depth := by
  have h := retainedPrimePowerModulus_filter_le_charged_cutoff
    (fun p : path.primes => p.val) (fun p : path.primes => path.exponent p.val)
    (fun p : path.primes => path.referenceBadDepth p.val)
    (fun p : path.primes => path.prescribed p.val) cutoff depth
    (fun p => (path.prime p.val p.property).one_le) Subtype.val_injective hdepth
  apply h.trans
  exact pow_le_pow_left' (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ path.referenceBadDepth_product_le)) depth

omit [Fintype Tsp] in

theorem referenceRetainedModulus_le_exp (cutoff depth : ℕ)
    (hdepth : ∀ p : path.primes, path.exponent p.val ≤ depth) :
    (path.referenceRetainedModulus cutoff : ℝ) ≤
      Real.exp ((depth : ℝ) *
        (Pbad + Ppres + ((cutoff + 1 : ℕ) : ℝ) * Real.log (cutoff + 1))) := by
  apply retainedPrimePowerModulus_filter_le_exp_charged_cutoff
    (fun p : path.primes => p.val) (fun p : path.primes => path.exponent p.val)
    (fun p : path.primes => path.referenceBadDepth p.val)
    (fun p : path.primes => path.prescribed p.val) cutoff depth
    (fun p => (path.prime p.val p.property).one_le) Subtype.val_injective hdepth
    Pbad Ppres
  · exact (Nat.cast_le.mpr path.referenceBadDepth_product_le).trans path.RbadBound
  · exact path.presBound

omit [Fintype Tsp] in
theorem referenceRetainedModulus_pos (cutoff : ℕ) :
    0 < path.referenceRetainedModulus cutoff := by
  apply Finset.prod_pos
  intro p _
  exact pow_pos (path.prime p.val p.property).pos _

omit [Fintype Tsp] in
theorem referenceRetainedModulus_dvd (cutoff : ℕ) :
    path.referenceRetainedModulus cutoff ∣ path.referenceModulus :=
  Finset.prod_dvd_prod_of_subset (path.referenceRetainedPrimes cutoff) Finset.univ
    (fun p : path.primes => p.val ^ path.exponent p.val) (Finset.subset_univ _)

omit [Fintype Tsp] in

theorem referenceRetainedModulus_log_le (cutoff depth : ℕ)
    (hdepth : ∀ p : path.primes, path.exponent p.val ≤ depth)
    (Pdepth : ℝ) (hPdepth : (depth : ℝ) ≤ Pdepth) :
    Real.log (path.referenceRetainedModulus cutoff : ℝ) ≤
      Pdepth * (Pbad + Ppres + ((cutoff + 1 : ℕ) : ℝ) * Real.log (cutoff + 1)) := by
  apply log_retainedPrimePowerModulus_filter_le_depthBudget
    (fun p : path.primes => p.val) (fun p : path.primes => path.exponent p.val)
    (fun p : path.primes => path.referenceBadDepth p.val)
    (fun p : path.primes => path.prescribed p.val) cutoff depth
    (fun p => (path.prime p.val p.property).one_le) Subtype.val_injective hdepth
    Pbad Ppres Pdepth
  · exact (Nat.cast_le.mpr path.referenceBadDepth_product_le).trans path.RbadBound
  · exact path.presBound
  · exact hPdepth

end ActualFixedSpatialForecastPath
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.InheritedTaggedQuotientPrecenterMasks
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I E J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

namespace AllocatedExternalLocalCandidate

variable {cost : ℝ} {C : AllocatedExternalLocalChart (E := E) A cost}
    {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d e dQ dQF : ℕ} {D : RationalFilteredNilmanifold L (s + 1) d}
    (Fmark : RationalFilteredNilmanifold M (s + 1) e)
    (φ : L →ₗ⁅ℚ⁆ M)
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.filtration.layer j)
    (Q : RationalFilteredNilmanifold (L ⧸ D.filtration.layerIdeal (s + 1)) s dQ)
    (hQ : Q.filtration = D.filtration.quotientTop)
    (QF : RationalFilteredNilmanifold (M ⧸ Fmark.filtration.layerIdeal (s + 1)) s dQF)
    (hQF : QF.filtration = Fmark.filtration.quotientTop)
    {marked : Fmark.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    (candidate : AllocatedExternalLocalCandidate C D Fmark.filtration φ marked)

noncomputable def topQuotient :
    AllocatedExternalLocalCandidate C Q QF.filtration
      (D.topQuotientMarkedMap Fmark φ hφ) (Fmark.topQuotientOrbit QF hQF marked) where
  orbit := D.topQuotientOrbit Q hQ candidate.orbit
  mark_on_slice u hu := by
    rw [D.topQuotientOrbit_eval Q hQ, Fmark.topQuotientOrbit_eval QF hQF]
    have hsquare :
        realificationMap (hnil := Q.filtration.lowerCentralSeries_eq_bot)
          (hM := QF.filtration.lowerCentralSeries_eq_bot)
          (D.topQuotientMarkedMap Fmark φ hφ)
          (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
            (hM := Q.filtration.lowerCentralSeries_eq_bot)
            (lieQuotientMap (D.filtration.layerIdeal (s + 1)))
            (D.filtration.realification.polynomialOrbitEval _ u candidate.orbit)) =
        realificationMap (hnil := Fmark.filtration.lowerCentralSeries_eq_bot)
          (hM := QF.filtration.lowerCentralSeries_eq_bot)
          (lieQuotientMap (Fmark.filtration.layerIdeal (s + 1)))
          (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
            (hM := Fmark.filtration.lowerCentralSeries_eq_bot) φ
            (D.filtration.realification.polynomialOrbitEval _ u candidate.orbit)) := by
      apply NilpotentLieBCHGroup.ext
      exact D.topQuotientMarkedMap_real_mk Fmark φ hφ _
    rw [hsquare, candidate.mark_on_slice u hu]

@[simp] theorem topQuotient_orbit :
    (candidate.topQuotient Fmark φ hφ Q hQ QF hQF).orbit =
      D.topQuotientOrbit Q hQ candidate.orbit := rfl

theorem topQuotient_value (u : C.Variables → ℤ) :
    (candidate.topQuotient Fmark φ hφ Q hQ QF hQF).value u =
      (QuotientGroup.mk
        (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
          (hM := Q.filtration.lowerCentralSeries_eq_bot)
          (lieQuotientMap (D.filtration.layerIdeal (s + 1)))
          (D.filtration.realification.polynomialOrbitEval _ u candidate.orbit)) : Q.Space) := by
  unfold value
  rw [topQuotient_orbit, D.topQuotientOrbit_eval Q hQ]

theorem topQuotient_score (observable : (X → ℤ) → Q.Space → ℂ)
    (weight : (X → ℤ) → ℂ) :
    (candidate.topQuotient Fmark φ hφ Q hQ QF hQF).score observable weight =
      (𝔼 u ∈ C.slice.integerPoints, weight (C.physical u) *
        observable (C.physical u)
          (QuotientGroup.mk
            (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
              (hM := Q.filtration.lowerCentralSeries_eq_bot)
              (lieQuotientMap (D.filtration.layerIdeal (s + 1)))
              (D.filtration.realification.polynomialOrbitEval _ u candidate.orbit)) : Q.Space)).re := by
  unfold score
  simp only [topQuotient_value]

theorem topQuotient_score_eq
    (observable : (X → ℤ) → D.Space → ℂ) (descended : (X → ℤ) → Q.Space → ℂ)
    (hrecovery : ∀ x (g : D.RealGroup),
      descended x (QuotientGroup.mk
        (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
          (hM := Q.filtration.lowerCentralSeries_eq_bot)
          (lieQuotientMap (D.filtration.layerIdeal (s + 1))) g)) =
        observable x (QuotientGroup.mk g))
    (weight : (X → ℤ) → ℂ) :
    (candidate.topQuotient Fmark φ hφ Q hQ QF hQF).score descended weight =
      candidate.score observable weight := by
  rw [topQuotient_score]
  simp only [hrecovery, score, value]

end AllocatedExternalLocalCandidate
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I E J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

namespace AllocatedExternalCandidateProblem

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d e dQ dQF : ℕ} {D : RationalFilteredNilmanifold L (s + 1) d}
    (Fmark : RationalFilteredNilmanifold M (s + 1) e)
    (φ : L →ₗ⁅ℚ⁆ M)
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.filtration.layer j)
    (Q : RationalFilteredNilmanifold (L ⧸ D.filtration.layerIdeal (s + 1)) s dQ)
    (hQ : Q.filtration = D.filtration.quotientTop)
    (QF : RationalFilteredNilmanifold (M ⧸ Fmark.filtration.layerIdeal (s + 1)) s dQF)
    (hQF : QF.filtration = Fmark.filtration.quotientTop)
    {marked : Fmark.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}
    {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := E) A D Fmark.filtration φ marked
      observable weight cost massThreshold scoreThreshold)
    (descended : (X → ℤ) → Q.Space → ℂ)
    (hrecovery : ∀ x (g : D.RealGroup),
      descended x (QuotientGroup.mk
        (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
          (hM := Q.filtration.lowerCentralSeries_eq_bot)
          (lieQuotientMap (D.filtration.layerIdeal (s + 1))) g)) =
        observable x (QuotientGroup.mk g))

noncomputable def topQuotientProblem :
    AllocatedExternalCandidateProblem (E := E) A Q QF.filtration
      (D.topQuotientMarkedMap Fmark φ hφ) (Fmark.topQuotientOrbit QF hQF marked)
      descended weight cost massThreshold scoreThreshold where
  productive := P.productive
  mass := P.mass
  chart := P.chart
  chart_path := P.chart_path
  centerLift := P.centerLift
  chart_centerLift := P.chart_centerLift
  frozen_side := P.frozen_side
  candidate z := (P.candidate z).topQuotient Fmark φ hφ Q hQ QF hQF
  score z := by
    rw [(P.candidate z).topQuotient_score_eq Fmark φ hφ Q hQ QF hQF
      observable descended hrecovery weight]
    exact P.score z

theorem topQuotientProblem_ambientScore
    (ambient : D.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J))
    (z : P.productive) (points : Finset ((P.chart z).Variables → ℤ)) :
    (P.topQuotientProblem Fmark φ hφ Q hQ QF hQF descended hrecovery).ambientScore
      (D.topQuotientOrbit Q hQ ambient) z points = P.ambientScore ambient z points := by
  unfold ambientScore
  simp only [topQuotientProblem, D.topQuotientOrbit_eval, hrecovery]

theorem conclusion_of_topQuotient
    (hsurj : ∀ j, ∀ y ∈ Fmark.filtration.layer j,
      ∃ x ∈ D.filtration.layer j, φ x = y)
    {outputCost outputMass outputScore : ℝ}
    (lower : (P.topQuotientProblem Fmark φ hφ Q hQ QF hQF descended hrecovery).Conclusion
      outputCost outputMass outputScore) :
    Nonempty (P.Conclusion outputCost outputMass outputScore) := by
  have hmarked : D.topQuotientMarkedOrbit Fmark φ hφ Q hQ QF hQF lower.ambient =
      Fmark.topQuotientOrbit QF hQF marked := by
    apply Subtype.ext
    apply NilpotentLieBCHGroup.ext
    exact lower.marked
  obtain ⟨ambient, hquotient, hmark, _, _⟩ :=
    D.exists_marked_topQuotientOrbit_lift_of_quotient_eq Fmark φ hφ Q hQ QF hQF
      hsurj lower.ambient marked hmarked
  refine ⟨{
    ambient := ambient
    marked := hmark
    retained := lower.retained
    subset := lower.subset
    mass := lower.mass
    step := lower.step
    step_pos := lower.step_pos
    slice := lower.slice
    dense := lower.dense
    inside := lower.inside
    score := ?_
  }⟩
  intro z
  have he := P.topQuotientProblem_ambientScore Fmark φ hφ Q hQ QF hQF descended hrecovery
    ambient ⟨z.val, lower.subset z.property⟩ (lower.slice z).integerPoints
  rw [hquotient] at he
  exact (lower.score z).trans_eq he

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I E J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center)

namespace AllocatedExternalCandidateProblem

variable {L M ι κ : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s d f nD nF nQ nQF : ℕ}
    {D : RationalFilteredNilmanifold L (s + 1) d}
    (Fmark : RationalFilteredNilmanifold M (s + 1) f)
    (φ : L →ₗ⁅ℚ⁆ M)
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.filtration.layer j)
    {marked : Fmark.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}
    {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := E) A D Fmark.filtration φ marked
      observable weight cost massThreshold scoreThreshold)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (Dref : RationalFilteredNilmanifold
      (D.filtration.gradedRefiltrationSubalgebra W) (s + 1) nD)
    (hDref : Dref.filtration = D.filtration.gradedRefiltration W)
    (Fref : RationalFilteredNilmanifold
      (Fmark.filtration.gradedRefiltrationSubalgebra
        (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))) (s + 1) nF)
    (hFref : Fref.filtration = Fmark.filtration.gradedRefiltration
      (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ)))
    (Q : RationalFilteredNilmanifold
      ((D.filtration.gradedRefiltrationSubalgebra W) ⧸ Dref.filtration.layerIdeal (s + 1)) s nQ)
    (hQ : Q.filtration = Dref.filtration.quotientTop)
    (QF : RationalFilteredNilmanifold
      ((Fmark.filtration.gradedRefiltrationSubalgebra
        (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))) ⧸
        Fref.filtration.layerIdeal (s + 1)) s nQF)
    (hQF : QF.filtration = Fref.filtration.quotientTop)
    [PseudoMetricSpace Q.Space] [PseudoMetricSpace Fref.Space]

variable (left right : D.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J))
    (markedMiddle : Fref.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J))
    (K : ℝ≥0)

noncomputable def refilteredFrozenObservable (x : X → ℤ) (source : Dref.RealGroup) : ℂ :=
  observable x (QuotientGroup.mk
    (D.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J) (P.physicalIntegerPoint x) left *
      realificationMap (hnil := Dref.filtration.lowerCentralSeries_eq_bot)
        (hM := D.filtration.lowerCentralSeries_eq_bot)
        (D.filtration.gradedRefiltrationSubalgebra W).incl source *
      D.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J) (P.physicalIntegerPoint x) right))

noncomputable def refilteredQuotientObservable (x : X → ℤ) : Q.Space → ℂ :=
  positiveImageSlice (Dref.markedTopQuotientDiagram Fref (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) Q) K
    (P.refilteredFrozenObservable A Fmark φ W Dref left right x)
    (QuotientGroup.mk (Fref.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J)
      (P.physicalIntegerPoint x) markedMiddle))

variable (hσ1 : ∀ j, σ j ≤ 1) (H : Fin m → ℝ) (hH : ∀ j, 0 ≤ H j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ H j * ‖v‖)
    (hsmall : ∀ j, H j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1 / 8)
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (middle : ∀ z : P.productive,
      AllocatedExternalLocalCandidate (P.chart z) Dref Fref.filtration (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) markedMiddle)
    (hrecovery : ∀ x source, positiveImageSlice (Dref.markedTopQuotientDiagram Fref (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) Q) K
      (P.refilteredFrozenObservable A Fmark φ W Dref left right x)
      (Dref.markedTopQuotientDiagram Fref (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) Q source).2
      (Dref.markedTopQuotientDiagram Fref (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) Q source).1 =
        P.refilteredFrozenObservable A Fmark φ W Dref left right x source)
    (hfactor : ∀ z : P.productive, ∀ u ∈ (P.chart z).slice.integerPoints,
      D.filtration.realification.polynomialOrbitEval (fun _ => 1) u (P.candidate z).orbit =
        D.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J) ((P.chart z).chartValues u) left *
          realificationMap (hnil := Dref.filtration.lowerCentralSeries_eq_bot)
            (hM := D.filtration.lowerCentralSeries_eq_bot)
            (D.filtration.gradedRefiltrationSubalgebra W).incl
            (Dref.filtration.realification.polynomialOrbitEval (fun _ => 1) u (middle z).orbit) *
          D.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J) ((P.chart z).chartValues u) right)

include hσ1 H hH hchart hsmall hp hrecovery hfactor in

theorem refilteredQuotientCandidate_score (z : P.productive) :
    ((middle z).topQuotient Fref (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) (D.refilteredMarkedMap_mem_layer Fmark φ hφ W Dref hDref Fref hFref) Q hQ QF hQF).score
      (P.refilteredQuotientObservable A Fmark φ hφ W Dref Fref Q left right markedMiddle K)
      weight = (P.candidate z).score observable weight := by
  unfold AllocatedExternalLocalCandidate.score
  apply congrArg Complex.re
  apply Finset.expect_congr rfl
  intro u hu
  congr 1
  rw [AllocatedExternalLocalCandidate.topQuotient_value]
  have htags := P.chartValues_eq_physicalIntegerPoint hσ1 H hH hchart hsmall hp z u hu
  have hmark := (middle z).mark_on_slice u hu
  rw [htags] at hmark
  have hr := hrecovery ((P.chart z).physical u)
    (Dref.filtration.realification.polynomialOrbitEval (fun _ => 1) u (middle z).orbit)
  simp only [RationalFilteredNilmanifold.markedTopQuotientDiagram, hmark] at hr
  rw [refilteredQuotientObservable, hr]
  unfold refilteredFrozenObservable AllocatedExternalLocalCandidate.value
  rw [hfactor z u hu, htags]

noncomputable def refilteredQuotientProblem :
    AllocatedExternalCandidateProblem (E := E) A Q QF.filtration
      (Dref.topQuotientMarkedMap Fref (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) (D.refilteredMarkedMap_mem_layer Fmark φ hφ W Dref hDref Fref hFref)) (Fref.topQuotientOrbit QF hQF markedMiddle)
      (P.refilteredQuotientObservable A Fmark φ hφ W Dref Fref Q left right markedMiddle K)
      weight cost massThreshold scoreThreshold where
  productive := P.productive
  mass := P.mass
  chart := P.chart
  chart_path := P.chart_path
  centerLift := P.centerLift
  chart_centerLift := P.chart_centerLift
  frozen_side := P.frozen_side
  candidate z := (middle z).topQuotient Fref (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) (D.refilteredMarkedMap_mem_layer Fmark φ hφ W Dref hDref Fref hFref) Q hQ QF hQF
  score z := by
    rw [P.refilteredQuotientCandidate_score A Fmark φ hφ W Dref hDref Fref hFref
      Q hQ QF hQF left right markedMiddle K hσ1 H hH hchart hsmall hp middle hrecovery hfactor z]
    exact P.score z

omit [PseudoMetricSpace Fref.Space] in
include hfactor in

theorem refilteredAssembly_mark_on_slice
    (ambientMiddle : Dref.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J))
    (hmarkedMiddle : map (realLieHomToRat (realificationLieHom (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W))).toLinearMap
      ambientMiddle.log = markedMiddle.log)
    (z : P.productive) (u : (P.chart z).Variables → ℤ)
    (hu : u ∈ (P.chart z).slice.integerPoints) :
    realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
      (hM := Fmark.filtration.lowerCentralSeries_eq_bot) φ
      (D.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J) ((P.chart z).chartValues u)
        (D.externalCandidateOrbit W Dref hDref (fullTaggedVariableWeight (X := X) J) left right ambientMiddle)) =
      Fmark.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J) ((P.chart z).chartValues u) marked := by
  have hglobal := Dref.filtration.formal_mark_realEval Fref.filtration (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) (fullTaggedVariableWeight (X := X) J)
    ambientMiddle markedMiddle hmarkedMiddle (fun i => ((P.chart z).chartValues u i : ℝ))
  simp only [polynomialOrbitRealEval_integer] at hglobal
  have heval := D.externalCandidateOrbit_realEval W Dref hDref (fullTaggedVariableWeight (X := X) J) left right ambientMiddle
    (fun i => ((P.chart z).chartValues u i : ℝ))
  simp only [polynomialOrbitRealEval_integer] at heval
  rw [heval]
  rw [← (P.candidate z).mark_on_slice u hu, hfactor z u hu]
  simp only [map_mul]
  rw [D.refiltered_mark_realification_commutes Fmark φ hφ W Dref Fref,
    D.refiltered_mark_realification_commutes Fmark φ hφ W Dref Fref,
    hglobal, (middle z).mark_on_slice u hu]

theorem conclusion_of_refilteredQuotient
    (db : Basis ι ℚ L) (dw : ι → ℕ)
    (hdb : ∀ j, D.filtration.layer j = Submodule.span ℚ (db '' {i | j ≤ dw i}))
    (fb : Basis κ ℚ M) (fw : κ → ℕ)
    (hfb : ∀ j, Fmark.filtration.layer j = Submodule.span ℚ (fb '' {i | j ≤ fw i}))
    (hW : BasisGradedSubmodule (D.filtration.associatedGradedBasis db dw hdb) dw W.toSubmodule)
    (hsurj : ∀ j, ∀ y ∈ Fmark.filtration.layer j, ∃ x ∈ D.filtration.layer j, φ x = y)
    {outputCost outputMass outputScore : ℝ}
    (lower : (P.refilteredQuotientProblem A Fmark φ hφ W Dref hDref Fref hFref
      Q hQ QF hQF left right markedMiddle K hσ1 H hH hchart hsmall hp middle hrecovery hfactor).Conclusion
      outputCost outputMass outputScore) :
    Nonempty (P.Conclusion outputCost outputMass outputScore) := by
  have hcompat : Dref.topQuotientMarkedOrbit Fref (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) (D.refilteredMarkedMap_mem_layer Fmark φ hφ W Dref hDref Fref hFref) Q hQ QF hQF lower.ambient =
      Fref.topQuotientOrbit QF hQF markedMiddle := by
    apply Subtype.ext
    apply NilpotentLieBCHGroup.ext
    exact lower.marked
  obtain ⟨ambientMiddle, _, hmarkedMiddle, hevalMiddle⟩ :=
    Dref.exists_marked_topQuotientOrbit_lift_externalFamily Fref (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) (D.refilteredMarkedMap_mem_layer Fmark φ hφ W Dref hDref Fref hFref) Q hQ QF hQF K
      (P.refilteredFrozenObservable A Fmark φ W Dref left right) hrecovery
      (D.refilteredMarkedMap_layer_surjective Fmark φ hφ W Dref hDref Fref hFref
        db dw hdb fb fw hfb hW hsurj)
      lower.ambient markedMiddle hcompat
  let candidate := D.externalCandidateOrbit W Dref hDref (fullTaggedVariableWeight (X := X) J) left right ambientMiddle
  obtain ⟨restored, hmark, _, hkeep⟩ :=
    D.filtration.exists_formal_marked_orbit_restoration Fmark.filtration φ hφ
      fb fw hfb hsurj (fullTaggedVariableWeight (X := X) J) candidate marked
  have hretained (z : P.productive) (u : (P.chart z).Variables → ℤ)
      (hu : u ∈ (P.chart z).slice.integerPoints) :
      D.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J) ((P.chart z).chartValues u) restored =
        D.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J) ((P.chart z).chartValues u) candidate := by
    have hk := hkeep (fun i => ((P.chart z).chartValues u i : ℝ)) (by
      simpa only [polynomialOrbitRealEval_integer] using
        P.refilteredAssembly_mark_on_slice A Fmark φ hφ W Dref hDref Fref left right
          markedMiddle middle hfactor ambientMiddle hmarkedMiddle z u hu)
    simpa only [polynomialOrbitRealEval_integer] using hk
  refine ⟨{
    ambient := restored
    marked := hmark
    retained := lower.retained
    subset := lower.subset
    mass := lower.mass
    step := lower.step
    step_pos := lower.step_pos
    slice := lower.slice
    dense := lower.dense
    inside := lower.inside
    score := ?_
  }⟩
  intro z
  apply (lower.score z).trans_eq
  unfold ambientScore
  apply congrArg Complex.re
  apply Finset.expect_congr rfl
  intro u hu
  let zp : P.productive := ⟨z.val, lower.subset z.property⟩
  have huOriginal : u ∈ (P.chart zp).slice.integerPoints := lower.inside z hu
  have htags := P.chartValues_eq_physicalIntegerPoint hσ1 H hH hchart hsmall hp zp u huOriginal
  change weight ((P.chart zp).physical u) *
      P.refilteredQuotientObservable A Fmark φ hφ W Dref Fref Q left right markedMiddle K
        ((P.chart zp).physical u)
        (QuotientGroup.mk (Q.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J)
          ((P.chart zp).chartValues u) lower.ambient)) =
    weight ((P.chart zp).physical u) * observable ((P.chart zp).physical u)
      (QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J)
        ((P.chart zp).chartValues u) restored))
  congr 1
  rw [hretained zp u huOriginal]
  have ha := D.externalCandidateOrbit_realEval W Dref hDref (fullTaggedVariableWeight (X := X) J) left right ambientMiddle
    (fun i => ((P.chart zp).chartValues u i : ℝ))
  simp only [polynomialOrbitRealEval_integer] at ha
  change _ = observable ((P.chart zp).physical u)
    (QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J)
      ((P.chart zp).chartValues u) (D.externalCandidateOrbit W Dref hDref (fullTaggedVariableWeight (X := X) J) left right ambientMiddle)))
  rw [ha]
  have hr := hevalMiddle ((P.chart zp).physical u)
    (fun i => ((P.chart zp).chartValues u i : ℝ))
  simp only [polynomialOrbitRealEval_integer] at hr
  simpa only [refilteredQuotientObservable, refilteredFrozenObservable, ← htags] using hr

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

universe u

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I E J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center)

namespace AllocatedExternalCandidateProblem

variable {L M : Type u} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s d f : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L (s + 1) d}
    (Fmark : RationalFilteredNilmanifold M (s + 1) f)
    (φ : L →ₗ⁅ℚ⁆ M)
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.filtration.layer j)
    {marked : Fmark.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}
    {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := E) A D Fmark.filtration φ marked
      observable weight cost massThreshold scoreThreshold)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)

theorem refilteredFrozenObservable_recovery_of_coveredDiagram
    {inputDenominator k : ℕ} {p coverCost dictBound : ℝ}
    (rightDictionary : D.NativeGridRightDictionary inputDenominator dictBound)
    (covered : RationalFilteredNilmanifold.AllocatedMarkedCoveredLowerDiagram
      D Fmark φ hφ W k rightDictionary.denominator p coverCost)
    (left right : D.filtration.realification.PolynomialOrbit
      (fullTaggedVariableWeight (X := X) J))
    (ℓ : ℝ≥0) (hℓ : (ℓ : ℝ) ≤ Real.exp p)
    (hLip : ∀ x ∈ integerBox N, letI := D.metricSpace; LipschitzWith ℓ (observable x))
    (hpositive : ∀ x ∈ integerBox N, ∀ y, (observable x y).im = 0 ∧
      0 ≤ (observable x y).re ∧ (observable x y).re ≤ 1)
    (hleft : ∀ x ∈ integerBox N, ∀ i,
      |(D.basis.baseChange ℝ).repr
        (D.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J)
          (P.physicalIntegerPoint x) left).coord i| ≤ Real.exp ((p + 2) ^ k))
    (hright : ∀ x ∈ integerBox N,
      (D.basis.baseChange ℝ).equivFun
        (D.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J)
          (P.physicalIntegerPoint x) right).coord ∈ realDenominatorGrid inputDenominator) :
    letI := moduleTopology ℝ (ℝ ⊗[ℚ] (Fmark.filtration.gradedRefiltrationSubalgebra
      (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))))
    letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] (Fmark.filtration.gradedRefiltrationSubalgebra
      (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ)))) :=
      IsModuleTopology.isTopologicalAddGroup ℝ _
    letI := realification_moduleTopology_t2 covered.Fref.basis
    letI := moduleTopology ℝ (ℝ ⊗[ℚ]
      ((D.filtration.gradedRefiltrationSubalgebra W) ⧸ covered.Dref.filtration.layerIdeal (s + 1)))
    letI : IsTopologicalAddGroup (ℝ ⊗[ℚ]
      ((D.filtration.gradedRefiltrationSubalgebra W) ⧸ covered.Dref.filtration.layerIdeal (s + 1))) :=
      IsModuleTopology.isTopologicalAddGroup ℝ _
    letI := realification_moduleTopology_t2 covered.Q.basis
    letI := covered.Q.metricSpace
    letI := covered.Fref.metricSpace
    let diagram := covered.Dref.markedTopQuotientDiagram covered.Fref
      (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) covered.Q
    let K : ℝ≥0 := ⟨Real.exp covered.pCover, (Real.exp_pos _).le⟩
    ∀ x ∈ integerBox N, ∀ source,
      positiveImageSlice diagram K
        (P.refilteredFrozenObservable A Fmark φ W covered.Dref left right x)
        (diagram source).2 (diagram source).1 =
          P.refilteredFrozenObservable A Fmark φ W covered.Dref left right x source := by
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (Fmark.filtration.gradedRefiltrationSubalgebra
    (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (Fmark.filtration.gradedRefiltrationSubalgebra
    (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ)))) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 covered.Fref.basis
  let := moduleTopology ℝ (ℝ ⊗[ℚ]
    ((D.filtration.gradedRefiltrationSubalgebra W) ⧸ covered.Dref.filtration.layerIdeal (s + 1)))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ]
    ((D.filtration.gradedRefiltrationSubalgebra W) ⧸ covered.Dref.filtration.layerIdeal (s + 1))) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 covered.Q.basis
  let := covered.Q.metricSpace
  let := covered.Fref.metricSpace
  dsimp only
  intro x hx
  apply rightDictionary.markedTopQuotient_recovery D Fmark φ hφ W
    covered.Dref covered.Fref covered.Q ⟨Real.exp covered.pCover, (Real.exp_pos _).le⟩
    (observable x)
    (D.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J)
      (P.physicalIntegerPoint x) left)
    (D.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J)
      (P.physicalIntegerPoint x) right) (hright x hx)
  dsimp only
  intro j
  exact covered.recovery
    (D.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J)
      (P.physicalIntegerPoint x) left)
    (rightDictionary.representative j) (hleft x hx)
    (rightDictionary.representative_bounds j).2 (observable x) ℓ hℓ
    (hLip x hx) (hpositive x hx)

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

section Operator

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d f nD nF nQ : ℕ}
    (D : RationalFilteredNilmanifold L (s + 1) d)
    (Fmark : RationalFilteredNilmanifold M (s + 1) f)
    (φ : L →ₗ⁅ℚ⁆ M)
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.filtration.layer j)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (Dref : RationalFilteredNilmanifold
      (D.filtration.gradedRefiltrationSubalgebra W) (s + 1) nD)
    (Fref : RationalFilteredNilmanifold
      (Fmark.filtration.gradedRefiltrationSubalgebra
        (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))) (s + 1) nF)
    (Q : RationalFilteredNilmanifold
      ((D.filtration.gradedRefiltrationSubalgebra W) ⧸ Dref.filtration.layerIdeal (s + 1)) s nQ)
    [PseudoMetricSpace Q.Space] [PseudoMetricSpace Fref.Space]
    (K : ℝ≥0)

noncomputable def taggedRefilteredQuotientOperator
    (left right : D.RealGroup) (mark : Fref.Space) (f : D.Space → ℂ) : Q.Space → ℂ :=
  positiveImageSlice
    (Dref.markedTopQuotientDiagram Fref
      (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) Q) K
    (fun source => f (QuotientGroup.mk
      (left * realificationMap (hnil := Dref.filtration.lowerCentralSeries_eq_bot)
        (hM := D.filtration.lowerCentralSeries_eq_bot)
        (D.filtration.gradedRefiltrationSubalgebra W).incl source * right))) mark

theorem taggedRefilteredQuotientOperator_nonexpansive
    (left right : D.RealGroup) (mark : Fref.Space) (f g : D.Space → ℂ)
    (hf : ∀ z, 0 ≤ (f z).re) (hg : ∀ z, 0 ≤ (g z).re)
    {δ : ℝ} (hfg : ∀ z, ‖f z - g z‖ ≤ δ) (y : Q.Space) :
    ‖taggedRefilteredQuotientOperator D Fmark φ hφ W Dref Fref Q K left right mark f y -
      taggedRefilteredQuotientOperator D Fmark φ hφ W Dref Fref Q K left right mark g y‖ ≤ δ := by
  exact positiveImageExtension_nonexpansive
    (Dref.markedTopQuotientDiagram Fref
      (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) Q) K
    _ _ (fun source => hf _) (fun source => hg _) (fun source => hfg _) (y, mark)

theorem taggedRefilteredQuotientOperator_approx_on
    {Physical : Type*} (allowed : Physical → Prop)
    (left right : Physical → D.RealGroup) (mark : Physical → Fref.Space)
    (f : Physical → D.Space → ℂ) (g : D.Space → ℂ)
    (hf : ∀ x, allowed x → ∀ z, 0 ≤ (f x z).re) (hg : ∀ z, 0 ≤ (g z).re)
    {δ : ℝ} (hfg : ∀ x, allowed x → ∀ z, ‖f x z - g z‖ ≤ δ) :
    ∀ x, allowed x → ∀ y,
      ‖taggedRefilteredQuotientOperator D Fmark φ hφ W Dref Fref Q K
          (left x) (right x) (mark x) (f x) y -
        taggedRefilteredQuotientOperator D Fmark φ hφ W Dref Fref Q K
          (left x) (right x) (mark x) g y‖ ≤ δ := by
  intro x hx y
  exact taggedRefilteredQuotientOperator_nonexpansive D Fmark φ hφ W Dref Fref Q K
    (left x) (right x) (mark x) (f x) g (hf x hx) hg (hfg x hx) y

end Operator

section ActualProblem

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I E J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

namespace AllocatedExternalCandidateProblem

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d f nD nF nQ : ℕ} {D : RationalFilteredNilmanifold L (s + 1) d}
    (Fmark : RationalFilteredNilmanifold M (s + 1) f)
    (φ : L →ₗ⁅ℚ⁆ M)
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.filtration.layer j)
    {marked : Fmark.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}
    {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := E) A D Fmark.filtration φ marked
      observable weight cost massThreshold scoreThreshold)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (Dref : RationalFilteredNilmanifold
      (D.filtration.gradedRefiltrationSubalgebra W) (s + 1) nD)
    (Fref : RationalFilteredNilmanifold
      (Fmark.filtration.gradedRefiltrationSubalgebra
        (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))) (s + 1) nF)
    (Q : RationalFilteredNilmanifold
      ((D.filtration.gradedRefiltrationSubalgebra W) ⧸ Dref.filtration.layerIdeal (s + 1)) s nQ)
    [PseudoMetricSpace Q.Space] [PseudoMetricSpace Fref.Space]
    (left right : D.filtration.realification.PolynomialOrbit
      (fullTaggedVariableWeight (X := X) J))
    (markedMiddle : Fref.filtration.realification.PolynomialOrbit
      (fullTaggedVariableWeight (X := X) J))
    (K : ℝ≥0)

theorem refilteredQuotientObservable_eq_taggedOperator (x : X → ℤ) :
    P.refilteredQuotientObservable A Fmark φ hφ W Dref Fref Q
      left right markedMiddle K x =
    taggedRefilteredQuotientOperator D Fmark φ hφ W Dref Fref Q K
      (D.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J)
        (P.physicalIntegerPoint x) left)
      (D.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J)
        (P.physicalIntegerPoint x) right)
      (QuotientGroup.mk (Fref.filtration.realification.polynomialOrbitEval
        (fullTaggedVariableWeight (X := X) J) (P.physicalIntegerPoint x) markedMiddle))
      (observable x) := rfl

theorem refilteredQuotientObservable_approx_on
    (allowed : (X → ℤ) → Prop) (representative : D.Space → ℂ)
    (hobs : ∀ x, allowed x → ∀ z, 0 ≤ (observable x z).re)
    (hrep : ∀ z, 0 ≤ (representative z).re)
    {δ : ℝ} (happrox : ∀ x, allowed x → ∀ z, ‖observable x z - representative z‖ ≤ δ)
    (x : X → ℤ) (hx : allowed x) (y : Q.Space) :
    ‖P.refilteredQuotientObservable A Fmark φ hφ W Dref Fref Q
        left right markedMiddle K x y -
      taggedRefilteredQuotientOperator D Fmark φ hφ W Dref Fref Q K
        (D.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J)
          (P.physicalIntegerPoint x) left)
        (D.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J)
          (P.physicalIntegerPoint x) right)
        (QuotientGroup.mk (Fref.filtration.realification.polynomialOrbitEval
          (fullTaggedVariableWeight (X := X) J) (P.physicalIntegerPoint x) markedMiddle))
        representative y‖ ≤ δ := by
  rw [P.refilteredQuotientObservable_eq_taggedOperator Fmark φ hφ W Dref Fref Q
    left right markedMiddle K x]
  exact taggedRefilteredQuotientOperator_nonexpansive D Fmark φ hφ W Dref Fref Q K
    _ _ _ (observable x) representative (hobs x hx) hrep (happrox x hx) y

end AllocatedExternalCandidateProblem
end ActualProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d f nD nF nQ : ℕ}
    (D : RationalFilteredNilmanifold L (s + 1) d)
    (Fmark : RationalFilteredNilmanifold M (s + 1) f)
    (φ : L →ₗ⁅ℚ⁆ M)
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.filtration.layer j)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (Dref : RationalFilteredNilmanifold
      (D.filtration.gradedRefiltrationSubalgebra W) (s + 1) nD)
    (Fref : RationalFilteredNilmanifold
      (Fmark.filtration.gradedRefiltrationSubalgebra
        (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))) (s + 1) nF)
    (Q : RationalFilteredNilmanifold
      ((D.filtration.gradedRefiltrationSubalgebra W) ⧸ Dref.filtration.layerIdeal (s + 1)) s nQ)
    [PseudoMetricSpace Q.Space] [PseudoMetricSpace Fref.Space]
    (K : ℝ≥0)

variable {Physical Bin : Type*}
    (left right : Physical → D.RealGroup) (mark : Physical → Fref.Space)
    (F : Physical → D.Space → ℂ) (centers : Bin → D.Space → ℂ)
    {ε : ℝ} (hnet : ∀ x, ∃ i, ∀ z, ‖F x z - centers i z‖ ≤ ε)

noncomputable def inheritedTaggedQuotientFamily : Physical → (Physical × Q.Space) → ℂ :=
  fun x y => taggedRefilteredQuotientOperator D Fmark φ hφ W Dref Fref Q K
    (left y.1) (right y.1) (mark y.1) (F x) y.2

noncomputable def inheritedTaggedQuotientCenters : Bin → (Physical × Q.Space) → ℂ :=
  fun i y => taggedRefilteredQuotientOperator D Fmark φ hφ W Dref Fref Q K
    (left y.1) (right y.1) (mark y.1) (centers i) y.2

theorem inheritedTaggedQuotient_original_index_approx
    (hF : ∀ x z, 0 ≤ (F x z).re) (hcenters : ∀ i z, 0 ≤ (centers i z).re)
    (x : Physical) (y : Physical × Q.Space) :
    ‖inheritedTaggedQuotientFamily D Fmark φ hφ W Dref Fref Q K left right mark F x y -
      inheritedTaggedQuotientCenters D Fmark φ hφ W Dref Fref Q K left right mark centers
        (externalNetIndex F centers hnet x) y‖ ≤ ε := by
  exact taggedRefilteredQuotientOperator_nonexpansive D Fmark φ hφ W Dref Fref Q K
    (left y.1) (right y.1) (mark y.1) (F x)
    (centers (externalNetIndex F centers hnet x))
    (hF x) (hcenters _) (externalNetIndex_approx F centers hnet x) y.2

theorem inheritedTaggedQuotient_approx_on_original_bin
    (hF : ∀ x z, 0 ≤ (F x z).re) (hcenters : ∀ i z, 0 ≤ (centers i z).re)
    (i : Bin) (x : Physical) (hbin : externalNetIndex F centers hnet x = i)
    (y : Q.Space) :
    ‖taggedRefilteredQuotientOperator D Fmark φ hφ W Dref Fref Q K
        (left x) (right x) (mark x) (F x) y -
      taggedRefilteredQuotientOperator D Fmark φ hφ W Dref Fref Q K
        (left x) (right x) (mark x) (centers i) y‖ ≤ ε := by
  have h := inheritedTaggedQuotient_original_index_approx D Fmark φ hφ W Dref Fref Q K
    left right mark F centers hnet hF hcenters x (x, y)
  simpa only [inheritedTaggedQuotientFamily, inheritedTaggedQuotientCenters, hbin] using h

theorem inheritedTaggedQuotient_selected_score_lower
    {Site : Type*} [Fintype Site] (law : FiniteProbabilityWeights Site)
    (physical : Site → Physical) (point : Site → Q.Space) (weight : Site → ℝ)
    (hF : ∀ x z, 0 ≤ (F x z).re) (hcenters : ∀ i z, 0 ≤ (centers i z).re)
    {B δ : ℝ} (hB : 0 ≤ B) (hweight : ∀ t, |weight t| ≤ B)
    (hscore : δ ≤ law.mean (fun t => weight t *
      (taggedRefilteredQuotientOperator D Fmark φ hφ W Dref Fref Q K
        (left (physical t)) (right (physical t)) (mark (physical t))
        (F (physical t)) (point t)).re)) :
    δ - B * ε ≤ law.mean (fun t => weight t *
      (taggedRefilteredQuotientOperator D Fmark φ hφ W Dref Fref Q K
        (left (physical t)) (right (physical t)) (mark (physical t))
        (centers (externalNetIndex F centers hnet (physical t))) (point t)).re) := by
  exact externalNet_selected_score_lower law
    (inheritedTaggedQuotientFamily D Fmark φ hφ W Dref Fref Q K left right mark F)
    (inheritedTaggedQuotientCenters D Fmark φ hφ W Dref Fref Q K left right mark centers)
    (externalNetIndex F centers hnet) physical (fun t => (physical t, point t)) weight
    hB hweight
    (inheritedTaggedQuotient_original_index_approx D Fmark φ hφ W Dref Fref Q K
      left right mark F centers hnet hF hcenters) hscore

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.ActualFixedSpatialRetainedModulusBudget
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators Classical

theorem crtPolynomialInputLaw_integerLong_density_of_output
    {L V Inactive Out : Type*} [Fintype L] [Fintype V] [Fintype Out] [DecidableEq Out]
    (p A e : L → ℕ) [∀ l, NeZero (p l)]
    (hq : Pairwise (fun l k => (p l ^ A l).Coprime (p k ^ A k)))
    (origin : ∀ l, V → ZMod (p l ^ A l))
    (poly : Out → MvPolynomial (V ⊕ Inactive) ℤ) (inactive : Inactive → ℤ)
    (Y : (∀ l, V → ZMod (p l ^ A l)) → Out → ℤ)
    (hY : ∀ x j, Y x j = MvPolynomial.eval
      (Sum.elim (fun v => ((prescribedCRTPolynomialInput p A e hq origin x v).val : ℤ))
        inactive) (poly j))
    (β : Out → ZMod (∏ l, p l ^ A l)) :
    letI : NeZero (∏ l, p l ^ A l) :=
      ⟨Finset.prod_ne_zero_iff.mpr (fun l _ => pow_ne_zero _ (NeZero.ne (p l)))⟩
    rationalOutputDensity (crtPolynomialInputLaw p A e hq origin)
      (integerLongPolynomialOutput poly inactive (∏ l, p l ^ A l)) (∏ l, p l ^ A l) β =
    rationalOutputDensity (crtPrimePowerPolynomialLaw (V := V) p A) Y (∏ l, p l ^ A l) β := by
  let : NeZero (∏ l, p l ^ A l) :=
    ⟨Finset.prod_ne_zero_iff.mpr (fun l _ => pow_ne_zero _ (NeZero.ne (p l)))⟩
  unfold rationalOutputDensity finiteImageMass crtPolynomialInputLaw
  rw [FiniteProbabilityWeights.fiberLaw_mean]
  congr 1
  apply congrArg (crtPrimePowerPolynomialLaw (V := V) p A).mean
  funext x
  have heq : (fun j => (integerLongPolynomialOutput poly inactive (∏ l, p l ^ A l)
      (prescribedCRTPolynomialInput p A e hq origin x) j : ZMod (∏ l, p l ^ A l))) =
      fun j => (Y x j : ZMod (∏ l, p l ^ A l)) := by
    funext j
    exact congrArg (fun a : ℤ => (a : ZMod (∏ l, p l ^ A l))) (hY x j).symm
  dsimp only
  simp only [heq]

namespace VectorPolynomial
open _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped NNReal Matrix

variable {m : ℕ} {G : Type} [Fintype G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable {U : ∀ j, Submodule ℝ (J j → ℝ)}
variable {b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
variable {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
variable {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
variable {X : Type} [Fintype X] [DecidableEq X]
variable {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable {Dmod Lrank : ℕ}
variable {spatial : Fin Lrank ↪ G}
variable {kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G}
variable {block : ∀ j, ∀ a : AllocatedDegreeActiveAxis
  (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j,a.val⟩}
variable {Tsp : Type} [Fintype Tsp]
variable {spatialEquiv : G ≃ X ⊕ (X ⊕ Tsp)} {Wsp Lsp : ℝ}
variable {physicalN : X → ℕ} {τ δslice P Pbad Ppres : ℝ}

namespace ActualFixedSpatialForecastPath

variable (path : ActualFixedSpatialForecastPath (Eout := Eout) B U b S hR hσ
  Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice P Pbad Ppres)

@[instance_reducible] noncomputable def retainedLabelDecidableEq (cutoff : ℕ) :
    DecidableEq (path.referenceRetainedPrimes cutoff) := Classical.decEq _

attribute [local instance] retainedLabelDecidableEq

noncomputable def referenceRetainedCRTModulus (cutoff : ℕ) : ℕ :=
  ∏ p : path.referenceRetainedPrimes cutoff, p.val.val ^ path.exponent p.val.val

omit [Fintype Tsp] in
theorem referenceRetainedCRTModulus_eq (cutoff : ℕ) :
    path.referenceRetainedCRTModulus cutoff = path.referenceRetainedModulus cutoff := by
  exact Finset.prod_coe_sort (path.referenceRetainedPrimes cutoff)
    (fun p : path.primes => p.val ^ path.exponent p.val)

omit [Fintype Tsp] in
theorem referenceRetainedCRTModulus_dvd (cutoff : ℕ) :
    path.referenceRetainedCRTModulus cutoff ∣ path.referenceModulus := by
  rw [path.referenceRetainedCRTModulus_eq]
  exact path.referenceRetainedModulus_dvd cutoff

local instance smallReferencePrimeNeZero : ∀ p : path.primes, NeZero p.val :=
  path.primeNeZero

local instance smallReferenceModulusNeZero (cutoff : ℕ) :
    NeZero (path.referenceRetainedCRTModulus cutoff) :=
  ⟨by rw [path.referenceRetainedCRTModulus_eq]; exact (path.referenceRetainedModulus_pos cutoff).ne'⟩

noncomputable def referenceRetainedCRTInputLaw (cutoff : ℕ) : FiniteProbabilityWeights
    (LayerSamplerLongVariables (allocatedShortAxis (I := I) U b S.value) G B →
      ZMod (path.referenceRetainedCRTModulus cutoff)) :=
  crtPolynomialInputLaw (fun p : path.referenceRetainedPrimes cutoff => p.val.val)
    (fun p : path.referenceRetainedPrimes cutoff => path.exponent p.val.val)
    (fun p : path.referenceRetainedPrimes cutoff => path.prescribed p.val.val)
    (primePower_crt_coprime (fun p : path.referenceRetainedPrimes cutoff => p.val.val)
      (fun p : path.referenceRetainedPrimes cutoff => path.exponent p.val.val)
      (fun p => path.prime p.val.val p.val.property)
      (Subtype.val_injective.comp Subtype.val_injective)) (fun p => path.origin p.val)

omit [Fintype Tsp] in

theorem referenceRetainedCRT_density_eq (cutoff : ℕ)
    (raw : PrincipalTupleIndex B (layerSamplerDegree I n) × Option Empty → ℤ)
    (β : Sigma (AllocatedCongruenceRankOutput X Eout
      (allocatedShortAxis (I := I) U b S.value)) → ZMod (path.referenceRetainedCRTModulus cutoff)) :
    rationalOutputDensity (path.referenceRetainedCRTInputLaw cutoff)
      (integerLongPolynomialOutput path.referencePolynomial raw
        (path.referenceRetainedCRTModulus cutoff)) (path.referenceRetainedCRTModulus cutoff) β =
    rationalOutputDensity
      (crtPrimePowerPolynomialLaw
        (V := LayerSamplerLongVariables (allocatedShortAxis (I := I) U b S.value) G B)
        (fun p : path.referenceRetainedPrimes cutoff => p.val.val)
        (fun p : path.referenceRetainedPrimes cutoff => path.exponent p.val.val))
      (crtPrimePowerIntegerPolynomialOutput
        (fun p : path.referenceRetainedPrimes cutoff => p.val.val)
        (fun p : path.referenceRetainedPrimes cutoff => path.exponent p.val.val)
        (fun p : path.referenceRetainedPrimes cutoff => path.prescribed p.val.val)
        (primePower_crt_coprime (fun p : path.referenceRetainedPrimes cutoff => p.val.val)
          (fun p : path.referenceRetainedPrimes cutoff => path.exponent p.val.val)
          (fun p => path.prime p.val.val p.val.property)
          (Subtype.val_injective.comp Subtype.val_injective))
        (path.localReferencePolynomial raw) (fun p => path.origin p.val))
      (path.referenceRetainedCRTModulus cutoff) β := by
  apply crtPolynomialInputLaw_integerLong_density_of_output
  intro x o
  simpa only [crtPrimePowerIntegerPolynomialOutput, prescribedCRTPolynomialInput,
    localReferencePolynomial, referencePolynomial, allocatedForecastPolynomial] using
    (allocatedSeparatedCongruencePolynomial_eval (allocatedShortAxis (I := I) U b S.value)
      o.1 path.base path.noise (allocatedReadDeck path.read)
      (fun a => allocatedReadProjection path.read ⟨o.1, a.val⟩) o.2 _ raw).symm

noncomputable def retainedCRTReferenceForecast {Ω Z : Type*} [Fintype Ω]
    (inactive : FiniteProbabilityWeights Ω) (gridPoint : Ω → Z)
    (raw : Ω → PrincipalTupleIndex B (layerSamplerDegree I n) × Option Empty → ℤ)
    (cutoff : ℕ) (gridVolume : ℝ) (z : Z)
    (β : Sigma (AllocatedCongruenceRankOutput X Eout
      (allocatedShortAxis (I := I) U b S.value)) → ZMod path.referenceModulus) : ℝ :=
  rationalInactiveForecast inactive (fun _ => path.referenceRetainedCRTInputLaw cutoff) gridPoint
    (fun i => integerLongPolynomialOutput path.referencePolynomial (raw i)
      (path.referenceRetainedCRTModulus cutoff))
    (path.referenceRetainedCRTModulus cutoff) gridVolume z
    (fun j => ZMod.castHom (path.referenceRetainedCRTModulus_dvd cutoff)
      (ZMod (path.referenceRetainedCRTModulus cutoff)) (β j))

noncomputable def retainedCRTIndependentForecast {Ω Z : Type*} [Fintype Ω]
    (inactive : FiniteProbabilityWeights Ω) (gridPoint : Ω → Z)
    (raw : Ω → PrincipalTupleIndex B (layerSamplerDegree I n) × Option Empty → ℤ)
    (cutoff : ℕ) (gridVolume : ℝ) (z : Z)
    (β : Sigma (AllocatedCongruenceRankOutput X Eout
      (allocatedShortAxis (I := I) U b S.value)) → ZMod path.referenceModulus) : ℝ :=
  rationalInactiveForecast inactive
    (fun _ => crtPrimePowerPolynomialLaw
      (V := LayerSamplerLongVariables (allocatedShortAxis (I := I) U b S.value) G B)
      (fun p : path.referenceRetainedPrimes cutoff => p.val.val)
      (fun p : path.referenceRetainedPrimes cutoff => path.exponent p.val.val)) gridPoint
    (fun i => crtPrimePowerIntegerPolynomialOutput
      (fun p : path.referenceRetainedPrimes cutoff => p.val.val)
      (fun p : path.referenceRetainedPrimes cutoff => path.exponent p.val.val)
      (fun p : path.referenceRetainedPrimes cutoff => path.prescribed p.val.val)
      (primePower_crt_coprime (fun p : path.referenceRetainedPrimes cutoff => p.val.val)
        (fun p : path.referenceRetainedPrimes cutoff => path.exponent p.val.val)
        (fun p => path.prime p.val.val p.val.property)
        (Subtype.val_injective.comp Subtype.val_injective))
      (path.localReferencePolynomial (raw i)) (fun p => path.origin p.val))
    (path.referenceRetainedCRTModulus cutoff) gridVolume z
    (fun j => ZMod.castHom (path.referenceRetainedCRTModulus_dvd cutoff)
      (ZMod (path.referenceRetainedCRTModulus cutoff)) (β j))

omit [Fintype Tsp] in
theorem retainedCRTIndependentForecast_eq {Ω Z : Type*} [Fintype Ω]
    (inactive : FiniteProbabilityWeights Ω) (gridPoint : Ω → Z)
    (raw : Ω → PrincipalTupleIndex B (layerSamplerDegree I n) × Option Empty → ℤ)
    (cutoff : ℕ) (gridVolume : ℝ) (z : Z)
    (β : Sigma (AllocatedCongruenceRankOutput X Eout
      (allocatedShortAxis (I := I) U b S.value)) → ZMod path.referenceModulus) :
    path.retainedCRTIndependentForecast inactive gridPoint raw cutoff gridVolume z β =
      path.retainedReferenceForecast inactive gridPoint raw cutoff gridVolume z β := by
  dsimp only [retainedCRTIndependentForecast, retainedReferenceForecast,
    referenceLocalDensity, referenceRetainedCRTModulus]
  have h := crt_integer_polynomial_retained_inactive_density_product inactive gridPoint
    (fun p : path.primes => p.val) (fun p : path.primes => path.exponent p.val)
    (fun p : path.primes => path.prescribed p.val)
    (primePower_crt_coprime (fun p : path.primes => p.val)
      (fun p : path.primes => path.exponent p.val)
      (fun p => path.prime p.val p.property) Subtype.val_injective)
    (fun i => path.localReferencePolynomial (raw i)) (fun _ => path.origin)
    (path.referenceRetainedPrimes cutoff) gridVolume z β
  dsimp only at h
  simp only [rationalInactiveForecast, rationalOutputDensity, ← Nat.card_eq_fintype_card] at h ⊢
  exact h

omit [Fintype Tsp] in
theorem retainedCRTReferenceForecast_eq_independent {Ω Z : Type*} [Fintype Ω]
    (inactive : FiniteProbabilityWeights Ω) (gridPoint : Ω → Z)
    (raw : Ω → PrincipalTupleIndex B (layerSamplerDegree I n) × Option Empty → ℤ)
    (cutoff : ℕ) (gridVolume : ℝ) (z : Z)
    (β : Sigma (AllocatedCongruenceRankOutput X Eout
      (allocatedShortAxis (I := I) U b S.value)) → ZMod path.referenceModulus) :
    path.retainedCRTReferenceForecast inactive gridPoint raw cutoff gridVolume z β =
      path.retainedCRTIndependentForecast inactive gridPoint raw cutoff gridVolume z β := by
  unfold retainedCRTReferenceForecast retainedCRTIndependentForecast rationalInactiveForecast
  congr 1
  apply congrArg (inactive.fiberMean gridPoint z)
  funext i
  exact path.referenceRetainedCRT_density_eq cutoff (raw i) _

omit [Fintype Tsp] in

theorem retainedCRTReferenceForecast_eq {Ω Z : Type*} [Fintype Ω]
    (inactive : FiniteProbabilityWeights Ω) (gridPoint : Ω → Z)
    (raw : Ω → PrincipalTupleIndex B (layerSamplerDegree I n) × Option Empty → ℤ)
    (cutoff : ℕ) (gridVolume : ℝ) (z : Z)
    (β : Sigma (AllocatedCongruenceRankOutput X Eout
      (allocatedShortAxis (I := I) U b S.value)) → ZMod path.referenceModulus) :
    path.retainedCRTReferenceForecast inactive gridPoint raw cutoff gridVolume z β =
      path.retainedReferenceForecast inactive gridPoint raw cutoff gridVolume z β :=
  (path.retainedCRTReferenceForecast_eq_independent inactive gridPoint raw cutoff gridVolume z β).trans
    (path.retainedCRTIndependentForecast_eq inactive gridPoint raw cutoff gridVolume z β)

omit [Fintype Tsp] in
theorem referenceRetainedCRTModulus_pos (cutoff : ℕ) :
    0 < path.referenceRetainedCRTModulus cutoff := by
  rw [path.referenceRetainedCRTModulus_eq]
  exact path.referenceRetainedModulus_pos cutoff

local instance retainedFullReferenceModulusNeZero : NeZero path.referenceModulus :=
  ⟨path.referenceModulus_pos.ne'⟩

omit [Fintype Tsp] in

theorem reference_inactive_goodPrimeDeletion_retainedCRT {Ω Z : Type*} [Fintype Ω]
    (hm : 0 < m)
    (hD : Fintype.card X + ∑ j : Fin m, (Fintype.card (Eout j) + n j) ≤ Dmod)
    (inactive : FiniteProbabilityWeights Ω) (gridPoint : Ω → Z)
    (raw : Ω → PrincipalTupleIndex B (layerSamplerDegree I n) × Option Empty → ℤ)
    (cutoff : ℕ) (hcutoff : 0 < cutoff) (hsmall : 2 / (cutoff : ℝ) ≤ 1 / 2)
    {δ : ℝ} (hδ : 0 ≤ δ) (haccuracy : 4 / (cutoff : ℝ) ≤ δ)
    (gridVolume : ℝ) (hvolume : 0 ≤ gridVolume) (z : Z)
    (β : Sigma (AllocatedCongruenceRankOutput X Eout
      (allocatedShortAxis (I := I) U b S.value)) → ZMod path.referenceModulus) :
    let full := rationalInactiveForecast inactive (fun _ => path.referenceInputLaw) gridPoint
      (fun i => integerLongPolynomialOutput path.referencePolynomial (raw i) path.referenceModulus)
      path.referenceModulus gridVolume z β
    let truncated := path.retainedCRTReferenceForecast inactive gridPoint raw cutoff gridVolume z β
    (1 - δ) * truncated ≤ full ∧ full ≤ (1 + δ) * truncated := by
  dsimp only
  rw [path.retainedCRTReferenceForecast_eq]
  exact path.reference_inactive_goodPrimeDeletion hm hD inactive gridPoint raw
    cutoff hcutoff hsmall hδ haccuracy gridVolume hvolume z β

end ActualFixedSpatialForecastPath
end VectorPolynomial
end Erdos3

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G : Type} [Fintype G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable {U : ∀ j, Submodule ℝ (J j → ℝ)}
variable {b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
variable {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
variable {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
variable {X : Type} [Fintype X] [DecidableEq X]
variable {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable {Dmod Lrank : ℕ}
variable {spatial : Fin Lrank ↪ G}
variable {kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G}
variable {block : ∀ j, ∀ a : AllocatedDegreeActiveAxis
  (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j,a.val⟩}
variable {Tsp : Type} [Fintype Tsp]
variable {spatialEquiv : G ≃ X ⊕ (X ⊕ Tsp)} {Wsp Lsp : ℝ}
variable {physicalN : X → ℕ} {τ δslice P Pbad Ppres : ℝ}

namespace ActualFixedSpatialForecastPath

variable (path : ActualFixedSpatialForecastPath (Eout := Eout) B U b S hR hσ
  Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice P Pbad Ppres)

omit [Fintype Tsp] in

theorem referenceRetainedCRTModulus_log_le_tested (cutoff : ℕ)
    {Ptest : ℝ} (hPtest : 0 ≤ Ptest)
    (hexponent : ∀ p : path.primes,
      path.exponent p.val ≤ Nat.log p.val ⌈Real.exp (2 * Ptest)⌉₊) :
    Real.log (path.referenceRetainedCRTModulus cutoff : ℝ) ≤
      (4 * Ptest + 2) *
        (Pbad + Ppres + ((cutoff + 1 : ℕ) : ℝ) * Real.log (cutoff + 1)) := by
  obtain ⟨depth, hdepth, hprime⟩ := exists_testedPrimeDepth hPtest
  rw [path.referenceRetainedCRTModulus_eq]
  exact path.referenceRetainedModulus_log_le cutoff depth
    (fun p => (hexponent p).trans (hprime p.val (path.prime p.val p.property)))
    (4 * Ptest + 2) hdepth

omit [Fintype Tsp] in

theorem referenceRetainedCRTModulus_le_exp_tested (cutoff : ℕ)
    {Ptest : ℝ} (hPtest : 0 ≤ Ptest)
    (hexponent : ∀ p : path.primes,
      path.exponent p.val ≤ Nat.log p.val ⌈Real.exp (2 * Ptest)⌉₊) :
    (path.referenceRetainedCRTModulus cutoff : ℝ) ≤
      Real.exp ((4 * Ptest + 2) *
        (Pbad + Ppres + ((cutoff + 1 : ℕ) : ℝ) * Real.log (cutoff + 1))) := by
  exact (Real.log_le_iff_le_exp
    (Nat.cast_pos.mpr (path.referenceRetainedCRTModulus_pos cutoff))).mp
      (path.referenceRetainedCRTModulus_log_le_tested cutoff hPtest hexponent)

end ActualFixedSpatialForecastPath
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedExternalCandidateNativeFrozenScore
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I E J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center)

namespace AllocatedExternalCandidateProblem

variable {L M ι κ : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s d f nD nF nQ nQF : ℕ}
    {D : RationalFilteredNilmanifold L (s + 1) d}
    (Fmark : RationalFilteredNilmanifold M (s + 1) f)
    (φ : L →ₗ⁅ℚ⁆ M)
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.filtration.layer j)
    {marked : Fmark.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}
    {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := E) A D Fmark.filtration φ marked
      observable weight cost massThreshold scoreThreshold)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (Dref : RationalFilteredNilmanifold
      (D.filtration.gradedRefiltrationSubalgebra W) (s + 1) nD)
    (hDref : Dref.filtration = D.filtration.gradedRefiltration W)
    (Fref : RationalFilteredNilmanifold
      (Fmark.filtration.gradedRefiltrationSubalgebra
        (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))) (s + 1) nF)
    (hFref : Fref.filtration = Fmark.filtration.gradedRefiltration
      (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ)))
    (Q : RationalFilteredNilmanifold
      ((D.filtration.gradedRefiltrationSubalgebra W) ⧸ Dref.filtration.layerIdeal (s + 1)) s nQ)
    (hQ : Q.filtration = Dref.filtration.quotientTop)
    (QF : RationalFilteredNilmanifold
      ((Fmark.filtration.gradedRefiltrationSubalgebra
        (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))) ⧸
        Fref.filtration.layerIdeal (s + 1)) s nQF)
    (hQF : QF.filtration = Fref.filtration.quotientTop)
    [PseudoMetricSpace Q.Space] [PseudoMetricSpace Fref.Space]

variable (left right : D.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J))
    (markedMiddle : Fref.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J))
    (K : ℝ≥0)

variable (hσ1 : ∀ j, σ j ≤ 1) (H : Fin m → ℝ) (hH : ∀ j, 0 ≤ H j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ H j * ‖v‖)
    (hsmall : ∀ j, H j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1 / 8)
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (middle : ∀ z : P.productive,
      AllocatedExternalLocalCandidate (P.chart z) Dref Fref.filtration (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) markedMiddle)
    (hrecovery : ∀ x source, positiveImageSlice (Dref.markedTopQuotientDiagram Fref (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) Q) K
      (P.refilteredFrozenObservable A Fmark φ W Dref left right x)
      (Dref.markedTopQuotientDiagram Fref (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) Q source).2
      (Dref.markedTopQuotientDiagram Fref (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) Q source).1 =
        P.refilteredFrozenObservable A Fmark φ W Dref left right x source)

noncomputable def refilteredFrozenScore (z : P.productive) : ℝ :=
  (𝔼 u ∈ (P.chart z).slice.integerPoints, weight ((P.chart z).physical u) *
    P.refilteredFrozenObservable A Fmark φ W Dref left right ((P.chart z).physical u)
      (Dref.filtration.realification.polynomialOrbitEval (fun _ => 1) u (middle z).orbit)).re

include hσ1 H hH hchart hsmall hp hrecovery in

theorem refilteredQuotientCandidate_score_eq_frozen (z : P.productive) :
    ((middle z).topQuotient Fref (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) (D.refilteredMarkedMap_mem_layer Fmark φ hφ W Dref hDref Fref hFref) Q hQ QF hQF).score
      (P.refilteredQuotientObservable A Fmark φ hφ W Dref Fref Q left right markedMiddle K)
      weight = P.refilteredFrozenScore A Fmark φ hφ W Dref Fref left right markedMiddle middle z := by
  unfold AllocatedExternalLocalCandidate.score refilteredFrozenScore
  apply congrArg Complex.re
  apply Finset.expect_congr rfl
  intro u hu
  congr 1
  rw [AllocatedExternalLocalCandidate.topQuotient_value]
  have htags := P.chartValues_eq_physicalIntegerPoint hσ1 H hH hchart hsmall hp z u hu
  have hmark := (middle z).mark_on_slice u hu
  rw [htags] at hmark
  have hr := hrecovery ((P.chart z).physical u)
    (Dref.filtration.realification.polynomialOrbitEval (fun _ => 1) u (middle z).orbit)
  simp only [RationalFilteredNilmanifold.markedTopQuotientDiagram, hmark] at hr
  exact hr

omit [PseudoMetricSpace Fref.Space] in

theorem refilteredFrozenScore_ge_of_error {Bweight ε : ℝ}
    (hBweight : 0 ≤ Bweight) (hε : 0 ≤ ε)
    (hweight : ∀ z : P.productive, ∀ u ∈ (P.chart z).slice.integerPoints,
      ‖weight ((P.chart z).physical u)‖ ≤ Bweight)
    (herror : ∀ z : P.productive, ∀ u ∈ (P.chart z).slice.integerPoints,
      ‖observable ((P.chart z).physical u) ((P.candidate z).value u) -
        P.refilteredFrozenObservable A Fmark φ W Dref left right ((P.chart z).physical u)
          (Dref.filtration.realification.polynomialOrbitEval (fun _ => 1) u (middle z).orbit)‖ ≤ ε)
    (z : P.productive) :
    scoreThreshold - Bweight * ε ≤
      P.refilteredFrozenScore A Fmark φ hφ W Dref Fref left right markedMiddle middle z := by
  have herr := complex_expect_error_le (P.chart z).slice.integerPoints
    (fun u => weight ((P.chart z).physical u) *
      observable ((P.chart z).physical u) ((P.candidate z).value u))
    (fun u => weight ((P.chart z).physical u) *
      P.refilteredFrozenObservable A Fmark φ W Dref left right ((P.chart z).physical u)
        (Dref.filtration.realification.polynomialOrbitEval (fun _ => 1) u (middle z).orbit))
    (mul_nonneg hBweight hε) (by
      intro u hu
      rw [← mul_sub, norm_mul]
      exact mul_le_mul (hweight z u hu) (herror z u hu) (norm_nonneg _) hBweight)
  have hre := (Complex.re_le_norm _).trans herr
  rw [Complex.sub_re] at hre
  have hs := P.score z
  unfold AllocatedExternalLocalCandidate.score at hs
  unfold refilteredFrozenScore
  linarith

variable {frozenScoreThreshold : ℝ}
    (hscore : ∀ z : P.productive, frozenScoreThreshold ≤
      P.refilteredFrozenScore A Fmark φ hφ W Dref Fref left right markedMiddle middle z)

noncomputable def refilteredQuotientScoredProblem :
    AllocatedExternalCandidateProblem (E := E) A Q QF.filtration
      (Dref.topQuotientMarkedMap Fref (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) (D.refilteredMarkedMap_mem_layer Fmark φ hφ W Dref hDref Fref hFref)) (Fref.topQuotientOrbit QF hQF markedMiddle)
      (P.refilteredQuotientObservable A Fmark φ hφ W Dref Fref Q left right markedMiddle K)
      weight cost massThreshold frozenScoreThreshold where
  productive := P.productive
  mass := P.mass
  chart := P.chart
  chart_path := P.chart_path
  centerLift := P.centerLift
  chart_centerLift := P.chart_centerLift
  frozen_side := P.frozen_side
  candidate z := (middle z).topQuotient Fref (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) (D.refilteredMarkedMap_mem_layer Fmark φ hφ W Dref hDref Fref hFref) Q hQ QF hQF
  score z := by
    rw [P.refilteredQuotientCandidate_score_eq_frozen A Fmark φ hφ W Dref hDref Fref hFref
      Q hQ QF hQF left right markedMiddle K hσ1 H hH hchart hsmall hp middle hrecovery z]
    exact hscore z

variable (hmarkFactor : ∀ z : P.productive, ∀ u ∈ (P.chart z).slice.integerPoints,
    realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
      (hM := Fmark.filtration.lowerCentralSeries_eq_bot) φ
      (D.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J) ((P.chart z).chartValues u) left *
        realificationMap (hnil := Dref.filtration.lowerCentralSeries_eq_bot)
          (hM := D.filtration.lowerCentralSeries_eq_bot)
          (D.filtration.gradedRefiltrationSubalgebra W).incl
          (Dref.filtration.realification.polynomialOrbitEval (fun _ => 1) u (middle z).orbit) *
        D.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J) ((P.chart z).chartValues u) right) =
      Fmark.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J) ((P.chart z).chartValues u) marked)

omit [PseudoMetricSpace Fref.Space] in
include hmarkFactor in

theorem refilteredScoredAssembly_mark_on_slice
    (ambientMiddle : Dref.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J))
    (hmarkedMiddle : map (realLieHomToRat (realificationLieHom (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W))).toLinearMap
      ambientMiddle.log = markedMiddle.log)
    (z : P.productive) (u : (P.chart z).Variables → ℤ)
    (hu : u ∈ (P.chart z).slice.integerPoints) :
    realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
      (hM := Fmark.filtration.lowerCentralSeries_eq_bot) φ
      (D.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J) ((P.chart z).chartValues u)
        (D.externalCandidateOrbit W Dref hDref (fullTaggedVariableWeight (X := X) J) left right ambientMiddle)) =
      Fmark.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J) ((P.chart z).chartValues u) marked := by
  have hglobal := Dref.filtration.formal_mark_realEval Fref.filtration (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) (fullTaggedVariableWeight (X := X) J)
    ambientMiddle markedMiddle hmarkedMiddle (fun i => ((P.chart z).chartValues u i : ℝ))
  simp only [polynomialOrbitRealEval_integer] at hglobal
  have heval := D.externalCandidateOrbit_realEval W Dref hDref (fullTaggedVariableWeight (X := X) J) left right ambientMiddle
    (fun i => ((P.chart z).chartValues u i : ℝ))
  simp only [polynomialOrbitRealEval_integer] at heval
  rw [heval, ← hmarkFactor z u hu]
  simp only [map_mul]
  rw [D.refiltered_mark_realification_commutes Fmark φ hφ W Dref Fref,
    D.refiltered_mark_realification_commutes Fmark φ hφ W Dref Fref,
    hglobal, (middle z).mark_on_slice u hu]

include hmarkFactor in

theorem conclusion_of_refilteredQuotientScored
    (db : Basis ι ℚ L) (dw : ι → ℕ)
    (hdb : ∀ j, D.filtration.layer j = Submodule.span ℚ (db '' {i | j ≤ dw i}))
    (fb : Basis κ ℚ M) (fw : κ → ℕ)
    (hfb : ∀ j, Fmark.filtration.layer j = Submodule.span ℚ (fb '' {i | j ≤ fw i}))
    (hW : BasisGradedSubmodule (D.filtration.associatedGradedBasis db dw hdb) dw W.toSubmodule)
    (hsurj : ∀ j, ∀ y ∈ Fmark.filtration.layer j, ∃ x ∈ D.filtration.layer j, φ x = y)
    {outputCost outputMass outputScore : ℝ}
    (lower : (P.refilteredQuotientScoredProblem A Fmark φ hφ W Dref hDref Fref hFref
      Q hQ QF hQF left right markedMiddle K hσ1 H hH hchart hsmall hp middle hrecovery hscore).Conclusion
      outputCost outputMass outputScore) :
    Nonempty (P.Conclusion outputCost outputMass outputScore) := by
  have hcompat : Dref.topQuotientMarkedOrbit Fref (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) (D.refilteredMarkedMap_mem_layer Fmark φ hφ W Dref hDref Fref hFref) Q hQ QF hQF lower.ambient =
      Fref.topQuotientOrbit QF hQF markedMiddle := by
    apply Subtype.ext
    apply NilpotentLieBCHGroup.ext
    exact lower.marked
  obtain ⟨ambientMiddle, _, hmarkedMiddle, hevalMiddle⟩ :=
    Dref.exists_marked_topQuotientOrbit_lift_externalFamily Fref (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) (D.refilteredMarkedMap_mem_layer Fmark φ hφ W Dref hDref Fref hFref) Q hQ QF hQF K
      (P.refilteredFrozenObservable A Fmark φ W Dref left right) hrecovery
      (D.refilteredMarkedMap_layer_surjective Fmark φ hφ W Dref hDref Fref hFref
        db dw hdb fb fw hfb hW hsurj)
      lower.ambient markedMiddle hcompat
  let candidate := D.externalCandidateOrbit W Dref hDref (fullTaggedVariableWeight (X := X) J) left right ambientMiddle
  obtain ⟨restored, hmark, _, hkeep⟩ :=
    D.filtration.exists_formal_marked_orbit_restoration Fmark.filtration φ hφ
      fb fw hfb hsurj (fullTaggedVariableWeight (X := X) J) candidate marked
  have hretained (z : P.productive) (u : (P.chart z).Variables → ℤ)
      (hu : u ∈ (P.chart z).slice.integerPoints) :
      D.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J) ((P.chart z).chartValues u) restored =
        D.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J) ((P.chart z).chartValues u) candidate := by
    have hk := hkeep (fun i => ((P.chart z).chartValues u i : ℝ)) (by
      simpa only [polynomialOrbitRealEval_integer] using
        P.refilteredScoredAssembly_mark_on_slice A Fmark φ hφ W Dref hDref Fref left right
          markedMiddle middle hmarkFactor ambientMiddle hmarkedMiddle z u hu)
    simpa only [polynomialOrbitRealEval_integer] using hk
  refine ⟨{
    ambient := restored
    marked := hmark
    retained := lower.retained
    subset := lower.subset
    mass := lower.mass
    step := lower.step
    step_pos := lower.step_pos
    slice := lower.slice
    dense := lower.dense
    inside := lower.inside
    score := ?_
  }⟩
  intro z
  apply (lower.score z).trans_eq
  unfold ambientScore
  apply congrArg Complex.re
  apply Finset.expect_congr rfl
  intro u hu
  let zp : P.productive := ⟨z.val, lower.subset z.property⟩
  have huOriginal : u ∈ (P.chart zp).slice.integerPoints := lower.inside z hu
  have htags := P.chartValues_eq_physicalIntegerPoint hσ1 H hH hchart hsmall hp zp u huOriginal
  change weight ((P.chart zp).physical u) *
      P.refilteredQuotientObservable A Fmark φ hφ W Dref Fref Q left right markedMiddle K
        ((P.chart zp).physical u)
        (QuotientGroup.mk (Q.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J)
          ((P.chart zp).chartValues u) lower.ambient)) =
    weight ((P.chart zp).physical u) * observable ((P.chart zp).physical u)
      (QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J)
        ((P.chart zp).chartValues u) restored))
  congr 1
  rw [hretained zp u huOriginal]
  have ha := D.externalCandidateOrbit_realEval W Dref hDref (fullTaggedVariableWeight (X := X) J) left right ambientMiddle
    (fun i => ((P.chart zp).chartValues u i : ℝ))
  simp only [polynomialOrbitRealEval_integer] at ha
  change _ = observable ((P.chart zp).physical u)
    (QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J)
      ((P.chart zp).chartValues u) (D.externalCandidateOrbit W Dref hDref (fullTaggedVariableWeight (X := X) J) left right ambientMiddle)))
  rw [ha]
  have hr := hevalMiddle ((P.chart zp).physical u)
    (fun i => ((P.chart zp).chartValues u i : ℝ))
  simp only [polynomialOrbitRealEval_integer] at hr
  simpa only [refilteredQuotientObservable, refilteredFrozenObservable, ← htags] using hr

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I E J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center)

namespace AllocatedExternalCandidateProblem

variable {L M ι κ : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s d f nD nF nQ nQF : ℕ}
    {D : RationalFilteredNilmanifold L (s + 1) d}
    (Fmark : RationalFilteredNilmanifold M (s + 1) f)
    (φ : L →ₗ⁅ℚ⁆ M)
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.filtration.layer j)
    {marked : Fmark.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}
    {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := E) A D Fmark.filtration φ marked
      observable weight cost massThreshold scoreThreshold)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (Dref : RationalFilteredNilmanifold
      (D.filtration.gradedRefiltrationSubalgebra W) (s + 1) nD)
    (hDref : Dref.filtration = D.filtration.gradedRefiltration W)
    (Fref : RationalFilteredNilmanifold
      (Fmark.filtration.gradedRefiltrationSubalgebra
        (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))) (s + 1) nF)
    (hFref : Fref.filtration = Fmark.filtration.gradedRefiltration
      (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ)))

    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (markedMiddle : Fref.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J))
    (middle : ∀ z : P.productive,
      AllocatedExternalLocalCandidate (P.chart z) Dref Fref.filtration (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) markedMiddle)

noncomputable def refilteredLocalCoordinates (z : P.productive) :
    (D.filtration.realification.adaptedPolynomialFiltration
      (fun _ : (P.chart z).Variables => 1)).Group :=
  D.filtration.realification.polynomialOrbitCoordinates _
    (D.includedRefilteredOrbit W Dref hDref _ (middle z).orbit)

omit [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] in

theorem refilteredLocalCoordinates_value (z : P.productive)
    (u : (P.chart z).Variables → ℤ) :
    D.filtration.adaptedPolynomialRealValueHom (fun _ => 1) (fun i => (u i : ℝ))
      (P.refilteredLocalCoordinates A Fmark φ hφ W Dref hDref Fref markedMiddle middle z) =
      realificationMap (hnil := Dref.filtration.lowerCentralSeries_eq_bot)
        (hM := D.filtration.lowerCentralSeries_eq_bot)
        (D.filtration.gradedRefiltrationSubalgebra W).incl
        (Dref.filtration.realification.polynomialOrbitEval (fun _ => 1) u (middle z).orbit) := by
  simpa only [refilteredLocalCoordinates,
    NilpotentLieFiltration.nativeFrozenMarkedOrbitCoordinates_realValue,
    polynomialOrbitRealEval_integer] using
      D.includedRefilteredOrbit_realEval W Dref hDref (fun _ => 1) (middle z).orbit
        (fun i => (u i : ℝ))

variable (sectionMap : M →ₗ[ℚ] L)
    (hSectionFilt : ∀ j, ∀ y ∈ Fmark.filtration.layer j, sectionMap y ∈ D.filtration.layer j)
    (hsection : Function.RightInverse sectionMap φ)
    (leftMark rightMark : Fmark.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J))
    (kE kR : D.RealGroup)
    (hkE : realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
      (hM := Fmark.filtration.lowerCentralSeries_eq_bot) φ kE = 1)
    (hkR : realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
      (hM := Fmark.filtration.lowerCentralSeries_eq_bot) φ kR = 1)
    (localLeft localRight : ∀ z : P.productive,
      (D.filtration.realification.adaptedPolynomialFiltration
        (fun _ : (P.chart z).Variables => 1)).Group)
    (localLeftMark localRightMark : ∀ z : P.productive,
      (Fmark.filtration.realification.adaptedPolynomialFiltration
        (fun _ : (P.chart z).Variables => 1)).Group)
    (hfactor : ∀ z : P.productive,
      localLeft z * P.refilteredLocalCoordinates A Fmark φ hφ W Dref hDref Fref
        markedMiddle middle z * localRight z =
      D.filtration.realification.polynomialOrbitCoordinates _ (P.candidate z).orbit)
    (hleft : ∀ z : P.productive, ∀ u ∈ (P.chart z).slice.integerPoints,
      Fmark.filtration.adaptedPolynomialRealValueHom (fun _ => 1) (fun i => (u i : ℝ))
        (localLeftMark z) =
      Fmark.filtration.realification.polynomialOrbitRealEval (fullTaggedVariableWeight (X := X) J)
        (fun i => ((P.chart z).chartValues u i : ℝ)) leftMark)
    (hright : ∀ z : P.productive, ∀ u ∈ (P.chart z).slice.integerPoints,
      Fmark.filtration.adaptedPolynomialRealValueHom (fun _ => 1) (fun i => (u i : ℝ))
        (localRightMark z) =
      Fmark.filtration.realification.polynomialOrbitRealEval (fullTaggedVariableWeight (X := X) J)
        (fun i => ((P.chart z).chartValues u i : ℝ)) rightMark)
    (hcoset : ∀ z : P.productive, ∀ u ∈ (P.chart z).slice.integerPoints,
      (QuotientGroup.mk (D.filtration.adaptedPolynomialRealValueHom (fun _ => 1)
        (fun i => (u i : ℝ))
        ((D.filtration.filteredRealPolynomialSection Fmark.filtration (fun _ => 1)
          sectionMap hSectionFilt (localRightMark z))⁻¹ * localRight z)) : D.Space) =
        QuotientGroup.mk kR)
    (tests : (X → ℤ) → D.Niltest (fullTaggedVariableWeight (X := X) J))
    (htests : ∀ x, (tests x).observable = observable x)
    (hσ1 : ∀ j, σ j ≤ 1) (H : Fin m → ℝ) (hH : ∀ j, 0 ≤ H j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ H j * ‖v‖)
    (hsmall : ∀ j, H j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1 / 8)
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))

include hsection hkE hkR hfactor hleft hright hcoset htests hσ1 H hH hchart hsmall hp in

theorem refilteredFrozenObservable_error_of_native_freezing
    {Lip ε : ℝ} (hε : 0 ≤ ε)
    (hlip : ∀ x, ((tests x).lipBound : ℝ) ≤ Lip)
    (hslow :
      letI := rightMetricSpace
        (hnil := D.filtration.realification.lowerCentralSeries_eq_bot) (D.basis.baseChange ℝ)
      ∀ z : P.productive, ∀ u ∈ (P.chart z).slice.integerPoints,
        dist (D.filtration.adaptedPolynomialRealValueHom (fun _ => 1) (fun i => (u i : ℝ))
          (localLeft z * (D.filtration.filteredRealPolynomialSection Fmark.filtration
            (fun _ => 1) sectionMap hSectionFilt (localLeftMark z))⁻¹)) kE ≤ ε)
    (z : P.productive) (u : (P.chart z).Variables → ℤ)
    (hu : u ∈ (P.chart z).slice.integerPoints) :
    ‖observable ((P.chart z).physical u) ((P.candidate z).value u) -
      P.refilteredFrozenObservable A Fmark φ W Dref
        (D.filtration.frozenMarkedLeftOrbit Fmark.filtration (fullTaggedVariableWeight (X := X) J) sectionMap hSectionFilt leftMark kE)
        (D.filtration.frozenMarkedRightOrbit Fmark.filtration (fullTaggedVariableWeight (X := X) J) sectionMap hSectionFilt rightMark kR)
        ((P.chart z).physical u)
        (Dref.filtration.realification.polynomialOrbitEval (fun _ => 1) u (middle z).orbit)‖ ≤
      Lip * ε := by
  let test := (tests ((P.chart z).physical u)).withOrbit (P.candidate z).orbit
  have he := test.observable_frozenMarked_outerOrbits Fmark.filtration φ sectionMap hSectionFilt
    hsection (D.filtration.realification.polynomialOrbitCoordinates _ (P.candidate z).orbit)
    (localLeft z)
    (P.refilteredLocalCoordinates A Fmark φ hφ W Dref hDref Fref markedMiddle middle z)
    (localRight z) (hfactor z) (localLeftMark z) (localRightMark z)
    (fullTaggedVariableWeight (X := X) J) leftMark rightMark kE kR hkE hkR (fun i => (u i : ℝ))
    (fun i => ((P.chart z).chartValues u i : ℝ)) (hleft z u hu) (hright z u hu) (hcoset z u hu)
  have htags := P.chartValues_eq_physicalIntegerPoint hσ1 H hH hchart hsmall hp z u hu
  have hbound := he.trans ((mul_le_mul_of_nonneg_left (hslow z u hu)
    (NNReal.coe_nonneg test.lipBound)).trans
      (mul_le_mul_of_nonneg_right (hlip ((P.chart z).physical u)) hε))
  simpa only [test, RationalFilteredNilmanifold.Niltest.withOrbit, htests,
    NilpotentLieFiltration.nativeFrozenMarkedOrbitCoordinates_realValue,
    P.refilteredLocalCoordinates_value A Fmark φ hφ W Dref hDref Fref markedMiddle middle,
    polynomialOrbitRealEval_integer, AllocatedExternalLocalCandidate.value,
    refilteredFrozenObservable, htags] using hbound

omit [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] in
include hsection hkE hkR hfactor hleft hright in

theorem refilteredFrozen_mark_on_slice
    (hprojLeft : ∀ z, D.filtration.realPolynomialGroupMap Fmark.filtration φ hφ
      (fun _ => 1) (localLeft z) = localLeftMark z)
    (hprojRight : ∀ z, D.filtration.realPolynomialGroupMap Fmark.filtration φ hφ
      (fun _ => 1) (localRight z) = localRightMark z)
    (z : P.productive) (u : (P.chart z).Variables → ℤ)
    (hu : u ∈ (P.chart z).slice.integerPoints) :
    realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
      (hM := Fmark.filtration.lowerCentralSeries_eq_bot) φ
      (D.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J) ((P.chart z).chartValues u)
          (D.filtration.frozenMarkedLeftOrbit Fmark.filtration (fullTaggedVariableWeight (X := X) J) sectionMap hSectionFilt leftMark kE) *
        realificationMap (hnil := Dref.filtration.lowerCentralSeries_eq_bot)
          (hM := D.filtration.lowerCentralSeries_eq_bot)
          (D.filtration.gradedRefiltrationSubalgebra W).incl
          (Dref.filtration.realification.polynomialOrbitEval (fun _ => 1) u (middle z).orbit) *
        D.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J) ((P.chart z).chartValues u)
          (D.filtration.frozenMarkedRightOrbit Fmark.filtration (fullTaggedVariableWeight (X := X) J) sectionMap hSectionFilt rightMark kR)) =
      Fmark.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J) ((P.chart z).chartValues u) marked := by
  have he := D.filtration.frozenMarkedOuter_product_mark_eq Fmark.filtration φ hφ
    sectionMap hSectionFilt hsection (fun _ : (P.chart z).Variables => 1)
    (D.filtration.realification.polynomialOrbitCoordinates _ (P.candidate z).orbit)
    (localLeft z)
    (P.refilteredLocalCoordinates A Fmark φ hφ W Dref hDref Fref markedMiddle middle z)
    (localRight z) (hfactor z) (localLeftMark z) (localRightMark z)
    (hprojLeft z) (hprojRight z) (fullTaggedVariableWeight (X := X) J) leftMark rightMark kE kR hkE hkR
    (fun i => (u i : ℝ)) (fun i => ((P.chart z).chartValues u i : ℝ))
    (hleft z u hu) (hright z u hu)
  simp only [NilpotentLieFiltration.nativeFrozenMarkedOrbitCoordinates_realValue,
    P.refilteredLocalCoordinates_value A Fmark φ hφ W Dref hDref Fref markedMiddle middle,
    polynomialOrbitRealEval_integer] at he
  exact he.trans ((P.candidate z).mark_on_slice u hu)

include hsection hkE hkR hfactor hleft hright hcoset htests hσ1 H hH hchart hsmall hp in

theorem refilteredFrozenScore_ge_of_native_freezing
    {Bweight Lip ε : ℝ} (hBweight : 0 ≤ Bweight) (hLip : 0 ≤ Lip) (hε : 0 ≤ ε)
    (hweight : ∀ z : P.productive, ∀ u ∈ (P.chart z).slice.integerPoints,
      ‖weight ((P.chart z).physical u)‖ ≤ Bweight)
    (hlip : ∀ x, ((tests x).lipBound : ℝ) ≤ Lip)
    (hslow :
      letI := rightMetricSpace
        (hnil := D.filtration.realification.lowerCentralSeries_eq_bot) (D.basis.baseChange ℝ)
      ∀ z : P.productive, ∀ u ∈ (P.chart z).slice.integerPoints,
        dist (D.filtration.adaptedPolynomialRealValueHom (fun _ => 1) (fun i => (u i : ℝ))
          (localLeft z * (D.filtration.filteredRealPolynomialSection Fmark.filtration
            (fun _ => 1) sectionMap hSectionFilt (localLeftMark z))⁻¹)) kE ≤ ε)
    (z : P.productive) :
    scoreThreshold - Bweight * (Lip * ε) ≤
      P.refilteredFrozenScore A Fmark φ hφ W Dref Fref
        (D.filtration.frozenMarkedLeftOrbit Fmark.filtration (fullTaggedVariableWeight (X := X) J) sectionMap hSectionFilt leftMark kE)
        (D.filtration.frozenMarkedRightOrbit Fmark.filtration (fullTaggedVariableWeight (X := X) J) sectionMap hSectionFilt rightMark kR)
        markedMiddle middle z := by
  apply P.refilteredFrozenScore_ge_of_error A Fmark φ hφ W Dref Fref
    (D.filtration.frozenMarkedLeftOrbit Fmark.filtration (fullTaggedVariableWeight (X := X) J) sectionMap hSectionFilt leftMark kE)
    (D.filtration.frozenMarkedRightOrbit Fmark.filtration (fullTaggedVariableWeight (X := X) J) sectionMap hSectionFilt rightMark kR)
    markedMiddle middle hBweight (mul_nonneg hLip hε) hweight ?_ z
  intro z u hu
  exact P.refilteredFrozenObservable_error_of_native_freezing A Fmark φ hφ W Dref hDref Fref
    markedMiddle middle sectionMap hSectionFilt hsection leftMark rightMark kE kR hkE hkR
    localLeft localRight localLeftMark localRightMark hfactor hleft hright hcoset
    tests htests hσ1 H hH hchart hsmall hp hε hlip hslow z u hu

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedRetainedActualForecastFactory
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X] [DecidableEq X]
    {I E J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    [∀ j, Fintype (E j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j ex, coefficients (poly j) ex ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

variable (z : A.Path) (centerLift : ∀ j, U j)
    (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (f : AllocatedActualCoefficientIndex G X I E n B → ℤ)
    (hrecovered : AllocatedCenteredFramedRecoveredSampleAt B U b hb o S hR hσ poly hm
      centerLift z.1.val z.2.val sample f)
    (Dmod : ℕ) {Lrank : ℕ} (spatial : Fin Lrank ↪ G)
    (kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G)
    (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis
      (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j,a.val⟩)
    (e : Fin 2 × X ↪ G) (Pdim gainLog Qstride : ℝ)
    (primes : Finset ℕ) (hprime : ∀ p ∈ primes, p.Prime) (depth : ℕ → ℕ)
    (hgood : letI := actualForecastPrimeNeZero primes hprime
      (∏ p ∈ primes, p ^ largestTestedBadDepth depth
        (allocatedActualPrimeBad (allocatedShortAxis (I := I) U b S.value)
          spatial kernel block primes (modularForecastRankConstant m Dmod : ℝ)) p f) ≤
      (∏ x, stride x) ^ 2 * (smallPrimePowerCorrection (modularCoefficientPrimeThreshold m) *
        quantitativeBadPrimeRadius (gainLog + 8)))
    (hPdim : 0 ≤ Pdim) (hX : (Fintype.card X : ℝ) ≤ Pdim)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ Pdim)
    (hnX : 0 < Fintype.card X) (hgainLog : 0 ≤ gainLog) (hgainDim : gainLog ≤ Pdim)
    (hstride : ∀ x, (stride x : ℝ) ≤ Real.exp Qstride)
    (hdet : ∀ t : Fin 2,
      spatialMatrixBlockThreshold (Fintype.card X) (jointSpatialError gainLog) / 2 <
        |Matrix.det (fun i j : X => spatialMatrixNormalizedEntries e A.widths z.2.val (t,j,i))|)

noncomputable def allocatedRecoveredGoodForecastPath :
    ActualFixedSpatialForecastPath (Eout := E) B U b S hR hσ Dmod spatial kernel block
      (spatialTwoBlockEquiv e) (allocatedPhysicalRootBudget B U b S (fun _ => 0))
      S.value N τ 1 (preparedCenteredForecastSpatialLog Pdim)
      (2 * Fintype.card X * Qstride +
        (smallPrimePowerCorrection (modularCoefficientPrimeThreshold m) : ℝ) + gainLog + 11) 0 := by
  let commonTuple : G → IntegerScalarCubeBox Empty S.value :=
    fun _ _ => ⟨0, Finset.mem_Ico.mpr ⟨by omega, by exact_mod_cast S.positive⟩⟩
  have hnoise : z.2.val ∈ rectangularWeightIndices 0
      (narrowTrimmedSpatialWidths (allocatedPhysicalRootBudget B U b S (fun _ => 0)) τ ξ N) 1 := by
    simpa only [allocatedExternalCandidateWidths, allocatedExternalCandidateRootBudget_eq]
      using z.2.property
  exact preparedCenteredGoodActualForecastPath B U b S hR hσ hb o poly hm
    Dmod spatial kernel block e N τ ξ 1 Pdim
    ((Pdim + preparedCenteredForecastThresholdExponent) ^ preparedCenteredForecastThresholdExponent)
    0 gainLog Qstride z.1.val z.2.val centerLift sample f hrecovered
    commonTuple primes hprime depth (fun _ => 0) (fun _ _ => 0) stride hgood (by simp)
    (fun _ _ => 0) (fun _ _ => 1) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    (fun _ _ => by norm_num) hPdim hX hvars A.trim_pos A.narrow_pos A.size_pos
    hnoise hnX hgainLog hstride
    (preparedCenteredForecast_threshold_inverse hPdim hnX hX hgainLog hgainDim)
    (by simpa only [allocatedExternalCandidateWidths, allocatedExternalCandidateRootBudget_eq] using hdet)

omit [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))] in

theorem allocatedRecoveredGoodForecastPath_data :
    let path := allocatedRecoveredGoodForecastPath z centerLift sample f hrecovered Dmod spatial kernel block e Pdim gainLog Qstride
      primes hprime depth hgood hPdim hX hvars hnX hgainLog hgainDim hstride hdet
    path.center = centerLift ∧ path.base = z.1.val ∧ path.noise = z.2.val ∧
      path.sample = sample ∧ path.read = allocatedReplaceReadNoise B z.2.val f ∧
      path.primes = primes ∧ path.exponent = depth ∧ path.prescribed = (fun _ => 0) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

variable {Selected : Type}
    {selected : Selected → Σ j : Fin m, Fin (n j)} {δslice : ℝ}
    (setup : ActualFixedSpatialForecastSetup (X := X) (Eout := E)
      B U b S Dmod selected τ δslice)
    (hPmodel : preparedCenteredForecastSpatialLog Pdim ≤ setup.P)
    (hPbad : 2 * Fintype.card X * Qstride +
      (smallPrimePowerCorrection (modularCoefficientPrimeThreshold m) : ℝ) + gainLog + 11 ≤ setup.Pbad)

noncomputable def allocatedRecoveredGoodForecastPathForSetup :
    ActualFixedSpatialForecastPath (Eout := E) B U b S hR hσ Dmod spatial kernel block
      (spatialTwoBlockEquiv e) (allocatedPhysicalRootBudget B U b S (fun _ => 0))
      S.value N τ 1 setup.P setup.Pbad 0 :=
  (allocatedRecoveredGoodForecastPath z centerLift sample f hrecovered Dmod spatial kernel block e Pdim gainLog Qstride
    primes hprime depth hgood hPdim hX hvars hnX hgainLog hgainDim hstride hdet).enlargeBudgets
    hPmodel hPbad le_rfl

omit [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))] in

theorem allocatedRecoveredGoodForecastPathForSetup_data :
    let path := allocatedRecoveredGoodForecastPathForSetup z centerLift sample f hrecovered Dmod spatial kernel block e Pdim gainLog Qstride
      primes hprime depth hgood hPdim hX hvars hnX hgainLog hgainDim hstride hdet
      setup hPmodel hPbad
    path.center = centerLift ∧ path.base = z.1.val ∧ path.noise = z.2.val ∧
      path.sample = sample ∧ path.read = allocatedReplaceReadNoise B z.2.val f ∧
      path.primes = primes ∧ path.exponent = depth ∧ path.prescribed = (fun _ => 0) ∧
      path.origin = (fun _ _ => 0) ∧ path.lower = (fun _ _ => 0) ∧ path.width = (fun _ _ => 1) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
    {I E J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    [∀ j, Fintype (E j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j ex, coefficients (poly j) ex ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

def AllocatedRetainedActualForecastFactoryConclusion
    (bW : ∀ j, Basis (E j) ℤ
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (centerLift : ∀ j, U j)
    (sampleFn : (X → ℤ) → (Option (LayerSamplerVariables G I n B) × X → ℤ) →
      CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (readFn : (X → ℤ) → (Option (LayerSamplerVariables G I n B) × X → ℤ) →
      AllocatedActualCoefficientIndex G X I E n B → ℤ)
    (retained : Finset A.Path)
    (Dmod : ℕ) {Lrank : ℕ} (spatial : Fin Lrank ↪ G)
    (kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G)
    (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis
      (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j,a.val⟩)
    (e : Fin 2 × X ↪ G) (Ptest Crecovered : ℝ)
    {Selected : Type} {selected : Selected → Σ j : Fin m, Fin (n j)} {δslice : ℝ}
    (setup : ActualFixedSpatialForecastSetup (X := X) (Eout := E)
      B U b S Dmod selected τ δslice) : Prop :=
    ∃ path : retained → ActualFixedSpatialForecastPath (Eout := E) B U b S hR hσ
      Dmod spatial kernel block (spatialTwoBlockEquiv e)
      (allocatedPhysicalRootBudget B U b S (fun _ => 0)) (S.value : ℝ) N τ 1 setup.P setup.Pbad 0,
      (∀ z, AllocatedCenteredRecoveredSampleReadAt B U bW b hb o S hR hσ poly hm
        (allocatedShortAxis (I := I) U b S.value) spatial kernel block Crecovered
        center (path z).center (path z).base (sampleFn z.val.1.val) (readFn z.val.1.val)) ∧
      (∀ z, (path z).primes = boundedPrimes ⌈Real.exp (2 * Ptest)⌉₊) ∧
      (∀ z, (path z).exponent = fun p => Nat.log p ⌈Real.exp (2 * Ptest)⌉₊) ∧
      (∀ z, (path z).base = z.val.1.val) ∧
      (∀ z, (path z).noise = z.val.2.val) ∧
      (∀ z, (path z).sample = sampleFn z.val.1.val z.val.2.val) ∧
      (∀ z, (path z).read = allocatedReplaceReadNoise B z.val.2.val
        (allocatedJointFrameRead z.val.1.val (readFn z.val.1.val z.val.2.val))) ∧
      (∀ z, (path z).center = centerLift)

theorem exists_allocatedRetainedActualForecastFactory
    (bW : ∀ j, Basis (E j) ℤ
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (centerLift : ∀ j, U j)
    (sampleFn : (X → ℤ) → (Option (LayerSamplerVariables G I n B) × X → ℤ) →
      CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (readFn : (X → ℤ) → (Option (LayerSamplerVariables G I n B) × X → ℤ) →
      AllocatedActualCoefficientIndex G X I E n B → ℤ)
    (productive retained : Finset A.Path) (hsub : retained ⊆ productive)
    (Dmod : ℕ) {Lrank : ℕ} (spatial : Fin Lrank ↪ G)
    (kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G)
    (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis
      (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j,a.val⟩)
    (e : Fin 2 × X ↪ G) (Pdim gainLog Qstride Ptest Crecovered : ℝ)
    (hglobal : ∀ base, AllocatedCenteredRecoveredSampleReadAt B U bW b hb o S hR hσ
      poly hm (allocatedShortAxis (I := I) U b S.value) spatial kernel block Crecovered
      center centerLift base (sampleFn base) (readFn base))
    (hrecovered : ∀ z ∈ productive, AllocatedCenteredFramedRecoveredSampleAt B U b hb o S hR hσ
      poly hm centerLift z.1.val z.2.val (sampleFn z.1.val z.2.val)
        (allocatedJointFrameRead z.1.val (readFn z.1.val z.2.val)))
    (hgood : let primes := boundedPrimes ⌈Real.exp (2 * Ptest)⌉₊
      letI := actualForecastPrimeNeZero primes (boundedPrimes_prime _)
      ∀ z ∈ productive,
      (∏ p ∈ primes, p ^ largestTestedBadDepth (fun p => Nat.log p ⌈Real.exp (2 * Ptest)⌉₊)
        (allocatedActualPrimeBad (allocatedShortAxis (I := I) U b S.value)
          spatial kernel block primes (modularForecastRankConstant m Dmod : ℝ)) p
        (allocatedJointFrameRead z.1.val (readFn z.1.val z.2.val))) ≤
      (∏ x, stride x) ^ 2 * (smallPrimePowerCorrection (modularCoefficientPrimeThreshold m) *
        quantitativeBadPrimeRadius (gainLog + 8)))
    (hdet : ∀ z ∈ productive, ∀ t : Fin 2,
      spatialMatrixBlockThreshold (Fintype.card X) (jointSpatialError gainLog) / 2 <
        |Matrix.det (fun i j : X => spatialMatrixNormalizedEntries e A.widths z.2.val (t,j,i))|)
    (hPdim : 0 ≤ Pdim) (hX : (Fintype.card X : ℝ) ≤ Pdim)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ Pdim)
    (hnX : 0 < Fintype.card X) (hgainLog : 0 ≤ gainLog) (hgainDim : gainLog ≤ Pdim)
    (hstride : ∀ x, (stride x : ℝ) ≤ Real.exp Qstride)
    {Selected : Type} {selected : Selected → Σ j : Fin m, Fin (n j)} {δslice : ℝ}
    (setup : ActualFixedSpatialForecastSetup (X := X) (Eout := E)
      B U b S Dmod selected τ δslice)
    (hPmodel : preparedCenteredForecastSpatialLog Pdim ≤ setup.P)
    (hPbad : 2 * Fintype.card X * Qstride +
      (smallPrimePowerCorrection (modularCoefficientPrimeThreshold m) : ℝ) + gainLog + 11 ≤ setup.Pbad) :
    AllocatedRetainedActualForecastFactoryConclusion bW centerLift sampleFn readFn retained
      Dmod spatial kernel block e Ptest Crecovered setup := by
  let path := fun z : retained => allocatedRecoveredGoodForecastPathForSetup
    (A := A) z.val centerLift (sampleFn z.val.1.val z.val.2.val)
    (allocatedJointFrameRead z.val.1.val (readFn z.val.1.val z.val.2.val))
    (hrecovered z.val (hsub z.property)) Dmod spatial kernel block e Pdim gainLog Qstride
    (boundedPrimes ⌈Real.exp (2 * Ptest)⌉₊) (boundedPrimes_prime _)
    (fun p => Nat.log p ⌈Real.exp (2 * Ptest)⌉₊) (hgood z.val (hsub z.property))
    hPdim hX hvars hnX hgainLog hgainDim hstride (hdet z.val (hsub z.property))
    setup hPmodel hPbad
  have hdata (z : retained) := allocatedRecoveredGoodForecastPathForSetup_data
    (A := A) z.val centerLift (sampleFn z.val.1.val z.val.2.val)
    (allocatedJointFrameRead z.val.1.val (readFn z.val.1.val z.val.2.val))
    (hrecovered z.val (hsub z.property)) Dmod spatial kernel block e Pdim gainLog Qstride
    (boundedPrimes ⌈Real.exp (2 * Ptest)⌉₊) (boundedPrimes_prime _)
    (fun p => Nat.log p ⌈Real.exp (2 * Ptest)⌉₊) (hgood z.val (hsub z.property))
    hPdim hX hvars hnX hgainLog hgainDim hstride (hdet z.val (hsub z.property))
    setup hPmodel hPbad
  refine ⟨path, ?_, (fun z => (hdata z).2.2.2.2.2.1),
    (fun z => (hdata z).2.2.2.2.2.2.1), (fun z => (hdata z).2.1),
    (fun z => (hdata z).2.2.1), (fun z => (hdata z).2.2.2.1),
    (fun z => (hdata z).2.2.2.2.1), (fun z => (hdata z).1)⟩
  intro z
  rw [(hdata z).1, (hdata z).2.1]
  exact hglobal z.val.1.val

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedExternalCandidateRefilteredSupportedStep
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open VectorPolynomial NilpotentLieFiltration NilpotentLieBCHGroup
open scoped TensorProduct NNReal

variable {L M σ : Type*} [LieRing L] [LieAlgebra ℚ L]
  [LieRing M] [LieAlgebra ℚ M] {s d e n m : ℕ}
  (D : RationalFilteredNilmanifold L (s + 1) d)
  (E : RationalFilteredNilmanifold M (s + 1) e)
  (φ : L →ₗ⁅ℚ⁆ M)
  (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ E.filtration.layer j)
  (Q : RationalFilteredNilmanifold (L ⧸ D.filtration.layerIdeal (s + 1)) s n)
  (hQ : Q.filtration = D.filtration.quotientTop)
  (QF : RationalFilteredNilmanifold (M ⧸ E.filtration.layerIdeal (s + 1)) s m)
  (hQF : QF.filtration = E.filtration.quotientTop) {w : σ → ℕ}

theorem exists_marked_topQuotientOrbit_lift_externalFamily_on
    [PseudoMetricSpace Q.Space] [PseudoMetricSpace E.Space]
    {A : Type*} (K : ℝ≥0) (observable : A → D.RealGroup → ℂ) (allowed : A → Prop)
    (hrecovery : ∀ a, allowed a → ∀ source,
      positiveImageSlice (D.markedTopQuotientDiagram E φ Q) K
        (observable a) (D.markedTopQuotientDiagram E φ Q source).2
          (D.markedTopQuotientDiagram E φ Q source).1 = observable a source)
    (hsurj : ∀ j, ∀ y ∈ E.filtration.layer j, ∃ x ∈ D.filtration.layer j, φ x = y)
    (q : Q.filtration.realification.PolynomialOrbit w)
    (marked : E.filtration.realification.PolynomialOrbit w)
    (heq : D.topQuotientMarkedOrbit E φ hφ Q hQ QF hQF q = E.topQuotientOrbit QF hQF marked) :
    ∃ g : D.filtration.realification.PolynomialOrbit w,
      D.topQuotientOrbit Q hQ g = q ∧
      map (realLieHomToRat (realificationLieHom φ)).toLinearMap g.log = marked.log ∧
      ∀ a, allowed a → ∀ z : σ → ℝ,
        positiveImageSlice (D.markedTopQuotientDiagram E φ Q) K (observable a)
          (QuotientGroup.mk (E.filtration.realification.polynomialOrbitRealEval w z marked))
          (QuotientGroup.mk (Q.filtration.realification.polynomialOrbitRealEval w z q)) =
        observable a (D.filtration.realification.polynomialOrbitRealEval w z g) := by
  obtain ⟨g, hg, hm, hdiagram⟩ :=
    D.exists_marked_topQuotientOrbit_lift_diagram E φ hφ Q hQ QF hQF hsurj q marked heq
  refine ⟨g, hg, hm, ?_⟩
  intro a ha z
  have h := hrecovery a ha (D.filtration.realification.polynomialOrbitRealEval w z g)
  rw [hdiagram z] at h
  exact h

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}

namespace AllocatedExternalCandidateSampler

variable (A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center)

theorem sides_pos (k : LayerSamplerVariables G I n B) : 0 < A.sides k := by
  cases k with
  | inl g => exact S.positive
  | inr j => exact allocatedPrincipalSides_pos B U b S j

include A in

theorem trimMargin_proper (x : X) : 2 * spatialTrimMargin τ N x < N x := by
  obtain ⟨base, hbase⟩ := A.bases_nonempty
  obtain ⟨a, ha, _⟩ := Finset.mem_image.mp hbase
  have hx := (mem_integerBox _ _).mp ha x
  omega

theorem physical_mem_integerBox (hξ1 : ξ ≤ 1) (z : A.Path) (site : A.Site) :
    A.physical z site ∈ integerBox N := by
  have hroot : (∑ k, |(site.val k : ℝ)|) ≤
      allocatedExternalCandidateRootBudget B U b S := by
    rw [allocatedExternalCandidateRootBudget_eq]
    exact allocatedParameterSite_sum_bound B U b S site
  exact jointIntegerPhysicalSite_mem_box site.val N (spatialTrimMargin τ N)
    (fun x => (A.trimMargin_proper x).le) A.widths
    (narrowTrimmedSpatialWidths_fit
      (allocatedExternalCandidateRootBudget_nonneg B U b S) A.trim_pos hξ1
      site.val hroot N A.size_pos) z

end AllocatedExternalCandidateSampler

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I E J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center)

namespace AllocatedExternalLocalChart

variable {A} {chartCost : ℝ} (C : AllocatedExternalLocalChart (E := E) A chartCost)

theorem physical_mem_integerBox (hξ1 : ξ ≤ 1) (u : C.Variables → ℤ)
    (hu : u ∈ C.slice.integerPoints) : C.physical u ∈ integerBox N := by
  rw [C.physical_eq_sampler u (C.slice.integerPoints_subset_integerBox hu)]
  exact A.physical_mem_integerBox hξ1 C.path _

end AllocatedExternalLocalChart

namespace AllocatedExternalCandidateProblem

variable {L M ι κ : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s d f nD nF nQ nQF : ℕ}
    {D : RationalFilteredNilmanifold L (s + 1) d}
    (Fmark : RationalFilteredNilmanifold M (s + 1) f)
    (φ : L →ₗ⁅ℚ⁆ M)
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.filtration.layer j)
    {marked : Fmark.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}
    {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := E) A D Fmark.filtration φ marked
      observable weight cost massThreshold scoreThreshold)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (Dref : RationalFilteredNilmanifold
      (D.filtration.gradedRefiltrationSubalgebra W) (s + 1) nD)
    (hDref : Dref.filtration = D.filtration.gradedRefiltration W)
    (Fref : RationalFilteredNilmanifold
      (Fmark.filtration.gradedRefiltrationSubalgebra
        (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))) (s + 1) nF)
    (hFref : Fref.filtration = Fmark.filtration.gradedRefiltration
      (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ)))
    (Q : RationalFilteredNilmanifold
      ((D.filtration.gradedRefiltrationSubalgebra W) ⧸ Dref.filtration.layerIdeal (s + 1)) s nQ)
    (hQ : Q.filtration = Dref.filtration.quotientTop)
    (QF : RationalFilteredNilmanifold
      ((Fmark.filtration.gradedRefiltrationSubalgebra
        (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))) ⧸
        Fref.filtration.layerIdeal (s + 1)) s nQF)
    (hQF : QF.filtration = Fref.filtration.quotientTop)
    [PseudoMetricSpace Q.Space] [PseudoMetricSpace Fref.Space]

variable (left right : D.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J))
    (markedMiddle : Fref.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J))
    (K : ℝ≥0)

variable (hσ1 : ∀ j, σ j ≤ 1) (H : Fin m → ℝ) (hH : ∀ j, 0 ≤ H j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ H j * ‖v‖)
    (hsmall : ∀ j, H j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1 / 8)
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (middle : ∀ z : P.productive,
      AllocatedExternalLocalCandidate (P.chart z) Dref Fref.filtration (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) markedMiddle)
    (allowed : (X → ℤ) → Prop)
    (hphysical : ∀ z : P.productive, ∀ u ∈ (P.chart z).slice.integerPoints,
      allowed ((P.chart z).physical u))
    (hrecovery : ∀ x, allowed x → ∀ source, positiveImageSlice (Dref.markedTopQuotientDiagram Fref (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) Q) K
      (P.refilteredFrozenObservable A Fmark φ W Dref left right x)
      (Dref.markedTopQuotientDiagram Fref (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) Q source).2
      (Dref.markedTopQuotientDiagram Fref (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) Q source).1 =
        P.refilteredFrozenObservable A Fmark φ W Dref left right x source)

include hσ1 H hH hchart hsmall hp hphysical hrecovery in

theorem refilteredQuotientCandidate_score_eq_frozen_on (z : P.productive) :
    ((middle z).topQuotient Fref (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) (D.refilteredMarkedMap_mem_layer Fmark φ hφ W Dref hDref Fref hFref) Q hQ QF hQF).score
      (P.refilteredQuotientObservable A Fmark φ hφ W Dref Fref Q left right markedMiddle K)
      weight = P.refilteredFrozenScore A Fmark φ hφ W Dref Fref left right markedMiddle middle z := by
  unfold AllocatedExternalLocalCandidate.score refilteredFrozenScore
  apply congrArg Complex.re
  apply Finset.expect_congr rfl
  intro u hu
  congr 1
  rw [AllocatedExternalLocalCandidate.topQuotient_value]
  have htags := P.chartValues_eq_physicalIntegerPoint hσ1 H hH hchart hsmall hp z u hu
  have hmark := (middle z).mark_on_slice u hu
  rw [htags] at hmark
  have hr := hrecovery ((P.chart z).physical u) (hphysical z u hu)
    (Dref.filtration.realification.polynomialOrbitEval (fun _ => 1) u (middle z).orbit)
  simp only [RationalFilteredNilmanifold.markedTopQuotientDiagram, hmark] at hr
  exact hr

variable {frozenScoreThreshold : ℝ}
    (hscore : ∀ z : P.productive, frozenScoreThreshold ≤
      P.refilteredFrozenScore A Fmark φ hφ W Dref Fref left right markedMiddle middle z)

noncomputable def refilteredQuotientScoredProblem_on :
    AllocatedExternalCandidateProblem (E := E) A Q QF.filtration
      (Dref.topQuotientMarkedMap Fref (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) (D.refilteredMarkedMap_mem_layer Fmark φ hφ W Dref hDref Fref hFref)) (Fref.topQuotientOrbit QF hQF markedMiddle)
      (P.refilteredQuotientObservable A Fmark φ hφ W Dref Fref Q left right markedMiddle K)
      weight cost massThreshold frozenScoreThreshold where
  productive := P.productive
  mass := P.mass
  chart := P.chart
  chart_path := P.chart_path
  centerLift := P.centerLift
  chart_centerLift := P.chart_centerLift
  frozen_side := P.frozen_side
  candidate z := (middle z).topQuotient Fref (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) (D.refilteredMarkedMap_mem_layer Fmark φ hφ W Dref hDref Fref hFref) Q hQ QF hQF
  score z := by
    rw [P.refilteredQuotientCandidate_score_eq_frozen_on A Fmark φ hφ W Dref hDref Fref hFref
      Q hQ QF hQF left right markedMiddle K hσ1 H hH hchart hsmall hp middle allowed hphysical hrecovery z]
    exact hscore z

variable (hmarkFactor : ∀ z : P.productive, ∀ u ∈ (P.chart z).slice.integerPoints,
    realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
      (hM := Fmark.filtration.lowerCentralSeries_eq_bot) φ
      (D.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J) ((P.chart z).chartValues u) left *
        realificationMap (hnil := Dref.filtration.lowerCentralSeries_eq_bot)
          (hM := D.filtration.lowerCentralSeries_eq_bot)
          (D.filtration.gradedRefiltrationSubalgebra W).incl
          (Dref.filtration.realification.polynomialOrbitEval (fun _ => 1) u (middle z).orbit) *
        D.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J) ((P.chart z).chartValues u) right) =
      Fmark.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J) ((P.chart z).chartValues u) marked)

include hmarkFactor in

theorem conclusion_of_refilteredQuotientScored_on
    (db : Basis ι ℚ L) (dw : ι → ℕ)
    (hdb : ∀ j, D.filtration.layer j = Submodule.span ℚ (db '' {i | j ≤ dw i}))
    (fb : Basis κ ℚ M) (fw : κ → ℕ)
    (hfb : ∀ j, Fmark.filtration.layer j = Submodule.span ℚ (fb '' {i | j ≤ fw i}))
    (hW : BasisGradedSubmodule (D.filtration.associatedGradedBasis db dw hdb) dw W.toSubmodule)
    (hsurj : ∀ j, ∀ y ∈ Fmark.filtration.layer j, ∃ x ∈ D.filtration.layer j, φ x = y)
    {outputCost outputMass outputScore : ℝ}
    (lower : (P.refilteredQuotientScoredProblem_on A Fmark φ hφ W Dref hDref Fref hFref
      Q hQ QF hQF left right markedMiddle K hσ1 H hH hchart hsmall hp middle allowed hphysical hrecovery hscore).Conclusion
      outputCost outputMass outputScore) :
    Nonempty (P.Conclusion outputCost outputMass outputScore) := by
  have hcompat : Dref.topQuotientMarkedOrbit Fref (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) (D.refilteredMarkedMap_mem_layer Fmark φ hφ W Dref hDref Fref hFref) Q hQ QF hQF lower.ambient =
      Fref.topQuotientOrbit QF hQF markedMiddle := by
    apply Subtype.ext
    apply NilpotentLieBCHGroup.ext
    exact lower.marked
  obtain ⟨ambientMiddle, _, hmarkedMiddle, hevalMiddle⟩ :=
    Dref.exists_marked_topQuotientOrbit_lift_externalFamily_on Fref (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) (D.refilteredMarkedMap_mem_layer Fmark φ hφ W Dref hDref Fref hFref) Q hQ QF hQF K
      (P.refilteredFrozenObservable A Fmark φ W Dref left right) allowed hrecovery
      (D.refilteredMarkedMap_layer_surjective Fmark φ hφ W Dref hDref Fref hFref
        db dw hdb fb fw hfb hW hsurj)
      lower.ambient markedMiddle hcompat
  let candidate := D.externalCandidateOrbit W Dref hDref (fullTaggedVariableWeight (X := X) J) left right ambientMiddle
  obtain ⟨restored, hmark, _, hkeep⟩ :=
    D.filtration.exists_formal_marked_orbit_restoration Fmark.filtration φ hφ
      fb fw hfb hsurj (fullTaggedVariableWeight (X := X) J) candidate marked
  have hretained (z : P.productive) (u : (P.chart z).Variables → ℤ)
      (hu : u ∈ (P.chart z).slice.integerPoints) :
      D.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J) ((P.chart z).chartValues u) restored =
        D.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J) ((P.chart z).chartValues u) candidate := by
    have hk := hkeep (fun i => ((P.chart z).chartValues u i : ℝ)) (by
      simpa only [polynomialOrbitRealEval_integer] using
        P.refilteredScoredAssembly_mark_on_slice A Fmark φ hφ W Dref hDref Fref left right
          markedMiddle middle hmarkFactor ambientMiddle hmarkedMiddle z u hu)
    simpa only [polynomialOrbitRealEval_integer] using hk
  refine ⟨{
    ambient := restored
    marked := hmark
    retained := lower.retained
    subset := lower.subset
    mass := lower.mass
    step := lower.step
    step_pos := lower.step_pos
    slice := lower.slice
    dense := lower.dense
    inside := lower.inside
    score := ?_
  }⟩
  intro z
  apply (lower.score z).trans_eq
  unfold ambientScore
  apply congrArg Complex.re
  apply Finset.expect_congr rfl
  intro u hu
  let zp : P.productive := ⟨z.val, lower.subset z.property⟩
  have huOriginal : u ∈ (P.chart zp).slice.integerPoints := lower.inside z hu
  have htags := P.chartValues_eq_physicalIntegerPoint hσ1 H hH hchart hsmall hp zp u huOriginal
  change weight ((P.chart zp).physical u) *
      P.refilteredQuotientObservable A Fmark φ hφ W Dref Fref Q left right markedMiddle K
        ((P.chart zp).physical u)
        (QuotientGroup.mk (Q.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J)
          ((P.chart zp).chartValues u) lower.ambient)) =
    weight ((P.chart zp).physical u) * observable ((P.chart zp).physical u)
      (QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J)
        ((P.chart zp).chartValues u) restored))
  congr 1
  rw [hretained zp u huOriginal]
  have ha := D.externalCandidateOrbit_realEval W Dref hDref (fullTaggedVariableWeight (X := X) J) left right ambientMiddle
    (fun i => ((P.chart zp).chartValues u i : ℝ))
  simp only [polynomialOrbitRealEval_integer] at ha
  change _ = observable ((P.chart zp).physical u)
    (QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J)
      ((P.chart zp).chartValues u) (D.externalCandidateOrbit W Dref hDref (fullTaggedVariableWeight (X := X) J) left right ambientMiddle)))
  rw [ha]
  have hr := hevalMiddle ((P.chart zp).physical u) (hphysical zp u huOriginal)
    (fun i => ((P.chart zp).chartValues u i : ℝ))
  simp only [polynomialOrbitRealEval_integer] at hr
  simpa only [refilteredQuotientObservable, refilteredFrozenObservable, ← htags] using hr

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedExternalCandidateFiniteFreezingDictionaryProducer
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I E J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center)

namespace AllocatedExternalCandidateProblem

variable {L M ι κ : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s d f nD nF nQ nQF : ℕ}
    {D : RationalFilteredNilmanifold L (s + 1) d}
    (Fmark : RationalFilteredNilmanifold M (s + 1) f)
    (φ : L →ₗ⁅ℚ⁆ M)
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.filtration.layer j)
    {marked : Fmark.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}
    {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := E) A D Fmark.filtration φ marked
      observable weight cost massThreshold scoreThreshold)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (Dref : RationalFilteredNilmanifold
      (D.filtration.gradedRefiltrationSubalgebra W) (s + 1) nD)
    (hDref : Dref.filtration = D.filtration.gradedRefiltration W)
    (Fref : RationalFilteredNilmanifold
      (Fmark.filtration.gradedRefiltrationSubalgebra
        (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))) (s + 1) nF)
    (hFref : Fref.filtration = Fmark.filtration.gradedRefiltration
      (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ)))

    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (markedMiddle : Fref.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J))
    (middle : ∀ z : P.productive,
      AllocatedExternalLocalCandidate (P.chart z) Dref Fref.filtration (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) markedMiddle)

variable (sectionMap : M →ₗ[ℚ] L)
    (hSectionFilt : ∀ j, ∀ y ∈ Fmark.filtration.layer j, sectionMap y ∈ D.filtration.layer j)
    (hsection : Function.RightInverse sectionMap φ)
    (leftMark rightMark : Fmark.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J))
    (kE kR : D.RealGroup)
    (hkE : realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
      (hM := Fmark.filtration.lowerCentralSeries_eq_bot) φ kE = 1)
    (hkR : realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
      (hM := Fmark.filtration.lowerCentralSeries_eq_bot) φ kR = 1)
    (localLeft localRight : ∀ z : P.productive,
      (D.filtration.realification.adaptedPolynomialFiltration
        (fun _ : (P.chart z).Variables => 1)).Group)
    (localLeftMark localRightMark : ∀ z : P.productive,
      (Fmark.filtration.realification.adaptedPolynomialFiltration
        (fun _ : (P.chart z).Variables => 1)).Group)
    (hleft : ∀ z : P.productive, ∀ u ∈ (P.chart z).slice.integerPoints,
      Fmark.filtration.adaptedPolynomialRealValueHom (fun _ => 1) (fun i => (u i : ℝ))
        (localLeftMark z) =
      Fmark.filtration.realification.polynomialOrbitRealEval (fullTaggedVariableWeight (X := X) J)
        (fun i => ((P.chart z).chartValues u i : ℝ)) leftMark)
    (hright : ∀ z : P.productive, ∀ u ∈ (P.chart z).slice.integerPoints,
      Fmark.filtration.adaptedPolynomialRealValueHom (fun _ => 1) (fun i => (u i : ℝ))
        (localRightMark z) =
      Fmark.filtration.realification.polynomialOrbitRealEval (fullTaggedVariableWeight (X := X) J)
        (fun i => ((P.chart z).chartValues u i : ℝ)) rightMark)
    (hσ1 : ∀ j, σ j ≤ 1) (H : Fin m → ℝ) (hH : ∀ j, 0 ≤ H j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ H j * ‖v‖)
    (hsmall : ∀ j, H j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1 / 8)
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))

omit [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] in
include hleft hright hσ1 H hH hchart hsmall hp in

theorem refilteredFrozenObservable_eq_localFrozen
    (z : P.productive) (u : (P.chart z).Variables → ℤ)
    (hu : u ∈ (P.chart z).slice.integerPoints) :
    P.refilteredFrozenObservable A Fmark φ W Dref
      (D.filtration.frozenMarkedLeftOrbit Fmark.filtration (fullTaggedVariableWeight (X := X) J) sectionMap hSectionFilt leftMark kE)
      (D.filtration.frozenMarkedRightOrbit Fmark.filtration (fullTaggedVariableWeight (X := X) J) sectionMap hSectionFilt rightMark kR)
      ((P.chart z).physical u)
      (Dref.filtration.realification.polynomialOrbitEval (fun _ => 1) u (middle z).orbit) =
    observable ((P.chart z).physical u) (QuotientGroup.mk
      (D.filtration.adaptedPolynomialRealValueHom (fun _ => 1) (fun i => (u i : ℝ))
        (D.filtration.frozenMarkedLeft Fmark.filtration (fun _ => 1) sectionMap hSectionFilt
            (localLeftMark z) kE *
          P.refilteredLocalCoordinates A Fmark φ hφ W Dref hDref Fref markedMiddle middle z *
          D.filtration.frozenMarkedRight Fmark.filtration (fun _ => 1) sectionMap hSectionFilt
            (localRightMark z) kR))) := by
  have hl := D.filtration.frozenMarkedLeftOrbit_realEval_eq_local Fmark.filtration (fullTaggedVariableWeight (X := X) J)
    sectionMap hSectionFilt leftMark kE (fun _ : (P.chart z).Variables => 1)
    (localLeftMark z) (fun i => (u i : ℝ))
    (fun i => ((P.chart z).chartValues u i : ℝ)) (hleft z u hu)
  have hr := D.filtration.frozenMarkedRightOrbit_realEval_eq_local Fmark.filtration (fullTaggedVariableWeight (X := X) J)
    sectionMap hSectionFilt rightMark kR (fun _ : (P.chart z).Variables => 1)
    (localRightMark z) (fun i => (u i : ℝ))
    (fun i => ((P.chart z).chartValues u i : ℝ)) (hright z u hu)
  simp only [polynomialOrbitRealEval_integer] at hl hr
  have htags := P.chartValues_eq_physicalIntegerPoint hσ1 H hH hchart hsmall hp z u hu
  unfold refilteredFrozenObservable
  rw [← htags, hl, hr]
  simp only [map_mul,
    P.refilteredLocalCoordinates_value A Fmark φ hφ W Dref hDref Fref markedMiddle middle]

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I E J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center)

namespace AllocatedExternalCandidateProblem

variable {L M ι κ : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s d f nD nF nQ nQF : ℕ}
    {D : RationalFilteredNilmanifold L (s + 1) d}
    (Fmark : RationalFilteredNilmanifold M (s + 1) f)
    (φ : L →ₗ⁅ℚ⁆ M)
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.filtration.layer j)
    {marked : Fmark.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}
    {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := E) A D Fmark.filtration φ marked
      observable weight cost massThreshold scoreThreshold)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (Dref : RationalFilteredNilmanifold
      (D.filtration.gradedRefiltrationSubalgebra W) (s + 1) nD)
    (hDref : Dref.filtration = D.filtration.gradedRefiltration W)
    (Fref : RationalFilteredNilmanifold
      (Fmark.filtration.gradedRefiltrationSubalgebra
        (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))) (s + 1) nF)
    (hFref : Fref.filtration = Fmark.filtration.gradedRefiltration
      (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ)))

    (markedMiddle : Fref.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J))
    (middle : ∀ z : P.productive,
      AllocatedExternalLocalCandidate (P.chart z) Dref Fref.filtration (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) markedMiddle)

namespace Refinement
variable {A Fmark φ P} {newCost newMass newScore : ℝ}
    (refinement : P.Refinement newCost newMass newScore)

noncomputable def refilteredMiddle : ∀ z : refinement.problem.productive,
    AllocatedExternalLocalCandidate (refinement.problem.chart z) Dref Fref.filtration (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W)
      markedMiddle := fun z =>
  (middle ⟨z.val, refinement.subset z.property⟩).refineSlice
    (refinement.step z) (refinement.step_pos z) (refinement.slice z) (refinement.dense z)
    (refinement.inside z)

end Refinement

variable {Index : Type*} [Fintype Index] [Nonempty Index]
    (sectionMap : M →ₗ[ℚ] L)
    (hSectionFilt : ∀ j, ∀ y ∈ Fmark.filtration.layer j, sectionMap y ∈ D.filtration.layer j)
    (leftMark rightMark : Fmark.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J))
    (leftCenter rightCenter : Index → D.RealGroup)

theorem exists_frozen_refinement_of_local_slices
    {newCost frozenThreshold Bweight ε : ℝ}
    (hcost : cost ≤ newCost) (hBweight : 0 ≤ Bweight) (hε : 0 ≤ ε)
    (step : P.productive → ℕ) (hstep : ∀ z, 0 < step z)
    (slice : ∀ z : P.productive,
      ResidueBoxSlice (fun i : (P.chart z).Variables => A.sides i.val) (step z))
    (hdense : ∀ z, IsDenseCommonStrideBox (fun i : (P.chart z).Variables => A.sides i.val)
      newCost (slice z).integerPoints)
    (hinside : ∀ z, (slice z).integerPoints ⊆ (P.chart z).slice.integerPoints)
    (label : P.productive → Index)
    (hweight : ∀ z, ∀ u ∈ (slice z).integerPoints, ‖weight ((P.chart z).physical u)‖ ≤ Bweight)
    (herror : ∀ z, ∀ u ∈ (slice z).integerPoints,
      ‖observable ((P.chart z).physical u) ((P.candidate z).value u) -
        P.refilteredFrozenObservable A Fmark φ W Dref
          (D.filtration.frozenMarkedLeftOrbit Fmark.filtration (fullTaggedVariableWeight (X := X) J) sectionMap hSectionFilt
            leftMark (leftCenter (label z)))
          (D.filtration.frozenMarkedRightOrbit Fmark.filtration (fullTaggedVariableWeight (X := X) J) sectionMap hSectionFilt
            rightMark (rightCenter (label z)))
          ((P.chart z).physical u)
          (Dref.filtration.realification.polynomialOrbitEval (fun _ => 1) u (middle z).orbit)‖ ≤ ε)
    (hfrozen : ∀ z, frozenThreshold ≤
      (𝔼 u ∈ (slice z).integerPoints, weight ((P.chart z).physical u) *
        P.refilteredFrozenObservable A Fmark φ W Dref
          (D.filtration.frozenMarkedLeftOrbit Fmark.filtration (fullTaggedVariableWeight (X := X) J) sectionMap hSectionFilt
            leftMark (leftCenter (label z)))
          (D.filtration.frozenMarkedRightOrbit Fmark.filtration (fullTaggedVariableWeight (X := X) J) sectionMap hSectionFilt
            rightMark (rightCenter (label z)))
          ((P.chart z).physical u)
          (Dref.filtration.realification.polynomialOrbitEval (fun _ => 1) u (middle z).orbit)).re) :
    ∃ chosen : Index,
      ∃ refinement : P.Refinement newCost
        (massThreshold / (Fintype.card Index : ℝ)) (frozenThreshold - Bweight * ε),
      ∀ z : refinement.problem.productive, frozenThreshold ≤
        refinement.problem.refilteredFrozenScore A Fmark φ hφ W Dref Fref
          (D.filtration.frozenMarkedLeftOrbit Fmark.filtration (fullTaggedVariableWeight (X := X) J) sectionMap hSectionFilt
            leftMark (leftCenter chosen))
          (D.filtration.frozenMarkedRightOrbit Fmark.filtration (fullTaggedVariableWeight (X := X) J) sectionMap hSectionFilt
            rightMark (rightCenter chosen)) markedMiddle
          (refinement.refilteredMiddle hφ W Dref Fref markedMiddle middle) z := by
  have hscore (z : P.productive) : frozenThreshold - Bweight * ε ≤
      (𝔼 u ∈ (slice z).integerPoints, weight ((P.chart z).physical u) *
        observable ((P.chart z).physical u) ((P.candidate z).value u)).re := by
    have he := complex_expect_error_le (slice z).integerPoints
      (fun u => weight ((P.chart z).physical u) *
        observable ((P.chart z).physical u) ((P.candidate z).value u))
      (fun u => weight ((P.chart z).physical u) *
        P.refilteredFrozenObservable A Fmark φ W Dref
          (D.filtration.frozenMarkedLeftOrbit Fmark.filtration (fullTaggedVariableWeight (X := X) J) sectionMap hSectionFilt
            leftMark (leftCenter (label z)))
          (D.filtration.frozenMarkedRightOrbit Fmark.filtration (fullTaggedVariableWeight (X := X) J) sectionMap hSectionFilt
            rightMark (rightCenter (label z)))
          ((P.chart z).physical u)
          (Dref.filtration.realification.polynomialOrbitEval (fun _ => 1) u (middle z).orbit))
      (mul_nonneg hBweight hε) (by
        intro u hu
        rw [← mul_sub, norm_mul]
        exact mul_le_mul (hweight z u hu) (herror z u hu) (norm_nonneg _) hBweight)
    have hre := (Complex.abs_re_le_norm _).trans he
    rw [Complex.sub_re] at hre
    have hlo := (abs_le.mp hre).1
    have hs := hfrozen z
    linarith
  let initial : P.Refinement newCost massThreshold (frozenThreshold - Bweight * ε) := {
    retained := P.productive
    subset := fun _ hz => hz
    mass := P.mass
    cost_le := hcost
    step := step
    step_pos := hstep
    slice := slice
    dense := hdense
    inside := hinside
    scoreLower := hscore }
  obtain ⟨chosen, paths, hpaths, hmass, hlabel⟩ := initial.exists_common_label label
  let refinement := initial.restrictPaths paths hpaths hmass
  refine ⟨chosen, refinement, ?_⟩
  intro z
  have hl : label ⟨z.val, hpaths z.property⟩ = chosen := hlabel z
  have hs := hfrozen ⟨z.val, hpaths z.property⟩
  rw [hl] at hs
  exact hs

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I E J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

namespace AllocatedExternalCandidateProblem

variable {L M κ : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s d f nD nF : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L (s + 1) d}
    (Fmark : RationalFilteredNilmanifold M (s + 1) f)
    (φ : L →ₗ⁅ℚ⁆ M)
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.filtration.layer j)
    {marked : Fmark.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}
    {cost massThreshold scoreThreshold : ℝ}
    (P₀ : AllocatedExternalCandidateProblem (E := E) A D Fmark.filtration φ marked
      observable weight cost massThreshold scoreThreshold)
    (keep : LayerSamplerVariables G I n B → Prop)
    (hkeep : ∀ z : P₀.productive, (P₀.chart z).keep = keep)

variable (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (Dref : RationalFilteredNilmanifold
      (D.filtration.gradedRefiltrationSubalgebra W) (s + 1) nD)
    (hDref : Dref.filtration = D.filtration.gradedRefiltration W)
    (Fref : RationalFilteredNilmanifold
      (Fmark.filtration.gradedRefiltrationSubalgebra
        (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))) (s + 1) nF)
    (markedMiddle : Fref.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J))
    (middle : ∀ z : (P₀.withKeep keep hkeep).productive,
      AllocatedExternalLocalCandidate ((P₀.withKeep keep hkeep).chart z) Dref Fref.filtration
        (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) markedMiddle)
    (sectionMap : M →ₗ[ℚ] L)
    (hSectionFilt : ∀ j, ∀ y ∈ Fmark.filtration.layer j, sectionMap y ∈ D.filtration.layer j)
    (c : Basis κ ℚ M)
    (leftMark rightMark : Fmark.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J))
    (localLeft localRight : (P₀.withKeep keep hkeep).productive →
      (D.filtration.realification.adaptedPolynomialFiltration (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1)).Group)
    (localLeftMark localRightMark : (P₀.withKeep keep hkeep).productive →
      (Fmark.filtration.realification.adaptedPolynomialFiltration (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1)).Group)
    (hfactor : ∀ z : (P₀.withKeep keep hkeep).productive,
      (show (D.filtration.realification.adaptedPolynomialFiltration
          (fun _ : ((P₀.withKeep keep hkeep).chart z).Variables => 1)).Group from localLeft z) *
        (P₀.withKeep keep hkeep).refilteredLocalCoordinates A Fmark φ hφ W Dref hDref Fref
          markedMiddle middle z *
        (show (D.filtration.realification.adaptedPolynomialFiltration
          (fun _ : ((P₀.withKeep keep hkeep).chart z).Variables => 1)).Group from localRight z) =
      D.filtration.realification.polynomialOrbitCoordinates _ ((P₀.withKeep keep hkeep).candidate z).orbit)
    (hprojLeft : ∀ z, D.filtration.realPolynomialGroupMap Fmark.filtration φ hφ
      (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1) (localLeft z) = localLeftMark z)
    (hprojRight : ∀ z, D.filtration.realPolynomialGroupMap Fmark.filtration φ hφ
      (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1) (localRight z) = localRightMark z)
    (hleft : ∀ z : (P₀.withKeep keep hkeep).productive, ∀ u ∈ ((P₀.withKeep keep hkeep).chart z).slice.integerPoints,
      Fmark.filtration.adaptedPolynomialRealValueHom (fun _ => 1) (fun i => (u i : ℝ))
        (localLeftMark z) =
      Fmark.filtration.realification.polynomialOrbitRealEval (fullTaggedVariableWeight (X := X) J)
        (fun i => (((P₀.withKeep keep hkeep).chart z).chartValues u i : ℝ)) leftMark)
    (hright : ∀ z : (P₀.withKeep keep hkeep).productive, ∀ u ∈ ((P₀.withKeep keep hkeep).chart z).slice.integerPoints,
      Fmark.filtration.adaptedPolynomialRealValueHom (fun _ => 1) (fun i => (u i : ℝ))
        (localRightMark z) =
      Fmark.filtration.realification.polynomialOrbitRealEval (fullTaggedVariableWeight (X := X) J)
        (fun i => (((P₀.withKeep keep hkeep).chart z).chartValues u i : ℝ)) rightMark)
    (tests : (X → ℤ) → D.Niltest (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1))
    (htests : ∀ x, (tests x).observable = observable x)
    (hσ1 : ∀ j, σ j ≤ 1) (H : Fin m → ℝ) (hH : ∀ j, 0 ≤ H j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ H j * ‖v‖)
    (hsmall : ∀ j, H j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1 / 8)
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))

include hDref hfactor hprojLeft hprojRight hleft hright htests hσ1 H hH hchart hsmall hp

theorem exists_finite_freezing_refinement
    {l : ℕ} {slow ε budget Bweight Bobs Lip frozenThreshold θ densityCost : ℝ}
    (hfreeze : D.ExternalMarkedAffineSliceFreezing (X := X → ℤ) Fmark.filtration c φ hφ
      (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1) sectionMap hSectionFilt l
      (fun i : { i : LayerSamplerVariables G I n B // keep i } => (A.sides i.val : ℝ)) slow ε budget)
    (hslowLeft : ∀ z, D.filtration.PolynomialSlowBound D.basis (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1)
      (fun i : { i : LayerSamplerVariables G I n B // keep i } => (A.sides i.val : ℝ)) slow (localLeft z))
    (hslowMark : ∀ z, Fmark.filtration.PolynomialSlowBound c (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1)
      (fun i : { i : LayerSamplerVariables G I n B // keep i } => (A.sides i.val : ℝ)) slow (localLeftMark z))
    (hrationalRight : ∀ z, D.filtration.PolynomialRationalGrid D.basis
      (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1) l (localRight z))
    (hrationalMark : ∀ z, Fmark.filtration.PolynomialRationalGrid c
      (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1) l (localRightMark z))
    (hdensity : ∀ z : (P₀.withKeep keep hkeep).productive,
      IsDenseCommonStrideBox
        (fun i : ((P₀.withKeep keep hkeep).chart z).Variables => A.sides i.val)
        densityCost ((P₀.withKeep keep hkeep).chart z).slice.integerPoints)
    (hfloor : ∀ i : { i : LayerSamplerVariables G I n B // keep i },
      Real.exp densityCost * max 2 (2 * budget * max 1 budget) ≤ (A.sides i.val : ℝ))
    (hBweight : 0 ≤ Bweight) (hBobs : 0 ≤ Bobs) (hLip : 0 ≤ Lip) (hε : 0 ≤ ε)
    (hweight : ∀ x, ‖weight x‖ ≤ Bweight)
    (hnorm : ∀ x, ((tests x).normBound : ℝ) ≤ Bobs)
    (hlip : ∀ x, ((tests x).lipBound : ℝ) ≤ Lip)
    (hthreshold : 0 ≤ frozenThreshold) (hθ : 0 < θ)
    (hbudget : frozenThreshold + Bweight * (Lip * ε) + (Bweight * Bobs) * θ < scoreThreshold) :
    ∃ grid Q modulus denominator rightCount : ℕ,
      0 < grid ∧ 0 < Q ∧ (Q : ℝ) ≤ max 1 budget ∧ 0 < modulus ∧
      0 < denominator ∧ 0 < rightCount ∧
      (Fintype.card (Fin d → Fin (grid + 1)) : ℝ) ≤ budget ∧
      (Fintype.card ({ i : LayerSamplerVariables G I n B // keep i } → Fin (Q + 1)) : ℝ) ≤ budget ∧
      (modulus : ℝ) ≤ budget ∧ (denominator : ℝ) ≤ budget ∧ (rightCount : ℝ) ≤ budget ∧
      (Fintype.card ((Fin d → Fin (grid + 1)) × Fin rightCount) : ℝ) ≤ budget ^ 2 ∧
      ∃ (left : (Fin d → Fin (grid + 1)) → D.RealGroup) (right : Fin rightCount → D.RealGroup),
        (∀ i, realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
          (hM := Fmark.filtration.lowerCentralSeries_eq_bot) φ (left i) = 1 ∧
          ∀ k, |(D.basis.baseChange ℝ).repr (left i).coord k| ≤ budget) ∧
        (∀ j, realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
          (hM := Fmark.filtration.lowerCentralSeries_eq_bot) φ (right j) = 1 ∧
          (∀ k, |(D.basis.baseChange ℝ).repr (right j).coord k| ≤ budget) ∧
          (D.basis.baseChange ℝ).equivFun (right j).coord ∈ realDenominatorGrid denominator) ∧
        ∃ chosen : (Fin d → Fin (grid + 1)) × Fin rightCount,
          ∃ refinement : (P₀.withKeep keep hkeep).Refinement
            (max cost (densityCost +
              Real.log ((4 * modulus * Q * (Fintype.card { i : LayerSamplerVariables G I n B // keep i } + 1 : ℝ)) / θ)))
            (massThreshold / (Fintype.card ((Fin d → Fin (grid + 1)) × Fin rightCount) : ℝ))
            (frozenThreshold - Bweight * (Lip * ε)),
          ∀ z : refinement.problem.productive, frozenThreshold ≤
            refinement.problem.refilteredFrozenScore A Fmark φ hφ W Dref Fref
              (D.filtration.frozenMarkedLeftOrbit Fmark.filtration
                (fullTaggedVariableWeight (X := X) J) sectionMap hSectionFilt leftMark (left chosen.1))
              (D.filtration.frozenMarkedRightOrbit Fmark.filtration
                (fullTaggedVariableWeight (X := X) J) sectionMap hSectionFilt rightMark (right chosen.2))
              markedMiddle (refinement.refilteredMiddle hφ W Dref Fref markedMiddle middle) z := by
  obtain ⟨grid, Q, modulus, denominator, rightCount, hgrid, hQ, hQbound, hmodulus,
    hdenominator, hrightCount, hgridCard, hcellCard, hmodulusBound,
    hdenominatorBound, hrightBound, hpair, left, right, hleftCenters, hrightCenters,
    hselect⟩ := hfreeze
  let : Nonempty (Fin rightCount) := ⟨⟨0, hrightCount⟩⟩
  have hlength (z : (P₀.withKeep keep hkeep).productive) (i : { i : LayerSamplerVariables G I n B // keep i }) :
      max 2 (2 * budget * max 1 budget) ≤ (((P₀.withKeep keep hkeep).chart z).slice.length i : ℝ) := by
    calc
      _ = Real.exp (-densityCost) *
          (Real.exp densityCost * max 2 (2 * budget * max 1 budget)) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (-densityCost) * (A.sides i.val : ℝ) :=
        mul_le_mul_of_nonneg_left (hfloor i) (Real.exp_nonneg _)
      _ ≤ _ := ((P₀.withKeep keep hkeep).chart z).slice.length_lower_of_dense ((P₀.withKeep keep hkeep).chart z).step_pos (hdensity z) i
  have htwo (z : (P₀.withKeep keep hkeep).productive) (i : { i : LayerSamplerVariables G I n B // keep i }) : 2 ≤ ((P₀.withKeep keep hkeep).chart z).slice.length i := by
    exact_mod_cast (le_max_left (2 : ℝ) _).trans (hlength z i)
  have hlong (z : (P₀.withKeep keep hkeep).productive) (i : { i : LayerSamplerVariables G I n B // keep i }) :
      2 * budget * max 1 budget ≤ (((P₀.withKeep keep hkeep).chart z).slice.length i : ℝ) :=
    (le_max_right (2 : ℝ) _).trans (hlength z i)
  have hlocal (z : (P₀.withKeep keep hkeep).productive) :=
    ((P₀.withKeep keep hkeep).chart z).finiteFreezing_of_selection ((P₀.withKeep keep hkeep).candidate z) sectionMap hSectionFilt
      (localLeftMark z) (localRightMark z)
      ((P₀.withKeep keep hkeep).refilteredLocalCoordinates A Fmark φ hφ W Dref hDref Fref markedMiddle middle z)
      Q modulus hQ hmodulus left right tests weight hQbound hmodulusBound
      (htwo z) (hlong z) (hdensity z) hθ (mul_nonneg hBweight (mul_nonneg hLip hε))
      (by simpa only [htests] using (P₀.withKeep keep hkeep).score z)
      (by
        intro hNp hparent hwidth hlarge hindexed
        obtain ⟨_, hselected⟩ := hselect (localLeft z) (localLeftMark z)
          (localRight z) (localRightMark z) (hslowLeft z) (hslowMark z)
          (hrationalRight z) (hrationalMark z) (hprojLeft z) (hprojRight z)
        exact hselected tests ((P₀.withKeep keep hkeep).chart z).physical (fun u => weight (((P₀.withKeep keep hkeep).chart z).physical u))
          Bweight Bobs Lip hBweight hBobs hLip (fun u _ => hweight _) hnorm hlip
          (((P₀.withKeep keep hkeep).chart z).freezingNativeOrbit ((P₀.withKeep keep hkeep).candidate z))
          ((P₀.withKeep keep hkeep).refilteredLocalCoordinates A Fmark φ hφ W Dref hDref Fref markedMiddle middle z)
          (hfactor z) ((P₀.withKeep keep hkeep).chart z).slice.length hNp
          (fun i => (((P₀.withKeep keep hkeep).chart z).slice.start i : ℤ)) ((P₀.withKeep keep hkeep).chart z).step
          hparent hwidth hlarge frozenThreshold θ scoreThreshold hthreshold hθ hindexed hbudget)
  choose slice hdense hinside ileft iright herror _hweighted hfrozen _hscore using hlocal
  have hvalue (z : (P₀.withKeep keep hkeep).productive) (i : Fin d → Fin (grid + 1)) (j : Fin rightCount)
      (u : ((P₀.withKeep keep hkeep).chart z).Variables → ℤ) (hu : u ∈ ((P₀.withKeep keep hkeep).chart z).slice.integerPoints) :
      ((P₀.withKeep keep hkeep).chart z).freezingFrozenValue sectionMap hSectionFilt
        (localLeftMark z) (localRightMark z)
        ((P₀.withKeep keep hkeep).refilteredLocalCoordinates A Fmark φ hφ W Dref hDref Fref markedMiddle middle z)
        tests (left i) (right j) u =
      (P₀.withKeep keep hkeep).refilteredFrozenObservable A Fmark φ W Dref
        (D.filtration.frozenMarkedLeftOrbit Fmark.filtration
          (fullTaggedVariableWeight (X := X) J) sectionMap hSectionFilt leftMark (left i))
        (D.filtration.frozenMarkedRightOrbit Fmark.filtration
          (fullTaggedVariableWeight (X := X) J) sectionMap hSectionFilt rightMark (right j))
        (((P₀.withKeep keep hkeep).chart z).physical u)
        (Dref.filtration.realification.polynomialOrbitEval (fun _ => 1) u (middle z).orbit) := by
    symm
    simpa only [AllocatedExternalLocalChart.freezingFrozenValue,
      RationalFilteredNilmanifold.Niltest.markedFrozenValue, htests] using
      (P₀.withKeep keep hkeep).refilteredFrozenObservable_eq_localFrozen A Fmark φ hφ W Dref hDref Fref
        markedMiddle middle sectionMap hSectionFilt leftMark rightMark (left i) (right j)
        localLeftMark localRightMark hleft hright hσ1 H hH hchart hsmall hp z u hu
  obtain ⟨chosen, refinement, hscore⟩ :=
    (P₀.withKeep keep hkeep).exists_frozen_refinement_of_local_slices A Fmark φ hφ W Dref Fref markedMiddle middle
      sectionMap hSectionFilt leftMark rightMark
      (fun ij : (Fin d → Fin (grid + 1)) × Fin rightCount => left ij.1)
      (fun ij : (Fin d → Fin (grid + 1)) × Fin rightCount => right ij.2)
      (le_max_left cost _) hBweight (mul_nonneg hLip hε)
      (fun z => ((P₀.withKeep keep hkeep).chart z).step * modulus)
      (fun z => Nat.mul_pos ((P₀.withKeep keep hkeep).chart z).step_pos hmodulus)
      slice (fun z => (hdense z).mono (by
        exact le_max_right cost (densityCost +
          Real.log ((4 * modulus * Q *
            (Fintype.card { i : LayerSamplerVariables G I n B // keep i } + 1 : ℝ)) / θ)))) hinside
      (fun z => (ileft z, iright z))
      (fun z u _ => hweight (((P₀.withKeep keep hkeep).chart z).physical u))
      (by
        intro z u hu
        have he := herror z u hu
        rw [hvalue z (ileft z) (iright z) u (hinside z hu)] at he
        simpa only [htests] using he)
      (by
        intro z
        apply (hfrozen z).le.trans_eq
        apply congrArg Complex.re
        apply Finset.expect_congr rfl
        intro u hu
        rw [hvalue z (ileft z) (iright z) u (hinside z hu)])
  exact ⟨grid, Q, modulus, denominator, rightCount, hgrid, hQ, hQbound, hmodulus,
    hdenominator, hrightCount, hgridCard, hcellCard, hmodulusBound, hdenominatorBound,
    hrightBound, hpair, left, right, hleftCenters, hrightCenters, chosen, refinement, hscore⟩

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I E J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center)

namespace AllocatedExternalCandidateProblem

variable {L M ι κ : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s d f nD nF nQ nQF : ℕ}
    {D : RationalFilteredNilmanifold L (s + 1) d}
    (Fmark : RationalFilteredNilmanifold M (s + 1) f)
    (φ : L →ₗ⁅ℚ⁆ M)
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.filtration.layer j)
    {marked : Fmark.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}
    {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := E) A D Fmark.filtration φ marked
      observable weight cost massThreshold scoreThreshold)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (Dref : RationalFilteredNilmanifold
      (D.filtration.gradedRefiltrationSubalgebra W) (s + 1) nD)
    (hDref : Dref.filtration = D.filtration.gradedRefiltration W)
    (Fref : RationalFilteredNilmanifold
      (Fmark.filtration.gradedRefiltrationSubalgebra
        (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))) (s + 1) nF)
    (hFref : Fref.filtration = Fmark.filtration.gradedRefiltration
      (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ)))

    (markedMiddle : Fref.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J))
    (middle : ∀ z : P.productive,
      AllocatedExternalLocalCandidate (P.chart z) Dref Fref.filtration (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) markedMiddle)

namespace Refinement

variable {A Fmark φ P} {newCost newMass newScore : ℝ}
    (refinement : P.Refinement newCost newMass newScore)
    (left right : D.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J))

theorem refiltered_mark_on_slice
    (hmarkFactor : ∀ z : P.productive, ∀ u ∈ (P.chart z).slice.integerPoints,
      realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
        (hM := Fmark.filtration.lowerCentralSeries_eq_bot) φ
        (D.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J)
            ((P.chart z).chartValues u) left *
          realificationMap (hnil := Dref.filtration.lowerCentralSeries_eq_bot)
            (hM := D.filtration.lowerCentralSeries_eq_bot)
            (D.filtration.gradedRefiltrationSubalgebra W).incl
            (Dref.filtration.realification.polynomialOrbitEval (fun _ => 1) u (middle z).orbit) *
          D.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J)
            ((P.chart z).chartValues u) right) =
        Fmark.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J)
          ((P.chart z).chartValues u) marked)
    (z : refinement.problem.productive) (u : (refinement.problem.chart z).Variables → ℤ)
    (hu : u ∈ (refinement.problem.chart z).slice.integerPoints) :
    realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
      (hM := Fmark.filtration.lowerCentralSeries_eq_bot) φ
      (D.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J)
          ((refinement.problem.chart z).chartValues u) left *
        realificationMap (hnil := Dref.filtration.lowerCentralSeries_eq_bot)
          (hM := D.filtration.lowerCentralSeries_eq_bot)
          (D.filtration.gradedRefiltrationSubalgebra W).incl
          (Dref.filtration.realification.polynomialOrbitEval (fun _ => 1) u
            ((refinement.refilteredMiddle hφ W Dref Fref markedMiddle middle) z).orbit) *
        D.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J)
          ((refinement.problem.chart z).chartValues u) right) =
      Fmark.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J)
        ((refinement.problem.chart z).chartValues u) marked :=
  hmarkFactor ⟨z.val, refinement.subset z.property⟩ u (refinement.inside z hu)

end Refinement
end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I E J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

namespace AllocatedExternalCandidateProblem

variable {L M κ : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s d f nD nF : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L (s + 1) d}
    (Fmark : RationalFilteredNilmanifold M (s + 1) f)
    (φ : L →ₗ⁅ℚ⁆ M)
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.filtration.layer j)
    {marked : Fmark.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}
    {cost massThreshold scoreThreshold : ℝ}
    (P₀ : AllocatedExternalCandidateProblem (E := E) A D Fmark.filtration φ marked
      observable weight cost massThreshold scoreThreshold)
    (keep : LayerSamplerVariables G I n B → Prop)
    (hkeep : ∀ z : P₀.productive, (P₀.chart z).keep = keep)

variable (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (Dref : RationalFilteredNilmanifold
      (D.filtration.gradedRefiltrationSubalgebra W) (s + 1) nD)
    (hDref : Dref.filtration = D.filtration.gradedRefiltration W)
    (Fref : RationalFilteredNilmanifold
      (Fmark.filtration.gradedRefiltrationSubalgebra
        (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))) (s + 1) nF)
    (markedMiddle : Fref.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J))
    (middle : ∀ z : (P₀.withKeep keep hkeep).productive,
      AllocatedExternalLocalCandidate ((P₀.withKeep keep hkeep).chart z) Dref Fref.filtration
        (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) markedMiddle)
    (sectionMap : M →ₗ[ℚ] L)
    (hSectionFilt : ∀ j, ∀ y ∈ Fmark.filtration.layer j, sectionMap y ∈ D.filtration.layer j)
    (c : Basis κ ℚ M)
    (leftMark rightMark : Fmark.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J))
    (localLeft localRight : (P₀.withKeep keep hkeep).productive →
      (D.filtration.realification.adaptedPolynomialFiltration (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1)).Group)
    (localLeftMark localRightMark : (P₀.withKeep keep hkeep).productive →
      (Fmark.filtration.realification.adaptedPolynomialFiltration (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1)).Group)
    (hfactor : ∀ z : (P₀.withKeep keep hkeep).productive,
      (show (D.filtration.realification.adaptedPolynomialFiltration
          (fun _ : ((P₀.withKeep keep hkeep).chart z).Variables => 1)).Group from localLeft z) *
        (P₀.withKeep keep hkeep).refilteredLocalCoordinates A Fmark φ hφ W Dref hDref Fref
          markedMiddle middle z *
        (show (D.filtration.realification.adaptedPolynomialFiltration
          (fun _ : ((P₀.withKeep keep hkeep).chart z).Variables => 1)).Group from localRight z) =
      D.filtration.realification.polynomialOrbitCoordinates _ ((P₀.withKeep keep hkeep).candidate z).orbit)
    (hprojLeft : ∀ z, D.filtration.realPolynomialGroupMap Fmark.filtration φ hφ
      (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1) (localLeft z) = localLeftMark z)
    (hprojRight : ∀ z, D.filtration.realPolynomialGroupMap Fmark.filtration φ hφ
      (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1) (localRight z) = localRightMark z)
    (hleft : ∀ z : (P₀.withKeep keep hkeep).productive, ∀ u ∈ ((P₀.withKeep keep hkeep).chart z).slice.integerPoints,
      Fmark.filtration.adaptedPolynomialRealValueHom (fun _ => 1) (fun i => (u i : ℝ))
        (localLeftMark z) =
      Fmark.filtration.realification.polynomialOrbitRealEval (fullTaggedVariableWeight (X := X) J)
        (fun i => (((P₀.withKeep keep hkeep).chart z).chartValues u i : ℝ)) leftMark)
    (hright : ∀ z : (P₀.withKeep keep hkeep).productive, ∀ u ∈ ((P₀.withKeep keep hkeep).chart z).slice.integerPoints,
      Fmark.filtration.adaptedPolynomialRealValueHom (fun _ => 1) (fun i => (u i : ℝ))
        (localRightMark z) =
      Fmark.filtration.realification.polynomialOrbitRealEval (fullTaggedVariableWeight (X := X) J)
        (fun i => (((P₀.withKeep keep hkeep).chart z).chartValues u i : ℝ)) rightMark)
    (tests : (X → ℤ) → D.Niltest (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1))
    (htests : ∀ x, (tests x).observable = observable x)
    (hσ1 : ∀ j, σ j ≤ 1) (H : Fin m → ℝ) (hH : ∀ j, 0 ≤ H j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ H j * ‖v‖)
    (hsmall : ∀ j, H j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1 / 8)
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))

include hDref hfactor hprojLeft hprojRight hleft hright htests hσ1 H hH hchart hsmall hp

theorem exists_finite_freezing_refinement_of_dictionary
    {l : ℕ} {slow ε budget Bweight Bobs Lip frozenThreshold θ densityCost : ℝ}
    (dictionary : RationalFilteredNilmanifold.ExternalMarkedAffineSliceFreezing.Dictionary
      (X := X → ℤ) D Fmark.filtration c φ hφ
      (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1) sectionMap hSectionFilt l
      (fun i : { i : LayerSamplerVariables G I n B // keep i } => (A.sides i.val : ℝ)) slow ε budget)
    (hslowLeft : ∀ z, D.filtration.PolynomialSlowBound D.basis (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1)
      (fun i : { i : LayerSamplerVariables G I n B // keep i } => (A.sides i.val : ℝ)) slow (localLeft z))
    (hslowMark : ∀ z, Fmark.filtration.PolynomialSlowBound c (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1)
      (fun i : { i : LayerSamplerVariables G I n B // keep i } => (A.sides i.val : ℝ)) slow (localLeftMark z))
    (hrationalRight : ∀ z, D.filtration.PolynomialRationalGrid D.basis
      (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1) l (localRight z))
    (hrationalMark : ∀ z, Fmark.filtration.PolynomialRationalGrid c
      (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1) l (localRightMark z))
    (hdensity : ∀ z : (P₀.withKeep keep hkeep).productive,
      IsDenseCommonStrideBox
        (fun i : ((P₀.withKeep keep hkeep).chart z).Variables => A.sides i.val)
        densityCost ((P₀.withKeep keep hkeep).chart z).slice.integerPoints)
    (hfloor : ∀ i : { i : LayerSamplerVariables G I n B // keep i },
      Real.exp densityCost * max 2 (2 * budget * max 1 budget) ≤ (A.sides i.val : ℝ))
    (hBweight : 0 ≤ Bweight) (hBobs : 0 ≤ Bobs) (hLip : 0 ≤ Lip) (hε : 0 ≤ ε)
    (hweight : ∀ x, ‖weight x‖ ≤ Bweight)
    (hnorm : ∀ x, ((tests x).normBound : ℝ) ≤ Bobs)
    (hlip : ∀ x, ((tests x).lipBound : ℝ) ≤ Lip)
    (hthreshold : 0 ≤ frozenThreshold) (hθ : 0 < θ)
    (hbudget : frozenThreshold + Bweight * (Lip * ε) + (Bweight * Bobs) * θ < scoreThreshold) :
    ∃ chosen : (Fin d → Fin (dictionary.grid + 1)) × Fin dictionary.rightCount,
      ∃ refinement : (P₀.withKeep keep hkeep).Refinement
        (max cost (densityCost +
          Real.log ((4 * dictionary.modulus * dictionary.Q * (Fintype.card { i : LayerSamplerVariables G I n B // keep i } + 1 : ℝ)) / θ)))
        (massThreshold / (Fintype.card ((Fin d → Fin (dictionary.grid + 1)) × Fin dictionary.rightCount) : ℝ))
        (frozenThreshold - Bweight * (Lip * ε)),
      ∀ z : refinement.problem.productive, frozenThreshold ≤
        refinement.problem.refilteredFrozenScore A Fmark φ hφ W Dref Fref
          (D.filtration.frozenMarkedLeftOrbit Fmark.filtration
            (fullTaggedVariableWeight (X := X) J) sectionMap hSectionFilt leftMark (dictionary.left chosen.1))
          (D.filtration.frozenMarkedRightOrbit Fmark.filtration
            (fullTaggedVariableWeight (X := X) J) sectionMap hSectionFilt rightMark (dictionary.right chosen.2))
          markedMiddle (refinement.refilteredMiddle hφ W Dref Fref markedMiddle middle) z := by
  let grid := dictionary.grid
  let Q := dictionary.Q
  let modulus := dictionary.modulus
  let rightCount := dictionary.rightCount
  let left := dictionary.left
  let right := dictionary.right
  have hQ := dictionary.Q_pos
  have hQbound := dictionary.Q_bound
  have hmodulus := dictionary.modulus_pos
  have hrightCount := dictionary.rightCount_pos
  have hmodulusBound := dictionary.modulus_bound
  have hselect := dictionary.select
  let : Nonempty (Fin rightCount) := ⟨⟨0, hrightCount⟩⟩
  have hlength (z : (P₀.withKeep keep hkeep).productive) (i : { i : LayerSamplerVariables G I n B // keep i }) :
      max 2 (2 * budget * max 1 budget) ≤ (((P₀.withKeep keep hkeep).chart z).slice.length i : ℝ) := by
    calc
      _ = Real.exp (-densityCost) *
          (Real.exp densityCost * max 2 (2 * budget * max 1 budget)) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (-densityCost) * (A.sides i.val : ℝ) :=
        mul_le_mul_of_nonneg_left (hfloor i) (Real.exp_nonneg _)
      _ ≤ _ := ((P₀.withKeep keep hkeep).chart z).slice.length_lower_of_dense ((P₀.withKeep keep hkeep).chart z).step_pos (hdensity z) i
  have htwo (z : (P₀.withKeep keep hkeep).productive) (i : { i : LayerSamplerVariables G I n B // keep i }) : 2 ≤ ((P₀.withKeep keep hkeep).chart z).slice.length i := by
    exact_mod_cast (le_max_left (2 : ℝ) _).trans (hlength z i)
  have hlong (z : (P₀.withKeep keep hkeep).productive) (i : { i : LayerSamplerVariables G I n B // keep i }) :
      2 * budget * max 1 budget ≤ (((P₀.withKeep keep hkeep).chart z).slice.length i : ℝ) :=
    (le_max_right (2 : ℝ) _).trans (hlength z i)
  have hlocal (z : (P₀.withKeep keep hkeep).productive) :=
    ((P₀.withKeep keep hkeep).chart z).finiteFreezing_of_selection ((P₀.withKeep keep hkeep).candidate z) sectionMap hSectionFilt
      (localLeftMark z) (localRightMark z)
      ((P₀.withKeep keep hkeep).refilteredLocalCoordinates A Fmark φ hφ W Dref hDref Fref markedMiddle middle z)
      Q modulus hQ hmodulus left right tests weight hQbound hmodulusBound
      (htwo z) (hlong z) (hdensity z) hθ (mul_nonneg hBweight (mul_nonneg hLip hε))
      (by simpa only [htests] using (P₀.withKeep keep hkeep).score z)
      (by
        intro hNp hparent hwidth hlarge hindexed
        obtain ⟨_, hselected⟩ := hselect (localLeft z) (localLeftMark z)
          (localRight z) (localRightMark z) (hslowLeft z) (hslowMark z)
          (hrationalRight z) (hrationalMark z) (hprojLeft z) (hprojRight z)
        exact hselected tests ((P₀.withKeep keep hkeep).chart z).physical (fun u => weight (((P₀.withKeep keep hkeep).chart z).physical u))
          Bweight Bobs Lip hBweight hBobs hLip (fun u _ => hweight _) hnorm hlip
          (((P₀.withKeep keep hkeep).chart z).freezingNativeOrbit ((P₀.withKeep keep hkeep).candidate z))
          ((P₀.withKeep keep hkeep).refilteredLocalCoordinates A Fmark φ hφ W Dref hDref Fref markedMiddle middle z)
          (hfactor z) ((P₀.withKeep keep hkeep).chart z).slice.length hNp
          (fun i => (((P₀.withKeep keep hkeep).chart z).slice.start i : ℤ)) ((P₀.withKeep keep hkeep).chart z).step
          hparent hwidth hlarge frozenThreshold θ scoreThreshold hthreshold hθ hindexed hbudget)
  choose slice hdense hinside ileft iright herror _hweighted hfrozen _hscore using hlocal
  have hvalue (z : (P₀.withKeep keep hkeep).productive) (i : Fin d → Fin (grid + 1)) (j : Fin rightCount)
      (u : ((P₀.withKeep keep hkeep).chart z).Variables → ℤ) (hu : u ∈ ((P₀.withKeep keep hkeep).chart z).slice.integerPoints) :
      ((P₀.withKeep keep hkeep).chart z).freezingFrozenValue sectionMap hSectionFilt
        (localLeftMark z) (localRightMark z)
        ((P₀.withKeep keep hkeep).refilteredLocalCoordinates A Fmark φ hφ W Dref hDref Fref markedMiddle middle z)
        tests (left i) (right j) u =
      (P₀.withKeep keep hkeep).refilteredFrozenObservable A Fmark φ W Dref
        (D.filtration.frozenMarkedLeftOrbit Fmark.filtration
          (fullTaggedVariableWeight (X := X) J) sectionMap hSectionFilt leftMark (left i))
        (D.filtration.frozenMarkedRightOrbit Fmark.filtration
          (fullTaggedVariableWeight (X := X) J) sectionMap hSectionFilt rightMark (right j))
        (((P₀.withKeep keep hkeep).chart z).physical u)
        (Dref.filtration.realification.polynomialOrbitEval (fun _ => 1) u (middle z).orbit) := by
    symm
    simpa only [AllocatedExternalLocalChart.freezingFrozenValue,
      RationalFilteredNilmanifold.Niltest.markedFrozenValue, htests] using
      (P₀.withKeep keep hkeep).refilteredFrozenObservable_eq_localFrozen A Fmark φ hφ W Dref hDref Fref
        markedMiddle middle sectionMap hSectionFilt leftMark rightMark (left i) (right j)
        localLeftMark localRightMark hleft hright hσ1 H hH hchart hsmall hp z u hu
  obtain ⟨chosen, refinement, hscore⟩ :=
    (P₀.withKeep keep hkeep).exists_frozen_refinement_of_local_slices A Fmark φ hφ W Dref Fref markedMiddle middle
      sectionMap hSectionFilt leftMark rightMark
      (fun ij : (Fin d → Fin (grid + 1)) × Fin rightCount => left ij.1)
      (fun ij : (Fin d → Fin (grid + 1)) × Fin rightCount => right ij.2)
      (le_max_left cost _) hBweight (mul_nonneg hLip hε)
      (fun z => ((P₀.withKeep keep hkeep).chart z).step * modulus)
      (fun z => Nat.mul_pos ((P₀.withKeep keep hkeep).chart z).step_pos hmodulus)
      slice (fun z => (hdense z).mono (by
        exact le_max_right cost (densityCost +
          Real.log ((4 * modulus * Q *
            (Fintype.card { i : LayerSamplerVariables G I n B // keep i } + 1 : ℝ)) / θ)))) hinside
      (fun z => (ileft z, iright z))
      (fun z u _ => hweight (((P₀.withKeep keep hkeep).chart z).physical u))
      (by
        intro z u hu
        have he := herror z u hu
        rw [hvalue z (ileft z) (iright z) u (hinside z hu)] at he
        simpa only [htests] using he)
      (by
        intro z
        apply (hfrozen z).le.trans_eq
        apply congrArg Complex.re
        apply Finset.expect_congr rfl
        intro u hu
        rw [hvalue z (ileft z) (iright z) u (hinside z hu)])
  exact ⟨chosen, refinement, hscore⟩

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.NativeSliceLawVerticalPartners
noncomputable section
namespace OAI

section

namespace Erdos3
open CircleFourier
open scoped TensorProduct BigOperators

theorem exists_sliceLaw_localPivot_weighted_native_vertical_partners
    {Ω K X σ τ : Type*} [Fintype Ω] [Fintype K] [Fintype X] [DecidableEq X]
    {L : K → Type*} {Llocal : Ω → K → Type*}
    [∀ k, LieRing (L k)] [∀ k, LieAlgebra ℚ (L k)]
    [∀ a k, LieRing (Llocal a k)] [∀ a k, LieAlgebra ℚ (Llocal a k)]
    {s : ℕ} {d : K → ℕ} {sLocal dLocal : Ω → K → ℕ}
    [∀ k, TopologicalSpace (ℝ ⊗[ℚ] L k)]
    [∀ k, IsTopologicalAddGroup (ℝ ⊗[ℚ] L k)]
    [∀ k, ContinuousSMul ℝ (ℝ ⊗[ℚ] L k)] [∀ k, T2Space (ℝ ⊗[ℚ] L k)]
    [∀ a k, TopologicalSpace (ℝ ⊗[ℚ] Llocal a k)]
    [∀ a k, IsTopologicalAddGroup (ℝ ⊗[ℚ] Llocal a k)]
    [∀ a k, ContinuousSMul ℝ (ℝ ⊗[ℚ] Llocal a k)]
    [∀ a k, T2Space (ℝ ⊗[ℚ] Llocal a k)]
    (D : ∀ k, RationalFilteredNilmanifold (L k) s (d k))
    (Dlocal : ∀ a k, RationalFilteredNilmanifold (Llocal a k) (sLocal a k) (dLocal a k))
    {w : σ → ℕ} {wLocal : τ → ℕ}
    (Q : ∀ k, (D k).Niltest w) (P : ∀ a k, (Dlocal a k).Niltest wLocal)
    (outer : FiniteProbabilityWeights Ω) (H : Finset Ω) (hH : 0 < outer.mass H)
    {N : X → ℕ} (stride : Ω → K → ℕ)
    (S : ∀ a k, ResidueBoxSlice N (stride a k))
    (hstride : ∀ a ∈ H, ∀ k, 0 < stride a k)
    (hlen : ∀ a k i, 0 < (S a k).length i)
    (pointAmbient : Ω → integerBox N → σ → ℤ) (pointLocal : Ω → K → integerBox N → τ → ℤ)
    (twist : Ω → K → integerBox N → ℂ) {pNative pLocal r q : ℝ}
    (hpLocal : 0 ≤ pLocal) (hr : 0 ≤ r) (hpq : pNative ≤ q)
    (hprecision : pLocal + r + 1 ≤ q)
    (hQ : ∀ k, (Q k).ComplexityLE pNative)
    (hcap : ∀ k, ((Q k).normBound : ℝ) ≤ 1)
    (hP : ∀ a ∈ H, ∀ k, (P a k).ComplexityLE pLocal)
    (htwist : ∀ a ∈ H, ∀ k t, ‖twist a k t‖ ≤ 1)
    (hcorr : ∀ a ∈ H, ∀ k, Real.exp (-r) ≤
      ‖((S a k).fullSliceLaw (hlen a k)).complexMean (fun t =>
        ((P a k).eval (pointLocal a k t) * twist a k t) * (Q k).eval (pointAmbient a t))‖) :
    ∃ (freq : ∀ k, L k →ₗ[ℚ] ℚ) (V : ∀ k, (D k).Niltest w) (retained : Finset Ω),
      retained ⊆ H ∧ 0 < outer.mass retained ∧
      Real.exp (-verticalDecompositionBudget q * Fintype.card K) * outer.mass H ≤
        outer.mass retained ∧
      (∀ k, (V k).ComplexityLE pNative ∧ (V k).orbit = (Q k).orbit ∧
        (V k).normBound = (Q k).normBound ∧ (V k).lipBound = (Q k).lipBound ∧
        ((V k).normBound : ℝ) ≤ 1) ∧
      (∀ k i, rationalLogHeight (freq k ((D k).basis i)) ≤ verticalDecompositionBudget q) ∧
      (∀ k (z : (D k).RealGroup), z ∈ (D k).filtration.realification.subgroup s → ∀ x,
        (V k).observable (z • x) =
          character ((realifyFunctional (freq k) z.coord : ℝ) : CircleFourier.Circle) *
            (V k).observable x) ∧
      (∀ k (z : (D k).RealGroup), z ∈ (D k).filtration.realification.subgroup s →
        z ∈ (D k).realLattice → ∃ n : ℤ, realifyFunctional (freq k) z.coord = n) ∧
      (∀ k (z : (D k).RealGroup) (c : ℂ),
        (∀ x, (Q k).observable (z • x) = c * (Q k).observable x) →
        ∀ x, (V k).observable (z • x) = c * (V k).observable x) ∧
      ∀ a ∈ retained, ∀ k, Real.exp (-r) / (2 * Real.exp (verticalDecompositionBudget q)) ≤
        ‖((S a k).fullSliceLaw (hlen a k)).complexMean (fun t =>
          ((P a k).eval (pointLocal a k t) * twist a k t) * (V k).eval (pointAmbient a t))‖ := by
  classical
  have hfiniteCorr (a : Ω) (ha : a ∈ H) (k : K) :
      Real.exp (-r) ≤ ‖𝔼 t ∈ (S a k).fullSlicePoints,
        ((P a k).eval (pointLocal a k t) * twist a k t) * (Q k).eval (pointAmbient a t)‖ := by
    rw [← (S a k).fullSliceLaw_complexMean_eq_expect_points (hlen a k) (hstride a ha k)]
    exact hcorr a ha k
  obtain ⟨freq, V, retained, hsub, hpos, hmass, hcert, hheight, hvert, hint,
      hpres, hselected⟩ := exists_localPivot_weighted_native_vertical_partners
    D Dlocal Q P outer H hH (fun a k => (S a k).fullSlicePoints)
    pointAmbient pointLocal twist hpLocal hr hpq hprecision hQ hcap hP
    (fun a ha k t _ => htwist a ha k t) hfiniteCorr
  refine ⟨freq, V, retained, hsub, hpos, hmass, hcert, hheight, hvert, hint, hpres, ?_⟩
  intro a ha k
  rw [(S a k).fullSliceLaw_complexMean_eq_expect_points (hlen a k) (hstride a (hsub ha) k)]
  exact hselected a ha k

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedExternalCandidatePrecenterNativePartners
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule MeasureTheory BooleanCubeKernel NilpotentLieFiltration
open RationalFilteredNilmanifold
open scoped BigOperators Classical TensorProduct NNReal

noncomputable section

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I Deck J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    (A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center)

namespace AllocatedExternalCandidateSampler

def boxedPhysical (hξ1 : ξ ≤ 1) (z : A.Path) (site : A.Site) : integerBox N :=
  ⟨A.physical z site, A.physical_mem_integerBox hξ1 z site⟩

@[simp] theorem boxedPhysical_val (hξ1 : ξ ≤ 1) (z : A.Path) (site : A.Site) :
    (A.boxedPhysical hξ1 z site).val = A.physical z site := rfl

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {Ω Freq Bin : Type*} [Fintype Ω] [Fintype Bin] [Nonempty Bin]
    {LG LM : Type*} [LieRing LG] [LieAlgebra ℚ LG] [LieRing LM] [LieAlgebra ℚ LM]
    [TopologicalSpace (ℝ ⊗[ℚ] LG)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] LG)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] LG)] [T2Space (ℝ ⊗[ℚ] LG)]
    {s d t rank : ℕ} (D : RationalFilteredNilmanifold LG s d)
    {Fmark : NilpotentLieFiltration LM t} {φ : LG →ₗ⁅ℚ⁆ LM}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {cost : ℝ} (C : Ω → AllocatedExternalLocalChart (E := Deck) A cost)
    (candidate : ∀ a, AllocatedExternalLocalCandidate (C a) D Fmark φ marked)
    (hξ1 : ξ ≤ 1)

theorem exists_precenter_native_partners
    (external : Freq → integerBox N → D.Niltest (fullTaggedVariableWeight (X := X) J))
    (representative : Bin → integerBox N)
    {p inputBound ε δ coefficientBound termBound residualBound : ℝ}
    (hcomplex : ∀ f x, (external f x).ComplexityLE p)
    (hnet : ∀ f x, ∃ i, ∀ y, ‖(external f x).observable y -
      (external f (representative i)).observable y‖ ≤ ε)
    (input : integerBox N → ℂ)
    (models : (Freq × Bin) → CenteredForecastModel (integerBox N))
    (degree : ℕ) (budget periodCap coverCap : ℝ) (Lip : ℝ≥0)
    {Y Forecast : Type*} [MeasurableSpace Y]
    (jointLaw : Measure Y) (referenceLaw : FiniteProbabilityWeights (integerBox N))
    (forecast : Forecast → integerBox N → ℂ)
    (localSeminorm : (integerBox N → ℂ) → ℝ)
    (selectedLocal : (integerBox N → ℂ) → (Y → ℂ) → Prop)
    (hmodels : ∀ branch, CenteredForecastModelBounds jointLaw
      (twistedNativeSampleFunctions (fun _ : X => 1) degree budget
        (fun x : integerBox N => x.val)
        (fun (twist : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap Lip)
          (x : integerBox N) => twist.eval N poly x.val))
      referenceLaw forecast localSeminorm selectedLocal
      (externalNetMaskFamily (fun f x => (external f x).observable)
        (fun f i => (external f (representative i)).observable) hnet input branch)
      coefficientBound residualBound termBound (models branch))
    (hM : 0 < coefficientBound) (hterm : 1 ≤ termBound)
    (code : Fin rank → Option Freq)
    (outer : FiniteProbabilityWeights Ω) (H : Finset Ω) (hH : 0 < outer.mass H)
    (hB : 0 ≤ inputBound) (hδ : 0 < δ) (herror : inputBound * ε ≤ δ / 2)
    (hinput : ∀ x, ‖input x‖ ≤ inputBound)
    (hresidual : ∀ a ∈ H, ∀ f i,
      ‖(C a).localLaw.complexMean (fun site =>
        (models (f, i)).residual (A.boxedPhysical hξ1 (C a).path site) *
          (external f (representative i)).observable ((candidate a).siteValue site))‖ ≤
            (δ / (2 * Fintype.card Bin)) / 2)
    (hscore : ∀ a ∈ H, ∀ i f, code i = some f → δ ≤
      ‖(C a).localLaw.complexMean (fun site =>
        input (A.boxedPhysical hξ1 (C a).path site) *
          (external f (A.boxedPhysical hξ1 (C a).path site)).observable
            ((candidate a).siteValue site))‖) :
    ∃ (chosen : KernelProjectionPresentPivot code → Bin)
      (fixedTwist : KernelProjectionPresentPivot code →
        NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap Lip)
      (nativeValue : KernelProjectionPresentPivot code → integerBox N → ℂ)
      (_native : ∀ k, NativeSampleModel (fun _ : X => 1) degree budget
        (fun x : integerBox N => x.val) (nativeValue k))
      (retained : Finset Ω),
      retained ⊆ H ∧ 0 < outer.mass retained ∧
      outer.mass H / ((Fintype.card Bin : ℝ) ^ rank * termBound ^ rank) ≤ outer.mass retained ∧
      (∀ a k, ((external (kernelProjectionSelectedPivot code k) (representative (chosen k))).withOrbit
        (candidate a).orbit).ComplexityLE p) ∧
      ∀ a ∈ retained, ∀ k, (δ / (2 * Fintype.card Bin)) / (2 * coefficientBound) ≤
        ‖(C a).localLaw.complexMean (fun site =>
          star ((fixedTwist k).eval N poly (A.physical (C a).path site)) *
            ((external (kernelProjectionSelectedPivot code k) (representative (chosen k))).observable
              ((candidate a).siteValue site) *
                nativeValue k (A.boxedPhysical hξ1 (C a).path site)))‖ := by
  obtain ⟨chosen, fixedTwist, nativeValue, hnative, retained, hsub, hpos, hmass, hcomp, hcorr⟩ :=
    exists_external_kernel_precenter_native_point_partners D external representative hcomplex hnet
      input models (fun _ : X => 1) degree budget (fun x : integerBox N => x.val)
      (fun (twist : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap Lip)
        (x : integerBox N) => twist.eval N poly x.val)
      (fun branch => (hmodels branch).1)
      (fun branch => (hmodels branch).2.1)
      (fun branch => (hmodels branch).2.2.1)
      (fun branch => (hmodels branch).2.2.2.2.2.1)
      hM hterm code outer H hH (fun a => (C a).localLaw)
      (fun a => (candidate a).siteValue) (fun a => A.boxedPhysical hξ1 (C a).path)
      hB hδ herror hinput hresidual hscore
  refine ⟨chosen, fixedTwist, nativeValue, hnative, retained, hsub, hpos, hmass,
    fun a k => hcomp k, ?_⟩
  intro a ha k
  convert hcorr a ha k using 1
  congr 2
  funext site
  simp only [boxedPhysical_val]
  ring

end AllocatedExternalCandidateSampler

end

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedExternalCandidateTaggedSourceEvaluation
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct

noncomputable section

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I Deck J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

namespace AllocatedExternalLocalChart

variable {cost : ℝ} (C : AllocatedExternalLocalChart (E := Deck) A cost)

theorem localLaw_complexMean_eq_fullSliceLaw_site (f : A.Site → ℂ) :
    C.localLaw.complexMean f =
      (C.slice.fullSliceLaw (C.slice.length_pos_of_dense C.dense)).complexMean
        (fun t => f (C.site t.val t.property)) := by
  let f' : (LayerSamplerVariables G I n B → ℤ) → ℂ :=
    fun x => if hx : x ∈ integerBox A.sides then f ⟨x, hx⟩ else 0
  calc
    C.localLaw.complexMean f = C.localLaw.complexMean (fun site => f' site.val) := by
      apply congrArg C.localLaw.complexMean
      funext site
      simp only [f', dite_eq_left site.property]
    _ = (C.slice.fullSliceLaw (C.slice.length_pos_of_dense C.dense)).complexMean
        (fun t => f' (C.parameter t.val)) := C.localLaw_complexMean_eq_fullSliceLaw f'
    _ = _ := by
      apply congrArg (C.slice.fullSliceLaw (C.slice.length_pos_of_dense C.dense)).complexMean
      funext t
      simp only [f', dite_eq_left (C.parameter_mem t.val t.property)]
      rfl

end AllocatedExternalLocalChart

namespace AllocatedExternalLocalCandidate

variable {cost : ℝ} {C : AllocatedExternalLocalChart (E := Deck) A cost}
    {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d t : ℕ} {D : RationalFilteredNilmanifold L s d}
    {Fmark : NilpotentLieFiltration M t} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    (candidate : AllocatedExternalLocalCandidate C D Fmark φ marked)

@[simp] theorem withKeep_siteValue
    (keep : LayerSamplerVariables G I n B → Prop) (hkeep : C.keep = keep)
    (site : A.Site) :
    (candidate.withKeep keep hkeep).siteValue site = candidate.siteValue site := by
  cases hkeep
  rfl

@[simp] theorem siteValue_site (u : C.Variables → ℤ)
    (hu : u ∈ integerBox (fun i : C.Variables => A.sides i.val)) :
    candidate.siteValue (C.site u hu) = candidate.value u := by
  change candidate.value (C.retainedParameter (C.parameter u)) = candidate.value u
  rw [C.retainedParameter_parameter]

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {Y : Type*} {w : Y → ℕ} (reference : D.Niltest w)

@[simp] theorem withOrbit_eval (u : C.Variables → ℤ) :
    (reference.withOrbit candidate.orbit).eval u =
      reference.observable (candidate.value u) := rfl

@[simp] theorem withOrbit_eval_site (site : A.Site) :
    (reference.withOrbit candidate.orbit).eval (C.retainedParameter site.val) =
      reference.observable (candidate.siteValue site) := rfl

end AllocatedExternalLocalCandidate

end

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.AllocatedExternalCandidateExponentialFreezingBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I E J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {r d t : ℕ}
    {D : RationalFilteredNilmanifold L r d} {Fmark : NilpotentLieFiltration M t}
    {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalCandidateProblem

variable {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold)

namespace Refinement
variable {P} {newCost newMass newScore : ℝ}
    (refinement : P.Refinement newCost newMass newScore)

noncomputable def mono {cost' mass' score' : ℝ}
    (hcost : newCost ≤ cost') (hmass : mass' ≤ newMass) (hscore : score' ≤ newScore) :
    P.Refinement cost' mass' score' where
  retained := refinement.retained
  subset := refinement.subset
  mass := hmass.trans refinement.mass
  cost_le := refinement.cost_le.trans hcost
  step := refinement.step
  step_pos := refinement.step_pos
  slice := refinement.slice
  dense z := (refinement.dense z).mono hcost
  inside := refinement.inside
  scoreLower z := hscore.trans (refinement.scoreLower z)

noncomputable def massBudget {initialMass Bcap : ℝ}
    (hmass : 0 ≤ initialMass)
    {Index : Type*} [Fintype Index] [Nonempty Index]
    (hcount : (Fintype.card Index : ℝ) ≤ Bcap ^ 2)
    (hbudget : newMass = initialMass / (Fintype.card Index : ℝ)) :
    P.Refinement newCost (initialMass / Bcap ^ 2) newScore :=
  refinement.mono le_rfl (by
    rw [hbudget]
    exact div_le_div_of_nonneg_left hmass (by exact_mod_cast Fintype.card_pos) hcount) le_rfl

end Refinement
end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I E J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {r d t : ℕ}
    {D : RationalFilteredNilmanifold L r d} {Fmark : NilpotentLieFiltration M t}
    {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalCandidateProblem

variable {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold)

noncomputable def budgetRefinement {cost' mass' score' : ℝ}
    (hcost : cost ≤ cost') (hmass : mass' ≤ massThreshold)
    (hscore : score' ≤ scoreThreshold) : P.Refinement cost' mass' score' where
  retained := P.productive
  subset := fun _ hz => hz
  mass := hmass.trans P.mass
  cost_le := hcost
  step z := (P.chart z).step
  step_pos z := (P.chart z).step_pos
  slice z := (P.chart z).slice
  dense z := (P.chart z).dense.mono hcost
  inside _ := Finset.Subset.refl _
  scoreLower z := hscore.trans (P.score z)

@[simp] theorem budgetRefinement_productive {cost' mass' score' : ℝ}
    (hcost : cost ≤ cost') (hmass : mass' ≤ massThreshold)
    (hscore : score' ≤ scoreThreshold) :
    (P.budgetRefinement hcost hmass hscore).problem.productive = P.productive := rfl

@[simp] theorem budgetRefinement_chartValues {cost' mass' score' : ℝ}
    (hcost : cost ≤ cost') (hmass : mass' ≤ massThreshold)
    (hscore : score' ≤ scoreThreshold) (z : P.productive)
    (u : (P.chart z).Variables → ℤ) :
    ((P.budgetRefinement hcost hmass hscore).problem.chart z).chartValues u =
      (P.chart z).chartValues u := rfl

@[simp] theorem budgetRefinement_physical {cost' mass' score' : ℝ}
    (hcost : cost ≤ cost') (hmass : mass' ≤ massThreshold)
    (hscore : score' ≤ scoreThreshold) (z : P.productive)
    (u : (P.chart z).Variables → ℤ) :
    ((P.budgetRefinement hcost hmass hscore).problem.chart z).physical u =
      (P.chart z).physical u := rfl

@[simp] theorem budgetRefinement_candidate_orbit {cost' mass' score' : ℝ}
    (hcost : cost ≤ cost') (hmass : mass' ≤ massThreshold)
    (hscore : score' ≤ scoreThreshold) (z : P.productive) :
    ((P.budgetRefinement hcost hmass hscore).problem.candidate z).orbit =
      (P.candidate z).orbit := rfl

namespace Conclusion

variable {P} {outputCost outputMass outputScore : ℝ}
    (out : P.Conclusion outputCost outputMass outputScore)

noncomputable def mono {cost' mass' score' : ℝ}
    (hcost : outputCost ≤ cost') (hmass : mass' ≤ outputMass)
    (hscore : score' ≤ outputScore) : P.Conclusion cost' mass' score' where
  ambient := out.ambient
  marked := out.marked
  retained := out.retained
  subset := out.subset
  mass := hmass.trans out.mass
  step := out.step
  step_pos := out.step_pos
  slice := out.slice
  dense z := (out.dense z).mono hcost
  inside := out.inside
  score z := hscore.trans (out.score z)

@[simp] theorem mono_ambient {cost' mass' score' : ℝ}
    (hcost : outputCost ≤ cost') (hmass : mass' ≤ outputMass)
    (hscore : score' ≤ outputScore) :
    (out.mono hcost hmass hscore).ambient = out.ambient := rfl

@[simp] theorem mono_retained {cost' mass' score' : ℝ}
    (hcost : outputCost ≤ cost') (hmass : mass' ≤ outputMass)
    (hscore : score' ≤ outputScore) :
    (out.mono hcost hmass hscore).retained = out.retained := rfl

@[simp] theorem mono_slice {cost' mass' score' : ℝ}
    (hcost : outputCost ≤ cost') (hmass : mass' ≤ outputMass)
    (hscore : score' ≤ outputScore) (z : out.retained) :
    (out.mono hcost hmass hscore).slice z = out.slice z := rfl

end Conclusion
end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

theorem finiteFreezing_cost_le_uniform
    {cost densityCost budget θ : ℝ} {modulus Q k : ℕ}
    (hθ : 0 < θ) (hmodulus : 0 < modulus) (hQpos : 0 < Q)
    (hmodulusBound : (modulus : ℝ) ≤ budget) (hQbound : (Q : ℝ) ≤ max 1 budget) :
    max cost (densityCost + Real.log ((4 * modulus * Q * (k + 1 : ℝ)) / θ)) ≤
      max cost (densityCost + Real.log ((4 * budget * max 1 budget * (k + 1 : ℝ)) / θ)) := by
  apply max_le_max le_rfl
  apply add_le_add le_rfl
  apply Real.log_le_log
  · have hm : (0 : ℝ) < modulus := Nat.cast_pos.mpr hmodulus
    have hQ : (0 : ℝ) < Q := Nat.cast_pos.mpr hQpos
    positivity
  · apply div_le_div_of_nonneg_right _ hθ.le
    apply mul_le_mul_of_nonneg_right _ (by positivity : (0 : ℝ) ≤ k + 1)
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left hmodulusBound (by norm_num)) hQbound
      (Nat.cast_nonneg _) (mul_nonneg (by norm_num) ((Nat.cast_nonneg _).trans hmodulusBound))

end Erdos3.VectorPolynomial

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I E J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center)

namespace AllocatedExternalCandidateProblem

variable {L M ι κ : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s d f nD nF nQ nQF : ℕ}
    {D : RationalFilteredNilmanifold L (s + 1) d}
    (Fmark : RationalFilteredNilmanifold M (s + 1) f)
    (φ : L →ₗ⁅ℚ⁆ M)
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.filtration.layer j)
    {marked : Fmark.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}
    {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := E) A D Fmark.filtration φ marked
      observable weight cost massThreshold scoreThreshold)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (Dref : RationalFilteredNilmanifold
      (D.filtration.gradedRefiltrationSubalgebra W) (s + 1) nD)
    (hDref : Dref.filtration = D.filtration.gradedRefiltration W)
    (Fref : RationalFilteredNilmanifold
      (Fmark.filtration.gradedRefiltrationSubalgebra
        (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))) (s + 1) nF)
    (hFref : Fref.filtration = Fmark.filtration.gradedRefiltration
      (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ)))

    (markedMiddle : Fref.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J))
    (middle : ∀ z : P.productive,
      AllocatedExternalLocalCandidate (P.chart z) Dref Fref.filtration (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) markedMiddle)

namespace Refinement
variable {A Fmark φ P} {newCost newMass newScore : ℝ}
    (refinement : P.Refinement newCost newMass newScore)

set_option maxHeartbeats 1500000 in
theorem refilteredFrozenScore_mono {cost' mass' : ℝ}
    (hcost : newCost ≤ cost') (hmass : mass' ≤ newMass)
    (left right : D.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J))
    (z : refinement.retained) :
    (refinement.mono hcost hmass le_rfl).problem.refilteredFrozenScore
      A Fmark φ hφ W Dref Fref left right markedMiddle
      ((refinement.mono hcost hmass le_rfl).refilteredMiddle
        hφ W Dref Fref markedMiddle middle) z =
    refinement.problem.refilteredFrozenScore A Fmark φ hφ W Dref Fref left right markedMiddle
      (refinement.refilteredMiddle hφ W Dref Fref markedMiddle middle) z := rfl

end Refinement
end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

theorem finiteFreezing_exp_densityLoss (k : ℕ) {b t : ℝ} (hb : 0 ≤ b) :
    Real.log ((4 * Real.exp b * max 1 (Real.exp b) * (k + 1 : ℝ)) / Real.exp (-t)) =
      Real.log 4 + 2 * b + Real.log (k + 1 : ℝ) + t := by
  rw [max_eq_right (Real.one_le_exp_iff.mpr hb),
    Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity : (4 * Real.exp b * Real.exp b : ℝ) ≠ 0) (by positivity),
    Real.log_mul (by positivity : (4 * Real.exp b : ℝ) ≠ 0) (by positivity),
    Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (by positivity),
    Real.log_exp, Real.log_exp]
  ring

theorem finiteFreezing_exp_cost_le (k : ℕ) {cost densityCost p b t : ℝ}
    (hcost : cost ≤ p) (hdensity : densityCost ≤ p) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    max cost (densityCost + Real.log
      ((4 * Real.exp b * max 1 (Real.exp b) * (k + 1 : ℝ)) / Real.exp (-t))) ≤
      p + Real.log 4 + 2 * b + Real.log (k + 1 : ℝ) + t := by
  rw [finiteFreezing_exp_densityLoss k hb]
  have hfour : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hk : 0 ≤ Real.log (k + 1 : ℝ) :=
    Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg k))
  apply max_le <;> linarith

theorem finiteFreezing_exp_cost_le_of_card_bound (k : ℕ) {cost densityCost p b t κ : ℝ}
    (hcost : cost ≤ p) (hdensity : densityCost ≤ p) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hcard : (k + 1 : ℝ) ≤ Real.exp κ) :
    max cost (densityCost + Real.log
      ((4 * Real.exp b * max 1 (Real.exp b) * (k + 1 : ℝ)) / Real.exp (-t))) ≤
      p + Real.log 4 + 2 * b + κ + t := by
  have hk : Real.log (k + 1 : ℝ) ≤ κ := by
    calc
      _ ≤ Real.log (Real.exp κ) := Real.log_le_log (by positivity) hcard
      _ = κ := Real.log_exp κ
  exact (finiteFreezing_exp_cost_le k hcost hdensity hb ht).trans (by linarith)

theorem finiteFreezing_exp_mass (a b : ℝ) :
    Real.exp (-a) / (Real.exp b) ^ 2 = Real.exp (-(a + 2 * b)) := by
  rw [pow_two, ← Real.exp_add, ← Real.exp_sub]
  congr 1
  ring

theorem finiteFreezing_exp_mass_le {mass a b : ℝ} (hmass : Real.exp (-a) ≤ mass) :
    Real.exp (-(a + 2 * b)) ≤ mass / (Real.exp b) ^ 2 := by
  rw [← finiteFreezing_exp_mass]
  exact div_le_div_of_nonneg_right hmass (by positivity)

theorem finiteFreezing_exp_recursive_mass_le {mass a b pRec : ℝ}
    (hmass : Real.exp (-a) ≤ mass) (hpRec : a + 2 * b ≤ pRec) :
    Real.exp (-pRec) ≤ mass / (Real.exp b) ^ 2 := by
  exact (Real.exp_le_exp.mpr (neg_le_neg hpRec)).trans
    (finiteFreezing_exp_mass_le hmass)

theorem finiteFreezing_exp_recursive_score_le {score q pRec : ℝ}
    (hscore : Real.exp (-q) ≤ score) (hpRec : q ≤ pRec) :
    Real.exp (-pRec) ≤ score := by
  exact (Real.exp_le_exp.mpr (neg_le_neg hpRec)).trans hscore

theorem finiteFreezing_exp_recursive_budget (k : ℕ)
    {cost densityCost mass score p b t a q pRec : ℝ}
    (hcost : cost ≤ p) (hdensity : densityCost ≤ p) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hmass : Real.exp (-a) ≤ mass) (hscore : Real.exp (-q) ≤ score)
    (hcostRec : p + Real.log 4 + 2 * b + Real.log (k + 1 : ℝ) + t ≤ pRec)
    (hmassRec : a + 2 * b ≤ pRec) (hscoreRec : q ≤ pRec) :
    max cost (densityCost + Real.log
      ((4 * Real.exp b * max 1 (Real.exp b) * (k + 1 : ℝ)) / Real.exp (-t))) ≤ pRec ∧
      Real.exp (-pRec) ≤ mass / (Real.exp b) ^ 2 ∧
      Real.exp (-pRec) ≤ score := by
  exact ⟨(finiteFreezing_exp_cost_le k hcost hdensity hb ht).trans hcostRec,
    finiteFreezing_exp_recursive_mass_le hmass hmassRec,
    finiteFreezing_exp_recursive_score_le hscore hscoreRec⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedExternalCandidateKeptSymbolFactors
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped Classical TensorProduct

attribute [local irreducible] realChartSubstitute

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I E J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}
    {cost : ℝ} {C : AllocatedExternalLocalChart (E := E) A cost}
    {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d t : ℕ} {D : RationalFilteredNilmanifold L s d}
    {Fmark : NilpotentLieFiltration M t} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}

namespace AllocatedExternalLocalCandidate

variable (candidate : AllocatedExternalLocalCandidate C D Fmark φ marked)

theorem mark_log_on_slice (u : C.Variables → ℤ) (hu : u ∈ C.slice.integerPoints) :
    eval₂ (fun i => (u i : ℝ))
      (map ((realificationLieHom φ).toLinearMap.restrictScalars ℚ) candidate.orbit.log) =
    eval₂ (fun i => (u i : ℝ))
      (realChartSubstitute (integerSampledRealChart C.integerChart) marked.log) := by
  have he := candidate.mark_on_slice u hu
  rw [← D.filtration.realification.polynomialOrbitRealEval_integer _ candidate.orbit u,
    ← Fmark.realification.polynomialOrbitRealEval_integer _ marked (C.chartValues u)] at he
  have hc := congrArg NilpotentLieBCHGroup.coord he
  rw [eval₂_map, eval₂_realChartSubstitute]
  refine hc.trans ?_
  apply congrArg (fun z => eval₂ z marked.log)
  funext i
  exact (integerSampledRealChart_eval C.integerChart u i).symm

private theorem chart_mark_degreeLE :
    DegreeLE (fun _ : C.Variables => 1) t
      (realChartSubstitute (integerSampledRealChart C.integerChart) marked.log) :=
  Fmark.realification.adapted_degreeLE _
    (Fmark.adapted_realChartSubstitute_weightedSupport
      (fullTaggedVariableWeight J) (fun _ : C.Variables => 1)
      (integerSampledRealChart C.integerChart) C.integerChart_support marked.adapted)

theorem formal_mark (hlength : ∀ i, max s t < C.slice.length i) :
    map ((realificationLieHom φ).toLinearMap.restrictScalars ℚ) candidate.orbit.log =
      realChartSubstitute (integerSampledRealChart C.integerChart) marked.log := by
  refine eq_of_eval₂_eq_on_residueBoxSlice C.slice C.step_pos ?_ ?_ hlength ?_
  · intro α hα
    exact (candidate.orbit.degreeLE.map _ ) α ((le_max_left s t).trans_lt hα)
  · intro α hα
    exact chart_mark_degreeLE α ((le_max_right s t).trans_lt hα)
  · intro j
    exact candidate.mark_log_on_slice _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)

theorem formal_mark_group
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.layer j)
    (hlength : ∀ i, max s t < C.slice.length i) :
    D.filtration.realPolynomialGroupMap Fmark φ hφ (fun _ : C.Variables => 1)
      (D.filtration.realification.polynomialOrbitCoordinates _ candidate.orbit) =
    Fmark.weightedAdaptedRealChartHom (fullTaggedVariableWeight J)
      (fun _ : C.Variables => 1) (integerSampledRealChart C.integerChart) C.integerChart_support
      (Fmark.realification.polynomialOrbitCoordinates _ marked) := by
  apply NilpotentLieBCHGroup.ext
  apply Subtype.ext
  exact candidate.formal_mark hlength

end AllocatedExternalLocalCandidate
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped Classical TensorProduct

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I E J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}
    {cost : ℝ} {C : AllocatedExternalLocalChart (E := E) A cost}
    {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d : ℕ} {D : RationalFilteredNilmanifold L s d}
    {Fmark : NilpotentLieFiltration M s} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}

namespace AllocatedExternalLocalChart

theorem degree_lt_slice_length_of_dense (r : ℕ) {sliceCost : ℝ}
    (hdense : IsDenseCommonStrideBox (fun i : C.Variables => A.sides i.val)
      sliceCost C.slice.integerPoints)
    (hlong : ∀ i : C.Variables,
      Real.exp (sliceCost + (r : ℝ) + 1) ≤ (A.sides i.val : ℝ)) :
    ∀ i, r < C.slice.length i := by
  intro i
  have hlength := C.slice.length_lower_of_dense C.step_pos hdense i
  have hlower : Real.exp ((r : ℝ) + 1) ≤ (C.slice.length i : ℝ) := by
    calc
      _ = Real.exp (-sliceCost) * Real.exp (sliceCost + (r : ℝ) + 1) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ Real.exp (-sliceCost) * (A.sides i.val : ℝ) :=
        mul_le_mul_of_nonneg_left (hlong i) (Real.exp_nonneg _)
      _ ≤ _ := hlength
  have hstrict : (r : ℝ) < (C.slice.length i : ℝ) := by
    linarith [Real.add_one_le_exp ((r : ℝ) + 1)]
  exact_mod_cast hstrict

theorem degree_lt_slice_length (r : ℕ)
    (hlong : ∀ i : C.Variables,
      Real.exp (cost + (r : ℝ) + 1) ≤ (A.sides i.val : ℝ)) :
    ∀ i, r < C.slice.length i :=
  degree_lt_slice_length_of_dense r C.dense hlong

end AllocatedExternalLocalChart

namespace AllocatedExternalLocalCandidate

theorem exists_marked_chart_symbol_factors
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (bD : Basis ι ℚ L) (ω : ι → ℕ)
    (hD : ∀ j, D.filtration.layer j = span ℚ (bD '' {i | j ≤ ω i}))
    (bF : Basis κ ℚ M) (ν : κ → ℕ)
    (hF : ∀ j, Fmark.layer j = span ℚ (bF '' {i | j ≤ ν i}))
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.layer j)
    [Fintype (SymbolBasisIndex (fun _ : C.Variables => 1) ω)]
    [Fintype (SymbolBasisIndex (fun _ : C.Variables => 1) ν)]
    {H l : ℕ} (hH : 1 ≤ H) (hl : 0 < l)
    (hentries : ∀ i j, RationalHeightLE (bF.repr (φ (bD j)) i) H)
    {p : ℝ} (hp : 0 ≤ p)
    (hsource : (Fintype.card (SymbolBasisIndex (fun _ : C.Variables => 1) ω) : ℝ) ≤ p)
    (htarget : (Fintype.card (SymbolBasisIndex (fun _ : C.Variables => 1) ν) : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p) (hlp : (l : ℝ) ≤ Real.exp p) :
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + 2) ^ 4) ∧ l ∣ m ∧
      ∀ (q : ℝ) (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
        (candidate : AllocatedExternalLocalCandidate C D Fmark φ marked),
      (∀ i, s < C.slice.length i) →
      D.filtration.HasCommonRefilteredOrbitFactors bD ω hD
        (fun i : C.Variables => (A.sides i.val : ℝ)) q l W
        (D.filtration.realification.polynomialOrbitCoordinates _ candidate.orbit) →
      ∃ El Pl Rl : Fmark.RealPolynomialSymbolGroup (fun _ : C.Variables => 1),
        El * Pl * Rl = Fmark.realPolynomialSymbolHom bF ν hF (fun _ => 1)
          (Fmark.weightedAdaptedRealChartHom (fullTaggedVariableWeight J)
            (fun _ : C.Variables => 1) (integerSampledRealChart C.integerChart)
            C.integerChart_support (Fmark.realification.polynomialOrbitCoordinates _ marked)) ∧
        Pl.coord ∈ realificationLieSubalgebra
          (Fmark.symbolPointwiseSubalgebra bF ν hF (fun _ => 1)
            (W.map (D.filtration.associatedGradedMap Fmark φ hφ))) ∧
        Fmark.SymbolSlowBound bF ν hF (fun _ => 1)
          (fun i : C.Variables => (A.sides i.val : ℝ))
          (Real.exp ((p + 2) ^ 3 + q)) El ∧
        Fmark.SymbolRationalGrid bF ν hF (fun _ => 1) m Rl := by
  obtain ⟨m, hm, hmp, hlm, hmap⟩ :=
    D.filtration.exists_common_refiltered_marked_symbol_factors Fmark bD ω hD bF ν hF
      φ hφ hH hl hentries hp hsource htarget hHp hlp
  refine ⟨m, hm, hmp, hlm, ?_⟩
  intro q W candidate hlength hfactor
  have hside (i : C.Variables) : (0 : ℝ) < A.sides i.val := by
    apply Nat.cast_pos.mpr
    change 0 < Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U b S) i.val
    cases i.val with
    | inl z => exact S.positive
    | inr z => exact allocatedPrincipalSides_pos B U b S z
  obtain ⟨El, Pl, Rl, hprod, hPl, hEl, hRl⟩ :=
    hmap (fun i : C.Variables => (A.sides i.val : ℝ)) hside q W
      (D.filtration.realification.polynomialOrbitCoordinates _ candidate.orbit) hfactor
  refine ⟨El, Pl, Rl, ?_, hPl, hEl, hRl⟩
  rw [candidate.formal_mark_group hφ (by simpa only [max_self] using hlength)] at hprod
  exact hprod

end AllocatedExternalLocalCandidate
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped Classical TensorProduct

private theorem adaptedChart_eq_of_chart_eq
    {V K L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (w : V → ℕ) (v : K → ℕ)
    (β γ : V → MvPolynomial K ℝ)
    (hβ : ∀ i, β i ∈ weightedSupportLE v (w i))
    (hγ : ∀ i, γ i ∈ weightedSupportLE v (w i))
    (heq : β = γ) (g : (F.realification.adaptedPolynomialFiltration w).Group) :
    F.weightedAdaptedRealChartHom w v β hβ g = F.weightedAdaptedRealChartHom w v γ hγ g := by
  cases heq
  rfl

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I E J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}
    {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d : ℕ} {D : RationalFilteredNilmanifold L s d}
    {Fmark : NilpotentLieFiltration M s} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalCandidateProblem

variable {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold)
    (keep : LayerSamplerVariables G I n B → Prop)
    (hkeep : ∀ z : P.productive, (P.chart z).keep = keep)

theorem withKeep_chart_integerChart (z : P.productive) :
    ((P.withKeep keep hkeep).chart z).integerChart =
      allocatedFrozenIntegerFullChart B U b o poly hm P.centerLift
        z.val.1.val z.val.2.val (P.chart z).sample keep
        ((P.withKeep keep hkeep).chart z).fixed := by
  change allocatedFrozenIntegerFullChart B U b o poly hm (P.chart z).centerLift
      (P.chart z).path.1.val (P.chart z).path.2.val (P.chart z).sample keep
      ((P.withKeep keep hkeep).chart z).fixed = _
  rw [P.chart_centerLift z, P.chart_path z]

theorem withKeep_chart_recovered (z : P.productive) :
    AllocatedCenteredFramedRecoveredSampleAt B U b hb o S hR hσ poly hm
      P.centerLift z.val.1.val z.val.2.val (P.chart z).sample (P.chart z).read := by
  have h := (P.chart z).recovered
  simpa only [P.chart_centerLift z, P.chart_path z] using h

theorem exists_withKeep_marked_frozen_symbol_factors
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (bD : Basis ι ℚ L) (ω : ι → ℕ)
    (hD : ∀ j, D.filtration.layer j = span ℚ (bD '' {i | j ≤ ω i}))
    (bF : Basis κ ℚ M) (ν : κ → ℕ)
    (hF : ∀ j, Fmark.layer j = span ℚ (bF '' {i | j ≤ ν i}))
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.layer j)
    [Fintype (SymbolBasisIndex (fun _ : {i // keep i} => 1) ω)]
    [Fintype (SymbolBasisIndex (fun _ : {i // keep i} => 1) ν)]
    {H l : ℕ} (hH : 1 ≤ H) (hl : 0 < l)
    (hentries : ∀ i j, RationalHeightLE (bF.repr (φ (bD j)) i) H)
    {p : ℝ} (hp : 0 ≤ p)
    (hsource : (Fintype.card (SymbolBasisIndex (fun _ : {i // keep i} => 1) ω) : ℝ) ≤ p)
    (htarget : (Fintype.card (SymbolBasisIndex (fun _ : {i // keep i} => 1) ν) : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p) (hlp : (l : ℝ) ≤ Real.exp p) :
    ∃ den : ℕ, 0 < den ∧ (den : ℝ) ≤ Real.exp ((p + 2) ^ 4) ∧ l ∣ den ∧
      ∀ (z : P.productive) (q : ℝ) (W : LieSubalgebra ℚ D.filtration.AssociatedGraded),
      (∀ i, s < ((P.withKeep keep hkeep).chart z).slice.length i) →
      D.filtration.HasCommonRefilteredOrbitFactors bD ω hD
        (fun i : {i // keep i} => (A.sides i.val : ℝ)) q l W
        (D.filtration.realification.polynomialOrbitCoordinates _
          ((P.withKeep keep hkeep).candidate z).orbit) →
      ∃ El Pl Rl : Fmark.RealPolynomialSymbolGroup (fun _ : {i // keep i} => 1),
        El * Pl * Rl = Fmark.realPolynomialSymbolHom bF ν hF (fun _ => 1)
          (Fmark.weightedAdaptedRealChartHom (fullTaggedVariableWeight J)
            (fun _ : {i // keep i} => 1)
            (integerSampledRealChart
              (allocatedFrozenIntegerFullChart B U b o poly hm P.centerLift
                z.val.1.val z.val.2.val (P.chart z).sample keep
                ((P.withKeep keep hkeep).chart z).fixed))
            (allocatedFrozenIntegerFullChart_support B U b o poly hm P.centerLift
              z.val.1.val z.val.2.val (P.chart z).sample keep
              ((P.withKeep keep hkeep).chart z).fixed)
            (Fmark.realification.polynomialOrbitCoordinates _ marked)) ∧
        Pl.coord ∈ realificationLieSubalgebra
          (Fmark.symbolPointwiseSubalgebra bF ν hF (fun _ => 1)
            (W.map (D.filtration.associatedGradedMap Fmark φ hφ))) ∧
        Fmark.SymbolSlowBound bF ν hF (fun _ => 1)
          (fun i : {i // keep i} => (A.sides i.val : ℝ))
          (Real.exp ((p + 2) ^ 3 + q)) El ∧
        Fmark.SymbolRationalGrid bF ν hF (fun _ => 1) den Rl := by
  obtain ⟨den, hden, hdenBound, hlden, hmap⟩ :=
    D.filtration.exists_common_refiltered_marked_symbol_factors (σ := {i // keep i})
      Fmark bD ω hD bF ν hF φ hφ hH hl hentries hp hsource htarget hHp hlp
  refine ⟨den, hden, hdenBound, hlden, ?_⟩
  intro z q W hlength hfactor
  have hside (i : {i // keep i}) : (0 : ℝ) < A.sides i.val := by
    apply Nat.cast_pos.mpr
    change 0 < Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U b S) i.val
    cases i.val with
    | inl x => exact S.positive
    | inr x => exact allocatedPrincipalSides_pos B U b S x
  obtain ⟨El, Pl, Rl, hprod, hPl, hEl, hRl⟩ :=
    hmap (fun i : {i // keep i} => (A.sides i.val : ℝ)) hside q W
      (D.filtration.realification.polynomialOrbitCoordinates _
        ((P.withKeep keep hkeep).candidate z).orbit) hfactor
  refine ⟨El, Pl, Rl, ?_, hPl, hEl, hRl⟩
  have hmark := ((P.withKeep keep hkeep).candidate z).formal_mark_group hφ
    (by simpa only [max_self] using hlength)
  have hmarked := hprod.trans (congrArg
    (Fmark.realPolynomialSymbolHom bF ν hF (fun _ : {i // keep i} => 1)) hmark)
  apply hmarked.trans
  apply congrArg (Fmark.realPolynomialSymbolHom bF ν hF (fun _ : {i // keep i} => 1))
  apply adaptedChart_eq_of_chart_eq
  exact congrArg integerSampledRealChart (P.withKeep_chart_integerChart keep hkeep z)

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedExternalCandidateFreezingScoreBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

theorem finiteFreezing_exp_weighted_error_le
    {B C b q e : ℝ} (hC : 0 ≤ C)
    (hBbound : B ≤ Real.exp b) (hCbound : C ≤ Real.exp b)
    (he : 2 * b + q + Real.log 8 ≤ e) :
    B * (C * Real.exp (-e)) ≤ Real.exp (-q) / 8 := by
  have hprod : B * C ≤ Real.exp b * Real.exp b :=
    mul_le_mul hBbound hCbound hC (Real.exp_nonneg _)
  calc
    B * (C * Real.exp (-e)) = (B * C) * Real.exp (-e) := (mul_assoc _ _ _).symm
    _ ≤ (Real.exp b * Real.exp b) * Real.exp (-e) :=
      mul_le_mul_of_nonneg_right hprod (Real.exp_nonneg _)
    _ = Real.exp (2 * b - e) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-q - Real.log 8) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (-q) / 8 := by rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 8)]

theorem finiteFreezing_exp_score_surplus
    {Bweight Bobs Lip b q e t scoreThreshold : ℝ}
    (hBobs : 0 ≤ Bobs) (hLip : 0 ≤ Lip)
    (hweight : Bweight ≤ Real.exp b) (hobs : Bobs ≤ Real.exp b)
    (hlip : Lip ≤ Real.exp b)
    (he : 2 * b + q + Real.log 8 ≤ e)
    (ht : 2 * b + q + Real.log 8 ≤ t)
    (hscore : Real.exp (-q) ≤ scoreThreshold) :
    Real.exp (-q) / 2 + Bweight * (Lip * Real.exp (-e)) +
      (Bweight * Bobs) * Real.exp (-t) < scoreThreshold := by
  have herror := finiteFreezing_exp_weighted_error_le hLip hweight hlip he
  have hdiscard := finiteFreezing_exp_weighted_error_le hBobs hweight hobs ht
  rw [← mul_assoc] at hdiscard
  have hpos := Real.exp_pos (-q)
  linarith

theorem finiteFreezing_exp_half_score_le {q recursionParameter : ℝ}
    (hparameter : q + Real.log 2 ≤ recursionParameter) :
    Real.exp (-recursionParameter) ≤ Real.exp (-q) / 2 := by
  calc
    _ ≤ Real.exp (-q - Real.log 2) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.AllocatedExternalCandidateCoveredBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

noncomputable def finiteFreezingInitialPrecision (p : ℝ) : ℝ :=
  Real.exp (-((p + 2) ^ 3))

noncomputable def finiteFreezingInitialDiscard (p : ℝ) : ℝ :=
  Real.exp (-(4 * p + 8))

noncomputable def finiteFreezingRecursiveParameter (C : ℕ) (p : ℝ) : ℝ :=
  12 * (p + C) ^ C + 32

theorem finiteFreezing_initial_precision_pos (p : ℝ) :
    0 < finiteFreezingInitialPrecision p := Real.exp_pos _

theorem finiteFreezing_initial_discard_pos (p : ℝ) :
    0 < finiteFreezingInitialDiscard p := Real.exp_pos _

theorem finiteFreezing_initial_precision_lt_one {p : ℝ} (hp : 0 ≤ p) :
    finiteFreezingInitialPrecision p < 1 := by
  apply Real.exp_lt_one_iff.mpr
  have : 0 < (p + 2) ^ 3 := by positivity
  linarith

theorem finiteFreezing_initial_discard_lt_one {p : ℝ} (hp : 0 ≤ p) :
    finiteFreezingInitialDiscard p < 1 := by
  apply Real.exp_lt_one_iff.mpr
  linarith

theorem finiteFreezing_initial_precision_exponent {p : ℝ} (hp : 0 ≤ p) :
    3 * p + Real.log 8 ≤ (p + 2) ^ 3 := by
  have hlog : Real.log (8 : ℝ) ≤ 8 := Real.log_le_self (by norm_num)
  nlinarith [sq_nonneg p, pow_nonneg hp 3]

theorem finiteFreezing_initial_discard_exponent {p : ℝ} (hp : 0 ≤ p) :
    3 * p + Real.log 8 ≤ 4 * p + 8 := by
  have hlog : Real.log (8 : ℝ) ≤ 8 := Real.log_le_self (by norm_num)
  linarith

theorem finiteFreezing_initial_score_surplus
    {Bweight Bobs Lip p scoreThreshold : ℝ} (hp : 0 ≤ p)
    (hBobs : 0 ≤ Bobs) (hLip : 0 ≤ Lip)
    (hweight : Bweight ≤ Real.exp p) (hobs : Bobs ≤ Real.exp p)
    (hlip : Lip ≤ Real.exp p) (hscore : Real.exp (-p) ≤ scoreThreshold) :
    Real.exp (-p) / 2 + Bweight * (Lip * finiteFreezingInitialPrecision p) +
      (Bweight * Bobs) * finiteFreezingInitialDiscard p < scoreThreshold := by
  apply finiteFreezing_exp_score_surplus hBobs hLip hweight hobs hlip
  · have h := finiteFreezing_initial_precision_exponent hp
    linarith
  · have h := finiteFreezing_initial_discard_exponent hp
    linarith
  · exact hscore

theorem finiteFreezing_initial_le_polynomial {p : ℝ} (hp : 0 ≤ p)
    {C : ℕ} (hC : 2 ≤ C) : p ≤ (p + C) ^ C := by
  have hC' : (2 : ℝ) ≤ C := by exact_mod_cast hC
  have hbase : 1 ≤ p + C := by linarith
  calc
    p ≤ p + C := le_add_of_nonneg_right (Nat.cast_nonneg C)
    _ ≤ (p + C) ^ C := by
      simpa only [pow_one] using pow_le_pow_right₀ hbase (by omega : 1 ≤ C)

theorem finiteFreezing_uniform_recursive_exponents (k : ℕ) {p b a : ℝ}
    (hp : 0 ≤ p) {C : ℕ} (hC : 2 ≤ C)
    (hb : b ≤ (p + C) ^ C) (hk : (k : ℝ) ≤ (p + C) ^ C)
    (ha : a ≤ (p + C) ^ C) :
    (p + C) ^ C + Real.log 4 + 2 * b + Real.log (k + 1 : ℝ) + (4 * p + 8) ≤
        finiteFreezingRecursiveParameter C p ∧
      a + 2 * b ≤ finiteFreezingRecursiveParameter C p ∧
      p + Real.log 2 ≤ finiteFreezingRecursiveParameter C p := by
  have hS : 0 ≤ (p + C) ^ C := pow_nonneg (by positivity) _
  have hpS := finiteFreezing_initial_le_polynomial hp hC
  have hlog4 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    linarith
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hklog : Real.log (k + 1 : ℝ) ≤ (k : ℝ) := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < k + 1)
    linarith
  unfold finiteFreezingRecursiveParameter
  constructor
  · linarith
  constructor <;> linarith

theorem finiteFreezing_uniform_recursive_budget (k : ℕ)
    {p cost densityCost mass a b : ℝ} (hp : 0 ≤ p) {C : ℕ} (hC : 2 ≤ C)
    (hcost : cost ≤ (p + C) ^ C) (hdensity : densityCost ≤ (p + C) ^ C)
    (hb0 : 0 ≤ b) (hb : b ≤ (p + C) ^ C) (hk : (k : ℝ) ≤ (p + C) ^ C)
    (ha : a ≤ (p + C) ^ C) (hmass : Real.exp (-a) ≤ mass) :
    max cost (densityCost + Real.log
      ((4 * Real.exp b * max 1 (Real.exp b) * (k + 1 : ℝ)) /
        finiteFreezingInitialDiscard p)) ≤ finiteFreezingRecursiveParameter C p ∧
      Real.exp (-finiteFreezingRecursiveParameter C p) ≤ mass / (Real.exp b) ^ 2 ∧
      Real.exp (-finiteFreezingRecursiveParameter C p) ≤ Real.exp (-p) / 2 := by
  obtain ⟨hcostRec, hmassRec, hscoreRec⟩ :=
    finiteFreezing_uniform_recursive_exponents k hp hC hb hk ha
  refine ⟨?_, finiteFreezing_exp_recursive_mass_le hmass hmassRec,
    finiteFreezing_exp_half_score_le hscoreRec⟩
  exact (finiteFreezing_exp_cost_le k hcost hdensity hb0 (by linarith : 0 ≤ 4 * p + 8)).trans
    hcostRec

theorem exists_finiteFreezingRecursiveParameter_bound (C : ℕ) :
    ∃ C' : ℕ, 2 ≤ C' ∧ ∀ p : ℝ, 0 ≤ p →
      finiteFreezingRecursiveParameter C p ≤ (p + C') ^ C' := by
  let poly : Polynomial ℕ := 12 * (Polynomial.X + Polynomial.C C) ^ C + 32
  obtain ⟨C', hC', hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨C', hC', ?_⟩
  intro p hp
  simpa [poly, finiteFreezingRecursiveParameter, Polynomial.eval₂_pow] using hbound p hp

theorem exists_finiteFreezing_recursive_output_bound (C Cih : ℕ) :
    ∃ Cout : ℕ, 2 ≤ Cout ∧ ∀ p : ℝ, 0 ≤ p →
      (finiteFreezingRecursiveParameter C p + Cih) ^ Cih ≤ (p + Cout) ^ Cout := by
  let poly : Polynomial ℕ :=
    (12 * (Polynomial.X + Polynomial.C C) ^ C + 32 + Polynomial.C Cih) ^ Cih
  obtain ⟨Cout, hCout, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨Cout, hCout, ?_⟩
  intro p hp
  simpa [poly, finiteFreezingRecursiveParameter, Polynomial.eval₂_pow] using hbound p hp

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

noncomputable def candidateCoveredOuterParameter (A : ℕ) (p : ℝ) : ℝ :=
  (p + A) ^ A

noncomputable def candidateCoveredRightParameter (A B : ℕ) (p : ℝ) : ℝ :=
  (candidateCoveredOuterParameter A p + B) ^ B

noncomputable def candidateCoveredDictionaryParameter (A B R : ℕ) (p : ℝ) : ℝ :=
  (candidateCoveredRightParameter A B p + R) ^ R

noncomputable def candidateCoveredGeometryParameter (A B R : ℕ) (p : ℝ) : ℝ :=
  p + candidateCoveredOuterParameter A p + candidateCoveredRightParameter A B p +
    candidateCoveredDictionaryParameter A B R p + 1

noncomputable def candidateCoveredDiagramParameter (A B R Q : ℕ) (p : ℝ) : ℝ :=
  (candidateCoveredGeometryParameter A B R p + Q) ^ Q

theorem candidateCoveredGeometryParameter_bounds (A B R : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    1 ≤ candidateCoveredGeometryParameter A B R p ∧
      p ≤ candidateCoveredGeometryParameter A B R p ∧
      candidateCoveredOuterParameter A p ≤ candidateCoveredGeometryParameter A B R p ∧
      candidateCoveredRightParameter A B p ≤ candidateCoveredGeometryParameter A B R p ∧
      candidateCoveredDictionaryParameter A B R p ≤ candidateCoveredGeometryParameter A B R p := by
  have ho : 0 ≤ candidateCoveredOuterParameter A p := by
    unfold candidateCoveredOuterParameter
    positivity
  have hr : 0 ≤ candidateCoveredRightParameter A B p := by
    unfold candidateCoveredRightParameter
    positivity
  have hd : 0 ≤ candidateCoveredDictionaryParameter A B R p := by
    unfold candidateCoveredDictionaryParameter
    positivity
  unfold candidateCoveredGeometryParameter
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem exists_candidateCoveredParameters_bound (A B R Q : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      candidateCoveredOuterParameter A p ≤ (p + C) ^ C ∧
      candidateCoveredGeometryParameter A B R p ≤ (p + C) ^ C ∧
      candidateCoveredDiagramParameter A B R Q p ≤ (p + C) ^ C ∧
      p ≤ candidateCoveredGeometryParameter A B R p ∧
      candidateCoveredRightParameter A B p ≤ candidateCoveredGeometryParameter A B R p ∧
      candidateCoveredDictionaryParameter A B R p ≤ candidateCoveredGeometryParameter A B R p ∧
      candidateCoveredGeometryParameter A B R p ≤ finiteFreezingRecursiveParameter C p ∧
      candidateCoveredDiagramParameter A B R Q p ≤ finiteFreezingRecursiveParameter C p := by
  let outer : Polynomial ℕ := (Polynomial.X + Polynomial.C A) ^ A
  let right : Polynomial ℕ := (outer + Polynomial.C B) ^ B
  let dict : Polynomial ℕ := (right + Polynomial.C R) ^ R
  let geo : Polynomial ℕ := Polynomial.X + outer + right + dict + 1
  let total : Polynomial ℕ := geo + (geo + Polynomial.C Q) ^ Q + outer
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget total
  refine ⟨C, hC, ?_⟩
  intro p hp
  have hgeometry := candidateCoveredGeometryParameter_bounds A B R hp
  have ho : 0 ≤ candidateCoveredOuterParameter A p := by
    unfold candidateCoveredOuterParameter
    positivity
  have hg : 0 ≤ candidateCoveredGeometryParameter A B R p := by linarith [hgeometry.1]
  have hc : 0 ≤ candidateCoveredDiagramParameter A B R Q p := by
    unfold candidateCoveredDiagramParameter
    positivity
  have htotal : candidateCoveredGeometryParameter A B R p +
      candidateCoveredDiagramParameter A B R Q p + candidateCoveredOuterParameter A p ≤
        (p + C) ^ C := by
    simpa [total, geo, dict, right, outer, candidateCoveredGeometryParameter,
      candidateCoveredDiagramParameter, candidateCoveredDictionaryParameter,
      candidateCoveredRightParameter, candidateCoveredOuterParameter,
      Polynomial.eval₂_pow] using hbound p hp
  have hoBound : candidateCoveredOuterParameter A p ≤ (p + C) ^ C := by linarith
  have hgBound : candidateCoveredGeometryParameter A B R p ≤ (p + C) ^ C := by linarith
  have hcBound : candidateCoveredDiagramParameter A B R Q p ≤ (p + C) ^ C := by linarith
  have hrec : (p + C) ^ C ≤ finiteFreezingRecursiveParameter C p := by
    unfold finiteFreezingRecursiveParameter
    have : 0 ≤ (p + C) ^ C := pow_nonneg (by positivity) _
    linarith
  exact ⟨hoBound, hgBound, hcBound, hgeometry.2.1, hgeometry.2.2.2.1,
    hgeometry.2.2.2.2, hgBound.trans hrec, hcBound.trans hrec⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.ZeroLayerPhysicalNiltestBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open VectorPolynomial
open scoped TensorProduct NNReal

theorem relativePatchComplexity_le_of_rank_lip
    {X : Type*} {s d : ℕ} (A : PolynomialPatch X s d) {p : ℝ}
    (hp : 0 ≤ p) (hd : (d : ℝ) ≤ p) (hLip : (A.kernel.lip : ℝ) ≤ Real.exp p) :
    relativePatchComplexity A ≤ 2 * p + 1 := by
  have he : 1 ≤ Real.exp p := Real.one_le_exp hp
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog : Real.log (1 + (A.kernel.lip : ℝ)) ≤ p + 1 := by
    apply (Real.log_le_iff_le_exp (by positivity : 0 < 1 + (A.kernel.lip : ℝ))).mpr
    calc
      1 + (A.kernel.lip : ℝ) ≤ 1 + Real.exp p := by linarith
      _ ≤ 2 * Real.exp p := by linarith
      _ ≤ Real.exp 1 * Real.exp p := mul_le_mul_of_nonneg_right he1 (Real.exp_nonneg p)
      _ = Real.exp (p + 1) := by rw [← Real.exp_add]; congr 1; ring
  unfold relativePatchComplexity
  linarith

theorem exists_zeroLayer_physical_niltest_of_mass_bounds (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {V X : Type*} {J : Fin 0 → Type*} {d : ℕ}
      (A : PolynomialPatch V s d)
      [Fintype (PolynomialShearIndex A.weight)]
      [TopologicalSpace (ℝ ⊗[ℚ] PolynomialShearLieAlgebra A.weight ℚ)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] PolynomialShearLieAlgebra A.weight ℚ)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] PolynomialShearLieAlgebra A.weight ℚ)]
      [T2Space (ℝ ⊗[ℚ] PolynomialShearLieAlgebra A.weight ℚ)]
      (p : ℝ), 0 ≤ p → (d : ℝ) ≤ p →
      (∀ j, realPolynomialMass (A.form.center j) ≤ p) →
      (A.kernel.lip : ℝ) ≤ Real.exp p →
      ∀ g : (polynomialShearFiltration A.weight s A.weight_le).realification.PolynomialOrbit
        (fullTaggedVariableWeight (X := X) J),
      relativePatchComplexity (A.ofZeroLayerShearOrbit g) ≤ (p + 2) ^ C ∧
      ∃ T : (polynomialShearNilmanifold A.weight s A.weight_le).Niltest (fun _ : X => 1),
        T.UnitIntervalValued ∧ T.ComplexityLE ((p + 2) ^ C) ∧
        ∀ x, T.eval x = ((A.ofZeroLayerShearOrbit g).value (fun i => (x i : ℝ)) : ℂ) := by
  obtain ⟨C, hC, hbudget⟩ := exists_mass_bounded_patch_niltest_budget s
  refine ⟨C, hC, ?_⟩
  intro V X J d A _ _ _ _ _ p hp hd hform hLip g
  let M : ℝ≥0 := ⟨p, hp⟩
  have hM : ∀ j, realPolynomialMass (A.form.center j) ≤ M := hform
  have hnative := hbudget A M hM p hp hd le_rfl hLip
  obtain ⟨T, _, hunit, hcomplex, heval⟩ :=
    A.exists_zeroLayer_physical_niltest M hM hnative g
  refine ⟨?_, T, hunit, hcomplex, heval⟩
  rw [PolynomialPatch.ofZeroLayerShearOrbit_complexity]
  calc
    relativePatchComplexity A ≤ 2 * p + 1 := relativePatchComplexity_le_of_rank_lip A hp hd hLip
    _ ≤ (p + 2) ^ 2 := by nlinarith [sq_nonneg p]
    _ ≤ (p + 2) ^ C := pow_le_pow_right₀ (by linarith : 1 ≤ p + 2) hC

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedExternalCandidateNativeMiddleCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I E J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center)

namespace AllocatedExternalCandidateProblem

variable {L M ι κ : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s d f nD nF nQ nQF : ℕ}
    {D : RationalFilteredNilmanifold L (s + 1) d}
    (Fmark : RationalFilteredNilmanifold M (s + 1) f)
    (φ : L →ₗ⁅ℚ⁆ M)
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.filtration.layer j)
    {marked : Fmark.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}
    {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := E) A D Fmark.filtration φ marked
      observable weight cost massThreshold scoreThreshold)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (Dref : RationalFilteredNilmanifold
      (D.filtration.gradedRefiltrationSubalgebra W) (s + 1) nD)
    (hDref : Dref.filtration = D.filtration.gradedRefiltration W)
    (Fref : RationalFilteredNilmanifold
      (Fmark.filtration.gradedRefiltrationSubalgebra
        (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))) (s + 1) nF)
    (hFref : Fref.filtration = Fmark.filtration.gradedRefiltration
      (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ)))

    (markedMiddle : Fref.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J))
    (middle : ∀ z : P.productive,
      AllocatedExternalLocalCandidate (P.chart z) Dref Fref.filtration (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) markedMiddle)

theorem refilteredLocalCoordinates_eq_of_log
    (nativeMiddle : ∀ z : P.productive,
      (D.filtration.realification.adaptedPolynomialFiltration
        (fun _ : (P.chart z).Variables => 1)).Group)
    (hlog : ∀ z, map
      (realLieHomToRat (realificationLieHom
        (D.filtration.gradedRefiltrationSubalgebra W).incl)).toLinearMap
        (middle z).orbit.log = ((nativeMiddle z).coord :
          VectorPolynomial (P.chart z).Variables ℚ (ℝ ⊗[ℚ] L)))
    (z : P.productive) :
    P.refilteredLocalCoordinates A Fmark φ hφ W Dref hDref Fref markedMiddle middle z =
      nativeMiddle z := by
  apply NilpotentLieBCHGroup.ext
  apply Subtype.ext
  exact hlog z

theorem refilteredLocalCoordinates_factor_of_log
    (left nativeMiddle right : ∀ z : P.productive,
      (D.filtration.realification.adaptedPolynomialFiltration
        (fun _ : (P.chart z).Variables => 1)).Group)
    (hlog : ∀ z, map
      (realLieHomToRat (realificationLieHom
        (D.filtration.gradedRefiltrationSubalgebra W).incl)).toLinearMap
        (middle z).orbit.log = ((nativeMiddle z).coord :
          VectorPolynomial (P.chart z).Variables ℚ (ℝ ⊗[ℚ] L)))
    (hfactor : ∀ z, left z * nativeMiddle z * right z =
      D.filtration.realification.polynomialOrbitCoordinates _ (P.candidate z).orbit)
    (z : P.productive) :
    left z * P.refilteredLocalCoordinates A Fmark φ hφ W Dref hDref Fref
      markedMiddle middle z * right z =
      D.filtration.realification.polynomialOrbitCoordinates _ (P.candidate z).orbit := by
  rw [P.refilteredLocalCoordinates_eq_of_log A Fmark φ hφ W Dref hDref Fref
    markedMiddle middle nativeMiddle hlog z]
  exact hfactor z

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedExternalCandidateFrozenNativeFactors
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open RationalFilteredNilmanifold
open scoped BigOperators Classical TensorProduct

noncomputable section

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I E J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {r d t : ℕ}
    {D : RationalFilteredNilmanifold L r d} {Fmark : NilpotentLieFiltration M t}
    {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalLocalCandidate

variable {cost : ℝ} {C : AllocatedExternalLocalChart (E := E) A cost}
    (candidate : AllocatedExternalLocalCandidate C D Fmark φ marked)
    (adapted : D.AdaptedModelData)

def adaptedRebase : AllocatedExternalLocalCandidate C adapted.model Fmark φ marked where
  orbit := candidate.orbit
  mark_on_slice := candidate.mark_on_slice

@[simp] theorem adaptedRebase_orbit :
    (candidate.adaptedRebase adapted).orbit = candidate.orbit := rfl

@[simp] theorem adaptedRebase_value (u : C.Variables → ℤ) :
    (candidate.adaptedRebase adapted).value u = candidate.value u := rfl

@[simp] theorem adaptedRebase_siteValue (site : A.Site) :
    (candidate.adaptedRebase adapted).siteValue site = candidate.siteValue site := rfl

@[simp] theorem adaptedRebase_score :
    (candidate.adaptedRebase adapted).score observable weight =
      candidate.score observable weight := rfl

end AllocatedExternalLocalCandidate

namespace AllocatedExternalCandidateProblem

variable {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold)
    (adapted : D.AdaptedModelData)

def adaptedRebase :
    AllocatedExternalCandidateProblem (E := E) A adapted.model Fmark φ marked observable weight
      cost massThreshold scoreThreshold where
  productive := P.productive
  mass := P.mass
  chart := P.chart
  chart_path := P.chart_path
  centerLift := P.centerLift
  chart_centerLift := P.chart_centerLift
  frozen_side := P.frozen_side
  candidate z := (P.candidate z).adaptedRebase adapted
  score := P.score

@[simp] theorem adaptedRebase_productive :
    (P.adaptedRebase adapted).productive = P.productive := rfl

@[simp] theorem adaptedRebase_chart (z : P.productive) :
    (P.adaptedRebase adapted).chart z = P.chart z := rfl

@[simp] theorem adaptedRebase_localLaw (z : P.productive) :
    ((P.adaptedRebase adapted).chart z).localLaw = (P.chart z).localLaw := rfl

@[simp] theorem adaptedRebase_centerLift :
    (P.adaptedRebase adapted).centerLift = P.centerLift := rfl

@[simp] theorem adaptedRebase_candidate_orbit (z : P.productive) :
    ((P.adaptedRebase adapted).candidate z).orbit = (P.candidate z).orbit := rfl

@[simp] theorem adaptedRebase_candidate_value (z : P.productive)
    (u : (P.chart z).Variables → ℤ) :
    ((P.adaptedRebase adapted).candidate z).value u = (P.candidate z).value u := rfl

@[simp] theorem adaptedRebase_candidate_score (z : P.productive) :
    ((P.adaptedRebase adapted).candidate z).score observable weight =
      (P.candidate z).score observable weight := rfl

@[simp] theorem adaptedRebase_ambientScore
    (ambient : D.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J))
    (z : P.productive) (points : Finset ((P.chart z).Variables → ℤ)) :
    (P.adaptedRebase adapted).ambientScore ambient z points =
      P.ambientScore ambient z points := rfl

def conclusion_of_adaptedRebase {outputCost outputMass outputScore : ℝ}
    (result : (P.adaptedRebase adapted).Conclusion outputCost outputMass outputScore) :
    P.Conclusion outputCost outputMass outputScore where
  ambient := result.ambient
  marked := result.marked
  retained := result.retained
  subset := result.subset
  mass := result.mass
  step := result.step
  step_pos := result.step_pos
  slice := result.slice
  dense := result.dense
  inside := result.inside
  score := result.score

def conclusion_adaptedRebase {outputCost outputMass outputScore : ℝ}
    (result : P.Conclusion outputCost outputMass outputScore) :
    (P.adaptedRebase adapted).Conclusion outputCost outputMass outputScore where
  ambient := result.ambient
  marked := result.marked
  retained := result.retained
  subset := result.subset
  mass := result.mass
  step := result.step
  step_pos := result.step_pos
  slice := result.slice
  dense := result.dense
  inside := result.inside
  score := result.score

def conclusionAdaptedRebaseEquiv {outputCost outputMass outputScore : ℝ} :
    P.Conclusion outputCost outputMass outputScore ≃
      (P.adaptedRebase adapted).Conclusion outputCost outputMass outputScore where
  toFun := P.conclusion_adaptedRebase adapted
  invFun := P.conclusion_of_adaptedRebase adapted
  left_inv result := by cases result; rfl
  right_inv result := by cases result; rfl

@[simp] theorem conclusion_of_adaptedRebase_ambient {outputCost outputMass outputScore : ℝ}
    (result : (P.adaptedRebase adapted).Conclusion outputCost outputMass outputScore) :
    (P.conclusion_of_adaptedRebase adapted result).ambient = result.ambient := rfl

@[simp] theorem conclusion_of_adaptedRebase_retained {outputCost outputMass outputScore : ℝ}
    (result : (P.adaptedRebase adapted).Conclusion outputCost outputMass outputScore) :
    (P.conclusion_of_adaptedRebase adapted result).retained = result.retained := rfl

end AllocatedExternalCandidateProblem

end

end Erdos3.VectorPolynomial

namespace Erdos3.RationalFilteredNilmanifold.AdaptedModelData

open Module
open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    {D : RationalFilteredNilmanifold L s d} (adapted : D.AdaptedModelData)
    {σ : Type*} (side : σ → ℝ) (q : ℝ) (den : ℕ)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (g : (D.filtration.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group)

@[simp] theorem model_commonFactors_iff :
    adapted.model.filtration.HasCommonRefilteredOrbitFactors
        adapted.model.basis adapted.weight adapted.model_layers side q den W g ↔
      D.filtration.HasCommonRefilteredOrbitFactors
        adapted.basis adapted.weight adapted.layers side q den W g := Iff.rfl

theorem commonFactors_model
    (h : D.filtration.HasCommonRefilteredOrbitFactors
      adapted.basis adapted.weight adapted.layers side q den W g) :
    adapted.model.filtration.HasCommonRefilteredOrbitFactors
      adapted.model.basis adapted.weight adapted.model_layers side q den W g := h

end Erdos3.RationalFilteredNilmanifold.AdaptedModelData

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I E J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}
    {L M ι : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {r d t : ℕ}
    {D : RationalFilteredNilmanifold L r d} {Fmark : NilpotentLieFiltration M t}
    {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}

namespace AllocatedExternalLocalCandidate

variable {cost : ℝ} {C : AllocatedExternalLocalChart (E := E) A cost}
    (candidate : AllocatedExternalLocalCandidate C D Fmark φ marked)
    (keep : LayerSamplerVariables G I n B → Prop) (hkeep : C.keep = keep)

theorem hasCommonRefilteredOrbitFactors_withKeep
    (bD : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (bD '' {i | j ≤ ω i}))
    (q : ℝ) (l : ℕ) (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (h : D.filtration.HasCommonRefilteredOrbitFactors bD ω hF
      (fun i : C.Variables => (A.sides i.val : ℝ)) q l W
      (D.filtration.realification.polynomialOrbitCoordinates (fun _ => 1) candidate.orbit)) :
    D.filtration.HasCommonRefilteredOrbitFactors bD ω hF
      (fun i : {i // keep i} => (A.sides i.val : ℝ)) q l W
      (D.filtration.realification.polynomialOrbitCoordinates (fun _ => 1)
        (candidate.withKeep keep hkeep).orbit) := by
  cases hkeep
  exact h

end AllocatedExternalLocalCandidate
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open RationalFilteredNilmanifold
open scoped BigOperators Classical TensorProduct

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I E J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}
    {L M ι : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {r d t : ℕ}
    {D : RationalFilteredNilmanifold L r d} {Fmark : NilpotentLieFiltration M t}
    {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}

namespace AllocatedExternalCandidateProblem

variable {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}
    {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold)

theorem withKeep_commonFactors
    (keep : LayerSamplerVariables G I n B → Prop)
    (hkeep : ∀ z : P.productive, (P.chart z).keep = keep)
    (bD : Basis ι ℚ L) (ω : ι → ℕ)
    (hD : ∀ j, D.filtration.layer j = Submodule.span ℚ (bD '' {i | j ≤ ω i}))
    (q : ℝ) (den : ℕ) (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (hfactor : ∀ z : P.productive,
      D.filtration.HasCommonRefilteredOrbitFactors bD ω hD
        (fun i : (P.chart z).Variables => (A.sides i.val : ℝ)) q den W
        (D.filtration.realification.polynomialOrbitCoordinates (fun _ => 1)
          (P.candidate z).orbit)) :
    ∀ z : (P.withKeep keep hkeep).productive,
      D.filtration.HasCommonRefilteredOrbitFactors bD ω hD
        (fun i : {i // keep i} => (A.sides i.val : ℝ)) q den W
        (D.filtration.realification.polynomialOrbitCoordinates (fun _ => 1)
          ((P.withKeep keep hkeep).candidate z).orbit) := by
  intro z
  exact (P.candidate z).hasCommonRefilteredOrbitFactors_withKeep
    keep (hkeep z) bD ω hD q den W (hfactor z)

theorem adaptedRebase_withKeep_commonFactors
    (adapted : D.AdaptedModelData)
    (keep : LayerSamplerVariables G I n B → Prop)
    (hkeep : ∀ z : P.productive, (P.chart z).keep = keep)
    (q : ℝ) (den : ℕ) (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (hfactor : ∀ z : P.productive,
      D.filtration.HasCommonRefilteredOrbitFactors adapted.basis adapted.weight adapted.layers
        (fun i : (P.chart z).Variables => (A.sides i.val : ℝ)) q den W
        (D.filtration.realification.polynomialOrbitCoordinates (fun _ => 1)
          (P.candidate z).orbit)) :
    ∀ z : ((P.adaptedRebase adapted).withKeep keep hkeep).productive,
      adapted.model.filtration.HasCommonRefilteredOrbitFactors
        adapted.model.basis adapted.weight adapted.model_layers
        (fun i : {i // keep i} => (A.sides i.val : ℝ)) q den W
        (adapted.model.filtration.realification.polynomialOrbitCoordinates (fun _ => 1)
          (((P.adaptedRebase adapted).withKeep keep hkeep).candidate z).orbit) := by
  apply (P.adaptedRebase adapted).withKeep_commonFactors
    keep hkeep adapted.model.basis adapted.weight adapted.model_layers q den W
  exact hfactor

end AllocatedExternalCandidateProblem

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I E J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

attribute [local irreducible] weightedAdaptedRealChartHom realPolynomialSymbolHom

namespace AllocatedExternalLocalChart

variable {cost : ℝ} (C : AllocatedExternalLocalChart (E := E) A cost)
    (keep : LayerSamplerVariables G I n B → Prop)
    (hkeep : ∀ i, keep i → C.keep i)

def axisVariableEquiv : {i // keep i} ≃ {i : C.Variables // keep i.val} where
  toFun i := ⟨⟨i.val, hkeep i.val i.property⟩, i.property⟩
  invFun i := ⟨i.val.val, i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

include hkeep in

theorem hasCommonRefilteredOrbitFactors_axisPolynomial
    {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype ι] {s : ℕ}
    (F : NilpotentLieFiltration L s) (bD : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (bD '' {i | j ≤ ω i}))
    (fixed : {i : C.Variables // ¬keep i.val} → ℤ)
    (q : ℝ) (l : ℕ) (W : LieSubalgebra ℚ F.AssociatedGraded)
    (g : (F.realification.adaptedPolynomialFiltration (fun _ : C.Variables => 1)).Group)
    (h : F.HasCommonRefilteredOrbitFactors bD ω hF
      (fun i : C.Variables => (A.sides i.val : ℝ)) q l W g) :
    F.HasCommonRefilteredOrbitFactors bD ω hF
      (fun i : {i // keep i} => (A.sides i.val : ℝ)) q l W
      (F.weightedAdaptedRealChartHom (fun _ : C.Variables => 1)
        (fun _ : {i // keep i} => 1) (C.axisPolynomial keep fixed)
        (C.axisPolynomial_support keep fixed) g) := by
  let localKeep : C.Variables → Prop := fun i => keep i.val
  let β := frozenCoordinate localKeep (fun i => (fixed i : ℝ))
  let e := C.axisVariableEquiv keep hkeep
  let γ : {i : C.Variables // localKeep i} → MvPolynomial {i // keep i} ℝ :=
    fun i => MvPolynomial.X (e.symm i)
  have hβ := frozenCoordinate_support localKeep (fun i => (fixed i : ℝ))
  have hγ : ∀ i, γ i ∈ weightedSupportLE (fun _ : {i // keep i} => 1) 1 :=
    fun i => weightedSupportLE_X (fun _ : {i // keep i} => 1) (e.symm i)
  have hf := HasCommonRefilteredOrbitFactors.freeze F bD ω hF localKeep
    (fun i => (fixed i : ℝ)) (fun i : C.Variables => (A.sides i.val : ℝ)) q l W g h
  have hr := HasCommonRefilteredOrbitFactors.reindex F bD ω hF e
    (fun i : {i : C.Variables // localKeep i} => (A.sides i.val.val : ℝ)) q l W
    (F.weightedAdaptedRealChartHom (fun _ : C.Variables => 1)
      (fun _ : {i : C.Variables // localKeep i} => 1) β hβ g) hf
  have hcomp : (fun i => MvPolynomial.aeval γ (β i)) = C.axisPolynomial keep fixed := by
    funext i
    by_cases hi : keep i.val <;>
      simp [β, γ, e, localKeep, frozenCoordinate, axisVariableEquiv, axisPolynomial, hi]
  have hcompose := F.weightedAdaptedRealChartHom_comp
    (fun _ : C.Variables => 1) (fun _ : {i : C.Variables // localKeep i} => 1)
    (fun _ : {i // keep i} => 1) β γ hβ hγ
    (weightedRealChart_comp_support _ _ _ β γ hβ hγ) g
  rw [← hcompose] at hr
  simpa only [hcomp, e, axisVariableEquiv, Equiv.coe_fn_mk] using hr

end AllocatedExternalLocalChart

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {r d t : ℕ}
    {D : RationalFilteredNilmanifold L r d} {Fmark : NilpotentLieFiltration M t}
    {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}

namespace AllocatedExternalLocalCandidate

variable {cost shortCost : ℝ} {C : AllocatedExternalLocalChart (E := E) A cost}
    (candidate : AllocatedExternalLocalCandidate C D Fmark φ marked)
    (keep : LayerSamplerVariables G I n B → Prop)
    (hkeep : ∀ i, keep i → C.keep i)
    (fixed : {i : C.Variables // ¬keep i.val} → ℤ)
    (hfixed : ∀ i, fixed i ∈ integerProgressionSupport
      (C.slice.start i.val : ℤ) C.step (C.slice.length i.val))

theorem hasCommonRefilteredOrbitFactors_freezeAxes
    {ι : Type*} [Fintype ι] (bD : Basis ι ℚ L) (ω : ι → ℕ)
    (hD : ∀ j, D.filtration.layer j = Submodule.span ℚ (bD '' {i | j ≤ ω i}))
    (q : ℝ) (l : ℕ) (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (h : D.filtration.HasCommonRefilteredOrbitFactors bD ω hD
      (fun i : C.Variables => (A.sides i.val : ℝ)) q l W
      (D.filtration.realification.polynomialOrbitCoordinates (fun _ => 1) candidate.orbit)) :
    D.filtration.HasCommonRefilteredOrbitFactors bD ω hD
      (fun i : {i // keep i} => (A.sides i.val : ℝ)) q l W
      (D.filtration.realification.polynomialOrbitCoordinates (fun _ => 1)
        (candidate.freezeAxes (shortCost := shortCost) keep hkeep fixed hfixed).orbit) := by
  change D.filtration.HasCommonRefilteredOrbitFactors bD ω hD _ q l W
    (D.filtration.realification.polynomialOrbitCoordinates (fun _ => 1)
      (D.filtration.polynomialOrbitRealChart (fun _ => 1) (fun _ => 1)
        (C.axisPolynomial keep fixed) (C.axisPolynomial_support keep fixed) candidate.orbit))
  rw [D.filtration.polynomialOrbitRealChart_polynomialCoordinates]
  exact C.hasCommonRefilteredOrbitFactors_axisPolynomial keep hkeep
    D.filtration bD ω hD fixed q l W _ h

end AllocatedExternalLocalCandidate

namespace AllocatedExternalCandidateProblem.AxisFreezing

variable {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}
    {cost massThreshold scoreThreshold : ℝ}
    {P : AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold}
    {keep : P.productive → LayerSamplerVariables G I n B → Prop}
    {shortCost : ℝ} (freezing : P.AxisFreezing keep shortCost)

theorem problem_nativeFactors
    {ι : Type*} [Fintype ι] (bD : Basis ι ℚ L) (ω : ι → ℕ)
    (hD : ∀ j, D.filtration.layer j = Submodule.span ℚ (bD '' {i | j ≤ ω i}))
    (q : ℝ) (l : ℕ) (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (z : P.productive)
    (h : D.filtration.HasCommonRefilteredOrbitFactors bD ω hD
      (fun i : (P.chart z).Variables => (A.sides i.val : ℝ)) q l W
      (D.filtration.realification.polynomialOrbitCoordinates (fun _ => 1)
        (P.candidate z).orbit)) :
    D.filtration.HasCommonRefilteredOrbitFactors bD ω hD
      (fun i : (freezing.problem.chart z).Variables => (A.sides i.val : ℝ)) q l W
      (D.filtration.realification.polynomialOrbitCoordinates (fun _ => 1)
        (freezing.problem.candidate z).orbit) :=
  (P.candidate z).hasCommonRefilteredOrbitFactors_freezeAxes (shortCost := shortCost)
    (keep z) (freezing.keep_subset z) (freezing.fixed z) (freezing.fixed_mem z)
    bD ω hD q l W h

theorem withKeep_nativeFactors
    (commonKeep : LayerSamplerVariables G I n B → Prop)
    (hkeep : ∀ z : freezing.problem.productive,
      (freezing.problem.chart z).keep = commonKeep)
    {ι : Type*} [Fintype ι] (bD : Basis ι ℚ L) (ω : ι → ℕ)
    (hD : ∀ j, D.filtration.layer j = Submodule.span ℚ (bD '' {i | j ≤ ω i}))
    (q : ℝ) (l : ℕ) (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (z : P.productive)
    (h : D.filtration.HasCommonRefilteredOrbitFactors bD ω hD
      (fun i : (P.chart z).Variables => (A.sides i.val : ℝ)) q l W
      (D.filtration.realification.polynomialOrbitCoordinates (fun _ => 1)
        (P.candidate z).orbit)) :
    D.filtration.HasCommonRefilteredOrbitFactors bD ω hD
      (fun i : {i // commonKeep i} => (A.sides i.val : ℝ)) q l W
      (D.filtration.realification.polynomialOrbitCoordinates (fun _ => 1)
        ((freezing.problem.withKeep commonKeep hkeep).candidate z).orbit) :=
  (freezing.problem.candidate z).hasCommonRefilteredOrbitFactors_withKeep
    commonKeep (hkeep z) bD ω hD q l W
    (freezing.problem_nativeFactors bD ω hD q l W z h)

end AllocatedExternalCandidateProblem.AxisFreezing

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AllocatedExternalCandidateFrozenStageDensity
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I E J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

namespace AllocatedExternalLocalChart

variable {cost : ℝ} (C : AllocatedExternalLocalChart (E := E) A cost)
    (keep : LayerSamplerVariables G I n B → Prop) (hkeep : C.keep = keep)

theorem withKeep_dense_of_dense {densityCost : ℝ}
    (hdense : IsDenseCommonStrideBox (fun i : C.Variables => A.sides i.val)
      densityCost C.slice.integerPoints) :
    IsDenseCommonStrideBox (fun i : {i // keep i} => A.sides i.val)
      densityCost (C.withKeep keep hkeep).slice.integerPoints := by
  cases hkeep
  exact hdense

end AllocatedExternalLocalChart

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {r d t : ℕ}
    {D : RationalFilteredNilmanifold L r d} {Fmark : NilpotentLieFiltration M t}
    {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalCandidateProblem.AxisFreezing

variable {cost massThreshold scoreThreshold : ℝ}
    {P : AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold}
    {keep : P.productive → LayerSamplerVariables G I n B → Prop}
    {shortCost : ℝ} (freezing : P.AxisFreezing keep shortCost)
    (commonKeep : LayerSamplerVariables G I n B → Prop)
    (hkeep : ∀ z : freezing.problem.productive, (freezing.problem.chart z).keep = commonKeep)

theorem withKeep_slice_dense (z : P.productive) :
    IsDenseCommonStrideBox (fun i : {i // commonKeep i} => A.sides i.val) cost
      (((freezing.problem.withKeep commonKeep hkeep).chart z).slice.integerPoints) :=
  (freezing.problem.chart z).withKeep_dense_of_dense commonKeep (hkeep z)
    (freezing.problem_slice_dense z)

end AllocatedExternalCandidateProblem.AxisFreezing
end Erdos3.VectorPolynomial

end

end OAI
end

