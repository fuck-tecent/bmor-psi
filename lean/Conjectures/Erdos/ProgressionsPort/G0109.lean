import Conjectures.Erdos.ProgressionsPort.G0103
import Conjectures.Erdos.ProgressionsPort.G0104
import Conjectures.Erdos.ProgressionsPort.G0105

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Lattices.AllocatedAffineLogEnvelope
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
  {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
  {α : Type*} [Fintype α] {O : Fin m → Type*} [∀ j, Fintype (O j)]

 theorem allocatedBlock_card_le_tuples (a : LayerSamplerAxis I n) :
    Fintype.card (B a) ≤ Fintype.card (PrincipalTupleIndex B (layerSamplerDegree I n)) := by
  apply Fintype.card_le_of_injective
    (fun b : B a => (⟨a, b, ⟨0, Nat.zero_lt_succ _⟩⟩ : PrincipalTupleIndex B (layerSamplerDegree I n)))
  intro b c hbc
  simpa using hbc

 theorem allocatedAffine_block_dimensions {D : ℝ}
    (hd : AllocatedComparisonDimensions (G := G) B α O D) :
    ∀ a, (Fintype.card (B a) : ℝ) ≤ D :=
  fun a => (Nat.cast_le.mpr (allocatedBlock_card_le_tuples B a)).trans hd.tuples

 theorem allocatedAffine_parameter_dimensions {D : ℝ}
    (hd : AllocatedComparisonDimensions (G := G) B α O D) :
    (Fintype.card (PolynomialParameter
      ((G × Option α) ⊕ (Σ a, SamplerCoefficientSlot G B (layerSamplerDegree I n) a))
      (JointBlockParameter B (layerSamplerDegree I n) α)) : ℝ) ≤
        D * (D + 1) + D * D + D + 1 := by
  have hslots : (∑ a : LayerSamplerAxis I n,
      (Fintype.card (SamplerCoefficientSlot G B (layerSamplerDegree I n) a) : ℝ)) ≤ D * D := by
    apply affineLog_sum_le _ hd.axes hd.nonneg
    intro a
    exact hd.coefficients a.1
  have hG := hd.kernel_variables
  have hα := hd.cube
  have hparam := hd.parameters
  have hD := hd.nonneg
  simp only [PolynomialParameter, Fintype.card_option, Fintype.card_sum, Fintype.card_sigma,
    Fintype.card_prod, Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_one]
  simp only [JointBlockParameter, BlockParameter, Fintype.card_sigma, Fintype.card_prod,
    Fintype.card_option, Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hparam
  gcongr

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators NNReal Classical

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
  {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
  {α : Type*} [Fintype α] [DecidableEq α]
  {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, Nonempty (O j)]

omit [DecidableEq α] [∀ j, Nonempty (O j)] in
 theorem allocatedAffine_log_costs_le_envelope [DecidableEq α] [∀ j, Nonempty (O j)]
    (A T : ℝ≥0) {D E F : ℝ}
    (hd : AllocatedComparisonDimensions (G := G) B α O D) (hE : 0 ≤ E) (hF : 0 ≤ F) :
    allocatedAffineRadiusLog (O := O) (α := α) B A T E F ≤
      2 * affineProfileInputEnvelope D (A : ℝ) (T : ℝ) E F + 2 ∧
    allocatedAffineToleranceLog (G := G) (O := O) (α := α) B A T E F ≤
      affineProfileToleranceEnvelope m D (D * (D + 1) + D * D + D + 1) (A : ℝ) (T : ℝ) E F := by
  have hB := allocatedAffine_block_dimensions B hd
  have hh (a : LayerSamplerAxis I n) : (layerSamplerDegree I n a : ℝ) ≤ D :=
    hd.layer_degree B a.1
  have hO (a : LayerSamplerAxis I n) : (Fintype.card (O a.1) : ℝ) ≤ D := hd.rows a.1
  constructor
  · apply (Finset.sup'_le_iff _ _).mpr
    intro partition _
    exact add_le_add (mul_le_mul_of_nonneg_left
      (partitionedAffineInputLog_le_envelope (B := B) (O := fun a : LayerSamplerAxis I n => O a.1)
        (α := α) (layerSamplerDegree I n) partition A T hd.nonneg hd.axes hd.cube hB hO hh hE hF)
      (by norm_num)) le_rfl
  · apply (Finset.sup'_le_iff _ _).mpr
    intro partition _
    exact partitionedAffineToleranceLog_le_envelope (G := G) (Z := G × Option α)
      (B := B) (O := fun a : LayerSamplerAxis I n => O a.1) (α := α)
      (layerSamplerDegree I n) partition A T m hd.nonneg hd.axes hd.cube hB hO hh hE hF
      (allocatedAffine_parameter_dimensions B hd)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.InitialMaskedAffineComparison
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

section

variable {Ω ι σ J : Type*}

variable [Fintype J]

variable [Fintype Ω]

variable [Fintype ι]

variable [LinearOrder ι]

variable [Fintype σ]

variable {h g : (σ → ℤ) → ℂ}

variable {lo a : σ → ℤ}

variable {N : σ → ℕ}

variable {M : ℕ}

variable {q : ι → ℕ}

variable [∀ i, NeZero (q i)]

variable {j r b moment : ℕ}

variable {level inc δ η τ L T P : ℝ}

variable {K : Finset ι}

variable {base : ∀ i, σ → ZMod (q i)}

variable (p : FiniteProbabilityWeights Ω)

variable (F : Ω → ∀ i : {i // i ∉ K}, Option J × σ → ZMod (q i.val))

variable (sourceBase : ∀ i : {i // i ∉ K}, Option J × σ → ZMod (q i.val))

variable (siteBase : ∀ i : {i // i ∉ K}, σ → ZMod (q i.val))

variable {regK κ ε ξ shell modLog : ℝ}

variable {w rem : Ω → ℝ}

variable {cs : List (ProductCylinder (fun i : {i // i ∉ K} => Option J × σ → ZMod (q i.val)))}

variable (hchain : CylinderRemovalChain (primeCoordinateReference (σ := Option J × σ) (fun i : {i // i ∉ K} => q i.val)) sourceBase p F regK τ j r w rem cs)

variable (hregK : 1 ≤ regK)

variable (hw : ∀ z, 0 ≤ w z ∧ w z ≤ 1)

variable (hrem : ∀ z, 0 ≤ rem z ∧ rem z ≤ 1)

variable (hmass : p.mean rem ≤ τ)

variable (hstable : ResiduePrimeCoordinateStable g lo N M a q (j + r) δ K base)

variable (hupper : PrimeRefinementUpperBound h g lo N M a q (j + r) level inc δ K base)

variable (hM : 0 < M)

variable (hpair : Pairwise (fun i k => (q i).Coprime (q k)))

variable (hcop : ∀ i ∉ K, M.Coprime (q i))

variable (u : ResiduePrimeCoordinateCell lo N M a q K base)

variable (hg : ∀ z ∈ translatedIntegerBox lo N, 0 ≤ (g z).re ∧ (g z).re ≤ 1)

variable (hh : ∀ z ∈ translatedIntegerBox lo N, 0 ≤ (h z).re ∧ (h z).re ≤ 1)

variable (hlevel : 0 < level)

variable (hτ : 0 < τ)

variable (hδ : δ ≤ τ / 8)

variable (hinc : inc ≤ level * τ / 8)

variable (hη0 : 0 ≤ η)

variable (hη : η < 1)

variable (hητ : η ≤ τ / 8)

variable (hηlevel : η ≤ level * τ / 8)

variable (hL : 0 ≤ L)

variable (hT : 0 ≤ T)

variable (hlower : Real.exp (-L) ≤ level)

variable (hτinv : τ⁻¹ ≤ Real.exp T)

variable (hlog : L + T + 2 ≤ P)

variable (hrP : ((j + r : ℕ) : ℝ) ≤ P)

variable (hmoment : 2 ≤ moment)

variable (heven : Even moment)

variable (hPq : P ≤ (moment : ℝ))

variable (hqP : (moment : ℝ) ≤ P + 2)

variable (hcount : (Fintype.card ι : ℝ) ≤ Real.exp P)

variable (hηsmall : η ≤ (1 / 2) * Real.exp (-((P + 3) ^ 3)))

variable (herror : ∀ S : Finset {i // i ∉ K}, S.card ≤ j + r →
      2 * (∑ k, ((∏ i ∈ S, q i.val : ℕ) : ℝ) /
        residueIndexLength (lo k) (lo k + N k) (M.lcm (∏ i ∈ K, q i)) ((u.val k).val)) ≤ η)

variable (hclose : ProductMarginalsClose (primeCoordinateReference (σ := σ) (fun i : {i // i ∉ K} => q i.val))
      (residuePrimeCoordinateDensity lo N (M.lcm (∏ i ∈ K, q i)) (fun k => (u.val k).val)
        (residuePrimeCoordinateCell_lcm_nonempty lo N M a q hpair K base u)
        (fun i : {i // i ∉ K} => q i.val) (fun _ => 1)) η
      (max ((j + r) * (moment + 1)) (2 * b + j)))

variable (hgram : 2 * η * ((lowDegreeCoordinateSets {i // i ∉ K} b).card : ℝ) ^ 2 *
      (4 : ℝ) ^ b * (1 + η) ^ 2 ≤ 1)

variable (hsourceclose : ProductMarginalsClose (primeCoordinateReference (σ := Option J × σ) (fun i : {i // i ∉ K} => q i.val)) (observedProductDensity (primeCoordinateReference (σ := Option J × σ) (fun i : {i // i ∉ K} => q i.val)) p F (fun _ => 1)) η
      (max ((j + r) * (moment + 1)) (2 * b + j)))

variable (hresGram : 2 * η * ((lowDegreeCoordinateSets {i // i ∉ K} b).card : ℝ) ^ 2 *
      (4 : ℝ) ^ b * (1 + η) ^ 2 ≤ τ)

variable (prime power : ι → ℕ)

variable (hprime : ∀ i, (prime i).Prime)

variable (hpower : ∀ i, q i = prime i ^ power i)

variable (hJ : 2 ≤ Fintype.card J)

variable (hlarge : ∀ i ∉ K, (prime i : ℝ)⁻¹ ≤ κ)

variable (hε : 0 ≤ ε)

variable (hξ : 0 < ξ)

variable (hξ1 : ξ ≤ 1)

variable (hslack : ξ * (2 + ε) ≤ ε)

variable (hκ0 : 0 ≤ κ)

variable (hκhalf : κ ≤ 1 / 2)

variable (hlow : κ * (8 * (1 + regK) * (P + 2)) ^ 2 * (16 * (P + 2)) ^ 2 ≤ ξ / 16)

variable (hrtail : CyclicCrootSisask.spectralIterations ξ (L + 2 * T + 4) ≤ r)

variable (hrb : j + r ≤ b)

variable (hshell : 0 < shell)

variable (hb : j + CyclicCrootSisask.spectralIterations shell ((j : ℝ) * (P + ((Fintype.card (Option J × σ) : ℝ) * modLog) + ((Fintype.card σ : ℝ) * modLog) + 2) + ε + L + 2 * T + 10) ≤ b)

variable (hlevel2 : level ≤ 2)

variable (hτ1 : τ ≤ 1)

variable (hmodLog : 0 ≤ modLog)

variable (hmoduli : ∀ i ∉ K, (q i : ℝ) ≤ Real.exp modLog)

include p F sourceBase siteBase hchain hregK hw hrem hmass hstable hupper hM hpair hcop u hg hh hlevel hτ hδ hinc hη0 hη hητ hηlevel hL hT hlower hτinv hlog hrP hmoment heven hPq hqP hcount hηsmall herror hclose hgram hsourceclose hresGram prime power hprime hpower hJ hlarge hε hξ hξ1 hslack hκ0 hκhalf hlow hrtail hrb hshell hb hlevel2 hτ1 hmodLog hmoduli

theorem stable_residue_affine_total :
    let density := fun f => residuePrimeCoordinateDensity lo N (M.lcm (∏ i ∈ K, q i))
      (fun k => (u.val k).val) (residuePrimeCoordinateCell_lcm_nonempty lo N M a q hpair K base u)
      (fun i : {i // i ∉ K} => q i.val) f
    let μ := primeCoordinateReference (σ := Option J × σ) (fun i : {i // i ∉ K} => q i.val)
    affineResidueTruncatedPairing (J := J) (σ := σ) (fun i : {i // i ∉ K} => q i.val)
      (lowDegreeCoordinateSets {i // i ∉ K} b) (observedProductDensity μ p F w)
      (fun z => density (fun x => (h x).re) z - (1 + ε) * level * density (fun x => (g x).re) z) ≤
      level * (1 + 2 * ε) * τ + shell / 16 + Real.sqrt (3 * τ) * (3 + (1 + ε) * level * 3) := by
  let μ := primeCoordinateReference (σ := Option J × σ) (fun i : {i // i ∉ K} => q i.val)
  have hμ : ∀ i x, 0 < (μ i).weight x := primeCoordinateReference_weight_pos _
  have hsourceAlphabet : ∀ i : {i // i ∉ K},
      (Fintype.card (Option J × σ → ZMod (q i.val)) : ℝ) ≤
        Real.exp ((Fintype.card (Option J × σ) : ℝ) * modLog) :=
    fun i => by
      simpa only [Fintype.card_fun, ZMod.card, Nat.cast_pow] using
        (residue_function_alphabet_card_le_exp (I := Option J × σ) (q := q i.val) (hmoduli i.val i.property))
  have hsiteAlphabet : ∀ i : {i // i ∉ K}, (Fintype.card (σ → ZMod (q i.val)) : ℝ) ≤
      Real.exp ((Fintype.card σ : ℝ) * modLog) :=
    fun i => by
      simpa only [Fintype.card_fun, ZMod.card, Nat.cast_pow] using
        (residue_function_alphabet_card_le_exp (I := σ) (q := q i.val) (hmoduli i.val i.property))
  have result := stable_residue_counted_kernel_total (Ω := Ω) (ι := ι) (σ := σ)
    (h := h) (g := g) (lo := lo) (a := a) (N := N) (M := M) (q := q)
    (j := j) (r := r) (b := b) (moment := moment) (level := level) (inc := inc)
    (δ := δ) (η := η) (τ := τ) (L := L) (T := T) (P := P) (K := K) (base := base)
    (X := fun i : {i // i ∉ K} => Option J × σ → ZMod (q i.val))
    (regK := regK) (κ := κ) (ε := ε) (ξ := ξ) (shell := shell)
    (sourceLog := (Fintype.card (Option J × σ) : ℝ) * modLog)
    (siteLog := (Fintype.card σ : ℝ) * modLog) (w := w) (rem := rem) (cs := cs)
    μ p F sourceBase siteBase hchain hμ hregK hw hrem hmass
    hstable hupper hM hpair hcop u hg hh hlevel hτ hδ hinc hη0 hη hητ hηlevel hL hT hlower hτinv
    hlog hrP hmoment heven hPq hqP hcount hηsmall herror hclose hgram hsourceclose hresGram
    (fun i => affineSampleKernel (J := J) (I := σ) (q := q i.val)) (fun _ => κ ^ 2)
    (fun _ => sq_nonneg _) (fun i f hf => affineSampleKernel_centered_sq_of_inverse_le
      (hprime i.val) (hpower i.val) hJ hκ0 (hlarge i.val i.property) f hf)
    (fun i f => affineSampleKernel_preserves_mean (J := J) (I := σ) (q := q i.val) f)
    hε hξ hξ1 hslack hκ0 hκhalf (fun _ => le_rfl) hlow hrtail hrb hshell hb hlevel2 hτ1
    (by positivity) (by positivity) hsourceAlphabet hsiteAlphabet
  exact result

end

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

noncomputable def affineComparisonDegree (sourceDim siteDim : ℕ) (ε L T C shell modLog : ℝ) : ℕ :=
  let j := affineRemovalDepth T
  let r := affineComparisonTail ε L T
  let P := affineComparisonScale ε L T C
  affineFinalDegree j r shell
    ((j : ℝ) * (P + (sourceDim : ℝ) * modLog + (siteDim : ℝ) * modLog + 2) + ε + L + 2 * T + 10)

section

variable {Ω ι σ J : Type*} [Fintype J] [Fintype Ω] [Fintype ι] [LinearOrder ι] [Fintype σ]
variable {h g : (σ → ℤ) → ℂ} {lo a : σ → ℤ} {N : σ → ℕ} {M : ℕ} {q : ι → ℕ}
variable [∀ i, NeZero (q i)]
variable {ε L T C shell modLog level : ℝ} {K : Finset ι} {base : ∀ i, σ → ZMod (q i)}

variable (p : FiniteProbabilityWeights Ω)

variable (F : Ω → ∀ i : {i // i ∉ K}, Option J × σ → ZMod (q i.val))

variable (sourceBase : ∀ i : {i // i ∉ K}, Option J × σ → ZMod (q i.val))

variable (siteBase : ∀ i : {i // i ∉ K}, σ → ZMod (q i.val))

variable {w rem : Ω → ℝ}

variable {cs : List (ProductCylinder (fun i : {i // i ∉ K} => Option J × σ → ZMod (q i.val)))}

variable (hchain : CylinderRemovalChain (primeCoordinateReference (σ := Option J × σ) (fun i : {i // i ∉ K} => q i.val)) sourceBase p F (2 : ℝ) (Real.exp (-T)) (affineRemovalDepth T) (affineComparisonTail ε L T) w rem cs)

variable (hw : ∀ z, 0 ≤ w z ∧ w z ≤ 1)

variable (hrem : ∀ z, 0 ≤ rem z ∧ rem z ≤ 1)

variable (hmass : p.mean rem ≤ (Real.exp (-T)))

variable (hstable : ResiduePrimeCoordinateStable g lo N M a q ((affineRemovalDepth T) + (affineComparisonTail ε L T)) (affineStabilityTolerance T) K base)

variable (hupper : PrimeRefinementUpperBound h g lo N M a q ((affineRemovalDepth T) + (affineComparisonTail ε L T)) level (affineIncrementTolerance L T) (affineStabilityTolerance T) K base)

variable (hM : 0 < M)

variable (hpair : Pairwise (fun i k => (q i).Coprime (q k)))

variable (hcop : ∀ i ∉ K, M.Coprime (q i))

variable (u : ResiduePrimeCoordinateCell lo N M a q K base)

variable (hg : ∀ z ∈ translatedIntegerBox lo N, 0 ≤ (g z).re ∧ (g z).re ≤ 1)

variable (hh : ∀ z ∈ translatedIntegerBox lo N, 0 ≤ (h z).re ∧ (h z).re ≤ 1)

variable (hL : 0 ≤ L)

variable (hT : 0 ≤ T)

variable (hlower : Real.exp (-L) ≤ level)

variable (hsourceclose : ProductMarginalsClose (primeCoordinateReference (σ := Option J × σ) (fun i : {i // i ∉ K} => q i.val)) (observedProductDensity (primeCoordinateReference (σ := Option J × σ) (fun i : {i // i ∉ K} => q i.val)) p F (fun _ => 1)) (affineComparisonAccuracy (affineComparisonDegree (Fintype.card (Option J × σ)) (Fintype.card σ) ε L T C shell modLog) (affineComparisonScale ε L T C) L T)
      (max (((affineRemovalDepth T) + (affineComparisonTail ε L T)) * ((affineComparisonMoment (affineComparisonScale ε L T C)) + 1)) (2 * (affineComparisonDegree (Fintype.card (Option J × σ)) (Fintype.card σ) ε L T C shell modLog) + (affineRemovalDepth T))))

variable (prime power : ι → ℕ)

variable (hprime : ∀ i, (prime i).Prime)

variable (hpower : ∀ i, q i = prime i ^ power i)

variable (hJ : 2 ≤ Fintype.card J)

variable (hshell : 0 < shell)

variable (hlevel2 : level ≤ 2)

variable (hmodLog : 0 ≤ modLog)

variable (hmoduli : ∀ i ∉ K, (q i : ℝ) ≤ Real.exp modLog)

variable (hε : 0 < ε)
variable (hC : 0 ≤ C)
variable (hcount : (Fintype.card ι : ℝ) ≤ Real.exp C)
variable (hmandatory : affineMandatoryPrimes prime (ε / (2 + ε)) (affineComparisonScale ε L T C) ⊆ K)
variable (dimLog : ℝ)
variable (hdim : (Fintype.card σ : ℝ) ≤ Real.exp dimLog)
variable (hlength : ∀ k, Real.exp (modLog * (max (((affineRemovalDepth T) + (affineComparisonTail ε L T)) * ((affineComparisonMoment (affineComparisonScale ε L T C)) + 1)) (2 * (affineComparisonDegree (Fintype.card (Option J × σ)) (Fintype.card σ) ε L T C shell modLog) + (affineRemovalDepth T)) : ℕ) +
    affineComparisonAccuracyLog (affineComparisonDegree (Fintype.card (Option J × σ)) (Fintype.card σ) ε L T C shell modLog) (affineComparisonScale ε L T C) L T + dimLog + 1) ≤
    (residueIndexLength (lo k) (lo k + N k) (M.lcm (∏ i ∈ K, q i)) ((u.val k).val) : ℝ))

include p F sourceBase siteBase hchain hw hrem hmass hstable hupper hM hpair hcop u hg hh hL hT hlower hsourceclose prime power hprime hpower hJ hshell hlevel2 hmodLog hmoduli hε hC hcount hmandatory dimLog hdim hlength

theorem chosen_stable_residue_affine_total :
    let density := fun f => residuePrimeCoordinateDensity lo N (M.lcm (∏ i ∈ K, q i))
      (fun k => (u.val k).val) (residuePrimeCoordinateCell_lcm_nonempty lo N M a q hpair K base u)
      (fun i : {i // i ∉ K} => q i.val) f
    let μ := primeCoordinateReference (σ := Option J × σ) (fun i : {i // i ∉ K} => q i.val)
    affineResidueTruncatedPairing (J := J) (σ := σ) (fun i : {i // i ∉ K} => q i.val)
      (lowDegreeCoordinateSets {i // i ∉ K} (affineComparisonDegree (Fintype.card (Option J × σ)) (Fintype.card σ) ε L T C shell modLog)) (observedProductDensity μ p F w)
      (fun z => density (fun x => (h x).re) z - (1 + ε) * level * density (fun x => (g x).re) z) ≤
      level * (1 + 2 * ε) * (Real.exp (-T)) + shell / 16 + Real.sqrt (3 * (Real.exp (-T))) * (3 + (1 + ε) * level * 3) := by
  have hscale := affineComparisonScale_bounds (ε := ε) hL hT hC
  have hlargeStep := affineMandatoryPrimes_outside_inverse (ι := ι) (ξ := (ε / (2 + ε))) (P := (affineComparisonScale ε L T C))
    prime hscale.1 K
  have hlarge := hlargeStep hmandatory
  have hmom := affineComparisonMoment_bounds hscale.1
  have hcnt : (Fintype.card ι : ℝ) ≤ Real.exp (affineComparisonScale ε L T C) := affineComparisonScale_count (ι := ι) (ε := ε) hL hT hC hcount
  have hcnt' : (Fintype.card {i // i ∉ K} : ℝ) ≤ Real.exp (affineComparisonScale ε L T C) :=
    (Nat.cast_le.mpr (Fintype.card_subtype_le _)).trans hcnt
  have htol := affineComparisonTolerance_bounds hT hlower
  have heta := affineComparisonAccuracy_bounds (affineComparisonDegree (Fintype.card (Option J × σ)) (Fintype.card σ) ε L T C shell modLog) hscale.1 hL hT hlower
  have hgram := affineComparisonAccuracy_gram (ι := {i // i ∉ K}) (affineComparisonDegree (Fintype.card (Option J × σ)) (Fintype.card σ) ε L T C shell modLog) hscale.1 hL hT hcnt'
  have hxi := retained_core_allowance_spec hε
  have hκ := affineComparisonContraction_bounds hxi.1 hscale.1
  have hdeg := affineFinalDegree_bounds (affineRemovalDepth T) (affineComparisonTail ε L T) shell
    (((affineRemovalDepth T) : ℝ) * ((affineComparisonScale ε L T C) + (Fintype.card (Option J × σ) : ℝ) * modLog +
      (Fintype.card σ : ℝ) * modLog + 2) + ε + L + 2 * T + 10)
  have hs0 := retained_residue_marginals_of_lengths (ι := ι) (σ := σ)
    lo N M a q hM hpair K base hcop u
  have hs1 := hs0 (max (((affineRemovalDepth T) + (affineComparisonTail ε L T)) * ((affineComparisonMoment (affineComparisonScale ε L T C)) + 1)) (2 * (affineComparisonDegree (Fintype.card (Option J × σ)) (Fintype.card σ) ε L T C shell modLog) + (affineRemovalDepth T))) modLog dimLog
    (affineComparisonAccuracyLog (affineComparisonDegree (Fintype.card (Option J × σ)) (Fintype.card σ) ε L T C shell modLog) (affineComparisonScale ε L T C) L T) (affineComparisonAccuracy (affineComparisonDegree (Fintype.card (Option J × σ)) (Fintype.card σ) ε L T C shell modLog) (affineComparisonScale ε L T C) L T)
  have hs2 := hs1 hmodLog heta.2.1.le
  have he : Real.exp (-affineComparisonAccuracyLog (affineComparisonDegree (Fintype.card (Option J × σ)) (Fintype.card σ) ε L T C shell modLog) (affineComparisonScale ε L T C) L T) ≤ (affineComparisonAccuracy (affineComparisonDegree (Fintype.card (Option J × σ)) (Fintype.card σ) ε L T C shell modLog) (affineComparisonScale ε L T C) L T) := by
    unfold affineComparisonAccuracy
    exact le_rfl
  have hs3 := hs2 he
  have hs4 := hs3 hmoduli hdim
  have hsite := hs4 hlength
  have hrank : (affineRemovalDepth T) + (affineComparisonTail ε L T) ≤ max (((affineRemovalDepth T) + (affineComparisonTail ε L T)) * ((affineComparisonMoment (affineComparisonScale ε L T C)) + 1)) (2 * (affineComparisonDegree (Fintype.card (Option J × σ)) (Fintype.card σ) ε L T C shell modLog) + (affineRemovalDepth T)) := by
    have hmul : (affineRemovalDepth T) + (affineComparisonTail ε L T) ≤ ((affineRemovalDepth T) + (affineComparisonTail ε L T)) * ((affineComparisonMoment (affineComparisonScale ε L T C)) + 1) := by
      calc
        (affineRemovalDepth T) + (affineComparisonTail ε L T) = ((affineRemovalDepth T) + (affineComparisonTail ε L T)) * 1 := (Nat.mul_one _).symm
        _ ≤ ((affineRemovalDepth T) + (affineComparisonTail ε L T)) * ((affineComparisonMoment (affineComparisonScale ε L T C)) + 1) := Nat.mul_le_mul_left _ (by omega)
    exact hmul.trans (le_max_left _ _)
  have hc0 := stable_residue_affine_total (Ω := Ω) (ι := ι) (σ := σ) (J := J)
    (h := h) (g := g) (lo := lo) (a := a) (N := N) (M := M) (q := q)
    (j := (affineRemovalDepth T)) (r := (affineComparisonTail ε L T)) (b := (affineComparisonDegree (Fintype.card (Option J × σ)) (Fintype.card σ) ε L T C shell modLog)) (moment := (affineComparisonMoment (affineComparisonScale ε L T C))) (level := level) (inc := (affineIncrementTolerance L T))
    (δ := (affineStabilityTolerance T)) (η := (affineComparisonAccuracy (affineComparisonDegree (Fintype.card (Option J × σ)) (Fintype.card σ) ε L T C shell modLog) (affineComparisonScale ε L T C) L T)) (τ := (Real.exp (-T))) (L := L) (T := T) (P := (affineComparisonScale ε L T C)) (K := K) (base := base)
    (regK := 2) (κ := (affineComparisonContraction (ε / (2 + ε)) (affineComparisonScale ε L T C))) (ε := ε) (ξ := (ε / (2 + ε))) (shell := shell) (modLog := modLog)
    (w := w) (rem := rem) (cs := cs)
    p F sourceBase siteBase hchain (by norm_num) hw hrem hmass hstable hupper hM hpair hcop u hg hh
  have hc1 := hc0 htol.2.2.2.1 htol.1 htol.2.2.2.2.2.1 htol.2.2.2.2.2.2.2
    heta.1.le heta.2.1 heta.2.2.1 heta.2.2.2.1 hL hT hlower htol.2.2.1
  have hc2 := hc1 hscale.2.1 hscale.2.2.1 hmom.1 hmom.2.1 hmom.2.2.1 hmom.2.2.2 hcnt heta.2.2.2.2
  have hc3 := hc2 (fun S hS => hsite.2 S (hS.trans hrank)) hsite.1 (hgram.trans htol.2.1) hsourceclose hgram
  have hc4a := hc3 prime power
  have hc4b := hc4a hprime hpower hJ
  have hc4 := hc4b hlarge
  have hc5 := hc4 hε.le hxi.1 hxi.2.1 hxi.2.2 hκ.1.le hκ.2.1 hκ.2.2
  have htail : CyclicCrootSisask.spectralIterations (ε / (2 + ε)) (L + 2 * T + 4) ≤ (affineComparisonTail ε L T) := by
    unfold affineComparisonTail
    exact le_rfl
  have hc6 := hc5 htail
    hdeg.1 hshell hdeg.2 hlevel2 htol.2.1 hmodLog hmoduli
  exact hc6

end

end Erdos3

end

section

namespace Erdos3

theorem affineComparisonAccuracyLog_mono_degree {b B : ℕ} {P L T : ℝ}
    (hb : b ≤ B) (hP : 0 ≤ P) :
    affineComparisonAccuracyLog b P L T ≤ affineComparisonAccuracyLog B P L T := by
  unfold affineComparisonAccuracyLog
  gcongr

theorem affineComparisonAccuracy_antitone_degree {b B : ℕ} {P L T : ℝ}
    (hb : b ≤ B) (hP : 0 ≤ P) :
    affineComparisonAccuracy B P L T ≤ affineComparisonAccuracy b P L T := by
  apply Real.exp_le_exp.mpr
  exact neg_le_neg (affineComparisonAccuracyLog_mono_degree hb hP)

noncomputable def affineComparisonRequiredOrder (b : ℕ) (ε L T C : ℝ) : ℕ :=
  max ((affineRemovalDepth T + affineComparisonTail ε L T) *
    (affineComparisonMoment (affineComparisonScale ε L T C) + 1))
    (2 * b + affineRemovalDepth T)

noncomputable def affineComparisonLengthLog (b : ℕ) (ε L T C modLog dimLog : ℝ) : ℝ :=
  modLog * (affineComparisonRequiredOrder b ε L T C : ℕ) +
    affineComparisonAccuracyLog b (affineComparisonScale ε L T C) L T + dimLog + 1

theorem affineComparisonRequiredOrder_mono {b B : ℕ} (hb : b ≤ B) (ε L T C : ℝ) :
    affineComparisonRequiredOrder b ε L T C ≤ affineComparisonRequiredOrder B ε L T C := by
  unfold affineComparisonRequiredOrder
  omega

theorem affineComparisonRequiredOrder_two_mul (b : ℕ) (ε L T C : ℝ) :
    2 * b ≤ affineComparisonRequiredOrder b ε L T C := by
  unfold affineComparisonRequiredOrder
  omega

theorem affineComparisonLengthLog_mono_degree {b B : ℕ} {ε L T C modLog dimLog : ℝ}
    (hb : b ≤ B) (hP : 0 ≤ affineComparisonScale ε L T C) (hmodLog : 0 ≤ modLog) :
    affineComparisonLengthLog b ε L T C modLog dimLog ≤
      affineComparisonLengthLog B ε L T C modLog dimLog := by
  unfold affineComparisonLengthLog
  have ho : (affineComparisonRequiredOrder b ε L T C : ℝ) ≤
      (affineComparisonRequiredOrder B ε L T C : ℝ) := by
    exact_mod_cast affineComparisonRequiredOrder_mono hb ε L T C
  have ha := affineComparisonAccuracyLog_mono_degree (L := L) (T := T) hb hP
  have hm := mul_le_mul_of_nonneg_left ho hmodLog
  linarith

theorem affineComparisonLengthLog_initial {ε L T C modLog dimLog : ℝ} (B : ℕ)
    (hL : 0 ≤ L) (hT : 0 ≤ T) (hmodLog : 0 ≤ modLog) :
    modLog * (2 * B : ℕ) + affineComparisonAccuracyLog B (affineComparisonScale ε L T C) 0 0 + dimLog + 1 ≤
      affineComparisonLengthLog B ε L T C modLog dimLog := by
  have ho : ((2 * B : ℕ) : ℝ) ≤ (affineComparisonRequiredOrder B ε L T C : ℝ) := by
    exact_mod_cast affineComparisonRequiredOrder_two_mul B ε L T C
  have ha : affineComparisonAccuracyLog B (affineComparisonScale ε L T C) 0 0 ≤
      affineComparisonAccuracyLog B (affineComparisonScale ε L T C) L T := by
    unfold affineComparisonAccuracyLog
    linarith
  have hm := mul_le_mul_of_nonneg_left ho hmodLog
  change _ ≤ _
  dsimp only [affineComparisonLengthLog]
  linarith

theorem affineGlobalCutoff_outside {A B n b : ℕ} (hn : n ≤ A) (hB : A + b ≤ B) :
    b ≤ B - n ∧ B - n ≤ B ∧ n ≤ B := by omega

theorem CyclicCrootSisask.spectralIterations_mono_budget {shell P Q : ℝ} (hPQ : P ≤ Q) :
    CyclicCrootSisask.spectralIterations shell P ≤ CyclicCrootSisask.spectralIterations shell Q := by
  unfold CyclicCrootSisask.spectralIterations
  apply Nat.add_le_add_right
  apply Nat.ceil_mono
  exact div_le_div_of_nonneg_right (by linarith) (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le

theorem affineGlobalCutoff_initial {n A B : ℕ} {V W shell : ℝ}
    (hn : n ≤ A) (hV : 0 ≤ V) (hW : 0 ≤ W)
    (hB : A + CyclicCrootSisask.spectralIterations shell ((A : ℝ) * (V + W + 1) + 4) ≤ B) :
    n + CyclicCrootSisask.spectralIterations shell ((n : ℝ) * (V + W + 1) + 4) ≤ B := by
  have hn' : (n : ℝ) ≤ A := by exact_mod_cast hn
  have hp : (n : ℝ) * (V + W + 1) + 4 ≤ (A : ℝ) * (V + W + 1) + 4 := by gcongr
  have hs := CyclicCrootSisask.spectralIterations_mono_budget (shell := shell) hp
  omega

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

section

variable {Ω ι σ J : Type*} [Fintype J] [Fintype Ω] [Fintype ι] [LinearOrder ι] [Fintype σ]
variable {h g : (σ → ℤ) → ℂ} {lo a : σ → ℤ} {N : σ → ℕ} {M : ℕ} {q : ι → ℕ}
variable [∀ i, NeZero (q i)]
variable {ε L T C shell modLog level : ℝ} {K : Finset ι} {base : ∀ i, σ → ZMod (q i)}

variable (p : FiniteProbabilityWeights Ω)

variable (F : Ω → ∀ i : {i // i ∉ K}, Option J × σ → ZMod (q i.val))

variable (sourceBase : ∀ i : {i // i ∉ K}, Option J × σ → ZMod (q i.val))

variable (siteBase : ∀ i : {i // i ∉ K}, σ → ZMod (q i.val))

variable {w : Ω → ℝ}

variable (hw : ∀ z, 0 ≤ w z ∧ w z ≤ 1)

variable (hstable : ResiduePrimeCoordinateStable g lo N M a q ((affineRemovalDepth T) + (affineComparisonTail ε L T)) (affineStabilityTolerance T) K base)

variable (hupper : PrimeRefinementUpperBound h g lo N M a q ((affineRemovalDepth T) + (affineComparisonTail ε L T)) level (affineIncrementTolerance L T) (affineStabilityTolerance T) K base)

variable (hM : 0 < M)

variable (hpair : Pairwise (fun i k => (q i).Coprime (q k)))

variable (hcop : ∀ i ∉ K, M.Coprime (q i))

variable (u : ResiduePrimeCoordinateCell lo N M a q K base)

variable (hg : ∀ z ∈ translatedIntegerBox lo N, 0 ≤ (g z).re ∧ (g z).re ≤ 1)

variable (hh : ∀ z ∈ translatedIntegerBox lo N, 0 ≤ (h z).re ∧ (h z).re ≤ 1)

variable (hL : 0 ≤ L)

variable (hT : 0 ≤ T)

variable (hlower : Real.exp (-L) ≤ level)

variable (hsourceclose : ProductMarginalsClose (primeCoordinateReference (σ := Option J × σ) (fun i : {i // i ∉ K} => q i.val)) (observedProductDensity (primeCoordinateReference (σ := Option J × σ) (fun i : {i // i ∉ K} => q i.val)) p F (fun _ => 1)) (affineComparisonAccuracy (affineComparisonDegree (Fintype.card (Option J × σ)) (Fintype.card σ) ε L T C shell modLog) (affineComparisonScale ε L T C) L T)
      (max (((affineRemovalDepth T) + (affineComparisonTail ε L T)) * ((affineComparisonMoment (affineComparisonScale ε L T C)) + 1)) (2 * (affineComparisonDegree (Fintype.card (Option J × σ)) (Fintype.card σ) ε L T C shell modLog) + (affineRemovalDepth T))))

variable (prime power : ι → ℕ)

variable (hprime : ∀ i, (prime i).Prime)

variable (hpower : ∀ i, q i = prime i ^ power i)

variable (hJ : 2 ≤ Fintype.card J)

variable (hshell : 0 < shell)

variable (hlevel2 : level ≤ 2)

variable (hmodLog : 0 ≤ modLog)

variable (hmoduli : ∀ i ∉ K, (q i : ℝ) ≤ Real.exp modLog)

variable (hε : 0 < ε)
variable (hC : 0 ≤ C)
variable (hcount : (Fintype.card ι : ℝ) ≤ Real.exp C)
variable (hmandatory : affineMandatoryPrimes prime (ε / (2 + ε)) (affineComparisonScale ε L T C) ⊆ K)
variable (dimLog : ℝ)
variable (hdim : (Fintype.card σ : ℝ) ≤ Real.exp dimLog)
variable (hlength : ∀ k, Real.exp (modLog * (max (((affineRemovalDepth T) + (affineComparisonTail ε L T)) * ((affineComparisonMoment (affineComparisonScale ε L T C)) + 1)) (2 * (affineComparisonDegree (Fintype.card (Option J × σ)) (Fintype.card σ) ε L T C shell modLog) + (affineRemovalDepth T)) : ℕ) +
    affineComparisonAccuracyLog (affineComparisonDegree (Fintype.card (Option J × σ)) (Fintype.card σ) ε L T C shell modLog) (affineComparisonScale ε L T C) L T + dimLog + 1) ≤
    (residueIndexLength (lo k) (lo k + N k) (M.lcm (∏ i ∈ K, q i)) ((u.val k).val) : ℝ))

include p F sourceBase siteBase hw hstable hupper hM hpair hcop u hg hh hL hT hlower hsourceclose prime power hprime hpower hJ hshell hlevel2 hmodLog hmoduli hε hC hcount hmandatory dimLog hdim hlength

theorem chosen_stable_affine_from_source_marginals :
    let density := fun f => residuePrimeCoordinateDensity lo N (M.lcm (∏ i ∈ K, q i))
      (fun k => (u.val k).val) (residuePrimeCoordinateCell_lcm_nonempty lo N M a q hpair K base u)
      (fun i : {i // i ∉ K} => q i.val) f
    let μ := primeCoordinateReference (σ := Option J × σ) (fun i : {i // i ∉ K} => q i.val)
    affineResidueTruncatedPairing (J := J) (σ := σ) (fun i : {i // i ∉ K} => q i.val)
      (lowDegreeCoordinateSets {i // i ∉ K} (affineComparisonDegree (Fintype.card (Option J × σ)) (Fintype.card σ) ε L T C shell modLog)) (observedProductDensity μ p F w)
      (fun z => density (fun x => (h x).re) z - (1 + ε) * level * density (fun x => (g x).re) z) ≤
      level * (1 + 2 * ε) * (Real.exp (-T)) + shell / 16 + Real.sqrt (3 * (Real.exp (-T))) * (3 + (1 + ε) * level * 3) := by
  let j := affineRemovalDepth T
  let r := affineComparisonTail ε L T
  let P := affineComparisonScale ε L T C
  let b := affineComparisonDegree (Fintype.card (Option J × σ)) (Fintype.card σ) ε L T C shell modLog
  let η := affineComparisonAccuracy b P L T
  let μ := primeCoordinateReference (σ := Option J × σ) (fun i : {i // i ∉ K} => q i.val)
  have hscale := affineComparisonScale_bounds (ε := ε) hL hT hC
  have heta := affineComparisonAccuracy_bounds b hscale.1 hL hT hlower
  have hrank : j + r ≤ max ((j + r) * (affineComparisonMoment P + 1)) (2 * b + j) := by
    have hm : j + r ≤ (j + r) * (affineComparisonMoment P + 1) := by
      calc
        j + r = (j + r) * 1 := (Nat.mul_one _).symm
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    exact hm.trans (le_max_left _ _)
  obtain ⟨rem, cs, hchain, _, hmass, hrem⟩ :=
    exists_finite_cylinder_removal μ (primeCoordinateReference_weight_pos _)
      sourceBase p F 2 (Real.exp (-T)) η j r (by norm_num) (Real.exp_pos _).le heta.2.1.le
      (affineRemovalDepth_cutoff T) (ProductMarginalsClose.mono μ hsourceclose hrank)
      w (fun z => (hw z).1) (fun z => (hw z).2)
  have hc := chosen_stable_residue_affine_total (Ω := Ω) (ι := ι) (σ := σ) (J := J)
    (h := h) (g := g) (lo := lo) (a := a) (N := N) (M := M) (q := q)
    (ε := ε) (L := L) (T := T) (C := C) (shell := shell) (modLog := modLog)
    (level := level) (K := K) (base := base) (w := w) (rem := rem) (cs := cs)
    p F sourceBase siteBase hchain hw hrem hmass hstable hupper hM hpair hcop u hg hh
  exact hc hL hT hlower hsourceclose prime power hprime hpower hJ hshell hlevel2
    hmodLog hmoduli hε hC hcount hmandatory dimLog hdim hlength

end

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem affineComparisonLengthLog_nonneg {ε L T C modLog dimLog : ℝ} (B : ℕ)
    (hL : 0 ≤ L) (hT : 0 ≤ T) (hC : 0 ≤ C) (hmodLog : 0 ≤ modLog) (hdim : 0 ≤ dimLog) :
    0 ≤ affineComparisonLengthLog B ε L T C modLog dimLog := by
  have hP := (affineComparisonScale_bounds (ε := ε) hL hT hC).1
  unfold affineComparisonLengthLog affineComparisonAccuracyLog
  positivity

theorem affineComparisonLengthLog_base_order {A B : ℕ} {ε L T C modLog dimLog : ℝ}
    (hAB : A ≤ B) (hmodLog : 0 ≤ modLog) :
    modLog * A + affineComparisonAccuracyLog B (affineComparisonScale ε L T C) L T + dimLog + 1 ≤
      affineComparisonLengthLog B ε L T C modLog dimLog := by
  have horder := affineComparisonRequiredOrder_two_mul B ε L T C
  have hnat : A ≤ affineComparisonRequiredOrder B ε L T C := by omega
  have hreal : (A : ℝ) ≤ (affineComparisonRequiredOrder B ε L T C : ℝ) := by exact_mod_cast hnat
  have hm := mul_le_mul_of_nonneg_left hreal hmodLog
  unfold affineComparisonLengthLog
  linarith

theorem residuePrime_retained_length_uniform {ι : Type*} [DecidableEq ι]
    (q : ι → ℕ) (hqpos : ∀ i, 0 < q i) (M : ℕ) (hM : 0 < M)
    (K : Finset ι) {A : ℕ} (hK : K.card ≤ A)
    {periodLog modLog targetLog : ℝ} (hmodLog : 0 ≤ modLog) (htarget : 0 ≤ targetLog)
    (hperiod : (M : ℝ) ≤ Real.exp periodLog) (hmoduli : ∀ i, (q i : ℝ) ≤ Real.exp modLog)
    (lo anchor : ℤ) (N : ℕ)
    (hside : Real.exp (periodLog + modLog * A + targetLog + 2) ≤ (N : ℝ)) :
    Real.exp targetLog ≤ (residueIndexLength lo (lo + N) (M.lcm (∏ i ∈ K, q i)) anchor : ℝ) := by
  have hm := residuePrimeModulus_le_exp q hqpos K M hM periodLog modLog (A : ℝ)
    hmodLog hperiod hmoduli (by exact_mod_cast hK)
  have hpos : 0 < M.lcm (∏ i ∈ K, q i) :=
    Nat.pos_of_ne_zero (Nat.lcm_ne_zero hM.ne' (Finset.prod_pos (fun i _ => hqpos i)).ne')
  exact residueIndexLength_large_of_exp lo anchor N _ _ targetLog hpos htarget hm hside

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

section

variable {ι σ J : Type*} [Fintype J] [Fintype ι] [LinearOrder ι] [Fintype σ]
variable {h g : (σ → ℤ) → ℂ} {lo a : σ → ℤ} {N : σ → ℕ} {M : ℕ} {q : ι → ℕ}
variable [∀ i, NeZero (q i)]
variable {ε L T C shell modLog level : ℝ} {K : Finset ι} {base : ∀ i, σ → ZMod (q i)}

variable (hstable : ResiduePrimeCoordinateStable g lo N M a q ((affineRemovalDepth T) + (affineComparisonTail ε L T)) (affineStabilityTolerance T) K base)

variable (hupper : PrimeRefinementUpperBound h g lo N M a q ((affineRemovalDepth T) + (affineComparisonTail ε L T)) level (affineIncrementTolerance L T) (affineStabilityTolerance T) K base)

variable (hM : 0 < M)

variable (hpair : Pairwise (fun i k => (q i).Coprime (q k)))

variable (hcop : ∀ i ∉ K, M.Coprime (q i))

variable (u : ResiduePrimeCoordinateCell lo N M a q K base)

variable (hg : ∀ z ∈ translatedIntegerBox lo N, 0 ≤ (g z).re ∧ (g z).re ≤ 1)

variable (hh : ∀ z ∈ translatedIntegerBox lo N, 0 ≤ (h z).re ∧ (h z).re ≤ 1)

variable (hL : 0 ≤ L)

variable (hT : 0 ≤ T)

variable (hlower : Real.exp (-L) ≤ level)

variable (prime power : ι → ℕ)

variable (hprime : ∀ i, (prime i).Prime)

variable (hpower : ∀ i, q i = prime i ^ power i)

variable (hJ : 2 ≤ Fintype.card J)

variable (hshell : 0 < shell)

variable (hlevel2 : level ≤ 2)

variable (hmodLog : 0 ≤ modLog)

variable (hmoduli : ∀ i ∉ K, (q i : ℝ) ≤ Real.exp modLog)

variable (hε : 0 < ε)
variable (hC : 0 ≤ C)
variable (hcount : (Fintype.card ι : ℝ) ≤ Real.exp C)
variable (hmandatory : affineMandatoryPrimes prime (ε / (2 + ε)) (affineComparisonScale ε L T C) ⊆ K)
variable (dimLog : ℝ)
variable (hdim : (Fintype.card σ : ℝ) ≤ Real.exp dimLog)
variable (hlength : ∀ k, Real.exp (modLog * (max (((affineRemovalDepth T) + (affineComparisonTail ε L T)) * ((affineComparisonMoment (affineComparisonScale ε L T C)) + 1)) (2 * (affineComparisonDegree (Fintype.card (Option J × σ)) (Fintype.card σ) ε L T C shell modLog) + (affineRemovalDepth T)) : ℕ) +
    affineComparisonAccuracyLog (affineComparisonDegree (Fintype.card (Option J × σ)) (Fintype.card σ) ε L T C shell modLog) (affineComparisonScale ε L T C) L T + dimLog + 1) ≤
    (residueIndexLength (lo k) (lo k + N k) (M.lcm (∏ i ∈ K, q i)) ((u.val k).val) : ℝ))

variable (sourceLo sourceA : Option J × σ → ℤ) (sourceN : Option J × σ → ℕ) (sourceM : ℕ)
variable (sourceNonempty : Nonempty (IntegerResidueBox sourceLo
  (fun k => sourceLo k + sourceN k) (fun _ => (sourceM : ℤ)) sourceA))
variable (w : (Option J × σ → ℤ) → ℝ)
variable (hw : ∀ z : IntegerResidueBox sourceLo (fun k => sourceLo k + sourceN k)
    (fun _ => (sourceM : ℤ)) sourceA,
  0 ≤ w (fun k => (z k).val) ∧ w (fun k => (z k).val) ≤ 1)
variable (hsourceM : 0 < sourceM)
variable (hsourceCop : ∀ i ∉ K, sourceM.Coprime (q i))
variable (sourceDimLog : ℝ)
variable (hsourceDim : (Fintype.card (Option J × σ) : ℝ) ≤ Real.exp sourceDimLog)
variable (hsourceLength : ∀ k, Real.exp (modLog *
    (max ((affineRemovalDepth T + affineComparisonTail ε L T) *
      (affineComparisonMoment (affineComparisonScale ε L T C) + 1))
      (2 * affineComparisonDegree (Fintype.card (Option J × σ)) (Fintype.card σ) ε L T C shell modLog + affineRemovalDepth T) : ℕ) +
    affineComparisonAccuracyLog
      (affineComparisonDegree (Fintype.card (Option J × σ)) (Fintype.card σ) ε L T C shell modLog)
      (affineComparisonScale ε L T C) L T + sourceDimLog + 1) ≤
    (residueIndexLength (sourceLo k) (sourceLo k + sourceN k) sourceM (sourceA k) : ℝ))

include hstable hupper hM hpair hcop u hg hh hL hT hlower prime power hprime hpower hJ hshell hlevel2 hmodLog hmoduli hε hC hcount hmandatory dimLog hdim hlength sourceLo sourceA sourceN sourceM sourceNonempty w hw hsourceM hsourceCop sourceDimLog hsourceDim hsourceLength

theorem residue_source_stable_affine_comparison :
    let density := fun f => residuePrimeCoordinateDensity lo N (M.lcm (∏ i ∈ K, q i))
      (fun k => (u.val k).val) (residuePrimeCoordinateCell_lcm_nonempty lo N M a q hpair K base u)
      (fun i : {i // i ∉ K} => q i.val) f
    affineResidueTruncatedPairing (J := J) (σ := σ) (fun i : {i // i ∉ K} => q i.val)
      (lowDegreeCoordinateSets {i // i ∉ K} (affineComparisonDegree (Fintype.card (Option J × σ)) (Fintype.card σ) ε L T C shell modLog)) (residuePrimeCoordinateDensity sourceLo sourceN sourceM sourceA sourceNonempty
        (fun i : {i // i ∉ K} => q i.val) w)
      (fun z => density (fun x => (h x).re) z - (1 + ε) * level * density (fun x => (g x).re) z) ≤
      level * (1 + 2 * ε) * (Real.exp (-T)) + shell / 16 + Real.sqrt (3 * (Real.exp (-T))) * (3 + (1 + ε) * level * 3) := by
  let P := affineComparisonScale ε L T C
  let b := affineComparisonDegree (Fintype.card (Option J × σ)) (Fintype.card σ) ε L T C shell modLog
  let η := affineComparisonAccuracy b P L T
  let R := max ((affineRemovalDepth T + affineComparisonTail ε L T) * (affineComparisonMoment P + 1))
    (2 * b + affineRemovalDepth T)
  let μ := primeCoordinateReference (σ := Option J × σ) (fun i : {i // i ∉ K} => q i.val)
  let p := @FiniteProbabilityWeights.uniform
    (IntegerResidueBox sourceLo (fun k => sourceLo k + sourceN k) (fun _ => (sourceM : ℤ)) sourceA) _ sourceNonempty
  let F := fun z : IntegerResidueBox sourceLo (fun k => sourceLo k + sourceN k)
      (fun _ => (sourceM : ℤ)) sourceA =>
    primeCoordinateObservation (fun i : {i // i ∉ K} => q i.val) (fun k => (z k).val)
  have hscale := affineComparisonScale_bounds (ε := ε) hL hT hC
  have heta := affineComparisonAccuracy_bounds b hscale.1 hL hT hlower
  have hpair' : Pairwise (fun i k : {i // i ∉ K} => (q i.val).Coprime (q k.val)) :=
    fun i k hik => hpair (fun heq => hik (Subtype.ext heq))
  have hsrc0 := residuePrimeDensity_close_of_lengths (ι := {i // i ∉ K}) (σ := Option J × σ)
    sourceLo sourceN sourceM sourceA sourceNonempty (fun i : {i // i ∉ K} => q i.val)
    hsourceM (fun i => hsourceCop i.val i.property) hpair'
    R modLog sourceDimLog (affineComparisonAccuracyLog b P L T) η
  have he : Real.exp (-affineComparisonAccuracyLog b P L T) ≤ η := by
    unfold η affineComparisonAccuracy
    exact le_rfl
  have hsrc1 := hsrc0 hmodLog heta.2.1.le he
  have hsrc := hsrc1 (fun i => hmoduli i.val i.property) hsourceDim hsourceLength
  change ProductMarginalsClose μ (observedProductDensity μ p F (fun _ => 1)) η R at hsrc
  have hc := chosen_stable_affine_from_source_marginals
    (Ω := IntegerResidueBox sourceLo (fun k => sourceLo k + sourceN k) (fun _ => (sourceM : ℤ)) sourceA)
    (ι := ι) (σ := σ) (J := J) (h := h) (g := g) (lo := lo) (a := a) (N := N) (M := M) (q := q)
    (ε := ε) (L := L) (T := T) (C := C) (shell := shell) (modLog := modLog)
    (level := level) (K := K) (base := base) (w := fun z => w (fun k => (z k).val))
    p F (fun _ _ => 0) (fun _ _ => 0) hw hstable hupper hM hpair hcop u hg hh hL hT hlower
  exact hc hsrc prime power hprime hpower hJ hshell hlevel2 hmodLog hmoduli hε hC
    hcount hmandatory dimLog hdim hlength

end

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem unconditioned_affine_cell_bounds {ι σ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (lo : σ → ℤ) (N : σ → ℕ) (a : σ → ℤ)
    (hne : Nonempty (IntegerResidueBox lo (fun k => lo k + N k) (fun _ => (1 : ℤ)) a))
    (q : ι → ℕ) [∀ i, NeZero (q i)] (hpair : Pairwise (fun i j => (q i).Coprime (q j)))
    {A B : ℕ} (hAB : A ≤ B) {ε L T C modLog dimLog : ℝ}
    (hL : 0 ≤ L) (hT : 0 ≤ T) (hC : 0 ≤ C) (hmodLog : 0 ≤ modLog) (hdimLog : 0 ≤ dimLog)
    (hmoduli : ∀ i, (q i : ℝ) ≤ Real.exp modLog)
    (hdim : (Fintype.card σ : ℝ) ≤ Real.exp dimLog)
    (hside : ∀ k, Real.exp (modLog * A + affineComparisonLengthLog B ε L T C modLog dimLog + 2) ≤ (N k : ℝ)) :
    ProductMarginalsClose (primeCoordinateReference (σ := σ) q)
      (residuePrimeCoordinateDensity lo N 1 a hne q (fun _ => 1))
      (affineComparisonAccuracy B (affineComparisonScale ε L T C) L T) A ∧
    (∀ (K : Finset ι), K.card ≤ A → ∀ base : ∀ i, σ → ZMod (q i),
      Nonempty (ResiduePrimeCoordinateCell lo N 1 a q K base)) ∧
    (∀ (K : Finset ι), K.card ≤ A → ∀ (base : ∀ i, σ → ZMod (q i))
      (u : ResiduePrimeCoordinateCell lo N 1 a q K base) (k : σ),
      Real.exp (affineComparisonLengthLog B ε L T C modLog dimLog) ≤
        (residueIndexLength (lo k) (lo k + N k) (Nat.lcm 1 (∏ i ∈ K, q i)) ((u.val k).val) : ℝ)) := by
  have hP := (affineComparisonScale_bounds (ε := ε) hL hT hC).1
  have heta := affineComparisonAccuracy_bounds (level := Real.exp (-L)) B hP hL hT le_rfl
  have hlog := affineComparisonLengthLog_nonneg (ε := ε) B hL hT hC hmodLog hdimLog
  have hret (K : Finset ι) (hK : K.card ≤ A) (anchor : ℤ) (k : σ) :
      Real.exp (affineComparisonLengthLog B ε L T C modLog dimLog) ≤
        (residueIndexLength (lo k) (lo k + N k) (Nat.lcm 1 (∏ i ∈ K, q i)) anchor : ℝ) := by
    apply residuePrime_retained_length_uniform q (fun i => Nat.pos_of_ne_zero (NeZero.ne (q i))) 1
      (by decide) K hK hmodLog hlog (periodLog := 0) (by simp) hmoduli
    simpa only [zero_add] using hside k
  have hbase (k : σ) :
      Real.exp (modLog * A + affineComparisonAccuracyLog B (affineComparisonScale ε L T C) L T + dimLog + 1) ≤
        (residueIndexLength (lo k) (lo k + N k) 1 (a k) : ℝ) := by
    apply (Real.exp_le_exp.mpr (affineComparisonLengthLog_base_order hAB hmodLog)).trans
    simpa using hret ∅ (by simp) (a k) k
  have hclose := residuePrimeDensity_close_of_lengths lo N 1 a hne q (by decide) (by simp) hpair
    A modLog dimLog (affineComparisonAccuracyLog B (affineComparisonScale ε L T C) L T)
    (affineComparisonAccuracy B (affineComparisonScale ε L T C) L T) hmodLog heta.2.1.le
    (by exact le_rfl) hmoduli hdim hbase
  refine ⟨hclose, ?_, ?_⟩
  · intro K hK base
    exact residuePrimeCoordinateCell_nonempty_of_marginals lo N 1 a hne q hclose heta.2.1 K hK base
  · intro K hK base u k
    exact hret K hK ((u.val k).val) k

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

section

variable {ι σ J : Type*} [Fintype J] [Fintype ι] [LinearOrder ι] [Fintype σ]
variable {h g : (σ → ℤ) → ℂ} {lo a : σ → ℤ} {N : σ → ℕ} {M : ℕ} {q : ι → ℕ}
variable [∀ i, NeZero (q i)]
variable {ε L T C shell modLog level : ℝ} {K : Finset ι} {base : ∀ i, σ → ZMod (q i)}

variable (hstable : ResiduePrimeCoordinateStable g lo N M a q ((affineRemovalDepth T) + (affineComparisonTail ε L T)) (affineStabilityTolerance T) K base)

variable (hupper : PrimeRefinementUpperBound h g lo N M a q ((affineRemovalDepth T) + (affineComparisonTail ε L T)) level (affineIncrementTolerance L T) (affineStabilityTolerance T) K base)

variable (hM : 0 < M)

variable (hpair : Pairwise (fun i k => (q i).Coprime (q k)))

variable (hcop : ∀ i ∉ K, M.Coprime (q i))

variable (u : ResiduePrimeCoordinateCell lo N M a q K base)

variable (hg : ∀ z ∈ translatedIntegerBox lo N, 0 ≤ (g z).re ∧ (g z).re ≤ 1)

variable (hh : ∀ z ∈ translatedIntegerBox lo N, 0 ≤ (h z).re ∧ (h z).re ≤ 1)

variable (hL : 0 ≤ L)

variable (hT : 0 ≤ T)

variable (hlower : Real.exp (-L) ≤ level)

variable (prime power : ι → ℕ)

variable (hprime : ∀ i, (prime i).Prime)

variable (hpower : ∀ i, q i = prime i ^ power i)

variable (hJ : 2 ≤ Fintype.card J)

variable (hshell : 0 < shell)

variable (hlevel2 : level ≤ 2)

variable (hmodLog : 0 ≤ modLog)

variable (hmoduli : ∀ i ∉ K, (q i : ℝ) ≤ Real.exp modLog)

variable (hε : 0 < ε)
variable (hC : 0 ≤ C)
variable (hcount : (Fintype.card ι : ℝ) ≤ Real.exp C)
variable (hmandatory : affineMandatoryPrimes prime (ε / (2 + ε)) (affineComparisonScale ε L T C) ⊆ K)
variable (dimLog : ℝ)
variable (hdim : (Fintype.card σ : ℝ) ≤ Real.exp dimLog)
variable (hlength : ∀ k, Real.exp (modLog * (max (((affineRemovalDepth T) + (affineComparisonTail ε L T)) * ((affineComparisonMoment (affineComparisonScale ε L T C)) + 1)) (2 * (affineComparisonDegree (Fintype.card (Option J × σ)) (Fintype.card σ) ε L T C shell modLog) + (affineRemovalDepth T)) : ℕ) +
    affineComparisonAccuracyLog (affineComparisonDegree (Fintype.card (Option J × σ)) (Fintype.card σ) ε L T C shell modLog) (affineComparisonScale ε L T C) L T + dimLog + 1) ≤
    (residueIndexLength (lo k) (lo k + N k) (M.lcm (∏ i ∈ K, q i)) ((u.val k).val) : ℝ))

variable (sourceLo sourceA : Option J × σ → ℤ) (sourceN : Option J × σ → ℕ) (sourceM : ℕ)
variable (sourceBase : ∀ i, Option J × σ → ZMod (q i))
variable (sourceCell : ResiduePrimeCoordinateCell sourceLo sourceN sourceM sourceA q K sourceBase)
variable (w : (Option J × σ → ℤ) → ℝ)
variable (hw : ∀ z : ResiduePrimeCoordinateCell sourceLo sourceN sourceM sourceA q K sourceBase,
  0 ≤ w (fun k => (z.val k).val) ∧ w (fun k => (z.val k).val) ≤ 1)
variable (hsourceM : 0 < sourceM)
variable (hsourceCop : ∀ i ∉ K, sourceM.Coprime (q i))
variable (sourceDimLog : ℝ)
variable (hsourceDim : (Fintype.card (Option J × σ) : ℝ) ≤ Real.exp sourceDimLog)
variable (hsourceLength : ∀ k, Real.exp (modLog *
    (max ((affineRemovalDepth T + affineComparisonTail ε L T) *
      (affineComparisonMoment (affineComparisonScale ε L T C) + 1))
      (2 * affineComparisonDegree (Fintype.card (Option J × σ)) (Fintype.card σ) ε L T C shell modLog + affineRemovalDepth T) : ℕ) +
    affineComparisonAccuracyLog
      (affineComparisonDegree (Fintype.card (Option J × σ)) (Fintype.card σ) ε L T C shell modLog)
      (affineComparisonScale ε L T C) L T + sourceDimLog + 1) ≤
    (residueIndexLength (sourceLo k) (sourceLo k + sourceN k) (sourceM.lcm (∏ i ∈ K, q i)) ((sourceCell.val k).val) : ℝ))

include hstable hupper hM hpair hcop u hg hh hL hT hlower prime power hprime hpower hJ hshell hlevel2 hmodLog hmoduli hε hC hcount hmandatory dimLog hdim hlength sourceLo sourceA sourceN sourceM sourceBase sourceCell w hw hsourceM hsourceCop sourceDimLog hsourceDim hsourceLength

theorem conditioned_source_stable_affine_comparison :
    let density := fun f => residueCellOutsideDensity lo N M a q K base u f
    affineResidueTruncatedPairing (J := J) (σ := σ) (fun i : {i // i ∉ K} => q i.val)
      (lowDegreeCoordinateSets {i // i ∉ K} (affineComparisonDegree (Fintype.card (Option J × σ)) (Fintype.card σ) ε L T C shell modLog)) (residueCellOutsideDensity sourceLo sourceN sourceM sourceA q K sourceBase sourceCell w)
      (fun z => density (fun x => (h x).re) z - (1 + ε) * level * density (fun x => (g x).re) z) ≤
      level * (1 + 2 * ε) * (Real.exp (-T)) + shell / 16 + Real.sqrt (3 * (Real.exp (-T))) * (3 + (1 + ε) * level * 3) := by
  let e := residuePrimeCoordinateCell_lcmEquiv sourceLo sourceN sourceM sourceA q hpair K sourceBase sourceCell
  have hQ : 0 < sourceM.lcm (∏ i ∈ K, q i) :=
    Nat.pos_of_ne_zero (Nat.lcm_ne_zero hsourceM.ne'
      (Finset.prod_pos (fun i _ => Nat.pos_of_ne_zero (NeZero.ne (q i)))).ne')
  have hQcop : ∀ i ∉ K, (sourceM.lcm (∏ k ∈ K, q k)).Coprime (q i) :=
    fun i hi => selectedCombined_coprime_outside q hpair sourceM K hsourceCop i hi
  have hw' (z : IntegerResidueBox sourceLo (fun k => sourceLo k + sourceN k)
      (fun _ => (sourceM.lcm (∏ i ∈ K, q i) : ℤ)) (fun k => (sourceCell.val k).val)) :
      0 ≤ w (fun k => (z k).val) ∧ w (fun k => (z k).val) ≤ 1 :=
    hw (e.symm z)
  have result := residue_source_stable_affine_comparison (ι := ι) (σ := σ) (J := J)
    (h := h) (g := g) (lo := lo) (a := a) (N := N) (M := M) (q := q)
    (ε := ε) (L := L) (T := T) (C := C) (shell := shell) (modLog := modLog)
    (level := level) (K := K) (base := base)
    (hstable := hstable) (hupper := hupper) (hM := hM) (hpair := hpair) (hcop := hcop)
    (u := u) (hg := hg) (hh := hh) (hL := hL) (hT := hT) (hlower := hlower)
    (prime := prime) (power := power) (hprime := hprime) (hpower := hpower) (hJ := hJ)
    (hshell := hshell) (hlevel2 := hlevel2) (hmodLog := hmodLog) (hmoduli := hmoduli)
    (hε := hε) (hC := hC) (hcount := hcount) (hmandatory := hmandatory)
    (dimLog := dimLog) (hdim := hdim) (hlength := hlength)
    (sourceLo := sourceLo) (sourceN := sourceN) (sourceM := sourceM.lcm (∏ i ∈ K, q i))
    (sourceA := fun k => (sourceCell.val k).val)
    (sourceNonempty := residuePrimeCoordinateCell_lcm_nonempty sourceLo sourceN sourceM sourceA q hpair K sourceBase sourceCell)
    (w := w) (hw := hw') (hsourceM := hQ) (hsourceCop := hQcop)
    (sourceDimLog := sourceDimLog) (hsourceDim := hsourceDim) (hsourceLength := hsourceLength)
  have hsrc := residueCellOutsideDensity_lcm sourceLo sourceN sourceM sourceA q hpair K sourceBase sourceCell w
  have hsiteH := residueCellOutsideDensity_lcm lo N M a q hpair K base u (fun x => (h x).re)
  have hsiteG := residueCellOutsideDensity_lcm lo N M a q hpair K base u (fun x => (g x).re)
  have htest := congrArg₂
    (fun f g : (∀ i : {i // i ∉ K}, σ → ZMod (q i.val)) → ℝ =>
      fun z => f z - (1 + ε) * level * g z) hsiteH hsiteG
  have heq := congrArg₂
    (affineResidueTruncatedPairing (J := J) (σ := σ) (fun i : {i // i ∉ K} => q i.val)
      (lowDegreeCoordinateSets {i // i ∉ K}
        (affineComparisonDegree (Fintype.card (Option J × σ)) (Fintype.card σ) ε L T C shell modLog)))
    hsrc htest
  exact heq.trans_le result

end

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

section

variable {ι σ J : Type*} [Fintype J] [Fintype ι] [LinearOrder ι] [Fintype σ]
variable {h g : (σ → ℤ) → ℂ} {lo a : σ → ℤ} {N : σ → ℕ} {M : ℕ} {q : ι → ℕ}
variable [∀ i, NeZero (q i)]
variable {ε L T C shell modLog level : ℝ} {K : Finset ι} {base : ∀ i, σ → ZMod (q i)}

variable (hstable : ResiduePrimeCoordinateStable g lo N M a q ((affineRemovalDepth T) + (affineComparisonTail ε L T)) (affineStabilityTolerance T) K base)

variable (hupper : PrimeRefinementUpperBound h g lo N M a q ((affineRemovalDepth T) + (affineComparisonTail ε L T)) level (affineIncrementTolerance L T) (affineStabilityTolerance T) K base)

variable (hM : 0 < M)

variable (u : ResiduePrimeCoordinateCell lo N M a q K base)

variable (hg : ∀ z ∈ translatedIntegerBox lo N, 0 ≤ (g z).re ∧ (g z).re ≤ 1)

variable (hh : ∀ z ∈ translatedIntegerBox lo N, 0 ≤ (h z).re ∧ (h z).re ≤ 1)

variable (hL : 0 ≤ L)

variable (hT : 0 ≤ T)

variable (hlower : Real.exp (-L) ≤ level)

variable (prime power : ι → ℕ)

variable (hprime : ∀ i, (prime i).Prime)

variable (hpower : ∀ i, q i = prime i ^ power i)

variable (hJ : 2 ≤ Fintype.card J)

variable (hshell : 0 < shell)

variable (hlevel2 : level ≤ 2)

variable (hmodLog : 0 ≤ modLog)

variable (hmoduli : ∀ i ∉ K, (q i : ℝ) ≤ Real.exp modLog)

variable (hε : 0 < ε)
variable (hC : 0 ≤ C)
variable (hcount : (Fintype.card ι : ℝ) ≤ Real.exp C)
variable (dimLog : ℝ)
variable (hdim : (Fintype.card σ : ℝ) ≤ Real.exp dimLog)
variable (hlength : ∀ k, Real.exp (modLog * (max (((affineRemovalDepth T) + (affineComparisonTail ε L T)) * ((affineComparisonMoment (affineComparisonScale ε L T C)) + 1)) (2 * (affineComparisonDegree (Fintype.card (Option J × σ)) (Fintype.card σ) ε L T C shell modLog) + (affineRemovalDepth T)) : ℕ) +
    affineComparisonAccuracyLog (affineComparisonDegree (Fintype.card (Option J × σ)) (Fintype.card σ) ε L T C shell modLog) (affineComparisonScale ε L T C) L T + dimLog + 1) ≤
    (residueIndexLength (lo k) (lo k + N k) (M.lcm (∏ i ∈ K, q i)) ((u.val k).val) : ℝ))

variable (sourceLo sourceA : Option J × σ → ℤ) (sourceN : Option J × σ → ℕ) (sourceM : ℕ)
variable (sourceBase : ∀ i, Option J × σ → ZMod (q i))
variable (sourceCell : ResiduePrimeCoordinateCell sourceLo sourceN sourceM sourceA q K sourceBase)
variable (w : (Option J × σ → ℤ) → ℝ)
variable (hw : ∀ z : ResiduePrimeCoordinateCell sourceLo sourceN sourceM sourceA q K sourceBase,
  0 ≤ w (fun k => (z.val k).val) ∧ w (fun k => (z.val k).val) ≤ 1)
variable (hsourceM : 0 < sourceM)
variable (sourceDimLog : ℝ)
variable (hsourceDim : (Fintype.card (Option J × σ) : ℝ) ≤ Real.exp sourceDimLog)
variable (hsourceLength : ∀ k, Real.exp (modLog *
    (max ((affineRemovalDepth T + affineComparisonTail ε L T) *
      (affineComparisonMoment (affineComparisonScale ε L T C) + 1))
      (2 * affineComparisonDegree (Fintype.card (Option J × σ)) (Fintype.card σ) ε L T C shell modLog + affineRemovalDepth T) : ℕ) +
    affineComparisonAccuracyLog
      (affineComparisonDegree (Fintype.card (Option J × σ)) (Fintype.card σ) ε L T C shell modLog)
      (affineComparisonScale ε L T C) L T + sourceDimLog + 1) ≤
    (residueIndexLength (sourceLo k) (sourceLo k + sourceN k) (sourceM.lcm (∏ i ∈ K, q i)) ((sourceCell.val k).val) : ℝ))

variable (hinj : Function.Injective prime)
variable (hmask : affineInitialPrimeMask prime (ε / (2 + ε)) (affineComparisonScale ε L T C) sourceM M ⊆ K)

include hstable hupper hM u hg hh hL hT hlower prime power hprime hpower hJ hshell hlevel2 hmodLog hmoduli hε hC hcount dimLog hdim hlength sourceLo sourceA sourceN sourceM sourceBase sourceCell w hw hsourceM sourceDimLog hsourceDim hsourceLength hinj hmask

theorem initial_masked_affine_comparison :
    let density := fun f => residueCellOutsideDensity lo N M a q K base u f
    affineResidueTruncatedPairing (J := J) (σ := σ) (fun i : {i // i ∉ K} => q i.val)
      (lowDegreeCoordinateSets {i // i ∉ K} (affineComparisonDegree (Fintype.card (Option J × σ)) (Fintype.card σ) ε L T C shell modLog)) (residueCellOutsideDensity sourceLo sourceN sourceM sourceA q K sourceBase sourceCell w)
      (fun z => density (fun x => (h x).re) z - (1 + ε) * level * density (fun x => (g x).re) z) ≤
      level * (1 + 2 * ε) * (Real.exp (-T)) + shell / 16 + Real.sqrt (3 * (Real.exp (-T))) * (3 + (1 + ε) * level * 3) := by
  have hpair : Pairwise (fun i k => (q i).Coprime (q k)) := by
    intro i k hik
    rw [hpower i, hpower k]
    exact selectedPrimePowers_pairwise_coprime prime power hprime hinj hik
  have hboth := affineInitialPrimeMask_outside_coprime (ι := ι) prime power hprime
    (ξ := ε / (2 + ε)) (P := affineComparisonScale ε L T C) (sourceM := sourceM) (siteM := M) K hmask
  have hcop : ∀ i ∉ K, M.Coprime (q i) := by
    intro i hi
    rw [hpower i]
    exact (hboth i hi).2
  have hsourceCop : ∀ i ∉ K, sourceM.Coprime (q i) := by
    intro i hi
    rw [hpower i]
    exact (hboth i hi).1
  have hmandatory :=
    (affineInitialPrimeMask_contains prime (ε / (2 + ε)) (affineComparisonScale ε L T C) sourceM M).1.trans hmask
  exact conditioned_source_stable_affine_comparison
    (ι := ι) (σ := σ) (J := J) (h := h)
    (g := g) (lo := lo) (a := a) (N := N)
    (M := M) (q := q) (ε := ε) (L := L)
    (T := T) (C := C) (shell := shell) (modLog := modLog)
    (level := level) (K := K) (base := base) (hstable := hstable)
    (hupper := hupper) (hM := hM) (hpair := hpair) (hcop := hcop)
    (u := u) (hg := hg) (hh := hh) (hL := hL)
    (hT := hT) (hlower := hlower) (prime := prime) (power := power)
    (hprime := hprime) (hpower := hpower) (hJ := hJ) (hshell := hshell)
    (hlevel2 := hlevel2) (hmodLog := hmodLog) (hmoduli := hmoduli) (hε := hε)
    (hC := hC) (hcount := hcount) (hmandatory := hmandatory) (dimLog := dimLog)
    (hdim := hdim) (hlength := hlength) (sourceLo := sourceLo) (sourceN := sourceN)
    (sourceM := sourceM) (sourceA := sourceA) (sourceBase := sourceBase) (sourceCell := sourceCell)
    (w := w) (hw := hw) (hsourceM := hsourceM) (hsourceCop := hsourceCop)
    (sourceDimLog := sourceDimLog) (hsourceDim := hsourceDim) (hsourceLength := hsourceLength)

end

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.GlobalAffineDegreeChoice
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def affineGlobalComparisonDegree (A sourceDim siteDim : ℕ)
    (ε L T C shell modLog countLog : ℝ) : ℕ :=
  A + max (affineComparisonDegree sourceDim siteDim ε L T C shell modLog)
    (CyclicCrootSisask.spectralIterations shell
      ((A : ℝ) * ((sourceDim : ℝ) * modLog + (siteDim : ℝ) * modLog + 1) + 4 + countLog))

theorem affineGlobalComparisonDegree_bounds (A sourceDim siteDim : ℕ)
    (ε L T C shell modLog countLog : ℝ) (hcountLog : 0 ≤ countLog) :
    A + affineComparisonDegree sourceDim siteDim ε L T C shell modLog ≤
        affineGlobalComparisonDegree A sourceDim siteDim ε L T C shell modLog countLog ∧
    A + CyclicCrootSisask.spectralIterations shell
        ((A : ℝ) * ((sourceDim : ℝ) * modLog + (siteDim : ℝ) * modLog + 1) + 4) ≤
        affineGlobalComparisonDegree A sourceDim siteDim ε L T C shell modLog countLog ∧
    A + CyclicCrootSisask.spectralIterations shell
        ((A : ℝ) * ((sourceDim : ℝ) * modLog + (siteDim : ℝ) * modLog + 1) + 4 + countLog) ≤
        affineGlobalComparisonDegree A sourceDim siteDim ε L T C shell modLog countLog := by
  have hm := CyclicCrootSisask.spectralIterations_mono_budget (shell := shell)
    (show (A : ℝ) * ((sourceDim : ℝ) * modLog + (siteDim : ℝ) * modLog + 1) + 4 ≤
      (A : ℝ) * ((sourceDim : ℝ) * modLog + (siteDim : ℝ) * modLog + 1) + 4 + countLog by linarith)
  unfold affineGlobalComparisonDegree
  omega

theorem affineGlobalComparisonDegree_le (A sourceDim siteDim : ℕ)
    {ε L T C shell modLog countLog : ℝ}
    (hshell : 0 < shell) (hshell1 : shell ≤ 1) (hmodLog : 0 ≤ modLog) (hcountLog : 0 ≤ countLog) :
    (affineGlobalComparisonDegree A sourceDim siteDim ε L T C shell modLog countLog : ℝ) ≤
      (A : ℝ) + (affineComparisonDegree sourceDim siteDim ε L T C shell modLog : ℝ) +
        CyclicCrootSisask.spectralIterationFactor shell *
          ((A : ℝ) * ((sourceDim : ℝ) * modLog + (siteDim : ℝ) * modLog + 1) + 5 + countLog) := by
  have hbudget := CyclicCrootSisask.spectralIterations_le hshell hshell1
    (show 0 ≤ (A : ℝ) * ((sourceDim : ℝ) * modLog + (siteDim : ℝ) * modLog + 1) + 4 + countLog by positivity)
  have hnat : affineGlobalComparisonDegree A sourceDim siteDim ε L T C shell modLog countLog ≤
      A + affineComparisonDegree sourceDim siteDim ε L T C shell modLog +
        CyclicCrootSisask.spectralIterations shell
          ((A : ℝ) * ((sourceDim : ℝ) * modLog + (siteDim : ℝ) * modLog + 1) + 4 + countLog) := by
    unfold affineGlobalComparisonDegree
    omega
  have hreal : (affineGlobalComparisonDegree A sourceDim siteDim ε L T C shell modLog countLog : ℝ) ≤
      (A : ℝ) + (affineComparisonDegree sourceDim siteDim ε L T C shell modLog : ℝ) +
        (CyclicCrootSisask.spectralIterations shell
          ((A : ℝ) * ((sourceDim : ℝ) * modLog + (siteDim : ℝ) * modLog + 1) + 4 + countLog) : ℝ) := by
    exact_mod_cast hnat
  have heq : (A : ℝ) * ((sourceDim : ℝ) * modLog + (siteDim : ℝ) * modLog + 1) + 4 + countLog + 1 =
      (A : ℝ) * ((sourceDim : ℝ) * modLog + (siteDim : ℝ) * modLog + 1) + 5 + countLog := by ring
  rw [heq] at hbudget
  linarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.PrimeFamilyCutoff
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def adaptiveAffineCountLog (A sourceDim siteDim : ℕ)
    (ε L T C modLog : ℝ) : ℝ :=
  (A : ℝ) * (affineComparisonScale ε L T C +
    (sourceDim : ℝ) * modLog + (siteDim : ℝ) * modLog + 1)

noncomputable def adaptiveAffineShell (A sourceDim siteDim : ℕ)
    (ε L T C totalShell modLog : ℝ) : ℝ :=
  totalShell * Real.exp (-adaptiveAffineCountLog A sourceDim siteDim ε L T C modLog)

noncomputable def adaptiveAffineCutoff (A sourceDim siteDim : ℕ)
    (ε L T C totalShell modLog : ℝ) : ℕ :=
  affineGlobalComparisonDegree A sourceDim siteDim ε L T C
    (adaptiveAffineShell A sourceDim siteDim ε L T C totalShell modLog) modLog 0

noncomputable def adaptiveAffineSideLog (A sourceDim siteDim : ℕ)
    (ε L T C totalShell modLog dimLog : ℝ) : ℝ :=
  modLog * A + affineComparisonLengthLog
    (adaptiveAffineCutoff A sourceDim siteDim ε L T C totalShell modLog)
    ε L T C modLog dimLog + 2

theorem adaptiveAffineCountLog_nonneg (A sourceDim siteDim : ℕ)
    {ε L T C modLog : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) (hC : 0 ≤ C) (hmodLog : 0 ≤ modLog) :
    0 ≤ adaptiveAffineCountLog A sourceDim siteDim ε L T C modLog := by
  have hP := (affineComparisonScale_bounds (ε := ε) hL hT hC).1
  unfold adaptiveAffineCountLog
  positivity

theorem adaptiveAffineShell_pos (A sourceDim siteDim : ℕ)
    (ε L T C modLog : ℝ) {totalShell : ℝ} (h : 0 < totalShell) :
    0 < adaptiveAffineShell A sourceDim siteDim ε L T C totalShell modLog :=
  mul_pos h (Real.exp_pos _)

theorem adaptiveAffineShell_allocation (A sourceDim siteDim : ℕ)
    (ε L T C totalShell modLog : ℝ) :
    Real.exp (adaptiveAffineCountLog A sourceDim siteDim ε L T C modLog) *
      adaptiveAffineShell A sourceDim siteDim ε L T C totalShell modLog = totalShell := by
  unfold adaptiveAffineShell
  rw [mul_left_comm, ← Real.exp_add]
  simp

theorem adaptiveAffineShell_le (A sourceDim siteDim : ℕ)
    {ε L T C totalShell modLog : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hmodLog : 0 ≤ modLog) (h : 0 ≤ totalShell) :
    adaptiveAffineShell A sourceDim siteDim ε L T C totalShell modLog ≤ totalShell := by
  have hexp := Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (adaptiveAffineCountLog_nonneg (ε := ε) A sourceDim siteDim hL hT hC hmodLog))
  exact (mul_le_mul_of_nonneg_left hexp h).trans_eq (mul_one totalShell)

theorem adaptiveAffineShell_log (A sourceDim siteDim : ℕ)
    (ε L T C modLog : ℝ) {totalShell : ℝ} (h : 0 < totalShell) :
    Real.log (adaptiveAffineShell A sourceDim siteDim ε L T C totalShell modLog) =
      Real.log totalShell - adaptiveAffineCountLog A sourceDim siteDim ε L T C modLog := by
  rw [adaptiveAffineShell, Real.log_mul h.ne' (Real.exp_pos _).ne', Real.log_exp]
  rfl

theorem adaptiveAffineCutoff_bounds (A sourceDim siteDim : ℕ)
    (ε L T C totalShell modLog : ℝ) :
    A + affineComparisonDegree sourceDim siteDim ε L T C
        (adaptiveAffineShell A sourceDim siteDim ε L T C totalShell modLog) modLog ≤
      adaptiveAffineCutoff A sourceDim siteDim ε L T C totalShell modLog ∧
    A + CyclicCrootSisask.spectralIterations
        (adaptiveAffineShell A sourceDim siteDim ε L T C totalShell modLog)
        ((A : ℝ) * ((sourceDim : ℝ) * modLog + (siteDim : ℝ) * modLog + 1) + 4) ≤
      adaptiveAffineCutoff A sourceDim siteDim ε L T C totalShell modLog := by
  have h := affineGlobalComparisonDegree_bounds A sourceDim siteDim ε L T C
    (adaptiveAffineShell A sourceDim siteDim ε L T C totalShell modLog) modLog 0 le_rfl
  exact ⟨h.1, h.2.1⟩

end Erdos3

end

section

namespace Erdos3

theorem boundedPrimeFamily_log_bounds (Q : ℕ) {P : ℝ} (hQ : (Q : ℝ) ≤ Real.exp P) :
    (Fintype.card (BoundedPrime Q) : ℝ) ≤ Real.exp P ∧
      ∀ p : BoundedPrime Q, (boundedPrimePower Q p : ℝ) ≤ Real.exp P := by
  exact ⟨(Nat.cast_le.mpr (boundedPrime_card_le Q)).trans hQ,
    fun p => (Nat.cast_le.mpr (boundedPrimePower_le Q p)).trans hQ⟩

theorem nat_le_two_pow_of_le_exp {Q b : ℕ} {P : ℝ}
    (hQ : (Q : ℝ) ≤ Real.exp P) (hPb : 2 * P ≤ (b : ℝ)) : Q ≤ 2 ^ b := by
  have hlog : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    exact h
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hP : P ≤ (b : ℝ) * Real.log 2 := by nlinarith
  have he : Real.exp P ≤ (2 : ℝ) ^ b := by
    calc
      _ ≤ Real.exp ((b : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hP
      _ = _ := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  exact_mod_cast hQ.trans he

theorem ceil_power_dominates_twice {p : ℝ} {E : ℕ} (hp : 2 ≤ p) (hE : 2 ≤ E) :
    2 * p ≤ (⌈(p + 2) ^ E⌉₊ : ℝ) := by
  have hpow : (p + 2) ^ 2 ≤ (p + 2) ^ E := pow_le_pow_right₀ (by linarith : 1 ≤ p + 2) hE
  have hbase : 2 * p ≤ (p + 2) ^ 2 := by nlinarith [sq_nonneg p]
  exact (hbase.trans hpow).trans (Nat.le_ceil _)

theorem adaptiveAffineCutoff_captures_moduli {Q E : ℕ} {p modLog : ℝ}
    (hp : 2 ≤ p) (hE : 2 ≤ E) (hmodLog : modLog ≤ p) (hQ : (Q : ℝ) ≤ Real.exp modLog)
    (sourceDim siteDim : ℕ) (ε L T C totalShell : ℝ) :
    Q ≤ 2 ^ adaptiveAffineCutoff ⌈(p + 2) ^ E⌉₊ sourceDim siteDim ε L T C totalShell modLog := by
  have h := (adaptiveAffineCutoff_bounds ⌈(p + 2) ^ E⌉₊ sourceDim siteDim ε L T C totalShell modLog).1
  have hA : ⌈(p + 2) ^ E⌉₊ ≤ adaptiveAffineCutoff ⌈(p + 2) ^ E⌉₊ sourceDim siteDim ε L T C totalShell modLog := by omega
  have hAreal : (⌈(p + 2) ^ E⌉₊ : ℝ) ≤
      (adaptiveAffineCutoff ⌈(p + 2) ^ E⌉₊ sourceDim siteDim ε L T C totalShell modLog : ℝ) := by exact_mod_cast hA
  apply nat_le_two_pow_of_le_exp hQ
  have hpow := ceil_power_dominates_twice hp hE
  linarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.AdaptiveShellLogBudget
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def affineCountLogBudget (P : ℝ) : ℝ :=
  P * (affinePrimitiveLogBudget P + 2 * P ^ 2 + 1)

noncomputable def affineShellLogBudget (P : ℝ) : ℝ := P + affineCountLogBudget P

theorem affineShellLogBudget_nonneg {P : ℝ} (hP : 0 ≤ P) :
    0 ≤ affineCountLogBudget P ∧ 0 ≤ affineShellLogBudget P := by
  have hH := affinePrimitiveLogBudget_nonneg hP
  have hc : 0 ≤ affineCountLogBudget P := by unfold affineCountLogBudget; positivity
  exact ⟨hc, add_nonneg hP hc⟩

theorem adaptiveAffineCountLog_le_budget (A sourceDim siteDim : ℕ)
    {epsilon L T C modLog P : ℝ} (hP : 0 ≤ P) (hmod0 : 0 ≤ modLog)
    (hA : (A : ℝ) ≤ P) (hsource : (sourceDim : ℝ) ≤ P) (hsite : (siteDim : ℝ) ≤ P)
    (hmod : modLog ≤ P) (hscale0 : 0 ≤ affineComparisonScale epsilon L T C)
    (hscale : affineComparisonScale epsilon L T C ≤ affinePrimitiveLogBudget P) :
    adaptiveAffineCountLog A sourceDim siteDim epsilon L T C modLog ≤ affineCountLogBudget P := by
  have hs := mul_le_mul hsource hmod hmod0 hP
  have ht := mul_le_mul hsite hmod hmod0 hP
  have hi : affineComparisonScale epsilon L T C + (sourceDim : ℝ) * modLog +
      (siteDim : ℝ) * modLog + 1 ≤ affinePrimitiveLogBudget P + 2 * P ^ 2 + 1 := by nlinarith
  unfold adaptiveAffineCountLog affineCountLogBudget
  exact mul_le_mul hA hi (by positivity) hP

theorem adaptiveAffineShell_inverse_le_budget (A sourceDim siteDim : ℕ)
    {epsilon L T C modLog totalShell P : ℝ}
    (htotal : 0 < totalShell) (htotalInv : totalShell⁻¹ ≤ Real.exp P)
    (hcount : adaptiveAffineCountLog A sourceDim siteDim epsilon L T C modLog ≤ affineCountLogBudget P) :
    (adaptiveAffineShell A sourceDim siteDim epsilon L T C totalShell modLog)⁻¹ ≤
      Real.exp (affineShellLogBudget P) := by
  simp only [adaptiveAffineShell, mul_inv_rev, ← Real.exp_neg, neg_neg]
  calc
    _ ≤ Real.exp (affineCountLogBudget P) * Real.exp P :=
      mul_le_mul (Real.exp_le_exp.mpr hcount) htotalInv (inv_nonneg.mpr htotal.le) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; unfold affineShellLogBudget; ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.InitialBudgetJointReplacement
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def replacementCutoffInputLog (m n d : ℕ) (P : ℝ) : ℝ :=
  6 * physicalReplacementInputLog m n P + P + 3 * d + 10

noncomputable def replacementCommonInputLog (m n d : ℕ) (P : ℝ) : ℝ :=
  4 * replacementCutoffInputLog m n d P + 2 * P + 10

theorem replacementCutoffInputLog_bounds (m n d : ℕ) {P : ℝ} (hP : 0 ≤ P) :
    0 ≤ replacementCutoffInputLog m n d P ∧
    P ≤ replacementCutoffInputLog m n d P ∧
    6 * physicalReplacementInputLog m n P + 6 ≤ replacementCutoffInputLog m n d P ∧
    3 * (d : ℝ) + 2 ≤ replacementCutoffInputLog m n d P ∧
    2 * (d : ℝ) ≤ replacementCutoffInputLog m n d P := by
  have hW := physicalReplacementInputLog_nonneg m n hP
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  unfold replacementCutoffInputLog
  constructor
  · positivity
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem replacementCommonInputLog_bounds (m n d : ℕ) {P : ℝ} (hP : 0 ≤ P) :
    0 ≤ replacementCommonInputLog m n d P ∧
    P ≤ replacementCommonInputLog m n d P ∧
    replacementCutoffInputLog m n d P ≤ replacementCommonInputLog m n d P ∧
    4 * replacementCutoffInputLog m n d P + 6 ≤ replacementCommonInputLog m n d P ∧
    3 * replacementCutoffInputLog m n d P + 6 ≤ replacementCommonInputLog m n d P ∧
    2 * P + 3 ≤ replacementCommonInputLog m n d P := by
  have hb := replacementCutoffInputLog_bounds m n d hP
  unfold replacementCommonInputLog
  constructor
  · linarith [hb.1]
  constructor
  · linarith [hb.1]
  constructor
  · linarith [hb.1]
  constructor
  · linarith
  constructor <;> linarith [hb.1]

theorem replacement_binary_power_le_exp (d : ℕ) : (2 : ℝ) ^ d ≤ Real.exp (2 * d) := by
  have h2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  apply (pow_le_pow_left₀ (by norm_num) h2 d).trans_eq
  rw [← Real.exp_nat_mul]
  congr 1
  ring

theorem replacement_ternary_power_le_exp (d : ℕ) : 2 * (3 : ℝ) ^ d ≤ Real.exp (3 * d + 2) := by
  have h2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have h3 : (3 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
  calc
    _ ≤ Real.exp 2 * (Real.exp 3) ^ d := by gcongr
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring

theorem replacementCutoffInputLog_power_bounds (m n d : ℕ) {P : ℝ} (hP : 0 ≤ P) :
    (2 : ℝ) ^ (d - 1) ≤ Real.exp (replacementCutoffInputLog m n d P) ∧
    2 * (3 : ℝ) ^ d ≤ Real.exp (replacementCutoffInputLog m n d P) := by
  have hb := replacementCutoffInputLog_bounds m n d hP
  constructor
  · apply (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.sub_le d 1)).trans
    exact (replacement_binary_power_le_exp d).trans (Real.exp_le_exp.mpr hb.2.2.2.2)
  · exact (replacement_ternary_power_le_exp d).trans (Real.exp_le_exp.mpr hb.2.2.2.1)

theorem parameter_min_of_log_scale {c P R L M : ℝ} (hc : 0 < c)
    (hcinv : c⁻¹ ≤ Real.exp P) (hL : Real.exp (R + P) ≤ L) (hrelative : c * L ≤ M) :
    Real.exp R ≤ M := by
  have hdiv : Real.exp R / c ≤ L := by
    calc
      _ = Real.exp R * c⁻¹ := div_eq_mul_inv _ _
      _ ≤ Real.exp R * Real.exp P := mul_le_mul_of_nonneg_left hcinv (Real.exp_nonneg _)
      _ = Real.exp (R + P) := (Real.exp_add _ _).symm
      _ ≤ L := hL
  have h := (div_le_iff₀ hc).mp hdiv
  exact h.trans (by simpa only [mul_comm] using hrelative)

end Erdos3

end

section

namespace Erdos3

theorem replacement_selected_parameter_bounds (m n d D : ℕ) {K A Cwidth c epsilon P : ℝ}
    (hP : 0 ≤ P) (hK0 : 0 ≤ K) (hA0 : 0 ≤ A) (hCwidth0 : 0 ≤ Cwidth)
    (hc0 : 0 < c) (heps0 : 0 < epsilon) (hD : 0 < D)
    (hDlog : (D : ℝ) ≤ Real.exp P) (hK : K ≤ Real.exp P) (hA : A ≤ Real.exp P)
    (hCwidth : Cwidth ≤ Real.exp P) (hc : c⁻¹ ≤ Real.exp P) (heps : epsilon⁻¹ ≤ Real.exp P) :
    let tol := weightedReplacementTolerance ((3 * K) ^ m) ((2 : ℝ) ^ (n + 1) * A ^ n) epsilon
    let Z := replacementCommonInputLog m n d P
    0 < tol ∧ tol⁻¹ ≤ Real.exp Z ∧
    0 < integerBoxRetainedGap d D c tol ∧ (integerBoxRetainedGap d D c tol)⁻¹ ≤ Real.exp Z ∧
    ((D * integerBoxGcdCutoff d Cwidth tol : ℕ) : ℝ) ≤ Real.exp Z ∧
    integerBoxPairScale d Cwidth tol ≤ Real.exp Z := by
  intro tol Z
  let T := replacementCutoffInputLog m n d P
  have hb := replacementCutoffInputLog_bounds m n d hP
  have hz := replacementCommonInputLog_bounds m n d hP
  have hpows := replacementCutoffInputLog_power_bounds m n d hP
  have ht : 0 < tol := weightedReplacementTolerance_pos (by positivity) heps0
  have hti : tol⁻¹ ≤ Real.exp T :=
    (physicalReplacementTolerance_inverse_le_exp m n hK0 hA0 heps0 hP hK hA heps).trans
      (Real.exp_le_exp.mpr hb.2.2.1)
  have hexp : Real.exp P ≤ Real.exp T := Real.exp_le_exp.mpr hb.2.1
  have hq := integerBoxGcdModulus_le_exp d D hCwidth0 ht hb.1 hpows.1
    (hDlog.trans hexp) (hCwidth.trans hexp) hti
  have hk := integerBoxRetainedGap_inverse_le_exp d D hD hc0 ht hb.1 hpows.2 (hc.trans hexp) hti
  have hs := integerBoxPairScale_le_exp d hCwidth0 ht hb.1 hpows.1 hpows.2 (hCwidth.trans hexp) hti
  refine ⟨ht, hti.trans (Real.exp_le_exp.mpr hz.2.2.1), ?_, ?_, ?_, ?_⟩
  · unfold integerBoxRetainedGap
    exact mul_pos (mul_pos (by exact_mod_cast hD) (integerBoxNearRatio_spec d ht).1) hc0
  · exact hk.trans (Real.exp_le_exp.mpr (by linarith [hz.2.2.2.2.1]))
  · exact hq.trans (Real.exp_le_exp.mpr hz.2.2.2.1)
  · exact hs.trans (Real.exp_le_exp.mpr hz.2.2.2.2.1)

theorem replacement_common_geometric_bounds {J : Type*} [Fintype J] [DecidableEq J]
    (m n : ℕ) (k : J) {C A P : ℝ} (hP : 0 ≤ P)
    (hn : (n : ℝ) ≤ Real.exp P) (hcard : (Fintype.card J : ℝ) ≤ Real.exp P)
    (hC : C ≤ Real.exp P) (hA : A ≤ Real.exp P)
    (hprofile : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P) :
    let Z := replacementCommonInputLog m n (Fintype.card J) P
    (n : ℝ) ≤ Real.exp Z ∧ (Fintype.card J : ℝ) ≤ Real.exp Z ∧
    C ≤ Real.exp Z ∧ A ≤ Real.exp Z ∧ (probabilityProfileLipschitz : ℝ) ≤ Real.exp Z ∧
    (smoothPairRowLipschitz k : ℝ) ≤ Real.exp Z ∧
    (2 : ℝ) ^ Fintype.card {j : J // j ≠ k} ≤ Real.exp Z := by
  intro Z
  have hz := replacementCommonInputLog_bounds m n (Fintype.card J) hP
  have ht := replacementCutoffInputLog_bounds m n (Fintype.card J) hP
  have hexp : Real.exp P ≤ Real.exp Z := Real.exp_le_exp.mpr hz.2.1
  refine ⟨hn.trans hexp, hcard.trans hexp, hC.trans hexp, hA.trans hexp, hprofile.trans hexp, ?_, ?_⟩
  · exact (smoothPairRowLipschitz_le_exp k hP hcard hprofile).trans (Real.exp_le_exp.mpr hz.2.2.2.2.2)
  · apply (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (Fintype.card_subtype_le (fun j : J => j ≠ k))).trans
    apply (replacement_binary_power_le_exp (Fintype.card J)).trans
    exact Real.exp_le_exp.mpr (ht.2.2.2.2.trans hz.2.2.1)

theorem selectedPhysicalReplacementThreshold_le_exp {J : Type*} [Fintype J] [DecidableEq J]
    (m n degree : ℕ) (k : J) (D : ℕ) {K A C Cwidth c epsilon P : ℝ}
    (hP : 0 ≤ P) (hK0 : 0 ≤ K) (hA0 : 0 ≤ A) (hC0 : 0 ≤ C) (hCwidth0 : 0 ≤ Cwidth)
    (hc0 : 0 < c) (heps0 : 0 < epsilon) (hD : 0 < D)
    (hn : (n : ℝ) ≤ Real.exp P) (hcard : (Fintype.card J : ℝ) ≤ Real.exp P)
    (hDlog : (D : ℝ) ≤ Real.exp P) (hK : K ≤ Real.exp P) (hA : A ≤ Real.exp P)
    (hC : C ≤ Real.exp P) (hCwidth : Cwidth ≤ Real.exp P)
    (hc : c⁻¹ ≤ Real.exp P) (heps : epsilon⁻¹ ≤ Real.exp P)
    (hprofile : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P) :
    let tol := weightedReplacementTolerance ((3 * K) ^ m) ((2 : ℝ) ^ (n + 1) * A ^ n) epsilon
    let Q := D * integerBoxGcdCutoff (Fintype.card J) Cwidth tol
    let κ := integerBoxRetainedGap (Fintype.card J) D c tol
    let Z := replacementCommonInputLog m n (Fintype.card J) P
    physicalReplacementScaleThreshold n k Q C κ A tol degree Z Z ≤
      Real.exp (2 * physicalReplacementThresholdLog n (Fintype.card {j : J // j ≠ k}) degree Z + 16) := by
  intro tol Q κ Z
  obtain ⟨ht, hti, hk, hki, hq, _⟩ := replacement_selected_parameter_bounds m n (Fintype.card J) D
    hP hK0 hA0 hCwidth0 hc0 heps0 hD hDlog hK hA hCwidth hc heps
  obtain ⟨hn', hcard', hC', hA', hprofile', hrow', hpow'⟩ :=
    replacement_common_geometric_bounds m n k hP hn hcard hC hA hprofile
  exact physicalReplacementScaleThreshold_le_exp n degree k Q
    (replacementCommonInputLog_bounds m n (Fintype.card J) hP).1 hC0 hk hA0 ht
    hn' hq hC' hki hA' hti hcard' hrow' hpow' hprofile'

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem initial_budget_weighted_physical_replacement {J I : Type*}
    [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
    (k0 : J) (D : ℕ) (anchor parLo parHi : J → ℤ) (hpar : ∀ j, parLo j < parHi j)
    (H : I → ℝ) {L C A epsilon K c Cwidth : ℝ}
    (hL : 1 ≤ L) (hC : 1 ≤ C) (hA : 0 ≤ A) (heps : 0 < epsilon)
    (hK : 0 ≤ K) (hc : 0 < c) (hCwidth : 0 ≤ Cwidth) (hD : 0 < D)
    (hleft : ∀ j, |((anchor j + (D : ℤ) * parLo j : ℤ) : ℝ) / L| ≤ C)
    (hright : ∀ j, |((anchor j + (D : ℤ) * parHi j : ℤ) : ℝ) / L| ≤ C)
    (origin : Option J × I → ℤ) (lo : I → ℤ) (N : I → ℕ)
    (degree exponent : ℕ) (hexponent : 2 ≤ exponent)
    (f : (I → ℤ) → ℝ) (hf : ∀ x ∈ translatedIntegerBox lo N, 0 ≤ f x ∧ f x ≤ 1)
    (P0 : ℝ) (hP0 : 0 ≤ P0)
    (hdim0 : (Fintype.card I : ℝ) ≤ Real.exp P0)
    (hparamLog : (Fintype.card J : ℝ) ≤ Real.exp P0)
    (hDlog : (D : ℝ) ≤ Real.exp P0) (hKlog : K ≤ Real.exp P0)
    (hAlog : A ≤ Real.exp P0) (hClog : C ≤ Real.exp P0)
    (hWidthlog : Cwidth ≤ Real.exp P0) (hcinv : c⁻¹ ≤ Real.exp P0)
    (hepsinv : epsilon⁻¹ ≤ Real.exp P0)
    (hprofile : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P0)
    (hupper : ∀ i, H i ≤ 2 * (N i : ℝ)) (hratio : ∀ i, (N i : ℝ) ≤ A * H i)
    (R : ℕ) (parMin : ℝ) (hparMin : 0 < parMin) (hparamDim : 2 ≤ Fintype.card J)
    (hparSide : ∀ j, parMin ≤ ((parHi j - parLo j : ℤ) : ℝ))
    (hparWidth : ∀ j, parHi j - parLo j ≤ (R : ℤ))
    (hwidthRatio : (R : ℝ) ≤ Cwidth * parMin) (hrelative : c * L ≤ parMin)
    (winLo winHi : Option J × I → ℤ) (hwin : ∀ i, winLo i < winHi i)
    (hwinScale : ∀ i, smoothPairCoefficientScale (H i.2) L i.1 ≤
      K * ((winHi i - winLo i : ℤ) : ℝ))
    (v : (Option J × I → ℤ) → ℝ) (hv : ∀ z, 0 ≤ v z ∧ v z ≤ 1) :
    let F := (3 * K) ^ Fintype.card (Option J × I)
    let E := (2 : ℝ) ^ (Fintype.card I + 1) * A ^ Fintype.card I
    let tol := weightedReplacementTolerance F E epsilon
    let B := integerBoxGcdCutoff (Fintype.card J) Cwidth tol
    let Q := D * B
    let κ := integerBoxRetainedGap (Fintype.card J) D c tol
    let Z := replacementCommonInputLog (Fintype.card (Option J × I)) (Fintype.card I) (Fintype.card J) P0
    ∀ (hLlog : Real.exp (Z + P0) ≤ L) (hdegree : 2 * Z ≤ (degree : ℝ))
      (hsizeExp : ∀ i, Real.exp (2 * physicalReplacementThresholdLog (Fintype.card I)
        (Fintype.card {j : J // j ≠ k0}) degree Z + 16) * L ^ exponent ≤ H i),
    let W := Fintype.piFinset (fun i => Finset.Ico (winLo i) (winHi i))
    ∀ (hW : ∀ z ∈ W, ∀ i, |(z i : ℝ) - (origin i : ℝ)| ≤ smoothPairCoefficientScale (H i.2) L i.1 / 2),
    let hsize := fun i => (mul_le_mul_of_nonneg_right
      (selectedPhysicalReplacementThreshold_le_exp (Fintype.card (Option J × I)) (Fintype.card I)
        degree k0 D hP0 hK hA (zero_le_one.trans hC) hCwidth hc heps hD hdim0 hparamLog
        hDlog hKlog hAlog hClog hWidthlog hcinv hepsinv hprofile)
      (pow_nonneg (zero_le_one.trans hL) exponent)).trans (hsizeExp i)
    let rho := physicalPairGridAccuracy (Fintype.card I) k0 C κ A tol
    let sc := fun i => physicalReplacementScaleThreshold_conditions (Fintype.card I) k0 Q C κ degree Z Z
      (zero_le_one.trans hC) hA (weightedReplacementTolerance_pos (by positivity) heps)
      hL hexponent (hsize i) (hupper i)
    let hlarge := fun i => (sc i).2.2.1
    let hwhole := fun i => (sc i).2.2.2.2.2.2
    let P := normalizedBoxPartitions N H rho hlarge hwhole
    let hpos := normalizedBoxPartitions_positive N H rho hlarge hwhole
    |𝔼 z ∈ W, v z * (𝔼 t : (∀ j, Finset.Ico (parLo j) (parHi j)),
      physicalBoxResidual lo N P hpos (boundedPrimePower Q) degree f
        (smoothAffineSample (fun j => anchor j + (D : ℤ) * (t j).val) z))| ≤ epsilon := by
  intro F E tol B Q κ Z hLlog hdegree hsizeExp W hW
  have hz := replacementCommonInputLog_bounds (Fintype.card (Option J × I)) (Fintype.card I)
    (Fintype.card J) hP0
  obtain ⟨_, _, _, _, hq, hs⟩ := replacement_selected_parameter_bounds
    (Fintype.card (Option J × I)) (Fintype.card I) (Fintype.card J) D
    hP0 hK hA hCwidth hc heps hD hDlog hKlog hAlog hWidthlog hcinv hepsinv
  have hparScale := hs.trans (parameter_min_of_log_scale hc hcinv hLlog hrelative)
  have hQdegree := nat_le_two_pow_of_le_exp hq hdegree
  have hdim : (Fintype.card I : ℝ) ≤ Real.exp Z :=
    hdim0.trans (Real.exp_le_exp.mpr hz.2.1)
  have hT := selectedPhysicalReplacementThreshold_le_exp (Fintype.card (Option J × I)) (Fintype.card I)
        degree k0 D hP0 hK hA (zero_le_one.trans hC) hCwidth hc heps hD hdim0 hparamLog
        hDlog hKlog hAlog hClog hWidthlog hcinv hepsinv hprofile
  have hsize (i : I) := (mul_le_mul_of_nonneg_right hT
    (pow_nonneg (zero_le_one.trans hL) exponent)).trans (hsizeExp i)
  exact small_weighted_physical_replacement k0 D anchor parLo parHi hpar H hL hC hA heps hK hc hCwidth hD
    hleft hright origin lo N degree exponent hexponent f hf Z Z hz.1 hdim hupper hratio R parMin hparMin
    hparamDim hparSide hparWidth hwidthRatio hrelative winLo winHi hwin hwinScale v hv
    hparScale hq hsize hQdegree hW

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem initial_budget_joint_physical_replacement {J I : Type*}
    [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
    (k0 : J) (D : ℕ) (anchor parLo parHi : J → ℤ) (hpar : ∀ j, parLo j < parHi j)
    (H : I → ℝ) {L C A epsilon K c Cwidth : ℝ}
    (hL : 1 ≤ L) (hC : 1 ≤ C) (hA : 0 ≤ A) (heps : 0 < epsilon)
    (hK : 0 ≤ K) (hc : 0 < c) (hCwidth : 0 ≤ Cwidth) (hD : 0 < D)
    (hleft : ∀ j, |((anchor j + (D : ℤ) * parLo j : ℤ) : ℝ) / L| ≤ C)
    (hright : ∀ j, |((anchor j + (D : ℤ) * parHi j : ℤ) : ℝ) / L| ≤ C)
    (origin : Option J × I → ℤ) (lo : I → ℤ) (N : I → ℕ)
    (degree exponent : ℕ) (hexponent : 2 ≤ exponent)
    (f : (I → ℤ) → ℝ) (hf : ∀ x ∈ translatedIntegerBox lo N, 0 ≤ f x ∧ f x ≤ 1)
    (P0 : ℝ) (hP0 : 0 ≤ P0)
    (hdim0 : (Fintype.card I : ℝ) ≤ Real.exp P0)
    (hparamLog : (Fintype.card J : ℝ) ≤ Real.exp P0)
    (hDlog : (D : ℝ) ≤ Real.exp P0) (hKlog : K ≤ Real.exp P0)
    (hAlog : A ≤ Real.exp P0) (hClog : C ≤ Real.exp P0)
    (hWidthlog : Cwidth ≤ Real.exp P0) (hcinv : c⁻¹ ≤ Real.exp P0)
    (hepsinv : epsilon⁻¹ ≤ Real.exp P0)
    (hprofile : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P0)
    (hupper : ∀ i, H i ≤ 2 * (N i : ℝ)) (hratio : ∀ i, (N i : ℝ) ≤ A * H i)
    (R : ℕ) (parMin : ℝ) (hparMin : 0 < parMin) (hparamDim : 2 ≤ Fintype.card J)
    (hparSide : ∀ j, parMin ≤ ((parHi j - parLo j : ℤ) : ℝ))
    (hparWidth : ∀ j, parHi j - parLo j ≤ (R : ℤ))
    (hwidthRatio : (R : ℝ) ≤ Cwidth * parMin) (hrelative : c * L ≤ parMin)
    (winLo winHi : Option J × I → ℤ) (hwin : ∀ i, winLo i < winHi i)
    (hwinScale : ∀ i, smoothPairCoefficientScale (H i.2) L i.1 ≤
      K * ((winHi i - winLo i : ℤ) : ℝ))
    (v : (Option J × I → ℤ) → ℝ) (hv : ∀ z : (∀ i, Finset.Ico (winLo i) (winHi i)),
      0 ≤ v (fun i => (z i).val) ∧ v (fun i => (z i).val) ≤ 1) :
    let F := (3 * K) ^ Fintype.card (Option J × I)
    let E := (2 : ℝ) ^ (Fintype.card I + 1) * A ^ Fintype.card I
    let tol := weightedReplacementTolerance F E epsilon
    let B := integerBoxGcdCutoff (Fintype.card J) Cwidth tol
    let Q := D * B
    let κ := integerBoxRetainedGap (Fintype.card J) D c tol
    let Z := replacementCommonInputLog (Fintype.card (Option J × I)) (Fintype.card I) (Fintype.card J) P0
    ∀ (hLlog : Real.exp (Z + P0) ≤ L) (hdegree : 2 * Z ≤ (degree : ℝ))
      (hsizeExp : ∀ i, Real.exp (2 * physicalReplacementThresholdLog (Fintype.card I)
        (Fintype.card {j : J // j ≠ k0}) degree Z + 16) * L ^ exponent ≤ H i),
    let W := Fintype.piFinset (fun i => Finset.Ico (winLo i) (winHi i))
    ∀ (hW : ∀ z ∈ W, ∀ i, |(z i : ℝ) - (origin i : ℝ)| ≤ smoothPairCoefficientScale (H i.2) L i.1 / 2),
    let hsize := fun i => (mul_le_mul_of_nonneg_right
      (selectedPhysicalReplacementThreshold_le_exp (Fintype.card (Option J × I)) (Fintype.card I)
        degree k0 D hP0 hK hA (zero_le_one.trans hC) hCwidth hc heps hD hdim0 hparamLog
        hDlog hKlog hAlog hClog hWidthlog hcinv hepsinv hprofile)
      (pow_nonneg (zero_le_one.trans hL) exponent)).trans (hsizeExp i)
    let rho := physicalPairGridAccuracy (Fintype.card I) k0 C κ A tol
    let sc := fun i => physicalReplacementScaleThreshold_conditions (Fintype.card I) k0 Q C κ degree Z Z
      (zero_le_one.trans hC) hA (weightedReplacementTolerance_pos (by positivity) heps)
      hL hexponent (hsize i) (hupper i)
    let hlarge := fun i => (sc i).2.2.1
    let hwhole := fun i => (sc i).2.2.2.2.2.2
    let P := normalizedBoxPartitions N H rho hlarge hwhole
    let hpos := normalizedBoxPartitions_positive N H rho hlarge hwhole
    |((integerBoxUniformWeights parLo parHi hpar).prod
      (integerBoxUniformWeights winLo winHi hwin)).mean
        (fun tz => v (fun i => (tz.2 i).val) *
          physicalBoxResidual lo N P hpos (boundedPrimePower Q) degree f
            (smoothAffineSample (fun j => anchor j + (D : ℤ) * (tz.1 j).val)
              (fun i => (tz.2 i).val)))| ≤ epsilon := by
  intro F E tol B Q κ Z hLlog hdegree hsizeExp W hW hsize rho sc hlarge hwhole P hpos
  apply integerBox_joint_error_of_window_tests winLo winHi hwin parLo parHi hpar
    (fun z t => physicalBoxResidual lo N P hpos (boundedPrimePower Q) degree f
      (smoothAffineSample (fun j => anchor j + (D : ℤ) * (t j).val) z)) epsilon ?_ v hv
  intro v' hv'
  exact initial_budget_weighted_physical_replacement k0 D anchor parLo parHi hpar H
    hL hC hA heps hK hc hCwidth hD hleft hright origin lo N degree exponent hexponent f hf
    P0 hP0 hdim0 hparamLog hDlog hKlog hAlog hClog hWidthlog hcinv hepsinv hprofile
    hupper hratio R parMin hparMin hparamDim hparSide hparWidth hwidthRatio hrelative
    winLo winHi hwin hwinScale v' hv' hLlog hdegree hsizeExp hW

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.AffineSidePolynomialBudget
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def affineLocalDegreeInputBudget (P : ℝ) : ℝ :=
  affinePrimitiveLogBudget P * (affinePrimitiveLogBudget P + 2 * P ^ 2 + 2) + 3 * P + 11

noncomputable def affineOuterDegreeInputBudget (P : ℝ) : ℝ := P * (2 * P ^ 2 + 1) + 4

noncomputable def affineLocalDegreeBudget (P : ℝ) : ℝ :=
  affinePrimitiveLogBudget P + 2 * (affineLocalDegreeInputBudget P + affineShellLogBudget P + 4) + 2

noncomputable def affineAdaptiveDegreeBudget (P : ℝ) : ℝ :=
  P + affineLocalDegreeBudget P + 2 * (affineOuterDegreeInputBudget P + affineShellLogBudget P + 4) + 2

theorem affineDegreeBudgets_nonneg {P : ℝ} (hP : 0 ≤ P) :
    0 ≤ affineLocalDegreeInputBudget P ∧ 0 ≤ affineOuterDegreeInputBudget P ∧
      0 ≤ affineLocalDegreeBudget P ∧ 0 ≤ affineAdaptiveDegreeBudget P := by
  have hH := affinePrimitiveLogBudget_nonneg hP
  have hS := (affineShellLogBudget_nonneg hP).2
  simp only [affineLocalDegreeInputBudget, affineOuterDegreeInputBudget, affineLocalDegreeBudget, affineAdaptiveDegreeBudget]
  constructor
  · positivity
  constructor
  · positivity
  constructor <;> positivity

theorem affineComparisonDegree_le_polynomialBudget (sourceDim siteDim : ℕ)
    {epsilon L T C shell modLog P : ℝ}
    (hepsilon : 0 < epsilon) (hepsilon1 : epsilon ≤ 1) (hP : 0 ≤ P)
    (hL : 0 ≤ L) (hT : 0 ≤ T) (hC : 0 ≤ C) (hmod0 : 0 ≤ modLog)
    (hLP : L ≤ P) (hTP : T ≤ P) (hsource : (sourceDim : ℝ) ≤ P) (hsite : (siteDim : ℝ) ≤ P)
    (hmod : modLog ≤ P) (hshell : 0 < shell) (hshellInv : shell⁻¹ ≤ Real.exp (affineShellLogBudget P))
    (hsum : ((affineRemovalDepth T + affineComparisonTail epsilon L T : ℕ) : ℝ) ≤ affinePrimitiveLogBudget P)
    (hscale : affineComparisonScale epsilon L T C ≤ affinePrimitiveLogBudget P) :
    (affineComparisonDegree sourceDim siteDim epsilon L T C shell modLog : ℝ) ≤ affineLocalDegreeBudget P := by
  let j := affineRemovalDepth T
  let tail := affineComparisonTail epsilon L T
  let scale := affineComparisonScale epsilon L T C
  let input := (j : ℝ) * (scale + (sourceDim : ℝ) * modLog + (siteDim : ℝ) * modLog + 2) +
    epsilon + L + 2 * T + 10
  have hscale0 : 0 ≤ scale := (affineComparisonScale_bounds (ε := epsilon) hL hT hC).1
  have hH := affinePrimitiveLogBudget_nonneg hP
  have hj : (j : ℝ) ≤ affinePrimitiveLogBudget P :=
    (Nat.cast_le.mpr (Nat.le_add_right j tail)).trans hsum
  have hs := mul_le_mul hsource hmod hmod0 hP
  have ht := mul_le_mul hsite hmod hmod0 hP
  have hinner : scale + (sourceDim : ℝ) * modLog + (siteDim : ℝ) * modLog + 2 ≤
      affinePrimitiveLogBudget P + 2 * P ^ 2 + 2 := by dsimp only [scale]; nlinarith
  have hmul := mul_le_mul hj hinner (by positivity) hH
  have hinput : input ≤ affineLocalDegreeInputBudget P := by
    dsimp only [input, affineLocalDegreeInputBudget]
    linarith
  have hinput0 : 0 ≤ input := by dsimp only [input]; positivity
  have hiter := CyclicCrootSisask.spectralIterations_le_logBudget hshell hinput0
    (affineShellLogBudget_nonneg hP).2 hshellInv
  have hiter' : (CyclicCrootSisask.spectralIterations shell input : ℝ) ≤
      2 * (affineLocalDegreeInputBudget P + affineShellLogBudget P + 4) + 2 := by linarith
  have hn : affineComparisonDegree sourceDim siteDim epsilon L T C shell modLog ≤
      j + tail + CyclicCrootSisask.spectralIterations shell input := by
    dsimp only [affineComparisonDegree, affineFinalDegree, j, tail, input, scale]
    omega
  calc
    _ ≤ ((j + tail : ℕ) : ℝ) + (CyclicCrootSisask.spectralIterations shell input : ℝ) := by exact_mod_cast hn
    _ ≤ affinePrimitiveLogBudget P + (2 * (affineLocalDegreeInputBudget P + affineShellLogBudget P + 4) + 2) :=
      add_le_add hsum hiter'
    _ = _ := by unfold affineLocalDegreeBudget; ring

theorem affineGlobalComparisonDegree_le_polynomialBudget (A sourceDim siteDim : ℕ)
    {epsilon L T C shell modLog P : ℝ} (hP : 0 ≤ P) (hmod0 : 0 ≤ modLog)
    (hA : (A : ℝ) ≤ P) (hsource : (sourceDim : ℝ) ≤ P) (hsite : (siteDim : ℝ) ≤ P)
    (hmod : modLog ≤ P) (hshell : 0 < shell) (hshellInv : shell⁻¹ ≤ Real.exp (affineShellLogBudget P))
    (hlocal : (affineComparisonDegree sourceDim siteDim epsilon L T C shell modLog : ℝ) ≤ affineLocalDegreeBudget P) :
    (affineGlobalComparisonDegree A sourceDim siteDim epsilon L T C shell modLog 0 : ℝ) ≤
      affineAdaptiveDegreeBudget P := by
  let input := (A : ℝ) * ((sourceDim : ℝ) * modLog + (siteDim : ℝ) * modLog + 1) + 4
  have hs := mul_le_mul hsource hmod hmod0 hP
  have ht := mul_le_mul hsite hmod hmod0 hP
  have hi : (sourceDim : ℝ) * modLog + (siteDim : ℝ) * modLog + 1 ≤ 2 * P ^ 2 + 1 := by nlinarith
  have hm := mul_le_mul hA hi (by positivity) hP
  have hinput : input ≤ affineOuterDegreeInputBudget P := by
    dsimp only [input, affineOuterDegreeInputBudget]
    linarith
  have hinput0 : 0 ≤ input := by dsimp only [input]; positivity
  have hiter := CyclicCrootSisask.spectralIterations_le_logBudget hshell hinput0
    (affineShellLogBudget_nonneg hP).2 hshellInv
  have hiter' : (CyclicCrootSisask.spectralIterations shell input : ℝ) ≤
      2 * (affineOuterDegreeInputBudget P + affineShellLogBudget P + 4) + 2 := by linarith
  have hn : affineGlobalComparisonDegree A sourceDim siteDim epsilon L T C shell modLog 0 ≤
      A + affineComparisonDegree sourceDim siteDim epsilon L T C shell modLog +
        CyclicCrootSisask.spectralIterations shell input := by
    dsimp only [affineGlobalComparisonDegree, input]
    simp only [add_zero]
    omega
  calc
    _ ≤ (A : ℝ) + (affineComparisonDegree sourceDim siteDim epsilon L T C shell modLog : ℝ) +
        (CyclicCrootSisask.spectralIterations shell input : ℝ) := by exact_mod_cast hn
    _ ≤ P + affineLocalDegreeBudget P + (2 * (affineOuterDegreeInputBudget P + affineShellLogBudget P + 4) + 2) :=
      add_le_add (add_le_add hA hlocal) hiter'
    _ = _ := by unfold affineAdaptiveDegreeBudget; ring

theorem adaptiveAffineCutoff_le_polynomialBudget (A sourceDim siteDim : ℕ)
    {epsilon L T C totalShell modLog P : ℝ}
    (hepsilon : 0 < epsilon) (hepsilon1 : epsilon ≤ 1) (hP : 0 ≤ P)
    (hL : 0 ≤ L) (hT : 0 ≤ T) (hC : 0 ≤ C) (hmod0 : 0 ≤ modLog)
    (hLP : L ≤ P) (hTP : T ≤ P) (hCP : C ≤ P) (hmod : modLog ≤ P)
    (hA : (A : ℝ) ≤ P) (hsource : (sourceDim : ℝ) ≤ P) (hsite : (siteDim : ℝ) ≤ P)
    (hinverse : epsilon⁻¹ ≤ Real.exp P) (htotal : 0 < totalShell) (htotalInv : totalShell⁻¹ ≤ Real.exp P) :
    (adaptiveAffineCutoff A sourceDim siteDim epsilon L T C totalShell modLog : ℝ) ≤
      affineAdaptiveDegreeBudget P := by
  have hp := affineComparisonPrimitive_bounds hepsilon hepsilon1 hP hL hT hC hLP hTP hCP hinverse
  have hcount := adaptiveAffineCountLog_le_budget A sourceDim siteDim hP hmod0 hA hsource hsite hmod
    (affineComparisonScale_bounds (ε := epsilon) hL hT hC).1 hp.2.1
  have hs := adaptiveAffineShell_pos A sourceDim siteDim epsilon L T C modLog htotal
  have hsinv := adaptiveAffineShell_inverse_le_budget A sourceDim siteDim htotal htotalInv hcount
  have hlocal := affineComparisonDegree_le_polynomialBudget sourceDim siteDim hepsilon hepsilon1 hP
    hL hT hC hmod0 hLP hTP hsource hsite hmod hs hsinv hp.1 hp.2.1
  exact affineGlobalComparisonDegree_le_polynomialBudget A sourceDim siteDim hP hmod0 hA hsource hsite
    hmod hs hsinv hlocal

end Erdos3

end

section

namespace Erdos3

noncomputable def affineOrderPolynomialBudget (P : ℝ) : ℝ :=
  affinePrimitiveLogBudget P * (affinePrimitiveLogBudget P + 3) +
    2 * affineAdaptiveDegreeBudget P + affinePrimitiveLogBudget P

noncomputable def affineAccuracyPolynomialBudget (P : ℝ) : ℝ :=
  (affinePrimitiveLogBudget P + 3) ^ 3 +
    2 * affineAdaptiveDegreeBudget P * (affinePrimitiveLogBudget P + 2) + 2 * P + 4

noncomputable def affineSidePolynomialBudget (P : ℝ) : ℝ :=
  P ^ 2 + P * affineOrderPolynomialBudget P + affineAccuracyPolynomialBudget P + P + 3

theorem affineSidePolynomialBudgets_nonneg {P : ℝ} (hP : 0 ≤ P) :
    0 ≤ affineOrderPolynomialBudget P ∧ 0 ≤ affineAccuracyPolynomialBudget P ∧
      0 ≤ affineSidePolynomialBudget P := by
  have hH := affinePrimitiveLogBudget_nonneg hP
  have hB := (affineDegreeBudgets_nonneg hP).2.2.2
  simp only [affineOrderPolynomialBudget, affineAccuracyPolynomialBudget, affineSidePolynomialBudget]
  constructor
  · positivity
  constructor <;> positivity

theorem affineComparisonRequiredOrder_le_budget (b : ℕ) {epsilon L T C P : ℝ}
    (hP : 0 ≤ P) (hb : (b : ℝ) ≤ affineAdaptiveDegreeBudget P)
    (hsum : ((affineRemovalDepth T + affineComparisonTail epsilon L T : ℕ) : ℝ) ≤ affinePrimitiveLogBudget P)
    (hmoment : (affineComparisonMoment (affineComparisonScale epsilon L T C) : ℝ) ≤ affinePrimitiveLogBudget P + 2) :
    (affineComparisonRequiredOrder b epsilon L T C : ℝ) ≤ affineOrderPolynomialBudget P := by
  have hH := affinePrimitiveLogBudget_nonneg hP
  have hB := (affineDegreeBudgets_nonneg hP).2.2.2
  have hj : (affineRemovalDepth T : ℝ) ≤ affinePrimitiveLogBudget P :=
    (Nat.cast_le.mpr (Nat.le_add_right (affineRemovalDepth T) (affineComparisonTail epsilon L T))).trans hsum
  unfold affineComparisonRequiredOrder
  rw [Nat.cast_max]
  apply max_le
  · have hm := mul_le_mul hsum (add_le_add hmoment (le_refl (1 : ℝ)))
      (by positivity) hH
    push_cast at hm ⊢
    unfold affineOrderPolynomialBudget
    nlinarith
  · push_cast
    unfold affineOrderPolynomialBudget
    nlinarith [mul_nonneg hH (by linarith : 0 ≤ affinePrimitiveLogBudget P + 3)]

theorem affineComparisonAccuracyLog_le_budget (b : ℕ) {epsilon L T C P : ℝ}
    (hP : 0 ≤ P) (hb : (b : ℝ) ≤ affineAdaptiveDegreeBudget P)
    (hscale0 : 0 ≤ affineComparisonScale epsilon L T C)
    (hscale : affineComparisonScale epsilon L T C ≤ affinePrimitiveLogBudget P)
    (hLP : L ≤ P) (hTP : T ≤ P) :
    affineComparisonAccuracyLog b (affineComparisonScale epsilon L T C) L T ≤ affineAccuracyPolynomialBudget P := by
  have hB := (affineDegreeBudgets_nonneg hP).2.2.2
  have hp := pow_le_pow_left₀ (by linarith : 0 ≤ affineComparisonScale epsilon L T C + 3)
    (add_le_add hscale (le_refl (3 : ℝ))) 3
  have hm := mul_le_mul hb (add_le_add hscale (le_refl (2 : ℝ))) (by linarith) hB
  unfold affineComparisonAccuracyLog affineAccuracyPolynomialBudget
  nlinarith

theorem adaptiveAffineSideLog_le_polynomialBudget (A sourceDim siteDim : ℕ)
    {epsilon L T C totalShell modLog dimLog P : ℝ}
    (hepsilon : 0 < epsilon) (hepsilon1 : epsilon ≤ 1) (hP : 0 ≤ P)
    (hL : 0 ≤ L) (hT : 0 ≤ T) (hC : 0 ≤ C) (hmod0 : 0 ≤ modLog)
    (hLP : L ≤ P) (hTP : T ≤ P) (hCP : C ≤ P) (hmod : modLog ≤ P) (hdim : dimLog ≤ P)
    (hA : (A : ℝ) ≤ P) (hsource : (sourceDim : ℝ) ≤ P) (hsite : (siteDim : ℝ) ≤ P)
    (hinverse : epsilon⁻¹ ≤ Real.exp P) (htotal : 0 < totalShell) (htotalInv : totalShell⁻¹ ≤ Real.exp P) :
    adaptiveAffineSideLog A sourceDim siteDim epsilon L T C totalShell modLog dimLog ≤
      affineSidePolynomialBudget P := by
  let b := adaptiveAffineCutoff A sourceDim siteDim epsilon L T C totalShell modLog
  have hb : (b : ℝ) ≤ affineAdaptiveDegreeBudget P :=
    adaptiveAffineCutoff_le_polynomialBudget A sourceDim siteDim hepsilon hepsilon1 hP hL hT hC hmod0
      hLP hTP hCP hmod hA hsource hsite hinverse htotal htotalInv
  have hp := affineComparisonPrimitive_bounds hepsilon hepsilon1 hP hL hT hC hLP hTP hCP hinverse
  have ho := affineComparisonRequiredOrder_le_budget b hP hb hp.1 hp.2.2
  have ha := affineComparisonAccuracyLog_le_budget b hP hb
    (affineComparisonScale_bounds (ε := epsilon) hL hT hC).1 hp.2.1 hLP hTP
  have hm := mul_le_mul hmod hA (Nat.cast_nonneg A) hP
  have horder := mul_le_mul hmod ho (Nat.cast_nonneg _) hP
  change modLog * A +
    (modLog * (affineComparisonRequiredOrder b epsilon L T C : ℝ) +
      affineComparisonAccuracyLog b (affineComparisonScale epsilon L T C) L T + dimLog + 1) + 2 ≤ _
  unfold affineSidePolynomialBudget
  nlinarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.SelectedPhysicalGridBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem selectedPhysicalGrid_inverse_le_exp {J : Type*} [Fintype J] [DecidableEq J]
    (m n : ℕ) (k : J) (D : ℕ) {K A C Cwidth c epsilon P : ℝ}
    (hP : 0 ≤ P) (hK0 : 0 ≤ K) (hA0 : 0 ≤ A) (hC0 : 0 ≤ C) (hCwidth0 : 0 ≤ Cwidth)
    (hc0 : 0 < c) (heps0 : 0 < epsilon) (hD : 0 < D)
    (hn : (n : ℝ) ≤ Real.exp P) (hcard : (Fintype.card J : ℝ) ≤ Real.exp P)
    (hDlog : (D : ℝ) ≤ Real.exp P) (hK : K ≤ Real.exp P) (hA : A ≤ Real.exp P)
    (hC : C ≤ Real.exp P) (hCwidth : Cwidth ≤ Real.exp P)
    (hc : c⁻¹ ≤ Real.exp P) (heps : epsilon⁻¹ ≤ Real.exp P)
    (hprofile : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P) :
    let tol := weightedReplacementTolerance ((3 * K) ^ m) ((2 : ℝ) ^ (n + 1) * A ^ n) epsilon
    let _Q := D * integerBoxGcdCutoff (Fintype.card J) Cwidth tol
    let κ := integerBoxRetainedGap (Fintype.card J) D c tol
    let Z := replacementCommonInputLog m n (Fintype.card J) P
    (physicalPairGridAccuracy n k C κ A tol)⁻¹ ≤
      Real.exp (2 * physicalPairCoefficientLog n (Fintype.card {j : J // j ≠ k}) Z + 2) := by
  intro tol Q κ Z
  obtain ⟨ht, hti, hk, hki, hq, _⟩ := replacement_selected_parameter_bounds m n (Fintype.card J) D
    hP hK0 hA0 hCwidth0 hc0 heps0 hD hDlog hK hA hCwidth hc heps
  obtain ⟨hn', hcard', hC', hA', _, hrow', hpow'⟩ :=
    replacement_common_geometric_bounds m n k hP hn hcard hC hA hprofile
  exact (physicalPairPointGridAccuracy_inverse_le_exp n k Q
    (replacementCommonInputLog_bounds m n (Fintype.card J) hP).1 hC0 hk hA0 ht
    hn' hq hC' hki hA' hti hcard' hrow' hpow').2

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AffineCommonReferenceBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem affineAdaptiveDegreeBudget_le_power {P : ℝ} (hP : 0 ≤ P) :
    affineAdaptiveDegreeBudget P ≤ 1024 * (P + 3) ^ 3 := by
  apply le_of_sub_nonneg
  simp only [affineAdaptiveDegreeBudget, affineLocalDegreeBudget, affineOuterDegreeInputBudget,
    affineLocalDegreeInputBudget, affineShellLogBudget, affineCountLogBudget, affinePrimitiveLogBudget]
  ring_nf
  positivity

theorem affineSidePolynomialBudget_le_power {P : ℝ} (hP : 0 ≤ P) :
    affineSidePolynomialBudget P ≤ 65536 * (P + 3) ^ 4 := by
  apply le_of_sub_nonneg
  simp only [affineSidePolynomialBudget, affineOrderPolynomialBudget, affineAccuracyPolynomialBudget,
    affineAdaptiveDegreeBudget, affineLocalDegreeBudget, affineOuterDegreeInputBudget,
    affineLocalDegreeInputBudget, affineShellLogBudget, affineCountLogBudget, affinePrimitiveLogBudget]
  ring_nf
  positivity

theorem adaptiveAffineCutoff_le_power (A sourceDim siteDim : ℕ)
    {epsilon L T C totalShell modLog P : ℝ}
    (hepsilon : 0 < epsilon) (hepsilon1 : epsilon ≤ 1) (hP : 0 ≤ P)
    (hL : 0 ≤ L) (hT : 0 ≤ T) (hC : 0 ≤ C) (hmod0 : 0 ≤ modLog)
    (hLP : L ≤ P) (hTP : T ≤ P) (hCP : C ≤ P) (hmod : modLog ≤ P)
    (hA : (A : ℝ) ≤ P) (hsource : (sourceDim : ℝ) ≤ P) (hsite : (siteDim : ℝ) ≤ P)
    (hinverse : epsilon⁻¹ ≤ Real.exp P) (htotal : 0 < totalShell) (htotalInv : totalShell⁻¹ ≤ Real.exp P) :
    (adaptiveAffineCutoff A sourceDim siteDim epsilon L T C totalShell modLog : ℝ) ≤
      1024 * (P + 3) ^ 3 :=
  (adaptiveAffineCutoff_le_polynomialBudget A sourceDim siteDim hepsilon hepsilon1 hP hL hT hC hmod0
    hLP hTP hCP hmod hA hsource hsite hinverse htotal htotalInv).trans (affineAdaptiveDegreeBudget_le_power hP)

theorem adaptiveAffineSideLog_le_power (A sourceDim siteDim : ℕ)
    {epsilon L T C totalShell modLog dimLog P : ℝ}
    (hepsilon : 0 < epsilon) (hepsilon1 : epsilon ≤ 1) (hP : 0 ≤ P)
    (hL : 0 ≤ L) (hT : 0 ≤ T) (hC : 0 ≤ C) (hmod0 : 0 ≤ modLog)
    (hLP : L ≤ P) (hTP : T ≤ P) (hCP : C ≤ P) (hmod : modLog ≤ P) (hdim : dimLog ≤ P)
    (hA : (A : ℝ) ≤ P) (hsource : (sourceDim : ℝ) ≤ P) (hsite : (siteDim : ℝ) ≤ P)
    (hinverse : epsilon⁻¹ ≤ Real.exp P) (htotal : 0 < totalShell) (htotalInv : totalShell⁻¹ ≤ Real.exp P) :
    adaptiveAffineSideLog A sourceDim siteDim epsilon L T C totalShell modLog dimLog ≤
      65536 * (P + 3) ^ 4 :=
  (adaptiveAffineSideLog_le_polynomialBudget A sourceDim siteDim hepsilon hepsilon1 hP hL hT hC hmod0
    hLP hTP hCP hmod hdim hA hsource hsite hinverse htotal htotalInv).trans (affineSidePolynomialBudget_le_power hP)

end Erdos3

end

section

namespace Erdos3

noncomputable def affineCommonReferenceBudget (E : ℕ) (epsilon U : ℝ) : ℝ :=
  2 * (affineReferenceInput epsilon U + 2) ^ E

theorem affineCommonReferenceBudget_bounds {E : ℕ} (hE : 2 ≤ E) (epsilon : ℝ) {U : ℝ} (hU : 0 ≤ U) :
    0 ≤ affineCommonReferenceBudget E epsilon U ∧
    U ≤ affineCommonReferenceBudget E epsilon U ∧
    (⌈(affineReferenceInput epsilon U + 2) ^ E⌉₊ : ℝ) ≤ affineCommonReferenceBudget E epsilon U := by
  have hb := affineReferenceInput_bounds epsilon hU
  have hbase : 0 ≤ affineReferenceInput epsilon U + 2 := by linarith [hb.1]
  have hpow : affineReferenceInput epsilon U + 2 ≤ (affineReferenceInput epsilon U + 2) ^ E := by
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ affineReferenceInput epsilon U + 2)
      (show 1 ≤ E by omega)
  have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ (affineReferenceInput epsilon U + 2) ^ E)
  unfold affineCommonReferenceBudget
  exact ⟨by positivity, by linarith [hb.2.1], by linarith [hb.1]⟩

theorem adaptiveAffineCutoff_reference_bounds {E sourceDim siteDim : ℕ}
    {epsilon L T C totalShell modLog U : ℝ}
    (hE : 2 ≤ E) (hepsilon : 0 < epsilon) (hepsilon1 : epsilon ≤ 1) (hU : 0 ≤ U)
    (hL : 0 ≤ L) (hT : 0 ≤ T) (hC : 0 ≤ C) (hmod0 : 0 ≤ modLog)
    (hLU : L ≤ U) (hTU : T ≤ U) (hCU : C ≤ U) (hmod : modLog ≤ U)
    (hsource : (sourceDim : ℝ) ≤ U) (hsite : (siteDim : ℝ) ≤ U)
    (hinverse : epsilon⁻¹ ≤ Real.exp U) (htotal : 0 < totalShell) (htotalInv : totalShell⁻¹ ≤ Real.exp U) :
    let A := ⌈(affineReferenceInput epsilon U + 2) ^ E⌉₊
    let b := adaptiveAffineCutoff A sourceDim siteDim epsilon L T C totalShell modLog
    2 * U ≤ (b : ℝ) ∧ (b : ℝ) ≤ 1024 * (affineCommonReferenceBudget E epsilon U + 3) ^ 3 := by
  intro A b
  have hp := affineReferenceInput_bounds epsilon hU
  have hc := affineCommonReferenceBudget_bounds hE epsilon hU
  have he : Real.exp U ≤ Real.exp (affineCommonReferenceBudget E epsilon U) := Real.exp_le_exp.mpr hc.2.1
  constructor
  · have hA : A ≤ b := by
      have h := (adaptiveAffineCutoff_bounds A sourceDim siteDim epsilon L T C totalShell modLog).1
      dsimp only [b]
      omega
    have hAr : (A : ℝ) ≤ b := by exact_mod_cast hA
    have hbase := ceil_power_dominates_twice hp.1 hE
    change 2 * affineReferenceInput epsilon U ≤ (A : ℝ) at hbase
    linarith [hp.2.1]
  · exact adaptiveAffineCutoff_le_power A sourceDim siteDim hepsilon hepsilon1 hc.1 hL hT hC hmod0
      (hLU.trans hc.2.1) (hTU.trans hc.2.1) (hCU.trans hc.2.1) (hmod.trans hc.2.1)
      hc.2.2 (hsource.trans hc.2.1) (hsite.trans hc.2.1) (hinverse.trans he) htotal (htotalInv.trans he)

theorem adaptiveAffineSideLog_reference_bound {E sourceDim siteDim : ℕ}
    {epsilon L T C totalShell modLog dimLog U : ℝ}
    (hE : 2 ≤ E) (hepsilon : 0 < epsilon) (hepsilon1 : epsilon ≤ 1) (hU : 0 ≤ U)
    (hL : 0 ≤ L) (hT : 0 ≤ T) (hC : 0 ≤ C) (hmod0 : 0 ≤ modLog)
    (hLU : L ≤ U) (hTU : T ≤ U) (hCU : C ≤ U) (hmod : modLog ≤ U) (hdim : dimLog ≤ U)
    (hsource : (sourceDim : ℝ) ≤ U) (hsite : (siteDim : ℝ) ≤ U)
    (hinverse : epsilon⁻¹ ≤ Real.exp U) (htotal : 0 < totalShell) (htotalInv : totalShell⁻¹ ≤ Real.exp U) :
    adaptiveAffineSideLog ⌈(affineReferenceInput epsilon U + 2) ^ E⌉₊ sourceDim siteDim
      epsilon L T C totalShell modLog dimLog ≤ 65536 * (affineCommonReferenceBudget E epsilon U + 3) ^ 4 := by
  have hc := affineCommonReferenceBudget_bounds hE epsilon hU
  have he : Real.exp U ≤ Real.exp (affineCommonReferenceBudget E epsilon U) := Real.exp_le_exp.mpr hc.2.1
  exact adaptiveAffineSideLog_le_power _ sourceDim siteDim hepsilon hepsilon1 hc.1 hL hT hC hmod0
    (hLU.trans hc.2.1) (hTU.trans hc.2.1) (hCU.trans hc.2.1) (hmod.trans hc.2.1) (hdim.trans hc.2.1)
    hc.2.2 (hsource.trans hc.2.1) (hsite.trans hc.2.1) (hinverse.trans he) htotal (htotalInv.trans he)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.IndexedComparableScalarGeometryData
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def scalarTransferCapLog (b : ℕ) (Z : ℝ) : ℝ := (b : ℝ) * (Z + 2) + 1

noncomputable def scalarTransferAccuracyLog (b : ℕ) (p Z : ℝ) : ℝ :=
  3 * p + scalarTransferCapLog b Z + 10

noncomputable def scalarTransferCellLog (common : ℝ) (b : ℕ) (p Z U : ℝ) : ℝ :=
  65536 * (common + 3) ^ 4 + Z * b + scalarTransferAccuracyLog b p Z + U + 1

theorem scalarTransferAllocatedLogs_bounds (b : ℕ) {common p Z U : ℝ}
    (hcommon : 0 ≤ common) (hp : 0 ≤ p) (hZ : 0 ≤ Z) (hU : 0 ≤ U) :
    0 ≤ scalarTransferCapLog b Z ∧ 0 ≤ scalarTransferAccuracyLog b p Z ∧
    0 ≤ scalarTransferCellLog common b p Z U ∧
    65536 * (common + 3) ^ 4 ≤ scalarTransferCellLog common b p Z U ∧
    Z * b + scalarTransferAccuracyLog b p Z + U + 1 ≤ scalarTransferCellLog common b p Z U ∧
    Z * b + U + 1 ≤ scalarTransferCellLog common b p Z U := by
  have hc : 0 ≤ scalarTransferCapLog b Z := by unfold scalarTransferCapLog; positivity
  have ha : 0 ≤ scalarTransferAccuracyLog b p Z := by unfold scalarTransferAccuracyLog; positivity
  have hside : 0 ≤ 65536 * (common + 3) ^ 4 := by positivity
  have hb : 0 ≤ Z * (b : ℝ) := mul_nonneg hZ (Nat.cast_nonneg b)
  unfold scalarTransferCellLog
  exact ⟨hc, ha, by positivity, by linarith, by linarith, by linarith⟩

theorem scalarTransferMarginalAccuracy_eq_exp (b : ℕ) (p Z : ℝ) :
    scalarTransferMarginalAccuracy (3 * p) (scalarTransferCapLog b Z) =
      Real.exp (-scalarTransferAccuracyLog b p Z) := rfl

end Erdos3

end

section

namespace Erdos3

noncomputable def scalarInitialReferenceInput (m n d : ℕ) (p P0 : ℝ) : ℝ :=
  let Z := replacementCommonInputLog m n d P0
  let G := 2 * physicalPairCoefficientLog n d Z + 2
  G + Z + P0 + m + n + d + scalarTransferTail (3 * p) + p + 20

theorem scalarInitialReferenceInput_bounds (m n d : ℕ) {p P0 : ℝ} (hp : 0 ≤ p) (hP0 : 0 ≤ P0) :
    let Z := replacementCommonInputLog m n d P0
    let G := 2 * physicalPairCoefficientLog n d Z + 2
    let U := scalarInitialReferenceInput m n d p P0
    0 ≤ U ∧ Z ≤ U ∧ G + P0 + 2 ≤ U ∧ P0 ≤ U ∧
      (m : ℝ) ≤ U ∧ (n : ℝ) ≤ U ∧ (d : ℝ) ≤ U ∧ scalarTransferTail (3 * p) ≤ U ∧ p ≤ U := by
  intro Z G U
  have hZ : 0 ≤ Z := (replacementCommonInputLog_bounds m n d hP0).1
  have hG : 0 ≤ G := by
    have h := (physicalPairCoefficientLog_bounds n d hZ).1
    dsimp only [G]
    linarith
  have hT : 0 ≤ scalarTransferTail (3 * p) := by unfold scalarTransferTail; positivity
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  dsimp only [U, scalarInitialReferenceInput]
  dsimp only [G, Z] at hG hZ ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem physicalPairCoefficientLog_mono_dimension (n : ℕ) {d e : ℕ} {P : ℝ}
    (hde : d ≤ e) (hP : 0 ≤ P) : physicalPairCoefficientLog n d P ≤ physicalPairCoefficientLog n e P := by
  have hde' : (d : ℝ) ≤ e := by exact_mod_cast hde
  unfold physicalPairCoefficientLog smoothPairErrorLog smoothPairRowErrorLog
  gcongr

end Erdos3

end

section

namespace Erdos3

noncomputable def scalarCombinedLogThreshold (n d b : ℕ)
    (p P0 Z G refCost cellLog meshLog : ℝ) : ℝ :=
  refCost + p + scalarTransferTail (3 * p) + 2 * physicalReplacementThresholdLog n d b Z +
    G + P0 + 4 * meshLog + 2 * cellLog + 2 * Z + 100

theorem physicalReplacementThresholdLog_mono_dimension (n b : ℕ) {d e : ℕ} {Z : ℝ}
    (hde : d ≤ e) (hZ : 0 ≤ Z) :
    physicalReplacementThresholdLog n d b Z ≤ physicalReplacementThresholdLog n e b Z := by
  have h := physicalPairCoefficientLog_mono_dimension n hde hZ
  unfold physicalReplacementThresholdLog
  linarith

theorem scalarCombinedLogThreshold_bounds (n d b : ℕ)
    {p P0 Z G refCost cellLog meshLog : ℝ}
    (hp : 0 ≤ p) (hP0 : 0 ≤ P0) (hZ : 0 ≤ Z) (hG : 0 ≤ G)
    (href : 0 ≤ refCost) (hcell : 0 ≤ cellLog) (hmesh : 0 ≤ meshLog) :
    let S := scalarCombinedLogThreshold n d b p P0 Z G refCost cellLog meshLog
    0 ≤ S ∧ refCost ≤ S ∧ p + scalarTransferTail (3 * p) + 4 ≤ S ∧
      Z + P0 ≤ S ∧ 2 * physicalReplacementThresholdLog n d b Z + 16 ≤ S ∧
      G + max refCost cellLog + 2 ≤ S ∧ 4 * meshLog + 18 + cellLog + Z + 2 ≤ S := by
  intro S
  have hT : 0 ≤ scalarTransferTail (3 * p) := by unfold scalarTransferTail; positivity
  have hR := (physicalReplacementThresholdLog_bounds n d b hZ).1
  have hmax : max refCost cellLog ≤ refCost + cellLog := max_le (by linarith) (by linarith)
  dsimp only [S, scalarCombinedLogThreshold]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem four_mul_exp_le_exp_add_two (x : ℝ) : 4 * Real.exp x ≤ Real.exp (x + 2) := by
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hfour : (4 : ℝ) ≤ Real.exp 2 := by
    calc
      4 = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) htwo 2
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  calc
    _ ≤ Real.exp 2 * Real.exp x := mul_le_mul_of_nonneg_right hfour (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add, add_comm]

theorem scalarCombinedLogThreshold_size_conditions {I : Type*} (n d b exponent : ℕ)
    {p P0 Z G refCost cellLog meshLog budget L : ℝ} (H : I → ℝ)
    (hp : 0 ≤ p) (hP0 : 0 ≤ P0) (hZ : 0 ≤ Z) (hG : 0 ≤ G)
    (href : 0 ≤ refCost) (hcell : 0 ≤ cellLog) (hmesh : 0 ≤ meshLog)
    (hbudget : scalarCombinedLogThreshold n d b p P0 Z G refCost cellLog meshLog ≤ budget)
    (hL : Real.exp budget ≤ L) (hH : ∀ i, Real.exp budget * L ^ exponent ≤ H i) :
    1 ≤ L ∧ Real.exp (Z + P0) ≤ L ∧
    (∀ i, Real.exp (2 * physicalReplacementThresholdLog n d b Z + 16) * L ^ exponent ≤ H i) ∧
    (∀ i, 4 * Real.exp (G + max refCost cellLog) ≤ H i) ∧
    4 * Real.exp (4 * meshLog + 18 + cellLog + Z) ≤ L ∧
    (∀ i, 4 * Real.exp (4 * meshLog + 18 + cellLog) * L ^ exponent ≤ H i) := by
  obtain ⟨hS, _, _, hLP, hRP, hFP, hMP⟩ := scalarCombinedLogThreshold_bounds n d b hp hP0 hZ hG href hcell hmesh
  have hLone : 1 ≤ L := (Real.one_le_exp_iff.mpr (hS.trans hbudget)).trans hL
  have hpow : 1 ≤ L ^ exponent := one_le_pow₀ hLone
  have hHbase (i) : Real.exp budget ≤ H i := by
    have hf : Real.exp budget ≤ Real.exp budget * L ^ exponent := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow (Real.exp_nonneg budget)
    exact hf.trans (hH i)
  refine ⟨hLone, (Real.exp_le_exp.mpr (hLP.trans hbudget)).trans hL, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hRP.trans hbudget))
      (pow_nonneg (zero_le_one.trans hLone) exponent)).trans (hH i)
  · intro i
    exact ((four_mul_exp_le_exp_add_two _).trans (Real.exp_le_exp.mpr (hFP.trans hbudget))).trans (hHbase i)
  · exact ((four_mul_exp_le_exp_add_two _).trans (Real.exp_le_exp.mpr (hMP.trans hbudget))).trans hL
  · intro i
    have hm : 4 * meshLog + 18 + cellLog + 2 ≤ budget := by linarith [hMP.trans hbudget]
    exact (mul_le_mul_of_nonneg_right ((four_mul_exp_le_exp_add_two _).trans (Real.exp_le_exp.mpr hm))
      (pow_nonneg (zero_le_one.trans hLone) exponent)).trans (hH i)

end Erdos3

end

section

namespace Erdos3

noncomputable def scalarInitialPowerInputPolynomial (d A : ℕ) : Polynomial ℕ :=
  let X := Polynomial.X
  let P := (X + 2) ^ A
  let M := Polynomial.C (d + 1) * X
  let D := Polynomial.C d
  let input := M * (P + 3) + X * P + 2 * (X + 1) + P + 1
  let Z := 4 * (6 * input + P + 3 * D + 10) + 2 * P + 10
  let row := (16 + 4 * D) * Z + 16 * D + 48
  let error := Z + row + X * (row + 6 * Z + 12)
  let G := 2 * (30 + 2 * X * Z + 2 * X + error + X * (5 * Z + 11) + 10 * Z + 4 * (2 + D)) + 2
  G + Z + P + M + X + D + 2 * (3 * X + 10) + X + 20

theorem scalarInitialReferenceInput_le_powerInputPolynomial (m n d A : ℕ) {p P₀ : ℝ}
    (hp : 0 ≤ p) (hP₀ : 0 ≤ P₀) (hm : (m : ℝ) ≤ (d + 1 : ℝ) * p) (hn : (n : ℝ) ≤ p) (hP : P₀ ≤ (p + 2) ^ A) :
    scalarInitialReferenceInput m n d p P₀ ≤
      (scalarInitialPowerInputPolynomial d A).eval₂ (Nat.castRingHom ℝ) p := by
  simp [scalarInitialReferenceInput, scalarInitialPowerInputPolynomial,
    replacementCommonInputLog, replacementCutoffInputLog, physicalReplacementInputLog,
    physicalPairCoefficientLog, smoothPairErrorLog, smoothPairRowErrorLog, scalarTransferTail, Polynomial.eval₂_pow]
  gcongr

theorem exists_scalarInitialReferenceInput_polynomial_input_power (d A : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (m n : ℕ) (p P₀ : ℝ), 0 ≤ p → 0 ≤ P₀ →
      (m : ℝ) ≤ (d + 1 : ℝ) * p → (n : ℝ) ≤ p → P₀ ≤ (p + 2) ^ A →
      scalarInitialReferenceInput m n d p P₀ ≤ (p + 2) ^ C := by
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_fixed_power_budget (scalarInitialPowerInputPolynomial d A)
  refine ⟨C, hC, ?_⟩
  intro m n p P₀ hp hP₀ hm hn hP
  exact (scalarInitialReferenceInput_le_powerInputPolynomial m n d A hp hP₀ hm hn hP).trans (hbound p hp)

end Erdos3

end

section

namespace Erdos3

theorem unconditionedSpatialWidthCutoff_le_exp {P Q W τ : ℝ}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hW : W ≤ Real.exp Q)
    (hτ : 0 < τ) (hτP : τ⁻¹ ≤ Real.exp P)
    (hprofile : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P) :
    unconditionedSpatialWidthCutoff W τ 1 ≤ Real.exp (Q + 2 * P + 16) := by
  have heP : 1 ≤ Real.exp P := Real.one_le_exp_iff.mpr hP
  have heQ : 1 ≤ Real.exp Q := Real.one_le_exp_iff.mpr hQ
  have hfour : (4 : ℝ) ≤ Real.exp 16 := by linarith [Real.add_one_le_exp (16 : ℝ)]
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h128 : (128 : ℝ) ≤ Real.exp 16 := by
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) htwo 7
    have hp' : (128 : ℝ) ≤ Real.exp 7 := by
      norm_num [← Real.exp_nat_mul] at hp
      exact hp
    exact hp'.trans (Real.exp_le_exp.mpr (by norm_num))
  have hmax : max (8 * (probabilityProfileLipschitz : ℝ)) 1 ≤ 8 * Real.exp P :=
    max_le (mul_le_mul_of_nonneg_left hprofile (by norm_num)) (by linarith)
  unfold unconditionedSpatialWidthCutoff
  apply max_le
  · calc
      4 / τ ≤ Real.exp 16 * Real.exp P := by
        rw [div_eq_mul_inv]
        exact mul_le_mul hfour hτP (inv_nonneg.mpr hτ.le) (Real.exp_nonneg _)
      _ = Real.exp (P + 16) := by rw [← Real.exp_add, add_comm]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  · calc
      8 * (1 + W) * max (8 * (probabilityProfileLipschitz : ℝ)) 1 / τ ≤
          8 * (2 * Real.exp Q) * (8 * Real.exp P) * Real.exp P := by
        rw [div_eq_mul_inv]
        gcongr
        linarith
      _ = 128 * Real.exp (Q + 2 * P) := by rw [Real.exp_add, two_mul P, Real.exp_add]; ring
      _ ≤ Real.exp 16 * Real.exp (Q + 2 * P) :=
        mul_le_mul_of_nonneg_right h128 (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem canonicalScalarPhysicalSize {X : Type*} (d : ℕ) {P budget W τ : ℝ}
    (hP : 0 ≤ P) (hbudget : 0 ≤ budget)
    (hd : (d : ℝ) ≤ Real.exp P) (hW : W ≤ 2 * d * Real.exp budget)
    (hτ : 0 < τ) (hτP : τ⁻¹ ≤ Real.exp P)
    (hprofile : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P)
    (N : X → ℕ)
    (hN : ∀ i, Real.exp ((d + 4 : ℝ) * (budget + P + 20)) ≤ (N i : ℝ)) :
    (∀ i, unconditionedSpatialWidthCutoff W τ 1 ≤ (N i : ℝ)) ∧
      ∀ i, Real.exp budget * (Real.exp budget) ^ (d + 1) ≤ 2 * (N i : ℝ) := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hWexp : W ≤ Real.exp (budget + P + 1) := by
    calc
      W ≤ 2 * d * Real.exp budget := hW
      _ ≤ Real.exp 1 * Real.exp P * Real.exp budget := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hcut := unconditionedSpatialWidthCutoff_le_exp hP
    (show 0 ≤ budget + P + 1 by positivity) hWexp hτ hτP hprofile
  constructor
  · intro i
    apply hcut.trans
    apply (Real.exp_le_exp.mpr ?_).trans (hN i)
    nlinarith [mul_nonneg hd0 hbudget, mul_nonneg hd0 hP]
  · intro i
    calc
      _ = Real.exp (((d : ℝ) + 2) * budget) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        push_cast
        ring
      _ ≤ Real.exp (((d : ℝ) + 4) * (budget + P + 20)) := by
        apply Real.exp_le_exp.mpr
        nlinarith [mul_nonneg hd0 hP]
      _ ≤ (N i : ℝ) := hN i
      _ ≤ 2 * (N i : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) (N i)]

end Erdos3

end

section

namespace Erdos3

open BooleanCubeKernel
open scoped BigOperators Classical

structure CanonicalScalarGeometryData (d : ℕ) {I : Type*} [Fintype I]
    (L W τ : ℝ) (parameters : Fin d → ℕ) (N : I → ℕ) : Prop where
  hτ : 0 < τ
  hτ1 : τ ≤ 1
  hL : 1 ≤ L
  hwidth : ∀ z : Option (Fin d) × I, 0 < trimmedSpatialWidths W τ N z
  hmargin : ∀ i, 2 * spatialTrimMargin τ N i < N i
  hZ : 0 < ∑' z, selectedResidueSmoothWeight (fun _ : I => 1) {0}
    (trimmedSpatialWidths (K := Fin d) W τ N) z
  hparam : ∀ j, (0 : ℤ) < (parameters j : ℤ)
  sourceGeometry :
    (∀ t : Option (Fin d) × I, smoothPairCoefficientScale (2 * (N t.2 : ℝ)) L t.1 ≤
      canonicalJointFrameWindowConstant d τ *
        ((jointFrameSourceHi N (trimmedSpatialWidths W τ N) t -
          jointFrameSourceLo (trimmedSpatialWidths W τ N) t : ℤ) : ℝ)) ∧
    (∀ z ∈ Fintype.piFinset (fun t : Option (Fin d) × I =>
        Finset.Ico (jointFrameSourceLo (trimmedSpatialWidths W τ N) t)
          (jointFrameSourceHi N (trimmedSpatialWidths W τ N) t)), ∀ t,
      |(z t : ℝ) - (0 : ℤ)| ≤ smoothPairCoefficientScale (2 * (N t.2 : ℝ)) L t.1 / 2) ∧
    (∀ k : Fin d, ∀ i,
      |(jointFrameSourceLo (trimmedSpatialWidths W τ N) (some k, i) : ℝ)| ≤
        2 * (N i : ℝ) / L) ∧
    (∀ k : Fin d, ∀ i,
      |(jointFrameSourceHi N (trimmedSpatialWidths W τ N) (some k, i) : ℝ)| ≤
        2 * (N i : ℝ) / L)
  hroot : ∀ i, trimmedSpatialWidths (K := Fin d) W τ N (none, i) ≤
    (spatialTrimMargin τ N i : ℝ)
  hloss : (∑ i, 2 * (spatialTrimMargin τ N i : ℝ) / N i) ≤ 1 / 2
  hscale : ∀ z : Option (Fin d) × I, 8 * (probabilityProfileLipschitz : ℝ) ≤
    residueProfileWidth (fun _ : I => 1) (trimmedSpatialWidths W τ N) z
  physicalSize : ∀ i, L * L ^ (d + 1) ≤ 2 * (N i : ℝ)
  parameterBox :
    (∀ j, (0 : ℤ) < (parameters j : ℤ)) ∧
    0 < L ∧
    (∀ j, L ≤ (((parameters j : ℤ) - 0 : ℤ) : ℝ)) ∧
    (∀ j, (parameters j : ℤ) - 0 ≤ (canonicalScalarParameterRadius L : ℤ)) ∧
    (canonicalScalarParameterRadius L : ℝ) ≤ 3 * L ∧
    1 * L ≤ L ∧
    |(0 : ℝ) / L| ≤ 2 ∧
    (∀ j, |(((parameters j : ℤ) : ℝ)) / L| ≤ 2) ∧
    0 ≤ W ∧ L ≤ W ∧ W ≤ 2 * (d : ℝ) * L

theorem canonicalScalarGeometryData {I : Type*} [Fintype I]
    (d : ℕ) (hd : 2 ≤ d) {P0 budget σ : ℝ}
    (hP0 : 0 ≤ P0) (hbudget0 : 0 ≤ budget)
    (hdP0 : (d : ℝ) ≤ Real.exp P0)
    (hprofile : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P0)
    (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hτP0 : (unconditionedSpatialTrimFraction (Fintype.card I) σ)⁻¹ ≤ Real.exp P0)
    (parameters : Fin d → ℕ)
    (hlo : ∀ j, Real.exp budget ≤ (parameters j : ℝ))
    (hhi : ∀ j, (parameters j : ℝ) ≤ 2 * Real.exp budget)
    (N : I → ℕ)
    (hN : ∀ i, Real.exp (((d : ℝ) + 4) * (budget + P0 + 20)) ≤ (N i : ℝ)) :
    CanonicalScalarGeometryData d (Real.exp budget) (∑ j, (parameters j : ℝ))
      (unconditionedSpatialTrimFraction (Fintype.card I) σ) parameters N := by
  let τ := unconditionedSpatialTrimFraction (Fintype.card I) σ
  let L := Real.exp budget
  let W := ∑ j, (parameters j : ℝ)
  have hτ : 0 < τ := (unconditionedSpatialTrimFraction_bounds (Fintype.card I) hσ hσ1).1
  have hτ1 : τ ≤ 1 :=
    ((unconditionedSpatialTrimFraction_bounds (Fintype.card I) hσ hσ1).2.1).trans (by norm_num)
  have hL : 1 ≤ L := Real.one_le_exp_iff.mpr hbudget0
  have hbox := canonicalScalarParameterBox_bounds hd hL parameters hlo hhi
  obtain ⟨hparam, hLpos, hparSide, hparRadius, hrad, hrelative, hleft, hright,
    hW0, hWL, hWbound⟩ := hbox
  have hphysical := canonicalScalarPhysicalSize d hP0 hbudget0 hdP0 hWbound hτ hτP0 hprofile N hN
  obtain ⟨_, _, hwidth, hscale, hwide, hmargin, hboundary⟩ :=
    unconditionedSpatialWidthBudget (K := Fin d) hW0 hσ hσ1 N hphysical.1
  obtain ⟨hZ, _⟩ := exists_selectedResidue_physical_cap (0 : Fin d → ℤ)
    (fun _ : I => 1) (fun _ => by decide) {0} (Finset.singleton_nonempty _)
    (trimmedSpatialWidths W τ N) hwidth hscale
  have hgeometry := canonicalJointFrame_source_geometry (K := Fin d) d N hL hWL hWbound hτ hτ1
    (fun i => by simpa only [trimmedSpatialWidths, centeredSpatialWidths, one_mul]
      using hwide (some (⟨0, by omega⟩ : Fin d), i))
  have hroot (i : I) : trimmedSpatialWidths (K := Fin d) W τ N (none, i) ≤
      (spatialTrimMargin τ N i : ℝ) := by
    have hceil := Nat.le_ceil (τ * (N i : ℝ) / 4)
    change τ * ((N i : ℝ) / 8) ≤ (⌈τ * (N i : ℝ) / 4⌉₊ : ℝ)
    nlinarith [mul_nonneg hτ.le (Nat.cast_nonneg (α := ℝ) (N i))]
  have hloss : (∑ i, 2 * (spatialTrimMargin τ N i : ℝ) / N i) ≤ 1 / 2 := by
    linarith
  exact {
    hτ := hτ
    hτ1 := hτ1
    hL := hL
    hwidth := hwidth
    hmargin := hmargin
    hZ := hZ
    hparam := hparam
    sourceGeometry := by simpa only [Fintype.mem_piFinset, L, τ] using hgeometry
    hroot := hroot
    hloss := hloss
    hscale := hscale
    physicalSize := hphysical.2
    parameterBox := ⟨hparam, hLpos, hparSide, hparRadius, hrad, hrelative, hleft,
      hright, hW0, hWL, hWbound⟩ }

end Erdos3

end

section

namespace Erdos3

open BooleanCubeKernel
open scoped BigOperators Classical

structure ComparableScalarGeometryData (d r : ℕ) {I : Type*} [Fintype I]
    (L W τ : ℝ) (parameters : Fin d → ℕ) (N : I → ℕ) : Prop where
  hτ : 0 < τ
  hτ1 : τ ≤ 1
  hL : 1 ≤ L
  hwidth : ∀ z : Option (Fin d) × I, 0 < trimmedSpatialWidths W τ N z
  hmargin : ∀ i, 2 * spatialTrimMargin τ N i < N i
  hZ : 0 < ∑' z, selectedResidueSmoothWeight (fun _ : I => 1) {0}
    (trimmedSpatialWidths (K := Fin d) W τ N) z
  hparam : ∀ j, (0 : ℤ) < (parameters j : ℤ)
  sourceGeometry :
    (∀ t : Option (Fin d) × I, smoothPairCoefficientScale (2 * (N t.2 : ℝ)) L t.1 ≤
      canonicalJointFrameWindowConstant (r*d) τ *
        ((jointFrameSourceHi N (trimmedSpatialWidths W τ N) t -
          jointFrameSourceLo (trimmedSpatialWidths W τ N) t : ℤ) : ℝ)) ∧
    (∀ z ∈ Fintype.piFinset (fun t : Option (Fin d) × I =>
        Finset.Ico (jointFrameSourceLo (trimmedSpatialWidths W τ N) t)
          (jointFrameSourceHi N (trimmedSpatialWidths W τ N) t)), ∀ t,
      |(z t : ℝ) - (0 : ℤ)| ≤ smoothPairCoefficientScale (2 * (N t.2 : ℝ)) L t.1 / 2) ∧
    (∀ k : Fin d, ∀ i,
      |(jointFrameSourceLo (trimmedSpatialWidths W τ N) (some k, i) : ℝ)| ≤
        2 * (N i : ℝ) / L) ∧
    (∀ k : Fin d, ∀ i,
      |(jointFrameSourceHi N (trimmedSpatialWidths W τ N) (some k, i) : ℝ)| ≤
        2 * (N i : ℝ) / L)
  hroot : ∀ i, trimmedSpatialWidths (K := Fin d) W τ N (none, i) ≤
    (spatialTrimMargin τ N i : ℝ)
  hloss : (∑ i, 2 * (spatialTrimMargin τ N i : ℝ) / N i) ≤ 1 / 2
  hscale : ∀ z : Option (Fin d) × I, 8 * (probabilityProfileLipschitz : ℝ) ≤
    residueProfileWidth (fun _ : I => 1) (trimmedSpatialWidths W τ N) z
  physicalSize : ∀ i, L * L ^ (d + 1) ≤ 2 * (N i : ℝ)
  parameterBox :
    (∀ j, (0 : ℤ) < (parameters j : ℤ)) ∧
    0 < L ∧
    (∀ j, L ≤ (((parameters j : ℤ) - 0 : ℤ) : ℝ)) ∧
    (∀ j, (parameters j : ℤ) - 0 ≤ (comparableScalarParameterRadius (r : ℝ) L : ℤ)) ∧
    (comparableScalarParameterRadius (r : ℝ) L : ℝ) ≤ ((r : ℝ) + 1) * L ∧
    1 * L ≤ L ∧
    |(0 : ℝ) / L| ≤ r ∧
    (∀ j, |(((parameters j : ℤ) : ℝ)) / L| ≤ r) ∧
    0 ≤ W ∧ L ≤ W ∧ W ≤ (r : ℝ) * d * L

theorem comparableScalarGeometryData {I : Type*} [Fintype I]
    (d r : ℕ) (hd : 2 ≤ d) (hr : 2 ≤ r) {P0 budget σ : ℝ}
    (hP0 : 0 ≤ P0) (hbudget0 : 0 ≤ budget)
    (hDP0 : ((r*d : ℕ) : ℝ) ≤ Real.exp P0)
    (hprofile : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P0)
    (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hτP0 : (unconditionedSpatialTrimFraction (Fintype.card I) σ)⁻¹ ≤ Real.exp P0)
    (parameters : Fin d → ℕ)
    (hlo : ∀ j, Real.exp budget ≤ (parameters j : ℝ))
    (hhi : ∀ j, (parameters j : ℝ) ≤ (r : ℝ) * Real.exp budget)
    (N : I → ℕ)
    (hN : ∀ i, Real.exp ((((r*d : ℕ) : ℝ) + 4) * (budget + P0 + 20)) ≤ (N i : ℝ)) :
    ComparableScalarGeometryData d r (Real.exp budget) (∑ j, (parameters j : ℝ))
      (unconditionedSpatialTrimFraction (Fintype.card I) σ) parameters N := by
  let τ := unconditionedSpatialTrimFraction (Fintype.card I) σ
  let L := Real.exp budget
  let W := ∑ j, (parameters j : ℝ)
  have hτ : 0 < τ := (unconditionedSpatialTrimFraction_bounds (Fintype.card I) hσ hσ1).1
  have hτ1 : τ ≤ 1 :=
    ((unconditionedSpatialTrimFraction_bounds (Fintype.card I) hσ hσ1).2.1).trans (by norm_num)
  have hL : 1 ≤ L := Real.one_le_exp_iff.mpr hbudget0
  have hbox := comparableScalarParameterBox_bounds hd (by exact_mod_cast hr) hL parameters hlo hhi
  obtain ⟨hparam, hLpos, hparSide, hparRadius, hrad, hrelative, hleft, hright,
    hW0, hWL, hWbound⟩ := hbox
  have hWgeometry : W ≤ 2 * ((r*d : ℕ) : ℝ) * L := by
    have hh : W ≤ ((r*d : ℕ) : ℝ) * L := by
      simpa only [Nat.cast_mul] using hWbound
    have hp : 0 ≤ ((r*d : ℕ) : ℝ) * L := mul_nonneg (Nat.cast_nonneg _) hLpos.le
    nlinarith
  have hphysical := canonicalScalarPhysicalSize (r*d) hP0 hbudget0 hDP0
    hWgeometry hτ hτP0 hprofile N hN
  have hdD : d ≤ r*d := by
    have hh := Nat.mul_le_mul_right d hr
    omega
  have hphysicalActual (i : I) : L * L^(d+1) ≤ 2*(N i : ℝ) :=
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hL (Nat.add_le_add_right hdD 1)) hLpos.le).trans (hphysical.2 i)
  obtain ⟨_, _, hwidth, hscale, hwide, hmargin, hboundary⟩ :=
    unconditionedSpatialWidthBudget (K := Fin d) hW0 hσ hσ1 N hphysical.1
  obtain ⟨hZ, _⟩ := exists_selectedResidue_physical_cap (0 : Fin d → ℤ)
    (fun _ : I => 1) (fun _ => by decide) {0} (Finset.singleton_nonempty _)
    (trimmedSpatialWidths W τ N) hwidth hscale
  have hgeometry := canonicalJointFrame_source_geometry (K := Fin d) (r*d) N hL hWL hWgeometry hτ hτ1
    (fun i => by simpa only [trimmedSpatialWidths, centeredSpatialWidths, one_mul]
      using hwide (some (⟨0, by omega⟩ : Fin d), i))
  have hroot (i : I) : trimmedSpatialWidths (K := Fin d) W τ N (none, i) ≤
      (spatialTrimMargin τ N i : ℝ) := by
    have hceil := Nat.le_ceil (τ * (N i : ℝ) / 4)
    change τ * ((N i : ℝ) / 8) ≤ (⌈τ * (N i : ℝ) / 4⌉₊ : ℝ)
    nlinarith [mul_nonneg hτ.le (Nat.cast_nonneg (α := ℝ) (N i))]
  have hloss : (∑ i, 2 * (spatialTrimMargin τ N i : ℝ) / N i) ≤ 1 / 2 := by
    linarith
  exact {
    hτ := hτ
    hτ1 := hτ1
    hL := hL
    hwidth := hwidth
    hmargin := hmargin
    hZ := hZ
    hparam := hparam
    sourceGeometry := by simpa only [Fintype.mem_piFinset, L, τ] using hgeometry
    hroot := hroot
    hloss := hloss
    hscale := hscale
    physicalSize := hphysicalActual
    parameterBox := ⟨hparam, hLpos, hparSide, hparRadius, hrad, hrelative, hleft,
      hright, hW0, hWL, hWbound⟩ }

end Erdos3

end

section

namespace Erdos3

open BooleanCubeKernel
open scoped BigOperators Classical

structure IndexedComparableScalarGeometryData (d r : ℕ)
    {K I : Type*} [Fintype K] [Fintype I]
    (L W τ : ℝ) (parameters : K → ℕ) (N : I → ℕ) : Prop where
  hτ : 0 < τ
  hτ1 : τ ≤ 1
  hL : 1 ≤ L
  hwidth : ∀ z : Option K × I, 0 < trimmedSpatialWidths W τ N z
  hmargin : ∀ i, 2 * spatialTrimMargin τ N i < N i
  hZ : 0 < ∑' z, selectedResidueSmoothWeight (fun _ : I => 1) {0}
    (trimmedSpatialWidths (K := K) W τ N) z
  hparam : ∀ j, (0 : ℤ) < (parameters j : ℤ)
  sourceGeometry :
    (∀ t : Option K × I, smoothPairCoefficientScale (2 * (N t.2 : ℝ)) L t.1 ≤
      canonicalJointFrameWindowConstant (r*d) τ *
        ((jointFrameSourceHi N (trimmedSpatialWidths W τ N) t -
          jointFrameSourceLo (trimmedSpatialWidths W τ N) t : ℤ) : ℝ)) ∧
    (∀ z ∈ Fintype.piFinset (fun t : Option K × I =>
        Finset.Ico (jointFrameSourceLo (trimmedSpatialWidths W τ N) t)
          (jointFrameSourceHi N (trimmedSpatialWidths W τ N) t)), ∀ t,
      |(z t : ℝ) - (0 : ℤ)| ≤ smoothPairCoefficientScale (2 * (N t.2 : ℝ)) L t.1 / 2) ∧
    (∀ k : K, ∀ i,
      |(jointFrameSourceLo (trimmedSpatialWidths W τ N) (some k, i) : ℝ)| ≤
        2 * (N i : ℝ) / L) ∧
    (∀ k : K, ∀ i,
      |(jointFrameSourceHi N (trimmedSpatialWidths W τ N) (some k, i) : ℝ)| ≤
        2 * (N i : ℝ) / L)
  hroot : ∀ i, trimmedSpatialWidths (K := K) W τ N (none, i) ≤
    (spatialTrimMargin τ N i : ℝ)
  hloss : (∑ i, 2 * (spatialTrimMargin τ N i : ℝ) / N i) ≤ 1 / 2
  hscale : ∀ z : Option K × I, 8 * (probabilityProfileLipschitz : ℝ) ≤
    residueProfileWidth (fun _ : I => 1) (trimmedSpatialWidths W τ N) z
  physicalSize : ∀ i, L * L ^ (d + 1) ≤ 2 * (N i : ℝ)
  parameterBox :
    (∀ j, (0 : ℤ) < (parameters j : ℤ)) ∧
    0 < L ∧
    (∀ j, L ≤ (((parameters j : ℤ) - 0 : ℤ) : ℝ)) ∧
    (∀ j, (parameters j : ℤ) - 0 ≤ (comparableScalarParameterRadius (r : ℝ) L : ℤ)) ∧
    (comparableScalarParameterRadius (r : ℝ) L : ℝ) ≤ ((r : ℝ) + 1) * L ∧
    1 * L ≤ L ∧
    |(0 : ℝ) / L| ≤ r ∧
    (∀ j, |(((parameters j : ℤ) : ℝ)) / L| ≤ r) ∧
    0 ≤ W ∧ L ≤ W ∧ W ≤ (r : ℝ) * d * L

theorem indexedComparableScalarGeometryData
    (d r : ℕ) (hd : 2 ≤ d) (hr : 2 ≤ r)
    {K I : Type*} [Fintype K] [Fintype I]
    (hK : Fintype.card K = d) {P0 budget σ : ℝ}
    (hP0 : 0 ≤ P0) (hbudget0 : 0 ≤ budget)
    (hDP0 : ((r*d : ℕ) : ℝ) ≤ Real.exp P0)
    (hprofile : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P0)
    (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hτP0 : (unconditionedSpatialTrimFraction (Fintype.card I) σ)⁻¹ ≤ Real.exp P0)
    (parameters : K → ℕ)
    (hlo : ∀ j, Real.exp budget ≤ (parameters j : ℝ))
    (hhi : ∀ j, (parameters j : ℝ) ≤ (r : ℝ) * Real.exp budget)
    (N : I → ℕ)
    (hN : ∀ i, Real.exp ((((r*d : ℕ) : ℝ) + 4) * (budget + P0 + 20)) ≤ (N i : ℝ)) :
    IndexedComparableScalarGeometryData d r (Real.exp budget) (∑ j, (parameters j : ℝ))
      (unconditionedSpatialTrimFraction (Fintype.card I) σ) parameters N := by
  let τ := unconditionedSpatialTrimFraction (Fintype.card I) σ
  let L := Real.exp budget
  let W := ∑ j, (parameters j : ℝ)
  have hτ : 0 < τ := (unconditionedSpatialTrimFraction_bounds (Fintype.card I) hσ hσ1).1
  have hτ1 : τ ≤ 1 :=
    ((unconditionedSpatialTrimFraction_bounds (Fintype.card I) hσ hσ1).2.1).trans (by norm_num)
  have hL : 1 ≤ L := Real.one_le_exp_iff.mpr hbudget0
  have hbox := indexedComparableScalarParameterBox_bounds hd hK (by exact_mod_cast hr) hL parameters hlo hhi
  obtain ⟨hparam, hLpos, hparSide, hparRadius, hrad, hrelative, hleft, hright,
    hW0, hWL, hWbound⟩ := hbox
  have hWgeometry : W ≤ 2 * ((r*d : ℕ) : ℝ) * L := by
    have hh : W ≤ ((r*d : ℕ) : ℝ) * L := by
      simpa only [Nat.cast_mul] using hWbound
    have hp : 0 ≤ ((r*d : ℕ) : ℝ) * L := mul_nonneg (Nat.cast_nonneg _) hLpos.le
    nlinarith
  have hphysical := canonicalScalarPhysicalSize (r*d) hP0 hbudget0 hDP0
    hWgeometry hτ hτP0 hprofile N hN
  have hdD : d ≤ r*d := by
    have hh := Nat.mul_le_mul_right d hr
    omega
  have hphysicalActual (i : I) : L * L^(d+1) ≤ 2*(N i : ℝ) :=
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hL (Nat.add_le_add_right hdD 1)) hLpos.le).trans (hphysical.2 i)
  obtain ⟨_, _, hwidth, hscale, hwide, hmargin, hboundary⟩ :=
    unconditionedSpatialWidthBudget (K := K) hW0 hσ hσ1 N hphysical.1
  obtain ⟨hZ, _⟩ := exists_selectedResidue_physical_cap (0 : K → ℤ)
    (fun _ : I => 1) (fun _ => by decide) {0} (Finset.singleton_nonempty _)
    (trimmedSpatialWidths W τ N) hwidth hscale
  have hKpos : 0 < Fintype.card K := by omega
  let k₀ : K := Classical.choice (Fintype.card_pos_iff.mp hKpos)
  have hgeometry := canonicalJointFrame_source_geometry (K := K) (r*d) N hL hWL hWgeometry hτ hτ1
    (fun i => by simpa only [trimmedSpatialWidths, centeredSpatialWidths, one_mul]
      using hwide (some k₀, i))
  have hroot (i : I) : trimmedSpatialWidths (K := K) W τ N (none, i) ≤
      (spatialTrimMargin τ N i : ℝ) := by
    have hceil := Nat.le_ceil (τ * (N i : ℝ) / 4)
    change τ * ((N i : ℝ) / 8) ≤ (⌈τ * (N i : ℝ) / 4⌉₊ : ℝ)
    nlinarith [mul_nonneg hτ.le (Nat.cast_nonneg (α := ℝ) (N i))]
  have hloss : (∑ i, 2 * (spatialTrimMargin τ N i : ℝ) / N i) ≤ 1 / 2 := by
    linarith
  exact {
    hτ := hτ
    hτ1 := hτ1
    hL := hL
    hwidth := hwidth
    hmargin := hmargin
    hZ := hZ
    hparam := hparam
    sourceGeometry := by simpa only [Fintype.mem_piFinset, L, τ] using hgeometry
    hroot := hroot
    hloss := hloss
    hscale := hscale
    physicalSize := hphysicalActual
    parameterBox := ⟨hparam, hLpos, hparSide, hparRadius, hrad, hrelative, hleft,
      hright, hW0, hWL, hWbound⟩ }

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.InitialMaskedAffineComparisonAtDegree
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

section

variable {Ω ι σ J : Type*} [Fintype J] [Fintype Ω] [Fintype ι] [LinearOrder ι] [Fintype σ]
variable {h g : (σ → ℤ) → ℂ} {lo a : σ → ℤ} {N : σ → ℕ} {M : ℕ} {q : ι → ℕ}
variable [∀ i, NeZero (q i)]
variable {ε L T C shell modLog level : ℝ} {K : Finset ι} {base : ∀ i, σ → ZMod (q i)}
variable {b : ℕ}
variable (hb : affineComparisonDegree (Fintype.card (Option J × σ)) (Fintype.card σ) ε L T C shell modLog ≤ b)

variable (p : FiniteProbabilityWeights Ω)

variable (F : Ω → ∀ i : {i // i ∉ K}, Option J × σ → ZMod (q i.val))

variable (sourceBase : ∀ i : {i // i ∉ K}, Option J × σ → ZMod (q i.val))

variable (siteBase : ∀ i : {i // i ∉ K}, σ → ZMod (q i.val))

variable {w rem : Ω → ℝ}

variable {cs : List (ProductCylinder (fun i : {i // i ∉ K} => Option J × σ → ZMod (q i.val)))}

variable (hchain : CylinderRemovalChain (primeCoordinateReference (σ := Option J × σ) (fun i : {i // i ∉ K} => q i.val)) sourceBase p F (2 : ℝ) (Real.exp (-T)) (affineRemovalDepth T) (affineComparisonTail ε L T) w rem cs)

variable (hw : ∀ z, 0 ≤ w z ∧ w z ≤ 1)

variable (hrem : ∀ z, 0 ≤ rem z ∧ rem z ≤ 1)

variable (hmass : p.mean rem ≤ (Real.exp (-T)))

variable (hstable : ResiduePrimeCoordinateStable g lo N M a q ((affineRemovalDepth T) + (affineComparisonTail ε L T)) (affineStabilityTolerance T) K base)

variable (hupper : PrimeRefinementUpperBound h g lo N M a q ((affineRemovalDepth T) + (affineComparisonTail ε L T)) level (affineIncrementTolerance L T) (affineStabilityTolerance T) K base)

variable (hM : 0 < M)

variable (hpair : Pairwise (fun i k => (q i).Coprime (q k)))

variable (hcop : ∀ i ∉ K, M.Coprime (q i))

variable (u : ResiduePrimeCoordinateCell lo N M a q K base)

variable (hg : ∀ z ∈ translatedIntegerBox lo N, 0 ≤ (g z).re ∧ (g z).re ≤ 1)

variable (hh : ∀ z ∈ translatedIntegerBox lo N, 0 ≤ (h z).re ∧ (h z).re ≤ 1)

variable (hL : 0 ≤ L)

variable (hT : 0 ≤ T)

variable (hlower : Real.exp (-L) ≤ level)

variable (hsourceclose : ProductMarginalsClose (primeCoordinateReference (σ := Option J × σ) (fun i : {i // i ∉ K} => q i.val)) (observedProductDensity (primeCoordinateReference (σ := Option J × σ) (fun i : {i // i ∉ K} => q i.val)) p F (fun _ => 1)) (affineComparisonAccuracy (b) (affineComparisonScale ε L T C) L T)
      (max (((affineRemovalDepth T) + (affineComparisonTail ε L T)) * ((affineComparisonMoment (affineComparisonScale ε L T C)) + 1)) (2 * (b) + (affineRemovalDepth T))))

variable (prime power : ι → ℕ)

variable (hprime : ∀ i, (prime i).Prime)

variable (hpower : ∀ i, q i = prime i ^ power i)

variable (hJ : 2 ≤ Fintype.card J)

variable (hshell : 0 < shell)

variable (hlevel2 : level ≤ 2)

variable (hmodLog : 0 ≤ modLog)

variable (hmoduli : ∀ i ∉ K, (q i : ℝ) ≤ Real.exp modLog)

variable (hε : 0 < ε)
variable (hC : 0 ≤ C)
variable (hcount : (Fintype.card ι : ℝ) ≤ Real.exp C)
variable (hmandatory : affineMandatoryPrimes prime (ε / (2 + ε)) (affineComparisonScale ε L T C) ⊆ K)
variable (dimLog : ℝ)
variable (hdim : (Fintype.card σ : ℝ) ≤ Real.exp dimLog)
variable (hlength : ∀ k, Real.exp (modLog * (max (((affineRemovalDepth T) + (affineComparisonTail ε L T)) * ((affineComparisonMoment (affineComparisonScale ε L T C)) + 1)) (2 * (b) + (affineRemovalDepth T)) : ℕ) +
    affineComparisonAccuracyLog (b) (affineComparisonScale ε L T C) L T + dimLog + 1) ≤
    (residueIndexLength (lo k) (lo k + N k) (M.lcm (∏ i ∈ K, q i)) ((u.val k).val) : ℝ))

include hb p F sourceBase siteBase hchain hw hrem hmass hstable hupper hM hpair hcop u hg hh hL hT hlower hsourceclose prime power hprime hpower hJ hshell hlevel2 hmodLog hmoduli hε hC hcount hmandatory dimLog hdim hlength

theorem chosen_stable_residue_affine_total_at_degree :
    let density := fun f => residuePrimeCoordinateDensity lo N (M.lcm (∏ i ∈ K, q i))
      (fun k => (u.val k).val) (residuePrimeCoordinateCell_lcm_nonempty lo N M a q hpair K base u)
      (fun i : {i // i ∉ K} => q i.val) f
    let μ := primeCoordinateReference (σ := Option J × σ) (fun i : {i // i ∉ K} => q i.val)
    affineResidueTruncatedPairing (J := J) (σ := σ) (fun i : {i // i ∉ K} => q i.val)
      (lowDegreeCoordinateSets {i // i ∉ K} (b)) (observedProductDensity μ p F w)
      (fun z => density (fun x => (h x).re) z - (1 + ε) * level * density (fun x => (g x).re) z) ≤
      level * (1 + 2 * ε) * (Real.exp (-T)) + shell / 16 + Real.sqrt (3 * (Real.exp (-T))) * (3 + (1 + ε) * level * 3) := by
  have hscale := affineComparisonScale_bounds (ε := ε) hL hT hC
  have hlargeStep := affineMandatoryPrimes_outside_inverse (ι := ι) (ξ := (ε / (2 + ε))) (P := (affineComparisonScale ε L T C))
    prime hscale.1 K
  have hlarge := hlargeStep hmandatory
  have hmom := affineComparisonMoment_bounds hscale.1
  have hcnt : (Fintype.card ι : ℝ) ≤ Real.exp (affineComparisonScale ε L T C) := affineComparisonScale_count (ι := ι) (ε := ε) hL hT hC hcount
  have hcnt' : (Fintype.card {i // i ∉ K} : ℝ) ≤ Real.exp (affineComparisonScale ε L T C) :=
    (Nat.cast_le.mpr (Fintype.card_subtype_le _)).trans hcnt
  have htol := affineComparisonTolerance_bounds hT hlower
  have heta := affineComparisonAccuracy_bounds (b) hscale.1 hL hT hlower
  have hgram := affineComparisonAccuracy_gram (ι := {i // i ∉ K}) (b) hscale.1 hL hT hcnt'
  have hxi := retained_core_allowance_spec hε
  have hκ := affineComparisonContraction_bounds hxi.1 hscale.1
  have hdeg := affineFinalDegree_bounds (affineRemovalDepth T) (affineComparisonTail ε L T) shell
    (((affineRemovalDepth T) : ℝ) * ((affineComparisonScale ε L T C) + (Fintype.card (Option J × σ) : ℝ) * modLog +
      (Fintype.card σ : ℝ) * modLog + 2) + ε + L + 2 * T + 10)
  have hs0 := retained_residue_marginals_of_lengths (ι := ι) (σ := σ)
    lo N M a q hM hpair K base hcop u
  have hs1 := hs0 (max (((affineRemovalDepth T) + (affineComparisonTail ε L T)) * ((affineComparisonMoment (affineComparisonScale ε L T C)) + 1)) (2 * (b) + (affineRemovalDepth T))) modLog dimLog
    (affineComparisonAccuracyLog (b) (affineComparisonScale ε L T C) L T) (affineComparisonAccuracy (b) (affineComparisonScale ε L T C) L T)
  have hs2 := hs1 hmodLog heta.2.1.le
  have he : Real.exp (-affineComparisonAccuracyLog (b) (affineComparisonScale ε L T C) L T) ≤ (affineComparisonAccuracy (b) (affineComparisonScale ε L T C) L T) := by
    unfold affineComparisonAccuracy
    exact le_rfl
  have hs3 := hs2 he
  have hs4 := hs3 hmoduli hdim
  have hsite := hs4 hlength
  have hrank : (affineRemovalDepth T) + (affineComparisonTail ε L T) ≤ max (((affineRemovalDepth T) + (affineComparisonTail ε L T)) * ((affineComparisonMoment (affineComparisonScale ε L T C)) + 1)) (2 * (b) + (affineRemovalDepth T)) := by
    have hmul : (affineRemovalDepth T) + (affineComparisonTail ε L T) ≤ ((affineRemovalDepth T) + (affineComparisonTail ε L T)) * ((affineComparisonMoment (affineComparisonScale ε L T C)) + 1) := by
      calc
        (affineRemovalDepth T) + (affineComparisonTail ε L T) = ((affineRemovalDepth T) + (affineComparisonTail ε L T)) * 1 := (Nat.mul_one _).symm
        _ ≤ ((affineRemovalDepth T) + (affineComparisonTail ε L T)) * ((affineComparisonMoment (affineComparisonScale ε L T C)) + 1) := Nat.mul_le_mul_left _ (by omega)
    exact hmul.trans (le_max_left _ _)
  have hc0 := stable_residue_affine_total (Ω := Ω) (ι := ι) (σ := σ) (J := J)
    (h := h) (g := g) (lo := lo) (a := a) (N := N) (M := M) (q := q)
    (j := (affineRemovalDepth T)) (r := (affineComparisonTail ε L T)) (b := (b)) (moment := (affineComparisonMoment (affineComparisonScale ε L T C))) (level := level) (inc := (affineIncrementTolerance L T))
    (δ := (affineStabilityTolerance T)) (η := (affineComparisonAccuracy (b) (affineComparisonScale ε L T C) L T)) (τ := (Real.exp (-T))) (L := L) (T := T) (P := (affineComparisonScale ε L T C)) (K := K) (base := base)
    (regK := 2) (κ := (affineComparisonContraction (ε / (2 + ε)) (affineComparisonScale ε L T C))) (ε := ε) (ξ := (ε / (2 + ε))) (shell := shell) (modLog := modLog)
    (w := w) (rem := rem) (cs := cs)
    p F sourceBase siteBase hchain (by norm_num) hw hrem hmass hstable hupper hM hpair hcop u hg hh
  have hc1 := hc0 htol.2.2.2.1 htol.1 htol.2.2.2.2.2.1 htol.2.2.2.2.2.2.2
    heta.1.le heta.2.1 heta.2.2.1 heta.2.2.2.1 hL hT hlower htol.2.2.1
  have hc2 := hc1 hscale.2.1 hscale.2.2.1 hmom.1 hmom.2.1 hmom.2.2.1 hmom.2.2.2 hcnt heta.2.2.2.2
  have hc3 := hc2 (fun S hS => hsite.2 S (hS.trans hrank)) hsite.1 (hgram.trans htol.2.1) hsourceclose hgram
  have hc4a := hc3 prime power
  have hc4b := hc4a hprime hpower hJ
  have hc4 := hc4b hlarge
  have hc5 := hc4 hε.le hxi.1 hxi.2.1 hxi.2.2 hκ.1.le hκ.2.1 hκ.2.2
  have htail : CyclicCrootSisask.spectralIterations (ε / (2 + ε)) (L + 2 * T + 4) ≤ (affineComparisonTail ε L T) := by
    unfold affineComparisonTail
    exact le_rfl
  have hc6 := hc5 htail
    (hdeg.1.trans hb) hshell (hdeg.2.trans hb) hlevel2 htol.2.1 hmodLog hmoduli
  exact hc6

end

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

section

variable {Ω ι σ J : Type*} [Fintype J] [Fintype Ω] [Fintype ι] [LinearOrder ι] [Fintype σ]
variable {h g : (σ → ℤ) → ℂ} {lo a : σ → ℤ} {N : σ → ℕ} {M : ℕ} {q : ι → ℕ}
variable [∀ i, NeZero (q i)]
variable {ε L T C shell modLog level : ℝ} {K : Finset ι} {base : ∀ i, σ → ZMod (q i)}
variable {b : ℕ}
variable (hb : affineComparisonDegree (Fintype.card (Option J × σ)) (Fintype.card σ) ε L T C shell modLog ≤ b)

variable (p : FiniteProbabilityWeights Ω)

variable (F : Ω → ∀ i : {i // i ∉ K}, Option J × σ → ZMod (q i.val))

variable (sourceBase : ∀ i : {i // i ∉ K}, Option J × σ → ZMod (q i.val))

variable (siteBase : ∀ i : {i // i ∉ K}, σ → ZMod (q i.val))

variable {w : Ω → ℝ}

variable (hw : ∀ z, 0 ≤ w z ∧ w z ≤ 1)

variable (hstable : ResiduePrimeCoordinateStable g lo N M a q ((affineRemovalDepth T) + (affineComparisonTail ε L T)) (affineStabilityTolerance T) K base)

variable (hupper : PrimeRefinementUpperBound h g lo N M a q ((affineRemovalDepth T) + (affineComparisonTail ε L T)) level (affineIncrementTolerance L T) (affineStabilityTolerance T) K base)

variable (hM : 0 < M)

variable (hpair : Pairwise (fun i k => (q i).Coprime (q k)))

variable (hcop : ∀ i ∉ K, M.Coprime (q i))

variable (u : ResiduePrimeCoordinateCell lo N M a q K base)

variable (hg : ∀ z ∈ translatedIntegerBox lo N, 0 ≤ (g z).re ∧ (g z).re ≤ 1)

variable (hh : ∀ z ∈ translatedIntegerBox lo N, 0 ≤ (h z).re ∧ (h z).re ≤ 1)

variable (hL : 0 ≤ L)

variable (hT : 0 ≤ T)

variable (hlower : Real.exp (-L) ≤ level)

variable (hsourceclose : ProductMarginalsClose (primeCoordinateReference (σ := Option J × σ) (fun i : {i // i ∉ K} => q i.val)) (observedProductDensity (primeCoordinateReference (σ := Option J × σ) (fun i : {i // i ∉ K} => q i.val)) p F (fun _ => 1)) (affineComparisonAccuracy (b) (affineComparisonScale ε L T C) L T)
      (max (((affineRemovalDepth T) + (affineComparisonTail ε L T)) * ((affineComparisonMoment (affineComparisonScale ε L T C)) + 1)) (2 * (b) + (affineRemovalDepth T))))

variable (prime power : ι → ℕ)

variable (hprime : ∀ i, (prime i).Prime)

variable (hpower : ∀ i, q i = prime i ^ power i)

variable (hJ : 2 ≤ Fintype.card J)

variable (hshell : 0 < shell)

variable (hlevel2 : level ≤ 2)

variable (hmodLog : 0 ≤ modLog)

variable (hmoduli : ∀ i ∉ K, (q i : ℝ) ≤ Real.exp modLog)

variable (hε : 0 < ε)
variable (hC : 0 ≤ C)
variable (hcount : (Fintype.card ι : ℝ) ≤ Real.exp C)
variable (hmandatory : affineMandatoryPrimes prime (ε / (2 + ε)) (affineComparisonScale ε L T C) ⊆ K)
variable (dimLog : ℝ)
variable (hdim : (Fintype.card σ : ℝ) ≤ Real.exp dimLog)
variable (hlength : ∀ k, Real.exp (modLog * (max (((affineRemovalDepth T) + (affineComparisonTail ε L T)) * ((affineComparisonMoment (affineComparisonScale ε L T C)) + 1)) (2 * (b) + (affineRemovalDepth T)) : ℕ) +
    affineComparisonAccuracyLog (b) (affineComparisonScale ε L T C) L T + dimLog + 1) ≤
    (residueIndexLength (lo k) (lo k + N k) (M.lcm (∏ i ∈ K, q i)) ((u.val k).val) : ℝ))

include hb p F sourceBase siteBase hw hstable hupper hM hpair hcop u hg hh hL hT hlower hsourceclose prime power hprime hpower hJ hshell hlevel2 hmodLog hmoduli hε hC hcount hmandatory dimLog hdim hlength

theorem chosen_stable_affine_from_source_marginals_at_degree :
    let density := fun f => residuePrimeCoordinateDensity lo N (M.lcm (∏ i ∈ K, q i))
      (fun k => (u.val k).val) (residuePrimeCoordinateCell_lcm_nonempty lo N M a q hpair K base u)
      (fun i : {i // i ∉ K} => q i.val) f
    let μ := primeCoordinateReference (σ := Option J × σ) (fun i : {i // i ∉ K} => q i.val)
    affineResidueTruncatedPairing (J := J) (σ := σ) (fun i : {i // i ∉ K} => q i.val)
      (lowDegreeCoordinateSets {i // i ∉ K} (b)) (observedProductDensity μ p F w)
      (fun z => density (fun x => (h x).re) z - (1 + ε) * level * density (fun x => (g x).re) z) ≤
      level * (1 + 2 * ε) * (Real.exp (-T)) + shell / 16 + Real.sqrt (3 * (Real.exp (-T))) * (3 + (1 + ε) * level * 3) := by
  let j := affineRemovalDepth T
  let r := affineComparisonTail ε L T
  let P := affineComparisonScale ε L T C
  let η := affineComparisonAccuracy b P L T
  let μ := primeCoordinateReference (σ := Option J × σ) (fun i : {i // i ∉ K} => q i.val)
  have hscale := affineComparisonScale_bounds (ε := ε) hL hT hC
  have heta := affineComparisonAccuracy_bounds b hscale.1 hL hT hlower
  have hrank : j + r ≤ max ((j + r) * (affineComparisonMoment P + 1)) (2 * b + j) := by
    have hm : j + r ≤ (j + r) * (affineComparisonMoment P + 1) := by
      calc
        j + r = (j + r) * 1 := (Nat.mul_one _).symm
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    exact hm.trans (le_max_left _ _)
  obtain ⟨rem, cs, hchain, _, hmass, hrem⟩ :=
    exists_finite_cylinder_removal μ (primeCoordinateReference_weight_pos _)
      sourceBase p F 2 (Real.exp (-T)) η j r (by norm_num) (Real.exp_pos _).le heta.2.1.le
      (affineRemovalDepth_cutoff T) (ProductMarginalsClose.mono μ hsourceclose hrank)
      w (fun z => (hw z).1) (fun z => (hw z).2)
  have hc := chosen_stable_residue_affine_total_at_degree (b := b) (hb := hb) (Ω := Ω) (ι := ι) (σ := σ) (J := J)
    (h := h) (g := g) (lo := lo) (a := a) (N := N) (M := M) (q := q)
    (ε := ε) (L := L) (T := T) (C := C) (shell := shell) (modLog := modLog)
    (level := level) (K := K) (base := base) (w := w) (rem := rem) (cs := cs)
    p F sourceBase siteBase hchain hw hrem hmass hstable hupper hM hpair hcop u hg hh
  exact hc hL hT hlower hsourceclose prime power hprime hpower hJ hshell hlevel2
    hmodLog hmoduli hε hC hcount hmandatory dimLog hdim hlength

end

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

section

variable {ι σ J : Type*} [Fintype J] [Fintype ι] [LinearOrder ι] [Fintype σ]
variable {h g : (σ → ℤ) → ℂ} {lo a : σ → ℤ} {N : σ → ℕ} {M : ℕ} {q : ι → ℕ}
variable [∀ i, NeZero (q i)]
variable {ε L T C shell modLog level : ℝ} {K : Finset ι} {base : ∀ i, σ → ZMod (q i)}
variable {b : ℕ}
variable (hb : affineComparisonDegree (Fintype.card (Option J × σ)) (Fintype.card σ) ε L T C shell modLog ≤ b)

variable (hstable : ResiduePrimeCoordinateStable g lo N M a q ((affineRemovalDepth T) + (affineComparisonTail ε L T)) (affineStabilityTolerance T) K base)

variable (hupper : PrimeRefinementUpperBound h g lo N M a q ((affineRemovalDepth T) + (affineComparisonTail ε L T)) level (affineIncrementTolerance L T) (affineStabilityTolerance T) K base)

variable (hM : 0 < M)

variable (hpair : Pairwise (fun i k => (q i).Coprime (q k)))

variable (hcop : ∀ i ∉ K, M.Coprime (q i))

variable (u : ResiduePrimeCoordinateCell lo N M a q K base)

variable (hg : ∀ z ∈ translatedIntegerBox lo N, 0 ≤ (g z).re ∧ (g z).re ≤ 1)

variable (hh : ∀ z ∈ translatedIntegerBox lo N, 0 ≤ (h z).re ∧ (h z).re ≤ 1)

variable (hL : 0 ≤ L)

variable (hT : 0 ≤ T)

variable (hlower : Real.exp (-L) ≤ level)

variable (prime power : ι → ℕ)

variable (hprime : ∀ i, (prime i).Prime)

variable (hpower : ∀ i, q i = prime i ^ power i)

variable (hJ : 2 ≤ Fintype.card J)

variable (hshell : 0 < shell)

variable (hlevel2 : level ≤ 2)

variable (hmodLog : 0 ≤ modLog)

variable (hmoduli : ∀ i ∉ K, (q i : ℝ) ≤ Real.exp modLog)

variable (hε : 0 < ε)
variable (hC : 0 ≤ C)
variable (hcount : (Fintype.card ι : ℝ) ≤ Real.exp C)
variable (hmandatory : affineMandatoryPrimes prime (ε / (2 + ε)) (affineComparisonScale ε L T C) ⊆ K)
variable (dimLog : ℝ)
variable (hdim : (Fintype.card σ : ℝ) ≤ Real.exp dimLog)
variable (hlength : ∀ k, Real.exp (modLog * (max (((affineRemovalDepth T) + (affineComparisonTail ε L T)) * ((affineComparisonMoment (affineComparisonScale ε L T C)) + 1)) (2 * (b) + (affineRemovalDepth T)) : ℕ) +
    affineComparisonAccuracyLog (b) (affineComparisonScale ε L T C) L T + dimLog + 1) ≤
    (residueIndexLength (lo k) (lo k + N k) (M.lcm (∏ i ∈ K, q i)) ((u.val k).val) : ℝ))

variable (sourceLo sourceA : Option J × σ → ℤ) (sourceN : Option J × σ → ℕ) (sourceM : ℕ)
variable (sourceNonempty : Nonempty (IntegerResidueBox sourceLo
  (fun k => sourceLo k + sourceN k) (fun _ => (sourceM : ℤ)) sourceA))
variable (w : (Option J × σ → ℤ) → ℝ)
variable (hw : ∀ z : IntegerResidueBox sourceLo (fun k => sourceLo k + sourceN k)
    (fun _ => (sourceM : ℤ)) sourceA,
  0 ≤ w (fun k => (z k).val) ∧ w (fun k => (z k).val) ≤ 1)
variable (hsourceM : 0 < sourceM)
variable (hsourceCop : ∀ i ∉ K, sourceM.Coprime (q i))
variable (sourceDimLog : ℝ)
variable (hsourceDim : (Fintype.card (Option J × σ) : ℝ) ≤ Real.exp sourceDimLog)
variable (hsourceLength : ∀ k, Real.exp (modLog *
    (max ((affineRemovalDepth T + affineComparisonTail ε L T) *
      (affineComparisonMoment (affineComparisonScale ε L T C) + 1))
      (2 * b + affineRemovalDepth T) : ℕ) +
    affineComparisonAccuracyLog
      (b)
      (affineComparisonScale ε L T C) L T + sourceDimLog + 1) ≤
    (residueIndexLength (sourceLo k) (sourceLo k + sourceN k) sourceM (sourceA k) : ℝ))

include hb hstable hupper hM hpair hcop u hg hh hL hT hlower prime power hprime hpower hJ hshell hlevel2 hmodLog hmoduli hε hC hcount hmandatory dimLog hdim hlength sourceLo sourceA sourceN sourceM sourceNonempty w hw hsourceM hsourceCop sourceDimLog hsourceDim hsourceLength

theorem residue_source_stable_affine_comparison_at_degree :
    let density := fun f => residuePrimeCoordinateDensity lo N (M.lcm (∏ i ∈ K, q i))
      (fun k => (u.val k).val) (residuePrimeCoordinateCell_lcm_nonempty lo N M a q hpair K base u)
      (fun i : {i // i ∉ K} => q i.val) f
    affineResidueTruncatedPairing (J := J) (σ := σ) (fun i : {i // i ∉ K} => q i.val)
      (lowDegreeCoordinateSets {i // i ∉ K} (b)) (residuePrimeCoordinateDensity sourceLo sourceN sourceM sourceA sourceNonempty
        (fun i : {i // i ∉ K} => q i.val) w)
      (fun z => density (fun x => (h x).re) z - (1 + ε) * level * density (fun x => (g x).re) z) ≤
      level * (1 + 2 * ε) * (Real.exp (-T)) + shell / 16 + Real.sqrt (3 * (Real.exp (-T))) * (3 + (1 + ε) * level * 3) := by
  let P := affineComparisonScale ε L T C
  let η := affineComparisonAccuracy b P L T
  let R := max ((affineRemovalDepth T + affineComparisonTail ε L T) * (affineComparisonMoment P + 1))
    (2 * b + affineRemovalDepth T)
  let μ := primeCoordinateReference (σ := Option J × σ) (fun i : {i // i ∉ K} => q i.val)
  let p := @FiniteProbabilityWeights.uniform
    (IntegerResidueBox sourceLo (fun k => sourceLo k + sourceN k) (fun _ => (sourceM : ℤ)) sourceA) _ sourceNonempty
  let F := fun z : IntegerResidueBox sourceLo (fun k => sourceLo k + sourceN k)
      (fun _ => (sourceM : ℤ)) sourceA =>
    primeCoordinateObservation (fun i : {i // i ∉ K} => q i.val) (fun k => (z k).val)
  have hscale := affineComparisonScale_bounds (ε := ε) hL hT hC
  have heta := affineComparisonAccuracy_bounds b hscale.1 hL hT hlower
  have hpair' : Pairwise (fun i k : {i // i ∉ K} => (q i.val).Coprime (q k.val)) :=
    fun i k hik => hpair (fun heq => hik (Subtype.ext heq))
  have hsrc0 := residuePrimeDensity_close_of_lengths (ι := {i // i ∉ K}) (σ := Option J × σ)
    sourceLo sourceN sourceM sourceA sourceNonempty (fun i : {i // i ∉ K} => q i.val)
    hsourceM (fun i => hsourceCop i.val i.property) hpair'
    R modLog sourceDimLog (affineComparisonAccuracyLog b P L T) η
  have he : Real.exp (-affineComparisonAccuracyLog b P L T) ≤ η := by
    unfold η affineComparisonAccuracy
    exact le_rfl
  have hsrc1 := hsrc0 hmodLog heta.2.1.le he
  have hsrc := hsrc1 (fun i => hmoduli i.val i.property) hsourceDim hsourceLength
  change ProductMarginalsClose μ (observedProductDensity μ p F (fun _ => 1)) η R at hsrc
  have hc := chosen_stable_affine_from_source_marginals_at_degree (b := b) (hb := hb)
    (Ω := IntegerResidueBox sourceLo (fun k => sourceLo k + sourceN k) (fun _ => (sourceM : ℤ)) sourceA)
    (ι := ι) (σ := σ) (J := J) (h := h) (g := g) (lo := lo) (a := a) (N := N) (M := M) (q := q)
    (ε := ε) (L := L) (T := T) (C := C) (shell := shell) (modLog := modLog)
    (level := level) (K := K) (base := base) (w := fun z => w (fun k => (z k).val))
    p F (fun _ _ => 0) (fun _ _ => 0) hw hstable hupper hM hpair hcop u hg hh hL hT hlower
  exact hc hsrc prime power hprime hpower hJ hshell hlevel2 hmodLog hmoduli hε hC
    hcount hmandatory dimLog hdim hlength

end

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

section

variable {ι σ J : Type*} [Fintype J] [Fintype ι] [LinearOrder ι] [Fintype σ]
variable {h g : (σ → ℤ) → ℂ} {lo a : σ → ℤ} {N : σ → ℕ} {M : ℕ} {q : ι → ℕ}
variable [∀ i, NeZero (q i)]
variable {ε L T C shell modLog level : ℝ} {K : Finset ι} {base : ∀ i, σ → ZMod (q i)}
variable {b : ℕ}
variable (hb : affineComparisonDegree (Fintype.card (Option J × σ)) (Fintype.card σ) ε L T C shell modLog ≤ b)

variable (hstable : ResiduePrimeCoordinateStable g lo N M a q ((affineRemovalDepth T) + (affineComparisonTail ε L T)) (affineStabilityTolerance T) K base)

variable (hupper : PrimeRefinementUpperBound h g lo N M a q ((affineRemovalDepth T) + (affineComparisonTail ε L T)) level (affineIncrementTolerance L T) (affineStabilityTolerance T) K base)

variable (hM : 0 < M)

variable (hpair : Pairwise (fun i k => (q i).Coprime (q k)))

variable (hcop : ∀ i ∉ K, M.Coprime (q i))

variable (u : ResiduePrimeCoordinateCell lo N M a q K base)

variable (hg : ∀ z ∈ translatedIntegerBox lo N, 0 ≤ (g z).re ∧ (g z).re ≤ 1)

variable (hh : ∀ z ∈ translatedIntegerBox lo N, 0 ≤ (h z).re ∧ (h z).re ≤ 1)

variable (hL : 0 ≤ L)

variable (hT : 0 ≤ T)

variable (hlower : Real.exp (-L) ≤ level)

variable (prime power : ι → ℕ)

variable (hprime : ∀ i, (prime i).Prime)

variable (hpower : ∀ i, q i = prime i ^ power i)

variable (hJ : 2 ≤ Fintype.card J)

variable (hshell : 0 < shell)

variable (hlevel2 : level ≤ 2)

variable (hmodLog : 0 ≤ modLog)

variable (hmoduli : ∀ i ∉ K, (q i : ℝ) ≤ Real.exp modLog)

variable (hε : 0 < ε)
variable (hC : 0 ≤ C)
variable (hcount : (Fintype.card ι : ℝ) ≤ Real.exp C)
variable (hmandatory : affineMandatoryPrimes prime (ε / (2 + ε)) (affineComparisonScale ε L T C) ⊆ K)
variable (dimLog : ℝ)
variable (hdim : (Fintype.card σ : ℝ) ≤ Real.exp dimLog)
variable (hlength : ∀ k, Real.exp (modLog * (max (((affineRemovalDepth T) + (affineComparisonTail ε L T)) * ((affineComparisonMoment (affineComparisonScale ε L T C)) + 1)) (2 * (b) + (affineRemovalDepth T)) : ℕ) +
    affineComparisonAccuracyLog (b) (affineComparisonScale ε L T C) L T + dimLog + 1) ≤
    (residueIndexLength (lo k) (lo k + N k) (M.lcm (∏ i ∈ K, q i)) ((u.val k).val) : ℝ))

variable (sourceLo sourceA : Option J × σ → ℤ) (sourceN : Option J × σ → ℕ) (sourceM : ℕ)
variable (sourceBase : ∀ i, Option J × σ → ZMod (q i))
variable (sourceCell : ResiduePrimeCoordinateCell sourceLo sourceN sourceM sourceA q K sourceBase)
variable (w : (Option J × σ → ℤ) → ℝ)
variable (hw : ∀ z : ResiduePrimeCoordinateCell sourceLo sourceN sourceM sourceA q K sourceBase,
  0 ≤ w (fun k => (z.val k).val) ∧ w (fun k => (z.val k).val) ≤ 1)
variable (hsourceM : 0 < sourceM)
variable (hsourceCop : ∀ i ∉ K, sourceM.Coprime (q i))
variable (sourceDimLog : ℝ)
variable (hsourceDim : (Fintype.card (Option J × σ) : ℝ) ≤ Real.exp sourceDimLog)
variable (hsourceLength : ∀ k, Real.exp (modLog *
    (max ((affineRemovalDepth T + affineComparisonTail ε L T) *
      (affineComparisonMoment (affineComparisonScale ε L T C) + 1))
      (2 * b + affineRemovalDepth T) : ℕ) +
    affineComparisonAccuracyLog
      (b)
      (affineComparisonScale ε L T C) L T + sourceDimLog + 1) ≤
    (residueIndexLength (sourceLo k) (sourceLo k + sourceN k) (sourceM.lcm (∏ i ∈ K, q i)) ((sourceCell.val k).val) : ℝ))

include hb hstable hupper hM hpair hcop u hg hh hL hT hlower prime power hprime hpower hJ hshell hlevel2 hmodLog hmoduli hε hC hcount hmandatory dimLog hdim hlength sourceLo sourceA sourceN sourceM sourceBase sourceCell w hw hsourceM hsourceCop sourceDimLog hsourceDim hsourceLength

theorem conditioned_source_stable_affine_comparison_at_degree :
    let density := fun f => residueCellOutsideDensity lo N M a q K base u f
    affineResidueTruncatedPairing (J := J) (σ := σ) (fun i : {i // i ∉ K} => q i.val)
      (lowDegreeCoordinateSets {i // i ∉ K} (b)) (residueCellOutsideDensity sourceLo sourceN sourceM sourceA q K sourceBase sourceCell w)
      (fun z => density (fun x => (h x).re) z - (1 + ε) * level * density (fun x => (g x).re) z) ≤
      level * (1 + 2 * ε) * (Real.exp (-T)) + shell / 16 + Real.sqrt (3 * (Real.exp (-T))) * (3 + (1 + ε) * level * 3) := by
  let e := residuePrimeCoordinateCell_lcmEquiv sourceLo sourceN sourceM sourceA q hpair K sourceBase sourceCell
  have hQ : 0 < sourceM.lcm (∏ i ∈ K, q i) :=
    Nat.pos_of_ne_zero (Nat.lcm_ne_zero hsourceM.ne'
      (Finset.prod_pos (fun i _ => Nat.pos_of_ne_zero (NeZero.ne (q i)))).ne')
  have hQcop : ∀ i ∉ K, (sourceM.lcm (∏ k ∈ K, q k)).Coprime (q i) :=
    fun i hi => selectedCombined_coprime_outside q hpair sourceM K hsourceCop i hi
  have hw' (z : IntegerResidueBox sourceLo (fun k => sourceLo k + sourceN k)
      (fun _ => (sourceM.lcm (∏ i ∈ K, q i) : ℤ)) (fun k => (sourceCell.val k).val)) :
      0 ≤ w (fun k => (z k).val) ∧ w (fun k => (z k).val) ≤ 1 :=
    hw (e.symm z)
  have result := residue_source_stable_affine_comparison_at_degree (b := b) (hb := hb) (ι := ι) (σ := σ) (J := J)
    (h := h) (g := g) (lo := lo) (a := a) (N := N) (M := M) (q := q)
    (ε := ε) (L := L) (T := T) (C := C) (shell := shell) (modLog := modLog)
    (level := level) (K := K) (base := base)
    (hstable := hstable) (hupper := hupper) (hM := hM) (hpair := hpair) (hcop := hcop)
    (u := u) (hg := hg) (hh := hh) (hL := hL) (hT := hT) (hlower := hlower)
    (prime := prime) (power := power) (hprime := hprime) (hpower := hpower) (hJ := hJ)
    (hshell := hshell) (hlevel2 := hlevel2) (hmodLog := hmodLog) (hmoduli := hmoduli)
    (hε := hε) (hC := hC) (hcount := hcount) (hmandatory := hmandatory)
    (dimLog := dimLog) (hdim := hdim) (hlength := hlength)
    (sourceLo := sourceLo) (sourceN := sourceN) (sourceM := sourceM.lcm (∏ i ∈ K, q i))
    (sourceA := fun k => (sourceCell.val k).val)
    (sourceNonempty := residuePrimeCoordinateCell_lcm_nonempty sourceLo sourceN sourceM sourceA q hpair K sourceBase sourceCell)
    (w := w) (hw := hw') (hsourceM := hQ) (hsourceCop := hQcop)
    (sourceDimLog := sourceDimLog) (hsourceDim := hsourceDim) (hsourceLength := hsourceLength)
  have hsrc := residueCellOutsideDensity_lcm sourceLo sourceN sourceM sourceA q hpair K sourceBase sourceCell w
  have hsiteH := residueCellOutsideDensity_lcm lo N M a q hpair K base u (fun x => (h x).re)
  have hsiteG := residueCellOutsideDensity_lcm lo N M a q hpair K base u (fun x => (g x).re)
  have htest := congrArg₂
    (fun f g : (∀ i : {i // i ∉ K}, σ → ZMod (q i.val)) → ℝ =>
      fun z => f z - (1 + ε) * level * g z) hsiteH hsiteG
  have heq := congrArg₂
    (affineResidueTruncatedPairing (J := J) (σ := σ) (fun i : {i // i ∉ K} => q i.val)
      (lowDegreeCoordinateSets {i // i ∉ K}
        (b)))
    hsrc htest
  exact heq.trans_le result

end

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

section

variable {ι σ J : Type*} [Fintype J] [Fintype ι] [LinearOrder ι] [Fintype σ]
variable {h g : (σ → ℤ) → ℂ} {lo a : σ → ℤ} {N : σ → ℕ} {M : ℕ} {q : ι → ℕ}
variable [∀ i, NeZero (q i)]
variable {ε L T C shell modLog level : ℝ} {K : Finset ι} {base : ∀ i, σ → ZMod (q i)}
variable {b : ℕ}
variable (hb : affineComparisonDegree (Fintype.card (Option J × σ)) (Fintype.card σ) ε L T C shell modLog ≤ b)

variable (hstable : ResiduePrimeCoordinateStable g lo N M a q ((affineRemovalDepth T) + (affineComparisonTail ε L T)) (affineStabilityTolerance T) K base)

variable (hupper : PrimeRefinementUpperBound h g lo N M a q ((affineRemovalDepth T) + (affineComparisonTail ε L T)) level (affineIncrementTolerance L T) (affineStabilityTolerance T) K base)

variable (hM : 0 < M)

variable (u : ResiduePrimeCoordinateCell lo N M a q K base)

variable (hg : ∀ z ∈ translatedIntegerBox lo N, 0 ≤ (g z).re ∧ (g z).re ≤ 1)

variable (hh : ∀ z ∈ translatedIntegerBox lo N, 0 ≤ (h z).re ∧ (h z).re ≤ 1)

variable (hL : 0 ≤ L)

variable (hT : 0 ≤ T)

variable (hlower : Real.exp (-L) ≤ level)

variable (prime power : ι → ℕ)

variable (hprime : ∀ i, (prime i).Prime)

variable (hpower : ∀ i, q i = prime i ^ power i)

variable (hJ : 2 ≤ Fintype.card J)

variable (hshell : 0 < shell)

variable (hlevel2 : level ≤ 2)

variable (hmodLog : 0 ≤ modLog)

variable (hmoduli : ∀ i ∉ K, (q i : ℝ) ≤ Real.exp modLog)

variable (hε : 0 < ε)
variable (hC : 0 ≤ C)
variable (hcount : (Fintype.card ι : ℝ) ≤ Real.exp C)
variable (dimLog : ℝ)
variable (hdim : (Fintype.card σ : ℝ) ≤ Real.exp dimLog)
variable (hlength : ∀ k, Real.exp (modLog * (max (((affineRemovalDepth T) + (affineComparisonTail ε L T)) * ((affineComparisonMoment (affineComparisonScale ε L T C)) + 1)) (2 * (b) + (affineRemovalDepth T)) : ℕ) +
    affineComparisonAccuracyLog (b) (affineComparisonScale ε L T C) L T + dimLog + 1) ≤
    (residueIndexLength (lo k) (lo k + N k) (M.lcm (∏ i ∈ K, q i)) ((u.val k).val) : ℝ))

variable (sourceLo sourceA : Option J × σ → ℤ) (sourceN : Option J × σ → ℕ) (sourceM : ℕ)
variable (sourceBase : ∀ i, Option J × σ → ZMod (q i))
variable (sourceCell : ResiduePrimeCoordinateCell sourceLo sourceN sourceM sourceA q K sourceBase)
variable (w : (Option J × σ → ℤ) → ℝ)
variable (hw : ∀ z : ResiduePrimeCoordinateCell sourceLo sourceN sourceM sourceA q K sourceBase,
  0 ≤ w (fun k => (z.val k).val) ∧ w (fun k => (z.val k).val) ≤ 1)
variable (hsourceM : 0 < sourceM)
variable (sourceDimLog : ℝ)
variable (hsourceDim : (Fintype.card (Option J × σ) : ℝ) ≤ Real.exp sourceDimLog)
variable (hsourceLength : ∀ k, Real.exp (modLog *
    (max ((affineRemovalDepth T + affineComparisonTail ε L T) *
      (affineComparisonMoment (affineComparisonScale ε L T C) + 1))
      (2 * b + affineRemovalDepth T) : ℕ) +
    affineComparisonAccuracyLog
      (b)
      (affineComparisonScale ε L T C) L T + sourceDimLog + 1) ≤
    (residueIndexLength (sourceLo k) (sourceLo k + sourceN k) (sourceM.lcm (∏ i ∈ K, q i)) ((sourceCell.val k).val) : ℝ))

variable (hinj : Function.Injective prime)
variable (hmask : affineInitialPrimeMask prime (ε / (2 + ε)) (affineComparisonScale ε L T C) sourceM M ⊆ K)

include hb hstable hupper hM u hg hh hL hT hlower prime power hprime hpower hJ hshell hlevel2 hmodLog hmoduli hε hC hcount dimLog hdim hlength sourceLo sourceA sourceN sourceM sourceBase sourceCell w hw hsourceM sourceDimLog hsourceDim hsourceLength hinj hmask

theorem initial_masked_affine_comparison_at_degree :
    let density := fun f => residueCellOutsideDensity lo N M a q K base u f
    affineResidueTruncatedPairing (J := J) (σ := σ) (fun i : {i // i ∉ K} => q i.val)
      (lowDegreeCoordinateSets {i // i ∉ K} (b)) (residueCellOutsideDensity sourceLo sourceN sourceM sourceA q K sourceBase sourceCell w)
      (fun z => density (fun x => (h x).re) z - (1 + ε) * level * density (fun x => (g x).re) z) ≤
      level * (1 + 2 * ε) * (Real.exp (-T)) + shell / 16 + Real.sqrt (3 * (Real.exp (-T))) * (3 + (1 + ε) * level * 3) := by
  have hpair : Pairwise (fun i k => (q i).Coprime (q k)) := by
    intro i k hik
    rw [hpower i, hpower k]
    exact selectedPrimePowers_pairwise_coprime prime power hprime hinj hik
  have hboth := affineInitialPrimeMask_outside_coprime (ι := ι) prime power hprime
    (ξ := ε / (2 + ε)) (P := affineComparisonScale ε L T C) (sourceM := sourceM) (siteM := M) K hmask
  have hcop : ∀ i ∉ K, M.Coprime (q i) := by
    intro i hi
    rw [hpower i]
    exact (hboth i hi).2
  have hsourceCop : ∀ i ∉ K, sourceM.Coprime (q i) := by
    intro i hi
    rw [hpower i]
    exact (hboth i hi).1
  have hmandatory :=
    (affineInitialPrimeMask_contains prime (ε / (2 + ε)) (affineComparisonScale ε L T C) sourceM M).1.trans hmask
  exact conditioned_source_stable_affine_comparison_at_degree (b := b) (hb := hb)
    (ι := ι) (σ := σ) (J := J) (h := h)
    (g := g) (lo := lo) (a := a) (N := N)
    (M := M) (q := q) (ε := ε) (L := L)
    (T := T) (C := C) (shell := shell) (modLog := modLog)
    (level := level) (K := K) (base := base) (hstable := hstable)
    (hupper := hupper) (hM := hM) (hpair := hpair) (hcop := hcop)
    (u := u) (hg := hg) (hh := hh) (hL := hL)
    (hT := hT) (hlower := hlower) (prime := prime) (power := power)
    (hprime := hprime) (hpower := hpower) (hJ := hJ) (hshell := hshell)
    (hlevel2 := hlevel2) (hmodLog := hmodLog) (hmoduli := hmoduli) (hε := hε)
    (hC := hC) (hcount := hcount) (hmandatory := hmandatory) (dimLog := dimLog)
    (hdim := hdim) (hlength := hlength) (sourceLo := sourceLo) (sourceN := sourceN)
    (sourceM := sourceM) (sourceA := sourceA) (sourceBase := sourceBase) (sourceCell := sourceCell)
    (w := w) (hw := hw) (hsourceM := hsourceM) (hsourceCop := hsourceCop)
    (sourceDimLog := sourceDimLog) (hsourceDim := hsourceDim) (hsourceLength := hsourceLength)

end

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.ScalarMeshCoefficientBudget
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def scalarMeshLog (gridLog inputLog accuracyLog : ℝ) : ℝ :=
  gridLog + 3 * inputLog + accuracyLog + 50

theorem scalarMeshLog_bounds {G P T : ℝ} (hG : 0 ≤ G) (hP : 0 ≤ P) (hT : 0 ≤ T) :
    0 ≤ scalarMeshLog G P T ∧ P ≤ scalarMeshLog G P T ∧ T ≤ scalarMeshLog G P T ∧
      G + 3 * P + 40 ≤ scalarMeshLog G P T ∧ 2 * P + 3 ≤ scalarMeshLog G P T := by
  unfold scalarMeshLog
  exact ⟨by positivity, by linarith, by linarith, by linarith, by linarith⟩

theorem scalarMesh_boundary_bound {n A rho c G P T : ℝ}
    (hn : 0 ≤ n) (hA : 0 ≤ A) (hrho : 0 < rho) (hc : 0 < c)
    (hG : 0 ≤ G) (hP : 0 ≤ P) (hT : 0 ≤ T)
    (hnP : n ≤ Real.exp P) (hAP : A ≤ Real.exp P)
    (hrhoG : rho⁻¹ ≤ Real.exp G) (hcP : c⁻¹ ≤ Real.exp P) :
    40 * n * A / (rho * c) ≤ Real.exp (scalarMeshLog G P T) := by
  have h40 : (40 : ℝ) ≤ Real.exp 40 := by linarith [Real.add_one_le_exp (40 : ℝ)]
  have hproduct : 40 * n * A * rho⁻¹ * c⁻¹ ≤
      Real.exp 40 * Real.exp P * Real.exp P * Real.exp G * Real.exp P := by
    gcongr
  calc
    _ = 40 * n * A * rho⁻¹ * c⁻¹ := by rw [div_eq_mul_inv, mul_inv_rev]; ring
    _ ≤ _ := hproduct
    _ = Real.exp (G + 3 * P + 40) := by simp only [← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (scalarMeshLog_bounds hG hP hT).2.2.2.1

theorem scalarMesh_movement_bound {d C B G P T : ℝ}
    (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hG : 0 ≤ G) (hP : 0 ≤ P) (hT : 0 ≤ T)
    (hdP : d ≤ Real.exp P) (hCP : C ≤ Real.exp P) (hBP : B ≤ Real.exp P) :
    1 + d * (C + B) ≤ Real.exp (scalarMeshLog G P T) := by
  have hmul : d * (C + B) ≤ Real.exp P * (Real.exp P + Real.exp P) := by gcongr
  have h1 : 1 ≤ Real.exp (2 * P) := Real.one_le_exp_iff.mpr (by linarith)
  have h3 : (3 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
  have heq : Real.exp P * (Real.exp P + Real.exp P) = 2 * Real.exp (2 * P) := by
    rw [show 2 * P = P + P by ring, Real.exp_add]; ring
  rw [heq] at hmul
  calc
    _ ≤ 3 * Real.exp (2 * P) := by linarith
    _ ≤ Real.exp 3 * Real.exp (2 * P) := mul_le_mul_of_nonneg_right h3 (Real.exp_nonneg _)
    _ = Real.exp (2 * P + 3) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (scalarMeshLog_bounds hG hP hT).2.2.2.2

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AdaptiveCouplingComparison
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
  {μ : ∀ i, FiniteProbabilityWeights (X i)} {ν : ∀ i, FiniteProbabilityWeights (Y i)}
  (c : ∀ i, FiniteProbabilityCoupling (μ i) (ν i))

theorem productTruncatedPairing_sum_left {α : Type*} (s : Finset α) (D : Finset (Finset ι))
    (w : α → (∀ i, X i) → ℝ) (f : (∀ i, Y i) → ℝ) :
    productTruncatedPairing c D (fun x => ∑ a ∈ s, w a x) f =
      ∑ a ∈ s, productTruncatedPairing c D (w a) f := by
  simp only [productTruncatedPairing, productCouplingPairing, productANOVATruncation_sum,
    Finset.sum_mul, FiniteProbabilityWeights.mean_sum]

theorem productAtomTruncatedPairing_sum_source (D : Finset (Finset ι)) (I : Finset ι)
    (baseX : ∀ i, X i) (y : ∀ i, Y i) (w : (∀ i, X i) → ℝ) (f : (∀ i, Y i) → ℝ) :
    (∑ a : ∀ i : I, X i.val,
      productAtomTruncatedPairing c D I (productSubtypePoint I a baseX) y w f) =
      productTruncatedPairing c D w (fun z => productFiberIndicator I y z * f z) := by
  change (∑ a : ∀ i : I, X i.val,
    productTruncatedPairing c D (fun z => productFiberIndicator I (productSubtypePoint I a baseX) z * w z)
      (fun z => productFiberIndicator I y z * f z)) = _
  rw [← productTruncatedPairing_sum_left]
  have hw : (fun z => ∑ a : ∀ i : I, X i.val,
      productFiberIndicator I (productSubtypePoint I a baseX) z * w z) = w :=
    funext (fun z => productFiberIndicator_partition I baseX w z)
  rw [hw]

theorem productTruncatedPairing_leaf_partition (tree : CoordinateDecisionTree ι Y)
    (D : Finset (Finset ι)) (I : Finset ι) (baseX : ∀ i, X i) (baseY : ∀ i, Y i)
    (w : (∀ i, X i) → ℝ) (f : (∀ i, Y i) → ℝ) :
    productTruncatedPairing c D w (fun y => productFiberIndicator I baseY y * f y) =
      ∑ leaf ∈ CoordinateDecisionTree.leafCylinders tree I baseY,
        ∑ a : ∀ i : leaf.1, X i.val,
          productAtomTruncatedPairing c D leaf.1 (productSubtypePoint leaf.1 a baseX)
            (leaf.assignment baseY) w f := by
  symm
  simp_rw [productAtomTruncatedPairing_sum_source]
  rw [← productTruncatedPairing_sum_right]
  apply congrArg (productTruncatedPairing c D w)
  funext y
  exact CoordinateDecisionTree.leafCylinders_partition tree I baseY f y

theorem productTruncatedPairing_leaf_partition_empty (tree : CoordinateDecisionTree ι Y)
    (D : Finset (Finset ι)) (baseX : ∀ i, X i) (baseY : ∀ i, Y i)
    (w : (∀ i, X i) → ℝ) (f : (∀ i, Y i) → ℝ) :
    productTruncatedPairing c D w f =
      ∑ leaf ∈ CoordinateDecisionTree.leafCylinders tree ∅ baseY,
        ∑ a : ∀ i : leaf.1, X i.val,
          productAtomTruncatedPairing c D leaf.1 (productSubtypePoint leaf.1 a baseX)
            (leaf.assignment baseY) w f := by
  simpa [productFiberIndicator] using productTruncatedPairing_leaf_partition c tree D ∅ baseX baseY w f

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
  {μ : ∀ i, FiniteProbabilityWeights (X i)} {ν : ∀ i, FiniteProbabilityWeights (Y i)}
  (c : ∀ i, FiniteProbabilityCoupling (μ i) (ν i))

noncomputable def adaptiveLeafPairMass (baseX : ∀ i, X i) (baseY : ∀ i, Y i)
    (z : Σ leaf : ProductCylinder Y, ∀ i : leaf.1, X i.val) : ℝ :=
  productCouplingAtomMass c z.1.1 (productSubtypePoint z.1.1 z.2 baseX) (z.1.assignment baseY)

theorem adaptiveLeafPairMass_sum (tree : CoordinateDecisionTree ι Y) (I : Finset ι)
    (baseX : ∀ i, X i) (baseY : ∀ i, Y i) :
    (∑ z ∈ CoordinateDecisionTree.leafSourceAssignments X tree I baseY,
      adaptiveLeafPairMass c baseX baseY z) =
      productFiberMass (FiniteProbabilityWeights.pi ν).weight I baseY := by
  simp only [CoordinateDecisionTree.leafSourceAssignments, Finset.sum_sigma, adaptiveLeafPairMass,
    productCouplingAtomMass_sum_left]
  exact CoordinateDecisionTree.leafCylinders_mass_sum tree I baseY (FiniteProbabilityWeights.pi ν).weight

theorem adaptiveLeafPairMass_sum_empty (tree : CoordinateDecisionTree ι Y)
    (baseX : ∀ i, X i) (baseY : ∀ i, Y i) :
    (∑ z ∈ CoordinateDecisionTree.leafSourceAssignments X tree ∅ baseY,
      adaptiveLeafPairMass c baseX baseY z) = 1 := by
  rw [adaptiveLeafPairMass_sum, productFiberMass_empty, (FiniteProbabilityWeights.pi ν).total]

noncomputable def adaptiveLeafCouplingWeights (tree : CoordinateDecisionTree ι Y)
    (baseX : ∀ i, X i) (baseY : ∀ i, Y i) :
    FiniteProbabilityWeights (CoordinateDecisionTree.leafSourceAssignments X tree ∅ baseY) where
  weight z := adaptiveLeafPairMass c baseX baseY z.val
  nonneg z := productCouplingAtomMass_nonneg c _ _ _
  total := by
    rw [Finset.sum_coe_sort]
    exact adaptiveLeafPairMass_sum_empty c tree baseX baseY

theorem adaptiveLeafCouplingWeights_mean (tree : CoordinateDecisionTree ι Y)
    (baseX : ∀ i, X i) (baseY : ∀ i, Y i)
    (F : (Σ leaf : ProductCylinder Y, ∀ i : leaf.1, X i.val) → ℝ) :
    (adaptiveLeafCouplingWeights c tree baseX baseY).mean (fun z => F z.val) =
      ∑ z ∈ CoordinateDecisionTree.leafSourceAssignments X tree ∅ baseY,
        adaptiveLeafPairMass c baseX baseY z * F z := by
  unfold FiniteProbabilityWeights.mean
  exact Finset.sum_coe_sort (CoordinateDecisionTree.leafSourceAssignments X tree ∅ baseY)
    (fun z => adaptiveLeafPairMass c baseX baseY z * F z)

theorem productTruncatedPairing_leaf_sigma (tree : CoordinateDecisionTree ι Y)
    (D : Finset (Finset ι)) (baseX : ∀ i, X i) (baseY : ∀ i, Y i)
    (w : (∀ i, X i) → ℝ) (f : (∀ i, Y i) → ℝ) :
    productTruncatedPairing c D w f =
      ∑ z ∈ CoordinateDecisionTree.leafSourceAssignments X tree ∅ baseY,
        productAtomTruncatedPairing c D z.1.1 (productSubtypePoint z.1.1 z.2 baseX)
          (z.1.assignment baseY) w f := by
  rw [CoordinateDecisionTree.leafSourceAssignments, Finset.sum_sigma]
  exact productTruncatedPairing_leaf_partition_empty c tree D baseX baseY w f

theorem productTruncatedPairing_leaf_bound (tree : CoordinateDecisionTree ι Y)
    (D : Finset (Finset ι)) (baseX : ∀ i, X i) (baseY : ∀ i, Y i)
    (w : (∀ i, X i) → ℝ) (f : (∀ i, Y i) → ℝ)
    (factor error : (Σ leaf : ProductCylinder Y, ∀ i : leaf.1, X i.val) → ℝ) (R : ℝ)
    (hbound : ∀ z ∈ CoordinateDecisionTree.leafSourceAssignments X tree ∅ baseY,
      productAtomTruncatedPairing c D z.1.1 (productSubtypePoint z.1.1 z.2 baseX)
        (z.1.assignment baseY) w f ≤ adaptiveLeafPairMass c baseX baseY z * factor z * R + error z) :
    productTruncatedPairing c D w f ≤
      (adaptiveLeafCouplingWeights c tree baseX baseY).mean (fun z => factor z.val) * R +
        ∑ z ∈ CoordinateDecisionTree.leafSourceAssignments X tree ∅ baseY, error z := by
  rw [productTruncatedPairing_leaf_sigma c tree D baseX baseY w f, adaptiveLeafCouplingWeights_mean]
  calc
    _ ≤ ∑ z ∈ CoordinateDecisionTree.leafSourceAssignments X tree ∅ baseY,
        (adaptiveLeafPairMass c baseX baseY z * factor z * R + error z) := Finset.sum_le_sum hbound
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
  {μ : ∀ i, FiniteProbabilityWeights (X i)} {ν : ∀ i, FiniteProbabilityWeights (Y i)}
  (c : ∀ i, FiniteProbabilityCoupling (μ i) (ν i))

theorem adaptive_atom_comparison_total (tree : CoordinateDecisionTree ι Y)
    (baseX : ∀ i, X i) (baseY : ∀ i, Y i)
    {Good : Finset ι → (∀ i, Y i) → Prop} {d A B : ℕ}
    (htree : CoordinateDecisionTree.Valid Good ∅ baseY tree d) (hA : d ≤ A)
    (w : (∀ i, X i) → ℝ) (f : (∀ i, Y i) → ℝ)
    (sourceRatio siteRatio error : (Σ leaf : ProductCylinder Y, ∀ i : leaf.1, X i.val) → ℝ)
    {P V W κ shell R : ℝ} (hP : 0 ≤ P) (hV : 0 ≤ V) (hW : 0 ≤ W)
    (hcount : (Fintype.card ι : ℝ) ≤ Real.exp P)
    (hX : ∀ i, (Fintype.card (X i) : ℝ) ≤ Real.exp V)
    (hY : ∀ i, (Fintype.card (Y i) : ℝ) ≤ Real.exp W)
    (hs0 : ∀ z ∈ CoordinateDecisionTree.leafSourceAssignments X tree ∅ baseY, 0 ≤ sourceRatio z)
    (ht0 : ∀ z ∈ CoordinateDecisionTree.leafSourceAssignments X tree ∅ baseY, 0 ≤ siteRatio z)
    (hs : ∀ z ∈ CoordinateDecisionTree.leafSourceAssignments X tree ∅ baseY,
      sourceRatio z ≤ Real.exp ((z.1.1.card : ℝ) * V))
    (ht : ∀ z ∈ CoordinateDecisionTree.leafSourceAssignments X tree ∅ baseY,
      siteRatio z ≤ Real.exp ((z.1.1.card : ℝ) * W))
    (herror : ∀ z ∈ CoordinateDecisionTree.leafSourceAssignments X tree ∅ baseY,
      |error z| ≤ (2 : ℝ) ^ z.1.1.card *
        (κ ^ (B - z.1.1.card) * (sourceRatio z * 3) * (siteRatio z * 3)))
    (hbound : ∀ z ∈ CoordinateDecisionTree.leafSourceAssignments X tree ∅ baseY,
      productAtomTruncatedPairing c (lowDegreeCoordinateSets ι B) z.1.1
        (productSubtypePoint z.1.1 z.2 baseX) (z.1.assignment baseY) w f ≤
          adaptiveLeafPairMass c baseX baseY z * (sourceRatio z * siteRatio z) * R + error z)
    (hκ0 : 0 ≤ κ) (hκhalf : κ ≤ 1 / 2) (hshell : 0 < shell)
    (hB : A + CyclicCrootSisask.spectralIterations shell
      ((A : ℝ) * (V + W + 1) + 4 + (A : ℝ) * (P + V + W + 1)) ≤ B) :
    productTruncatedPairing c (lowDegreeCoordinateSets ι B) w f ≤
      (adaptiveLeafCouplingWeights c tree baseX baseY).mean
        (fun z => sourceRatio z.val * siteRatio z.val) * R + shell / 16 := by
  let U := CoordinateDecisionTree.leafSourceAssignments X tree ∅ baseY
  have hA' : (∅ : Finset ι).card + d ≤ A := by simpa only [Finset.card_empty, zero_add] using hA
  have hn (z) (hz : z ∈ U) : z.1.1.card ≤ A :=
    (htree.leaf_card_le z.1 ((CoordinateDecisionTree.mem_leafSourceAssignments X tree ∅ baseY z).mp hz)).trans hA'
  have hU := htree.leafSourceAssignments_card_le_exp X hA' hP hV hW hcount hX hY
  have herr := initial_conditioning_shell_sum_small U (fun z => z.1.1.card)
    sourceRatio siteRatio error A B hV hW hn hs0 ht0 hs ht herror hU hκ0 hκhalf hshell hB
  have hraw := productTruncatedPairing_leaf_bound c tree (lowDegreeCoordinateSets ι B)
    baseX baseY w f (fun z => sourceRatio z * siteRatio z) error R hbound
  have hsum : (∑ z ∈ U, error z) ≤ ∑ z ∈ U, |error z| :=
    Finset.sum_le_sum (fun z _ => le_abs_self (error z))
  exact hraw.trans (by linarith only [hsum, herr])

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AffineMaskedInitialShell
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

variable {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (a : σ → ℤ)
    (hne : Nonempty (IntegerResidueBox lo (fun k => lo k + N k) (fun _ => (M : ℤ)) a))
    (q : ι → ℕ) [∀ i, NeZero (q i)]
    (hpair : Pairwise (fun i k => (q i).Coprime (q k)))
    (K : Finset ι) (base : ∀ i, σ → ZMod (q i))
    (u : ResiduePrimeCoordinateCell lo N M a q K base)

include hpair u

theorem residuePrimeCoordinateDensity_fixed (f : (σ → ℤ) → ℝ)
    (x : ∀ i, σ → ZMod (q i)) (hx : ∀ i ∈ K, x i = base i) :
    residuePrimeCoordinateDensity lo N M a hne q f x =
      residuePrimeCoordinateMassRatio lo N M a q K base *
        residueCellOutsideDensity lo N M a q K base u f (fun i => x i.val) := by
  have hcover : K ∪ (Finset.univ : Finset {i // i ∉ K}).image Subtype.val = Finset.univ := by
    ext i
    by_cases hi : i ∈ K
    · simp [hi]
    · simp only [Finset.mem_union, hi, false_or, Finset.mem_image, Finset.mem_univ, iff_true]
      exact ⟨⟨i, hi⟩, trivial, rfl⟩
  have h := residuePrimeCoordinateDensity_conditional_outside lo N M a hne q hpair K base u f
    (Finset.univ : Finset {i // i ∉ K}) x hx
  rw [hcover, productConditionalMean_univ, productConditionalMean_univ] at h
  rw [residueCellOutsideDensity_lcm lo N M a q hpair K base u f]
  exact h

theorem residuePrimeCoordinateDensity_section (f : (σ → ℤ) → ℝ) (x : ∀ i, σ → ZMod (q i)) :
    productSectionAverage (primeCoordinateReference (σ := σ) q) K K base
      (residuePrimeCoordinateDensity lo N M a hne q f) x =
      residuePrimeCoordinateMassRatio lo N M a q K base *
        residueCellOutsideDensity lo N M a q K base u f (fun i => x i.val) := by
  have hx : ∀ i ∈ K, productCoordinateMix K base x i = base i := by
    intro i hi
    simp only [productCoordinateMix, hi, ite_true]
  have hout : (fun i : {i // i ∉ K} => productCoordinateMix K base x i.val) = (fun i : {i // i ∉ K} => x i.val) := by
    funext i
    simp only [productCoordinateMix, i.property, ite_false]
  rw [productSectionAverage_eq_conditionalMean _ K K (Finset.Subset.refl K)]
  simp only [Finset.union_compl, productConditionalMean_univ]
  rw [residuePrimeCoordinateDensity_fixed lo N M a hne q hpair K base u f _ hx, hout]

omit hne hpair in
theorem residuePrimeCoordinateMassRatio_pos : 0 < residuePrimeCoordinateMassRatio lo N M a q K base := by
  let : Nonempty (ResiduePrimeCoordinateCell lo N M a q K base) := ⟨u⟩
  let : Nonempty (IntegerResidueBox lo (fun k => lo k + N k) (fun _ => (M : ℤ)) a) := ⟨u.val⟩
  have hp : 0 < ∏ i ∈ K, q i := Finset.prod_pos (fun i _ => Nat.pos_of_ne_zero (NeZero.ne (q i)))
  rw [residuePrimeCoordinateMassRatio_eq_count]
  positivity

theorem residuePrimeCoordinateDensity_normalized_section (f : (σ → ℤ) → ℝ)
    (x : ∀ i, σ → ZMod (q i)) :
    (residuePrimeCoordinateMassRatio lo N M a q K base)⁻¹ *
      productSectionAverage (primeCoordinateReference (σ := σ) q) K K base
        (residuePrimeCoordinateDensity lo N M a hne q f) x =
      residueCellOutsideDensity lo N M a q K base u f (fun i => x i.val) := by
  rw [residuePrimeCoordinateDensity_section lo N M a hne q hpair K base u f x,
    ← mul_assoc, inv_mul_cancel₀ (residuePrimeCoordinateMassRatio_pos lo N M a q K base u).ne', one_mul]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem residuePrimeCoordinateMassRatio_le_prime_product {ι σ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (a : σ → ℤ) (q : ι → ℕ) [∀ i, NeZero (q i)]
    (K : Finset ι) (base : ∀ i, σ → ZMod (q i))
    (u : ResiduePrimeCoordinateCell lo N M a q K base) :
    residuePrimeCoordinateMassRatio lo N M a q K base ≤ ((∏ i ∈ K, q i : ℕ) : ℝ) ^ Fintype.card σ := by
  let : Nonempty (IntegerResidueBox lo (fun k => lo k + N k) (fun _ => (M : ℤ)) a) := ⟨u.val⟩
  have hB : (0 : ℝ) < Fintype.card (IntegerResidueBox lo (fun k => lo k + N k) (fun _ => (M : ℤ)) a) := by
    exact_mod_cast Fintype.card_pos
  have hcard : (Fintype.card (ResiduePrimeCoordinateCell lo N M a q K base) : ℝ) ≤
      Fintype.card (IntegerResidueBox lo (fun k => lo k + N k) (fun _ => (M : ℤ)) a) :=
    Nat.cast_le.mpr (Fintype.card_subtype_le _)
  have hratio : (Fintype.card (ResiduePrimeCoordinateCell lo N M a q K base) : ℝ) /
      Fintype.card (IntegerResidueBox lo (fun k => lo k + N k) (fun _ => (M : ℤ)) a) ≤ 1 := by
    apply (div_le_iff₀ hB).mpr
    simpa only [one_mul] using hcard
  rw [residuePrimeCoordinateMassRatio_eq_count, mul_div_assoc]
  exact mul_le_of_le_one_right (by positivity) hratio

theorem residuePrimeCoordinateMassRatio_le_exp {ι σ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (a : σ → ℤ) (q : ι → ℕ) [∀ i, NeZero (q i)]
    (K : Finset ι) (base : ∀ i, σ → ZMod (q i))
    (u : ResiduePrimeCoordinateCell lo N M a q K base) (modLog : ℝ)
    (hmoduli : ∀ i, (q i : ℝ) ≤ Real.exp modLog) :
    residuePrimeCoordinateMassRatio lo N M a q K base ≤
      Real.exp ((K.card : ℝ) * Fintype.card σ * modLog) := by
  have hprod := primeCoordinateProduct_le_exp q K modLog hmoduli
  calc
    _ ≤ ((∏ i ∈ K, q i : ℕ) : ℝ) ^ Fintype.card σ :=
      residuePrimeCoordinateMassRatio_le_prime_product lo N M a q K base u
    _ ≤ (Real.exp (modLog * K.card)) ^ Fintype.card σ :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hprod _
    _ = _ := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem residuePrimeCoordinateDensity_section_norm {ι σ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (a : σ → ℤ)
    (hne : Nonempty (IntegerResidueBox lo (fun k => lo k + N k) (fun _ => (M : ℤ)) a))
    (q : ι → ℕ) [∀ i, NeZero (q i)] (hpair : Pairwise (fun i k => (q i).Coprime (q k)))
    (K : Finset ι) (base : ∀ i, σ → ZMod (q i))
    (u : ResiduePrimeCoordinateCell lo N M a q K base) (f : (σ → ℤ) → ℝ) (B : ℕ) :
    Real.sqrt (productANOVAEnergy (primeCoordinateReference (σ := σ) q) (lowDegreeCoordinateSets ι B)
      (productSectionAverage (primeCoordinateReference (σ := σ) q) K K base
        (residuePrimeCoordinateDensity lo N M a hne q f))) =
      residuePrimeCoordinateMassRatio lo N M a q K base *
        Real.sqrt (productANOVAEnergy (primeCoordinateReference (σ := σ) (fun i : {i // i ∉ K} => q i.val))
          (lowDegreeCoordinateSets {i // i ∉ K} B) (residueCellOutsideDensity lo N M a q K base u f)) := by
  have hs := funext (residuePrimeCoordinateDensity_section lo N M a hne q hpair K base u f)
  rw [hs, sqrt_productANOVAEnergy_smul,
    productANOVAEnergy_outside (primeCoordinateReference (σ := σ) q) K base B,
    abs_of_nonneg (residuePrimeCoordinateMassRatio_pos lo N M a q K base u).le]
  rfl

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem residueSectionPairing_core {ι σ τ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    (loX : σ → ℤ) (NX : σ → ℕ) (MX : ℕ) (aX : σ → ℤ)
    (hneX : Nonempty (IntegerResidueBox loX (fun k => loX k + NX k) (fun _ => (MX : ℤ)) aX))
    (loY : τ → ℤ) (NY : τ → ℕ) (MY : ℕ) (aY : τ → ℤ)
    (hneY : Nonempty (IntegerResidueBox loY (fun k => loY k + NY k) (fun _ => (MY : ℤ)) aY))
    (q : ι → ℕ) [∀ i, NeZero (q i)] (hpair : Pairwise (fun i k => (q i).Coprime (q k)))
    (K : Finset ι) (baseX : ∀ i, σ → ZMod (q i)) (baseY : ∀ i, τ → ZMod (q i))
    (uX : ResiduePrimeCoordinateCell loX NX MX aX q K baseX)
    (uY : ResiduePrimeCoordinateCell loY NY MY aY q K baseY)
    (c : ∀ i, FiniteProbabilityCoupling (primeCoordinateReference (σ := σ) q i) (primeCoordinateReference (σ := τ) q i))
    (w : (σ → ℤ) → ℝ) (f : (τ → ℤ) → ℝ) (B : ℕ) :
    productTruncatedPairing c (conditioningCoreSupports K B)
      (productSectionAverage (primeCoordinateReference (σ := σ) q) K K baseX (residuePrimeCoordinateDensity loX NX MX aX hneX q w))
      (productSectionAverage (primeCoordinateReference (σ := τ) q) K K baseY (residuePrimeCoordinateDensity loY NY MY aY hneY q f)) =
      residuePrimeCoordinateMassRatio loX NX MX aX q K baseX * residuePrimeCoordinateMassRatio loY NY MY aY q K baseY *
        productTruncatedPairing (fun i : {i // i ∉ K} => c i.val)
          (lowDegreeCoordinateSets {i // i ∉ K} (B - K.card))
          (residueCellOutsideDensity loX NX MX aX q K baseX uX w)
          (residueCellOutsideDensity loY NY MY aY q K baseY uY f) := by
  have hx := funext (residuePrimeCoordinateDensity_section loX NX MX aX hneX q hpair K baseX uX w)
  have hy := funext (residuePrimeCoordinateDensity_section loY NY MY aY hneY q hpair K baseY uY f)
  rw [hx, hy, productTruncatedPairing_smul, productTruncatedPairing_outside_core c K baseX baseY B]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem residue_initial_conditioning_shell {ι σ τ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    (loX : σ → ℤ) (NX : σ → ℕ) (MX : ℕ) (aX : σ → ℤ)
    (hneX : Nonempty (IntegerResidueBox loX (fun k => loX k + NX k) (fun _ => (MX : ℤ)) aX))
    (loY : τ → ℤ) (NY : τ → ℕ) (MY : ℕ) (aY : τ → ℤ)
    (hneY : Nonempty (IntegerResidueBox loY (fun k => loY k + NY k) (fun _ => (MY : ℤ)) aY))
    (q : ι → ℕ) [∀ i, NeZero (q i)] (hpair : Pairwise (fun i k => (q i).Coprime (q k)))
    (K : Finset ι) (baseX : ∀ i, σ → ZMod (q i)) (baseY : ∀ i, τ → ZMod (q i))
    (uX : ResiduePrimeCoordinateCell loX NX MX aX q K baseX)
    (uY : ResiduePrimeCoordinateCell loY NY MY aY q K baseY)
    (kernel : ∀ i, (σ → ZMod (q i)) → FiniteProbabilityWeights (τ → ZMod (q i)))
    (C : ι → ℝ) (hC : ∀ i, 0 ≤ C i)
    (hbound : ∀ i (f : (τ → ZMod (q i)) → ℝ), (primeCoordinateReference (σ := τ) q i).mean f = 0 →
      (primeCoordinateReference (σ := σ) q i).mean (fun x => (kernel i x).mean f ^ 2) ≤
        C i * (primeCoordinateReference (σ := τ) q i).mean (fun y => f y ^ 2))
    (hmean : ∀ i (f : (τ → ZMod (q i)) → ℝ),
      (primeCoordinateReference (σ := σ) q i).mean (fun x => (kernel i x).mean f) =
        (primeCoordinateReference (σ := τ) q i).mean f)
    (w : (σ → ℤ) → ℝ) (f : (τ → ℤ) → ℝ) (B : ℕ) (hKB : K.card ≤ B)
    {κ sourceNorm siteNorm : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hcap : ∀ i ∉ K, C i ≤ κ ^ 2)
    (hsourceNorm : Real.sqrt (productANOVAEnergy
      (primeCoordinateReference (σ := σ) (fun i : {i // i ∉ K} => q i.val))
      (lowDegreeCoordinateSets {i // i ∉ K} B) (residueCellOutsideDensity loX NX MX aX q K baseX uX w)) ≤ sourceNorm)
    (hsiteNorm : Real.sqrt (productANOVAEnergy
      (primeCoordinateReference (σ := τ) (fun i : {i // i ∉ K} => q i.val))
      (lowDegreeCoordinateSets {i // i ∉ K} B) (residueCellOutsideDensity loY NY MY aY q K baseY uY f)) ≤ siteNorm) :
    let c := fun i => FiniteProbabilityCoupling.ofKernel (primeCoordinateReference (σ := σ) q i)
      (primeCoordinateReference (σ := τ) q i) (kernel i) (hmean i)
    |productAtomTruncatedPairing c (lowDegreeCoordinateSets ι B) K baseX baseY
        (residuePrimeCoordinateDensity loX NX MX aX hneX q w) (residuePrimeCoordinateDensity loY NY MY aY hneY q f) -
      productCouplingAtomMass c K baseX baseY *
        (residuePrimeCoordinateMassRatio loX NX MX aX q K baseX * residuePrimeCoordinateMassRatio loY NY MY aY q K baseY *
          productTruncatedPairing (fun i : {i // i ∉ K} => c i.val)
            (lowDegreeCoordinateSets {i // i ∉ K} (B - K.card))
            (residueCellOutsideDensity loX NX MX aX q K baseX uX w)
            (residueCellOutsideDensity loY NY MY aY q K baseY uY f))| ≤
      (2 : ℝ) ^ K.card * (κ ^ (B - K.card) *
        (residuePrimeCoordinateMassRatio loX NX MX aX q K baseX * sourceNorm) *
        (residuePrimeCoordinateMassRatio loY NY MY aY q K baseY * siteNorm)) := by
  let μ := primeCoordinateReference (σ := σ) q
  let ν := primeCoordinateReference (σ := τ) q
  let c := fun i => FiniteProbabilityCoupling.ofKernel (μ i) (ν i) (kernel i) (hmean i)
  have hx : Real.sqrt (productANOVAEnergy μ (lowDegreeCoordinateSets ι B)
      (productSectionAverage μ K K baseX (residuePrimeCoordinateDensity loX NX MX aX hneX q w))) ≤
      residuePrimeCoordinateMassRatio loX NX MX aX q K baseX * sourceNorm := by
    rw [residuePrimeCoordinateDensity_section_norm loX NX MX aX hneX q hpair K baseX uX w B]
    exact mul_le_mul_of_nonneg_left hsourceNorm (residuePrimeCoordinateMassRatio_pos loX NX MX aX q K baseX uX).le
  have hy : Real.sqrt (productANOVAEnergy ν (lowDegreeCoordinateSets ι B)
      (productSectionAverage ν K K baseY (residuePrimeCoordinateDensity loY NY MY aY hneY q f))) ≤
      residuePrimeCoordinateMassRatio loY NY MY aY q K baseY * siteNorm := by
    rw [residuePrimeCoordinateDensity_section_norm loY NY MY aY hneY q hpair K baseY uY f B]
    exact mul_le_mul_of_nonneg_left hsiteNorm (residuePrimeCoordinateMassRatio_pos loY NY MY aY q K baseY uY).le
  have hshell := productKernel_conditioning_shell_of_truncated μ ν kernel C hC hbound hmean K B hKB
    hκ0 hκ1 hcap baseX baseY
    (residuePrimeCoordinateDensity loX NX MX aX hneX q w) (residuePrimeCoordinateDensity loY NY MY aY hneY q f) hx hy
  change |productAtomTruncatedPairing c (lowDegreeCoordinateSets ι B) K baseX baseY
      (residuePrimeCoordinateDensity loX NX MX aX hneX q w) (residuePrimeCoordinateDensity loY NY MY aY hneY q f) -
    productCouplingAtomMass c K baseX baseY * productTruncatedPairing c (conditioningCoreSupports K B)
      (productSectionAverage μ K K baseX (residuePrimeCoordinateDensity loX NX MX aX hneX q w))
      (productSectionAverage ν K K baseY (residuePrimeCoordinateDensity loY NY MY aY hneY q f))| ≤ _ at hshell
  rw [residueSectionPairing_core loX NX MX aX hneX loY NY MY aY hneY q hpair K baseX baseY uX uY c w f B] at hshell
  exact hshell

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem residue_initial_conditioning_shell_of_lengths {ι σ τ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    (loX : σ → ℤ) (NX : σ → ℕ) (MX : ℕ) (aX : σ → ℤ)
    (hneX : Nonempty (IntegerResidueBox loX (fun k => loX k + NX k) (fun _ => (MX : ℤ)) aX))
    (loY : τ → ℤ) (NY : τ → ℕ) (MY : ℕ) (aY : τ → ℤ)
    (hneY : Nonempty (IntegerResidueBox loY (fun k => loY k + NY k) (fun _ => (MY : ℤ)) aY))
    (q : ι → ℕ) [∀ i, NeZero (q i)] (hpair : Pairwise (fun i k => (q i).Coprime (q k)))
    (K : Finset ι) (baseX : ∀ i, σ → ZMod (q i)) (baseY : ∀ i, τ → ZMod (q i))
    (uX : ResiduePrimeCoordinateCell loX NX MX aX q K baseX)
    (uY : ResiduePrimeCoordinateCell loY NY MY aY q K baseY)
    (kernel : ∀ i, (σ → ZMod (q i)) → FiniteProbabilityWeights (τ → ZMod (q i)))
    (C : ι → ℝ) (hC : ∀ i, 0 ≤ C i)
    (hbound : ∀ i (f : (τ → ZMod (q i)) → ℝ), (primeCoordinateReference (σ := τ) q i).mean f = 0 →
      (primeCoordinateReference (σ := σ) q i).mean (fun x => (kernel i x).mean f ^ 2) ≤
        C i * (primeCoordinateReference (σ := τ) q i).mean (fun y => f y ^ 2))
    (hmean : ∀ i (f : (τ → ZMod (q i)) → ℝ),
      (primeCoordinateReference (σ := σ) q i).mean (fun x => (kernel i x).mean f) =
        (primeCoordinateReference (σ := τ) q i).mean f)
    (w : (σ → ℤ) → ℝ) (f : (τ → ℤ) → ℝ) (B : ℕ) (hKB : K.card ≤ B)
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hcap : ∀ i ∉ K, C i ≤ κ ^ 2)
    (hMX : 0 < MX) (hMY : 0 < MY)
    (hcopX : ∀ i ∉ K, MX.Coprime (q i)) (hcopY : ∀ i ∉ K, MY.Coprime (q i))
    (hw : ∀ z : ResiduePrimeCoordinateCell loX NX MX aX q K baseX,
      0 ≤ w (fun k => (z.val k).val) ∧ w (fun k => (z.val k).val) ≤ 1)
    (hf : ∀ z : ResiduePrimeCoordinateCell loY NY MY aY q K baseY,
      0 ≤ f (fun k => (z.val k).val) ∧ f (fun k => (z.val k).val) ≤ 1)
    (P modLog dimX dimY : ℝ) (hP : 0 ≤ P) (hmodLog : 0 ≤ modLog)
    (hcount : (Fintype.card ι : ℝ) ≤ Real.exp P)
    (hmoduli : ∀ i ∉ K, (q i : ℝ) ≤ Real.exp modLog)
    (hdimX : (Fintype.card σ : ℝ) ≤ Real.exp dimX) (hdimY : (Fintype.card τ : ℝ) ≤ Real.exp dimY)
    (hlengthX : ∀ k, Real.exp (modLog * (2 * B : ℕ) + affineComparisonAccuracyLog B P 0 0 + dimX + 1) ≤
      (residueIndexLength (loX k) (loX k + NX k) (MX.lcm (∏ i ∈ K, q i)) ((uX.val k).val) : ℝ))
    (hlengthY : ∀ k, Real.exp (modLog * (2 * B : ℕ) + affineComparisonAccuracyLog B P 0 0 + dimY + 1) ≤
      (residueIndexLength (loY k) (loY k + NY k) (MY.lcm (∏ i ∈ K, q i)) ((uY.val k).val) : ℝ)) :
    let c := fun i => FiniteProbabilityCoupling.ofKernel (primeCoordinateReference (σ := σ) q i)
      (primeCoordinateReference (σ := τ) q i) (kernel i) (hmean i)
    |productAtomTruncatedPairing c (lowDegreeCoordinateSets ι B) K baseX baseY
        (residuePrimeCoordinateDensity loX NX MX aX hneX q w) (residuePrimeCoordinateDensity loY NY MY aY hneY q f) -
      productCouplingAtomMass c K baseX baseY *
        (residuePrimeCoordinateMassRatio loX NX MX aX q K baseX * residuePrimeCoordinateMassRatio loY NY MY aY q K baseY *
          productTruncatedPairing (fun i : {i // i ∉ K} => c i.val)
            (lowDegreeCoordinateSets {i // i ∉ K} (B - K.card))
            (residueCellOutsideDensity loX NX MX aX q K baseX uX w)
            (residueCellOutsideDensity loY NY MY aY q K baseY uY f))| ≤
      (2 : ℝ) ^ K.card * (κ ^ (B - K.card) *
        (residuePrimeCoordinateMassRatio loX NX MX aX q K baseX * 3) *
        (residuePrimeCoordinateMassRatio loY NY MY aY q K baseY * 3)) := by
  have hx := residueCellOutsideDensity_norm_of_lengths (ι := ι) (σ := σ)
    loX NX MX aX q hMX hpair K baseX hcopX uX w hw B P modLog dimX hP hmodLog hcount hmoduli hdimX hlengthX
  have hy := residueCellOutsideDensity_norm_of_lengths (ι := ι) (σ := τ)
    loY NY MY aY q hMY hpair K baseY hcopY uY f hf B P modLog dimY hP hmodLog hcount hmoduli hdimY hlengthY
  exact residue_initial_conditioning_shell loX NX MX aX hneX loY NY MY aY hneY q hpair K baseX baseY uX uY
    kernel C hC hbound hmean w f B hKB hκ0 hκ1 hcap hx hy

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem residue_initial_conditioning_shell_small {ι σ τ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    (loX : σ → ℤ) (NX : σ → ℕ) (MX : ℕ) (aX : σ → ℤ)
    (hneX : Nonempty (IntegerResidueBox loX (fun k => loX k + NX k) (fun _ => (MX : ℤ)) aX))
    (loY : τ → ℤ) (NY : τ → ℕ) (MY : ℕ) (aY : τ → ℤ)
    (hneY : Nonempty (IntegerResidueBox loY (fun k => loY k + NY k) (fun _ => (MY : ℤ)) aY))
    (q : ι → ℕ) [∀ i, NeZero (q i)] (hpair : Pairwise (fun i k => (q i).Coprime (q k)))
    (K : Finset ι) (baseX : ∀ i, σ → ZMod (q i)) (baseY : ∀ i, τ → ZMod (q i))
    (uX : ResiduePrimeCoordinateCell loX NX MX aX q K baseX)
    (uY : ResiduePrimeCoordinateCell loY NY MY aY q K baseY)
    (kernel : ∀ i, (σ → ZMod (q i)) → FiniteProbabilityWeights (τ → ZMod (q i)))
    (C : ι → ℝ) (hC : ∀ i, 0 ≤ C i)
    (hbound : ∀ i (f : (τ → ZMod (q i)) → ℝ), (primeCoordinateReference (σ := τ) q i).mean f = 0 →
      (primeCoordinateReference (σ := σ) q i).mean (fun x => (kernel i x).mean f ^ 2) ≤
        C i * (primeCoordinateReference (σ := τ) q i).mean (fun y => f y ^ 2))
    (hmean : ∀ i (f : (τ → ZMod (q i)) → ℝ),
      (primeCoordinateReference (σ := σ) q i).mean (fun x => (kernel i x).mean f) =
        (primeCoordinateReference (σ := τ) q i).mean f)
    (w : (σ → ℤ) → ℝ) (f : (τ → ℤ) → ℝ) (B : ℕ)
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκhalf : κ ≤ 1 / 2) (hcap : ∀ i ∉ K, C i ≤ κ ^ 2)
    (hMX : 0 < MX) (hMY : 0 < MY)
    (hcopX : ∀ i ∉ K, MX.Coprime (q i)) (hcopY : ∀ i ∉ K, MY.Coprime (q i))
    (hw : ∀ z : ResiduePrimeCoordinateCell loX NX MX aX q K baseX,
      0 ≤ w (fun k => (z.val k).val) ∧ w (fun k => (z.val k).val) ≤ 1)
    (hf : ∀ z : ResiduePrimeCoordinateCell loY NY MY aY q K baseY,
      0 ≤ f (fun k => (z.val k).val) ∧ f (fun k => (z.val k).val) ≤ 1)
    (P modLog dimX dimY : ℝ) (hP : 0 ≤ P) (hmodLog : 0 ≤ modLog)
    (hcount : (Fintype.card ι : ℝ) ≤ Real.exp P)
    (hmoduli : ∀ i, (q i : ℝ) ≤ Real.exp modLog)
    (hdimX : (Fintype.card σ : ℝ) ≤ Real.exp dimX) (hdimY : (Fintype.card τ : ℝ) ≤ Real.exp dimY)
    (hlengthX : ∀ k, Real.exp (modLog * (2 * B : ℕ) + affineComparisonAccuracyLog B P 0 0 + dimX + 1) ≤
      (residueIndexLength (loX k) (loX k + NX k) (MX.lcm (∏ i ∈ K, q i)) ((uX.val k).val) : ℝ))
    (hlengthY : ∀ k, Real.exp (modLog * (2 * B : ℕ) + affineComparisonAccuracyLog B P 0 0 + dimY + 1) ≤
      (residueIndexLength (loY k) (loY k + NY k) (MY.lcm (∏ i ∈ K, q i)) ((uY.val k).val) : ℝ))
    (shell : ℝ) (hshell : 0 < shell)
    (hB : K.card + CyclicCrootSisask.spectralIterations shell
      ((K.card : ℝ) * ((Fintype.card σ : ℝ) * modLog + (Fintype.card τ : ℝ) * modLog + 1) + 4) ≤ B) :
    let c := fun i => FiniteProbabilityCoupling.ofKernel (primeCoordinateReference (σ := σ) q i)
      (primeCoordinateReference (σ := τ) q i) (kernel i) (hmean i)
    |productAtomTruncatedPairing c (lowDegreeCoordinateSets ι B) K baseX baseY
        (residuePrimeCoordinateDensity loX NX MX aX hneX q w) (residuePrimeCoordinateDensity loY NY MY aY hneY q f) -
      productCouplingAtomMass c K baseX baseY *
        (residuePrimeCoordinateMassRatio loX NX MX aX q K baseX * residuePrimeCoordinateMassRatio loY NY MY aY q K baseY *
          productTruncatedPairing (fun i : {i // i ∉ K} => c i.val)
            (lowDegreeCoordinateSets {i // i ∉ K} (B - K.card))
            (residueCellOutsideDensity loX NX MX aX q K baseX uX w)
            (residueCellOutsideDensity loY NY MY aY q K baseY uY f))| ≤ shell / 16 := by
  have hsmallX : residuePrimeCoordinateMassRatio loX NX MX aX q K baseX ≤
      Real.exp ((K.card : ℝ) * ((Fintype.card σ : ℝ) * modLog)) := by
    simpa only [mul_assoc] using residuePrimeCoordinateMassRatio_le_exp loX NX MX aX q K baseX uX modLog hmoduli
  have hsmallY : residuePrimeCoordinateMassRatio loY NY MY aY q K baseY ≤
      Real.exp ((K.card : ℝ) * ((Fintype.card τ : ℝ) * modLog)) := by
    simpa only [mul_assoc] using residuePrimeCoordinateMassRatio_le_exp loY NY MY aY q K baseY uY modLog hmoduli
  have hbudget := initial_conditioning_error_small K.card B
    (residuePrimeCoordinateMassRatio_pos loX NX MX aX q K baseX uX).le
    (residuePrimeCoordinateMassRatio_pos loY NY MY aY q K baseY uY).le
    hsmallX hsmallY hκ0 hκhalf hshell hB
  have hresult := residue_initial_conditioning_shell_of_lengths
    loX NX MX aX hneX loY NY MY aY hneY q hpair K baseX baseY uX uY kernel C hC hbound hmean
    w f B (by omega) hκ0 (by linarith) hcap hMX hMY hcopX hcopY hw hf P modLog dimX dimY hP hmodLog
    hcount (fun i _ => hmoduli i) hdimX hdimY hlengthX hlengthY
  exact hresult.trans hbudget

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem affine_period_initial_conditioning_shell_small {ι J σ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype J] [Fintype σ]
    (loX : (Option J × σ) → ℤ) (NX : (Option J × σ) → ℕ) (MX : ℕ) (aX : (Option J × σ) → ℤ)
    (hneX : Nonempty (IntegerResidueBox loX (fun k => loX k + NX k) (fun _ => (MX : ℤ)) aX))
    (loY : σ → ℤ) (NY : σ → ℕ) (MY : ℕ) (aY : σ → ℤ)
    (hneY : Nonempty (IntegerResidueBox loY (fun k => loY k + NY k) (fun _ => (MY : ℤ)) aY))
    (q : ι → ℕ) [∀ i, NeZero (q i)] (hpair : Pairwise (fun i k => (q i).Coprime (q k)))
    (K : Finset ι) (baseX : ∀ i, (Option J × σ) → ZMod (q i)) (baseY : ∀ i, σ → ZMod (q i))
    (uX : ResiduePrimeCoordinateCell loX NX MX aX q K baseX)
    (uY : ResiduePrimeCoordinateCell loY NY MY aY q K baseY)
    (D : ℕ) (a : J → ℤ) (hDcop : ∀ i ∉ K, D.Coprime (q i))
    (prime power : ι → ℕ) (hprime : ∀ i, (prime i).Prime)
    (hpower : ∀ i, q i = prime i ^ power i) (hJ : 2 ≤ Fintype.card J)
    (w : ((Option J × σ) → ℤ) → ℝ) (f : (σ → ℤ) → ℝ) (B : ℕ)
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκhalf : κ ≤ 1 / 2) (hlarge : ∀ i ∉ K, (prime i : ℝ)⁻¹ ≤ κ)
    (hMX : 0 < MX) (hMY : 0 < MY)
    (hcopX : ∀ i ∉ K, MX.Coprime (q i)) (hcopY : ∀ i ∉ K, MY.Coprime (q i))
    (hw : ∀ z : ResiduePrimeCoordinateCell loX NX MX aX q K baseX,
      0 ≤ w (fun k => (z.val k).val) ∧ w (fun k => (z.val k).val) ≤ 1)
    (hf : ∀ z : ResiduePrimeCoordinateCell loY NY MY aY q K baseY,
      0 ≤ f (fun k => (z.val k).val) ∧ f (fun k => (z.val k).val) ≤ 1)
    (P modLog dimX dimY : ℝ) (hP : 0 ≤ P) (hmodLog : 0 ≤ modLog)
    (hcount : (Fintype.card ι : ℝ) ≤ Real.exp P)
    (hmoduli : ∀ i, (q i : ℝ) ≤ Real.exp modLog)
    (hdimX : (Fintype.card (Option J × σ) : ℝ) ≤ Real.exp dimX) (hdimY : (Fintype.card σ : ℝ) ≤ Real.exp dimY)
    (hlengthX : ∀ k, Real.exp (modLog * (2 * B : ℕ) + affineComparisonAccuracyLog B P 0 0 + dimX + 1) ≤
      (residueIndexLength (loX k) (loX k + NX k) (MX.lcm (∏ i ∈ K, q i)) ((uX.val k).val) : ℝ))
    (hlengthY : ∀ k, Real.exp (modLog * (2 * B : ℕ) + affineComparisonAccuracyLog B P 0 0 + dimY + 1) ≤
      (residueIndexLength (loY k) (loY k + NY k) (MY.lcm (∏ i ∈ K, q i)) ((uY.val k).val) : ℝ))
    (shell : ℝ) (hshell : 0 < shell)
    (hB : K.card + CyclicCrootSisask.spectralIterations shell
      ((K.card : ℝ) * ((Fintype.card (Option J × σ) : ℝ) * modLog + (Fintype.card σ : ℝ) * modLog + 1) + 4) ≤ B) :
    let c := affinePeriodProductCoupling (σ := σ) q D a
    |productAtomTruncatedPairing c (lowDegreeCoordinateSets ι B) K baseX baseY
        (residuePrimeCoordinateDensity loX NX MX aX hneX q w) (residuePrimeCoordinateDensity loY NY MY aY hneY q f) -
      productCouplingAtomMass c K baseX baseY *
        (residuePrimeCoordinateMassRatio loX NX MX aX q K baseX * residuePrimeCoordinateMassRatio loY NY MY aY q K baseY *
          affineResidueTruncatedPairing (J := J) (σ := σ) (fun i : {i // i ∉ K} => q i.val)
            (lowDegreeCoordinateSets {i // i ∉ K} (B - K.card))
            (residueCellOutsideDensity loX NX MX aX q K baseX uX w)
            (residueCellOutsideDensity loY NY MY aY q K baseY uY f))| ≤ shell / 16 := by
  let kernel := fun i => affineSampleParameterKernel (I := σ) (affinePeriodParameterLaw (q := q i) D a)
  let C := fun i => if i ∈ K then (1 : ℝ) else κ ^ 2
  have hC (i : ι) : 0 ≤ C i := by
    dsimp only [C]
    split_ifs <;> positivity
  have hbound := affinePeriodParameterKernel_centered_sq (σ := σ) q D a K prime power
    hprime hpower hDcop hκ0 hJ hlarge
  have hmean := fun i => affineSampleParameterKernel_preserves_mean (I := σ)
    (affinePeriodParameterLaw (q := q i) D a)
  have hcap (i : ι) (hi : i ∉ K) : C i ≤ κ ^ 2 := by simp only [C, ite_eq_right hi, le_refl]
  have hresult := residue_initial_conditioning_shell_small
    loX NX MX aX hneX loY NY MY aY hneY q hpair K baseX baseY uX uY
    kernel C hC hbound hmean w f B hκ0 hκhalf hcap hMX hMY hcopX hcopY hw hf
    P modLog dimX dimY hP hmodLog hcount hmoduli hdimX hdimY hlengthX hlengthY shell hshell hB
  change
    |productAtomTruncatedPairing (affinePeriodProductCoupling (σ := σ) q D a) (lowDegreeCoordinateSets ι B) K baseX baseY
        (residuePrimeCoordinateDensity loX NX MX aX hneX q w) (residuePrimeCoordinateDensity loY NY MY aY hneY q f) -
      productCouplingAtomMass (affinePeriodProductCoupling (σ := σ) q D a) K baseX baseY *
        (residuePrimeCoordinateMassRatio loX NX MX aX q K baseX * residuePrimeCoordinateMassRatio loY NY MY aY q K baseY *
          productTruncatedPairing (fun i : {i // i ∉ K} => affinePeriodProductCoupling (σ := σ) q D a i.val)
            (lowDegreeCoordinateSets {i // i ∉ K} (B - K.card))
            (residueCellOutsideDensity loX NX MX aX q K baseX uX w)
            (residueCellOutsideDensity loY NY MY aY q K baseY uY f))| ≤ shell / 16 at hresult
  rw [affinePeriodProductCoupling_outside q D a K hDcop] at hresult
  exact hresult

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem affine_masked_initial_conditioning_shell_small {ι J σ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype J] [Fintype σ]
    (loX : (Option J × σ) → ℤ) (NX : (Option J × σ) → ℕ) (MX : ℕ) (aX : (Option J × σ) → ℤ)
    (hneX : Nonempty (IntegerResidueBox loX (fun k => loX k + NX k) (fun _ => (MX : ℤ)) aX))
    (loY : σ → ℤ) (NY : σ → ℕ) (MY : ℕ) (aY : σ → ℤ)
    (hneY : Nonempty (IntegerResidueBox loY (fun k => loY k + NY k) (fun _ => (MY : ℤ)) aY))
    (q : ι → ℕ) [∀ i, NeZero (q i)]
    (K : Finset ι) (baseX : ∀ i, (Option J × σ) → ZMod (q i)) (baseY : ∀ i, σ → ZMod (q i))
    (uX : ResiduePrimeCoordinateCell loX NX MX aX q K baseX)
    (uY : ResiduePrimeCoordinateCell loY NY MY aY q K baseY)
    (D : ℕ) (a : J → ℤ)
    (prime power : ι → ℕ) (hprime : ∀ i, (prime i).Prime)
    (hpower : ∀ i, q i = prime i ^ power i) (hinj : Function.Injective prime) (hJ : 2 ≤ Fintype.card J)
    (w : ((Option J × σ) → ℤ) → ℝ) (f : (σ → ℤ) → ℝ) (B : ℕ)
    (hMX : 0 < MX) (hMY : 0 < MY)
    (hw : ∀ z : ResiduePrimeCoordinateCell loX NX MX aX q K baseX,
      0 ≤ w (fun k => (z.val k).val) ∧ w (fun k => (z.val k).val) ≤ 1)
    (hf : ∀ z : ResiduePrimeCoordinateCell loY NY MY aY q K baseY,
      0 ≤ f (fun k => (z.val k).val) ∧ f (fun k => (z.val k).val) ≤ 1)
    (P modLog dimX dimY : ℝ) (hP : 0 ≤ P) (hmodLog : 0 ≤ modLog)
    (ξ : ℝ) (hξ : 0 < ξ) (hmask : affineSamplerPrimeMask prime ξ P MX MY D ⊆ K)
    (hcount : (Fintype.card ι : ℝ) ≤ Real.exp P)
    (hmoduli : ∀ i, (q i : ℝ) ≤ Real.exp modLog)
    (hdimX : (Fintype.card (Option J × σ) : ℝ) ≤ Real.exp dimX) (hdimY : (Fintype.card σ : ℝ) ≤ Real.exp dimY)
    (hlengthX : ∀ k, Real.exp (modLog * (2 * B : ℕ) + affineComparisonAccuracyLog B P 0 0 + dimX + 1) ≤
      (residueIndexLength (loX k) (loX k + NX k) (MX.lcm (∏ i ∈ K, q i)) ((uX.val k).val) : ℝ))
    (hlengthY : ∀ k, Real.exp (modLog * (2 * B : ℕ) + affineComparisonAccuracyLog B P 0 0 + dimY + 1) ≤
      (residueIndexLength (loY k) (loY k + NY k) (MY.lcm (∏ i ∈ K, q i)) ((uY.val k).val) : ℝ))
    (shell : ℝ) (hshell : 0 < shell)
    (hB : K.card + CyclicCrootSisask.spectralIterations shell
      ((K.card : ℝ) * ((Fintype.card (Option J × σ) : ℝ) * modLog + (Fintype.card σ : ℝ) * modLog + 1) + 4) ≤ B) :
    let c := affinePeriodProductCoupling (σ := σ) q D a
    |productAtomTruncatedPairing c (lowDegreeCoordinateSets ι B) K baseX baseY
        (residuePrimeCoordinateDensity loX NX MX aX hneX q w) (residuePrimeCoordinateDensity loY NY MY aY hneY q f) -
      productCouplingAtomMass c K baseX baseY *
        (residuePrimeCoordinateMassRatio loX NX MX aX q K baseX * residuePrimeCoordinateMassRatio loY NY MY aY q K baseY *
          affineResidueTruncatedPairing (J := J) (σ := σ) (fun i : {i // i ∉ K} => q i.val)
            (lowDegreeCoordinateSets {i // i ∉ K} (B - K.card))
            (residueCellOutsideDensity loX NX MX aX q K baseX uX w)
            (residueCellOutsideDensity loY NY MY aY q K baseY uY f))| ≤ shell / 16 := by
  have hpair : Pairwise (fun i k => (q i).Coprime (q k)) := by
    intro i k hik
    rw [hpower i, hpower k]
    exact selectedPrimePowers_pairwise_coprime prime power hprime hinj hik
  have houtside := affineSamplerPrimeMask_outside prime power hprime hP K hmask
  have hcopX (i : ι) (hi : i ∉ K) : MX.Coprime (q i) := by
    rw [hpower i]
    exact (houtside i hi).1
  have hcopY (i : ι) (hi : i ∉ K) : MY.Coprime (q i) := by
    rw [hpower i]
    exact (houtside i hi).2.1
  have hDcop (i : ι) (hi : i ∉ K) : D.Coprime (q i) := by
    rw [hpower i]
    exact (houtside i hi).2.2.1
  have hlarge (i : ι) (hi : i ∉ K) : (prime i : ℝ)⁻¹ ≤ affineComparisonContraction ξ P :=
    (houtside i hi).2.2.2
  have hκ := affineComparisonContraction_bounds hξ hP
  exact affine_period_initial_conditioning_shell_small
    loX NX MX aX hneX loY NY MY aY hneY q hpair K baseX baseY uX uY
    D a hDcop prime power hprime hpower hJ w f B hκ.1.le hκ.2.1 hlarge
    hMX hMY hcopX hcopY hw hf P modLog dimX dimY hP hmodLog hcount hmoduli
    hdimX hdimY hlengthX hlengthY shell hshell hB

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.GlobalCutoffAffineComparison
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

section

variable {ι σ J : Type*} [Fintype J] [Fintype ι] [LinearOrder ι] [Fintype σ]
variable {h g : (σ → ℤ) → ℂ} {lo a : σ → ℤ} {N : σ → ℕ} {M : ℕ} {q : ι → ℕ}
variable [∀ i, NeZero (q i)]
variable {ε L T C shell modLog level : ℝ} {K : Finset ι} {base : ∀ i, σ → ZMod (q i)}
variable {A B : ℕ}
variable (hKcard : K.card ≤ A)
variable (hB : A + affineComparisonDegree (Fintype.card (Option J × σ)) (Fintype.card σ) ε L T C shell modLog ≤ B)

variable (hstable : ResiduePrimeCoordinateStable g lo N M a q ((affineRemovalDepth T) + (affineComparisonTail ε L T)) (affineStabilityTolerance T) K base)

variable (hupper : PrimeRefinementUpperBound h g lo N M a q ((affineRemovalDepth T) + (affineComparisonTail ε L T)) level (affineIncrementTolerance L T) (affineStabilityTolerance T) K base)

variable (hM : 0 < M)

variable (u : ResiduePrimeCoordinateCell lo N M a q K base)

variable (hg : ∀ z ∈ translatedIntegerBox lo N, 0 ≤ (g z).re ∧ (g z).re ≤ 1)

variable (hh : ∀ z ∈ translatedIntegerBox lo N, 0 ≤ (h z).re ∧ (h z).re ≤ 1)

variable (hL : 0 ≤ L)

variable (hT : 0 ≤ T)

variable (hlower : Real.exp (-L) ≤ level)

variable (prime power : ι → ℕ)

variable (hprime : ∀ i, (prime i).Prime)

variable (hpower : ∀ i, q i = prime i ^ power i)

variable (hJ : 2 ≤ Fintype.card J)

variable (hshell : 0 < shell)

variable (hlevel2 : level ≤ 2)

variable (hmodLog : 0 ≤ modLog)

variable (hmoduli : ∀ i ∉ K, (q i : ℝ) ≤ Real.exp modLog)

variable (hε : 0 < ε)
variable (hC : 0 ≤ C)
variable (hcount : (Fintype.card ι : ℝ) ≤ Real.exp C)
variable (dimLog : ℝ)
variable (hdim : (Fintype.card σ : ℝ) ≤ Real.exp dimLog)
variable (hlength : ∀ k, Real.exp (affineComparisonLengthLog B ε L T C modLog dimLog) ≤
    (residueIndexLength (lo k) (lo k + N k) (M.lcm (∏ i ∈ K, q i)) ((u.val k).val) : ℝ))

variable (sourceLo sourceA : Option J × σ → ℤ) (sourceN : Option J × σ → ℕ) (sourceM : ℕ)
variable (sourceBase : ∀ i, Option J × σ → ZMod (q i))
variable (sourceCell : ResiduePrimeCoordinateCell sourceLo sourceN sourceM sourceA q K sourceBase)
variable (w : (Option J × σ → ℤ) → ℝ)
variable (hw : ∀ z : ResiduePrimeCoordinateCell sourceLo sourceN sourceM sourceA q K sourceBase,
  0 ≤ w (fun k => (z.val k).val) ∧ w (fun k => (z.val k).val) ≤ 1)
variable (hsourceM : 0 < sourceM)
variable (sourceDimLog : ℝ)
variable (hsourceDim : (Fintype.card (Option J × σ) : ℝ) ≤ Real.exp sourceDimLog)
variable (hsourceLength : ∀ k, Real.exp (affineComparisonLengthLog B ε L T C modLog sourceDimLog) ≤
    (residueIndexLength (sourceLo k) (sourceLo k + sourceN k) (sourceM.lcm (∏ i ∈ K, q i)) ((sourceCell.val k).val) : ℝ))

variable (hinj : Function.Injective prime)
variable (hmask : affineInitialPrimeMask prime (ε / (2 + ε)) (affineComparisonScale ε L T C) sourceM M ⊆ K)

include hKcard hB hstable hupper hM u hg hh hL hT hlower prime power hprime hpower hJ hshell hlevel2 hmodLog hmoduli hε hC hcount dimLog hdim hlength sourceLo sourceA sourceN sourceM sourceBase sourceCell w hw hsourceM sourceDimLog hsourceDim hsourceLength hinj hmask

theorem global_cutoff_masked_affine_comparison :
    let density := fun f => residueCellOutsideDensity lo N M a q K base u f
    affineResidueTruncatedPairing (J := J) (σ := σ) (fun i : {i // i ∉ K} => q i.val)
      (lowDegreeCoordinateSets {i // i ∉ K} (B - K.card)) (residueCellOutsideDensity sourceLo sourceN sourceM sourceA q K sourceBase sourceCell w)
      (fun z => density (fun x => (h x).re) z - (1 + ε) * level * density (fun x => (g x).re) z) ≤
      level * (1 + 2 * ε) * (Real.exp (-T)) + shell / 16 + Real.sqrt (3 * (Real.exp (-T))) * (3 + (1 + ε) * level * 3) := by
  have hP := (affineComparisonScale_bounds (ε := ε) hL hT hC).1
  have hdegree := affineGlobalCutoff_outside hKcard hB
  have hlength' (k : σ) : Real.exp (affineComparisonLengthLog (B - K.card) ε L T C modLog dimLog) ≤
      (residueIndexLength (lo k) (lo k + N k) (M.lcm (∏ i ∈ K, q i)) ((u.val k).val) : ℝ) :=
    (Real.exp_le_exp.mpr (affineComparisonLengthLog_mono_degree hdegree.2.1 hP hmodLog)).trans (hlength k)
  have hsourceLength' (k : Option J × σ) :
      Real.exp (affineComparisonLengthLog (B - K.card) ε L T C modLog sourceDimLog) ≤
      (residueIndexLength (sourceLo k) (sourceLo k + sourceN k) (sourceM.lcm (∏ i ∈ K, q i)) ((sourceCell.val k).val) : ℝ) :=
    (Real.exp_le_exp.mpr (affineComparisonLengthLog_mono_degree hdegree.2.1 hP hmodLog)).trans (hsourceLength k)
  exact initial_masked_affine_comparison_at_degree (b := B - K.card) (hb := hdegree.1)
    (ι := ι) (σ := σ) (J := J) (h := h) (g := g) (lo := lo) (a := a) (N := N)
    (M := M) (q := q) (ε := ε) (L := L) (T := T) (C := C) (shell := shell)
    (modLog := modLog) (level := level) (K := K) (base := base)
    (hstable := hstable) (hupper := hupper) (hM := hM) (u := u) (hg := hg) (hh := hh)
    (hL := hL) (hT := hT) (hlower := hlower) (prime := prime) (power := power)
    (hprime := hprime) (hpower := hpower) (hJ := hJ) (hshell := hshell) (hlevel2 := hlevel2)
    (hmodLog := hmodLog) (hmoduli := hmoduli) (hε := hε) (hC := hC) (hcount := hcount)
    (dimLog := dimLog) (hdim := hdim) (hlength := hlength')
    (sourceLo := sourceLo) (sourceA := sourceA) (sourceN := sourceN) (sourceM := sourceM)
    (sourceBase := sourceBase) (sourceCell := sourceCell) (w := w) (hw := hw)
    (hsourceM := hsourceM) (sourceDimLog := sourceDimLog) (hsourceDim := hsourceDim)
    (hsourceLength := hsourceLength') (hinj := hinj) (hmask := hmask)

end

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.OriginalParameterReferenceBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem affineReferenceInput_le_original_power (epsilon : ℝ) {U p : ℝ} {d : ℕ}
    (hp : 2 ≤ p) (hU : 0 ≤ U) (hUp : U ≤ (p + 2) ^ d) :
    affineReferenceInput epsilon U ≤ (p + 2) ^ ((d + 4) * (affineReferencePower epsilon + 1)) := by
  have hbase : 1 ≤ p + 2 := by linarith
  have hpow : 1 ≤ (p + 2) ^ d := one_le_pow₀ hbase
  have h80 : (80 : ℝ) ≤ (p + 2) ^ 4 := by
    calc
      80 ≤ (4 : ℝ) ^ 4 := by norm_num
      _ ≤ (p + 2) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
  have hscale : 20 * (U + 3) ≤ (p + 2) ^ (d + 4) := by
    calc
      _ ≤ 80 * (p + 2) ^ d := by nlinarith
      _ ≤ (p + 2) ^ 4 * (p + 2) ^ d :=
        mul_le_mul_of_nonneg_right h80 (by positivity)
      _ = _ := by rw [pow_add]; ring
  calc
    _ ≤ (20 * (U + 3)) ^ (affineReferencePower epsilon + 1) :=
      affineReferenceInput_le_envelope epsilon hU
    _ ≤ ((p + 2) ^ (d + 4)) ^ (affineReferencePower epsilon + 1) :=
      pow_le_pow_left₀ (by positivity) hscale _
    _ = _ := by rw [pow_mul]

theorem affineCommonReferenceBudget_le_original_power (E : ℕ) (epsilon : ℝ) {U p : ℝ} {d : ℕ}
    (hp : 2 ≤ p) (hU : 0 ≤ U) (hUp : U ≤ (p + 2) ^ d) :
    affineCommonReferenceBudget E epsilon U ≤
      (p + 2) ^ (((d + 4) * (affineReferencePower epsilon + 1) + 1) * E + 1) := by
  let k := (d + 4) * (affineReferencePower epsilon + 1)
  have href : affineReferenceInput epsilon U ≤ (p + 2) ^ k :=
    affineReferenceInput_le_original_power epsilon hp hU hUp
  have hbase : 1 ≤ p + 2 := by linarith
  have hpow : 1 ≤ (p + 2) ^ k := one_le_pow₀ hbase
  have hsum : affineReferenceInput epsilon U + 2 ≤ (p + 2) ^ (k + 1) := by
    rw [pow_succ]
    nlinarith
  have hnonneg : 0 ≤ affineReferenceInput epsilon U + 2 := by
    linarith [(affineReferenceInput_bounds epsilon hU).1]
  change 2 * (affineReferenceInput epsilon U + 2) ^ E ≤ (p + 2) ^ ((k + 1) * E + 1)
  calc
    _ ≤ 2 * ((p + 2) ^ (k + 1)) ^ E :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnonneg hsum E) (by norm_num)
    _ = 2 * (p + 2) ^ ((k + 1) * E) := by rw [pow_mul]
    _ ≤ (p + 2) ^ ((k + 1) * E) * (p + 2) := by
      nlinarith [pow_nonneg (by linarith : 0 ≤ p + 2) ((k + 1) * E)]
    _ = _ := by rw [pow_succ]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.ScalarInitialPolynomialBudget
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def scalarInitialReferencePolynomial (d A : ℕ) : Polynomial ℕ :=
  let X := Polynomial.X
  let P := Polynomial.C A * (X + 1)
  let M := Polynomial.C (d + 1) * X
  let D := Polynomial.C d
  let input := M * (P + 3) + X * P + 2 * (X + 1) + P + 1
  let Z := 4 * (6 * input + P + 3 * D + 10) + 2 * P + 10
  let row := (16 + 4 * D) * Z + 16 * D + 48
  let error := Z + row + X * (row + 6 * Z + 12)
  let G := 2 * (30 + 2 * X * Z + 2 * X + error + X * (5 * Z + 11) + 10 * Z + 4 * (2 + D)) + 2
  G + Z + P + M + X + D + 2 * (3 * X + 10) + X + 20

theorem scalarInitialReferenceInput_le_polynomial (m n d A : ℕ) {p : ℝ}
    (hp : 0 ≤ p) (hm : (m : ℝ) ≤ (d + 1 : ℝ) * p) (hn : (n : ℝ) ≤ p) :
    scalarInitialReferenceInput m n d p ((A : ℝ) * (p + 1)) ≤
      (scalarInitialReferencePolynomial d A).eval₂ (Nat.castRingHom ℝ) p := by
  simp [scalarInitialReferenceInput, scalarInitialReferencePolynomial,
    replacementCommonInputLog, replacementCutoffInputLog, physicalReplacementInputLog,
    physicalPairCoefficientLog, smoothPairErrorLog, smoothPairRowErrorLog, scalarTransferTail]
  gcongr

theorem exists_scalarInitialReferenceInput_power_bound (d A : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (m n : ℕ) (p : ℝ), 0 ≤ p →
      (m : ℝ) ≤ (d + 1 : ℝ) * p → (n : ℝ) ≤ p →
      scalarInitialReferenceInput m n d p ((A : ℝ) * (p + 1)) ≤ (p + 2) ^ C := by
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_fixed_power_budget (scalarInitialReferencePolynomial d A)
  refine ⟨C, hC, ?_⟩
  intro m n p hp hm hn
  exact (scalarInitialReferenceInput_le_polynomial m n d A hp hm hn).trans (hbound p hp)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.ScalarThresholdPolynomial
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def scalarThresholdPolynomial : Polynomial ℕ :=
  let X := Polynomial.X
  let b := 1024 * (X + 3) ^ 3
  let row := (16 + 4 * X) * X + 16 * X + 48
  let error := X + row + X * (row + 6 * X + 12)
  let coeff := 30 + 2 * X * X + 2 * X + error + X * (5 * X + 11) + 10 * X + 4 * (2 + X)
  let mean := 2 * (b * (X + 2) + 2) + 4 + 2 * X * X + X * (5 * X + 11) + X
  let replacement := 2 * coeff + 2 * mean + (2 * b + 2) * X + 20
  let accuracy := 3 * X + (b * (X + 2) + 1) + 10
  let cell := 65536 * (X + 3) ^ 4 + X * b + accuracy + X + 1
  let mesh := X + 3 * (X + 1) + accuracy + 50
  X + X + 2 * (3 * X + 10) + 2 * replacement + X + X + 4 * mesh + 2 * cell + 2 * X + 100

theorem scalarCombinedLogThreshold_le_polynomial (n d b : ℕ)
    {p P0 Z G U common refCost : ℝ} (hcommon : 0 ≤ common) (hZ : 0 ≤ Z)
    (hp : p ≤ common) (hP0 : P0 ≤ common) (hZC : Z ≤ common) (hG : G ≤ common) (hU : U ≤ common)
    (hn : (n : ℝ) ≤ common) (hd : (d : ℝ) ≤ common) (href : refCost ≤ common)
    (hb : (b : ℝ) ≤ 1024 * (common + 3) ^ 3) :
    scalarCombinedLogThreshold n d b p P0 Z G refCost
      (scalarTransferCellLog common b p Z U)
      (scalarMeshLog G (P0 + 1) (scalarTransferAccuracyLog b p Z)) ≤
      scalarThresholdPolynomial.eval₂ (Nat.castRingHom ℝ) common := by
  simp [scalarThresholdPolynomial, scalarCombinedLogThreshold, scalarTransferCellLog,
    scalarMeshLog, scalarTransferAccuracyLog, scalarTransferCapLog, scalarTransferTail,
    physicalReplacementThresholdLog, physicalPairCoefficientLog, physicalPairMeanLog,
    smoothPairErrorLog, smoothPairRowErrorLog, Polynomial.eval₂_pow]
  gcongr

theorem exists_scalarCombinedLogThreshold_common_power :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (n d b : ℕ) (p P0 Z G U common refCost : ℝ),
    0 ≤ common → 0 ≤ Z → p ≤ common → P0 ≤ common → Z ≤ common → G ≤ common → U ≤ common →
    (n : ℝ) ≤ common → (d : ℝ) ≤ common → refCost ≤ common →
    (b : ℝ) ≤ 1024 * (common + 3) ^ 3 →
    scalarCombinedLogThreshold n d b p P0 Z G refCost
      (scalarTransferCellLog common b p Z U)
      (scalarMeshLog G (P0 + 1) (scalarTransferAccuracyLog b p Z)) ≤ (common + 2) ^ C := by
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_fixed_power_budget scalarThresholdPolynomial
  refine ⟨C, hC, ?_⟩
  intro n d b p P0 Z G U common refCost hcommon hZ hp hP0 hZC hG hU hn hd href hb
  exact (scalarCombinedLogThreshold_le_polynomial n d b hcommon hZ hp hP0 hZC hG hU hn hd href hb).trans
    (hbound common hcommon)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RetainedPhysicalDifference
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

theorem weighted_double_expect_sub_smul {X T : Type*} [Fintype X] [Fintype T]
    (w : X → ℝ) (f g : X → T → ℝ) (r : ℝ) :
    (𝔼 x : X, w x * (𝔼 t : T, (f x t - r * g x t))) =
      (𝔼 x, w x * (𝔼 t, f x t)) - r * (𝔼 x, w x * (𝔼 t, g x t)) := by
  simp only [Finset.expect_sub_distrib, ← Finset.mul_expect, mul_sub]
  congr 1
  rw [Finset.mul_expect]
  congr 1
  funext x
  ring

theorem retained_physical_truncation_difference_le
    {ι I J : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [Fintype J]
    (lo : I → ℤ) (N : I → ℕ) (P : ∀ i, FiniteProgressionPartition (N i))
    (hstep : ∀ i c, (P i).step c = 1) (hpos : ∀ i c, 0 < (P i).length c)
    (c : ∀ i, (P i).Label) (q : ι → ℕ) [∀ i, NeZero (q i)]
    (sourceLo : Option J × I → ℤ) (sourceN : Option J × I → ℕ)
    (sourceHne : Nonempty (IntegerResidueBox sourceLo (fun i => sourceLo i + sourceN i)
      (fun _ => 1) (fun _ => 0)))
    (paramLo : J → ℤ) (paramN : J → ℕ)
    (paramHne : Nonempty (IntegerResidueBox paramLo (fun j => paramLo j + paramN j)
      (fun _ => 1) (fun _ => 0)))
    (D : ℕ) (a : J → ℤ) (b : ℕ) (w : (Option J × I → ℤ) → ℝ) (h g : (I → ℤ) → ℝ)
    (hw : ∀ z ∈ translatedIntegerBox sourceLo sourceN, 0 ≤ w z ∧ w z ≤ 1)
    (hh : ∀ x ∈ translatedIntegerBox lo N, 0 ≤ h x ∧ h x ≤ 1)
    (hg : ∀ x ∈ translatedIntegerBox lo N, 0 ≤ g x ∧ g x ≤ 1)
    (hretained : ∀ z ∈ translatedIntegerBox sourceLo sourceN,
      ∀ t ∈ translatedIntegerBox paramLo paramN,
        physicalBoxClassify lo N P (smoothAffineSample (fun j => a j + (D : ℤ) * t j) z) = some c)
    {etaParam etaSite r R : ℝ} (hparam : 0 ≤ etaParam) (hsite : 0 ≤ etaSite) (hr : 0 ≤ r)
    (hcloseParam : ProductMarginalsClose (primeCoordinateReference (σ := J) q)
      (residuePrimeCoordinateDensity paramLo paramN 1 (fun _ => 0) paramHne q (fun _ => 1)) etaParam b)
    (hcloseSite : ProductMarginalsClose (primeCoordinateReference (σ := I) q)
      (residuePrimeCoordinateDensity (fun i => intervalCellLower (lo i) (P i) (c i))
        (fun i => (P i).length (c i)) 1 (fun _ => 0) (physicalBoxCell_nonempty lo N P hpos c)
        q (fun _ => 1)) etaSite b)
    (hreference : productTruncatedPairing (affinePeriodProductCoupling (σ := I) q D a)
      (lowDegreeCoordinateSets ι b)
      (residuePrimeCoordinateDensity sourceLo sourceN 1 (fun _ => 0) sourceHne q w)
      (fun x => residuePrimeCoordinateDensity (fun i => intervalCellLower (lo i) (P i) (c i))
          (fun i => (P i).length (c i)) 1 (fun _ => 0) (physicalBoxCell_nonempty lo N P hpos c) q h x -
        r * residuePrimeCoordinateDensity (fun i => intervalCellLower (lo i) (P i) (c i))
          (fun i => (P i).length (c i)) 1 (fun _ => 0) (physicalBoxCell_nonempty lo N P hpos c) q g x) ≤ R) :
    (𝔼 z : IntegerResidueBox sourceLo (fun i => sourceLo i + sourceN i) (fun _ => 1) (fun _ => 0),
      w (fun i => (z i).val) *
        (𝔼 t : IntegerResidueBox paramLo (fun j => paramLo j + paramN j) (fun _ => 1) (fun _ => 0),
          (physicalBoxTruncation lo N P hpos q b h
              (smoothAffineSample (fun j => a j + (D : ℤ) * (t j).val) (fun i => (z i).val)) -
            r * physicalBoxTruncation lo N P hpos q b g
              (smoothAffineSample (fun j => a j + (D : ℤ) * (t j).val) (fun i => (z i).val))))) ≤
      R + (1 + r) * etaParam * residueTruncationCap ι b etaSite := by
  have heh := retained_physical_truncation_crt lo N P hstep hpos c q
    sourceLo sourceN sourceHne paramLo paramN paramHne D a b w h hw hh hretained
    hparam hsite hcloseParam hcloseSite
  have heg := retained_physical_truncation_crt lo N P hstep hpos c q
    sourceLo sourceN sourceHne paramLo paramN paramHne D a b w g hw hg hretained
    hparam hsite hcloseParam hcloseSite
  rw [productTruncatedPairing_sub_smul_right] at hreference
  rw [weighted_double_expect_sub_smul]
  have hhup := (abs_le.mp heh).2
  have hglow := mul_le_mul_of_nonneg_left (abs_le.mp heg).1 hr
  nlinarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AdaptiveRatioNormalization
noncomputable section
namespace OAI

section

namespace Erdos3

theorem abs_mul_sub_one_of_near_one {x y eta theta : ℝ}
    (hx : |x - 1| ≤ eta) (hy : |y - 1| ≤ theta) :
    |x * y - 1| ≤ eta + theta + eta * theta := by
  have heta : 0 ≤ eta := (abs_nonneg _).trans hx
  have habsy : |y| ≤ 1 + theta := by
    have h := abs_le.mp hy
    apply abs_le.mpr
    constructor <;> linarith
  calc
    |x * y - 1| = |(x - 1) * y + (y - 1)| := by congr 1; ring
    _ ≤ |(x - 1) * y| + |y - 1| := abs_add_le _ _
    _ = |x - 1| * |y| + |y - 1| := by rw [abs_mul]
    _ ≤ eta * (1 + theta) + theta :=
      add_le_add (mul_le_mul hx habsy (abs_nonneg _) heta) hy
    _ = _ := by ring

theorem FiniteProbabilityWeights.abs_mean_product_sub_one {Ω : Type*} [Fintype Ω]
    (p : FiniteProbabilityWeights Ω) (x y : Ω → ℝ) {eta theta : ℝ}
    (hx : ∀ z, |x z - 1| ≤ eta) (hy : ∀ z, |y z - 1| ≤ theta) :
    |p.mean (fun z => x z * y z) - 1| ≤ eta + theta + eta * theta := by
  apply p.abs_mean_sub_const_le
  intro z
  exact abs_mul_sub_one_of_near_one (hx z) (hy z)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
  {μ : ∀ i, FiniteProbabilityWeights (X i)} {ν : ∀ i, FiniteProbabilityWeights (Y i)}
  (c : ∀ i, FiniteProbabilityCoupling (μ i) (ν i))

theorem adaptive_ratio_product_close (tree : CoordinateDecisionTree ι Y)
    (baseX : ∀ i, X i) (baseY : ∀ i, Y i)
    (sourceRatio siteRatio : (Σ leaf : ProductCylinder Y, ∀ i : leaf.1, X i.val) → ℝ)
    {eta theta : ℝ}
    (hs : ∀ z ∈ CoordinateDecisionTree.leafSourceAssignments X tree ∅ baseY, |sourceRatio z - 1| ≤ eta)
    (ht : ∀ z ∈ CoordinateDecisionTree.leafSourceAssignments X tree ∅ baseY, |siteRatio z - 1| ≤ theta) :
    |(adaptiveLeafCouplingWeights c tree baseX baseY).mean
      (fun z => sourceRatio z.val * siteRatio z.val) - 1| ≤ eta + theta + eta * theta :=
  FiniteProbabilityWeights.abs_mean_product_sub_one _ _ _
    (fun z => hs z.val z.property) (fun z => ht z.val z.property)

theorem adaptive_ratio_product_le (tree : CoordinateDecisionTree ι Y)
    (baseX : ∀ i, X i) (baseY : ∀ i, Y i)
    (sourceRatio siteRatio : (Σ leaf : ProductCylinder Y, ∀ i : leaf.1, X i.val) → ℝ)
    {eta theta : ℝ}
    (hs : ∀ z ∈ CoordinateDecisionTree.leafSourceAssignments X tree ∅ baseY, |sourceRatio z - 1| ≤ eta)
    (ht : ∀ z ∈ CoordinateDecisionTree.leafSourceAssignments X tree ∅ baseY, |siteRatio z - 1| ≤ theta) :
    (adaptiveLeafCouplingWeights c tree baseX baseY).mean
      (fun z => sourceRatio z.val * siteRatio z.val) ≤ (1 + eta) * (1 + theta) := by
  have h := (abs_le.mp (adaptive_ratio_product_close c tree baseX baseY sourceRatio siteRatio hs ht)).2
  nlinarith only [h]

theorem productTruncatedPairing_leaf_normalized_bound (tree : CoordinateDecisionTree ι Y)
    (D : Finset (Finset ι)) (baseX : ∀ i, X i) (baseY : ∀ i, Y i)
    (w : (∀ i, X i) → ℝ) (f : (∀ i, Y i) → ℝ)
    (sourceRatio siteRatio error : (Σ leaf : ProductCylinder Y, ∀ i : leaf.1, X i.val) → ℝ)
    {eta theta R E : ℝ} (hR : 0 ≤ R)
    (hs : ∀ z ∈ CoordinateDecisionTree.leafSourceAssignments X tree ∅ baseY, |sourceRatio z - 1| ≤ eta)
    (ht : ∀ z ∈ CoordinateDecisionTree.leafSourceAssignments X tree ∅ baseY, |siteRatio z - 1| ≤ theta)
    (hbound : ∀ z ∈ CoordinateDecisionTree.leafSourceAssignments X tree ∅ baseY,
      productAtomTruncatedPairing c D z.1.1 (productSubtypePoint z.1.1 z.2 baseX)
        (z.1.assignment baseY) w f ≤ adaptiveLeafPairMass c baseX baseY z *
          (sourceRatio z * siteRatio z) * R + error z)
    (herror : (∑ z ∈ CoordinateDecisionTree.leafSourceAssignments X tree ∅ baseY, error z) ≤ E) :
    productTruncatedPairing c D w f ≤ (1 + eta) * (1 + theta) * R + E := by
  have hraw := productTruncatedPairing_leaf_bound c tree D baseX baseY w f
    (fun z => sourceRatio z * siteRatio z) error R hbound
  have hn := mul_le_mul_of_nonneg_right
    (adaptive_ratio_product_le c tree baseX baseY sourceRatio siteRatio hs ht) hR
  exact hraw.trans (add_le_add hn herror)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.GlobalCutoffAtomComparison
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

section

variable {ι σ J : Type*} [Fintype J] [Fintype ι] [LinearOrder ι] [Fintype σ]
variable {h g : (σ → ℤ) → ℂ} {lo a : σ → ℤ} {N : σ → ℕ} {M : ℕ} {q : ι → ℕ}
variable [∀ i, NeZero (q i)]
variable {ε L T C shell modLog level : ℝ} {K : Finset ι} {base : ∀ i, σ → ZMod (q i)}
variable {A B : ℕ}
variable (hKcard : K.card ≤ A)
variable (hB : A + affineComparisonDegree (Fintype.card (Option J × σ)) (Fintype.card σ) ε L T C shell modLog ≤ B)

variable (hstable : ResiduePrimeCoordinateStable g lo N M a q ((affineRemovalDepth T) + (affineComparisonTail ε L T)) (affineStabilityTolerance T) K base)

variable (hupper : PrimeRefinementUpperBound h g lo N M a q ((affineRemovalDepth T) + (affineComparisonTail ε L T)) level (affineIncrementTolerance L T) (affineStabilityTolerance T) K base)

variable (hM : 0 < M)

variable (u : ResiduePrimeCoordinateCell lo N M a q K base)

variable (hg : ∀ z ∈ translatedIntegerBox lo N, 0 ≤ (g z).re ∧ (g z).re ≤ 1)

variable (hh : ∀ z ∈ translatedIntegerBox lo N, 0 ≤ (h z).re ∧ (h z).re ≤ 1)

variable (hL : 0 ≤ L)

variable (hT : 0 ≤ T)

variable (hlower : Real.exp (-L) ≤ level)

variable (prime power : ι → ℕ)

variable (hprime : ∀ i, (prime i).Prime)

variable (hpower : ∀ i, q i = prime i ^ power i)

variable (hJ : 2 ≤ Fintype.card J)

variable (hshell : 0 < shell)

variable (hlevel2 : level ≤ 2)

variable (hmodLog : 0 ≤ modLog)

variable (hmoduli : ∀ i, (q i : ℝ) ≤ Real.exp modLog)

variable (hε : 0 < ε)
variable (hC : 0 ≤ C)
variable (hcount : (Fintype.card ι : ℝ) ≤ Real.exp C)
variable (dimLog : ℝ)
variable (hdim : (Fintype.card σ : ℝ) ≤ Real.exp dimLog)
variable (hlength : ∀ k, Real.exp (affineComparisonLengthLog B ε L T C modLog dimLog) ≤
    (residueIndexLength (lo k) (lo k + N k) (M.lcm (∏ i ∈ K, q i)) ((u.val k).val) : ℝ))

variable (sourceLo sourceA : Option J × σ → ℤ) (sourceN : Option J × σ → ℕ) (sourceM : ℕ)
variable (sourceBase : ∀ i, Option J × σ → ZMod (q i))
variable (sourceCell : ResiduePrimeCoordinateCell sourceLo sourceN sourceM sourceA q K sourceBase)
variable (w : (Option J × σ → ℤ) → ℝ)
variable (hw : ∀ z : ResiduePrimeCoordinateCell sourceLo sourceN sourceM sourceA q K sourceBase,
  0 ≤ w (fun k => (z.val k).val) ∧ w (fun k => (z.val k).val) ≤ 1)
variable (hsourceM : 0 < sourceM)
variable (sourceDimLog : ℝ)
variable (hsourceDim : (Fintype.card (Option J × σ) : ℝ) ≤ Real.exp sourceDimLog)
variable (hsourceLength : ∀ k, Real.exp (affineComparisonLengthLog B ε L T C modLog sourceDimLog) ≤
    (residueIndexLength (sourceLo k) (sourceLo k + sourceN k) (sourceM.lcm (∏ i ∈ K, q i)) ((sourceCell.val k).val) : ℝ))

variable (hinj : Function.Injective prime)
variable (D : ℕ) (parameterA : J → ℤ)
variable (hmask : affineSamplerPrimeMask prime (ε / (2 + ε)) (affineComparisonScale ε L T C) sourceM M D ⊆ K)
variable (hBinitial : A + CyclicCrootSisask.spectralIterations shell
  ((A : ℝ) * ((Fintype.card (Option J × σ) : ℝ) * modLog + (Fintype.card σ : ℝ) * modLog + 1) + 4) ≤ B)

include D parameterA hBinitial hKcard hB hstable hupper hM u hg hh hL hT hlower prime power hprime hpower hJ hshell hlevel2 hmodLog hmoduli hε hC hcount dimLog hdim hlength sourceLo sourceA sourceN sourceM sourceBase sourceCell w hw hsourceM sourceDimLog hsourceDim hsourceLength hinj hmask

theorem global_cutoff_initial_atom_comparison :
    let c := affinePeriodProductCoupling (σ := σ) q D parameterA
    let source := residuePrimeCoordinateDensity sourceLo sourceN sourceM sourceA ⟨sourceCell.val⟩ q w
    let site := fun f => residuePrimeCoordinateDensity lo N M a ⟨u.val⟩ q f
    let factor := productCouplingAtomMass c K sourceBase base *
      (residuePrimeCoordinateMassRatio sourceLo sourceN sourceM sourceA q K sourceBase *
        residuePrimeCoordinateMassRatio lo N M a q K base)
    productAtomTruncatedPairing c (lowDegreeCoordinateSets ι B) K sourceBase base source
      (fun z => site (fun x => (h x).re) z - (1 + ε) * level * site (fun x => (g x).re) z) ≤
      factor * (level * (1 + 2 * ε) * Real.exp (-T) + shell / 16 +
        Real.sqrt (3 * Real.exp (-T)) * (3 + (1 + ε) * level * 3)) +
      (1 + (1 + ε) * level) * (shell / 16) := by
  let c := affinePeriodProductCoupling (σ := σ) q D parameterA
  let source := residuePrimeCoordinateDensity sourceLo sourceN sourceM sourceA ⟨sourceCell.val⟩ q w
  let site := fun f => residuePrimeCoordinateDensity lo N M a ⟨u.val⟩ q f
  let sourceOut := residueCellOutsideDensity sourceLo sourceN sourceM sourceA q K sourceBase sourceCell w
  let siteOut := fun f => residueCellOutsideDensity lo N M a q K base u f
  let full := fun f => productAtomTruncatedPairing c (lowDegreeCoordinateSets ι B) K sourceBase base source (site f)
  let core := fun f => affineResidueTruncatedPairing (J := J) (σ := σ) (fun i : {i // i ∉ K} => q i.val)
    (lowDegreeCoordinateSets {i // i ∉ K} (B - K.card)) sourceOut (siteOut f)
  let ratioX := residuePrimeCoordinateMassRatio sourceLo sourceN sourceM sourceA q K sourceBase
  let ratioY := residuePrimeCoordinateMassRatio lo N M a q K base
  let mass := productCouplingAtomMass c K sourceBase base
  let factor := mass * (ratioX * ratioY)
  let coeff := (1 + ε) * level
  let R := level * (1 + 2 * ε) * Real.exp (-T) + shell / 16 +
    Real.sqrt (3 * Real.exp (-T)) * (3 + (1 + ε) * level * 3)
  have hP := (affineComparisonScale_bounds (ε := ε) hL hT hC).1
  have hcountP := affineComparisonScale_count (ι := ι) (ε := ε) hL hT hC hcount
  have hxi := (retained_core_allowance_spec hε).1
  have hmaskBase := (affineSamplerPrimeMask_contains prime (ε / (2 + ε))
    (affineComparisonScale ε L T C) sourceM M D).1.trans hmask
  have hlocal := global_cutoff_masked_affine_comparison (hKcard := hKcard) (hB := hB)
    (ι := ι) (σ := σ) (J := J) (h := h) (g := g) (lo := lo) (a := a) (N := N)
    (M := M) (q := q) (ε := ε) (L := L) (T := T) (C := C) (shell := shell)
    (modLog := modLog) (level := level) (K := K) (base := base)
    (hstable := hstable) (hupper := hupper) (hM := hM) (u := u) (hg := hg) (hh := hh)
    (hL := hL) (hT := hT) (hlower := hlower) (prime := prime) (power := power)
    (hprime := hprime) (hpower := hpower) (hJ := hJ) (hshell := hshell) (hlevel2 := hlevel2)
    (hmodLog := hmodLog) (hmoduli := fun i _ => hmoduli i) (hε := hε) (hC := hC) (hcount := hcount)
    (dimLog := dimLog) (hdim := hdim) (hlength := hlength)
    (sourceLo := sourceLo) (sourceA := sourceA) (sourceN := sourceN) (sourceM := sourceM)
    (sourceBase := sourceBase) (sourceCell := sourceCell) (w := w) (hw := hw)
    (hsourceM := hsourceM) (sourceDimLog := sourceDimLog) (hsourceDim := hsourceDim)
    (hsourceLength := hsourceLength) (hinj := hinj) (hmask := hmaskBase)
  dsimp only at hlocal
  simp only [affineResidueTruncatedPairing, productTruncatedPairing_sub_smul_right] at hlocal
  change core (fun x => (h x).re) - coeff * core (fun x => (g x).re) ≤ R at hlocal
  have hlengthInitial (k : σ) :
      Real.exp (modLog * (2 * B : ℕ) + affineComparisonAccuracyLog B (affineComparisonScale ε L T C) 0 0 + dimLog + 1) ≤
      (residueIndexLength (lo k) (lo k + N k) (M.lcm (∏ i ∈ K, q i)) ((u.val k).val) : ℝ) :=
    (Real.exp_le_exp.mpr (affineComparisonLengthLog_initial (ε := ε) (C := C) B hL hT hmodLog)).trans (hlength k)
  have hsourceLengthInitial (k : Option J × σ) :
      Real.exp (modLog * (2 * B : ℕ) + affineComparisonAccuracyLog B (affineComparisonScale ε L T C) 0 0 + sourceDimLog + 1) ≤
      (residueIndexLength (sourceLo k) (sourceLo k + sourceN k) (sourceM.lcm (∏ i ∈ K, q i)) ((sourceCell.val k).val) : ℝ) :=
    (Real.exp_le_exp.mpr (affineComparisonLengthLog_initial (ε := ε) (C := C) B hL hT hmodLog)).trans (hsourceLength k)
  have hcut := affineGlobalCutoff_initial hKcard
    (by positivity : 0 ≤ (Fintype.card (Option J × σ) : ℝ) * modLog)
    (by positivity : 0 ≤ (Fintype.card σ : ℝ) * modLog) hBinitial
  have herror (f : (σ → ℤ) → ℝ)
      (hf : ∀ z ∈ translatedIntegerBox lo N, 0 ≤ f z ∧ f z ≤ 1) :
      |full f - factor * core f| ≤ shell / 16 := by
    have hcell (z : ResiduePrimeCoordinateCell lo N M a q K base) :
        0 ≤ f (fun k => (z.val k).val) ∧ f (fun k => (z.val k).val) ≤ 1 := by
      apply hf
      apply (mem_translatedIntegerBox lo N _).mpr
      intro k
      exact Finset.mem_Ico.mp ((Finset.mem_filter.mp (z.val k).property).1)
    have hs := affine_masked_initial_conditioning_shell_small
      sourceLo sourceN sourceM sourceA ⟨sourceCell.val⟩ lo N M a ⟨u.val⟩ q K sourceBase base sourceCell u
      D parameterA prime power hprime hpower hinj hJ w f B hsourceM hM hw hcell
      (affineComparisonScale ε L T C) modLog sourceDimLog dimLog hP hmodLog
      (ε / (2 + ε)) hxi hmask hcountP hmoduli hsourceDim hdim
      hsourceLengthInitial hlengthInitial shell hshell hcut
    change |full f - mass * (ratioX * ratioY * core f)| ≤ shell / 16 at hs
    simpa only [factor, mul_assoc] using hs
  have hH := (abs_le.mp (herror (fun x => (h x).re) hh)).2
  have hG := (abs_le.mp (herror (fun x => (g x).re) hg)).1
  have hcoeff : 0 ≤ coeff := mul_nonneg (by linarith only [hε]) ((Real.exp_pos (-L)).le.trans hlower)
  have hfactor : 0 ≤ factor := mul_nonneg (productCouplingAtomMass_nonneg c K sourceBase base)
    (mul_nonneg (residuePrimeCoordinateMassRatio_pos sourceLo sourceN sourceM sourceA q K sourceBase sourceCell).le
      (residuePrimeCoordinateMassRatio_pos lo N M a q K base u).le)
  have hG' := mul_le_mul_of_nonneg_left hG hcoeff
  have hlocal' := mul_le_mul_of_nonneg_left hlocal hfactor
  change productAtomTruncatedPairing c (lowDegreeCoordinateSets ι B) K sourceBase base source
    (fun z => site (fun x => (h x).re) z - coeff * site (fun x => (g x).re) z) ≤ factor * R + (1 + coeff) * (shell / 16)
  rw [productAtomTruncatedPairing_sub_smul_right]
  change full (fun x => (h x).re) - coeff * full (fun x => (g x).re) ≤ factor * R + (1 + coeff) * (shell / 16)
  nlinarith only [hH, hG', hlocal']

end

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ScalarInitialThreshold
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def scalarInitialThreshold (E m n d : ℕ) (epsilon p P0 : ℝ) : ℝ :=
  let Z := replacementCommonInputLog m n d P0
  let G := 2 * physicalPairCoefficientLog n d Z + 2
  let U := scalarInitialReferenceInput m n d p P0
  let pref := affineReferenceInput epsilon U
  let common := affineCommonReferenceBudget E epsilon U
  let b := adaptiveAffineCutoff ⌈(pref + 2) ^ E⌉₊ m n epsilon p
    (scalarTransferTail (3 * p)) Z (scalarTransferBaseAccuracy (3 * p)) Z
  scalarCombinedLogThreshold n d b p P0 Z G ((pref + 2) ^ E)
    (scalarTransferCellLog common b p Z U)
    (scalarMeshLog G (P0 + 1) (scalarTransferAccuracyLog b p Z))

theorem exists_scalarInitialThreshold_power (E d A : ℕ) (hE : 2 ≤ E)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hepsilon1 : epsilon ≤ 1) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (m n : ℕ) (p : ℝ), 2 ≤ p →
      (m : ℝ) ≤ (d + 1 : ℝ) * p → (n : ℝ) ≤ p →
      epsilon⁻¹ ≤ Real.exp ((A : ℝ) * (p + 1)) →
      scalarInitialThreshold E m n d epsilon p ((A : ℝ) * (p + 1)) ≤ (p + 2) ^ C := by
  obtain ⟨C0, _, hUbound⟩ := exists_scalarInitialReferenceInput_power_bound d A
  obtain ⟨C1, hC1, hthreshold⟩ := exists_scalarCombinedLogThreshold_common_power
  let q := ((C0 + 4) * (affineReferencePower epsilon + 1) + 1) * E + 1
  refine ⟨(q + 2) * C1, by nlinarith [Nat.zero_le q], ?_⟩
  intro m n p hp hm hn heps
  let P0 := (A : ℝ) * (p + 1)
  let Z := replacementCommonInputLog m n d P0
  let G := 2 * physicalPairCoefficientLog n d Z + 2
  let U := scalarInitialReferenceInput m n d p P0
  let pref := affineReferenceInput epsilon U
  let common := affineCommonReferenceBudget E epsilon U
  let b := adaptiveAffineCutoff ⌈(pref + 2) ^ E⌉₊ m n epsilon p
    (scalarTransferTail (3 * p)) Z (scalarTransferBaseAccuracy (3 * p)) Z
  have hp0 : 0 ≤ p := by linarith
  have hP0 : 0 ≤ P0 := by dsimp only [P0]; positivity
  have hZ : 0 ≤ Z := (replacementCommonInputLog_bounds m n d hP0).1
  obtain ⟨hU, hZU, hGU, hP0U, hmU, hnU, hdU, hTU, hpU⟩ := scalarInitialReferenceInput_bounds m n d hp0 hP0
  have hGU' : G ≤ U := by linarith
  have hepsU : epsilon⁻¹ ≤ Real.exp U := heps.trans (Real.exp_le_exp.mpr hP0U)
  have hbase : 0 < scalarTransferBaseAccuracy (3 * p) := Real.exp_pos _
  have hbaseInv : (scalarTransferBaseAccuracy (3 * p))⁻¹ ≤ Real.exp U := by
    simp only [scalarTransferBaseAccuracy, Real.exp_neg, inv_inv]
    apply Real.exp_le_exp.mpr
    unfold scalarTransferTail at hTU
    linarith
  have hT : 0 ≤ scalarTransferTail (3 * p) := by unfold scalarTransferTail; positivity
  have hb := (adaptiveAffineCutoff_reference_bounds hE hepsilon hepsilon1 hU hp0 hT hZ hZ
    hpU hTU hZU hZU hmU hnU hepsU hbase hbaseInv).2
  have hc := affineCommonReferenceBudget_bounds hE epsilon hU
  have hcost : (pref + 2) ^ E ≤ common := by
    have hpref : 0 ≤ pref + 2 := by linarith [(affineReferenceInput_bounds epsilon hU).1]
    change (pref + 2) ^ E ≤ 2 * (pref + 2) ^ E
    nlinarith [pow_nonneg hpref E]
  have hthresholdCommon := hthreshold n d b p P0 Z G U common ((pref + 2) ^ E) hc.1 hZ
    (hpU.trans hc.2.1) (hP0U.trans hc.2.1) (hZU.trans hc.2.1) (hGU'.trans hc.2.1) hc.2.1
    (hnU.trans hc.2.1) (hdU.trans hc.2.1) hcost hb
  have hUoriginal : U ≤ (p + 2) ^ C0 := hUbound m n p hp0 hm hn
  have hcommonOriginal : common ≤ (p + 2) ^ q :=
    affineCommonReferenceBudget_le_original_power E epsilon hp hU hUoriginal
  exact polynomial_budget_comp hp0 hc.1 q C1 hcommonOriginal hthresholdCommon

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AffineMeshScalarTail
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

theorem affine_mesh_truncation_bound
    {ι I J : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [Fintype J]
    (lo : I → ℤ) (N : I → ℕ) (P : ∀ i, FiniteProgressionPartition (N i))
    (hPstep : ∀ i c, (P i).step c = 1) (hPpos : ∀ i c, 0 < (P i).length c)
    (sourceLo sourceHi : Option J × I → ℤ) (hsource : ∀ i, sourceLo i < sourceHi i)
    (S : ∀ i, FiniteProgressionPartition (sourceHi i - sourceLo i).toNat)
    (hSstep : ∀ i c, (S i).step c = 1) (hSpos : ∀ i c, 0 < (S i).length c)
    (paramLo paramHi : J → ℤ) (hparam : ∀ j, paramLo j < paramHi j)
    (T : ∀ j, FiniteProgressionPartition (paramHi j - paramLo j).toNat)
    (hTstep : ∀ j c, (T j).step c = 1) (hTpos : ∀ j c, 0 < (T j).length c)
    (D : ℕ) (a : J → ℤ) (q : ι → ℕ) [∀ i, NeZero (q i)] (b : ℕ)
    (w : (Option J × I → ℤ) → ℝ) (h g : (I → ℤ) → ℝ)
    (hw : ∀ z : (∀ i, Finset.Ico (sourceLo i) (sourceHi i)),
      0 ≤ w (fun i => (z i).val) ∧ w (fun i => (z i).val) ≤ 1)
    (hh : ∀ x ∈ translatedIntegerBox lo N, 0 ≤ h x ∧ h x ≤ 1)
    (hg : ∀ x ∈ translatedIntegerBox lo N, 0 ≤ g x ∧ g x ≤ 1)
    {etaParam etaSite r R beta : ℝ} (hetaParam : 0 ≤ etaParam) (hetaSite : 0 ≤ etaSite)
    (hr : 0 ≤ r) (hR : 0 ≤ R)
    (hcloseParam : ∀ ct : (∀ j, (T j).Label),
      ProductMarginalsClose (primeCoordinateReference (σ := J) q)
        (residuePrimeCoordinateDensity (fun j => intervalCellLower (paramLo j) (T j) (ct j))
          (fun j => (T j).length (ct j)) 1 (fun _ => 0)
          (physicalBoxCell_nonempty paramLo (fun j => (paramHi j - paramLo j).toNat) T hTpos ct)
          q (fun _ => 1)) etaParam b)
    (hcloseSite : ∀ c : (∀ i, (P i).Label),
      ProductMarginalsClose (primeCoordinateReference (σ := I) q)
        (residuePrimeCoordinateDensity (fun i => intervalCellLower (lo i) (P i) (c i))
          (fun i => (P i).length (c i)) 1 (fun _ => 0) (physicalBoxCell_nonempty lo N P hPpos c)
          q (fun _ => 1)) etaSite b)
    (hreference : ∀ cs : (∀ i, (S i).Label), ∀ c : (∀ i, (P i).Label),
      productTruncatedPairing (affinePeriodProductCoupling (σ := I) q D a) (lowDegreeCoordinateSets ι b)
        (residuePrimeCoordinateDensity (fun i => intervalCellLower (sourceLo i) (S i) (cs i))
          (fun i => (S i).length (cs i)) 1 (fun _ => 0)
          (physicalBoxCell_nonempty sourceLo (fun i => (sourceHi i - sourceLo i).toNat) S hSpos cs) q w)
        (fun x => residuePrimeCoordinateDensity (fun i => intervalCellLower (lo i) (P i) (c i))
            (fun i => (P i).length (c i)) 1 (fun _ => 0) (physicalBoxCell_nonempty lo N P hPpos c) q h x -
          r * residuePrimeCoordinateDensity (fun i => intervalCellLower (lo i) (P i) (c i))
            (fun i => (P i).length (c i)) 1 (fun _ => 0) (physicalBoxCell_nonempty lo N P hPpos c) q g x) ≤ R)
    (hbad : ((integerBoxUniformWeights paramLo paramHi hparam).prod
        (integerBoxUniformWeights sourceLo sourceHi hsource)).eventProbability
      (physicalMeshCrossing lo N P
        (fun tz => (integerBoxMesh sourceLo sourceHi S tz.2, integerBoxMesh paramLo paramHi T tz.1))
        (fun tz => smoothAffineSample (fun j => a j + (D : ℤ) * (tz.1 j).val) (fun i => (tz.2 i).val))) ≤ beta) :
    ((integerBoxUniformWeights paramLo paramHi hparam).prod
      (integerBoxUniformWeights sourceLo sourceHi hsource)).mean
      (fun tz => w (fun i => (tz.2 i).val) *
        (physicalBoxTruncation lo N P hPpos q b h
            (smoothAffineSample (fun j => a j + (D : ℤ) * (tz.1 j).val) (fun i => (tz.2 i).val)) -
          r * physicalBoxTruncation lo N P hPpos q b g
            (smoothAffineSample (fun j => a j + (D : ℤ) * (tz.1 j).val) (fun i => (tz.2 i).val)))) ≤
      R + (1 + r) * (etaParam + beta) * residueTruncationCap ι b etaSite := by
  let : Nonempty (∀ i, Finset.Ico (sourceLo i) (sourceHi i)) :=
    ⟨fun i => ⟨sourceLo i, Finset.mem_Ico.mpr ⟨le_rfl, hsource i⟩⟩⟩
  let : Nonempty (∀ j, Finset.Ico (paramLo j) (paramHi j)) :=
    ⟨fun j => ⟨paramLo j, Finset.mem_Ico.mpr ⟨le_rfl, hparam j⟩⟩⟩
  let ps := FiniteProbabilityWeights.uniform (∀ i, Finset.Ico (sourceLo i) (sourceHi i))
  let pt := FiniteProbabilityWeights.uniform (∀ j, Finset.Ico (paramLo j) (paramHi j))
  let p := pt.prod ps
  let ms := integerBoxMesh sourceLo sourceHi S
  let mt := integerBoxMesh paramLo paramHi T
  let mesh := fun tz : (∀ j, Finset.Ico (paramLo j) (paramHi j)) ×
      (∀ i, Finset.Ico (sourceLo i) (sourceHi i)) => (ms tz.2, mt tz.1)
  let location := fun tz : (∀ j, Finset.Ico (paramLo j) (paramHi j)) ×
      (∀ i, Finset.Ico (sourceLo i) (sourceHi i)) =>
    smoothAffineSample (fun j => a j + (D : ℤ) * (tz.1 j).val) (fun i => (tz.2 i).val)
  let bad := physicalMeshCrossing lo N P mesh location
  let value := fun (z : Option J × I → ℤ) (t : J → ℤ) => w z *
    (physicalBoxTruncation lo N P hPpos q b h (smoothAffineSample (fun j => a j + (D : ℤ) * t j) z) -
      r * physicalBoxTruncation lo N P hPpos q b g (smoothAffineSample (fun j => a j + (D : ℤ) * t j) z))
  let F := fun tz : (∀ j, Finset.Ico (paramLo j) (paramHi j)) ×
      (∀ i, Finset.Ico (sourceLo i) (sourceHi i)) => value (fun i => (tz.2 i).val) (fun j => (tz.1 j).val)
  let cap := residueTruncationCap ι b etaSite
  let K := R + (1 + r) * etaParam * cap
  have hcap0 : 0 ≤ cap := residueTruncationCap_nonneg ι b hetaSite
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hsLaw : integerBoxUniformWeights sourceLo sourceHi hsource = ps :=
    integerBoxUniformWeights_eq_uniform sourceLo sourceHi hsource
  have htLaw : integerBoxUniformWeights paramLo paramHi hparam = pt :=
    integerBoxUniformWeights_eq_uniform paramLo paramHi hparam
  rw [hsLaw, htLaw] at hbad ⊢
  change p.eventProbability bad ≤ beta at hbad
  change p.mean F ≤ R + (1 + r) * (etaParam + beta) * cap
  have hlocal (x) (hx : ¬ bad x) : finiteCellMean p mesh F (mesh x) ≤ K * (finiteCellWeights p mesh).weight (mesh x) := by
    let cs := ms x.2
    let ct := mt x.1
    have hclass := retained_integer_mesh_boxes_classify lo N P sourceLo sourceHi S hSstep hSpos
      paramLo paramHi T hTstep hTpos D a x hx
    have hwcell (z) (hz : z ∈ translatedIntegerBox
        (fun i => intervalCellLower (sourceLo i) (S i) (cs i)) (fun i => (S i).length (cs i))) :
        0 ≤ w z ∧ w z ≤ 1 := by
      obtain ⟨y, _, hy⟩ := integerBoxMesh_cell_realize sourceLo sourceHi S hSstep hSpos cs z hz
      simpa only [hy] using hw y
    have havg : (𝔼 z : IntegerResidueBox (fun i => intervalCellLower (sourceLo i) (S i) (cs i))
        (fun i => intervalCellLower (sourceLo i) (S i) (cs i) + (S i).length (cs i)) (fun _ => 1) (fun _ => 0),
      𝔼 t : IntegerResidueBox (fun j => intervalCellLower (paramLo j) (T j) (ct j))
        (fun j => intervalCellLower (paramLo j) (T j) (ct j) + (T j).length (ct j)) (fun _ => 1) (fun _ => 0),
        value (fun i => (z i).val) (fun j => (t j).val)) ≤ K := by
      cases hc : physicalBoxClassify lo N P (location x) with
      | some c =>
          have ht := retained_physical_truncation_difference_le lo N P hPstep hPpos c q
            (fun i => intervalCellLower (sourceLo i) (S i) (cs i)) (fun i => (S i).length (cs i))
            (physicalBoxCell_nonempty sourceLo (fun i => (sourceHi i - sourceLo i).toNat) S hSpos cs)
            (fun j => intervalCellLower (paramLo j) (T j) (ct j)) (fun j => (T j).length (ct j))
            (physicalBoxCell_nonempty paramLo (fun j => (paramHi j - paramLo j).toNat) T hTpos ct)
            D a b w h g hwcell hh hg
            (fun z hz t ht => (hclass z hz t ht).trans hc) hetaParam hetaSite hr
            (hcloseParam ct) (hcloseSite c) (hreference cs c)
          simpa only [value, K, cap, ← Finset.mul_expect] using ht
      | none =>
          have he (z : IntegerResidueBox (fun i => intervalCellLower (sourceLo i) (S i) (cs i))
              (fun i => intervalCellLower (sourceLo i) (S i) (cs i) + (S i).length (cs i)) (fun _ => 1) (fun _ => 0))
              (t : IntegerResidueBox (fun j => intervalCellLower (paramLo j) (T j) (ct j))
              (fun j => intervalCellLower (paramLo j) (T j) (ct j) + (T j).length (ct j)) (fun _ => 1) (fun _ => 0)) :
              value (fun i => (z i).val) (fun j => (t j).val) = 0 := by
            have hnone := (hclass (fun i => (z i).val)
              ((mem_translatedIntegerBox _ _ _).mpr (fun i => Finset.mem_Ico.mp (Finset.mem_filter.mp (z i).property).1))
              (fun j => (t j).val)
              ((mem_translatedIntegerBox _ _ _).mpr (fun j => Finset.mem_Ico.mp (Finset.mem_filter.mp (t j).property).1))).trans hc
            dsimp only [value]
            rw [physicalBoxTruncation_of_classify_none lo N P hPpos q b h _ hnone,
              physicalBoxTruncation_of_classify_none lo N P hPpos q b g _ hnone]
            ring
          simpa only [he, Finset.expect_const_zero] using hK
    have hm := integerBoxMesh_pair_cell_mean sourceLo sourceHi S hSstep hSpos
      paramLo paramHi T hTstep hTpos cs ct value
    have hwgt := finiteCellWeights_product ps pt ms mt cs ct
    change finiteCellMean p mesh F (cs,ct) ≤ K * (finiteCellWeights p mesh).weight (cs,ct)
    rw [hm, hwgt]
    exact (mul_le_mul_of_nonneg_left havg
      (mul_nonneg ((finiteCellWeights ps ms).nonneg cs) ((finiteCellWeights pt mt).nonneg ct))).trans_eq (mul_comm _ _)
  have hbound (x) (_ : bad x) : |F x| ≤ (1 + r) * cap := by
    have hhc := physicalBoxTruncation_cap lo N P hPstep hPpos q b h hh hetaSite hcloseSite (location x)
    have hgc := physicalBoxTruncation_cap lo N P hPstep hPpos q b g hg hetaSite hcloseSite (location x)
    have hd : |physicalBoxTruncation lo N P hPpos q b h (location x) -
        r * physicalBoxTruncation lo N P hPpos q b g (location x)| ≤ (1 + r) * cap := by
      apply (abs_sub _ _).trans
      rw [abs_mul, abs_of_nonneg hr]
      exact (add_le_add hhc (mul_le_mul_of_nonneg_left hgc hr)).trans_eq (by dsimp only [cap]; ring)
    change |w (fun i => (x.2 i).val) *
      (physicalBoxTruncation lo N P hPpos q b h (location x) -
        r * physicalBoxTruncation lo N P hPpos q b g (location x))| ≤ _
    rw [abs_mul, abs_of_nonneg (hw x.2).1]
    exact (mul_le_mul (hw x.2).2 hd (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hall := finite_mean_le_of_retained_cells p mesh bad F
    (fun x y hxy => physicalMeshCrossing_congr lo N P mesh location hxy)
    hK (by positivity : 0 ≤ (1 + r) * cap) hbad hbound hlocal
  exact hall.trans_eq (by dsimp only [K]; ring)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem affine_mesh_zero_extension_bound
    {ι I J : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [Fintype J]
    (lo : I → ℤ) (N : I → ℕ) (P : ∀ i, FiniteProgressionPartition (N i))
    (hPstep : ∀ i c, (P i).step c = 1) (hPpos : ∀ i c, 0 < (P i).length c)
    (sourceLo sourceHi : Option J × I → ℤ) (hsource : ∀ i, sourceLo i < sourceHi i)
    (S : ∀ i, FiniteProgressionPartition (sourceHi i - sourceLo i).toNat)
    (hSstep : ∀ i c, (S i).step c = 1) (hSpos : ∀ i c, 0 < (S i).length c)
    (paramLo paramHi : J → ℤ) (hparam : ∀ j, paramLo j < paramHi j)
    (T : ∀ j, FiniteProgressionPartition (paramHi j - paramLo j).toNat)
    (hTstep : ∀ j c, (T j).step c = 1) (hTpos : ∀ j c, 0 < (T j).length c)
    (D : ℕ) (a : J → ℤ) (q : ι → ℕ) [∀ i, NeZero (q i)] (b : ℕ)
    (w : (Option J × I → ℤ) → ℝ) (h g : (I → ℤ) → ℝ)
    (hw : ∀ z : (∀ i, Finset.Ico (sourceLo i) (sourceHi i)),
      0 ≤ w (fun i => (z i).val) ∧ w (fun i => (z i).val) ≤ 1)
    (hh : ∀ x ∈ translatedIntegerBox lo N, 0 ≤ h x ∧ h x ≤ 1)
    (hg : ∀ x ∈ translatedIntegerBox lo N, 0 ≤ g x ∧ g x ≤ 1)
    {etaParam etaSite r R beta accuracy : ℝ} (hetaParam : 0 ≤ etaParam) (hetaSite : 0 ≤ etaSite)
    (hr : 0 ≤ r) (hR : 0 ≤ R)
    (hcloseParam : ∀ ct : (∀ j, (T j).Label),
      ProductMarginalsClose (primeCoordinateReference (σ := J) q)
        (residuePrimeCoordinateDensity (fun j => intervalCellLower (paramLo j) (T j) (ct j))
          (fun j => (T j).length (ct j)) 1 (fun _ => 0)
          (physicalBoxCell_nonempty paramLo (fun j => (paramHi j - paramLo j).toNat) T hTpos ct)
          q (fun _ => 1)) etaParam b)
    (hcloseSite : ∀ c : (∀ i, (P i).Label),
      ProductMarginalsClose (primeCoordinateReference (σ := I) q)
        (residuePrimeCoordinateDensity (fun i => intervalCellLower (lo i) (P i) (c i))
          (fun i => (P i).length (c i)) 1 (fun _ => 0) (physicalBoxCell_nonempty lo N P hPpos c)
          q (fun _ => 1)) etaSite b)
    (hreference : ∀ cs : (∀ i, (S i).Label), ∀ c : (∀ i, (P i).Label),
      productTruncatedPairing (affinePeriodProductCoupling (σ := I) q D a) (lowDegreeCoordinateSets ι b)
        (residuePrimeCoordinateDensity (fun i => intervalCellLower (sourceLo i) (S i) (cs i))
          (fun i => (S i).length (cs i)) 1 (fun _ => 0)
          (physicalBoxCell_nonempty sourceLo (fun i => (sourceHi i - sourceLo i).toNat) S hSpos cs) q w)
        (fun x => residuePrimeCoordinateDensity (fun i => intervalCellLower (lo i) (P i) (c i))
            (fun i => (P i).length (c i)) 1 (fun _ => 0) (physicalBoxCell_nonempty lo N P hPpos c) q h x -
          r * residuePrimeCoordinateDensity (fun i => intervalCellLower (lo i) (P i) (c i))
            (fun i => (P i).length (c i)) 1 (fun _ => 0) (physicalBoxCell_nonempty lo N P hPpos c) q g x) ≤ R)
    (hbad : ((integerBoxUniformWeights paramLo paramHi hparam).prod
        (integerBoxUniformWeights sourceLo sourceHi hsource)).eventProbability
      (physicalMeshCrossing lo N P
        (fun tz => (integerBoxMesh sourceLo sourceHi S tz.2, integerBoxMesh paramLo paramHi T tz.1))
        (fun tz => smoothAffineSample (fun j => a j + (D : ℤ) * (tz.1 j).val) (fun i => (tz.2 i).val))) ≤ beta)
    (heh : |((integerBoxUniformWeights paramLo paramHi hparam).prod
        (integerBoxUniformWeights sourceLo sourceHi hsource)).mean
      (fun tz => w (fun i => (tz.2 i).val) * physicalBoxResidual lo N P hPpos q b h
        (smoothAffineSample (fun j => a j + (D : ℤ) * (tz.1 j).val) (fun i => (tz.2 i).val)))| ≤ accuracy)
    (heg : |((integerBoxUniformWeights paramLo paramHi hparam).prod
        (integerBoxUniformWeights sourceLo sourceHi hsource)).mean
      (fun tz => w (fun i => (tz.2 i).val) * physicalBoxResidual lo N P hPpos q b g
        (smoothAffineSample (fun j => a j + (D : ℤ) * (tz.1 j).val) (fun i => (tz.2 i).val)))| ≤ accuracy) :
    ((integerBoxUniformWeights paramLo paramHi hparam).prod
      (integerBoxUniformWeights sourceLo sourceHi hsource)).mean
      (fun tz => w (fun i => (tz.2 i).val) *
        (realZeroExtendFinset (translatedIntegerBox lo N) h
            (smoothAffineSample (fun j => a j + (D : ℤ) * (tz.1 j).val) (fun i => (tz.2 i).val)) -
          r * realZeroExtendFinset (translatedIntegerBox lo N) g
            (smoothAffineSample (fun j => a j + (D : ℤ) * (tz.1 j).val) (fun i => (tz.2 i).val)))) ≤
      R + (1 + r) * ((etaParam + beta) * residueTruncationCap ι b etaSite + accuracy) := by
  have hlow := affine_mesh_truncation_bound lo N P hPstep hPpos
    sourceLo sourceHi hsource S hSstep hSpos paramLo paramHi hparam T hTstep hTpos
    D a q b w h g hw hh hg hetaParam hetaSite hr hR hcloseParam hcloseSite hreference hbad
  have hrestore := physical_zero_extension_restore_difference
    ((integerBoxUniformWeights paramLo paramHi hparam).prod
      (integerBoxUniformWeights sourceLo sourceHi hsource))
    (fun tz => smoothAffineSample (fun j => a j + (D : ℤ) * (tz.1 j).val) (fun i => (tz.2 i).val))
    (fun tz => w (fun i => (tz.2 i).val)) lo N P hPstep hPpos q b h g hr heh heg hlow
  exact hrestore.trans_eq (by ring)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem affine_mesh_scalar_tail
    {ι I J : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [Fintype J]
    (lo : I → ℤ) (N : I → ℕ) (P : ∀ i, FiniteProgressionPartition (N i))
    (hPstep : ∀ i c, (P i).step c = 1) (hPpos : ∀ i c, 0 < (P i).length c)
    (sourceLo sourceHi : Option J × I → ℤ) (hsource : ∀ i, sourceLo i < sourceHi i)
    (S : ∀ i, FiniteProgressionPartition (sourceHi i - sourceLo i).toNat)
    (hSstep : ∀ i c, (S i).step c = 1) (hSpos : ∀ i c, 0 < (S i).length c)
    (paramLo paramHi : J → ℤ) (hparam : ∀ j, paramLo j < paramHi j)
    (T : ∀ j, FiniteProgressionPartition (paramHi j - paramLo j).toNat)
    (hTstep : ∀ j c, (T j).step c = 1) (hTpos : ∀ j c, 0 < (T j).length c)
    (D : ℕ) (a : J → ℤ) (q : ι → ℕ) [∀ i, NeZero (q i)] (b : ℕ)
    (h g : (I → ℤ) → ℝ)
    (hh : ∀ x ∈ translatedIntegerBox lo N, 0 ≤ h x ∧ h x ≤ 1)
    (hg : ∀ x ∈ translatedIntegerBox lo N, 0 ≤ g x ∧ g x ≤ 1)
    {etaParam etaSite r R beta accuracy : ℝ} (hetaParam : 0 ≤ etaParam) (hetaSite : 0 ≤ etaSite)
    (hr : 0 ≤ r) (hR : 0 ≤ R)
    (hcloseParam : ∀ ct : (∀ j, (T j).Label),
      ProductMarginalsClose (primeCoordinateReference (σ := J) q)
        (residuePrimeCoordinateDensity (fun j => intervalCellLower (paramLo j) (T j) (ct j))
          (fun j => (T j).length (ct j)) 1 (fun _ => 0)
          (physicalBoxCell_nonempty paramLo (fun j => (paramHi j - paramLo j).toNat) T hTpos ct)
          q (fun _ => 1)) etaParam b)
    (hcloseSite : ∀ c : (∀ i, (P i).Label),
      ProductMarginalsClose (primeCoordinateReference (σ := I) q)
        (residuePrimeCoordinateDensity (fun i => intervalCellLower (lo i) (P i) (c i))
          (fun i => (P i).length (c i)) 1 (fun _ => 0) (physicalBoxCell_nonempty lo N P hPpos c)
          q (fun _ => 1)) etaSite b)
    (hreference : ∀ w : (Option J × I → ℤ) → ℝ, (∀ z : (∀ i, Finset.Ico (sourceLo i) (sourceHi i)),
      0 ≤ w (fun i => (z i).val) ∧ w (fun i => (z i).val) ≤ 1) →
      ∀ cs : (∀ i, (S i).Label), ∀ c : (∀ i, (P i).Label),
      productTruncatedPairing (affinePeriodProductCoupling (σ := I) q D a) (lowDegreeCoordinateSets ι b)
        (residuePrimeCoordinateDensity (fun i => intervalCellLower (sourceLo i) (S i) (cs i))
          (fun i => (S i).length (cs i)) 1 (fun _ => 0)
          (physicalBoxCell_nonempty sourceLo (fun i => (sourceHi i - sourceLo i).toNat) S hSpos cs) q w)
        (fun x => residuePrimeCoordinateDensity (fun i => intervalCellLower (lo i) (P i) (c i))
            (fun i => (P i).length (c i)) 1 (fun _ => 0) (physicalBoxCell_nonempty lo N P hPpos c) q h x -
          r * residuePrimeCoordinateDensity (fun i => intervalCellLower (lo i) (P i) (c i))
            (fun i => (P i).length (c i)) 1 (fun _ => 0) (physicalBoxCell_nonempty lo N P hPpos c) q g x) ≤ R)
    (hbad : ((integerBoxUniformWeights paramLo paramHi hparam).prod
        (integerBoxUniformWeights sourceLo sourceHi hsource)).eventProbability
      (physicalMeshCrossing lo N P
        (fun tz => (integerBoxMesh sourceLo sourceHi S tz.2, integerBoxMesh paramLo paramHi T tz.1))
        (fun tz => smoothAffineSample (fun j => a j + (D : ℤ) * (tz.1 j).val) (fun i => (tz.2 i).val))) ≤ beta)
    (heh : ∀ w : (Option J × I → ℤ) → ℝ, (∀ z : (∀ i, Finset.Ico (sourceLo i) (sourceHi i)),
      0 ≤ w (fun i => (z i).val) ∧ w (fun i => (z i).val) ≤ 1) →
      |((integerBoxUniformWeights paramLo paramHi hparam).prod
        (integerBoxUniformWeights sourceLo sourceHi hsource)).mean
      (fun tz => w (fun i => (tz.2 i).val) * physicalBoxResidual lo N P hPpos q b h
        (smoothAffineSample (fun j => a j + (D : ℤ) * (tz.1 j).val) (fun i => (tz.2 i).val)))| ≤ accuracy)
    (heg : ∀ w : (Option J × I → ℤ) → ℝ, (∀ z : (∀ i, Finset.Ico (sourceLo i) (sourceHi i)),
      0 ≤ w (fun i => (z i).val) ∧ w (fun i => (z i).val) ≤ 1) →
      |((integerBoxUniformWeights paramLo paramHi hparam).prod
        (integerBoxUniformWeights sourceLo sourceHi hsource)).mean
      (fun tz => w (fun i => (tz.2 i).val) * physicalBoxResidual lo N P hPpos q b g
        (smoothAffineSample (fun j => a j + (D : ℤ) * (tz.1 j).val) (fun i => (tz.2 i).val)))| ≤ accuracy)
    (p dominationLog : ℝ)
    (outer : FiniteProbabilityWeights (∀ i, Finset.Ico (sourceLo i) (sourceHi i)))
    (hdom : ∀ z, outer.weight z ≤ Real.exp dominationLog *
      (integerBoxUniformWeights sourceLo sourceHi hsource).weight z)
    (herror : R + (1 + r) * ((etaParam + beta) * residueTruncationCap ι b etaSite + accuracy) ≤
      Real.exp (-(2 * p + dominationLog)) / 2) :
    outer.eventProbability (fun z => Real.exp (-p) <
      (integerBoxUniformWeights paramLo paramHi hparam).mean (fun t =>
        realZeroExtendFinset (translatedIntegerBox lo N) h
          (smoothAffineSample (fun j => a j + (D : ℤ) * (t j).val) (fun i => (z i).val)) -
        r * realZeroExtendFinset (translatedIntegerBox lo N) g
          (smoothAffineSample (fun j => a j + (D : ℤ) * (t j).val) (fun i => (z i).val)))) ≤
      Real.exp (-p) := by
  apply fixedParameter_observed_tail_dominated
    (integerBoxUniformWeights sourceLo sourceHi hsource) outer
    (integerBoxUniformWeights paramLo paramHi hparam) (fun z i => (z i).val)
    (fun t z => realZeroExtendFinset (translatedIntegerBox lo N) h
        (smoothAffineSample (fun j => a j + (D : ℤ) * (t j).val) z) -
      r * realZeroExtendFinset (translatedIntegerBox lo N) g
        (smoothAffineSample (fun j => a j + (D : ℤ) * (t j).val) z)) p dominationLog hdom
  intro w hw
  exact (affine_mesh_zero_extension_bound lo N P hPstep hPpos sourceLo sourceHi hsource
    S hSstep hSpos paramLo paramHi hparam T hTstep hTpos D a q b w h g hw hh hg
    hetaParam hetaSite hr hR hcloseParam hcloseSite (hreference w hw) hbad
    (heh w hw) (heg w hw)).trans herror

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ScalarInputLogFactor
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_scalarInputLogFactor (ell : ℕ) (epsilon : ℝ) :
    ∃ A0 : ℕ, 10 ≤ A0 ∧ epsilon⁻¹ ≤ Real.exp (A0 : ℝ) ∧
      (ell : ℝ) ≤ Real.exp (A0 : ℝ) ∧
      (probabilityProfileLipschitz : ℝ) ≤ Real.exp (A0 : ℝ) := by
  let B : ℝ := max 10 (max epsilon⁻¹ (max (ell : ℝ) (probabilityProfileLipschitz : ℝ)))
  obtain ⟨A0, hA0⟩ := exists_nat_ge B
  have h10 : (10 : ℝ) ≤ A0 := (le_max_left _ _).trans hA0
  have hexp : (A0 : ℝ) ≤ Real.exp (A0 : ℝ) := by linarith [Real.add_one_le_exp (A0 : ℝ)]
  refine ⟨A0, by exact_mod_cast h10, ?_, ?_, ?_⟩
  · exact ((le_max_left _ _).trans ((le_max_right _ _).trans hA0)).trans hexp
  · exact ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hA0))).trans hexp
  · exact ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hA0))).trans hexp

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AffinePrecisionBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

theorem normalized_adaptive_affine_comparison
    {ι σ J : Type*} [Fintype J] [Fintype ι] [LinearOrder ι] [Fintype σ]
    {q : ι → ℕ} [∀ i, NeZero (q i)]
    (lo a : σ → ℤ) (N : σ → ℕ)
    (hne : Nonempty (IntegerResidueBox lo (fun k => lo k + N k) (fun _ => (1 : ℤ)) a))
    (sourceLo sourceA : Option J × σ → ℤ) (sourceN : Option J × σ → ℕ)
    (hneSource : Nonempty (IntegerResidueBox sourceLo (fun k => sourceLo k + sourceN k)
      (fun _ => (1 : ℤ)) sourceA))
    (h g : (σ → ℤ) → ℂ) (w : (Option J × σ → ℤ) → ℝ)
    (hg : ∀ z ∈ translatedIntegerBox lo N, 0 ≤ (g z).re ∧ (g z).re ≤ 1)
    (hh : ∀ z ∈ translatedIntegerBox lo N, 0 ≤ (h z).re ∧ (h z).re ≤ 1)
    (hw : ∀ z ∈ translatedIntegerBox sourceLo sourceN, 0 ≤ w z ∧ w z ≤ 1)
    {ε L T C shell totalShell modLog level dimLog sourceDimLog : ℝ}
    (hε : 0 < ε) (hL : 0 ≤ L) (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hshell : 0 < shell) (hlower : Real.exp (-L) ≤ level) (hlevel2 : level ≤ 2)
    (hmodLog : 0 ≤ modLog) (hdimLog : 0 ≤ dimLog) (hsourceDimLog : 0 ≤ sourceDimLog)
    (hmoduli : ∀ i, (q i : ℝ) ≤ Real.exp modLog)
    (hcount : (Fintype.card ι : ℝ) ≤ Real.exp C)
    (hdim : (Fintype.card σ : ℝ) ≤ Real.exp dimLog)
    (hsourceDim : (Fintype.card (Option J × σ) : ℝ) ≤ Real.exp sourceDimLog)
    (prime power : ι → ℕ) (hprime : ∀ i, (prime i).Prime)
    (hpower : ∀ i, q i = prime i ^ power i) (hinj : Function.Injective prime)
    (hJ : 2 ≤ Fintype.card J) (D : ℕ) (parameterA : J → ℤ)
    (tree : CoordinateDecisionTree ι (fun i => σ → ZMod (q i)))
    (baseX : ∀ i, Option J × σ → ZMod (q i)) (baseY : ∀ i, σ → ZMod (q i))
    {d A B : ℕ}
    (htree : CoordinateDecisionTree.Valid (fun K base =>
      affineSamplerPrimeMask prime (ε / (2 + ε)) (affineComparisonScale ε L T C) 1 1 D ⊆ K ∧
      ResiduePrimeCoordinateStable g lo N 1 a q (affineRemovalDepth T + affineComparisonTail ε L T)
        (affineStabilityTolerance T) K base ∧
      PrimeRefinementUpperBound h g lo N 1 a q (affineRemovalDepth T + affineComparisonTail ε L T)
        level (affineIncrementTolerance L T) (affineStabilityTolerance T) K base)
      ∅ baseY tree d)
    (hA : d ≤ A)
    (hB : A + affineComparisonDegree (Fintype.card (Option J × σ)) (Fintype.card σ)
      ε L T C shell modLog ≤ B)
    (hBinitial : A + CyclicCrootSisask.spectralIterations shell
      ((A : ℝ) * ((Fintype.card (Option J × σ) : ℝ) * modLog +
        (Fintype.card σ : ℝ) * modLog + 1) + 4) ≤ B)
    (hside : ∀ k, Real.exp (modLog * A + affineComparisonLengthLog B ε L T C modLog dimLog + 2) ≤ (N k : ℝ))
    (hsourceSide : ∀ k, Real.exp (modLog * A + affineComparisonLengthLog B ε L T C modLog sourceDimLog + 2) ≤ (sourceN k : ℝ))
    (hallocation : Real.exp ((A : ℝ) * (affineComparisonScale ε L T C +
      (Fintype.card (Option J × σ) : ℝ) * modLog + (Fintype.card σ : ℝ) * modLog + 1)) * shell ≤ totalShell) :
    productTruncatedPairing (affinePeriodProductCoupling (σ := σ) q D parameterA)
      (lowDegreeCoordinateSets ι B)
      (residuePrimeCoordinateDensity sourceLo sourceN 1 sourceA hneSource q w)
      (fun z => residuePrimeCoordinateDensity lo N 1 a hne q (fun x => (h x).re) z -
        (1 + ε) * level * residuePrimeCoordinateDensity lo N 1 a hne q (fun x => (g x).re) z) ≤
      (1 + affineComparisonAccuracy B (affineComparisonScale ε L T C) L T) *
      (1 + affineComparisonAccuracy B (affineComparisonScale ε L T C) L T) *
        (level * (1 + 2 * ε) * Real.exp (-T) + shell / 16 +
          Real.sqrt (3 * Real.exp (-T)) * (3 + (1 + ε) * level * 3)) +
      (1 + (1 + ε) * level) * (totalShell / 16) := by
  have hpair : Pairwise (fun i k => (q i).Coprime (q k)) := by
    intro i k hik
    rw [hpower i, hpower k]
    exact selectedPrimePowers_pairwise_coprime prime power hprime hinj hik
  have hAB : A ≤ B := (Nat.le_add_right _ _).trans hB
  have hsite := unconditioned_affine_cell_bounds lo N a hne q hpair hAB hL hT hC
    hmodLog hdimLog hmoduli hdim hside
  have hsource := unconditioned_affine_cell_bounds sourceLo sourceN sourceA hneSource q hpair hAB
    hL hT hC hmodLog hsourceDimLog hmoduli hsourceDim hsourceSide
  let c := affinePeriodProductCoupling (σ := σ) q D parameterA
  let source := residuePrimeCoordinateDensity sourceLo sourceN 1 sourceA hneSource q w
  let target := fun z => residuePrimeCoordinateDensity lo N 1 a hne q (fun x => (h x).re) z -
    (1 + ε) * level * residuePrimeCoordinateDensity lo N 1 a hne q (fun x => (g x).re) z
  let eta := affineComparisonAccuracy B (affineComparisonScale ε L T C) L T
  let R := level * (1 + 2 * ε) * Real.exp (-T) + shell / 16 +
    Real.sqrt (3 * Real.exp (-T)) * (3 + (1 + ε) * level * 3)
  let coeff := 1 + (1 + ε) * level
  let pairs := CoordinateDecisionTree.leafSourceAssignments (fun i => Option J × σ → ZMod (q i)) tree ∅ baseY
  let ratioX := fun z : Σ leaf : ProductCylinder (fun i => σ → ZMod (q i)),
      ∀ i : leaf.1, Option J × σ → ZMod (q i.val) =>
    residuePrimeCoordinateMassRatio sourceLo sourceN 1 sourceA q z.1.1 (productSubtypePoint z.1.1 z.2 baseX)
  let ratioY := fun z : Σ leaf : ProductCylinder (fun i => σ → ZMod (q i)),
      ∀ i : leaf.1, Option J × σ → ZMod (q i.val) =>
    residuePrimeCoordinateMassRatio lo N 1 a q z.1.1 (z.1.assignment baseY)
  have hA' : (∅ : Finset ι).card + d ≤ A := by simpa using hA
  have hleaf (z) (hz : z ∈ pairs) : z.1 ∈ CoordinateDecisionTree.leafCylinders tree ∅ baseY :=
    (CoordinateDecisionTree.mem_leafSourceAssignments (fun i => Option J × σ → ZMod (q i)) tree ∅ baseY z).mp hz
  have hsize (z) (hz : z ∈ pairs) : z.1.1.card ≤ A :=
    (htree.leaf_card_le z.1 (hleaf z hz)).trans hA'
  have hratioX (z) (hz : z ∈ pairs) : |ratioX z - 1| ≤ eta :=
    residuePrimeCoordinateMassRatio_close_of_marginals sourceLo sourceN 1 sourceA hneSource q
      hsource.1 z.1.1 (hsize z hz) (productSubtypePoint z.1.1 z.2 baseX)
  have hratioY (z) (hz : z ∈ pairs) : |ratioY z - 1| ≤ eta :=
    residuePrimeCoordinateMassRatio_close_of_marginals lo N 1 a hne q
      hsite.1 z.1.1 (hsize z hz) (z.1.assignment baseY)
  have hbound (z) (hz : z ∈ pairs) :
      productAtomTruncatedPairing c (lowDegreeCoordinateSets ι B) z.1.1
        (productSubtypePoint z.1.1 z.2 baseX) (z.1.assignment baseY) source target ≤
      adaptiveLeafPairMass c baseX baseY z * (ratioX z * ratioY z) * R + coeff * (shell / 16) := by
    have hcert := htree.leaf_good z.1 (hleaf z hz)
    let u := (hsite.2.1 z.1.1 (hsize z hz) (z.1.assignment baseY)).some
    let uX := (hsource.2.1 z.1.1 (hsize z hz) (productSubtypePoint z.1.1 z.2 baseX)).some
    have hwX (v : ResiduePrimeCoordinateCell sourceLo sourceN 1 sourceA q z.1.1
        (productSubtypePoint z.1.1 z.2 baseX)) :
        0 ≤ w (fun k => (v.val k).val) ∧ w (fun k => (v.val k).val) ≤ 1 := by
      apply hw
      apply (mem_translatedIntegerBox sourceLo sourceN _).mpr
      intro k
      exact Finset.mem_Ico.mp ((Finset.mem_filter.mp (v.val k).property).1)
    have ha := global_cutoff_initial_atom_comparison
      (hKcard := hsize z hz) (hB := hB) (hstable := hcert.2.1) (hupper := hcert.2.2)
      (hM := by decide) (u := u) (hg := hg) (hh := hh) (hL := hL) (hT := hT)
      (hlower := hlower) (prime := prime) (power := power) (hprime := hprime) (hpower := hpower)
      (hJ := hJ) (hshell := hshell) (hlevel2 := hlevel2) (hmodLog := hmodLog) (hmoduli := hmoduli)
      (hε := hε) (hC := hC) (hcount := hcount) (dimLog := dimLog) (hdim := hdim)
      (hlength := hsite.2.2 z.1.1 (hsize z hz) (z.1.assignment baseY) u)
      (sourceLo := sourceLo) (sourceA := sourceA) (sourceN := sourceN) (sourceM := 1)
      (sourceBase := productSubtypePoint z.1.1 z.2 baseX) (sourceCell := uX) (w := w) (hw := hwX)
      (hsourceM := by decide) (sourceDimLog := sourceDimLog) (hsourceDim := hsourceDim)
      (hsourceLength := hsource.2.2 z.1.1 (hsize z hz) (productSubtypePoint z.1.1 z.2 baseX) uX)
      (hinj := hinj) (D := D) (parameterA := parameterA) (hmask := hcert.1) (hBinitial := hBinitial)
    exact ha
  have hlevel : 0 ≤ level := (Real.exp_pos (-L)).le.trans hlower
  have hcoeff : 0 ≤ coeff := by dsimp only [coeff]; positivity
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hP := (affineComparisonScale_bounds (ε := ε) hL hT hC).1
  have hcountP := affineComparisonScale_count (ι := ι) (ε := ε) hL hT hC hcount
  have hcard := affine_leaf_source_assignments_card_le_exp (J := J) q htree hA' hP hmodLog hcountP hmoduli
  have herror : (∑ _z ∈ pairs, coeff * (shell / 16)) ≤ coeff * (totalShell / 16) := by
    have hpay := (mul_le_mul_of_nonneg_right hcard hshell.le).trans hallocation
    have hscale := mul_le_mul_of_nonneg_left hpay (div_nonneg hcoeff (by norm_num : (0 : ℝ) ≤ 16))
    calc
      _ = ((pairs.card : ℝ) * shell) * (coeff / 16) := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ totalShell * (coeff / 16) := by nlinarith only [hscale]
      _ = _ := by ring
  exact productTruncatedPairing_leaf_normalized_bound c tree (lowDegreeCoordinateSets ι B)
    baseX baseY source target ratioX ratioY (fun _ => coeff * (shell / 16)) hR hratioX hratioY hbound herror

end Erdos3

end

section

namespace Erdos3

theorem normalized_affine_error_le {ε T level eta shell totalShell : ℝ}
    (hε : 0 ≤ ε) (hT : 0 ≤ T) (hlevel : 0 ≤ level) (hlevel2 : level ≤ 2)
    (heta0 : 0 ≤ eta) (heta1 : eta ≤ 1) (hshell : 0 ≤ shell) (htotal : shell ≤ totalShell) :
    (1 + eta) * (1 + eta) *
        (level * (1 + 2 * ε) * Real.exp (-T) + shell / 16 +
          Real.sqrt (3 * Real.exp (-T)) * (3 + (1 + ε) * level * 3)) +
      (1 + (1 + ε) * level) * (totalShell / 16) ≤
    100 * (1 + ε) * Real.exp (-T / 2) + (1 + ε) * totalShell := by
  have he : 0 < Real.exp (-T / 2) := Real.exp_pos _
  have he0 : 0 < Real.exp (-T) := Real.exp_pos _
  have htotal0 : 0 ≤ totalShell := hshell.trans htotal
  have hdecay : Real.exp (-T) ≤ Real.exp (-T / 2) := Real.exp_le_exp.mpr (by linarith)
  have hsquare : (Real.exp (-T / 2)) ^ 2 = Real.exp (-T) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hsqrt : Real.sqrt (3 * Real.exp (-T)) ≤ 2 * Real.exp (-T / 2) := by
    apply (Real.sqrt_le_left (by positivity : 0 ≤ 2 * Real.exp (-T / 2))).mpr
    nlinarith only [hsquare, he0]
  have hfirstCoeff : level * (1 + 2 * ε) ≤ 4 * (1 + ε) := by nlinarith
  have hfirst := mul_le_mul hfirstCoeff hdecay he0.le (by positivity : 0 ≤ 4 * (1 + ε))
  have htailCoeff : 3 + (1 + ε) * level * 3 ≤ 9 * (1 + ε) := by nlinarith
  have htail := mul_le_mul hsqrt htailCoeff
    (by positivity : 0 ≤ 3 + (1 + ε) * level * 3)
    (by positivity : 0 ≤ 2 * Real.exp (-T / 2))
  have hmain : level * (1 + 2 * ε) * Real.exp (-T) + shell / 16 +
      Real.sqrt (3 * Real.exp (-T)) * (3 + (1 + ε) * level * 3) ≤
      22 * (1 + ε) * Real.exp (-T / 2) + shell / 16 := by nlinarith only [hfirst, htail]
  have hmain0 : 0 ≤ level * (1 + 2 * ε) * Real.exp (-T) + shell / 16 +
      Real.sqrt (3 * Real.exp (-T)) * (3 + (1 + ε) * level * 3) := by positivity
  have hfactor : (1 + eta) * (1 + eta) ≤ 4 := by nlinarith
  have hcoeff : 1 + (1 + ε) * level ≤ 3 * (1 + ε) := by nlinarith
  have herr := mul_le_mul_of_nonneg_right hcoeff (div_nonneg htotal0 (by norm_num : (0 : ℝ) ≤ 16))
  have hrest : shell / 4 + 3 * (1 + ε) * (totalShell / 16) ≤ (1 + ε) * totalShell := by
    nlinarith only [htotal, htotal0, mul_nonneg hε htotal0]
  calc
    _ ≤ 4 * (level * (1 + 2 * ε) * Real.exp (-T) + shell / 16 +
        Real.sqrt (3 * Real.exp (-T)) * (3 + (1 + ε) * level * 3)) +
        3 * (1 + ε) * (totalShell / 16) :=
      add_le_add (mul_le_mul_of_nonneg_right hfactor hmain0) herr
    _ ≤ 4 * (22 * (1 + ε) * Real.exp (-T / 2) + shell / 16) +
        3 * (1 + ε) * (totalShell / 16) := by
      linarith only [hmain]
    _ ≤ _ := by nlinarith only [hrest, mul_nonneg (by linarith : 0 ≤ 1 + ε) he.le]

theorem affine_error_envelope_at_precision {ε Q : ℝ} (hε : 0 ≤ ε) :
    100 * (1 + ε) * Real.exp (-(2 * (Q + Real.log (400 * (1 + ε)))) / 2) +
      (1 + ε) * (Real.exp (-Q) / (4 * (1 + ε))) = Real.exp (-Q) / 2 := by
  have ha : 0 < 1 + ε := by linarith
  have hc : 0 < 400 * (1 + ε) := by positivity
  have harg : -(2 * (Q + Real.log (400 * (1 + ε)))) / 2 =
      -Q - Real.log (400 * (1 + ε)) := by ring
  rw [harg, Real.exp_sub, Real.exp_log hc]
  field_simp
  ring

end Erdos3

end

section

namespace Erdos3

noncomputable def affineStabilityInputBudget (p ε L T C modLog parameterLog : ℝ) : ℝ :=
  max p (max (T + 4) (max modLog
    (max (affineComparisonPrimeThreshold (ε / (2 + ε)) (affineComparisonScale ε L T C) + 2 + 2 * parameterLog)
      ((affineRemovalDepth T + affineComparisonTail ε L T : ℕ) : ℝ))))

theorem affineStabilityInputBudget_bounds (p ε L T C modLog parameterLog : ℝ) :
    p ≤ affineStabilityInputBudget p ε L T C modLog parameterLog ∧
    T + 4 ≤ affineStabilityInputBudget p ε L T C modLog parameterLog ∧
    modLog ≤ affineStabilityInputBudget p ε L T C modLog parameterLog ∧
    affineComparisonPrimeThreshold (ε / (2 + ε)) (affineComparisonScale ε L T C) + 2 + 2 * parameterLog ≤
      affineStabilityInputBudget p ε L T C modLog parameterLog ∧
    ((affineRemovalDepth T + affineComparisonTail ε L T : ℕ) : ℝ) ≤
      affineStabilityInputBudget p ε L T C modLog parameterLog := by
  unfold affineStabilityInputBudget
  refine ⟨le_max_left _ _, ?_, ?_, ?_, ?_⟩
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  · exact (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · exact (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

theorem affineStabilityInputBudget_mask {ι : Type*} [Fintype ι]
    (prime : ι → ℕ) (hprime : ∀ i, (prime i).Prime) (hinj : Function.Injective prime)
    (p ε modLog : ℝ) {L T C parameterLog : ℝ} {D : ℕ}
    (hL : 0 ≤ L) (hT : 0 ≤ T) (hC : 0 ≤ C) (hD : 0 < D)
    (hparameter : (D : ℝ) ≤ Real.exp parameterLog) :
    ((affineSamplerPrimeMask prime (ε / (2 + ε)) (affineComparisonScale ε L T C) 1 1 D).card : ℝ) ≤
      affineStabilityInputBudget p ε L T C modLog parameterLog := by
  have hP := (affineComparisonScale_bounds (ε := ε) hL hT hC).1
  have hm := affineSamplerPrimeMask_card_le (ξ := ε / (2 + ε)) prime hprime hinj hP
    (sourceM := 1) (siteM := 1) (sourceLog := 0) (siteLog := 0)
    (by decide) (by decide) hD (by simp) (by simp) hparameter
  have hm' : ((affineSamplerPrimeMask prime (ε / (2 + ε)) (affineComparisonScale ε L T C) 1 1 D).card : ℝ) ≤
      affineComparisonPrimeThreshold (ε / (2 + ε)) (affineComparisonScale ε L T C) + 2 + 2 * parameterLog := by
    simpa only [mul_zero, add_zero] using hm
  exact hm'.trans (affineStabilityInputBudget_bounds p ε L T C modLog parameterLog).2.2.2.1

noncomputable def affineReferenceTargetTime (ε Q : ℝ) : ℝ :=
  2 * (Q + Real.log (400 * (1 + ε)))

noncomputable def affineReferenceTargetShell (ε Q : ℝ) : ℝ :=
  Real.exp (-Q) / (4 * (1 + ε))

theorem affineReferenceTargetTime_nonneg {ε Q : ℝ} (hε : 0 ≤ ε) (hQ : 0 ≤ Q) :
    0 ≤ affineReferenceTargetTime ε Q := by
  have hlog : 0 ≤ Real.log (400 * (1 + ε)) := Real.log_nonneg (by linarith)
  unfold affineReferenceTargetTime
  positivity

theorem affineReferenceTargetShell_pos {ε : ℝ} (Q : ℝ) (hε : 0 ≤ ε) :
    0 < affineReferenceTargetShell ε Q := by
  unfold affineReferenceTargetShell
  positivity

theorem affine_error_envelope_le_precision {ε Q T totalShell : ℝ} (hε : 0 ≤ ε)
    (hT : affineReferenceTargetTime ε Q ≤ T)
    (hshell : totalShell ≤ affineReferenceTargetShell ε Q) :
    100 * (1 + ε) * Real.exp (-T / 2) + (1 + ε) * totalShell ≤ Real.exp (-Q) / 2 := by
  have ht : Real.exp (-T / 2) ≤ Real.exp (-affineReferenceTargetTime ε Q / 2) :=
    Real.exp_le_exp.mpr (by linarith)
  have hfirst := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 100 * (1 + ε))
  have hsecond := mul_le_mul_of_nonneg_left hshell (by linarith : 0 ≤ 1 + ε)
  exact (add_le_add hfirst hsecond).trans_eq (affine_error_envelope_at_precision hε)

theorem affine_error_envelope_lt_target {ε Q T totalShell : ℝ} (hε : 0 ≤ ε)
    (hT : affineReferenceTargetTime ε Q ≤ T)
    (hshell : totalShell ≤ affineReferenceTargetShell ε Q) :
    100 * (1 + ε) * Real.exp (-T / 2) + (1 + ε) * totalShell < Real.exp (-Q) := by
  have h := affine_error_envelope_le_precision hε hT hshell
  linarith [Real.exp_pos (-Q)]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.ScalarDoublingBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem scalarTransfer_doubled_budget (C : ℕ) {p : ℝ} (hp : 2 ≤ p) :
    (2 * p + 2) ^ C ≤ (p + 2) ^ (2 * C) := by
  have hbase : 2 * p + 2 ≤ (p + 2) ^ 2 := by nlinarith
  calc
    _ ≤ ((p + 2) ^ 2) ^ C := pow_le_pow_left₀ (by linarith) hbase C
    _ = _ := (pow_mul _ _ _).symm

theorem scalarTransfer_doubled_log (A : ℕ) (hA : 10 ≤ A) {p : ℝ} (hp : 2 ≤ p) :
    Real.exp ((A : ℝ) * (p + 1)) + 8 ≤ Real.exp ((A : ℝ) * (2 * p + 1)) := by
  have hAr : (10 : ℝ) ≤ A := by exact_mod_cast hA
  have hP : 0 ≤ (A : ℝ) * (p + 1) := by positivity
  have he : 1 ≤ Real.exp ((A : ℝ) * (p + 1)) := by
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr hP
  have hdelta : 9 ≤ Real.exp ((A : ℝ) * p) := by
    nlinarith [Real.add_one_le_exp ((A : ℝ) * p)]
  calc
    _ ≤ Real.exp ((A : ℝ) * (p + 1)) * 9 := by nlinarith
    _ ≤ Real.exp ((A : ℝ) * (p + 1)) * Real.exp ((A : ℝ) * p) :=
      mul_le_mul_of_nonneg_left hdelta (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.ComparableScalarSelectedBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem canonicalScalarTarget_dimension_bounds (d : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    let T := 8 * ((d : ℝ)+1) * (p+1)
    p ≤ T ∧ ∀ n : ℕ, (n : ℝ) ≤ p → 4 * ((d : ℝ)*n+1) ≤ T := by
  intro T
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hdp : 0 ≤ (d : ℝ)*p := mul_nonneg hd hp
  constructor
  · dsimp [T]
    nlinarith
  · intro n hn
    have hdn := mul_le_mul_of_nonneg_left hn hd
    dsimp [T]
    nlinarith

theorem exists_canonicalScalarFinalBudget (d A C : ℕ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ {p : ℝ}, 0 ≤ p →
      let T := 8 * ((d : ℝ)+1) * (p+1)
      let P0 := (A : ℝ) * (T+1)
      let budget := (T+2)^C
      ((d : ℝ)+4) * (budget+P0+20) ≤ (p+D)^D ∧
        budget ≤ (p+D)^D := by
  let T : Polynomial ℕ := 8 * (Polynomial.C d + 1) * (Polynomial.X + 1)
  let Q : Polynomial ℕ := (Polynomial.C d + 4) *
    ((T+2)^C + Polynomial.C A * (T+1) + 20)
  obtain ⟨D, hD, hbound⟩ := exists_natPolynomial_eval_budget Q
  refine ⟨D, hD, ?_⟩
  intro p hp target P0 budget
  have hcost : ((d : ℝ)+4) * (budget+P0+20) ≤ (p+D)^D := by
    simpa [Q, T, target, P0, budget, Polynomial.eval₂_pow] using hbound p hp
  have ht : 0 ≤ target := by dsimp [target]; positivity
  have hP : 0 ≤ P0 := by dsimp [P0]; positivity
  have hb : 0 ≤ budget := by dsimp [budget]; positivity
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  refine ⟨hcost, le_trans ?_ hcost⟩
  nlinarith [mul_nonneg hd (add_nonneg hb hP)]

end Erdos3

end

section

namespace Erdos3

theorem exists_canonicalScalarPrimitiveLogBudget (d marginFactor : ℕ)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ A : ℕ, 3 ≤ A ∧ ∀ {p σ : ℝ} {n : ℕ}, 2 ≤ p →
      (n : ℝ) ≤ p → 0 < σ → σ⁻¹ ≤ Real.exp p →
      let P0 := (A : ℝ) * (p + 1)
      let τ := σ / ((marginFactor : ℝ) * ((n : ℝ) + 1))
      0 ≤ P0 ∧ 3*p+10 ≤ P0 ∧ epsilon⁻¹ ≤ Real.exp P0 ∧
      (probabilityProfileLipschitz : ℝ) ≤ Real.exp P0 ∧
      (d : ℝ) ≤ Real.exp P0 ∧ 2 ≤ Real.exp P0 ∧
      τ⁻¹ ≤ Real.exp P0 ∧ 16 * (2*(d : ℝ)+1) / τ ≤ Real.exp P0 := by
  let M : ℝ := epsilon⁻¹ + (probabilityProfileLipschitz : ℝ) + d +
    marginFactor + 16*(2*(d : ℝ)+1)*marginFactor + 16
  let A : ℕ := ⌈M⌉₊ + 3
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hMA : M ≤ (A : ℝ) := by
    have hh := Nat.le_ceil M
    dsimp [A]
    push_cast
    linarith
  have hA : 3 ≤ A := by dsimp [A]; omega
  refine ⟨A, hA, ?_⟩
  intro p σ n hp hn hσ hσb P0 τ
  have hp0 : 0 ≤ p := by linarith
  have heps0 : 0 ≤ epsilon⁻¹ := inv_nonneg.mpr hepsilon.le
  have hprof0 : 0 ≤ (probabilityProfileLipschitz : ℝ) := probabilityProfileLipschitz.coe_nonneg
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hf0 : (0 : ℝ) ≤ marginFactor := Nat.cast_nonneg _
  have hconst0 : 0 ≤ 16*(2*(d : ℝ)+1)*(marginFactor : ℝ) := by positivity
  have hA16 : (16 : ℝ) ≤ A := by dsimp [M] at hMA; linarith
  have hP0 : 0 ≤ P0 := by dsimp [P0]; positivity
  have hAP0 : (A : ℝ) ≤ P0 := by dsimp [P0]; nlinarith
  have hexp : (A : ℝ) ≤ Real.exp P0 :=
    hAP0.trans (by linarith [Real.add_one_le_exp P0])
  have hscale : (A : ℝ) + 2*p ≤ P0 := by dsimp [P0]; nlinarith
  have hmul (c : ℝ) (hc0 : 0 ≤ c) (hc : c ≤ (A : ℝ)) :
      c * Real.exp (2*p) ≤ Real.exp P0 := by
    have hcExp : c ≤ Real.exp (A : ℝ) :=
      hc.trans (by linarith [Real.add_one_le_exp (A : ℝ)])
    calc
      _ ≤ Real.exp (A : ℝ) * Real.exp (2*p) :=
        mul_le_mul_of_nonneg_right hcExp (Real.exp_nonneg _)
      _ = Real.exp ((A : ℝ)+2*p) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr hscale
  have hnexp : (n : ℝ)+1 ≤ Real.exp p := by linarith [Real.add_one_le_exp p]
  have hinv : τ⁻¹ = (marginFactor : ℝ) * ((n : ℝ)+1) * σ⁻¹ := by
    dsimp [τ]
    rw [inv_div, div_eq_mul_inv]
  have hτbound : τ⁻¹ ≤ (marginFactor : ℝ) * Real.exp (2*p) := by
    rw [hinv]
    calc
      _ ≤ (marginFactor : ℝ) * Real.exp p * Real.exp p := by gcongr
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hKbound : 16*(2*(d : ℝ)+1)/τ ≤
      (16*(2*(d : ℝ)+1)*(marginFactor : ℝ)) * Real.exp (2*p) := by
    rw [div_eq_mul_inv]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hτbound
      (show 0 ≤ 16*(2*(d : ℝ)+1) by positivity)
  refine ⟨hP0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [P0]
    nlinarith
  · apply le_trans _ hexp
    dsimp [M] at hMA
    linarith
  · apply le_trans _ hexp
    dsimp [M] at hMA
    linarith
  · apply le_trans _ hexp
    dsimp [M] at hMA
    linarith
  · linarith
  · apply hτbound.trans (hmul _ hf0 ?_)
    dsimp [M] at hMA
    linarith
  · apply hKbound.trans (hmul _ hconst0 ?_)
    dsimp [M] at hMA
    linarith

end Erdos3

end

section

namespace Erdos3

theorem exists_canonicalScalarSelectedBudget (E d : ℕ) (hE : 2 ≤ E)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hepsilon1 : epsilon ≤ 1) :
    ∃ A C F : ℕ, 3 ≤ A ∧ 2 ≤ C ∧ 2 ≤ F ∧
    ∀ (n : ℕ) {p σ : ℝ}, 2 ≤ p → (n : ℝ) ≤ p →
      0 < σ → σ⁻¹ ≤ Real.exp p →
    let target := 8 * ((d : ℝ) + 1) * (p + 1)
    let P0 := (A : ℝ) * (target + 1)
    let budget := (target + 2) ^ C
    let τ := unconditionedSpatialTrimFraction n σ
    p ≤ target ∧ 2 ≤ target ∧ (n : ℝ) ≤ target ∧
      4 * ((d : ℝ) * n + 1) ≤ target ∧
      0 ≤ P0 ∧ 3 * target + 10 ≤ P0 ∧
      epsilon⁻¹ ≤ Real.exp P0 ∧
      (probabilityProfileLipschitz : ℝ) ≤ Real.exp P0 ∧
      (d : ℝ) ≤ Real.exp P0 ∧ 2 ≤ Real.exp P0 ∧
      τ⁻¹ ≤ Real.exp P0 ∧ 16 * (2 * (d : ℝ) + 1) / τ ≤ Real.exp P0 ∧
      0 ≤ budget ∧
      scalarInitialThreshold E ((d + 1) * n) n d epsilon target P0 ≤ budget ∧
      ((d : ℝ) + 4) * (budget + P0 + 20) ≤ (p + F) ^ F ∧
      budget ≤ (p + F) ^ F := by
  obtain ⟨A, hA, hprimitive⟩ := exists_canonicalScalarPrimitiveLogBudget d 32 hepsilon
  obtain ⟨C, hC, hthreshold⟩ := exists_scalarInitialThreshold_power E d A hE hepsilon hepsilon1
  obtain ⟨F, hF, hfinal⟩ := exists_canonicalScalarFinalBudget d A C
  refine ⟨A, C, F, hA, hC, hF, ?_⟩
  intro n p σ hp hn hσ hσinv target P0 budget τ
  have hp0 : 0 ≤ p := by linarith
  have ht := canonicalScalarTarget_dimension_bounds d hp0
  have hpTarget : p ≤ target := ht.1
  have htarget : 2 ≤ target := hp.trans hpTarget
  have hnTarget : (n : ℝ) ≤ target := hn.trans hpTarget
  have hσTarget : σ⁻¹ ≤ Real.exp target := hσinv.trans (Real.exp_le_exp.mpr hpTarget)
  obtain ⟨hP0, htargetP0, hepsP0, hprofile, hdP0, htwoP0, hτP0, hKP0⟩ :=
    hprimitive htarget hnTarget hσ hσTarget
  have hbudget0 : 0 ≤ budget := pow_nonneg (by linarith) _
  have hbudget : scalarInitialThreshold E ((d + 1) * n) n d epsilon target P0 ≤ budget := by
    apply hthreshold _ _ target htarget _ hnTarget hepsP0
    push_cast
    gcongr
  exact ⟨hpTarget, htarget, hnTarget, ht.2 n hn, hP0, htargetP0, hepsP0, hprofile,
    hdP0, htwoP0, hτP0, hKP0, hbudget0, hbudget, (hfinal hp0).1, (hfinal hp0).2⟩

end Erdos3

end

section

namespace Erdos3

theorem exists_comparableScalarSelectedBudget (E d r : ℕ)
    (hE : 2 ≤ E) (hd : 2 ≤ d) (hr : 2 ≤ r)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hepsilon1 : epsilon ≤ 1) :
    ∃ A C F : ℕ, 3 ≤ A ∧ 2 ≤ C ∧ 2 ≤ F ∧
    ∀ (n : ℕ) {p σ : ℝ}, 2 ≤ p → (n : ℝ) ≤ p →
      0 < σ → σ⁻¹ ≤ Real.exp p →
    let D := r * d
    let target := 8 * ((D : ℝ) + 1) * (p + 1)
    let P0 := (A : ℝ) * (target + 1)
    let budget := (target + 2) ^ C
    let τ := unconditionedSpatialTrimFraction n σ
    p ≤ target ∧ 2 ≤ target ∧ (n : ℝ) ≤ target ∧
      4 * ((d : ℝ) * n + 1) ≤ target ∧
      0 ≤ P0 ∧ 3 * target + 10 ≤ P0 ∧
      epsilon⁻¹ ≤ Real.exp P0 ∧
      (probabilityProfileLipschitz : ℝ) ≤ Real.exp P0 ∧
      (D : ℝ) ≤ Real.exp P0 ∧ (d : ℝ) ≤ Real.exp P0 ∧
      (r : ℝ) + 1 ≤ Real.exp P0 ∧ 2 ≤ Real.exp P0 ∧
      τ⁻¹ ≤ Real.exp P0 ∧ 16 * (2 * (D : ℝ) + 1) / τ ≤ Real.exp P0 ∧
      0 ≤ budget ∧
      scalarInitialThreshold E ((d + 1) * n) n d epsilon target P0 ≤ budget ∧
      ((D : ℝ) + 4) * (budget + P0 + 20) ≤ (p + F) ^ F ∧
      budget ≤ (p + F) ^ F := by
  obtain ⟨A, hA, hprimitive⟩ := exists_canonicalScalarPrimitiveLogBudget (r*d) 32 hepsilon
  obtain ⟨C, hC, hthreshold⟩ := exists_scalarInitialThreshold_power E d A hE hepsilon hepsilon1
  obtain ⟨F, hF, hfinal⟩ := exists_canonicalScalarFinalBudget (r*d) A C
  refine ⟨A, C, F, hA, hC, hF, ?_⟩
  intro n p σ hp hn hσ hσinv D target P0 budget τ
  have hp0 : 0 ≤ p := by linarith
  have hdD : d ≤ D := by
    have hh := Nat.mul_le_mul_right d hr
    dsimp [D]
    omega
  have hrD : r+1 ≤ D := by
    have hh := Nat.mul_le_mul_left r hd
    dsimp [D]
    omega
  have ht := canonicalScalarTarget_dimension_bounds D hp0
  have hpTarget : p ≤ target := ht.1
  have htarget : 2 ≤ target := hp.trans hpTarget
  have hnTarget : (n : ℝ) ≤ target := hn.trans hpTarget
  have hσTarget : σ⁻¹ ≤ Real.exp target := hσinv.trans (Real.exp_le_exp.mpr hpTarget)
  obtain ⟨hP0, htargetP0, hepsP0, hprofile, hDP0, htwoP0, hτP0, hKP0⟩ :=
    hprimitive htarget hnTarget hσ hσTarget
  have hdP0 : (d : ℝ) ≤ Real.exp P0 := (Nat.cast_le.mpr hdD).trans hDP0
  have hrP0 : (r : ℝ)+1 ≤ Real.exp P0 := by
    have hh : ((r+1 : ℕ) : ℝ) ≤ Real.exp P0 := (Nat.cast_le.mpr hrD).trans hDP0
    simpa only [Nat.cast_add, Nat.cast_one] using hh
  have hframe : 4 * ((d : ℝ)*n+1) ≤ target := by
    apply le_trans _ (ht.2 n hn)
    gcongr
  have hbudget0 : 0 ≤ budget := pow_nonneg (by linarith) _
  have hbudget : scalarInitialThreshold E ((d + 1) * n) n d epsilon target P0 ≤ budget := by
    apply hthreshold _ _ target htarget _ hnTarget hepsP0
    push_cast
    gcongr
  exact ⟨hpTarget, htarget, hnTarget, hframe, hP0, htargetP0, hepsP0, hprofile,
    hDP0, hdP0, hrP0, htwoP0, hτP0, hKP0, hbudget0, hbudget,
    (hfinal hp0).1, (hfinal hp0).2⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.CanonicalScalarFamilyMass
noncomputable section
namespace OAI

section

namespace Erdos3

theorem canonicalScalarFamily_error_le (d : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    Real.exp (-(8 * ((d : ℝ)+1) * (p+1))) ≤ Real.exp (-p) :=
  Real.exp_le_exp.mpr (neg_le_neg (canonicalScalarTarget_dimension_bounds d hp).1)

theorem canonicalScalarFamilyMass (d cardFamily : ℕ) {p mass : ℝ}
    (hp : 0 ≤ p) (hcard : (cardFamily : ℝ) ≤ Real.exp p)
    (hmass : Real.exp (-p) ≤ mass) :
    let target := 8 * ((d : ℝ)+1) * (p+1)
    (cardFamily : ℝ) * Real.exp (-target) < mass := by
  intro target
  have htarget : 2*p < target := by
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    have hdp := mul_nonneg hd hp
    dsimp [target]
    nlinarith
  calc
    _ ≤ Real.exp p * Real.exp (-target) :=
      mul_le_mul_of_nonneg_right hcard (Real.exp_nonneg _)
    _ = Real.exp (p-target) := by rw [← Real.exp_add, sub_eq_add_neg]
    _ < Real.exp (-p) := Real.exp_lt_exp.mpr (by linarith)
    _ ≤ mass := hmass

end Erdos3

end

end OAI
end

