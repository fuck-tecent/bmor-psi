import Conjectures.Erdos.ProgressionsPort.G0175
import Conjectures.Erdos.ProgressionsPort.G0176
import Conjectures.Erdos.ProgressionsPort.G0177
import Conjectures.Erdos.ProgressionsPort.G0178
import Conjectures.Erdos.ProgressionsPort.G0179

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Geometry.ActualFixedSpatialRetainedPatchEndpoint
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal
open BoxProgressionPartition

theorem exists_spatially_frozen_slice {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : ι → ℕ) (hN : ∀ i, 0 < N i) (q : ℕ) (hq : 0 < q)
    (score : (∀ i, Fin (N i)) → ℝ) (F : (ι → ℝ) → (∀ i, Fin (N i)) → ℝ)
    (Λ : ℝ≥0) (hF : ∀ x, LipschitzWith Λ (fun z => F z x))
    {C τ ρ θ S : ℝ} (hC : 0 ≤ C) (hτ : 0 ≤ τ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hθ : 0 < θ)
    (hscoreBound : ∀ x, |score x| ≤ 1)
    (hcap : ∀ x, F (normalizedPoint x) x ∈ Set.Icc (0 : ℝ) C)
    (hlarge : ∀ i, 2 * (q : ℝ) ≤ ρ * N i)
    (hscore : S ≤ 𝔼 x, score x * F (normalizedPoint x) x)
    (hbudget : τ + Λ * ρ + C * θ < S) :
    ∃ A : ResidueBoxSlice N q,
      (∀ i, θ * ρ * N i / (4 * q * (Fintype.card ι + 1)) ≤ (A.length i : ℝ)) ∧
      (∀ i, 0 < A.length i) ∧
      τ < 𝔼 j : (∀ i, Fin (A.length i)), score (A.point j) * F A.center (A.point j) := by
  obtain ⟨H, hH, hfit, hwidth, hlower⟩ := exists_box_block_mesh N q hq hρ hρ1 hlarge
  let P := fun i => FiniteProgressionPartition.blocks (N i) q (H i) hq (hH i)
  let L : ι → ℝ := fun i => θ * H i / (2 * (Fintype.card ι + 1))
  have hL (i) : 0 ≤ L i := by dsimp only [L]; positivity
  have hsmall : (∑ i, (Fintype.card (P i).Label : ℝ) * L i / N i) ≤ θ :=
    boxBlock_short_side_budget N H q hN hH hfit hθ.le
  have hwidthP (a : ∀ i, (P i).Label) (i) :
      ((P i).step (a i) : ℝ) * (P i).length (a i) ≤ ρ * N i := by
    have hlen : ((P i).length (a i) : ℝ) ≤ H i := by
      exact_mod_cast truncatedProgressionLength_le (N i) (progressionBlockStart (a i)) q (H i)
    exact (mul_le_mul_of_nonneg_left hlen (Nat.cast_nonneg q)).trans (hwidth i)
  obtain ⟨a, ha, hs⟩ := exists_long_spatially_frozen_box P hN L hL score F Λ hF hC hτ hρ.le
    hscoreBound hcap hwidthP hscore
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hsmall hC)).trans_lt hbudget)
  let A := ResidueBoxSlice.ofBlocks H hq hH a
  have hlen (i) : θ * ρ * N i / (4 * q * (Fintype.card ι + 1)) ≤ (A.length i : ℝ) := by
    apply le_trans _ (ha i)
    dsimp only [L]
    calc
      _ = θ * (ρ * N i / (2 * q)) / (2 * (Fintype.card ι + 1)) := by
        have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
        have hn0 : (Fintype.card ι : ℝ) + 1 ≠ 0 := by positivity
        field_simp
        ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hlower i) hθ.le) (by positivity)
  refine ⟨A, hlen, ?_, ?_⟩
  · intro i
    have hp : (0 : ℝ) < θ * ρ * N i / (4 * q * (Fintype.card ι + 1)) := by
      have hNi : (0 : ℝ) < N i := by exact_mod_cast hN i
      have hqi : (0 : ℝ) < q := by exact_mod_cast hq
      positivity
    exact_mod_cast hp.trans_le (hlen i)
  · have hcenter : A.center = normalizedStart P a := rfl
    have hpoint (j : ∀ i, Fin (A.length i)) : A.point j = point P a j :=
      ResidueBoxSlice.ofBlocks_point H hq hH a j
    simpa only [hcenter, hpoint] using hs

end Erdos3

end

section

namespace Erdos3

open scoped NNReal BigOperators

noncomputable def bufferedSpatialWeight {Ω Θ : Type*} {m : ℕ}
    (χ : PatchKernel m) (x : Ω → Fin m → ℝ) (T : Ω → (Fin m → ℤ) → ℝ)
    (G : Θ → Ω → (Fin m → ℤ) → ℝ) (z : Θ) (u : Ω) : ℝ :=
  ∑' b, χ.value (fun i => x u i - (b i : ℝ)) * G z u b * T u b

theorem bufferedSpatialWeight_eq_nearest {Ω Θ : Type*} {m : ℕ}
    (χ : PatchKernel m) (x : Ω → Fin m → ℝ) (T : Ω → (Fin m → ℤ) → ℝ)
    (G : Θ → Ω → (Fin m → ℤ) → ℝ) (z : Θ) (u : Ω) :
    bufferedSpatialWeight χ x T G z u =
      χ.value (fun i => x u i - (nearestIntegerLift (x u) i : ℝ)) *
        G z u (nearestIntegerLift (x u)) * T u (nearestIntegerLift (x u)) := by
  simpa only [bufferedSpatialWeight, mul_assoc] using
    χ.buffered_sum_eq_nearest (x u) (fun b => G z u b * T u b)

theorem bufferedSpatialWeight_mem_Icc {Ω Θ : Type*} {m : ℕ}
    (χ : PatchKernel m) (x : Ω → Fin m → ℝ) (T : Ω → (Fin m → ℤ) → ℝ)
    (G : Θ → Ω → (Fin m → ℤ) → ℝ) {C : ℝ}
    (hT : ∀ u b, T u b ∈ Set.Icc (0 : ℝ) 1)
    (hG : ∀ z u b, G z u b ∈ Set.Icc (0 : ℝ) C) (z : Θ) (u : Ω) :
    bufferedSpatialWeight χ x T G z u ∈ Set.Icc (0 : ℝ) C := by
  rw [bufferedSpatialWeight_eq_nearest]
  have ht := hT u (nearestIntegerLift (x u))
  have hg := hG z u (nearestIntegerLift (x u))
  constructor
  · exact mul_nonneg (mul_nonneg (χ.nonneg _) hg.1) ht.1
  · calc
      _ = (χ.value _ * T u (nearestIntegerLift (x u))) * G z u (nearestIntegerLift (x u)) := by ring
      _ ≤ G z u (nearestIntegerLift (x u)) :=
        mul_le_of_le_one_left hg.1 ((mul_le_of_le_one_left ht.1 (χ.le_one _)).trans ht.2)
      _ ≤ C := hg.2

theorem bufferedSpatialWeight_lipschitz {Ω Θ : Type*} [PseudoMetricSpace Θ] {m : ℕ}
    (χ : PatchKernel m) (x : Ω → Fin m → ℝ) (T : Ω → (Fin m → ℤ) → ℝ)
    (G : Θ → Ω → (Fin m → ℤ) → ℝ) (Λ : ℝ≥0)
    (hT : ∀ u b, T u b ∈ Set.Icc (0 : ℝ) 1)
    (hG : ∀ u b, LipschitzWith Λ (fun z => G z u b)) (u : Ω) :
    LipschitzWith Λ (fun z => bufferedSpatialWeight χ x T G z u) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  rw [bufferedSpatialWeight_eq_nearest, bufferedSpatialWeight_eq_nearest, Real.dist_eq]
  let b := nearestIntegerLift (x u)
  let c := χ.value (fun i => x u i - (b i : ℝ)) * T u b
  have hc0 : 0 ≤ c := mul_nonneg (χ.nonneg _) (hT u b).1
  have hc1 : c ≤ 1 := (mul_le_of_le_one_left (hT u b).1 (χ.le_one _)).trans (hT u b).2
  have heq : χ.value (fun i => x u i - (b i : ℝ)) * G z u b * T u b -
      χ.value (fun i => x u i - (b i : ℝ)) * G w u b * T u b = c * (G z u b - G w u b) := by
    dsimp only [c]
    ring
  change |χ.value _ * G z u b * T u b - χ.value _ * G w u b * T u b| ≤ _
  rw [heq, abs_mul, abs_of_nonneg hc0]
  exact (mul_le_of_le_one_left (abs_nonneg _) hc1).trans
    (by simpa only [Real.dist_eq] using (hG u b).dist_le_mul z w)

theorem exists_spatially_frozen_buffered_slice {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : ι → ℕ) (hN : ∀ i, 0 < N i) (q : ℕ) (hq : 0 < q) {m : ℕ}
    (χ : PatchKernel m) (x : (∀ i, Fin (N i)) → Fin m → ℝ)
    (T : (∀ i, Fin (N i)) → (Fin m → ℤ) → ℝ)
    (G : (ι → ℝ) → (∀ i, Fin (N i)) → (Fin m → ℤ) → ℝ)
    (score : (∀ i, Fin (N i)) → ℝ) (Λ : ℝ≥0)
    (hT : ∀ u b, T u b ∈ Set.Icc (0 : ℝ) 1)
    (hG : ∀ u b, LipschitzWith Λ (fun z => G z u b))
    {C τ ρ θ S : ℝ} (hC : 0 ≤ C) (hτ : 0 ≤ τ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hθ : 0 < θ)
    (hGcap : ∀ z u b, G z u b ∈ Set.Icc (0 : ℝ) C)
    (hscoreBound : ∀ u, |score u| ≤ 1) (hlarge : ∀ i, 2 * (q : ℝ) ≤ ρ * N i)
    (hscore : S ≤ 𝔼 u, score u * bufferedSpatialWeight χ x T G (BoxProgressionPartition.normalizedPoint u) u)
    (hbudget : τ + Λ * ρ + C * θ < S) :
    ∃ A : ResidueBoxSlice N q,
      (∀ i, θ * ρ * N i / (4 * q * (Fintype.card ι + 1)) ≤ (A.length i : ℝ)) ∧
      (∀ i, 0 < A.length i) ∧
      τ < 𝔼 j : (∀ i, Fin (A.length i)),
        score (A.point j) * bufferedSpatialWeight χ x T G A.center (A.point j) := by
  exact exists_spatially_frozen_slice N hN q hq score (bufferedSpatialWeight χ x T G) Λ
    (bufferedSpatialWeight_lipschitz χ x T G Λ hT hG) hC hτ hρ hρ1 hθ hscoreBound
    (fun u => bufferedSpatialWeight_mem_Icc χ x T G hT hGcap _ u) hlarge hscore hbudget

end Erdos3

end

section

namespace Erdos3

open _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped NNReal BigOperators

theorem ResidueBoxSlice.point_cast {ι : Type*} {N : ι → ℕ} {q : ℕ}
    (A : ResidueBoxSlice N q) (j : ∀ i, Fin (A.length i)) :
    (fun i => ((A.point j i).val : ZMod q)) = fun i => (A.start i : ZMod q) := by
  funext i
  simp [ResidueBoxSlice.point]

theorem exists_spatially_localized_patch {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    (N : ι → ℕ) (hN : ∀ i, 0 < N i) (q₀ : ℕ) (hq₀ : 0 < q₀) {s d E m : ℕ}
    (w : Fin d → ℕ) (hw : ∀ j, 1 ≤ w j) (hws : ∀ j, w j ≤ s) (hmono : Monotone w)
    (P : Fin d → MvPolynomial σ ℝ) (hP : ∀ j, P j ∈ weightedSupportLE (fun _ : σ => 1) (w j))
    (p : Fin m → ℕ) (B : WeightedParameterPatch (σ ⊕ Fin m) (Sum.elim (fun _ => 1) p) s E)
    (χ : PatchKernel m) (M : Fin m → Fin d → ℤ) (K : ℝ≥0)
    (hM : ∀ i, (∑ j, |(M i j : ℝ)|) ≤ K) (hweight : ∀ i j, M i j ≠ 0 → w j ≤ p i)
    (G : (ι → ℝ) → (ι → ZMod q₀) → (Fin m → ℤ) → (Fin m → ℝ) → ℝ)
    (Λ L C : ℝ≥0) (hC : 1 ≤ C)
    (hGspace : ∀ r b y, LipschitzWith Λ (fun z => G z r b y))
    (hGlift : ∀ z r b, LipschitzWith L (G z r b))
    (hGcap : ∀ z r b y, G z r b y ∈ Set.Icc (0 : ℝ) C)
    (hinvariant : ∀ z r c k, G z r (recoveredIntegerLift M c k) = G z r c)
    (q : ℕ) (hq : 8 ≤ q) (hmesh : 16 * (K : ℝ) ≤ q)
    (t : (∀ i, Fin (N i)) → σ → ℝ) (score : (∀ i, Fin (N i)) → ℝ)
    {τ ρ θ S : ℝ} (hτ : 0 ≤ τ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hθ : 0 < θ)
    (hscoreBound : ∀ u, |score u| ≤ 1) (hlarge : ∀ i, 2 * (q₀ : ℝ) ≤ ρ * N i)
    (hscore : S ≤ 𝔼 u, score u * ∑' b : Fin m → ℤ,
      χ.value (fun i => realIntegerMatrix M (fun j => aeval (t u) (P j)) i - (b i : ℝ)) *
        G (BoxProgressionPartition.normalizedPoint u) (fun i => ((u i).val : ZMod q₀)) b
          (fun i => realIntegerMatrix M (fun j => aeval (t u) (P j)) i - (b i : ℝ)) *
        B.value (Sum.elim (t u) (fun i => (b i : ℝ))))
    (hbudget : τ + Λ * ρ + C * θ < S) :
    ∃ (A : ResidueBoxSlice N q₀) (Q : PolynomialPatch σ s (d + E)),
      (∀ i, θ * ρ * N i / (4 * q₀ * (Fintype.card ι + 1)) ≤ (A.length i : ℝ)) ∧
      (∀ i, 0 < A.length i) ∧
      Q.kernel.lip ≤ (q : ℝ≥0) * (2 * (q : ℝ≥0) ^ d + 1) +
        (χ.lip + L / C) * K + B.kernel.lip ∧
      τ / ((C : ℝ) * (q : ℝ) ^ d) ≤
        𝔼 j : (∀ i, Fin (A.length i)), score (A.point j) * Q.value (t (A.point j)) := by
  let x : (∀ i, Fin (N i)) → Fin m → ℝ :=
    fun u => realIntegerMatrix M (fun j => aeval (t u) (P j))
  let T : (∀ i, Fin (N i)) → (Fin m → ℤ) → ℝ :=
    fun u b => B.value (Sum.elim (t u) (fun i => (b i : ℝ)))
  let W : (ι → ℝ) → (∀ i, Fin (N i)) → (Fin m → ℤ) → ℝ :=
    fun z u b => G z (fun i => ((u i).val : ZMod q₀)) b (fun i => x u i - (b i : ℝ))
  obtain ⟨A, hlength, hpos, hs⟩ := exists_spatially_frozen_buffered_slice N hN q₀ hq₀ χ x T W
    score Λ (fun u b => B.value_mem_Icc _) (fun u b => hGspace _ _ _) C.coe_nonneg hτ hρ hρ1 hθ
    (fun z u b => hGcap _ _ _ _) hscoreBound hlarge hscore hbudget
  let F := G A.center (fun i => (A.start i : ZMod q₀))
  have hlocalized : τ ≤ 𝔼 j : (∀ i, Fin (A.length i)), score (A.point j) * ∑' b : Fin m → ℤ,
      χ.value (fun i => x (A.point j) i - (b i : ℝ)) *
        F b (fun i => x (A.point j) i - (b i : ℝ)) * T (A.point j) b := by
    apply hs.le.trans_eq
    apply Finset.expect_congr rfl
    intro j _
    apply congrArg (fun a => score (A.point j) * a)
    apply tsum_congr
    intro b
    change χ.value _ * G A.center (fun i => ((A.point j i).val : ZMod q₀)) b _ * _ = _
    rw [A.point_cast j]
  obtain ⟨Q, hQlip, hQscore⟩ := exists_fiberwise_weighted_patch w hw hws hmono P hP p B χ F L C hC
    (hGlift A.center _) (hGcap A.center _) M K hM hweight (hinvariant A.center _) q hq hmesh
    (fun j => t (A.point j)) (fun j => score (A.point j)) hlocalized
  exact ⟨A, Q, hlength, hpos, hQlip, hQscore⟩

end Erdos3

end

section

namespace Erdos3

noncomputable def spatialPatchExtractionCost (L : ℝ) : ℝ := 20 * (L + 1) ^ 2

private theorem extraction_exp_two {L : ℝ} (hL : 1 ≤ L) : 2 ≤ Real.exp L := by
  linarith only [hL, Real.add_one_le_exp L]

private theorem extraction_exp_four {L : ℝ} (hL : 1 ≤ L) : 4 ≤ Real.exp (2 * L) := by
  have h := extraction_exp_two hL
  have he : Real.exp (2 * L) = Real.exp L * Real.exp L := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  nlinarith

theorem spatialPatchExtraction_radius {L : ℝ} (hL : 1 ≤ L) :
    0 < Real.exp (-4 * L) ∧ Real.exp (-4 * L) ≤ 1 := by
  exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by linarith)⟩

theorem spatialPatchExtraction_strict_budget {L Λ C S : ℝ}
    (hL : 1 ≤ L) (hΛ : Λ ≤ Real.exp L) (hC : C ≤ Real.exp L)
    (hS : Real.exp (-L) ≤ S) :
    Real.exp (-3 * L) + Λ * Real.exp (-4 * L) + C * Real.exp (-4 * L) < S := by
  have hprod : Real.exp L * Real.exp (-4 * L) = Real.exp (-3 * L) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hΛ' : Λ * Real.exp (-4 * L) ≤ Real.exp (-3 * L) := by
    rw [← hprod]
    exact mul_le_mul_of_nonneg_right hΛ (Real.exp_nonneg _)
  have hC' : C * Real.exp (-4 * L) ≤ Real.exp (-3 * L) := by
    rw [← hprod]
    exact mul_le_mul_of_nonneg_right hC (Real.exp_nonneg _)
  have he : Real.exp (2 * L) * Real.exp (-3 * L) = Real.exp (-L) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hh := mul_le_mul_of_nonneg_right (extraction_exp_four hL) (Real.exp_nonneg (-3 * L))
  rw [he] at hh
  have hp := Real.exp_pos (-3 * L)
  linarith

theorem spatialPatchExtraction_side_lower {L : ℝ} (hL : 1 ≤ L)
    (q₀ n : ℕ) (hq₀ : 0 < q₀) (hq₀bound : (q₀ : ℝ) ≤ Real.exp L)
    (hn : (n : ℝ) ≤ L) :
    Real.exp (-spatialPatchExtractionCost L) ≤
      Real.exp (-4 * L) * Real.exp (-4 * L) / (4 * (q₀ : ℝ) * (n + 1)) := by
  have hdenpos : 0 < 4 * (q₀ : ℝ) * (n + 1) := by positivity
  have hnexp : (n : ℝ) + 1 ≤ Real.exp L := by
    linarith only [hn, Real.add_one_le_exp L]
  have hden : 4 * (q₀ : ℝ) * (n + 1) ≤ Real.exp (4 * L) := by
    calc
      _ ≤ Real.exp (2 * L) * Real.exp L * Real.exp L := by
        exact mul_le_mul (mul_le_mul (extraction_exp_four hL) hq₀bound
          (by positivity) (Real.exp_nonneg _)) hnexp (by positivity) (by positivity)
      _ = Real.exp (4 * L) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
  have hcost : 12 * L ≤ spatialPatchExtractionCost L := by
    unfold spatialPatchExtractionCost
    nlinarith [sq_nonneg L]
  have hbase : Real.exp (-12 * L) ≤
      Real.exp (-4 * L) * Real.exp (-4 * L) / (4 * (q₀ : ℝ) * (n + 1)) := by
    apply (le_div_iff₀ hdenpos).mpr
    calc
      _ ≤ Real.exp (-12 * L) * Real.exp (4 * L) :=
        mul_le_mul_of_nonneg_left hden (Real.exp_nonneg _)
      _ = Real.exp (-4 * L) * Real.exp (-4 * L) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
  exact (Real.exp_le_exp.mpr (by linarith : -spatialPatchExtractionCost L ≤ -12 * L)).trans hbase

theorem spatialPatchExtraction_large {L N : ℝ} (hL : 1 ≤ L)
    (q₀ : ℕ) (hq₀ : (q₀ : ℝ) ≤ Real.exp L)
    (hN : Real.exp (spatialPatchExtractionCost L) ≤ N) :
    2 * (q₀ : ℝ) ≤ Real.exp (-4 * L) * N := by
  have hcost : 6 * L ≤ spatialPatchExtractionCost L := by
    unfold spatialPatchExtractionCost
    nlinarith [sq_nonneg L]
  calc
    _ ≤ 2 * Real.exp L := mul_le_mul_of_nonneg_left hq₀ (by norm_num)
    _ ≤ Real.exp L * Real.exp L :=
      mul_le_mul_of_nonneg_right (extraction_exp_two hL) (Real.exp_nonneg L)
    _ = Real.exp (2 * L) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-4 * L + spatialPatchExtractionCost L) :=
      Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (-4 * L) * Real.exp (spatialPatchExtractionCost L) := Real.exp_add _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hN (Real.exp_nonneg _)

theorem spatialPatchExtraction_gain_lower {L C : ℝ} (hL : 1 ≤ L)
    (hCpos : 0 < C) (hC : C ≤ Real.exp L) (q d : ℕ) (hq : 0 < q)
    (hqd : (q : ℝ) ^ d ≤ Real.exp (6 * L ^ 2)) :
    Real.exp (-spatialPatchExtractionCost L) ≤
      Real.exp (-3 * L) / (C * (q : ℝ) ^ d) := by
  have hdenpos : 0 < C * (q : ℝ) ^ d := by positivity
  have hden : C * (q : ℝ) ^ d ≤ Real.exp (L + 6 * L ^ 2) := by
    calc
      _ ≤ Real.exp L * Real.exp (6 * L ^ 2) :=
        mul_le_mul hC hqd (by positivity) (Real.exp_nonneg _)
      _ = _ := (Real.exp_add _ _).symm
  have hcost : 6 * L ^ 2 + 4 * L ≤ spatialPatchExtractionCost L := by
    unfold spatialPatchExtractionCost
    nlinarith [sq_nonneg L]
  have hbase : Real.exp (-(6 * L ^ 2 + 4 * L)) ≤
      Real.exp (-3 * L) / (C * (q : ℝ) ^ d) := by
    apply (le_div_iff₀ hdenpos).mpr
    calc
      _ ≤ Real.exp (-(6 * L ^ 2 + 4 * L)) * Real.exp (L + 6 * L ^ 2) :=
        mul_le_mul_of_nonneg_left hden (Real.exp_nonneg _)
      _ = Real.exp (-3 * L) := by
        rw [← Real.exp_add]
        congr 1
        ring
  exact (Real.exp_le_exp.mpr (by linarith :
    -spatialPatchExtractionCost L ≤ -(6 * L ^ 2 + 4 * L))).trans hbase

end Erdos3

end

section

namespace Erdos3

theorem spatialPatchExtractionCost_le_power {p L : ℝ} {a : ℕ}
    (hp : 2 ≤ p) (hL : 0 ≤ L) (hbudget : L ≤ (p + 2) ^ a) :
    spatialPatchExtractionCost L ≤ (p + 2) ^ (2 * a + 4) := by
  have hb : 1 ≤ p + 2 := by linarith
  have hpow : 1 ≤ (p + 2) ^ a := one_le_pow₀ hb
  have hplus : L + 1 ≤ 2 * (p + 2) ^ a := by linarith
  have hfour : (80 : ℝ) ≤ (p + 2) ^ 4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4)
      (by linarith : (4 : ℝ) ≤ p + 2) 4
    norm_num at h
    linarith
  unfold spatialPatchExtractionCost
  calc
    20 * (L + 1) ^ 2 ≤ 20 * (2 * (p + 2) ^ a) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hplus 2) (by norm_num)
    _ = 80 * ((p + 2) ^ a) ^ 2 := by ring
    _ ≤ (p + 2) ^ 4 * ((p + 2) ^ a) ^ 2 :=
      mul_le_mul_of_nonneg_right hfour (sq_nonneg _)
    _ = (p + 2) ^ (2 * a + 4) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal Classical

theorem relativePatchSliceScore_reparamPatch {X : Type*} [Fintype X]
    {s d q : ℕ} {N : X → ℕ} (S : ResidueBoxSlice N q)
    (f : (X → ℤ) → ℝ) (target : ℝ) (A : PolynomialPatch X s d) :
    relativePatchSliceScore S f target (S.reparamPatch A) =
      (𝔼 j : (∀ i, Fin (S.length i)),
        (f (fun i => ((S.point j i).val : ℤ)) - target) *
          A.value (fun i => ((S.point j i).val : ℝ))) := by
  unfold relativePatchSliceScore
  apply Finset.expect_congr rfl
  intro j _
  rw [S.reparamPatch_value]

theorem relativePatchSliceConclusion_of_spatially_localized_patch
    {X : Type*} [Fintype X] {s d q rankBound : ℕ} {N : X → ℕ}
    (S : ResidueBoxSlice N q) (hq : 0 < q)
    (f : (X → ℤ) → ℝ) (target cost gain : ℝ)
    (A : PolynomialPatch X s d) (lip : ℝ≥0)
    (hrank : d ≤ rankBound)
    (hlength : ∀ i, Real.exp (-cost) * (N i : ℝ) ≤ S.length i)
    (hlip : A.kernel.lip ≤ lip)
    (hbudget : (d : ℝ) + Real.log (1 + (lip : ℝ)) ≤ cost)
    (hgain : Real.exp (-cost) ≤ gain)
    (hscore : gain ≤
      (𝔼 j : (∀ i, Fin (S.length i)),
        (f (fun i => ((S.point j i).val : ℤ)) - target) *
          A.value (fun i => ((S.point j i).val : ℝ)))) :
    RelativePatchSliceConclusion s N f target rankBound cost := by
  refine ⟨q, hq, S, d, S.reparamPatch A, hlength, hrank, ?_, ?_⟩
  · apply le_trans _ hbudget
    unfold relativePatchComplexity
    rw [S.reparamPatch_kernel]
    apply add_le_add le_rfl
    apply Real.log_le_log (by positivity)
    exact add_le_add le_rfl (show (A.kernel.lip : ℝ) ≤ lip from hlip)
  · rw [relativePatchSliceScore_reparamPatch]
    exact hgain.trans hscore

end Erdos3

end

section

namespace Erdos3

open _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators NNReal Classical

theorem relativePatchSliceConclusion_of_discounted_spatial_buffered_score
    {X : Type*} [Fintype X] [DecidableEq X] (N : X → ℕ) (hN : ∀ i, 0 < N i)
    (q₀ : ℕ) (hq₀ : 0 < q₀) {s d E m rankBound : ℕ}
    (w : Fin d → ℕ) (hw : ∀ j, 1 ≤ w j) (hws : ∀ j, w j ≤ s) (hmono : Monotone w)
    (P : Fin d → MvPolynomial X ℝ) (hP : ∀ j, P j ∈ weightedSupportLE (fun _ : X => 1) (w j))
    (p : Fin m → ℕ) (B : WeightedParameterPatch (X ⊕ Fin m) (Sum.elim (fun _ => 1) p) s E)
    (χ : PatchKernel m) (M : Fin m → Fin d → ℤ) (K : ℝ≥0)
    (hM : ∀ i, (∑ j, |(M i j : ℝ)|) ≤ K) (hweight : ∀ i j, M i j ≠ 0 → w j ≤ p i)
    (G : (X → ℝ) → (X → ZMod q₀) → (Fin m → ℤ) → (Fin m → ℝ) → ℝ)
    (Λ L C : ℝ≥0) (hC : 1 ≤ C)
    (hGspace : ∀ r b y, LipschitzWith Λ (fun z => G z r b y))
    (hGlift : ∀ z r b, LipschitzWith L (G z r b))
    (hGcap : ∀ z r b y, G z r b y ∈ Set.Icc (0 : ℝ) C)
    (hinvariant : ∀ z r c k, G z r (recoveredIntegerLift M c k) = G z r c)
    (q : ℕ) (hq : 8 ≤ q) (hmesh : 16 * (K : ℝ) ≤ q)
    (f : (X → ℤ) → ℝ) (hf : ∀ x ∈ integerBox N, f x ∈ Set.Icc (0 : ℝ) 1)
    (full : (∀ i, Fin (N i)) → (Fin m → ℤ) → ℝ)
    {lam δ ε gain surplus meshWidth shortLoss cost : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hδ : 0 ≤ δ) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (hdiscount : (1 + δ) * (1 - ε) ≤ 1 - δ)
    (hlower : ∀ u β, (1 - δ) *
      G (BoxProgressionPartition.normalizedPoint u) (fun i => ((u i).val : ZMod q₀)) β
        (fun i => realIntegerMatrix M (fun j => aeval (fun x => ((u x).val : ℝ)) (P j)) i -
          (β i : ℝ)) ≤ full u β)
    (hupper : ∀ u β, full u β ≤ (1 + δ) *
      G (BoxProgressionPartition.normalizedPoint u) (fun i => ((u i).val : ZMod q₀)) β
        (fun i => realIntegerMatrix M (fun j => aeval (fun x => ((u x).val : ℝ)) (P j)) i -
          (β i : ℝ)))
    (hscore : gain ≤ 𝔼 u : (∀ i, Fin (N i)),
      (f (fun i => ((u i).val : ℤ)) - lam) * ∑' β : Fin m → ℤ,
        χ.value (fun i => realIntegerMatrix M (fun j => aeval (fun x => ((u x).val : ℝ)) (P j)) i -
          (β i : ℝ)) * full u β *
        B.value (Sum.elim (fun i => ((u i).val : ℝ)) (fun i => (β i : ℝ))))
    (hsurplus : 0 ≤ surplus) (hmeshWidth : 0 < meshWidth) (hmeshWidth1 : meshWidth ≤ 1)
    (hshortLoss : 0 < shortLoss) (hlarge : ∀ i, 2 * (q₀ : ℝ) ≤ meshWidth * N i)
    (hfreeze : surplus + Λ * meshWidth + C * shortLoss < gain / (1 + δ))
    (hrank : d + E ≤ rankBound)
    (hlength : ∀ i, Real.exp (-cost) * (N i : ℝ) ≤
      shortLoss * meshWidth * N i / (4 * q₀ * (Fintype.card X + 1)))
    (hbudget : ((d + E : ℕ) : ℝ) + Real.log (1 +
      ((q : ℝ≥0) * (2 * (q : ℝ≥0) ^ d + 1) +
        (χ.lip + L / C) * K + B.kernel.lip : ℝ≥0)) ≤ cost)
    (hgain : Real.exp (-cost) ≤ surplus / ((C : ℝ) * (q : ℝ) ^ d)) :
    RelativePatchSliceConclusion s N f ((1 - ε) * lam) rankBound cost := by
  let t : (∀ i, Fin (N i)) → X → ℝ := fun u i => ((u i).val : ℝ)
  let input : (∀ i, Fin (N i)) → ℝ := fun u => f (fun i => ((u i).val : ℤ))
  let x : (∀ i, Fin (N i)) → Fin m → ℝ :=
    fun u => realIntegerMatrix M (fun j => aeval (t u) (P j))
  let T := fun (u : ∀ i, Fin (N i)) (β : Fin m → ℤ) =>
    B.value (Sum.elim (t u) (fun i => (β i : ℝ)))
  let reduced := fun (u : ∀ i, Fin (N i)) (β : Fin m → ℤ) =>
    G (BoxProgressionPartition.normalizedPoint u) (fun i => ((u i).val : ZMod q₀)) β
      (fun i => x u i - (β i : ℝ))
  have hinput (u : ∀ i, Fin (N i)) : input u ∈ Set.Icc (0 : ℝ) 1 :=
    hf _ ((mem_integerBox N _).mpr (fun i =>
      ⟨by positivity, by exact_mod_cast (u i).isLt⟩))
  have htarget : (1 - ε) * lam ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact mul_nonneg (sub_nonneg.mpr hε.2) hlam.1
    · exact (mul_le_of_le_one_left hlam.1 (by linarith only [hε.1])).trans hlam.2
  have hdiscounted := buffered_score_discount χ x T full reduced input hδ
    (fun u => (hinput u).1) hlam.1 (fun u β => (B.value_mem_Icc _).1)
    (fun u β => (hGcap _ _ _ _).1) hlower hupper hdiscount hscore
  obtain ⟨S, Q, hlen, _, hQl, hQs⟩ := exists_spatially_localized_patch N hN q₀ hq₀
    w hw hws hmono P hP p B χ M K hM hweight G Λ L C hC hGspace hGlift hGcap
    hinvariant q hq hmesh t (fun u => input u - (1 - ε) * lam)
    hsurplus hmeshWidth hmeshWidth1 hshortLoss
    (fun u => abs_le.mpr ⟨by linarith only [(hinput u).1, htarget.2],
      by linarith only [(hinput u).2, htarget.1]⟩)
    hlarge hdiscounted hfreeze
  apply relativePatchSliceConclusion_of_spatially_localized_patch S hq₀ f
    ((1 - ε) * lam) cost (surplus / ((C : ℝ) * (q : ℝ) ^ d)) Q _ hrank
    (fun i => (hlength i).trans (hlen i)) hQl hbudget hgain
  apply hQs.trans_eq
  apply Finset.expect_congr
  · ext j
    simp
  · intro j _
    rfl

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

noncomputable def spatialPatchExtractionMesh (L : ℝ) : ℕ :=
  ⌈Real.exp (5 * L)⌉₊

theorem spatialPatchExtractionMesh_exp_le (L : ℝ) :
    Real.exp (5 * L) ≤ (spatialPatchExtractionMesh L : ℝ) := Nat.le_ceil _

theorem spatialPatchExtractionMesh_le_exp {L : ℝ} (hL : 1 ≤ L) :
    (spatialPatchExtractionMesh L : ℝ) ≤ Real.exp (6 * L) := by
  have hfive : 0 ≤ 5 * L := by linarith
  exact (ceil_exp_le_exp_add_one hfive).trans (Real.exp_le_exp.mpr (by linarith))

theorem spatialPatchExtractionMesh_bounds {L : ℝ} (hL : 1 ≤ L)
    (K : ℝ≥0) (hK : (K : ℝ) ≤ Real.exp L) :
    8 ≤ spatialPatchExtractionMesh L ∧
      16 * (K : ℝ) ≤ (spatialPatchExtractionMesh L : ℝ) ∧
      (spatialPatchExtractionMesh L : ℝ) ≤ Real.exp (6 * L) := by
  have hexp : (2 : ℝ) ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have hfour : (16 : ℝ) ≤ Real.exp (4 * L) := by
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hexp 4
    simpa only [← Real.exp_nat_mul, Nat.cast_ofNat, show (2 : ℝ)^4 = 16 by norm_num] using hp
  have hlarge : 16 * Real.exp L ≤ Real.exp (5 * L) := by
    calc
      _ ≤ Real.exp (4 * L) * Real.exp L :=
        mul_le_mul_of_nonneg_right hfour (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hq := spatialPatchExtractionMesh_exp_le L
  have height : (8 : ℝ) ≤ (spatialPatchExtractionMesh L : ℝ) := by
    linarith
  refine ⟨by exact_mod_cast height, ?_, spatialPatchExtractionMesh_le_exp hL⟩
  exact (mul_le_mul_of_nonneg_left hK (by norm_num)).trans (hlarge.trans hq)

theorem spatialPatchExtractionMesh_pow_le {L : ℝ} (hL : 1 ≤ L)
    (d : ℕ) (hd : (d : ℝ) ≤ L) :
    (spatialPatchExtractionMesh L : ℝ)^d ≤ Real.exp (6 * L^2) := by
  have hp := pow_le_exp_mul_of_le_exp (Nat.cast_nonneg _)
    (spatialPatchExtractionMesh_le_exp hL) (by linarith : 0 ≤ 6 * L) d hd
  convert hp using 1
  congr 1
  ring

theorem spatialPatchExtraction_log_complexity_le_of_mesh {L E : ℝ}
    (hL : 1 ≤ L) (hE : E ≤ L) (d q : ℕ) (hd : (d : ℝ) ≤ L)
    (hq : (q : ℝ) ≤ Real.exp (6 * L))
    (hqd : (q : ℝ)^d ≤ Real.exp (6 * L^2))
    (K χlip Llift Blip C : ℝ≥0)
    (hK : (K : ℝ) ≤ Real.exp L) (hχ : (χlip : ℝ) ≤ Real.exp L)
    (hLift : (Llift : ℝ) ≤ Real.exp L) (hB : (Blip : ℝ) ≤ Real.exp L)
    (hC : 1 ≤ C) :
    ((d : ℝ) + E) + Real.log
      (1 + (q : ℝ) * (2 * (q : ℝ)^d + 1) +
        ((χlip : ℝ) + (Llift : ℝ) / C) * K + Blip) ≤ 20 * (L + 1)^2 := by
  let T : ℝ := 6 * L^2 + 6 * L
  have hL0 : 0 ≤ L := by linarith
  have hT0 : 0 ≤ T := by dsimp only [T]; positivity
  have hTtwo : 2 * L ≤ T := by dsimp only [T]; nlinarith [sq_nonneg L]
  have hTL : L ≤ T := by linarith
  have hbase : 1 ≤ Real.exp T := Real.one_le_exp hT0
  have hpbase : 1 ≤ Real.exp (6 * L^2) := Real.one_le_exp (by positivity)
  have hinner : 2 * (q : ℝ)^d + 1 ≤ 3 * Real.exp (6 * L^2) := by linarith
  have hmesh : (q : ℝ) * (2 * (q : ℝ)^d + 1) ≤ 3 * Real.exp T := by
    calc
      _ ≤ Real.exp (6 * L) * (3 * Real.exp (6 * L^2)) :=
        mul_le_mul hq hinner (by positivity) (Real.exp_nonneg _)
      _ = _ := by dsimp only [T]; rw [Real.exp_add]; ring
  have hCr : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hdiv : (Llift : ℝ) / C ≤ Llift := div_le_self Llift.coe_nonneg hCr
  have hsum : (χlip : ℝ) + (Llift : ℝ) / C ≤ 2 * Real.exp L := by linarith
  have hlift : ((χlip : ℝ) + (Llift : ℝ) / C) * K ≤ 2 * Real.exp T := by
    calc
      _ ≤ (2 * Real.exp L) * Real.exp L :=
        mul_le_mul hsum hK K.coe_nonneg (by positivity)
      _ = 2 * Real.exp (2 * L) := by rw [show 2 * L = L + L by ring, Real.exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hTtwo) (by norm_num)
  have hBlip : (Blip : ℝ) ≤ Real.exp T := hB.trans (Real.exp_le_exp.mpr hTL)
  have htotal : 1 + (q : ℝ) * (2 * (q : ℝ)^d + 1) +
      ((χlip : ℝ) + (Llift : ℝ) / C) * K + Blip ≤ Real.exp (T + 7) := by
    calc
      _ ≤ 7 * Real.exp T := by linarith
      _ ≤ Real.exp 7 * Real.exp T := mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (7 : ℝ)]) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hlog : Real.log (1 + (q : ℝ) * (2 * (q : ℝ)^d + 1) +
      ((χlip : ℝ) + (Llift : ℝ) / C) * K + Blip) ≤ T + 7 :=
    (Real.log_le_iff_le_exp (by positivity)).mpr htotal
  dsimp only [T] at hlog
  nlinarith [sq_nonneg L]

theorem spatialPatchExtraction_log_complexity_le {L E : ℝ}
    (hL : 1 ≤ L) (hE : E ≤ L) (d : ℕ) (hd : (d : ℝ) ≤ L)
    (K χlip Llift Blip C : ℝ≥0)
    (hK : (K : ℝ) ≤ Real.exp L) (hχ : (χlip : ℝ) ≤ Real.exp L)
    (hLift : (Llift : ℝ) ≤ Real.exp L) (hB : (Blip : ℝ) ≤ Real.exp L)
    (hC : 1 ≤ C) :
    ((d : ℝ) + E) + Real.log
      (1 + (spatialPatchExtractionMesh L : ℝ) *
        (2 * (spatialPatchExtractionMesh L : ℝ)^d + 1) +
        ((χlip : ℝ) + (Llift : ℝ) / C) * K + Blip) ≤ 20 * (L + 1)^2 :=
  spatialPatchExtraction_log_complexity_le_of_mesh hL hE d (spatialPatchExtractionMesh L) hd
    (spatialPatchExtractionMesh_le_exp hL) (spatialPatchExtractionMesh_pow_le hL d hd)
    K χlip Llift Blip C hK hχ hLift hB hC

end Erdos3

end

section

namespace Erdos3
open scoped NNReal

theorem exists_spatialPatchExtraction_parameters {L S : ℝ} (hL : 1 ≤ L)
    (d E n : ℕ) (hd : (d : ℝ) ≤ L) (hE : (E : ℝ) ≤ L) (hn : (n : ℝ) ≤ L)
    (K Λ C Llift χlip Blip : ℝ≥0)
    (hK : (K : ℝ) ≤ Real.exp L) (hΛ : (Λ : ℝ) ≤ Real.exp L)
    (hC : (C : ℝ) ≤ Real.exp L) (hLift : (Llift : ℝ) ≤ Real.exp L)
    (hχ : (χlip : ℝ) ≤ Real.exp L) (hB : (Blip : ℝ) ≤ Real.exp L)
    (hC1 : 1 ≤ C) (q₀ : ℕ) (hq₀ : 0 < q₀) (hq₀bound : (q₀ : ℝ) ≤ Real.exp L)
    (hS : Real.exp (-L) ≤ S) :
    ∃ (q : ℕ) (ρ θ τ : ℝ),
      8 ≤ q ∧ 16 * (K : ℝ) ≤ q ∧ 0 < ρ ∧ ρ ≤ 1 ∧ 0 < θ ∧ 0 ≤ τ ∧
      τ + (Λ : ℝ) * ρ + (C : ℝ) * θ < S ∧
      Real.exp (-spatialPatchExtractionCost L) ≤ θ * ρ / (4 * (q₀ : ℝ) * (n + 1)) ∧
      Real.exp (-spatialPatchExtractionCost L) ≤ τ / ((C : ℝ) * (q : ℝ) ^ d) ∧
      (d + E : ℝ) + Real.log
        (1 + (q : ℝ) * (2 * (q : ℝ) ^ d + 1) +
          ((χlip : ℝ) + (Llift : ℝ) / (C : ℝ)) * (K : ℝ) + (Blip : ℝ)) ≤
        spatialPatchExtractionCost L ∧
      (∀ N : ℝ, Real.exp (spatialPatchExtractionCost L) ≤ N →
        2 * (q₀ : ℝ) ≤ ρ * N) := by
  let q := spatialPatchExtractionMesh L
  obtain ⟨hq8, hqK, hqupper⟩ := spatialPatchExtractionMesh_bounds hL K hK
  obtain ⟨hρ, hρ1⟩ := spatialPatchExtraction_radius hL
  have hCpos : 0 < (C : ℝ) := by
    have hc : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC1
    linarith
  refine ⟨q, Real.exp (-4 * L), Real.exp (-4 * L), Real.exp (-3 * L),
    hq8, hqK, hρ, hρ1, hρ, (Real.exp_pos _).le,
    spatialPatchExtraction_strict_budget hL hΛ hC hS,
    spatialPatchExtraction_side_lower hL q₀ n hq₀ hq₀bound hn,
    spatialPatchExtraction_gain_lower hL hCpos hC q d (by omega)
      (spatialPatchExtractionMesh_pow_le hL d hd), ?_,
    fun N hN => spatialPatchExtraction_large hL q₀ hq₀bound hN⟩
  exact spatialPatchExtraction_log_complexity_le hL hE d hd K χlip Llift Blip C
    hK hχ hLift hB hC1

end Erdos3

end

section

namespace Erdos3

open _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators NNReal Classical

theorem relativePatchSliceConclusion_of_budgeted_spatial_buffered_score
    {X : Type*} [Fintype X] [DecidableEq X] (N : X → ℕ) (hN : ∀ i, 0 < N i)
    (q₀ : ℕ) (hq₀ : 0 < q₀) {s d E m rankBound : ℕ}
    (w : Fin d → ℕ) (hw : ∀ j, 1 ≤ w j) (hws : ∀ j, w j ≤ s) (hmono : Monotone w)
    (P : Fin d → MvPolynomial X ℝ) (hP : ∀ j, P j ∈ weightedSupportLE (fun _ : X => 1) (w j))
    (p : Fin m → ℕ) (B : WeightedParameterPatch (X ⊕ Fin m) (Sum.elim (fun _ => 1) p) s E)
    (χ : PatchKernel m) (M : Fin m → Fin d → ℤ) (K : ℝ≥0)
    (hM : ∀ i, (∑ j, |(M i j : ℝ)|) ≤ K) (hweight : ∀ i j, M i j ≠ 0 → w j ≤ p i)
    (G : (X → ℝ) → (X → ZMod q₀) → (Fin m → ℤ) → (Fin m → ℝ) → ℝ)
    (Λ Llift C : ℝ≥0) (hC : 1 ≤ C)
    (hGspace : ∀ r b y, LipschitzWith Λ (fun z => G z r b y))
    (hGlift : ∀ z r b, LipschitzWith Llift (G z r b))
    (hGcap : ∀ z r b y, G z r b y ∈ Set.Icc (0 : ℝ) C)
    (hinvariant : ∀ z r c k, G z r (recoveredIntegerLift M c k) = G z r c)
    (f : (X → ℤ) → ℝ) (hf : ∀ x ∈ integerBox N, f x ∈ Set.Icc (0 : ℝ) 1)
    (full : (∀ i, Fin (N i)) → (Fin m → ℤ) → ℝ)
    {lam δ ε gain L : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hδ : 0 ≤ δ) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (hdiscount : (1 + δ) * (1 - ε) ≤ 1 - δ)
    (hlower : ∀ u β, (1 - δ) *
      G (BoxProgressionPartition.normalizedPoint u) (fun i => ((u i).val : ZMod q₀)) β
        (fun i => realIntegerMatrix M (fun j => aeval (fun x => ((u x).val : ℝ)) (P j)) i -
          (β i : ℝ)) ≤ full u β)
    (hupper : ∀ u β, full u β ≤ (1 + δ) *
      G (BoxProgressionPartition.normalizedPoint u) (fun i => ((u i).val : ZMod q₀)) β
        (fun i => realIntegerMatrix M (fun j => aeval (fun x => ((u x).val : ℝ)) (P j)) i -
          (β i : ℝ)))
    (hscore : gain ≤ 𝔼 u : (∀ i, Fin (N i)),
      (f (fun i => ((u i).val : ℤ)) - lam) * ∑' β : Fin m → ℤ,
        χ.value (fun i => realIntegerMatrix M (fun j => aeval (fun x => ((u x).val : ℝ)) (P j)) i -
          (β i : ℝ)) * full u β *
        B.value (Sum.elim (fun i => ((u i).val : ℝ)) (fun i => (β i : ℝ))))
    (hL : 1 ≤ L) (hd : (d : ℝ) ≤ L) (hE : (E : ℝ) ≤ L)
    (hn : (Fintype.card X : ℝ) ≤ L)
    (hKbudget : (K : ℝ) ≤ Real.exp L) (hΛbudget : (Λ : ℝ) ≤ Real.exp L)
    (hCbudget : (C : ℝ) ≤ Real.exp L) (hLiftbudget : (Llift : ℝ) ≤ Real.exp L)
    (hχbudget : (χ.lip : ℝ) ≤ Real.exp L) (hBbudget : (B.kernel.lip : ℝ) ≤ Real.exp L)
    (hq₀budget : (q₀ : ℝ) ≤ Real.exp L)
    (hgainBudget : Real.exp (-L) ≤ gain / (1 + δ))
    (hlarge : ∀ i, Real.exp (spatialPatchExtractionCost L) ≤ (N i : ℝ))
    (hrank : d + E ≤ rankBound) :
    RelativePatchSliceConclusion s N f ((1 - ε) * lam) rankBound
      (spatialPatchExtractionCost L) := by
  obtain ⟨q, ρ, θ, surplus, hq, hmesh, hρ, hρ1, hθ, hsurplus, hfreeze,
    hside, hgain, hcomplex, hbig⟩ := exists_spatialPatchExtraction_parameters hL d E
      (Fintype.card X) hd hE hn K Λ C Llift χ.lip B.kernel.lip hKbudget hΛbudget
      hCbudget hLiftbudget hχbudget hBbudget hC q₀ hq₀ hq₀budget hgainBudget
  have hlength (i : X) : Real.exp (-spatialPatchExtractionCost L) * (N i : ℝ) ≤
      θ * ρ * N i / (4 * q₀ * (Fintype.card X + 1)) := by
    calc
      _ ≤ (θ * ρ / (4 * (q₀ : ℝ) * (Fintype.card X + 1))) * (N i : ℝ) :=
        mul_le_mul_of_nonneg_right hside (Nat.cast_nonneg _)
      _ = _ := by ring
  apply relativePatchSliceConclusion_of_discounted_spatial_buffered_score N hN q₀ hq₀
    w hw hws hmono P hP p B χ M K hM hweight G Λ Llift C hC hGspace hGlift hGcap
    hinvariant q hq hmesh f hf full hlam hδ hε hdiscount hlower hupper hscore
    hsurplus hρ hρ1 hθ (fun i => hbig (N i) (hlarge i)) hfreeze hrank
    hlength ?_ hgain
  simpa only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast,
    NNReal.coe_pow, NNReal.coe_ofNat, NNReal.coe_one, Nat.cast_add, add_assoc] using hcomplex

end Erdos3

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G : Type} [Fintype G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {X : Type} [Fintype X] [DecidableEq X]
variable {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable (Dmod : ℕ) {Lrank : ℕ}
variable (spatial : Fin Lrank ↪ G)
variable (kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G)
variable (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis
  (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j,a.val⟩)
variable {Tsp : Type} [Fintype Tsp]
variable (spatialEquiv : G ≃ X ⊕ (X ⊕ Tsp)) (Wsp Lsp : ℝ)
variable (physicalN : X → ℕ) (τ δslice P Pbad Ppres : ℝ)

namespace ActualFixedSpatialSlicedForecastPath
variable {B U b S hR hσ Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice P Pbad Ppres}
variable (slice : ActualFixedSpatialSlicedForecastPath (Eout := Eout) B U b S hR hσ
  Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice P Pbad Ppres)

variable {A : Type} [Fintype A]
variable (selected : A → Σ j : Fin m, Fin (n j))
variable (hB : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a},
  4 ≤ Fintype.card (B a.val))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Module.Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))

variable {d : ℕ} (e : Fin d ≃ Σ j, J j)

noncomputable def scaledRetainedRecoveredG (cutoff : ℕ) (κ : ℝ)
    (v : X → ℝ) (r : X → ZMod (slice.path.referenceRetainedCRTModulus cutoff))
    (β : Fin d → ℤ) (y : Fin d → ℝ) : ℝ :=
  κ * slice.retainedRecoveredG selected hB o bW hb e cutoff v r β y

theorem relativePatchSliceConclusion_of_actual_retained_forecast_score
    (hmpos : 0 < m)
    (hD : Fintype.card X + ∑ j : Fin m, (Fintype.card (Eout j) + n j) ≤ Dmod)
    (cutoff : ℕ) (hcutoff : 0 < cutoff) (hsmall : 2 / (cutoff : ℝ) ≤ 1 / 2)
    (κ : ℝ) (hκ : 0 ≤ κ)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j q, coefficients (poly j) q ∈ U j)
    (hN : ∀ i, 0 < physicalN i)
    {s r E rankBound : ℕ}
    (w : Fin r → ℕ) (hw : ∀ j, 1 ≤ w j) (hws : ∀ j, w j ≤ s) (hmono : Monotone w)
    (Pscalar : Fin r → MvPolynomial X ℝ)
    (hP : ∀ j, Pscalar j ∈ weightedSupportLE (fun _ : X => 1) (w j))
    (p : Fin d → ℕ)
    (Bpatch : WeightedParameterPatch (X ⊕ Fin d) (Sum.elim (fun _ => 1) p) s E)
    (χ : PatchKernel d) (M : Fin d → Fin r → ℤ) (K : ℝ≥0)
    (hM : ∀ i, (∑ j, |(M i j : ℝ)|) ≤ K)
    (hweight : ∀ i j, M i j ≠ 0 → w j ≤ p i)
    (hcoords : ∀ x : X → ℤ,
      fullTaggedBufferedCoordinates e poly (fun j => (slice.path.center j).val) x =
        realIntegerMatrix M (fun j => MvPolynomial.aeval (fun i => (x i : ℝ)) (Pscalar j)))
    (Λ Llift C : ℝ≥0) (hC : 1 ≤ C)
    (hGspace : ∀ residue β y, LipschitzWith Λ
      (fun v => slice.scaledRetainedRecoveredG selected hB o bW hb e cutoff κ v residue β y))
    (hGlift : ∀ v residue β, LipschitzWith Llift
      (slice.scaledRetainedRecoveredG selected hB o bW hb e cutoff κ v residue β))
    (hGcap : ∀ v residue β y,
      slice.scaledRetainedRecoveredG selected hB o bW hb e cutoff κ v residue β y ∈
        Set.Icc (0 : ℝ) C)
    (hinvariant : ∀ v residue β k,
      slice.scaledRetainedRecoveredG selected hB o bW hb e cutoff κ v residue
        (recoveredIntegerLift M β k) =
      slice.scaledRetainedRecoveredG selected hB o bW hb e cutoff κ v residue β)
    (f : (X → ℤ) → ℝ) (hf : ∀ x ∈ integerBox physicalN, f x ∈ Set.Icc (0 : ℝ) 1)
    {lam δ ε gain L : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hδ : 0 ≤ δ)
    (haccuracy : 4 / (cutoff : ℝ) ≤ δ) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (hdiscount : (1 + δ) * (1 - ε) ≤ 1 - δ)
    (hscore : gain ≤ 𝔼 x : ↥(integerBox physicalN),
      (slice.targetAt selected hB o bW hb poly hm κ x.val).re *
        bufferedScalarScore χ
          (fullTaggedBufferedCoordinates e poly (fun j => (slice.path.center j).val))
          (fun u β => Bpatch.value (Sum.elim (fun i => (u i : ℝ)) (fun i => (β i : ℝ))))
          f lam x.val)
    (hL : 1 ≤ L) (hr : (r : ℝ) ≤ L) (hE : (E : ℝ) ≤ L)
    (hn : (Fintype.card X : ℝ) ≤ L)
    (hKbudget : (K : ℝ) ≤ Real.exp L) (hΛbudget : (Λ : ℝ) ≤ Real.exp L)
    (hCbudget : (C : ℝ) ≤ Real.exp L) (hLiftbudget : (Llift : ℝ) ≤ Real.exp L)
    (hχbudget : (χ.lip : ℝ) ≤ Real.exp L) (hBbudget : (Bpatch.kernel.lip : ℝ) ≤ Real.exp L)
    (hqbudget : (slice.path.referenceRetainedCRTModulus cutoff : ℝ) ≤ Real.exp L)
    (hgainBudget : Real.exp (-L) ≤ gain / (1 + δ))
    (hlarge : ∀ i, Real.exp (spatialPatchExtractionCost L) ≤ (physicalN i : ℝ))
    (hrank : r + E ≤ rankBound) :
    RelativePatchSliceConclusion s physicalN f ((1 - ε) * lam) rankBound
      (spatialPatchExtractionCost L) := by
  let full : (∀ i, Fin (physicalN i)) → (Fin d → ℤ) → ℝ := fun u β =>
    κ * slice.recoveredG selected hB o bW hb e
      (BoxProgressionPartition.normalizedPoint u)
      (fun i => ((u i).val : ZMod slice.path.referenceModulus)) β
      (fun i => realIntegerMatrix M
        (fun j => MvPolynomial.aeval (fun x => ((u x).val : ℝ)) (Pscalar j)) i - (β i : ℝ))
  have hscoreFin := hscore.trans_eq
    (slice.targetAt_mean_mul_bufferedScalarScore_eq_fin selected hB o bW hb e poly hm κ χ
      (fun u β => Bpatch.value (Sum.elim (fun i => (u i : ℝ)) (fun i => (β i : ℝ)))) f lam)
  apply relativePatchSliceConclusion_of_budgeted_spatial_buffered_score physicalN hN
    (slice.path.referenceRetainedCRTModulus cutoff)
    (slice.path.referenceRetainedCRTModulus_pos cutoff)
    w hw hws hmono Pscalar hP p Bpatch χ M K hM hweight
    (slice.scaledRetainedRecoveredG selected hB o bW hb e cutoff κ)
    Λ Llift C hC hGspace hGlift hGcap hinvariant f hf full hlam hδ hε hdiscount
    ?_ ?_ ?_ hL hr hE hn hKbudget hΛbudget hCbudget hLiftbudget hχbudget hBbudget
    hqbudget hgainBudget hlarge hrank
  · intro u β
    have h := (slice.recoveredG_retained_comparison selected hB o bW hb e hmpos hD
      cutoff hcutoff hsmall hδ haccuracy (BoxProgressionPartition.normalizedPoint u)
      (fun i => ((u i).val : ZMod slice.path.referenceModulus)) β
      (fun i => realIntegerMatrix M
        (fun j => MvPolynomial.aeval (fun x => ((u x).val : ℝ)) (Pscalar j)) i -
          (β i : ℝ))).1
    have hs := mul_le_mul_of_nonneg_left h hκ
    simpa only [full, scaledRetainedRecoveredG, map_natCast, mul_left_comm κ (1 - δ)] using hs
  · intro u β
    have h := (slice.recoveredG_retained_comparison selected hB o bW hb e hmpos hD
      cutoff hcutoff hsmall hδ haccuracy (BoxProgressionPartition.normalizedPoint u)
      (fun i => ((u i).val : ZMod slice.path.referenceModulus)) β
      (fun i => realIntegerMatrix M
        (fun j => MvPolynomial.aeval (fun x => ((u x).val : ℝ)) (Pscalar j)) i -
          (β i : ℝ))).2
    have hs := mul_le_mul_of_nonneg_left h hκ
    simpa only [full, scaledRetainedRecoveredG, map_natCast, mul_left_comm κ (1 + δ)] using hs
  · apply hscoreFin.trans_eq
    apply Finset.expect_congr
    · ext u
      simp
    · intro u _
      simp only [full, hcoords, Int.cast_natCast]
      unfold BoxProgressionPartition.normalizedPoint
      rfl

end ActualFixedSpatialSlicedForecastPath
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.RecoveredKernelScalarBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal

def recoveredKernelScalarBudget (B : ℝ) : ℝ := 8 * (B + 1) ^ 2

theorem recoveredKernelScalarBudget_ge {B : ℝ} (hB : 1 ≤ B) :
    1 ≤ recoveredKernelScalarBudget B ∧ B ≤ recoveredKernelScalarBudget B := by
  unfold recoveredKernelScalarBudget
  constructor <;> nlinarith [sq_nonneg B]

theorem recoveredKernelScalarBudget_discounted_score {B score δ : ℝ}
    (hB : 1 ≤ B) (hscore : Real.exp (-B) ≤ score)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    Real.exp (-recoveredKernelScalarBudget B) ≤ (score / 2) / (1 + δ) := by
  have hL : B + 4 ≤ recoveredKernelScalarBudget B := by
    unfold recoveredKernelScalarBudget
    nlinarith [sq_nonneg B]
  have hexp4 : (4 : ℝ) ≤ Real.exp 4 := by
    linarith only [Real.add_one_le_exp (4 : ℝ)]
  have hfour : 4 * Real.exp (-recoveredKernelScalarBudget B) ≤ score := by
    calc
      _ ≤ Real.exp 4 * Real.exp (-recoveredKernelScalarBudget B) :=
        mul_le_mul_of_nonneg_right hexp4 (Real.exp_nonneg _)
      _ = Real.exp (4 - recoveredKernelScalarBudget B) := by rw [← Real.exp_add]; rfl
      _ ≤ Real.exp (-B) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ score := hscore
  apply (le_div_iff₀ (by linarith : (0 : ℝ) < 1 + δ)).mpr
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  have he := Real.exp_nonneg (-recoveredKernelScalarBudget B)
  nlinarith

private theorem mul_exp_bound {x y a b : ℝ} (hx : x ≤ Real.exp a)
    (hy : y ≤ Real.exp b) (hy0 : 0 ≤ y) : x * y ≤ Real.exp (a + b) := by
  calc
    _ ≤ Real.exp a * Real.exp b := mul_le_mul hx hy hy0 (Real.exp_nonneg _)
    _ = _ := (Real.exp_add _ _).symm

theorem recoveredRationalCap_le_exp {B : ℝ} (hB : 1 ≤ B)
    (q r : ℕ) (Icap : ℝ≥0)
    (hq : (q : ℝ) ≤ Real.exp B) (hr : (r : ℝ) ≤ B)
    (hI : (Icap : ℝ) ≤ Real.exp B) :
    (Icap : ℝ) * (q : ℝ) ^ r ≤ Real.exp (B + B ^ 2) := by
  have hpow : (q : ℝ) ^ r ≤ Real.exp (B ^ 2) := by
    calc
      _ ≤ (Real.exp B) ^ r := pow_le_pow_left₀ (Nat.cast_nonneg _) hq r
      _ = Real.exp ((r : ℝ) * B) := (Real.exp_nat_mul B r).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)
  exact mul_exp_bound hI hpow (pow_nonneg (Nat.cast_nonneg _) _)

theorem recoveredKernel_constants_le_exp {B : ℝ} (hB : 1 ≤ B)
    (κ Dcap Dlip Rcap K H Tinverse : ℝ≥0)
    (hκ : (κ : ℝ) ≤ Real.exp B) (hDcap : (Dcap : ℝ) ≤ Real.exp B)
    (hDlip : (Dlip : ℝ) ≤ Real.exp B)
    (hRcap : (Rcap : ℝ) ≤ Real.exp (B + B ^ 2))
    (hK : (K : ℝ) ≤ Real.exp B) (hH : (H : ℝ) ≤ Real.exp B)
    (hTinverse : (Tinverse : ℝ) ≤ Real.exp B) :
    ((κ * (Dcap * Rcap) : ℝ≥0) : ℝ) ≤ Real.exp (recoveredKernelScalarBudget B) ∧
    ((κ * (Rcap * (Dlip * Tinverse)) : ℝ≥0) : ℝ) ≤
      Real.exp (recoveredKernelScalarBudget B) ∧
    ((κ * (Rcap * (Dlip * (K * H))) : ℝ≥0) : ℝ) ≤
      Real.exp (recoveredKernelScalarBudget B) := by
  have hDC := mul_exp_bound hDcap hRcap Rcap.coe_nonneg
  have hDT := mul_exp_bound hDlip hTinverse Tinverse.coe_nonneg
  have hKH := mul_exp_bound hK hH H.coe_nonneg
  have hDKH := mul_exp_bound hDlip hKH (mul_nonneg K.coe_nonneg H.coe_nonneg)
  have hspace := mul_exp_bound hRcap hDT (mul_nonneg Dlip.coe_nonneg Tinverse.coe_nonneg)
  have hlift := mul_exp_bound hRcap hDKH
    (mul_nonneg Dlip.coe_nonneg (mul_nonneg K.coe_nonneg H.coe_nonneg))
  have hcap := mul_exp_bound hκ hDC (mul_nonneg Dcap.coe_nonneg Rcap.coe_nonneg)
  have hspace' := mul_exp_bound hκ hspace
    (mul_nonneg Rcap.coe_nonneg (mul_nonneg Dlip.coe_nonneg Tinverse.coe_nonneg))
  have hlift' := mul_exp_bound hκ hlift
    (mul_nonneg Rcap.coe_nonneg
      (mul_nonneg Dlip.coe_nonneg (mul_nonneg K.coe_nonneg H.coe_nonneg)))
  simp only [NNReal.coe_mul]
  refine ⟨hcap.trans ?_, hspace'.trans ?_, hlift'.trans ?_⟩ <;>
    apply Real.exp_le_exp.mpr <;>
    unfold recoveredKernelScalarBudget <;> nlinarith [sq_nonneg B]

theorem recoveredKernel_joint_constants_le_exp {B : ℝ} (hB : 1 ≤ B)
    (κ Dcap Dlip D Icap H Tinverse : ℝ≥0) (q r : ℕ)
    (hDcap : Dcap ≤ D) (hDlip : Dlip ≤ D)
    (hjoint : (κ : ℝ) * (D : ℝ) * (Icap : ℝ) ≤ Real.exp B)
    (hq : (q : ℝ) ≤ Real.exp B) (hr : (r : ℝ) ≤ B)
    (hH : (H : ℝ) ≤ Real.exp B) (hTinverse : (Tinverse : ℝ) ≤ Real.exp B) :
    let Rcap : ℝ≥0 := Icap * (q : ℝ≥0) ^ r
    ((κ * (Dcap * Rcap) : ℝ≥0) : ℝ) ≤ Real.exp (recoveredKernelScalarBudget B) ∧
    ((κ * (Rcap * (Dlip * Tinverse)) : ℝ≥0) : ℝ) ≤
      Real.exp (recoveredKernelScalarBudget B) ∧
    ((κ * (Rcap * (Dlip * H)) : ℝ≥0) : ℝ) ≤
      Real.exp (recoveredKernelScalarBudget B) := by
  have hpow : (q : ℝ) ^ r ≤ Real.exp (B ^ 2) := by
    calc
      _ ≤ (Real.exp B) ^ r := pow_le_pow_left₀ (Nat.cast_nonneg _) hq r
      _ = Real.exp ((r : ℝ) * B) := (Real.exp_nat_mul B r).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)
  have hbaseCap : (κ : ℝ) * (Dcap : ℝ) * (Icap : ℝ) ≤ Real.exp B := by
    apply le_trans _ hjoint
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hDcap κ.coe_nonneg) Icap.coe_nonneg
  have hbaseLip : (κ : ℝ) * (Dlip : ℝ) * (Icap : ℝ) ≤ Real.exp B := by
    apply le_trans _ hjoint
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hDlip κ.coe_nonneg) Icap.coe_nonneg
  have hcap := mul_exp_bound hbaseCap hpow (pow_nonneg (Nat.cast_nonneg _) _)
  have hlip := mul_exp_bound hbaseLip hpow (pow_nonneg (Nat.cast_nonneg _) _)
  have hspace := mul_exp_bound hlip hTinverse Tinverse.coe_nonneg
  have hactive := mul_exp_bound hlip hH H.coe_nonneg
  have hexp : Real.exp (B + B ^ 2) ≤ Real.exp (recoveredKernelScalarBudget B) := by
    apply Real.exp_le_exp.mpr
    unfold recoveredKernelScalarBudget
    nlinarith [sq_nonneg B]
  have hexp' : Real.exp (B + B ^ 2 + B) ≤ Real.exp (recoveredKernelScalarBudget B) := by
    apply Real.exp_le_exp.mpr
    unfold recoveredKernelScalarBudget
    nlinarith [sq_nonneg B]
  dsimp only
  simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast]
  constructor
  · convert hcap.trans hexp using 1
    first | rfl | ring
  constructor
  · convert hspace.trans hexp' using 1
    first | rfl | ring
  · convert hactive.trans hexp' using 1
    first | rfl | ring

theorem recoveredKernelScalarBudget_le_power {p B : ℝ} {a : ℕ}
    (hp : 2 ≤ p) (hB : 0 ≤ B) (hbudget : B ≤ (p + 2) ^ a) :
    recoveredKernelScalarBudget B ≤ (p + 2) ^ (2 * a + 4) := by
  apply le_trans _ (spatialPatchExtractionCost_le_power hp hB hbudget)
  unfold recoveredKernelScalarBudget spatialPatchExtractionCost
  nlinarith [sq_nonneg (B + 1)]

theorem recoveredPatchExtractionCost_le_power {p B : ℝ} {a : ℕ}
    (hp : 2 ≤ p) (hB : 0 ≤ B) (hbudget : B ≤ (p + 2) ^ a) :
    spatialPatchExtractionCost (recoveredKernelScalarBudget B) ≤
      (p + 2) ^ (4 * a + 12) := by
  have hnonneg : 0 ≤ recoveredKernelScalarBudget B := by
    unfold recoveredKernelScalarBudget
    positivity
  have h := spatialPatchExtractionCost_le_power hp hnonneg
    (recoveredKernelScalarBudget_le_power hp hB hbudget)
  have he : 2 * (2 * a + 4) + 4 = 4 * a + 12 := by omega
  rwa [he] at h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.PreparedFinalToleranceBudgets
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators Classical

theorem detectedEarlyPhysical_primitive_bounds
    {Q Pk Qstride Bstruct : ℝ} {nX m s : ℕ}
    (hQ : 0 ≤ Q) (hPk : 0 ≤ Pk) (hQstride : 0 ≤ Qstride)
    (hB : Bstruct ≤ Q) (hs : s ≤ m) :
    let H := Q + Pk + Qstride + nX + (m + 1 : ℕ) + 8
    Q ≤ H ∧ Pk ≤ H ∧ Qstride ≤ H ∧ (nX : ℝ) ≤ H ∧
      ((m + 1 : ℕ) : ℝ) ≤ H ∧ ((s + 2 : ℕ) : ℝ) ≤ H ∧
      ∀ g₀ : ℝ, g₀ ≤ Bstruct → g₀ + nX + 8 ≤ H := by
  intro H
  have hnX : (0 : ℝ) ≤ nX := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ (m + 1 : ℕ) := Nat.cast_nonneg _
  have hs' : ((s + 2 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show s + 2 ≤ (m + 1) + 1 by omega)
  dsimp only [H]
  refine ⟨by linarith only [hPk, hQstride, hnX, hm],
    by linarith only [hQ, hQstride, hnX, hm],
    by linarith only [hQ, hPk, hnX, hm],
    by linarith only [hQ, hPk, hQstride, hm],
    by linarith only [hQ, hPk, hQstride, hnX],
    by linarith only [hQ, hPk, hQstride, hnX, hs'], ?_⟩
  intro g₀ hg₀
  linarith only [hg₀, hB, hPk, hQstride, hm]

namespace VectorPolynomial

theorem exists_detectedCanonicalEarlyRadiusPhysicalBudget (m s Cdetect Csource : ℕ) :
    let Aearly := Classical.choose (exists_preparedModularGeneralCanonicalEarlyParameters m s Cdetect)
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {G : Type} [Fintype G] [DecidableEq G]
      {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
      (B : LayerSamplerAxis I n → Type) [∀ b, Fintype (B b)] [∀ b, DecidableEq (B b)]
      {Bstruct pnum pSlice Qstride : ℝ} {nX : ℕ},
      0 < m → s ≤ m → 0 ≤ Bstruct → pnum ∈ Set.Icc 0 Bstruct →
      (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ pnum →
      (∀ j, (Fintype.card (I j) : ℝ) ≤ pnum) → (∀ j, (n j : ℝ) ≤ pnum) →
      (∀ b : LayerSamplerAxis I n,
        (boundedBooleanJetRows (Fin (s + 1)) (b.1.val + 1)).card ≤ Fintype.card (B b)) →
      pSlice ∈ Set.Icc 0 Bstruct → Qstride ∈ Set.Icc 0 Bstruct → (nX : ℝ) ≤ Bstruct →
      ∀ {u P : ℝ}, 0 ≤ u → Bstruct + u ≤ P →
      let A := Classical.choose (exists_allocatedCanonicalSlice_early_radius.{0,0,0,0} m)
      let Pearly := P + (2 * P + A) ^ A + 2
      let pModel := allocatedEarlyModelLog Pearly pSlice (Fintype.card (LayerSamplerVariables G I n B))
      let pDetect := allocatedModelTestLog u pModel
      let aDetect := 2 * u + 4 * pModel + 7
      let D := allocatedComparisonDimension m pnum
      let gainLog := slicedDetectionGainLog s Cdetect
        (Fintype.card (LayerSamplerVariables G I n B)) pDetect pDetect aDetect
      let Pk := scalarKernelLogarithmicBudget (Fin (s + 1)) G (gainLog + pDetect + 4)
      let Qearly := (P + Aearly) ^ Aearly
      let Pphysical := Qearly + Pk + Qstride + nX + (m + 1 : ℕ) + 8
      let lossTarget := gainLog + 32
      let Eextra := coefficientErrorSpatialLog Pphysical + 8
      let target := gainLog + 32 + Eextra
      let geometryBudget := (P + Eextra + Csource) ^ Csource
      let budget := (P + C) ^ C
      Bstruct ≤ P ∧ P ≤ Qearly ∧ Qearly ≤ Pphysical ∧
      Pearly ∈ Set.Icc 0 Qearly ∧ pModel ∈ Set.Icc 0 Qearly ∧
      pDetect ∈ Set.Icc 0 Qearly ∧ aDetect ∈ Set.Icc 0 Qearly ∧
      D ∈ Set.Icc 0 Qearly ∧ gainLog ∈ Set.Icc 0 Qearly ∧ Pk ∈ Set.Icc 0 Qearly ∧
      Pphysical ∈ Set.Icc 0 budget ∧ lossTarget ∈ Set.Icc 0 budget ∧
      Eextra ∈ Set.Icc 0 budget ∧ target ∈ Set.Icc 0 budget ∧ geometryBudget ≤ budget ∧
      gainLog + 32 + coefficientErrorSpatialLog Pphysical + 8 = target ∧
      ((m + 1 : ℕ) : ℝ) ≤ Pphysical ∧ ((s + 2 : ℕ) : ℝ) ≤ Pphysical ∧
      (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ Pphysical ∧
      (nX : ℝ) ≤ Pphysical ∧ Pk ≤ Pphysical ∧ Qstride ≤ Pphysical ∧
      ∀ g₀ : ℝ, g₀ ≤ Bstruct → g₀ + nX + 8 ≤ Pphysical := by
  intro Aearly
  obtain ⟨C, hC, hphysical⟩ := exists_detectedCanonicalPhysicalBudget m Aearly Csource
  refine ⟨C, hC, ?_⟩
  intro G _ _ I _ n B _ _ Bstruct pnum pSlice Qstride nX hm hs hB hnum
    hvars hI hn hblocks hpSlice hQstride hnX u P hu hmaster A Pearly pModel pDetect
    aDetect D gainLog Pk Qearly Pphysical lossTarget Eextra target geometryBudget budget
  have hBP : Bstruct ≤ P := (le_add_of_nonneg_right hu).trans hmaster
  have hP : 0 ≤ P := hB.trans hBP
  have huP : u ≤ P := (le_add_of_nonneg_left hB).trans hmaster
  obtain ⟨hPQ, hEarlyQ, hModelQ, hDetectQ, hAQ, hDQ, hGainQ, hPkQ⟩ :=
    (Classical.choose_spec (exists_preparedModularGeneralCanonicalEarlyParameters m s Cdetect)).2
      (G := G) B hm hs hP ⟨hnum.1, hnum.2.trans hBP⟩ hvars hI hn hblocks
      ⟨hpSlice.1, hpSlice.2.trans hBP⟩ ⟨hu, huP⟩
      ⟨hQstride.1, hQstride.2.trans hBP⟩ (hnX.trans hBP)
  obtain ⟨hExtra, hprecision, _, _, _, _, hPhysBudget, hLossBudget,
      hExtraBudget, hTargetBudget, _, hGeomBudget⟩ :=
    hphysical nX hP hPkQ.1 hQstride.1 hGainQ.1 hPkQ.2
      (hQstride.2.trans (hBP.trans hPQ)) hGainQ.2 (hnX.trans (hBP.trans hPQ))
  have hQ0 : 0 ≤ Qearly := hP.trans hPQ
  obtain ⟨hQphys, hPkphys, hQsphys, hXphys, hmphys, hsphys, htrim⟩ :=
    detectedEarlyPhysical_primitive_bounds hQ0 hPkQ.1 hQstride.1 (hBP.trans hPQ) hs
  have hPhys0 : 0 ≤ Pphysical := hQ0.trans hQphys
  have hLoss0 : 0 ≤ lossTarget := add_nonneg hGainQ.1 (by norm_num)
  have hTarget0 : 0 ≤ target := add_nonneg hLoss0 hExtra
  have hvarsPhys := hvars.trans (hnum.2.trans (hBP.trans (hPQ.trans hQphys)))
  exact ⟨hBP, hPQ, hQphys, hEarlyQ, hModelQ, hDetectQ, hAQ, hDQ, hGainQ, hPkQ,
    ⟨hPhys0, hPhysBudget⟩, ⟨hLoss0, hLossBudget⟩, ⟨hExtra, hExtraBudget⟩,
    ⟨hTarget0, hTargetBudget⟩, hGeomBudget, hprecision,
    hmphys, hsphys, hvarsPhys, hXphys, hPkphys, hQsphys, htrim⟩

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3

theorem exists_detectedCanonicalEarlyRadiusMasterBudget (A : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {P : ℝ}, 0 ≤ P →
      4 * (P + A) ^ A + 32 ≤ (P + C) ^ C := by
  let poly : Polynomial ℕ := 4 * (Polynomial.X + Polynomial.C A) ^ A + 32
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨C, hC, ?_⟩
  intro P hP
  simpa [poly, Polynomial.eval₂_pow] using hbound P hP

theorem detectedCanonicalEarlyRadiusMaster_le
    {geometryBudget Pphysical Pearly gainLog budget : ℝ}
    (hgeometry : geometryBudget ≤ budget) (hphysical : Pphysical ≤ budget)
    (hearly : Pearly ≤ budget) (hgain : gainLog ≤ budget) :
    geometryBudget + Pphysical + Pearly + gainLog + 32 ≤ 4 * budget + 32 := by
  linarith only [hgeometry, hphysical, hearly, hgain]

theorem exists_detectedCanonicalEarlyRadiusMaster_bound (A : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
      ∀ {P geometryBudget Pphysical Pearly gainLog : ℝ}, 0 ≤ P →
        geometryBudget ≤ (P + A) ^ A → Pphysical ≤ (P + A) ^ A →
        Pearly ≤ (P + A) ^ A → gainLog ≤ (P + A) ^ A →
        geometryBudget + Pphysical + Pearly + gainLog + 32 ≤ (P + C) ^ C := by
  obtain ⟨C, hC, hbound⟩ := exists_detectedCanonicalEarlyRadiusMasterBudget A
  refine ⟨C, hC, ?_⟩
  intro P geometryBudget Pphysical Pearly gainLog hP hgeometry hphysical hearly hgain
  exact (detectedCanonicalEarlyRadiusMaster_le hgeometry hphysical hearly hgain).trans
    (hbound hP)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal Classical

theorem exists_fixedPathPerturbationLog_prepared_budget (m : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {D P E B : ℝ},
      0 ≤ D → 0 ≤ P → 0 ≤ E → D ≤ B → P ≤ B →
      fixedPathPerturbationLog D (D + P + 4) E m ∈ Set.Icc 0 ((B + E + C) ^ C) := by
  let Qpoly : Polynomial ℕ := 3 * Polynomial.X + Polynomial.C m + 6
  let poly : Polynomial ℕ :=
    48 * ((3 * Qpoly + 4) * Polynomial.C m + 5 * Qpoly + 10) +
      2 * Qpoly + 2 * Polynomial.C m + 47
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨C, hC, ?_⟩
  intro D P E B hD hP hE hDB hPB
  have hB : 0 ≤ B := hD.trans hDB
  let Q := 3 * (B + E) + m + 6
  have hQ : D + (D + P + 4) + E + m + 2 ≤ Q := by
    dsimp only [Q]
    linarith only [hDB, hPB, hE]
  have hQm := mul_le_mul_of_nonneg_right hQ (Nat.cast_nonneg (α := ℝ) m)
  refine ⟨fixedPathPerturbationLog_nonneg hD (by linarith only [hD, hP]) hE m, ?_⟩
  calc
    fixedPathPerturbationLog D (D + P + 4) E m ≤
        48 * ((3 * Q + 4) * m + 5 * Q + 10) + 2 * Q + 2 * m + 47 := by
      dsimp only [fixedPathPerturbationLog]
      nlinarith only [hQ, hQm]
    _ ≤ (B + E + C) ^ C := by
      simpa [poly, Qpoly, Q] using hbound (B + E) (add_nonneg hB hE)

theorem preparedFinalTolerance_scale
    (m : ℕ) {D P E t pRadius Ptail : ℝ}
    (hD : 0 ≤ D) (hP : 0 ≤ P) (hE : 0 ≤ E)
    (ht : 0 < t) (htone : t ≤ 1) (hRadius : 0 ≤ pRadius)
    (hTail : 0 ≤ Ptail) (htinv : t⁻¹ ≤ Real.exp Ptail) :
    let Qσ := fixedPathPerturbationLog D (D + P + 4) E m
    let σ := min t (Real.exp (-Qσ))
    let Pscale := pRadius + Ptail + Qσ
    0 ≤ Qσ ∧ 0 < σ ∧ σ ≤ t ∧ σ ≤ 1 ∧
      σ ≤ Real.exp (-Qσ) ∧ 0 ≤ Pscale ∧ σ⁻¹ ≤ Real.exp Pscale := by
  intro Qσ σ Pscale
  have hQ : 0 ≤ Qσ := fixedPathPerturbationLog_nonneg hD (by positivity) hE m
  have hσ : 0 < σ := lt_min ht (Real.exp_pos _)
  have hσt : σ ≤ t := min_le_left _ _
  refine ⟨hQ, hσ, hσt, hσt.trans htone, min_le_right _ _,
    add_nonneg (add_nonneg hRadius hTail) hQ, ?_⟩
  rcases le_total t (Real.exp (-Qσ)) with hle | hle
  · have heq : σ = t := min_eq_left hle
    rw [heq]
    exact htinv.trans (Real.exp_le_exp.mpr (by
      change Ptail ≤ pRadius + Ptail + Qσ
      linarith only [hRadius, hQ]))
  · have heq : σ = Real.exp (-Qσ) := min_eq_right hle
    rw [heq, ← Real.exp_neg, neg_neg]
    exact Real.exp_le_exp.mpr (le_add_of_nonneg_left (add_nonneg hRadius hTail))

theorem preparedFinalEarlySpatialWidth
    (m nX : ℕ) {Bstruct Qearly Pk Qstride g₀ : ℝ}
    (hQ : 0 ≤ Qearly) (hPk : 0 ≤ Pk) (hStride : 0 ≤ Qstride)
    (hB : Bstruct ≤ Qearly) (hg : 0 ≤ g₀) (hgB : g₀ ≤ Bstruct) :
    let Pphysical := Qearly + Pk + Qstride + nX + (m + 1 : ℕ) + 8
    let Pτ := g₀ + (nX : ℝ) + 8
    let τ := Real.exp (-Pτ)
    Pτ ∈ Set.Icc 0 Pphysical ∧ 0 < τ ∧ τ ≤ 1 / 2 ∧
      (nX : ℝ) * τ ≤ 1 / 2 ∧ τ⁻¹ = Real.exp Pτ ∧ τ⁻¹ ≤ Real.exp Pphysical ∧
      ∀ Pprod gain : ℝ, g₀ + 8 ≤ Pprod → Real.exp (-g₀) ≤ gain →
        Real.exp (-Pprod) ≤ gain / 16 ∧
          12 * positiveProjectionAccuracy Pprod + 2 * (nX : ℝ) * τ ≤ gain / 8 := by
  intro Pphysical Pτ τ
  obtain ⟨hτlog, hτ, hτhalf, hτdim, hτinv, hτbudget, hproductive⟩ :=
    preparedEarlySpatialWidth nX hg
  have hphysical :=
    (detectedEarlyPhysical_primitive_bounds (nX := nX) (m := m) (s := 0)
      hQ hPk hStride hB (Nat.zero_le m)).2.2.2.2.2.2 g₀ hgB
  exact ⟨⟨hτlog, hphysical⟩, hτ, hτhalf, hτdim, hτinv,
    hτbudget Pphysical hphysical, hproductive⟩

namespace VectorPolynomial

theorem exists_preparedFinalCommonScaleBudget (m Cσ : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {B E D pRadius Ptail Prho Pk target pDetect Tmod Qσ : ℝ},
      0 ≤ B → 0 ≤ E → D ∈ Set.Icc 0 B → pRadius ∈ Set.Icc 0 B →
      Ptail ∈ Set.Icc 0 B → Prho ∈ Set.Icc 0 B → Pk ∈ Set.Icc 0 B →
      target ∈ Set.Icc 0 B → pDetect ∈ Set.Icc 0 B → Tmod ∈ Set.Icc 0 B →
      Qσ ∈ Set.Icc 0 ((B + E + Cσ) ^ Cσ) →
      let Pscale := pRadius + Ptail + Qσ
      let L := allocatedAffineLengthLog m D Pscale Prho Pk target (pDetect + 2) Tmod
      let Pseed := allocatedScaleLog (D + Pscale + L + 1)
      Pscale ∈ Set.Icc 0 ((B + E + C) ^ C) ∧
        Pseed ∈ Set.Icc 0 ((B + E + C) ^ C) := by
  obtain ⟨A, _, hA⟩ := exists_allocatedAffineScaleLog_bound m
  let X : Polynomial ℕ := Polynomial.X
  let q := (X + Polynomial.C Cσ) ^ Cσ
  let poly := 2 * X + q + (8 * X + q + 2 + Polynomial.C A) ^ A
  obtain ⟨C, hC, hpoly⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨C, hC, ?_⟩
  intro B E D pRadius Ptail Prho Pk target pDetect Tmod Qσ hB hE
    hD hRadius hTail hRho hPk hTarget hDetect hMod hQσ Pscale L Pseed
  have hScale0 : 0 ≤ Pscale := add_nonneg (add_nonneg hRadius.1 hTail.1) hQσ.1
  have hF : 0 ≤ pDetect + 2 := by linarith only [hDetect.1]
  have hL : 0 ≤ L :=
    (allocatedAffineLengthLog_bounds m hD.1 hScale0 hRho.1 hPk.1
      hTarget.1 hF hMod.1).2.2.1
  have hSeed0 : 0 ≤ Pseed := allocatedScaleLog_nonneg (by
    linarith only [hD.1, hScale0, hL])
  let t := B + E
  let qval := (t + Cσ) ^ Cσ
  let outer := (8 * t + qval + 2 + A) ^ A
  have ht : 0 ≤ t := add_nonneg hB hE
  have hq : 0 ≤ qval := by dsimp only [qval]; positivity
  have ho : 0 ≤ outer := by dsimp only [outer]; positivity
  have hScale : Pscale ≤ 2 * t + qval := by
    dsimp only [Pscale, t, qval]
    linarith only [hRadius.2, hTail.2, hQσ.2, hE]
  have hSeed : Pseed ≤ outer := by
    apply (hA D Pscale Prho Pk target (pDetect + 2) Tmod
      hD.1 hScale0 hRho.1 hPk.1 hTarget.1 hF hMod.1).trans
    apply pow_le_pow_left₀ (by
      have hA0 : 0 ≤ (A : ℝ) := Nat.cast_nonneg A
      linarith only [hD.1, hScale0, hRho.1, hPk.1, hTarget.1, hF, hMod.1, hA0])
    dsimp only [Pscale, outer, t, qval]
    linarith only [hD.2, hRadius.2, hTail.2, hRho.2, hPk.2, hTarget.2,
      hDetect.2, hMod.2, hQσ.2, hE]
  have hEnvelope : 2 * t + qval + outer ≤ (B + E + C) ^ C := by
    simpa [poly, q, X, t, qval, outer, Polynomial.eval₂_pow] using hpoly (B + E) (add_nonneg hB hE)
  exact ⟨⟨hScale0, (hScale.trans (le_add_of_nonneg_right ho)).trans hEnvelope⟩,
    ⟨hSeed0, (hSeed.trans (le_add_of_nonneg_left (by positivity))).trans hEnvelope⟩⟩

theorem exists_preparedFinalWitnessScaleBudget (A : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {P Pseed Qw Pmin : ℝ},
      0 ≤ P → Pseed ∈ Set.Icc 0 ((P + A) ^ A) →
      Qw ∈ Set.Icc 0 P → Pmin ∈ Set.Icc 0 P →
      allocatedWitnessScaleLog Pseed Qw + (1 + Pseed ^ 2) * Pmin ≤ (P + C) ^ C := by
  let X : Polynomial ℕ := Polynomial.X
  let q := (X + Polynomial.C A) ^ A
  let poly := (1 + q ^ 2) * (5 * q + 49) + q ^ 2 * X + (1 + q ^ 2) * X
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨C, hC, ?_⟩
  intro P Pseed Qw Pmin hP hSeed hQw hPmin
  have hq : 0 ≤ (P + A) ^ A := by positivity
  have hSeed0 := hSeed.1
  have hQw0 := hQw.1
  have hPmin0 := hPmin.1
  calc
    allocatedWitnessScaleLog Pseed Qw + (1 + Pseed ^ 2) * Pmin ≤
        (1 + ((P + A) ^ A) ^ 2) * (5 * (P + A) ^ A + 49) +
          ((P + A) ^ A) ^ 2 * P + (1 + ((P + A) ^ A) ^ 2) * P := by
      unfold allocatedWitnessScaleLog allocatedScaleLog
      gcongr <;> first | exact hSeed.2 | exact hQw.2 | exact hPmin.2
    _ ≤ (P + C) ^ C := by
      simpa [poly, q, X, Polynomial.eval₂_pow] using hbound P hP

theorem allocatedPreparedFinalTolerance_tail
    {m : ℕ} {G : Type*} [Fintype G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {D P E η t : ℝ} (hD : 0 ≤ D) (hP : 0 ≤ P) (hE : 0 ≤ E)
    (hInput : (Fintype.card (PrincipalTupleIndex B (layerSamplerDegree I n)) : ℝ) ≤ D)
    (hAxis : (Fintype.card (LayerSamplerAxis I n) : ℝ) ≤ D)
    (A : ℝ≥0) (hη : 0 < η) (hAP : (A : ℝ) ≤ Real.exp P)
    (hηE : η⁻¹ ≤ Real.exp E) :
    let Qσ := fixedPathPerturbationLog D (D + P + 4) E m
    let σ := min t (Real.exp (-Qσ))
    ∀ {J : Fin m → Type*} [∀ j, Fintype (J j)]
      (U : ∀ j, Submodule ℝ (J j → ℝ))
      (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
      {R : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R (fun _ => σ))
      {z : ℝ}, |z| ≤ σ →
      let active := fun a => ¬allocatedShortAxis (I := I) U basis S.value a
      let inputs := PrincipalTupleIndex (fun a : {a // active a} => B a.val)
        (fun a => layerSamplerDegree I n a.val)
      |z| * polynomialMassC2Budget (Fintype.card inputs) m 1 ≤
        slicedPrincipalC2Tolerance (Fintype.card inputs) (Fintype.card {a // active a})
          m 1 (unitProfilePrincipalLowerBound B) (1 / 2) A η := by
  intro Qσ σ J _ U basis R S z hz
  exact allocatedFixedPathPerturbation_tail_of_inputCount B U basis hD hP hE
    hInput hAxis A hη hAP hηE (hz.trans (min_le_right _ _)) S

theorem allocatedPreparedFinalTolerance_chosen_tail
    {m : ℕ} {G : Type*} [Fintype G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {D P E η t : ℝ} (hD : 0 ≤ D) (hP : 0 ≤ P) (hE : 0 ≤ E)
    (hInput : (Fintype.card (PrincipalTupleIndex B (layerSamplerDegree I n)) : ℝ) ≤ D)
    (hAxis : (Fintype.card (LayerSamplerAxis I n) : ℝ) ≤ D)
    (A : ℝ≥0) (hη : 0 < η) (hAP : (A : ℝ) ≤ Real.exp P)
    (hηE : η⁻¹ ≤ Real.exp E) (ht : 0 < t) :
    let Qσ := fixedPathPerturbationLog D (D + P + 4) E m
    let σ := min t (Real.exp (-Qσ))
    ∀ {J : Fin m → Type*} [∀ j, Fintype (J j)]
      (U : ∀ j, Submodule ℝ (J j → ℝ))
      (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
      {R : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R (fun _ => σ)),
      let active := fun a => ¬allocatedShortAxis (I := I) U basis S.value a
      let inputs := PrincipalTupleIndex (fun a : {a // active a} => B a.val)
        (fun a => layerSamplerDegree I n a.val)
      σ * polynomialMassC2Budget (Fintype.card inputs) m 1 ≤
        slicedPrincipalC2Tolerance (Fintype.card inputs) (Fintype.card {a // active a})
          m 1 (unitProfilePrincipalLowerBound B) (1 / 2) A η := by
  intro Qσ σ J _ U basis R S
  have hσ : 0 < σ := lt_min ht (Real.exp_pos _)
  have htail := allocatedPreparedFinalTolerance_tail B hD hP hE hInput hAxis A
    hη hAP hηE U basis S (z := σ) (by rw [abs_of_pos hσ])
  simpa only [abs_of_pos hσ] using htail

end VectorPolynomial
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.PreparedFinalScalarPowerBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

def preparedFinalScalarBudget (m degree : ℕ) (t : ℝ) : ℝ :=
  2048 * t ^ 3 + (t + 2) ^ (preparedIntegralBasisExponent m + 1) +
    2 * t + 1 + degree * t

theorem exists_preparedFinalScalar_power_budget (m degree : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ t : ℝ, 1 ≤ t →
      spatialPatchExtractionCost
          (recoveredKernelScalarBudget (preparedFinalScalarBudget m degree t)) ≤
        (t + C) ^ C := by
  let X : Polynomial ℕ := Polynomial.X
  let B : Polynomial ℕ := 2048 * X ^ 3 +
    (X + 2) ^ (preparedIntegralBasisExponent m + 1) +
      2 * X + 1 + Polynomial.C degree * X
  obtain ⟨C, hC, hbound⟩ :=
    exists_natPolynomial_eval_budget (20 * (8 * (B + 1) ^ 2 + 1) ^ 2)
  refine ⟨C, hC, ?_⟩
  intro t ht
  simpa [B, X, preparedFinalScalarBudget, recoveredKernelScalarBudget,
    spatialPatchExtractionCost, Polynomial.eval₂_pow] using hbound t (by linarith)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PreparedRelativeFinalPower
noncomputable section
namespace OAI

section

namespace Erdos3
open MeasureTheory
open scoped BigOperators Classical

variable {C Ω : Type*} [MeasurableSpace C] [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure C) (law : C → FiniteProbabilityWeights Ω)
    (hweight : ∀ x, Measurable (fun c => (law c).weight x))

include hweight

theorem centeredFiniteProbabilityMeasure_ae_centers [SFinite μ]
    (P : C × Ω → Prop)
    (hP : ∀ᵐ z ∂centeredFiniteProbabilityMeasure μ law, P z) :
    ∀ᵐ c ∂μ, ∀ x, 0 < (law c).weight x → P (c, x) := by
  have hprod := (ae_withDensity_iff
    (centeredFiniteWeightDensity_measurable law hweight).ennreal_ofReal).mp hP
  apply (Measure.ae_ae_of_ae_prod hprod).mono
  intro c hc x hx
  exact (Measure.ae_count_iff.mp hc) x (ne_of_gt (ENNReal.ofReal_pos.mpr hx))

theorem exists_center_with_good_mass [IsProbabilityMeasure μ]
    (F : C → Finset Ω) (hF : ∀ x, MeasurableSet {c | x ∈ F c})
    (P : C × Ω → Prop)
    (hP : ∀ᵐ z ∂centeredFiniteProbabilityMeasure μ law, P z)
    {δ : ℝ} (hδ : 0 < δ)
    (hmass : δ ≤ (centeredFiniteProbabilityMeasure μ law).real {z | z.2 ∈ F z.1}) :
    ∃ c, δ / 2 < (law c).mass (F c) ∧
      ∀ x, 0 < (law c).weight x → P (c, x) := by
  have hPc := centeredFiniteProbabilityMeasure_ae_centers μ law hweight P hP
  have hint := centeredFinite_mass_integrable μ law hweight F hF
  rw [centeredFiniteProbabilityMeasure_real_finite_events_of_measurable_membership
    μ law hweight F hF] at hmass
  by_contra h
  have hbound : ∀ᵐ c ∂μ, (law c).mass (F c) ≤ δ / 2 := by
    filter_upwards [hPc] with c hc
    by_contra hgt
    exact h ⟨c, lt_of_not_ge hgt, hc⟩
  have hi := integral_mono_ae hint (integrable_const (δ / 2)) hbound
  rw [integral_const] at hi
  simp only [probReal_univ, smul_eq_mul, one_mul] at hi
  linarith

theorem exists_center_finite_good_event [IsProbabilityMeasure μ]
    (event : Set (C × Ω)) (hevent : MeasurableSet event)
    (P : C × Ω → Prop)
    (hP : ∀ᵐ z ∂centeredFiniteProbabilityMeasure μ law, P z)
    {δ : ℝ} (hδ : 0 < δ)
    (hmass : δ ≤ (centeredFiniteProbabilityMeasure μ law).real event) :
    ∃ (c : C) (G : Finset Ω), δ / 2 < (law c).mass G ∧
      ∀ x ∈ G, (c, x) ∈ event ∧ 0 < (law c).weight x ∧ P (c, x) := by
  classical
  let F : C → Finset Ω := fun c => Finset.univ.filter (fun x => (c, x) ∈ event)
  have hF (x : Ω) : MeasurableSet {c | x ∈ F c} := by
    simpa only [F, Finset.mem_filter, Finset.mem_univ, true_and, Set.preimage, id_eq] using
      hevent.preimage (measurable_id.prodMk (measurable_const (a := x)))
  have heq : {z : C × Ω | z.2 ∈ F z.1} = event := by
    ext z
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Prod.mk.eta]
  obtain ⟨c, hc, hPc⟩ := exists_center_with_good_mass μ law hweight F hF P hP hδ
    (by simpa only [heq] using hmass)
  let G := (F c).filter (fun x => 0 < (law c).weight x)
  have hG : (law c).mass G = (law c).mass (F c) := by
    unfold FiniteProbabilityWeights.mass
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases hw : 0 < (law c).weight x
    · simp only [hw, ite_true]
    · simp only [hw, ite_false]
      exact (le_antisymm (le_of_not_gt hw) ((law c).nonneg x)).symm
  refine ⟨c, G, by rwa [hG], ?_⟩
  intro x hx
  obtain ⟨hxF, hxpos⟩ := Finset.mem_filter.mp hx
  exact ⟨(Finset.mem_filter.mp hxF).2, hxpos, hPc x hxpos⟩

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped Classical

variable {C Ω : Type*} [MeasurableSpace C] [Fintype Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

theorem exists_center_finite_productive_good_event
    (μ : Measure C) [IsProbabilityMeasure μ]
    (law : C → FiniteProbabilityWeights Ω)
    (hweight : ∀ x, Measurable (fun c => (law c).weight x))
    (A : Set (C × Ω)) (hA : MeasurableSet A)
    (bad : Set (C × Ω)) (hbad : MeasurableSet bad)
    (P : C × Ω → Prop)
    (hP : ∀ᵐ z ∂centeredFiniteProbabilityMeasure μ law, P z)
    {gain : ℝ} (hgain : 0 < gain)
    (hAmass : gain / 4 ≤ (centeredFiniteProbabilityMeasure μ law).real A)
    (hbadmass : (centeredFiniteProbabilityMeasure μ law).real bad ≤ gain / 16) :
    ∃ (c : C) (G : Finset Ω), gain / 16 < (law c).mass G ∧
      ∀ x ∈ G, (c, x) ∈ A ∧ (c, x) ∉ bad ∧
        0 < (law c).weight x ∧ P (c, x) := by
  let := centeredFiniteProbabilityMeasure_probability μ law hweight
  have hdiff := le_measureReal_sdiff
    (μ := centeredFiniteProbabilityMeasure μ law) (s₁ := A) (s₂ := bad)
  have hmass : 3 * gain / 16 ≤ (centeredFiniteProbabilityMeasure μ law).real (A \ bad) := by
    linarith only [hAmass, hbadmass, hdiff]
  obtain ⟨c, G, hG, hgood⟩ := exists_center_finite_good_event μ law hweight
    (A \ bad) (hA.diff hbad) P hP (by positivity : 0 < 3 * gain / 16) hmass
  refine ⟨c, G, by linarith only [hG, hgain], ?_⟩
  intro x hx
  obtain ⟨⟨hAx, hnotbad⟩, hpos, hPx⟩ := hgood x hx
  exact ⟨hAx, hnotbad, hpos, hPx⟩

theorem exists_center_finite_productive_good_event_avoiding_residual
    (μ : Measure C) [IsProbabilityMeasure μ]
    (law : C → FiniteProbabilityWeights Ω)
    (hweight : ∀ x, Measurable (fun c => (law c).weight x))
    (A : Set (C × Ω)) (hA : MeasurableSet A)
    (bad : Set (C × Ω)) (hbad : MeasurableSet bad)
    (residual : Set (C × Ω)) (hResidual : MeasurableSet residual)
    (P : C × Ω → Prop)
    (hP : ∀ᵐ z ∂centeredFiniteProbabilityMeasure μ law, P z)
    {gain : ℝ} (hgain : 0 < gain)
    (hAmass : gain / 4 ≤ (centeredFiniteProbabilityMeasure μ law).real A)
    (hbadmass : (centeredFiniteProbabilityMeasure μ law).real bad ≤ gain / 16)
    (hResidualMass : (centeredFiniteProbabilityMeasure μ law).real residual ≤ gain / 32) :
    ∃ (c : C) (G : Finset Ω), gain / 16 < (law c).mass G ∧
      ∀ x ∈ G, (c, x) ∈ A ∧ (c, x) ∉ bad ∧ (c, x) ∉ residual ∧
        0 < (law c).weight x ∧ P (c, x) := by
  let := centeredFiniteProbabilityMeasure_probability μ law hweight
  have hunion : (centeredFiniteProbabilityMeasure μ law).real (bad ∪ residual) ≤
      gain / 16 + gain / 32 :=
    (measureReal_union_le bad residual).trans (add_le_add hbadmass hResidualMass)
  have hdiff := le_measureReal_sdiff
    (μ := centeredFiniteProbabilityMeasure μ law) (s₁ := A) (s₂ := bad ∪ residual)
  have hmass : 5 * gain / 32 ≤
      (centeredFiniteProbabilityMeasure μ law).real (A \ (bad ∪ residual)) := by
    linarith only [hAmass, hunion, hdiff]
  obtain ⟨c, G, hG, hgood⟩ := exists_center_finite_good_event μ law hweight
    (A \ (bad ∪ residual)) (hA.diff (hbad.union hResidual)) P hP
    (by positivity : 0 < 5 * gain / 32) hmass
  refine ⟨c, G, by linarith only [hG, hgain], ?_⟩
  intro x hx
  obtain ⟨⟨hAx, hnotunion⟩, hpos, hPx⟩ := hgood x hx
  exact ⟨hAx, (fun hb => hnotunion (Or.inl hb)),
    (fun hr => hnotunion (Or.inr hr)), hpos, hPx⟩

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators Classical NNReal

theorem exists_centered_joint_fixed_patch_function (s : ℕ) :
    ∃ E : ℕ, 2 ≤ E ∧ ∀ {C Ω X T : Type*}
      [MeasurableSpace C] [Fintype Ω] [Nonempty Ω]
      [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype X] [Fintype T]
      (μ : Measure C) [IsProbabilityMeasure μ]
      (law : C → FiniteProbabilityWeights Ω)
      (_hweight : ∀ x, Measurable (fun c => (law c).weight x))
      (productive : Finset Ω),
      0 < (centeredFiniteProbabilityMeasure μ law).real {z | z.2 ∈ productive} →
      ∀ (D : ℕ) (p : ℝ), 0 ≤ p → (D : ℝ) ≤ p → (Fintype.card X : ℝ) ≤ p →
      ∀ (localLaw : Ω → FiniteProbabilityWeights T) (point : Ω → T → X → ℤ)
        (score : Ω → T → ℝ), (∀ h t, |score h t| ≤ 1) →
      (∀ h ∈ productive, ∃ (d : ℕ) (patch : PolynomialPatch X s d),
        d ≤ D ∧ (patch.kernel.lip : ℝ) ≤ Real.exp p ∧
        Real.exp (-p) ≤ (localLaw h).mean
          (fun t => score h t * patch.value (fun i => (point h t i : ℝ)))) →
      ∃ (d : ℕ) (w : Fin d → ℕ) (hw : Monotone w) (Ψ : PatchKernel d)
        (B : PolynomialSlots X d w) (localForm : Ω → PolynomialSlots X d w)
        (retained : Finset Ω),
        d ≤ D ∧ (∀ i, 1 ≤ w i) ∧ (∀ i, w i ≤ s) ∧
        (Ψ.lip : ℝ) ≤ Real.exp ((p + 2) ^ E) ∧
        (∀ i, realPolynomialMass (B.center i) ≤ (p + 2) ^ E) ∧
        retained ⊆ productive ∧
        MeasurableSet {z : C × Ω | z.2 ∈ retained} ∧
        (((centeredFiniteProbabilityMeasure μ law).real {z | z.2 ∈ productive}) /
          ((D + 1) * (s + 1) ^ D : ℕ)) * Real.exp (-((p + 2) ^ E)) ≤
          (centeredFiniteProbabilityMeasure μ law).real {z | z.2 ∈ retained} ∧
        ∀ z : C × Ω, z.2 ∈ retained →
          Real.exp (-((p + 2) ^ E)) ≤ (localLaw z.2).mean
            (fun t => score z.2 t * (B.shearTransformedSlots hw
              ((localForm z.2).loweringAt (fun i => (point z.2 t i : ℝ)))).patchValue Ψ) := by
  obtain ⟨E, hE, hfixed⟩ := exists_varying_rank_fixed_patch_function s
  refine ⟨E, hE, ?_⟩
  intro C Ω X T _ _ _ _ _ _ _ μ _ law hweight productive hmass D p hp hD hX
    localLaw point score hscore hpatch
  let outer := integratedFiniteProbabilityWeights μ law hweight
  have houter : 0 < outer.mass productive := by
    rwa [integratedFiniteProbabilityWeights_mass_eq_joint]
  have hnonempty : productive.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro he
    simp only [he, FiniteProbabilityWeights.mass, Finset.sum_empty, lt_self_iff_false] at houter
  obtain ⟨h₀, hh₀⟩ := hnonempty
  obtain ⟨d₀, patch₀, hd₀, hlip₀, _⟩ := hpatch h₀ hh₀
  have hall (h : Ω) : ∃ (d : ℕ) (patch : PolynomialPatch X s d),
      d ≤ D ∧ (patch.kernel.lip : ℝ) ≤ Real.exp p ∧
      (h ∈ productive → Real.exp (-p) ≤ (localLaw h).mean
        (fun t => score h t * patch.value (fun i => (point h t i : ℝ)))) := by
    by_cases hh : h ∈ productive
    · obtain ⟨d, patch, hd, hlip, hpositive⟩ := hpatch h hh
      exact ⟨d, patch, hd, hlip, fun _ => hpositive⟩
    · exact ⟨d₀, patch₀, hd₀, hlip₀, fun hmem => (hh hmem).elim⟩
  choose d patch hd hlip hpositive using hall
  obtain ⟨d', w, hw, Ψ, B, localForm, retained, hd', hpos, hws, hΨ, hB,
      hsub, hretained, hlocal⟩ :=
    hfixed outer productive d patch D p hd houter hp hD hX hlip
      localLaw point score hscore hpositive
  refine ⟨d', w, hw, Ψ, B, localForm, retained, hd', hpos, hws, hΨ, hB,
    hsub, ?_, ?_, fun z hz => hlocal z.2 hz⟩
  · exact (Finset.measurableSet retained).preimage measurable_snd
  · simpa only [outer, integratedFiniteProbabilityWeights_mass_eq_joint] using hretained

theorem exists_centered_joint_fixed_patch_function_ae (s : ℕ) :
    ∃ E : ℕ, 2 ≤ E ∧ ∀ {C Ω X T : Type*}
      [MeasurableSpace C] [Fintype Ω] [Nonempty Ω]
      [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype X] [Fintype T]
      (μ : Measure C) [IsProbabilityMeasure μ]
      (law : C → FiniteProbabilityWeights Ω)
      (_hweight : ∀ x, Measurable (fun c => (law c).weight x))
      (productive : Finset Ω),
      0 < (centeredFiniteProbabilityMeasure μ law).real {z | z.2 ∈ productive} →
      ∀ (D : ℕ) (p : ℝ), 0 ≤ p → (D : ℝ) ≤ p → (Fintype.card X : ℝ) ≤ p →
      ∀ (localLaw : Ω → FiniteProbabilityWeights T) (point : Ω → T → X → ℤ)
        (score : Ω → T → ℝ), (∀ h t, |score h t| ≤ 1) →
      (∀ᵐ z ∂centeredFiniteProbabilityMeasure μ law, z.2 ∈ productive →
        ∃ (d : ℕ) (patch : PolynomialPatch X s d),
        d ≤ D ∧ (patch.kernel.lip : ℝ) ≤ Real.exp p ∧
        Real.exp (-p) ≤ (localLaw z.2).mean
          (fun t => score z.2 t * patch.value (fun i => (point z.2 t i : ℝ)))) →
      ∃ (d : ℕ) (w : Fin d → ℕ) (hw : Monotone w) (Ψ : PatchKernel d)
        (B : PolynomialSlots X d w) (localForm : Ω → PolynomialSlots X d w)
        (retained : Finset Ω),
        d ≤ D ∧ (∀ i, 1 ≤ w i) ∧ (∀ i, w i ≤ s) ∧
        (Ψ.lip : ℝ) ≤ Real.exp ((p + 2) ^ E) ∧
        (∀ i, realPolynomialMass (B.center i) ≤ (p + 2) ^ E) ∧
        retained ⊆ productive ∧
        MeasurableSet {z : C × Ω | z.2 ∈ retained} ∧
        (((centeredFiniteProbabilityMeasure μ law).real {z | z.2 ∈ productive}) /
          ((D + 1) * (s + 1) ^ D : ℕ)) * Real.exp (-((p + 2) ^ E)) ≤
          (centeredFiniteProbabilityMeasure μ law).real {z | z.2 ∈ retained} ∧
        ∀ z : C × Ω, z.2 ∈ retained →
          Real.exp (-((p + 2) ^ E)) ≤ (localLaw z.2).mean
            (fun t => score z.2 t * (B.shearTransformedSlots hw
              ((localForm z.2).loweringAt (fun i => (point z.2 t i : ℝ)))).patchValue Ψ) := by
  obtain ⟨E, hE, hfixed⟩ := exists_centered_joint_fixed_patch_function s
  refine ⟨E, hE, ?_⟩
  intro C Ω X T _ _ _ _ _ _ _ μ _ law hweight productive hmass D p hp hD hX
    localLaw point score hscore hpatch
  let eligible := fun h : Ω => ∃ (d : ℕ) (patch : PolynomialPatch X s d),
    d ≤ D ∧ (patch.kernel.lip : ℝ) ≤ Real.exp p ∧
      Real.exp (-p) ≤ (localLaw h).mean
        (fun t => score h t * patch.value (fun i => (point h t i : ℝ)))
  let good := productive.filter eligible
  have hsame : (centeredFiniteProbabilityMeasure μ law).real {z | z.2 ∈ good} =
      (centeredFiniteProbabilityMeasure μ law).real {z | z.2 ∈ productive} := by
    apply measureReal_congr
    filter_upwards [hpatch] with z hz
    simp only [good, Finset.mem_filter]
    exact ⟨And.left, fun hh => ⟨hh, hz hh⟩⟩
  have hgood : 0 < (centeredFiniteProbabilityMeasure μ law).real {z | z.2 ∈ good} := by
    rwa [hsame]
  obtain ⟨d, w, hw, Ψ, B, localForm, retained, hd, hpos, hws, hΨ, hB,
      hsub, hmeas, hretained, hlocal⟩ :=
    hfixed μ law hweight good hgood D p hp hD hX localLaw point score hscore
      (fun h hh => (Finset.mem_filter.mp hh).2)
  refine ⟨d, w, hw, Ψ, B, localForm, retained, hd, hpos, hws, hΨ, hB,
    hsub.trans (Finset.filter_subset _ _), hmeas, ?_, hlocal⟩
  rwa [hsame] at hretained

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators Classical NNReal

theorem exists_centered_joint_returned_patch_normalization_ae (s : ℕ) :
    ∃ E : ℕ, 2 ≤ E ∧ ∀ {C Ω X T : Type*}
      [MeasurableSpace C] [Fintype Ω] [Nonempty Ω]
      [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype X] [Fintype T] [Nonempty T]
      (μ : Measure C) [IsProbabilityMeasure μ]
      (law : C → FiniteProbabilityWeights Ω)
      (_hweight : ∀ x, Measurable (fun c => (law c).weight x))
      (productive : Finset Ω),
      0 < (centeredFiniteProbabilityMeasure μ law).real {z | z.2 ∈ productive} →
      ∀ (D : ℕ) (p : ℝ), 0 ≤ p → (D : ℝ) ≤ p → (Fintype.card X : ℝ) ≤ p →
      ∀ (Allowed : Ω → FiniteProbabilityWeights T → Prop)
        (point : Ω → T → X → ℤ) (score : Ω → T → ℝ), (∀ h t, |score h t| ≤ 1) →
      (∀ᵐ z ∂centeredFiniteProbabilityMeasure μ law, z.2 ∈ productive →
        ∃ (d : ℕ) (patch : PolynomialPatch X s d) (localLaw : FiniteProbabilityWeights T),
          Allowed z.2 localLaw ∧ d ≤ D ∧ (patch.kernel.lip : ℝ) ≤ Real.exp p ∧
          Real.exp (-p) ≤ localLaw.mean
            (fun t => score z.2 t * patch.value (fun i => (point z.2 t i : ℝ)))) →
      ∃ (localLaw : Ω → FiniteProbabilityWeights T)
        (d : ℕ) (w : Fin d → ℕ) (hw : Monotone w) (Ψ : PatchKernel d)
        (B : PolynomialSlots X d w) (localForm : Ω → PolynomialSlots X d w)
        (retained : Finset Ω),
        d ≤ D ∧ (∀ i, 1 ≤ w i) ∧ (∀ i, w i ≤ s) ∧
        (Ψ.lip : ℝ) ≤ Real.exp ((p + 2) ^ E) ∧
        (∀ i, realPolynomialMass (B.center i) ≤ (p + 2) ^ E) ∧
        retained ⊆ productive ∧
        MeasurableSet {z : C × Ω | z.2 ∈ retained} ∧
        (((centeredFiniteProbabilityMeasure μ law).real {z | z.2 ∈ productive}) /
          ((D + 1) * (s + 1) ^ D : ℕ)) * Real.exp (-((p + 2) ^ E)) ≤
          (centeredFiniteProbabilityMeasure μ law).real {z | z.2 ∈ retained} ∧
        (∀ h ∈ retained, Allowed h (localLaw h)) ∧
        ∀ z : C × Ω, z.2 ∈ retained →
          Real.exp (-((p + 2) ^ E)) ≤ (localLaw z.2).mean
            (fun t => score z.2 t * (B.shearTransformedSlots hw
              ((localForm z.2).loweringAt (fun i => (point z.2 t i : ℝ)))).patchValue Ψ) := by
  obtain ⟨E, hE, hfixed⟩ := exists_centered_joint_fixed_patch_function s
  refine ⟨E, hE, ?_⟩
  intro C Ω X T _ _ _ _ _ _ _ _ μ _ law hweight productive hmass D p hp hD hX
    Allowed point score hscore hpatch
  let eligible := fun h : Ω => ∃ l : FiniteProbabilityWeights T, Allowed h l ∧
    ∃ (d : ℕ) (patch : PolynomialPatch X s d), d ≤ D ∧ (patch.kernel.lip : ℝ) ≤ Real.exp p ∧
      Real.exp (-p) ≤ l.mean (fun t => score h t * patch.value (fun i => (point h t i : ℝ)))
  let good := productive.filter eligible
  have hsame : (centeredFiniteProbabilityMeasure μ law).real {z | z.2 ∈ good} =
      (centeredFiniteProbabilityMeasure μ law).real {z | z.2 ∈ productive} := by
    apply measureReal_congr
    filter_upwards [hpatch] with z hz
    constructor
    · exact fun hh => (Finset.mem_filter.mp hh).1
    · intro hh
      obtain ⟨d, patch, l, hAllowed, hd, hlip, hpositive⟩ := hz hh
      exact Finset.mem_filter.mpr ⟨hh, l, hAllowed, d, patch, hd, hlip, hpositive⟩
  let localLaw : Ω → FiniteProbabilityWeights T := fun h =>
    if he : eligible h then Classical.choose he else FiniteProbabilityWeights.uniform T
  have hlocal (h : Ω) (he : eligible h) : Allowed h (localLaw h) ∧
      ∃ (d : ℕ) (patch : PolynomialPatch X s d), d ≤ D ∧ (patch.kernel.lip : ℝ) ≤ Real.exp p ∧
        Real.exp (-p) ≤ (localLaw h).mean
          (fun t => score h t * patch.value (fun i => (point h t i : ℝ))) := by
    dsimp only [localLaw]
    rw [dite_eq_left he]
    exact Classical.choose_spec he
  have hgood : 0 < (centeredFiniteProbabilityMeasure μ law).real {z | z.2 ∈ good} := by
    rwa [hsame]
  obtain ⟨d, w, hw, Ψ, B, localForm, retained, hd, hpos, hws, hΨ, hB,
      hsub, hmeas, hretained, hnormalized⟩ :=
    hfixed μ law hweight good hgood D p hp hD hX localLaw point score hscore
      (fun h hh => (hlocal h (Finset.mem_filter.mp hh).2).2)
  refine ⟨localLaw, d, w, hw, Ψ, B, localForm, retained, hd, hpos, hws, hΨ, hB,
    hsub.trans (Finset.filter_subset _ _), hmeas, ?_, ?_, hnormalized⟩
  · rwa [hsame] at hretained
  · intro h hh
    exact (hlocal h (Finset.mem_filter.mp (hsub hh)).2).1

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators Classical NNReal

def RelativeReturnedFiberLaw {X : Type*} [Fintype X] [DecidableEq X]
    (keep : X → Prop) [DecidablePred keep] (N : X → ℕ) (cost : ℝ)
    (law : FiniteProbabilityWeights (integerBox N)) : Prop :=
  ∃ (fixed : {i // ¬keep i} → ℤ)
    (hfixed : ∀ i, 0 ≤ fixed i ∧ fixed i < (N i.val : ℤ))
    (q : ℕ), 0 < q ∧
    ∃ (S : ResidueBoxSlice (fun i : {i // keep i} => N i.val) q)
      (hlen : ∀ i, 0 < S.length i),
      (∀ i, Real.exp (-cost) * (N i.val : ℝ) ≤ (S.length i : ℝ)) ∧
      law = S.fiberSliceLaw hlen fixed hfixed

theorem RelativeReturnedFiberLaw.mono {X : Type*} [Fintype X] [DecidableEq X]
    {keep : X → Prop} [DecidablePred keep] {N : X → ℕ} {cost cost' : ℝ}
    {law : FiniteProbabilityWeights (integerBox N)}
    (h : RelativeReturnedFiberLaw keep N cost law) (hcost : cost ≤ cost') :
    RelativeReturnedFiberLaw keep N cost' law := by
  obtain ⟨fixed, hfixed, q, hq, S, hlen, hlength, hlaw⟩ := h
  refine ⟨fixed, hfixed, q, hq, S, hlen, ?_, hlaw⟩
  intro i
  exact (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (neg_le_neg hcost)) (Nat.cast_nonneg _)).trans (hlength i)

theorem exists_centered_joint_returned_fiber_normalization_ae (s : ℕ) :
    ∃ E : ℕ, 2 ≤ E ∧ ∀ {C Ω X : Type*}
      [MeasurableSpace C] [Fintype Ω] [Nonempty Ω]
      [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype X] [DecidableEq X]
      (μ : Measure C) [IsProbabilityMeasure μ]
      (law : C → FiniteProbabilityWeights Ω)
      (_hweight : ∀ x, Measurable (fun c => (law c).weight x))
      (productive : Finset Ω),
      0 < (centeredFiniteProbabilityMeasure μ law).real {z | z.2 ∈ productive} →
      ∀ (N : X → ℕ) (keep : X → Prop) [DecidablePred keep],
      (∀ i, 0 < N i) →
      ∀ (rankBound : ℕ) (p cost : ℝ), 0 ≤ p →
      (rankBound : ℝ) ≤ p → (Fintype.card X : ℝ) ≤ p → cost ≤ p →
      ∀ (f : Ω → (X → ℤ) → ℝ) (target : ℝ),
      (∀ h x, x ∈ integerBox N → f h x ∈ Set.Icc (0 : ℝ) 1) →
      target ∈ Set.Icc (0 : ℝ) 1 →
      (∀ᵐ z ∂centeredFiniteProbabilityMeasure μ law, z.2 ∈ productive →
        ∃ (fixed : {i // ¬keep i} → ℤ),
          (∀ i, 0 ≤ fixed i ∧ fixed i < (N i.val : ℤ)) ∧
          RelativePatchSliceConclusion s (fun i : {i // keep i} => N i.val)
            (fun u => f z.2 (finiteSplitPoint keep u fixed)) target rankBound cost) →
      ∃ (localLaw : Ω → FiniteProbabilityWeights (integerBox N))
        (d : ℕ) (w : Fin d → ℕ) (hw : Monotone w) (Ψ : PatchKernel d)
        (B : PolynomialSlots X d w) (localForm : Ω → PolynomialSlots X d w)
        (retained : Finset Ω),
        d ≤ rankBound ∧ (∀ i, 1 ≤ w i) ∧ (∀ i, w i ≤ s) ∧
        (Ψ.lip : ℝ) ≤ Real.exp ((p + 2) ^ E) ∧
        (∀ i, realPolynomialMass (B.center i) ≤ (p + 2) ^ E) ∧
        retained ⊆ productive ∧
        MeasurableSet {z : C × Ω | z.2 ∈ retained} ∧
        (((centeredFiniteProbabilityMeasure μ law).real {z | z.2 ∈ productive}) /
          ((rankBound + 1) * (s + 1) ^ rankBound : ℕ)) *
            Real.exp (-((p + 2) ^ E)) ≤
          (centeredFiniteProbabilityMeasure μ law).real {z | z.2 ∈ retained} ∧
        (∀ h ∈ retained, RelativeReturnedFiberLaw keep N cost (localLaw h)) ∧
        ∀ z : C × Ω, z.2 ∈ retained →
          Real.exp (-((p + 2) ^ E)) ≤ (localLaw z.2).mean
            (fun t => (f z.2 t.val - target) * (B.shearTransformedSlots hw
              ((localForm z.2).loweringAt (fun i => (t.val i : ℝ)))).patchValue Ψ) := by
  obtain ⟨E, hE, hnormalize⟩ := exists_centered_joint_returned_patch_normalization_ae s
  refine ⟨E, hE, ?_⟩
  intro C Ω X _ _ _ _ _ _ _ μ _ law hweight productive hmass N keep _ hN
    rankBound p cost hp hrank hX hcost f target hf htarget hslice
  let : Nonempty (integerBox N) := by
    refine ⟨⟨fun _ => 0, (mem_integerBox N _).mpr ?_⟩⟩
    intro i
    exact ⟨le_rfl, by exact_mod_cast hN i⟩
  apply hnormalize μ law hweight productive hmass rankBound p hp hrank hX
    (fun _ => RelativeReturnedFiberLaw keep N cost)
    (fun _ t => t.val) (fun h t => f h t.val - target)
  · intro h t
    obtain ⟨hf0, hf1⟩ := hf h t.val t.property
    exact abs_le.mpr ⟨by linarith [htarget.2], by linarith [htarget.1]⟩
  · filter_upwards [hslice] with z hz
    intro hproductive
    obtain ⟨fixed, hfixed, hreturned⟩ := hz hproductive
    obtain ⟨d, Qfull, localLaw, hd, _, hlip, hscore, q, hq, S, hlen, hlength, hlaw⟩ :=
      hreturned.exists_fiber_law_with_slice fixed hfixed (fun i => hN i.val)
    refine ⟨d, Qfull, localLaw, ?_, hd, ?_, ?_⟩
    · exact ⟨fixed, hfixed, q, hq, S, hlen, hlength, hlaw⟩
    · exact hlip.trans (Real.exp_le_exp.mpr hcost)
    · exact (Real.exp_le_exp.mpr (neg_le_neg hcost)).trans hscore

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical NNReal

theorem exists_relative_finite_returned_fiber_normalization (s : ℕ) :
    ∃ E : ℕ, 2 ≤ E ∧ ∀ {Ω X : Type*}
      [Fintype Ω] [Nonempty Ω] [Fintype X] [DecidableEq X]
      (outer : FiniteProbabilityWeights Ω) (productive : Finset Ω),
      0 < outer.mass productive →
      ∀ (N : X → ℕ) (keep : X → Prop) [DecidablePred keep],
      (∀ i, 0 < N i) → ∀ (p : ℝ), 0 ≤ p →
      ∀ (target : ℝ), target ∈ Set.Icc (0 : ℝ) 1 →
      ∀ (rankBound : ℕ) (f : Ω → (X → ℤ) → ℝ),
      (∀ h x, x ∈ integerBox N → f h x ∈ Set.Icc (0 : ℝ) 1) →
      (∀ h ∈ productive, ∃ (fixed : {i // ¬keep i} → ℤ),
        (∀ i, 0 ≤ fixed i ∧ fixed i < (N i.val : ℤ)) ∧
        RelativePatchSliceConclusion s (fun i : {i // keep i} => N i.val)
          (fun u => f h (finiteSplitPoint keep u fixed)) target rankBound p) →
      let q := p + (Fintype.card X : ℝ) + 2
      let D := min rankBound ⌊p⌋₊
      ∃ (localLaw : Ω → FiniteProbabilityWeights (integerBox N))
        (d : ℕ) (w : Fin d → ℕ) (hw : Monotone w) (Ψ : PatchKernel d)
        (B : PolynomialSlots X d w) (localForm : Ω → PolynomialSlots X d w)
        (retained : Finset Ω),
        d ≤ D ∧ d ≤ rankBound ∧ (∀ i, 1 ≤ w i) ∧ (∀ i, w i ≤ s) ∧
        (Ψ.lip : ℝ) ≤ Real.exp ((q + 2) ^ E) ∧
        (∀ i, realPolynomialMass (B.center i) ≤ (q + 2) ^ E) ∧
        retained ⊆ productive ∧
        (outer.mass productive / ((D + 1) * (s + 1) ^ D : ℕ)) *
          Real.exp (-((q + 2) ^ E)) ≤ outer.mass retained ∧
        (∀ h ∈ retained, RelativeReturnedFiberLaw keep N p (localLaw h)) ∧
        ∀ h ∈ retained, Real.exp (-((q + 2) ^ E)) ≤ (localLaw h).mean
          (fun t => (f h t.val - target) * (B.shearTransformedSlots hw
            ((localForm h).loweringAt (fun i => (t.val i : ℝ)))).patchValue Ψ) := by
  obtain ⟨E, hE, hnormalize⟩ := exists_varying_rank_fixed_patch_function s
  refine ⟨E, hE, ?_⟩
  intro Ω X _ _ _ _ outer productive hmass N keep _ hN p hp target ht
    rankBound f hf hreturn q D
  have hdata (h : Ω) (hh : h ∈ productive) :
      ∃ (d : ℕ) (Q : PolynomialPatch X s d)
        (law : FiniteProbabilityWeights (integerBox N)),
        d ≤ D ∧ (Q.kernel.lip : ℝ) ≤ Real.exp p ∧
        Real.exp (-p) ≤ law.mean
          (fun x => (f h x.val - target) * Q.value (fun i => (x.val i : ℝ))) ∧
        RelativeReturnedFiberLaw keep N p law := by
    obtain ⟨fixed, hfixed, hslice⟩ := hreturn h hh
    obtain ⟨d, Q, law, hd, _, hlip, hscore, r, hr, S, hlen, hlength, hlaw⟩ :=
      hslice.tighten_rank.exists_fiber_law_with_slice fixed hfixed (fun i => hN i.val)
    exact ⟨d, Q, law, hd, hlip, hscore, fixed, hfixed, r, hr, S, hlen, hlength, hlaw⟩
  have hne : productive.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
    intro he
    simp only [he, FiniteProbabilityWeights.mass, Finset.sum_empty] at hmass
    linarith)
  obtain ⟨h₀, hh₀⟩ := hne
  obtain ⟨ddefault, Qdefault, lawdefault, hddefault, hlipdefault, _, _⟩ := hdata h₀ hh₀
  have hall (h : Ω) : ∃ (d : ℕ) (Q : PolynomialPatch X s d)
      (law : FiniteProbabilityWeights (integerBox N)),
      d ≤ D ∧ (Q.kernel.lip : ℝ) ≤ Real.exp p ∧
      (h ∈ productive → Real.exp (-p) ≤ law.mean
        (fun x => (f h x.val - target) * Q.value (fun i => (x.val i : ℝ)))) ∧
      (h ∈ productive → RelativeReturnedFiberLaw keep N p law) := by
    by_cases hh : h ∈ productive
    · obtain ⟨d, Q, law, hd, hlip, hscore, hslice⟩ := hdata h hh
      exact ⟨d, Q, law, hd, hlip, fun _ => hscore, fun _ => hslice⟩
    · exact ⟨ddefault, Qdefault, lawdefault, hddefault, hlipdefault,
        fun hmem => (hh hmem).elim, fun hmem => (hh hmem).elim⟩
  choose d patch localLaw hd hlip hpositive hslice using hall
  have hpq : p ≤ q := by dsimp only [q]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card X)]
  have hq : 0 ≤ q := hp.trans hpq
  have hD : (D : ℝ) ≤ q :=
    (Nat.cast_le.mpr (Nat.min_le_right rankBound ⌊p⌋₊)).trans ((Nat.floor_le hp).trans hpq)
  have hX : (Fintype.card X : ℝ) ≤ q := by dsimp only [q]; linarith
  let point := fun (_ : Ω) (x : integerBox N) => x.val
  let score := fun h (x : integerBox N) => f h x.val - target
  have hscore (h) (x : integerBox N) : |score h x| ≤ 1 := by
    dsimp only [score]
    obtain ⟨hf0, hf1⟩ := hf h x.val x.property
    exact abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨d', w, hw, Ψ, B, localForm, retained, hd', hpos, hws, hΨ, hB,
      hsub, hmass', hlocal⟩ :=
    hnormalize outer productive d patch D q hd hmass hq hD hX
      (fun h => (hlip h).trans (Real.exp_le_exp.mpr hpq)) localLaw point score hscore
      (fun h hh => (Real.exp_le_exp.mpr (neg_le_neg hpq)).trans (hpositive h hh))
  exact ⟨localLaw, d', w, hw, Ψ, B, localForm, retained, hd',
    hd'.trans (Nat.min_le_left _ _), hpos, hws, hΨ, hB, hsub, hmass',
    fun h hh => hslice h (hsub hh), hlocal⟩

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel MeasureTheory
open scoped BigOperators Classical NNReal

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
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    (A : AllocatedExternalCandidateSamplerFamily B U b S hb o hR hσ N poly hm τ ξ stride cells)

namespace AllocatedExternalCandidateSamplerFamily

variable [MeasurableSpace A.Path] [MeasurableSingletonClass A.Path]

theorem exists_normalized_retained_center_of_event
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    [IsProbabilityMeasure μ]
    {V Y T : Type*} [Fintype T] {d : ℕ} {w : Fin d → ℕ}
    (hw : Monotone w) (Ψ : PatchKernel d) (Bslots : PolynomialSlots V d w)
    (localForm : A.Path → PolynomialSlots Y d w)
    (localLaw : A.Path → FiniteProbabilityWeights T)
    (point : A.Path → T → Y → ℤ) (score : A.Path → T → ℝ)
    (retained : Finset A.Path)
    (Allowed : A.Path → FiniteProbabilityWeights T → Prop)
    (hAllowed : ∀ z ∈ retained, Allowed z (localLaw z))
    {scoreThreshold : ℝ}
    (hscore : ∀ z : CoefficientTorus (K := LayerSamplerVariables G I n B) U × A.Path,
      z.2 ∈ retained → scoreThreshold ≤ (localLaw z.2).mean
        (fun t => score z.2 t * (Bslots.shearTransformedSlots hw
          ((localForm z.2).loweringAt (fun i => (point z.2 t i : ℝ)))).patchValue Ψ))
    (event : Set (CoefficientTorus (K := LayerSamplerVariables G I n B) U × A.Path))
    (hevent : MeasurableSet event)
    (hretained : ∀ z ∈ event, z.2 ∈ retained)
    (Recovery : CoefficientTorus (K := LayerSamplerVariables G I n B) U × A.Path → Prop)
    (hRecovery : ∀ᵐ z ∂centeredFiniteProbabilityMeasure μ A.law, Recovery z)
    {massThreshold : ℝ} (hmassPos : 0 < massThreshold)
    (hmass : massThreshold ≤ (centeredFiniteProbabilityMeasure μ A.law).real event) :
    ∃ (center : CoefficientTorus (K := LayerSamplerVariables G I n B) U)
      (selected : Finset A.Path),
      selected ⊆ retained ∧ massThreshold / 2 < (A center).law.mass selected ∧
      ∀ z ∈ selected, (center, z) ∈ event ∧ 0 < (A center).law.weight z ∧
        Recovery (center, z) ∧ Allowed z (localLaw z) ∧
        scoreThreshold ≤ (localLaw z).mean
          (fun t => score z t * (Bslots.shearTransformedSlots hw
            ((localForm z).loweringAt (fun i => (point z t i : ℝ)))).patchValue Ψ) := by
  obtain ⟨center, selected, hmass', hselected⟩ :=
    exists_center_finite_good_event μ A.law A.weight_measurable event hevent
      Recovery hRecovery hmassPos hmass
  have hsub : selected ⊆ retained := fun z hz =>
    hretained (center, z) (hselected z hz).1
  refine ⟨center, selected, hsub, hmass', ?_⟩
  intro z hz
  obtain ⟨hevent', hpos, hrec⟩ := hselected z hz
  exact ⟨hevent', hpos, hrec, hAllowed z (hsub hz), hscore (center, z) (hsub hz)⟩

theorem exists_normalized_retained_center
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    [IsProbabilityMeasure μ]
    {V Y T : Type*} [Fintype T] {d : ℕ} {w : Fin d → ℕ}
    (hw : Monotone w) (Ψ : PatchKernel d) (Bslots : PolynomialSlots V d w)
    (localForm : A.Path → PolynomialSlots Y d w)
    (localLaw : A.Path → FiniteProbabilityWeights T)
    (point : A.Path → T → Y → ℤ) (score : A.Path → T → ℝ)
    (retained : Finset A.Path)
    (Allowed : A.Path → FiniteProbabilityWeights T → Prop)
    (hAllowed : ∀ z ∈ retained, Allowed z (localLaw z))
    {scoreThreshold : ℝ}
    (hscore : ∀ z : CoefficientTorus (K := LayerSamplerVariables G I n B) U × A.Path,
      z.2 ∈ retained → scoreThreshold ≤ (localLaw z.2).mean
        (fun t => score z.2 t * (Bslots.shearTransformedSlots hw
          ((localForm z.2).loweringAt (fun i => (point z.2 t i : ℝ)))).patchValue Ψ))
    (Recovery : CoefficientTorus (K := LayerSamplerVariables G I n B) U × A.Path → Prop)
    (hRecovery : ∀ᵐ z ∂centeredFiniteProbabilityMeasure μ A.law, Recovery z)
    {massThreshold : ℝ} (hmassPos : 0 < massThreshold)
    (hmass : massThreshold ≤
      (centeredFiniteProbabilityMeasure μ A.law).real {z | z.2 ∈ retained}) :
    ∃ (center : CoefficientTorus (K := LayerSamplerVariables G I n B) U)
      (selected : Finset A.Path),
      selected ⊆ retained ∧ massThreshold / 2 < (A center).law.mass selected ∧
      ∀ z ∈ selected, 0 < (A center).law.weight z ∧ Recovery (center, z) ∧
        Allowed z (localLaw z) ∧ scoreThreshold ≤ (localLaw z).mean
          (fun t => score z t * (Bslots.shearTransformedSlots hw
            ((localForm z).loweringAt (fun i => (point z t i : ℝ)))).patchValue Ψ) := by
  obtain ⟨center, selected, hsub, hmass', hselected⟩ :=
    A.exists_normalized_retained_center_of_event μ hw Ψ Bslots localForm localLaw point score
      retained Allowed hAllowed hscore {z | z.2 ∈ retained}
      ((Finset.measurableSet retained).preimage measurable_snd) (fun _ hz => hz)
      Recovery hRecovery hmassPos hmass
  exact ⟨center, selected, hsub, hmass', fun z hz => (hselected z hz).2⟩

end AllocatedExternalCandidateSamplerFamily

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

theorem preparedFinalScalarBudget_ready_requirements
    (m degree D Dmod cardVars : ℕ)
    {t childCost preparationP crtBudget qcap qnative cost : ℝ}
    (ht : 1 ≤ t) (hchild : childCost ≤ t)
    (hRank : (degree : ℝ) * D ≤ t) (hDmod : (Dmod : ℝ) ≤ t)
    (hCRTzero : 0 ≤ crtBudget) (hCRT : crtBudget ≤ t)
    (hPrepzero : 0 ≤ preparationP) (hPrep : preparationP ≤ t)
    (hNorm : (((childCost + (cardVars : ℝ) + 2) + 2) ^
      (exists_relative_finite_returned_fiber_normalization.{0,0} degree).choose) ≤ t)
    (hcap : qcap ≤ t) (hnative : qnative ≤ t) (hcost : cost ≤ t) :
    let budget := preparedFinalScalarBudget m degree t
    1 ≤ budget ∧
      childCost + (degree : ℝ) * D ≤ budget ∧
      (Dmod : ℝ) ≤ budget ∧
      2048 * crtBudget ^ 3 +
        (preparationP + 2) ^ (preparedIntegralBasisExponent m + 1) ≤ budget ∧
      2 * (((childCost + (cardVars : ℝ) + 2) + 2) ^
        (exists_relative_finite_returned_fiber_normalization.{0,0} degree).choose) + 1 ≤ budget ∧
      qcap ≤ budget ∧ qnative ≤ budget ∧ cost ≤ budget := by
  intro budget
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hcube : 0 ≤ 2048 * t ^ 3 := mul_nonneg (by norm_num) (pow_nonneg ht0 _)
  have hpower : 0 ≤ (t + 2) ^ (preparedIntegralBasisExponent m + 1) :=
    pow_nonneg (by linarith only [ht0]) _
  have hdegree : 0 ≤ (degree : ℝ) * t := mul_nonneg (Nat.cast_nonneg _) ht0
  have htwo : 2 * t + 1 ≤ budget := by
    dsimp only [budget, preparedFinalScalarBudget]
    linarith only [hcube, hpower, hdegree]
  have htBudget : t ≤ budget := (by linarith only [ht0] : t ≤ 2 * t + 1).trans htwo
  have hmatrixBase : 2048 * t ^ 3 +
      (t + 2) ^ (preparedIntegralBasisExponent m + 1) ≤ budget := by
    dsimp only [budget, preparedFinalScalarBudget]
    linarith only [ht0, hdegree]
  have hmatrix : 2048 * crtBudget ^ 3 +
      (preparationP + 2) ^ (preparedIntegralBasisExponent m + 1) ≤ budget := by
    apply le_trans _ hmatrixBase
    exact add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hCRTzero hCRT 3) (by norm_num))
      (pow_le_pow_left₀ (by linarith only [hPrepzero])
        (by linarith only [hPrep] : preparationP + 2 ≤ t + 2)
        (preparedIntegralBasisExponent m + 1))
  refine ⟨ht.trans htBudget, ?_, hDmod.trans htBudget, hmatrix, ?_,
    hcap.trans htBudget, hnative.trans htBudget, hcost.trans htBudget⟩
  · exact (by linarith only [hchild, hRank] : childCost + (degree : ℝ) * D ≤
      2 * t + 1).trans htwo
  · exact (by linarith only [hNorm] :
      2 * (((childCost + (cardVars : ℝ) + 2) + 2) ^
        (exists_relative_finite_returned_fiber_normalization.{0,0} degree).choose) + 1 ≤
          2 * t + 1).trans htwo

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

noncomputable def preparedRelativeFinalEnvelope
    (degree basePower inputPower preparationPower requiredPower : ℕ)
    (discount p : ℝ) : ℝ :=
  2 + (p + 2) ^ preparationPower + (p + 2) ^ requiredPower +
    ((p + 2) ^ basePower + 2) ^ inputPower + (⌈discount⁻¹⌉₊ : ℝ) +
      (p + 2) ^ basePower + degree * p

theorem preparedRelativeFinalEnvelope_bounds
    (degree basePower inputPower preparationPower requiredPower : ℕ)
    (discount : ℝ) {p K : ℝ} (hp : 0 ≤ p)
    (hK : K ≤ ((p + 2) ^ basePower + 2) ^ inputPower) :
    let t := preparedRelativeFinalEnvelope degree basePower inputPower
      preparationPower requiredPower discount p
    1 ≤ t ∧
      max ((p + 2) ^ preparationPower) ((p + 2) ^ requiredPower + 1) ≤ t ∧
      K ≤ t ∧ discount⁻¹ ≤ t ∧ (p + 2) ^ basePower ≤ t ∧
      (degree : ℝ) * p ≤ t ∧ max 1 (max discount⁻¹ K) ≤ t := by
  intro t
  have hb : 0 ≤ p + 2 := by linarith only [hp]
  have hprep := pow_nonneg hb preparationPower
  have hreq := pow_nonneg hb requiredPower
  have hbase := pow_nonneg hb basePower
  have hinput := pow_nonneg (add_nonneg hbase (by norm_num : (0 : ℝ) ≤ 2)) inputPower
  have hceil := Nat.cast_nonneg (α := ℝ) ⌈discount⁻¹⌉₊
  have hdegree := mul_nonneg (Nat.cast_nonneg (α := ℝ) degree) hp
  have hinv : discount⁻¹ ≤ (⌈discount⁻¹⌉₊ : ℝ) := Nat.le_ceil _
  have ht : 1 ≤ t := by
    dsimp only [t, preparedRelativeFinalEnvelope]
    linarith only [hprep, hreq, hbase, hinput, hceil, hdegree]
  have hlate : max ((p + 2) ^ preparationPower) ((p + 2) ^ requiredPower + 1) ≤ t := by
    apply max_le <;> dsimp only [t, preparedRelativeFinalEnvelope] <;>
      linarith only [hprep, hreq, hbase, hinput, hceil, hdegree]
  have hKt : K ≤ t := by
    dsimp only [t, preparedRelativeFinalEnvelope]
    linarith only [hK, hprep, hreq, hbase, hceil, hdegree]
  have hit : discount⁻¹ ≤ t := by
    dsimp only [t, preparedRelativeFinalEnvelope]
    linarith only [hinv, hprep, hreq, hbase, hinput, hdegree]
  have hbt : (p + 2) ^ basePower ≤ t := by
    dsimp only [t, preparedRelativeFinalEnvelope]
    linarith only [hprep, hreq, hinput, hceil, hdegree]
  have hdt : (degree : ℝ) * p ≤ t := by
    dsimp only [t, preparedRelativeFinalEnvelope]
    linarith only [hprep, hreq, hbase, hinput, hceil]
  exact ⟨ht, hlate, hKt, hit, hbt, hdt, max_le ht (max_le hit hKt)⟩

theorem preparedRelativeFinalEnvelope_ready_requirements
    (m degree D Dmod cardVars basePower inputPower preparationPower requiredPower : ℕ)
    (discount : ℝ) {p K childCost preparationP qcap qnative cost : ℝ}
    (hp : 0 ≤ p) (hK : K ≤ ((p + 2) ^ basePower + 2) ^ inputPower)
    (hD : (D : ℝ) ≤ p) (hDmod : (Dmod : ℝ) ≤ K)
    (hchild : childCost ≤ (p + 2) ^ basePower)
    (hPrepzero : 0 ≤ preparationP)
    (hPrep : preparationP ≤ max ((p + 2) ^ basePower)
      (max ((p + 2) ^ preparationPower) ((p + 2) ^ requiredPower + 1)))
    (hNorm : (((childCost + (cardVars : ℝ) + 2) + 2) ^
      (exists_relative_finite_returned_fiber_normalization.{0,0} degree).choose) ≤
        (p + 2) ^ basePower)
    (hcap : qcap ≤ K) (hnative : qnative ≤ K) (hcost : cost ≤ K) :
    let t := preparedRelativeFinalEnvelope degree basePower inputPower
      preparationPower requiredPower discount p
    let crtBudget := max 1 (max discount⁻¹ K)
    let budget := preparedFinalScalarBudget m degree t
    1 ≤ budget ∧
      childCost + (degree : ℝ) * D ≤ budget ∧
      (Dmod : ℝ) ≤ budget ∧
      2048 * crtBudget ^ 3 +
        (preparationP + 2) ^ (preparedIntegralBasisExponent m + 1) ≤ budget ∧
      2 * (((childCost + (cardVars : ℝ) + 2) + 2) ^
        (exists_relative_finite_returned_fiber_normalization.{0,0} degree).choose) + 1 ≤ budget ∧
      qcap ≤ budget ∧ qnative ≤ budget ∧ cost ≤ budget := by
  intro t crtBudget budget
  obtain ⟨ht, hLateT, hKT, _, hBT, hDegreeT, hCRTT⟩ :=
    preparedRelativeFinalEnvelope_bounds degree basePower inputPower
      preparationPower requiredPower discount hp hK
  have hCRTzero : 0 ≤ crtBudget := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  exact preparedFinalScalarBudget_ready_requirements m degree D Dmod cardVars
    ht (hchild.trans hBT)
    ((mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg degree)).trans hDegreeT)
    (hDmod.trans hKT) hCRTzero hCRTT hPrepzero
    (hPrep.trans (max_le hBT hLateT)) (hNorm.trans hBT)
    (hcap.trans hKT) (hnative.trans hKT) (hcost.trans hKT)

theorem exists_preparedRelativeFinalExtraction_power
    (m degree basePower inputPower preparationPower requiredPower : ℕ)
    (discount : ℝ) :
    ∃ passagePower : ℕ, 2 ≤ passagePower ∧ ∀ p : ℝ, 0 ≤ p →
      let t := preparedRelativeFinalEnvelope degree basePower inputPower
        preparationPower requiredPower discount p
      spatialPatchExtractionCost (recoveredKernelScalarBudget
        (preparedFinalScalarBudget m degree t)) ≤ (p + 2) ^ passagePower := by
  let X : Polynomial ℕ := Polynomial.X
  let t : Polynomial ℕ := 2 + (X + 2) ^ preparationPower + (X + 2) ^ requiredPower +
    ((X + 2) ^ basePower + 2) ^ inputPower + Polynomial.C ⌈discount⁻¹⌉₊ +
      (X + 2) ^ basePower + Polynomial.C degree * X
  let B : Polynomial ℕ := 2048 * t ^ 3 +
    (t + 2) ^ (preparedIntegralBasisExponent m + 1) + 2 * t + 1 + Polynomial.C degree * t
  obtain ⟨C, hC, hbound⟩ :=
    exists_natPolynomial_fixed_power_budget (20 * (8 * (B + 1) ^ 2 + 1) ^ 2)
  refine ⟨C, hC, ?_⟩
  intro p hp
  simpa [B, t, X, preparedRelativeFinalEnvelope, preparedFinalScalarBudget,
    recoveredKernelScalarBudget, spatialPatchExtractionCost, Polynomial.eval₂_pow] using hbound p hp

theorem preparedRelativeFinalExtraction_side_floor
    {X : Type*} (N : X → ℕ) {p extraction : ℝ} {C passagePower : ℕ}
    (hp : 0 ≤ p) (hC : C ≤ passagePower)
    (hextraction : extraction ≤ (p + 2) ^ C)
    (hN : ∀ i, Real.exp ((p + 2) ^ passagePower) ≤ (N i : ℝ)) :
    extraction ≤ (p + 2) ^ passagePower ∧
      ∀ i, Real.exp extraction ≤ (N i : ℝ) := by
  have h := hextraction.trans (pow_le_pow_right₀ (by linarith only [hp]) hC)
  exact ⟨h, fun i => (Real.exp_le_exp.mpr h).trans (hN i)⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AllocatedExternalCandidateAllKeptSliceLaw
noncomputable section
namespace OAI

section

namespace Erdos3.ResidueBoxSlice

open scoped BigOperators Classical

variable {I : Type*} {N : I → ℕ} {q : ℕ}

def keepTrueSlice (S : ResidueBoxSlice N q) :
    ResidueBoxSlice (fun i : {_i : I // True} => N i.val) q :=
  S.comap Subtype.val

def keepTrueParameterEquiv (S : ResidueBoxSlice N q) :
    (∀ i, Fin (S.length i)) ≃ (∀ i, Fin (S.keepTrueSlice.length i)) where
  toFun u i := u i.val
  invFun u i := u ⟨i, trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype I] [DecidableEq I]

theorem keepTrueSlice_fiberSliceLaw_mean (S : ResidueBoxSlice N q)
    (hlen : ∀ i, 0 < S.length i) (fixed : {_i : I // ¬True} → ℤ)
    (hfixed : ∀ i, 0 ≤ fixed i ∧ fixed i < (N i.val : ℤ))
    (f : integerBox N → ℝ) :
    (S.fullSliceLaw hlen).mean f =
      (S.keepTrueSlice.fiberSliceLaw (fun i => hlen i.val) fixed hfixed).mean f := by
  refine (S.fullSliceLaw_mean hlen f).trans
    (Eq.trans ?_ (S.keepTrueSlice.fiberSliceLaw_mean
      (fun i => hlen i.val) fixed hfixed f).symm)
  apply Fintype.expect_equiv S.keepTrueParameterEquiv
  intro u
  rfl

theorem keepTrueSlice_fiberSliceLaw (S : ResidueBoxSlice N q)
    (hlen : ∀ i, 0 < S.length i) (fixed : {_i : I // ¬True} → ℤ)
    (hfixed : ∀ i, 0 ≤ fixed i ∧ fixed i < (N i.val : ℤ)) :
    S.fullSliceLaw hlen =
      S.keepTrueSlice.fiberSliceLaw (fun i => hlen i.val) fixed hfixed := by
  have ext_weight {p p' : FiniteProbabilityWeights (integerBox N)}
      (h : p.weight = p'.weight) : p = p' := by
    cases p
    cases p'
    cases h
    rfl
  apply ext_weight
  funext x
  have hm := S.keepTrueSlice_fiberSliceLaw_mean hlen fixed hfixed
    (fun y => if y = x then 1 else 0)
  simpa [FiniteProbabilityWeights.mean] using hm

theorem fullSliceLaw_returnedFiberLaw (S : ResidueBoxSlice N q)
    (hq : 0 < q) (hlen : ∀ i, 0 < S.length i) {cost : ℝ}
    (hlength : ∀ i, Real.exp (-cost) * (N i : ℝ) ≤ (S.length i : ℝ)) :
    RelativeReturnedFiberLaw (fun _ : I => True) N cost (S.fullSliceLaw hlen) := by
  let fixed : {_i : I // ¬True} → ℤ := fun i => False.elim (i.property trivial)
  have hfixed : ∀ i, 0 ≤ fixed i ∧ fixed i < (N i.val : ℤ) :=
    fun i => False.elim (i.property trivial)
  exact ⟨fixed, hfixed, q, hq, S.keepTrueSlice, (fun i => hlen i.val),
    (fun i => hlength i.val), S.keepTrueSlice_fiberSliceLaw hlen fixed hfixed⟩

end Erdos3.ResidueBoxSlice

end

section

namespace Erdos3.ResidueBoxSlice

open scoped BigOperators Classical

variable {I : Type*} [Fintype I] [DecidableEq I]
    {keep : I → Prop} [dkeep : DecidablePred keep] {N : I → ℕ} {q : ℕ}

theorem exists_fullSliceLaw_of_keep_eq_true
    (S : ResidueBoxSlice (fun i : {i // keep i} => N i.val) q)
    (hkeep : keep = (fun _ => True)) (hlen : ∀ i, 0 < S.length i)
    (fixed : {i // ¬keep i} → ℤ)
    (hfixed : ∀ i, 0 ≤ fixed i ∧ fixed i < (N i.val : ℤ))
    {cost : ℝ}
    (hlength : ∀ i, Real.exp (-cost) * (N i.val : ℝ) ≤ (S.length i : ℝ)) :
    ∃ (T : ResidueBoxSlice N q) (hT : ∀ i, 0 < T.length i),
      (∀ i, Real.exp (-cost) * (N i : ℝ) ≤ (T.length i : ℝ)) ∧
      S.fiberSliceLaw hlen fixed hfixed = T.fullSliceLaw hT := by
  subst keep
  have hd : dkeep = (fun _ => instDecidableTrue) := Subsingleton.elim _ _
  cases hd
  let T : ResidueBoxSlice N q := S.comap (fun i => ⟨i, trivial⟩)
  have hT : T.keepTrueSlice = S := rfl
  refine ⟨T, (fun i => hlen ⟨i, trivial⟩), (fun i => hlength ⟨i, trivial⟩), ?_⟩
  have h := T.keepTrueSlice_fiberSliceLaw (fun i => hlen ⟨i, trivial⟩) fixed hfixed
  simpa only [hT] using h.symm

end Erdos3.ResidueBoxSlice

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
    {I E J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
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
    {L M : Type} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {r d t : ℕ}
    {D : RationalFilteredNilmanifold L r d} {Fmark : NilpotentLieFiltration M t}
    {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}
    {cost massThreshold scoreThreshold : ℝ}
    {P : AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold}
    {outputCost outputMass outputScore : ℝ}

namespace AllocatedExternalCandidateProblem.Conclusion

theorem exists_fullSliceLaw (out : P.Conclusion outputCost outputMass outputScore)
    (hkeep : ∀ z : P.productive, (P.chart z).keep = (fun _ => True))
    (z : out.retained) :
    ∃ (T : ResidueBoxSlice A.sides (out.step z)) (hlen : ∀ i, 0 < T.length i),
      (∀ i, Real.exp (-outputCost) * (A.sides i : ℝ) ≤ (T.length i : ℝ)) ∧
      out.siteLaw z = T.fullSliceLaw hlen := by
  classical
  obtain ⟨T, hlen, hlength, hlaw⟩ :=
    (out.slice z).exists_fullSliceLaw_of_keep_eq_true
      (hkeep ⟨z.val, out.subset z.property⟩)
      ((out.slice z).length_pos_of_dense (out.dense z))
      (P.chart ⟨z.val, out.subset z.property⟩).fixed
      (P.chart ⟨z.val, out.subset z.property⟩).fixed_in_box
      ((out.slice z).length_lower_of_dense (out.step_pos z) (out.dense z))
  exact ⟨T, hlen, hlength, (out.siteLaw_eq_fiberSliceLaw z).trans hlaw⟩

end AllocatedExternalCandidateProblem.Conclusion
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.AllocatedExternalCandidateNormalizedKernelRestoration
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
    {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d t : ℕ} {D : RationalFilteredNilmanifold L s d}
    {Fmark : NilpotentLieFiltration M t} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

namespace AllocatedExternalCandidateProblem
variable {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold)

theorem conclusion_of_kernel_projection
    (tests : (X → ℤ) → D.Niltest (fullTaggedVariableWeight (X := X) J))
    (htests : ∀ x, (tests x).UnitIntervalValued)
    (hobs : ∀ x, (tests x).observable = observable x)
    (K : Submodule ℚ L) (hK : K ≤ D.filtration.layer s)
    (hkernel : K ≤ LinearMap.ker φ.toLinearMap)
    (retained : Finset A.Path) (hsub : retained ⊆ P.productive)
    {newMass newScore : ℝ} (hmass : newMass ≤ A.law.mass retained)
    (hscore : ∀ z : retained, newScore ≤
      (P.candidate ⟨z.val,hsub z.property⟩).score
        (fun x => ((tests x).kernelProjection K hK).observable) weight)
    {outputCost outputMass outputScore Bweight : ℝ}
    (out : (P.restrictObservable (fun x => ((tests x).kernelProjection K hK).observable)
      retained hsub hmass hscore).Conclusion outputCost outputMass outputScore)
    (hOutMass : 0 < outputMass) (hOutScore : 0 < outputScore) (hB : 0 < Bweight)
    (hweight : ∀ x, ‖weight x‖ ≤ Bweight)
    (hσone : ∀ j, σ j ≤ 1) (Cgeo : Fin m → ℝ) (hCgeo : ∀ j, 0 ≤ Cgeo j)
    (hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm x‖ ≤ Cgeo j * ‖x‖)
    (hsmall : ∀ j, Cgeo j * (((Fintype.card (I j) : ℝ)+1)*R j) ≤ 1/8)
    (hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val+1) (poly j)) :
    Nonempty (P.Conclusion outputCost (outputScore/(2*Bweight)*outputMass) (outputScore/2)) := by
  let projected := P.restrictObservable (fun x => ((tests x).kernelProjection K hK).observable)
    retained hsub hmass hscore
  have hpos : 0 < A.law.mass out.retained := hOutMass.trans_le out.mass
  have hne : out.retained.Nonempty := by
    apply Finset.nonempty_of_ne_empty
    intro he
    simp [he, FiniteProbabilityWeights.mass] at hpos
  obtain ⟨a₀,ha₀⟩ := hne
  let localLaw (a : A.Path) : FiniteProbabilityWeights A.Site :=
    if ha : a ∈ out.retained then out.siteLaw ⟨a,ha⟩ else out.siteLaw ⟨a₀,ha₀⟩
  have hlaw (a : A.Path) (ha : a ∈ out.retained) :
      localLaw a = out.siteLaw ⟨a,ha⟩ := by
    simp only [localLaw, dite_eq_left ha]
  have hprojected (a : A.Path) (ha : a ∈ out.retained) :
      outputScore ≤ ((localLaw a).complexMean (fun site =>
        weight (A.physical a site) *
        (((tests (A.physical a site)).kernelProjection K hK).withOrbit out.ambient).eval
          (projected.physicalIntegerPoint (A.physical a site)))).re := by
    rw [hlaw a ha]
    exact out.siteLaw_score hσone Cgeo hCgeo hchart hsmall hpoly ⟨a,ha⟩
  obtain ⟨ambient,hmark,zshift,_hshift,_hcoord,_hshiftmark,_hobs,kept,hkept,_hkeptpos,hmassKept,hrestored⟩ :=
    RationalFilteredNilmanifold.Niltest.exists_external_kernelProjection_prescribed_marked_orbit
      tests htests Fmark φ K hK hkernel out.ambient marked out.marked
      A.law out.retained hpos localLaw A.physical
      (fun a site => projected.physicalIntegerPoint (A.physical a site))
      (fun a site => weight (A.physical a site)) hB hOutScore
      (fun a _ site => hweight (A.physical a site)) hprojected
  refine ⟨{
    ambient := ambient
    marked := hmark
    retained := kept
    subset := fun a ha => hsub (out.subset (hkept ha))
    mass := (mul_le_mul_of_nonneg_left out.mass (by positivity)).trans hmassKept
    step := fun a => out.step ⟨a.val,hkept a.property⟩
    step_pos := fun a => out.step_pos ⟨a.val,hkept a.property⟩
    slice := fun a => out.slice ⟨a.val,hkept a.property⟩
    dense := fun a => out.dense ⟨a.val,hkept a.property⟩
    inside := fun a => out.inside ⟨a.val,hkept a.property⟩
    score := ?_ }⟩
  intro a
  let old : out.retained := ⟨a.val,hkept a.property⟩
  have hs := hrestored a.val a.property
  rw [hlaw a.val old.property] at hs
  have he : ((out.siteLaw old).complexMean (fun site =>
      weight (A.physical a.val site) * ((tests (A.physical a.val site)).withOrbit ambient).eval
        (projected.physicalIntegerPoint (A.physical a.val site)))).re =
      P.ambientScore ambient ⟨a.val,hsub (out.subset old.property)⟩
        (out.slice old).integerPoints := by
    change ((out.siteLaw old).complexMean (fun site => weight (A.physical a.val site) *
      (tests (A.physical a.val site)).observable (P.ambientPhysicalValue ambient (A.physical a.val site)))).re = _
    simp_rw [hobs]
    rw [P.ambientScore_eq_physical hσone Cgeo hCgeo hchart hsmall hpoly ambient
      ⟨a.val,hsub (out.subset old.property)⟩ _ (out.inside old)]
    exact congrArg Complex.re (out.siteLaw_complexMean_physical old (fun x =>
      weight x * observable x (P.ambientPhysicalValue ambient x)))
  exact hs.trans_eq he

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

private theorem exp_neg_add_two_le_half (p : ℝ) :
    Real.exp (-(p+2)) ≤ Real.exp (-p)/2 := by
  have hlog : Real.log (2 : ℝ) ≤ 2 :=
    (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans (by norm_num)
  calc
    _ ≤ Real.exp (-p-Real.log 2) := Real.exp_le_exp.mpr (by linarith only [hlog])
    _ = _ := by rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

theorem kernel_restoration_exp_budget {p : ℝ} (hp : 0 ≤ p) :
    p ≤ 3*p+2 ∧
    Real.exp (-(3*p+2)) ≤ Real.exp (-p)/(2*Real.exp p)*Real.exp (-p) ∧
    Real.exp (-(3*p+2)) ≤ Real.exp (-p)/2 := by
  have hmass : Real.exp (-p)/(2*Real.exp p)*Real.exp (-p) = Real.exp (-(3*p))/2 := by
    rw [mul_comm (2 : ℝ) (Real.exp p), div_mul_eq_div_div, ← Real.exp_sub,
      div_mul_eq_mul_div, ← Real.exp_add]
    congr 2
    ring
  refine ⟨by linarith only [hp], ?_, ?_⟩
  · rw [hmass]
    exact exp_neg_add_two_le_half (3*p)
  · exact (Real.exp_le_exp.mpr (by linarith only [hp] : -(3*p+2) ≤ -(p+2))).trans
      (exp_neg_add_two_le_half p)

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
    {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d t : ℕ} {D : RationalFilteredNilmanifold L s d}
    {Fmark : NilpotentLieFiltration M t} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

namespace AllocatedExternalCandidateProblem
variable {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold)

theorem conclusion_of_kernel_projection_normalized
    (tests : (X → ℤ) → D.Niltest (fullTaggedVariableWeight (X := X) J))
    (htests : ∀ x, (tests x).UnitIntervalValued)
    (hobs : ∀ x, (tests x).observable = observable x)
    (K : Submodule ℚ L) (hK : K ≤ D.filtration.layer s)
    (hkernel : K ≤ LinearMap.ker φ.toLinearMap)
    (retained : Finset A.Path) (hsub : retained ⊆ P.productive)
    {newMass newScore : ℝ} (hmass : newMass ≤ A.law.mass retained)
    (hscore : ∀ z : retained, newScore ≤
      (P.candidate ⟨z.val,hsub z.property⟩).score
        (fun x => ((tests x).kernelProjection K hK).observable) weight)
    {p : ℝ} (hp : 0 ≤ p)
    (out : (P.restrictObservable (fun x => ((tests x).kernelProjection K hK).observable)
      retained hsub hmass hscore).Conclusion p (Real.exp (-p)) (Real.exp (-p)))
    (hweight : ∀ x, ‖weight x‖ ≤ Real.exp p)
    (hσone : ∀ j, σ j ≤ 1) (Cgeo : Fin m → ℝ) (hCgeo : ∀ j, 0 ≤ Cgeo j)
    (hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm x‖ ≤ Cgeo j * ‖x‖)
    (hsmall : ∀ j, Cgeo j * (((Fintype.card (I j) : ℝ)+1)*R j) ≤ 1/8)
    (hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val+1) (poly j)) :
    Nonempty (P.Conclusion (3*p+2) (Real.exp (-(3*p+2))) (Real.exp (-(3*p+2)))) := by
  obtain ⟨restored⟩ := P.conclusion_of_kernel_projection tests htests hobs K hK hkernel
    retained hsub hmass hscore out (Real.exp_pos _) (Real.exp_pos _) (Real.exp_pos p)
    hweight hσone Cgeo hCgeo hchart hsmall hpoly
  obtain ⟨hcost, hmass', hscore'⟩ := kernel_restoration_exp_budget hp
  exact ⟨restored.mono hcost hmass' hscore'⟩

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.AllocatedExternalCandidatePrecenterPaths
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
    {I E J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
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
    {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d t : ℕ} {D : RationalFilteredNilmanifold L s d}
    {Fmark : NilpotentLieFiltration M t} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

theorem AllocatedExternalLocalCandidate.score_of_heq
    {cost : ℝ} {C C' : AllocatedExternalLocalChart (E := E) A cost}
    {candidate : AllocatedExternalLocalCandidate C D Fmark φ marked}
    {candidate' : AllocatedExternalLocalCandidate C' D Fmark φ marked}
    (hC : C = C') (hc : HEq candidate candidate')
    (obs : (X → ℤ) → D.Space → ℂ) (wgt : (X → ℤ) → ℂ) :
    candidate.score obs wgt = candidate'.score obs wgt := by
  subst C'
  cases hc
  rfl

namespace AllocatedExternalCandidateProblem
variable {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold)

noncomputable def precenterChart (hpos : 0 < A.law.mass P.productive)
    (a : A.Path) : AllocatedExternalLocalChart (E := E) A cost :=
  P.chart (AllocatedExternalCandidateSpatialNativeFamily.positiveMassRetract
    A.law P.productive hpos a)

noncomputable def precenterCandidate (hpos : 0 < A.law.mass P.productive)
    (a : A.Path) : AllocatedExternalLocalCandidate (P.precenterChart hpos a) D Fmark φ marked :=
  P.candidate (AllocatedExternalCandidateSpatialNativeFamily.positiveMassRetract
    A.law P.productive hpos a)

@[simp] theorem precenterChart_mem (hpos : 0 < A.law.mass P.productive)
    (a : A.Path) (ha : a ∈ P.productive) : P.precenterChart hpos a = P.chart ⟨a, ha⟩ := by
  unfold precenterChart
  rw [AllocatedExternalCandidateSpatialNativeFamily.positiveMassRetract_mem]

@[simp] theorem precenterCandidate_mem (hpos : 0 < A.law.mass P.productive)
    (a : A.Path) (ha : a ∈ P.productive) :
    HEq (P.precenterCandidate hpos a) (P.candidate ⟨a, ha⟩) := by
  change HEq (P.candidate (AllocatedExternalCandidateSpatialNativeFamily.positiveMassRetract
    A.law P.productive hpos a)) (P.candidate ⟨a, ha⟩)
  rw [AllocatedExternalCandidateSpatialNativeFamily.positiveMassRetract_mem]

@[simp] theorem precenterChart_path (hpos : 0 < A.law.mass P.productive)
    (a : A.Path) (ha : a ∈ P.productive) : (P.precenterChart hpos a).path = a := by
  rw [P.precenterChart_mem hpos a ha]
  exact P.chart_path _

@[simp] theorem precenterChart_center (hpos : 0 < A.law.mass P.productive)
    (a : A.Path) : (P.precenterChart hpos a).centerLift = P.centerLift :=
  P.chart_centerLift _

@[simp] theorem precenterChart_keep (hpos : 0 < A.law.mass P.productive)
    (keep : LayerSamplerVariables G I n B → Prop)
    (hkeep : ∀ a, (P.chart a).keep = keep) (a : A.Path) :
    (P.precenterChart hpos a).keep = keep := hkeep _

theorem precenterChart_frozen (hpos : 0 < A.law.mass P.productive)
    (a : A.Path) (i : {i // ¬(P.precenterChart hpos a).keep i}) :
    (A.sides i.val : ℝ) ≤ Real.exp cost := P.frozen_side _ i

theorem precenterCandidate_score (hpos : 0 < A.law.mass P.productive)
    (a : A.Path) : scoreThreshold ≤ (P.precenterCandidate hpos a).score observable weight :=
  P.score _

theorem precenterCandidate_score_mem_eq (hpos : 0 < A.law.mass P.productive)
    (a : A.Path) (ha : a ∈ P.productive)
    (newObservable : (X → ℤ) → D.Space → ℂ) :
    (P.precenterCandidate hpos a).score newObservable weight =
      (P.candidate ⟨a, ha⟩).score newObservable weight := by
  change (P.candidate (AllocatedExternalCandidateSpatialNativeFamily.positiveMassRetract
    A.law P.productive hpos a)).score newObservable weight = _
  rw [AllocatedExternalCandidateSpatialNativeFamily.positiveMassRetract_mem]

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.AllocatedExternalCandidateCommonKeepPositiveKernelPreparation
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
    {I E J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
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
    {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d t : ℕ} {D : RationalFilteredNilmanifold L s d}
    {Fmark : NilpotentLieFiltration M t} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalCandidateProblem
variable {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold)

structure PrecenterKernelSelection
    {p q : ℝ}
    {T : (X → ℤ) → D.Niltest (fullTaggedVariableWeight (X := X) J)}
    (early : ExternalFamilyPrecenterProjectionData T p q)
    (top : Submodule ℚ L) (htop : top ≤ D.filtration.layer s)
    (hpos : 0 < A.law.mass P.productive) where
  code : Fin (finrank ℚ top) → Option early.Freq
  tests : (X → ℤ) → D.Niltest (fullTaggedVariableWeight (X := X) J)
  test_bounds : ∀ x, (tests x).UnitIntervalValued ∧ (tests x).ComplexityLE q ∧
    (tests x).orbit = (T x).orbit
  identity : ∀ x, tests x = (T x).kernelProjection (frequencyCodeKernel top early.eta code)
    ((finiteFrequencyKernel_le top _ _).trans htop)
  invariant : ∀ a (z : D.RealGroup), z.coord ∈ (frequencyCodeKernel top early.eta code).baseChange ℝ →
    ∀ x, (tests a).observable (z • x) = (tests a).observable x
  retained : Finset A.Path
  subset : retained ⊆ P.productive
  mass : A.law.mass P.productive * Real.exp (-q) ≤ A.law.mass retained
  pivots : ∀ a ∈ retained, ∀ i f, code i = some f → Real.exp (-q) <
    ‖(P.precenterChart hpos a).localLaw.complexMean (fun site =>
      weight (A.physical (P.precenterChart hpos a).path site) *
        (early.U f (A.physical (P.precenterChart hpos a).path site)).observable
          ((P.precenterCandidate hpos a).siteValue site))‖
  scores : ∀ a ∈ retained, Real.exp (-q) ≤
    (P.precenterCandidate hpos a).score (fun x => (tests x).observable) weight

theorem exists_precenterKernelSelection
    {p q : ℝ}
    {T : (X → ℤ) → D.Niltest (fullTaggedVariableWeight (X := X) J)}
    (early : ExternalFamilyPrecenterProjectionData T p q)
    (top : Submodule ℚ L) (htop : top ≤ D.filtration.layer s)
    (hpos : 0 < A.law.mass P.productive)
    (hξ1 : ξ ≤ 1)
    (hweight : ∀ x ∈ integerBox N, ‖weight x‖ ≤ Real.exp p)
    (hscore : Real.exp (-p) ≤ scoreThreshold)
    (hobservable : ∀ x, (T x).observable = observable x) :
    Nonempty (P.PrecenterKernelSelection early top htop hpos) := by
  obtain ⟨code, tests, retained, htests, hidentity, hinvariant, hsub, hmass, hlocal⟩ :=
    early.select top htop A.law P.productive
      (fun a => (P.precenterChart hpos a).localLaw)
      (fun a => A.physical (P.precenterChart hpos a).path)
      (fun a => (P.precenterCandidate hpos a).siteValue)
      (fun a site => weight (A.physical (P.precenterChart hpos a).path site))
      (fun a site => hweight _ (A.physical_mem_integerBox hξ1 _ _)) (by
        intro a ha
        have hs := hscore.trans (P.precenterCandidate_score hpos a)
        rw [← (P.precenterCandidate hpos a).localLaw_score observable weight] at hs
        simpa only [hobservable] using hs)
  refine ⟨{
    code := code
    tests := tests
    test_bounds := htests
    identity := hidentity
    invariant := hinvariant
    retained := retained
    subset := hsub
    mass := hmass
    pivots := fun a ha => (hlocal a ha).1
    scores := ?_ }⟩
  intro a ha
  exact ((hlocal a ha).2).trans_eq
    ((P.precenterCandidate hpos a).localLaw_score (fun x => (tests x).observable) weight)

namespace PrecenterKernelSelection
variable {P} {p q : ℝ}
    {T : (X → ℤ) → D.Niltest (fullTaggedVariableWeight (X := X) J)}
    {early : ExternalFamilyPrecenterProjectionData T p q}
    {top : Submodule ℚ L} {htop : top ≤ D.filtration.layer s}
    {hpos : 0 < A.law.mass P.productive}
    (selected : P.PrecenterKernelSelection early top htop hpos)

noncomputable def problem :
    AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked
      (fun x => (selected.tests x).observable) weight cost
      (A.law.mass P.productive * Real.exp (-q)) (Real.exp (-q)) :=
  P.restrictObservable (fun x => (selected.tests x).observable) selected.retained selected.subset
    selected.mass (fun a => by
      rw [← P.precenterCandidate_score_mem_eq hpos a.val (selected.subset a.property)]
      exact selected.scores a.val a.property)

theorem positive_mass : 0 < A.law.mass selected.retained :=
  (mul_pos hpos (Real.exp_pos _)).trans_le selected.mass

@[simp] theorem problem_productive : selected.problem.productive = selected.retained := rfl

end PrecenterKernelSelection
end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
    {I E J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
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
    {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d t : ℕ} {D : RationalFilteredNilmanifold L s d}
    {Fmark : NilpotentLieFiltration M t} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalCandidateProblem
variable {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold)

noncomputable def positiveKernelPreparationExponent : ℕ :=
  Classical.choose (exists_externalFamilyPrecenterProjectionData.{0, 0, 0})

theorem positiveKernelPreparationExponent_ge_two :
    2 ≤ positiveKernelPreparationExponent :=
  (Classical.choose_spec (exists_externalFamilyPrecenterProjectionData.{0, 0, 0})).1

noncomputable def positiveKernelPreparationParameter (p : ℝ) : ℝ :=
  (p + 5) ^ positiveKernelPreparationExponent

noncomputable def positiveKernelPreparationBinLog (p : ℝ) (e : ℕ) : ℝ :=
  (2 * p + positiveKernelPreparationParameter p + 5 + e) ^ e

structure PositiveKernelPreparation (p : ℝ) (e : ℕ) where
  positive_mass : 0 < A.law.mass P.productive
  tests : (X → ℤ) → D.Niltest (fullTaggedVariableWeight (X := X) J)
  tests_observable : ∀ x, (tests x).observable = observable x
  tests_unit : ∀ x, (tests x).UnitIntervalValued
  tests_complexity : ∀ x, (tests x).ComplexityLE (p + 3)
  early : ExternalFamilyPrecenterProjectionData tests (p + 3)
    (positiveKernelPreparationParameter p)
  selected : P.PrecenterKernelSelection early
    (D.filtration.layer s ⊓ LinearMap.ker φ.toLinearMap) inf_le_left positive_mass
  binCount : ℕ
  binCount_pos : 0 < binCount
  representative : Fin binCount → integerBox N
  net : ∀ x : integerBox N, ∃ i, ∀ y,
    ‖(tests x.val).observable y - (tests (representative i).val).observable y‖ ≤
      Real.exp (-((p + 3) + positiveKernelPreparationParameter p + 2))
  binCard : (binCount : ℝ) ≤ Real.exp (positiveKernelPreparationBinLog p e)

theorem exists_positiveKernelPreparation
    (p : ℝ) (e : ℕ) (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p)
    (ℓ : ℝ≥0) (hℓ : (ℓ : ℝ) ≤ Real.exp p)
    (hLip : ∀ x, letI := D.metricSpace; LipschitzWith ℓ (observable x))
    (hpositive : ∀ x y, (observable x y).im = 0 ∧
      0 ≤ (observable x y).re ∧ (observable x y).re ≤ 1)
    (hweight : ∀ x, ‖weight x‖ ≤ Real.exp p)
    (hmass : Real.exp (-p) ≤ massThreshold)
    (hscore : Real.exp (-p) ≤ scoreThreshold)
    (hξ1 : ξ ≤ 1)
    (hnet : ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ count : ℕ,
      (count : ℝ) ≤ Real.exp ((p + Real.log (1 / η) + e) ^ e) ∧
      ∃ centers : Fin count → integerBox N,
        ∀ x ∈ integerBox N, ∃ i, ∀ y,
          ‖observable x y - observable (centers i).val y‖ ≤ η) :
    Nonempty (P.PositiveKernelPreparation p e) := by
  classical
  let := D.metricSpace
  have hcap (x : X → ℤ) (y : D.Space) : ‖observable x y‖ ≤ 1 := by
    simpa only [positiveClip_eq_self _ (hpositive x y)] using
      norm_positiveClip_le_one (observable x y)
  let tests (x : X → ℤ) : D.Niltest (fullTaggedVariableWeight (X := X) J) :=
    D.externalNetNiltest (observable x) ℓ (hcap x) (hLip x) 1
  have hunit (x : X → ℤ) : (tests x).UnitIntervalValued := hpositive x
  have hcomplexity (x : X → ℤ) : (tests x).ComplexityLE (p + 3) :=
    D.externalNetNiltest_complexity (observable x) ℓ (hcap x) (hLip x) 1 hp hD hℓ
  have hp3 : 0 ≤ p + 3 := by linarith
  have hpp3 : p ≤ p + 3 := by linarith
  obtain ⟨early⟩ := (Classical.choose_spec
    (exists_externalFamilyPrecenterProjectionData.{0, 0, 0})).2 tests (p + 3) hp3
      (hD.mono D hpp3) hunit hcomplexity
  have hq : positiveKernelPreparationParameter p =
      (p + 3 + 2) ^ positiveKernelPreparationExponent := by
    simp only [positiveKernelPreparationParameter, show p + 3 + 2 = p + 5 by ring]
  change ExternalFamilyPrecenterProjectionData tests (p + 3)
    ((p + 3 + 2) ^ positiveKernelPreparationExponent) at early
  rw [← hq] at early
  have hpos : 0 < A.law.mass P.productive :=
    (Real.exp_pos _).trans_le (hmass.trans P.mass)
  obtain ⟨selected⟩ := P.exists_precenterKernelSelection early
    (D.filtration.layer s ⊓ LinearMap.ker φ.toLinearMap) inf_le_left hpos hξ1
    (fun x _ => (hweight x).trans (Real.exp_le_exp.mpr hpp3))
    ((Real.exp_le_exp.mpr (neg_le_neg hpp3)).trans hscore) (fun _ => rfl)
  let η := Real.exp (-((p + 3) + positiveKernelPreparationParameter p + 2))
  have hη : 0 < η := Real.exp_pos _
  have hq0 : 0 ≤ positiveKernelPreparationParameter p := by
    unfold positiveKernelPreparationParameter
    positivity
  have hη1 : η ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  obtain ⟨count, hcount, centers, hcenters⟩ := hnet η hη hη1
  have hcountPos : 0 < count := by
    have hzero : (0 : X → ℤ) ∈ integerBox N := by
      apply (mem_integerBox N _).mpr
      intro x
      change (0 : ℤ) ≤ 0 ∧ (0 : ℤ) < (N x : ℤ)
      exact ⟨le_rfl, by exact_mod_cast A.size_pos x⟩
    obtain ⟨i, _⟩ := hcenters 0 hzero
    exact Nat.zero_lt_of_lt i.isLt
  have hlog : Real.log (1 / η) = (p + 3) + positiveKernelPreparationParameter p + 2 := by
    dsimp [η]
    rw [one_div, ← Real.exp_neg, Real.log_exp]
    ring
  have hbin : (count : ℝ) ≤ Real.exp (positiveKernelPreparationBinLog p e) := by
    rw [hlog] at hcount
    convert hcount using 1
    unfold positiveKernelPreparationBinLog
    congr 2
    ring
  exact ⟨{
    positive_mass := hpos
    tests := tests
    tests_observable := fun _ => rfl
    tests_unit := hunit
    tests_complexity := hcomplexity
    early := early
    selected := selected
    binCount := count
    binCount_pos := hcountPos
    representative := centers
    net := fun x => hcenters x.val x.property
    binCard := hbin }⟩

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial.AllocatedExternalCandidateProblem

theorem positiveKernelPreparationParameter_ge_input {p : ℝ} (hp : 0 ≤ p) :
    p + 3 ≤ positiveKernelPreparationParameter p := by
  have hC := positiveKernelPreparationExponent_ge_two
  have hbase : 1 ≤ p + 5 := by linarith
  have hself : p + 5 ≤ (p + 5) ^ positiveKernelPreparationExponent := by
    simpa only [pow_one] using pow_le_pow_right₀ hbase
      (by omega : 1 ≤ positiveKernelPreparationExponent)
  unfold positiveKernelPreparationParameter
  linarith

theorem positiveKernelPreparationParameter_nonneg {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ positiveKernelPreparationParameter p := by
  have := positiveKernelPreparationParameter_ge_input hp
  linarith

theorem positiveKernelPreparationBinLog_nonneg {p : ℝ} (hp : 0 ≤ p) (e : ℕ) :
    0 ≤ positiveKernelPreparationBinLog p e := by
  have := positiveKernelPreparationParameter_nonneg hp
  unfold positiveKernelPreparationBinLog
  positivity

noncomputable def positiveKernelResidualPrecisionParameter (p : ℝ) (e : ℕ) : ℝ :=
  positiveKernelPreparationParameter p + positiveKernelPreparationParameter p +
    positiveKernelPreparationBinLog p e + 4

noncomputable def positiveKernelMarkovPrecisionParameter (p : ℝ) (e : ℕ) : ℝ :=
  (positiveKernelPreparationParameter p + positiveKernelPreparationBinLog p e) +
    (2 * positiveKernelPreparationParameter p + positiveKernelPreparationBinLog p e + 4) +
    (p + positiveKernelPreparationParameter p) + 2

theorem exists_positiveKernelPreparationParameters_bound (e : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      p + 3 ≤ (p + C) ^ C ∧
      positiveKernelPreparationParameter p ≤ (p + C) ^ C ∧
      positiveKernelPreparationBinLog p e ≤ (p + C) ^ C ∧
      positiveKernelResidualPrecisionParameter p e ≤ (p + C) ^ C ∧
      positiveKernelMarkovPrecisionParameter p e ≤ (p + C) ^ C := by
  let q : Polynomial ℕ := (Polynomial.X + 5) ^ positiveKernelPreparationExponent
  let bin : Polynomial ℕ := (2 * Polynomial.X + q + 5 + Polynomial.C e) ^ e
  let residual : Polynomial ℕ := q + q + bin + 4
  let markov : Polynomial ℕ := (q + bin) + (2 * q + bin + 4) + (Polynomial.X + q) + 2
  let total : Polynomial ℕ := Polynomial.X + 3 + q + bin + residual + markov
  obtain ⟨C, hC, hbound⟩ := Erdos3.exists_natPolynomial_eval_budget total
  refine ⟨C, hC, ?_⟩
  intro p hp
  have hq := positiveKernelPreparationParameter_nonneg hp
  have hbin := positiveKernelPreparationBinLog_nonneg hp e
  have hresidual : 0 ≤ positiveKernelResidualPrecisionParameter p e := by
    unfold positiveKernelResidualPrecisionParameter
    positivity
  have hmarkov : 0 ≤ positiveKernelMarkovPrecisionParameter p e := by
    unfold positiveKernelMarkovPrecisionParameter
    positivity
  have htotal : p + 3 + positiveKernelPreparationParameter p +
      positiveKernelPreparationBinLog p e + positiveKernelResidualPrecisionParameter p e +
      positiveKernelMarkovPrecisionParameter p e ≤ (p + C) ^ C := by
    simpa [total, markov, residual, bin, q, positiveKernelPreparationParameter,
      positiveKernelPreparationBinLog, positiveKernelResidualPrecisionParameter,
      positiveKernelMarkovPrecisionParameter, Polynomial.eval₂_pow] using hbound p hp
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

noncomputable def positiveKernelPreparationBudgetExponent (e : ℕ) : ℕ :=
  Classical.choose (exists_positiveKernelPreparationParameters_bound e)

theorem positiveKernelPreparationBudgetExponent_ge_two (e : ℕ) :
    2 ≤ positiveKernelPreparationBudgetExponent e :=
  (Classical.choose_spec (exists_positiveKernelPreparationParameters_bound e)).1

theorem positiveKernelPreparationBudget_bounds (e : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    p + 3 ≤ (p + positiveKernelPreparationBudgetExponent e) ^ positiveKernelPreparationBudgetExponent e ∧
      positiveKernelPreparationParameter p ≤
        (p + positiveKernelPreparationBudgetExponent e) ^ positiveKernelPreparationBudgetExponent e ∧
      positiveKernelPreparationBinLog p e ≤
        (p + positiveKernelPreparationBudgetExponent e) ^ positiveKernelPreparationBudgetExponent e ∧
      positiveKernelResidualPrecisionParameter p e ≤
        (p + positiveKernelPreparationBudgetExponent e) ^ positiveKernelPreparationBudgetExponent e ∧
      positiveKernelMarkovPrecisionParameter p e ≤
        (p + positiveKernelPreparationBudgetExponent e) ^ positiveKernelPreparationBudgetExponent e :=
  (Classical.choose_spec (exists_positiveKernelPreparationParameters_bound e)).2 p hp

end Erdos3.VectorPolynomial.AllocatedExternalCandidateProblem

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
    {I E J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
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
    {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d t : ℕ} {D : RationalFilteredNilmanifold L s d}
    {Fmark : NilpotentLieFiltration M t} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalCandidateProblem
variable {cost massThreshold scoreThreshold : ℝ}
    {P : AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold}

namespace PositiveKernelPreparation

variable {p : ℝ} {e : ℕ} (prep : P.PositiveKernelPreparation p e)

theorem conclusion_of_selected
    {q : ℝ} (hq : 0 ≤ q)
    (out : prep.selected.problem.Conclusion q (Real.exp (-q)) (Real.exp (-q)))
    (hweight : ∀ x, ‖weight x‖ ≤ Real.exp q)
    (hσone : ∀ j, σ j ≤ 1) (Cgeo : Fin m → ℝ) (hCgeo : ∀ j, 0 ≤ Cgeo j)
    (hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm x‖ ≤
      Cgeo j * ‖x‖)
    (hsmall : ∀ j, Cgeo j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1 / 8)
    (hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j)) :
    Nonempty (P.Conclusion (3 * q + 2) (Real.exp (-(3 * q + 2)))
      (Real.exp (-(3 * q + 2)))) := by
  let top := D.filtration.layer s ⊓ LinearMap.ker φ.toLinearMap
  let K := frequencyCodeKernel top prep.early.eta prep.selected.code
  have hK : K ≤ D.filtration.layer s :=
    (finiteFrequencyKernel_le top _ _).trans inf_le_left
  have hkernel : K ≤ LinearMap.ker φ.toLinearMap :=
    (finiteFrequencyKernel_le top _ _).trans inf_le_right
  have hobservable : (fun x => (prep.selected.tests x).observable) =
      (fun x => ((prep.tests x).kernelProjection K hK).observable) := by
    funext x
    exact congrArg (fun T => T.observable) (prep.selected.identity x)
  have hscore : ∀ z : prep.selected.retained,
      Real.exp (-positiveKernelPreparationParameter p) ≤
        (P.candidate ⟨z.val, prep.selected.subset z.property⟩).score
          (fun x => ((prep.tests x).kernelProjection K hK).observable) weight := by
    intro z
    rw [← P.precenterCandidate_score_mem_eq prep.positive_mass z.val
      (prep.selected.subset z.property)]
    simpa only [prep.selected.identity] using prep.selected.scores z.val z.property
  have transport (newObservable : (X → ℤ) → D.Space → ℂ)
      (heq : (fun x => (prep.selected.tests x).observable) = newObservable)
      (hnewScore : ∀ z : prep.selected.retained,
        Real.exp (-positiveKernelPreparationParameter p) ≤
          (P.candidate ⟨z.val, prep.selected.subset z.property⟩).score newObservable weight) :
      Nonempty ((P.restrictObservable newObservable prep.selected.retained
        prep.selected.subset prep.selected.mass hnewScore).Conclusion q
          (Real.exp (-q)) (Real.exp (-q))) := by
    subst newObservable
    exact ⟨out⟩
  obtain ⟨projectedOut⟩ := transport _ hobservable hscore
  exact P.conclusion_of_kernel_projection_normalized prep.tests prep.tests_unit
    prep.tests_observable K hK hkernel prep.selected.retained prep.selected.subset
    prep.selected.mass hscore hq projectedOut hweight hσone Cgeo hCgeo hchart hsmall hpoly

end PositiveKernelPreparation
end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
    {I E J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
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
    {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d t : ℕ} {D : RationalFilteredNilmanifold L s d}
    {Fmark : NilpotentLieFiltration M t} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalCandidateProblem
variable {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold)

structure CommonKeepPositiveKernelPreparation (p : ℝ) (e : ℕ) where
  keep : LayerSamplerVariables G I n B → Prop
  refinement : P.Refinement cost (massThreshold * Real.exp (-p)) scoreThreshold
  hkeep : ∀ z : refinement.problem.productive, (refinement.problem.chart z).keep = keep
  prep : (refinement.problem.withKeep keep hkeep).PositiveKernelPreparation (2 * p) e

theorem exists_commonKeepPositiveKernelPreparation
    (p : ℝ) (e : ℕ) (hp : 0 ≤ p)
    (hvariables : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hD : D.GeometryComplexityLE p)
    (ℓ : ℝ≥0) (hℓ : (ℓ : ℝ) ≤ Real.exp p)
    (hLip : ∀ x, letI := D.metricSpace; LipschitzWith ℓ (observable x))
    (hpositive : ∀ x y, (observable x y).im = 0 ∧
      0 ≤ (observable x y).re ∧ (observable x y).re ≤ 1)
    (hweight : ∀ x, ‖weight x‖ ≤ Real.exp p)
    (hmass : Real.exp (-p) ≤ massThreshold)
    (hscore : Real.exp (-p) ≤ scoreThreshold)
    (hξ1 : ξ ≤ 1)
    (hnet : ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ count : ℕ,
      (count : ℝ) ≤ Real.exp ((p + Real.log (1 / η) + e) ^ e) ∧
      ∃ centers : Fin count → integerBox N,
        ∀ x ∈ integerBox N, ∃ i, ∀ y,
          ‖observable x y - observable (centers i).val y‖ ≤ η) :
    Nonempty (P.CommonKeepPositiveKernelPreparation p e) := by
  obtain ⟨keep, refinement, hkeep⟩ := P.exists_common_keep_refinement_exp
    ((Real.exp_pos _).le.trans hmass) hvariables
  have hp2 : p ≤ 2 * p := by linarith
  have hmass2 : Real.exp (-(2 * p)) ≤ massThreshold * Real.exp (-p) := by
    calc
      Real.exp (-(2 * p)) = Real.exp (-p) * Real.exp (-p) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ massThreshold * Real.exp (-p) :=
        mul_le_mul_of_nonneg_right hmass (Real.exp_nonneg _)
  have hnet2 : ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ count : ℕ,
      (count : ℝ) ≤ Real.exp ((2 * p + Real.log (1 / η) + e) ^ e) ∧
      ∃ centers : Fin count → integerBox N,
        ∀ x ∈ integerBox N, ∃ i, ∀ y,
          ‖observable x y - observable (centers i).val y‖ ≤ η := by
    intro η hη hη1
    obtain ⟨count, hcount, centers, hcenters⟩ := hnet η hη hη1
    refine ⟨count, hcount.trans (Real.exp_le_exp.mpr ?_), centers, hcenters⟩
    have hlog : 0 ≤ Real.log (1 / η) := Real.log_nonneg ((one_le_div hη).mpr hη1)
    exact pow_le_pow_left₀ (by positivity) (by linarith) e
  obtain ⟨prep⟩ := (refinement.problem.withKeep keep hkeep).exists_positiveKernelPreparation
    (2 * p) e (by positivity) (hD.mono D hp2) ℓ
    (hℓ.trans (Real.exp_le_exp.mpr hp2)) hLip hpositive
    (fun x => (hweight x).trans (Real.exp_le_exp.mpr hp2)) hmass2
    ((Real.exp_le_exp.mpr (neg_le_neg hp2)).trans hscore) hξ1 hnet2
  exact ⟨{ keep := keep, refinement := refinement, hkeep := hkeep, prep := prep }⟩

namespace CommonKeepPositiveKernelPreparation

variable {P} {p : ℝ} {e : ℕ} (front : P.CommonKeepPositiveKernelPreparation p e)

noncomputable def problem := front.refinement.problem.withKeep front.keep front.hkeep

@[simp] theorem problem_keep (z : front.problem.productive) :
    (front.problem.chart z).keep = front.keep := rfl

theorem conclusion_of_selected
    {q : ℝ} (hq : 0 ≤ q)
    (out : front.prep.selected.problem.Conclusion q (Real.exp (-q)) (Real.exp (-q)))
    (hweight : ∀ x, ‖weight x‖ ≤ Real.exp q)
    (hσone : ∀ j, σ j ≤ 1) (Cgeo : Fin m → ℝ) (hCgeo : ∀ j, 0 ≤ Cgeo j)
    (hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm x‖ ≤
      Cgeo j * ‖x‖)
    (hsmall : ∀ j, Cgeo j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1 / 8)
    (hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j)) :
    Nonempty (P.Conclusion (3 * q + 2) (Real.exp (-(3 * q + 2)))
      (Real.exp (-(3 * q + 2)))) := by
  obtain ⟨restored⟩ := front.prep.conclusion_of_selected hq out hweight
    hσone Cgeo hCgeo hchart hsmall hpoly
  exact ⟨front.refinement.conclusion
    (front.refinement.problem.conclusion_of_withKeep front.keep front.hkeep restored)⟩

end CommonKeepPositiveKernelPreparation
end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.AllocatedExternalCandidateResetSuccessor
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct

attribute [local irreducible] weightedAdaptedRealChartHom realPolynomialSymbolHom
  realChartSubstitute realPolynomialGroupMap associatedGradedMap gradedRefiltrationMap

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
    {L M κ : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d f : ℕ} {D : RationalFilteredNilmanifold L (s + 1) d}
    (Fmark : RationalFilteredNilmanifold M (s + 1) f)
    (φ : L →ₗ⁅ℚ⁆ M)
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.filtration.layer j)
    {marked : Fmark.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}
    {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := E) A D Fmark.filtration φ marked
      observable weight cost massThreshold scoreThreshold)
    (keep : LayerSamplerVariables G I n B → Prop)
    (hkeep : ∀ z : P.productive, (P.chart z).keep = keep)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    {c : Basis κ ℚ M} {ν : κ → ℕ}
    {hF : ∀ j, Fmark.filtration.layer j = span ℚ (c '' {i | j ≤ ν i})}
    {g : (Fmark.filtration.realification.adaptedPolynomialFiltration
      (fullTaggedVariableWeight (X := X) J)).Group}
    {EF RF : Fmark.filtration.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J)}
    (factors : GlobalMarkedNativeFactors Fmark.filtration c ν hF (fullTaggedVariableWeight J)
      (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ)) g EF RF)
    (slow : ℝ) (denominator : ℕ)

structure AllocatedExternalGlobalNativeResetFamily where
  localLeft : (P.withKeep keep hkeep).productive →
    (D.filtration.realification.adaptedPolynomialFiltration (fun _ : {i // keep i} => 1)).Group
  localMiddle : (P.withKeep keep hkeep).productive →
    (D.filtration.realification.adaptedPolynomialFiltration (fun _ : {i // keep i} => 1)).Group
  localRight : (P.withKeep keep hkeep).productive →
    (D.filtration.realification.adaptedPolynomialFiltration (fun _ : {i // keep i} => 1)).Group
  native : (P.withKeep keep hkeep).productive →
    (D.filtration.gradedRefiltration W).realification.PolynomialOrbit (fun _ : {i // keep i} => 1)
  source_factor : ∀ z, localLeft z * localMiddle z * localRight z =
    D.filtration.realification.polynomialOrbitCoordinates _ ((P.withKeep keep hkeep).candidate z).orbit
  projection_left : ∀ z, D.filtration.realPolynomialGroupMap Fmark.filtration φ hφ
    (fun _ : {i // keep i} => 1) (localLeft z) =
    Fmark.filtration.weightedAdaptedRealChartHom (fullTaggedVariableWeight J)
      (fun _ : {i // keep i} => 1)
      (integerSampledRealChart ((P.withKeep keep hkeep).chart z).integerChart)
      ((P.withKeep keep hkeep).chart z).integerChart_support factors.left
  projection_middle : ∀ z, D.filtration.realPolynomialGroupMap Fmark.filtration φ hφ
    (fun _ : {i // keep i} => 1) (localMiddle z) =
    Fmark.filtration.weightedAdaptedRealChartHom (fullTaggedVariableWeight J)
      (fun _ : {i // keep i} => 1)
      (integerSampledRealChart ((P.withKeep keep hkeep).chart z).integerChart)
      ((P.withKeep keep hkeep).chart z).integerChart_support factors.middle
  projection_right : ∀ z, D.filtration.realPolynomialGroupMap Fmark.filtration φ hφ
    (fun _ : {i // keep i} => 1) (localRight z) =
    Fmark.filtration.weightedAdaptedRealChartHom (fullTaggedVariableWeight J)
      (fun _ : {i // keep i} => 1)
      (integerSampledRealChart ((P.withKeep keep hkeep).chart z).integerChart)
      ((P.withKeep keep hkeep).chart z).integerChart_support factors.right
  slow_left : ∀ z, D.filtration.PolynomialSlowBound D.basis
    (fun _ : {i // keep i} => 1) (fun i => (A.sides i.val : ℝ)) slow (localLeft z)
  grid_right : ∀ z, D.filtration.PolynomialRationalGrid D.basis
    (fun _ : {i // keep i} => 1) denominator (localRight z)
  native_log : ∀ z, map
    (realLieHomToRat (realificationLieHom
      (D.filtration.gradedRefiltrationSubalgebra W).incl)).toLinearMap (native z).log =
    ((localMiddle z).coord : VectorPolynomial {i // keep i} ℚ (ℝ ⊗[ℚ] L))

namespace AllocatedExternalGlobalNativeResetFamily

variable {Fmark φ hφ P keep hkeep W factors slow denominator}

noncomputable def leftMark
    (_reset : AllocatedExternalGlobalNativeResetFamily Fmark φ hφ P keep hkeep W factors slow denominator) :
    Fmark.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J) :=
  (Fmark.filtration.realification.polynomialOrbitCoordinates (fullTaggedVariableWeight J)).symm factors.left

noncomputable def rightMark
    (_reset : AllocatedExternalGlobalNativeResetFamily Fmark φ hφ P keep hkeep W factors slow denominator) :
    Fmark.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J) :=
  (Fmark.filtration.realification.polynomialOrbitCoordinates (fullTaggedVariableWeight J)).symm factors.right

variable (reset : AllocatedExternalGlobalNativeResetFamily
    Fmark φ hφ P keep hkeep W factors slow denominator)

theorem left_mark_values (z : (P.withKeep keep hkeep).productive) (u : {i // keep i} → ℤ) :
    Fmark.filtration.adaptedPolynomialRealValueHom (fun _ : {i // keep i} => 1)
      (fun i => (u i : ℝ))
      (Fmark.filtration.weightedAdaptedRealChartHom (fullTaggedVariableWeight J)
        (fun _ : {i // keep i} => 1)
        (integerSampledRealChart ((P.withKeep keep hkeep).chart z).integerChart)
        ((P.withKeep keep hkeep).chart z).integerChart_support factors.left) =
      Fmark.filtration.realification.polynomialOrbitRealEval (fullTaggedVariableWeight J)
        (fun i => (((P.withKeep keep hkeep).chart z).chartValues u i : ℝ)) reset.leftMark :=
  ((P.withKeep keep hkeep).chart z).globalOrbit_chart_values Fmark.filtration factors.left u

theorem right_mark_values (z : (P.withKeep keep hkeep).productive) (u : {i // keep i} → ℤ) :
    Fmark.filtration.adaptedPolynomialRealValueHom (fun _ : {i // keep i} => 1)
      (fun i => (u i : ℝ))
      (Fmark.filtration.weightedAdaptedRealChartHom (fullTaggedVariableWeight J)
        (fun _ : {i // keep i} => 1)
        (integerSampledRealChart ((P.withKeep keep hkeep).chart z).integerChart)
        ((P.withKeep keep hkeep).chart z).integerChart_support factors.right) =
      Fmark.filtration.realification.polynomialOrbitRealEval (fullTaggedVariableWeight J)
        (fun i => (((P.withKeep keep hkeep).chart z).chartValues u i : ℝ)) reset.rightMark :=
  ((P.withKeep keep hkeep).chart z).globalOrbit_chart_values Fmark.filtration factors.right u

variable {nD nF : ℕ}
    (Dref : RationalFilteredNilmanifold
      (D.filtration.gradedRefiltrationSubalgebra W) (s + 1) nD)
    (hDref : Dref.filtration = D.filtration.gradedRefiltration W)
    (Fref : RationalFilteredNilmanifold
      (Fmark.filtration.gradedRefiltrationSubalgebra
        (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))) (s + 1) nF)
    (hFref : Fref.filtration = Fmark.filtration.gradedRefiltration
      (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ)))

noncomputable def candidate (z : (P.withKeep keep hkeep).productive) :
    AllocatedExternalLocalCandidate ((P.withKeep keep hkeep).chart z) Dref Fref.filtration
      (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W)
      (factors.markedMiddleOn Fref hFref) :=
  AllocatedExternalLocalCandidate.ofGlobalMarkedNativeMiddle
    ((P.withKeep keep hkeep).chart z) D Fmark φ hφ W Dref hDref Fref hFref factors
    (reset.localMiddle z) (reset.native z) (reset.projection_middle z) (reset.native_log z)

@[simp] theorem candidate_orbit_log (z : (P.withKeep keep hkeep).productive) :
    (reset.candidate Dref hDref Fref hFref z).orbit.log = (reset.native z).log := rfl

theorem candidate_included_log (z : (P.withKeep keep hkeep).productive) :
    map (realLieHomToRat (realificationLieHom
      (D.filtration.gradedRefiltrationSubalgebra W).incl)).toLinearMap
      (reset.candidate Dref hDref Fref hFref z).orbit.log =
      ((reset.localMiddle z).coord : VectorPolynomial {i // keep i} ℚ (ℝ ⊗[ℚ] L)) :=
  reset.native_log z

theorem candidate_factor (z : (P.withKeep keep hkeep).productive) :
    (show (D.filtration.realification.adaptedPolynomialFiltration
        (fun _ : ((P.withKeep keep hkeep).chart z).Variables => 1)).Group from reset.localLeft z) *
      (P.withKeep keep hkeep).refilteredLocalCoordinates A Fmark φ hφ W Dref hDref Fref
        (factors.markedMiddleOn Fref hFref) (reset.candidate Dref hDref Fref hFref) z *
      (show (D.filtration.realification.adaptedPolynomialFiltration
        (fun _ : ((P.withKeep keep hkeep).chart z).Variables => 1)).Group from reset.localRight z) =
      D.filtration.realification.polynomialOrbitCoordinates _
        ((P.withKeep keep hkeep).candidate z).orbit := by
  exact (P.withKeep keep hkeep).refilteredLocalCoordinates_factor_of_log A Fmark φ hφ W
    Dref hDref Fref (factors.markedMiddleOn Fref hFref)
    (reset.candidate Dref hDref Fref hFref) reset.localLeft reset.localMiddle reset.localRight
    (reset.candidate_included_log Dref hDref Fref hFref) reset.source_factor z

end AllocatedExternalGlobalNativeResetFamily
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

attribute [local irreducible] weightedAdaptedRealChartHom realPolynomialSymbolHom
  realChartSubstitute realPolynomialGroupMap associatedGradedMap gradedRefiltrationMap
  PolynomialRationalGrid PolynomialSlowBound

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
    (hFref : Fref.filtration = Fmark.filtration.gradedRefiltration
      (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ)))
    (sectionMap : M →ₗ[ℚ] L)
    (hSectionFilt : ∀ j, ∀ y ∈ Fmark.filtration.layer j, sectionMap y ∈ D.filtration.layer j)
    (c : Basis κ ℚ M)
    (ν : κ → ℕ)
    (hF : ∀ j, Fmark.filtration.layer j = span ℚ (c '' {i | j ≤ ν i}))
    {g : (Fmark.filtration.realification.adaptedPolynomialFiltration
      (fullTaggedVariableWeight (X := X) J)).Group}
    {EF RF : Fmark.filtration.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J)}
    (factors : GlobalMarkedNativeFactors Fmark.filtration c ν hF (fullTaggedVariableWeight J)
      (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ)) g EF RF)
    {slow : ℝ} {denominator : ℕ}
    (reset : AllocatedExternalGlobalNativeResetFamily
      Fmark φ hφ P₀ keep hkeep W factors slow denominator)
    (tests : (X → ℤ) → D.Niltest (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1))
    (htests : ∀ x, (tests x).observable = observable x)
    (hσ1 : ∀ j, σ j ≤ 1) (H : Fin m → ℝ) (hH : ∀ j, 0 ≤ H j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ H j * ‖v‖)
    (hsmall : ∀ j, H j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1 / 8)
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))

variable    {nQ nQF : ℕ}
    (Qquot : RationalFilteredNilmanifold
      ((D.filtration.gradedRefiltrationSubalgebra W) ⧸ Dref.filtration.layerIdeal (s + 1)) s nQ)
    (hQquot : Qquot.filtration = Dref.filtration.quotientTop)
    (Fquot : RationalFilteredNilmanifold
      ((Fmark.filtration.gradedRefiltrationSubalgebra
        (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))) ⧸
        Fref.filtration.layerIdeal (s + 1)) s nQF)
    (hFquot : Fquot.filtration = Fref.filtration.quotientTop)
    [PseudoMetricSpace Qquot.Space] [PseudoMetricSpace Fref.Space]
    (K : ℝ≥0)

include hQquot hDref htests hσ1 H hH hchart hsmall hp

set_option maxHeartbeats 950000 in
theorem conclusion_of_globalNativeReset_dictionary_successor
    {Bweight Bobs Lip densityCost p budgetLog massLog : ℝ}
    (C : ℕ) (hp0 : 0 ≤ p) (hC : 2 ≤ C)
    (dictionary : RationalFilteredNilmanifold.ExternalMarkedAffineSliceFreezing.Dictionary
      (X := X → ℤ) D Fmark.filtration c φ hφ
      (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1) sectionMap hSectionFilt denominator
      (fun i : { i : LayerSamplerVariables G I n B // keep i } => (A.sides i.val : ℝ)) slow (finiteFreezingInitialPrecision p) (Real.exp budgetLog))
    (hslowMark : ∀ z, Fmark.filtration.PolynomialSlowBound c (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1)
      (fun i : { i : LayerSamplerVariables G I n B // keep i } => (A.sides i.val : ℝ)) slow (Fmark.filtration.weightedAdaptedRealChartHom (fullTaggedVariableWeight J) (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1) (integerSampledRealChart ((P₀.withKeep keep hkeep).chart z).integerChart) ((P₀.withKeep keep hkeep).chart z).integerChart_support factors.left))
    (hgrid : Fmark.filtration.PolynomialRationalGrid c
      (fullTaggedVariableWeight (X := X) J) denominator factors.right)
    (hdensity : ∀ z : (P₀.withKeep keep hkeep).productive,
      IsDenseCommonStrideBox
        (fun i : ((P₀.withKeep keep hkeep).chart z).Variables => A.sides i.val)
        densityCost ((P₀.withKeep keep hkeep).chart z).slice.integerPoints)
    (hfloor : ∀ i : { i : LayerSamplerVariables G I n B // keep i },
      Real.exp densityCost * max 2 (2 * (Real.exp budgetLog) * max 1 (Real.exp budgetLog)) ≤ (A.sides i.val : ℝ))
    (hBweight : 0 ≤ Bweight) (hBobs : 0 ≤ Bobs) (hLip : 0 ≤ Lip)
    (hweight : ∀ x, ‖weight x‖ ≤ Bweight)
    (hnorm : ∀ x, ((tests x).normBound : ℝ) ≤ Bobs)
    (hlip : ∀ x, ((tests x).lipBound : ℝ) ≤ Lip)
    (hweightCap : Bweight ≤ Real.exp p) (hobsCap : Bobs ≤ Real.exp p)
    (hlipCap : Lip ≤ Real.exp p) (hscoreInput : Real.exp (-p) ≤ scoreThreshold)
    (hcostInput : cost ≤ (p + C) ^ C) (hdensityInput : densityCost ≤ (p + C) ^ C)
    (hbudgetLog0 : 0 ≤ budgetLog) (hbudgetLog : budgetLog ≤ (p + C) ^ C)
    (hcount : (Fintype.card { i : LayerSamplerVariables G I n B // keep i } : ℝ) ≤ (p + C) ^ C)
    (hmassLog : massLog ≤ (p + C) ^ C) (hmassInput : Real.exp (-massLog) ≤ massThreshold)
    (hsection : Function.RightInverse sectionMap φ)
    (dw : Fin d → ℕ)
    (hdb : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ dw i}))
    (hW : BasisGradedSubmodule (D.filtration.associatedGradedBasis D.basis dw hdb) dw W.toSubmodule)
    (hsurj : ∀ j, ∀ y ∈ Fmark.filtration.layer j, ∃ x ∈ D.filtration.layer j, φ x = y)
    (hξ1 : ξ ≤ 1)
    (hrecovery : ∀ ij : (Fin d → Fin (dictionary.grid + 1)) × Fin dictionary.rightCount, ∀ x, x ∈ integerBox N → ∀ source,
      positiveImageSlice
        (Dref.markedTopQuotientDiagram Fref (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) Qquot) K
        ((P₀.withKeep keep hkeep).refilteredFrozenObservable A Fmark φ W Dref (D.filtration.frozenMarkedLeftOrbit Fmark.filtration (fullTaggedVariableWeight (X := X) J) sectionMap hSectionFilt reset.leftMark (dictionary.left ij.1)) (D.filtration.frozenMarkedRightOrbit Fmark.filtration (fullTaggedVariableWeight (X := X) J) sectionMap hSectionFilt reset.rightMark (dictionary.right ij.2)) x)
        (Dref.markedTopQuotientDiagram Fref (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) Qquot source).2
        (Dref.markedTopQuotientDiagram Fref (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) Qquot source).1 =
        (P₀.withKeep keep hkeep).refilteredFrozenObservable A Fmark φ W Dref (D.filtration.frozenMarkedLeftOrbit Fmark.filtration (fullTaggedVariableWeight (X := X) J) sectionMap hSectionFilt reset.leftMark (dictionary.left ij.1)) (D.filtration.frozenMarkedRightOrbit Fmark.filtration (fullTaggedVariableWeight (X := X) J) sectionMap hSectionFilt reset.rightMark (dictionary.right ij.2)) x source)
    {outputCost outputMass outputScore : ℝ}
    (recurse : ∀ ij : (Fin d → Fin (dictionary.grid + 1)) × Fin dictionary.rightCount,
      ∀ lowerProblem : AllocatedExternalCandidateProblem (E := E) A Qquot Fquot.filtration
        (Dref.topQuotientMarkedMap Fref (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) (D.refilteredMarkedMap_mem_layer Fmark φ hφ W Dref hDref Fref hFref)) (Fref.topQuotientOrbit Fquot hFquot (factors.markedMiddleOn Fref hFref))
        ((P₀.withKeep keep hkeep).refilteredQuotientObservable A Fmark φ hφ W Dref Fref Qquot (D.filtration.frozenMarkedLeftOrbit Fmark.filtration (fullTaggedVariableWeight (X := X) J) sectionMap hSectionFilt reset.leftMark (dictionary.left ij.1)) (D.filtration.frozenMarkedRightOrbit Fmark.filtration (fullTaggedVariableWeight (X := X) J) sectionMap hSectionFilt reset.rightMark (dictionary.right ij.2)) (factors.markedMiddleOn Fref hFref) K)
        weight (finiteFreezingRecursiveParameter C p) (Real.exp (-(finiteFreezingRecursiveParameter C p))) (Real.exp (-(finiteFreezingRecursiveParameter C p))),
        Nonempty (lowerProblem.Conclusion outputCost outputMass outputScore)) :
    Nonempty (P₀.Conclusion outputCost outputMass outputScore) := by
  let localLeftMark (z : (P₀.withKeep keep hkeep).productive) :=
    Fmark.filtration.weightedAdaptedRealChartHom (fullTaggedVariableWeight J)
      (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1)
      (integerSampledRealChart ((P₀.withKeep keep hkeep).chart z).integerChart)
      ((P₀.withKeep keep hkeep).chart z).integerChart_support factors.left
  let localRightMark (z : (P₀.withKeep keep hkeep).productive) :=
    Fmark.filtration.weightedAdaptedRealChartHom (fullTaggedVariableWeight J)
      (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1)
      (integerSampledRealChart ((P₀.withKeep keep hkeep).chart z).integerChart)
      ((P₀.withKeep keep hkeep).chart z).integerChart_support factors.right
  have hrightGrid (z : (P₀.withKeep keep hkeep).productive) :
      Fmark.filtration.PolynomialRationalGrid c
        (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1)
        denominator (localRightMark z) :=
    Fmark.filtration.polynomialRationalGrid_integerChart c
      (fullTaggedVariableWeight J) (fun _ => 1)
      ((P₀.withKeep keep hkeep).chart z).integerChart
      ((P₀.withKeep keep hkeep).chart z).integerChart_support
      denominator factors.right hgrid
  exact P₀.conclusion_of_uniform_dictionary_successor Fmark φ hφ keep hkeep W Dref hDref Fref
    (factors.markedMiddleOn Fref hFref) (reset.candidate Dref hDref Fref hFref)
    sectionMap hSectionFilt c reset.leftMark reset.rightMark reset.localLeft reset.localRight
    localLeftMark localRightMark (reset.candidate_factor Dref hDref Fref hFref)
    reset.projection_left reset.projection_right
    (fun z u _ => reset.left_mark_values z u) (fun z u _ => reset.right_mark_values z u)
    tests htests hσ1 H hH hchart hsmall hp hFref Qquot hQquot Fquot hFquot K
    C hp0 hC dictionary reset.slow_left hslowMark reset.grid_right hrightGrid
    hdensity hfloor hBweight hBobs hLip hweight hnorm hlip hweightCap hobsCap hlipCap hscoreInput
    hcostInput hdensityInput hbudgetLog0 hbudgetLog hcount hmassLog hmassInput
    hsection dw hdb ν hF hW hsurj hξ1 hrecovery recurse

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedExternalCandidateSelectedDescentRegularity
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold
open NilpotentLieBCHGroup
open scoped TensorProduct

variable {L σ τ : Type*} [LieRing L] [LieAlgebra ℚ L] {s d t n : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ} {v : τ → ℕ}

theorem Niltest.nativeQuotient_observable_sub_norm_le
    (T : D.Niltest w) (U : D.Niltest v)
    (I : LieIdeal ℚ L) (htop : I.toSubmodule ≤ D.filtration.layer s)
    (Q : RationalFilteredNilmanifold (L ⧸ I) t n) (f g : Q.Space → ℂ)
    (hf : ∀ x : D.RealGroup, f (QuotientGroup.mk
      (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
        (hM := Q.filtration.lowerCentralSeries_eq_bot) (lieQuotientMap I) x)) =
      (T.kernelProjection I.toSubmodule htop).observable (QuotientGroup.mk x))
    (hg : ∀ x : D.RealGroup, g (QuotientGroup.mk
      (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
        (hM := Q.filtration.lowerCentralSeries_eq_bot) (lieQuotientMap I) x)) =
      (U.kernelProjection I.toSubmodule htop).observable (QuotientGroup.mk x))
    {η : ℝ} (hTU : ∀ x, ‖T.observable x - U.observable x‖ ≤ η) :
    ∀ x : Q.Space, ‖f x - g x‖ ≤ η := by
  intro q
  induction q using Quotient.inductionOn with
  | h q =>
    obtain ⟨x, hx⟩ := LinearMap.lTensor_surjective ℝ (lieQuotientMap_surjective I) q.coord
    let z : D.RealGroup := ⟨x⟩
    have hz : realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
        (hM := Q.filtration.lowerCentralSeries_eq_bot) (lieQuotientMap I) z = q :=
      NilpotentLieBCHGroup.ext hx
    have hfz := hf z
    have hgz := hg z
    rw [hz] at hfz hgz
    rw [hfz, hgz]
    exact T.kernelProjection_observable_sub_norm_le U I.toSubmodule htop hTU
      (QuotientGroup.mk z)

theorem nativeQuotient_member_external_net {A C : Type*}
    (T : A → D.Niltest w) (representative : C → A)
    (I : LieIdeal ℚ L) (htop : I.toSubmodule ≤ D.filtration.layer s)
    (Q : RationalFilteredNilmanifold (L ⧸ I) t n) (f : A → Q.Space → ℂ)
    (hrec : ∀ a (x : D.RealGroup), f a (QuotientGroup.mk
      (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
        (hM := Q.filtration.lowerCentralSeries_eq_bot) (lieQuotientMap I) x)) =
      ((T a).kernelProjection I.toSubmodule htop).observable (QuotientGroup.mk x))
    {η : ℝ} (hnet : ∀ a, ∃ i, ∀ x,
      ‖(T a).observable x - (T (representative i)).observable x‖ ≤ η) :
    ∀ a, ∃ i, ∀ x : Q.Space, ‖f a x - f (representative i) x‖ ≤ η := by
  intro a
  obtain ⟨i, hi⟩ := hnet a
  exact ⟨i, (T a).nativeQuotient_observable_sub_norm_le (T (representative i))
    I htop Q (f a) (f (representative i)) (hrec a) (hrec (representative i)) hi⟩

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

noncomputable def nativeInvariantFamilyDescentExponent (t : ℕ) : ℕ :=
  Classical.choose (exists_idealInvariant_niltest_budget.{0, 0} t)

theorem nativeInvariantFamilyDescentExponent_ge_two (t : ℕ) :
    2 ≤ nativeInvariantFamilyDescentExponent t :=
  (Classical.choose_spec (exists_idealInvariant_niltest_budget.{0, 0} t)).1

end Erdos3.RationalFilteredNilmanifold

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
    {I E J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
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
    {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d t : ℕ} {D : RationalFilteredNilmanifold L s d}
    {Fmark : NilpotentLieFiltration M t} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalCandidateProblem.PrecenterKernelSelection

variable {cost massThreshold scoreThreshold p q : ℝ}
    {P : AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold}
    {T : (X → ℤ) → D.Niltest (fullTaggedVariableWeight (X := X) J)}
    {early : ExternalFamilyPrecenterProjectionData T p q}
    {top : Submodule ℚ L} {htop : top ≤ D.filtration.layer s}
    {hpos : 0 < A.law.mass P.productive}
    (selected : P.PrecenterKernelSelection early top htop hpos)

theorem exists_native_descent
    (ideal : LieIdeal ℚ L)
    (hkernel : ideal.toSubmodule = frequencyCodeKernel top early.eta selected.code)
    (hI : D.filtration.layer (s + 1) ≤ ideal.toSubmodule)
    {dQ : ℕ} (Q : RationalFilteredNilmanifold (L ⧸ ideal) s dQ)
    [TopologicalSpace (ℝ ⊗[ℚ] (L ⧸ ideal))]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ ideal))]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] (L ⧸ ideal))] [T2Space (ℝ ⊗[ℚ] (L ⧸ ideal))]
    (hQF : Q.filtration = D.filtration.quotientLie ideal hI)
    (hQL : Q.lattice = D.lattice.map (D.filtration.quotientStepHom ideal hI))
    (pDesc : ℝ) (hpDesc : 0 ≤ pDesc) (hqDesc : q ≤ pDesc)
    (hQ : Q.GeometryComplexityLE pDesc)
    (hmap : ∀ i j, rationalLogHeight (Q.basis.repr (lieQuotientMap ideal (D.basis j)) i) ≤ pDesc) :
    ∃ descended : (X → ℤ) → Q.Niltest (fullTaggedVariableWeight (X := X) J),
      (∀ x, (descended x).orbit =
        D.idealQuotientOrbit ideal hI Q hQF (selected.tests x).orbit) ∧
      (∀ x, (descended x).UnitIntervalValued) ∧
      (∀ x y, ‖(descended x).observable y‖ ≤ 1) ∧
      (∀ x, (descended x).ComplexityLE
        ((pDesc + 2) ^ RationalFilteredNilmanifold.nativeInvariantFamilyDescentExponent s)) ∧
      (∀ x, letI := Q.metricSpace;
        LipschitzWith
          ⟨Real.exp ((pDesc + 2) ^ RationalFilteredNilmanifold.nativeInvariantFamilyDescentExponent s),
            Real.exp_nonneg _⟩ (descended x).observable) ∧
      (∀ x (g : D.RealGroup), (descended x).observable (QuotientGroup.mk
        (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
          (hM := Q.filtration.lowerCentralSeries_eq_bot) (lieQuotientMap ideal) g)) =
          (selected.tests x).observable (QuotientGroup.mk g)) ∧
      (∀ x y η, (∀ z, ‖(T x).observable z - (T y).observable z‖ ≤ η) →
        ∀ z, ‖(descended x).observable z - (descended y).observable z‖ ≤ η) ∧
      ∀ entropy : ℝ → ℝ,
        (∀ η : ℝ, 0 < η → η ≤ 1 → ∃ n : ℕ, (n : ℝ) ≤ entropy η ∧
          ∃ rep : Fin n → {x : X → ℤ // x ∈ integerBox N},
            ∀ x ∈ integerBox N, ∃ i, ∀ y,
              ‖(T x).observable y - (T (rep i).val).observable y‖ ≤ η) →
        ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ n : ℕ, (n : ℝ) ≤ entropy η ∧
          ∃ rep : Fin n → {x : X → ℤ // x ∈ integerBox N},
            ∀ x ∈ integerBox N, ∃ i, ∀ y,
              ‖(descended x).observable y - (descended (rep i).val).observable y‖ ≤ η := by
  classical
  have hinvariant (x : X → ℤ) (g : D.RealGroup)
      (hg : g.coord ∈ ideal.toSubmodule.baseChange ℝ) (y : D.Space) :
      (selected.tests x).observable (g • y) = (selected.tests x).observable y := by
    apply selected.invariant x g _ y
    simpa only [hkernel] using hg
  have hex (x : X → ℤ) := (Classical.choose_spec
    (RationalFilteredNilmanifold.exists_idealInvariant_niltest_budget.{0, 0} s)).2
    D ideal hI Q hQF hQL (selected.tests x)
    pDesc hpDesc ((selected.test_bounds x).2.1.mono hqDesc) hQ hmap (hinvariant x)
  choose descended horbit hnorm hcomplex hrecovery heval hunit using hex
  have hpositive (x : X → ℤ) : (descended x).UnitIntervalValued :=
    hunit x (selected.test_bounds x).1
  have htopIdeal : ideal.toSubmodule ≤ D.filtration.layer s := by
    rw [hkernel]
    exact (finiteFrequencyKernel_le top _ _).trans htop
  have hrecOriginal (x : X → ℤ) (g : D.RealGroup) :
      (descended x).observable (QuotientGroup.mk
        (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
          (hM := Q.filtration.lowerCentralSeries_eq_bot) (lieQuotientMap ideal) g)) =
        ((T x).kernelProjection ideal.toSubmodule htopIdeal).observable (QuotientGroup.mk g) := by
    rw [hrecovery, selected.identity]
    congr 2
    exact hkernel.symm
  have hcontract (x y : X → ℤ) (η : ℝ)
      (hxy : ∀ z, ‖(T x).observable z - (T y).observable z‖ ≤ η) :
      ∀ z, ‖(descended x).observable z - (descended y).observable z‖ ≤ η :=
    (T x).nativeQuotient_observable_sub_norm_le (T y) ideal htopIdeal Q
      (descended x).observable (descended y).observable (hrecOriginal x) (hrecOriginal y) hxy
  refine ⟨descended, horbit, hpositive, fun x y => (hpositive x).norm_le_one y,
    hcomplex, ?_, hrecovery, hcontract, ?_⟩
  · intro x
    let := Q.metricSpace
    apply (descended x).lipschitz.weaken
    change ((descended x).lipBound : ℝ) ≤
      Real.exp ((pDesc + 2) ^ RationalFilteredNilmanifold.nativeInvariantFamilyDescentExponent s)
    unfold RationalFilteredNilmanifold.nativeInvariantFamilyDescentExponent
    have h := (descended x).observable_budget (hcomplex x)
    linarith [(descended x).normBound.coe_nonneg]
  · intro entropy hnet η hη hη1
    obtain ⟨n, hn, rep, hrep⟩ := hnet η hη hη1
    refine ⟨n, hn, rep, ?_⟩
    intro x hx
    obtain ⟨i, hi⟩ := hrep x hx
    exact ⟨i, hcontract x (rep i).val η hi⟩

end AllocatedExternalCandidateProblem.PrecenterKernelSelection
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.NativeExternalKernelQuotientTransfer
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup
open scoped TensorProduct NNReal

theorem exists_external_kernelProjection_native_descent (t : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L σ X : Type*} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {s d n : ℕ} (D : RationalFilteredNilmanifold L s d) (I : LieIdeal ℚ L)
      [TopologicalSpace (ℝ ⊗[ℚ] (L ⧸ I))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ I))]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] (L ⧸ I))] [T2Space (ℝ ⊗[ℚ] (L ⧸ I))]
      (hI : D.filtration.layer (t + 1) ≤ I.toSubmodule)
      (Q : RationalFilteredNilmanifold (L ⧸ I) t n)
      (hQF : Q.filtration = D.filtration.quotientLie I hI)
      (_hQL : Q.lattice = D.lattice.map (D.filtration.quotientStepHom I hI))
      (htop : I.toSubmodule ≤ D.filtration.layer s)
      {w : σ → ℕ} (tests : X → D.Niltest w) (p : ℝ),
      0 ≤ p → (∀ x, (tests x).ComplexityLE p) →
      (∀ x, (tests x).UnitIntervalValued) → Q.GeometryComplexityLE p →
      (∀ i j, rationalLogHeight (Q.basis.repr (lieQuotientMap I (D.basis j)) i) ≤ p) →
      ∃ descended : X → Q.Niltest w,
        (∀ x, (descended x).orbit = D.quotientOrbit I hI Q hQF (tests x).orbit) ∧
        (∀ x, (descended x).normBound = (tests x).normBound) ∧
        (∀ x, (descended x).UnitIntervalValued) ∧
        (∀ x, (descended x).ComplexityLE ((p + 2) ^ C)) ∧
        (∀ x, ((descended x).lipBound : ℝ) ≤ Real.exp ((p + 2) ^ C)) ∧
        (∀ x (g : D.RealGroup), (descended x).observable (QuotientGroup.mk
          (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
            (hM := Q.filtration.lowerCentralSeries_eq_bot) (lieQuotientMap I) g)) =
          ((tests x).kernelProjection I.toSubmodule htop).observable (QuotientGroup.mk g)) ∧
        (∀ x z, (descended x).eval z = ((tests x).kernelProjection I.toSubmodule htop).eval z) ∧
        (∀ x y η, (∀ z, ‖(tests x).observable z - (tests y).observable z‖ ≤ η) →
          ∀ q, ‖(descended x).observable q - (descended y).observable q‖ ≤ η) := by
  obtain ⟨C, hC, hdescent⟩ := exists_idealInvariant_niltest_budget t
  refine ⟨C, hC, ?_⟩
  intro L σ X _ _ _ _ _ _ s d n D I _ _ _ _ hI Q hQF hQL htop w tests p
    hp htests hunit hQ he
  have hex (x : X) := hdescent D I hI Q hQF hQL
    ((tests x).kernelProjection I.toSubmodule htop) p hp
    ((tests x).kernelProjection_complexity I.toSubmodule htop (htests x)) hQ he
    (fun z hz y => (tests x).kernelProjection_invariant I.toSubmodule htop z hz y)
  choose descended horbit hnorm hcomplex hrec heval hpos using hex
  have hpositive (x : X) : (descended x).UnitIntervalValued :=
    hpos x ((tests x).kernelProjection_unitInterval I.toSubmodule htop (hunit x))
  refine ⟨descended, horbit, hnorm, hpositive, hcomplex, ?_, hrec, heval, ?_⟩
  · intro x
    have hb := (descended x).observable_budget (hcomplex x)
    linarith [(descended x).normBound.coe_nonneg]
  · intro x y η hxy
    exact Niltest.nativeQuotient_observable_sub_norm_le
      (tests x) (tests y) I htop Q (descended x).observable (descended y).observable
      (hrec x) (hrec y) hxy

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold
open VectorPolynomial NilpotentLieFiltration
open scoped TensorProduct NNReal

theorem exists_external_kernel_quotient_transfer (t : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L σ X : Type*} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {s d n : ℕ} (D : RationalFilteredNilmanifold L s d) (I : LieIdeal ℚ L)
      [TopologicalSpace (ℝ ⊗[ℚ] (L ⧸ I))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ I))]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] (L ⧸ I))] [T2Space (ℝ ⊗[ℚ] (L ⧸ I))]
      (hI : D.filtration.layer (t + 1) ≤ I.toSubmodule)
      (Q : RationalFilteredNilmanifold (L ⧸ I) t n)
      (_hQF : Q.filtration = D.filtration.quotientLie I hI)
      (_hQL : Q.lattice = D.lattice.map (D.filtration.quotientStepHom I hI))
      (_htop : I.toSubmodule ≤ D.filtration.layer s)
      {w : σ → ℕ} (tests : X → D.Niltest w) (p : ℝ),
      0 ≤ p → (∀ x, (tests x).ComplexityLE p) →
      (∀ x, (tests x).UnitIntervalValued) → Q.GeometryComplexityLE p →
      (∀ i j, rationalLogHeight (Q.basis.repr (lieQuotientMap I (D.basis j)) i) ≤ p) →
      ∃ descended : X → Q.Niltest w,
        (∀ x, (descended x).UnitIntervalValued) ∧
        (∀ x, (descended x).ComplexityLE ((p + 2) ^ C)) ∧
        (∀ x y η, (∀ z, ‖(tests x).observable z - (tests y).observable z‖ ≤ η) →
          ∀ q, ‖(descended x).observable q - (descended y).observable q‖ ≤ η) ∧
        ∀ {M Ω J : Type*} [LieRing M] [LieAlgebra ℚ M] [Fintype Ω] [Fintype J]
          {u : ℕ} (G : NilpotentLieFiltration M u) (φ : L →ₗ⁅ℚ⁆ M)
          (hker : ∀ x ∈ I, φ x = 0)
          (q : Q.filtration.realification.PolynomialOrbit w)
          (marked : G.realification.PolynomialOrbit w),
          map ((realificationLieHom (quotientInducedMark I φ hker)).toLinearMap.restrictScalars ℚ)
            q.log = marked.log →
          ∀ (outer : FiniteProbabilityWeights Ω) (H : Finset Ω), 0 < outer.mass H →
          ∀ (localLaw : Ω → FiniteProbabilityWeights J)
            (physical : Ω → J → X) (point : Ω → J → σ → ℤ) (weight : X → ℂ)
            {B δ : ℝ}, 0 < B → 0 < δ →
            (∀ a ∈ H, ∀ j, ‖weight (physical a j)‖ ≤ B) →
            (∀ a ∈ H, δ ≤ ((localLaw a).complexMean (fun j => weight (physical a j) *
              ((descended (physical a j)).withOrbit q).eval (point a j))).re) →
          ∃ restored : D.filtration.realification.PolynomialOrbit w,
            map (realLieHomToRat (realificationLieHom φ)).toLinearMap restored.log = marked.log ∧
            (∀ x, ((tests x).withOrbit restored).observable = (tests x).observable ∧
              ((tests x).withOrbit restored).UnitIntervalValued ∧
              ∀ p', ((tests x).withOrbit restored).ComplexityLE p' ↔ (tests x).ComplexityLE p') ∧
            ∃ H' : Finset Ω, H' ⊆ H ∧ 0 < outer.mass H' ∧
              δ / (2 * B) * outer.mass H ≤ outer.mass H' ∧
              ∀ a ∈ H', δ / 2 ≤ ((localLaw a).complexMean (fun j => weight (physical a j) *
                ((tests (physical a j)).withOrbit restored).eval (point a j))).re := by
  obtain ⟨C, hC, hdescent⟩ := exists_external_kernelProjection_native_descent t
  refine ⟨C, hC, ?_⟩
  intro L σ X _ _ _ _ _ _ s d n D I _ _ _ _ hI Q hQF hQL htop w tests p
    hp htests hunit hQ he
  obtain ⟨descended, _, _, hpositive, hcomplex, _, hrec, _, hcontraction⟩ :=
    hdescent D I hI Q hQF hQL htop tests p hp htests hunit hQ he
  refine ⟨descended, hpositive, hcomplex, hcontraction, ?_⟩
  intro M Ω J _ _ _ _ u G φ hker q marked hmark outer H hH localLaw physical point weight
    B δ hB hδ hweight hscore
  exact D.exists_external_marked_quotient_restoration I hI Q hQF G φ hker htop
    tests hunit (fun x => (descended x).observable) hrec q marked hmark
    outer H hH localLaw physical point weight hB hδ hweight hscore

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.PreparedFiniteForwardFrontProfileBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open AllocatedExternalCandidateProblem

theorem exists_preparedFiniteForwardFrontProfile_budget (e : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (A : ℕ), C ≤ A →
      ∀ (stageCountConstant : ℕ → ℕ) {x p gainLog stageLog : ℝ},
      0 ≤ x → p ∈ Set.Icc 0 x → gainLog ∈ Set.Icc 0 x → stageLog ∈ Set.Icc 0 x →
      2 * p + 3 ≤ preparedFiniteForwardWork A stageCountConstant 0 x ∧
      positiveKernelPreparationParameter (2 * p) ≤
        preparedFiniteForwardWork A stageCountConstant 0 x ∧
      positiveKernelMarkovPrecisionParameter (2 * p) e ≤
        preparedFiniteForwardModelPrecision A stageCountConstant 0 x gainLog stageLog := by
  obtain ⟨K, _, hparameters⟩ := exists_positiveKernelPreparationParameters_bound e
  let Q : Polynomial ℕ := (2 * Polynomial.X + Polynomial.C K) ^ K
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget Q
  refine ⟨C, hC, ?_⟩
  intro A hCA stageCountConstant x p gainLog stageLog hx hp hg hs
  have hp2 : 0 ≤ 2 * p := mul_nonneg (by norm_num) hp.1
  have hparameters' := hparameters (2 * p) hp2
  have hscaled : (2 * p + K) ^ K ≤ (2 * x + K) ^ K :=
    pow_le_pow_left₀ (add_nonneg hp2 (Nat.cast_nonneg K))
      (add_le_add (mul_le_mul_of_nonneg_left hp.2 (by norm_num)) le_rfl) K
  have hpoly : (2 * x + K) ^ K ≤ (x + C) ^ C := by
    simpa [Q, Polynomial.eval₂_pow] using hbudget x hx
  have hwork : (2 * p + K) ^ K ≤ preparedFiniteForwardWork A stageCountConstant 0 x :=
    hscaled.trans (hpoly.trans
      (preparedFiniteForward_shiftedPower_le_work A C stageCountConstant 0
        (hC.trans hCA) hCA hx))
  have hmodel : preparedFiniteForwardWork A stageCountConstant 0 x ≤
      preparedFiniteForwardModelPrecision A stageCountConstant 0 x gainLog stageLog := by
    simp only [preparedFiniteForwardModelPrecision, preparedFiniteForwardPrefixLog,
      Finset.range_zero, Finset.sum_empty, zero_add]
    linarith only [hg.1, hs.1]
  exact ⟨hparameters'.1.trans hwork, hparameters'.2.1.trans hwork,
    hparameters'.2.2.2.2.trans (hwork.trans hmodel)⟩

noncomputable def preparedFiniteForwardFrontProfileExponent (e : ℕ) : ℕ :=
  Classical.choose (exists_preparedFiniteForwardFrontProfile_budget e)

theorem preparedFiniteForwardFrontProfileExponent_two_le (e : ℕ) :
    2 ≤ preparedFiniteForwardFrontProfileExponent e :=
  (Classical.choose_spec (exists_preparedFiniteForwardFrontProfile_budget e)).1

theorem preparedFiniteForwardFrontProfile_bounds (e A : ℕ)
    (stageCountConstant : ℕ → ℕ) {x p gainLog stageLog : ℝ}
    (hA : preparedFiniteForwardFrontProfileExponent e ≤ A)
    (hx : 0 ≤ x) (hp : p ∈ Set.Icc 0 x)
    (hg : gainLog ∈ Set.Icc 0 x) (hs : stageLog ∈ Set.Icc 0 x) :
    2 * p + 3 ≤ preparedFiniteForwardWork A stageCountConstant 0 x ∧
    positiveKernelPreparationParameter (2 * p) ≤
      preparedFiniteForwardWork A stageCountConstant 0 x ∧
    positiveKernelMarkovPrecisionParameter (2 * p) e ≤
      preparedFiniteForwardModelPrecision A stageCountConstant 0 x gainLog stageLog :=
  (Classical.choose_spec (exists_preparedFiniteForwardFrontProfile_budget e)).2
    A hA stageCountConstant hx hp hg hs

theorem preparedFiniteForwardFrontProfile_slice_bound (Cslice : ℕ)
    {x p : ℝ} (hCslice : 1 ≤ Cslice) (hx : 0 ≤ x) (hp : p ≤ x) :
    p ≤ (x + Cslice) ^ Cslice := by
  have hC : (1 : ℝ) ≤ Cslice := by exact_mod_cast hCslice
  have hbase : 1 ≤ x + Cslice := by linarith only [hx, hC]
  apply hp.trans
  apply (le_add_of_nonneg_right (Nat.cast_nonneg Cslice)).trans
  simpa only [pow_one] using pow_le_pow_right₀ hbase hCslice

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AllocatedCertifiedAffinePhysicalSlowBound
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration _root_.MvPolynomial _root_.OAI.MvPolynomial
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
    {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d t : ℕ} {D : RationalFilteredNilmanifold L s d}
    {Fmark : NilpotentLieFiltration M t} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalCandidateProblem.CertifiedAffineRefinement

variable {cost massThreshold scoreThreshold : ℝ}
    {P : AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold}
    {K : Set ((X ⊕ (Σ j, J j)) → ℝ)} {pAffine : ℝ}
    (C : P.CertifiedAffineRefinement K pAffine)

local notation "wt" => fullTaggedVariableWeight (X := X) J

noncomputable def globalChart :
    (X ⊕ (Σ j, J j)) → MvPolynomial (X ⊕ (Σ j, J j)) ℝ :=
  fullTaggedAffineMapChart J (fullTaggedRealMatrixProjection J C.projection) C.translate

noncomputable def slowChart :
    (X ⊕ (Σ j, J j)) → MvPolynomial (X ⊕ (Σ j, J j)) ℝ :=
  fullTaggedSlowProjectionChart J (fullTaggedRealMatrixProjection J C.projection)
    (fun i => (N i : ℝ)) poly (fun j => (P.centerLift j).val)

noncomputable def commonDenominator : ℕ := ∏ j, C.denominator j

theorem globalChart_support (i : X ⊕ (Σ j, J j)) :
    C.globalChart i ∈ weightedSupportLE wt (wt i) :=
  fullTaggedAffineMapChart_support J _ _ i

theorem slowChart_support
    (hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (i : X ⊕ (Σ j, J j)) :
    C.slowChart i ∈ weightedSupportLE wt (wt i) :=
  fullTaggedSlowProjectionChart_support J _ _ poly hpoly _ i

theorem globalChart_top (i : X ⊕ (Σ j, J j)) :
    weightedHomogeneousComponent wt (wt i) (C.globalChart i) =
      fullTaggedLinearMapChart J (fullTaggedRealMatrixProjection J C.projection) i :=
  fullTaggedAffineMapChart_top J _ _ i

theorem slowChart_top (i : X ⊕ (Σ j, J j)) :
    weightedHomogeneousComponent wt (wt i) (C.slowChart i) =
      aeval (fun a => weightedHomogeneousComponent wt (wt a) (C.globalChart a))
        (normalizedRealPolynomialChart (fun x => (N x : ℝ))
          (fullTaggedMajorTopCoordinates J poly) i) := by
  simp only [C.globalChart_top]
  exact fullTaggedSlowProjectionChart_top J _ _ poly _ i

theorem globalChart_top_mem (x : X ⊕ (Σ j, J j) → ℝ) :
    (fun i => MvPolynomial.eval x
      (weightedHomogeneousComponent wt (wt i) (C.globalChart i))) ∈ K := by
  apply fullTaggedAffineMapChart_top_mem_set J _ _
    (fun j => realRationalCoordinateSpan (C.space j)) _ K _ x
  · intro j y
    rw [← C.range_eq j]
    exact LinearMap.mem_range_self _ y
  · intro y hy
    rw [C.constraint]
    exact hy

theorem commonDenominator_pos : 0 < C.commonDenominator :=
  Finset.prod_pos (fun j _ => C.denominator_pos j)

theorem commonDenominator_bound :
    (C.commonDenominator : ℝ) ≤
      Real.exp ((m : ℝ) * certifiedAffineCenterBudget pAffine) := by
  rw [commonDenominator, Nat.cast_prod]
  calc
    _ ≤ ∏ _j : Fin m, Real.exp (certifiedAffineCenterBudget pAffine) :=
      Finset.prod_le_prod₀ (fun j _ => Nat.cast_nonneg _) (fun j _ => C.denominator_bound j)
    _ = _ := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.exp_nat_mul]

theorem globalChart_top_grid (v : X ⊕ (Σ j, J j)) :
    realPolynomialCoefficientGrid C.commonDenominator
      (weightedHomogeneousComponent wt (wt v) (C.globalChart v)) := by
  rw [C.globalChart_top]
  apply fullTaggedLinearMapChart_coefficientGrid J
    (fullTaggedRealMatrixProjection J C.projection) C.commonDenominator
  intro j i a
  obtain ⟨z, hz⟩ := C.projection_grid j i a
  have hdiv : C.denominator j ∣ C.commonDenominator :=
    Finset.dvd_prod_of_mem C.denominator (Finset.mem_univ j)
  obtain ⟨k, hk⟩ := hdiv
  refine ⟨(k : ℤ) * z, ?_⟩
  have hentry : fullTaggedRealMatrixProjection J C.projection j (Pi.single a 1) i =
      (C.projection j i a : ℝ) := by
    change (Matrix.mulVecLin (fun (i a : J j) => (C.projection j i a : ℝ)))
      (Pi.single a (1 : ℝ)) i = (C.projection j i a : ℝ)
    exact congrFun (Matrix.mulVec_single_one
      (fun (i a : J j) => (C.projection j i a : ℝ)) a) i
  rw [hentry, hk, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, ← hz]
  ring

end AllocatedExternalCandidateProblem.CertifiedAffineRefinement
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators Classical TensorProduct
attribute [local irreducible] weightedAdaptedRealChartHom realPolynomialSymbolHom
  symbolPointwiseSubalgebra realificationLieSubalgebra PolynomialRationalGrid PolynomialSlowBound

set_option maxHeartbeats 950000 in
theorem exists_allocatedCertifiedAffineFamilyReset (s a : ℕ) :
    ∃ Ccompare Cf Cnative : ℕ, 2 ≤ Ccompare ∧ 2 ≤ Cf ∧ 2 ≤ Cnative ∧
    ∀ {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
      {I E J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
      {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ i, Fintype (B i)]
      {U : ∀ j, Submodule ℝ (J j → ℝ)}
      {btag : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
      {Rad σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U btag Rad σ}
      {hb : ∀ j, span ℤ (Set.range (btag j)) = projectedIntegerLattice (euclideanSubspace (U j))}
      {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
      {hRad : ∀ j, 0 < Rad j} {hσ : ∀ j, 0 < σ j}
      {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
      {hm : ∀ j e, coefficients (poly j) e ∈ U j}
      {τ narrow : ℝ} {stride : X → ℕ}
      {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
      {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
      [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
      {sampler : AllocatedExternalCandidateSampler B U btag S hb o hRad hσ N poly hm τ narrow stride cells center}
      {L M κ ξ μ χ : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
      [Fintype κ] [Fintype ξ] [Fintype μ] [Fintype χ]
      {d f : ℕ} (D : RationalFilteredNilmanifold L (s + 1) d)
      (Fmark : RationalFilteredNilmanifold M (s + 1) f)
      (φ : L →ₗ⁅ℚ⁆ M)
      (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.filtration.layer j)
      (ω : Fin d → ℕ)
      (hD : ∀ j, D.filtration.layer j = span ℚ (D.basis '' {i | j ≤ ω i}))
      (bF : Basis κ ℚ M) (ν : κ → ℕ)
      (hF : ∀ j, Fmark.filtration.layer j = span ℚ (bF '' {i | j ≤ ν i})),
      (∀ j, ∀ y ∈ Fmark.filtration.layer j, ∃ x ∈ D.filtration.layer j, φ x = y) →
    ∀ (keep : LayerSamplerVariables G I n B → Prop),
    ∀ (bk : Basis ξ ℚ (LinearMap.ker φ.toLinearMap))
      (W : LieSubalgebra ℚ D.filtration.AssociatedGraded) (v : μ → D.filtration.AssociatedGraded),
      BasisGradedSubmodule (D.filtration.associatedGradedBasis D.basis ω hD) ω W.toSubmodule →
      Submodule.span ℚ (Set.range v) = W.toSubmodule →
    ∀ (vg : χ → Fmark.filtration.PolynomialSymbol (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1)),
      Submodule.span ℚ (Set.range vg) =
        (Fmark.filtration.symbolPointwiseSubalgebra bF ν hF (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1)
          (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))).toSubmodule →
    ∀ [Fintype (SymbolBasisIndex (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1) ω)]
      [Fintype (SymbolBasisIndex (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1) ν)]
      (H l nFinal : ℕ) (pMap pNative : ℝ),
      1 ≤ H → 0 < l → 0 < nFinal → 0 ≤ pMap → 0 ≤ pNative →
      (Fintype.card (SymbolBasisIndex (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1) ω) : ℝ) ≤ pMap →
      (Fintype.card (SymbolBasisIndex (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1) ν) : ℝ) ≤ pMap →
      (H : ℝ) ≤ Real.exp pMap → ((l * nFinal : ℕ) : ℝ) ≤ Real.exp pMap →
      Real.exp ((pMap + 2) ^ 4) ≤ Real.exp pNative →
      (d : ℝ) ≤ pNative → (Fintype.card κ : ℝ) ≤ pNative →
      (Fintype.card ξ : ℝ) ≤ pNative → (Fintype.card μ : ℝ) ≤ pNative →
      (Fintype.card χ : ℝ) ≤ pNative → (Fintype.card {i : LayerSamplerVariables G I n B // keep i} : ℝ) ≤ pNative →
      (H : ℝ) ≤ Real.exp pNative →
      (∀ i j k, RationalHeightLE (D.basis.repr ⁅D.basis i, D.basis j⁆ k) H) →
      (∀ i j k, RationalHeightLE (bF.repr ⁅bF i, bF j⁆ k) H) →
      (∀ i j, RationalHeightLE (D.basis.repr (bk j : L) i) H) →
      (∀ k i, RationalHeightLE (bF.repr (φ (D.basis i)) k) H) →
      (∀ j i, RationalHeightLE ((D.filtration.associatedGradedBasis D.basis ω hD).repr (v j) i) H) →
      (∀ i z, RationalHeightLE
        ((Fmark.filtration.polynomialSymbolBasis bF ν hF (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1)).repr (vg i) z) H) →
    ∃ mMap mReset : ℕ, 0 < mMap ∧ (mMap : ℝ) ≤ Real.exp ((pMap + 2) ^ 4) ∧
      l * nFinal ∣ mMap ∧ 0 < mReset ∧
      (mReset : ℝ) ≤ Real.exp ((markedNativeLiftInput
        (fullMarkedNativeInput (s + 1) a Cf pNative) + Cnative) ^ Cnative) ∧ mMap ∣ mReset ∧
    ∀ (marked : Fmark.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J))
      (observable : (X → ℤ) → D.Space → ℂ) (weight : (X → ℤ) → ℂ)
      {cost massThreshold scoreThreshold : ℝ}
      (P : AllocatedExternalCandidateProblem (E := E) sampler D Fmark.filtration φ marked
        observable weight cost massThreshold scoreThreshold)
      {K : Set ((X ⊕ (Σ j, J j)) → ℝ)} {pAffine : ℝ}
      (affine : P.CertifiedAffineRefinement K pAffine)
      (hkeep : ∀ z : affine.refinement.problem.productive,
        (affine.refinement.problem.chart z).keep = keep)
      (EF RF : Fmark.filtration.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J))
      (factors : GlobalMarkedNativeFactors Fmark.filtration bF ν hF
        (fullTaggedVariableWeight J)
        (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))
        (Fmark.filtration.weightedAdaptedRealChartHom (fullTaggedVariableWeight J)
          (fullTaggedVariableWeight J) affine.globalChart affine.globalChart_support
          (Fmark.filtration.realification.polynomialOrbitCoordinates _ marked)) EF RF),
      Fmark.filtration.PolynomialRationalGrid bF (fullTaggedVariableWeight J) nFinal factors.right →
      (∀ z : affine.refinement.problem.productive,
        let C := affine.refinement.problem.chart z
        Fmark.filtration.PolynomialSlowBound bF (fun _ : C.Variables => 1)
          (fun i => (sampler.sides i.val : ℝ)) (Real.exp ((pNative + 2) ^ a))
          (Fmark.filtration.weightedAdaptedRealChartHom (fullTaggedVariableWeight J)
            (fun _ : C.Variables => 1) (integerSampledRealChart C.integerChart)
            C.integerChart_support factors.left)) →
      (∀ i : {i : LayerSamplerVariables G I n B // keep i},
        Real.exp ((pNative + Ccompare) ^ Ccompare) ≤ (sampler.sides i.val : ℝ)) →
    ∀ (q densityCost cutoff : ℝ),
      Real.exp q ≤ Real.exp ((pNative + 2) ^ a) →
      Real.exp ((pMap + 2) ^ 3 + q) ≤ Real.exp ((pNative + 2) ^ a) →
      (∀ z : affine.refinement.problem.productive,
        let C := affine.refinement.problem.chart z
        IsDenseCommonStrideBox (fun i : C.Variables => sampler.sides i.val)
          densityCost C.slice.integerPoints) →
      Real.exp densityCost * ((s + 1 + 1 : ℕ) : ℝ) ≤ cutoff →
      (∀ i, keep i → cutoff ≤ layerSamplerBox B U btag S i) →
      (∀ z : (affine.refinement.problem.withKeep keep hkeep).productive,
        D.filtration.HasCommonRefilteredOrbitFactors D.basis ω hD
          (fun i : {i : LayerSamplerVariables G I n B // keep i} => (sampler.sides i.val : ℝ))
          q l W (D.filtration.realification.polynomialOrbitCoordinates _
            ((affine.refinement.problem.withKeep keep hkeep).candidate z).orbit)) →
      Nonempty (AllocatedExternalGlobalNativeResetFamily Fmark φ hφ
        affine.refinement.problem keep hkeep W factors
        (Real.exp ((markedNativeLiftInput (fullMarkedNativeInput (s + 1) a Cf pNative)
          + Cnative) ^ Cnative)) mReset) := by
  classical
  obtain ⟨Ccompare, Cf, Cnative, hCcompare, hCf, hCnative, hreset⟩ :=
    exists_common_refiltered_globalMarked_family_reset (s + 1) a
  refine ⟨Ccompare, Cf, Cnative, hCcompare, hCf, hCnative, ?_⟩
  intro m G X _ _ I E J _ _ n B _ U btag Rad σ S hb o hRad hσ N poly hm
    τ narrow stride cells center _ sampler L M κ ξ μ χ _ _ _ _ _ _ _ _ d f
    D Fmark φ hφ ω hD bF ν hF hsurj keep bk W v hW hvspan vg hvgspan _ _
    H l nFinal pMap pNative hH hl hnFinal hpMap hpNative hsrc htgt hHmap hlmap hmabsorb
    hd hκ hξ hμ hχ hvars hHp hbracketD hbracketF hkernel hentries hv hvg
  obtain ⟨mMap, mReset, hmMap, hmMapBound, hdiv, hmReset, hmResetBound, hmMapReset, hrun⟩ :=
    hreset D.filtration Fmark.filtration φ hφ D.basis ω hD bF ν hF hsurj
      bk W v hW hvspan vg hvgspan H l nFinal pMap pNative hH hl hnFinal hpMap hpNative
      hsrc htgt hHmap hlmap hmabsorb (by simpa using hd) hκ hξ hμ hχ hvars hHp
      hbracketD hbracketF hkernel hentries hv hvg
  refine ⟨mMap, mReset, hmMap, hmMapBound, hdiv, hmReset, hmResetBound, hmMapReset, ?_⟩
  intro marked observable weight cost massThreshold scoreThreshold P K pAffine affine hkeep
    EF RF factors hgrid hslow hside q densityCost cutoff hq hqmap hdensity hcutoff hlong hcommon
  let Q := affine.refinement.problem.withKeep keep hkeep
  have hfixed (z : Q.productive) :=
    (affine.refinement.problem.chart z).withKeep_chart_fixed keep (hkeep z)
      affine.globalChart (affine.chart_fixed z)
  have hslow' (z : Q.productive) :=
    (affine.refinement.problem.chart z).withKeep_polynomialSlowBound keep (hkeep z)
      Fmark.filtration bF factors.left (Real.exp ((pNative + 2) ^ a)) (hslow z)
  have hmarked (z : Q.productive) := (Q.candidate z).formal_mark_group hφ (by
    simp only [max_self]
    apply (Q.chart z).slice_length_gt_of_dense_cutoff
      ((affine.refinement.problem.chart z).withKeep_dense keep (hkeep z) densityCost (hdensity z))
      (s + 1) hcutoff
    exact hlong)
  obtain ⟨left, middle, right, native, hfactors⟩ := hrun
    (fullTaggedVariableWeight J) affine.globalChart affine.globalChart_support
    (Fmark.filtration.realification.polynomialOrbitCoordinates _ marked) EF RF factors hgrid
    (fun _ : Q.productive => fun i : {i : LayerSamplerVariables G I n B // keep i} => (sampler.sides i.val : ℝ))
    (fun _ => q) (fun z => (Q.chart z).integerChart) (fun z => (Q.chart z).integerChart_support)
    (fun _ => hside) (fun _ => hq) (fun _ => hqmap) hfixed hslow'
    (fun z => D.filtration.realification.polynomialOrbitCoordinates _ (Q.candidate z).orbit)
    hmarked hcommon
  exact ⟨{
    localLeft := left
    localMiddle := middle
    localRight := right
    native := native
    source_factor := fun z => (hfactors z).1
    projection_left := fun z => (hfactors z).2.1
    projection_right := fun z => (hfactors z).2.2.1
    projection_middle := fun z => (hfactors z).2.2.2.1
    slow_left := fun z => (hfactors z).2.2.2.2.1
    grid_right := fun z => (hfactors z).2.2.2.2.2.1
    native_log := fun z => (hfactors z).2.2.2.2.2.2.1 }⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped TensorProduct BigOperators

attribute [local irreducible] weightedAdaptedRealChartHom realPolynomialSymbolHom
  realSymbolHomogeneousPullbackHom realChartSubstitute PolynomialRationalGrid PolynomialSlowBound
  CertifiedFullChartFiniteHistory.outer

set_option maxHeartbeats 950000 in
theorem exists_allocatedCertifiedAffineGlobalTerminal (t a : ℕ) :
    ∃ Ce Cr : ℕ, 2 ≤ Ce ∧ 2 ≤ Cr ∧
    ∀ {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
      {I E J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
      {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ i, Fintype (B i)]
      {U : ∀ j, Submodule ℝ (J j → ℝ)}
      {btag : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
      {Rad σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U btag Rad σ}
      {hb : ∀ j, span ℤ (Set.range (btag j)) = projectedIntegerLattice (euclideanSubspace (U j))}
      {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
      {hRad : ∀ j, 0 < Rad j} {hσ : ∀ j, 0 < σ j}
      {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
      {hm : ∀ j e, coefficients (poly j) e ∈ U j}
      {τ ξ : ℝ} {stride : X → ℕ}
      {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
      {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
      [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
      {sampler : AllocatedExternalCandidateSampler B U btag S hb o hRad hσ N poly hm τ ξ stride cells center}
      {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
      {s d : ℕ} {D : RationalFilteredNilmanifold L s d}
      {Fmark : NilpotentLieFiltration M t} {φ : L →ₗ⁅ℚ⁆ M}
      {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
      {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}
      {cost massThreshold scoreThreshold : ℝ}
      (P : AllocatedExternalCandidateProblem (E := E) sampler D Fmark φ marked observable weight
        cost massThreshold scoreThreshold)
      {ι η : Type} [Fintype ι] [Fintype η]
      (bF : Basis ι ℚ M) (ω : ι → ℕ)
      (hF : ∀ j, Fmark.layer j = span ℚ (bF '' {i | j ≤ ω i}))
      (W : LieSubalgebra ℚ Fmark.AssociatedGraded)
      (basis : Basis η ℝ (ℝ ⊗[ℚ] (Fmark.AssociatedGraded ⧸ W.toSubmodule)))
      (lift : (Fmark.AssociatedGraded ⧸ W.toSubmodule) →ₗ[ℚ] Fmark.AssociatedGraded)
      (Z : Fmark.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J))
      (Bphase budget pAffine : ℝ)
      (history : CertifiedFullChartFiniteHistory Fmark bF ω hF J W.toSubmodule basis lift
        Z Set.univ U poly N Bphase t)
      (affine : P.CertifiedAffineRefinement history.K pAffine),
      BasisGradedSubmodule (Fmark.associatedGradedBasis bF ω hF) ω W.toSubmodule →
      FullChartControlledFactors Fmark bF ω hF J poly N history.outer.1 history.outer.2 budget →
      (∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j)) →
      Fmark.realPolynomialSymbolHom bF ω hF (fullTaggedVariableWeight (X := X) J)
        (Fmark.realification.polynomialOrbitCoordinates (fullTaggedVariableWeight J) marked) = Z →
    ∀ (H : ℕ) (pFull : ℝ), 1 ≤ H → 0 ≤ pFull →
      (Fintype.card ι : ℝ) ≤ pFull →
      (Fintype.card (X ⊕ (Σ j, J j)) : ℝ) ≤ pFull →
      (H : ℝ) ≤ Real.exp pFull →
      Real.exp budget * (Real.exp ((m : ℝ) * certifiedAffineCenterBudget pAffine)) ^ t ≤
        Real.exp pFull →
      (∀ i j k, RationalHeightLE (bF.repr ⁅bF i, bF j⁆ k) H) →
      let wt := fullTaggedVariableWeight (X := X) J
      let β := affine.globalChart
      let δ := affine.slowChart
      let pull := Fmark.realSymbolHomogeneousPullbackHom bF ω hF wt wt
        (fun i => weightedHomogeneousComponent wt (wt i) (β i))
        (fun _ => weightedHomogeneousComponent_isWeightedHomogeneous _ _)
      0 < affine.commonDenominator ∧
      (affine.commonDenominator : ℝ) ≤ Real.exp ((m : ℝ) * certifiedAffineCenterBudget pAffine) ∧
      ∃ q nFinal : ℕ, 0 < q ∧ (q : ℝ) ≤ Real.exp budget ∧
        0 < nFinal ∧ (nFinal : ℝ) ≤ Real.exp ((pFull + Cr) ^ Cr) ∧
        q * affine.commonDenominator ^ t ∣ nFinal ∧
        ∃ factors : GlobalMarkedNativeFactors Fmark bF ω hF wt W
          (Fmark.weightedAdaptedRealChartHom wt wt β affine.globalChart_support
            (Fmark.realification.polynomialOrbitCoordinates wt marked))
          (pull history.outer.1) (pull history.outer.2),
          Fmark.PolynomialRationalGrid bF wt nFinal factors.right ∧
          ∀ {Υ : Type*} [Fintype Υ] (v : Υ → ℕ), (∀ i, 0 < v i) →
            (Fintype.card Υ : ℝ) ≤ pFull →
            ∀ (γ : (X ⊕ (Σ j, J j)) → MvPolynomial Υ ℝ)
              (hγ : ∀ i, γ i ∈ weightedSupportLE v (wt i))
              (T : Υ → ℝ), (∀ i, 0 < T i) →
            ∀ mass : ℝ, 1 ≤ mass →
              (∀ i, realPolynomialMass
                (scaleMvPolynomialAxes T (MvPolynomial.aeval γ (δ i))) ≤ mass) →
              (((Fintype.card (X ⊕ (Σ j, J j)) : ℝ) + 1) ^ t *
                Real.exp budget * mass ^ t ≤ Real.exp ((pFull + 2) ^ a)) →
              Fmark.PolynomialSlowBound bF v T (Real.exp ((pFull + Ce) ^ Ce))
                (Fmark.weightedAdaptedRealChartHom wt v γ hγ factors.left) := by
  obtain ⟨Ce, Cr, hCe, hCr, hterminal⟩ :=
    exists_controlled_terminal_globalMarkedNativeFactors t a
  refine ⟨Ce, Cr, hCe, hCr, ?_⟩
  intro m G X _ _ I E J _ _ n B _ U btag Rad σ S hb o hRad hσ N poly hm
    τ ξ stride cells center _ sampler L M _ _ _ _ s d D Fmark φ marked observable weight
    cost massThreshold scoreThreshold P ι η _ _ bF ω hF W basis lift Z Bphase budget pAffine
    history affine hW hcontrol hpoly hZ H pFull hH hpFull hι hvars hHp hden hbracket
  let wt := fullTaggedVariableWeight (X := X) J
  let β := affine.globalChart
  let δ := affine.slowChart
  have hden' : Real.exp budget * (affine.commonDenominator : ℝ) ^ t ≤ Real.exp pFull :=
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) affine.commonDenominator_bound t)
      (Real.exp_nonneg _)).trans hden
  obtain ⟨q, nFinal, hq, hqB, hn, hnB, hdiv, hproduce⟩ := hterminal
    Fmark bF ω hF J W basis lift Z Set.univ U poly N Bphase budget history hW hcontrol
    β δ affine.globalChart_support (affine.slowChart_support hpoly)
    affine.slowChart_top affine.globalChart_top_mem
    affine.commonDenominator H pFull affine.commonDenominator_pos hH hpFull hι hvars hHp
    hden' hbracket affine.globalChart_top_grid
  refine ⟨affine.commonDenominator_pos, affine.commonDenominator_bound,
    q, nFinal, hq, hqB, hn, hnB, hdiv, ?_⟩
  exact hproduce (Fmark.realification.polynomialOrbitCoordinates wt marked) hZ

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration _root_.MvPolynomial _root_.OAI.MvPolynomial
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
    {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d t : ℕ} {D : RationalFilteredNilmanifold L s d}
    {Fmark : NilpotentLieFiltration M t} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalCandidateProblem.CertifiedAffineRefinement

variable {cost massThreshold scoreThreshold : ℝ}
    {P : AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold}
    {K : Set ((X ⊕ (Σ j, J j)) → ℝ)} {pAffine : ℝ}
    (C : P.CertifiedAffineRefinement K pAffine)

theorem projection_fixes_original
    (hretained : ∀ x, (∀ j, (fun i => x (Sum.inr ⟨j, i⟩)) ∈ U j) → x ∈ K)
    (j : Fin m) (x : J j → ℝ) (hx : x ∈ U j) :
    fullTaggedRealMatrixProjection J C.projection j x = x := by
  apply C.fixes_space j x
  exact retained_tag_le_of_product_constraint K
    (fun j => realRationalCoordinateSpan (C.space j)) C.constraint hretained j hx

theorem slowChart_mass
    (hretained : ∀ x, (∀ j, (fun i => x (Sum.inr ⟨j, i⟩)) ∈ U j) → x ∈ K)
    {dTag : ℝ} (hdTag : 0 ≤ dTag)
    (hdim : ∀ j, (Fintype.card (J j) : ℝ) ≤ dTag)
    (hτ1 : τ ≤ 1) (hξ1 : ξ ≤ 1)
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (hσ1 : ∀ j, σ j ≤ 1) (Cgeo : Fin m → ℝ) (hCgeo : ∀ j, 0 ≤ Cgeo j)
    (hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm x‖ ≤ Cgeo j * ‖x‖)
    (hsmall : ∀ j, Cgeo j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1)
    (z : C.refinement.problem.productive) (i : X ⊕ (Σ j, J j)) :
    realPolynomialMass (scaleMvPolynomialAxes
      (fun a : (C.refinement.problem.chart z).Variables => layerSamplerBox B U b S a.val)
      (aeval (integerSampledRealChart (C.refinement.problem.chart z).integerChart)
        (C.slowChart i))) ≤
      actualCandidateSlowProjectionMassBudget m
        (Fintype.card (LayerSamplerVariables G I n B)) dTag
        (((pAffine + ((pAffine + 2) ^ 2 + 2) ^ 63) + 2) ^ 8) := by
  have h := (C.refinement.problem.chart z).slowProjection_mass C.projection
    (C.projection_fixes_original hretained) hdTag C.projection_height hdim
    hτ1 hξ1 hp hσ1 Cgeo hCgeo hchart hsmall i
  rw [C.refinement.problem.chart_centerLift z] at h
  exact h

theorem slowChart_mass_sides
    (hretained : ∀ x, (∀ j, (fun i => x (Sum.inr ⟨j, i⟩)) ∈ U j) → x ∈ K)
    {dTag : ℝ} (hdTag : 0 ≤ dTag)
    (hdim : ∀ j, (Fintype.card (J j) : ℝ) ≤ dTag)
    (hτ1 : τ ≤ 1) (hξ1 : ξ ≤ 1)
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (hσ1 : ∀ j, σ j ≤ 1) (Cgeo : Fin m → ℝ) (hCgeo : ∀ j, 0 ≤ Cgeo j)
    (hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm x‖ ≤ Cgeo j * ‖x‖)
    (hsmall : ∀ j, Cgeo j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1)
    (z : C.refinement.problem.productive) (i : X ⊕ (Σ j, J j)) :
    realPolynomialMass (scaleMvPolynomialAxes
      (fun a : (C.refinement.problem.chart z).Variables => (A.sides a.val : ℝ))
      (aeval (integerSampledRealChart (C.refinement.problem.chart z).integerChart)
        (C.slowChart i))) ≤
      actualCandidateSlowProjectionMassBudget m
        (Fintype.card (LayerSamplerVariables G I n B)) dTag
        (((pAffine + ((pAffine + 2) ^ 2 + 2) ^ 63) + 2) ^ 8) := by
  have h := (C.refinement.problem.chart z).slowProjection_mass_sides C.projection
    (C.projection_fixes_original hretained) hdTag C.projection_height hdim
    hτ1 hξ1 hp hσ1 Cgeo hCgeo hchart hsmall i
  rw [C.refinement.problem.chart_centerLift z] at h
  exact h

end AllocatedExternalCandidateProblem.CertifiedAffineRefinement
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open NilpotentLieFiltration
attribute [local irreducible] weightedAdaptedRealChartHom realPolynomialSymbolHom
  symbolPointwiseSubalgebra realificationLieSubalgebra PolynomialRationalGrid PolynomialSlowBound
  HasCommonRefilteredOrbitFactors polynomialOrbitCoordinates associatedGradedMap realPolynomialGroupMap
  AllocatedExternalCandidateProblem.Refinement.problem

noncomputable def allocatedAffineResetCompareExponent (s : ℕ) : ℕ :=
  Classical.choose (exists_allocatedCertifiedAffineFamilyReset s 1)

noncomputable def allocatedAffineResetFactorExponent (s : ℕ) : ℕ :=
  Classical.choose (Classical.choose_spec (exists_allocatedCertifiedAffineFamilyReset s 1))

noncomputable def allocatedAffineResetLiftExponent (s : ℕ) : ℕ :=
  Classical.choose (Classical.choose_spec
    (Classical.choose_spec (exists_allocatedCertifiedAffineFamilyReset s 1)))

theorem allocatedAffineReset_exponents_ge_two (s : ℕ) :
    2 ≤ allocatedAffineResetCompareExponent s ∧
    2 ≤ allocatedAffineResetFactorExponent s ∧
    2 ≤ allocatedAffineResetLiftExponent s := by
  have h := Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (exists_allocatedCertifiedAffineFamilyReset s 1)))
  exact ⟨h.1, h.2.1, h.2.2.1⟩

noncomputable def allocatedAffineResetLogBudget (s : ℕ) (pNative : ℝ) : ℝ :=
  (markedNativeLiftInput
    (fullMarkedNativeInput (s + 1) 1 (allocatedAffineResetFactorExponent s) pNative) +
    allocatedAffineResetLiftExponent s) ^ allocatedAffineResetLiftExponent s

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration _root_.MvPolynomial _root_.OAI.MvPolynomial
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
    {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d t : ℕ} {D : RationalFilteredNilmanifold L s d}
    {Fmark : NilpotentLieFiltration M t} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalCandidateProblem.CertifiedAffineRefinement

variable {cost massThreshold scoreThreshold : ℝ}
    {P : AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold}
    {K : Set ((X ⊕ (Σ j, J j)) → ℝ)} {pAffine : ℝ}
    (C : P.CertifiedAffineRefinement K pAffine)

theorem slowChart_physical_abs_le
    (hretained : ∀ x, (∀ j, (fun i => x (Sum.inr ⟨j, i⟩)) ∈ U j) → x ∈ K)
    {dTag : ℝ} (hdim : ∀ j, (Fintype.card (J j) : ℝ) ≤ dTag)
    (x : X → ℤ) (hx : x ∈ integerBox N) (z : X ⊕ (Σ j, J j)) :
    |MvPolynomial.eval (fun v => (P.physicalIntegerPoint x v : ℝ)) (C.slowChart z)| ≤
      max 1 (dTag * Real.exp (((pAffine + ((pAffine + 2) ^ 2 + 2) ^ 63) + 2) ^ 8)) := by
  exact fullTaggedSlowProjectionChart_physical_abs_le_rational J U C.projection
    (C.projection_fixes_original hretained) N poly hm P.centerLift x hx
    C.projection_height hdim z

end AllocatedExternalCandidateProblem.CertifiedAffineRefinement
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.ControlledFrequencyExternalTransfer
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open Module

theorem exists_controlled_frequency_quotient
    {L J : Type*} [LieRing L] [LieAlgebra ℚ L] {s d r : ℕ}
    (D : RationalFilteredNilmanifold L s d) (hs : 1 ≤ s)
    (P : Submodule ℚ L) (hP : P ≤ D.filtration.layer s)
    (vP : Fin d → L) (hspan : Submodule.span ℚ (Set.range vP) = P)
    (eta : J → L →ₗ[ℚ] ℚ) (code : Fin r → Option J)
    {p : ℝ} (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p) (hr : (r : ℝ) ≤ p)
    (hvP : ∀ i j, rationalLogHeight (D.basis.repr (vP i) j) ≤ p)
    (heta : ∀ i j, rationalLogHeight (eta i (D.basis j)) ≤ p) :
    let K := frequencyCodeKernel P eta code
    let hK : K ≤ D.filtration.layer s := (finiteFrequencyKernel_le P _ _).trans hP
    let I := D.filtration.topSubspaceIdeal K hK
    let hI : D.filtration.layer (s + 1) ≤ I.toSubmodule := by rw [D.filtration.terminal]; exact bot_le
    let q := p + ((2 * p + 6) ^ 2 + 2) ^ 63 + 1
    ∃ n : ℕ, n ≤ d ∧ ∃ Q : RationalFilteredNilmanifold (L ⧸ I) s n,
      Q.filtration = D.filtration.quotientLie I hI ∧
      Q.lattice = D.lattice.map (D.filtration.quotientStepHom I hI) ∧
      Q.GeometryComplexityLE ((q + 3) ^ 11) ∧
      ∀ i j, rationalLogHeight (Q.basis.repr (lieQuotientMap I (D.basis i)) j) ≤ (q + 3) ^ 5 := by
  intro K hK I hI q
  obtain ⟨n, hn, bk, hbk⟩ := exists_frequency_code_kernel_basis_logHeight D.basis P vP hspan
    eta code hp hD.1 hr hvP heta
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hpq : p ≤ q := by
    have : 0 ≤ ((2 * p + 6) ^ 2 + 2) ^ 63 := by positivity
    dsimp [q]
    exact (le_add_of_nonneg_right this).trans (le_add_of_nonneg_right zero_le_one)
  have hbq : ((2 * p + 6) ^ 2 + 2) ^ 63 ≤ q := by dsimp [q]; linarith
  exact D.exists_controlled_top_subspace_quotient hs K hK bk bk.span_eq hq
    (hD.mono D hpq) (fun i j => (hbk i j).trans hbq)

theorem exists_controlled_frequency_quotient_budget :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L J : Type*} [LieRing L] [LieAlgebra ℚ L] {s d r : ℕ}
      (D : RationalFilteredNilmanifold L s d) (hs : 1 ≤ s)
      (P : Submodule ℚ L) (hP : P ≤ D.filtration.layer s)
      (vP : Fin d → L), Submodule.span ℚ (Set.range vP) = P →
      ∀ (eta : J → L →ₗ[ℚ] ℚ) (code : Fin r → Option J) (p : ℝ),
      0 ≤ p → D.GeometryComplexityLE p → (r : ℝ) ≤ p →
      (∀ i j, rationalLogHeight (D.basis.repr (vP i) j) ≤ p) →
      (∀ i j, rationalLogHeight (eta i (D.basis j)) ≤ p) →
      let K := frequencyCodeKernel P eta code
      let hK : K ≤ D.filtration.layer s := (finiteFrequencyKernel_le P _ _).trans hP
      let I := D.filtration.topSubspaceIdeal K hK
      let hI : D.filtration.layer (s + 1) ≤ I.toSubmodule := by
        rw [D.filtration.terminal]; exact bot_le
      ∃ n : ℕ, n ≤ d ∧ ∃ Q : RationalFilteredNilmanifold (L ⧸ I) s n,
        Q.filtration = D.filtration.quotientLie I hI ∧
        Q.lattice = D.lattice.map (D.filtration.quotientStepHom I hI) ∧
        Q.GeometryComplexityLE ((p + 2) ^ C) ∧
        ∀ i j, rationalLogHeight (Q.basis.repr (lieQuotientMap I (D.basis i)) j) ≤ (p + 2) ^ C := by
  let X : Polynomial ℕ := Polynomial.X
  let q := X + ((2 * X + 6) ^ 2 + 2) ^ 63 + 1
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_fixed_power_budget ((q + 3) ^ 11 + (q + 3) ^ 5)
  refine ⟨C, hC, ?_⟩
  intro L J _ _ s d r D hs P hP vP hspan eta code p hp hD hr hvP heta K hK I hI
  obtain ⟨n, hn, Q, hQF, hQL, hQ, he⟩ :=
    D.exists_controlled_frequency_quotient hs P hP vP hspan eta code hp hD hr hvP heta
  have hb : (p + ((2 * p + 6) ^ 2 + 2) ^ 63 + 1 + 3) ^ 11 +
      (p + ((2 * p + 6) ^ 2 + 2) ^ 63 + 1 + 3) ^ 5 ≤ (p + 2) ^ C := by
    simpa [X, q, Polynomial.eval₂_pow] using hbudget p hp
  have hb11 : (p + ((2 * p + 6) ^ 2 + 2) ^ 63 + 1 + 3) ^ 11 ≤ (p + 2) ^ C := by
    have : 0 ≤ (p + ((2 * p + 6) ^ 2 + 2) ^ 63 + 1 + 3) ^ 5 := by positivity
    exact (le_add_of_nonneg_right this).trans hb
  have hb5 : (p + ((2 * p + 6) ^ 2 + 2) ^ 63 + 1 + 3) ^ 5 ≤ (p + 2) ^ C := by
    have : 0 ≤ (p + ((2 * p + 6) ^ 2 + 2) ^ 63 + 1 + 3) ^ 11 := by positivity
    exact (le_add_of_nonneg_left this).trans hb
  exact ⟨n, hn, Q, hQF, hQL, hQ.mono Q hb11, fun i j => (he i j).trans hb5⟩

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold
open Module VectorPolynomial NilpotentLieFiltration CircleFourier
open scoped TensorProduct NNReal BigOperators Classical

set_option maxHeartbeats 950000 in
theorem exists_external_marked_contractive_frequency_quotient_prefix (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L M σ X Ω A : Type*}
      [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      [Fintype Ω] [Fintype A] {d e : ℕ} (D : RationalFilteredNilmanifold L s d),
      1 ≤ s → ∀ (b : Basis (Fin e) ℚ M) (φ : L →ₗ⁅ℚ⁆ M)
        {w : σ → ℕ} (tests : X → D.Niltest w) (p : ℝ),
      0 ≤ p → D.GeometryComplexityLE p → (e : ℝ) ≤ p →
      (∀ i j, rationalLogHeight (b.repr (φ (D.basis j)) i) ≤ p) →
      (∀ x, (tests x).UnitIntervalValued) → (∀ x, (tests x).ComplexityLE p) →
      ∀ (outer : FiniteProbabilityWeights Ω) (productive : Finset Ω), 0 < outer.mass productive →
      ∀ (localLaw : Ω → FiniteProbabilityWeights A) (physical : Ω → A → X)
        (path : Ω → A → D.RealGroup) (weight : Ω → A → ℂ),
      (∀ a x, ‖weight a x‖ ≤ Real.exp p) →
      (∀ a ∈ productive, Real.exp (-p) ≤ ((localLaw a).complexMean
        (fun x => weight a x * (tests (physical a x)).observable (QuotientGroup.mk (path a x)))).re) →
      let P := D.filtration.layer s ⊓ LinearMap.ker φ.toLinearMap
      ∃ (J : Type) (inst : Fintype J), letI := inst
      ∃ (eta : J → L →ₗ[ℚ] ℚ) (U : J → X → D.Niltest w)
        (code : Fin (finrank ℚ P) → Option J) (retained : Finset Ω),
        (Fintype.card J : ℝ) ≤ Real.exp ((p + 2) ^ C) ∧
        (∀ j i, rationalLogHeight (eta j (D.basis i)) ≤ (p + 2) ^ C) ∧
        (∀ j x, (U j x).ComplexityLE ((p + 2) ^ C) ∧
          (U j x).orbit = (tests x).orbit ∧ (U j x).normBound = (tests x).normBound ∧
          (U j x).lipBound = (tests x).lipBound) ∧
        (∀ j a (z : D.RealGroup), z ∈ D.filtration.realification.subgroup s → ∀ x,
          (U j a).observable (z • x) =
            character ((realifyFunctional (eta j) z.coord : ℝ) : CircleFourier.Circle) * (U j a).observable x) ∧
        (∀ j x y ε, (∀ z, ‖(tests x).observable z - (tests y).observable z‖ ≤ ε) →
          ∀ z, ‖(U j x).observable z - (U j y).observable z‖ ≤ ε) ∧
        retained ⊆ productive ∧ 0 < outer.mass retained ∧
        outer.mass productive * Real.exp (-((p + 2) ^ C)) ≤ outer.mass retained ∧
        (∀ a ∈ retained, ∀ i j, code i = some j → Real.exp (-((p + 2) ^ C)) <
          ‖(localLaw a).complexMean (fun x => weight a x *
            (U j (physical a x)).observable (QuotientGroup.mk (path a x)))‖) ∧
        (let K := frequencyCodeKernel P eta code
         let hK : K ≤ D.filtration.layer s := (finiteFrequencyKernel_le P _ _).trans inf_le_left
         let I := D.filtration.topSubspaceIdeal K hK
         let hI : D.filtration.layer (s + 1) ≤ I.toSubmodule := by
           rw [D.filtration.terminal]; exact bot_le
         ∃ _hker : ∀ x ∈ I, φ x = 0,
         ∃ n : ℕ, n ≤ d ∧ ∃ Q : RationalFilteredNilmanifold (L ⧸ I) s n,
           Q.filtration = D.filtration.quotientLie I hI ∧
           Q.lattice = D.lattice.map (D.filtration.quotientStepHom I hI) ∧
           Q.GeometryComplexityLE ((p + 2) ^ C) ∧
           (∀ i j, rationalLogHeight (Q.basis.repr (lieQuotientMap I (D.basis j)) i) ≤ (p + 2) ^ C) ∧
           (letI := moduleTopology ℝ (ℝ ⊗[ℚ] (L ⧸ I))
            letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ I)) := IsModuleTopology.isTopologicalAddGroup ℝ _
            letI := realification_moduleTopology_t2 Q.basis
            ∃ descended : X → Q.Niltest w,
              (∀ x, (descended x).UnitIntervalValued) ∧
              (∀ x, (descended x).ComplexityLE ((p + 2) ^ C)) ∧
              (∀ x y η, (∀ z, ‖(tests x).observable z - (tests y).observable z‖ ≤ η) →
                ∀ q, ‖(descended x).observable q - (descended y).observable q‖ ≤ η) ∧
              (∀ x (g : D.RealGroup), (descended x).observable (QuotientGroup.mk
                (NilpotentLieBCHGroup.realificationMap
                  (hnil := D.filtration.lowerCentralSeries_eq_bot)
                  (hM := Q.filtration.lowerCentralSeries_eq_bot) (lieQuotientMap I) g)) =
                ((tests x).kernelProjection K hK).observable (QuotientGroup.mk g)) ∧
              ∀ a ∈ retained, Real.exp (-((p + 2) ^ C)) ≤ ((localLaw a).complexMean
                (fun x => weight a x * (descended (physical a x)).observable (QuotientGroup.mk
                  (NilpotentLieBCHGroup.realificationMap
                    (hnil := D.filtration.lowerCentralSeries_eq_bot)
                    (hM := Q.filtration.lowerCentralSeries_eq_bot)
                    (lieQuotientMap I) (path a x))))).re)) := by
  obtain ⟨a, _, hprojection⟩ := exists_external_family_contractive_quantitative_kernel_projection_budget
  obtain ⟨bexp, _, hspanBudget⟩ := exists_nativeTopMarkKernel_spanning_budget
  obtain ⟨c, _, hquotient⟩ := exists_controlled_frequency_quotient_budget
  obtain ⟨dexp, _, hdescent⟩ := exists_external_kernelProjection_native_descent s
  let Y : Polynomial ℕ := Polynomial.X
  let P0 := Y + (Y + 2) ^ a + (Y + 2) ^ bexp + 1
  let P1 := P0 + (P0 + 2) ^ c + 1
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_fixed_power_budget (P1 + (P1 + 2) ^ dexp)
  refine ⟨C, hC, ?_⟩
  intro L M σ X Ω A _ _ _ _ _ _ _ _ _ _ d e D hs b φ w tests p hp hD he hφ
    hunit htests outer productive hprod localLaw physical path weight hweight hscore P
  let : FiniteDimensional ℚ L := D.basis.finiteDimensional_of_finite
  obtain ⟨vP, hvPspan, hvP⟩ := hspanBudget D b φ p hs hp hD he hφ
  obtain ⟨J, inst, eta, U, code, projected, retained, hJ, heta, hU, hvert, hcontract, hprojected,
    hidentity, hinv, hsub, hmass, hlocal⟩ := hprojection tests p hp hD hunit htests P inf_le_left
      outer productive localLaw physical (fun a x => QuotientGroup.mk (path a x)) weight hweight hscore
  let := inst
  let q0 := p + (p + 2) ^ a + (p + 2) ^ bexp + 1
  let q1 := q0 + (q0 + 2) ^ c + 1
  have hpowa : 0 ≤ (p + 2) ^ a := by positivity
  have hpowb : 0 ≤ (p + 2) ^ bexp := by positivity
  have hq0 : 0 ≤ q0 := by dsimp [q0]; positivity
  have hpq0 : p ≤ q0 := by dsimp [q0]; linarith
  have haq0 : (p + 2) ^ a ≤ q0 := by dsimp [q0]; linarith
  have hbq0 : (p + 2) ^ bexp ≤ q0 := by dsimp [q0]; linarith
  have hq1 : 0 ≤ q1 := by dsimp [q1]; positivity
  have hpowc : 0 ≤ (q0 + 2) ^ c := by positivity
  have h01 : q0 ≤ q1 := by dsimp [q1]; linarith
  have hcq1 : (q0 + 2) ^ c ≤ q1 := by dsimp [q1]; linarith
  have hbudget' : q1 + (q1 + 2) ^ dexp ≤ (p + 2) ^ C := by
    simpa [P0, P1, Y, q0, q1, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q1 ≤ (p + 2) ^ C :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ (q1 + 2) ^ dexp)).trans hbudget'
  have hdC : (q1 + 2) ^ dexp ≤ (p + 2) ^ C :=
    (le_add_of_nonneg_left hq1).trans hbudget'
  have haC : (p + 2) ^ a ≤ (p + 2) ^ C := haq0.trans (h01.trans hqC)
  have hneg : Real.exp (-((p + 2) ^ C)) ≤ Real.exp (-((p + 2) ^ a)) :=
    Real.exp_le_exp.mpr (neg_le_neg haC)
  have hretained : 0 < outer.mass retained :=
    (mul_pos hprod (Real.exp_pos _)).trans_le hmass
  refine ⟨J, inst, eta, U, code, retained,
    hJ.trans (Real.exp_le_exp.mpr haC), fun j i => (heta j i).trans haC,
    fun j x => ⟨(hU j x).1.mono haC, (hU j x).2⟩, hvert, hcontract,
    hsub, hretained, (mul_le_mul_of_nonneg_left hneg (outer.mass_nonneg productive)).trans hmass,
    fun a ha i j hij => hneg.trans_lt ((hlocal a ha).1 i j hij), ?_⟩
  intro K hK I hI
  have hker : ∀ x ∈ I, φ x = 0 := by
    intro x hx
    exact ((mem_frequencyCodeKernel P eta code x).mp hx).1.2
  have hdim : (finrank ℚ P : ℝ) ≤ p := by
    have hb := Submodule.finrank_le P
    rw [finrank_eq_card_basis D.basis, Fintype.card_fin] at hb
    exact (Nat.cast_le.mpr hb).trans hD.1
  obtain ⟨n, hn, Q, hQF, hQL, hQ, hmap⟩ :=
    hquotient D hs P inf_le_left vP hvPspan eta code q0 hq0 (hD.mono D hpq0)
      (hdim.trans hpq0) (fun i j => (hvP i j).trans hbq0) (fun i j => (heta i j).trans haq0)
  refine ⟨hker, n, hn, Q, hQF, hQL, hQ.mono Q (hcq1.trans hqC),
    fun i j => (hmap j i).trans (hcq1.trans hqC), ?_⟩
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (L ⧸ I))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ I)) := IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 Q.basis
  obtain ⟨descended, _, _, hpositive, hcomplex, _, hrec, _, hcontraction⟩ :=
    hdescent D I hI Q hQF hQL hK tests q1 hq1
      (fun x => (htests x).mono (hpq0.trans h01)) hunit
      (hQ.mono Q hcq1) (fun i j => (hmap j i).trans hcq1)
  refine ⟨descended, hpositive, fun x => (hcomplex x).mono hdC, hcontraction, hrec, ?_⟩
  intro a ha
  have hs := hneg.trans (hlocal a ha).2
  have hIK : I.toSubmodule = frequencyCodeKernel P eta code := rfl
  simpa only [hrec, hidentity, hIK] using hs

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold
open Module VectorPolynomial NilpotentLieFiltration CircleFourier
open scoped TensorProduct NNReal BigOperators Classical

set_option maxHeartbeats 950000 in
theorem exists_external_marked_frequency_quotient_prefix (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L M σ X Ω A : Type*}
      [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      [Fintype Ω] [Fintype A] {d e : ℕ} (D : RationalFilteredNilmanifold L s d),
      1 ≤ s → ∀ (b : Basis (Fin e) ℚ M) (φ : L →ₗ⁅ℚ⁆ M)
        {w : σ → ℕ} (tests : X → D.Niltest w) (p : ℝ),
      0 ≤ p → D.GeometryComplexityLE p → (e : ℝ) ≤ p →
      (∀ i j, rationalLogHeight (b.repr (φ (D.basis j)) i) ≤ p) →
      (∀ x, (tests x).UnitIntervalValued) → (∀ x, (tests x).ComplexityLE p) →
      ∀ (outer : FiniteProbabilityWeights Ω) (productive : Finset Ω), 0 < outer.mass productive →
      ∀ (localLaw : Ω → FiniteProbabilityWeights A) (physical : Ω → A → X)
        (path : Ω → A → D.RealGroup) (weight : Ω → A → ℂ),
      (∀ a x, ‖weight a x‖ ≤ Real.exp p) →
      (∀ a ∈ productive, Real.exp (-p) ≤ ((localLaw a).complexMean
        (fun x => weight a x * (tests (physical a x)).observable (QuotientGroup.mk (path a x)))).re) →
      let P := D.filtration.layer s ⊓ LinearMap.ker φ.toLinearMap
      ∃ (J : Type) (inst : Fintype J), letI := inst
      ∃ (eta : J → L →ₗ[ℚ] ℚ) (U : J → X → D.Niltest w)
        (code : Fin (finrank ℚ P) → Option J) (retained : Finset Ω),
        (Fintype.card J : ℝ) ≤ Real.exp ((p + 2) ^ C) ∧
        (∀ j i, rationalLogHeight (eta j (D.basis i)) ≤ (p + 2) ^ C) ∧
        (∀ j x, (U j x).ComplexityLE ((p + 2) ^ C) ∧
          (U j x).orbit = (tests x).orbit ∧ (U j x).normBound = (tests x).normBound ∧
          (U j x).lipBound = (tests x).lipBound) ∧
        (∀ j a (z : D.RealGroup), z ∈ D.filtration.realification.subgroup s → ∀ x,
          (U j a).observable (z • x) =
            character ((realifyFunctional (eta j) z.coord : ℝ) : CircleFourier.Circle) * (U j a).observable x) ∧
        retained ⊆ productive ∧ 0 < outer.mass retained ∧
        outer.mass productive * Real.exp (-((p + 2) ^ C)) ≤ outer.mass retained ∧
        (∀ a ∈ retained, ∀ i j, code i = some j → Real.exp (-((p + 2) ^ C)) <
          ‖(localLaw a).complexMean (fun x => weight a x *
            (U j (physical a x)).observable (QuotientGroup.mk (path a x)))‖) ∧
        (let K := frequencyCodeKernel P eta code
         let hK : K ≤ D.filtration.layer s := (finiteFrequencyKernel_le P _ _).trans inf_le_left
         let I := D.filtration.topSubspaceIdeal K hK
         let hI : D.filtration.layer (s + 1) ≤ I.toSubmodule := by
           rw [D.filtration.terminal]; exact bot_le
         ∃ _hker : ∀ x ∈ I, φ x = 0,
         ∃ n : ℕ, n ≤ d ∧ ∃ Q : RationalFilteredNilmanifold (L ⧸ I) s n,
           Q.filtration = D.filtration.quotientLie I hI ∧
           Q.lattice = D.lattice.map (D.filtration.quotientStepHom I hI) ∧
           Q.GeometryComplexityLE ((p + 2) ^ C) ∧
           (∀ i j, rationalLogHeight (Q.basis.repr (lieQuotientMap I (D.basis j)) i) ≤ (p + 2) ^ C) ∧
           (letI := moduleTopology ℝ (ℝ ⊗[ℚ] (L ⧸ I))
            letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ I)) := IsModuleTopology.isTopologicalAddGroup ℝ _
            letI := realification_moduleTopology_t2 Q.basis
            ∃ descended : X → Q.Niltest w,
              (∀ x, (descended x).UnitIntervalValued) ∧
              (∀ x, (descended x).ComplexityLE ((p + 2) ^ C)) ∧
              (∀ x y η, (∀ z, ‖(tests x).observable z - (tests y).observable z‖ ≤ η) →
                ∀ q, ‖(descended x).observable q - (descended y).observable q‖ ≤ η) ∧
              (∀ x (g : D.RealGroup), (descended x).observable (QuotientGroup.mk
                (NilpotentLieBCHGroup.realificationMap
                  (hnil := D.filtration.lowerCentralSeries_eq_bot)
                  (hM := Q.filtration.lowerCentralSeries_eq_bot) (lieQuotientMap I) g)) =
                ((tests x).kernelProjection K hK).observable (QuotientGroup.mk g)) ∧
              ∀ a ∈ retained, Real.exp (-((p + 2) ^ C)) ≤ ((localLaw a).complexMean
                (fun x => weight a x * (descended (physical a x)).observable (QuotientGroup.mk
                  (NilpotentLieBCHGroup.realificationMap
                    (hnil := D.filtration.lowerCentralSeries_eq_bot)
                    (hM := Q.filtration.lowerCentralSeries_eq_bot)
                    (lieQuotientMap I) (path a x))))).re)) := by
  obtain ⟨a, _, hprojection⟩ := exists_external_family_quantitative_kernel_projection_budget
  obtain ⟨bexp, _, hspanBudget⟩ := exists_nativeTopMarkKernel_spanning_budget
  obtain ⟨c, _, hquotient⟩ := exists_controlled_frequency_quotient_budget
  obtain ⟨dexp, _, hdescent⟩ := exists_external_kernelProjection_native_descent s
  let Y : Polynomial ℕ := Polynomial.X
  let P0 := Y + (Y + 2) ^ a + (Y + 2) ^ bexp + 1
  let P1 := P0 + (P0 + 2) ^ c + 1
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_fixed_power_budget (P1 + (P1 + 2) ^ dexp)
  refine ⟨C, hC, ?_⟩
  intro L M σ X Ω A _ _ _ _ _ _ _ _ _ _ d e D hs b φ w tests p hp hD he hφ
    hunit htests outer productive hprod localLaw physical path weight hweight hscore P
  let : FiniteDimensional ℚ L := D.basis.finiteDimensional_of_finite
  obtain ⟨vP, hvPspan, hvP⟩ := hspanBudget D b φ p hs hp hD he hφ
  obtain ⟨J, inst, eta, U, code, projected, retained, hJ, heta, hU, hvert, hprojected,
    hidentity, hinv, hsub, hmass, hlocal⟩ := hprojection tests p hp hD hunit htests P inf_le_left
      outer productive localLaw physical (fun a x => QuotientGroup.mk (path a x)) weight hweight hscore
  let := inst
  let q0 := p + (p + 2) ^ a + (p + 2) ^ bexp + 1
  let q1 := q0 + (q0 + 2) ^ c + 1
  have hpowa : 0 ≤ (p + 2) ^ a := by positivity
  have hpowb : 0 ≤ (p + 2) ^ bexp := by positivity
  have hq0 : 0 ≤ q0 := by dsimp [q0]; positivity
  have hpq0 : p ≤ q0 := by dsimp [q0]; linarith
  have haq0 : (p + 2) ^ a ≤ q0 := by dsimp [q0]; linarith
  have hbq0 : (p + 2) ^ bexp ≤ q0 := by dsimp [q0]; linarith
  have hq1 : 0 ≤ q1 := by dsimp [q1]; positivity
  have hpowc : 0 ≤ (q0 + 2) ^ c := by positivity
  have h01 : q0 ≤ q1 := by dsimp [q1]; linarith
  have hcq1 : (q0 + 2) ^ c ≤ q1 := by dsimp [q1]; linarith
  have hbudget' : q1 + (q1 + 2) ^ dexp ≤ (p + 2) ^ C := by
    simpa [P0, P1, Y, q0, q1, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q1 ≤ (p + 2) ^ C :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ (q1 + 2) ^ dexp)).trans hbudget'
  have hdC : (q1 + 2) ^ dexp ≤ (p + 2) ^ C :=
    (le_add_of_nonneg_left hq1).trans hbudget'
  have haC : (p + 2) ^ a ≤ (p + 2) ^ C := haq0.trans (h01.trans hqC)
  have hneg : Real.exp (-((p + 2) ^ C)) ≤ Real.exp (-((p + 2) ^ a)) :=
    Real.exp_le_exp.mpr (neg_le_neg haC)
  have hretained : 0 < outer.mass retained :=
    (mul_pos hprod (Real.exp_pos _)).trans_le hmass
  refine ⟨J, inst, eta, U, code, retained,
    hJ.trans (Real.exp_le_exp.mpr haC), fun j i => (heta j i).trans haC,
    fun j x => ⟨(hU j x).1.mono haC, (hU j x).2⟩, hvert,
    hsub, hretained, (mul_le_mul_of_nonneg_left hneg (outer.mass_nonneg productive)).trans hmass,
    fun a ha i j hij => hneg.trans_lt ((hlocal a ha).1 i j hij), ?_⟩
  intro K hK I hI
  have hker : ∀ x ∈ I, φ x = 0 := by
    intro x hx
    exact ((mem_frequencyCodeKernel P eta code x).mp hx).1.2
  have hdim : (finrank ℚ P : ℝ) ≤ p := by
    have hb := Submodule.finrank_le P
    rw [finrank_eq_card_basis D.basis, Fintype.card_fin] at hb
    exact (Nat.cast_le.mpr hb).trans hD.1
  obtain ⟨n, hn, Q, hQF, hQL, hQ, hmap⟩ :=
    hquotient D hs P inf_le_left vP hvPspan eta code q0 hq0 (hD.mono D hpq0)
      (hdim.trans hpq0) (fun i j => (hvP i j).trans hbq0) (fun i j => (heta i j).trans haq0)
  refine ⟨hker, n, hn, Q, hQF, hQL, hQ.mono Q (hcq1.trans hqC),
    fun i j => (hmap j i).trans (hcq1.trans hqC), ?_⟩
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (L ⧸ I))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ I)) := IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 Q.basis
  obtain ⟨descended, _, _, hpositive, hcomplex, _, hrec, _, hcontraction⟩ :=
    hdescent D I hI Q hQF hQL hK tests q1 hq1
      (fun x => (htests x).mono (hpq0.trans h01)) hunit
      (hQ.mono Q hcq1) (fun i j => (hmap j i).trans hcq1)
  refine ⟨descended, hpositive, fun x => (hcomplex x).mono hdC, hcontraction, hrec, ?_⟩
  intro a ha
  have hs := hneg.trans (hlocal a ha).2
  have hIK : I.toSubmodule = frequencyCodeKernel P eta code := rfl
  simpa only [hrec, hidentity, hIK] using hs

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold
open Module VectorPolynomial NilpotentLieFiltration
open scoped TensorProduct NNReal

theorem exists_controlled_frequency_external_transfer (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L M σ X J : Type*}
      [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d r u : ℕ} (D : RationalFilteredNilmanifold L s d), 1 ≤ s →
      ∀ (G : NilpotentLieFiltration M u) (φ : L →ₗ⁅ℚ⁆ M)
        (vP : Fin d → L),
      Submodule.span ℚ (Set.range vP) = D.filtration.layer s ⊓ LinearMap.ker φ.toLinearMap →
      ∀ (eta : J → L →ₗ[ℚ] ℚ) (code : Fin r → Option J) (p : ℝ),
      0 ≤ p → D.GeometryComplexityLE p → (r : ℝ) ≤ p →
      (∀ i j, rationalLogHeight (D.basis.repr (vP i) j) ≤ p) →
      (∀ i j, rationalLogHeight (eta i (D.basis j)) ≤ p) →
      ∀ {w : σ → ℕ} (tests : X → D.Niltest w),
      (∀ x, (tests x).ComplexityLE p) → (∀ x, (tests x).UnitIntervalValued) →
      let P := D.filtration.layer s ⊓ LinearMap.ker φ.toLinearMap
      let K := frequencyCodeKernel P eta code
      let hK : K ≤ D.filtration.layer s := (finiteFrequencyKernel_le P _ _).trans inf_le_left
      let I := D.filtration.topSubspaceIdeal K hK
      let hI : D.filtration.layer (s + 1) ≤ I.toSubmodule := by
        rw [D.filtration.terminal]; exact bot_le
      ∃ hker : ∀ x ∈ I, φ x = 0,
      ∃ n : ℕ, n ≤ d ∧ ∃ Q : RationalFilteredNilmanifold (L ⧸ I) s n,
        Q.filtration = D.filtration.quotientLie I hI ∧
        Q.lattice = D.lattice.map (D.filtration.quotientStepHom I hI) ∧
        Q.GeometryComplexityLE ((p + 2) ^ C) ∧
        (∀ i j, rationalLogHeight (Q.basis.repr (lieQuotientMap I (D.basis j)) i) ≤ (p + 2) ^ C) ∧
        (letI := moduleTopology ℝ (ℝ ⊗[ℚ] (L ⧸ I))
         let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ I)) :=
           IsModuleTopology.isTopologicalAddGroup ℝ _
         let := realification_moduleTopology_t2 Q.basis
         ∃ descended : X → Q.Niltest w,
           (∀ x, (descended x).UnitIntervalValued) ∧
           (∀ x, (descended x).ComplexityLE ((p + 2) ^ C)) ∧
           (∀ x y η, (∀ z, ‖(tests x).observable z - (tests y).observable z‖ ≤ η) →
             ∀ q, ‖(descended x).observable q - (descended y).observable q‖ ≤ η) ∧
           ∀ {Ω A : Type*} [Fintype Ω] [Fintype A]
             (q : Q.filtration.realification.PolynomialOrbit w)
             (marked : G.realification.PolynomialOrbit w),
             map ((realificationLieHom (quotientInducedMark I φ hker)).toLinearMap.restrictScalars ℚ)
               q.log = marked.log →
             ∀ (outer : FiniteProbabilityWeights Ω) (H : Finset Ω), 0 < outer.mass H →
             ∀ (localLaw : Ω → FiniteProbabilityWeights A)
               (physical : Ω → A → X) (point : Ω → A → σ → ℤ) (weight : X → ℂ)
               {B δ : ℝ}, 0 < B → 0 < δ →
               (∀ a ∈ H, ∀ j, ‖weight (physical a j)‖ ≤ B) →
               (∀ a ∈ H, δ ≤ ((localLaw a).complexMean (fun j => weight (physical a j) *
                 ((descended (physical a j)).withOrbit q).eval (point a j))).re) →
             ∃ restored : D.filtration.realification.PolynomialOrbit w,
               map (realLieHomToRat (realificationLieHom φ)).toLinearMap restored.log = marked.log ∧
               (∀ x, ((tests x).withOrbit restored).observable = (tests x).observable ∧
                 ((tests x).withOrbit restored).UnitIntervalValued ∧
                 ∀ p', ((tests x).withOrbit restored).ComplexityLE p' ↔ (tests x).ComplexityLE p') ∧
               ∃ H' : Finset Ω, H' ⊆ H ∧ 0 < outer.mass H' ∧
                 δ / (2 * B) * outer.mass H ≤ outer.mass H' ∧
                 ∀ a ∈ H', δ / 2 ≤ ((localLaw a).complexMean (fun j => weight (physical a j) *
                   ((tests (physical a j)).withOrbit restored).eval (point a j))).re) := by
  obtain ⟨a, _, hquotient⟩ := exists_controlled_frequency_quotient_budget
  obtain ⟨b, _, htransfer⟩ := exists_external_kernel_quotient_transfer s
  let polyX : Polynomial ℕ := Polynomial.X
  let Pbudget := polyX + (polyX + 2) ^ a + 1
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_fixed_power_budget
    (Pbudget + (Pbudget + 2) ^ b)
  refine ⟨C, hC, ?_⟩
  intro L M σ X J _ _ _ _ _ _ _ _ d r u D hs G φ vP hspan eta code p
    hp hD hr hvP heta w tests htests hunit P K hK I hI
  have hker : ∀ x ∈ I, φ x = 0 := by
    intro x hx
    exact ((mem_frequencyCodeKernel P eta code x).mp hx).1.2
  let qbudget := p + (p + 2) ^ a + 1
  have hq0 : 0 ≤ qbudget := by dsimp [qbudget]; positivity
  have hpq : p ≤ qbudget := by
    have : 0 ≤ (p + 2) ^ a := by positivity
    dsimp [qbudget]
    linarith
  have haq : (p + 2) ^ a ≤ qbudget := by dsimp [qbudget]; linarith
  have hbudget' : qbudget + (qbudget + 2) ^ b ≤ (p + 2) ^ C := by
    simpa [Pbudget, polyX, qbudget, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : qbudget ≤ (p + 2) ^ C :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ (qbudget + 2) ^ b)).trans hbudget'
  have hbC : (qbudget + 2) ^ b ≤ (p + 2) ^ C :=
    (le_add_of_nonneg_left hq0).trans hbudget'
  obtain ⟨n, hn, Q, hQF, hQL, hQ, he⟩ :=
    hquotient D hs P inf_le_left vP hspan eta code p hp hD hr hvP heta
  refine ⟨hker, n, hn, Q, hQF, hQL, hQ.mono Q (haq.trans hqC),
    fun i j => (he j i).trans (haq.trans hqC), ?_⟩
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (L ⧸ I))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ I)) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 Q.basis
  obtain ⟨descended, hpositive, hcomplex, hcontraction, hreturn⟩ :=
    htransfer D I hI Q hQF hQL hK tests qbudget hq0
      (fun x => (htests x).mono hpq) hunit (hQ.mono Q haq) (fun i j => (he j i).trans haq)
  refine ⟨descended, hpositive, fun x => (hcomplex x).mono hbC, hcontraction, ?_⟩
  intro Ω A _ _ q marked hmark outer H hH localLaw physical point weight B δ hB hδ hweight hscore
  exact hreturn G φ hker q marked hmark outer H hH localLaw physical point weight
    hB hδ hweight hscore

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativePresentPivotQuotientModel
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open Module
open scoped Classical

theorem exists_nativePresentPivotQuotient_budget :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {L M J : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
      {s d e r : ℕ} (D : RationalFilteredNilmanifold L s d)
      (b : Basis (Fin e) ℚ M) (φ : L →ₗ⁅ℚ⁆ M)
      (eta : J → L →ₗ[ℚ] ℚ) (code : Fin r → Option J) (p : ℝ),
      1 ≤ s → 0 ≤ p → D.GeometryComplexityLE p → (e : ℝ) ≤ p → (r : ℝ) ≤ p →
      (∀ i j, rationalLogHeight (b.repr (φ (D.basis j)) i) ≤ p) →
      (∀ i j, rationalLogHeight (eta i (D.basis j)) ≤ p) →
      let ideal := D.filtration.pivotAnnihilatorIdeal φ
        (fun k => eta (kernelProjectionSelectedPivot code k))
        (Finset.univ : Finset (KernelProjectionPresentPivot code)).toList
      let hI : D.filtration.layer (s + 1) ≤ ideal.toSubmodule := by
        rw [D.filtration.terminal]; exact bot_le
      ∃ n : ℕ, n ≤ d ∧ ∃ Q : RationalFilteredNilmanifold (L ⧸ ideal) s n,
        Q.filtration = D.filtration.quotientLie ideal hI ∧
        Q.lattice = D.lattice.map (D.filtration.quotientStepHom ideal hI) ∧
        Q.GeometryComplexityLE ((p + 2) ^ C) ∧
        ∀ i j, rationalLogHeight (Q.basis.repr (lieQuotientMap ideal (D.basis j)) i) ≤
          (p + 2) ^ C := by
  obtain ⟨a, _ha, hspan⟩ := exists_nativeTopMarkKernel_spanning_budget
  obtain ⟨bexp, _hb, hquotient⟩ := exists_controlled_frequency_quotient_budget
  let X : Polynomial ℕ := Polynomial.X
  let q := X + (X + 2) ^ a + 1
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_fixed_power_budget ((q + 2) ^ bexp)
  refine ⟨C, hC, ?_⟩
  intro L M J _ _ _ _ s d e r D b φ eta code p hs hp hD he hr hφ heta ideal hI
  let P := D.filtration.layer s ⊓ LinearMap.ker φ.toLinearMap
  obtain ⟨vP, hvP, hvPH⟩ := hspan D b φ p hs hp hD he hφ
  let p₀ := p + (p + 2) ^ a + 1
  have hpa : 0 ≤ (p + 2) ^ a := by positivity
  have hp₀ : 0 ≤ p₀ := by dsimp [p₀]; positivity
  have hpp₀ : p ≤ p₀ := by dsimp [p₀]; linarith
  have hap₀ : (p + 2) ^ a ≤ p₀ := by dsimp [p₀]; linarith
  have hbudget' : (p₀ + 2) ^ bexp ≤ (p + 2) ^ C := by
    simpa [X, q, p₀, Polynomial.eval₂_pow] using hbudget p hp
  have hresult := hquotient D hs P inf_le_left vP hvP eta code p₀ hp₀
    (hD.mono D hpp₀) (hr.trans hpp₀)
    (fun i j => (hvPH i j).trans hap₀) (fun i j => (heta i j).trans hpp₀)
  let K := frequencyCodeKernel P eta code
  let hK : K ≤ D.filtration.layer s := (finiteFrequencyKernel_le P _ _).trans inf_le_left
  let I := D.filtration.topSubspaceIdeal K hK
  have hIdeal : ideal = I := D.filtration.pivotAnnihilatorIdeal_presentPivots φ eta code hK
  revert hI
  rw [hIdeal]
  intro hI
  obtain ⟨n, hn, Q, hQF, hQL, hQ, hmap⟩ := hresult
  exact ⟨n, hn, Q, hQF, hQL, hQ.mono Q hbudget', fun i j => (hmap j i).trans hbudget'⟩

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.PositiveKernelNativeDescentBudget
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

noncomputable def nativePresentPivotQuotientExponent : ℕ :=
  Classical.choose (exists_nativePresentPivotQuotient_budget.{0, 0, 0})

theorem nativePresentPivotQuotientExponent_ge_two :
    2 ≤ nativePresentPivotQuotientExponent :=
  (Classical.choose_spec (exists_nativePresentPivotQuotient_budget.{0, 0, 0})).1

private noncomputable def positiveKernelNativeDescentPolynomial (s : ℕ) : Polynomial ℕ :=
  let q := Polynomial.X + (Polynomial.X + 2) ^ nativePresentPivotQuotientExponent + 1
  q + (q + 2) ^ nativeInvariantFamilyDescentExponent s

noncomputable def positiveKernelNativeDescentExponent (s : ℕ) : ℕ :=
  Classical.choose
    (exists_natPolynomial_fixed_power_budget (positiveKernelNativeDescentPolynomial s))

theorem positiveKernelNativeDescentExponent_ge_two (s : ℕ) :
    2 ≤ positiveKernelNativeDescentExponent s :=
  (Classical.choose_spec
    (exists_natPolynomial_fixed_power_budget (positiveKernelNativeDescentPolynomial s))).1

theorem positiveKernelNativeDescentBudget_bounds (s : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    let pDesc := p + (p + 2) ^ nativePresentPivotQuotientExponent + 1
    p ≤ pDesc ∧ 0 ≤ pDesc ∧
      (p + 2) ^ nativePresentPivotQuotientExponent ≤ pDesc ∧
      pDesc ≤ (p + 2) ^ positiveKernelNativeDescentExponent s ∧
      (pDesc + 2) ^ nativeInvariantFamilyDescentExponent s ≤
        (p + 2) ^ positiveKernelNativeDescentExponent s := by
  dsimp only
  have hquotient : 0 ≤ (p + 2) ^ nativePresentPivotQuotientExponent := by positivity
  have hdesc : 0 ≤
      (p + (p + 2) ^ nativePresentPivotQuotientExponent + 1 + 2) ^
        nativeInvariantFamilyDescentExponent s := by positivity
  have hbudget :
      p + (p + 2) ^ nativePresentPivotQuotientExponent + 1 +
        (p + (p + 2) ^ nativePresentPivotQuotientExponent + 1 + 2) ^
          nativeInvariantFamilyDescentExponent s ≤
        (p + 2) ^ positiveKernelNativeDescentExponent s := by
    simpa [positiveKernelNativeDescentPolynomial, positiveKernelNativeDescentExponent,
      Polynomial.eval₂_pow] using
      (Classical.choose_spec
        (exists_natPolynomial_fixed_power_budget (positiveKernelNativeDescentPolynomial s))).2 p hp
  exact ⟨by linarith, by positivity, by linarith, by linarith, by linarith⟩

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedExternalCandidateFixedCenterExcess
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
    {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {J : Fin m → Type} [∀ j, Fintype (J j)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {basis : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U basis R σ}
    {hb : ∀ j, span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}

namespace AllocatedExternalCandidateSampler

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]

theorem fixedCenter_excess
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    (A : AllocatedExternalCandidateSampler B U basis S hb o hR hσ N poly hm τ ξ stride cells center)
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (hσ1 : ∀ j, σ j ≤ 1) (C V : Fin m → ℝ≥0)
    (hC : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j) z‖ ≤ C j * ‖z‖)
    (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (basis j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (basis j) ≤ V j)
    (Cinv : Fin m → ℝ) (hCinv : ∀ j, 0 ≤ Cinv j)
    (hchart : ∀ j z, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm z‖ ≤ Cinv j * ‖z‖)
    (hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4)
    {P E : ℝ} (hP : 0 ≤ P) (hmSize : (m : ℝ) ≤ P)
    (hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
    (hX : (Fintype.card X : ℝ) ≤ P)
    (hdim : (Fintype.card (Option (LayerSamplerVariables G I n B) × X) : ℝ) ≤ P)
    (hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (hcount : ∀ j : Fin m,
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ P)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (hn : ∀ j, (n j : ℝ) ≤ P)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
    (hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P) (hLP : (S.value : ℝ) ≤ Real.exp P)
    (hCP : ∀ j, (C j : ℝ) ≤ Real.exp P) (hVP : ∀ j, (V j : ℝ) ≤ Real.exp P)
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (hsP : ∀ x, (stride x : ℝ) ≤ Real.exp P)
    (hWP : allocatedExternalCandidateRootBudget B U basis S ≤ Real.exp P)
    (hτP : τ⁻¹ ≤ Real.exp P) (hτhalf : τ ≤ 1 / 2)
    (hτdim : (Fintype.card X : ℝ) * τ ≤ 1 / 2)
    (hξ1 : ξ ≤ 1) (hξP : ξ⁻¹ ≤ Real.exp P)
    (hsize : ∀ x, Real.exp ((max P E + allocatedExternalConditionalExcessExponent m) ^
      allocatedExternalConditionalExcessExponent m) ≤ (N x : ℝ))
    {rank : ℝ}
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun x => (N x : ℝ)) rank (U j) (poly j))
    (hRank : Real.exp ((max P E + allocatedExternalConditionalExcessExponent m) ^
      allocatedExternalConditionalExcessExponent m) ≤ rank)
    (hCells : cells.Nonempty)
    (hbox : (integerBox N).Nonempty)
    (hmargin : ∀ x, 2 * spatialTrimMargin τ N x ≤ N x) :
      letI : Nonempty A.Site := A.site_nonempty
      (FiniteProbabilityWeights.uniformFinset (integerBox N) hbox).excessMass
        (A.law.siteLaw (A.physicalBox hξ1 hmargin))
        (4 * ∏ j, earlyConstantDensityCap (Fintype.card (I j)) (n j) (R j) (V j)) ≤
          6 * positiveProjectionAccuracy E := by
  obtain ⟨_hN, _hbases, _hbox', _hmass, _hmargin', _hnormalizer, hsite⟩ :=
    (allocatedExternalConditionalExcessExponent_spec m).2 B U basis S hb o μ ν
      hR hσ hσ1 C V hC hV Cinv hCinv hchart hsmall hP hmSize hK hX hdim
      hRP hσP hcount hI hn hJ hAP hLP hCP hVP poly hp hm stride A.stride_pos hsP
      (allocatedExternalCandidateRootBudget_nonneg B U basis S) hWP
      A.trim_pos hτP hτhalf hτdim A.narrow_pos hξ1 hξP N hsize hrank hRank cells hCells
  let : Nonempty A.Site := A.site_nonempty
  exact hsite (fun t : A.Site => t.val)
    (fun t k => (allocatedParameterSite_bound B U basis S t k).trans hLP)
    (fun t => (allocatedParameterSite_sum_bound B U basis S t).trans_eq
      (allocatedExternalCandidateRootBudget_eq B U basis S).symm) center

end AllocatedExternalCandidateSampler

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.ActualFixedSpatialSlicedRetainedKernelGridCap
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Spatial" => (Σ _ : X, Unit ⊕ Empty)
local notation "Active" => (Σ _a : {a : LayerSamplerAxis I n // ¬short a}, Unit)
local notation "Principal" => PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S)
variable (law : FiniteProbabilityWeights
  (PrincipalIntegerTuples B (layerSamplerDegree I n) Empty (allocatedPrincipalSides B U basis S)))
local notation "single" => (fun _ : Fin m => Unit)

variable (density : (((Σ _ : X, Unit ⊕ Empty) → ℝ) ×
  ((Σ _a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, Unit) → ℝ)) → ℝ)
variable {A : Type*} (selected : A → Σ j : Fin m, Fin (n j))
variable (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
variable (x : G → IntegerScalarCubeBox Empty S.value)
variable {Ω : Type*} [Fintype Ω] {Eout : Fin m → Type*} [∀ j, Fintype (Eout j)]
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X Eout short)
variable (active : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S) → FiniteProbabilityWeights Ω)
variable (Y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S) → Ω →
  Sigma (AllocatedCongruenceRankOutput X Eout (allocatedShortAxis (I := I) U basis S.value)) → ℤ)
variable (N : ℕ) [NeZero N] (volume : ℝ)
variable (base : X → ℤ) (physicalN : X → ℕ) (τ : ℝ)

variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hb : ∀ j, Submodule.span ℤ (Set.range (basis j)) =
  projectedIntegerLattice (euclideanSubspace (U j)))
variable (bW : ∀ j, Module.Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

local notation "rat" => forecastLawRecoveredRationalFactor B U basis S law selected sample x
  active Y N volume hb bW

theorem forecastLawRecoveredRationalFactor_le_grid_modulus_pow
    {Icap : ℝ} (hV : 0 ≤ volume)
    (hgrid : ∀ z : A → ℤ,
      volume * law.fiberMean
        (forecastInactiveFixedOutput B U basis S selected
          (allocatedOriginalSampleInactiveCoefficients B selected sample) x)
        (fun a _ => z a) (fun _ => 1) ≤ Icap)
    (r : X → ZMod N) (β : (Σ j, J j) → ℤ) :
    rat r β ≤ Icap * (N : ℝ) ^ Fintype.card Out := by
  let z : A → ℤ := fun a => forecastRecoveredIntegerLabels U basis hb bW β
    (selected a).1 (Sum.inl (selected a).2)
  exact (rationalInactiveForecast_le_grid_mass_modulus_pow law active
    (forecastInactiveFixedOutput B U basis S selected
      (allocatedOriginalSampleInactiveCoefficients B selected sample) x)
    Y N hV (fun a _ => z a) _).trans
      (mul_le_mul_of_nonneg_right (hgrid z) (pow_nonneg (Nat.cast_nonneg N) _))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G : Type} [Fintype G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {X : Type} [Fintype X] [DecidableEq X]
variable {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable (Dmod : ℕ) {Lrank : ℕ}
variable (spatial : Fin Lrank ↪ G)
variable (kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G)
variable (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis
  (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j,a.val⟩)
variable {Tsp : Type} [Fintype Tsp]
variable (spatialEquiv : G ≃ X ⊕ (X ⊕ Tsp)) (Wsp Lsp : ℝ)
variable (physicalN : X → ℕ) (τ δslice P Pbad Ppres : ℝ)

namespace ActualFixedSpatialSlicedForecastPath
variable {B U b S hR hσ Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice P Pbad Ppres}
variable (slice : ActualFixedSpatialSlicedForecastPath (Eout := Eout) B U b S hR hσ
  Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice P Pbad Ppres)

variable {A : Type} [Fintype A]
variable (selected : A → Σ j : Fin m, Fin (n j))
variable (hB : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a},
  4 ≤ Fintype.card (B a.val))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Module.Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))

variable {d : ℕ} (e : Fin d ≃ Σ j, J j)

local instance (cutoff : ℕ) :
    NeZero (slice.path.referenceRetainedCRTModulus cutoff) :=
  ⟨(slice.path.referenceRetainedCRTModulus_pos cutoff).ne'⟩

local notation "Out" => Sigma (AllocatedCongruenceRankOutput X Eout
  (allocatedShortAxis (I := I) U b S.value))

variable (cutoff : ℕ)
local notation "q" => slice.path.referenceRetainedCRTModulus cutoff
local notation "vol" => (∏ a, (basisAxisScale (b (Sigma.fst (selected a))) (Sigma.snd (selected a)) : ℝ))
local notation "grid" => forecastInactiveFixedOutput B U b S selected
  (allocatedOriginalSampleInactiveCoefficients B selected slice.path.sample) slice.path.commonTuple
local notation "Y" => (fun z t j => integerLongPolynomialOutput slice.path.referencePolynomial
  (fun k => (z (Prod.fst k) (Prod.snd k) : ℤ)) q t j)
local notation "rat" => forecastLawRecoveredRationalFactor B U b S slice.principalLaw selected
  slice.path.sample slice.path.commonTuple (fun _ => slice.path.referenceRetainedCRTInputLaw cutoff)
  Y q vol hb bW

omit [Fintype Tsp] in

theorem retainedRecoveredRationalFactor_abs_le_grid_modulus_pow
    {Icap : ℝ}
    (hgrid : ∀ z : A → ℤ, vol * slice.principalLaw.fiberMean grid
      (fun a _ => z a) (fun _ => 1) ≤ Icap)
    (r : X → ZMod q) (β : Fin d → ℤ) :
    |slice.retainedRecoveredRationalFactor selected bW hb e cutoff r β| ≤
      Icap * (q : ℝ) ^ Fintype.card Out := by
  rw [abs_of_nonneg (slice.retainedRecoveredRationalFactor_nonneg selected bW hb e cutoff r β)]
  exact forecastLawRecoveredRationalFactor_le_grid_modulus_pow B U b S slice.principalLaw
    selected slice.path.sample slice.path.commonTuple
    (fun _ => slice.path.referenceRetainedCRTInputLaw cutoff) Y q vol hb bW
    (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)) hgrid r
    (fun a => β (e.symm a))

end ActualFixedSpatialSlicedForecastPath
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.ActualFixedSpatialScaledRetainedKernelBounds
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G : Type} [Fintype G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {X : Type} [Fintype X] [DecidableEq X]
variable {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable (Dmod : ℕ) {Lrank : ℕ}
variable (spatial : Fin Lrank ↪ G)
variable (kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G)
variable (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis
  (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j,a.val⟩)
variable {Tsp : Type} [Fintype Tsp]
variable (spatialEquiv : G ≃ X ⊕ (X ⊕ Tsp)) (Wsp Lsp : ℝ)
variable (physicalN : X → ℕ) (τ δslice P Pbad Ppres : ℝ)

namespace ActualFixedSpatialSlicedForecastPath
variable {B U b S hR hσ Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice P Pbad Ppres}
variable (slice : ActualFixedSpatialSlicedForecastPath (Eout := Eout) B U b S hR hσ
  Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice P Pbad Ppres)

variable {A : Type} [Fintype A]
variable (selected : A → Σ j : Fin m, Fin (n j))
variable (hB : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a},
  4 ≤ Fintype.card (B a.val))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Module.Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))

variable {d : ℕ} (e : Fin d ≃ Σ j, J j)

private theorem lipschitzWith_nnreal_mul {Y : Type*} [PseudoMetricSpace Y]
    {F : Y → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F) (κ : ℝ≥0) :
    LipschitzWith (κ * L) (fun y => (κ : ℝ) * F y) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  calc
    dist ((κ : ℝ) * F x) ((κ : ℝ) * F y) = (κ : ℝ) * dist (F x) (F y) := by
      simp only [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg κ.coe_nonneg]
    _ ≤ (κ : ℝ) * ((L : ℝ) * dist x y) :=
      mul_le_mul_of_nonneg_left (hF.dist_le_mul x y) κ.coe_nonneg
    _ = ((κ * L : ℝ≥0) : ℝ) * dist x y := by rw [NNReal.coe_mul, mul_assoc]

variable (cutoff : ℕ) (κ : ℝ≥0)

theorem scaledRetainedRecoveredG_mem_Icc {Dcap Rcap : ℝ≥0}
    (hdensity : ∀ y, slice.density hB y ∈ Set.Icc (0 : ℝ) Dcap)
    (hcap : ∀ residue β,
      |slice.retainedRecoveredRationalFactor selected bW hb e cutoff residue β| ≤ Rcap)
    (v : X → ℝ) (residue : X → ZMod (slice.path.referenceRetainedCRTModulus cutoff))
    (β : Fin d → ℤ) (y : Fin d → ℝ) :
    slice.scaledRetainedRecoveredG selected hB o bW hb e cutoff κ v residue β y ∈
      Set.Icc (0 : ℝ) (κ * (Dcap * Rcap) : ℝ≥0) := by
  have h := slice.retainedRecoveredG_mem_Icc selected hB o bW hb e cutoff hdensity hcap
    v residue β y
  refine ⟨mul_nonneg κ.coe_nonneg h.1, ?_⟩
  exact mul_le_mul_of_nonneg_left h.2 κ.coe_nonneg

theorem scaledRetainedRecoveredG_spatial_lipschitz
    (hτ : 0 < τ) {Dlip Rcap : ℝ≥0}
    (hdensity : LipschitzWith Dlip (slice.density hB))
    (hcap : ∀ residue β,
      |slice.retainedRecoveredRationalFactor selected bW hb e cutoff residue β| ≤ Rcap)
    (residue : X → ZMod (slice.path.referenceRetainedCRTModulus cutoff))
    (β : Fin d → ℤ) (y : Fin d → ℝ) :
    LipschitzWith (κ * (Rcap * (Dlip * ⟨8 / τ, by positivity⟩)))
      (fun v => slice.scaledRetainedRecoveredG selected hB o bW hb e cutoff κ v residue β y) :=
  lipschitzWith_nnreal_mul
    (slice.retainedRecoveredG_spatial_lipschitz selected hB o bW hb e cutoff hτ
      hdensity hcap residue β y) κ

theorem scaledRetainedRecoveredG_lift_lipschitz
    (C : Fin m → ℝ≥0)
    (hC : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) z‖ ≤ C j * ‖z‖)
    (K : ℝ≥0) (hK : ∀ j, (R j)⁻¹ ≤ K)
    {Dlip Rcap : ℝ≥0} (hdensity : LipschitzWith Dlip (slice.density hB))
    (hcap : ∀ residue β,
      |slice.retainedRecoveredRationalFactor selected bW hb e cutoff residue β| ≤ Rcap)
    (v : X → ℝ) (residue : X → ZMod (slice.path.referenceRetainedCRTModulus cutoff))
    (β : Fin d → ℤ) :
    LipschitzWith (κ * (Rcap * (Dlip * (K * ∑ j, C j * Fintype.card (J j)))))
      (slice.scaledRetainedRecoveredG selected hB o bW hb e cutoff κ v residue β) :=
  lipschitzWith_nnreal_mul
    (slice.retainedRecoveredG_lift_lipschitz selected hB o bW hb e cutoff C hC K hK
      hdensity hcap v residue β) κ

theorem scaledRetainedRecoveredG_recovered_invariant {r : ℕ}
    (M : Fin d → Fin r → ℤ)
    (hcol : ∀ j a, (standardEuclideanPoint (J j)
      (fun i => M (e.symm ⟨j,i⟩) a)).val ∈ euclideanSubspace (U j))
    (hdiv : ∀ i a, (slice.path.referenceRetainedCRTModulus cutoff : ℤ) ∣ M i a)
    (v : X → ℝ) (residue : X → ZMod (slice.path.referenceRetainedCRTModulus cutoff))
    (β : Fin d → ℤ) (k : Fin r → ℤ) :
    slice.scaledRetainedRecoveredG selected hB o bW hb e cutoff κ v residue
      (recoveredIntegerLift M β k) =
    slice.scaledRetainedRecoveredG selected hB o bW hb e cutoff κ v residue β := by
  funext y
  exact congrArg (fun t : ℝ => (κ : ℝ) * t)
    (congrFun (slice.retainedRecoveredG_recovered_invariant selected hB o bW hb e cutoff
      M hcol hdiv v residue β k) y)

end ActualFixedSpatialSlicedForecastPath
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.AllocatedNormalizationPrimitiveBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem allocatedNormalizationExponent_ge_two (s : ℕ) :
    2 ≤ (exists_relative_finite_returned_fiber_normalization.{0, 0} s).choose :=
  (exists_relative_finite_returned_fiber_normalization.{0, 0} s).choose_spec.1

theorem allocatedNormalizedBudget_bounds (s cardVars : ℕ) {childCost : ℝ}
    (hchild : 0 ≤ childCost) :
    let E := (exists_relative_finite_returned_fiber_normalization.{0, 0} s).choose
    let B := ((childCost + (cardVars : ℝ) + 2) + 2) ^ E
    childCost ≤ B ∧ 0 ≤ B ∧ (cardVars : ℝ) ≤ B := by
  dsimp only
  have hE := allocatedNormalizationExponent_ge_two s
  have hcard : (0 : ℝ) ≤ cardVars := Nat.cast_nonneg cardVars
  have hbase : 1 ≤ (childCost + (cardVars : ℝ) + 2) + 2 := by linarith
  have hpower : (childCost + (cardVars : ℝ) + 2) + 2 ≤
      ((childCost + (cardVars : ℝ) + 2) + 2) ^
        (exists_relative_finite_returned_fiber_normalization.{0, 0} s).choose := by
    simpa only [pow_one] using pow_le_pow_right₀ hbase (by omega : 1 ≤
      (exists_relative_finite_returned_fiber_normalization.{0, 0} s).choose)
  exact ⟨by linarith, by linarith, by linarith⟩

end Erdos3

end

end OAI
end

