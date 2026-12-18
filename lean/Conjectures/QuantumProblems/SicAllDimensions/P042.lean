import Conjectures.QuantumProblems.SicAllDimensions.P041

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology MatrixGroups
namespace SIC
private lemma wordCrossed_strip_residue_identity {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (ℓ v₁ v₂ : ℤ) (w x β : ℝ) (F : Finset ℤ)
    (hβeq : β = -((v₁ : ℝ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
      (letterWord bs 1 0 : ℝ) +
      fiveTermLatticeArgument (letterWord bs) τ v₁ v₂))
    (hβ : β < x)
    (hx₂ : x < β +
      (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
        ((letterWord bs 1 0 : ℝ) * (finiteDilogOrder (letterWord bs) : ℝ)))
    (hx : x < fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
      (letterWord bs 1 0 : ℝ))
    (hgrid : ∀ j : ℤ, 0 ≤ j →
      ((j : ℝ) / (letterWord bs 1 0 : ℝ) < x ↔
        (j : ℝ) / (letterWord bs 1 0 : ℝ) < β))
    (hF : ∀ j : ℤ, j ∈ F ↔ 0 ≤ j ∧
      (j : ℝ) / (letterWord bs 1 0 : ℝ) < β)
    (hreg : ∀ m : FiveTermIndex (letterWord bs),
      IsFiveTermResidueCrossing (letterWord bs) τ ((m : ℕ) : ℤ)
        (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂)
        (x - ((m : ℕ) : ℝ) *
          fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ / (letterWord bs 1 0 : ℝ)))
    (hupper : (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ)⁻¹ <
      fiveTermUpperRate (letterWord bs) ℓ w τ)
    (hlower : fiveTermLowerRate (letterWord bs) ℓ v₁ w
      (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ < 0) :
    ∃ RP : ℂ → ℂ,
      (∀ s ∈ sicPack_wordCrossedProductPoleSet (letterWord bs) τ F,
        Tendsto (fun ζ : ℂ => (ζ - s) *
          fiveTermWordResidueSum bs ℓ v₁ w
            (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ ζ)
          (𝓝[≠] s) (𝓝 (RP s))) ∧
      ((∫ t : ℝ, fiveTermWordResidueSum bs ℓ v₁ w
          (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ
          ((x : ℂ) + t * I) * I) -
        (∫ t : ℝ, fiveTermWordResidueSum bs ℓ v₁ w
          (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ
          (((x + (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
            (letterWord bs 1 0 : ℝ) : ℝ) : ℂ) + t * I) * I)) =
        -(2 * Real.pi * I) *
          ((∑ mk ∈ fiveTermWindow (letterWord bs)
              (-(finiteDilogOrder (letterWord bs) : ℤ) -
                fiveTermLatticeIndex (letterWord bs) v₁ v₂),
              fiveTermWordKernelResidue bs ℓ v₁ w
                (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ mk.1
                (fiveTermLatticeArgument (letterWord bs) τ mk.1 mk.2)) +
            ∑ s ∈ sicPack_wordCrossedProductPoleSet (letterWord bs) τ F, RP s) := by
  have hβ' : -((v₁ : ℝ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
      (letterWord bs 1 0 : ℝ) +
      fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) < x := by
    simpa only [hβeq] using hβ
  have hx₂' : x < -((v₁ : ℝ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
      (letterWord bs 1 0 : ℝ) +
      fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) +
      (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
        ((letterWord bs 1 0 : ℝ) * (finiteDilogOrder (letterWord bs) : ℝ)) := by
    simpa only [hβeq] using hx₂
  obtain ⟨RP, hRP⟩ := sicPack_wordCrossed_product_residue_limits h ℓ v₁ v₂ w x F
    hβ' hx₂' hx (by simpa only [hβeq] using hF)
    (by simpa only [hβeq] using hgrid)
  let R : ℂ → ℂ := fun s =>
    if s ∈ sicPack_wordCrossedKernelPoleSet (letterWord bs) τ v₁ v₂ then
      ∑ m : FiveTermIndex (letterWord bs),
        wordCrossedResidueFiber bs τ ℓ v₁ v₂ w m s else RP s
  have hR (s : ℂ)
      (hs : s ∈ sicPack_wordCrossedKernelPoleSet (letterWord bs) τ v₁ v₂ ∪
        sicPack_wordCrossedProductPoleSet (letterWord bs) τ F) :
      Tendsto (fun ζ : ℂ => (ζ - s) *
        fiveTermWordResidueSum bs ℓ v₁ w
          (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ ζ)
        (𝓝[≠] s) (𝓝 (R s)) := by
    by_cases hsK : s ∈ sicPack_wordCrossedKernelPoleSet (letterWord bs) τ v₁ v₂
    · simpa [R, hsK] using
        sicPack_wordCrossed_residue_sum_residue_fibers_at_kernel_pole h ℓ v₁ v₂ w x β F
          hβ' hx₂' hx hgrid hF hreg s hsK
    · have hsP := (Finset.mem_union.mp hs).resolve_left hsK
      simpa [R, hsK] using hRP s hsP
  have hlim := sicPack_wordCrossed_integral_of_residue_limits h ℓ v₁ v₂ w x β F
    hβeq hβ hx₂ hx hgrid hF hreg hupper hlower R hR
  have hsum : (∑ s ∈ sicPack_wordCrossedKernelPoleSet (letterWord bs) τ v₁ v₂ ∪
      sicPack_wordCrossedProductPoleSet (letterWord bs) τ F, R s) =
      (∑ mk ∈ fiveTermWindow (letterWord bs)
          (-(finiteDilogOrder (letterWord bs) : ℤ) -
            fiveTermLatticeIndex (letterWord bs) v₁ v₂),
          fiveTermWordKernelResidue bs ℓ v₁ w
            (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ mk.1
            (fiveTermLatticeArgument (letterWord bs) τ mk.1 mk.2)) +
        ∑ s ∈ sicPack_wordCrossedProductPoleSet (letterWord bs) τ F, RP s := by
    rw [Finset.sum_union (sicPack_wordCrossed_pole_sets_disjoint h.fixedPoint v₁ v₂ F)]
    have hK : (∑ s ∈ sicPack_wordCrossedKernelPoleSet (letterWord bs) τ v₁ v₂, R s) =
        ∑ s ∈ sicPack_wordCrossedKernelPoleSet (letterWord bs) τ v₁ v₂,
          ∑ m : FiveTermIndex (letterWord bs),
            wordCrossedResidueFiber bs τ ℓ v₁ v₂ w m s := by
      apply Finset.sum_congr rfl
      intro s hs
      simp [R, hs]
    have hP : (∑ s ∈ sicPack_wordCrossedProductPoleSet (letterWord bs) τ F, R s) =
        ∑ s ∈ sicPack_wordCrossedProductPoleSet (letterWord bs) τ F, RP s := by
      apply Finset.sum_congr rfl
      intro s hs
      have hnot := Finset.disjoint_right.mp
        (sicPack_wordCrossed_pole_sets_disjoint h.fixedPoint v₁ v₂ F) hs
      simp [R, hnot]
    rw [hK, hP, sicPack_wordCrossed_residue_fibers_total h]
  refine ⟨RP, hRP, ?_⟩
  simpa only [hsum] using hlim
private lemma wordCrossed_difference_residue_limit {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (ℓ p : ℤ) (w y : ℝ)
    (hw : Complex.exp (2 * Real.pi * I *
        ((w : ℂ) / fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ))) =
      Complex.exp (2 * Real.pi * I * ((w : ℂ) + (ℓ - 1) * (τ : ℂ))))
    (hy : Complex.exp (2 * Real.pi * I *
        ((y : ℂ) / fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ))) =
      Complex.exp (2 * Real.pi * I * ((y : ℂ) + p * (τ : ℂ))))
    (s A B : ℂ)
    (hA : Tendsto (fun ζ : ℂ => (ζ - s) *
      fiveTermWordResidueSum bs ℓ p w y τ ζ) (𝓝[≠] s) (𝓝 A))
    (hB : Tendsto (fun ζ : ℂ =>
      (ζ - (s + (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) - 1) /
        (letterWord bs 1 0 : ℂ))) *
        fiveTermWordResidueSum bs ℓ p w y τ ζ)
      (𝓝[≠] (s + (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) - 1) /
        (letterWord bs 1 0 : ℂ))) (𝓝 B)) :
    Tendsto (fun ζ : ℂ => (ζ - s) * fiveTermWordDifferenceSum bs ℓ p w y τ ζ)
      (𝓝[≠] s) (𝓝 (A - B)) := by
  let Δ : ℂ := (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) - 1) /
    (letterWord bs 1 0 : ℂ)
  let L : ℂ → ℂ := fiveTermWordResidueSum bs ℓ p w y τ
  let J : ℂ → ℂ := fiveTermWordDifferenceSum bs ℓ p w y τ
  have hshift : Tendsto (fun ζ : ℂ => (ζ - s) * L (ζ + Δ))
      (𝓝[≠] s) (𝓝 B) := by
    have ht := hB.comp (tendsto_add_const_nhdsNE Δ s)
    convert ht using 1
    funext ζ
    simp only [L, Δ, Function.comp_def]
    ring
  have hdiff := hA.sub hshift
  have hdiff' : Tendsto (fun ζ : ℂ => (ζ - s) * (L ζ - L (ζ + Δ)))
      (𝓝[≠] s) (𝓝 (A - B)) := by
    convert hdiff using 1
    funext ζ
    ring
  have hEq := fiveTermWordResidueSum_sub_shift_eventuallyEq h ℓ p w y hw hy s
  have hEqMul : (fun ζ : ℂ => (ζ - s) * (L ζ - L (ζ + Δ))) =ᶠ[𝓝[≠] s]
      (fun ζ => (ζ - s) * J ζ) := by
    filter_upwards [hEq] with ζ hζ
    exact congrArg ((ζ - s) * ·) hζ
  exact hdiff'.congr' hEqMul
private lemma wordCrossed_difference_meromorphicAt {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (ℓ p : ℤ) (w y : ℝ)
    (hw : Complex.exp (2 * Real.pi * I *
        ((w : ℂ) / fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ))) =
      Complex.exp (2 * Real.pi * I * ((w : ℂ) + (ℓ - 1) * (τ : ℂ))))
    (hy : Complex.exp (2 * Real.pi * I *
        ((y : ℂ) / fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ))) =
      Complex.exp (2 * Real.pi * I * ((y : ℂ) + p * (τ : ℂ))))
    (s : ℂ) : MeromorphicAt (fiveTermWordDifferenceSum bs ℓ p w y τ) s := by
  let Δ : ℂ := (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) - 1) /
    (letterWord bs 1 0 : ℂ)
  let L : ℂ → ℂ := fiveTermWordResidueSum bs ℓ p w y τ
  have hL := meromorphic_fiveTermWordResidueSum h ℓ p w y s
  have hLshift : MeromorphicAt (fun ζ => L (ζ + Δ)) s := by
    change MeromorphicAt (L ∘ fun ζ => ζ + Δ) s
    apply (meromorphicAt_comp_add_const_iff_meromorphicAt).2
    exact meromorphic_fiveTermWordResidueSum h ℓ p w y (s + Δ)
  have hEq := fiveTermWordResidueSum_sub_shift_eventuallyEq h ℓ p w y hw hy s
  exact (hL.sub hLshift).congr hEq
private lemma wordCrossed_numerator_order_nonneg_below_width {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (m : ℤ) (z : ℂ)
    (hz : z.re ≤ (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
      (letterWord bs 1 0 : ℝ)) :
    0 ≤ meromorphicOrderAt (fun ζ => faddeevWord bs m 0 ζ τ)
      (z - (m : ℂ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
        (letterWord bs 1 0 : ℂ)) := by
  by_contra hn
  have hneg : meromorphicOrderAt (fun ζ => faddeevWord bs m 0 ζ τ)
      (z - (m : ℂ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
        (letterWord bs 1 0 : ℂ)) < 0 := by simpa only [not_le] using hn
  have hε : (0 : ℝ) < fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
      (letterWord bs 1 0 : ℝ) :=
    div_pos h.fixedPoint.fltDenominator_pos
      (by exact_mod_cast h.fixedPoint.lowerLeft_pos)
  obtain ⟨j, hj, _, hjx⟩ := sicPack_wordCrossed_raw_numerator_pole_location h m z 0
    hε (by simpa only [zero_add] using hz) hneg
  have hjR : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hc : (0 : ℝ) < (letterWord bs 1 0 : ℝ) := by
    exact_mod_cast h.fixedPoint.lowerLeft_pos
  have hdiv : (0 : ℝ) < (j : ℝ) / (letterWord bs 1 0 : ℝ) :=
    div_pos hjR hc
  linarith
private lemma wordCrossed_residue_sum_residue_zero_at_rational {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (ℓ v₁ v₂ : ℤ) (w : ℝ) (j : ℤ)
    (hj : 0 < j)
    (hjδ : (j : ℝ) / (letterWord bs 1 0 : ℝ) ≤
      (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
        (letterWord bs 1 0 : ℝ))
    (hv : 1 ≤ fiveTermLatticeIndex (letterWord bs) v₁ v₂) :
    Tendsto (fun ζ : ℂ => (ζ - ((j : ℂ) / (letterWord bs 1 0 : ℂ))) *
      fiveTermWordResidueSum bs ℓ v₁ w
        (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ ζ)
      (𝓝[≠] ((j : ℂ) / (letterWord bs 1 0 : ℂ))) (𝓝 0) := by
  let s : ℂ := (j : ℂ) / (letterWord bs 1 0 : ℂ)
  have ht (m : FiveTermIndex (letterWord bs)) :
      Tendsto (fun ζ : ℂ => (ζ - s) *
        fiveTermWordResidueKernel bs ℓ v₁ w
          (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ ((m : ℕ) : ℤ)
          (ζ - ((m : ℕ) : ℂ) *
            fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
              (letterWord bs 1 0 : ℂ))) (𝓝[≠] s) (𝓝 0) := by
    have hnot : ∀ k : ℤ,
        s ≠ fiveTermStripPolePosition (letterWord bs) τ ((m : ℕ) : ℤ) k := by
      intro k heq
      apply sicPack_wordCrossed_kernel_position_ne_rational h.fixedPoint ((m : ℕ) : ℤ) k j hj
      calc
        fiveTermStripPolePosition (letterWord bs) τ ((m : ℕ) : ℤ) k = s := heq.symm
        _ = (((j : ℝ) / (letterWord bs 1 0 : ℝ)) : ℂ) := by dsimp [s]
    have hnum : 0 ≤ meromorphicOrderAt
      (fun ζ => faddeevWord bs ((m : ℕ) : ℤ) 0 ζ τ)
      (s - ((m : ℕ) : ℂ) *
        fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
          (letterWord bs 1 0 : ℂ)) := by
      apply wordCrossed_numerator_order_nonneg_below_width h
      have hsre : s.re = (j : ℝ) / (letterWord bs 1 0 : ℝ) := by
        dsimp [s]
        norm_cast
      rw [hsre]
      exact hjδ
    have hden := sicPack_wordCrossed_denominator_order_nonpos_at_rational h
      ((m : ℕ) : ℤ) v₁ v₂ j hj.le hv
    exact sicPack_wordCrossed_shifted_term_residue_zero h ℓ v₁ v₂ w m s hnot hnum hden
  have hsum := tendsto_finsetSum Finset.univ (fun m _ => ht m)
  convert hsum using 1
  · funext ζ
    simp only [s, fiveTermWordResidueSum, Finset.mul_sum]
  · simp
private lemma wordCrossed_positive_square_correction {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (ℓ v₁ v₂ : ℤ) (w : ℝ)
    (F : Finset ℤ) (j : ℤ) (hjF : j ∈ F) (hj : 0 < j)
    (hjδ : (j : ℝ) / (letterWord bs 1 0 : ℝ) ≤
      (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
        (letterWord bs 1 0 : ℝ))
    (hv : 1 ≤ fiveTermLatticeIndex (letterWord bs) v₁ v₂)
    (hw : Complex.exp (2 * Real.pi * I *
        ((w : ℂ) / fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ))) =
      Complex.exp (2 * Real.pi * I * ((w : ℂ) + (ℓ - 1) * (τ : ℂ))))
    (hy : Complex.exp (2 * Real.pi * I *
        ((fiveTermLatticeArgument (letterWord bs) τ v₁ v₂ : ℂ) /
          fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ))) =
      Complex.exp (2 * Real.pi * I *
        ((fiveTermLatticeArgument (letterWord bs) τ v₁ v₂ : ℂ) + v₁ * (τ : ℂ))))
    (RP : ℂ → ℂ)
    (hRP : ∀ s ∈ sicPack_wordCrossedProductPoleSet (letterWord bs) τ F,
      Tendsto (fun ζ : ℂ => (ζ - s) *
        fiveTermWordResidueSum bs ℓ v₁ w
          (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ ζ)
        (𝓝[≠] s) (𝓝 (RP s))) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      rectBoundaryIntegral
        (fiveTermWordDifferenceSum bs ℓ v₁ w
          (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ)
        ((j : ℂ) / (letterWord bs 1 0 : ℂ) - (r + r * I))
        ((j : ℂ) / (letterWord bs 1 0 : ℂ) + (r + r * I)) =
      -(2 * Real.pi * I) *
        RP (((fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
          (letterWord bs 1 0 : ℝ) +
          (j : ℝ) / (letterWord bs 1 0 : ℝ)) : ℂ) := by
  let s : ℂ := (j : ℂ) / (letterWord bs 1 0 : ℂ)
  let Δ : ℂ := (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) - 1) /
    (letterWord bs 1 0 : ℂ)
  have hp : s + Δ ∈ sicPack_wordCrossedProductPoleSet (letterWord bs) τ F := by
    apply Finset.mem_image.mpr
    refine ⟨j, Finset.mem_filter.mpr ⟨hjF, hj⟩, ?_⟩
    dsimp [s, Δ]
    rw [← ofReal_fltDenominator]
    ring_nf
  have hA := wordCrossed_residue_sum_residue_zero_at_rational h ℓ v₁ v₂ w j
    hj hjδ hv
  have hB := hRP (s + Δ) hp
  have hJres : Tendsto (fun ζ : ℂ => (ζ - s) *
      fiveTermWordDifferenceSum bs ℓ v₁ w
        (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ ζ)
      (𝓝[≠] s) (𝓝 (-RP (s + Δ))) := by
    simpa only [zero_sub] using
      wordCrossed_difference_residue_limit h ℓ v₁ w
        (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) hw hy s 0 (RP (s + Δ))
        (by simpa only [s] using hA) (by simpa only [Δ] using hB)
  have hJmer := wordCrossed_difference_meromorphicAt h ℓ v₁ w
    (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) hw hy s
  have hsquare := eventually_rectBoundaryIntegral_square_eq_residue hJmer hJres
  have heq : (((fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
      (letterWord bs 1 0 : ℝ) +
      (j : ℝ) / (letterWord bs 1 0 : ℝ)) : ℂ) = s + Δ := by
    dsimp [s, Δ]
    rw [← ofReal_fltDenominator]
    ring_nf
  simpa only [heq, s, mul_neg, neg_mul] using hsquare
private def wordCrossedResidueAtPosition (bs : List ℤ) (τ : ℝ)
    (ℓ v₁ v₂ : ℤ) (w : ℝ) (s : ℂ) : ℂ := by
  classical
  exact ∑ m : FiveTermIndex (letterWord bs),
    if h : ∃ k : ℤ,
      s = fiveTermStripPolePosition (letterWord bs) τ ((m : ℕ) : ℤ) k then
      fiveTermWordKernelResidue bs ℓ v₁ w
        (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ ((m : ℕ) : ℤ)
        (s - ((m : ℕ) : ℂ) *
          fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
            (letterWord bs 1 0 : ℂ))
    else 0
private lemma wordCrossed_residue_sum_limit_at_special_position {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (ℓ v₁ v₂ : ℤ) (w : ℝ) (s : ℂ)
    (hs : s.re ≤ (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
      (letterWord bs 1 0 : ℝ))
    (hden : ∀ m : FiveTermIndex (letterWord bs),
      meromorphicOrderAt
        (fun ζ : ℂ => faddeevWord bs (((m : ℕ) : ℤ) + v₁) 0
          (ζ + fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ)
        (s - ((m : ℕ) : ℂ) *
          fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
            (letterWord bs 1 0 : ℂ)) ≤ 0) :
    Tendsto (fun ζ : ℂ => (ζ - s) *
      fiveTermWordResidueSum bs ℓ v₁ w
        (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ ζ)
      (𝓝[≠] s) (𝓝 (wordCrossedResidueAtPosition bs τ ℓ v₁ v₂ w s)) := by
  classical
  have ht (m : FiveTermIndex (letterWord bs)) :
      Tendsto (fun ζ : ℂ => (ζ - s) *
        fiveTermWordResidueKernel bs ℓ v₁ w
          (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ ((m : ℕ) : ℤ)
          (ζ - ((m : ℕ) : ℂ) *
            fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
              (letterWord bs 1 0 : ℂ))) (𝓝[≠] s)
        (𝓝 (if h : ∃ k : ℤ,
          s = fiveTermStripPolePosition (letterWord bs) τ ((m : ℕ) : ℤ) k then
            fiveTermWordKernelResidue bs ℓ v₁ w
              (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ ((m : ℕ) : ℤ)
              (s - ((m : ℕ) : ℂ) *
                fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
                  (letterWord bs 1 0 : ℂ))
          else 0)) := by
    split_ifs with hp
    · obtain ⟨k, hk⟩ := hp
      have hlim := tendsto_sub_mul_fiveTermWordResidueKernel_sub h ℓ w
        ((m : ℕ) : ℤ) k v₁ v₂
      rw [hk]
      have harg : fiveTermStripPolePosition (letterWord bs) τ ((m : ℕ) : ℤ) k -
          ((m : ℕ) : ℂ) *
            fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
              (letterWord bs 1 0 : ℂ) =
          (fiveTermLatticeArgument (letterWord bs) τ ((m : ℕ) : ℤ) k : ℂ) := by
        unfold fiveTermStripPolePosition
        rw [← ofReal_fltDenominator]
        push_cast
        ring
      rw [harg]
      exact hlim
    · have hnot : ∀ k : ℤ,
          s ≠ fiveTermStripPolePosition (letterWord bs) τ ((m : ℕ) : ℤ) k := by
        simpa only [not_exists] using hp
      have hnum := wordCrossed_numerator_order_nonneg_below_width h
        ((m : ℕ) : ℤ) s hs
      exact sicPack_wordCrossed_shifted_term_residue_zero h ℓ v₁ v₂ w m s hnot hnum (hden m)
  have hsum := tendsto_finsetSum Finset.univ (fun m _ => ht m)
  unfold wordCrossedResidueAtPosition
  convert hsum using 1
  funext ζ
  simp only [fiveTermWordResidueSum, Finset.mul_sum]
private lemma wordCrossed_residue_sum_limit_at_zero {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (ℓ v₁ v₂ : ℤ) (w : ℝ)
    (hv : 1 ≤ fiveTermLatticeIndex (letterWord bs) v₁ v₂) :
    Tendsto (fun ζ : ℂ => ζ *
      fiveTermWordResidueSum bs ℓ v₁ w
        (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ ζ)
      (𝓝[≠] 0) (𝓝 (wordCrossedResidueAtPosition bs τ ℓ v₁ v₂ w 0)) := by
  have hδ : (0 : ℝ) ≤ (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
      (letterWord bs 1 0 : ℝ) :=
    (div_pos (sub_pos.mpr h.fixedPoint.one_lt_fltDenominator)
      (by exact_mod_cast h.fixedPoint.lowerLeft_pos)).le
  have hden (m : FiveTermIndex (letterWord bs)) :
      meromorphicOrderAt
        (fun ζ : ℂ => faddeevWord bs (((m : ℕ) : ℤ) + v₁) 0
          (ζ + fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ)
        (0 - ((m : ℕ) : ℂ) *
          fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
            (letterWord bs 1 0 : ℂ)) ≤ 0 := by
    convert sicPack_wordCrossed_denominator_order_nonpos_at_rational h
      ((m : ℕ) : ℤ) v₁ v₂ 0 (by omega) hv using 1
    push_cast
    ring_nf
  simpa only [sub_zero, Complex.zero_re] using
    wordCrossed_residue_sum_limit_at_special_position h ℓ v₁ v₂ w 0 hδ hden
private lemma wordCrossed_residue_sum_limit_at_width {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (ℓ v₁ v₂ : ℤ) (w : ℝ)
    (hv : fiveTermLatticeIndex (letterWord bs) v₁ v₂ ≤
      finiteDilogOrder (letterWord bs)) :
    let δ : ℝ := (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
      (letterWord bs 1 0 : ℝ)
    Tendsto (fun ζ : ℂ => (ζ - (δ : ℂ)) *
      fiveTermWordResidueSum bs ℓ v₁ w
        (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ ζ)
      (𝓝[≠] (δ : ℂ))
      (𝓝 (wordCrossedResidueAtPosition bs τ ℓ v₁ v₂ w (δ : ℂ))) := by
  dsimp
  let δ : ℝ := (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
    (letterWord bs 1 0 : ℝ)
  have hβ : -((v₁ : ℝ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
      (letterWord bs 1 0 : ℝ) +
      fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) ≤ δ := by
    dsimp [δ]
    rw [sicPack_wordCrossed_beta_eq_spacing_index h.fixedPoint v₁ v₂,
      sicPack_wordCrossed_width_eq_spacing_mul_order h.fixedPoint]
    have hvR : (fiveTermLatticeIndex (letterWord bs) v₁ v₂ : ℝ) ≤
        (finiteDilogOrder (letterWord bs) : ℝ) := by exact_mod_cast hv
    exact mul_le_mul_of_nonneg_left hvR (sicPack_wordCrossed_spacing_pos h.fixedPoint).le
  have hden (m : FiveTermIndex (letterWord bs)) :
      meromorphicOrderAt
        (fun ζ : ℂ => faddeevWord bs (((m : ℕ) : ℤ) + v₁) 0
          (ζ + fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ)
        ((δ : ℂ) - ((m : ℕ) : ℂ) *
          fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
            (letterWord bs 1 0 : ℂ)) ≤ 0 := by
    apply meromorphicOrderAt_faddeevWord_denominator_nonpos h
    have hre : ((δ : ℂ) - ((m : ℕ) : ℂ) *
        fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
          (letterWord bs 1 0 : ℂ)).re =
        δ - ((m : ℕ) : ℝ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
          (letterWord bs 1 0 : ℝ) := by
      rw [← ofReal_fltDenominator]
      norm_cast
    rw [hre]
    have hsum : (-((((m : ℕ) : ℤ) + v₁ : ℤ) : ℝ)) *
        fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
        (letterWord bs 1 0 : ℝ) -
        fiveTermLatticeArgument (letterWord bs) τ v₁ v₂ =
        -((v₁ : ℝ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
          (letterWord bs 1 0 : ℝ) +
          fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) -
          ((m : ℕ) : ℝ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
            (letterWord bs 1 0 : ℝ) := by
      push_cast
      ring
    rw [hsum]
    dsimp [δ]
    linarith
  have hs : (δ : ℂ).re ≤ (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
      (letterWord bs 1 0 : ℝ) := by dsimp [δ]; norm_cast
  exact wordCrossed_residue_sum_limit_at_special_position h ℓ v₁ v₂ w
    (δ : ℂ) hs hden
private lemma wordCrossed_zero_square_correction {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (ℓ v₁ v₂ : ℤ) (w : ℝ)
    (hv₁ : 1 ≤ fiveTermLatticeIndex (letterWord bs) v₁ v₂)
    (hv₂ : fiveTermLatticeIndex (letterWord bs) v₁ v₂ ≤
      finiteDilogOrder (letterWord bs))
    (hw : Complex.exp (2 * Real.pi * I *
        ((w : ℂ) / fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ))) =
      Complex.exp (2 * Real.pi * I * ((w : ℂ) + (ℓ - 1) * (τ : ℂ))))
    (hy : Complex.exp (2 * Real.pi * I *
        ((fiveTermLatticeArgument (letterWord bs) τ v₁ v₂ : ℂ) /
          fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ))) =
      Complex.exp (2 * Real.pi * I *
        ((fiveTermLatticeArgument (letterWord bs) τ v₁ v₂ : ℂ) + v₁ * (τ : ℂ)))) :
    let δ : ℝ := (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
      (letterWord bs 1 0 : ℝ)
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      rectBoundaryIntegral
        (fiveTermWordDifferenceSum bs ℓ v₁ w
          (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ)
        (-(r + r * I)) (r + r * I) =
      2 * Real.pi * I *
        (wordCrossedResidueAtPosition bs τ ℓ v₁ v₂ w 0 -
          wordCrossedResidueAtPosition bs τ ℓ v₁ v₂ w (δ : ℂ)) := by
  dsimp
  let δR : ℝ := (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
    (letterWord bs 1 0 : ℝ)
  let δ : ℂ := (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) - 1) /
    (letterWord bs 1 0 : ℂ)
  have hA := wordCrossed_residue_sum_limit_at_zero h ℓ v₁ v₂ w hv₁
  have hB := wordCrossed_residue_sum_limit_at_width h ℓ v₁ v₂ w hv₂
  change Tendsto (fun ζ : ℂ => (ζ - (δR : ℂ)) *
      fiveTermWordResidueSum bs ℓ v₁ w
        (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ ζ)
      (𝓝[≠] (δR : ℂ))
      (𝓝 (wordCrossedResidueAtPosition bs τ ℓ v₁ v₂ w (δR : ℂ))) at hB
  have hδ : (δR : ℂ) = δ := by
    dsimp [δR, δ]
    rw [← ofReal_fltDenominator]
    norm_cast
  rw [hδ] at hB
  have hB' : Tendsto (fun ζ : ℂ => (ζ - δ) *
      fiveTermWordResidueSum bs ℓ v₁ w
        (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ ζ)
      (𝓝[≠] δ) (𝓝 (wordCrossedResidueAtPosition bs τ ℓ v₁ v₂ w δ)) := hB
  have hJres := wordCrossed_difference_residue_limit h ℓ v₁ w
    (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) hw hy 0
    (wordCrossedResidueAtPosition bs τ ℓ v₁ v₂ w 0)
    (wordCrossedResidueAtPosition bs τ ℓ v₁ v₂ w δ)
    (by simpa only [sub_zero] using hA)
    (by simpa only [zero_add] using hB')
  have hJmer := wordCrossed_difference_meromorphicAt h ℓ v₁ w
    (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) hw hy 0
  have hsquare := eventually_rectBoundaryIntegral_square_eq_residue hJmer hJres
  change ∀ᶠ r : ℝ in 𝓝[>] 0,
    rectBoundaryIntegral
      (fiveTermWordDifferenceSum bs ℓ v₁ w
        (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ)
      (-(r + r * I)) (r + r * I) =
      2 * Real.pi * I *
        (wordCrossedResidueAtPosition bs τ ℓ v₁ v₂ w 0 -
          wordCrossedResidueAtPosition bs τ ℓ v₁ v₂ w (δR : ℂ))
  rw [hδ]
  simpa only [zero_sub, zero_add] using hsquare
private lemma wordCrossed_window_kernel_residue_type {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (u₁ u₂ v₁ v₂ : ℤ)
    (hv : 1 ≤ fiveTermLatticeIndex (letterWord bs) v₁ v₂)
    (mk : ℤ × ℤ)
    (hmk : mk ∈ fiveTermWindow (letterWord bs)
      (-finiteDilogOrder (letterWord bs) - fiveTermLatticeIndex (letterWord bs) v₁ v₂)) :
    fiveTermWordKernelResidue bs (u₁ + 1) v₁
      (fiveTermLatticeArgument (letterWord bs) τ u₁ u₂)
      (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ mk.1
      (fiveTermLatticeArgument (letterWord bs) τ mk.1 mk.2) =
    fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
      (2 * Real.pi * I * (1 - fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ))) *
      fixedBicharacter (letterWord bs) (finiteDilogOrder (letterWord bs))
        (fiveTermCharacteristicResidue (letterWord bs) mk.1 mk.2)
        (fiveTermCharacteristicResidue (letterWord bs) u₁ u₂) *
      (finiteDilogEMinus (letterWord bs) τ
          (fiveTermCharacteristicResidue (letterWord bs) mk.1 mk.2) /
        finiteDilogEMinus (letterWord bs) τ
          (fiveTermCharacteristicResidue (letterWord bs) mk.1 mk.2 +
            fiveTermCharacteristicResidue (letterWord bs) v₁ v₂)) := by
  obtain ⟨_, _, hlo, hhi⟩ :=
    (mem_fiveTermWindow h.fixedPoint _ mk).mp hmk
  have hS : fiveTermLatticeIndex (letterWord bs) mk.1 mk.2 < 0 := by omega
  have hSv : fiveTermLatticeIndex (letterWord bs) (mk.1 + v₁) (mk.2 + v₂) < 0 := by
    rw [fiveTermLatticeIndex_add]
    omega
  rw [fiveTermWordKernelResidue_eq_of_types h mk.1 mk.2 u₁ u₂ v₁ v₂]
  simp only [not_le.mpr hS, not_le.mpr hSv, ↓reduceIte]
  rw [fiveTermCharacteristicResidue_add]
private lemma wordCrossed_window_residue_sum_eq {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) [NeZero (finiteDilogOrder (letterWord bs))]
    (u₁ u₂ v₁ v₂ : ℤ)
    (hv : 1 ≤ fiveTermLatticeIndex (letterWord bs) v₁ v₂) :
    (∑ mk ∈ fiveTermWindow (letterWord bs)
        (-finiteDilogOrder (letterWord bs) - fiveTermLatticeIndex (letterWord bs) v₁ v₂),
      fiveTermWordKernelResidue bs (u₁ + 1) v₁
        (fiveTermLatticeArgument (letterWord bs) τ u₁ u₂)
        (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ mk.1
        (fiveTermLatticeArgument (letterWord bs) τ mk.1 mk.2)) =
      fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
        (2 * Real.pi * I * (1 - fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ))) *
        ∑ g : finiteDilogGroup (letterWord bs),
          fixedBicharacter (letterWord bs) (finiteDilogOrder (letterWord bs)) g
            (fiveTermCharacteristicResidue (letterWord bs) u₁ u₂) *
          (finiteDilogEMinus (letterWord bs) τ g /
            finiteDilogEMinus (letterWord bs) τ
              (g + fiveTermCharacteristicResidue (letterWord bs) v₁ v₂)) := by
  let f : (Fin 2 → ZMod (finiteDilogOrder (letterWord bs))) → ℂ := fun g =>
    fixedBicharacter (letterWord bs) (finiteDilogOrder (letterWord bs)) g
      (fiveTermCharacteristicResidue (letterWord bs) u₁ u₂) *
      (finiteDilogEMinus (letterWord bs) τ g /
        finiteDilogEMinus (letterWord bs) τ
          (g + fiveTermCharacteristicResidue (letterWord bs) v₁ v₂))
  calc
    _ = ∑ mk ∈ fiveTermWindow (letterWord bs)
        (-finiteDilogOrder (letterWord bs) - fiveTermLatticeIndex (letterWord bs) v₁ v₂),
          fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
            (2 * Real.pi * I *
              (1 - fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ))) *
            f (fiveTermCharacteristicResidue (letterWord bs) mk.1 mk.2) := by
      apply Finset.sum_congr rfl
      intro mk hmk
      simpa only [f, mul_assoc] using
        wordCrossed_window_kernel_residue_type h u₁ u₂ v₁ v₂ hv mk hmk
    _ = _ := by
      rw [← Finset.mul_sum]
      rw [sum_fiveTermWindow h.fixedPoint _ f]
private lemma wordCrossed_residue_at_position_eq_window {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (ℓ v₁ v₂ : ℤ) (w : ℝ) (a : ℤ) (s : ℂ)
    (hmem : ∀ (m k : ℤ), 0 ≤ m → m < letterWord bs 1 0 →
      s = fiveTermStripPolePosition (letterWord bs) τ m k →
      (m, k) ∈ fiveTermWindow (letterWord bs) a) :
    wordCrossedResidueAtPosition bs τ ℓ v₁ v₂ w s =
      ∑ mk ∈ fiveTermWindow (letterWord bs) a with
        fiveTermStripPolePosition (letterWord bs) τ mk.1 mk.2 = s,
        fiveTermWordKernelResidue bs ℓ v₁ w
          (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ mk.1
          (fiveTermLatticeArgument (letterWord bs) τ mk.1 mk.2) := by
  classical
  let M : Finset (FiveTermIndex (letterWord bs)) :=
    Finset.univ.filter (fun m => ∃ k : ℤ,
      s = fiveTermStripPolePosition (letterWord bs) τ ((m : ℕ) : ℤ) k)
  have hsum : wordCrossedResidueAtPosition bs τ ℓ v₁ v₂ w s =
      ∑ m ∈ M,
        fiveTermWordKernelResidue bs ℓ v₁ w
          (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ ((m : ℕ) : ℤ)
          (s - ((m : ℕ) : ℂ) *
            fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
              (letterWord bs 1 0 : ℂ)) := by
    unfold wordCrossedResidueAtPosition M
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m _
    split_ifs <;> rfl
  rw [hsum]
  dsimp only [M]
  apply Finset.sum_bij
    (fun (m : FiveTermIndex (letterWord bs)) (hm : m ∈ M) =>
      (((m : ℕ) : ℤ), Classical.choose (Finset.mem_filter.mp hm).2))
  · intro m hm
    have hp := Classical.choose_spec (Finset.mem_filter.mp hm).2
    have hrange := fiveTermIndex_range h.fixedPoint m
    exact Finset.mem_filter.mpr ⟨hmem _ _ hrange.1 hrange.2 hp, hp.symm⟩
  · intro m hm n hn hmn
    apply Fin.ext
    have hfst := congrArg Prod.fst hmn
    dsimp at hfst
    exact_mod_cast hfst
  · intro mk hmk
    obtain ⟨hmkW, hmkP⟩ := Finset.mem_filter.mp hmk
    obtain ⟨hm0, hm1, _, _⟩ := (mem_fiveTermWindow h.fixedPoint a mk).mp hmkW
    have hc : 0 < letterWord bs 1 0 := h.fixedPoint.lowerLeft_pos
    have hlt : mk.1.toNat < (letterWord bs 1 0).toNat :=
      (Int.toNat_lt_toNat hc).2 hm1
    let m : FiveTermIndex (letterWord bs) := ⟨mk.1.toNat, hlt⟩
    have hmeq : (((m : ℕ) : ℤ)) = mk.1 := Int.toNat_of_nonneg hm0
    have hmM : m ∈ M := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, mk.2, ?_⟩
      rw [hmeq]
      exact hmkP.symm
    refine ⟨m, hmM, Prod.ext hmeq ?_⟩
    apply fiveTermStripPolePosition_injective h.fixedPoint mk.1
    have hp := Classical.choose_spec (Finset.mem_filter.mp hmM).2
    have hp' : s = fiveTermStripPolePosition (letterWord bs) τ mk.1
        (Classical.choose (Finset.mem_filter.mp hmM).2) := by
      simpa only [hmeq] using hp
    exact hp'.symm.trans hmkP.symm
  · intro m hm
    have hp := Classical.choose_spec (Finset.mem_filter.mp hm).2
    dsimp
    congr 1
    calc
      s - ((m : ℕ) : ℂ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
          (letterWord bs 1 0 : ℂ) =
        fiveTermStripPolePosition (letterWord bs) τ ((m : ℕ) : ℤ)
          (Classical.choose (Finset.mem_filter.mp hm).2) -
          ((m : ℕ) : ℂ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
            (letterWord bs 1 0 : ℂ) := by congr 1
      _ = _ := by
        dsimp [fiveTermStripPolePosition]
        rw [← ofReal_fltDenominator]
        push_cast
        ring
private lemma wordCrossed_position_eq_iff_index_eq {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) (m k a : ℤ) :
    fiveTermStripPolePosition γ τ m k =
        ((-(fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) * (a : ℝ) /
          ((γ 1 0 : ℝ) * (finiteDilogOrder γ : ℝ))) : ℂ) ↔
      fiveTermLatticeIndex γ m k = a := by
  have hscale : (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
      ((γ 1 0 : ℝ) * (finiteDilogOrder γ : ℝ)) ≠ 0 :=
    ne_of_gt (sicPack_wordCrossed_spacing_pos h)
  have hreal :
      fiveTermLatticeArgument γ τ m k +
        (m : ℝ) * fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ / (γ 1 0 : ℝ) =
          -(fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) * (a : ℝ) /
            ((γ 1 0 : ℝ) * (finiteDilogOrder γ : ℝ)) ↔
        fiveTermLatticeIndex γ m k = a := by
    rw [fiveTermLatticeArgument_add_mul_eq h]
    have hform (n : ℤ) :
        -(fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) * (n : ℝ) /
            ((γ 1 0 : ℝ) * (finiteDilogOrder γ : ℝ)) =
          -((fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
            ((γ 1 0 : ℝ) * (finiteDilogOrder γ : ℝ))) * n := by ring
    rw [hform (fiveTermLatticeIndex γ m k), hform a]
    constructor
    · intro hp
      exact_mod_cast (mul_left_cancel₀ (neg_ne_zero.mpr hscale) hp)
    · intro hp
      rw [hp]
  dsimp only [fiveTermStripPolePosition]
  exact_mod_cast hreal
private lemma wordCrossed_residue_at_index_eq_window {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (ℓ v₁ v₂ : ℤ) (w : ℝ) (a : ℤ) :
    wordCrossedResidueAtPosition bs τ ℓ v₁ v₂ w
      ((-(fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) * (a : ℝ) /
        ((letterWord bs 1 0 : ℝ) * (finiteDilogOrder (letterWord bs) : ℝ))) : ℂ) =
      ∑ mk ∈ fiveTermWindow (letterWord bs) a with
        fiveTermLatticeIndex (letterWord bs) mk.1 mk.2 = a,
        fiveTermWordKernelResidue bs ℓ v₁ w
          (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ mk.1
          (fiveTermLatticeArgument (letterWord bs) τ mk.1 mk.2) := by
  have hmem (m k : ℤ)
      (hm0 : 0 ≤ m) (hm1 : m < letterWord bs 1 0)
      (hpos : ((-(fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) * (a : ℝ) /
        ((letterWord bs 1 0 : ℝ) * (finiteDilogOrder (letterWord bs) : ℝ))) : ℂ) =
          fiveTermStripPolePosition (letterWord bs) τ m k) :
      (m, k) ∈ fiveTermWindow (letterWord bs) a := by
    have hS := (wordCrossed_position_eq_iff_index_eq h.fixedPoint m k a).1 hpos.symm
    apply (mem_fiveTermWindow h.fixedPoint a (m, k)).2
    rw [hS]
    exact ⟨hm0, hm1, le_refl _, by
      have hN : (0 : ℤ) < finiteDilogOrder (letterWord bs) := by
        exact_mod_cast finiteDilogOrder_pos h.fixedPoint
      omega⟩
  rw [wordCrossed_residue_at_position_eq_window h ℓ v₁ v₂ w a _ hmem]
  simp only [wordCrossed_position_eq_iff_index_eq h.fixedPoint]
private lemma wordCrossed_residue_at_zero_eq_fiber {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (u₁ u₂ v₁ v₂ : ℤ)
    (hv : 1 ≤ fiveTermLatticeIndex (letterWord bs) v₁ v₂) :
    wordCrossedResidueAtPosition bs τ (u₁ + 1) v₁ v₂
      (fiveTermLatticeArgument (letterWord bs) τ u₁ u₂) 0 =
      fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
        (2 * Real.pi * I * (1 - fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ))) *
      ∑ mk ∈ fiveTermWindow (letterWord bs) 0 with
        fiveTermLatticeIndex (letterWord bs) mk.1 mk.2 = 0,
        fixedBicharacter (letterWord bs) (finiteDilogOrder (letterWord bs))
          (fiveTermCharacteristicResidue (letterWord bs) mk.1 mk.2)
          (fiveTermCharacteristicResidue (letterWord bs) u₁ u₂) *
        (finiteDilogE (letterWord bs) τ
            (fiveTermCharacteristicResidue (letterWord bs) mk.1 mk.2) /
          finiteDilogE (letterWord bs) τ
            (fiveTermCharacteristicResidue (letterWord bs) mk.1 mk.2 +
              fiveTermCharacteristicResidue (letterWord bs) v₁ v₂)) := by
  have hfib := wordCrossed_residue_at_index_eq_window h (u₁ + 1) v₁ v₂
    (fiveTermLatticeArgument (letterWord bs) τ u₁ u₂) 0
  have hfib0 : wordCrossedResidueAtPosition bs τ (u₁ + 1) v₁ v₂
      (fiveTermLatticeArgument (letterWord bs) τ u₁ u₂) 0 =
      ∑ mk ∈ fiveTermWindow (letterWord bs) 0 with
        fiveTermLatticeIndex (letterWord bs) mk.1 mk.2 = 0,
        fiveTermWordKernelResidue bs (u₁ + 1) v₁
          (fiveTermLatticeArgument (letterWord bs) τ u₁ u₂)
          (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ mk.1
          (fiveTermLatticeArgument (letterWord bs) τ mk.1 mk.2) := by
    simpa using hfib
  rw [hfib0, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro mk hmk
  have hS := (Finset.mem_filter.mp hmk).2
  have hSv : 0 ≤ fiveTermLatticeIndex (letterWord bs) (mk.1 + v₁) (mk.2 + v₂) := by
    rw [fiveTermLatticeIndex_add, hS]
    omega
  rw [fiveTermWordKernelResidue_eq_of_types h mk.1 mk.2 u₁ u₂ v₁ v₂]
  simp only [hS, hSv, le_refl, ↓reduceIte]
  rw [fiveTermCharacteristicResidue_add]
  ring
private lemma wordCrossed_denominator_class_ne_zero {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) (m k v₁ v₂ : ℤ)
    (hS : fiveTermLatticeIndex γ m k = -finiteDilogOrder γ)
    (hv : 0 < fiveTermLatticeIndex γ v₁ v₂ ∧
      fiveTermLatticeIndex γ v₁ v₂ < finiteDilogOrder γ) :
    fiveTermCharacteristicResidue γ (m + v₁) (k + v₂) ≠ 0 := by
  intro hz
  have hdiv := fiveTermLatticeIndex_dvd_of_residue_zero h (m + v₁) (k + v₂) hz
  rw [fiveTermLatticeIndex_add, hS] at hdiv
  have hVdiv : (finiteDilogOrder γ : ℤ) ∣ fiveTermLatticeIndex γ v₁ v₂ := by
    convert (dvd_refl (finiteDilogOrder γ : ℤ)).add hdiv using 1; omega
  have hzero := Int.eq_zero_of_dvd_of_nonneg_of_lt hv.1.le hv.2 hVdiv
  omega
private lemma wordCrossed_residue_at_width_eq_fiber {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (u₁ u₂ v₁ v₂ : ℤ)
    (hv : 1 ≤ fiveTermLatticeIndex (letterWord bs) v₁ v₂ ∧
      fiveTermLatticeIndex (letterWord bs) v₁ v₂ ≤ finiteDilogOrder (letterWord bs)) :
    wordCrossedResidueAtPosition bs τ (u₁ + 1) v₁ v₂
      (fiveTermLatticeArgument (letterWord bs) τ u₁ u₂)
      (((fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
        (letterWord bs 1 0 : ℝ) : ℝ) : ℂ) =
      fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
        (2 * Real.pi * I * (1 - fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ))) *
      ∑ mk ∈ fiveTermWindow (letterWord bs) (-finiteDilogOrder (letterWord bs)) with
        fiveTermLatticeIndex (letterWord bs) mk.1 mk.2 =
          -finiteDilogOrder (letterWord bs),
        fixedBicharacter (letterWord bs) (finiteDilogOrder (letterWord bs))
          (fiveTermCharacteristicResidue (letterWord bs) mk.1 mk.2)
          (fiveTermCharacteristicResidue (letterWord bs) u₁ u₂) *
        (finiteDilogEMinus (letterWord bs) τ
            (fiveTermCharacteristicResidue (letterWord bs) mk.1 mk.2) /
          finiteDilogE (letterWord bs) τ
            (fiveTermCharacteristicResidue (letterWord bs) mk.1 mk.2 +
              fiveTermCharacteristicResidue (letterWord bs) v₁ v₂)) := by
  have hfib := wordCrossed_residue_at_index_eq_window h (u₁ + 1) v₁ v₂
    (fiveTermLatticeArgument (letterWord bs) τ u₁ u₂)
    (-finiteDilogOrder (letterWord bs))
  have hδ :
      ((-(fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) *
        ((-finiteDilogOrder (letterWord bs) : ℤ) : ℝ) /
        ((letterWord bs 1 0 : ℝ) *
          (finiteDilogOrder (letterWord bs) : ℝ))) : ℂ) =
      (((fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
        (letterWord bs 1 0 : ℝ) : ℝ) : ℂ) := by
    have hN : (finiteDilogOrder (letterWord bs) : ℝ) ≠ 0 := by
      exact_mod_cast (finiteDilogOrder_pos h.fixedPoint).ne'
    have hc : (letterWord bs 1 0 : ℝ) ≠ 0 := by
      exact_mod_cast h.fixedPoint.lowerLeft_pos.ne'
    have hr : -(fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) *
        ((-finiteDilogOrder (letterWord bs) : ℤ) : ℝ) /
          ((letterWord bs 1 0 : ℝ) * (finiteDilogOrder (letterWord bs) : ℝ)) =
        (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
          (letterWord bs 1 0 : ℝ) := by
      push_cast
      field_simp [hc, hN]
    exact_mod_cast hr
  rw [hδ] at hfib
  rw [hfib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro mk hmk
  have hS := (Finset.mem_filter.mp hmk).2
  have hN := finiteDilogOrder_pos h.fixedPoint
  have hSneg : fiveTermLatticeIndex (letterWord bs) mk.1 mk.2 < 0 := by omega
  have hSv : fiveTermLatticeIndex (letterWord bs) (mk.1 + v₁) (mk.2 + v₂) =
      -finiteDilogOrder (letterWord bs) + fiveTermLatticeIndex (letterWord bs) v₁ v₂ := by
    rw [fiveTermLatticeIndex_add, hS]
  rw [fiveTermWordKernelResidue_eq_of_types h mk.1 mk.2 u₁ u₂ v₁ v₂]
  simp only [not_le.mpr hSneg, ↓reduceIte]
  by_cases hV : fiveTermLatticeIndex (letterWord bs) v₁ v₂ =
      finiteDilogOrder (letterWord bs)
  · have hSv0 : 0 ≤ fiveTermLatticeIndex (letterWord bs) (mk.1 + v₁) (mk.2 + v₂) := by
      rw [hSv, hV]
      omega
    simp only [hSv0, ↓reduceIte]
    rw [fiveTermCharacteristicResidue_add]
    ring
  · have hSvneg : fiveTermLatticeIndex (letterWord bs) (mk.1 + v₁) (mk.2 + v₂) < 0 := by
      rw [hSv]
      omega
    have hclass := wordCrossed_denominator_class_ne_zero h.fixedPoint
      mk.1 mk.2 v₁ v₂ hS ⟨by omega, by omega⟩
    simp only [not_le.mpr hSvneg, ↓reduceIte]
    rw [finiteDilogEMinus_of_ne_zero h.fixedPoint hclass,
      fiveTermCharacteristicResidue_add]
    ring
private lemma wordCrossed_zero_fiber_value_difference {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) [NeZero (finiteDilogOrder (letterWord bs))]
    (u₁ u₂ v₁ v₂ : ℤ) :
    (∑ mk ∈ fiveTermWindow (letterWord bs) 0 with
        fiveTermLatticeIndex (letterWord bs) mk.1 mk.2 = 0,
        fixedBicharacter (letterWord bs) (finiteDilogOrder (letterWord bs))
          (fiveTermCharacteristicResidue (letterWord bs) mk.1 mk.2)
          (fiveTermCharacteristicResidue (letterWord bs) u₁ u₂) *
        (finiteDilogE (letterWord bs) τ
            (fiveTermCharacteristicResidue (letterWord bs) mk.1 mk.2) /
          finiteDilogE (letterWord bs) τ
            (fiveTermCharacteristicResidue (letterWord bs) mk.1 mk.2 +
              fiveTermCharacteristicResidue (letterWord bs) v₁ v₂))) -
      (∑ mk ∈ fiveTermWindow (letterWord bs) (-finiteDilogOrder (letterWord bs)) with
        fiveTermLatticeIndex (letterWord bs) mk.1 mk.2 =
          -finiteDilogOrder (letterWord bs),
        fixedBicharacter (letterWord bs) (finiteDilogOrder (letterWord bs))
          (fiveTermCharacteristicResidue (letterWord bs) mk.1 mk.2)
          (fiveTermCharacteristicResidue (letterWord bs) u₁ u₂) *
        (finiteDilogEMinus (letterWord bs) τ
            (fiveTermCharacteristicResidue (letterWord bs) mk.1 mk.2) /
          finiteDilogE (letterWord bs) τ
            (fiveTermCharacteristicResidue (letterWord bs) mk.1 mk.2 +
              fiveTermCharacteristicResidue (letterWord bs) v₁ v₂))) =
      (finiteDilogE (letterWord bs) τ 0 - finiteDilogEMinus (letterWord bs) τ 0) /
        finiteDilogE (letterWord bs) τ
          (fiveTermCharacteristicResidue (letterWord bs) v₁ v₂) := by
  let f : (Fin 2 → ZMod (finiteDilogOrder (letterWord bs))) → ℂ := fun g =>
    fixedBicharacter (letterWord bs) (finiteDilogOrder (letterWord bs)) g
      (fiveTermCharacteristicResidue (letterWord bs) u₁ u₂) *
      (finiteDilogEMinus (letterWord bs) τ g /
        finiteDilogE (letterWord bs) τ
          (g + fiveTermCharacteristicResidue (letterWord bs) v₁ v₂))
  have htransport := sum_fiveTermWindow_index_sub h.fixedPoint 0 f
  simp only [zero_sub] at htransport
  change (∑ mk ∈ fiveTermWindow (letterWord bs) 0 with
        fiveTermLatticeIndex (letterWord bs) mk.1 mk.2 = 0,
        fixedBicharacter (letterWord bs) (finiteDilogOrder (letterWord bs))
          (fiveTermCharacteristicResidue (letterWord bs) mk.1 mk.2)
          (fiveTermCharacteristicResidue (letterWord bs) u₁ u₂) *
        (finiteDilogE (letterWord bs) τ
            (fiveTermCharacteristicResidue (letterWord bs) mk.1 mk.2) /
          finiteDilogE (letterWord bs) τ
            (fiveTermCharacteristicResidue (letterWord bs) mk.1 mk.2 +
              fiveTermCharacteristicResidue (letterWord bs) v₁ v₂))) -
      (∑ mk ∈ fiveTermWindow (letterWord bs) (-finiteDilogOrder (letterWord bs)) with
        fiveTermLatticeIndex (letterWord bs) mk.1 mk.2 =
          -finiteDilogOrder (letterWord bs),
        f (fiveTermCharacteristicResidue (letterWord bs) mk.1 mk.2)) = _
  rw [← htransport, ← Finset.sum_sub_distrib]
  have hzero : (0, 0) ∈ fiveTermWindow (letterWord bs) 0 := by
    apply (mem_fiveTermWindow h.fixedPoint 0 (0, 0)).2
    have hc : (0 : ℤ) < letterWord bs 1 0 := h.fixedPoint.lowerLeft_pos
    have hN : 0 < finiteDilogOrder (letterWord bs) :=
      finiteDilogOrder_pos h.fixedPoint
    simpa [fiveTermLatticeIndex] using
      (show 0 ≤ (0 : ℤ) ∧ 0 < letterWord bs 1 0 ∧
        0 ≤ (0 : ℤ) ∧ 0 < finiteDilogOrder (letterWord bs) from
        ⟨le_refl _, hc, le_refl _, hN⟩)
  have hzeroF : (0, 0) ∈
      (fiveTermWindow (letterWord bs) 0).filter
        (fun mk => fiveTermLatticeIndex (letterWord bs) mk.1 mk.2 = 0) :=
    Finset.mem_filter.mpr ⟨hzero, by simp [fiveTermLatticeIndex]⟩
  have h00 : fiveTermCharacteristicResidue (letterWord bs) 0 0 = 0 := by
    apply (fiveTermCharacteristicResidue_eq_zero_iff h.fixedPoint 0 0).2
    exact ⟨0, 0, by simp, by simp⟩
  rw [Finset.sum_eq_single (0, 0)]
  · simp only [f, h00, zero_add, fixedBicharacter_zero_left, one_mul]
    ring
  · intro mk hmk hne
    have hmkW := (Finset.mem_filter.mp hmk).1
    have hclass : fiveTermCharacteristicResidue (letterWord bs) mk.1 mk.2 ≠ 0 := by
      intro hz
      have heq := fiveTermCharacteristicResidue_injOn h.fixedPoint 0 hmkW hzero
      apply hne
      apply heq
      exact hz.trans h00.symm
    simp [f, finiteDilogEMinus_of_ne_zero h.fixedPoint hclass]
  · simp [hzeroF]
private lemma wordCrossed_zero_residue_difference {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) [NeZero (finiteDilogOrder (letterWord bs))]
    (u₁ u₂ v₁ v₂ : ℤ)
    (hv : 1 ≤ fiveTermLatticeIndex (letterWord bs) v₁ v₂ ∧
      fiveTermLatticeIndex (letterWord bs) v₁ v₂ ≤ finiteDilogOrder (letterWord bs))
    (hv0 : fiveTermCharacteristicResidue (letterWord bs) v₁ v₂ ≠ 0) :
    wordCrossedResidueAtPosition bs τ (u₁ + 1) v₁ v₂
        (fiveTermLatticeArgument (letterWord bs) τ u₁ u₂) 0 -
      wordCrossedResidueAtPosition bs τ (u₁ + 1) v₁ v₂
        (fiveTermLatticeArgument (letterWord bs) τ u₁ u₂)
        (((fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
          (letterWord bs 1 0 : ℝ) : ℝ) : ℂ) =
      fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
        (2 * Real.pi * I * (1 - fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ))) *
        ((finiteDilogE (letterWord bs) τ 0 - finiteDilogEMinus (letterWord bs) τ 0) /
          finiteDilogEMinus (letterWord bs) τ
            (fiveTermCharacteristicResidue (letterWord bs) v₁ v₂)) := by
  rw [wordCrossed_residue_at_zero_eq_fiber h u₁ u₂ v₁ v₂ hv.1,
    wordCrossed_residue_at_width_eq_fiber h u₁ u₂ v₁ v₂ hv]
  rw [← mul_sub, wordCrossed_zero_fiber_value_difference h u₁ u₂ v₁ v₂]
  rw [finiteDilogEMinus_of_ne_zero h.fixedPoint hv0]
private lemma wordCrossed_finite_values_correction {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) [NeZero (finiteDilogOrder (letterWord bs))]
    (u₁ u₂ v₁ v₂ : ℤ) :
    (∑ g : finiteDilogGroup (letterWord bs),
        fixedBicharacter (letterWord bs) (finiteDilogOrder (letterWord bs)) g
          (fiveTermCharacteristicResidue (letterWord bs) u₁ u₂) *
        (finiteDilogEMinus (letterWord bs) τ g /
          finiteDilogEMinus (letterWord bs) τ
            (g + fiveTermCharacteristicResidue (letterWord bs) v₁ v₂))) +
      (finiteDilogE (letterWord bs) τ 0 - finiteDilogEMinus (letterWord bs) τ 0) /
        finiteDilogEMinus (letterWord bs) τ
          (fiveTermCharacteristicResidue (letterWord bs) v₁ v₂) =
      ∑ g : finiteDilogGroup (letterWord bs),
        fixedBicharacter (letterWord bs) (finiteDilogOrder (letterWord bs)) g
          (fiveTermCharacteristicResidue (letterWord bs) u₁ u₂) *
        (finiteDilogE (letterWord bs) τ g /
          finiteDilogEMinus (letterWord bs) τ
            (g + fiveTermCharacteristicResidue (letterWord bs) v₁ v₂)) := by
  classical
  have hdiff :
      (∑ g : finiteDilogGroup (letterWord bs),
        fixedBicharacter (letterWord bs) (finiteDilogOrder (letterWord bs)) g
          (fiveTermCharacteristicResidue (letterWord bs) u₁ u₂) *
        (finiteDilogE (letterWord bs) τ g /
          finiteDilogEMinus (letterWord bs) τ
            (g + fiveTermCharacteristicResidue (letterWord bs) v₁ v₂))) -
      (∑ g : finiteDilogGroup (letterWord bs),
        fixedBicharacter (letterWord bs) (finiteDilogOrder (letterWord bs)) g
          (fiveTermCharacteristicResidue (letterWord bs) u₁ u₂) *
        (finiteDilogEMinus (letterWord bs) τ g /
          finiteDilogEMinus (letterWord bs) τ
            (g + fiveTermCharacteristicResidue (letterWord bs) v₁ v₂))) =
      (finiteDilogE (letterWord bs) τ 0 - finiteDilogEMinus (letterWord bs) τ 0) /
        finiteDilogEMinus (letterWord bs) τ
          (fiveTermCharacteristicResidue (letterWord bs) v₁ v₂) := by
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single (0 : finiteDilogGroup (letterWord bs))]
    · simp [fixedBicharacter_zero_left]
      ring
    · intro g hg hne
      have hg0 : (g : Fin 2 → ZMod (finiteDilogOrder (letterWord bs))) ≠ 0 := by
        intro hz
        exact hne (Subtype.ext hz)
      rw [finiteDilogEMinus_of_ne_zero h.fixedPoint hg0]
      ring
    · simp
  linear_combination -hdiff
private lemma wordCrossed_positive_square_sum {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (ℓ v₁ v₂ : ℤ) (w β : ℝ) (F : Finset ℤ)
    (hβle : β ≤ (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
      (letterWord bs 1 0 : ℝ))
    (hF : ∀ j : ℤ, j ∈ F ↔ 0 ≤ j ∧
      (j : ℝ) / (letterWord bs 1 0 : ℝ) < β)
    (hv : 1 ≤ fiveTermLatticeIndex (letterWord bs) v₁ v₂)
    (hw : Complex.exp (2 * Real.pi * I *
        ((w : ℂ) / fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ))) =
      Complex.exp (2 * Real.pi * I * ((w : ℂ) + (ℓ - 1) * (τ : ℂ))))
    (hy : Complex.exp (2 * Real.pi * I *
        ((fiveTermLatticeArgument (letterWord bs) τ v₁ v₂ : ℂ) /
          fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ))) =
      Complex.exp (2 * Real.pi * I *
        ((fiveTermLatticeArgument (letterWord bs) τ v₁ v₂ : ℂ) + v₁ * (τ : ℂ))))
    (RP : ℂ → ℂ)
    (hRP : ∀ s ∈ sicPack_wordCrossedProductPoleSet (letterWord bs) τ F,
      Tendsto (fun ζ : ℂ => (ζ - s) *
        fiveTermWordResidueSum bs ℓ v₁ w
          (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ ζ)
        (𝓝[≠] s) (𝓝 (RP s))) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      (∑ j ∈ F.filter (0 < ·), rectBoundaryIntegral
        (fiveTermWordDifferenceSum bs ℓ v₁ w
          (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ)
        ((j : ℂ) / (letterWord bs 1 0 : ℂ) - (r + r * I))
        ((j : ℂ) / (letterWord bs 1 0 : ℂ) + (r + r * I))) =
      -(2 * Real.pi * I) *
        (∑ s ∈ sicPack_wordCrossedProductPoleSet (letterWord bs) τ F, RP s) := by
  classical
  let G := F.filter (0 < ·)
  have hpositive : ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∀ j ∈ G,
        rectBoundaryIntegral
          (fiveTermWordDifferenceSum bs ℓ v₁ w
            (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ)
          ((j : ℂ) / (letterWord bs 1 0 : ℂ) - (r + r * I))
          ((j : ℂ) / (letterWord bs 1 0 : ℂ) + (r + r * I)) =
        -(2 * Real.pi * I) *
          RP (((fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
            (letterWord bs 1 0 : ℝ) +
            (j : ℝ) / (letterWord bs 1 0 : ℝ)) : ℂ) := by
    apply (Finset.eventually_all G).2
    intro j hjG
    obtain ⟨hjF, hj⟩ := Finset.mem_filter.mp hjG
    apply wordCrossed_positive_square_correction h ℓ v₁ v₂ w F j hjF hj
      (le_trans (le_of_lt ((hF j).1 hjF).2) hβle) hv hw hy RP hRP
  filter_upwards [hpositive] with r hrP
  have hsumImage :
      (∑ s ∈ sicPack_wordCrossedProductPoleSet (letterWord bs) τ F, RP s) =
        ∑ j ∈ G,
          RP (((fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
            (letterWord bs 1 0 : ℝ) +
            (j : ℝ) / (letterWord bs 1 0 : ℝ)) : ℂ) := by
    dsimp [sicPack_wordCrossedProductPoleSet, G]
    apply Finset.sum_image
    intro a ha b hb hab
    exact sicPack_wordCrossed_product_position_injective h.fixedPoint hab
  have hG : (∑ j ∈ G, rectBoundaryIntegral
        (fiveTermWordDifferenceSum bs ℓ v₁ w
          (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ)
        ((j : ℂ) / (letterWord bs 1 0 : ℂ) - (r + r * I))
        ((j : ℂ) / (letterWord bs 1 0 : ℂ) + (r + r * I))) =
      -(2 * Real.pi * I) *
        (∑ s ∈ sicPack_wordCrossedProductPoleSet (letterWord bs) τ F, RP s) := by
    calc
      _ = ∑ j ∈ G, -(2 * Real.pi * I) *
          RP (((fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
            (letterWord bs 1 0 : ℝ) +
            (j : ℝ) / (letterWord bs 1 0 : ℝ)) : ℂ) := by
        apply Finset.sum_congr rfl
        exact hrP
      _ = _ := by
        rw [← Finset.mul_sum]
        rw [hsumImage]
  exact hG
private lemma wordCrossed_square_sum {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (ℓ v₁ v₂ : ℤ) (w β : ℝ) (F : Finset ℤ)
    (hβpos : 0 < β)
    (hβle : β ≤ (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
      (letterWord bs 1 0 : ℝ))
    (hF : ∀ j : ℤ, j ∈ F ↔ 0 ≤ j ∧
      (j : ℝ) / (letterWord bs 1 0 : ℝ) < β)
    (hv : 1 ≤ fiveTermLatticeIndex (letterWord bs) v₁ v₂ ∧
      fiveTermLatticeIndex (letterWord bs) v₁ v₂ ≤ finiteDilogOrder (letterWord bs))
    (hw : Complex.exp (2 * Real.pi * I *
        ((w : ℂ) / fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ))) =
      Complex.exp (2 * Real.pi * I * ((w : ℂ) + (ℓ - 1) * (τ : ℂ))))
    (hy : Complex.exp (2 * Real.pi * I *
        ((fiveTermLatticeArgument (letterWord bs) τ v₁ v₂ : ℂ) /
          fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ))) =
      Complex.exp (2 * Real.pi * I *
        ((fiveTermLatticeArgument (letterWord bs) τ v₁ v₂ : ℂ) + v₁ * (τ : ℂ))))
    (RP : ℂ → ℂ)
    (hRP : ∀ s ∈ sicPack_wordCrossedProductPoleSet (letterWord bs) τ F,
      Tendsto (fun ζ : ℂ => (ζ - s) *
        fiveTermWordResidueSum bs ℓ v₁ w
          (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ ζ)
        (𝓝[≠] s) (𝓝 (RP s))) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      (∑ j ∈ F, rectBoundaryIntegral
        (fiveTermWordDifferenceSum bs ℓ v₁ w
          (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ)
        ((j : ℂ) / (letterWord bs 1 0 : ℂ) - (r + r * I))
        ((j : ℂ) / (letterWord bs 1 0 : ℂ) + (r + r * I))) =
      2 * Real.pi * I *
        (wordCrossedResidueAtPosition bs τ ℓ v₁ v₂ w 0 -
          wordCrossedResidueAtPosition bs τ ℓ v₁ v₂ w
            (((fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
              (letterWord bs 1 0 : ℝ) : ℝ) : ℂ)) -
      2 * Real.pi * I *
        (∑ s ∈ sicPack_wordCrossedProductPoleSet (letterWord bs) τ F, RP s) := by
  classical
  let G := F.filter (0 < ·)
  have hF0 : (0 : ℤ) ∈ F := (hF 0).2 ⟨le_refl _, by simpa using hβpos⟩
  have hsplit : F = insert 0 G := by
    ext j
    simp only [G, Finset.mem_insert, Finset.mem_filter]
    constructor
    · intro hj
      by_cases hj0 : j = 0
      · exact Or.inl hj0
      · exact Or.inr ⟨hj, by have := (hF j).1 hj; omega⟩
    · rintro (rfl | ⟨hj, _⟩)
      · exact hF0
      · exact hj
  have h0not : (0 : ℤ) ∉ G := by simp [G]
  have hzero := wordCrossed_zero_square_correction h ℓ v₁ v₂ w hv.1 hv.2 hw hy
  have hpositive := wordCrossed_positive_square_sum h ℓ v₁ v₂ w β F
    hβle hF hv.1 hw hy RP hRP
  filter_upwards [hzero, hpositive] with r hr0 hrP
  conv_lhs => rw [hsplit, Finset.sum_insert h0not]
  simp only [Int.cast_zero, zero_div, zero_add, zero_sub]
  rw [hr0, hrP]
  ring
private lemma wordCrossed_finite_residue_synthesis {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) [NeZero (finiteDilogOrder (letterWord bs))]
    (u₁ u₂ v₁ v₂ : ℤ)
    (hv : 1 ≤ fiveTermLatticeIndex (letterWord bs) v₁ v₂ ∧
      fiveTermLatticeIndex (letterWord bs) v₁ v₂ ≤ finiteDilogOrder (letterWord bs))
    (hv0 : fiveTermCharacteristicResidue (letterWord bs) v₁ v₂ ≠ 0) :
    -(2 * Real.pi * I) *
      ((∑ mk ∈ fiveTermWindow (letterWord bs)
          (-finiteDilogOrder (letterWord bs) -
            fiveTermLatticeIndex (letterWord bs) v₁ v₂),
          fiveTermWordKernelResidue bs (u₁ + 1) v₁
            (fiveTermLatticeArgument (letterWord bs) τ u₁ u₂)
            (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ mk.1
            (fiveTermLatticeArgument (letterWord bs) τ mk.1 mk.2)) +
        (wordCrossedResidueAtPosition bs τ (u₁ + 1) v₁ v₂
            (fiveTermLatticeArgument (letterWord bs) τ u₁ u₂) 0 -
          wordCrossedResidueAtPosition bs τ (u₁ + 1) v₁ v₂
            (fiveTermLatticeArgument (letterWord bs) τ u₁ u₂)
            (((fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
              (letterWord bs 1 0 : ℝ) : ℝ) : ℂ))) =
      fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
        (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) - 1) *
        ∑ g : finiteDilogGroup (letterWord bs),
          fixedBicharacter (letterWord bs) (finiteDilogOrder (letterWord bs)) g
            (fiveTermCharacteristicResidue (letterWord bs) u₁ u₂) *
          (finiteDilogE (letterWord bs) τ g /
            finiteDilogEMinus (letterWord bs) τ
              (g + fiveTermCharacteristicResidue (letterWord bs) v₁ v₂)) := by
  rw [wordCrossed_window_residue_sum_eq h u₁ u₂ v₁ v₂ hv.1,
    wordCrossed_zero_residue_difference h u₁ u₂ v₁ v₂ hv hv0]
  have hfin := wordCrossed_finite_values_correction h u₁ u₂ v₁ v₂
  have hfac : -(2 * Real.pi * I) *
      (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
        (2 * Real.pi * I *
          (1 - fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ)))) =
      fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
        (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) - 1) := by
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hI : (I : ℂ) ≠ 0 := I_ne_zero
    have hε : fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) - 1 ≠ 0 := by
      rw [← ofReal_fltDenominator]
      exact_mod_cast (ne_of_gt (sub_pos.mpr h.fixedPoint.one_lt_fltDenominator))
    have hε' : 1 - fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) ≠ 0 := by
      intro hz
      apply hε
      linear_combination -hz
    field_simp [hπ, hI, hε, hε']
    ring
  calc
    _ = (-(2 * Real.pi * I) *
        (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
          (2 * Real.pi * I *
            (1 - fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ))))) *
        ((∑ g : finiteDilogGroup (letterWord bs),
          fixedBicharacter (letterWord bs) (finiteDilogOrder (letterWord bs)) g
            (fiveTermCharacteristicResidue (letterWord bs) u₁ u₂) *
          (finiteDilogEMinus (letterWord bs) τ g /
            finiteDilogEMinus (letterWord bs) τ
              (g + fiveTermCharacteristicResidue (letterWord bs) v₁ v₂))) +
          (finiteDilogE (letterWord bs) τ 0 -
            finiteDilogEMinus (letterWord bs) τ 0) /
            finiteDilogEMinus (letterWord bs) τ
              (fiveTermCharacteristicResidue (letterWord bs) v₁ v₂)) := by ring
    _ = _ := by rw [hfin, hfac]
theorem integral_fiveTermWordResidueSum_of_crossed {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) [NeZero (finiteDilogOrder (letterWord bs))]
    (u₁ u₂ v₁ v₂ : ℤ)
    (hu : 0 ≤ fiveTermLatticeIndex (letterWord bs) u₁ u₂ ∧
      fiveTermLatticeIndex (letterWord bs) u₁ u₂ < finiteDilogOrder (letterWord bs))
    (hv : 1 ≤ fiveTermLatticeIndex (letterWord bs) v₁ v₂ ∧
      fiveTermLatticeIndex (letterWord bs) v₁ v₂ ≤ finiteDilogOrder (letterWord bs))
    (hv0 : fiveTermCharacteristicResidue (letterWord bs) v₁ v₂ ≠ 0) :
    let ε := fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ
    let c : ℝ := (letterWord bs 1 0 : ℝ)
    let N : ℝ := (finiteDilogOrder (letterWord bs) : ℝ)
    let δ := (ε - 1) / c
    let w := fiveTermLatticeArgument (letterWord bs) τ u₁ u₂
    let y := fiveTermLatticeArgument (letterWord bs) τ v₁ v₂
    let β := -((v₁ : ℝ) * ε / c + y)
    let L := fiveTermWordResidueSum bs (u₁ + 1) v₁ w y τ
    let J := fiveTermWordDifferenceSum bs (u₁ + 1) v₁ w y τ
    ∀ (x : ℝ) (F : Finset ℤ),
      β < x → x < β + δ / N → x < ε / c →
      (∀ j : ℤ, j ∈ F ↔ 0 ≤ j ∧ (j : ℝ) / c < β) →
      (∀ j : ℤ, 0 ≤ j → ((j : ℝ) / c < x ↔ (j : ℝ) / c < β)) →
      (∀ m : FiveTermIndex (letterWord bs),
        IsFiveTermResidueCrossing (letterWord bs) τ ((m : ℕ) : ℤ) y
          (x - ((m : ℕ) : ℝ) * ε / c)) →
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        ((∫ t : ℝ, L ((x : ℂ) + t * I) * I) -
          (∫ t : ℝ, L (((x + δ : ℝ) : ℂ) + t * I) * I)) -
          (∑ j ∈ F, rectBoundaryIntegral J
            ((j : ℂ) / (c : ℂ) - (r + r * I)) ((j : ℂ) / (c : ℂ) + (r + r * I))) =
        (ε : ℂ) / ((ε : ℂ) - 1) *
          ∑ g : finiteDilogGroup (letterWord bs),
            fixedBicharacter (letterWord bs) (finiteDilogOrder (letterWord bs)) g
              (fiveTermCharacteristicResidue (letterWord bs) u₁ u₂) *
            (finiteDilogE (letterWord bs) τ g /
              finiteDilogEMinus (letterWord bs) τ
                (g + fiveTermCharacteristicResidue (letterWord bs) v₁ v₂)) := by
  dsimp
  intro x F hβ hx₂ hx hF hgrid hreg
  have hβbounds := sicPack_wordCrossed_beta_bounds h.fixedPoint v₁ v₂ hv
  have hβpos : 0 < -((v₁ : ℝ) *
      fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
      (letterWord bs 1 0 : ℝ) +
      fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) := hβbounds.1
  have hβle : -((v₁ : ℝ) *
      fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
      (letterWord bs 1 0 : ℝ) +
      fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) ≤
      (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
      (letterWord bs 1 0 : ℝ) := hβbounds.2
  have hx₂' : x < -((v₁ : ℝ) *
      fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
      (letterWord bs 1 0 : ℝ) +
      fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) +
      (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
        ((letterWord bs 1 0 : ℝ) *
          (finiteDilogOrder (letterWord bs) : ℝ)) := by
    convert hx₂ using 1
    ring
  have hsum : 0 < fiveTermLatticeIndex (letterWord bs) u₁ u₂ +
      fiveTermLatticeIndex (letterWord bs) v₁ v₂ := by omega
  have hrate := fiveTermLatticeArgument_source_rates h.fixedPoint
    u₁ u₂ v₁ v₂ hu.2 hsum
  have hw : Complex.exp (2 * Real.pi * I *
      ((fiveTermLatticeArgument (letterWord bs) τ u₁ u₂ : ℂ) /
        fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ))) =
      Complex.exp (2 * Real.pi * I *
        ((fiveTermLatticeArgument (letterWord bs) τ u₁ u₂ : ℂ) +
          ((u₁ + 1 : ℤ) - 1) * (τ : ℂ))) := by
    convert fiveTermLatticeArgument_exp_div h.fixedPoint u₁ u₂ using 1
    push_cast
    ring_nf
  have hy := fiveTermLatticeArgument_exp_div h.fixedPoint v₁ v₂
  obtain ⟨RP, hRP, hstrip⟩ := wordCrossed_strip_residue_identity h
    (u₁ + 1) v₁ v₂ (fiveTermLatticeArgument (letterWord bs) τ u₁ u₂) x
    (-((v₁ : ℝ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
      (letterWord bs 1 0 : ℝ) +
      fiveTermLatticeArgument (letterWord bs) τ v₁ v₂)) F
    rfl hβ hx₂' hx hgrid hF hreg hrate.1 hrate.2
  have hsquares := wordCrossed_square_sum h (u₁ + 1) v₁ v₂
    (fiveTermLatticeArgument (letterWord bs) τ u₁ u₂)
    (-((v₁ : ℝ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
      (letterWord bs 1 0 : ℝ) +
      fiveTermLatticeArgument (letterWord bs) τ v₁ v₂)) F
    hβpos hβle hF hv hw hy RP hRP
  have hfinite := wordCrossed_finite_residue_synthesis h u₁ u₂ v₁ v₂ hv hv0
  filter_upwards [hsquares] with r hr
  rw [hstrip, hr]
  convert hfinite using 1
  · ring
  · simp only [ofReal_fltDenominator]
end SIC
end
end
