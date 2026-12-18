import Conjectures.QuantumProblems.SicAllDimensions.P081

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology MatrixGroups
namespace SIC
set_option maxHeartbeats 600000 in
private lemma crossed_strip_residue_identity (d : ℕ) (hd : 3 < d)
    (ℓ v₁ v₂ : ℤ) (w x β : ℝ) (F : Finset ℤ)
    (hβeq : β = -((v₁ : ℝ) * principalRoot d ^ 3 /
      ((principalA d) 1 0 : ℝ) +
      principalFiveTermLatticeArgument d v₁ v₂))
    (hβ : β < x)
    (hx₂ : x < β +
      (principalRoot d ^ 3 - 1) /
        (((principalA d) 1 0 : ℝ) *
          (principalFiveTermUpperIndexBound d : ℝ)))
    (hx : x < principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ))
    (hgrid : ∀ j : ℤ, 0 ≤ j →
      ((j : ℝ) / ((principalA d) 1 0 : ℝ) < x ↔
        (j : ℝ) / ((principalA d) 1 0 : ℝ) < β))
    (hF : ∀ j : ℤ, j ∈ F ↔ 0 ≤ j ∧
      (j : ℝ) / ((principalA d) 1 0 : ℝ) < β)
    (hreg : ∀ (m : FiveTermIndex (principalA d)),
      IsPrincipalFiveTermResidueCrossing d ((m : ℕ) : ℤ)
        (principalFiveTermLatticeArgument d v₁ v₂)
        (x - ((m : ℕ) : ℝ) * principalRoot d ^ 3 /
          ((principalA d) 1 0 : ℝ)))
    (hupper : (principalRoot d ^ 3)⁻¹ < principalFiveTermUpperRate d ℓ w)
    (hlower : principalFiveTermLowerRate d ℓ v₁ w
      (principalFiveTermLatticeArgument d v₁ v₂) < 0) :
    ∃ RP : ℂ → ℂ,
      (∀ s ∈ sicPack_crossedProductPoleSet d F,
        Tendsto (fun ζ : ℂ => (ζ - s) *
          principalFiveTermResidueSum d ℓ v₁ w
            (principalFiveTermLatticeArgument d v₁ v₂) ζ)
          (𝓝[≠] s) (𝓝 (RP s))) ∧
      ((∫ t : ℝ, principalFiveTermResidueSum d ℓ v₁ w
          (principalFiveTermLatticeArgument d v₁ v₂) ((x : ℂ) + t * I) * I) -
        (∫ t : ℝ, principalFiveTermResidueSum d ℓ v₁ w
          (principalFiveTermLatticeArgument d v₁ v₂)
          (((x + (principalRoot d ^ 3 - 1) /
            ((principalA d) 1 0 : ℝ) : ℝ) : ℂ) + t * I) * I)) =
        -(2 * Real.pi * I) *
          ((∑ mk ∈ principalFiveTermWindow d
              (-principalFiveTermUpperIndexBound d -
                principalFiveTermLatticeIndex d v₁ v₂),
              principalFiveTermKernelResidue d ℓ v₁ w
                (principalFiveTermLatticeArgument d v₁ v₂) mk.1
                (principalFiveTermLatticeArgument d mk.1 mk.2)) +
            ∑ s ∈ sicPack_crossedProductPoleSet d F, RP s) := by
  have hβ' : -((v₁ : ℝ) * principalRoot d ^ 3 /
      ((principalA d) 1 0 : ℝ) +
      principalFiveTermLatticeArgument d v₁ v₂) < x := by
    simpa only [hβeq] using hβ
  have hx₂' : x < -((v₁ : ℝ) * principalRoot d ^ 3 /
      ((principalA d) 1 0 : ℝ) +
      principalFiveTermLatticeArgument d v₁ v₂) +
      (principalRoot d ^ 3 - 1) /
        (((principalA d) 1 0 : ℝ) *
          (principalFiveTermUpperIndexBound d : ℝ)) := by
    simpa only [hβeq] using hx₂
  obtain ⟨RP, hRP⟩ := sicPack_crossed_product_residue_limits d hd ℓ v₁ v₂ w x F
    hβ' hx₂' hx (by simpa only [hβeq] using hF)
    (by simpa only [hβeq] using hgrid)
  let R : ℂ → ℂ := fun s => if s ∈ sicPack_crossedKernelPoleSet d v₁ v₂ then
    ∑ m : FiveTermIndex (principalA d),
      crossedResidueFiber d ℓ v₁ v₂ w m s else RP s
  have hR (s : ℂ)
      (hs : s ∈ sicPack_crossedKernelPoleSet d v₁ v₂ ∪ sicPack_crossedProductPoleSet d F) :
      Tendsto (fun ζ : ℂ => (ζ - s) *
        principalFiveTermResidueSum d ℓ v₁ w
          (principalFiveTermLatticeArgument d v₁ v₂) ζ)
        (𝓝[≠] s) (𝓝 (R s)) := by
    by_cases hsK : s ∈ sicPack_crossedKernelPoleSet d v₁ v₂
    · simpa [R, hsK] using
        sicPack_crossed_residue_sum_residue_fibers_at_kernel_pole d hd ℓ v₁ v₂ w x β F
          hβ' hx₂' hx hgrid hF hreg s hsK
    · have hsP := (Finset.mem_union.mp hs).resolve_left hsK
      simpa [R, hsK] using hRP s hsP
  have hlim := sicPack_crossed_integral_of_residue_limits d hd ℓ v₁ v₂ w x β F
    hβeq hβ hx₂ hx hgrid hF hreg hupper hlower R hR
  have hsum : (∑ s ∈ sicPack_crossedKernelPoleSet d v₁ v₂ ∪
      sicPack_crossedProductPoleSet d F, R s) =
      (∑ mk ∈ principalFiveTermWindow d
          (-principalFiveTermUpperIndexBound d -
            principalFiveTermLatticeIndex d v₁ v₂),
          principalFiveTermKernelResidue d ℓ v₁ w
            (principalFiveTermLatticeArgument d v₁ v₂) mk.1
            (principalFiveTermLatticeArgument d mk.1 mk.2)) +
        ∑ s ∈ sicPack_crossedProductPoleSet d F, RP s := by
    rw [Finset.sum_union (sicPack_crossed_pole_sets_disjoint d hd v₁ v₂ F)]
    have hK : (∑ s ∈ sicPack_crossedKernelPoleSet d v₁ v₂, R s) =
        ∑ s ∈ sicPack_crossedKernelPoleSet d v₁ v₂,
          ∑ m : FiveTermIndex (principalA d),
            crossedResidueFiber d ℓ v₁ v₂ w m s := by
      apply Finset.sum_congr rfl
      intro s hs
      simp [R, hs]
    have hP : (∑ s ∈ sicPack_crossedProductPoleSet d F, R s) =
        ∑ s ∈ sicPack_crossedProductPoleSet d F, RP s := by
      apply Finset.sum_congr rfl
      intro s hs
      have hnot := Finset.disjoint_right.mp
        (sicPack_crossed_pole_sets_disjoint d hd v₁ v₂ F) hs
      simp [R, hnot]
    rw [hK, hP, sicPack_crossed_residue_fibers_total d hd]
  refine ⟨RP, hRP, ?_⟩
  simpa only [hsum] using hlim
set_option maxHeartbeats 600000 in
private lemma crossed_difference_residue_limit (d : ℕ) (hd : 3 < d)
    (ℓ p : ℤ) (w y : ℝ)
    (hw : Complex.exp (2 * Real.pi * I * ((w : ℂ) / (principalRoot d : ℂ) ^ 3)) =
      Complex.exp (2 * Real.pi * I * ((w : ℂ) + (ℓ - 1) * (principalRoot d : ℂ))))
    (hy : Complex.exp (2 * Real.pi * I * ((y : ℂ) / (principalRoot d : ℂ) ^ 3)) =
      Complex.exp (2 * Real.pi * I * ((y : ℂ) + p * (principalRoot d : ℂ))))
    (s A B : ℂ)
    (hA : Tendsto (fun ζ : ℂ => (ζ - s) *
      principalFiveTermResidueSum d ℓ p w y ζ) (𝓝[≠] s) (𝓝 A))
    (hB : Tendsto (fun ζ : ℂ =>
      (ζ - (s + ((principalRoot d : ℂ) ^ 3 - 1) /
        ((principalA d) 1 0 : ℂ))) *
        principalFiveTermResidueSum d ℓ p w y ζ)
      (𝓝[≠] (s + ((principalRoot d : ℂ) ^ 3 - 1) /
        ((principalA d) 1 0 : ℂ))) (𝓝 B)) :
    Tendsto (fun ζ : ℂ => (ζ - s) *
      principalFiveTermDifferenceSum d ℓ p w y ζ)
      (𝓝[≠] s) (𝓝 (A - B)) := by
  let Δ : ℂ := ((principalRoot d : ℂ) ^ 3 - 1) / ((principalA d) 1 0 : ℂ)
  let L : ℂ → ℂ := principalFiveTermResidueSum d ℓ p w y
  let J : ℂ → ℂ := principalFiveTermDifferenceSum d ℓ p w y
  have hshift : Tendsto (fun ζ : ℂ => (ζ - s) * L (ζ + Δ))
      (𝓝[≠] s) (𝓝 B) := by
    have h := hB.comp (tendsto_add_const_nhdsNE Δ s)
    convert h using 1
    funext ζ
    simp only [L, Δ, Function.comp_def]
    ring
  have hdiff := hA.sub hshift
  have hdiff' : Tendsto (fun ζ : ℂ => (ζ - s) * (L ζ - L (ζ + Δ)))
      (𝓝[≠] s) (𝓝 (A - B)) := by
    convert hdiff using 1
    funext ζ
    ring
  have hEq := principalFiveTermResidueSum_sub_shift_eventuallyEq d hd ℓ p w y hw hy s
  have hEqMul : (fun ζ : ℂ => (ζ - s) * (L ζ - L (ζ + Δ)))
      =ᶠ[𝓝[≠] s] (fun ζ => (ζ - s) * J ζ) := by
    filter_upwards [hEq] with ζ hζ
    exact congrArg ((ζ - s) * ·) hζ
  exact hdiff'.congr' hEqMul
set_option maxHeartbeats 600000 in
private lemma crossed_difference_meromorphicAt (d : ℕ) (hd : 3 < d)
    (ℓ p : ℤ) (w y : ℝ)
    (hw : Complex.exp (2 * Real.pi * I * ((w : ℂ) / (principalRoot d : ℂ) ^ 3)) =
      Complex.exp (2 * Real.pi * I * ((w : ℂ) + (ℓ - 1) * (principalRoot d : ℂ))))
    (hy : Complex.exp (2 * Real.pi * I * ((y : ℂ) / (principalRoot d : ℂ) ^ 3)) =
      Complex.exp (2 * Real.pi * I * ((y : ℂ) + p * (principalRoot d : ℂ))))
    (s : ℂ) : MeromorphicAt (principalFiveTermDifferenceSum d ℓ p w y) s := by
  let Δ : ℂ := ((principalRoot d : ℂ) ^ 3 - 1) / ((principalA d) 1 0 : ℂ)
  let L : ℂ → ℂ := principalFiveTermResidueSum d ℓ p w y
  have hL := meromorphic_principalFiveTermResidueSum d hd ℓ p w y s
  have hLshift : MeromorphicAt (fun ζ => L (ζ + Δ)) s := by
    change MeromorphicAt (L ∘ fun ζ => ζ + Δ) s
    apply (meromorphicAt_comp_add_const_iff_meromorphicAt).2
    exact meromorphic_principalFiveTermResidueSum d hd ℓ p w y (s + Δ)
  have hEq := principalFiveTermResidueSum_sub_shift_eventuallyEq d hd ℓ p w y hw hy s
  exact (hL.sub hLshift).congr hEq
set_option maxHeartbeats 600000 in
private lemma crossed_numerator_order_nonneg_below_width (d : ℕ) (hd : 3 < d)
    (m : ℤ) (z : ℂ)
    (hz : z.re ≤ (principalRoot d ^ 3 - 1) / ((principalA d) 1 0 : ℝ)) :
    0 ≤ meromorphicOrderAt (principalFaddeev d m 0)
      (z - (m : ℂ) * (principalRoot d : ℂ) ^ 3 /
        ((principalA d) 1 0 : ℂ)) := by
  by_contra hn
  have hneg : meromorphicOrderAt (principalFaddeev d m 0)
      (z - (m : ℂ) * (principalRoot d : ℂ) ^ 3 /
        ((principalA d) 1 0 : ℂ)) < 0 := by
    simpa only [not_le] using hn
  have hε : (0 : ℝ) < principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ) :=
    div_pos (lt_trans zero_lt_one (one_lt_principalRoot_pow_three d hd))
      (by exact_mod_cast principalA_lowerLeft_pos d hd)
  obtain ⟨j, hj, _, hjx⟩ := sicPack_crossed_raw_numerator_pole_location d hd m z 0
    hε (by simpa only [zero_add] using hz) hneg
  have hjR : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hc : (0 : ℝ) < (principalA d) 1 0 := by
    exact_mod_cast principalA_lowerLeft_pos d hd
  have hdiv : (0 : ℝ) < (j : ℝ) / ((principalA d) 1 0 : ℝ) :=
    div_pos hjR hc
  linarith
set_option maxHeartbeats 600000 in
private lemma crossed_residue_sum_residue_zero_at_rational (d : ℕ) (hd : 3 < d)
    (ℓ v₁ v₂ : ℤ) (w : ℝ) (j : ℤ)
    (hj : 0 < j)
    (hjδ : (j : ℝ) / ((principalA d) 1 0 : ℝ) ≤
      (principalRoot d ^ 3 - 1) / ((principalA d) 1 0 : ℝ))
    (hv : 1 ≤ principalFiveTermLatticeIndex d v₁ v₂) :
    Tendsto (fun ζ : ℂ => (ζ - ((j : ℂ) / ((principalA d) 1 0 : ℂ))) *
      principalFiveTermResidueSum d ℓ v₁ w
        (principalFiveTermLatticeArgument d v₁ v₂) ζ)
      (𝓝[≠] ((j : ℂ) / ((principalA d) 1 0 : ℂ))) (𝓝 0) := by
  let s : ℂ := (j : ℂ) / ((principalA d) 1 0 : ℂ)
  have ht (m : FiveTermIndex (principalA d)) :
      Tendsto (fun ζ : ℂ => (ζ - s) *
        principalFiveTermResidueKernel d ℓ v₁ w
          (principalFiveTermLatticeArgument d v₁ v₂) ((m : ℕ) : ℤ)
          (ζ - ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 /
            ((principalA d) 1 0 : ℂ))) (𝓝[≠] s) (𝓝 0) := by
    have hnot : ∀ k : ℤ,
        s ≠ principalFiveTermStripPolePosition d ((m : ℕ) : ℤ) k := by
      intro k heq
      apply sicPack_crossed_kernel_position_ne_rational d hd ((m : ℕ) : ℤ) k j hj
      calc
        principalFiveTermStripPolePosition d ((m : ℕ) : ℤ) k = s := heq.symm
        _ = (((j : ℝ) / ((principalA d) 1 0 : ℝ)) : ℂ) := by
          dsimp [s]
    have hnum : 0 ≤ meromorphicOrderAt (principalFaddeev d ((m : ℕ) : ℤ) 0)
      (s - ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 /
        ((principalA d) 1 0 : ℂ)) := by
      apply crossed_numerator_order_nonneg_below_width d hd
      have hsre : s.re = (j : ℝ) / ((principalA d) 1 0 : ℝ) := by
        dsimp [s]
        norm_cast
      rw [hsre]
      exact hjδ
    have hden := sicPack_crossed_denominator_order_nonpos_at_rational d hd
      ((m : ℕ) : ℤ) v₁ v₂ j hj.le hv
    exact sicPack_crossed_shifted_term_residue_zero d hd ℓ v₁ v₂ w m s hnot hnum hden
  have hsum := tendsto_finsetSum Finset.univ (fun m _ => ht m)
  convert hsum using 1
  · funext ζ
    simp only [s, principalFiveTermResidueSum, Finset.mul_sum]
  · simp
set_option maxHeartbeats 600000 in
private lemma crossed_positive_square_correction (d : ℕ) (hd : 3 < d)
    (ℓ v₁ v₂ : ℤ) (w : ℝ) (F : Finset ℤ) (j : ℤ)
    (hjF : j ∈ F) (hj : 0 < j)
    (hjδ : (j : ℝ) / ((principalA d) 1 0 : ℝ) ≤
      (principalRoot d ^ 3 - 1) / ((principalA d) 1 0 : ℝ))
    (hv : 1 ≤ principalFiveTermLatticeIndex d v₁ v₂)
    (hw : Complex.exp (2 * Real.pi * I * ((w : ℂ) / (principalRoot d : ℂ) ^ 3)) =
      Complex.exp (2 * Real.pi * I * ((w : ℂ) + (ℓ - 1) * (principalRoot d : ℂ))))
    (hy : Complex.exp (2 * Real.pi * I *
        ((principalFiveTermLatticeArgument d v₁ v₂ : ℂ) /
          (principalRoot d : ℂ) ^ 3)) =
      Complex.exp (2 * Real.pi * I *
        ((principalFiveTermLatticeArgument d v₁ v₂ : ℂ) +
          v₁ * (principalRoot d : ℂ))))
    (RP : ℂ → ℂ)
    (hRP : ∀ s ∈ sicPack_crossedProductPoleSet d F,
      Tendsto (fun ζ : ℂ => (ζ - s) *
        principalFiveTermResidueSum d ℓ v₁ w
          (principalFiveTermLatticeArgument d v₁ v₂) ζ)
        (𝓝[≠] s) (𝓝 (RP s))) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      rectBoundaryIntegral
        (principalFiveTermDifferenceSum d ℓ v₁ w
          (principalFiveTermLatticeArgument d v₁ v₂))
        ((j : ℂ) / ((principalA d) 1 0 : ℂ) - (r + r * I))
        ((j : ℂ) / ((principalA d) 1 0 : ℂ) + (r + r * I)) =
      -(2 * Real.pi * I) *
        RP (((principalRoot d ^ 3 - 1) / ((principalA d) 1 0 : ℝ) +
          (j : ℝ) / ((principalA d) 1 0 : ℝ)) : ℂ) := by
  let s : ℂ := (j : ℂ) / ((principalA d) 1 0 : ℂ)
  let Δ : ℂ := ((principalRoot d : ℂ) ^ 3 - 1) / ((principalA d) 1 0 : ℂ)
  have hp : s + Δ ∈ sicPack_crossedProductPoleSet d F := by
    apply Finset.mem_image.mpr
    refine ⟨j, Finset.mem_filter.mpr ⟨hjF, hj⟩, ?_⟩
    dsimp [s, Δ]
    norm_cast
    ring
  have hA := crossed_residue_sum_residue_zero_at_rational d hd ℓ v₁ v₂ w j
    hj hjδ hv
  have hB := hRP (s + Δ) hp
  have hJres : Tendsto (fun ζ : ℂ => (ζ - s) *
      principalFiveTermDifferenceSum d ℓ v₁ w
        (principalFiveTermLatticeArgument d v₁ v₂) ζ)
      (𝓝[≠] s) (𝓝 (-RP (s + Δ))) := by
    simpa only [zero_sub] using
      crossed_difference_residue_limit d hd ℓ v₁ w
        (principalFiveTermLatticeArgument d v₁ v₂) hw hy s 0 (RP (s + Δ))
        (by simpa only [s] using hA) (by simpa only [Δ] using hB)
  have hJmer := crossed_difference_meromorphicAt d hd ℓ v₁ w
    (principalFiveTermLatticeArgument d v₁ v₂) hw hy s
  have hsquare := eventually_rectBoundaryIntegral_square_eq_residue hJmer hJres
  have heq : (((principalRoot d ^ 3 - 1) / ((principalA d) 1 0 : ℝ) +
      (j : ℝ) / ((principalA d) 1 0 : ℝ)) : ℂ) = s + Δ := by
    dsimp [s, Δ]
    norm_cast
    ring
  simpa only [heq, s, mul_neg, neg_mul] using hsquare
private def crossedResidueAtPosition (d : ℕ) (ℓ v₁ v₂ : ℤ)
    (w : ℝ) (s : ℂ) : ℂ := by
  classical
  exact ∑ m : FiveTermIndex (principalA d),
    if h : ∃ k : ℤ, s = principalFiveTermStripPolePosition d ((m : ℕ) : ℤ) k then
      principalFiveTermKernelResidue d ℓ v₁ w
        (principalFiveTermLatticeArgument d v₁ v₂) ((m : ℕ) : ℤ)
        (s - ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 /
          ((principalA d) 1 0 : ℂ))
    else 0
set_option maxHeartbeats 600000 in
private lemma crossed_residue_sum_limit_at_special_position (d : ℕ) (hd : 3 < d)
    (ℓ v₁ v₂ : ℤ) (w : ℝ) (s : ℂ)
    (hs : s.re ≤ (principalRoot d ^ 3 - 1) / ((principalA d) 1 0 : ℝ))
    (hden : ∀ m : FiveTermIndex (principalA d),
      meromorphicOrderAt
        (fun ζ : ℂ => principalFaddeev d (((m : ℕ) : ℤ) + v₁) 0
          (ζ + principalFiveTermLatticeArgument d v₁ v₂))
        (s - ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 /
          ((principalA d) 1 0 : ℂ)) ≤ 0) :
    Tendsto (fun ζ : ℂ => (ζ - s) *
      principalFiveTermResidueSum d ℓ v₁ w
        (principalFiveTermLatticeArgument d v₁ v₂) ζ)
      (𝓝[≠] s) (𝓝 (crossedResidueAtPosition d ℓ v₁ v₂ w s)) := by
  classical
  have ht (m : FiveTermIndex (principalA d)) :
      Tendsto (fun ζ : ℂ => (ζ - s) *
        principalFiveTermResidueKernel d ℓ v₁ w
          (principalFiveTermLatticeArgument d v₁ v₂) ((m : ℕ) : ℤ)
          (ζ - ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 /
            ((principalA d) 1 0 : ℂ))) (𝓝[≠] s)
        (𝓝 (if h : ∃ k : ℤ,
          s = principalFiveTermStripPolePosition d ((m : ℕ) : ℤ) k then
            principalFiveTermKernelResidue d ℓ v₁ w
              (principalFiveTermLatticeArgument d v₁ v₂) ((m : ℕ) : ℤ)
              (s - ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 /
                ((principalA d) 1 0 : ℂ))
          else 0)) := by
    split_ifs with hp
    · obtain ⟨k, hk⟩ := hp
      have hlim := tendsto_sub_mul_principalFiveTermResidueKernel_sub d hd ℓ w
        ((m : ℕ) : ℤ) k v₁ v₂
      have harg : s - ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 /
          ((principalA d) 1 0 : ℂ) =
          (principalFiveTermLatticeArgument d ((m : ℕ) : ℤ) k : ℂ) := by
        rw [hk]
        dsimp [principalFiveTermStripPolePosition]
        push_cast
        ring
      rw [harg, hk]
      simpa only [Int.cast_natCast] using hlim
    · have hnot : ∀ k : ℤ,
          s ≠ principalFiveTermStripPolePosition d ((m : ℕ) : ℤ) k := by
        simpa only [not_exists] using hp
      have hnum := crossed_numerator_order_nonneg_below_width d hd
        ((m : ℕ) : ℤ) s hs
      exact sicPack_crossed_shifted_term_residue_zero d hd ℓ v₁ v₂ w m s hnot hnum (hden m)
  have hsum := tendsto_finsetSum Finset.univ (fun m _ => ht m)
  unfold crossedResidueAtPosition
  convert hsum using 1
  funext ζ
  simp only [principalFiveTermResidueSum, Finset.mul_sum]
set_option maxHeartbeats 600000 in
private lemma crossed_residue_sum_limit_at_zero (d : ℕ) (hd : 3 < d)
    (ℓ v₁ v₂ : ℤ) (w : ℝ)
    (hv : 1 ≤ principalFiveTermLatticeIndex d v₁ v₂) :
    Tendsto (fun ζ : ℂ => ζ *
      principalFiveTermResidueSum d ℓ v₁ w
        (principalFiveTermLatticeArgument d v₁ v₂) ζ)
      (𝓝[≠] 0) (𝓝 (crossedResidueAtPosition d ℓ v₁ v₂ w 0)) := by
  have hδ : (0 : ℝ) ≤ (principalRoot d ^ 3 - 1) / ((principalA d) 1 0 : ℝ) :=
    (div_pos (sub_pos.mpr (one_lt_principalRoot_pow_three d hd))
      (by exact_mod_cast principalA_lowerLeft_pos d hd)).le
  have hden (m : FiveTermIndex (principalA d)) :
      meromorphicOrderAt
        (fun ζ : ℂ => principalFaddeev d (((m : ℕ) : ℤ) + v₁) 0
          (ζ + principalFiveTermLatticeArgument d v₁ v₂))
        (0 - ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 /
          ((principalA d) 1 0 : ℂ)) ≤ 0 := by
    convert sicPack_crossed_denominator_order_nonpos_at_rational d hd
      ((m : ℕ) : ℤ) v₁ v₂ 0 (by omega) hv using 1
    push_cast
    ring_nf
  simpa only [sub_zero, Complex.zero_re] using
    crossed_residue_sum_limit_at_special_position d hd ℓ v₁ v₂ w 0 hδ hden
set_option maxHeartbeats 600000 in
private lemma crossed_residue_sum_limit_at_width (d : ℕ) (hd : 3 < d)
    (ℓ v₁ v₂ : ℤ) (w : ℝ)
    (hv : principalFiveTermLatticeIndex d v₁ v₂ ≤
      principalFiveTermUpperIndexBound d) :
    let δ : ℝ := (principalRoot d ^ 3 - 1) / ((principalA d) 1 0 : ℝ)
    Tendsto (fun ζ : ℂ => (ζ - (δ : ℂ)) *
      principalFiveTermResidueSum d ℓ v₁ w
        (principalFiveTermLatticeArgument d v₁ v₂) ζ)
      (𝓝[≠] (δ : ℂ))
      (𝓝 (crossedResidueAtPosition d ℓ v₁ v₂ w (δ : ℂ))) := by
  dsimp
  let δ : ℝ := (principalRoot d ^ 3 - 1) / ((principalA d) 1 0 : ℝ)
  have hβ := sicPack_crossed_width_ge_beta d hd v₁ v₂ hv
  have hden (m : FiveTermIndex (principalA d)) :
      meromorphicOrderAt
        (fun ζ : ℂ => principalFaddeev d (((m : ℕ) : ℤ) + v₁) 0
          (ζ + principalFiveTermLatticeArgument d v₁ v₂))
        ((δ : ℂ) - ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 /
          ((principalA d) 1 0 : ℂ)) ≤ 0 := by
    apply meromorphicOrderAt_principalFaddeev_add_nonpos d hd
    have hre : ((δ : ℂ) - ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 /
        ((principalA d) 1 0 : ℂ)).re =
        δ - ((m : ℕ) : ℝ) * principalRoot d ^ 3 /
          ((principalA d) 1 0 : ℝ) := by norm_cast
    rw [hre]
    have hsum : (-((((m : ℕ) : ℤ) + v₁ : ℤ) : ℝ)) * principalRoot d ^ 3 /
        ((principalA d) 1 0 : ℝ) - principalFiveTermLatticeArgument d v₁ v₂ =
        -((v₁ : ℝ) * principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ) +
          principalFiveTermLatticeArgument d v₁ v₂) -
          ((m : ℕ) : ℝ) * principalRoot d ^ 3 /
            ((principalA d) 1 0 : ℝ) := by
      push_cast
      ring
    rw [hsum]
    dsimp [δ]
    linarith
  have hs : (δ : ℂ).re ≤ (principalRoot d ^ 3 - 1) /
      ((principalA d) 1 0 : ℝ) := by
    dsimp [δ]
    norm_cast
  exact crossed_residue_sum_limit_at_special_position d hd ℓ v₁ v₂ w
    (δ : ℂ) hs hden
set_option maxHeartbeats 600000 in
private lemma crossed_zero_square_correction (d : ℕ) (hd : 3 < d)
    (ℓ v₁ v₂ : ℤ) (w : ℝ)
    (hv₁ : 1 ≤ principalFiveTermLatticeIndex d v₁ v₂)
    (hv₂ : principalFiveTermLatticeIndex d v₁ v₂ ≤
      principalFiveTermUpperIndexBound d)
    (hw : Complex.exp (2 * Real.pi * I * ((w : ℂ) / (principalRoot d : ℂ) ^ 3)) =
      Complex.exp (2 * Real.pi * I * ((w : ℂ) + (ℓ - 1) * (principalRoot d : ℂ))))
    (hy : Complex.exp (2 * Real.pi * I *
        ((principalFiveTermLatticeArgument d v₁ v₂ : ℂ) /
          (principalRoot d : ℂ) ^ 3)) =
      Complex.exp (2 * Real.pi * I *
        ((principalFiveTermLatticeArgument d v₁ v₂ : ℂ) +
          v₁ * (principalRoot d : ℂ)))) :
    let δ : ℝ := (principalRoot d ^ 3 - 1) / ((principalA d) 1 0 : ℝ)
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      rectBoundaryIntegral
        (principalFiveTermDifferenceSum d ℓ v₁ w
          (principalFiveTermLatticeArgument d v₁ v₂))
        (-(r + r * I)) (r + r * I) =
      2 * Real.pi * I *
        (crossedResidueAtPosition d ℓ v₁ v₂ w 0 -
          crossedResidueAtPosition d ℓ v₁ v₂ w (δ : ℂ)) := by
  dsimp
  let δR : ℝ := (principalRoot d ^ 3 - 1) / ((principalA d) 1 0 : ℝ)
  let δ : ℂ := ((principalRoot d : ℂ) ^ 3 - 1) / ((principalA d) 1 0 : ℂ)
  have hA := crossed_residue_sum_limit_at_zero d hd ℓ v₁ v₂ w hv₁
  have hB := crossed_residue_sum_limit_at_width d hd ℓ v₁ v₂ w hv₂
  change Tendsto (fun ζ : ℂ => (ζ - (δR : ℂ)) *
      principalFiveTermResidueSum d ℓ v₁ w
        (principalFiveTermLatticeArgument d v₁ v₂) ζ)
      (𝓝[≠] (δR : ℂ))
      (𝓝 (crossedResidueAtPosition d ℓ v₁ v₂ w (δR : ℂ))) at hB
  have hδ : (δR : ℂ) = δ := by
    dsimp [δR, δ]
    norm_cast
  rw [hδ] at hB
  have hB' : Tendsto (fun ζ : ℂ => (ζ - δ) *
      principalFiveTermResidueSum d ℓ v₁ w
        (principalFiveTermLatticeArgument d v₁ v₂) ζ)
      (𝓝[≠] δ) (𝓝 (crossedResidueAtPosition d ℓ v₁ v₂ w δ)) := by
    exact hB
  have hJres := crossed_difference_residue_limit d hd ℓ v₁ w
    (principalFiveTermLatticeArgument d v₁ v₂) hw hy 0
    (crossedResidueAtPosition d ℓ v₁ v₂ w 0)
    (crossedResidueAtPosition d ℓ v₁ v₂ w δ)
    (by simpa only [sub_zero] using hA)
    (by simpa only [zero_add] using hB')
  have hJmer := crossed_difference_meromorphicAt d hd ℓ v₁ w
    (principalFiveTermLatticeArgument d v₁ v₂) hw hy 0
  have hsquare := eventually_rectBoundaryIntegral_square_eq_residue hJmer hJres
  change ∀ᶠ r : ℝ in 𝓝[>] 0,
    rectBoundaryIntegral
      (principalFiveTermDifferenceSum d ℓ v₁ w
        (principalFiveTermLatticeArgument d v₁ v₂))
      (-(r + r * I)) (r + r * I) =
      2 * Real.pi * I *
        (crossedResidueAtPosition d ℓ v₁ v₂ w 0 -
          crossedResidueAtPosition d ℓ v₁ v₂ w (δR : ℂ))
  rw [hδ]
  simpa only [zero_sub, zero_add] using hsquare
set_option maxHeartbeats 600000 in
private lemma crossed_window_kernel_residue_type (d : ℕ) (hd : 3 < d)
    [NeZero (principalDilogOrder d)] (u₁ u₂ v₁ v₂ : ℤ)
    (hv : 1 ≤ principalFiveTermLatticeIndex d v₁ v₂)
    (mk : ℤ × ℤ)
    (hmk : mk ∈ principalFiveTermWindow d
      (-principalFiveTermUpperIndexBound d - principalFiveTermLatticeIndex d v₁ v₂)) :
    principalFiveTermKernelResidue d (u₁ + 1) v₁
      (principalFiveTermLatticeArgument d u₁ u₂)
      (principalFiveTermLatticeArgument d v₁ v₂) mk.1
      (principalFiveTermLatticeArgument d mk.1 mk.2) =
    (principalRoot d : ℂ) ^ 3 / (2 * Real.pi * I * (1 - (principalRoot d : ℂ) ^ 3)) *
      principalDilogBicharacter d (principalFiveTermCharacteristicResidue d mk.1 mk.2)
        (principalFiveTermCharacteristicResidue d u₁ u₂) *
      (principalDilogEMinus d (principalFiveTermCharacteristicResidue d mk.1 mk.2) /
        principalDilogEMinus d
          (principalFiveTermCharacteristicResidue d mk.1 mk.2 +
            principalFiveTermCharacteristicResidue d v₁ v₂)) := by
  obtain ⟨_, _, hlo, hhi⟩ := (mem_principalFiveTermWindow d hd _ mk).mp hmk
  have hS : principalFiveTermLatticeIndex d mk.1 mk.2 < 0 := by omega
  have hSv : principalFiveTermLatticeIndex d (mk.1 + v₁) (mk.2 + v₂) < 0 := by
    rw [principalFiveTermLatticeIndex_add]
    omega
  rw [principalFiveTermKernelResidue_eq_of_types d hd mk.1 mk.2 u₁ u₂ v₁ v₂]
  simp only [not_le.mpr hS, not_le.mpr hSv, ↓reduceIte]
  rw [principalFiveTermCharacteristicResidue_add]
set_option maxHeartbeats 600000 in
private lemma crossed_window_residue_sum_eq (d : ℕ) (hd : 3 < d)
    [NeZero (principalDilogOrder d)] (u₁ u₂ v₁ v₂ : ℤ)
    (hv : 1 ≤ principalFiveTermLatticeIndex d v₁ v₂) :
    (∑ mk ∈ principalFiveTermWindow d
        (-principalFiveTermUpperIndexBound d - principalFiveTermLatticeIndex d v₁ v₂),
      principalFiveTermKernelResidue d (u₁ + 1) v₁
        (principalFiveTermLatticeArgument d u₁ u₂)
        (principalFiveTermLatticeArgument d v₁ v₂) mk.1
        (principalFiveTermLatticeArgument d mk.1 mk.2)) =
      (principalRoot d : ℂ) ^ 3 / (2 * Real.pi * I * (1 - (principalRoot d : ℂ) ^ 3)) *
        ∑ g : principalDilogGroup d,
          principalDilogBicharacter d g
            (principalFiveTermCharacteristicResidue d u₁ u₂) *
          (principalDilogEMinus d g /
            principalDilogEMinus d (g + principalFiveTermCharacteristicResidue d v₁ v₂)) := by
  let f : (Fin 2 → ZMod (principalDilogOrder d)) → ℂ := fun g =>
    principalDilogBicharacter d g (principalFiveTermCharacteristicResidue d u₁ u₂) *
      (principalDilogEMinus d g /
        principalDilogEMinus d (g + principalFiveTermCharacteristicResidue d v₁ v₂))
  calc
    _ = ∑ mk ∈ principalFiveTermWindow d
        (-principalFiveTermUpperIndexBound d - principalFiveTermLatticeIndex d v₁ v₂),
          (principalRoot d : ℂ) ^ 3 /
            (2 * Real.pi * I * (1 - (principalRoot d : ℂ) ^ 3)) *
            f (principalFiveTermCharacteristicResidue d mk.1 mk.2) := by
      apply Finset.sum_congr rfl
      intro mk hmk
      simpa only [f, mul_assoc] using
        crossed_window_kernel_residue_type d hd u₁ u₂ v₁ v₂ hv mk hmk
    _ = _ := by
      rw [← Finset.mul_sum]
      rw [sum_principalFiveTermWindow d hd _ f]
set_option maxHeartbeats 600000 in
private lemma crossed_residue_at_position_eq_window (d : ℕ) (hd : 3 < d)
    (ℓ v₁ v₂ : ℤ) (w : ℝ) (a : ℤ) (s : ℂ)
    (hmem : ∀ (m k : ℤ), 0 ≤ m → m < (d : ℤ) * ((d : ℤ) - 2) →
      s = principalFiveTermStripPolePosition d m k →
      (m, k) ∈ principalFiveTermWindow d a) :
    crossedResidueAtPosition d ℓ v₁ v₂ w s =
      ∑ mk ∈ principalFiveTermWindow d a with
        principalFiveTermStripPolePosition d mk.1 mk.2 = s,
        principalFiveTermKernelResidue d ℓ v₁ w
          (principalFiveTermLatticeArgument d v₁ v₂) mk.1
          (principalFiveTermLatticeArgument d mk.1 mk.2) := by
  classical
  let M : Finset (FiveTermIndex (principalA d)) :=
    Finset.univ.filter (fun m => ∃ k : ℤ,
      s = principalFiveTermStripPolePosition d ((m : ℕ) : ℤ) k)
  have hsum : crossedResidueAtPosition d ℓ v₁ v₂ w s =
      ∑ m ∈ M,
        principalFiveTermKernelResidue d ℓ v₁ w
          (principalFiveTermLatticeArgument d v₁ v₂) ((m : ℕ) : ℤ)
          (s - ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 /
            ((principalA d) 1 0 : ℂ)) := by
    unfold crossedResidueAtPosition M
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m _
    split_ifs <;> rfl
  rw [hsum]
  dsimp only [M]
  apply Finset.sum_bij
    (fun (m : FiveTermIndex (principalA d)) (hm : m ∈ M) =>
      (((m : ℕ) : ℤ),
        Classical.choose (Finset.mem_filter.mp hm).2))
  · intro m hm
    have hp := Classical.choose_spec (Finset.mem_filter.mp hm).2
    have hrange := principalFiveTermIndex_range d hd m
    exact Finset.mem_filter.mpr
      ⟨hmem _ _ hrange.1 hrange.2 hp, hp.symm⟩
  · intro m hm n hn hmn
    apply Fin.ext
    have h := congrArg Prod.fst hmn
    dsimp at h
    exact_mod_cast h
  · intro mk hmk
    obtain ⟨hmkW, hmkP⟩ := Finset.mem_filter.mp hmk
    obtain ⟨hm0, hm1, _, _⟩ := (mem_principalFiveTermWindow d hd a mk).mp hmkW
    have hc : 0 < (principalA d) 1 0 := principalA_lowerLeft_pos d hd
    have hlt : mk.1.toNat < ((principalA d) 1 0).toNat := by
      apply (Int.toNat_lt_toNat hc).2
      simpa [coe_principalA] using hm1
    let m : FiveTermIndex (principalA d) := ⟨mk.1.toNat, hlt⟩
    have hmeq : (((m : ℕ) : ℤ)) = mk.1 := by
      exact Int.toNat_of_nonneg hm0
    have hmM : m ∈ M := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, mk.2, ?_⟩
      rw [hmeq]
      exact hmkP.symm
    refine ⟨m, hmM, Prod.ext hmeq ?_⟩
    apply principalFiveTermStripPolePosition_injective d hd mk.1
    have hp := Classical.choose_spec (Finset.mem_filter.mp hmM).2
    have hp' : s = principalFiveTermStripPolePosition d mk.1
        (Classical.choose (Finset.mem_filter.mp hmM).2) := by
      simpa only [hmeq] using hp
    exact hp'.symm.trans hmkP.symm
  · intro m hm
    have hp := Classical.choose_spec (Finset.mem_filter.mp hm).2
    dsimp
    congr 1
    calc
      s - ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 /
          ((principalA d) 1 0 : ℂ) =
        principalFiveTermStripPolePosition d ((m : ℕ) : ℤ)
          (Classical.choose (Finset.mem_filter.mp hm).2) -
          ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 /
            ((principalA d) 1 0 : ℂ) := by
        congr 1
      _ = _ := by
        dsimp [principalFiveTermStripPolePosition]
        push_cast
        ring
set_option maxHeartbeats 600000 in
private lemma crossed_position_eq_iff_index_eq (d : ℕ) (hd : 3 < d)
    (m k a : ℤ) :
    principalFiveTermStripPolePosition d m k =
        ((-(principalRoot d ^ 3 - 1) * (a : ℝ) /
          (((principalA d) 1 0 : ℝ) *
            (principalFiveTermUpperIndexBound d : ℝ))) : ℂ) ↔
      principalFiveTermLatticeIndex d m k = a := by
  have hscale : (principalRoot d ^ 3 - 1) /
      (((principalA d) 1 0 : ℝ) *
        (principalFiveTermUpperIndexBound d : ℝ)) ≠ 0 :=
    ne_of_gt (sicPack_crossed_spacing_pos d hd)
  have hreal :
      principalFiveTermLatticeArgument d m k +
        (m : ℝ) * principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ) =
          -(principalRoot d ^ 3 - 1) * (a : ℝ) /
            (((principalA d) 1 0 : ℝ) *
              (principalFiveTermUpperIndexBound d : ℝ)) ↔
        principalFiveTermLatticeIndex d m k = a := by
    rw [principalFiveTermLatticeArgument_add_mul_eq d hd]
    have hform (n : ℤ) :
        -(principalRoot d ^ 3 - 1) * (n : ℝ) /
            (((principalA d) 1 0 : ℝ) *
              (principalFiveTermUpperIndexBound d : ℝ)) =
          -((principalRoot d ^ 3 - 1) /
            (((principalA d) 1 0 : ℝ) *
              (principalFiveTermUpperIndexBound d : ℝ))) * n := by ring
    rw [hform (principalFiveTermLatticeIndex d m k), hform a]
    constructor
    · intro h
      exact_mod_cast (mul_left_cancel₀ (neg_ne_zero.mpr hscale) h)
    · intro h
      rw [h]
  have heq : ((-(principalRoot d ^ 3 - 1) * (a : ℝ) /
      (((principalA d) 1 0 : ℝ) * (principalFiveTermUpperIndexBound d : ℝ))) : ℂ) =
      ((-(principalRoot d ^ 3 - 1) * (a : ℝ) /
        (((principalA d) 1 0 : ℝ) * (principalFiveTermUpperIndexBound d : ℝ)) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [heq, principalFiveTermStripPolePosition, Complex.ofReal_inj]
  exact hreal
set_option maxHeartbeats 600000 in
private lemma crossed_residue_at_index_eq_window (d : ℕ) (hd : 3 < d)
    (ℓ v₁ v₂ : ℤ) (w : ℝ) (a : ℤ) :
    crossedResidueAtPosition d ℓ v₁ v₂ w
      ((-(principalRoot d ^ 3 - 1) * (a : ℝ) /
        (((principalA d) 1 0 : ℝ) *
          (principalFiveTermUpperIndexBound d : ℝ))) : ℂ) =
      ∑ mk ∈ principalFiveTermWindow d a with
        principalFiveTermLatticeIndex d mk.1 mk.2 = a,
        principalFiveTermKernelResidue d ℓ v₁ w
          (principalFiveTermLatticeArgument d v₁ v₂) mk.1
          (principalFiveTermLatticeArgument d mk.1 mk.2) := by
  have hmem (m k : ℤ)
      (hm0 : 0 ≤ m) (hm1 : m < (d : ℤ) * ((d : ℤ) - 2))
      (hpos : ((-(principalRoot d ^ 3 - 1) * (a : ℝ) /
        (((principalA d) 1 0 : ℝ) *
          (principalFiveTermUpperIndexBound d : ℝ))) : ℂ) =
          principalFiveTermStripPolePosition d m k) :
      (m, k) ∈ principalFiveTermWindow d a := by
    have hS := (crossed_position_eq_iff_index_eq d hd m k a).1 hpos.symm
    apply (mem_principalFiveTermWindow d hd a (m, k)).2
    exact ⟨hm0, hm1, hS.ge, by linarith [principalFiveTermUpperIndexBound_pos d hd]⟩
  rw [crossed_residue_at_position_eq_window d hd ℓ v₁ v₂ w a _ hmem]
  simp only [crossed_position_eq_iff_index_eq d hd]
set_option maxHeartbeats 600000 in
private lemma crossed_residue_at_zero_eq_fiber (d : ℕ) (hd : 3 < d)
    [NeZero (principalDilogOrder d)] (u₁ u₂ v₁ v₂ : ℤ)
    (hv : 1 ≤ principalFiveTermLatticeIndex d v₁ v₂) :
    crossedResidueAtPosition d (u₁ + 1) v₁ v₂
      (principalFiveTermLatticeArgument d u₁ u₂) 0 =
      (principalRoot d : ℂ) ^ 3 /
        (2 * Real.pi * I * (1 - (principalRoot d : ℂ) ^ 3)) *
      ∑ mk ∈ principalFiveTermWindow d 0 with
        principalFiveTermLatticeIndex d mk.1 mk.2 = 0,
        principalDilogBicharacter d
          (principalFiveTermCharacteristicResidue d mk.1 mk.2)
          (principalFiveTermCharacteristicResidue d u₁ u₂) *
        (principalDilogE d (principalFiveTermCharacteristicResidue d mk.1 mk.2) /
          principalDilogE d
            (principalFiveTermCharacteristicResidue d mk.1 mk.2 +
              principalFiveTermCharacteristicResidue d v₁ v₂)) := by
  have hfib := crossed_residue_at_index_eq_window d hd (u₁ + 1) v₁ v₂
    (principalFiveTermLatticeArgument d u₁ u₂) 0
  have hfib0 : crossedResidueAtPosition d (u₁ + 1) v₁ v₂
      (principalFiveTermLatticeArgument d u₁ u₂) 0 =
      ∑ mk ∈ principalFiveTermWindow d 0 with
        principalFiveTermLatticeIndex d mk.1 mk.2 = 0,
        principalFiveTermKernelResidue d (u₁ + 1) v₁
          (principalFiveTermLatticeArgument d u₁ u₂)
          (principalFiveTermLatticeArgument d v₁ v₂) mk.1
          (principalFiveTermLatticeArgument d mk.1 mk.2) := by
    simpa using hfib
  rw [hfib0, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro mk hmk
  have hS := (Finset.mem_filter.mp hmk).2
  have hSv : 0 ≤ principalFiveTermLatticeIndex d (mk.1 + v₁) (mk.2 + v₂) := by
    rw [principalFiveTermLatticeIndex_add, hS]
    omega
  rw [principalFiveTermKernelResidue_eq_of_types d hd mk.1 mk.2 u₁ u₂ v₁ v₂]
  simp only [hS, hSv, le_refl, ↓reduceIte]
  rw [principalFiveTermCharacteristicResidue_add]
  ring
set_option maxHeartbeats 600000 in
private lemma crossed_denominator_class_ne_zero
    (d : ℕ) (hd : 3 < d) (m k v₁ v₂ : ℤ)
    (hS : principalFiveTermLatticeIndex d m k =
      -principalFiveTermUpperIndexBound d)
    (hv : 0 < principalFiveTermLatticeIndex d v₁ v₂ ∧
      principalFiveTermLatticeIndex d v₁ v₂ < principalFiveTermUpperIndexBound d) :
    principalFiveTermCharacteristicResidue d (m + v₁) (k + v₂) ≠ 0 := by
  intro hz
  have hdiv := principalFiveTermUpperIndexBound_dvd_latticeIndex
    d hd (m + v₁) (k + v₂) hz
  rw [principalFiveTermLatticeIndex_add, hS] at hdiv
  have hVdiv : principalFiveTermUpperIndexBound d ∣
      principalFiveTermLatticeIndex d v₁ v₂ := by
    convert (dvd_refl (principalFiveTermUpperIndexBound d)).add hdiv using 1; omega
  have hzero := Int.eq_zero_of_dvd_of_nonneg_of_lt hv.1.le hv.2 hVdiv
  omega
set_option maxHeartbeats 600000 in
private lemma crossed_residue_at_width_eq_fiber (d : ℕ) (hd : 3 < d)
    [NeZero (principalDilogOrder d)] (u₁ u₂ v₁ v₂ : ℤ)
    (hv : 1 ≤ principalFiveTermLatticeIndex d v₁ v₂ ∧
      principalFiveTermLatticeIndex d v₁ v₂ ≤ principalFiveTermUpperIndexBound d) :
    crossedResidueAtPosition d (u₁ + 1) v₁ v₂
      (principalFiveTermLatticeArgument d u₁ u₂)
      (((principalRoot d ^ 3 - 1) / ((principalA d) 1 0 : ℝ) : ℝ) : ℂ) =
      (principalRoot d : ℂ) ^ 3 /
        (2 * Real.pi * I * (1 - (principalRoot d : ℂ) ^ 3)) *
      ∑ mk ∈ principalFiveTermWindow d (-principalFiveTermUpperIndexBound d) with
        principalFiveTermLatticeIndex d mk.1 mk.2 =
          -principalFiveTermUpperIndexBound d,
        principalDilogBicharacter d
          (principalFiveTermCharacteristicResidue d mk.1 mk.2)
          (principalFiveTermCharacteristicResidue d u₁ u₂) *
        (principalDilogEMinus d (principalFiveTermCharacteristicResidue d mk.1 mk.2) /
          principalDilogE d
            (principalFiveTermCharacteristicResidue d mk.1 mk.2 +
              principalFiveTermCharacteristicResidue d v₁ v₂)) := by
  have hfib := crossed_residue_at_index_eq_window d hd (u₁ + 1) v₁ v₂
    (principalFiveTermLatticeArgument d u₁ u₂)
    (-principalFiveTermUpperIndexBound d)
  have hδ :
      ((-(principalRoot d ^ 3 - 1) *
        ((-principalFiveTermUpperIndexBound d : ℤ) : ℝ) /
        (((principalA d) 1 0 : ℝ) *
          (principalFiveTermUpperIndexBound d : ℝ))) : ℂ) =
      (((principalRoot d ^ 3 - 1) / ((principalA d) 1 0 : ℝ) : ℝ) : ℂ) := by
    have hH : (principalFiveTermUpperIndexBound d : ℝ) ≠ 0 := by
      exact_mod_cast (principalFiveTermUpperIndexBound_pos d hd).ne'
    have hc : ((principalA d) 1 0 : ℝ) ≠ 0 := by
      exact_mod_cast (principalA_lowerLeft_pos d hd).ne'
    have hr : -(principalRoot d ^ 3 - 1) *
        ((-principalFiveTermUpperIndexBound d : ℤ) : ℝ) /
          (((principalA d) 1 0 : ℝ) *
            (principalFiveTermUpperIndexBound d : ℝ)) =
        (principalRoot d ^ 3 - 1) / ((principalA d) 1 0 : ℝ) := by
      push_cast
      field_simp [hc, hH]
    have hcast := congrArg (fun t : ℝ => (t : ℂ)) hr
    push_cast at hcast
    push_cast
    exact hcast
  rw [hδ] at hfib
  rw [hfib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro mk hmk
  have hS := (Finset.mem_filter.mp hmk).2
  have hH := principalFiveTermUpperIndexBound_pos d hd
  have hSneg : principalFiveTermLatticeIndex d mk.1 mk.2 < 0 := by omega
  have hSv : principalFiveTermLatticeIndex d (mk.1 + v₁) (mk.2 + v₂) =
      -principalFiveTermUpperIndexBound d +
        principalFiveTermLatticeIndex d v₁ v₂ := by
    rw [principalFiveTermLatticeIndex_add, hS]
  rw [principalFiveTermKernelResidue_eq_of_types d hd mk.1 mk.2 u₁ u₂ v₁ v₂]
  simp only [not_le.mpr hSneg, ↓reduceIte]
  by_cases hV : principalFiveTermLatticeIndex d v₁ v₂ =
      principalFiveTermUpperIndexBound d
  · have hSv0 : 0 ≤ principalFiveTermLatticeIndex d (mk.1 + v₁) (mk.2 + v₂) := by
      rw [hSv, hV]
      omega
    simp only [hSv0, ↓reduceIte]
    rw [principalFiveTermCharacteristicResidue_add]
    ring
  · have hSvneg : principalFiveTermLatticeIndex d (mk.1 + v₁) (mk.2 + v₂) < 0 := by
      rw [hSv]
      omega
    have hclass := crossed_denominator_class_ne_zero
      d hd mk.1 mk.2 v₁ v₂ hS ⟨by omega, by omega⟩
    simp only [not_le.mpr hSvneg, ↓reduceIte]
    rw [principalDilogEMinus_of_ne_zero d hd hclass,
      principalFiveTermCharacteristicResidue_add]
    ring
set_option maxHeartbeats 600000 in
private lemma crossed_zero_fiber_value_difference (d : ℕ) (hd : 3 < d)
    [NeZero (principalDilogOrder d)] (u₁ u₂ v₁ v₂ : ℤ) :
    (∑ mk ∈ principalFiveTermWindow d 0 with
        principalFiveTermLatticeIndex d mk.1 mk.2 = 0,
        principalDilogBicharacter d
          (principalFiveTermCharacteristicResidue d mk.1 mk.2)
          (principalFiveTermCharacteristicResidue d u₁ u₂) *
        (principalDilogE d (principalFiveTermCharacteristicResidue d mk.1 mk.2) /
          principalDilogE d
            (principalFiveTermCharacteristicResidue d mk.1 mk.2 +
              principalFiveTermCharacteristicResidue d v₁ v₂))) -
      (∑ mk ∈ principalFiveTermWindow d (-principalFiveTermUpperIndexBound d) with
        principalFiveTermLatticeIndex d mk.1 mk.2 =
          -principalFiveTermUpperIndexBound d,
        principalDilogBicharacter d
          (principalFiveTermCharacteristicResidue d mk.1 mk.2)
          (principalFiveTermCharacteristicResidue d u₁ u₂) *
        (principalDilogEMinus d (principalFiveTermCharacteristicResidue d mk.1 mk.2) /
          principalDilogE d
            (principalFiveTermCharacteristicResidue d mk.1 mk.2 +
              principalFiveTermCharacteristicResidue d v₁ v₂))) =
      (principalDilogE d 0 - principalDilogEMinus d 0) /
        principalDilogE d (principalFiveTermCharacteristicResidue d v₁ v₂) := by
  let f : (Fin 2 → ZMod (principalDilogOrder d)) → ℂ := fun g =>
    principalDilogBicharacter d g
      (principalFiveTermCharacteristicResidue d u₁ u₂) *
      (principalDilogEMinus d g /
        principalDilogE d (g + principalFiveTermCharacteristicResidue d v₁ v₂))
  have htransport := sum_principalFiveTermWindow_index_sub_bound d hd 0 f
  simp only [zero_sub] at htransport
  change (∑ mk ∈ principalFiveTermWindow d 0 with
        principalFiveTermLatticeIndex d mk.1 mk.2 = 0,
        principalDilogBicharacter d
          (principalFiveTermCharacteristicResidue d mk.1 mk.2)
          (principalFiveTermCharacteristicResidue d u₁ u₂) *
        (principalDilogE d (principalFiveTermCharacteristicResidue d mk.1 mk.2) /
          principalDilogE d
            (principalFiveTermCharacteristicResidue d mk.1 mk.2 +
              principalFiveTermCharacteristicResidue d v₁ v₂))) -
      (∑ mk ∈ principalFiveTermWindow d (-principalFiveTermUpperIndexBound d) with
        principalFiveTermLatticeIndex d mk.1 mk.2 =
          -principalFiveTermUpperIndexBound d,
        f (principalFiveTermCharacteristicResidue d mk.1 mk.2)) = _
  rw [← htransport, ← Finset.sum_sub_distrib]
  have hzero : (0, 0) ∈ principalFiveTermWindow d 0 := by
    apply (mem_principalFiveTermWindow d hd 0 (0, 0)).2
    have hdI : (3 : ℤ) < d := by exact_mod_cast hd
    have hc : (0 : ℤ) < (d : ℤ) * ((d : ℤ) - 2) := by nlinarith
    simpa [principalFiveTermLatticeIndex] using
      (show 0 ≤ (0 : ℤ) ∧ 0 < (d : ℤ) * ((d : ℤ) - 2) ∧
        0 ≤ (0 : ℤ) ∧ 0 < principalFiveTermUpperIndexBound d from
          ⟨le_refl _, hc, le_refl _, principalFiveTermUpperIndexBound_pos d hd⟩)
  have hzeroF : (0, 0) ∈
      (principalFiveTermWindow d 0).filter
        (fun mk => principalFiveTermLatticeIndex d mk.1 mk.2 = 0) := by
    exact Finset.mem_filter.mpr ⟨hzero, by simp [principalFiveTermLatticeIndex]⟩
  have h00 : principalFiveTermCharacteristicResidue d 0 0 = 0 := by
    apply (principalFiveTermCharacteristicResidue_eq_zero_iff d hd 0 0).2
    simp
  rw [Finset.sum_eq_single (0, 0)]
  · simp only [f, h00, zero_add,
      principalDilogBicharacter, fixedBicharacter_zero_left, one_mul]
    ring
  · intro mk hmk hne
    have hmkW := (Finset.mem_filter.mp hmk).1
    have hclass : principalFiveTermCharacteristicResidue d mk.1 mk.2 ≠ 0 := by
      intro hz
      have heq := principalFiveTermCharacteristicResidue_injOn
        d hd 0 hmkW hzero
      apply hne
      apply heq
      exact hz.trans h00.symm
    simp [f, principalDilogEMinus_of_ne_zero d hd hclass]
  · simp [hzeroF]
set_option maxHeartbeats 600000 in
private lemma crossed_zero_residue_difference (d : ℕ) (hd : 3 < d)
    [NeZero (principalDilogOrder d)] (u₁ u₂ v₁ v₂ : ℤ)
    (hv : 1 ≤ principalFiveTermLatticeIndex d v₁ v₂ ∧
      principalFiveTermLatticeIndex d v₁ v₂ ≤ principalFiveTermUpperIndexBound d)
    (hv0 : principalFiveTermCharacteristicResidue d v₁ v₂ ≠ 0) :
    crossedResidueAtPosition d (u₁ + 1) v₁ v₂
        (principalFiveTermLatticeArgument d u₁ u₂) 0 -
      crossedResidueAtPosition d (u₁ + 1) v₁ v₂
        (principalFiveTermLatticeArgument d u₁ u₂)
        (((principalRoot d ^ 3 - 1) / ((principalA d) 1 0 : ℝ) : ℝ) : ℂ) =
      (principalRoot d : ℂ) ^ 3 /
        (2 * Real.pi * I * (1 - (principalRoot d : ℂ) ^ 3)) *
        ((principalDilogE d 0 - principalDilogEMinus d 0) /
          principalDilogEMinus d (principalFiveTermCharacteristicResidue d v₁ v₂)) := by
  rw [crossed_residue_at_zero_eq_fiber d hd u₁ u₂ v₁ v₂ hv.1,
    crossed_residue_at_width_eq_fiber d hd u₁ u₂ v₁ v₂ hv]
  rw [← mul_sub, crossed_zero_fiber_value_difference d hd u₁ u₂ v₁ v₂]
  rw [principalDilogEMinus_of_ne_zero d hd hv0]
set_option maxHeartbeats 600000 in
private lemma crossed_finite_values_correction (d : ℕ) (hd : 3 < d)
    [NeZero (principalDilogOrder d)] (u₁ u₂ v₁ v₂ : ℤ) :
    (∑ g : principalDilogGroup d,
        principalDilogBicharacter d g
          (principalFiveTermCharacteristicResidue d u₁ u₂) *
        (principalDilogEMinus d g /
          principalDilogEMinus d
            (g + principalFiveTermCharacteristicResidue d v₁ v₂))) +
      (principalDilogE d 0 - principalDilogEMinus d 0) /
        principalDilogEMinus d (principalFiveTermCharacteristicResidue d v₁ v₂) =
      ∑ g : principalDilogGroup d,
        principalDilogBicharacter d g
          (principalFiveTermCharacteristicResidue d u₁ u₂) *
        (principalDilogE d g /
          principalDilogEMinus d
            (g + principalFiveTermCharacteristicResidue d v₁ v₂)) := by
  classical
  have hdiff :
      (∑ g : principalDilogGroup d,
        principalDilogBicharacter d g
          (principalFiveTermCharacteristicResidue d u₁ u₂) *
        (principalDilogE d g /
          principalDilogEMinus d
            (g + principalFiveTermCharacteristicResidue d v₁ v₂))) -
      (∑ g : principalDilogGroup d,
        principalDilogBicharacter d g
          (principalFiveTermCharacteristicResidue d u₁ u₂) *
        (principalDilogEMinus d g /
          principalDilogEMinus d
            (g + principalFiveTermCharacteristicResidue d v₁ v₂))) =
      (principalDilogE d 0 - principalDilogEMinus d 0) /
        principalDilogEMinus d (principalFiveTermCharacteristicResidue d v₁ v₂) := by
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single (0 : principalDilogGroup d)]
    · simp [principalDilogBicharacter, fixedBicharacter_zero_left]
      ring
    · intro g hg hne
      have hg0 : (g : Fin 2 → ZMod (principalDilogOrder d)) ≠ 0 := by
        intro h
        exact hne (Subtype.ext h)
      rw [principalDilogEMinus_of_ne_zero d hd hg0]
      ring
    · simp
  linear_combination -hdiff
set_option maxHeartbeats 600000 in
private lemma crossed_positive_square_sum (d : ℕ) (hd : 3 < d)
    (ℓ v₁ v₂ : ℤ) (w β : ℝ) (F : Finset ℤ)
    (hβle : β ≤ (principalRoot d ^ 3 - 1) / ((principalA d) 1 0 : ℝ))
    (hF : ∀ j : ℤ, j ∈ F ↔ 0 ≤ j ∧
      (j : ℝ) / ((principalA d) 1 0 : ℝ) < β)
    (hv : 1 ≤ principalFiveTermLatticeIndex d v₁ v₂)
    (hw : Complex.exp (2 * Real.pi * I * ((w : ℂ) / (principalRoot d : ℂ) ^ 3)) =
      Complex.exp (2 * Real.pi * I * ((w : ℂ) + (ℓ - 1) * (principalRoot d : ℂ))))
    (hy : Complex.exp (2 * Real.pi * I *
        ((principalFiveTermLatticeArgument d v₁ v₂ : ℂ) /
          (principalRoot d : ℂ) ^ 3)) =
      Complex.exp (2 * Real.pi * I *
        ((principalFiveTermLatticeArgument d v₁ v₂ : ℂ) +
          v₁ * (principalRoot d : ℂ))))
    (RP : ℂ → ℂ)
    (hRP : ∀ s ∈ sicPack_crossedProductPoleSet d F,
      Tendsto (fun ζ : ℂ => (ζ - s) *
        principalFiveTermResidueSum d ℓ v₁ w
          (principalFiveTermLatticeArgument d v₁ v₂) ζ)
        (𝓝[≠] s) (𝓝 (RP s))) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      (∑ j ∈ F.filter (0 < ·), rectBoundaryIntegral
        (principalFiveTermDifferenceSum d ℓ v₁ w
          (principalFiveTermLatticeArgument d v₁ v₂))
        ((j : ℂ) / ((principalA d) 1 0 : ℂ) - (r + r * I))
        ((j : ℂ) / ((principalA d) 1 0 : ℂ) + (r + r * I))) =
      -(2 * Real.pi * I) *
        (∑ s ∈ sicPack_crossedProductPoleSet d F, RP s) := by
  classical
  let G := F.filter (0 < ·)
  have hpositive : ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∀ j ∈ G,
        rectBoundaryIntegral
          (principalFiveTermDifferenceSum d ℓ v₁ w
            (principalFiveTermLatticeArgument d v₁ v₂))
          ((j : ℂ) / ((principalA d) 1 0 : ℂ) - (r + r * I))
          ((j : ℂ) / ((principalA d) 1 0 : ℂ) + (r + r * I)) =
        -(2 * Real.pi * I) *
          RP (((principalRoot d ^ 3 - 1) / ((principalA d) 1 0 : ℝ) +
            (j : ℝ) / ((principalA d) 1 0 : ℝ)) : ℂ) := by
    apply (Finset.eventually_all G).2
    intro j hjG
    obtain ⟨hjF, hj⟩ := Finset.mem_filter.mp hjG
    apply crossed_positive_square_correction d hd ℓ v₁ v₂ w F j hjF hj
      (le_trans (le_of_lt ((hF j).1 hjF).2) hβle) hv hw hy RP hRP
  filter_upwards [hpositive] with r hrP
  have hsumImage :
      (∑ s ∈ sicPack_crossedProductPoleSet d F, RP s) =
        ∑ j ∈ G,
          RP (((principalRoot d ^ 3 - 1) / ((principalA d) 1 0 : ℝ) +
            (j : ℝ) / ((principalA d) 1 0 : ℝ)) : ℂ) := by
    dsimp [sicPack_crossedProductPoleSet, G]
    apply Finset.sum_image
    intro a ha b hb hab
    apply sicPack_crossed_product_position_injective d hd
    convert hab using 1
  have hG : (∑ j ∈ G, rectBoundaryIntegral
        (principalFiveTermDifferenceSum d ℓ v₁ w
          (principalFiveTermLatticeArgument d v₁ v₂))
        ((j : ℂ) / ((principalA d) 1 0 : ℂ) - (r + r * I))
        ((j : ℂ) / ((principalA d) 1 0 : ℂ) + (r + r * I))) =
      -(2 * Real.pi * I) *
        (∑ s ∈ sicPack_crossedProductPoleSet d F, RP s) := by
    calc
      _ = ∑ j ∈ G, -(2 * Real.pi * I) *
          RP (((principalRoot d ^ 3 - 1) / ((principalA d) 1 0 : ℝ) +
            (j : ℝ) / ((principalA d) 1 0 : ℝ)) : ℂ) := by
        apply Finset.sum_congr rfl
        exact hrP
      _ = _ := by
        rw [← Finset.mul_sum]
        rw [hsumImage]
  exact hG
set_option maxHeartbeats 600000 in
private lemma crossed_square_sum (d : ℕ) (hd : 3 < d)
    (ℓ v₁ v₂ : ℤ) (w β : ℝ) (F : Finset ℤ)
    (hβpos : 0 < β)
    (hβle : β ≤ (principalRoot d ^ 3 - 1) / ((principalA d) 1 0 : ℝ))
    (hF : ∀ j : ℤ, j ∈ F ↔ 0 ≤ j ∧
      (j : ℝ) / ((principalA d) 1 0 : ℝ) < β)
    (hv : 1 ≤ principalFiveTermLatticeIndex d v₁ v₂ ∧
      principalFiveTermLatticeIndex d v₁ v₂ ≤ principalFiveTermUpperIndexBound d)
    (hw : Complex.exp (2 * Real.pi * I * ((w : ℂ) / (principalRoot d : ℂ) ^ 3)) =
      Complex.exp (2 * Real.pi * I * ((w : ℂ) + (ℓ - 1) * (principalRoot d : ℂ))))
    (hy : Complex.exp (2 * Real.pi * I *
        ((principalFiveTermLatticeArgument d v₁ v₂ : ℂ) /
          (principalRoot d : ℂ) ^ 3)) =
      Complex.exp (2 * Real.pi * I *
        ((principalFiveTermLatticeArgument d v₁ v₂ : ℂ) +
          v₁ * (principalRoot d : ℂ))))
    (RP : ℂ → ℂ)
    (hRP : ∀ s ∈ sicPack_crossedProductPoleSet d F,
      Tendsto (fun ζ : ℂ => (ζ - s) *
        principalFiveTermResidueSum d ℓ v₁ w
          (principalFiveTermLatticeArgument d v₁ v₂) ζ)
        (𝓝[≠] s) (𝓝 (RP s))) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      (∑ j ∈ F, rectBoundaryIntegral
        (principalFiveTermDifferenceSum d ℓ v₁ w
          (principalFiveTermLatticeArgument d v₁ v₂))
        ((j : ℂ) / ((principalA d) 1 0 : ℂ) - (r + r * I))
        ((j : ℂ) / ((principalA d) 1 0 : ℂ) + (r + r * I))) =
      2 * Real.pi * I *
        (crossedResidueAtPosition d ℓ v₁ v₂ w 0 -
          crossedResidueAtPosition d ℓ v₁ v₂ w
            (((principalRoot d ^ 3 - 1) / ((principalA d) 1 0 : ℝ) : ℝ) : ℂ)) -
      2 * Real.pi * I *
        (∑ s ∈ sicPack_crossedProductPoleSet d F, RP s) := by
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
  have hzero := crossed_zero_square_correction d hd ℓ v₁ v₂ w hv.1 hv.2 hw hy
  have hpositive := crossed_positive_square_sum d hd ℓ v₁ v₂ w β F
    hβle hF hv.1 hw hy RP hRP
  filter_upwards [hzero, hpositive] with r hr0 hrP
  conv_lhs => rw [hsplit, Finset.sum_insert h0not]
  simp only [Int.cast_zero, zero_div, zero_add, zero_sub]
  rw [hr0, hrP]
  ring
set_option maxHeartbeats 600000 in
private lemma crossed_finite_residue_synthesis (d : ℕ) (hd : 3 < d)
    [NeZero (principalDilogOrder d)] (u₁ u₂ v₁ v₂ : ℤ)
    (hv : 1 ≤ principalFiveTermLatticeIndex d v₁ v₂ ∧
      principalFiveTermLatticeIndex d v₁ v₂ ≤ principalFiveTermUpperIndexBound d)
    (hv0 : principalFiveTermCharacteristicResidue d v₁ v₂ ≠ 0) :
    -(2 * Real.pi * I) *
      ((∑ mk ∈ principalFiveTermWindow d
          (-principalFiveTermUpperIndexBound d -
            principalFiveTermLatticeIndex d v₁ v₂),
          principalFiveTermKernelResidue d (u₁ + 1) v₁
            (principalFiveTermLatticeArgument d u₁ u₂)
            (principalFiveTermLatticeArgument d v₁ v₂) mk.1
            (principalFiveTermLatticeArgument d mk.1 mk.2)) +
        (crossedResidueAtPosition d (u₁ + 1) v₁ v₂
            (principalFiveTermLatticeArgument d u₁ u₂) 0 -
          crossedResidueAtPosition d (u₁ + 1) v₁ v₂
            (principalFiveTermLatticeArgument d u₁ u₂)
            (((principalRoot d ^ 3 - 1) / ((principalA d) 1 0 : ℝ) : ℝ) : ℂ))) =
      (principalRoot d : ℂ) ^ 3 / ((principalRoot d : ℂ) ^ 3 - 1) *
        ∑ g : principalDilogGroup d,
          principalDilogBicharacter d g
            (principalFiveTermCharacteristicResidue d u₁ u₂) *
          (principalDilogE d g /
            principalDilogEMinus d
              (g + principalFiveTermCharacteristicResidue d v₁ v₂)) := by
  rw [crossed_window_residue_sum_eq d hd u₁ u₂ v₁ v₂ hv.1,
    crossed_zero_residue_difference d hd u₁ u₂ v₁ v₂ hv hv0]
  have hfin := crossed_finite_values_correction d hd u₁ u₂ v₁ v₂
  have hfac : -(2 * Real.pi * I) *
      ((principalRoot d : ℂ) ^ 3 /
        (2 * Real.pi * I * (1 - (principalRoot d : ℂ) ^ 3))) =
      (principalRoot d : ℂ) ^ 3 / ((principalRoot d : ℂ) ^ 3 - 1) := by
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hI : (I : ℂ) ≠ 0 := I_ne_zero
    have hε : (principalRoot d : ℂ) ^ 3 - 1 ≠ 0 := by
      exact_mod_cast (ne_of_gt (sub_pos.mpr (one_lt_principalRoot_pow_three d hd)))
    have hε' : 1 - (principalRoot d : ℂ) ^ 3 ≠ 0 := by
      intro h
      apply hε
      linear_combination -h
    field_simp [hπ, hI, hε, hε']
    ring
  calc
    _ = (-(2 * Real.pi * I) *
        ((principalRoot d : ℂ) ^ 3 /
          (2 * Real.pi * I * (1 - (principalRoot d : ℂ) ^ 3)))) *
        ((∑ g : principalDilogGroup d,
          principalDilogBicharacter d g
            (principalFiveTermCharacteristicResidue d u₁ u₂) *
          (principalDilogEMinus d g /
            principalDilogEMinus d
              (g + principalFiveTermCharacteristicResidue d v₁ v₂))) +
          (principalDilogE d 0 - principalDilogEMinus d 0) /
            principalDilogEMinus d
              (principalFiveTermCharacteristicResidue d v₁ v₂)) := by ring
    _ = _ := by rw [hfin, hfac]
set_option maxHeartbeats 600000 in
theorem integral_principalFiveTermResidueSum_of_crossed
    (d : ℕ) (hd : 3 < d) [NeZero (principalDilogOrder d)]
    (u₁ u₂ v₁ v₂ : ℤ)
    (hu : 0 ≤ principalFiveTermLatticeIndex d u₁ u₂ ∧
      principalFiveTermLatticeIndex d u₁ u₂ < principalFiveTermUpperIndexBound d)
    (hv : 1 ≤ principalFiveTermLatticeIndex d v₁ v₂ ∧
      principalFiveTermLatticeIndex d v₁ v₂ ≤ principalFiveTermUpperIndexBound d)
    (hv0 : principalFiveTermCharacteristicResidue d v₁ v₂ ≠ 0) :
    let ε := principalRoot d ^ 3
    let c : ℝ := ((principalA d) 1 0 : ℝ)
    let H : ℝ := (principalFiveTermUpperIndexBound d : ℝ)
    let δ := (ε - 1) / c
    let w := principalFiveTermLatticeArgument d u₁ u₂
    let y := principalFiveTermLatticeArgument d v₁ v₂
    let β := -((v₁ : ℝ) * ε / c + y)
    let L := principalFiveTermResidueSum d (u₁ + 1) v₁ w y
    let J := principalFiveTermDifferenceSum d (u₁ + 1) v₁ w y
    ∀ (x : ℝ) (F : Finset ℤ),
      β < x → x < β + δ / H → x < ε / c →
      (∀ j : ℤ, j ∈ F ↔ 0 ≤ j ∧ (j : ℝ) / c < β) →
      (∀ j : ℤ, 0 ≤ j → ((j : ℝ) / c < x ↔ (j : ℝ) / c < β)) →
      (∀ m : FiveTermIndex (principalA d),
        IsPrincipalFiveTermResidueCrossing d ((m : ℕ) : ℤ) y
          (x - ((m : ℕ) : ℝ) * ε / c)) →
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        ((∫ t : ℝ, L ((x : ℂ) + t * I) * I) -
          (∫ t : ℝ, L (((x + δ : ℝ) : ℂ) + t * I) * I)) -
          (∑ j ∈ F, rectBoundaryIntegral J
            ((j : ℂ) / (c : ℂ) - (r + r * I))
            ((j : ℂ) / (c : ℂ) + (r + r * I))) =
        (ε : ℂ) / ((ε : ℂ) - 1) *
          ∑ g : principalDilogGroup d,
            principalDilogBicharacter d g
              (principalFiveTermCharacteristicResidue d u₁ u₂) *
            (principalDilogE d g /
              principalDilogEMinus d (g + principalFiveTermCharacteristicResidue d v₁ v₂)) := by
  dsimp
  intro x F hβ hx₂ hx hF hgrid hreg
  have hβpos : 0 < -((v₁ : ℝ) * principalRoot d ^ 3 /
      ((principalA d) 1 0 : ℝ) + principalFiveTermLatticeArgument d v₁ v₂) := by
    rw [sicPack_crossed_beta_eq_spacing_index d hd]
    exact mul_pos (sicPack_crossed_spacing_pos d hd) (by exact_mod_cast hv.1)
  have hβle := sicPack_crossed_width_ge_beta d hd v₁ v₂ hv.2
  have hx₂' : x < -((v₁ : ℝ) * principalRoot d ^ 3 /
      ((principalA d) 1 0 : ℝ) + principalFiveTermLatticeArgument d v₁ v₂) +
      (principalRoot d ^ 3 - 1) /
        (((principalA d) 1 0 : ℝ) *
          (principalFiveTermUpperIndexBound d : ℝ)) := by
    convert hx₂ using 1
    ring
  have hrate := sicPack_crossed_residue_rates d hd u₁ u₂ v₁ v₂ hu hv
  have hw : Complex.exp (2 * Real.pi * I *
      ((principalFiveTermLatticeArgument d u₁ u₂ : ℂ) /
        (principalRoot d : ℂ) ^ 3)) =
      Complex.exp (2 * Real.pi * I *
        ((principalFiveTermLatticeArgument d u₁ u₂ : ℂ) +
          ((u₁ + 1 : ℤ) - 1) * (principalRoot d : ℂ))) := by
    convert (principalFiveTermLatticeArgument_exp_lower d hd u₁ u₂).symm using 1
    push_cast
    ring_nf
  have hy : Complex.exp (2 * Real.pi * I *
      ((principalFiveTermLatticeArgument d v₁ v₂ : ℂ) /
        (principalRoot d : ℂ) ^ 3)) =
      Complex.exp (2 * Real.pi * I *
        ((principalFiveTermLatticeArgument d v₁ v₂ : ℂ) +
          v₁ * (principalRoot d : ℂ))) := by
    convert (principalFiveTermLatticeArgument_exp_lower d hd v₁ v₂).symm using 1
    ring_nf
  obtain ⟨RP, hRP, hstrip⟩ := crossed_strip_residue_identity d hd
    (u₁ + 1) v₁ v₂ (principalFiveTermLatticeArgument d u₁ u₂) x
    (-((v₁ : ℝ) * principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ) +
      principalFiveTermLatticeArgument d v₁ v₂)) F
    rfl hβ hx₂' hx hgrid hF hreg
    hrate.1 hrate.2
  have hsquares := crossed_square_sum d hd (u₁ + 1) v₁ v₂
    (principalFiveTermLatticeArgument d u₁ u₂)
    (-((v₁ : ℝ) * principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ) +
      principalFiveTermLatticeArgument d v₁ v₂)) F
    hβpos hβle hF hv hw hy RP hRP
  have hfinite := crossed_finite_residue_synthesis d hd u₁ u₂ v₁ v₂ hv hv0
  filter_upwards [hsquares] with r hr
  rw [hstrip, hr]
  convert hfinite using 1
  · ring
  · push_cast
    rfl
end SIC
end
end
