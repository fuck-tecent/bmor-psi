import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SixMass

namespace Chowla06.Dual
open Chowla02 Polynomial Finset Chowla02.Window
open scoped Classical
noncomputable section

variable {r v b x y g h L K : ℕ} {B : CrtBase} {R : R3}
  {T : Finset CrtIndex} {J : CrtIndex → Finset R3}

theorem local_unit (B : CrtBase) (I : Finset R3) (t : R3 × R3) (E F : R3) :
    ‖crtValue B I t E F‖ ≤ 1 := by
  rw [crtValue, norm_prod]
  refine prod_le_one₀ (fun _ _ => norm_nonneg _) fun P _ => ?_
  unfold crtPart
  split
  · rename_i hP
    let _ := crtField hP.1
    dsimp only [crtEval,crtLine,crtRow]
    split
    · rw [AddChar.norm_apply]
    · simp
  · simp

theorem second_zero {i : CrtIndex} {I : Finset R3}
    (hv : CrtValid r v x 0 B R i I) : i.1.2 = 0 := by
  by_contra hn
  have hz := (basisBox_mem _ _).mp (mem_product.mp hv.ht).2
  exact Nat.not_lt_zero _ ((natDegree_lt_iff_degree_lt hn).mpr hz)

/-- If the second coefficient length is zero the second entry vanishes.
All remaining terms inject into the single-coefficient sum. -/
theorem zero_sum {n : ℕ} (H : VarBudget r v b x 0 g h L K) (hr : 100 ≤ r)
    (hs : 200*n ≤ r*r) (hx : x ≤ n)
    (ht : ∀ i ∈ T, CrtValid r v x 0 B R i (J i))
    (hn : ∀ i ∈ T, i.1 ≠ (0,0))
    (p : CrtIndex → ℂ) (hp : ∀ i ∈ T, ‖p i‖ ≤ 1)
    {E : R3} (hE : E ≠ 0) (he : E.natDegree ≤ n) (F : R3) :
    ‖crtSeries B T J p E F‖ * 3^(3*r) ≤ (3:ℝ)^(v+b) := by
  let A := T.image Prod.snd
  let i₀ := fun z : R3 × R3 => ((z.1,(0:R3)),z.2)
  let φ := fun z => if i₀ z ∈ T then p (i₀ z) * crtValue B (J (i₀ z)) (i₀ z).1 E F else 0
  have hA : ∀ Y ∈ A, bandEligible r Y := by
    intro Y hY
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hY
    exact ⟨J i,(ht i hi).hY,(ht i hi).hp⟩
  have eq : crtSeries B T J p E F = ∑ z ∈ basisBox x ×ˢ A, φ z := by
    have hu : (∑ z ∈ basisBox x ×ˢ A, φ z) =
        ∑ z ∈ (basisBox x ×ˢ A).filter (fun z => i₀ z ∈ T),
          p (i₀ z) * crtValue B (J (i₀ z)) (i₀ z).1 E F := (sum_filter _ _).symm
    rw [hu]
    symm
    refine sum_bij (fun z _ => i₀ z) (fun _ hz => (mem_filter.mp hz).2) ?_ ?_ (fun _ _ => rfl)
    · exact fun _ _ _ _ heq => Prod.ext (congrArg (fun i : CrtIndex => i.1.1) heq)
        (congrArg (fun i : CrtIndex => i.2) heq)
    · intro i hi
      have hij : i₀ (i.1.1,i.2) = i :=
        Prod.ext (Prod.ext rfl (second_zero (ht i hi)).symm) rfl
      exact ⟨(i.1.1,i.2),mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp (ht i hi).ht).1,
        mem_image_of_mem Prod.snd hi⟩,by rw [hij]; exact hi⟩,hij⟩
  rw [eq]
  apply varSingle_save H hr hs hx hE he hA
  · intro z _ hz
    dsimp only [φ] at hz
    split at hz
    next hi =>
      have hv := ht _ hi
      refine ⟨fun heq => hn _ hi (Prod.ext heq rfl),?_⟩
      have hd : (∏ P ∈ J (i₀ z),P) ∣ basisValue E F (i₀ z).1 := by
        by_contra h
        rw [crtPhase_zero (fun P hP => ⟨(hv.hp P hP).1,(hv.hp P hP).2.1⟩) h, mul_zero] at hz
        exact hz rfl
      rw [← hv.hY] at hd
      simpa only [i₀, basisValue, zero_pow (by decide : 3 ≠ 0), zero_mul, add_zero] using hd
    next => exact (hz rfl).elim
  · intro z _
    dsimp only [φ]
    split
    next hi =>
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hp _ hi)).trans (local_unit _ _ _ _ _)
    next => simp

end
end Chowla06.Dual
