import Conjectures.Goldbach.Anon13Eventual.ApModel

namespace AP

open Finset

private theorem merge_support {k : ℕ} (r : ℕ) (A Z : Fin k → ℂ) :
    ∃ (S : Finset ℂ) (c : ℂ → ℂ), S.card ≤ k ∧
      (∀ z ∈ S, c z ≠ 0 ∧ z ≠ 0 ∧ ∃ j, z = Z j ^ period k) ∧
      ∀ n : ℕ, powerSum A Z (1 + r + period k * n) = ∑ z ∈ S, c z * z ^ n := by
  classical
  let f := fun j => Z j ^ period k
  let g := fun j => A j * Z j ^ (1 + r)
  let c := fun z => ∑ j with f j = z, g j
  let S := (univ.image f).filter (fun z => c z ≠ 0)
  refine ⟨S, c, (card_filter_le _ _).trans (card_image_le.trans ?_), ?_, ?_⟩
  · simp
  · intro z hz
    obtain ⟨hz', hc⟩ := mem_filter.mp hz
    obtain ⟨j, _, hj⟩ := mem_image.mp hz'
    refine ⟨hc, ?_, j, hj.symm⟩
    intro h
    apply hc
    refine sum_eq_zero fun i hi => ?_
    have hf : Z i ^ period k = 0 := (mem_filter.mp hi).2.trans h
    have hz0 : Z i = 0 := by
      by_contra hi'
      exact pow_ne_zero _ hi' hf
    simp [g, hz0, pow_add]
  · intro n
    calc
      powerSum A Z (1 + r + period k * n) =
          ∑ z ∈ univ.image f, c z * z ^ n := by
        unfold powerSum
        symm
        apply sum_image'
        intro i _
        dsimp only [c]
        rw [sum_mul]
        refine sum_congr rfl fun j hj => ?_
        rw [← (mem_filter.mp hj).2]
        simp only [g, f, pow_add, pow_mul, mul_assoc]
      _ = ∑ z ∈ S, c z * z ^ n := by
        symm
        refine sum_subset (filter_subset _ _) fun z hz h => ?_
        have hc : c z = 0 := by
          by_contra h'
          exact h (mem_filter.mpr ⟨hz, h'⟩)
        rw [hc, zero_mul]

private theorem merge_radius (S : Finset ℂ) (h : ∀ z ∈ S, z ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ (∀ z ∈ S, ‖z‖ ≤ ρ) ∧
      (S.Nonempty → ∃ z ∈ S, ‖z‖ = ρ) := by
  by_cases hs : S.Nonempty
  · obtain ⟨z, hz, hz'⟩ := S.exists_max_image (fun z => ‖z‖) hs
    exact ⟨‖z‖, norm_pos_iff.mpr (h z hz), hz', fun _ => ⟨z, hz, rfl⟩⟩
  · exact ⟨1, zero_lt_one, fun z hz => (hs ⟨z, hz⟩).elim, fun h' => (hs h').elim⟩

private theorem merge_sum (S : Finset ℂ) (f : ℂ → ℂ) :
    ∑ z ∈ S, f z = ∑ i : Fin S.card, f (S.equivFin.symm i) := by
  exact (sum_coe_sort S f).symm.trans
    (Equiv.sum_comp S.equivFin.symm (fun z : S => f z)).symm

theorem block_exists {k : ℕ} (r : ℕ) (A Z : Fin k → ℂ) :
    ∃ m ≤ k, ∃ d ≤ k, ∃ (ρ : ℝ) (a w : Fin m → ℂ) (b y : Fin d → ℂ),
      Block r A Z ρ a w b y := by
  classical
  obtain ⟨S, c, hcard, hs, he⟩ := merge_support r A Z
  obtain ⟨ρ, hp, hle, hmax⟩ := merge_radius S fun z hz => (hs z hz).2.1
  have hρ : (ρ : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  let U := S.filter (fun z => ‖z‖ = ρ)
  let V := S.filter (fun z => ¬ ‖z‖ = ρ)
  let x : Fin U.card → ℂ := fun i => U.equivFin.symm i
  let y : Fin V.card → ℂ := fun i => V.equivFin.symm i
  have hx (i) : x i ∈ S ∧ ‖x i‖ = ρ := mem_filter.mp (U.equivFin.symm i).property
  have hy (i) : y i ∈ S ∧ ¬ ‖y i‖ = ρ := mem_filter.mp (V.equivFin.symm i).property
  refine ⟨U.card, (card_filter_le _ _).trans hcard, V.card, (card_filter_le _ _).trans hcard,
    ρ, fun i => c (x i), fun i => x i / (ρ : ℂ), fun i => c (y i), y,
    hp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hm
    by_contra hd
    obtain ⟨z, hz, hz'⟩ := hmax ((card_pos.mp (Nat.pos_of_ne_zero hd)).mono (filter_subset _ _))
    exact (card_pos.mpr (show U.Nonempty from ⟨z, mem_filter.mpr ⟨hz, hz'⟩⟩)).ne' hm
  · intro i j hij
    exact U.equivFin.symm.injective (Subtype.ext ((div_left_inj₀ hρ).mp hij))
  · exact fun i j hij => V.equivFin.symm.injective (Subtype.ext hij)
  · intro i
    refine ⟨(hs _ (hx i).1).1, ?_, ?_⟩
    · rw [norm_div, (hx i).2, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp,
        div_self hp.ne']
    · rw [mul_div_cancel₀ _ hρ]
      exact (hs _ (hx i).1).2.2
  · intro i
    exact ⟨lt_of_le_of_ne (hle _ (hy i).1) (hy i).2, (hs _ (hy i).1).2.2⟩
  · intro n _
    rw [he n, ← sum_filter_add_sum_filter_not S (fun z => ‖z‖ = ρ),
      merge_sum U, merge_sum V]
    unfold powerSum
    rw [mul_sum]
    refine congrArg₂ (· + ·) (sum_congr rfl fun i _ => ?_) rfl
    change c (x i) * x i ^ n = (ρ : ℂ) ^ n * (c (x i) * (x i / (ρ : ℂ)) ^ n)
    rw [mul_left_comm, ← mul_pow, mul_div_cancel₀ _ hρ]

end AP
