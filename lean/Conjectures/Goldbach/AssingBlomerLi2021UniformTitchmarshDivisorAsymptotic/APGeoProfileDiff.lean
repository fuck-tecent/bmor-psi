import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APGeoProfileDefs

/-! Restriction to coordinate faces and one-step differences. Each difference
uses just one derivative and gains the mesh width, including for complex-valued
coefficients depending on the arithmetic frequency. -/

noncomputable section
open Finset
namespace TDAP.Geo.Grid

def face (s : Finset (Fin 4)) : Set Quad :=
  {x | ∀ i, if i ∈ s then x i ∈ Set.Icc (-10:ℝ) 10 else x i = 0}

theorem convex_face (s : Finset (Fin 4)) : Convex ℝ (face s) := by
  let t : Fin 4 → Set ℝ := fun i => if i ∈ s then Set.Icc (-10:ℝ) 10 else {0}
  have he : face s = Set.pi Set.univ t := by
    ext x
    simp only [face, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
    exact forall_congr' (fun i => by by_cases h : i ∈ s <;> simp [h,t])
  rw [he]
  refine convex_pi (fun i _ => ?_)
  dsimp [t]
  split
  · exact convex_Icc _ _
  · exact convex_singleton _

theorem face_up {s : Finset (Fin 4)} {i : Fin 4} (hi : i ∉ s) {x : Quad}
    (hx : x ∈ face s) {a : ℝ} (ha : a ∈ Set.Icc (-10:ℝ) 10) :
    x + Pi.single i a ∈ face (insert i s) := by
  intro j
  by_cases hj : j = i
  · subst j
    have he : x i = 0 := by simpa [hi] using hx i
    simpa [he] using ha
  · simpa [hj, Pi.single_apply] using hx j

def Smooth (s : Finset (Fin 4)) (f : Quad → ℂ) (M : ℝ) : Prop :=
  ∀ x ∈ face s, ContDiffAt ℝ 4 f x ∧
    ∀ j : ℕ, j ≤ s.card → ‖iteratedFDeriv ℝ j f x‖ ≤ M

variable {s : Finset (Fin 4)} {i : Fin 4} {f : Quad → ℂ} {M a b : ℝ}

theorem Smooth.start (hf : ∀ x ∈ region, ContDiffAt ℝ 4 f x ∧
    ∀ j : ℕ, j ≤ 4 → ‖iteratedFDeriv ℝ j f x‖ ≤ M) : Smooth univ f M := by
  intro x hx
  have hr : x ∈ region := fun i => abs_le.mpr (by simpa [Set.mem_Icc] using hx i)
  simpa using hf x hr

theorem Smooth.value (hf : Smooth s f M) {x : Quad} (hx : x ∈ face s) :
    ‖f x‖ ≤ M := by simpa only [norm_iteratedFDeriv_zero] using (hf x hx).2 0 (Nat.zero_le _)

theorem Smooth.shift (hf : Smooth (insert i s) f M) (hi : i ∉ s)
    (ha : a ∈ Set.Icc (-10:ℝ) 10) : Smooth s (fun x => f (x + Pi.single i a)) M := by
  intro x hx
  obtain ⟨hh,hd⟩ := hf _ (face_up hi hx ha)
  refine ⟨hh.comp x (contDiffAt_id.add contDiffAt_const), fun j hj => ?_⟩
  rw [iteratedFDeriv_comp_add_right]
  exact hd _ (hj.trans (card_le_card (subset_insert i s)))

theorem Smooth.delta (hf : Smooth (insert i s) f M) (hi : i ∉ s)
    (ha : a ∈ Set.Icc (-10:ℝ) 10) (hb : b ∈ Set.Icc (-10:ℝ) 10) (hab : a ≤ b) :
    Smooth s (fun x => f (x + Pi.single i b) - f (x + Pi.single i a)) (M * (b-a)) := by
  intro x hx
  have hf₁ := (hf.shift hi ha x hx).1
  have hf₂ := (hf.shift hi hb x hx).1
  refine ⟨hf₂.sub hf₁, fun j hj => ?_⟩
  have hj' : j+1 ≤ (insert i s).card := by simpa [card_insert_of_notMem hi] using hj
  have hj4 : j < 4 := by
    have hc : (insert i s).card ≤ 4 := by simpa using (card_le_univ (insert i s))
    omega
  have hd : ∀ x ∈ face (insert i s), DifferentiableAt ℝ (iteratedFDeriv ℝ j f) x :=
    fun y hy => (hf y hy).1.differentiableAt_iteratedFDeriv (by exact_mod_cast hj4)
  have he : ∀ x ∈ face (insert i s), ‖fderiv ℝ (iteratedFDeriv ℝ j f) x‖ ≤ M := by
    intro y hy
    rw [norm_fderiv_iteratedFDeriv]
    exact (hf y hy).2 _ hj'
  have h := (convex_face (insert i s)).norm_image_sub_le_of_norm_fderiv_le hd he
    (face_up hi hx ha) (face_up hi hx hb)
  have hjc : (j : WithTop ℕ∞) ≤ 4 := by exact_mod_cast hj4.le
  change ‖iteratedFDeriv ℝ j ((fun z : Quad => f (z + Pi.single i b)) -
      (fun z => f (z + Pi.single i a))) x‖ ≤ _
  rw [iteratedFDeriv_sub_apply (hf₂.of_le hjc) (hf₁.of_le hjc),
    iteratedFDeriv_comp_add_right, iteratedFDeriv_comp_add_right]
  rw [add_sub_add_left_eq_sub, ← Pi.single_sub, Pi.norm_single, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hab)] at h
  exact h

end TDAP.Geo.Grid
end
