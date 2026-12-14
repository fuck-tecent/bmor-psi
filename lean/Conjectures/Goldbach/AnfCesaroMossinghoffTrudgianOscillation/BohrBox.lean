import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Basic

/-!
A finite Følner argument in an additive commutative group. We take the
images of integer boxes under the sum map on a finite set of generators.
The images can have collisions. Their polynomial upper bound on size
still forces one pair of successive boxes with arbitrarily small growth.
-/
noncomputable section
open Finset Filter
open scoped Topology
namespace CesOsc.Bohr

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private def box (F : Finset G) (n : ℕ) : Finset G :=
  (univ : Finset (F → Fin (n + 1))).image (fun m => ∑ x : F, (m x).val • (x : G))

private theorem box_mono (F : Finset G) (n : ℕ) :
    box F n ⊆ box F (n + 1) := by
  intro y hy
  obtain ⟨m,_,rfl⟩ := mem_image.mp hy
  exact mem_image.mpr ⟨fun x => (m x).castSucc, mem_univ _, rfl⟩

private theorem box_add {F : Finset G} {n : ℕ} {y u : G} (hy : y ∈ box F n) (hu : u ∈ F) :
    y + u ∈ box F (n + 1) := by
  obtain ⟨m,_,rfl⟩ := mem_image.mp hy
  let z : F := ⟨u,hu⟩
  let m' : F → Fin (n + 1 + 1) := fun x =>
    ⟨(m x).val + (if x = z then 1 else 0), by have := (m x).isLt; split <;> omega⟩
  refine mem_image.mpr ⟨m',mem_univ _,?_⟩
  simp [m', add_smul, ite_smul, sum_add_distrib, z]

private theorem card_box (F : Finset G) (n : ℕ) :
    (#(box F n) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ #F := by
  have h : #(box F n) ≤ (n + 1) ^ #F := by
    unfold box
    refine card_image_le.trans ?_
    simp
  exact_mod_cast h

/-- Every element of the smaller set remains in the larger one after
any translation in F. The larger set has size less than r times the smaller. -/
theorem exists_boxes (F : Finset G) {r : ℝ} (hr : 1 < r) :
    ∃ A B : Finset G, A ⊆ B ∧ (∀ y ∈ A, ∀ u ∈ F, y + u ∈ B) ∧
      (#B : ℝ) < (#A : ℝ) * r := by
  have hr₀ : 0 < r := zero_lt_one.trans hr
  by_contra hn
  have grow (n : ℕ) : (#(box F n) : ℝ) * r ≤ (#(box F (n + 1)) : ℝ) := by
    apply le_of_not_gt
    intro h
    exact hn ⟨_,_,box_mono F n,fun _ hy _ hu => box_add hy hu,h⟩
  have lower (n : ℕ) : r ^ n ≤ (#(box F n) : ℝ) := by
    induction n with
    | zero =>
      have h : 1 ≤ #(box F 0) := card_pos.mpr (univ_nonempty.image _)
      rw [pow_zero]
      exact_mod_cast h
    | succ n ih =>
      rw [pow_succ]
      exact (mul_le_mul_of_nonneg_right ih hr₀.le).trans (grow n)
  obtain ⟨n,hn'⟩ := eventually_atTop.mp
    ((tendsto_pow_const_div_const_pow_of_one_lt #F hr).eventually
      (gt_mem_nhds (one_div_pos.mpr hr₀)))
  have hu := hn' (n + 1) (by omega)
  rw [div_lt_div_iff₀ (pow_pos hr₀ _) hr₀, one_mul, pow_succ r] at hu
  exact hu.not_ge (mul_le_mul_of_nonneg_right ((lower n).trans (card_box F n)) hr₀.le)

end CesOsc.Bohr
