import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.OctDefs
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.CutSmallTransferenceBase

namespace GBDiag.Oct
open Finset
open scoped BigOperators

private theorem expect_surjective_hom {U V : Type*} [Fintype U] [AddCommGroup U]
    [Fintype V] [AddCommGroup V] (φ : U →+ V) (hφ : Function.Surjective φ) (F : V → ℝ) :
    (𝔼 u : U, F (φ u)) = 𝔼 v : V, F v := by
  calc (𝔼 u : U, F (φ u))
      = 𝔼 v : V, 𝔼 u : U, F (φ u) := (Fintype.expect_const _).symm
    _ = 𝔼 v : V, 𝔼 u : U, F (φ u + v) := by
        refine expect_congr rfl fun v _ => ?_
        obtain ⟨u₀, rfl⟩ := hφ v
        exact (Fintype.expect_equiv (Equiv.addRight u₀)
          (fun u => F (φ u + φ u₀)) (fun u => F (φ u))
          (fun u => by rw [← map_add]; rfl)).symm
    _ = 𝔼 u : U, 𝔼 v : V, F (φ u + v) := expect_comm ..
    _ = 𝔼 u : U, 𝔼 v : V, F v :=
        expect_congr rfl fun u _ =>
          Fintype.expect_equiv (Equiv.addLeft (φ u))
            (fun v => F (φ u + v)) F (fun _ => rfl)
    _ = 𝔼 v : V, F v := Fintype.expect_const _

private def fin3BoolEquiv : Edge ≃ Bool × Bool × Bool where
  toFun e := (e 0, e 1, e 2)
  invFun q i := match i with | ⟨0, _⟩ => q.1 | ⟨1, _⟩ => q.2.1 | ⟨2, _⟩ => q.2.2
  left_inv e := by funext i; fin_cases i <;> rfl
  right_inv := fun ⟨_, _, _⟩ => rfl

private def cubeHom (G : Type) [AddCommGroup G] :
    (Fin 3 × Bool → G) →+ G × G × G × G where
  toFun Y := (∑ i : Fin 3, Y (i, false),
    Y (0, true) - Y (0, false), Y (1, true) - Y (1, false), Y (2, true) - Y (2, false))
  map_zero' := by simp
  map_add' X Y := by
    refine Prod.ext (by simp [sum_add_distrib])
      (Prod.ext (by simp; abel) (Prod.ext (by simp; abel) (by simp; abel)))

private theorem cubeHom_surjective {G : Type} [AddCommGroup G] :
    Function.Surjective (cubeHom G) := by
  rintro ⟨x, h₁, h₂, h₃⟩
  let base : Fin 3 → G := fun i => match i with | ⟨0, _⟩ => x | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 0
  let h : Fin 3 → G := fun i => match i with | ⟨0, _⟩ => h₁ | ⟨1, _⟩ => h₂ | ⟨2, _⟩ => h₃
  refine ⟨fun p => if p.2 then base p.1 + h p.1 else base p.1, ?_⟩
  simp [cubeHom, Fin.sum_univ_three, base, h]

private theorem edge_sum_eq {G : Type} [AddCommGroup G]
    (Y : Fin 3 × Bool → G) (e : Edge) :
    (∑ i : Fin 3, Y (i, e i)) =
      (cubeHom G Y).1 +
        (if e 0 then (cubeHom G Y).2.1 else 0) +
        (if e 1 then (cubeHom G Y).2.2.1 else 0) +
        (if e 2 then (cubeHom G Y).2.2.2 else 0) := by
  dsimp only [cubeHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  cases e 0 <;> cases e 1 <;> cases e 2 <;> simp <;> abel

private theorem prod_edge_eq {P : ℕ} (f : ZMod P → ℝ)
    (q : ZMod P × ZMod P × ZMod P × ZMod P) :
    (∏ e : Edge, f (q.1 + (if e 0 then q.2.1 else 0) +
      (if e 1 then q.2.2.1 else 0) + (if e 2 then q.2.2.2 else 0))) =
    f q.1 * f (q.1 + q.2.1) * f (q.1 + q.2.2.1) * f (q.1 + q.2.2.2) *
      f (q.1 + q.2.1 + q.2.2.1) * f (q.1 + q.2.1 + q.2.2.2) *
      f (q.1 + q.2.2.1 + q.2.2.2) * f (q.1 + q.2.1 + q.2.2.1 + q.2.2.2) := by
  rw [← Equiv.prod_comp fin3BoolEquiv.symm]
  simp_rw [Fintype.prod_prod_type, Fintype.prod_bool]
  simp only [fin3BoolEquiv, Equiv.coe_fn_symm_mk, ↓reduceIte, Bool.false_eq_true, add_zero]
  ring

theorem cube_eq {P : ℕ} [NeZero P] (f : ZMod P → ℝ) :
    GBDiag.Oct.count (P := P) (fun _ v => f (∑ i, v i)) = MrtTt2018.u3Pow8Real f := by
  let F : ZMod P × ZMod P × ZMod P × ZMod P → ℝ := fun q =>
    ∏ e : Edge, f (q.1 + (if e 0 then q.2.1 else 0) +
      (if e 1 then q.2.2.1 else 0) + (if e 2 then q.2.2.2 else 0))
  have hcount : GBDiag.Oct.count (P := P) (fun _ v => f (∑ i, v i)) =
      𝔼 Y : Fin 3 × Bool → ZMod P, F (cubeHom (ZMod P) Y) := by
    unfold GBDiag.Oct.count
    refine expect_congr rfl fun Y _ => prod_congr rfl fun e _ => ?_
    dsimp only
    rw [edge_sum_eq]
  rw [hcount, expect_surjective_hom (cubeHom (ZMod P)) cubeHom_surjective F]
  simp_rw [F, prod_edge_eq]
  have hcard : (Fintype.card (ZMod P × ZMod P × ZMod P × ZMod P) : ℝ) = (P : ℝ) ^ 4 := by
    simp only [Fintype.card_prod, ZMod.card]
    push_cast
    ring
  rw [Fintype.expect_eq_sum_div_card, hcard, div_eq_inv_mul, ← inv_pow]
  simp only [Fintype.sum_prod_type]
  rfl

end GBDiag.Oct
