import Mathlib.LinearAlgebra.TensorProduct.Pi

-- Polarization.TensorGrid
section

namespace MerelFD.Polarization

open TensorProduct LinearMap
universe u
variable {K : Type u} [Field K] {ι κ : Type u}
    {A : ι → Type u} {B : κ → Type u}
    [∀ i, AddCommGroup (A i)] [∀ i, Module K (A i)]
    [∀ j, AddCommGroup (B j)] [∀ j, Module K (B j)]

/-- Evaluate a tensor of two indexed families in a pair of charts. -/
noncomputable def cell (z : (∀ i, A i) ⊗[K] (∀ j, B j)) (i : ι) (j : κ) :
    A i ⊗[K] B j := TensorProduct.map (proj i) (proj j) z

theorem cell_tmul (x : ∀ i, A i) (y : ∀ j, B j) (i : ι) (j : κ) :
    cell (x ⊗ₜ[K] y) i j = x i ⊗ₜ[K] y j := rfl

theorem cell_bijective [Finite ι] [Finite κ] :
    Function.Bijective (cell (K := K) (A := A) (B := B)) := by
  classical
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  let e := (piLeft K (∀ j, B j) A).trans
    (LinearEquiv.piCongrRight (fun i => piRight K K (A i) B))
  suffices h : cell = ⇑e by rw [h]; exact e.bijective
  funext z i j
  induction z using TensorProduct.inductionOn with
  | tmul x y => rfl
  | add x y hx hy =>
    rw [map_add, Pi.add_apply, Pi.add_apply, ← hx, ← hy]
    exact map_add _ x y

theorem cell_ext [Finite ι] [Finite κ] {x y : (∀ i, A i) ⊗[K] (∀ j, B j)}
    (h : ∀ i j, cell x i j = cell y i j) : x = y :=
  cell_bijective.1 (funext fun i => funext (h i))


end MerelFD.Polarization

end
