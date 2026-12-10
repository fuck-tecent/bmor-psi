import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.AnchoredQuarticTuples
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.SixWordRelations
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.CosetIntertwiners

section

open scoped BigOperators Classical
open Matrix

namespace BlomerPascadiResearch

theorem trace_amplified_power {X : Type*} [Fintype X] [DecidableEq X] (A V : Matrix X X ℂ) (k : ℕ)
    (hn : A*A.conjTranspose=A.conjTranspose*A) :
    (((A*V*A).conjTranspose*(A*V*A))^k).trace =
      (((V.conjTranspose*(A.conjTranspose*A))*(V*(A.conjTranspose*A)))^k).trace := by
  let B := A.conjTranspose
  let Y := V.conjTranspose*(B*A)*V*A
  have he : (A*V*A).conjTranspose*(A*V*A)=B*Y := by
    simp only [B,Y,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  have he' : Y*B=(V.conjTranspose*(B*A))*(V*(B*A)) := by
    calc
      Y*B = (V.conjTranspose*(B*A))*(V*(A*B)) := by simp only [Y,Matrix.mul_assoc]
      _ = _ := by rw [show A*B=B*A from hn]
  rw [he,Matrix.trace_mul_pow_comm,he']

theorem sum_three_pairs_power {I X : Type*} [Fintype X] [DecidableEq X] (s : Finset I)
    (A B : I → Matrix X X ℂ) (w : I → ℂ) :
    (((∑ i ∈ s,w i • A i)*(∑ j ∈ s,w j • B j))^3).trace =
      ∑ r₁ ∈ s,∑ r₂ ∈ s,∑ r₃ ∈ s,∑ r₄ ∈ s,∑ r₅ ∈ s,∑ r₆ ∈ s,
        (w r₆*w r₅*w r₄*w r₃*w r₂*w r₁)*(A r₆*B r₅*A r₄*B r₃*A r₂*B r₁).trace := by
  simp only [pow_succ,pow_zero,one_mul,Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,Matrix.mul_assoc]
  apply Finset.sum_congr rfl; intro r₁ _
  apply Finset.sum_congr rfl; intro r₂ _
  apply Finset.sum_congr rfl; intro r₃ _
  apply Finset.sum_congr rfl; intro r₄ _
  apply Finset.sum_congr rfl; intro r₅ _
  apply Finset.sum_congr rfl; intro r₆ _
  ring

end BlomerPascadiResearch

end

section

open scoped BigOperators Classical MatrixGroups ComplexOrder
open Matrix

namespace BlomerPascadiResearch

noncomputable def boxElement {G : Type*} [Group G] (U : ℤ → G) (H : ℕ) : MonoidAlgebra ℂ G :=
  ∑ i ∈ Finset.range H, MonoidAlgebra.single (U (i:ℤ)) 1

noncomputable def sandwichElement {G : Type*} [Group G] (U : ℤ → G) (V : G) (H : ℕ) : MonoidAlgebra ℂ G :=
  boxElement U H * MonoidAlgebra.single V 1 * boxElement U H

noncomputable def gramElement {G : Type*} [Group G] (U : ℤ → G) (V : G) (H : ℕ) : MonoidAlgebra ℂ G :=
  sandwichElement (fun t => (U t)⁻¹) V⁻¹ H * sandwichElement U V H

variable {G X : Type*} [Group G] [Fintype X] [DecidableEq X]

theorem matrix_box_element (R : G →* Matrix X X ℂ) (U : ℤ → G) (H : ℕ) :
    MonoidAlgebra.lift ℂ _ G R (boxElement U H)=translationMatrixSum (fun t => R (U t)) H := by
  simp only [boxElement,translationMatrixSum,map_sum,MonoidAlgebra.lift_single,one_smul]

theorem matrix_sandwich_element (R : G →* Matrix X X ℂ) (U : ℤ → G) (V : G) (H : ℕ) :
    MonoidAlgebra.lift ℂ _ G R (sandwichElement U V H)=
      translationMatrixSum (fun t => R (U t)) H * R V * translationMatrixSum (fun t => R (U t)) H := by
  simp only [sandwichElement,map_mul,matrix_box_element,MonoidAlgebra.lift_single,one_smul]

theorem matrix_gram_element (R : G →* Matrix X X ℂ) (U : ℤ → G) (V : G) (H : ℕ)
    (hstar : ∀ g, (R g).conjTranspose=R g⁻¹) :
    let A := translationMatrixSum (fun t => R (U t)) H
    MonoidAlgebra.lift ℂ _ G R (gramElement U V H)=(A*R V*A).conjTranspose*(A*R V*A) := by
  simp only [gramElement,map_mul,matrix_sandwich_element,Matrix.conjTranspose_mul,
    translationMatrixSum,Matrix.conjTranspose_sum,hstar,Matrix.mul_assoc]

theorem matrix_gram_positive (R : G →* Matrix X X ℂ) (U : ℤ → G) (V : G) (H : ℕ)
    (hstar : ∀ g, (R g).conjTranspose=R g⁻¹) :
    (MonoidAlgebra.lift ℂ _ G R (gramElement U V H)).PosSemidef := by
  rw [matrix_gram_element R U V H hstar]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem lifted_gram_sum {Q : Type*} [Group Q] [Fintype Q] [DecidableEq Q]
    {W : Type*} [AddCommGroup W] [Module ℂ W] (b : Module.Basis X ℂ W) (σ : Representation ℂ G W) (π : G →* Q)
    (k : MonoidAlgebra ℂ G) :
    MonoidAlgebra.lift ℂ _ G (quotientMatrixAction π (matrixAction b σ)) k =
      ∑ g ∈ k.coeff.support,k.coeff g • quotientBlock (π g) (LinearMap.toMatrix b b (σ g)) := matrix_element_sum _ _

theorem lifted_star {Q : Type*} [Group Q] [Fintype Q] [DecidableEq Q] (π : G →* Q) (R : G →* Matrix X X ℂ)
    (hs : ∀ g, (R g).conjTranspose=R g⁻¹) (g : G) :
    (quotientMatrixAction π R g).conjTranspose=quotientMatrixAction π R g⁻¹ := by
  change (quotientBlock (π g) (R g)).conjTranspose=quotientBlock (π g⁻¹) (R g⁻¹)
  rw [quotient_block_adjoint,map_inv,hs]

end BlomerPascadiResearch

end

section

open scoped BigOperators Classical
open Matrix

namespace BlomerPascadiResearch

def flatCoefficients {G X : Type*} (A : G → Matrix X X ℂ) : Matrix (X × X) G ℂ :=
  fun ij g => A g ij.1 ij.2

theorem flat_compression {G X Y : Type*} [Fintype X] (A : G → Matrix X X ℂ)
    (L : Matrix Y X ℂ) (R : Matrix X Y ℂ) :
    flatCoefficients (fun g => L * (A g * R)) =
      (Matrix.of fun (ij : Y × Y) (xy : X × X) => L ij.1 xy.1 * R xy.2 ij.2) * flatCoefficients A := by
  ext ij g
  simp only [flatCoefficients, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem flat_compression_rank {G X Y : Type*} [Fintype X] [Fintype G] (A : G → Matrix X X ℂ)
    (L : Matrix Y X ℂ) (R : Matrix X Y ℂ) :
    (flatCoefficients (fun g => L * (A g * R))).rank ≤ (flatCoefficients A).rank := by
  rw [flat_compression]
  exact Matrix.rank_mul_le_right ..

theorem product_coefficient_factor {G X Y I : Type*} [Fintype X] [Fintype I] [DecidableEq X]
    (P : G → Matrix X X ℂ) (a : Matrix (Y × Y) I ℂ) (b : Matrix I G ℂ) :
    flatCoefficients (fun g (x y : X × Y) => P g x.1 y.1 * (a*b) (x.2,y.2) g) =
      (Matrix.of fun (xy : (X × Y) × (X × Y)) (k : (X × X) × I) =>
        if k.1 = (xy.1.1,xy.2.1) then a (xy.1.2,xy.2.2) k.2 else 0) *
      (Matrix.of fun (k : (X × X) × I) g => P g k.1.1 k.1.2 * b k.2 g) := by
  ext xy g
  change P g xy.1.1 xy.2.1 * (∑ i, a (xy.1.2,xy.2.2) i * b i g) =
    ∑ k : (X × X) × I, (if k.1 = (xy.1.1,xy.2.1) then a (xy.1.2,xy.2.2) k.2 else 0) * (P g k.1.1 k.1.2 * b k.2 g)
  rw [Finset.mul_sum,Fintype.sum_prod_type,Finset.sum_eq_single (xy.1.1,xy.2.1)]
  · apply Finset.sum_congr rfl
    intro i _
    simp [mul_comm,mul_assoc]
  · intro k _ hk
    simp [hk]
  · simp

theorem product_coefficient_rank {G X Y I : Type*} [Fintype G] [Fintype X] [Fintype I] [DecidableEq X]
    (P : G → Matrix X X ℂ) (a : Matrix (Y × Y) I ℂ) (b : Matrix I G ℂ) :
    (flatCoefficients (fun g (x y : X × Y) => P g x.1 y.1 * (a*b) (x.2,y.2) g)).rank ≤
      (Fintype.card X)^2 * Fintype.card I := by
  rw [product_coefficient_factor]
  refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans ?_)
  simp [Fintype.card_prod,pow_two]

end BlomerPascadiResearch

end
