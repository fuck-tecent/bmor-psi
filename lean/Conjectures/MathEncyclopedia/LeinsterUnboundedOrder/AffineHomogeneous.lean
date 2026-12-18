import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.AffineCircuit

namespace LeinsterAffine
open BigOperators
open scoped Matrix
variable {σ : Type*} {n : ℕ}

noncomputable def Circuit.homogeneousD (C : Circuit σ n) (q : Fin n) :
    (F₂ × Inputs σ) →ₗ[F₂] Matrix (Fin n) (Fin n) F₂ where
  toFun x := x.1 • (1+LeinsterMatrix.endpointUpdate C.source q) +
    (fun i j => x.1*(C.edge i j).1+(C.edge i j).2 x.2)
  map_add' x y := by
    ext i j
    change (x.1+y.1)*((1:Matrix (Fin n) (Fin n) F₂) i j+(LeinsterMatrix.endpointUpdate (K:=F₂) C.source q) i j)+
      ((x.1+y.1)*(C.edge i j).1+(C.edge i j).2 (x.2+y.2))=
      (x.1*((1:Matrix (Fin n) (Fin n) F₂) i j+(LeinsterMatrix.endpointUpdate (K:=F₂) C.source q) i j)+
        (x.1*(C.edge i j).1+(C.edge i j).2 x.2))+
      (y.1*((1:Matrix (Fin n) (Fin n) F₂) i j+(LeinsterMatrix.endpointUpdate (K:=F₂) C.source q) i j)+
        (y.1*(C.edge i j).1+(C.edge i j).2 y.2))
    rw [map_add]
    ring
  map_smul' c x := by
    ext i j
    change (c*x.1)*((1:Matrix (Fin n) (Fin n) F₂) i j+(LeinsterMatrix.endpointUpdate (K:=F₂) C.source q) i j)+
      ((c*x.1)*(C.edge i j).1+(C.edge i j).2 (c • x.2))=
      c*(x.1*((1:Matrix (Fin n) (Fin n) F₂) i j+(LeinsterMatrix.endpointUpdate (K:=F₂) C.source q) i j)+
        (x.1*(C.edge i j).1+(C.edge i j).2 x.2))
    rw [map_smul]
    change (c*x.1)*((1:Matrix (Fin n) (Fin n) F₂) i j+(LeinsterMatrix.endpointUpdate (K:=F₂) C.source q) i j)+
      ((c*x.1)*(C.edge i j).1+c*((C.edge i j).2 x.2))=_
    ring

theorem Circuit.homogeneousD_one (C : Circuit σ n) (q : Fin n) (z : Inputs σ) :
    C.homogeneousD q (1,z)=1+C.matrix z+LeinsterMatrix.endpointUpdate C.source q := by
  ext i j
  change (1:F₂)*((1:Matrix (Fin n) (Fin n) F₂) i j+LeinsterMatrix.endpointUpdate C.source q i j)+
    (1*(C.edge i j).1+(C.edge i j).2 z)=
    ((1:Matrix (Fin n) (Fin n) F₂) i j+((C.edge i j).1+(C.edge i j).2 z))+
      LeinsterMatrix.endpointUpdate C.source q i j
  ring

theorem Circuit.homogeneousD_right_finrank (C : Circuit σ n) (q : Fin n) (z : Inputs σ) :
    Module.finrank F₂ (LinearMap.ker (Matrix.mulVecLin (C.homogeneousD q (1,z))))=
      (C.value z q).val := by
  rw [C.homogeneousD_one,C.value_eq_pathSum]
  exact LeinsterMatrix.dag_ker_finrank n (C.matrix z) (C.matrix_lower z) C.source q

theorem Circuit.homogeneousD_left_finrank (C : Circuit σ n) (q : Fin n) (z : Inputs σ) :
    Module.finrank F₂ (LinearMap.ker (Matrix.mulVecLin (C.homogeneousD q (1,z))ᵀ))=
      (C.value z q).val := by
  rw [C.homogeneousD_one,C.value_eq_pathSum]
  exact LeinsterMatrix.dag_left_ker_finrank n (C.matrix z) (C.matrix_lower z) C.source q

end LeinsterAffine
