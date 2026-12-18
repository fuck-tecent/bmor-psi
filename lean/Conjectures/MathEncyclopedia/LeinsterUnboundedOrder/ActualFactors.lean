import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.CoordinateSwitch
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.GammaInjection

open BigOperators
open scoped Matrix Classical

namespace LeinsterActual

abbrev F := ZMod 2
abbrev Parameter (Z V : Type*) := (Unit ⊕ (Z ⊕ V)) → F
abbrev ZForm (Z : Type*) := (F × (Z → F)) →ₗ[F] F

def point {Z V : Type*} (z : Z → F) (f : V → F) : Parameter Z V
  | Sum.inl _ => 1
  | Sum.inr (Sum.inl i) => z i
  | Sum.inr (Sum.inr i) => f i

def parameterSplit {J : Type*} : (Unit ⊕ J → F) →ₗ[F] (F × (J → F)) where
  toFun y := (y (Sum.inl ()),fun j => y (Sum.inr j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem parameterSplit_injective {J : Type*} : Function.Injective (parameterSplit (J:=J)) := by
  intro x y h
  ext i
  rcases i with i | i
  · cases i
    exact congrArg Prod.fst h
  · exact congrFun (congrArg Prod.snd h) i

def zPart {Z V : Type*} : Parameter Z V →ₗ[F] (F × (Z → F)) where
  toFun y := (y (Sum.inl ()),fun i => y (Sum.inr (Sum.inl i)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem zPart_point {Z V : Type*} (z : Z → F) (f : V → F) :
    zPart (point z f)=(1,z) := rfl

def gammaFactor {Z V : Type*} [Fintype Z] [Fintype V] {k : ℕ}
    (e : (Z ⊕ V) ↪ (Fin k × Fin k)) :
    Parameter Z V →ₗ[F] Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) F :=
  (LeinsterGamma.gammaLinear e).comp parameterSplit

theorem gammaFactor_injective {Z V : Type*} [Fintype Z] [Fintype V] {k : ℕ}
    (hk : 0<k) (e : (Z ⊕ V) ↪ (Fin k × Fin k)) :
    Function.Injective (gammaFactor e) :=
  (LeinsterGamma.gammaLinear_injective hk e).comp parameterSplit_injective

@[simp] theorem gammaFactor_point {Z V : Type*} [Fintype Z] [Fintype V] {k : ℕ}
    (e : (Z ⊕ V) ↪ (Fin k × Fin k)) (z : Z → F) (f : V → F) :
    gammaFactor e (point z f)=LeinsterGamma.gamma e 1 (Sum.elim z f) := by
  change LeinsterGamma.gamma e 1 (fun j => point z f (Sum.inr j)) = _
  congr 1
  funext j
  rcases j with j | j <;> rfl

theorem gammaFactor_point_isUnit {Z V : Type*} [Fintype Z] [Fintype V] {k : ℕ}
    (e : (Z ⊕ V) ↪ (Fin k × Fin k)) (z : Z → F) (f : V → F) :
    IsUnit (gammaFactor e (point z f)) := LeinsterGamma.gamma_isUnit e _

theorem gammaFactor_right_kernel {P Z V : Type*} [Nonempty P]
    [Fintype Z] [Fintype V] {k : ℕ}
    (e : (Z ⊕ V) ↪ (Fin k × Fin k)) (z : Z → F) (f : P → V → F) :
    LeinsterGamma.rightFamily (fun p => gammaFactor e (point z (f p)))=⊥ := by
  classical
  let p : P := Classical.choice inferInstance
  have hk : LinearMap.ker (Matrix.mulVecLin (gammaFactor e (point z (f p))))=⊥ :=
    LinearMap.ker_eq_bot.mpr (Matrix.mulVec_injective_iff_isUnit.mpr
      (gammaFactor_point_isUnit e z (f p)))
  apply bot_unique
  exact (iInf_le _ p).trans hk.le

theorem gammaFactor_left_kernel {P Z V : Type*} [Nonempty P]
    [Fintype Z] [Fintype V] {k : ℕ}
    (e : (Z ⊕ V) ↪ (Fin k × Fin k)) (z : Z → F) (f : P → V → F) :
    LeinsterGamma.rightFamily (fun p => (gammaFactor e (point z (f p)))ᵀ)=⊥ := by
  classical
  let p : P := Classical.choice inferInstance
  have hu : IsUnit (gammaFactor e (point z (f p)))ᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp (gammaFactor_point_isUnit e z (f p))
  have hk : LinearMap.ker (Matrix.mulVecLin (gammaFactor e (point z (f p)))ᵀ)=⊥ :=
    LinearMap.ker_eq_bot.mpr (Matrix.mulVec_injective_iff_isUnit.mpr hu)
  apply bot_unique
  exact (iInf_le _ p).trans hk.le

theorem gammaFactor_right_finrank {P Z V : Type*} [Nonempty P]
    [Fintype Z] [Fintype V] {k : ℕ}
    (e : (Z ⊕ V) ↪ (Fin k × Fin k)) (z : Z → F) (f : P → V → F) :
    Module.finrank F (LeinsterGamma.rightFamily (fun p => gammaFactor e (point z (f p))))=0 := by
  rw [gammaFactor_right_kernel]
  simp

theorem gammaFactor_left_finrank {P Z V : Type*} [Nonempty P]
    [Fintype Z] [Fintype V] {k : ℕ}
    (e : (Z ⊕ V) ↪ (Fin k × Fin k)) (z : Z → F) (f : P → V → F) :
    Module.finrank F (LeinsterGamma.rightFamily (fun p => (gammaFactor e (point z (f p)))ᵀ))=0 := by
  rw [gammaFactor_left_kernel]
  simp

def coordinateCore {Z V : Type*} {t : ℕ}
    (l₁ l₂ : ZForm Z) (α β : Fin t → ZForm Z) (c : Fin t → V) :
    Parameter Z V →ₗ[F]
      Matrix (LeinsterCoordinates.Vertex t) (LeinsterCoordinates.Vertex t) F :=
  LeinsterCoordinates.switchLinear (LinearMap.proj (Sum.inl ()))
    (l₁.comp zPart) (l₂.comp zPart) (fun i => (α i).comp zPart)
    (fun i => (β i).comp zPart) (fun i => LinearMap.proj (Sum.inr (Sum.inr (c i))))

def coordinateFactor {Z V : Type*} [Fintype Z] [Fintype V] {k t : ℕ}
    (e : (Z ⊕ V) ↪ (Fin k × Fin k))
    (l₁ l₂ : ZForm Z) (α β : Fin t → ZForm Z) (c : Fin t → V) :
    Parameter Z V →ₗ[F]
      Matrix (LeinsterCoordinates.Vertex t ⊕ (Fin k ⊕ Fin k))
        (LeinsterCoordinates.Vertex t ⊕ (Fin k ⊕ Fin k)) F :=
  LeinsterGamma.adjoinLinear (coordinateCore l₁ l₂ α β c) (gammaFactor e)

theorem coordinateFactor_injective {Z V : Type*} [Fintype Z] [Fintype V] {k t : ℕ}
    (hk : 0<k) (e : (Z ⊕ V) ↪ (Fin k × Fin k))
    (l₁ l₂ : ZForm Z) (α β : Fin t → ZForm Z) (c : Fin t → V) :
    Function.Injective (coordinateFactor e l₁ l₂ α β c) :=
  LeinsterGamma.adjoinLinear_injective _ _ (gammaFactor_injective hk e)

@[simp] theorem coordinateCore_point {Z V : Type*} {t : ℕ}
    (l₁ l₂ : ZForm Z) (α β : Fin t → ZForm Z) (c : Fin t → V)
    (z : Z → F) (f : V → F) :
    coordinateCore l₁ l₂ α β c (point z f)=
      LeinsterCoordinates.switchMatrix 1 (l₁ (1,z)) (l₂ (1,z))
        (fun i => α i (1,z)) (fun i => β i (1,z)) (fun i => f (c i)) := rfl

def CoordinateConditions {P Z V : Type*} {t : ℕ}
    (l₁ l₂ : ZForm Z) (α β : Fin t → ZForm Z) (c : Fin t → V)
    (z : Z → F) (f : P → V → F) : Prop :=
  l₁ (1,z)*l₂ (1,z)=1 ∧
    ∀ i, α i (1,z)*β i (1,z)=1 → ∀ p, f p (c i)=0

theorem coordinateFactor_right_finrank {P Z V : Type*} [Nonempty P]
    [Fintype Z] [Fintype V] {k t : ℕ}
    (e : (Z ⊕ V) ↪ (Fin k × Fin k))
    (l₁ l₂ : ZForm Z) (α β : Fin t → ZForm Z) (c : Fin t → V)
    (z : Z → F) (f : P → V → F) :
    Module.finrank F (LeinsterGamma.rightFamily
      (fun p => coordinateFactor e l₁ l₂ α β c (point z (f p)))) =
      if CoordinateConditions l₁ l₂ α β c z f then 1 else 0 := by
  classical
  have hg := LeinsterGamma.adjoin_right_finrank
    (fun p => coordinateCore l₁ l₂ α β c (point z (f p)))
    (fun p => gammaFactor e (point z (f p))) (fun p => gammaFactor_point_isUnit e z (f p))
  refine hg.trans ?_
  let D := fun p => LeinsterCoordinates.switchMatrix 1 (l₁ (1,z)) (l₂ (1,z))
    (fun i => α i (1,z)) (fun i => β i (1,z)) (fun i => f p (c i))
  have heq : (fun p => coordinateCore l₁ l₂ α β c (point z (f p)))=D := by
    funext p
    exact coordinateCore_point l₁ l₂ α β c z (f p)
  have hK := congrArg LeinsterGamma.rightFamily heq
  have hd := (congrArg (fun U : Submodule F (LeinsterCoordinates.Vertex t → F) =>
    Module.finrank F U) hK).trans
      (LeinsterCoordinates.common_right_finrank (l₁ (1,z)) (l₂ (1,z))
        (fun i => α i (1,z)) (fun i => β i (1,z)) (fun p i => f p (c i)))
  have hc := LeinsterCoordinates.conditions_iff_coordinate_vanishing
    (l₁ (1,z)) (l₂ (1,z)) (fun i => α i (1,z)) (fun i => β i (1,z))
      (fun p i => f p (c i))
  by_cases h : CoordinateConditions l₁ l₂ α β c z f
  · rw [ite_eq_left h]
    have hh := hc.mpr h
    exact hd.trans (ite_eq_left hh)
  · rw [ite_eq_right h]
    have hh : ¬ LeinsterCoordinates.Conditions (l₁ (1,z)) (l₂ (1,z))
        (fun i => α i (1,z)) (fun i => β i (1,z)) (fun p i => f p (c i)) :=
      fun hh => h (hc.mp hh)
    exact hd.trans (ite_eq_right hh)

theorem coordinateFactor_left_finrank {P Z V : Type*} [Nonempty P]
    [Fintype Z] [Fintype V] {k t : ℕ}
    (e : (Z ⊕ V) ↪ (Fin k × Fin k))
    (l₁ l₂ : ZForm Z) (α β : Fin t → ZForm Z) (c : Fin t → V)
    (z : Z → F) (f : P → V → F) :
    Module.finrank F (LeinsterGamma.rightFamily
      (fun p => (coordinateFactor e l₁ l₂ α β c (point z (f p)))ᵀ)) =
      if CoordinateConditions l₁ l₂ α β c z f then 1 else 0 := by
  classical
  have hg := LeinsterGamma.adjoin_left_finrank
    (fun p => coordinateCore l₁ l₂ α β c (point z (f p)))
    (fun p => gammaFactor e (point z (f p))) (fun p => gammaFactor_point_isUnit e z (f p))
  refine hg.trans ?_
  let D := fun p => (LeinsterCoordinates.switchMatrix 1 (l₁ (1,z)) (l₂ (1,z))
    (fun i => α i (1,z)) (fun i => β i (1,z)) (fun i => f p (c i)))ᵀ
  have heq : (fun p => (coordinateCore l₁ l₂ α β c (point z (f p)))ᵀ)=D := by
    funext p
    exact congrArg Matrix.transpose (coordinateCore_point l₁ l₂ α β c z (f p))
  have hK := congrArg LeinsterGamma.rightFamily heq
  have hd := (congrArg (fun U : Submodule F (LeinsterCoordinates.Vertex t → F) =>
    Module.finrank F U) hK).trans
      (LeinsterCoordinates.common_left_finrank (l₁ (1,z)) (l₂ (1,z))
        (fun i => α i (1,z)) (fun i => β i (1,z)) (fun p i => f p (c i)))
  have hc := LeinsterCoordinates.conditions_iff_coordinate_vanishing
    (l₁ (1,z)) (l₂ (1,z)) (fun i => α i (1,z)) (fun i => β i (1,z))
      (fun p i => f p (c i))
  by_cases h : CoordinateConditions l₁ l₂ α β c z f
  · rw [ite_eq_left h]
    have hh := hc.mpr h
    exact hd.trans (ite_eq_left hh)
  · rw [ite_eq_right h]
    have hh : ¬ LeinsterCoordinates.Conditions (l₁ (1,z)) (l₂ (1,z))
        (fun i => α i (1,z)) (fun i => β i (1,z)) (fun p i => f p (c i)) :=
      fun hh => h (hc.mp hh)
    exact hd.trans (ite_eq_right hh)

def scalarCore {Z V : Type*} (l : ZForm Z) :
    Parameter Z V →ₗ[F] Matrix (Fin 1) (Fin 1) F :=
  (l.comp zPart).smulRight 1

def scalarFactor {Z V : Type*} [Fintype Z] [Fintype V] {k : ℕ}
    (e : (Z ⊕ V) ↪ (Fin k × Fin k)) (l : ZForm Z) :
    Parameter Z V →ₗ[F] Matrix (Fin 1 ⊕ (Fin k ⊕ Fin k)) (Fin 1 ⊕ (Fin k ⊕ Fin k)) F :=
  LeinsterGamma.adjoinLinear (scalarCore l) (gammaFactor e)

theorem scalarFactor_injective {Z V : Type*} [Fintype Z] [Fintype V] {k : ℕ}
    (hk : 0<k) (e : (Z ⊕ V) ↪ (Fin k × Fin k)) (l : ZForm Z) :
    Function.Injective (scalarFactor e l) :=
  LeinsterGamma.adjoinLinear_injective _ _ (gammaFactor_injective hk e)

@[simp] theorem scalarCore_point {Z V : Type*} (l : ZForm Z) (z : Z → F) (f : V → F) :
    scalarCore l (point z f)=l (1,z) • (1 : Matrix (Fin 1) (Fin 1) F) := rfl

private theorem binary_value (a : F) : a=0 ∨ a=1 := by
  have ha := a.val_lt
  have hv : a.val=0 ∨ a.val=1 := by omega
  rcases hv with h | h
  · left; calc
      a = (a.val : F) := a.natCast_zmod_val.symm
      _ = 0 := by rw [h]; norm_num
  · right; calc
      a = (a.val : F) := a.natCast_zmod_val.symm
      _ = 1 := by rw [h]; norm_num

theorem scalarCore_right_finrank {P Z V : Type*} [Nonempty P]
    (l : ZForm Z) (z : Z → F) (f : P → V → F) :
    Module.finrank F (LeinsterGamma.rightFamily (fun p => scalarCore l (point z (f p)))) =
      if l (1,z)=0 then 1 else 0 := by
  classical
  rcases binary_value (l (1,z)) with hl | hl
  · rw [ite_eq_left hl]
    have hk p : LinearMap.ker (Matrix.mulVecLin (scalarCore l (point z (f p))))=⊤ := by
      rw [scalarCore_point,hl,zero_smul]
      simp
    have hK : LeinsterGamma.rightFamily (fun p => scalarCore l (point z (f p)))=⊤ := by
      simp only [LeinsterGamma.rightFamily,hk]
      simp
    exact (congrArg (fun U : Submodule F (Fin 1 → F) => Module.finrank F U) hK).trans (by simp)
  · rw [ite_eq_right (show l (1,z)≠0 by rw [hl]; exact one_ne_zero)]
    have hk p : LinearMap.ker (Matrix.mulVecLin (scalarCore l (point z (f p))))=⊥ := by
      rw [scalarCore_point,hl,one_smul]
      exact LinearMap.ker_eq_bot.mpr (Matrix.mulVec_injective_iff_isUnit.mpr isUnit_one)
    have hK : LeinsterGamma.rightFamily (fun p => scalarCore l (point z (f p)))=⊥ := by
      simp only [LeinsterGamma.rightFamily,hk]
      simp
    exact (congrArg (fun U : Submodule F (Fin 1 → F) => Module.finrank F U) hK).trans (by simp)

theorem scalarCore_left_finrank {P Z V : Type*} [Nonempty P]
    (l : ZForm Z) (z : Z → F) (f : P → V → F) :
    Module.finrank F (LeinsterGamma.rightFamily (fun p => (scalarCore l (point z (f p)))ᵀ)) =
      if l (1,z)=0 then 1 else 0 := by
  have heq : (fun p => (scalarCore l (point z (f p)))ᵀ) =
      (fun p => scalarCore l (point z (f p))) := by
    funext p
    rw [scalarCore_point]
    simp only [Matrix.transpose_smul, Matrix.transpose_one]
  have hK := congrArg LeinsterGamma.rightFamily heq
  exact (congrArg (fun U : Submodule F (Fin 1 → F) => Module.finrank F U) hK).trans
    (scalarCore_right_finrank l z f)

theorem scalarFactor_right_finrank {P Z V : Type*} [Nonempty P]
    [Fintype Z] [Fintype V] {k : ℕ}
    (e : (Z ⊕ V) ↪ (Fin k × Fin k)) (l : ZForm Z) (z : Z → F) (f : P → V → F) :
    Module.finrank F (LeinsterGamma.rightFamily (fun p => scalarFactor e l (point z (f p)))) =
      if l (1,z)=0 then 1 else 0 :=
  (LeinsterGamma.adjoin_right_finrank _ _ (fun p => gammaFactor_point_isUnit e z (f p))).trans
    (scalarCore_right_finrank l z f)

theorem scalarFactor_left_finrank {P Z V : Type*} [Nonempty P]
    [Fintype Z] [Fintype V] {k : ℕ}
    (e : (Z ⊕ V) ↪ (Fin k × Fin k)) (l : ZForm Z) (z : Z → F) (f : P → V → F) :
    Module.finrank F (LeinsterGamma.rightFamily (fun p => (scalarFactor e l (point z (f p)))ᵀ)) =
      if l (1,z)=0 then 1 else 0 :=
  (LeinsterGamma.adjoin_left_finrank _ _ (fun p => gammaFactor_point_isUnit e z (f p))).trans
    (scalarCore_left_finrank l z f)

theorem coordinateFactor_card (t k : ℕ) :
    Fintype.card (LeinsterCoordinates.Vertex t ⊕ (Fin k ⊕ Fin k)) = 5*t+3+2*k := by
  rw [Fintype.card_sum, LeinsterCoordinates.switch_ambient_card]
  simp
  omega

theorem scalarFactor_card (k : ℕ) : Fintype.card (Fin 1 ⊕ (Fin k ⊕ Fin k))=1+2*k := by
  simp
  omega


end LeinsterActual
