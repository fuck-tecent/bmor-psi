import Conjectures.Cuts.Refute51eec2649f327c4f80382f95.LucchiniResearchLabelledWreath

-- 来源 https://github.com/porarrirr/lucchini-20-49 ，Apache-2.0，许可随交付附带。
namespace Lucchini.LabelledCayleyReplay

variable {I Q K A : Type*} [Group Q] [Group K]


abbrev Letter (I : Type*) := I × Bool

def signed (g : I → Q) (i : Letter I) : Q :=
  if i.2 then (g i.1)⁻¹ else g i.1

def letter (g : I → Q) (l : I → Q → K) (i : Letter I) : LabelledWreath Q K :=
  signed (fun i => (⟨l i, g i⟩ : LabelledWreath Q K)) i

def eval (g : I → Q) (l : I → Q → K) (w : List (Letter I)) : LabelledWreath Q K :=
  (w.map (letter g l)).prod



def labelsAlong (g : I → Q) (l : I → Q → A) (v : Q) :
    List (Letter I) → List (A × Bool)
  | [] => []
  | i :: w =>
      let v' := v * signed g i
      (l i.1 (if i.2 then v' else v), i.2) :: labelsAlong g l v' w

def productSigned (xs : List (K × Bool)) : K :=
  (xs.map fun (x, neg) => if neg then x⁻¹ else x).prod

theorem letter_right (g : I → Q) (l : I → Q → K) (i : Letter I) :
    (letter g l i).right = signed g i := by
  rcases i with ⟨j, b⟩
  cases b <;> rfl

theorem eval_right (g : I → Q) (l : I → Q → K) (w : List (Letter I)) :
    (eval g l w).right = (w.map (signed g)).prod := by
  change SemidirectProduct.rightHom ((w.map (letter g l)).prod) = _
  rw [map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left (fun i _ => letter_right g l i))



theorem eval_left (g : I → Q) (l : I → Q → K) (v : Q) (w : List (Letter I)) :
    (eval g l w).left v = productSigned (labelsAlong g l v w) := by
  induction w generalizing v with
  | nil => rfl
  | cons i w ih =>
    have hstep : (letter g l i).left v = (if i.2 then
        (l i.1 (v * signed g i))⁻¹ else l i.1 v) := by
      rcases i with ⟨j, b⟩
      cases b
      · rfl
      · exact labelledWreath_inv_left ⟨l j, g j⟩ v
    change ((letter g l i) * eval g l w).left v = _
    rw [labelledWreath_mul_left, letter_right, hstep, ih]
    rcases i with ⟨j,b⟩
    cases b <;> rfl



def labelsAlongKey {E : Type*} (step : E → Letter I → E) (table : I → E → A)
    (key : E) : List (Letter I) → List (A × Bool)
  | [] => []
  | i :: w =>
      let key' := step key i
      (table i.1 (if i.2 then key' else key), i.2) :: labelsAlongKey step table key' w

theorem labelsAlongKey_spec {E : Type*} (g : I → Q)
    (code : Q → E) (step : E → Letter I → E) (table : I → E → A)
    (hstep : ∀ q i, step (code q) i = code (q * signed g i))
    (v : Q) (w : List (Letter I)) :
    labelsAlongKey step table (code v) w =
      labelsAlong g (fun i q => table i (code q)) v w := by
  induction w generalizing v with
  | nil => rfl
  | cons i w ih =>
    simp only [labelsAlong, labelsAlongKey, hstep, ih]
    by_cases h : i.2 = true <;> simp [h]


def endpointKey {E : Type*} (step : E → Letter I → E)
    (key : E) (w : List (Letter I)) : E := w.foldl step key

theorem endpointKey_spec {E : Type*} (g : I → Q)
    (code : Q → E) (step : E → Letter I → E)
    (hstep : ∀ q i, step (code q) i = code (q * signed g i))
    (v : Q) (w : List (Letter I)) :
    endpointKey step (code v) w = code (v * (w.map (signed g)).prod) := by
  induction w generalizing v with
  | nil => simp [endpointKey]
  | cons i w ih =>
    change endpointKey step (step (code v) i) w = _
    rw [hstep, ih, List.map_cons, List.prod_cons, mul_assoc]

theorem labelsAlong_map {B : Type*} (g : I → Q) (l : I → Q → A)
    (f : A → B) (v : Q) (w : List (Letter I)) :
    (labelsAlong g l v w).map (fun (a,s) => (f a,s)) =
      labelsAlong g (fun i q => f (l i q)) v w := by
  induction w generalizing v with
  | nil => rfl
  | cons i w ih => simp only [labelsAlong, List.map_cons, ih]

end Lucchini.LabelledCayleyReplay
