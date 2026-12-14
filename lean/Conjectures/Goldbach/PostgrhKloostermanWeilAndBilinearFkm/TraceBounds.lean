import Conjectures.Goldbach.PostgrhKloostermanWeilAndBilinearFkm.TraceFoundation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib
import Conjectures.SieveParity.KloostermanGeneralWeilBound

section

open Finset

namespace KloostermanMoment

noncomputable def discriminantChar (p : ℕ) [Fact p.Prime] (y : ZMod p) : ℤ :=
  quadraticChar (ZMod p) (y^2-4)

noncomputable def outerTraceKernel (p : ℕ) [Fact p.Prime] (D x y : ZMod p) : ℤ :=
  quadraticChar (ZMod p) (y^2-4-4*D*x)

private theorem two_ne_neg_two {p : ℕ} [Fact p.Prime] (hp : p≠2) :
    (2 : ZMod p) ≠ -2 := by
  have hnd : ¬ p ∣ 2 := fun h => hp (le_antisymm
    (Nat.le_of_dvd (by decide) h) (Fact.out : p.Prime).two_le)
  have htwo : (2 : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff 2 p).not.mpr hnd
  intro heq
  have hz : (2 : ZMod p)*2=0 := by linear_combination heq
  exact (mul_ne_zero htwo htwo) hz

theorem discriminantChar_sum {p : ℕ} [NeZero p] [Fact p.Prime] (hp : p≠2) :
    (∑ y : ZMod p, discriminantChar p y) = -1 := by
  have h (y : ZMod p) : y^2-4=(y-2)*(y-(-2)) := by ring
  simpa [discriminantChar,h,two_ne_neg_two hp] using (split_quadratic_sum hp (2:ZMod p) (-2))

theorem discriminantChar_sq_sum {p : ℕ} [NeZero p] [Fact p.Prime] (hp : p≠2) :
    (∑ y : ZMod p, (discriminantChar p y)^2) = (p:ℤ)-2 := by
  classical
  have hd := two_ne_neg_two hp
  have he (y : ZMod p) :
      (discriminantChar p y)^2 = 1-(if y=(2:ZMod p) then 1 else 0) -
        (if y=(-2:ZMod p) then 1 else 0) := by
    by_cases h1 : y=2
    · subst y
      norm_num [discriminantChar,hd]
    by_cases h2 : y= -2
    · subst y
      norm_num [discriminantChar,Ne.symm hd]
    have hz : y^2-4≠0 := by
      rw [show y^2-4=(y-2)*(y-(-2)) by ring]
      exact mul_ne_zero (sub_ne_zero.mpr h1) (sub_ne_zero.mpr h2)
    rw [ite_eq_right h1,ite_eq_right h2,sub_zero,sub_zero,discriminantChar,← map_pow,
      quadraticChar_sq_one' hz]
  simp_rw [he]
  simp [sum_sub_distrib,ZMod.card]
  ring

private def differenceFactors {F : Type*} [Field F] (h2 : (2:F)≠0) : F × F ≃ F × F where
  toFun z := (z.1-z.2,z.1+z.2)
  invFun w := ((w.1+w.2)/2,(w.2-w.1)/2)
  left_inv z := by ext <;> dsimp <;> field_simp <;> ring
  right_inv w := by ext <;> dsimp <;> field_simp <;> ring

/-- A complete quadratic character sum, including a nonsquare offset. -/
theorem trace_quadratic_square_difference_sum {p : ℕ} [NeZero p] [Fact p.Prime] (hp : p≠2)
    (d : ZMod p) :
    (∑ y : ZMod p, quadraticChar (ZMod p) (y^2-d)) = (if d=0 then (p:ℤ) else 0)-1 := by
  classical
  have hchar : ringChar (ZMod p) ≠ 2 := by simpa only [ZMod.ringChar_zmod_n] using hp
  have roots (y : ZMod p) : (∑ z : ZMod p, if z^2=y^2-d then (1:ℤ) else 0) =
      1 + quadraticChar (ZMod p) (y^2-d) := by
    rw [← Finset.sum_filter]
    rw [add_comm (1:ℤ)]
    simpa [Set.toFinset_ofPred] using quadraticChar_card_sqrts hchar (y^2-d)
  have changePair :
      (∑ yz : ZMod p × ZMod p, if yz.2^2=yz.1^2-d then (1:ℤ) else 0) =
        ∑ uv : ZMod p × ZMod p, if uv.1*uv.2=d then (1:ℤ) else 0 := by
    refine Fintype.sum_equiv (differenceFactors (Ring.two_ne_zero hchar)) _ _ ?_
    intro yz
    have he : yz.2^2=yz.1^2-d ↔ (yz.1-yz.2)*(yz.1+yz.2)=d := by
      constructor <;> intro h <;> linear_combination -h
    exact if_congr he rfl rfl
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at changePair
  simp_rw [roots] at changePair
  have row (u : ZMod p) :
      (∑ v : ZMod p, if u*v=d then (1:ℤ) else 0) =
        1 + (if u=0 then (if d=0 then (p:ℤ) else 0)-1 else 0) := by
    by_cases hu : u=0
    · subst u
      by_cases hd : d=0 <;> simp [hd,Ne.symm,ZMod.card]
    · have eqv (v : ZMod p) : u*v=d ↔ v=d/u := by
        rw [eq_div_iff hu,mul_comm]
      simp_rw [eqv]
      simp [hu]
  simp_rw [row] at changePair
  simp only [sum_add_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one,
    sum_ite_eq',mem_univ,ite_true] at changePair
  linarith

end KloostermanMoment

end

section

namespace KloostermanProof

open Finset

variable {F : Type*} [Field F] [DecidableEq F]

/-- The affine chart of the projective action of a two-by-two matrix. -/
def projectiveMatrixAction (M : Matrix (Fin 2) (Fin 2) F) : Option F → Option F :=
  KloostermanMoment.projectiveMobius (M 0 0) (M 0 1) (M 1 0) (M 1 1)

private def projectiveChart (u v : F) : Option F :=
  if v = 0 then none else some (u / v)

private theorem projectiveMatrixAction_chart (M : Matrix (Fin 2) (Fin 2) F)
    (u v : F) (hn : u ≠ 0 ∨ v ≠ 0) :
    projectiveMatrixAction M (projectiveChart u v) =
      projectiveChart (M 0 0 * u + M 0 1 * v) (M 1 0 * u + M 1 1 * v) := by
  by_cases hv : v = 0
  · subst v
    have hu : u ≠ 0 := hn.resolve_right (not_not_intro rfl)
    simp [projectiveChart, projectiveMatrixAction, KloostermanMoment.projectiveMobius,
      mul_eq_zero, hu, mul_div_mul_right _ _ hu]
  · have hn' : M 0 0 * (u / v) + M 0 1 = (M 0 0 * u + M 0 1 * v) / v := by
      field_simp [hv]
    have hd' : M 1 0 * (u / v) + M 1 1 = (M 1 0 * u + M 1 1 * v) / v := by
      field_simp [hv]
    simp [projectiveChart, hv, projectiveMatrixAction, KloostermanMoment.projectiveMobius,
      hn', hd', div_div_div_cancel_right₀ hv]

theorem projectiveMatrixAction_mul (A B : Matrix (Fin 2) (Fin 2) F)
    (hB : B.det = 1) (z : Option F) :
    projectiveMatrixAction (A * B) z = projectiveMatrixAction A (projectiveMatrixAction B z) := by
  have hrep : ∃ u v : F, (u ≠ 0 ∨ v ≠ 0) ∧ z = projectiveChart u v := by
    cases z with
    | none => exact ⟨1, 0, Or.inl one_ne_zero, by simp [projectiveChart]⟩
    | some x => exact ⟨x, 1, Or.inr one_ne_zero, by simp [projectiveChart]⟩
  obtain ⟨u, v, hn, rfl⟩ := hrep
  have hdet : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using hB
  have hBn : B 0 0 * u + B 0 1 * v ≠ 0 ∨ B 1 0 * u + B 1 1 * v ≠ 0 := by
    by_contra! h
    have hu : u = 0 := by linear_combination B 1 1 * h.1 - B 0 1 * h.2 - u * hdet
    have hv : v = 0 := by linear_combination B 0 0 * h.2 - B 1 0 * h.1 - v * hdet
    exact hn.elim (fun hne => hne hu) (fun hne => hne hv)
  rw [projectiveMatrixAction_chart (A * B) u v hn,
    projectiveMatrixAction_chart B u v hn, projectiveMatrixAction_chart A _ _ hBn]
  congr 1 <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The continuant matrix acts by reciprocal after translation. -/
def projectiveContinuant (t : F) : Option F → Option F :=
  projectiveMatrixAction !![0, -1; 1, t]

def projectiveContinuantPerm (t : F) : Equiv.Perm (Option F) :=
  KloostermanMoment.projectiveReciprocal * KloostermanMoment.frequencyShift t

theorem projectiveContinuantPerm_apply (t : F) (z : Option F) :
    projectiveContinuantPerm t z = projectiveContinuant t z := by
  change KloostermanMoment.projectiveReciprocal (KloostermanMoment.frequencyShift t z) =
    projectiveContinuant t z
  cases z with
  | none =>
    change KloostermanMoment.projectiveReciprocal none = projectiveContinuant t none
    simp [KloostermanMoment.projectiveReciprocal, projectiveContinuant, projectiveMatrixAction,
      KloostermanMoment.projectiveMobius]
  | some z =>
    change KloostermanMoment.projectiveReciprocal (some (z + t)) =
      projectiveContinuant t (some z)
    by_cases hz : z + t = 0 <;>
      simp [KloostermanMoment.projectiveReciprocal, projectiveContinuant, projectiveMatrixAction,
        KloostermanMoment.projectiveMobius, hz, div_eq_mul_inv]

def fourStepProjectiveAction (a b c d : F) (z : Option F) : Option F :=
  projectiveContinuant a (projectiveContinuant b (projectiveContinuant c (projectiveContinuant d z)))

theorem fourStepProjectiveAction_eq_matrix (a b c d : F) (z : Option F) :
    fourStepProjectiveAction a b c d z = projectiveMatrixAction (fourStepMatrix (a, b, c, d)) z := by
  have hstep (t : F) : (!![0, -1; 1, t] : Matrix (Fin 2) (Fin 2) F).det = 1 := by
    simp [Matrix.det_fin_two]
  unfold fourStepProjectiveAction projectiveContinuant fourStepMatrix
  simp only [projectiveMatrixAction_mul _ _ (hstep _)]

def fourStepProjectivePerm (a b c d : F) : Equiv.Perm (Option F) :=
  projectiveContinuantPerm a * projectiveContinuantPerm b * projectiveContinuantPerm c *
    projectiveContinuantPerm d

theorem fourStepProjectivePerm_apply (a b c d : F) (z : Option F) :
    fourStepProjectivePerm a b c d z = fourStepProjectiveAction a b c d z := by
  change projectiveContinuantPerm a (projectiveContinuantPerm b
    (projectiveContinuantPerm c (projectiveContinuantPerm d z))) = _
  simp only [projectiveContinuantPerm_apply, fourStepProjectiveAction]

omit [DecidableEq F] in
theorem fourStepMatrix_trace (a b c d : F) :
    Matrix.trace (fourStepMatrix (a, b, c, d)) =
      (threeStepCoords (a, b, c)).1 * d + (threeStepCoords (a, b, c)).2 := by
  have ht := traceProjection_mul_continuant
    (!![0, -1; 1, a] * !![0, -1; 1, b] * !![0, -1; 1, c]) d
  rw [threeStepCoords_eq_matrix] at ht
  simpa only [fourStepMatrix, add_comm, mul_comm] using ht

omit [DecidableEq F] in
theorem matrix_scalar_iff (M : Matrix (Fin 2) (Fin 2) F) :
    M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 0 0 = M 1 1 ↔
      M = M 0 0 • (1 : Matrix (Fin 2) (Fin 2) F) := by
  constructor
  · rintro ⟨hb, hc, hd⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hb, hc, ← hd]
  · intro h
    have hb := congrArg (fun M' => M' 0 1) h
    have hc := congrArg (fun M' => M' 1 0) h
    have hd := congrArg (fun M' => M' 1 1) h
    exact ⟨by simpa using hb, by simpa using hc, by simpa using hd.symm⟩

/-- The fixed-point count minus one, with the scalar contribution recorded separately. -/
theorem fourStepProjectiveAction_fixed_trace {p : ℕ} [NeZero p] [Fact p.Prime] (hp : p ≠ 2)
    (a b c d : ZMod p) :
    ((Finset.univ.filter (fun z => fourStepProjectiveAction a b c d z = z)).card : ℤ) - 1 =
      KloostermanMoment.discriminantChar p
        ((threeStepCoords (a, b, c)).1 * d + (threeStepCoords (a, b, c)).2) +
      if fourStepMatrix (a, b, c, d) =
          fourStepMatrix (a, b, c, d) 0 0 • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) then
        (p : ℤ) else 0 := by
  let M := fourStepMatrix (a, b, c, d)
  have hd : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using fourStepMatrix_det (a, b, c, d)
  have ht : M 0 0 + M 1 1 = (threeStepCoords (a, b, c)).1 * d + (threeStepCoords (a, b, c)).2 := by
    simpa only [Matrix.trace_fin_two] using fourStepMatrix_trace a b c d
  have h := KloostermanMoment.projective_fixed_trace_zmod hp (M 0 0) (M 0 1) (M 1 0) (M 1 1) hd
  simpa only [KloostermanMoment.projectiveFixedPoints, KloostermanMoment.discriminantChar,
    fourStepProjectiveAction_eq_matrix, projectiveMatrixAction, ht, matrix_scalar_iff M] using h

theorem fourStepProjectivePerm_fixed_trace {p : ℕ} [NeZero p] [Fact p.Prime] (hp : p ≠ 2)
    (a b c d : ZMod p) :
    ((Finset.univ.filter (fun z => fourStepProjectivePerm a b c d z = z)).card : ℤ) - 1 =
      KloostermanMoment.discriminantChar p
        ((threeStepCoords (a, b, c)).1 * d + (threeStepCoords (a, b, c)).2) +
      if fourStepMatrix (a, b, c, d) =
          fourStepMatrix (a, b, c, d) 0 0 • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) then
        (p : ℤ) else 0 := by
  simpa only [fourStepProjectivePerm_apply] using fourStepProjectiveAction_fixed_trace hp a b c d

end KloostermanProof

end

section

open scoped Pointwise

namespace KloostermanMoment

variable {F : Type*} [AddGroup F] [DecidableEq F]

/-- The number of ordered pairs in the window whose difference is `t`. -/
def fibreWeight (X : Finset F) (t : F) : ℕ :=
  ((X ×ˢ X).filter fun p => p.1 - p.2 = t).card

theorem fibreWeight_le_card (X : Finset F) (t : F) : fibreWeight X t ≤ X.card := by
  unfold fibreWeight
  apply Finset.card_le_card_of_injOn Prod.snd
  · intro p hp
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
  · intro p hp q hq hsnd
    have hdiff := (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm
    rw [← hsnd] at hdiff
    exact Prod.ext (sub_left_inj.mp hdiff) hsnd

theorem fibreWeight_pos_iff (X : Finset F) (t : F) : 0 < fibreWeight X t ↔ t ∈ X - X := by
  constructor
  · intro h
    obtain ⟨⟨x, y⟩, hp⟩ := Finset.card_pos.mp h
    obtain ⟨hxy, hdiff⟩ := Finset.mem_filter.mp hp
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
    exact Finset.mem_sub.mpr ⟨x, hx, y, hy, hdiff⟩
  · intro h
    obtain ⟨x, hx, y, hy, hdiff⟩ := Finset.mem_sub.mp h
    exact Finset.card_pos.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hdiff⟩⟩

theorem fibreWeight_eq_zero_iff (X : Finset F) (t : F) : fibreWeight X t = 0 ↔ t ∉ X - X := by
  simp only [← fibreWeight_pos_iff, Nat.not_lt, Nat.le_zero]

theorem sum_difference_pairs {R : Type*} [Semiring R] (X : Finset F) (f : F → R) :
    ∑ p ∈ X ×ˢ X, f (p.1 - p.2) = ∑ t ∈ X - X, (fibreWeight X t : R) * f t := by
  have hmap : ∀ p ∈ X ×ˢ X, p.1 - p.2 ∈ X - X := by
    intro p hp
    exact Finset.sub_mem_sub (Finset.mem_product.mp hp).1 (Finset.mem_product.mp hp).2
  rw [← Finset.sum_fiberwise_of_maps_to' hmap f]
  simp only [Finset.sum_const, fibreWeight, nsmul_eq_mul]

omit [DecidableEq F] in
private theorem sum_regroup_difference_pairs {R : Type*} [AddCommMonoid R]
    (X Y : Finset F) (f : F → F → F → F → R) :
    ∑ p₁ ∈ X ×ˢ Y, ∑ p₂ ∈ X ×ˢ Y, ∑ p₃ ∈ X ×ˢ Y, ∑ p₄ ∈ X ×ˢ Y,
      f (p₁.2 - p₂.2) (p₃.1 - p₂.1) (p₃.2 - p₄.2) (p₁.1 - p₄.1) =
    ∑ p ∈ Y ×ˢ Y, ∑ q ∈ X ×ˢ X, ∑ r ∈ Y ×ˢ Y, ∑ s ∈ X ×ˢ X,
      f (p.1 - p.2) (q.1 - q.2) (r.1 - r.2) (s.1 - s.2) := by
  let regroup : ((F × F) × (F × F) × (F × F) × (F × F)) ≃
      ((F × F) × (F × F) × (F × F) × (F × F)) :=
    { toFun := fun ((u₁, v₁), (u₂, v₂), (u₃, v₃), (u₄, v₄)) =>
        ((v₁, v₂), (u₃, u₂), (v₃, v₄), (u₁, u₄))
      invFun := fun ((v₁, v₂), (u₃, u₂), (v₃, v₄), (u₁, u₄)) =>
        ((u₁, v₁), (u₂, v₂), (u₃, v₃), (u₄, v₄))
      left_inv := by rintro ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩; rfl
      right_inv := by rintro ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩; rfl }
  simp only [← Finset.sum_product']
  refine Finset.sum_equiv regroup ?_ ?_
  · rintro ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩
    dsimp only [regroup, Equiv.coe_fn_mk]
    simp only [Finset.mem_product]
    tauto
  · rintro ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ _
    rfl

/-- Collapse the four independent pairs to their differences with multiplicities. -/
theorem sum_four_differences {R : Type*} [Semiring R]
    (X Y : Finset F) (f : F → F → F → F → R) :
    ∑ p₁ ∈ X ×ˢ Y, ∑ p₂ ∈ X ×ˢ Y, ∑ p₃ ∈ X ×ˢ Y, ∑ p₄ ∈ X ×ˢ Y,
      f (p₁.2 - p₂.2) (p₃.1 - p₂.1) (p₃.2 - p₄.2) (p₁.1 - p₄.1) =
    ∑ a ∈ Y - Y, ∑ b ∈ X - X, ∑ c ∈ Y - Y, ∑ d ∈ X - X,
      (fibreWeight Y a : R) * fibreWeight X b * fibreWeight Y c * fibreWeight X d * f a b c d := by
  rw [sum_regroup_difference_pairs X Y f]
  conv_lhs =>
    enter [2, p, 2, q, 2, r]
    exact sum_difference_pairs X (f (p.1 - p.2) (q.1 - q.2) (r.1 - r.2))
  conv_lhs =>
    enter [2, p, 2, q]
    exact sum_difference_pairs Y
      (fun c => ∑ d ∈ X - X, (fibreWeight X d : R) * f (p.1 - p.2) (q.1 - q.2) c d)
  conv_lhs =>
    enter [2, p]
    exact sum_difference_pairs X
      (fun b => ∑ c ∈ Y - Y, (fibreWeight Y c : R) *
        ∑ d ∈ X - X, (fibreWeight X d : R) * f (p.1 - p.2) b c d)
  conv_lhs =>
    exact sum_difference_pairs Y
      (fun a => ∑ b ∈ X - X, (fibreWeight X b : R) *
        ∑ c ∈ Y - Y, (fibreWeight Y c : R) *
          ∑ d ∈ X - X, (fibreWeight X d : R) * f a b c d)
  simp only [Finset.mul_sum, mul_assoc]

end KloostermanMoment

end

section

open Finset
open Matrix hiding mul_inv_rev
open scoped Matrix Pointwise

namespace KloostermanMoment

private theorem frequencyShift_add {F : Type*} [AddCommGroup F] (u v : F) :
    frequencyShift (u+v) = frequencyShift u * frequencyShift v := by
  apply Equiv.ext
  intro z
  cases z with
  | none => rfl
  | some x =>
    change some (x+(u+v)) = some ((x+v)+u)
    congr 1
    abel

private theorem frequencyShift_neg {F : Type*} [AddCommGroup F] (u : F) :
    frequencyShift (-u) = (frequencyShift u)⁻¹ := by
  apply eq_inv_iff_mul_eq_one.mpr
  rw [←frequencyShift_add,neg_add_cancel]
  apply Equiv.ext
  intro z
  cases z with
  | none => rfl
  | some x => change some (x+0) = some x; rw [add_zero]

private theorem frequencyShift_sub_l {F : Type*} [AddCommGroup F] (u v : F) :
    frequencyShift (u-v) = frequencyShift u * (frequencyShift v)⁻¹ := by
  rw [sub_eq_add_neg,frequencyShift_add,frequencyShift_neg]

private theorem frequencyShift_sub_r {F : Type*} [AddCommGroup F] (u v : F) :
    frequencyShift (u-v) = (frequencyShift v)⁻¹ * frequencyShift u := by
  rw [sub_eq_add_neg,add_comm,frequencyShift_add,frequencyShift_neg]

private theorem reciprocal_inv {F : Type*} [Field F] [DecidableEq F] :
    (projectiveReciprocal : Equiv.Perm (Option F))⁻¹ = projectiveReciprocal := by
  apply Equiv.ext
  intro z
  rfl

theorem smoothing_fourth_conjugate {F : Type*} [Field F] [DecidableEq F]
    (i j k l : F × F) :
    let G := fun (q : F × F) => frequencyShift q.1 * projectiveReciprocal * frequencyShift q.2
    G i * (G j)⁻¹ * G k * (G l)⁻¹ =
      frequencyShift i.1 *
        KloostermanProof.fourStepProjectivePerm (i.2-j.2) (k.1-j.1) (k.2-l.2) (i.1-l.1) *
      (frequencyShift i.1)⁻¹ := by
  dsimp only
  rw [KloostermanProof.fourStepProjectivePerm]
  simp only [KloostermanProof.projectiveContinuantPerm,frequencyShift_sub_l i.2 j.2,
    frequencyShift_sub_r k.1 j.1,frequencyShift_sub_l k.2 l.2,frequencyShift_sub_r i.1 l.1,
    mul_inv_rev,reciprocal_inv]
  group

theorem centered_fix_card_conjugate {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (h g : Equiv.Perm Ω) :
    (((univ.filter fun z => (h*g*h⁻¹) z=z).card:ℂ)-1) =
      (((univ.filter fun z => g z=z).card:ℂ)-1) := by
  rw [←centeredPerm_trace,←centeredPerm_trace]
  have eqv := Matrix.trace_mul_comm (centeredPerm (h*g)) (centeredPerm h⁻¹)
  simpa only [centeredPerm_mul,inv_mul_cancel_left] using eqv

variable {p : ℕ} [NeZero p] [Fact p.Prime]

/-- The trace in the Fourier-packet bound is exactly a difference-weighted
four-step fixed-point count. -/
theorem trace_four_smoothing_translations (U V : Finset (ZMod p)) :
    let G := fun (q : ZMod p × ZMod p) =>
      frequencyShift q.1 * projectiveReciprocal * frequencyShift q.2
    let A := weightedCenteredPerm (U×ˢV) G (fun _ => 1)
    Matrix.trace ((A*Aᴴ)^2) =
      ∑ a ∈ V-V, ∑ b ∈ U-U, ∑ c ∈ V-V, ∑ d ∈ U-U,
      (fibreWeight V a:ℂ)*fibreWeight U b*fibreWeight V c*fibreWeight U d*
        (((univ.filter fun z => KloostermanProof.fourStepProjectivePerm a b c d z=z).card:ℂ)-1) := by
  dsimp only
  rw [trace_weightedCenteredPerm_fourth]
  simp only [Complex.ofReal_one,one_mul]
  let f (a b c d : ZMod p) : ℂ :=
    ((univ.filter fun z => KloostermanProof.fourStepProjectivePerm a b c d z=z).card:ℂ)-1
  calc
    _ = ∑ i ∈ U×ˢV, ∑ j ∈ U×ˢV, ∑ k ∈ U×ˢV, ∑ l ∈ U×ˢV,
        f (i.2-j.2) (k.1-j.1) (k.2-l.2) (i.1-l.1) := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
        sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
      rw [smoothing_fourth_conjugate i j k l]
      exact centered_fix_card_conjugate _ _
    _ = _ := sum_four_differences U V f

end KloostermanMoment

end

section

open Finset

namespace KloostermanMoment

/-- Real-weight fourth-moment estimate for a nonnegative counting multiplicity. -/
theorem fiber_weighted_fourth_holder {ι : Type*} (I : Finset ι) (n f : ι → ℝ)
    (hn : ∀ i ∈ I, 0 ≤ n i) :
    (∑ i ∈ I, n i * |f i|)^4 ≤ (∑ i ∈ I, n i)^2 *
      (∑ i ∈ I, (n i)^2) * ∑ i ∈ I, (f i)^4 := by
  have sq1 := sum_mul_sq_le_sq_mul_sq I
    (fun i => Real.sqrt (n i)) (fun i => Real.sqrt (n i) * |f i|)
  have hprod (i : ι) (hi : i∈I) :
      Real.sqrt (n i) * (Real.sqrt (n i) * |f i|) = n i * |f i| := by
    rw [← mul_assoc,Real.mul_self_sqrt (hn i hi)]
  have hs1 (i : ι) (hi : i∈I) : (Real.sqrt (n i))^2 = n i := Real.sq_sqrt (hn i hi)
  have hs2 (i : ι) (hi : i∈I) : (Real.sqrt (n i) * |f i|)^2 = n i * (f i)^2 := by
    rw [mul_pow,hs1 i hi,sq_abs]
  rw [sum_congr rfl hprod,sum_congr rfl hs1,sum_congr rfl hs2] at sq1
  have sq2 := sum_mul_sq_le_sq_mul_sq I n (fun i => (f i)^2)
  have fourth (i:ι) : ((f i)^2)^2 = (f i)^4 := by ring
  simp_rw [fourth] at sq2
  calc
    _ = ((∑ i ∈ I, n i*|f i|)^2)^2 := by ring
    _ ≤ ((∑ i ∈ I, n i)*(∑ i ∈ I,n i*(f i)^2))^2 :=
      pow_le_pow_left₀ (sq_nonneg _) sq1 2
    _ = (∑ i ∈ I,n i)^2 * (∑ i ∈ I,n i*(f i)^2)^2 := mul_pow _ _ _
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left sq2 (sq_nonneg _)

/-- Absolute weights on a fiber can be dominated by its cardinality before Hölder. -/
theorem weighted_projection_fourth {W Z : Type*} [Fintype Z] [DecidableEq Z]
    (words : Finset W) (P : W → Z) (reg : Finset Z)
    (b : W → ℝ) (f : Z → ℝ) (hb : ∀ w ∈ words, |b w| ≤ 1) :
    |∑ w ∈ words.filter (fun w => P w ∈ reg), b w * f (P w)|^4 ≤
    (∑ z ∈ reg, (((words.filter (fun w => P w=z)).card : ℕ) : ℝ))^2 *
    (∑ z ∈ reg, (((words.filter (fun w => P w=z)).card : ℝ))^2) *
    ∑ z ∈ reg, (f z)^4 := by
  classical
  let E := words.filter (fun w => P w∈reg)
  let n (z : Z) : ℝ := (words.filter (fun w => P w=z)).card
  have hmap (w : W) (hw : w∈E) : P w ∈ reg := (mem_filter.mp hw).2
  have hfiber (z : Z) (hz : z∈reg) :
      E.filter (fun w => P w=z) = words.filter (fun w => P w=z) := by
    ext w
    simp only [E,mem_filter]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · exact fun h => ⟨⟨h.1,h.2.symm ▸ hz⟩,h.2⟩
  have hgroup : (∑ w ∈ E, |f (P w)|) = ∑ z ∈ reg, n z * |f z| := by
    rw [← sum_fiberwise_of_maps_to' hmap (fun z => |f z|)]
    refine sum_congr rfl fun z hz => ?_
    rw [sum_const,hfiber z hz,nsmul_eq_mul]
  have absle : |∑ w ∈ E, b w*f (P w)| ≤ ∑ z ∈ reg, n z*|f z| := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← hgroup]
    exact sum_le_sum (fun w hw => by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (hb w (mem_filter.mp hw).1) (abs_nonneg _)).trans_eq (one_mul _))
  exact (pow_le_pow_left₀ (abs_nonneg _) absle 4).trans
    (fiber_weighted_fourth_holder reg n f (fun _ _ => Nat.cast_nonneg _))

end KloostermanMoment

end

section

namespace KloostermanProof

open Polynomial Finset

/-- The quartic Stepanov estimate with the translation and small fields included. -/
theorem quarticCharacterSumBound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (f : F[X]) (hq : Odd (Fintype.card F)) (hf : f.natDegree = 4)
    (hns : ¬ IsSquare (f.map (algebraMap F (AlgebraicClosure F)))) :
    |∑ x : F, (quadraticChar F (f.eval x) : ℝ)| ≤
      32 * Real.sqrt (Fintype.card F : ℝ) := by
  have hroot : 1 ≤ Real.sqrt (Fintype.card F : ℝ) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos)
  by_cases hlarge : 24 < Fintype.card F
  · have hdegCard : (f.natDegree : Cardinal) < Cardinal.mk F := by
      rw [Cardinal.mk_fintype, Nat.cast_lt, hf]
      omega
    have hfne : f ≠ 0 := by rintro rfl; simp at hf
    obtain ⟨a, ha⟩ := f.exists_eval_ne_zero_of_natDegree_lt_card hfne hdegCard
    let g := f.comp (X + C a)
    have hg0 : g.eval 0 ≠ 0 := by simpa [g, eval_comp] using ha
    have hgdeg : g.natDegree = 4 := by simp only [g, natDegree_comp, natDegree_X_add_C, mul_one, hf]
    have hgns : ¬ IsSquare (g.map (algebraMap F (AlgebraicClosure F))) := by
      rintro ⟨r, hr⟩
      let φ := algebraMap F (AlgebraicClosure F)
      have hr' : (f.map φ).comp (X + C (φ a)) = r * r := by
        simpa [g, φ, Polynomial.map_comp] using hr
      apply hns
      let back : (AlgebraicClosure F)[X] := X - C (φ a)
      have hback : (X + C (φ a)).comp back = X := by
        simp only [back, add_comp, X_comp, C_comp, sub_add_cancel]
      refine ⟨r.comp back, ?_⟩
      simpa only [comp_assoc, hback, comp_X, mul_comp] using
        congrArg (fun p : (AlgebraicClosure F)[X] => p.comp back) hr'
    have hbound :=
      Conjectures.SieveParity.KloostermanGeneralWeilBound_aux.stepanov_quadraticChar_sum_bound_of_eval_zero_ne
        g hq hg0 hgns (by rw [hgdeg]; decide) (by rw [hgdeg]; omega)
    have hsum :
        (∑ x : F, (quadraticChar F (g.eval x) : ℝ)) =
        ∑ x : F, (quadraticChar F (f.eval x) : ℝ) := by
      exact Fintype.sum_equiv (Equiv.addRight a) _ _ (fun x => by simp [g, eval_comp])
    rw [hsum, hgdeg] at hbound
    have hceil : (⌈Real.sqrt (Fintype.card F : ℝ)⌉₊ : ℝ) <
        Real.sqrt (Fintype.card F : ℝ) + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
    dsimp only [Conjectures.SieveParity.KloostermanGeneralWeilBound_aux.stepanovEll] at hbound
    norm_num at hbound
    change |∑ x : F, (quadraticChar F (f.eval x) : ℝ)| <
      16 * (⌈Real.sqrt (Fintype.card F : ℝ)⌉₊ : ℝ) at hbound
    linarith
  · have hcard : (Fintype.card F : ℝ) ≤ 24 := by exact_mod_cast (Nat.le_of_not_gt hlarge)
    calc
      _ ≤ ∑ x : F, |(quadraticChar F (f.eval x) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x : F, (1 : ℝ) := by
        refine Finset.sum_le_sum fun x _ => ?_
        by_cases h : f.eval x = 0
        · simp [h]
        · rcases quadraticChar_dichotomy h with hχ | hχ <;> norm_num [hχ]
      _ = Fintype.card F := by simp
      _ ≤ _ := by linarith

private theorem notSquare_mul_equal_degree {F : Type*} [Field F]
    {f g : F[X]} (hf : f.Monic) (hg : g.Monic) (hsf : Squarefree f) (hsg : Squarefree g)
    (hdeg : f.natDegree = g.natDegree) (hne : f ≠ g) : ¬ IsSquare (f * g) := by
  rintro ⟨r, hr⟩
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact mul_ne_zero hf.ne_zero hg.ne_zero (by simpa using hr)
  have hrdeg := congrArg natDegree hr
  rw [natDegree_mul hf.ne_zero hg.ne_zero, natDegree_mul hr0 hr0] at hrdeg
  have hfd : f ∣ r ^ 2 := by rw [sq, ← hr]; exact ⟨g, rfl⟩
  have hgd : g ∣ r ^ 2 := by rw [sq, ← hr]; exact ⟨f, mul_comm _ _⟩
  have hfr : Associated f r := associated_of_dvd_of_natDegree_le
    ((hsf.dvd_pow_iff_dvd (by decide)).mp hfd) hr0 (by omega)
  have hgr : Associated g r := associated_of_dvd_of_natDegree_le
    ((hsg.dvd_pow_iff_dvd (by decide)).mp hgd) hr0 (by omega)
  exact hne (eq_of_monic_of_associated hf hg (hfr.trans hgr.symm))

/-- Two distinct monic separable quadratics have a geometrically nonsquare product. -/
theorem monicQuadraticProductNotSquare {F : Type*} [Field F] {f g : F[X]}
    (hf : f.Monic) (hg : g.Monic) (hsf : f.Separable) (hsg : g.Separable)
    (hdeg : f.natDegree = g.natDegree) (hne : f ≠ g) :
    ¬ IsSquare ((f * g).map (algebraMap F (AlgebraicClosure F))) := by
  let φ := algebraMap F (AlgebraicClosure F)
  change ¬ IsSquare ((f * g).map φ)
  rw [Polynomial.map_mul]
  refine notSquare_mul_equal_degree (hf.map φ) (hg.map φ)
    (hsf.map (f := φ)).squarefree (hsg.map (f := φ)).squarefree ?_ ?_
  · simpa only [natDegree_map_eq_of_injective φ.injective] using hdeg
  · intro he
    exact hne (Polynomial.map_injective φ φ.injective he)

/-- The product may have common roots, and the quadratics need not split over the finite field. -/
theorem monicSeparableQuadraticCorrelationBound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (f g : F[X]) (hq : Odd (Fintype.card F)) (hf : f.Monic) (hg : g.Monic)
    (hsf : f.Separable) (hsg : g.Separable) (hdf : f.natDegree = 2) (hdg : g.natDegree = 2)
    (hne : f ≠ g) :
    |∑ x : F, (quadraticChar F (f.eval x * g.eval x) : ℝ)| ≤
      32 * Real.sqrt (Fintype.card F : ℝ) := by
  have hdegree : (f * g).natDegree = 4 := by
    rw [natDegree_mul hf.ne_zero hg.ne_zero, hdf, hdg]
  simpa only [eval_mul] using quarticCharacterSumBound (f * g) hq hdegree
    (monicQuadraticProductNotSquare hf hg hsf hsg (hdf.trans hdg.symm) hne)


private noncomputable def quadraticShiftPoly {F : Type*} [Field F] (c d : F) : F[X] :=
  (X - C c) ^ 2 - C d

private theorem quadraticShiftPoly_monic {F : Type*} [Field F] (c d : F) :
    (quadraticShiftPoly c d).Monic := by
  simpa only [quadraticShiftPoly, sub_comp, pow_comp, X_comp, C_comp] using
    (monic_X_pow_sub_C d (show (2 : ℕ) ≠ 0 by decide)).comp_X_sub_C c

private theorem quadraticShiftPoly_degree {F : Type*} [Field F] (c d : F) :
    (quadraticShiftPoly c d).natDegree = 2 := by
  simp [quadraticShiftPoly, natDegree_sub_C, natDegree_pow]

private theorem quadraticShiftPoly_map {F K : Type*} [Field F] [Field K]
    (φ : F →+* K) (c d : F) :
    (quadraticShiftPoly c d).map φ = quadraticShiftPoly (φ c) (φ d) := by
  simp [quadraticShiftPoly]

private theorem quadraticShiftPoly_separable {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (c d : F) (hd : d ≠ 0) :
    (quadraticShiftPoly c d).Separable := by
  let φ := algebraMap F (AlgebraicClosure F)
  apply (separable_map φ).mp
  rw [quadraticShiftPoly_map]
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (φ d) (show 0 < (2 : ℕ) by decide)
  have hr0 : r ≠ 0 := by
    rintro rfl
    apply hd
    apply φ.injective
    simpa using hr.symm
  have h2' : (2 : AlgebraicClosure F) ≠ 0 := by
    intro he
    apply h2
    apply φ.injective
    simpa only [map_ofNat, map_zero] using he
  have hne : φ c + r ≠ φ c - r := by
    intro he
    have hz : (2 : AlgebraicClosure F) * r = 0 := by linear_combination he
    exact mul_ne_zero h2' hr0 hz
  have hfactor : quadraticShiftPoly (φ c) (φ d) =
      (X - C (φ c + r)) * (X - C (φ c - r)) := by
    rw [quadraticShiftPoly, ← hr, map_pow, map_add, map_sub]
    ring
  rw [hfactor]
  exact separable_X_sub_C.mul separable_X_sub_C
    (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hne).isUnit)

private theorem quadraticShiftPoly_params_eq {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {c d e f : F} (h : quadraticShiftPoly c d = quadraticShiftPoly e f) : c = e ∧ d = f := by
  have h0 : (0 - c) ^ 2 - d = (0 - e) ^ 2 - f := by
    simpa only [quadraticShiftPoly, eval_sub, eval_pow, eval_X, eval_C] using
      congrArg (eval (0 : F)) h
  have h1 : (1 - c) ^ 2 - d = (1 - e) ^ 2 - f := by
    simpa only [quadraticShiftPoly, eval_sub, eval_pow, eval_X, eval_C] using
      congrArg (eval (1 : F)) h
  have hce : c = e := by
    have hz : 2 * (c - e) = 0 := by linear_combination h0 - h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left h2)
  subst e
  exact ⟨rfl, by linear_combination -h0⟩

/-- Distinct unordered pairs of nonzero entries give a quartic character correlation bound. -/
theorem discriminantQuarticCorrelationBound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (s u v w : F) (hq : Odd (Fintype.card F)) (h2 : (2 : F) ≠ 0)
    (hs : s ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hne : ¬ ((s = v ∧ u = w) ∨ (s = w ∧ u = v))) :
    |∑ x : F, (quadraticChar F
      (((x - (s + u)) ^ 2 - 4 * s * u) * ((x - (v + w)) ^ 2 - 4 * v * w)) : ℝ)| ≤
      32 * Real.sqrt (Fintype.card F : ℝ) := by
  have hfour : (4 : F) ≠ 0 := by
    have h := mul_ne_zero h2 h2
    norm_num at h ⊢
    exact h
  let P := quadraticShiftPoly (s + u) (4 * (s * u))
  let Q := quadraticShiftPoly (v + w) (4 * (v * w))
  have hPQ : P ≠ Q := by
    intro he
    obtain ⟨hcenter, hdelta⟩ := quadraticShiftPoly_params_eq h2 he
    have hprod : s * u = v * w := mul_left_cancel₀ hfour hdelta
    have hh : (s - v) * (s - w) = 0 := by linear_combination s * hcenter - hprod
    rcases (mul_eq_zero.mp hh).imp sub_eq_zero.mp sub_eq_zero.mp with h | h
    · exact hne (Or.inl ⟨h, by linear_combination hcenter - h⟩)
    · exact hne (Or.inr ⟨h, by linear_combination hcenter - h⟩)
  have hP := quadraticShiftPoly_separable h2 (s + u) _ (mul_ne_zero hfour (mul_ne_zero hs hu))
  have hQ := quadraticShiftPoly_separable h2 (v + w) _ (mul_ne_zero hfour (mul_ne_zero hv hw))
  simpa only [P, Q, quadraticShiftPoly, eval_sub, eval_pow, eval_X, eval_C, mul_assoc] using
    monicSeparableQuadraticCorrelationBound P Q hq
      (quadraticShiftPoly_monic _ _) (quadraticShiftPoly_monic _ _) hP hQ
      (quadraticShiftPoly_degree _ _) (quadraticShiftPoly_degree _ _) hPQ


/-- The discriminant correlation specialization at odd prime modulus. -/
theorem discriminantQuarticCorrelationBoundZMod {q : ℕ} [NeZero q] [Fact (Nat.Prime q)]
    (hq : q ≠ 2) (s u v w : ZMod q) (hs : s ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hne : ¬ ((s = v ∧ u = w) ∨ (s = w ∧ u = v))) :
    |∑ x : ZMod q, (quadraticChar (ZMod q)
      (((x - (s + u)) ^ 2 - 4 * s * u) * ((x - (v + w)) ^ 2 - 4 * v * w)) : ℝ)| ≤
      32 * Real.sqrt (q : ℝ) := by
  have hp : q.Prime := Fact.out
  have hodd : Odd (Fintype.card (ZMod q)) := by simpa only [ZMod.card] using hp.odd_of_ne_two hq
  have htwo : (2 : ZMod q) ≠ 0 := by
    change ((2 : ℕ) : ZMod q) ≠ 0
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (lt_of_le_of_ne hp.two_le hq.symm)
  simpa only [ZMod.card] using discriminantQuarticCorrelationBound s u v w hodd htwo hs hu hv hw hne

end KloostermanProof

end

section

open Finset Polynomial KloostermanProof

namespace KloostermanMoment

variable {p : ℕ} [Fact (Nat.Prime p)]

noncomputable def affineFourRootCharacter (a b c d v : ZMod p) : ℤ :=
  quadraticChar (ZMod p) ((v+a)*(v+b)*(v+c)*(v+d))

private theorem affineFourth_four_ne_zero (hp : p ≠ 2) : (4 : ZMod p) ≠ 0 := by
  have htwo : (2 : ZMod p) ≠ 0 :=
    Ring.two_ne_zero (by simpa only [ZMod.ringChar_zmod_n] using hp)
  rw [show (4 : ZMod p) = 2*2 by ring]
  exact mul_ne_zero htwo htwo

private theorem affineDiscriminant_factor (x y h : ZMod p) (hx : x≠0) :
    discriminantChar p (x*h+y) =
      quadraticChar (ZMod p) ((y-2)/x+h) * quadraticChar (ZMod p) ((y+2)/x+h) := by
  have hl : x*((y-2)/x+h) = x*h+y-2 := by
    rw [mul_add,mul_comm x ((y-2)/x),div_mul_cancel₀ _ hx]
    ring
  have hr : x*((y+2)/x+h) = x*h+y+2 := by
    rw [mul_add,mul_comm x ((y+2)/x),div_mul_cancel₀ _ hx]
    ring
  unfold discriminantChar
  rw [← map_mul]
  have hf : (x*h+y)^2-4 = x^2*(((y-2)/x+h)*((y+2)/x+h)) := by
    calc
      _ = (x*h+y-2)*(x*h+y+2) := by ring
      _ = _ := by rw [← hl,← hr]; ring
  rw [hf,map_mul,quadraticChar_sq_one' hx,one_mul]

/-- The change of variables determines the complete nonzero-x fourfold correlation. -/
theorem affineDiscriminant_four_sum_exact (hp : p ≠ 2) (a b c d : ZMod p) :
    (∑ x ∈ (univ.erase 0 : Finset (ZMod p)), ∑ y : ZMod p,
      discriminantChar p (x*a+y) * discriminantChar p (x*b+y) *
        discriminantChar p (x*c+y) * discriminantChar p (x*d+y)) =
      (∑ v : ZMod p, affineFourRootCharacter a b c d v)^2 -
        ∑ v : ZMod p, (affineFourRootCharacter a b c d v)^2 := by
  classical
  let A := (univ.erase 0 : Finset (ZMod p)) ×ˢ (univ : Finset (ZMod p))
  let B := (univ : Finset (ZMod p × ZMod p)).filter (fun q => q.1≠q.2)
  let F (q : ZMod p × ZMod p) : ZMod p × ZMod p := ((q.2-2)/q.1,(q.2+2)/q.1)
  let G (q : ZMod p × ZMod p) : ZMod p × ZMod p :=
    (4/(q.2-q.1),2+(4/(q.2-q.1))*q.1)
  let C (v : ZMod p) := affineFourRootCharacter a b c d v
  have h4 := affineFourth_four_ne_zero hp
  have hdiff (q : ZMod p × ZMod p) : (F q).2-(F q).1 = 4/q.1 := by
    dsimp only [F]
    rw [← sub_div]
    congr 1
    ring
  have hleft (q : ZMod p × ZMod p) (hx : q.1≠0) : G (F q)=q := by
    have hX : 4/((F q).2-(F q).1)=q.1 := by
      rw [hdiff]
      apply (div_eq_iff (div_ne_zero h4 hx)).mpr
      rw [mul_comm q.1, div_mul_cancel₀ _ hx]
    apply Prod.ext
    · exact hX
    · change 2+(4/((F q).2-(F q).1))*((q.2-2)/q.1)=q.2
      rw [hX, mul_comm q.1,div_mul_cancel₀ _ hx]
      ring
  have hright (q : ZMod p × ZMod p) (hvw : q.1≠q.2) : (G q).1≠0 ∧ F (G q)=q := by
    let x := (G q).1
    let y := (G q).2
    have hx : x≠0 := div_ne_zero h4 (sub_ne_zero.mpr hvw.symm)
    have hprod : x*(q.2-q.1)=4 := div_mul_cancel₀ _ (sub_ne_zero.mpr hvw.symm)
    refine ⟨hx, Prod.ext ?_ ?_⟩
    · change (y-2)/x=q.1
      apply (div_eq_iff hx).mpr
      dsimp only [y,G]
      change 2+x*q.1-2=q.1*x
      ring
    · change (y+2)/x=q.2
      apply (div_eq_iff hx).mpr
      change 2+x*q.1+2=q.2*x
      linear_combination -hprod
  have hchange :
      (∑ q ∈ A, discriminantChar p (q.1*a+q.2) * discriminantChar p (q.1*b+q.2) *
        discriminantChar p (q.1*c+q.2) * discriminantChar p (q.1*d+q.2)) =
        ∑ q ∈ B, C q.1*C q.2 := by
    refine sum_bij (fun q _ => F q) ?_ ?_ ?_ ?_
    · intro q hq
      have hx := (mem_erase.mp (mem_product.mp hq).1).1
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      exact (sub_ne_zero.mp (by rw [hdiff]; exact div_ne_zero h4 hx)).symm
    · intro q hq r hr h
      have hq0 := (mem_erase.mp (mem_product.mp hq).1).1
      have hr0 := (mem_erase.mp (mem_product.mp hr).1).1
      exact (hleft q hq0).symm.trans ((congrArg G h).trans (hleft r hr0))
    · intro q hq
      obtain ⟨hx,heq⟩ := hright q (mem_filter.mp hq).2
      exact ⟨G q,mem_product.mpr ⟨mem_erase.mpr ⟨hx,mem_univ _⟩,mem_univ _⟩,heq⟩
    · intro q hq
      have hx := (mem_erase.mp (mem_product.mp hq).1).1
      simp only [affineDiscriminant_factor q.1 q.2 _ hx,F,C,affineFourRootCharacter,map_mul]
      ring
  have hsingle (v : ZMod p) :
      (∑ w : ZMod p, if v≠w then C v*C w else 0) =
        C v*(∑ w : ZMod p, C w) - (C v)^2 := by
    have he : (univ : Finset (ZMod p)).filter (fun w => v≠w) = univ.erase v := by
      ext w
      simp [ne_comm]
    rw [← sum_filter,he]
    have h := sum_erase_add (univ : Finset (ZMod p)) (fun w => C v*C w) (mem_univ v)
    have hh : (∑ w : ZMod p, C v*C w) = C v*(∑ w : ZMod p,C w) := (Finset.mul_sum ..).symm
    rw [hh] at h
    simpa only [pow_two] using eq_sub_of_add_eq h
  calc
    _ = ∑ q ∈ A, discriminantChar p (q.1*a+q.2) * discriminantChar p (q.1*b+q.2) *
        discriminantChar p (q.1*c+q.2) * discriminantChar p (q.1*d+q.2) :=
      (Finset.sum_product ..).symm
    _ = ∑ q ∈ B, C q.1*C q.2 := hchange
    _ = ∑ v : ZMod p, ∑ w : ZMod p, if v≠w then C v*C w else 0 := by
      unfold B
      rw [sum_filter]
      exact Fintype.sum_prod_type _
    _ = _ := by
      simp_rw [hsingle]
      rw [sum_sub_distrib,← sum_mul,pow_two]

def affineFourPaired {F : Type*} (a b c d : F) : Prop :=
  (a=b ∧ c=d) ∨ (a=c ∧ b=d) ∨ (a=d ∧ b=c)

instance {F : Type*} [DecidableEq F] (a b c d : F) : Decidable (affineFourPaired a b c d) := by
  unfold affineFourPaired
  infer_instance

private theorem affineFour_simple_of_not_paired {F : Type*} {a b c d : F}
    (h : ¬ affineFourPaired a b c d) :
    (a≠b ∧ a≠c ∧ a≠d) ∨ (b≠a ∧ b≠c ∧ b≠d) ∨
      (c≠a ∧ c≠b ∧ c≠d) ∨ (d≠a ∧ d≠b ∧ d≠c) := by
  unfold affineFourPaired at h
  by_contra! hn
  grind

private theorem affineFour_notSquare_of_simple_root {F : Type*} [Field F] (u : F)
    (g : F[X]) (hg : g.eval u ≠ 0) :
    ¬ IsSquare ((X-C u)*g) := by
  rintro ⟨s, hs⟩
  have hzero : s.eval u * s.eval u=0 := by
    have h := congrArg (fun f : F[X] => f.eval u) hs
    simpa only [eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul] using h.symm
  have hs0 : s.IsRoot u := by
    change s.eval u=0
    exact (mul_eq_zero.mp hzero).elim id id
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr hs0
  have hquot : g=(X-C u)*(q*q) := by
    apply mul_left_cancel₀ (X_sub_C_ne_zero u)
    rw [hq] at hs
    linear_combination hs
  exact hg (by
    have h := congrArg (fun f : F[X] => f.eval u) hquot
    simpa only [eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul] using h)

private theorem affineFour_simple_bound (hp : p ≠ 2) (a b c d : ZMod p)
    (hab : a≠b) (hac : a≠c) (had : a≠d) :
    |∑ v : ZMod p, (affineFourRootCharacter a b c d v : ℝ)| ≤ 32 * Real.sqrt (p : ℝ) := by
  let φ := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  let g : (ZMod p)[X] := (X+C b)*((X+C c)*(X+C d))
  let f : (ZMod p)[X] := (X+C a)*g
  have hn (u : ZMod p) (hu : a≠u) : -φ a+φ u ≠ 0 := by
    rw [neg_add_eq_sub]
    exact sub_ne_zero.mpr (φ.injective.ne hu.symm)
  have hg0 : (g.map φ).eval (-φ a) ≠0 := by
    simp only [g,Polynomial.map_mul,Polynomial.map_add,map_X,map_C,eval_mul,eval_add,eval_X,eval_C]
    exact mul_ne_zero (hn b hab) (mul_ne_zero (hn c hac) (hn d had))
  have hns : ¬ IsSquare (f.map φ) := by
    simpa only [f,Polynomial.map_mul,Polynomial.map_add,map_X,map_C,map_neg,sub_neg_eq_add]
      using affineFour_notSquare_of_simple_root (-φ a) (g.map φ) hg0
  have hcd := (monic_X_add_C c).mul (monic_X_add_C d)
  have hbcd := (monic_X_add_C b).mul hcd
  have hdeg : f.natDegree=4 := by
    dsimp only [f,g]
    rw [(monic_X_add_C a).natDegree_mul hbcd, (monic_X_add_C b).natDegree_mul hcd,
      (monic_X_add_C c).natDegree_mul (monic_X_add_C d)]
    simp
  have hodd : Odd (Fintype.card (ZMod p)) := by
    simpa only [ZMod.card] using (Fact.out : Nat.Prime p).odd_of_ne_two hp
  simpa only [f,g,affineFourRootCharacter,eval_mul,eval_add,eval_X,eval_C,mul_assoc,ZMod.card]
    using quarticCharacterSumBound f hodd hdeg hns

theorem affineFourRootCharacter_sum_abs_le (hp : p ≠ 2) (a b c d : ZMod p)
    (h : ¬ affineFourPaired a b c d) :
    |∑ v : ZMod p, (affineFourRootCharacter a b c d v : ℝ)| ≤ 32 * Real.sqrt (p : ℝ) := by
  have hperm (a' b' c' d' : ZMod p)
      (hprod : ∀ v : ZMod p, (v+a)*(v+b)*(v+c)*(v+d)=(v+a')*(v+b')*(v+c')*(v+d'))
      (h₁ : a'≠b') (h₂ : a'≠c') (h₃ : a'≠d') :
      |∑ v : ZMod p, (affineFourRootCharacter a b c d v : ℝ)| ≤ 32 * Real.sqrt (p : ℝ) := by
    have hchar (v : ZMod p) :
        affineFourRootCharacter a b c d v = affineFourRootCharacter a' b' c' d' v := by
      unfold affineFourRootCharacter
      rw [hprod v]
    simpa only [← hchar] using affineFour_simple_bound hp a' b' c' d' h₁ h₂ h₃
  rcases affineFour_simple_of_not_paired h with h₁ | h₂ | h₃ | h₄
  · exact affineFour_simple_bound hp a b c d h₁.1 h₁.2.1 h₁.2.2
  · exact hperm b a c d (by intro v; ring) h₂.1 h₂.2.1 h₂.2.2
  · exact hperm c a b d (by intro v; ring) h₃.1 h₃.2.1 h₃.2.2
  · exact hperm d a b c (by intro v; ring) h₄.1 h₄.2.1 h₄.2.2

private theorem affineChar_abs_le_one (z : ZMod p) :
    |(quadraticChar (ZMod p) z : ℝ)| ≤ 1 := by
  by_cases hz : z=0
  · simp [hz]
  · rcases quadraticChar_dichotomy hz with h | h <;> norm_num [h]

private theorem abs_mul_four_le_one (a b c d : ℝ)
    (ha : |a|≤1) (hb : |b|≤1) (hc : |c|≤1) (hd : |d|≤1) :
    |a*b*c*d| ≤ 1 := by
  simp only [abs_mul]
  calc
    _ ≤ (1:ℝ)*1*1*1 := by gcongr
    _ = _ := by norm_num

noncomputable def affineDiscriminantFourProduct (a b c d x y : ZMod p) : ℝ :=
  (discriminantChar p (x*a+y) : ℝ) * (discriminantChar p (x*b+y) : ℝ) *
    (discriminantChar p (x*c+y) : ℝ) * (discriminantChar p (x*d+y) : ℝ)

noncomputable def affineDiscriminantFourCorrelation (a b c d : ZMod p) : ℝ :=
  ∑ x : ZMod p, ∑ y : ZMod p, affineDiscriminantFourProduct a b c d x y

private theorem affineDiscriminantFourProduct_abs_le (a b c d x y : ZMod p) :
    |affineDiscriminantFourProduct a b c d x y| ≤ 1 :=
  abs_mul_four_le_one _ _ _ _ (affineChar_abs_le_one _) (affineChar_abs_le_one _)
    (affineChar_abs_le_one _) (affineChar_abs_le_one _)

private theorem affineDiscriminantFour_row_abs_le (a b c d x : ZMod p) :
    |∑ y : ZMod p, affineDiscriminantFourProduct a b c d x y| ≤ p := by
  calc
    _ ≤ ∑ y : ZMod p, |affineDiscriminantFourProduct a b c d x y| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _y : ZMod p, (1 : ℝ) := sum_le_sum fun y _ =>
      affineDiscriminantFourProduct_abs_le a b c d x y
    _ = _ := by simp [ZMod.card]

private theorem affineDiscriminantFour_trivial (a b c d : ZMod p) :
    |affineDiscriminantFourCorrelation a b c d| ≤ (p:ℝ)^2 := by
  unfold affineDiscriminantFourCorrelation
  calc
    _ ≤ ∑ x : ZMod p, |∑ y : ZMod p, affineDiscriminantFourProduct a b c d x y| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x : ZMod p, (p : ℝ) := sum_le_sum fun x _ =>
      affineDiscriminantFour_row_abs_le a b c d x
    _ = _ := by simp [ZMod.card,pow_two]

theorem affineDiscriminantFour_off_pair (hp : p ≠ 2) (a b c d : ZMod p)
    (h : ¬ affineFourPaired a b c d) :
    |affineDiscriminantFourCorrelation a b c d| ≤ 1026*(p:ℝ) := by
  let V := affineDiscriminantFourProduct a b c d
  let C (v : ZMod p) : ℝ := affineFourRootCharacter a b c d v
  let S : ℝ := ∑ v : ZMod p, C v
  let Q : ℝ := ∑ v : ZMod p, (C v)^2
  have hs : |S|≤32*Real.sqrt (p:ℝ) := affineFourRootCharacter_sum_abs_le hp a b c d h
  have hs2 : S^2 ≤ 1024*(p:ℝ) := by
    calc
      _ = |S|^2 := (sq_abs _).symm
      _ ≤ (32*Real.sqrt (p:ℝ))^2 := pow_le_pow_left₀ (abs_nonneg _) hs 2
      _ = _ := by rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg p)]; norm_num
  have hq : Q ≤ (p:ℝ) := by
    calc
      _ ≤ ∑ _v : ZMod p, (1:ℝ) := by
        refine sum_le_sum fun v _ => ?_
        rw [← sq_abs]
        simpa only [one_pow] using
          pow_le_pow_left₀ (abs_nonneg (C v)) (affineChar_abs_le_one _) 2
      _ = _ := by simp [ZMod.card]
  have hq0 : 0≤Q := sum_nonneg fun _ _ => sq_nonneg _
  have hnonzero : (∑ x ∈ (univ.erase 0 : Finset (ZMod p)), ∑ y : ZMod p, V x y) = S^2-Q := by
    dsimp only [V,affineDiscriminantFourProduct,S,Q,C]
    exact_mod_cast affineDiscriminant_four_sum_exact hp a b c d
  have hnonzero_abs :
      |∑ x ∈ (univ.erase 0 : Finset (ZMod p)), ∑ y : ZMod p, V x y| ≤ 1025*(p:ℝ) := by
    rw [hnonzero]
    calc
      _ ≤ |S^2|+|Q| := abs_sub _ _
      _ = S^2+Q := by rw [abs_of_nonneg (sq_nonneg S),abs_of_nonneg hq0]
      _ ≤ _ := by linarith
  change |∑ x : ZMod p, ∑ y : ZMod p, V x y| ≤ _
  rw [← sum_erase_add (univ : Finset (ZMod p)) (fun x => ∑ y : ZMod p, V x y) (mem_univ 0)]
  exact (abs_add_le _ _).trans
    (by linarith [hnonzero_abs,affineDiscriminantFour_row_abs_le a b c d 0])

omit [Fact (Nat.Prime p)] in
private theorem affineFourPaired_card_le (H : Finset (ZMod p)) :
    (((H ×ˢ H) ×ˢ (H ×ˢ H)).filter (fun q : (ZMod p × ZMod p) × (ZMod p × ZMod p) =>
      affineFourPaired q.1.1 q.1.2 q.2.1 q.2.2)).card ≤
      3*H.card^2 := by
  let B := H ×ˢ H
  let f1 (q : ZMod p × ZMod p) := ((q.1,q.1),(q.2,q.2))
  let f2 (q : ZMod p × ZMod p) := (q,q)
  let f3 (q : ZMod p × ZMod p) := (q,(q.2,q.1))
  have hsub : ((B ×ˢ B).filter (fun q : (ZMod p × ZMod p) × (ZMod p × ZMod p) =>
      affineFourPaired q.1.1 q.1.2 q.2.1 q.2.2)) ⊆
      (B.image f1) ∪ ((B.image f2) ∪ (B.image f3)) := by
    rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ hq
    obtain ⟨hbox,hpair⟩ := mem_filter.mp hq
    obtain ⟨hab,hcd⟩ := mem_product.mp hbox
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨hc,hd⟩ := mem_product.mp hcd
    change affineFourPaired a b c d at hpair
    rcases hpair with ⟨hab',hcd'⟩ | ⟨hac',hbd'⟩ | ⟨had',hbc'⟩
    · subst b
      subst d
      exact mem_union.mpr (Or.inl (mem_image.mpr ⟨(a,c),mem_product.mpr ⟨ha,hc⟩,rfl⟩))
    · subst c
      subst d
      exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inl (mem_image.mpr ⟨(a,b),hab,rfl⟩))))
    · subst d
      subst c
      exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inr (mem_image.mpr ⟨(a,b),hab,rfl⟩))))
  calc
    _ ≤ ((B.image f1) ∪ ((B.image f2) ∪ (B.image f3))).card := card_le_card hsub
    _ ≤ (B.image f1).card + ((B.image f2).card + (B.image f3).card) :=
      (card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)
    _ ≤ B.card + (B.card + B.card) :=
      Nat.add_le_add card_image_le (Nat.add_le_add card_image_le card_image_le)
    _ = _ := by
      rw [show B.card=H.card*H.card from card_product H H]
      ring

set_option maxHeartbeats 1000000 in
/-- The full affine fourth moment with real coefficients bounded in absolute value by one. -/
theorem affineDiscriminant_fourth_moment_bound (hp : p ≠ 2)
    (H : Finset (ZMod p)) (γ : ZMod p → ℝ) (hγ : ∀ h ∈ H, |γ h|≤1) :
    (∑ x : ZMod p, ∑ y : ZMod p, |∑ h ∈ H, γ h * (discriminantChar p (x*h+y) : ℝ)|^4) ≤
      1026*((p:ℝ)^2*(H.card:ℝ)^2+(p:ℝ)*(H.card:ℝ)^4) := by
  let B := H ×ˢ H
  let D := B ×ˢ B
  let W (q : (ZMod p × ZMod p) × (ZMod p × ZMod p)) : ℝ :=
    γ q.1.1 * γ q.1.2 * γ q.2.1 * γ q.2.2
  let G (x y : ZMod p) (q : (ZMod p × ZMod p) × (ZMod p × ZMod p)) :=
    affineDiscriminantFourProduct q.1.1 q.1.2 q.2.1 q.2.2 x y
  let C (q : (ZMod p × ZMod p) × (ZMod p × ZMod p)) :=
    affineDiscriminantFourCorrelation q.1.1 q.1.2 q.2.1 q.2.2
  let P (q : (ZMod p × ZMod p) × (ZMod p × ZMod p)) := affineFourPaired q.1.1 q.1.2 q.2.1 q.2.2
  classical
  have hsq {ι : Type} (L : Finset ι) (f : ι → ℝ) :
      (∑ t ∈ L, f t)^2 = ∑ q ∈ L ×ˢ L, f q.1 * f q.2 := by
    rw [pow_two,Finset.sum_mul_sum,Finset.sum_product]
  have hpoint (x y : ZMod p) : |∑ h ∈ H, γ h * (discriminantChar p (x*h+y) : ℝ)|^4 =
      ∑ q ∈ D, W q * G x y q := by
    let u (h : ZMod p) : ℝ := γ h * (discriminantChar p (x*h+y) : ℝ)
    change |∑ h ∈ H,u h|^4 = _
    rw [show (4 : ℕ) = 2*2 by decide,pow_mul,sq_abs,hsq H u,
      hsq B (fun q => u q.1*u q.2)]
    exact sum_congr rfl fun q _ => by dsimp only [u,W,G,affineDiscriminantFourProduct]; ring
  have hexpand :
      (∑ x : ZMod p, ∑ y : ZMod p, |∑ h ∈ H, γ h * (discriminantChar p (x*h+y) : ℝ)|^4) =
      ∑ q ∈ D, W q * C q := by
    simp_rw [hpoint]
    unfold C affineDiscriminantFourCorrelation
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm_cycle
  have hW (q : (ZMod p × ZMod p) × (ZMod p × ZMod p)) (hq : q∈D) : |W q|≤1 := by
    obtain ⟨h1,h2⟩ := mem_product.mp hq
    exact abs_mul_four_le_one _ _ _ _
      (hγ _ (mem_product.mp h1).1) (hγ _ (mem_product.mp h1).2)
      (hγ _ (mem_product.mp h2).1) (hγ _ (mem_product.mp h2).2)
  have hC (q : (ZMod p × ZMod p) × (ZMod p × ZMod p)) :
      |C q|≤1026*(p:ℝ)+(if P q then (p:ℝ)^2 else 0) := by
    by_cases hP : P q
    · rw [ite_eq_left hP]
      exact (affineDiscriminantFour_trivial _ _ _ _).trans (le_add_of_nonneg_left (by positivity))
    · rw [ite_eq_right hP,add_zero]
      exact affineDiscriminantFour_off_pair hp _ _ _ _ hP
  have hpair : (((D.filter P).card : ℕ) : ℝ) ≤ 3*(H.card:ℝ)^2 := by
    exact_mod_cast affineFourPaired_card_le H
  have hD : (D.card:ℝ)=(H.card:ℝ)^4 := by
    simp [D,B,card_product,pow_succ]
    ring
  calc
    _ = ∑ q ∈ D, W q * C q := hexpand
    _ ≤ ∑ q ∈ D, |C q| := by
      refine sum_le_sum fun q hq => (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hW q hq)
    _ ≤ ∑ q ∈ D, (1026*(p:ℝ)+(if P q then (p:ℝ)^2 else 0)) := sum_le_sum fun q _ => hC q
    _ = 1026*(p:ℝ)*(H.card:ℝ)^4 + (p:ℝ)^2*((D.filter P).card:ℝ) := by
      rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,hD]
      ring
    _ ≤ 1026*(p:ℝ)*(H.card:ℝ)^4 + (p:ℝ)^2*(3*(H.card:ℝ)^2) := by
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hpair (sq_nonneg _))
    _ ≤ _ := by
      nlinarith only [mul_nonneg (sq_nonneg (p:ℝ)) (sq_nonneg (H.card:ℝ))]

end KloostermanMoment

end

section

namespace KloostermanProof

open Finset

variable {p : ℕ} [NeZero p] [Fact p.Prime]

/-- The real-weight sum of the actual projective fixed-point trace on four windows. -/
noncomputable def fourStepWindowTrace (X Y : Finset (ZMod p))
    (α β γ ω : ZMod p → ℝ) : ℝ :=
  ∑ w ∈ fourStepWords X Y,
    (α w.1 * β w.2.1 * γ w.2.2.1 * ω w.2.2.2) *
      ((((univ.filter (fun z => fourStepProjectivePerm w.1 w.2.1 w.2.2.1 w.2.2.2 z = z)).card :
        ℤ) - 1 : ℤ) : ℝ)

private theorem abs_sum_mul_le_card_mul {ι : Type*} (S : Finset ι) (B f : ι → ℝ) (C : ℝ)
    (hB : ∀ w ∈ S, |B w| ≤ 1) (hf : ∀ w ∈ S, |f w| ≤ C) :
    |∑ w ∈ S, B w * f w| ≤ (S.card : ℝ) * C := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _w ∈ S, C := by
      refine sum_le_sum (fun w hw => ?_)
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hB w hw)).trans (hf w hw)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

private theorem abs_discriminantChar_le_one (t : ZMod p) :
    |(KloostermanMoment.discriminantChar p t : ℝ)| ≤ 1 := by
  unfold KloostermanMoment.discriminantChar
  by_cases h : t ^ 2 - 4 = 0
  · simp [h]
  · rcases quadraticChar_dichotomy h with h' | h' <;> norm_num [h']

set_option maxHeartbeats 1600000 in
/-- The ordinary affine moment, exceptional projection and scalar centers of the four-step trace. -/
theorem fourStepWindowTrace_abs_le (hp : p ≠ 2) (X Y : Finset (ZMod p))
    (α β γ ω : ZMod p → ℝ)
    (hα : ∀ a ∈ X, |α a| ≤ 1) (hβ : ∀ b ∈ Y, |β b| ≤ 1)
    (hγ : ∀ c ∈ X, |γ c| ≤ 1) (hω : ∀ d ∈ Y, |ω d| ≤ 1)
    (K K' : ℕ) (hK : ∀ s ≠ 0, (threeStepProductFiber X Y s).card ≤ K)
    (hK' : ∀ s ≠ 0, (fourStepMiddleProductFiber X Y s).card ≤ K') :
    ∃ R : ℝ, 0 ≤ R ∧
      R ^ 4 ≤ 2 * (K : ℝ) * ((X.card : ℝ) ^ 2 * (Y.card : ℝ)) ^ 3 *
        (1026 * ((p : ℝ) ^ 2 * (Y.card : ℝ) ^ 2 + (p : ℝ) * (Y.card : ℝ) ^ 4)) ∧
      |fourStepWindowTrace X Y α β γ ω| ≤
        R + ((X.card : ℝ) ^ 2 + (X.card : ℝ) * (Y.card : ℝ)) * (Y.card : ℝ) +
          (p : ℝ) * ((X.card : ℝ) + (Y.card : ℝ) + (K' : ℝ)) := by
  let W := threeStepWords X Y
  let B (w : ZMod p × ZMod p × ZMod p) := α w.1 * β w.2.1 * γ w.2.2
  let φ (xy : ZMod p × ZMod p) : ℝ :=
    ∑ d ∈ Y, ω d * (KloostermanMoment.discriminantChar p (xy.1 * d + xy.2) : ℝ)
  let U := (univ : Finset (ZMod p × ZMod p)).filter (fun xy => xy.2 ≠ 2)
  let G := W.filter (fun w => threeStepCoords w ∈ U)
  let E := W.filter (fun w => (threeStepCoords w).2 = 2)
  let S := fourStepScalarWords X Y
  let A (w : ZMod p × ZMod p × ZMod p × ZMod p) :=
    α w.1 * β w.2.1 * γ w.2.2.1 * ω w.2.2.2
  let C : ℝ := ∑ w ∈ S, A w * (p : ℝ)
  let R : ℝ := |∑ w ∈ G, B w * φ (threeStepCoords w)|
  let M : ℝ := (X.card : ℝ) ^ 2 * (Y.card : ℝ)
  let V : ℝ := 1026 * ((p : ℝ) ^ 2 * (Y.card : ℝ) ^ 2 + (p : ℝ) * (Y.card : ℝ) ^ 4)
  have hB (w : ZMod p × ZMod p × ZMod p) (hw : w ∈ W) : |B w| ≤ 1 := by
    obtain ⟨ha, hb, hc⟩ := by simpa only [W, threeStepWords, mem_product] using hw
    calc
      _ = |α w.1| * |β w.2.1| * |γ w.2.2| := by simp [B, abs_mul]
      _ ≤ (1 : ℝ) * 1 * 1 := by gcongr <;> first | exact hα _ ha | exact hβ _ hb | exact hγ _ hc
      _ = _ := by norm_num
  have hA (w : ZMod p × ZMod p × ZMod p × ZMod p) (hw : w ∈ S) : |A w| ≤ 1 := by
    obtain ⟨ha, hb, hc, hd⟩ := by
      simpa only [fourStepWords, mem_product] using (mem_filter.mp hw).1
    have hw' : (w.1, w.2.1, w.2.2.1) ∈ W := by
      simpa only [W, threeStepWords, mem_product] using And.intro ha (And.intro hb hc)
    change |B (w.1, w.2.1, w.2.2.1) * ω w.2.2.2| ≤ 1
    rw [abs_mul]
    exact ((mul_le_of_le_one_left (abs_nonneg _) (hB _ hw')).trans (hω _ hd))
  have hφ (xy : ZMod p × ZMod p) : |φ xy| ≤ (Y.card : ℝ) := by
    simpa only [φ, mul_one] using
      abs_sum_mul_le_card_mul Y ω
        (fun d => (KloostermanMoment.discriminantChar p (xy.1 * d + xy.2) : ℝ))
        1 hω (fun _ _ => abs_discriminantChar_le_one _)
  have hsplit : fourStepWindowTrace X Y α β γ ω =
      (∑ w ∈ W, B w * φ (threeStepCoords w)) + C := by
    unfold fourStepWindowTrace
    simp_rw [fourStepProjectivePerm_fixed_trace hp, Int.cast_add, Int.cast_ite, Int.cast_natCast,
      Int.cast_zero, mul_add, sum_add_distrib]
    congr 1
    · simp only [fourStepWords, W, threeStepWords, Finset.sum_product, B, φ, mul_sum, mul_assoc]
    · unfold C S fourStepScalarWords
      simp only [sum_filter, A, mul_ite, mul_zero]
  have hsplit' : (∑ w ∈ W, B w * φ (threeStepCoords w)) =
      (∑ w ∈ G, B w * φ (threeStepCoords w)) +
      (∑ w ∈ E, B w * φ (threeStepCoords w)) := by
    simp only [G, E, U, sum_filter, mem_filter, mem_univ, true_and, ← sum_add_distrib]
    exact sum_congr rfl (fun w _ => by by_cases hw : (threeStepCoords w).2 = 2 <;> simp [hw])
  have hE : |∑ w ∈ E, B w * φ (threeStepCoords w)| ≤
      ((X.card : ℝ) ^ 2 + (X.card : ℝ) * (Y.card : ℝ)) * (Y.card : ℝ) := by
    refine (abs_sum_mul_le_card_mul E B (φ ∘ threeStepCoords) (Y.card : ℝ)
      (fun w hw => hB w (mem_filter.mp hw).1) (fun w _ => hφ (threeStepCoords w))).trans ?_
    gcongr
    exact_mod_cast threeStepExceptional_card_le X Y
  have hC : |C| ≤ (p : ℝ) * ((X.card : ℝ) + (Y.card : ℝ) + (K' : ℝ)) := by
    apply (abs_sum_mul_le_card_mul S A (fun _ => (p : ℝ)) (p : ℝ) hA
      (fun _ _ => le_of_eq (abs_of_nonneg (Nat.cast_nonneg _)))).trans
    rw [mul_comm (S.card : ℝ)]
    exact_mod_cast fourStepScalarWords_weighted_card_le hp X Y K' hK'
  have hMassNat : (∑ xy ∈ U, (threeStepFiber X Y xy).card) ≤ X.card ^ 2 * Y.card :=
    (sum_le_sum_of_subset (subset_univ U)).trans_eq (threeStepFiber_sum_card X Y)
  have hMass : (∑ xy ∈ U, ((threeStepFiber X Y xy).card : ℝ)) ≤ M := by
    dsimp only [M]
    exact_mod_cast hMassNat
  have hSquare : (∑ xy ∈ U, ((threeStepFiber X Y xy).card : ℝ) ^ 2) ≤ 2 * (K : ℝ) * M := by
    dsimp only [M]
    exact_mod_cast threeStepFiber_regular_sum_sq_le X Y K hK
  have hFourth : (∑ xy ∈ U, (φ xy) ^ 4) ≤ V := by
    calc
      _ ≤ ∑ xy : ZMod p × ZMod p, (φ xy) ^ 4 := by
        exact sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun xy _ _ => by positivity)
      _ ≤ _ := by
        rw [Fintype.sum_prod_type]
        simpa only [V, φ, (show Even (4 : ℕ) by decide).pow_abs] using
          KloostermanMoment.affineDiscriminant_fourth_moment_bound hp Y ω hω
  have hHolder : R ^ 4 ≤
      (∑ xy ∈ U, ((threeStepFiber X Y xy).card : ℝ)) ^ 2 *
      (∑ xy ∈ U, ((threeStepFiber X Y xy).card : ℝ) ^ 2) *
      (∑ xy ∈ U, (φ xy) ^ 4) := by
    simpa only [R, G, W, threeStepFiber] using
      KloostermanMoment.weighted_projection_fourth W threeStepCoords U B φ hB
  refine ⟨R, abs_nonneg _, ?_, ?_⟩
  · calc
      _ ≤ M ^ 2 * (2 * (K : ℝ) * M) * V := by
        have hm0 : 0 ≤ ∑ xy ∈ U, ((threeStepFiber X Y xy).card : ℝ) :=
          sum_nonneg (fun xy _ => Nat.cast_nonneg (threeStepFiber X Y xy).card)
        have hs0 : 0 ≤ ∑ xy ∈ U, ((threeStepFiber X Y xy).card : ℝ) ^ 2 :=
          sum_nonneg (fun xy _ => sq_nonneg ((threeStepFiber X Y xy).card : ℝ))
        have hf0 : 0 ≤ ∑ xy ∈ U, (φ xy) ^ 4 :=
          sum_nonneg (fun xy _ => (show Even (4 : ℕ) by decide).pow_nonneg (φ xy))
        have hM0 : 0 ≤ M := mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
        have hM2 := pow_le_pow_left₀ hm0 hMass 2
        have hproduct := mul_le_mul hM2 hSquare hs0 (sq_nonneg M)
        have hproduct0 : 0 ≤ M ^ 2 * (2 * (K : ℝ) * M) :=
          mul_nonneg (sq_nonneg M) (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg K)) hM0)
        exact hHolder.trans (mul_le_mul hproduct hFourth hf0 hproduct0)
      _ = _ := by
        change M ^ 2 * (2 * (K : ℝ) * M) * V = 2 * (K : ℝ) * M ^ 3 * V
        ring
  · rw [hsplit, hsplit']
    exact (abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add (le_refl R) hE)) hC)

end KloostermanProof

end

section

namespace KloostermanMoment

private theorem rpow_pow_nat (x a : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    (x^a)^n = x^(a*(n:ℝ)) := by
  rw [Real.rpow_mul hx,Real.rpow_natCast]

private theorem fourth_root_rpow_bound (p C A r v : ℝ)
    (hp : 0≤p) (hC : 0≤C) (hA : 0≤A) (hv : 0≤v)
    (h : v^4≤C*A^4*p^(4*r)) :
    v≤C^(1/4:ℝ)*A*p^r := by
  have hC4 : (C^(1/4:ℝ))^4=C := by
    rw [rpow_pow_nat C (1/4:ℝ) hC 4]
    norm_num
  have hp4 : (p^r)^4=p^(4*r) := by
    rw [rpow_pow_nat p r hp 4,Nat.cast_ofNat,mul_comm r (4:ℝ)]
  apply (pow_le_pow_iff_left₀ hv (by positivity) (by decide : (4:ℕ)≠0)).mp
  rw [mul_pow,mul_pow,hC4,hp4]
  exact h

noncomputable def fourStepRateConstant (c : ℝ) : ℝ :=
  1 + (2052*(c^7+c^8))^(1/4:ℝ) + 2*c^2 + 3*c

theorem fourStepRateConstant_pos (c : ℝ) (hc : 0≤c) : 0<fourStepRateConstant c := by
  unfold fourStepRateConstant
  positivity

set_option maxHeartbeats 800000 in
theorem fourStep_rate_budget (p c X Y K R : ℝ)
    (hp : 1≤p) (hX0 : 0≤X) (hY0 : 0≤Y) (hR0 : 0≤R)
    (hX : X≤c*p^(11/20:ℝ)) (hY : Y≤c*p^(11/20:ℝ))
    (hL : X*Y≤c*p^(21/20:ℝ)) (hK : K≤c*p^(3/50:ℝ))
    (hR : R^4≤2052*K*(X^2*Y)^3*(p^2*Y^2+p*Y^4)) :
    R+(X^2+X*Y)*Y+p*(X+Y+K) ≤ fourStepRateConstant c*p^(99/50:ℝ) := by
  have hp0 : 0<p := zero_lt_one.trans_le hp
  have hc : 0≤c := by
    have hcprod : 0≤p^(11/20:ℝ)*c := by rw [mul_comm]; exact hX0.trans hX
    exact nonneg_of_mul_nonneg_right hcprod (Real.rpow_pos_of_pos hp0 _)
  let L := X*Y
  have hL0 : 0≤L := mul_nonneg hX0 hY0
  have ht1 : K*(L^5*X*p^2) ≤ c^7*p^(393/50:ℝ) := by
    calc
      _ ≤ (c*p^(3/50:ℝ))*((c*p^(21/20:ℝ))^5*(c*p^(11/20:ℝ))*p^2) := by
        apply mul_le_mul hK ?_ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (pow_le_pow_left₀ hL0 hL 5) hX hX0 (by positivity)) (sq_nonneg _)
      _ = c^7*(p^(3/50:ℝ)*p^((21/20:ℝ)*(5:ℕ))*p^(11/20:ℝ)*p^2) := by
        rw [mul_pow,rpow_pow_nat p (21/20:ℝ) hp0.le 5]
        ring
      _ = _ := by
        rw [← Real.rpow_natCast p 2, ← Real.rpow_add hp0, ← Real.rpow_add hp0, ← Real.rpow_add hp0]
        congr 1
        norm_num
  have ht2 : K*(L^6*Y*p) ≤ c^8*p^(791/100:ℝ) := by
    calc
      _ ≤ (c*p^(3/50:ℝ))*((c*p^(21/20:ℝ))^6*(c*p^(11/20:ℝ))*p) := by
        apply mul_le_mul hK ?_ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (pow_le_pow_left₀ hL0 hL 6) hY hY0 (by positivity)) hp0.le
      _ = c^8*(p^(3/50:ℝ)*p^((21/20:ℝ)*(6:ℕ))*p^(11/20:ℝ)*p^(1:ℝ)) := by
        rw [mul_pow,rpow_pow_nat p (21/20:ℝ) hp0.le 6,Real.rpow_one]
        ring
      _ = _ := by
        rw [← Real.rpow_add hp0, ← Real.rpow_add hp0, ← Real.rpow_add hp0]
        congr 1
        norm_num
  have hr1 : K*(L^5*X*p^2) ≤ c^7*p^(198/25:ℝ) :=
    ht1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp (by norm_num))
      (pow_nonneg hc _))
  have hr2 : K*(L^6*Y*p) ≤ c^8*p^(198/25:ℝ) :=
    ht2.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp (by norm_num))
      (pow_nonneg hc _))
  have hR4 : R^4 ≤ (2052*(c^7+c^8))*p^(198/25:ℝ) := by
    calc
      _ ≤ 2052*K*(X^2*Y)^3*(p^2*Y^2+p*Y^4) := hR
      _ = 2052*(K*(L^5*X*p^2)+K*(L^6*Y*p)) := by dsimp [L]; ring
      _ ≤ 2052*(c^7*p^(198/25:ℝ)+c^8*p^(198/25:ℝ)) :=
        mul_le_mul_of_nonneg_left (add_le_add hr1 hr2) (by norm_num)
      _ = _ := by ring
  have hRbound : R ≤ (2052*(c^7+c^8))^(1/4:ℝ)*p^(99/50:ℝ) := by
    have he : (4:ℝ)*(99/50:ℝ)=198/25 := by norm_num
    have h := fourth_root_rpow_bound p (2052*(c^7+c^8)) 1 (99/50) R hp0.le
      (by positivity) (by norm_num) hR0 (by simpa only [he,one_pow,mul_one] using hR4)
    simpa only [mul_one] using h
  have hsum : X+Y≤(2*c)*p^(11/20:ℝ) := by linarith
  have hquad : (X^2+X*Y)*Y ≤ (2*c^2)*p^(99/50:ℝ) := by
    calc
      _ = L*(X+Y) := by dsimp [L]; ring
      _ ≤ (c*p^(21/20:ℝ))*((2*c)*p^(11/20:ℝ)) :=
        mul_le_mul hL hsum (add_nonneg hX0 hY0) (by positivity)
      _ = (2*c^2)*(p^(21/20:ℝ)*p^(11/20:ℝ)) := by ring
      _ = (2*c^2)*p^(8/5:ℝ) := by
        rw [← Real.rpow_add hp0]
        congr 1
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp (by norm_num))
        (by positivity)
  have hK' : K≤c*p^(11/20:ℝ) :=
    hK.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp (by norm_num)) hc)
  have hlinear : p*(X+Y+K) ≤ 3*c*p^(99/50:ℝ) := by
    calc
      _ ≤ p*((3*c)*p^(11/20:ℝ)) := mul_le_mul_of_nonneg_left (by linarith) hp0.le
      _ = (3*c)*(p^(1:ℝ)*p^(11/20:ℝ)) := by rw [Real.rpow_one]; ring
      _ = (3*c)*p^(31/20:ℝ) := by
        rw [← Real.rpow_add hp0]
        congr 1
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp (by norm_num))
        (by positivity)
  have hout := add_le_add (add_le_add hRbound hquad) hlinear
  unfold fourStepRateConstant
  nlinarith only [hout,Real.rpow_nonneg hp0.le (99/50:ℝ)]

theorem fourStep_rate_uniform (c : ℝ) (hc : 0≤c) :
    ∃ C : ℝ, 0<C ∧ ∀ (p X Y K R : ℝ), 1≤p → 0≤X → 0≤Y → 0≤R →
      X≤c*p^(11/20:ℝ) → Y≤c*p^(11/20:ℝ) → X*Y≤c*p^(21/20:ℝ) →
      K≤c*p^(3/50:ℝ) → R^4≤2052*K*(X^2*Y)^3*(p^2*Y^2+p*Y^4) →
      R+(X^2+X*Y)*Y+p*(X+Y+K) ≤ C*p^(99/50:ℝ) :=
  ⟨fourStepRateConstant c,fourStepRateConstant_pos c hc,
    fun p X Y K R => fourStep_rate_budget p c X Y K R⟩

/-- Take fourth roots of the fourth-moment budget for any nonnegative quantity. -/
theorem fourStep_fourth_root_saving (p M N C v : ℝ)
    (hp : 0≤p) (hM : 0≤M) (hN : 0≤N) (hC : 0≤C) (hv : 0≤v)
    (h : v^4≤C*(M*N)^4*p^(99/50:ℝ)) :
    v≤C^(1/4:ℝ)*M*N*p^(1/2-1/200:ℝ) := by
  have hr : (4:ℝ)*(1/2-1/200:ℝ)=99/50 := by norm_num
  have hb := fourth_root_rpow_bound p C (M*N) (1/2-1/200) v hp hC
    (mul_nonneg hM hN) hv (by simpa only [hr] using h)
  simpa only [mul_assoc] using hb

theorem fourStep_norm_saving (p M N C : ℝ) (B : ℂ)
    (hp : 0≤p) (hM : 0≤M) (hN : 0≤N) (hC : 0≤C)
    (h : ‖B‖^4≤C*(M*N)^4*p^(99/50:ℝ)) :
    ‖B‖≤C^(1/4:ℝ)*M*N*p^(1/2-1/200:ℝ) :=
  fourStep_fourth_root_saving p M N C ‖B‖ hp hM hN hC (norm_nonneg _) h

end KloostermanMoment

end

section

namespace KloostermanProof

open scoped Pointwise
open Finset
open KloostermanMoment (fibreWeight)

variable {p : ℕ} [NeZero p] [Fact p.Prime]

/-- Four projective steps weighted by the actual sizes of the difference fibers. -/
noncomputable def fourStepWeightedDifferenceTrace (U V : Finset (ZMod p)) : ℝ :=
  ∑ a ∈ V - V, ∑ b ∈ U - U, ∑ c ∈ V - V, ∑ d ∈ U - U,
    (fibreWeight V a : ℝ) * fibreWeight U b * fibreWeight V c * fibreWeight U d *
      (((univ.filter (fun z => fourStepProjectivePerm a b c d z = z)).card : ℝ) - 1)

omit [NeZero p] in
/-- Each difference fiber, normalized by the size of its window, is a weight in `[0,1]`. -/
theorem normalizedFibreWeight_mem_Icc (U : Finset (ZMod p)) (t : ZMod p) :
    (fibreWeight U t : ℝ) / (U.card : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  have hnum : (fibreWeight U t : ℝ) ≤ (U.card : ℝ) := by
    exact_mod_cast KloostermanMoment.fibreWeight_le_card U t
  have hU0 : (0 : ℝ) ≤ (U.card : ℝ) := Nat.cast_nonneg _
  refine ⟨div_nonneg (Nat.cast_nonneg _) hU0, ?_⟩
  by_cases hU : U.card = 0
  · simp [hU]
  · exact (div_le_one (lt_of_le_of_ne hU0 (Ne.symm (Nat.cast_ne_zero.mpr hU)))).mpr hnum

theorem fourStepWeightedDifferenceTrace_eq_scale (U V : Finset (ZMod p))
    (hU : U.Nonempty) (hV : V.Nonempty) :
    fourStepWeightedDifferenceTrace U V =
      ((U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2) *
        fourStepWindowTrace (V - V) (U - U)
          (fun a => (fibreWeight V a : ℝ) / V.card) (fun b => (fibreWeight U b : ℝ) / U.card)
          (fun c => (fibreWeight V c : ℝ) / V.card) (fun d => (fibreWeight U d : ℝ) / U.card) := by
  have hU0 : (U.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (card_pos.mpr hU))
  have hV0 : (V.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (card_pos.mpr hV))
  simp only [fourStepWeightedDifferenceTrace, fourStepWindowTrace, fourStepWords, Finset.sum_product,
    Int.cast_sub, Int.cast_natCast, Int.cast_one, Finset.mul_sum]
  refine sum_congr rfl (fun a _ => sum_congr rfl (fun b _ =>
    sum_congr rfl (fun c _ => sum_congr rfl (fun d _ => ?_))))
  field_simp [hU0, hV0]

/-- Restores the two window-size factors that were divided out of each pair of weights. -/
theorem fourStepWeightedDifferenceTrace_abs_le (hp : p ≠ 2) (U V : Finset (ZMod p))
    (hU : U.Nonempty) (hV : V.Nonempty) (K K' : ℕ)
    (hK : ∀ s ≠ 0, (threeStepProductFiber (V - V) (U - U) s).card ≤ K)
    (hK' : ∀ s ≠ 0, (fourStepMiddleProductFiber (V - V) (U - U) s).card ≤ K') :
    let X := ((V - V).card : ℝ)
    let Y := ((U - U).card : ℝ)
    ∃ R : ℝ, 0 ≤ R ∧
      R ^ 4 ≤ 2 * (K : ℝ) * (X ^ 2 * Y) ^ 3 * (1026 * ((p : ℝ) ^ 2 * Y ^ 2 + (p : ℝ) * Y ^ 4)) ∧
      |fourStepWeightedDifferenceTrace U V| ≤ ((U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2) *
        (R + (X ^ 2 + X * Y) * Y + (p : ℝ) * (X + Y + (K' : ℝ))) := by
  let α (a : ZMod p) : ℝ := (fibreWeight V a : ℝ) / V.card
  let β (b : ZMod p) : ℝ := (fibreWeight U b : ℝ) / U.card
  have hα (a : ZMod p) : |α a| ≤ 1 := by
    have ha := normalizedFibreWeight_mem_Icc V a
    exact (abs_of_nonneg ha.1).trans_le ha.2
  have hβ (b : ZMod p) : |β b| ≤ 1 := by
    have hb := normalizedFibreWeight_mem_Icc U b
    exact (abs_of_nonneg hb.1).trans_le hb.2
  obtain ⟨R, hR0, hR, hW⟩ := fourStepWindowTrace_abs_le hp (V - V) (U - U) α β α β
    (fun a _ => hα a) (fun b _ => hβ b) (fun a _ => hα a) (fun b _ => hβ b) K K' hK hK'
  refine ⟨R, hR0, hR, ?_⟩
  have hscale : 0 ≤ (U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2 :=
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [fourStepWeightedDifferenceTrace_eq_scale U V hU hV, abs_mul, abs_of_nonneg hscale]
  exact mul_le_mul_of_nonneg_left hW hscale

/-- The analytic power-saving budget applied directly to the unnormalized difference trace. -/
theorem fourStepWeightedDifferenceTrace_rate_abs_le (hp : p ≠ 2) (U V : Finset (ZMod p))
    (hU : U.Nonempty) (hV : V.Nonempty) (K : ℕ) (c : ℝ)
    (hK : ∀ s ≠ 0, (threeStepProductFiber (V - V) (U - U) s).card ≤ K)
    (hK' : ∀ s ≠ 0, (fourStepMiddleProductFiber (V - V) (U - U) s).card ≤ K)
    (hX : ((V - V).card : ℝ) ≤ c * (p : ℝ) ^ (11 / 20 : ℝ))
    (hY : ((U - U).card : ℝ) ≤ c * (p : ℝ) ^ (11 / 20 : ℝ))
    (hXY : ((V - V).card : ℝ) * ((U - U).card : ℝ) ≤ c * (p : ℝ) ^ (21 / 20 : ℝ))
    (hKr : (K : ℝ) ≤ c * (p : ℝ) ^ (3 / 50 : ℝ)) :
    |fourStepWeightedDifferenceTrace U V| ≤
      ((U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2) *
        (KloostermanMoment.fourStepRateConstant c * (p : ℝ) ^ (99 / 50 : ℝ)) := by
  let X := ((V - V).card : ℝ)
  let Y := ((U - U).card : ℝ)
  obtain ⟨R, hR0, hR, hW⟩ := fourStepWeightedDifferenceTrace_abs_le hp U V hU hV K K hK hK'
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hR' : R ^ 4 ≤ 2052 * (K : ℝ) * (X ^ 2 * Y) ^ 3 *
      ((p : ℝ) ^ 2 * Y ^ 2 + (p : ℝ) * Y ^ 4) := by
    convert hR using 1
    ring
  have hBudget := KloostermanMoment.fourStep_rate_budget (p : ℝ) c X Y (K : ℝ) R hp1
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hR0 hX hY hXY hKr hR'
  exact hW.trans (mul_le_mul_of_nonneg_left hBudget (mul_nonneg (sq_nonneg _) (sq_nonneg _)))

end KloostermanProof

end

section

open Finset Matrix
open scoped Matrix Pointwise

namespace KloostermanMoment

variable {p : ℕ} [NeZero p] [Fact p.Prime]

theorem smoothingMatrix_trace_re (U V : Finset (ZMod p)) :
    (Matrix.trace ((smoothingMatrix U V*(smoothingMatrix U V)ᴴ)^2)).re =
      KloostermanProof.fourStepWeightedDifferenceTrace U V := by
  have h := trace_four_smoothing_translations U V
  have co : (Matrix.trace ((smoothingMatrix U V*(smoothingMatrix U V)ᴴ)^2)) =
      (KloostermanProof.fourStepWeightedDifferenceTrace U V : ℂ) := by
    rw [KloostermanProof.fourStepWeightedDifferenceTrace]
    push_cast
    exact h
  rw [co,Complex.ofReal_re]

omit [NeZero p] [Fact p.Prime] in
private theorem divided_weight_energy (I : Finset (ZMod p)) (α f : ZMod p → ℂ) (u : ℝ)
    (hu : 0<u) (hα : ∀ i∈I, ‖α i‖≤1) (hf : ∀ i∈I, u≤‖f i‖) :
    (∑ m ∈ I, ‖α m / f m‖^2) ≤ (I.card:ℝ)/u^2 := by
  calc
    _ ≤ ∑ _i ∈ I, (1/u)^2 := by
      refine sum_le_sum fun i hi => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [norm_div]
      exact div_le_div₀ (by norm_num) (hα i hi) hu (hf i hi)
    _ = _ := by simp [div_eq_mul_inv]

/-- Remove the translation averages from the Fourier coefficients of the primal weights.
The only spectral input is an upper bound for the actual real four-step trace. -/
theorem smoothing_remove_profiles (I J U V : Finset (ZMod p)) (α β : ZMod p → ℂ)
    (hJ : 0∉J) (hα : ∀ m∈I, ‖α m‖≤1) (hβ : ∀ n∈J, ‖β n‖≤1)
    (u v T : ℝ) (hu : 0<u) (hv : 0<v) (hT : 0≤T)
    (hU : ∀ m∈I, u≤‖windowProfile U m‖) (hV : ∀ n∈J, v≤‖windowProfile V n‖)
    (htrace : KloostermanProof.fourStepWeightedDifferenceTrace U V ≤ T) :
    ‖∑ m ∈ I, ∑ n ∈ J, α m*β n*KloostermanWindow.kernel m n‖^4 ≤
      ((p:ℝ)*((I.card:ℝ)/u^2))^2 * ((p:ℝ)*((J.card:ℝ)/v^2))^2*T := by
  let b (m : ZMod p) := star (α m / windowProfile U m)
  let c (n : ZMod p) := β n / windowProfile V n
  have pair (m : ZMod p) (hm : m∈I) (n : ZMod p) (hn : n∈J) :
      (star (b m)*c n)*(windowProfile U m*windowProfile V n)*KloostermanWindow.kernel m n =
        α m*β n*KloostermanWindow.kernel m n := by
    have hmu := norm_pos_iff.mp (hu.trans_le (hU m hm))
    have hnv := norm_pos_iff.mp (hv.trans_le (hV n hn))
    simp only [b,c,star_star]
    field_simp
  have box := smoothing_packet_bound I J U V b c hJ
  rw [sum_congr rfl (fun m hm => sum_congr rfl (pair m hm)),smoothingMatrix_trace_re] at box
  have hb : (∑ m ∈ I, ‖b m‖^2) ≤ (I.card:ℝ)/u^2 := by
    simpa only [b,norm_star] using divided_weight_energy I α (windowProfile U) u hu hα hU
  have hc := divided_weight_energy J β (windowProfile V) v hv hβ hV
  calc
    _ ≤ _ := box
    _ ≤ ((p:ℝ) * ∑ m ∈ I, ‖b m‖^2)^2 * ((p:ℝ)* ∑ n ∈ J, ‖c n‖^2)^2*T :=
      mul_le_mul_of_nonneg_left htrace (by positivity)
    _ ≤ _ := by
      dsimp only [c]
      gcongr

theorem smoothing_recover_primal_scale (P M N U V Z : ℝ)
    (hU : 0<U) (hV : 0<V) (hZ : 0≤Z)
    (hsize : P^4 ≤ 8^4*(M*N*U*V)^2) :
    (P*(M/(U/2)^2))^2*(P*(N/(V/2)^2))^2 * (U^2*V^2*Z) ≤
      (256*8^4)*(M*N)^4*Z := by
  have hden : 0<U^2*V^2 := by positivity
  calc
    _ = ((256*P^4*(M*N)^2)/(U^2*V^2))*Z := by field_simp; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hZ
      apply (div_le_iff₀ hden).mpr
      calc
        _ ≤ 256*(8^4*(M*N*U*V)^2)*(M*N)^2 := by gcongr
        _ = _ := by ring

end KloostermanMoment

end
