import Conjectures.Erdos.Ms19VojtaProductCount.ScaledValuations
import Conjectures.Erdos.Ms19VojtaProductCount.HeightSubfields
import Conjectures.EmberEdisonNumberTheory.OaiVojtaRelativeJacobianFromRationalCase.Vojta_Geometry_ArithmeticLimit_Basic
import Conjectures.Erdos.Ms19VojtaProductCount.LimitingGloballyValuedField
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaManySortedSearch.EffectiveVojta_ManySortedModel_Formulas
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaManySortedSearch.EffectiveVojta_ManySortedModel_TheoryExtension

/-
Adapted from OpenAI, openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Modified for the published arithmetic libraries and explicit proof terms.
-/

-- Arithmetic Limit Data

section

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Transfer

open MeasureTheory

universe u

variable {C : Type u}
variable {M : ManySortedModel C} [M.Basic]
variable {N : Fam C} [∀ c, Field (N c)] [∀ c, NumberField (N c)] [M.NumberFieldTheory N]
variable {E : Type} [Field E]

structure Limit (H : M.R) (φ : E →+* M.ty N) where
  unlimited : Unlimited H
  V : Type
  [meas : MeasurableSpace V]
  G : OAI.NumberTheory.Vojta.Geometry.GloballyValuedField E V
  spot : V → M.Place N
  scl : M.Cost N
  scl_nonneg : 0 ≤ scl
  scl_pos (v) : 0 < scl (spot v)
  τ : V → ℝ
  τ_meas : Measurable τ
  τ_eq (v) : st ((spot v).logP / scl (spot v)) = τ v
  val (v) (x : E) :
    ReadAt (scl (spot v)) (M.logAbs (φ x) (spot v)) (Real.log (G.abs v x))
  trivial (x : E) (h : Little H (M.height (φ x))) (v) : G.abs v x ≤ 1
  ctrl (x : E) : Controlled scl (M.logAbs (φ x))
  integral {c} {g : V → ℝ} (hc : Controlled scl c)
    (hg : ∀ v, ReadAt (scl (spot v)) (c (spot v)) (g v)) :
    Integrable g G.μ ∧ ReadAt H (M.mean c) (∫ v, g v ∂G.μ)

instance projectArithmeticLimitDataLimit_meas : (fun {α : Sort _} (_ : α) => α) @Limit.meas := @Limit.meas

namespace Limit

variable {H : M.R} {φ : E →+* M.ty N} (ℓ : Limit H φ)

abbrev scale (v : ℓ.V) : M.R := ℓ.scl (ℓ.spot v)

lemma τ_nonneg (v : ℓ.V) : 0 ≤ ℓ.τ v := by
  rw [← ℓ.τ_eq]
  exact st_nonneg (div_nonneg (ℓ.spot v).logP_nonneg (ℓ.scl_pos v).le)

lemma step (v : ℓ.V) (h : 0 < ℓ.τ v) :
    ReadAt (ℓ.scale v) (ℓ.spot v).logP (ℓ.τ v) := by
  refine ⟨ℓ.scl_pos v, (modest_iff_limited_div (ℓ.scl_pos v)).mpr ?_, ℓ.τ_eq v⟩
  exact limited_of_st_ne ((ℓ.τ_eq v).trans_ne h.ne')

lemma trivial_rat (v : ℓ.V) (q : ℚ) : ℓ.G.abs v (q : E) ≤ 1 := by
  let := φ.charZero
  apply ℓ.trivial
  rw [map_ratCast]
  exact SubfieldClass.ratCast_mem (M.smallField N ℓ.unlimited) q

lemma exists_read {c} (hc : Controlled ℓ.scl c) :
    ∃ g : ℓ.V → ℝ, ∀ v, ReadAt (ℓ.scale v) (c (ℓ.spot v)) (g v) := by
  refine ⟨_, fun v => ⟨ℓ.scl_pos v, ?_, rfl⟩⟩
  obtain ⟨n, hn⟩ := hc
  refine ⟨n, ?_⟩
  have h := ManySortedModel.Cost.le_iff.mp hn (ℓ.spot v)
  rwa [ManySortedModel.Cost.abs_apply, ManySortedModel.Cost.nsmul_apply] at h

variable [M.NumberFieldTheory Fam.rat]

def Jac : Prop :=
  ∀ {L : Type} [Field L] [CharZero L] (σ : L →+* E) (ev : L →+* M.Q),
    (∀ x, φ (σ x) = M.ratHom N (ev x)) →
    ∀ {k : Type} [Field k] [CharZero k] [Algebra k L],
    (∀ x, ev (algebraMap k L x) ∈ M.smallField Fam.rat ℓ.unlimited) →
    (∀ {I : Type} (x : I → L), AlgebraicIndependent k x →
      AlgebraicIndependent (M.smallField Fam.rat ℓ.unlimited) (ev ∘ x)) →
    (OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit.restrict ℓ.G σ).Steps ℓ.τ ∧
    (OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit.restrict ℓ.G σ).LogJac ℚ ℓ.τ

end Limit

variable (M N) [M.NumberFieldTheory Fam.rat]

def HasLimits : Prop :=
  ∀ {E : Type} [Field E] [Countable E] (H : M.R) (φ : E →+* M.ty N),
    Unlimited H → (∀ x, Modest H (M.height (φ x))) →
    ∃ ℓ : Limit H φ, ℓ.Jac

end OAI.NumberTheory.EffectiveVojta.Transfer

end
end
end

-- Arithmetic Limit

section

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Transfer

open ManySortedModel

namespace Build

variable {C : Type*} (M : ManySortedModel C)
variable (N : Fam C) [∀ c, Field (N c)] [∀ c, NumberField (N c)]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def Extra : Prop :=
  (∀ (H : M.R) (c : M.Cost N) (r : M.R),
    M.Internal fun d => c ≤ d ∧ M.mean d / H ≤ r) ∧
  (∃ f : M.ty (Fam.arr N.place .real), ∀ v : M.Place N, f v = v.logP)

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def extra : Event fun M : ManySortedModel C => Extra M N := by
  let code0 : Shallow.F (C := C) [] :=
    (Shallow.F.and (Shallow.F.all (A := Fam.real) (Shallow.F.all (A := N.cost) (Shallow.F.all (A := Fam.real) (Shallow.F.ex (A := (Fam.arr N.cost Fam.prop)) (Shallow.F.all (A := N.cost) (Shallow.F.iff (Shallow.F.truth (Shallow.T.app (Shallow.T.var Shallow.V.zero.succ) (Shallow.T.var Shallow.V.zero))) (Shallow.F.and (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr N.cost (Fam.arr N.cost Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.var Shallow.V.zero.succ.succ.succ)) (Shallow.T.var Shallow.V.zero))) (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.real)) (Tag.atom 1000109000732001360) (fun c a b => a / b)) (Shallow.T.app (Shallow.T.fn (Fam.arr N.cost Fam.real) (Tag.atom 161775225832663434959261219) (fun x => StandardArithmetic.mean)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.var Shallow.V.zero.succ.succ.succ.succ))) (Shallow.T.var Shallow.V.zero.succ.succ)))))))))) (Shallow.F.ex (A := (Fam.arr N.place Fam.real)) (Shallow.F.all (A := N.place) (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.var Shallow.V.zero.succ) (Shallow.T.var Shallow.V.zero)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000117000786001435) (fun x => Real.log)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.real) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.app (Shallow.T.fn (Fam.arr N.place Fam.nat) (Tag.atom 471884537153532474366329239) (fun x => StandardArithmetic.prime)) (Shallow.T.var Shallow.V.zero))))))))
  refine Shallow.transfer code0 ?_
  dsimp only [code0, Shallow.pred, Shallow.F.all, Shallow.F.ex, Shallow.F.eq, Shallow.F.truth, Shallow.F.like, Shallow.F.imp, Shallow.F.and, Shallow.F.or, Shallow.F.iff, Shallow.F.true, Shallow.F.false, Shallow.T.app, Shallow.T.var, Shallow.T.fn, Shallow.V.zero, Shallow.V.succ, std, Fam.arr, Fam.nat, Fam.int, Fam.rat, Fam.real, Fam.prop]
  intro c
  constructor
  · exact fun _ _ _ => ⟨_, fun _ => Iff.rfl⟩
  · exact ⟨_, fun _ => rfl⟩

variable {M N} [M.Basic] [M.NumberFieldTheory N] [M.Saturated]

omit [M.Basic] in
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
lemma sat {A : Fam C} (p : ℕ → M.ty A → Prop) (hp : ∀ i, M.Internal (p i))
    (h : ∀ n : ℕ, ∃ x, ∀ i < n, p i x) : ∃ x, ∀ i, p i x :=
  M.saturate p hp fun s => (h (s.sup id + 1)).imp fun _ hx i hi =>
    hx i (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))

variable {H : M.R}

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def costs (X : Extra M N) (h : Unlimited H) : Loeb.Costs M.R (M.Cost N) (M.Place N) where
  mean := {
    toFun c := M.mean c / H
    map_add' := by simp [add_div]
    map_smul' := by simp [mul_div_assoc] }
  mean_mono := fun _ _ h' => div_le_div_of_nonneg_right (M.mean_mono h') h.nonneg
  eval v := {
    toFun c := c v
    map_add' := fun _ _ => Cost.plus_apply ..
    map_smul' := fun _ _ => Cost.smul_apply .. }
  le := Cost.le_iff
  clip := M.exists_mask
  satCost a r := sat _ (fun _ => X.1 ..)
  satPlace b := sat (fun i v => 0 < b i v) fun i => by
    simpa only [Cost.zero_apply] using M.internal_cost_lt 0 (b i)

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
lemma exists_limit (X : Extra M N) {E : Type} [Field E] [Countable E]
    (φ : E →+* M.ty N) (h : Unlimited H)
    (hb : ∀ x, Modest H (M.height (φ x))) : Nonempty (Limit H φ) := by
  let L := costs X h
  let c := fun x => M.logAbs (φ x)
  have hm {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) : c (x * y) = c x + c y := by
    simpa only [c, map_mul] using M.logAbs_mul ((map_ne_zero φ).mpr hx) ((map_ne_zero φ).mpr hy)
  have ha {x y : E} (hxy : x + y ≠ 0) (v) :
      c (x + y) v ≤ (c x v ⊔ c y v) + (c 2 v ⊔ 0) := by
    have h' : φ x + φ y ≠ 0 := by rw [← map_add]; exact (map_ne_zero φ).mpr hxy
    rw [sup_comm _ 0]
    simpa only [c, map_add, map_ofNat, Cost.plus_apply, Cost.sup_apply, Cost.zero_apply] using
      Cost.le_iff.mp (M.logAbs_add_le h') v
  have prod (x : E) : L.mean (c x) = 0 := by
    change M.mean (M.logAbs (φ x)) / H = 0
    rw [mean_logAbs, zero_div]
  have norm (x : E) : L.mean |c x| = 2 * M.height (φ x) / H :=
    congrArg (· / H) (M.mean_abs_logAbs _)
  have bound (x : E) : Limited (L.mean |c x|) := by
    rw [norm]
    exact ((Limited.ofNat 2).mul_modest (hb x)).limited_div
  have tiny (x : E) (hx : Little H (M.height (φ x))) : Tiny (L.mean |c x|) := by
    rw [norm]
    exact ((Limited.ofNat 2).mul_little hx).tiny_div
  have two : Tiny (L.mean |c 2|) := by
    apply tiny
    rw [map_ofNat]
    exact (M.limited_height_natCast N 2).little h
  obtain ⟨D, G, hμ, ctrl, read, trivial⟩ := L.exists_globallyValuedField (inv_pos.mpr h.pos) h.tiny_inv
    c (by simp [c]) hm (fun _ _ => ha) prod bound two

  obtain ⟨f, hf⟩ := X.2
  refine ⟨{
    unlimited := h
    V := D.Spot
    G := G
    spot := fun v => v.place
    scl := D.d
    scl_nonneg := D.nonneg
    scl_pos := fun v => v.pos
    τ := D.read (M.onSupport D.d f)
    τ_meas := D.measurable _
    τ_eq := ?_
    val := fun v x => ⟨v.pos, (ctrl x).modest _ (L.eval_mono _), (read v x).symm⟩
    trivial := fun x hx => trivial x (tiny x hx)
    ctrl := ctrl
    integral := ?_ }⟩
  · intro v
    have he : M.onSupport D.d f v.place = v.place.logP := by
      rw [onSupport_apply, ite_eq_right (show D.d v.place ≠ 0 from v.pos.ne'), hf]
    rw [← he]
    rfl
  · intro x g hx hg
    have he : D.read x = g := funext fun v => (hg v).eq
    rw [← he, hμ]
    exact ⟨D.integrable hx, h.pos, (modest_iff_limited_div h.pos).mpr (D.limited hx),
      (D.integral hx).symm⟩

end Build

end OAI.NumberTheory.EffectiveVojta.Transfer

end
end
end
