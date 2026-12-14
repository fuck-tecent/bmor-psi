import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part022FinitePlaceBound
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part023ShearDiskBound

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.CoefficientBounds
section

/-!
# Local coefficient bounds over a number field

A local weight is multiplicative on the tensor algebra and is bounded
under matrix contraction by a product of a cold-price bound and a
nonarchimedean matrix bound. The absolute value at a finite place
extends the usual absolute value of the underlying p-adic numbers.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

open Tensor Tensor.Flat PeriodRelations OAI.NumberTheory.Transcendence.Schanuel ThermalPrice Places.Coupling
open Arith Filter Topology
open scoped Classical Matrix

variable {K : Subfield ℂ} {v : Profile}
variable {I X Y : Type} {L : Layout Plane X} {s : Finset Plane}

open TensorPrice

variable {LX : Layout Plane X} {LY : Layout Plane Y}
variable [NumberField K] {c : FinPlace K} {u w : ℝ}

/-- Upper bound. -/
def cap (v : Profile) (c : FinPlace K) (L : Layout Plane X) (x : X → K) :=
  cold v L x * c.place.abvMax x

section
variable [Fintype Y]

/-- Inheritance through a matrix kernel. -/
def KernelBound (v : Profile) (c : FinPlace K)
    (R : Layout Plane Y) (y : Y → K) (L : Layout Plane X) (x : X → K) (d : ℝ) : Prop :=
  ∃ (M : Matrix X Y K) (a b : ℝ), cold v (L.prod R) (vec M) ≤ a ∧
    (∀ i j, c.abv (M i j) ≤ b) ∧ M *ᵥ y = x ∧ d = a * b
end

lemma cap_nn [Finite X] [Nonempty X] (v : Profile) (c : FinPlace K)
    (L : Layout Plane X) (x : X → K) : 0 ≤ cap v c L x :=
  mul_nonneg (cold_nn ..) (Place.abvMax_nonneg ..)

namespace KernelBound
open scoped Kronecker
variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
variable {x : X → K} {y : Y → K} {d : ℝ}

lemma nn (D : KernelBound v c LY y LX x d) : 0 ≤ d := by
  obtain ⟨_,_,_,hc,hb,_,rfl⟩ := D
  exact mul_nonneg ((cold_nn ..).trans hc)
    ((c.abv.nonneg _).trans (hb (Classical.arbitrary _) (Classical.arbitrary _)))

lemma upper (v : Profile) (c : FinPlace K) (L : Layout Plane X) (x : X → K) :
    KernelBound v c ground 1 L x (cap v c L x) := by
  refine ⟨Matrix.of fun i _ => x i, _, _,
    cold_pull v (Layout.local_fst _ _) (fun _ => rfl),
    fun i _ => c.place.le_abvMax (Set.finite_range x) i, ?_, rfl⟩
  ext; simp [Matrix.mulVec, dotProduct]

lemma free (M : Matrix X Y K) (h : (LX.prod LY).Pure (vec M))
    (hb : ∀ i j, c.abv (M i j) ≤ 1) (he : M *ᵥ y = x) :
    KernelBound v c LY y LX x 1 :=
  ⟨M, 1, 1, cold_pure v h, hb, he, (one_mul _).symm⟩

lemma pull {f : X → Y} (h : LX.Local LY f) (he : ∀ i, x i = y (f i)) :
    KernelBound v c LY y LX x 1 := by
  refine .free _ (policy_pure h) (fun i j => ?_) ((policy_apply _ _).trans (funext he).symm)
  by_cases b : f i = j <;> simp [policy,b]

omit [Nonempty X] [Nonempty Y] in
lemma all (hy : y ≠ 0) : ∃ d, KernelBound v c LY y LX x d := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
  let M := Matrix.of fun j k => if k = i then x j / y i else 0
  refine ⟨_, M, _, _, le_rfl, fun j k => c.place.le_abvMax (Set.finite_range (vec M)) (j,k),
    ?_, rfl⟩
  ext; simp [Matrix.mulVec, dotProduct, M, div_mul_cancel₀ _ hi]

lemma right {Z : Type} [Fintype Z] [Nonempty Z] (D : KernelBound v c LY y LX x d)
    (L : Layout Plane Z) (z : Z → K) :
    KernelBound v c (LY.prod L) (tmul y z) (LX.prod L) (tmul x z) d := by
  obtain ⟨M, a, b, hc, hb, rfl, rfl⟩ := D
  refine ⟨M ⊗ₖ 1, a, b, (cold_right v LX LY L _).trans hc, fun i j => ?_, ?_, rfl⟩
  · simp only [Matrix.kroneckerMap_apply,Matrix.one_apply]
    split
    · rw [mul_one]; exact hb ..
    · rw [mul_zero,map_zero]
      exact (c.abv.nonneg _).trans (hb i.1 j.1)
  · funext ⟨j,k⟩
    simp [Matrix.mulVec, dotProduct, tmul, Matrix.one_apply, Fintype.sum_prod_type,
      Finset.sum_mul, mul_assoc]

lemma translate (D : KernelBound v c LY y LX x d) (h : Stable v) (z : Plane) :
    KernelBound v c (LY.map (z + ·)) y (LX.map (z + ·)) x d := by
  obtain ⟨M, a, b, hc, hb, e, rfl⟩ := D
  refine ⟨M,a,b, ?_, hb, e, rfl⟩
  rw [← Layout.map_prod,cold,h]
  exact hc

end KernelBound

structure IsCoefficientWeight (v : Profile) (c : FinPlace K) (p : PlaneTensor K → ℝ) : Prop where
  nn (s : _) : 0 ≤ p s
  zero : p 0 = 0
  one : p 1 = 1
  mul (s r : _) : p (s*r) = p s * p r
  pay {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {L : Layout Plane X} {N : Layout Plane Y} {x y d}
    (h : KernelBound v c L x N y d) :
    p (planeTensor N y) ≤ d * p (planeTensor L x)

lemma isCoefficientWeight_iff {v : Profile} {c : FinPlace K} {p : PlaneTensor K → ℝ} :
    IsCoefficientWeight v c p ↔ (∀ s, 0 ≤ p s) ∧ p 0 = 0 ∧ p 1 = 1 ∧
      (∀ s r, p (s*r) = p s * p r) ∧
      (∀ {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
       {L : Layout Plane X} {N : Layout Plane Y} {x y d}, KernelBound v c L x N y d →
       p (planeTensor N y) ≤ d * p (planeTensor L x)) :=
  ⟨fun h => ⟨h.nn, h.zero, h.one, h.mul, @h.pay⟩,
    fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, @h.2.2.2.2⟩⟩

abbrev CoefficientWeight (v : Profile) (c : FinPlace K) := {p // IsCoefficientWeight v c p}

namespace CoefficientWeight

variable (P : CoefficientWeight v c)

def hom : PlaneTensor K →*₀ ℝ where
  toFun := P.val
  map_one' := P.property.one
  map_mul' := P.property.mul
  map_zero' := P.property.zero

def ρ [Finite X] (L : Layout Plane X) (x : X → K) := P.hom (planeTensor L x)
def log [Finite X] (L : Layout Plane X) (x : X → K) := Real.log (P.ρ L x)

lemma pay [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {x y d} (h : KernelBound v c LX x LY y d) :
    P.ρ LY y ≤ d * P.ρ LX x := P.property.pay h

@[simp] lemma unit : P.ρ ground 1 = 1 := P.property.one

lemma upper [Fintype X] [Nonempty X] (L : Layout Plane X) (x) :
    P.ρ L x ≤ cap v c L x := by simpa using P.pay (.upper v c L x)

section

variable [Finite X] [Finite Y] (L : Layout Plane X)

lemma nn (x) : 0 ≤ P.ρ L x := P.property.nn _

@[simp] lemma zero : P.ρ L 0 = 0 := by rw [ρ, planeTensor_zero.mpr rfl, map_zero]

lemma pos {x} (hx : x ≠ 0) : 0 < P.ρ L x := by
  let : Nonempty X := (Function.ne_iff.mp hx).nonempty
  let := Fintype.ofFinite X
  obtain ⟨d,h⟩ : ∃ d, KernelBound v c L x ground 1 d := KernelBound.all hx
  exact pos_of_mul_pos_right (lt_of_lt_of_le (by simp) (P.pay h)) h.nn

lemma exp_log {x} (hx : x ≠ 0) : Real.exp (P.log L x) = P.ρ L x :=
  Real.exp_log (P.pos L hx)

lemma mul (N : Layout Plane Y) (x y) :
    P.ρ (L.prod N) (tmul x y) = P.ρ L x * P.ρ N y :=
  P.property.mul (planeTensor L x) (planeTensor N y)

lemma log_mul (N : Layout Plane Y) {x y} (hx : x ≠ 0) (hy : y ≠ 0) :
    P.log (L.prod N) (tmul x y) = P.log L x + P.log N y := by
  unfold log
  rw [mul, Real.log_mul (P.pos _ hx).ne' (P.pos _ hy).ne']

lemma pow (x) (n : ℕ) : P.ρ (L.pow n) (tpow x n) = P.ρ L x ^ n := by
  rw [ρ, planeTensor_pow, map_pow]
  rfl

end

section

variable [Fintype I] {A : I → Type} [∀ i, Finite (A i)] (L : ∀ i, Layout Plane (A i))

lemma prod (x) : P.ρ (Layout.pi L) (tpi x) = ∏ i, P.ρ (L i) (x i) := by
  rw [ρ, planeTensor_prod, map_prod]
  rfl

lemma log_prod {x : ∀ i, A i → K} (hx : ∀ i, x i ≠ 0) :
    P.log (Layout.pi L) (tpi x) = ∑ i, P.log (L i) (x i) := by
  unfold log
  rw [prod, Real.log_prod (fun i _ => (P.pos _ (hx i)).ne')]

end

lemma continuous_ρ [Finite X] (L : Layout Plane X) (x) :
    Continuous (fun P : CoefficientWeight v c => P.ρ L x) :=
  (continuous_apply _).comp continuous_subtype_val

lemma continuous_log [Finite X] (L : Layout Plane X) (x) :
    Continuous (fun P : CoefficientWeight v c => P.log L x) := by
  by_cases hx : x = 0
  · simp [hx,log,continuous_const]
  · exact (continuous_ρ ..).log fun P => (P.pos L hx).ne'

instance : CompactSpace (CoefficientWeight v c) := by
  have hc : IsClosed {p | IsCoefficientWeight v c p} := by
    simp only [isCoefficientWeight_iff, Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter ?_ (IsClosed.inter ?_
      (IsClosed.inter ?_ (IsClosed.inter ?_ ?_)))
    all_goals
      repeat' refine isClosed_iInter fun _ => ?_
      first | apply isClosed_eq | apply isClosed_le
      all_goals fun_prop
  have h (s : PlaneTensor K) : ∃ C, ∀ p, IsCoefficientWeight v c p → p s ≤ C := by
    induction s using planeTensor_ind with
    | mk L x => exact ⟨_, fun p hp => (show CoefficientWeight v c from ⟨p,hp⟩).upper L x⟩
  choose C hC using h
  exact isCompact_iff_compactSpace.mp (isCompact_Icc.of_isClosed_subset hc
    (show _ ⊆ Set.Icc 0 C from fun p hp => ⟨hp.nn, fun s => hC s p hp⟩))

def shift (h : Stable v) (z : Plane) : CoefficientWeight v c :=
  let f := Obj.map (K := K) (z + ·)
  ⟨P.val ∘ f, {
    nn := fun _ => P.property.nn _
    zero := by rw [Function.comp_apply, map_zero, P.property.zero]
    one := by rw [Function.comp_apply, map_one, P.property.one]
    mul := by intro s r; simp only [Function.comp_apply,map_mul,P.property.mul]
    pay := fun D => P.pay (D.translate h z)
  }⟩

lemma shift_ρ [Finite X] (h : Stable v) (z : Plane) (L : Layout Plane X) (x) :
    (P.shift h z).ρ L x = P.ρ (L.map (z + ·)) x := rfl

lemma shift_log [Finite X] (h : Stable v) (z : Plane) (L : Layout Plane X) (x) :
    (P.shift h z).log L x = P.log (L.map (z + ·)) x := rfl

lemma shift_zero (h : Stable v) : P.shift h 0 = P := by
  apply Subtype.ext
  funext s
  exact congrArg P.val (show Obj.map (0 + ·) s = s by simp only [zero_add]; exact Obj.map_id s)

lemma shift_add (h : Stable v) (z y : Plane) :
    P.shift h (z + y) = (P.shift h y).shift h z := by
  apply Subtype.ext
  funext s
  refine congrArg P.val (show Obj.map (z + y + ·) s = Obj.map (y + ·) (Obj.map (z + ·) s)
    from ?_)
  rw [Obj.map_map, add_comm z y]
  simp [add_assoc,Function.comp_def]

end CoefficientWeight

namespace CoefficientWeight

def Plus (P : CoefficientWeight v c) (w : ℝ) [Finite X] (L : Layout Plane X) : Prop :=
  ∀ x y, P.ρ L (x+y) ^ w⁻¹ ≤ P.ρ L x ^ w⁻¹ + P.ρ L y ^ w⁻¹

lemma Plus.sum {P : CoefficientWeight v c} [Finite X] (hw : 0 < w)
    (h : P.Plus w LX) [Fintype I] (x : I → X → K) :
    P.ρ LX (∑ i, x i) ^ w⁻¹ ≤ ∑ i, P.ρ LX (x i) ^ w⁻¹ := by
  induction Finset.univ (α := I) using Finset.induction_on with
  | empty => simp [Real.zero_rpow (inv_pos.mpr hw).ne']
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h _ _).trans (add_le_add le_rfl ih)

def HasUniformTriangleBound (P : CoefficientWeight v c) (w : ℝ) : Prop :=
  ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X), P.Plus w L

def HasTriangleBound (P : CoefficientWeight v c) : Prop :=
  ∀ {X : Type} [Finite X] [Nonempty X] {L : Layout Plane X} {s : Finset Plane}
    {u : ℝ}, 0 < u → Tensor.Flat.width s ≤ u → L.supp ⊆ s → P.Plus u L

lemma isClosed_hasTriangleBound (v : Profile) (c : FinPlace K) :
    IsClosed {P : CoefficientWeight v c | P.HasTriangleBound} := by
  simp only [HasTriangleBound,Plus,Set.ofPred_forall]
  repeat' refine isClosed_iInter fun _ => ?_
  rename_i X _ _ L s u hu _ _ x y
  have con (z) := (continuous_ρ (v := v) (c := c) L z).rpow_const
    (fun _ => Or.inr (inv_pos.mpr hu).le)
  exact isClosed_le (con _) ((con _).add (con _))

instance : CompactSpace {P : CoefficientWeight v c // P.HasTriangleBound} :=
  isCompact_iff_compactSpace.mp (isClosed_hasTriangleBound ..).isCompact

lemma HasTriangleBound.shift {P : CoefficientWeight v c} (h : P.HasTriangleBound) (hv : Stable v) (z : Plane) :
    (P.shift hv z).HasTriangleBound := by
  intro X _ _ L s u hu hu' hL x y
  simp only [shift_ρ]
  refine h hu (s := s.image (z + ·)) (by rwa [width_shift]) ?_ _ _
  rw [Layout.supp_map,Finset.coe_image]
  exact Set.image_mono hL

end CoefficientWeight

/-! ### Sharpening sums

Further adaptation from Words and Sharpen.
-/

namespace CoefficientWeight
open ThermalPrice.LocalPrice (word row expansion word_equiv)
variable (P : CoefficientWeight v c)
section
variable {n : ℕ} [Fintype I] (L : Layout Plane X) [Finite X]

def pot (x : I → X → K) (u : ℝ) (a : I → Fin (n+1)) :=
  ∑ g : {g // wordType g = a}, P.ρ (L.pow n) (word x g.val) ^ u⁻¹

def charge (x : I → X → K) (u : ℝ) (f : Fin n → I) :=
  P.ρ (L.pow n) (word x f) * (Fintype.card (Profile.fiber f) : ℝ) ^ u

lemma pot_nn (x : I → X → K) (u : ℝ) (a : I → Fin (n+1)) : 0 ≤ P.pot L x u a :=
  Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (P.nn ..) _

lemma charge_nn (x : I → X → K) (u : ℝ) (f : Fin n → I) : 0 ≤ P.charge L x u f :=
  mul_nonneg (P.nn ..) (by positivity)

lemma pot_charge (x : I → X → K) (hu : 0 < u) (f : Fin n → I) :
    P.pot L x u (wordType f) = P.charge L x u f ^ u⁻¹ := by
  rw [charge, Real.mul_rpow (P.nn ..) (by positivity),
    Real.rpow_rpow_inv (by positivity) hu.ne', mul_comm, ← nsmul_eq_mul,
    ← Finset.card_univ, ← Finset.sum_const]
  unfold pot
  refine Finset.sum_congr rfl fun g _ => ?_
  obtain ⟨e,hl,h⟩ := word_equiv L x g.property.symm
  unfold ρ
  rw [planeTensor_equiv e hl h]

lemma pool (x : I → X → K) (u : ℝ) (n : ℕ) :
    (∑ i, P.ρ L (x i) ^ u⁻¹) ^ n = ∑ a : I → Fin (n+1), P.pot L x u a := by
  unfold pot
  rw [Fintype.sum_fiberwise wordType (fun f => P.ρ (L.pow n) (word x f) ^ u⁻¹)]
  have h (f : Fin n → I) :
      ∏ j, P.ρ L (x (f j)) ^ u⁻¹ = P.ρ (L.pow n) (word x f) ^ u⁻¹ := by
    rw [Real.finsetProd_rpow _ _ (fun _ _ => P.nn ..)]
    exact congrArg (· ^ u⁻¹) (P.prod _ _).symm
  rw [Finset.sum_congr rfl (fun f _ => (h f).symm),
    ← Fintype.prod_sum (fun (_ : Fin n) i => P.ρ L (x i) ^ u⁻¹)]
  simp

lemma low (x : I → X → K) (hu : 0 < u)
    (h : ∀ n (f : Fin n → I), P.charge L x u f ≤ P.ρ L (∑ i, x i) ^ n) :
    ∑ i, P.ρ L (x i) ^ u⁻¹ ≤ P.ρ L (∑ i, x i) ^ u⁻¹ := by
  have hn := Real.rpow_nonneg (P.nn L (∑ i, x i)) u⁻¹
  refine Profile.le_of_slow I hn zero_le_one fun n => ?_
  rw [pool, one_mul, rpow_bits, mul_comm, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun a _ => ?_
  rcases isEmpty_or_nonempty {g // wordType g = a} with he | ⟨⟨f,rfl⟩⟩
  · rw [pot,Fintype.sum_empty]
    exact pow_nonneg hn _
  · rw [pot_charge _ _ _ hu,Profile.pow_rpow_comm (P.nn ..)]
    exact Real.rpow_le_rpow (P.charge_nn ..) (h n f) (by positivity)

lemma high (x : I → X → K) (hu : 0 < u) (hw : 0 < w)
    (hp : ∀ n, P.Plus w (L.pow n))
    (h : ∀ n (f : Fin n → I),
      P.ρ (L.pow n) (row x (wordType f)) ≤ P.charge L x u f) :
    P.ρ L (∑ i, x i) ^ u⁻¹ ≤ ∑ i, P.ρ L (x i) ^ u⁻¹ := by
  have exp : u⁻¹ * (u/w) = w⁻¹ := by field_simp
  have hn : 0 ≤ ∑ i, P.ρ L (x i) ^ u⁻¹ :=
    Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (P.nn ..) _
  rw [← Real.rpow_le_rpow_iff (Real.rpow_nonneg (P.nn ..) _) hn (div_pos hu hw),
    ← Real.rpow_mul (P.nn ..), exp]
  refine Profile.le_of_slow I (Real.rpow_nonneg hn _) zero_le_one fun n => ?_
  rw [Profile.pow_rpow_comm (P.nn ..), ← pow, expansion,
    one_mul, rpow_bits, mul_comm, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine (Plus.sum hw (hp n) _).trans (Finset.sum_le_sum fun a _ => ?_)
  rcases isEmpty_or_nonempty {g // wordType g = a} with he | ⟨⟨f,rfl⟩⟩
  · rw [row,Fintype.sum_empty,P.zero,Real.zero_rpow (inv_pos.mpr hw).ne']
    positivity
  · rw [Profile.pow_rpow_comm hn, pool]
    refine (Real.rpow_le_rpow (P.nn ..) (h n f) (by positivity)).trans ?_
    rw [← exp,Real.rpow_mul (P.charge_nn ..), ← pot_charge _ _ _ hu]
    exact Real.rpow_le_rpow (P.pot_nn ..) (Finset.single_le_sum
      (fun a _ => P.pot_nn L x u a) (Finset.mem_univ (wordType f))) (by positivity)

end
section
variable [Fintype I] [Nonempty I] [Fintype X]

set_option maxHeartbeats 600000 in
lemma shuffle [Nonempty X] (hv : v.Tight) (hL : LX.supp ⊆ s) (hu : Tensor.Flat.width s ≤ u)
    (x : X → K) (y : I → X → K)
    (h : ∀ i, ∃ e : Equiv.Perm X, LX.Local LX e ∧ ∀ j, y i j = x (e j)) :
    P.ρ LX (∑ i, y i) ≤ P.ρ LX x * (Fintype.card I : ℝ) ^ u := by
  choose e hl he using h
  let M (i) := policy K (e i)

  have hc : cold v (LX.prod LX) (vec (∑ i, M i)) ≤ (Fintype.card I : ℝ) ^ Tensor.Flat.width s := by
    rw [show vec (∑ i, M i) = ∑ i, vec (M i) by ext; simp [vec, Matrix.sum_apply]]
    exact cold_blend hv ((LX.supp_prod _).trans (Set.union_subset hL hL)) _
      (fun i => cold_pure v (policy_pure (hl i)))
  have ok : (∑ i, M i) *ᵥ x = ∑ i, y i := by
    rw [Matrix.sum_mulVec]
    exact Finset.sum_congr rfl fun i _ =>
      (policy_apply _ _).trans (funext (he i)).symm
  have hb j k : c.abv ((∑ i, M i) j k) ≤ 1 := by
    rw [Matrix.sum_apply]
    refine Finset.sum_induction _ (fun x => c.abv x ≤ 1)
      (fun _ _ ha hb => (c.isNonarchimedean ..).trans (max_le ha hb)) (by simp)
      (fun i _ => ?_)
    by_cases h : (e i) j = k <;> simp [M,policy,h]
  refine (P.pay ⟨_,_,_,hc,hb,ok,rfl⟩).trans ?_
  rw [mul_one,mul_comm]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Fintype.card_pos) hu)
    (P.nn ..)

end

lemma sharpen (hv : v.Tight) (hw : 0 < w) (h : P.HasUniformTriangleBound w) : P.HasTriangleBound := by
  intro A _ _ L s u hu hu' hL x y
  let := Fintype.ofFinite A
  have high := P.high L ![x,y] hu hw (fun n => h (L.pow n))
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at high
  refine high fun n f => ?_
  let : Nonempty (Profile.fiber f) := ⟨⟨f,rfl⟩⟩
  exact P.shuffle hv ((L.supp_pow _).trans hL) hu' (word ![x,y] f)
    (fun g : Profile.fiber f => word ![x,y] g.val)
    (fun g => word_equiv _ _ g.property.symm)

end CoefficientWeight

namespace CoefficientWeight
variable (P : CoefficientWeight v c)
variable [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]

lemma pull {f : X → Y} (h : LX.Local LY f) (y) :
    P.ρ LX (y ∘ f) ≤ P.ρ LY y := by
  cases nonempty_fintype X; cases nonempty_fintype Y
  simpa using P.pay (.pull (x := y ∘ f) h (fun _ => rfl))

lemma ceiling (L : Layout Plane X) {x : X → K} {b : ℝ} (h : ∀ i, c.abv (x i) ≤ b) :
    P.ρ L x ≤ cold v L x * b := by
  have b0 := (c.abv.nonneg _).trans (h (Classical.arbitrary X))
  cases nonempty_fintype X
  exact (P.upper ..).trans
    (mul_le_mul_of_nonneg_left (Place.abvMax_le _ b0 h) (cold_nn ..))

lemma sturdy (L : Layout Plane X) {x : X → K} (hx : NonzeroIntegral x) :
    P.log L x ≤ frost v L x := by
  rw [← Real.exp_le_exp,exp_log _ _ hx.ne,exp_frost _ _ hx.ne]
  simpa using P.ceiling L (fun i => (FinPlace.isIntegral_iff _).mp (hx.int i) c)

omit [Nonempty X] [Nonempty Y] in
lemma log_le {x : X → K} {y : Y → K} (hx : x ≠ 0) (hy : y ≠ 0)
    {a} (h : P.ρ LX x ≤ Real.exp a * P.ρ LY y) :
    P.log LX x ≤ a + P.log LY y := by
  rwa [← Real.exp_le_exp,exp_log _ _ hx,Real.exp_add,exp_log _ _ hy]

end CoefficientWeight

end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

end
end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.FinitePlaceBounds
section

/-!
# Constructing lower bounds at finite places

The closed cone of local coefficient constraints separates from
lower bounds incompatible with the finite-place obstruction. The
resulting local weights satisfy the contraction and addition estimates
used to construct a nonarchimedean thermal price.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

open Tensor Tensor.Flat PeriodRelations OAI.NumberTheory.Transcendence.Schanuel ThermalPrice Places.Coupling
open Arith Filter Topology
open scoped Classical Matrix

variable {K : Subfield ℂ} {v : Profile}
variable {I X Y : Type} {L : Layout Plane X} {s : Finset Plane}

open TensorPrice

variable {LX : Layout Plane X} {LY : Layout Plane Y}
variable [NumberField K] {c : FinPlace K} {u w : ℝ}

/-- Cone of prices in 1/w units. -/

structure Cone (v : Profile) (c : FinPlace K) (w : ℝ) (p : PlaneTensor K → ℝ) : Prop where
  nn (s : _) : 0 ≤ p s
  zero : p 0 = 0
  plus {X : Type} [Fintype X] [Nonempty X] (L : Layout Plane X) (x y : X → K) :
    p (planeTensor L (x + y)) ≤ p (planeTensor L x) + p (planeTensor L y)
  pay {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {L : Layout Plane X} {N : Layout Plane Y} {x y d}
    (h : KernelBound v c L x N y d) :
    p (planeTensor N y) ≤ d ^ w⁻¹ * p (planeTensor L x)
lemma cone_iff {p : PlaneTensor K → ℝ} :
    Cone v c w p ↔ (∀ s, 0 ≤ p s) ∧ p 0 = 0 ∧
      (∀ {X : Type} [Fintype X] [Nonempty X] (L : Layout Plane X) (x y : X → K),
        p (planeTensor L (x+y)) ≤ p (planeTensor L x) + p (planeTensor L y)) ∧
      (∀ {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
       {L : Layout Plane X} {N : Layout Plane Y} {x y d}, KernelBound v c L x N y d →
       p (planeTensor N y) ≤ d ^ w⁻¹ * p (planeTensor L x)) :=
  ⟨fun h => ⟨h.nn, h.zero, @h.plus, @h.pay⟩,
    fun h => ⟨h.1, h.2.1, @h.2.2.1, @h.2.2.2⟩⟩

namespace Cone
variable {p q : PlaneTensor K → ℝ}

lemma add (hp : Cone v c w p) (hq : Cone v c w q) : Cone v c w (p + q) where
  nn _ := add_nonneg (hp.nn _) (hq.nn _)
  zero := by simp [hp.zero, hq.zero]
  plus L x y := by
    simp only [Pi.add_apply]
    exact (add_le_add (hp.plus ..) (hq.plus ..)).trans (add_add_add_comm ..).le
  pay h := by
    simp only [Pi.add_apply, mul_add]
    exact add_le_add (hp.pay h) (hq.pay h)

lemma smul (hp : Cone v c w p) (a : ℝ) (ha : 0 ≤ a) :
    Cone v c w (a • p) where
  nn _ := mul_nonneg ha (hp.nn _)
  zero := by simp [hp.zero]
  plus L x y := by
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hp.plus ..) ha
  pay h := by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left (hp.pay h) ha).trans (mul_left_comm ..).le

lemma shift (hp : Cone v c w p) (s : PlaneTensor K) :
    Cone v c w (p ∘ (· * s)) := by
  induction s using planeTensor_ind with
  | mk L z =>
    refine ⟨fun _ => hp.nn _, by simp [hp.zero], ?_, ?_⟩
    · intro X _ _ N x y
      simp only [Function.comp_apply, ← planeTensor_tmul,
        show tmul (x+y) z = tmul x z + tmul y z from funext fun _ => add_mul ..]
      exact hp.plus ..
    · intro X Y _ _ _ _ _ _ _ _ _ h
      exact hp.pay (h.right L z)

lemma closed (v : Profile) (c : FinPlace K) (w : ℝ) : IsClosed {p | Cone v c w p} := by
  simp only [cone_iff, Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  · exact isClosed_iInter fun _ => isClosed_le continuous_const (continuous_apply _)
  · exact isClosed_eq (continuous_apply _) continuous_const
  all_goals
    repeat' refine isClosed_iInter fun _ => ?_
    apply isClosed_le <;> fun_prop

def cone (v : Profile) (c : FinPlace K) (w : ℝ) : Extract (PlaneTensor K) where
  ok := Cone v c w
  e := 1
  act x y := y * x
  nonneg hp := hp.nn
  smul hp := hp.smul
  add hp hq := hp.add hq
  shift hp := hp.shift
  unit _ _ := congrArg _ (one_mul _)
  commute _ _ _ _ := congrArg _ (mul_right_comm ..)
  bound s := by
    induction s using planeTensor_ind with
    | mk L x => exact ⟨_, fun p hp => hp.pay (.upper _ _ _ _)⟩
  closed := closed ..

lemma find (hp : Cone v c w p) (he : p 1 = 1) (s : PlaneTensor K) :
    ∃ q, Cone v c w q ∧ q 1 = 1 ∧ (∀ x y, q (x*y) = q x * q y) ∧
      ∀ b, q s < b → ∀ᶠ n : ℕ in atTop, p (s ^ n) < b ^ n := by
  let E := cone v c w
  obtain ⟨q,⟨hq,hu⟩,hm,h⟩ := E.find (p := p) ⟨hp,he⟩ s
  refine ⟨q,hq,hu, fun x y => (hm y x).trans (mul_comm ..), ?_⟩
  have iter (n) : (E.act s)^[n] E.e = s ^ n := by
    induction n with
    | zero => rw [pow_zero]; rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ]; rfl
  simpa only [iter] using h

end Cone

namespace Draw

section

variable (v : Profile) (c : FinPlace K) (w : ℝ)
variable (L : Layout Plane X)

def offers (x : X → K) : Set ℝ :=
  {r | ∃ (I : Type) (_ : Fintype I) (y : I → X → K), ∑ i, y i = x ∧
    r = ∑ i, cap v c L (y i) ^ w⁻¹}

def val (x : X → K) := sInf (offers v c w L x)

lemma single (x : X → K) : cap v c L x ^ w⁻¹ ∈ offers v c w L x :=
  ⟨Unit, inferInstance, fun _ => x, by simp, by simp⟩

lemma nonempty (x : X → K) : (offers v c w L x).Nonempty := ⟨_, single ..⟩

variable [Fintype X] [Nonempty X]

lemma lower (x : X → K) : 0 ∈ lowerBounds (offers v c w L x) := by
  rintro _ ⟨I,_,y,_,rfl⟩
  exact Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (cap_nn ..) _

lemma glb (x : X → K) : IsGLB (offers v c w L x) (val v c w L x) :=
  isGLB_csInf (nonempty ..) ⟨_, lower ..⟩

lemma nn (x : X → K) : 0 ≤ val v c w L x := (glb ..).2 (lower ..)

@[simp] lemma zero : val v c w L 0 = 0 := by
  refine le_antisymm ((glb ..).1 ?_) (nn ..)
  exact ⟨Empty,inferInstance,0,by simp,by simp⟩

lemma plus (x y : X → K) :
    val v c w L (x+y) ≤ val v c w L x + val v c w L y := by
  apply ((glb ..).add (glb ..)).2
  rintro _ ⟨_,⟨I,_,z,rfl,rfl⟩,_,⟨J,_,u,rfl,rfl⟩,rfl⟩
  exact (glb ..).1 ⟨I ⊕ J,inferInstance,Sum.elim z u,by simp,by simp⟩

end

lemma par_val (v : Profile) (c : FinPlace K) (hw : 0 < w) :
    val v c w ground 1 = 1 := by
  have unit : c.place.abvMax (1 : Unit → K) = 1 := by
    obtain ⟨i,hi⟩ := c.place.exists_eq_abvMax (Set.finite_range (1 : Unit → K))
    rw [← hi]; exact map_one _
  apply le_antisymm
  · simpa [cap,unit] using (glb ..).1 (single v c w ground 1)
  · apply (glb ..).2
    rintro _ ⟨I,_,y,hy,rfl⟩
    obtain ⟨i,hi⟩ : ∃ i, 1 ≤ c.abv (y i ()) := by
      by_contra! h
      have e : c.abv (∑ i, y i ()) < 1 :=
        Finset.sum_induction _ (fun z => c.abv z < 1)
          (fun _ _ ha hb => (c.isNonarchimedean ..).trans_lt (max_lt ha hb))
          (by simp) (fun i _ => h i)
      rw [← Finset.sum_apply,hy,Pi.one_apply,map_one] at e
      exact lt_irrefl _ e
    refine le_trans ?_ (Finset.single_le_sum
      (fun j _ => Real.rpow_nonneg (cap_nn ..) _) (Finset.mem_univ i))
    have nz : y i ≠ 0 := by rintro hz; norm_num [hz] at hi
    exact Real.one_le_rpow (one_le_mul_of_one_le_of_one_le (cold_one_le v ground nz)
      (hi.trans (c.place.le_abvMax (Set.finite_range _) _))) (by positivity)

variable [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

lemma pay (hw : 0 < w) {x y d} (D : KernelBound v c LY y LX x d) :
    val v c w LX x ≤ d ^ w⁻¹ * val v c w LY y := by
  have dn := D.nn
  apply ((glb ..).mul_left (Real.rpow_nonneg dn _)).2
  rintro _ ⟨_,⟨J,_,z,rfl,rfl⟩,rfl⟩
  obtain ⟨M,a,b,hM,hb,rfl,rfl⟩ := D
  dsimp only
  rw [Matrix.mulVec_sum, Finset.mul_sum]
  refine ((glb ..).1 ⟨J, inferInstance, fun j => M *ᵥ z j, rfl,rfl⟩).trans
    (Finset.sum_le_sum fun j _ => ?_)
  rw [← Real.mul_rpow dn (cap_nn ..)]
  refine Real.rpow_le_rpow (cap_nn ..) ?_ (by positivity)
  unfold cap
  have bp := (c.abv.nonneg _).trans (hb (Classical.arbitrary _) (Classical.arbitrary _))
  have up := mul_nonneg bp (c.place.abvMax_nonneg (z j))
  rw [mul_mul_mul_comm a]
  refine mul_le_mul ((cold_contract ..).trans
    (mul_le_mul_of_nonneg_right hM (cold_nn ..)))
    (Place.abvMax_le _ up (fun i => ?_)) (Place.abvMax_nonneg ..)
    (mul_nonneg ((cold_nn ..).trans hM) (cold_nn ..))
  refine Finset.sum_induction (fun k => M i k * z j k) (fun t => c.abv t ≤ _)
    (fun _ _ h₁ h₂ => (c.isNonarchimedean ..).trans (max_le h₁ h₂))
    (by rw [map_zero]; exact up) (fun k _ => ?_)
  rw [map_mul]
  exact mul_le_mul (hb i k) (c.place.le_abvMax (Set.finite_range _) _) (c.abv.nonneg _) bp

lemma mono (hw : 0 < w) {x : X → K} {y : Y → K} (v : Profile) (c : FinPlace K)
    (e : planeTensor LX x = planeTensor LY y) :
    val v c w LX x ≤ val v c w LY y := by
  rcases Raw.obj_eq.mp e with ⟨f,h,h'⟩ | ⟨hx,hy⟩
  · simpa using pay hw (v := v) (c := c) (x := x) (y := y) (LX := LX) (LY := LY)
      (.pull h h')
  · simp [show x = 0 from hx, show y = 0 from hy]

theorem start (v : Profile) (c : FinPlace K) (hw : 0 < w) :
    ∃ p, Cone v c w p ∧ p 1 = 1 ∧
      ∀ {A : Type} [Fintype A] [Nonempty A] (L : Layout Plane A) (x : A → K),
        p (planeTensor L x) = val v c w L x := by
  have h (s : PlaneTensor K) : ∃ r, ∀ {A : Type} [Fintype A] [Nonempty A]
      (L : Layout Plane A) (x : A → K), s = planeTensor L x → r = val v c w L x := by
    induction s using planeTensor_ind with
    | mk L y =>
      exact ⟨_, fun _ _ e => le_antisymm (mono hw v c e) (mono hw v c e.symm)⟩
  choose p hp using h
  have e {A : Type} [Fintype A] [Nonempty A] (L : Layout Plane A) (x : A → K) :=
    hp _ L x rfl
  refine ⟨p, ⟨?_,?_,?_,?_⟩, ?_, @e⟩
  · intro s
    induction s using planeTensor_ind
    rw [e]; exact nn ..
  · rw [← (planeTensor_zero (LX := ground)).mpr rfl, e, zero]
  · intros; simp only [e]; exact plus ..
  · intros; simp only [e]; exact pay hw ‹_›
  · rw [← planeTensor_ground, e]
    exact par_val _ _ hw

end Draw

lemma Cone.mint {q} (hq : Cone v c w q) (he : q 1 = 1)
    (hm : ∀ s r, q (s*r) = q s * q r) (hw : 0 < w) :
    ∃ P : CoefficientWeight v c, P.HasUniformTriangleBound w ∧ ∀ s, P.val s ^ w⁻¹ = q s := by
  let p (s) := q s ^ w
  have eq (s) : p s ^ w⁻¹ = q s := Real.rpow_rpow_inv (hq.nn s) hw.ne'
  refine ⟨⟨p,{
    nn := fun _ => Real.rpow_nonneg (hq.nn _) _
    zero := by simp [p,hq.zero,Real.zero_rpow hw.ne']
    one := by simp [p,he]
    mul := by intro s r; simp [p,hm,Real.mul_rpow (hq.nn s) (hq.nn r)]
    pay := by
      intro X Y _ _ _ _ L N x y d D
      refine (Real.rpow_le_rpow (hq.nn _) (hq.pay D) hw.le).trans ?_
      rw [Real.mul_rpow (Real.rpow_nonneg D.nn _) (hq.nn _),
        Real.rpow_inv_rpow D.nn hw.ne']
  }⟩, ?_, eq⟩
  intro X _ _ L x y
  let := Fintype.ofFinite X
  change p _ ^ _ ≤ p _ ^ _ + p _ ^ _
  simpa only [eq] using hq.plus L x y

variable [Fintype X] [Nonempty X]

/-- Harvested through powers -/
def Mature (P : CoefficientWeight v c) (w : ℝ) (L : Layout Plane X) (x : X → K) : Prop :=
  ∀ a, P.log L x < a → ∀ᶠ n : ℕ in atTop,
    Draw.val v c w (L.pow n) (tpow x n) < Real.exp (n * a) ^ w⁻¹

lemma draw (v : Profile) (c : FinPlace K) (wp : 0 < w)
    (L : Layout Plane X) {x : X → K} (hx : x ≠ 0) :
    ∃ P : CoefficientWeight v c, P.HasUniformTriangleBound w ∧ Mature P w L x := by
  obtain ⟨p,hp,he,pe⟩ := Draw.start v c wp
  obtain ⟨q,hq,hqe,hqm,high⟩ := hp.find he (planeTensor L x)
  obtain ⟨P,hP,qP⟩ := hq.mint hqe hqm wp
  refine ⟨P,hP, fun a ha => ?_⟩
  have h : q (planeTensor L x) < Real.exp a ^ w⁻¹ := by
    rw [← qP]
    exact Real.rpow_lt_rpow (P.nn _ _) ((P.exp_log L hx).symm.trans_lt (Real.exp_lt_exp.mpr ha))
      (inv_pos.mpr wp)
  filter_upwards [high _ h] with n hn
  rw [← pe, planeTensor_pow, Real.exp_nat_mul, ← Profile.pow_rpow_comm (Real.exp_pos _).le]
  exact hn

lemma extract_low (hL : L.supp ⊆ s) (hw : 0 < v.overhead s)
    {x : X → K} {a b : ℝ}
    (h : Draw.val v c (v.overhead s) L x <
      Real.exp (a + b) ^ (v.overhead s)⁻¹) :
    ∃ y, FinitePlaceNormBound c (x-y) b ∧ cold v L y ≤ Real.exp a := by
  obtain ⟨_,⟨J,_,z,rfl,rfl⟩,_,hz⟩ := (Draw.glb ..).exists_between h
  have piece (x : X → K) : ∃ y, FinitePlaceNormBound c (x-y) b ∧
      cold v L y * Real.exp b ≤ cap v c L x := by
    rcases le_total (Real.exp b) (c.place.abvMax x) with hb|hb
    · exact ⟨x, by rw [sub_self]; exact .zero, mul_le_mul_of_nonneg_left hb (cold_nn ..)⟩
    · refine ⟨0, ?_, by simpa using cap_nn v c L x⟩
      rw [sub_zero]
      exact fun i => (c.place.le_abvMax (Set.finite_range x) i).trans hb
  choose y small cheap using fun j => piece (z j)
  refine ⟨∑ j, y j, ?_, ?_⟩
  · rw [← Finset.sum_sub_distrib]
    exact .sum small
  · rw [← Real.rpow_le_rpow_iff (cold_nn ..) (Real.exp_pos _).le (inv_pos.mpr hw)]
    refine (cold_sum hL hw _).trans ?_
    rw [Real.exp_add,Real.mul_rpow (Real.exp_pos _).le (Real.exp_pos _).le] at hz
    apply le_of_mul_le_mul_right _ (show 0 < Real.exp b ^ (v.overhead s)⁻¹ by positivity)
    rw [Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) hz.le
    rw [← Real.mul_rpow (cold_nn ..) (Real.exp_pos _).le]
    exact Real.rpow_le_rpow (mul_nonneg (cold_nn ..) (Real.exp_pos _).le)
      (cheap j) (by positivity)

abbrev Ledger (v : Profile) (S : Finset (FinPlace K)) :=
  (i : S) → { P : CoefficientWeight v i.val // P.HasTriangleBound }

variable {S : Finset (FinPlace K)}

def leaf (p : Ledger v S) (i : S) : CoefficientWeight v i.val := (p i).val

def excess (L : Layout Plane X) (x : X → K) (a : ℝ) (p : Ledger v S) :=
  a + weightedSum (fun i => (leaf p i).log L x - frost v L x)

lemma solvent [Gauge.ScalarCover.{0}] (hv : Seed v)
    (L : Layout Plane X) {x : X → K} (hx : NonzeroIntegral x) {a : ℝ} (ha : ArchimedeanNormBound x a) :
    ∃ p : Ledger v S, 0 ≤ excess L x a p := by
  obtain ⟨r,s,rs⟩ := exists_pair_ne Plane
  let u := insert r (insert s L.finite_supp.toFinset)
  have hu : 1 < u.card := Finset.one_lt_card.mpr ⟨r,by simp [u],s,by simp [u],rs⟩
  have hL : L.supp ⊆ u := fun i hi => by simp [u,hi]
  have hw := hv.tight.pos hu
  choose P hp hg using fun i : S => draw v i.val hw L hx.ne
  let f (i : S) := (P i).log L x - frost v L x
  let g (δ : ℝ) := a + weightedSum (fun i => f i + 2*δ)
  refine ⟨fun i => ⟨P i,(P i).sharpen hv.tight hw (hp i)⟩, ?_⟩
  change 0 ≤ a + weightedSum f
  suffices 0 ≤ g 0 by simpa [g] using this
  have cont : Continuous g := by unfold g weightedSum; fun_prop
  refine ge_of_tendsto (cont.continuousWithinAt (s := Set.Ioi 0))
    (eventually_nhdsWithin_of_forall fun δ (hd : 0 < δ) => add_weightedSum_nonneg_of_tensorPowerSplitting hv L x hx ha hd (fun i => ?_))

  have h : (P i).log L x < frost v L x - δ + (f i + 2*δ) := by
    unfold f; linarith only [hd]
  filter_upwards [hg i _ h] with n hn
  exact extract_low ((L.supp_pow n).trans hL) hw (by rwa [← mul_add])

end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

end
end
end
