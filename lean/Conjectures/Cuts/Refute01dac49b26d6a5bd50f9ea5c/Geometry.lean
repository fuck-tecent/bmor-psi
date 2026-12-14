import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Clusters
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Order.Filter.Finite
import Mathlib.Algebra.Field.Rat
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Determinant
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.Localization.FractionRing

-- Section Twins
section
/- Rational side products give triangular traces and norms by polarization.
   The ordered point labels need not belong to a fixed quadratic field. -/
noncomputable section
namespace RationalDistance
variable {n : ℕ} {ι K : Type} [Fintype ι] [LinearOrder ι] [Field K] [CharZero K]

structure Twins (z w : ι → K) : Prop extends Regular z w where
  ratSquares : ∀ i j, i ≠ j → ∃ q : ℚ, diff z i j * diff w i j = (q:K)*(q:K)
  transfer : ∀ i j k (r : ℚ), diff z i k = (r:K) * diff z i j →
    diff w i k = (r:K) * diff w i j

lemma Twins.rational {z w : ι → K} (h : Twins z w) (i j : ι) (ne : i ≠ j) :
    ∃ q : ℚ, diff z i j * diff w i j = (q:K) := by
  obtain ⟨r,er⟩ := h.ratSquares i j ne
  exact ⟨r*r,by rw [Rat.cast_mul,er]⟩

structure QuadraticPair (x y : K) : Prop where
  irrational : ∀ r : ℚ, x ≠ (r:K)
  coeff : ∃ s t : ℚ, x+y = (s:K) ∧ x*y = (t:K)

def ratio (z : ι → K) (i j k : ι) := diff z i k / diff z i j

lemma Twins.trianglePair {z w : ι → K} (h : Twins z w)
    (i j k : ι) (d : Dist3 i j k) : QuadraticPair (ratio z i j k) (ratio w i j k) := by
  have a := diff_ne h.left d.1
  have b := diff_ne h.right d.1
  constructor
  · intro r er
    have x : diff z i k = (r:K) * diff z i j := (div_eq_iff a).mp er
    apply h.straight i j k d
    rw [area,x,h.transfer i j k r x]; ring
  · obtain ⟨p,e⟩ := h.rational i j d.1
    obtain ⟨q,f⟩ := h.rational i k d.2.1
    obtain ⟨r,g⟩ := h.rational j k d.2.2
    refine ⟨(p+q-r)/p,q/p,?_,?_⟩
    · rw [ratio,ratio,div_add_div _ _ a b,Rat.cast_div,Rat.cast_sub,Rat.cast_add,← e,← f,← g]
      unfold diff; ring
    · rw [ratio,ratio,div_mul_div_comm,Rat.cast_div,← e,← f]

lemma Twins.variablePair {z w : Fin n → K} (h : Twins (full z) (full w))
    (j : Fin n) : QuadraticPair (z j) (w j) := by
  have d : Dist3 (0 : Label n) (Fin.succ (0 : Fin (n+1))) j.succ.succ :=
    ⟨(Fin.succ_pos _).ne,(Fin.succ_pos _).ne,(Fin.succ_lt_succ_iff.mpr (Fin.succ_pos _)).ne⟩
  have q := h.trianglePair _ _ _ d
  simpa only [ratio,diff,full_var,full_zero,full_one,zero_sub,neg_div_neg_eq,div_one] using q

end RationalDistance
end
end

-- Section Conic
section
/- Elementary geometry in complex coordinates. Vanishing of the 4-point
   determinant gives a center by solving two perpendicular-bisector equations. -/
noncomputable section
namespace RationalDistance
open scoped ComplexConjugate
variable {ι : Type} [Fintype ι] [LinearOrder ι]
def mirror (z : ι → ℂ) := fun i => conj (z i)

def wedge (u v : ℂ) : ℂ := u * conj v - v * conj u
def midpoint (u v : ℂ) := u*v*(conj v-conj u) / wedge u v

lemma wedge_linear {u v : ℂ} (hu : u ≠ 0) (e : wedge u v = 0) :
    ∃ r : ℝ, v = (r:ℂ)*u := by
  have eq : conj (v/u) = v/u := by
    rw [map_div₀,div_eq_div_iff (by simpa using hu) hu,mul_comm]
    exact sub_eq_zero.mp e
  obtain ⟨r,er⟩ := RCLike.conj_eq_iff_real.mp eq
  exact ⟨r,(div_eq_iff hu).mp er⟩

lemma distance_center {u v : ℂ} (h : wedge u v ≠ 0) (w : ℂ)
    (e : w * conj w * wedge u v - w*(conj u * conj v*(u-v)) -
      conj w*(u*v*(conj v - conj u)) = 0) : ‖w-midpoint u v‖ = ‖midpoint u v‖ := by
  let a := midpoint u v
  have ca : conj a = conj u * conj v * (u-v) / wedge u v := by
    unfold a midpoint
    have he : conj (wedge u v) = -wedge u v := by
      unfold wedge
      simp only [map_sub,map_mul,starRingEnd_apply,star_star]
      ring
    rw [map_div₀,he,map_mul,map_mul,map_sub]
    simp only [starRingEnd_apply,star_star]
    rw [div_neg,← neg_div]
    congr 1; ring
  have b : a * wedge u v = u*v*(conj v-conj u) := div_mul_cancel₀ _ h
  have c : conj a * wedge u v = conj u * conj v * (u-v) := by
    rw [ca,div_mul_cancel₀ _ h]
  have eq : (w-a) * conj (w-a) = a*conj a := by
    rw [map_sub]
    apply mul_right_cancel₀ h
    rw [← c,← b] at e
    linear_combination e
  rw [Complex.mul_conj,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq,Complex.ofReal_inj] at eq
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp eq

lemma areaWedge (z : ι → ℂ) (i j k : ι) :
    area z (mirror z) i j k = wedge (z j-z i) (z k-z i) := by
  unfold area diff mirror wedge
  rw [map_sub,map_sub]
  ring

lemma circleDistances (z : ι → ℂ) (i j k l : ι)
    (hs : area z (mirror z) i j k ≠ 0) (eq : circle z (mirror z) i j k l = 0) :
    ∃ a : ℂ, ∃ R : ℝ, ‖z i-a‖ = R ∧ ‖z j-a‖ = R ∧ ‖z k-a‖ = R ∧ ‖z l-a‖ = R := by
  rw [areaWedge] at hs
  let u := z j-z i
  let v := z k-z i
  let w := z l-z i
  let a := midpoint u v
  have ew : w * conj w * wedge u v - w*(conj u * conj v*(u-v)) -
      conj w*(u*v*(conj v - conj u)) = 0 := by
    rw [← eq]
    unfold circle paired diff mirror wedge u v w
    simp only [map_sub]
    ring
  refine ⟨z i + a,‖a‖,by simp,?_,?_,?_⟩
  · rw [← sub_sub]
    exact distance_center hs u (by change _ * _ * wedge u v - _ - _ = 0; unfold wedge; ring)
  · rw [← sub_sub]
    exact distance_center hs v (by change _ * _ * wedge u v - _ - _ = 0; unfold wedge; ring)
  · rw [← sub_sub]; exact distance_center hs w ew

end RationalDistance
end
end

-- Section Plane
section
/- Conversion between the given Euclidean plane and normalized complex coordinates. -/
noncomputable section
namespace RationalDistance
open scoped ComplexConjugate
open Finset

abbrev RPlane := EuclideanSpace ℝ (Fin 2)
def isom : RPlane ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
def project (a b x : RPlane) : ℂ := (isom x-isom a)/(isom b-isom a)

structure Ordinary (S : Finset RPlane) : Prop where
  lines : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
    ¬ Collinear ℝ ({a,b,c} : Set RPlane)
  circles : ∀ Q : Finset RPlane, Q ⊆ S → Q.card = 4 →
    ¬ EuclideanGeometry.Cospherical (Q : Set RPlane)
  distances : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∃ m : ℕ, dist a b = (m:ℝ)

variable {S : Finset RPlane} {a b : RPlane} {ι : Type} [Fintype ι] [LinearOrder ι]
  {z : ι → ℂ} {x : ι → RPlane}

lemma displacement (a b y v : RPlane) :
    project a b y - project a b v = (isom y-isom v)/(isom b-isom a) := by
  unfold project; rw [← sub_div]; ring

lemma projectOne (h : b ≠ a) : project a b b = 1 := div_self (sub_ne_zero.mpr (isom.injective.ne h))
lemma projectZero (a b : RPlane) : project a b a = 0 := by simp [project]

lemma projInjective (h : b ≠ a) : Function.Injective (project a b) := by
  intro y v e
  have he : (isom y-isom v)/(isom b-isom a) = 0 := by rw [← displacement,e,sub_self]
  exact isom.injective (sub_eq_zero.mp ((div_eq_zero_iff.mp he).resolve_right
    (sub_ne_zero.mpr (isom.injective.ne h))))

lemma Ordinary.square_project (g : Ordinary S) (ha : a ∈ S) (hb : b ∈ S) (h : b ≠ a)
    {y v : RPlane} (hy : y ∈ S) (hv : v ∈ S) (hne : y ≠ v) :
    ∃ r : ℚ, (project a b y-project a b v) * (conj (project a b y)-conj (project a b v)) =
      (r:ℂ) * (r:ℂ) := by
  obtain ⟨m,hm⟩ := g.distances _ hy _ hv hne
  obtain ⟨k,hk⟩ := g.distances _ hb _ ha h
  refine ⟨(m:ℚ)/k,?_⟩
  rw [← map_sub,Complex.mul_conj,Complex.normSq_eq_norm_sq,displacement,norm_div,
    ← dist_eq_norm,← dist_eq_norm,isom.isometry.dist_eq,isom.isometry.dist_eq,hm,hk]
  push_cast
  ring

lemma Ordinary.projLine (g : Ordinary S) (h : b ≠ a)
    (hx : Function.Injective x) (mem : ∀ i, x i ∈ S)
    (e : ∀ i, z i = project a b (x i)) (i j k : ι) (d : Dist3 i j k) :
    area z (mirror z) i j k ≠ 0 := by
  intro hz
  rw [areaWedge,e i,e j,e k] at hz
  obtain ⟨r,hr⟩ := wedge_linear
    (sub_ne_zero.mpr ((projInjective h).ne (hx.ne d.1.symm))) hz
  rw [displacement,displacement,← mul_div_assoc] at hr
  have eq := (div_left_inj' (sub_ne_zero.mpr (isom.injective.ne h))).mp hr
  apply g.lines _ (mem i) _ (mem j) _ (mem k) (hx.ne d.1) (hx.ne d.2.1) (hx.ne d.2.2)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨x i,x j-x i,?_⟩
  intro y hy
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
  rcases hy with rfl|rfl|rfl
  · exact ⟨0,by simp⟩
  · exact ⟨1,by simp⟩
  · refine ⟨r,isom.injective ?_⟩
    rw [vadd_eq_add,map_add,map_smul,map_sub,Complex.real_smul]
    exact sub_eq_iff_eq_add.mp eq

lemma Ordinary.projCircle (g : Ordinary S) (h : b ≠ a)
    (hx : Function.Injective x) (mem : ∀ i, x i ∈ S)
    (e : ∀ i, z i = project a b (x i)) (i j k l : ι) (d : Dist4 i j k l) :
    circle z (mirror z) i j k l ≠ 0 := by
  classical
  intro zero
  obtain ⟨c,r,ei,ej,ek,el⟩ := circleDistances z i j k l (g.projLine h hx mem e i j k d.1) zero
  let Q : Finset RPlane := {x i,x j,x k,x l}
  have sub : Q ⊆ S := by
    intro y hy
    simp only [Q,mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl <;> exact mem _
  have card : Q.card = 4 := by
    simp [Q,hx.ne d.1.1,hx.ne d.1.2.1,hx.ne d.1.2.2,hx.ne d.2.1,hx.ne d.2.2.1,hx.ne d.2.2.2]
  let t := isom b-isom a
  have ht : t ≠ 0 := sub_ne_zero.mpr (isom.injective.ne h)
  let o := isom.symm (c*t+isom a)
  have val (s : ι) (he : ‖z s-c‖=r) : dist (x s) o = r*‖t‖ := by
    rw [← isom.isometry.dist_eq,dist_eq_norm,show isom o = c*t+isom a from isom.apply_symm_apply _,
      ← he,← norm_mul,e,sub_mul,show project a b (x s) * t = isom (x s)-isom a from
        div_mul_cancel₀ _ ht]
    congr 1; ring
  apply g.circles Q sub card
  refine ⟨o,r*‖t‖,?_⟩
  intro y hy
  simp only [Q,mem_coe,mem_insert,mem_singleton] at hy
  rcases hy with rfl|rfl|rfl|rfl
  · exact val i ei
  · exact val j ej
  · exact val k ek
  · exact val l el

end RationalDistance
end
end

-- Section Fractions
section
noncomputable section
namespace RationalDistance
open Finset Filter MvPolynomial
variable {n : ℕ} {K : Type} [Field K] [Algebra ℚ K] {B : Type}
variable {F : B → Type} [∀ i, Field (F i)] [∀ i, Algebra ℚ (F i)]

abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℚ

structure FreeTuple (x : Fin n → K) : Prop where
  independent : Function.Injective (aeval (R := ℚ) x)
  generates : ∀ y : K, ∃ P Q : Poly n, Q ≠ 0 ∧ y = aeval x P / aeval x Q

def DenseTuple (u : Filter B) (z : ∀ i, Fin n → F i) : Prop :=
  ∀ P : Poly n, P ≠ 0 → ∀ᶠ i in u, aeval (z i) P ≠ 0

structure Specializes (u : Filter B) (x : Fin n → K) (z : ∀ i, Fin n → F i)
    (E : K → ∀ i, F i) : Prop where
  fractions : ∀ (P Q : Poly n), Q ≠ 0 →
    ∀ᶠ i in u, E (aeval x P / aeval x Q) i = aeval (z i) P / aeval (z i) Q
  zero : ∀ᶠ i in u, E 0 i = 0
  one : ∀ᶠ i in u, E 1 i = 1
  add : ∀ y w, ∀ᶠ i in u, E (y+w) i = E y i + E w i
  mul : ∀ y w, ∀ᶠ i in u, E (y*w) i = E y i * E w i
  sub : ∀ y w, ∀ᶠ i in u, E (y-w) i = E y i - E w i
  inv : ∀ y, y ≠ 0 → ∀ᶠ i in u, E y⁻¹ i = (E y i)⁻¹

variable {u : Filter B} {x : Fin n → K} {z : ∀ i, Fin n → F i} {E : K → ∀ i, F i}

lemma FreeTuple.ne (hx : FreeTuple x) {Q : Poly n} (hQ : Q ≠ 0) :
    aeval x Q ≠ 0 :=
  (map_ne_zero_iff _ hx.independent).mpr hQ

lemma FreeTuple.specialize (hx : FreeTuple x) (hd : DenseTuple u z) :
    ∃ E : K → ∀ i, F i, Specializes u x z E := by
  choose A W ne spec using hx.generates
  let eval (i : B) (P : Poly n) := aeval (z i) P
  let D (y : K) (i : B) := eval i (A y) / eval i (W y)
  have frac (P Q : Poly n) (hQ : Q ≠ 0) :
      ∀ᶠ i in u, D (aeval x P / aeval x Q) i = eval i P / eval i Q := by
    let y : K := aeval x P / aeval x Q
    have a : A y * Q = P * W y := by
      apply hx.independent
      rw [map_mul,map_mul]
      exact (div_eq_div_iff (hx.ne (ne y)) (hx.ne hQ)).mp (spec y).symm
    filter_upwards [hd _ (ne y),hd Q hQ] with i hi hj
    exact (div_eq_div_iff hi hj).mpr (by
      simpa only [map_mul] using congrArg (aeval (z i)) a)
  have zer : ∀ᶠ i in u, D 0 i = 0 := by
    simpa only [eval,map_zero,map_one,div_one] using frac 0 1 one_ne_zero
  have one : ∀ᶠ i in u, D 1 i = 1 := by
    simpa only [eval,map_one,div_one] using frac 1 1 one_ne_zero
  have add (y w : K) : ∀ᶠ i in u, D (y+w) i = D y i + D w i := by
    have eq : y+w = aeval x (A y * W w + W y * A w) / aeval x (W y * W w) := by
      rw [map_add,map_mul,map_mul,map_mul,← div_add_div _ _ (hx.ne (ne y)) (hx.ne (ne w))]
      exact congrArg₂ (· + ·) (spec y) (spec w)
    filter_upwards [frac (A y * W w + W y * A w) _ (mul_ne_zero (ne y) (ne w)),
      hd _ (ne y),hd _ (ne w)] with i hi hy hw
    rw [eq,hi]
    unfold D eval
    rw [map_add,map_mul,map_mul,map_mul,div_add_div _ _ hy hw]
  have mul (y w : K) : ∀ᶠ i in u, D (y*w) i = D y i * D w i := by
    have eq : y*w = aeval x (A y * A w) / aeval x (W y * W w) := by
      rw [map_mul,map_mul,← div_mul_div_comm]
      exact congrArg₂ (· * ·) (spec y) (spec w)
    filter_upwards [frac (A y * A w) _ (mul_ne_zero (ne y) (ne w))] with i hi
    rw [eq,hi]
    unfold D eval
    rw [map_mul,map_mul,div_mul_div_comm]
  refine ⟨D,frac,zer,one,add,mul,?_,?_⟩
  · intro y w
    filter_upwards [add (y-w) w] with i h
    rw [sub_add_cancel] at h
    exact eq_sub_of_add_eq h.symm
  · intro y hy
    filter_upwards [mul y⁻¹ y,one] with i h he
    rw [inv_mul_cancel₀ hy,he] at h
    exact eq_inv_of_mul_eq_one_left h.symm

lemma Specializes.nodes (h : Specializes u x z E) (j : Label n) :
    ∀ᶠ i in u, E (RationalDistance.full x j) i = RationalDistance.full (z i) j := by
  induction j using Fin.cases with
  | zero => exact h.zero
  | succ k =>
    induction k using Fin.cases with
    | zero => exact h.one
    | succ k =>
      simpa only [map_one,div_one,aeval_X,full_var] using h.fractions (X k) 1 one_ne_zero

lemma Specializes.entry (h : Specializes u x z E) (p : Frame n) (j : Fin n) :
    ∀ᶠ i in u, E (frameEntry x p j) i = frameEntry (z i) p j := by
  unfold frameEntry diff
  filter_upwards [h.sub (RationalDistance.full x j.succ.succ)
    (RationalDistance.full x (p.val j.succ.succ)),h.nodes j.succ.succ,h.nodes (p.val j.succ.succ)]
    with i he hv hw
  rw [he,hv,hw]

lemma Specializes.chart (h : Specializes u x z E) (hx : Function.Injective (full x)) :
    ∀ᶠ i in u, ∀ p : Frame n, E (jac x p) i = jac (z i) p ∧
      ∀ j : Fin n, E (frameEntry x p j) i = frameEntry (z i) p j := by
  apply eventually_all.mpr
  intro p
  refine Eventually.and ?_ (eventually_all.mpr (h.entry p))
  have f (s : Finset (Fin n)) : ∀ᶠ i in u,
      E (∏ j ∈ s, (frameEntry x p j)⁻¹) i = ∏ j ∈ s, (frameEntry (z i) p j)⁻¹ := by
    induction s using Finset.induction_on with
    | empty => simpa only [prod_empty] using h.one
    | insert j s hj ih =>
      simp only [prod_insert hj]
      filter_upwards [h.mul (frameEntry x p j)⁻¹ (∏ k ∈ s, (frameEntry x p k)⁻¹),
        h.inv _ (frame_ne hx p j),h.entry p j,ih] with i hm hi he hs
      rw [hm,hi,he,hs]
  exact f univ
lemma Specializes.injective [u.NeBot] (h : Specializes u x z E)
    (hz : ∀ i, Function.Injective (full (z i))) : Function.Injective (full x) := by
  intro j k e
  obtain ⟨i,hj,hk⟩ := ((h.nodes j).and (h.nodes k)).exists
  exact hz i (hj.symm.trans (by rw [e,hk]))

end RationalDistance
end
end

-- Section Avoid
section
/- Simultaneous polynomial avoidance at finitely many labelled points is
   elementary here: the Cartesian grid is in one projection, not the plane. -/
noncomputable section
namespace RationalDistance
open Finset Filter MvPolynomial
variable {n : ℕ} {K : Type} [Field K] [Algebra ℚ K]

def labelPoly (n : ℕ) : Label n → Poly n := Fin.cases 0 (Fin.cases 1 X)

lemma atLabel (z : Fin n → K) (i : Label n) : aeval z (labelPoly n i) = full z i := by
  induction i using Fin.cases with
  | zero => exact map_zero _
  | succ i =>
    induction i using Fin.cases with
    | zero => exact map_one _
    | succ i => exact aeval_X _ _

lemma labelInjective (n : ℕ) : Function.Injective (labelPoly n) := by
  let v (i : Fin n) : ℚ := i.val+2
  have e (i : Label n) : full v i = (i.val:ℚ) := by
    induction i using Fin.cases with
    | zero => simp
    | succ i =>
      induction i using Fin.cases with
      | zero => rw [full_one]; norm_num
      | succ i => rw [full_var]; simp only [v,Fin.val_succ,Nat.cast_add,Nat.cast_one]; ring
  intro i j eq
  have s := congrArg (aeval v) eq
  rw [atLabel,atLabel,e,e] at s
  exact Fin.ext (by exact_mod_cast s)

def exclude (n : ℕ) : Poly n :=
  ∏ i : Label n, ∏ j : Label n, if i = j then 1 else labelPoly n i - labelPoly n j

lemma exclude_ne (n : ℕ) : exclude n ≠ 0 := by
  refine prod_ne_zero_iff.mpr (fun i _ => prod_ne_zero_iff.mpr (fun j _ => ?_))
  by_cases h : i = j
  · rw [if_pos h]; exact one_ne_zero
  · rw [if_neg h]; exact sub_ne_zero.mpr ((labelInjective n).ne h)

lemma atDistinct (z : Fin n → K) (e : aeval z (exclude n) ≠ 0) : Function.Injective (full z) := by
  intro i j eq
  by_contra h
  apply e
  rw [exclude,map_prod]
  refine prod_eq_zero (mem_univ i) ?_
  rw [map_prod]
  refine prod_eq_zero (mem_univ j) ?_
  rw [if_neg h,map_sub,atLabel,atLabel,eq,sub_self]

def gridThreshold (K : Type) [Field K] [Algebra ℚ K] {n : ℕ} (P : Poly n) : ℕ :=
  (MvPolynomial.map (algebraMap ℚ K) (P * exclude n)).totalDegree

lemma chooseGrid (P : Poly n) (hP : P ≠ 0) (S : Finset K) (big : gridThreshold K P < S.card) :
    ∃ z : Fin n → K, (∀ j, z j ∈ S) ∧ Function.Injective (full z) ∧ aeval z P ≠ 0 := by
  let M := MvPolynomial.map (σ:=Fin n) (algebraMap ℚ K)
  let Q := M (P * exclude n)
  have hQ : Q ≠ 0 := (map_ne_zero_iff M
    (MvPolynomial.map_injective _ (algebraMap ℚ K).injective)).mpr (mul_ne_zero hP (exclude_ne _))
  obtain ⟨t,ht,he⟩ := exists_mem_eq_sup Q.support (support_nonempty.mpr hQ)
    (fun u => Finsupp.degree u)
  have eq : Q.totalDegree = t.degree := he
  have hs (j : Fin n) : t j < S.card := by
    refine (Finsupp.le_degree j t).trans_lt ?_
    rw [← eq]; exact big
  obtain ⟨z,hz,h⟩ := combinatorial_nullstellensatz_exists_eval_ne_zero Q t
    (mem_support_iff.mp ht) eq (fun _ => S) hs
  have hh : aeval z (P * exclude n) ≠ 0 := by
    unfold Q M at h
    rw [eval_map] at h
    exact h
  rw [map_mul] at hh
  exact ⟨z,hz,atDistinct z (right_ne_zero_of_mul hh),left_ne_zero_of_mul hh⟩

abbrev Tests (n : ℕ) := Finset {p : Poly n // p ≠ 0}

lemma genericFamily {T : Type} {f g : T → Fin n → K}
    (search : ∀ p : Poly n, p ≠ 0 → ∃ q : T, aeval (f q) p ≠ 0 ∧ aeval (g q) p ≠ 0) :
    ∃ (u : Ultrafilter (Tests n)) (b : Tests n → T),
      DenseTuple u (f ∘ b) ∧ DenseTuple u (g ∘ b) := by
  classical
  have key (s : Tests n) := search (∏ p ∈ s, p.val)
    (prod_ne_zero_iff.mpr (fun p _ => p.property))
  choose b hb using key
  let u : Ultrafilter (Tests n) := Ultrafilter.of atTop
  refine ⟨u,b,?_⟩
  have both (P : Poly n) (hP : P ≠ 0) : ∀ᶠ i in u, aeval (f (b i)) P ≠ 0 ∧ aeval (g (b i)) P ≠ 0 := by
    have e : ∀ᶠ s : Tests n in u, (⟨P,hP⟩ : {p : Poly n // p ≠ 0}) ∈ s :=
      (eventually_finset_mem_atTop _).filter_mono (Ultrafilter.of_le _)
    filter_upwards [e] with i hi
    have h := hb i
    rw [map_prod,map_prod] at h
    exact ⟨prod_ne_zero_iff.mp h.1 _ hi,prod_ne_zero_iff.mp h.2 _ hi⟩
  exact ⟨fun p hp => (both p hp).mono (fun _ h => h.1),fun p hp => (both p hp).mono (fun _ h => h.2)⟩

end RationalDistance
end
end

-- Section PointFamily
section
noncomputable section
namespace RationalDistance
open scoped ComplexConjugate
open Finset Filter MvPolynomial
variable {n : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι]

lemma mirrorFull (z : Fin n → ℂ) : full (mirror z) = mirror (full z) := by
  funext j
  induction j using Fin.cases with
  | zero => exact (map_zero _).symm
  | succ i =>
    induction i using Fin.cases with
    | zero => exact (map_one _).symm
    | succ i => rfl

lemma mirrorEval (z : Fin n → ℂ) (P : Poly n) :
    aeval (mirror z) P = conj (aeval z P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp only [aeval_C,eq_ratCast,map_ratCast]
  | add P Q p q => rw [map_add,map_add,map_add,p,q]
  | mul_X P j p => rw [map_mul,map_mul,map_mul,aeval_X,aeval_X,p]; rfl

lemma Ordinary.projected {S : Finset RPlane} (g : Ordinary S)
    {a b : RPlane} (ha : a ∈ S) (hb : b ∈ S) (h : b ≠ a) {z : ι → ℂ}
    (hz : Function.Injective z) (mem : ∀ i, z i ∈ S.image (project a b)) :
    Twins z (mirror z) := by
  choose x hx eq using (fun i => mem_image.mp (mem i))
  have ix : Function.Injective x := fun i j hij => hz (by rw [← eq i,← eq j,hij])
  have cw : Function.Injective (mirror z) := (starRingEnd ℂ).injective.comp hz
  have sq (i j : ι) (ne : i ≠ j) : ∃ r : ℚ, diff z i j * diff (mirror z) i j = (r:ℂ)*(r:ℂ) := by
    unfold diff mirror
    rw [← eq i,← eq j]
    exact g.square_project ha hb h (hx i) (hx j) (ix.ne ne)
  have e (i : ι) := (eq i).symm
  refine ⟨⟨hz,cw,g.projLine h ix hx e,g.projCircle h ix hx e,?_⟩,?_,?_⟩
  · intro i j ne
    obtain ⟨r,er⟩ := sq i j ne
    have nz := mul_ne_zero (diff_ne hz ne) (diff_ne cw ne)
    rw [er] at nz
    exact ⟨(r:ℂ),left_ne_zero_of_mul nz,er⟩
  · exact sq
  · intro i j k r er
    simpa only [diff,mirror,map_sub,map_mul,map_ratCast] using congrArg (starRingEnd ℂ) er

def UnboundedPlane : Prop := ∀ N : ℕ, ∃ S : Finset RPlane, N < S.card ∧ Ordinary S
abbrev Samples (n : ℕ) := {z : Fin n → ℂ // Twins (full z) (full (mirror z))}

theorem UnboundedPlane.avoid (g : UnboundedPlane) {P : Poly n} (hp : P ≠ 0) :
    ∃ z : Samples n, aeval z.val P ≠ 0 ∧ aeval (mirror z.val) P ≠ 0 := by
  classical
  obtain ⟨S,hS,good⟩ := g (gridThreshold ℂ P+1)
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show 1<S.card by omega)
  let V := S.image (project a b)
  have card : gridThreshold ℂ P < V.card := by
    rw [show V = _ from rfl,card_image_of_injective S (projInjective hab.symm)]
    omega
  obtain ⟨z,hz,inj,ev⟩ := chooseGrid P hp V card
  have inGrid (i : Label n) : full z i ∈ V := by
    induction i using Fin.cases with
    | zero => exact mem_image.mpr ⟨a,ha,projectZero _ _⟩
    | succ i =>
      induction i using Fin.cases with
      | zero => exact mem_image.mpr ⟨b,hb,projectOne hab.symm⟩
      | succ i => exact hz i
  have twins := good.projected ha hb hab.symm inj inGrid
  rw [← mirrorFull] at twins
  exact ⟨⟨z,twins⟩,ev,by change aeval (mirror z) P ≠ 0; rw [mirrorEval]; exact (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr ev⟩

lemma UnboundedPlane.family (u : UnboundedPlane) (n : ℕ) :
    ∃ (f : Ultrafilter (Tests n)) (b : Tests n → Samples n),
      DenseTuple f (fun i => (b i).val) ∧ DenseTuple f (fun i => mirror (b i).val) :=
  genericFamily (f:=fun z : Samples n => z.val) (g:=fun z => mirror z.val)
    (fun _ h => u.avoid h)
end RationalDistance
end
end

-- Section Coordinates
section
/- Polarization over a moving quadratic field. The elementary coordinate
   argument also appears in the public proof of Erdős 212. We need the
   two-dimensionality, uniformly across an entire filter of finite sets. -/
noncomputable section
namespace RationalDistance
open scoped ComplexConjugate IntermediateField
open Module Polynomial
variable {n : ℕ}

lemma rank_two {x : ℂ} (h : QuadraticPair x (conj x)) :
    finrank ℚ ℚ⟮x⟯ = 2 := by
  obtain ⟨s,t,hs,ht⟩ := h.coeff
  let p : Polynomial ℚ := X^2 - (C s * X - C t)
  have mon : p.Monic := monic_X_pow_sub (lt_of_le_of_lt
    ((degree_sub_le _ _).trans (max_le (degree_C_mul_X_le _) (degree_C_le.trans zero_le_one)))
    (by norm_num))
  have ev : aeval x p = 0 := by
    simp only [p,map_sub,map_pow,map_mul,aeval_X,aeval_C,eq_ratCast,← hs,← ht]
    ring
  have int : IsIntegral ℚ x := ⟨p,mon,ev⟩
  let _ : FiniteDimensional ℚ ℚ⟮x⟯ := IntermediateField.adjoin.finiteDimensional int
  have upper : finrank ℚ ℚ⟮x⟯ ≤ 2 := by
    rw [IntermediateField.adjoin.finrank int]
    apply (natDegree_le_of_dvd (minpoly.dvd ℚ x ev) mon.ne_zero).trans
    refine (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_sub_le _ _).trans
      (max_le ((natDegree_mul_le).trans (by simp)) (by simp))))
  have non : finrank ℚ ℚ⟮x⟯ ≠ 1 := by
    intro e
    obtain ⟨r,hr⟩ := IntermediateField.mem_bot.mp
      (IntermediateField.finrank_adjoin_simple_eq_one_iff.mp e)
    exact h.irrational r hr.symm
  have pos : 0 < finrank ℚ ℚ⟮x⟯ := Module.finrank_pos
  omega

lemma Samples.definedOver (z : Samples n) (j : Fin n) :
    ∃ E : IntermediateField ℚ ℂ, finrank ℚ E = 2 ∧
      ∀ i, z.val i ∈ E ∧ conj (z.val i) ∈ E := by
  let x := z.val j
  let E := ℚ⟮x⟯
  have pair : QuadraticPair x (conj x) := z.property.variablePair j
  have nx : conj x ≠ x := by
    have hs := z.property.straight (0 : Label n) (Fin.succ (0 : Fin (n+1))) j.succ.succ
      ⟨(Fin.succ_pos _).ne,(Fin.succ_pos _).ne,(Fin.succ_lt_succ_iff.mpr (Fin.succ_pos _)).ne⟩
    intro h
    apply hs
    simp only [area,diff,full_zero,full_one,full_var,mirror]
    unfold x at h
    rw [h]; ring
  have xr : x ∈ E := IntermediateField.mem_adjoin_simple_self ℚ x
  have r (s : ℚ) : (s:ℂ) ∈ E := by simp
  obtain ⟨p,q,hp,hq⟩ := pair.coeff
  have xc : conj x ∈ E := by
    rw [show conj x = (p:ℂ)-x by linear_combination hp]
    exact E.sub_mem (r p) xr
  refine ⟨E,rank_two pair,?_⟩
  intro i
  by_cases e : i = j
  · subst i; exact ⟨xr,xc⟩
  obtain ⟨s,t,hs,ht⟩ := (z.property.variablePair i).coeff
  obtain ⟨u,hu⟩ := z.property.rational i.succ.succ j.succ.succ (by simpa using e)
  change (z.val i-x) * (conj (z.val i)-conj x) = (u:ℂ) at hu
  change z.val i + conj (z.val i) = (s:ℂ) at hs
  change z.val i * conj (z.val i) = (t:ℂ) at ht
  have hy : z.val i ∈ E := by
    have eq : z.val i = ((t:ℂ)+q-u-s*x)/(conj x-x) := by
      apply (eq_div_iff (sub_ne_zero.mpr nx)).mpr
      rw [← ht,← hq,← hu,← hs]
      ring
    rw [eq]
    exact E.div_mem (E.sub_mem (E.sub_mem (E.add_mem (r t) (r q))
      (r u)) (E.mul_mem (r s) xr)) (E.sub_mem xc xr)
  refine ⟨hy,?_⟩
  rw [show conj (z.val i) = (s:ℂ)-z.val i by linear_combination hs]
  exact E.sub_mem (r s) hy

end RationalDistance
end
end

-- Section Family
section
/- Choose finite, moving quadratic fields before applying the
   bounded-degree Jacobian theorem. Both projections are generic. -/
noncomputable section
namespace RationalDistance
open Filter MvPolynomial Module

lemma descendTwins {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι] [LinearOrder ι]
    (f : K →+* ℂ) (z w : ι → K) (g : Twins (f ∘ z) (f ∘ w)) : Twins z w := by
  have hz : Function.Injective z := fun _ _ e => g.left (congrArg f e)
  have hw : Function.Injective w := fun _ _ e => g.right (congrArg f e)
  have sq (i j : ι) (d : i ≠ j) : ∃ r : ℚ, diff z i j * diff w i j = (r:K)*(r:K) := by
    obtain ⟨r,hr⟩ := g.ratSquares i j d
    refine ⟨r,f.injective ?_⟩
    simp only [map_mul,diff,map_sub,map_ratCast]
    exact hr
  refine ⟨⟨hz,hw,?_,?_,?_⟩,sq,?_⟩
  · intro i j k d e
    apply g.straight _ _ _ d
    simpa only [area,diff,map_sub,map_mul,map_zero,Function.comp_apply] using congrArg f e
  · intro i j k l d e
    apply g.round _ _ _ _ d
    simpa only [circle,paired,diff,map_sub,map_mul,map_zero,Function.comp_apply] using congrArg f e
  · intro i j d
    obtain ⟨r,hr⟩ := sq i j d
    have ne := mul_ne_zero (diff_ne hz d) (diff_ne hw d)
    rw [hr] at ne
    exact ⟨_,left_ne_zero_of_mul ne,hr⟩
  · intro i j k r e
    apply f.injective
    simp only [diff,map_sub,map_mul,map_ratCast]
    apply g.transfer i j k r
    simpa only [diff,map_sub,map_mul,map_ratCast,Function.comp_apply] using congrArg f e

structure GenericSet (n : ℕ) where
  u : Ultrafilter (Tests n)
  fields : Tests n → IntermediateField ℚ ℂ
  dim : ∀ i, finrank ℚ (fields i) = 2
  z : ∀ i, Fin n → fields i
  w : ∀ i, Fin n → fields i
  good : ∀ i, Twins (full (z i)) (full (w i))
  primary : DenseTuple u z
  dual : DenseTuple u w

lemma GenericSet.nf {n : ℕ} (b : GenericSet n) (i : Tests n) : NumberField (b.fields i) := by
  letI : FiniteDimensional ℚ (b.fields i) :=
    FiniteDimensional.of_finrank_pos (by rw [b.dim]; decide)
  exact NumberField.mk

lemma mapFull {K : Type} [Field K] {n : ℕ} (f : K →+* ℂ) (z : Fin n → K) :
    f ∘ (full z) = full (f ∘ z) := by
  funext i
  induction i using Fin.cases with
  | zero => exact map_zero _
  | succ i =>
    induction i using Fin.cases with
    | zero => exact map_one _
    | succ i => rfl

lemma UnboundedPlane.generic (g : UnboundedPlane) {n : ℕ} (j : Fin n) :
    Nonempty (GenericSet n) := by
  obtain ⟨u,b,hz,hw⟩ := g.family n
  choose E he hm using (fun i => (b i).definedOver j)
  let z (i : Tests n) (a : Fin n) : E i := ⟨(b i).val a,(hm i a).1⟩
  let w (i : Tests n) (a : Fin n) : E i := ⟨mirror (b i).val a,(hm i a).2⟩
  refine ⟨⟨u,E,he,z,w,?_,?_,?_⟩⟩
  · intro i
    apply descendTwins (E i).val.toRingHom
    rw [mapFull,mapFull]
    exact (b i).property
  · intro P hp
    filter_upwards [hz P hp] with i hi
    intro zero
    have ev := congrArg (E i).val zero
    rw [comp_aeval_apply,map_zero] at ev
    exact hi ev
  · intro P hp
    filter_upwards [hw P hp] with i hi
    intro zero
    have ev := congrArg (E i).val zero
    rw [comp_aeval_apply,map_zero] at ev
    exact hi ev

end RationalDistance
end
end

-- Section EvalHeight
section
/- Height growth of a specialization, without uniform constants depending on
   the nonzero values of a polynomial. Only one polynomial at a time is fixed. -/
noncomputable section
namespace RationalDistance
open MvPolynomial Filter
variable {n : ℕ} {K : Type} [Field K] [Algebra ℚ K] {B : Type}
  {F : B → Type} [∀ i, Field (F i)] [∀ i, Algebra ℚ (F i)]
  {u : Filter B} {x : Fin n → K} {z : ∀ i, Fin n → F i} {E : K → ∀ i, F i}
  {h : ∀ i, F i → ℝ} {H : B → ℝ}

structure HeightRules (h : ∀ i, F i → ℝ) (c : ℝ) : Prop where
  add : ∀ i p q, h i (p+q) ≤ h i p + h i q + c
  mul : ∀ i p q, h i (p*q) ≤ h i p + h i q
  div : ∀ i p q, h i (p/q) ≤ h i p + h i q
  rat : ∀ r : ℚ, ∃ M : ℝ, ∀ i, h i (algebraMap ℚ (F i) r) ≤ M

variable {c : ℝ}

def controlled (u : Filter B) (H : B → ℝ) (h : ∀ i, F i → ℝ) (Y : ∀ i, F i) : Prop :=
  ∃ C : ℝ, ∀ᶠ i in u, h i (Y i) ≤ C * H i

lemma HeightRules.poly (g : HeightRules h c) (hlim : Tendsto H u atTop)
    (hz : ∀ i j, h i (z i j) ≤ H i) (P : Poly n) :
    controlled u H h (fun i => aeval (z i) P) := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    obtain ⟨M,bnd⟩ := g.rat r
    refine ⟨1,?_⟩
    filter_upwards [hlim.eventually (eventually_ge_atTop M)] with i hi
    rw [one_mul,aeval_C]
    exact (bnd i).trans hi
  | add P Q hp hq =>
    obtain ⟨p,ep⟩ := hp
    obtain ⟨q,eq⟩ := hq
    refine ⟨p+q+1,?_⟩
    filter_upwards [ep,eq,hlim.eventually (eventually_ge_atTop c)] with i hi hj hc
    rw [map_add]
    exact (g.add _ _ _).trans (by linarith only [hi,hj,hc])
  | mul_X P j hp =>
    obtain ⟨p,ep⟩ := hp
    refine ⟨p+1,?_⟩
    filter_upwards [ep] with i hi
    rw [map_mul,aeval_X]
    exact (g.mul _ _ _).trans (by linarith only [hi,hz i j])

lemma HeightRules.frac (g : HeightRules h c) (hlim : Tendsto H u atTop)
    (hz : ∀ i j, h i (z i j) ≤ H i) (hx : FreeTuple x) (e : Specializes u x z E)
    (a : K) : ∃ C : ℝ, ∀ᶠ i in u, h i (E a i) ≤ C*H i := by
  obtain ⟨P,Q,hQ,rfl⟩ := hx.generates a
  obtain ⟨p,ep⟩ := g.poly hlim hz P
  obtain ⟨q,eq⟩ := g.poly hlim hz Q
  refine ⟨p+q,?_⟩
  filter_upwards [ep,eq,e.fractions P Q hQ] with i hi hj e
  rw [e,add_mul]
  exact (g.div _ _ _).trans (add_le_add hi hj)
end RationalDistance
end
end

-- Section QuadBasis
section
noncomputable section
namespace RationalDistance
open Module Polynomial
variable {K : Type} [Field K] [CharZero K]

lemma clearDen {x y : K} {s t : ℚ} (e : x+y = (s:K)) (f : x*y = (t:K)) :
    IsIntegral ℤ (((s.den * t.den : ℕ) : K) * x) := by
  let d := s.den * t.den
  let a : ℤ := s.num*t.den
  let b : ℤ := t.num*s.den*d
  have num (r : ℚ) : (r:K)*(r.den:K) = r.num := by
    rw [Rat.cast_def,div_mul_cancel₀ _ (by exact_mod_cast r.den_ne_zero)]
  have ha : (a:K) = (s:K)*(d:K) := by
    simp only [a,d,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,← num s,mul_assoc]
  have hb : (b:K) = (t:K)*(d:K)^2 := by
    simp only [b,d,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,← num t]
    ring
  refine ⟨X^2-(C a*X-C b),monic_X_pow_sub ?_,?_⟩
  · exact lt_of_le_of_lt ((degree_sub_le _ _).trans
      (max_le (degree_C_mul_X_le _) (degree_C_le.trans zero_le_one))) (by norm_num)
  · change aeval ((d:K)*x) (X^2-(C a*X-C b)) = 0
    rw [map_sub,map_pow,map_sub,map_mul,aeval_X,aeval_C,aeval_C]
    change ((d:K) * x)^2 - ((a:K) * ((d:K) * x) - (b:K)) = 0
    rw [ha,hb,← e,← f]
    ring

lemma basisTwo {x : K} (irr : ∀ r : ℚ, x ≠ (r:K)) {d : ℕ} (hd : d ≠ 0)
    (dim : finrank ℚ K = 2) :
    ∃ b : Basis (Fin (finrank ℚ K)) ℚ K, ∀ i, b i = (d:K)*x ∨ b i = 1 := by
  let v : Fin 2 → K := ![(d:K)*x,1]
  have li : LinearIndependent ℚ v := by
    apply linearIndependent_fin2.mpr
    refine ⟨one_ne_zero,?_⟩
    intro r er
    change r • (1:K) = (d:K) * x at er
    rw [Algebra.smul_def,mul_one] at er
    apply irr (r/d)
    rw [Rat.cast_div,Rat.cast_natCast,eq_div_iff (by exact_mod_cast hd),mul_comm]
    exact er.symm
  have hcard : Fintype.card (Fin 2) = finrank ℚ K := (Fintype.card_fin 2).trans dim.symm
  let b := basisOfLinearIndependentOfCardEqFinrank li hcard
  refine ⟨b.reindex (finCongr dim.symm),?_⟩
  intro i
  have vv (j : Fin 2) : v j = (d:K)*x ∨ v j = 1 := by
    induction j using Fin.cases with
    | zero => exact Or.inl rfl
    | succ j =>
      rw [Subsingleton.elim j 0]
      exact Or.inr rfl
  rw [Basis.reindex_apply]
  simp only [b,coe_basisOfLinearIndependentOfCardEqFinrank]
  exact vv _

end RationalDistance
end
end

-- Section ChartDet
section
/- Every labelled decreasing forest is a valid logarithmic chart on affine n-space. -/
noncomputable section
namespace RationalDistance
open Finset Module KaehlerDifferential
variable {n : ℕ} {K : Type} [Field K] [Algebra ℚ K]

theorem detJac (x : Fin n → K) (b : Basis (Fin n) K Ω[K⁄ℚ])
    (hb : ∀ i, b i = D ℚ K (x i)) (p : Frame n) :
    jac x p = b.det (fun j => (frameEntry x p j)⁻¹ • D ℚ K (frameEntry x p j)) := by
  have under (i : Fin n) (y : Label n) (hy : y < i.succ.succ) :
      b.repr (D ℚ K (full x y)) i = 0 := by
    induction y using Fin.cases with
    | zero => simp
    | succ z =>
      induction z using Fin.cases with
      | zero => rw [full_one,Derivation.map_one_eq_zero,map_zero,Finsupp.zero_apply]
      | succ j =>
        have hj : j < i := Fin.succ_lt_succ_iff.mp (Fin.succ_lt_succ_iff.mp hy)
        rw [full_var,← hb,b.repr_self_apply,if_neg hj.ne]
  let M := b.toMatrix (fun j => (frameEntry x p j)⁻¹ • D ℚ K (frameEntry x p j))
  have part (i j : Fin n) (e : j ≤ i) :
      M i j = (frameEntry x p j)⁻¹ * (if j = i then 1 else 0) := by
    have h : p.val j.succ.succ < i.succ.succ :=
      lt_of_lt_of_le (p.property.2 j.succ) (Fin.succ_le_succ_iff.mpr (Fin.succ_le_succ_iff.mpr e))
    have sub : D ℚ K (frameEntry x p j) = b j - D ℚ K (full x (p.val j.succ.succ)) := by
      rw [frameEntry,diff,map_sub,full_var,hb]
    rw [show M i j = _ from b.toMatrix_apply _ i j,map_smul,sub,map_sub,
      Finsupp.smul_apply,Finsupp.sub_apply,smul_eq_mul,b.repr_self_apply,under i _ h,sub_zero]
  have upper : M.IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    rw [part i j hij.le,if_neg hij.ne,mul_zero]
  rw [b.det_apply,Matrix.det_of_isUpperTriangular upper]
  exact prod_congr rfl (fun j _ => by rw [part j j le_rfl,if_pos rfl,mul_one])

end RationalDistance
end
end

-- Section GenericField
section
noncomputable section
namespace RationalDistance
open MvPolynomial
variable {n : ℕ} {K : Type} [Field K] [Algebra ℚ K] {x : Fin n → K}

lemma val_adjoin (x : Fin n → K) (P : Poly n) :
    aeval x P ∈ Algebra.adjoin ℚ (Set.range x) := by
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨P,rfl⟩

lemma FreeTuple.essential (h : FreeTuple x) : Algebra.EssFiniteType ℚ K := by
  classical
  rw [Algebra.essFiniteType_iff]
  refine ⟨Finset.univ.image x,?_⟩
  rw [Finset.coe_image,Finset.coe_univ,Set.image_univ]
  intro y
  obtain ⟨P,Q,hQ,e⟩ := h.generates y
  exact ⟨aeval x Q,val_adjoin x Q,isUnit_iff_ne_zero.mpr (h.ne hQ),by
    rw [e,div_mul_cancel₀ _ (h.ne hQ)]; exact val_adjoin x P⟩

lemma FreeTuple.basis (h : FreeTuple x) : IsTranscendenceBasis ℚ x := by
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
  refine ⟨algebraicIndependent_iff_injective_aeval.mpr h.independent,⟨?_⟩⟩
  intro y
  obtain ⟨P,Q,hQ,eq⟩ := h.generates y
  let S := Algebra.adjoin ℚ (Set.range x)
  let p : S := ⟨aeval x P,val_adjoin x P⟩
  let q : S := ⟨aeval x Q,val_adjoin x Q⟩
  refine ⟨Polynomial.X * Polynomial.C q - Polynomial.C p,?_,?_⟩
  · intro e
    have a := congrArg (fun f : Polynomial S => f.coeff 1) e
    simp at a
    exact h.ne hQ (congrArg (fun t : S => (t:K)) a)
  · rw [map_sub,map_mul,Polynomial.aeval_X,Polynomial.aeval_C,Polynomial.aeval_C,sub_eq_zero]
    exact (div_eq_iff (h.ne hQ)).mp eq.symm |>.symm

abbrev Func (n : ℕ) := FractionRing (Poly n)
def generators (n : ℕ) : Fin n → Func n := algebraMap (Poly n) (Func n) ∘ X

lemma generic_free (n : ℕ) : FreeTuple (generators n) := by
  let ρ := IsScalarTower.toAlgHom ℚ (Poly n) (Func n)
  have e : aeval (R:=ℚ) (generators n) = ρ := (aeval_unique ρ).symm
  constructor
  · rw [e]
    exact IsFractionRing.injective _ _
  · intro y
    obtain ⟨P,Q,hQ,e'⟩ := IsFractionRing.div_surjective (Poly n) y
    exact ⟨P,Q,nonZeroDivisors.ne_zero hQ,by rw [e]; exact e'.symm⟩

end RationalDistance
end
end

-- Section Escape
section
/- Since every coordinate has degree two, finitely many rational traces and
   norms would force a polynomial relation. No uniform field cutoff is used. -/
noncomputable section
namespace RationalDistance
open Finset Filter MvPolynomial
variable {n : ℕ} {B : Type} {F : B → Type} [∀ i, Field (F i)] [∀ i, CharZero (F i)]
  {u : Filter B} {z w : ∀ i, Fin n → F i}
  {h : ∀ i, F i → ℝ} {H : B → ℝ} {c : ℝ}

def quadraticTest (j : Fin n) (s t : ℚ) : Poly n := X j ^ 2 - C s * X j + C t

lemma quadraticTest_ne (j : Fin n) (s t : ℚ) : quadraticTest j s t ≠ 0 := by
  intro e
  have ev (r : ℚ) : r^2 - s*r + t = 0 := by
    simpa only [quadraticTest,map_add,map_sub,map_pow,map_mul,eval_X,eval_C,map_zero] using
      congrArg (eval (fun _ => r)) e
  linarith only [ev 0,ev 1,ev (-1)]

lemma DenseTuple.escape (hz : DenseTuple u z) (hw : ∀ i, Twins (full (z i)) (full (w i)))
    (j : Fin n) (g : HeightRules h c) (hc : 0 ≤ c)
    (cut : ∀ M : ℝ, ∃ S : Finset ℚ, ∀ i r, h i (r:ℚ) ≤ M → r ∈ S)
    (sm : ∀ i, h i (z i j) + h i (w i j) ≤ H i) :
    Tendsto H u atTop := by
  refine tendsto_atTop.mpr ?_
  intro N
  obtain ⟨S,small⟩ := cut (N+c)
  have all : ∀ᶠ i in u, ∀ s ∈ S, ∀ t ∈ S,
      aeval (z i) (quadraticTest j s t) ≠ 0 :=
    (eventually_all_finset _).mpr (fun s _ =>
      (eventually_all_finset _).mpr (fun t _ => hz _ (quadraticTest_ne j s t)))
  filter_upwards [all] with i hi
  by_contra! lt
  obtain ⟨s,t,e,f⟩ := ((hw i).variablePair j).coeff
  have hs : s ∈ S := small i s (by
    rw [← e]; exact (g.add _ _ _).trans (by linarith only [sm i,lt]))
  have ht : t ∈ S := small i t (by
    rw [← f]; exact (g.mul _ _ _).trans (by linarith only [sm i,lt,hc]))
  apply hi s hs t ht
  rw [quadraticTest,map_add,map_sub,map_pow,map_mul,aeval_X,aeval_C,aeval_C]
  change z i j ^ 2 - (s:F i)*z i j + (t:F i) = 0
  rw [← e,← f]; ring

end RationalDistance
end
end
