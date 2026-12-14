import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part034Game
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part053CoeffsSubring
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part069Connectivity
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part062HeightScale
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part000Arcs
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part057Measurement
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part011JetSpan
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part014Plane

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Arith.Diophantine.Ultra
section

/-!
# Ultrafilter test polynomials

If an integer polynomial approximation bound as in P1 eq:intro-height fails,
one can choose a scale tending to infinity such that a polynomial with light
coefficients has a tiny but nonvanishing evaluation.

We use polynomials with coefficients in a subring of the sequence ring.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.ExpScale

variable {ι : Type*} (s : ExpScale ι)

/-- Light sequences with values in a fixed field (of algebraic numbers). -/
def lightRing (F : IntermediateField ℚ ℂ) [Algebra.IsAlgebraic ℚ F] :
    Subring (ι → ℂ) := {
  carrier := {x | s.OfLight F x}
  , add_mem' := OfLight.add
  mul_mem' := OfLight.mul
  neg_mem' := OfLight.neg
  zero_mem' := s.ofLight_const (zero_mem F)
  one_mem' := s.ofLight_const (one_mem F) }

variable (F : IntermediateField ℚ ℂ) [Algebra.IsAlgebraic ℚ F]

lemma mem_lightRing {x : ι → ℂ} : x ∈ s.lightRing F ↔ s.OfLight F x := Iff.rfl

/-- Specialize the sequence. -/
def lightSpec (i : ι) : s.lightRing F →+* ℂ :=
  (Pi.evalRingHom _ i).comp (s.lightRing F).subtype

lemma lightSpec_light (x : s.lightRing F) : s.OfLight F (fun i ↦ s.lightSpec F i x) := x.2

end OAI.NumberTheory.Transcendence.ExpScale

namespace MvPolynomial

/-- Lift a family of polynomials through a family of ring homomorphisms. -/
lemma exists_map_family {ι σ R S : Type*} [Finite σ] [CommSemiring R] [CommSemiring S]
    (f : ι → R →+* S) (p : ι → MvPolynomial σ S)
    (d : ℕ) (hd : ∀ i, (p i).totalDegree ≤ d)
    (hc : ∀ e, ∃ c : R, ∀ i, f i c = coeff e (p i)) :
    ∃ q : MvPolynomial σ R, q.totalDegree ≤ d ∧ ∀ i, map (f i) q = p i := by
  classical
  choose c hc using hc
  let t : Finset (σ →₀ ℕ) := (Finsupp.finite_of_degree_le d).toFinset
  refine ⟨∑ e ∈ t, monomial e (c e), ?_, ?_⟩
  · refine totalDegree_le_iff.mpr fun a ha ↦ ?_
    obtain ⟨e, he, hae⟩ := mem_support_sum ha
    rw [eq_of_mem_support_monomial hae]
    exact (Finsupp.finite_of_degree_le d).mem_toFinset.mp he
  · intro i
    simp only [map_sum, map_monomial, hc]
    exact (as_sum_of_support_subset (p := p i) (s := t) fun e he ↦
      (Finsupp.finite_of_degree_le d).mem_toFinset.mpr (totalDegree_le_iff.mp (hd i) e he)).symm

end MvPolynomial

namespace OAI.NumberTheory.Transcendence.Arith

open MvPolynomial Real Filter

variable {σ : Type*} {x : σ → ℂ}

/-- Failure produces a sequence of nonzero evaluations with arbitrarily rapid
decay relative to some scale tending to infinity. No need to prune bounded
heights first; one can enlarge the scale. -/
lemma failure_sequence (hx : ¬ HasFiniteIntMeasure x) :
    ∃ (d : ℕ) (h : ℕ → ℕ) (p : ℕ → MvPolynomial σ ℤ), ∀ n,
      n < h n ∧ (p n).totalDegree ≤ d ∧
      (∀ i, ‖coeff i (p n)‖ ≤ Real.exp (h n)) ∧ aeval x (p n) ≠ 0 ∧
      ‖aeval x (p n)‖ ≤ Real.exp (-(n : ℝ) * h n) := by
  unfold HasFiniteIntMeasure at hx
  push Not at hx
  obtain ⟨d, hd⟩ := hx
  refine ⟨d, ?_⟩
  suffices ∀ n : ℕ, ∃ (h : ℕ) (p : MvPolynomial σ ℤ),
      n < h ∧ p.totalDegree ≤ d ∧
      (∀ i, ‖coeff i p‖ ≤ Real.exp h) ∧ aeval x p ≠ 0 ∧
      ‖aeval x p‖ ≤ Real.exp (-(n : ℝ) * h) by
    choose h p hp using this
    exact ⟨h, p, hp⟩
  intro n
  let a : ℝ := 1 + ((n : ℝ) + 2) / Real.log 2
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨H,hH,p,hpd,hpc,hpn,hlt⟩ := hd (((n : ℝ) + 1) * a) (by positivity)
  change (2 : ℝ) ≤ H at hH
  have ht : 0 < H := (by norm_num : (0 : ℝ) < 2).trans_le hH
  have hl' : Real.log 2 ≤ Real.log H := Real.log_le_log (by norm_num) hH

  let h := ⌈Real.log H + n + 1⌉₊
  have low : Real.log H + n + 1 ≤ h := Nat.le_ceil _
  have high : (h : ℝ) ≤ a * Real.log H := calc
    _ ≤ Real.log H + n + 1 + 1 := (Nat.ceil_lt_add_one (by linarith)).le
    _ = Real.log H + ((n : ℝ)+2) / Real.log 2 * Real.log 2 := by
      rw [div_mul_cancel₀ _ hl.ne']
      ring
    _ ≤ _ := by
      unfold a
      rw [add_mul, one_mul]
      gcongr
  refine ⟨h, p, Nat.cast_lt (α := ℝ) |>.mp (by linarith), hpd, ?_, hpn, hlt.le.trans ?_⟩
  · intro i
    exact (hpc i).trans ((Real.log_le_iff_le_exp ht).mp (by linarith))
  · rw [Real.rpow_def_of_pos ht, Real.exp_le_exp, mul_neg, neg_mul,
      neg_le_neg_iff, mul_comm (Real.log H), mul_assoc]
    exact mul_le_mul (by linarith) high (by positivity) (by positivity)

lemma td_map_le {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (p : MvPolynomial σ R) : (map f p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset ..)

/-- A light test polynomial witnessing failure. -/
def TinyTest (x : σ → ℂ) (F : IntermediateField ℚ ℂ) [Algebra.IsAlgebraic ℚ F]
    (s : ExpScale ℕ) : Prop :=
  ∃ q : MvPolynomial σ (s.lightRing F),
    (s.Tiny fun n ↦ eval₂ (s.lightSpec F n) x q) ∧
      ∀ n, eval₂ (s.lightSpec F n) x q ≠ 0

variable [Finite σ] (F : IntermediateField ℚ ℂ) [Algebra.IsAlgebraic ℚ F]

lemma exists_tinyTest_sequence (hx : ¬ HasFiniteIntMeasure x) :
    ∃ h : ℕ → ℕ, (∀ n, 0 < h n) ∧ Tendsto h atTop atTop ∧
      ∀ s : ExpScale ℕ, (s.U : Filter ℕ) ≤ atTop → (∀ n, s.B n = h n) →
        TinyTest x F s := by
  obtain ⟨d, h, p, hp⟩ := failure_sequence hx
  refine ⟨h, fun n ↦ Nat.zero_le n |>.trans_lt (hp n).1,
    tendsto_atTop_mono (fun n ↦ (hp n).1.le) tendsto_id, fun s hs he ↦ ?_⟩
  let p' (n : ℕ) := map (algebraMap ℤ ℂ) (p n)
  have hcoeff e : (fun n ↦ coeff e (p' n)) ∈ s.lightRing F := by
    simp only [p', coeff_map]

    refine ⟨fun _ ↦ F.intCast_mem _, s.heightO_iff.mpr ⟨1, zero_lt_one, .of_forall fun n ↦ ?_⟩⟩
    change height ((coeff e (p n) : ℤ) : ℂ) ≤ _
    rw [height_intCast, Real.log_le_iff_le_exp (by positivity), one_mul, he]
    exact max_le (Real.one_le_exp (by positivity)) ((hp n).2.2.1 e)
  obtain ⟨q, _, hq⟩ := exists_map_family (s.lightSpec F) p' d
    (fun n ↦ (td_map_le _ _).trans (hp n).2.1)
    (fun e ↦ ⟨⟨_, hcoeff e⟩, fun _ ↦ rfl⟩)
  have eq (n) : eval₂ (s.lightSpec F n) x q = aeval x (p n) := by
    rw [← eval_map, hq, aeval_def, ← eval_map]
  refine ⟨q, s.tiny_iff.mpr (fun c ↦ ?_), fun n ↦ eq n ▸ (hp n).2.2.2.1⟩
  filter_upwards [(tendsto_natCast_atTop_atTop.mono_left hs).eventually
    (eventually_ge_atTop c)] with n hn
  rw [eq, he]
  exact (hp n).2.2.2.2.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hn) (by positivity)))

lemma exists_tinyTest (hx : ¬ HasFiniteIntMeasure x) : ∃ s, TinyTest x F s := by
  obtain ⟨h, _, ht, hh⟩ := exists_tinyTest_sequence F hx
  exact ⟨⟨_, _, tendsto_natCast_atTop_atTop.comp (ht.mono_left (Ultrafilter.of_le _))⟩,
    hh _ (Ultrafilter.of_le _) (fun _ ↦ rfl)⟩

end OAI.NumberTheory.Transcendence.Arith

end
end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.LocalJets.ResidueFields
section

/-!
# Residue fields of ultrafilter growth rings

For a logarithmic scale tending to infinity, the moderately growing germs
form a valuation ring whose residue field quotients by rapidly decaying germs.
The subexponentially growing germs form the valuation ring for the second
residue field. The corresponding places send a matrix entrywise to its
residue and commute with the matrix operations used below.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LocalJets
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags RZ

section

/-! ## Some place API -/

section

variable {F G ι : Type*} [Field F] [Field G] (p : Place F G)
variable {x : F}

lemma maps_zero_iff_inv_notMem (hx : x ≠ 0) :
    p.Maps x 0 ↔ x⁻¹ ∉ p.dom := by
  constructor
  · rintro h ⟨y, hy⟩
    apply hy.not_inv_zero (inv_ne_zero hx)
    rwa [inv_inv]
  · intro h
    simpa only [Place.Maps, inv_inv] using (p.complete x⁻¹).resolve_left h

lemma nonzero_of_inv_mem {y : G} (h : p.Maps x y) (hx : x ≠ 0)
    (hd : x⁻¹ ∈ p.dom) : y ≠ 0 :=
  fun e => (maps_zero_iff_inv_notMem p hx).mp (e ▸ h) hd

lemma maps_natCast (n : ℕ) : p.Maps n n := natCast_mem p.graph n

lemma maps_intCast (n : ℤ) : p.Maps n n := intCast_mem p.graph n

lemma maps_ratCast [CharZero G] (q : ℚ) : p.Maps q q := by
  rw [Rat.cast_def, Rat.cast_def, div_eq_mul_inv, div_eq_mul_inv]
  exact (maps_intCast p q.num).mul ((maps_natCast p q.den).inv (Nat.cast_ne_zero.mpr q.den_nz))

lemma maps_prod {s : Finset ι} {x : ι → F} {y : ι → G}
    (h : ∀ i ∈ s, p.Maps (x i) (y i)) :
    p.Maps (∏ i ∈ s, x i) (∏ i ∈ s, y i) := by
  rw [Place.Maps, prod_mk_prod]
  exact p.graph.prod_mem h

lemma maps_of_difference {w : F} {y : G}
    (h : p.Maps x y) (k : p.Maps (w - x) 0) : p.Maps w y := by
  simpa only [sub_add_cancel, zero_add] using k.add h

open IsLocalRing

private lemma res_surj (V : ValuationSubring F) (y : ResidueField V) :
    ∃ x, (Place.res V).Maps x y := by
  obtain ⟨x, rfl⟩ := residue_surjective y
  exact ⟨x, (Place.ofValuation_maps _).mpr ⟨x.property, rfl⟩⟩

end

/-! ## Growth places

Places from the growth valuation rings of complex ultrafilter germs.
-/

section

variable {ι : Type*} {u : Ultrafilter ι} (r : LogScale u) {x : UltraGerm u ℂ}

private def mildRing : ValuationSubring (UltraGerm u ℂ) where
  toSubring := r.mildRing
  mem_or_inv_mem' x := by
    change r.Mild x ∨ r.Mild x⁻¹
    by_cases hx : x = 0
    · exact .inl (hx ▸ r.good_zero)
    exact or_iff_not_imp_right.mpr fun h => ((r.tiny_iff_not_mild_inv hx).mpr h).isMild

private def subRing : ValuationSubring (UltraGerm u ℂ) where
  toSubring := r.subRing
  mem_or_inv_mem' x := by
    change r.Sub x ∨ r.Sub x⁻¹
    by_cases hx : x = 0
    · exact .inl (hx ▸ r.good_zero)
    exact or_iff_not_imp_right.mpr fun h => ((r.low_iff_not_sub_inv hx).mpr h).toSub

/-- Residue field of the valuation ring of moderately growing germs. -/
def ModerateResidueField : Type _ := IsLocalRing.ResidueField (mildRing r)

instance : Field (ModerateResidueField r) := by unfold ModerateResidueField; infer_instance

def moderatePlace : Place (UltraGerm u ℂ) (ModerateResidueField r) :=
  Place.res (mildRing r)

lemma mem_moderatePlace : x ∈ (moderatePlace r).dom ↔ r.Mild x := by
  change x ∈ (Place.res (mildRing r)).dom ↔ _
  rw [Place.res_dom]
  rfl

lemma moderatePlace_maps_zero : (moderatePlace r).Maps x 0 ↔ r.Tiny x := by
  obtain rfl | hx := eq_or_ne x 0
  · exact iff_of_true (moderatePlace r).zero r.good_zero
  rw [maps_zero_iff_inv_notMem _ hx, mem_moderatePlace, r.tiny_iff_not_mild_inv hx]

lemma moderatePlace_surjective (y : ModerateResidueField r) : ∃ x, (moderatePlace r).Maps x y :=
  res_surj (mildRing r) y

lemma moderatePlace_maps_eval (h : r.Mild x) : (moderatePlace r).Maps x ((moderatePlace r).eval x) :=
  (moderatePlace r).maps_eval ((mem_moderatePlace r).mpr h)

lemma moderatePlace_residue_eq_iff {y : UltraGerm u ℂ} {a b : ModerateResidueField r}
    (hx : (moderatePlace r).Maps x a) (hy : (moderatePlace r).Maps y b) :
    a = b ↔ r.Tiny (x - y) := by
  rw [← sub_eq_zero, ← moderatePlace_maps_zero]
  exact ⟨fun h => h ▸ hx.sub hy, (hx.sub hy).unique⟩

def moderateConstant : ℂ →+* ModerateResidueField r :=
  (moderatePlace r).toHom.comp ((constGerm u).codRestrict (moderatePlace r).dom fun z =>
    (mem_moderatePlace r).mpr (r.sub_const z).toMild)

lemma maps_moderateConstant (z : ℂ) : (moderatePlace r).Maps (constGerm u z) (moderateConstant r z) :=
  moderatePlace_maps_eval r (r.sub_const z).toMild

instance : CharZero (ModerateResidueField r) :=
  (RingHom.charZero_iff (moderateConstant r).injective).mp inferInstance

/-- Residue field of the valuation ring of subexponential germs. -/
def SubexponentialResidueField : Type _ := IsLocalRing.ResidueField (subRing r)

instance : Field (SubexponentialResidueField r) := by unfold SubexponentialResidueField; infer_instance

def subexponentialPlace : Place (UltraGerm u ℂ) (SubexponentialResidueField r) :=
  Place.res (subRing r)

lemma mem_subexponentialPlace : x ∈ (subexponentialPlace r).dom ↔ r.Sub x := by
  change x ∈ (Place.res (subRing r)).dom ↔ _
  rw [Place.res_dom]
  rfl

lemma subexponentialPlace_maps_zero : (subexponentialPlace r).Maps x 0 ↔ r.Low x := by
  obtain rfl | hx := eq_or_ne x 0
  · exact iff_of_true (subexponentialPlace r).zero r.good_zero
  rw [maps_zero_iff_inv_notMem _ hx, mem_subexponentialPlace, r.low_iff_not_sub_inv hx]

lemma subexponentialPlace_surjective (y : SubexponentialResidueField r) : ∃ x, (subexponentialPlace r).Maps x y :=
  res_surj (subRing r) y

lemma subexponentialPlace_maps_eval (h : r.Sub x) : (subexponentialPlace r).Maps x ((subexponentialPlace r).eval x) :=
  (subexponentialPlace r).maps_eval ((mem_subexponentialPlace r).mpr h)

lemma subexponentialPlace_residue_eq_iff {y : UltraGerm u ℂ} {a b : SubexponentialResidueField r}
    (hx : (subexponentialPlace r).Maps x a) (hy : (subexponentialPlace r).Maps y b) :
    a = b ↔ r.Low (x - y) := by
  rw [← sub_eq_zero, ← subexponentialPlace_maps_zero]
  exact ⟨fun h => h ▸ hx.sub hy, (hx.sub hy).unique⟩

def subexponentialConstant : ℂ →+* SubexponentialResidueField r :=
  (subexponentialPlace r).toHom.comp ((constGerm u).codRestrict (subexponentialPlace r).dom fun z =>
    (mem_subexponentialPlace r).mpr (r.sub_const z))

lemma maps_subexponentialConstant (z : ℂ) : (subexponentialPlace r).Maps (constGerm u z) (subexponentialConstant r z) :=
  subexponentialPlace_maps_eval r (r.sub_const z)

instance : CharZero (SubexponentialResidueField r) :=
  (RingHom.charZero_iff (subexponentialConstant r).injective).mp inferInstance

end

end

section

/-! ## Matrix transfer -/

variable {F G ι I J K : Type*} [Field F] [Field G]

/-- Entrywise through a place. -/
def MapsMat (p : Place F G) (X : Matrix I J F) (A : Matrix I J G) : Prop :=
  ∀ i j, p.Maps (X i j) (A i j)

namespace MapsMat

variable {p : Place F G} {X Y : Matrix I J F} {A B : Matrix I J G}

lemma eval_eq (h : MapsMat p X A) : X.map p.eval = A :=
  Matrix.ext fun i j => (h i j).eval_eq

lemma eval (h : ∀ i j, X i j ∈ p.dom) : MapsMat p X (X.map p.eval) :=
  fun i j => p.maps_eval (h i j)

lemma unique (h : MapsMat p X A) (k : MapsMat p X B) : A = B :=
  h.eval_eq.symm.trans k.eval_eq

lemma zero : MapsMat p (0 : Matrix I J F) 0 := fun _ _ => p.zero

lemma one [DecidableEq I] : MapsMat p (1 : Matrix I I F) 1 := by
  intro i j
  rw [Matrix.one_apply, Matrix.one_apply]
  split
  · exact p.one
  · exact p.zero

lemma neg (h : MapsMat p X A) : MapsMat p (-X) (-A) :=
  fun i j => (h i j).neg

lemma add (h : MapsMat p X A) (k : MapsMat p Y B) : MapsMat p (X + Y) (A + B) :=
  fun i j => (h i j).add (k i j)

lemma sub (h : MapsMat p X A) (k : MapsMat p Y B) : MapsMat p (X - Y) (A - B) :=
  fun i j => (h i j).sub (k i j)

lemma mul [Fintype J] {Y : Matrix J K F} {B : Matrix J K G}
    (h : MapsMat p X A) (k : MapsMat p Y B) : MapsMat p (X * Y) (A * B) :=
  fun i j => Place.maps_sum (p := p) Finset.univ fun t _ => (h i t).mul (k t j)

lemma submatrix (h : MapsMat p X A) (f : ι → I) (g : K → J) :
    MapsMat p (X.submatrix f g) (A.submatrix f g) :=
  fun i j => h (f i) (g j)

lemma diagonal [DecidableEq I] {x : I → F} {a : I → G} (h : ∀ i, p.Maps (x i) (a i)) :
    MapsMat p (Matrix.diagonal x) (Matrix.diagonal a) := by
  intro i j
  by_cases e : i = j
  · rw [e, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    exact h j
  · rw [Matrix.diagonal_apply_ne _ e, Matrix.diagonal_apply_ne _ e]
    exact p.zero

lemma transpose (h : MapsMat p X A) : MapsMat p X.transpose A.transpose :=
  fun j i => h i j

lemma smul {x : F} {a : G} (h : MapsMat p X A) (k : p.Maps x a) :
    MapsMat p (x • X) (a • A) :=
  fun i j => k.mul (h i j)

lemma map_dom (Y : Matrix I J p.dom) :
    MapsMat p (Y.map p.dom.subtype) (Y.map p.toHom) :=
  fun i j => p.maps_toHom (Y i j)

/-- Work over the valuation ring. -/
lemma lift (h : MapsMat p X A) :
    ∃ Y : Matrix I J p.dom, X = Y.map p.dom.subtype ∧ A = Y.map p.toHom := by
  let Y : Matrix I J p.dom := Matrix.of fun i j => ⟨X i j, (h i j).mem⟩
  exact ⟨Y, rfl, h.unique (map_dom Y)⟩

section Square

variable [Fintype I] [DecidableEq I] {M : Matrix I I F} {P : Matrix I I G}

lemma det (h : MapsMat p M P) : p.Maps M.det P.det := by
  obtain ⟨N, rfl, rfl⟩ := h.lift
  change p.Maps (p.dom.subtype.mapMatrix N).det (p.toHom.mapMatrix N).det
  rw [← RingHom.map_det, ← RingHom.map_det]
  exact p.maps_toHom _

lemma isUnit_det (h : MapsMat p M P) (hu : IsUnit P.det) : IsUnit M.det :=
  isUnit_iff_ne_zero.mpr (h.det.ne_zero hu.ne_zero)

lemma adjugate (h : MapsMat p M P) : MapsMat p M.adjugate P.adjugate := by
  obtain ⟨N, rfl, rfl⟩ := h.lift
  change MapsMat p (p.dom.subtype.mapMatrix N).adjugate (p.toHom.mapMatrix N).adjugate
  rw [← RingHom.map_adjugate, ← RingHom.map_adjugate]
  exact map_dom _

lemma inv (h : MapsMat p M P) (hu : IsUnit P.det) : MapsMat p M⁻¹ P⁻¹ := by
  rw [Matrix.inv_def, Matrix.inv_def, Ring.inverse_eq_inv, Ring.inverse_eq_inv]
  exact h.adjugate.smul (h.det.inv hu.ne_zero)

end Square

end MapsMat

namespace MapsMat

variable {u : Ultrafilter ι} {X : Matrix I J (UltraGerm u ℂ)}

lemma all_mild {r : LogScale u} {A : Matrix I J (ModerateResidueField r)} (h : MapsMat (moderatePlace r) X A) :
    r.All .mild X :=
  fun i j => (mem_moderatePlace r).mp (h i j).mem

lemma of_mild (r : LogScale u) (h : r.All .mild X) :
    MapsMat (moderatePlace r) X (X.map (moderatePlace r).eval) :=
  fun i j => moderatePlace_maps_eval r (h i j)

lemma tiny_iff (r : LogScale u) : r.All .tiny X ↔ MapsMat (moderatePlace r) X 0 :=
  ⟨fun h i j => (moderatePlace_maps_zero r).mpr (h i j), fun h i j => (moderatePlace_maps_zero r).mp (h i j)⟩

lemma all_sub {r : LogScale u} {A : Matrix I J (SubexponentialResidueField r)} (h : MapsMat (LocalJets.subexponentialPlace r) X A) :
    r.All .sub X :=
  fun i j => (mem_subexponentialPlace r).mp (h i j).mem

lemma of_sub (r : LogScale u) (h : r.All .sub X) :
    MapsMat (LocalJets.subexponentialPlace r) X (X.map (LocalJets.subexponentialPlace r).eval) :=
  fun i j => subexponentialPlace_maps_eval r (h i j)

lemma low_iff (r : LogScale u) : r.All .low X ↔ MapsMat (LocalJets.subexponentialPlace r) X 0 :=
  ⟨fun h i j => (subexponentialPlace_maps_zero r).mpr (h i j), fun h i j => (subexponentialPlace_maps_zero r).mp (h i j)⟩

end MapsMat

end
end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalJets

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.LocalJets.Specialization
section

/-!
# Specializing sequences and polynomial coefficients

A sequence specializes at a place if its ultrafilter germ belongs to the
place's domain. A polynomial sequence specializes when its coefficients do.
A uniform total degree bound lets the coefficient lifts use a finite set of
monomials.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LocalJets
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags RZ Filter

variable {ι F : Type*} {u : Ultrafilter ι} [Field F] (p : Place (UltraGerm u ℂ) F)

/-- UltraGerm maps through the place as indicated. -/
def MapsSeq (z : ι → ℂ) (a : F) : Prop := p.Maps (seqGerm u z) a

namespace MapsSeq

lemma zero : MapsSeq p (fun _ => 0) 0 := p.zero

lemma one : MapsSeq p (fun _ => 1) 1 := p.one

variable {p} {z w : ι → ℂ} {a b : F}

lemma maps (h : MapsSeq p z a) : p.Maps (seqGerm u z) a := h

lemma unique (h : MapsSeq p z a) (k : MapsSeq p z b) : a = b := h.maps.unique k

lemma mem (h : MapsSeq p z a) : seqGerm u z ∈ p.dom := h.maps.mem

lemma of_mem (h : seqGerm u z ∈ p.dom) : ∃ a, MapsSeq p z a :=
  (p.mem_dom).mp h

lemma congr (h : MapsSeq p z a) (e : z =ᶠ[u] w) : MapsSeq p w a := by
  have ee : seqGerm u z = seqGerm u w := Germ.coe_eq.mpr e
  unfold MapsSeq
  exact ee ▸ h.maps

lemma neg (h : MapsSeq p z a) : MapsSeq p (fun i => -z i) (-a) := h.maps.neg

lemma add (h : MapsSeq p z a) (k : MapsSeq p w b) :
    MapsSeq p (fun i => z i + w i) (a + b) := h.maps.add k.maps

lemma sub (h : MapsSeq p z a) (k : MapsSeq p w b) :
    MapsSeq p (fun i => z i - w i) (a - b) := h.maps.sub k.maps

lemma mul (h : MapsSeq p z a) (k : MapsSeq p w b) :
    MapsSeq p (fun i => z i * w i) (a * b) := h.maps.mul k.maps

lemma pow (h : MapsSeq p z a) (n : ℕ) :
    MapsSeq p (fun i => z i ^ n) (a ^ n) := h.maps.pow n

lemma inv (h : MapsSeq p z a) (ha : a ≠ 0) :
    MapsSeq p (fun i => (z i)⁻¹) a⁻¹ := h.maps.inv ha

lemma of_distance (h : MapsSeq p z a) (k : MapsSeq p (fun i => w i - z i) 0) :
    MapsSeq p w a := maps_of_difference _ h.maps k.maps

lemma ne_zero (h : MapsSeq p z a) (hz : ∀ᶠ i in u, z i ≠ 0)
    (hm : seqGerm u (fun i => (z i)⁻¹) ∈ p.dom) : a ≠ 0 := by
  refine nonzero_of_inv_mem _ h.maps (fun e => ?_) hm
  have ez : z =ᶠ[u] fun _ => 0 := Germ.coe_eq.mp e
  obtain ⟨_, hne, eqn⟩ := (hz.and ez).exists
  exact hne eqn

end MapsSeq

/-- Sequences whose germs belong to the domain of the place. -/
def sequenceRing : Subring (ι → ℂ) :=
  p.dom.toSubring.comap (Germ.coeRingHom _)

lemma mem_sequenceRing {z : ι → ℂ} : z ∈ sequenceRing p ↔ seqGerm u z ∈ p.dom := Iff.rfl

/-- Evaluation at an index on the ring of sequences. -/
def sequenceEval (i : ι) : sequenceRing p →+* ℂ :=
  (Pi.evalRingHom _ i).comp (sequenceRing p).subtype

/-- Take the residue of the germ of a sequence. -/
def sequenceResidue : sequenceRing p →+* F :=
  p.toHom.comp (((Germ.coeRingHom _).comp (sequenceRing p).subtype).codRestrict p.dom fun z => z.property)

lemma maps_sequenceResidue (z : sequenceRing p) : MapsSeq p (fun i => sequenceEval p i z) (sequenceResidue p z) :=
  p.maps_eval z.property

lemma sequenceEval_ext {x y : sequenceRing p} (h : ∀ i, sequenceEval p i x = sequenceEval p i y) : x = y :=
  Subtype.ext (funext h)

/-- For constructions needing rational scalars; use locally as required. -/
abbrev sequenceAlgebra [CharZero F] : Algebra ℚ (sequenceRing p) := by
  refine ((algebraMap ℚ (ι → ℂ)).codRestrict (sequenceRing p) (fun q => ?_)).toAlgebra
  have e : seqGerm u (algebraMap ℚ (ι → ℂ) q) = q :=
    map_ratCast (constGerm u (A := ℂ)) q
  rw [mem_sequenceRing, e]
  exact (maps_ratCast p q).mem

variable {p} {J σ : Type*}

lemma MapsSeq.lift {z : ι → ℂ} {a : F} (h : MapsSeq p z a) :
    ∃ x, z = (fun i => sequenceEval p i x) ∧ a = sequenceResidue p x := by
  let x : sequenceRing p := ⟨z, h.mem⟩
  exact ⟨x, rfl, h.unique (maps_sequenceResidue p x)⟩

lemma MapsSeq.lift_family {z : ι → J → ℂ} {a : J → F}
    (h : ∀ j, MapsSeq p (fun i => z i j) (a j)) :
    ∃ x, z = (fun i => sequenceEval p i ∘ x) ∧ a = sequenceResidue p ∘ x := by
  let x (j : J) : sequenceRing p := ⟨_, (h j).mem⟩
  exact ⟨x, rfl, funext fun j => (h j).unique (maps_sequenceResidue p (x j))⟩

lemma maps_matrixResidue (p : Place (UltraGerm u ℂ) F) (X : Matrix J σ (sequenceRing p)) :
    MapsMat p (matrixGerm u (fun i => X.map (sequenceEval p i))) (X.map (sequenceResidue p)) :=
  fun j k => maps_sequenceResidue p (X j k)

open MvPolynomial

/-- Coefficientwise. -/
def MapsPolySeq (p : Place (UltraGerm u ℂ) F) (f : ι → MvPolynomial σ ℂ)
    (g : MvPolynomial σ F) : Prop :=
  ∀ d, MapsSeq p (fun i => (f i).coeff d) (g.coeff d)

lemma maps_polynomialResidue (p : Place (UltraGerm u ℂ) F) (P : MvPolynomial σ (sequenceRing p)) :
    MapsPolySeq p (fun i => P.map (sequenceEval p i)) (P.map (sequenceResidue p)) := by
  intro d
  simp only [coeff_map]
  exact maps_sequenceResidue p _

namespace MapsPolySeq

variable {f : ι → MvPolynomial σ ℂ} {g g' : MvPolynomial σ F} {n : ℕ}

lemma unique (h : MapsPolySeq p f g) (k : MapsPolySeq p f g') : g = g' :=
  MvPolynomial.ext _ _ fun d => (h d).unique (k d)

variable [Finite σ]

lemma together (hf : ∀ i, (f i).totalDegree ≤ n)
    (hc : ∀ d, seqGerm u (fun i => (f i).coeff d) ∈ p.dom) :
    ∃ P : MvPolynomial σ (sequenceRing p), P.totalDegree ≤ n ∧ f = fun i => P.map (sequenceEval p i) := by
  obtain ⟨P, hd, he⟩ := exists_map_family (sequenceEval p) f n hf fun d =>
    ⟨⟨_, hc d⟩, fun _ => rfl⟩
  exact ⟨P, hd, (funext he).symm⟩

lemma lift (h : MapsPolySeq p f g) (hf : ∀ i, (f i).totalDegree ≤ n) :
    ∃ P : MvPolynomial σ (sequenceRing p), P.totalDegree ≤ n ∧
      f = (fun i => P.map (sequenceEval p i)) ∧ g = P.map (sequenceResidue p) := by
  obtain ⟨P, hd, rfl⟩ := together hf (fun d => (h d).mem)
  exact ⟨P, hd, rfl, h.unique (maps_polynomialResidue p P)⟩

lemma totalDegree (h : MapsPolySeq p f g) (hf : ∀ i, (f i).totalDegree ≤ n) :
    g.totalDegree ≤ n := by
  obtain ⟨P, hd, -, rfl⟩ := h.lift hf
  exact (Arith.td_map_le _ _).trans hd

lemma of_mem (hf : ∀ i, (f i).totalDegree ≤ n)
    (hc : ∀ d, seqGerm u (fun i => (f i).coeff d) ∈ p.dom) :
    ∃ g, MapsPolySeq p f g := by
  obtain ⟨P, -, rfl⟩ := together hf hc
  exact ⟨_, maps_polynomialResidue p P⟩

end MapsPolySeq

end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalJets

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.LocalJets.JetSpecialization
section

/-!
# Specializing truncated jets

A jet specializes at a place when each coefficient of its truncated
representative polynomial specializes. For a finite set of variables and a
fixed truncation degree, any such jet can be represented by a corresponding
sequence of polynomials.
-/

noncomputable section
open OAI.RingTheory

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LocalJets
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags RZ Filter

variable {ι F σ κ : Type*} {r : ℕ} {u : Ultrafilter ι} [Field F]

/-- Coefficientwise through a place. -/
def MapsJetSeq (p : Place (UltraGerm u ℂ) F) (x : ι → Jet σ r ℂ) (a : Jet σ r F) : Prop :=
  ∀ d, MapsSeq p (fun i => Jet.coeff d (x i)) (Jet.coeff d a)

lemma maps_jetResidue (p : Place (UltraGerm u ℂ) F) (X : Jet σ r (sequenceRing p)) :
    MapsJetSeq p (fun i => Jet.map (sequenceEval p i) X) (Jet.map (sequenceResidue p) X) := by
  intro d
  simp only [Jet.coeff_map]
  exact maps_sequenceResidue p (Jet.coeff d X)

variable {p : Place (UltraGerm u ℂ) F}

lemma MapsPolySeq.mk {f : ι → MvPolynomial σ ℂ} {g : MvPolynomial σ F}
    (h : MapsPolySeq p f g) (r : ℕ) :
    MapsJetSeq p (fun i => Jet.mk r (f i)) (Jet.mk r g) := by
  intro d
  by_cases hd : d.degree ≤ r
  · simpa only [Jet.coeff_mk hd] using h d
  · simp only [Jet.coeff_eq_zero hd]
    exact MapsSeq.zero p

namespace MapsJetSeq

variable {x y : ι → Jet σ r ℂ} {a b : Jet σ r F}

lemma unique (h : MapsJetSeq p x a) (k : MapsJetSeq p x b) : a = b :=
  Jet.ext fun d _ => (h d).unique (k d)

lemma congr (h : MapsJetSeq p x a) (e : x =ᶠ[u] y) : MapsJetSeq p y a :=
  fun d => (h d).congr <| e.mono fun _ hi => congrArg _ hi

lemma of_distance (h : MapsJetSeq p x a)
    (k : MapsJetSeq p (fun i => y i - x i) 0) : MapsJetSeq p y a := by
  intro d
  apply (h d).of_distance
  simpa only [map_sub, map_zero] using k d

lemma constant (h : MapsJetSeq p x a) :
    MapsSeq p (fun i => Jet.constant (x i)) (Jet.constant a) := by
  simpa only [Jet.coeff_zero] using h 0

lemma zero : MapsJetSeq p (fun _ => 0) (0 : Jet σ r F) := by
  simpa only [map_zero] using maps_jetResidue p (0 : Jet σ r (sequenceRing p))

lemma one : MapsJetSeq p (fun _ => 1) (1 : Jet σ r F) := by
  simpa only [map_one] using maps_jetResidue p (1 : Jet σ r (sequenceRing p))

lemma neg (h : MapsJetSeq p x a) : MapsJetSeq p (fun i => -x i) (-a) := by
  intro d
  simp only [map_neg]
  exact (h d).neg

lemma add (h : MapsJetSeq p x a) (k : MapsJetSeq p y b) :
    MapsJetSeq p (fun i => x i + y i) (a + b) := by
  intro d
  simp only [map_add]
  exact (h d).add (k d)

lemma sub (h : MapsJetSeq p x a) (k : MapsJetSeq p y b) :
    MapsJetSeq p (fun i => x i - y i) (a - b) := by
  intro d
  simp only [map_sub]
  exact (h d).sub (k d)

lemma smul {z : ι → ℂ} {c : F} (h : MapsJetSeq p x a) (hz : MapsSeq p z c) :
    MapsJetSeq p (fun i => z i • x i) (c • a) := by
  intro d
  simp only [map_smul, smul_eq_mul]
  exact hz.mul (h d)

lemma scalar {z : ι → ℂ} {c : F} (hz : MapsSeq p z c) :
    MapsJetSeq p (fun i => algebraMap ℂ _ (z i)) (algebraMap F (Jet σ r F) c) := by
  obtain ⟨z₀, rfl, rfl⟩ := hz.lift
  simpa only [Jet.map_algebraMap] using maps_jetResidue p (algebraMap (sequenceRing p) (Jet σ r (sequenceRing p)) z₀)

lemma var (j : σ) : MapsJetSeq p (fun _ => Jet.X r j) (Jet.X r j) := by
  simpa only [Jet.map_X] using maps_jetResidue p (Jet.X r j)

lemma expCoordinate [CharZero F] {z : ι → σ → ℂ} {w : σ → F} {t : ι → ℂ} {τ : F}
    (ht : MapsSeq p t τ) (hz : ∀ j, MapsSeq p (fun i => z i j) (w j))
    (r : ℕ) (j : σ) :
    MapsJetSeq p (fun i => Jet.expCoordinate r (t i) (z i) j) (Jet.expCoordinate r τ w j) := by
  obtain ⟨t₀, rfl, rfl⟩ := ht.lift
  obtain ⟨z₀, rfl, rfl⟩ := MapsSeq.lift_family hz
  let _ := sequenceAlgebra p
  simpa only [Jet.map_expCoordinate, Function.comp_def] using maps_jetResidue p (Jet.expCoordinate r t₀ z₀ j)

variable [Finite σ]

lemma repr (h : MapsJetSeq p x a) :
    MapsPolySeq p (fun i => Jet.repr (x i)) (Jet.repr a) := by
  intro d
  simpa only [Jet.coeff_repr] using h d

lemma of_mem (h : ∀ d, seqGerm u (fun i => Jet.coeff d (x i)) ∈ p.dom) :
    ∃ a, MapsJetSeq p x a := by
  have h' : ∀ d, seqGerm u (fun i => (Jet.repr (x i)).coeff d) ∈ p.dom := by
    simpa only [Jet.coeff_repr] using h
  obtain ⟨g, hg⟩ := MapsPolySeq.of_mem (fun i => Jet.totalDegree_repr (x i)) h'
  exact ⟨Jet.mk r g, by simpa only [Jet.mk_repr] using hg.mk r⟩

lemma lift (h : MapsJetSeq p x a) :
    ∃ X, x = (fun i => Jet.map (sequenceEval p i) X) ∧ a = Jet.map (sequenceResidue p) X := by
  obtain ⟨P, -, hx, ha⟩ := h.repr.lift (fun i => Jet.totalDegree_repr (x i))
  refine ⟨Jet.mk r P, funext fun i => ?_, ?_⟩
  · rw [Jet.map_mk, ← congrFun hx i, Jet.mk_repr]
  · rw [Jet.map_mk, ← ha, Jet.mk_repr]

lemma lift_family {x : ι → κ → Jet σ r ℂ} {a : κ → Jet σ r F}
    (h : ∀ j, MapsJetSeq p (fun i => x i j) (a j)) :
    ∃ X : κ → Jet σ r (sequenceRing p),
      x = (fun i j => Jet.map (sequenceEval p i) (X j)) ∧
      a = fun j => Jet.map (sequenceResidue p) (X j) := by
  choose X hx ha using fun j => (h j).lift
  exact ⟨X, funext fun i => funext fun j => congrFun (hx j) i, funext ha⟩

lemma mul (h : MapsJetSeq p x a) (k : MapsJetSeq p y b) :
    MapsJetSeq p (fun i => x i * y i) (a * b) := by
  obtain ⟨X, rfl, rfl⟩ := h.lift
  obtain ⟨Y, rfl, rfl⟩ := k.lift
  simpa only [map_mul] using maps_jetResidue p (X * Y)

lemma pow (h : MapsJetSeq p x a) (n : ℕ) :
    MapsJetSeq p (fun i => x i ^ n) (a ^ n) := by
  obtain ⟨X, rfl, rfl⟩ := h.lift
  simpa only [map_pow] using maps_jetResidue p (X ^ n)

lemma rename (h : MapsJetSeq p x a) (f : σ → κ) :
    MapsJetSeq p (fun i => Jet.rename f (x i)) (Jet.rename f a) := by
  obtain ⟨X, rfl, rfl⟩ := h.lift
  simpa only [Jet.map_rename] using maps_jetResidue p (Jet.rename f X)

lemma subst [Finite κ] {z : ι → σ → Jet κ r ℂ} {w : σ → Jet κ r F}
    (h : MapsJetSeq p x a) (hz : ∀ j, MapsJetSeq p (fun i => z i j) (w j))
    (hz₀ : ∀ i j, Jet.constant (z i j) = 0) (hw₀ : ∀ j, Jet.constant (w j) = 0) :
    MapsJetSeq p (fun i => Jet.subst (z i) (hz₀ i) (x i)) (Jet.subst w hw₀ a) := by
  obtain ⟨X, rfl, rfl⟩ := h.lift
  obtain ⟨Z, rfl, rfl⟩ := lift_family hz
  have hZ (j) : Jet.constant (Z j) = 0 := by
    refine sequenceEval_ext p (fun i => ?_)
    rw [← Jet.constant_map, map_zero]
    exact hz₀ i j
  simpa only [Jet.map_subst] using maps_jetResidue p (Jet.subst Z hZ X)

end MapsJetSeq
end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalJets

end
end
