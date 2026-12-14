import Mathlib
import Conjectures.Erdos.Ms19VojtaProductCount

/-!
Uniform radical estimate for minimal zero sums (Effective Skolem–Mahler–Lech §6).
The effective arithmetic Jacobian theorem and the model/search infrastructure
are those of OpenAI/math, available through socool1345's verified
Ms19VojtaProductCount (4832c2bc5).  The transfer laws, standard place
calculation and search use the corresponding construction in that module.
The proof here uses logarithmic derivations and polynomial interpolation to
handle all algebraic dependencies among coordinates at once.  This replaces
the resolution and dimension induction in the informal argument.
-/

/-!
Logarithmic derivatives of a nondegenerate zero sum.
The moment induction uses a lift of every derivative of the weights.
-/

namespace SkolemActiveIndexUR

variable {I K : Type} [Fintype I] [Field K] {x : I → K}

private lemma filter_moments (w : I → K)
    (h : ∀ n : ℕ, ∑ i, x i * w i ^ n = 0) (s : Finset I) :
    ∀ n : ℕ, ∑ i, x i * w i ^ n * ∏ j ∈ s, (w i - w j) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h
  | @insert j s hj ih =>
    intro n
    simp_rw [Finset.prod_insert hj]
    calc
      _ = ∑ i, (x i * w i ^ (n+1) * ∏ k ∈ s, (w i - w k) -
          w j * (x i * w i ^ n * ∏ k ∈ s, (w i - w k))) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [pow_succ]
        ring
      _ = 0 := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ih, ih, mul_zero, sub_self]

private lemma weights_zero (w : I → K)
    (h : ∀ n : ℕ, ∑ i, x i * w i ^ n = 0) (hw : ∃ i, w i = 0)
    (hnd : ∀ s : Finset I, s.Nonempty → s ≠ Finset.univ → ∑ i ∈ s, x i ≠ 0) :
    ∀ i, w i = 0 := by
  classical
  let s := Finset.univ.filter fun i => w i ≠ 0
  let t := Finset.univ.filter fun i => w i = 0
  have hne : t.Nonempty := by
    obtain ⟨i,hi⟩ := hw
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let c := ∏ j ∈ s, (0 - w j)
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj =>
    sub_ne_zero.mpr (Ne.symm (Finset.mem_filter.mp hj).2)
  have ht : (∑ i ∈ t, x i) * c = 0 := by
    rw [Finset.sum_mul, Finset.sum_filter]
    refine Eq.trans ?_ (filter_moments w h s 0)
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : w i = 0
    · simp [hi,c]
    · have hp : ∏ j ∈ s, (w i - w j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩) (sub_self _)
      simp [hi,hp]
  have he : t = Finset.univ := by
    by_contra hn
    exact hnd t hne hn ((mul_eq_zero.mp ht).resolve_right hc)
  intro i
  exact (Finset.mem_filter.mp (show i ∈ t from he.symm ▸ Finset.mem_univ i)).2

theorem vanish_of_lifts [CharZero K] (D : Derivation ℚ K K) (w : I → K)
    (hw : ∀ i, D (x i) = x i * w i)
    (hl : ∀ E : Derivation ℚ K K, ∃ Y : Derivation ℚ K K, ∀ i, Y (x i) = x i * E (w i))
    (h1 : ∃ i, x i = 1) (hs : ∑ i, x i = 0)
    (hnd : ∀ s : Finset I, s.Nonempty → s ≠ Finset.univ → ∑ i ∈ s, x i ≠ 0) :
    ∀ i, D (x i) = 0 := by
  have h0 : ∃ i, w i = 0 := by
    obtain ⟨i,hi⟩ := h1
    have h := hw i
    rw [hi, D.map_one_eq_zero, one_mul] at h
    exact ⟨i,h.symm⟩
  have moments (n : ℕ) : ∑ i, x i * w i ^ n = 0 ∧
      ∀ E : Derivation ℚ K K, ∑ i, E (x i) * w i ^ n = 0 := by
    induction n with
    | zero =>
      refine ⟨by simpa using hs, fun E => ?_⟩
      simp [← map_sum,hs]
    | succ n ih =>
      have h : ∑ i, x i * w i ^ (n+1) = 0 := by
        simpa only [hw, mul_assoc, pow_succ'] using ih.2 D
      refine ⟨h, fun E => ?_⟩
      obtain ⟨Y,hY⟩ := hl E
      have h' := congrArg E h
      rw [map_sum, map_zero] at h'
      have aux (i : I) : E (x i * w i ^ (n+1)) =
          E (x i) * w i ^ (n+1) + (↑(n+1 : ℕ) : K) * (Y (x i) * w i ^ n) := by
        rw [E.leibniz, E.leibniz_pow, hY, Nat.add_sub_cancel,
          smul_eq_mul, smul_eq_mul, nsmul_eq_mul, smul_eq_mul]
        ring
      simp_rw [aux] at h'
      rwa [Finset.sum_add_distrib, ← Finset.mul_sum, ih.2 Y, mul_zero, add_zero] at h'
  intro i
  rw [hw, weights_zero w (fun n => (moments n).1) h0 hnd i, mul_zero]

end SkolemActiveIndexUR

/-!
A derivation killing the coefficients of the logarithmic columns
preserves their linear relations when commuted with a second derivation.
-/

noncomputable section
namespace SkolemActiveIndexUR

open Module KaehlerDifferential
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry (dlog)

variable {I J K : Type} [Fintype J] [Field K] [CharZero K]

def slope (E : Derivation ℚ K K) (x : K) := E x / x

lemma slope_apply (E : Derivation ℚ K K) (x : K) :
    E.liftKaehlerDifferential (dlog ℚ x) = slope E x := by
  rw [dlog, map_smul, smul_eq_mul, slope, div_eq_inv_mul]
  exact congrArg (x⁻¹ * ·) (DFunLike.congr_fun E.liftKaehlerDifferential_comp x)

lemma slope_interchange (D E : Derivation ℚ K K) (x : K) (hx : x ≠ 0) :
    E (slope D x) = D (slope E x) + slope ⁅E,D⁆ x := by
  simp only [slope, D.leibniz_div, E.leibniz_div, smul_eq_mul, Derivation.commutator_apply]
  field_simp
  ring

variable (x : I → K) (a : J → I) (b : Basis J K Ω[K⁄ℚ])

def coef (i : I) (j : J) : K := b.repr (dlog ℚ (x i)) j

lemma slope_sum (hb : ∀ j, b j = dlog ℚ (x (a j))) (E : Derivation ℚ K K) (i : I) :
    slope E (x i) = ∑ j, coef x b i j * slope E (x (a j)) := by
  have h := congrArg E.liftKaehlerDifferential (b.sum_repr (dlog ℚ (x i)))
  simp only [map_sum, map_smul, hb, slope_apply, smul_eq_mul] at h
  exact h.symm

lemma deriv_slope_sum (hx : ∀ i, x i ≠ 0) (hb : ∀ j, b j = dlog ℚ (x (a j)))
    (D E : Derivation ℚ K K) (hd : ∀ i j, D (coef x b i j) = 0) (i : I) :
    E (slope D (x i)) = ∑ j, coef x b i j * E (slope D (x (a j))) := by
  rw [slope_interchange D E _ (hx i), slope_sum x a b hb E i, slope_sum x a b hb ⁅E,D⁆ i,
    map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [D.leibniz, hd, smul_zero, add_zero, smul_eq_mul, slope_interchange D E _ (hx (a j)), mul_add]

theorem deriv_lift (hx : ∀ i, x i ≠ 0) (hb : ∀ j, b j = dlog ℚ (x (a j)))
    (D E : Derivation ℚ K K) (hd : ∀ i j, D (coef x b i j) = 0) :
    ∃ Y : Derivation ℚ K K, ∀ i, Y (x i) = x i * E (slope D (x i)) := by
  let L := b.constr K (fun j => E (slope D (x (a j))))
  let Y := L.compDer (KaehlerDifferential.D ℚ K)
  refine ⟨Y, fun i => ?_⟩
  have hs (j : J) : slope Y (x (a j)) = E (slope D (x (a j))) := by
    change Y (x (a j)) / x (a j) = _
    rw [div_eq_inv_mul, ← smul_eq_mul]
    change (x (a j))⁻¹ • L (KaehlerDifferential.D ℚ K (x (a j))) = _
    rw [← map_smul]
    change L (dlog ℚ (x (a j))) = _
    rw [← hb, show L = _ from rfl, Basis.constr_basis]
  have h : slope Y (x i) = E (slope D (x i)) := by
    rw [slope_sum x a b hb Y i, deriv_slope_sum x a b hx hb D E hd i]
    simp_rw [hs]
  exact (div_eq_iff (hx i)).mp h |>.trans (mul_comm _ _)

theorem algebraic_coordinates [Fintype I] (hx : ∀ i, x i ≠ 0) (hb : ∀ j, b j = dlog ℚ (x (a j)))
    (k : Subfield K) (hc : ∀ i j, coef x b i j ∈ k)
    (h1 : ∃ i, x i = 1) (hs : ∑ i, x i = 0)
    (hnd : ∀ s : Finset I, s.Nonempty → s ≠ Finset.univ → ∑ i ∈ s, x i ≠ 0) :
    ∀ i, IsAlgebraic k (x i) := by
  intro i
  apply FieldDerivation.isAlgebraic_iff_deriv_zero.mpr
  intro E
  let D := Derivation.restrictScalars ℚ E
  have hd (j : I) (l : J) : D (coef x b j l) = 0 :=
    E.map_algebraMap ⟨coef x b j l,hc j l⟩
  have hw (j : I) : D (x j) = x j * slope D (x j) :=
    (mul_div_cancel₀ _ (hx j)).symm
  exact vanish_of_lifts D (fun j => slope D (x j)) hw
    (fun Z => deriv_lift x a b hx hb D Z hd) h1 hs hnd i

end SkolemActiveIndexUR
end

/-!
An algebraic root of a polynomial of small-height coefficients has small height.
We bound its lower terms by Horner evaluation, paying one height of the
argument per degree. The monic top term then leaves one full height over.
-/

noncomputable section
namespace SkolemActiveIndexUR

open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.EffectiveVojta.ManySortedModel

universe u
variable {C : Type u} {M : ManySortedModel C} [M.Basic] {F : Fam C}
variable [∀ c, Field (F c)] [∀ c, NumberField (F c)] [M.NumberFieldTheory F]
variable {H : M.R}

private theorem power_height (x : M.ty F) (hx : x ≠ 0) (n : ℕ) :
    M.height (x ^ n) = n * M.height x := by
  have h : M.logAbs (x ^ n) = n • M.logAbs x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, M.logAbs_mul (pow_ne_zero _ hx) hx, ih, add_smul, one_smul]
  have ha : |n • M.logAbs x| = n • |M.logAbs x| := by
    apply Cost.ext
    intro v
    simp only [Cost.abs_apply, Cost.nsmul_apply, abs_mul, Nat.abs_cast]
  apply mul_left_cancel₀ (two_ne_zero' M.R)
  rw [← M.mean_abs_logAbs, h, ha, M.mean_nsmul, M.mean_abs_logAbs, mul_left_comm]

private lemma horner (hH : Unlimited H) (x : M.ty F)
    (n : ℕ) (a : ℕ → M.ty F) (ha : ∀ j, Little H (M.height (a j))) :
    Minor H (M.height (∑ i ∈ Finset.range (n+1), a i * x^i) - n * M.height x) := by
  induction n generalizing a with
  | zero => simpa using (ha 0).minor
  | succ n ih =>
    let z := ∑ i ∈ Finset.range (n+1), a (i+1) * x^i
    have hz : Minor H (M.height z - n * M.height x) := ih _ (fun i => ha (i+1))
    have he : (∑ i ∈ Finset.range (n+1+1), a i * x^i) = z * x + a 0 := by
      rw [Finset.sum_range_succ', show z = _ from rfl, Finset.sum_mul]
      simp [pow_succ, mul_assoc]
    have h2 : M.log 2 ≤ 1 := by linarith only [M.log_le_sub_one_of_pos zero_lt_two]
    rw [he, Nat.cast_add, Nat.cast_one]
    apply ((hz.add (ha 0).minor).add (Limited.one.little hH).minor).of_le
    linarith only [M.height_add_le (z*x) (a 0), M.height_mul_le z x, h2]

theorem small_of_algebraic (hH : Unlimited H)
    {K : Type} [Field K] (ev : K →+* M.ty F) {x : K}
    (hx : x ≠ 0) (halg : IsAlgebraic ((M.smallField F hH).comap ev) x) :
    Little H (M.height (ev x)) := by
  let k := (M.smallField F hH).comap ev
  let p := minpoly k x
  have hm : p.Monic := minpoly.monic halg.isIntegral
  have hdeg : 0 < p.natDegree := minpoly.natDegree_pos halg.isIntegral
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hdeg.ne'
  let a : ℕ → M.ty F := fun j => ev (algebraMap k K (p.coeff j))
  have ha (j : ℕ) : Little H (M.height (a j)) := (p.coeff j).property
  have hr : Polynomial.aeval x p = 0 := minpoly.aeval k x
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ,
    show p.coeff p.natDegree = 1 from hm, map_one, one_mul, hn] at hr
  have he := congrArg ev hr
  simp only [map_add, map_sum, map_mul, map_pow, map_zero] at he
  have he' : (∑ i ∈ Finset.range (n+1), a i * ev x ^ i) = -(ev x ^ (n+1)) :=
    eq_neg_of_add_eq_zero_left he
  have h := horner hH (ev x) n a ha
  rw [he', M.height_neg, power_height _ (map_ne_zero ev |>.mpr hx),
    Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_sub_cancel_left] at h
  exact h.little (M.height_nonneg _)

end SkolemActiveIndexUR
end

/-!
Two charts suffice for each coordinate of a logarithmic differential.
Only coordinates of the original tuple are charged at the finite places.
-/

noncomputable section
namespace SkolemActiveIndexUR

open Module
open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.EffectiveVojta.ManySortedModel
open OAI.NumberTheory.EffectiveVojta.Transfer
open OAI.NumberTheory.Vojta.Geometry (dlog)

universe u
variable {C : Type u} {M : ManySortedModel C} [M.Basic] {F : Fam C}
variable [∀ c, Field (F c)] [∀ c, NumberField (F c)] [M.NumberFieldTheory F]
variable {H : M.R} {I J K : Type} [Fintype J] [DecidableEq J] [Field K] [CharZero K]

private theorem replace_column (b : Basis J K Ω[K⁄ℚ]) (v : Ω[K⁄ℚ]) (j : J) :
    b.det (Function.update (⇑b) j v) = b.repr v j := by
  have hm : Basis.mk b.linearIndependent b.span_eq.ge = b := by
    ext i
    exact Basis.mk_apply _ _ _
  have e := b.det_smul_mk_coord_eq_det_update b.linearIndependent b.span_eq.ge j
  rw [hm, Basis.det_self, one_smul] at e
  exact (DFunLike.congr_fun e v).symm

omit [DecidableEq J] in
private lemma chart_height (q : M.Cost F) (hq : 0 ≤ q)
    (c : M.ty F) (f : Bool → J → M.ty F) (hc : ∀ a j, M.hit (f a j) ≤ q) :
    M.height c ≤ M.mean (gain (fun a : Bool => if a then c else 1) f) + M.mean q := by
  let t := fun a : Bool => if a then c else (1 : M.ty F)
  have h (a : Bool) : M.logAbs (t a) ≤ gain t f + q := by
    apply sub_le_iff_le_add.mp
    have hp : penalty (f a) ≤ q := by
      apply Cost.le_iff.mpr
      intro v
      rw [penalty, Cost.fold_sup_apply]
      exact (Finset.fold_max_le _).mpr
        ⟨Cost.le_iff.mp hq v,fun j _ => Cost.le_iff.mp (hc a j) v⟩
    refine (sub_le_sub_left hp _).trans ?_
    exact Cost.le_iff.mpr fun v => by rw [Cost.sub_apply]; exact le_gain _ _ _ a
  have h0 : (0 : M.Cost F) ≤ gain t f + q := by
    have u := h false
    change M.logAbs (1 : M.ty F) ≤ _ at u
    rwa [M.logAbs_one] at u
  rw [M.height_eq_mean, ← M.mean_add]
  exact M.mean_mono (sup_le (h true) h0)

set_option maxHeartbeats 1200000 in
theorem minor_column [Algebra.EssFiniteType ℚ K] (jac : NumberFieldJacobianBound M F)
    (degree : ∃ n : ℕ, M.degree F ≤ n)
    (hH : Unlimited H) (ev : K →+* M.ty F) (hm : ∀ z, Modest H (M.height (ev z)))
    (x : I → K) (hx : ∀ i, x i ≠ 0) (a : J → I)
    (b : Basis J K Ω[K⁄ℚ]) (hb : ∀ j, b j = dlog ℚ (x (a j)))
    (q : M.Cost F) (hq : 0 ≤ q) (hc : ∀ i, M.hit (ev (x i)) ≤ q)
    (hcost : Minor H (M.disc F + M.mean q))
    (i : I) (j : J) : Little H (M.height (ev (coef x b i j))) := by
  let c := coef x b i j
  by_cases hne : c = 0
  · change Little H (M.height (ev c))
    rw [hne, map_zero, M.height_zero]
    exact (Minor.zero hH.nonneg).little le_rfl
  let choices (t : Bool) := if t then Function.update a j i else a
  let f (t : Bool) (l : J) := x (choices t l)
  let det (t : Bool) := if t then c else (1 : K)
  have hf (t : Bool) (l : J) : f t l ≠ 0 := hx _
  have he (t : Bool) : det t = b.det (fun l => dlog ℚ (f t l)) := by
    cases t
    · have ht : (fun l => dlog ℚ (f false l)) = ⇑b := funext fun l => (hb l).symm
      rw [ht, Basis.det_self]
      rfl
    · have ht : (fun l => dlog ℚ (f true l)) =
          Function.update (⇑b) j (dlog ℚ (x i)) := by
        funext l
        by_cases h : l = j <;> simp [f,choices,h,hb]
      rw [ht,replace_column]
      rfl
  have hd (t : Bool) : det t ≠ 0 := by cases t <;> simp [det,hne]
  have h := jac degree H hH ev hm b f hf det he hd
  have hdet : ev ∘ det = (fun t : Bool => if t then ev c else (1 : M.ty F)) := by
    funext t
    cases t <;> simp [det]
  rw [hdet] at h
  let y := fun t l => ev (f t l)
  have hv : M.height (ev c) ≤
      M.mean (gain (fun t : Bool => if t then ev c else 1) y) + M.mean q :=
    chart_height q hq (ev c) y fun t l => hc _
  exact ((h.add hcost).of_le (show M.height (ev c) ≤ _ from by
    rw [← add_assoc, sub_add_cancel]
    exact hv)).little (M.height_nonneg _)

end SkolemActiveIndexUR
end

/-!
A minimal zero sum whose total height dominates the field discriminant
and contact mass cannot survive in an arithmetic limit.  Work over the
subfield generated by the tuple so that logarithmic differentials span.
-/

noncomputable section
namespace SkolemActiveIndexUR

open Module IntermediateField
open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.EffectiveVojta.ManySortedModel
open OAI.NumberTheory.EffectiveVojta.Transfer
open OAI.NumberTheory.Vojta.Geometry (dlog)
open OAI.NumberTheory.Transcendence.Fields

universe u
variable {C : Type u} {M : ManySortedModel C} [M.Basic] {F : Fam C}
variable [∀ c, Field (F c)] [∀ c, NumberField (F c)] [M.NumberFieldTheory F]
variable {I : Type} [Fintype I]

omit [Fintype I] in
private lemma logarithmic_span {L : Type} [Field L] [CharZero L] (z : I → L)
    (hz : ∀ i, z i ≠ 0) (hgen : IntermediateField.adjoin ℚ (Set.range z) = ⊤) :
    ⊤ ≤ Submodule.span L (Set.range (fun i => dlog ℚ (z i))) := by
  have hs : dSpan ℚ (Set.range z) = ⊤ :=
    dSpan_eq_top.mpr (top_unique (hgen.ge.trans (le_acl _)))
  rw [← hs,dSpan_range]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have hm := Submodule.subset_span (R := L) (Set.mem_range_self
    (f := fun i => dlog ℚ (z i)) i)
  change (KaehlerDifferential.D ℚ L) (z i) ∈ Submodule.span L (Set.range (fun i => dlog ℚ (z i)))
  simpa only [Function.comp_apply,dlog,smul_inv_smul₀ (hz i)] using
    (Submodule.smul_mem _ (z i) hm)

set_option maxHeartbeats 1600000 in
private theorem in_generated_field {L : Type} [Field L] [CharZero L]
    [Algebra.EssFiniteType ℚ L] {H : M.R} (hH : Unlimited H)
    (jac : NumberFieldJacobianBound M F) (degree : ∃ n : ℕ, M.degree F ≤ n)
    (e : L →+* M.ty F) (hm : ∀ z, Modest H (M.height (e z)))
    (z : I → L) (hz : ∀ i, z i ≠ 0)
    (hgen : IntermediateField.adjoin ℚ (Set.range z) = ⊤)
    (q : M.Cost F) (hq : 0 ≤ q) (hc : ∀ i, M.hit (e (z i)) ≤ q)
    (hcost : Minor H (M.disc F + M.mean q))
    (h1 : ∃ i, z i = 1) (hs : ∑ i, z i = 0)
    (hnd : ∀ s : Finset I, s.Nonempty → s ≠ Finset.univ → ∑ i ∈ s, z i ≠ 0) :
    ∀ i, Little H (M.height (e (z i))) := by
  classical
  obtain ⟨J,a,ha,hspan,hli⟩ := exists_linearIndependent' L (fun i => dlog ℚ (z i))
  let : Finite J := Finite.of_injective a ha
  let := Fintype.ofFinite J
  let b := Basis.mk hli ((logarithmic_span z hz hgen).trans hspan.ge)
  have hb (j : J) : b j = dlog ℚ (z (a j)) := Basis.mk_apply _ _ _
  let k := (M.smallField F hH).comap e
  have hcoef : ∀ i j, coef z b i j ∈ k :=
    minor_column jac degree hH e hm z hz a b hb q hq hc hcost
  have h := algebraic_coordinates z a b hz hb k hcoef h1 hs hnd
  exact fun i => small_of_algebraic hH e (hz i) (h i)

set_option maxHeartbeats 1600000 in
theorem no_failure (jac : NumberFieldJacobianBound M F)
    (degree : ∃ n : ℕ, M.degree F ≤ n)
    (x : I → M.ty F) (hx : ∀ i, x i ≠ 0)
    (h1 : ∃ i, x i = 1) (hs : ∑ i, x i = 0)
    (hnd : ∀ s : Finset I, s.Nonempty → s ≠ Finset.univ → ∑ i ∈ s, x i ≠ 0)
    (q : M.Cost F) (hq : 0 ≤ q) (hc : ∀ i, M.hit (x i) ≤ q)
    (failure : ∀ n : ℕ, n * (M.disc F + M.mean q + 1) < ∑ i, M.height (x i)) :
    False := by
  classical
  let H := ∑ i, M.height (x i)
  have hH : Unlimited H := by
    intro n
    refine lt_of_le_of_lt ?_ (failure n)
    exact le_mul_of_one_le_right (Nat.cast_nonneg n)
      (le_add_of_nonneg_left (add_nonneg M.disc_nonneg (M.mean_nonneg hq)))
  have hcost : Minor H (M.disc F + M.mean q) := fun n =>
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (Nat.cast_nonneg n)).trans (failure n).le
  have hh (i : I) : M.height (x i) ≤ H :=
    Finset.single_le_sum (f := fun j => M.height (x j))
      (fun j _ => M.height_nonneg _) (Finset.mem_univ i)
  let L := IntermediateField.adjoin ℚ (Set.range x)
  let z : I → L := fun i => ⟨x i, IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i)⟩
  let e : L →+* M.ty F := L.val.toRingHom
  have hgen : IntermediateField.adjoin ℚ (Set.range z) = ⊤ := by
    apply L.lift_injective
    rw [lift_adjoin, lift_top, ← Set.range_comp]
    rfl
  let k := M.modestField F hH
  let k' : IntermediateField ℚ (M.ty F) := k.toIntermediateField fun q =>
    show (q : M.ty F) ∈ k from map_ratCast k.subtype q ▸ (q : k).property
  have hk : L ≤ k' := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i, rfl⟩
    exact (Modest.self hH.nonneg).of_le (M.height_nonneg _) (hh i)
  have hm : ∀ u : L, Modest H (M.height (e u)) := fun u => hk u.property
  have he (i) : e (z i) = x i := rfl
  have hz : ∀ i, z i ≠ 0 := fun i t => hx i ((he i).symm.trans (by rw [t,map_zero]))
  have h1' : ∃ i, z i = 1 := h1.imp (fun i t => e.injective (by rw [he,t,map_one]))
  have hs' : ∑ i, z i = 0 := e.injective (by simp only [map_sum,he,hs,map_zero])
  have hn' : ∀ s : Finset I, s.Nonempty → s ≠ Finset.univ → ∑ i ∈ s, z i ≠ 0 := by
    intro s hne hpr h
    apply hnd s hne hpr
    simpa only [map_sum,he,map_zero] using congrArg e h
  have hi := in_generated_field hH jac degree e hm z hz hgen q hq hc hcost h1' hs' hn'
  have hl : Little H H := Little.sum hH.nonneg (fun i _ => hi i)
  have ht := hl.minor 2
  rw [Nat.cast_ofNat] at ht
  have hp := hH 0
  rw [Nat.cast_zero] at hp
  linarith only [hp,ht]

end SkolemActiveIndexUR
end

/-!
Standard test for a counterexample at a proposed multiplicative constant.
Vanishing proper subsums are detected by sequences obtained by masking
coordinates with zeros. This representation transfers to arbitrary models.
-/

noncomputable section
namespace SkolemActiveIndexUR.Search

open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.EffectiveVojta.Product (Context total)
open OAI.NumberTheory.EffectiveVojta.Transfer.StandardArithmetic

def sumX (c : Context) (y : ℕ → c.K) (m : ℕ) := ∑ i : Fin m, y i.val

lemma sumX_zero (c : Context) (y : ℕ → c.K) : sumX c y 0 = 0 := by simp [sumX]
lemma sumX_succ (c : Context) (y : ℕ → c.K) (m : ℕ) :
    sumX c y (m+1) = sumX c y m + y m := by
  rw [sumX, Fin.sum_univ_castSucc]
  rfl

def scale (c : Context) :=
  Real.log |(NumberField.discr c.K : ℝ)| / (Module.finrank ℚ c.K : ℝ) + mean c.q + 1

def violates (c : Context) (p : ℕ × ℕ) (d : ℕ) : Prop :=
  Module.finrank ℚ c.K ≤ p.2 ∧ 0 ≤ c.q ∧
  0 < p.1 ∧ c.x 0 = 1 ∧
  (∀ i, i < p.1 → c.x i ≠ 0 ∧ hit (c.x i) ≤ c.q) ∧
  sumX c c.x p.1 = 0 ∧
  (∀ y, (∀ i, i < p.1 → y i = 0 ∨ y i = c.x i) → sumX c y p.1 = 0 →
    (∀ i, i < p.1 → y i = 0) ∨ (∀ i, i < p.1 → y i = c.x i)) ∧
  (d : ℝ) * scale c < total c p.1

lemma violates_anti (c : Context) (p : ℕ × ℕ) (d e : ℕ) (h : d ≤ e)
    (he : violates c p e) : violates c p d := by
  obtain ⟨hd,hq,hm,h1,hx,hs,hn,hc⟩ := he
  have hmean : 0 ≤ mean c.q := by
    have hm := mean_mono hq
    have h0 : mean (0 : Cost c.K) = 0 := by
      rw [← zero_smul ℝ (0 : Cost c.K), mean_smul, zero_mul]
    rwa [h0] at hm
  have hdisc : 1 ≤ |(NumberField.discr c.K : ℝ)| := by
    have h := NumberField.discr_ne_zero c.K
    have hp := abs_pos.mpr h
    exact_mod_cast (show (1 : ℤ) ≤ |NumberField.discr c.K| by omega)
  have hscale : 0 ≤ scale c := add_nonneg
    (add_nonneg (div_nonneg (Real.log_nonneg hdisc) (by positivity)) hmean) zero_le_one
  exact ⟨hd,hq,hm,h1,hx,hs,hn,(mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hscale).trans_lt hc⟩

lemma mask {K : Type} [Field K] {m : ℕ} (x y : Fin m → K)
    (hn : ∀ s : Finset (Fin m), s.Nonempty → s ≠ Finset.univ → ∑ i ∈ s, x i ≠ 0)
    (hm : ∀ i, y i = 0 ∨ y i = x i) (hs : ∑ i, y i = 0) :
    (∀ i, y i = 0) ∨ (∀ i, y i = x i) := by
  classical
  let s := Finset.univ.filter fun i => y i ≠ 0
  have he (i) (hi : i ∈ s) := (hm i).resolve_left (Finset.mem_filter.mp hi).2
  by_cases h : s = Finset.univ
  · exact Or.inr fun i => he i (h.symm ▸ Finset.mem_univ i)
  left
  intro j
  by_contra hj
  apply hn s ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ j,hj⟩⟩ h
  rw [← Finset.sum_congr (s₁ := s) rfl he]
  refine Eq.trans ?_ hs
  exact Finset.sum_subset (Finset.filter_subset _ _) (fun i hi notmem =>
    not_not.mp fun hn => notmem (Finset.mem_filter.mpr ⟨hi, hn⟩))

end SkolemActiveIndexUR.Search
end

/-!
Transfer the finite-sum recurrences and the masked-subsum test using
the shallow many-sorted language. The shared context, arity, height,
and covering cost symbols come from socool1345's Ms19VojtaProductCount.
The new symbol sums the first m entries of an arbitrary sequence.
-/

noncomputable section
namespace SkolemActiveIndexUR.Search

open OAI.NumberTheory
open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.EffectiveVojta.ManySortedModel
open OAI.NumberTheory.EffectiveVojta.Product
  (Context F SeqF point budget sumH total total_zero total_succ)

variable (M : ManySortedModel Context)

def sumM (y : M.ty SeqF) (m : M.N) : M.ty F :=
  M.fn (Fam.arr SeqF SeqF) (.atom 7201906) sumX y m

def bad (m D d : M.N) : Prop :=
  M.fn (Fam.arr (.quote (ℕ × ℕ)) (Fam.arr (.quote ℕ) .prop))
    (.atom 47447483829904575266484193) violates (M.pair m D) d

structure Laws : Prop where
  empty : ∃ _ : M.ty SeqF, True
  update : ∀ (y : M.ty SeqF) (i : M.N) (a : M.ty F),
    ∃ z : M.ty SeqF, z i = a ∧ ∀ j, j ≠ i → z j = y j
  sumZero : sumH M 0 = 0
  sumStep : ∀ i, sumH M (i+1) = sumH M i + M.height (point M i)
  seqZero : ∀ y, sumM M y 0 = 0
  seqStep : ∀ y i, sumM M y (i+1) = sumM M y i + y i
  down : ∀ m D d e, d ≤ e → bad M m D e → bad M m D d
  extract : ∀ m D d, bad M m D d →
    M.degree F ≤ D ∧ 0 ≤ budget M ∧ 0 < m ∧ point M 0 = 1 ∧
    (∀ i, i < m → point M i ≠ 0 ∧ M.hit (point M i) ≤ budget M) ∧
    sumM M (point M) m = 0 ∧
    (∀ y : M.ty SeqF, (∀ i, i < m → y i = 0 ∨ y i = point M i) → sumM M y m = 0 →
      (∀ i, i < m → y i = 0) ∨ (∀ i, i < m → y i = point M i)) ∧
    M.ofNat d * (M.disc F + M.mean (budget M) + 1) < sumH M m

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def laws : Event fun M : ManySortedModel Context => Laws M := by
  let code0 : Shallow.F (C := Context) [] :=
    (Shallow.F.ex (A := SeqF) Shallow.F.true)
  let code1 : Shallow.F (C := Context) [] :=
    (Shallow.F.all (A := SeqF) (Shallow.F.all (A := Fam.nat) (Shallow.F.all (A := F) (Shallow.F.ex (A := SeqF) (Shallow.F.and (Shallow.F.eq (A := F) (Shallow.T.app (Shallow.T.var Shallow.V.zero) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.F.all (A := Fam.nat) (Shallow.F.imp (Shallow.F.imp (Shallow.F.eq (A := Fam.nat) (Shallow.T.var Shallow.V.zero) (Shallow.T.var Shallow.V.zero.succ.succ.succ)) Shallow.F.false) (Shallow.F.eq (A := F) (Shallow.T.app (Shallow.T.var Shallow.V.zero.succ) (Shallow.T.var Shallow.V.zero)) (Shallow.T.app (Shallow.T.var Shallow.V.zero.succ.succ.succ.succ) (Shallow.T.var Shallow.V.zero))))))))))
  let code2 : Shallow.F (C := Context) [] :=
    (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.real) (Tag.atom 7201904) total) (Shallow.T.fn Fam.nat (Tag.atom 1000134001253004122004737) (fun c => 0))) (Shallow.T.fn Fam.real (Tag.atom 1000134001253004122004737) (fun c => 0)))
  let code3 : Shallow.F (C := Context) [] :=
    (Shallow.F.all (A := Fam.nat) (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.real) (Tag.atom 7201904) total) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.nat)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.fn Fam.nat (Tag.atom 1000120000803001457) (fun c => 1)))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.real)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.real) (Tag.atom 7201904) total) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.fn (Fam.arr F Fam.real) (Tag.atom 595495112736654585685582174) (fun x => Transcendence.Arith.height)) (Shallow.T.app (Shallow.T.fn SeqF (Tag.atom 7201902) (fun c => c.x)) (Shallow.T.var Shallow.V.zero))))))
  let code4 : Shallow.F (C := Context) [] :=
    (Shallow.F.all (A := SeqF) (Shallow.F.eq (A := F) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr SeqF SeqF) (Tag.atom 7201906) sumX) (Shallow.T.var Shallow.V.zero)) (Shallow.T.fn Fam.nat (Tag.atom 1000134001253004122004737) (fun c => 0))) (Shallow.T.fn F (Tag.atom 1000134001253004122004737) (fun c => 0))))
  let code5 : Shallow.F (C := Context) [] :=
    (Shallow.F.all (A := SeqF) (Shallow.F.all (A := Fam.nat) (Shallow.F.eq (A := F) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr SeqF SeqF) (Tag.atom 7201906) sumX) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.nat)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.fn Fam.nat (Tag.atom 1000120000803001457) (fun c => 1)))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr F (Fam.arr F F)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr SeqF SeqF) (Tag.atom 7201906) sumX) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.var Shallow.V.zero.succ) (Shallow.T.var Shallow.V.zero))))))
  let code6 : Shallow.F (C := Context) [] :=
    (Shallow.F.all (A := Fam.nat) (Shallow.F.all (A := Fam.nat) (Shallow.F.all (A := Fam.nat) (Shallow.F.all (A := Fam.nat) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr (Fam.quote (ℕ × ℕ)) (Fam.arr (Fam.quote ℕ) Fam.prop)) (Tag.atom 47447483829904575266484193) violates) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat (Fam.nat.prod Fam.nat))) (Tag.atom 386767332011054140219595653) (fun x => Prod.mk)) (Shallow.T.var Shallow.V.zero.succ.succ.succ)) (Shallow.T.var Shallow.V.zero.succ.succ))) (Shallow.T.var Shallow.V.zero))) (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr (Fam.quote (ℕ × ℕ)) (Fam.arr (Fam.quote ℕ) Fam.prop)) (Tag.atom 47447483829904575266484193) violates) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat (Fam.nat.prod Fam.nat))) (Tag.atom 386767332011054140219595653) (fun x => Prod.mk)) (Shallow.T.var Shallow.V.zero.succ.succ.succ)) (Shallow.T.var Shallow.V.zero.succ.succ))) (Shallow.T.var Shallow.V.zero.succ)))))))))
  let code7 : Shallow.F (C := Context) [] :=
    (Shallow.F.all (A := Fam.nat) (Shallow.F.all (A := Fam.nat) (Shallow.F.all (A := Fam.nat) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr (Fam.quote (ℕ × ℕ)) (Fam.arr (Fam.quote ℕ) Fam.prop)) (Tag.atom 47447483829904575266484193) violates) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat (Fam.nat.prod Fam.nat))) (Tag.atom 386767332011054140219595653) (fun x => Prod.mk)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.var Shallow.V.zero))) (Shallow.F.and (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.fn Fam.nat ((Tag.atom 319761681799235783144942505).join F.tag) (fun c => Module.finrank ℚ (F.ty c)))) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.F.and (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr F.cost (Fam.arr F.cost Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.fn F.cost (Tag.atom 1000134001253004122004737) (fun c => 0))) (Shallow.T.fn F.cost (Tag.atom 7201903) (fun c => c.q)))) (Shallow.F.and (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.prop)) (Tag.atom 1000114000449) (fun c a b => a < b)) (Shallow.T.fn Fam.nat (Tag.atom 1000134001253004122004737) (fun c => 0))) (Shallow.T.var Shallow.V.zero.succ.succ))) (Shallow.F.and (Shallow.F.eq (A := F) (Shallow.T.app (Shallow.T.fn SeqF (Tag.atom 7201902) (fun c => c.x)) (Shallow.T.fn Fam.nat (Tag.atom 1000134001253004122004737) (fun c => 0))) (Shallow.T.fn F (Tag.atom 1000120000803001457) (fun c => 1))) (Shallow.F.and (Shallow.F.all (A := Fam.nat) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.prop)) (Tag.atom 1000114000449) (fun c a b => a < b)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.var Shallow.V.zero.succ.succ.succ))) (Shallow.F.and (Shallow.F.imp (Shallow.F.eq (A := F) (Shallow.T.app (Shallow.T.fn SeqF (Tag.atom 7201902) (fun c => c.x)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.fn F (Tag.atom 1000134001253004122004737) (fun c => 0))) Shallow.F.false) (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr F.cost (Fam.arr F.cost Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.app (Shallow.T.fn (Fam.arr F F.cost) (Tag.atom 296444440859430769929256210) (fun x => Transfer.StandardArithmetic.hit)) (Shallow.T.app (Shallow.T.fn SeqF (Tag.atom 7201902) (fun c => c.x)) (Shallow.T.var Shallow.V.zero)))) (Shallow.T.fn F.cost (Tag.atom 7201903) (fun c => c.q))))))) (Shallow.F.and (Shallow.F.eq (A := F) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr SeqF SeqF) (Tag.atom 7201906) sumX) (Shallow.T.fn SeqF (Tag.atom 7201902) (fun c => c.x))) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.fn F (Tag.atom 1000134001253004122004737) (fun c => 0))) (Shallow.F.and (Shallow.F.all (A := SeqF) (Shallow.F.imp (Shallow.F.all (A := Fam.nat) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.prop)) (Tag.atom 1000114000449) (fun c a b => a < b)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.var Shallow.V.zero.succ.succ.succ.succ))) (Shallow.F.or (Shallow.F.eq (A := F) (Shallow.T.app (Shallow.T.var Shallow.V.zero.succ) (Shallow.T.var Shallow.V.zero)) (Shallow.T.fn F (Tag.atom 1000134001253004122004737) (fun c => 0))) (Shallow.F.eq (A := F) (Shallow.T.app (Shallow.T.var Shallow.V.zero.succ) (Shallow.T.var Shallow.V.zero)) (Shallow.T.app (Shallow.T.fn SeqF (Tag.atom 7201902) (fun c => c.x)) (Shallow.T.var Shallow.V.zero)))))) (Shallow.F.imp (Shallow.F.eq (A := F) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr SeqF SeqF) (Tag.atom 7201906) sumX) (Shallow.T.var Shallow.V.zero)) (Shallow.T.var Shallow.V.zero.succ.succ.succ)) (Shallow.T.fn F (Tag.atom 1000134001253004122004737) (fun c => 0))) (Shallow.F.or (Shallow.F.all (A := Fam.nat) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.prop)) (Tag.atom 1000114000449) (fun c a b => a < b)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.var Shallow.V.zero.succ.succ.succ.succ))) (Shallow.F.eq (A := F) (Shallow.T.app (Shallow.T.var Shallow.V.zero.succ) (Shallow.T.var Shallow.V.zero)) (Shallow.T.fn F (Tag.atom 1000134001253004122004737) (fun c => 0))))) (Shallow.F.all (A := Fam.nat) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.prop)) (Tag.atom 1000114000449) (fun c a b => a < b)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.var Shallow.V.zero.succ.succ.succ.succ))) (Shallow.F.eq (A := F) (Shallow.T.app (Shallow.T.var Shallow.V.zero.succ) (Shallow.T.var Shallow.V.zero)) (Shallow.T.app (Shallow.T.fn SeqF (Tag.atom 7201902) (fun c => c.x)) (Shallow.T.var Shallow.V.zero))))))))) (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.prop)) (Tag.atom 1000114000449) (fun c a b => a < b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.real)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.real) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.real)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.real)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.fn Fam.real ((Tag.atom 161775216832586434758261055).join F.tag) (fun c => Real.log |↑(NumberField.discr (F.ty c))| / ↑(Module.finrank ℚ (F.ty c))))) (Shallow.T.app (Shallow.T.fn (Fam.arr F.cost Fam.real) (Tag.atom 161775225832663434959261219) (fun x => Transfer.StandardArithmetic.mean)) (Shallow.T.fn F.cost (Tag.atom 7201903) (fun c => c.q))))) (Shallow.T.fn Fam.real (Tag.atom 1000120000803001457) (fun c => 1))))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.real) (Tag.atom 7201904) total) (Shallow.T.var Shallow.V.zero.succ.succ)))))))))))))))
  refine Event.mono (Event.and (Shallow.transfer code0 ?empty)
    (Event.and (Shallow.transfer code1 ?update)
    (Event.and (Shallow.transfer code2 ?sumZero)
    (Event.and (Shallow.transfer code3 ?sumStep)
    (Event.and (Shallow.transfer code4 ?seqZero)
    (Event.and (Shallow.transfer code5 ?seqStep)
    (Event.and (Shallow.transfer code6 ?down)
    (Shallow.transfer code7 ?extract)))))))) ?package
  case package =>
    intro M hs
    obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := hs
    exact ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩
  all_goals dsimp only [code0, code1, code2, code3, code4, code5, code6, code7, Shallow.pred, Shallow.F.all, Shallow.F.ex, Shallow.F.eq, Shallow.F.truth, Shallow.F.like, Shallow.F.imp, Shallow.F.and, Shallow.F.or, Shallow.F.iff, Shallow.F.true, Shallow.F.false, Shallow.T.app, Shallow.T.var, Shallow.T.fn, Shallow.V.zero, Shallow.V.succ, std, Fam.arr, Fam.nat, Fam.int, Fam.rat, Fam.real, Fam.prop]
  all_goals intro c
  · exact ⟨fun _ => 0,trivial⟩
  · intro y i a
    exact ⟨Function.update y i a, Function.update_self _ _ _,
      fun j h => Function.update_of_ne h _ _⟩
  · exact total_zero c
  · exact total_succ c
  · exact sumX_zero c
  · exact sumX_succ c
  · exact fun m D => violates_anti c (m,D)
  · exact fun _ _ _ h => h

end SkolemActiveIndexUR.Search
end

/-!
At a standard arity we expand the sum recurrence by induction.
An arbitrary standard subset is represented by finitely many updates,
so its sum cannot vanish unless it is empty or the full index set.
-/

noncomputable section
namespace SkolemActiveIndexUR.Search

open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.EffectiveVojta.ManySortedModel
open OAI.NumberTheory.EffectiveVojta.Transfer
open OAI.NumberTheory.EffectiveVojta.Product (Context F SeqF point budget sumH coords)

variable {M : ManySortedModel Context} [M.Basic] [M.NumberFieldTheory F]
variable (l : Laws M)
include l

omit [M.NumberFieldTheory F] in
private lemma realize {m : ℕ} (z : Fin m → M.ty F) (s : Finset (Fin m)) :
    ∃ y : M.ty SeqF, ∀ i ∈ s, y (i.val : M.N) = z i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨l.empty.choose, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨y,hy⟩ := ih
    obtain ⟨w,hw,he⟩ := l.update y (i.val : M.N) (z i)
    refine ⟨w, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hw
    · have h : j ≠ i := fun h => hi (h ▸ hj)
      exact (he _ (fun e => h (Fin.ext (Nat.cast_injective (R := M.N) e)))).trans (hy j hj)

private lemma std_sum (y : M.ty SeqF) (m : ℕ) :
    sumM M y (m : M.N) = ∑ i : Fin m, y (i.val : M.N) := by
  induction m with
  | zero => simp [l.seqZero]
  | succ m ih =>
    rw [Nat.cast_add,Nat.cast_one,l.seqStep,Fin.sum_univ_castSucc,ih]
    rfl

omit [M.NumberFieldTheory F] in
private lemma std_height (m : ℕ) :
    sumH M (m : M.N) = ∑ i, M.height (coords M m i) := by
  induction m with
  | zero => simp [l.sumZero]
  | succ m ih =>
    rw [Nat.cast_add,Nat.cast_one,l.sumStep,Fin.sum_univ_castSucc,ih]
    rfl

private lemma minimal (m : ℕ) (hx : ∀ i : Fin m, coords M m i ≠ 0)
    (hmask : ∀ y : M.ty SeqF, (∀ i, i < (m : M.N) → y i = 0 ∨ y i = point M i) →
      sumM M y m = 0 → (∀ i, i < (m : M.N) → y i = 0) ∨
      (∀ i, i < (m : M.N) → y i = point M i))
    (s : Finset (Fin m)) (hne : s.Nonempty) (hpr : s ≠ Finset.univ) :
    ∑ i ∈ s, coords M m i ≠ 0 := by
  classical
  intro hs
  let z := fun i : Fin m => if i ∈ s then coords M m i else 0
  obtain ⟨y,hy⟩ := realize l z Finset.univ
  have hy' (i : Fin m) : y (i.val : M.N) = z i := hy i (Finset.mem_univ _)
  have he (i : M.N) (hi : i < m) : y i = 0 ∨ y i = point M i := by
    obtain ⟨j,rfl⟩ := M.exists_natCast_of_le hi.le
    let b : Fin m := ⟨j,Nat.cast_lt.mp hi⟩
    rw [show y (j : M.N) = z b from hy' b]
    unfold z
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hz : sumM M y m = 0 := by
    rw [std_sum l]
    simp_rw [hy',z]
    rw [← Finset.sum_filter]
    simpa using hs
  rcases hmask y he hz with h0 | hall
  · obtain ⟨i,hi⟩ := hne
    exact hx i ((ite_eq_left (e := (0 : M.ty F)) hi).symm.trans
      ((hy' i).symm.trans (h0 _ (Nat.cast_lt.mpr i.isLt))))
  · apply hpr
    apply Finset.eq_univ_of_forall
    intro i
    by_contra hi
    have he' : z i = coords M m i := (hy' i).symm.trans (hall _ (Nat.cast_lt.mpr i.isLt))
    exact hx i (by simpa [z,hi] using he'.symm)

theorem impossible (jac : NumberFieldJacobianBound M F) (m D : ℕ)
    (fails : ∀ d : ℕ, bad M m D d) : False := by
  obtain ⟨hD,hq,hm,h1,hi,hs,hn,_⟩ := l.extract _ _ _ (fails 0)
  have hpos : 0 < m := Nat.cast_pos.mp hm
  have hx (i : Fin m) : coords M m i ≠ 0 := (hi _ (Nat.cast_lt.mpr i.isLt)).1
  have hfirst : coords M m ⟨0,hpos⟩ = 1 := by simpa [coords] using h1
  rw [std_sum l] at hs
  refine no_failure jac ⟨D,hD⟩ (coords M m) hx ⟨_,hfirst⟩ hs
    (minimal l m hx hn) (budget M) hq (fun i => (hi _ (Nat.cast_lt.mpr i.isLt)).2) ?_
  intro n
  obtain ⟨_,_,_,_,_,_,_,h⟩ := l.extract _ _ _ (fails n)
  rwa [std_height l,M.ofNat_natCast] at h

end SkolemActiveIndexUR.Search
end

/-!
Apply the certified many-sorted search from OpenAI/math.  The context and
quotation events agree with socool1345's Ms19VojtaProductCount.Request.
Here the only output is the constant multiplying the entire cost plus one.
-/

noncomputable section
namespace SkolemActiveIndexUR.Search

open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.EffectiveVojta.ManySortedModel
open OAI.NumberTheory.EffectiveVojta.Transfer
open OAI.NumberTheory.EffectiveVojta.Product (Context F SeqF)

def valid (M : ManySortedModel Context) : Prop :=
  M.Basic ∧ M.NumberFieldTheory F ∧ Laws M ∧
  (∀ [M.Basic] [M.NumberFieldTheory F], NumberFieldJacobianBound M F ∧ Northcott M F) ∧
  (∀ n : ℕ, M.quote n = (n : M.N)) ∧
  (∀ m D : ℕ, M.quote (m,D) = M.pair (M.quote m) (M.quote D))

def events : Event valid :=
  (basic Context).and ((nf F).and (laws.and
    ((transfer_of_integerJacobianBound Jacobian.integer_jacobian_bound Context F).and
      (quote_nat.and (quote_prod ℕ ℕ)))))

theorem test_eq (M : ManySortedModel Context) (h : valid M) (m D d : ℕ) :
    M.test violates (m,D) d = bad M m D d := by
  rw [test, h.2.2.2.2.2, h.2.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.1]
  rfl

def request : Request (fun _ => True) violates where
  U := valid
  evt := events
  ready := by
    rintro ⟨m,D⟩ _
    refine ⟨Set.univ, ?_, ?_⟩
    · intro M h hf
      have := h.1
      have := h.2.1
      exact impossible h.2.2.1 h.2.2.2.1.1 m D fun d =>
        (test_eq M h m D d).mp (hf d (Set.mem_univ d))
    · intro a _ b _
      refine ⟨max a b, Set.mem_univ _, ?_⟩
      intro M h hf
      have := h.1
      rw [test_eq M h] at hf
      rw [test_eq M h, test_eq M h]
      exact ⟨h.2.2.1.down _ _ _ _ (Nat.cast_le.mpr (le_max_left a b)) hf,
             h.2.2.1.down _ _ _ _ (Nat.cast_le.mpr (le_max_right a b)) hf⟩

def depth (p : ℕ × ℕ) : ℕ := (request.cfg.solve p).get (request.halts p trivial)

theorem depth_mem (p : ℕ × ℕ) : depth p ∈ request.cfg.solve p :=
  Part.get_mem (request.halts p trivial)

theorem computable_depth : Computable depth :=
  request.cfg.solve_partrec.of_eq_tot depth_mem

theorem sufficient (dict : Traceable request.trail) (m D : ℕ) :
    ∀ c, ¬violates c (m,D) (depth (m,D)) :=
  request.sound dict (m,D) (depth (m,D)) (depth_mem _)

end SkolemActiveIndexUR.Search
end

/-!
Extend the verified label table with the new sequence sum operation and
the present query.  Definitional equality checks the dictionary on every
occurrence in the full trace, including the arithmetic and Jacobian events.
-/

noncomputable section
namespace SkolemActiveIndexUR.Search

open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.EffectiveVojta.ManySortedModel
open OAI.NumberTheory.EffectiveVojta.Product (Context F SeqF)

private def insertLabel (a : Label Context) (t : ℕ → Label Context) : ℕ → Label Context :=
  fun n => Bool.rec (motive := fun _ => Label Context) (t n) a (n == a.key)

private def dictionary : ℕ → Label Context :=
  insertLabel (.sym (Fam.arr (Fam.quote (ℕ × ℕ)) (Fam.arr (Fam.quote ℕ) .prop))
    (.atom 47447483829904575266484193) violates) <|
  insertLabel (.sort (Fam.arr SeqF SeqF)) <|
  insertLabel (.sym (Fam.arr SeqF SeqF) (.atom 7201906) sumX) <|
  OAI.NumberTheory.EffectiveVojta.Product.table

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
theorem consistent : Traceable request.trail := by
  refine ⟨dictionary, ?_⟩
  rfl

end SkolemActiveIndexUR.Search
end

/-!
A normalized tuple has a nonunit coordinate precisely at the contact
places of the original tuple.  Use one copy of the standard local weight
for the whole union, regardless of the number of nonunit coordinates.
-/

noncomputable section
namespace SkolemActiveIndexUR.Search

open NumberField
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.EffectiveVojta.Product
  (Context total unionCost unionCost_nonneg mean_unionCost covered_hit atFinite)
open OAI.NumberTheory.EffectiveVojta.Transfer.StandardArithmetic

variable {K : Type} [Field K] [NumberField K] {m : ℕ}

lemma tupleHeight (x : Fin m → K) :
    Height.logHeight x / (Module.finrank ℚ K : ℝ) ≤ ∑ i, height (x i) := by
  classical
  let f : Fin m → Fin m → Fin 2 := fun i j => if i = j then 0 else 1
  let t := fun i : Fin m => ![x i, (1:K)]
  let p := fun r : Fin m → Fin 2 => ∏ i, t i (r i)
  have h : p ∘ f = x := by
    funext i
    change ∏ j, t j (f i j) = x i
    rw [Finset.prod_eq_single i]
    · simp [t,f]
    · exact fun j _ hj => by simp [t,f,hj.symm]
    · simp
  have hn (i : Fin m) : t i ≠ 0 := by simp [t]
  have hp : Height.logHeight p = ∑ i, Height.logHeight (t i) :=
    Height.logHeight_fun_prod_eq (ι := fun _ : Fin m => Fin 2) (x := t) hn
  have ht := Height.logHeight_comp_le f p
  rw [h,hp] at ht
  simp_rw [height_eq, Height.logHeight₁_eq_logHeight]
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right ht (Nat.cast_nonneg _)

def contacts (x : Fin m → K) : Set (FinitePlace K) := {w | ∃ i, w (x i) ≠ 1}

lemma finite_contacts {x : Fin m → K} (hx : ∀ i, x i ≠ 0) : (contacts x).Finite := by
  have hf (i : Fin m) : {w : FinitePlace K | w (x i) ≠ 1}.Finite :=
    FinitePlace.hasFiniteMulSupport (hx i)
  exact (Set.finite_iUnion hf).subset fun _ h => Set.mem_iUnion.mpr h

lemma covers {x : Fin m → K} (T : Finset (FinitePlace K)) (hT : (T : Set _) = contacts x)
    (i : Fin m) : hit (x i) ≤ unionCost T := by
  apply covered_hit
  intro v hv
  rw [← pow_eq_one_iff_of_nonneg (v.abv.nonneg _) v.deg_pos.ne',v.abv_pow_deg]
  by_contra hn
  have hw : v.mathlib ∈ T := by
    change v.mathlib ∈ (T : Set _)
    rw [hT]
    exact ⟨i,hn⟩
  apply hv
  refine Finset.mem_map.mpr ⟨v.mathlib,hw,?_⟩
  change Place.fin (FinitePlace.equivHeightOneSpectrum
    (FinitePlace.equivHeightOneSpectrum.symm v)) = Place.fin v
  rw [Equiv.apply_symm_apply]

lemma contact_iff (y : Fin m → K) (j : Fin m) (hj : y j ≠ 0) (w : FinitePlace K) :
    w ∈ contacts ((y j)⁻¹ • y) ↔ ∃ i l, w (y i) ≠ w (y l) := by
  have h0 : w (y j) ≠ 0 := (map_ne_zero _).mpr hj
  have h (i : Fin m) : w (((y j)⁻¹ • y) i) = 1 ↔ w (y i) = w (y j) := by
    rw [Pi.smul_apply,smul_eq_mul,map_mul,map_inv₀,inv_mul_eq_one₀ h0,eq_comm]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i,j,fun he => hi ((h i).mpr he)⟩
  · rintro ⟨i,l,hil⟩
    by_cases hi : w (y i) = w (y j)
    · exact ⟨l, fun he => hil (hi.trans ((h l).mp he).symm)⟩
    · exact ⟨i, fun he => hi ((h i).mp he)⟩

theorem standard_bound {D d : ℕ} (ready : ∀ c, ¬violates c (m,D) d)
    (hm : 2 ≤ m) (hk : Module.finrank ℚ K ≤ D)
    (y : Fin m → K) (hy : ∀ i, y i ≠ 0) (hs : ∑ i, y i = 0)
    (hn : ∀ s : Finset (Fin m), s.Nonempty → s ≠ Finset.univ → ∑ i ∈ s, y i ≠ 0) :
    let e := (Module.finrank ℚ K : ℝ)
    ∃ T : Finset (FinitePlace K), (∀ w, w ∈ T ↔ ∃ i j, w (y i) ≠ w (y j)) ∧
      Height.logHeight y / e ≤ d * (Real.log |(NumberField.discr K : ℝ)| / e +
        ∑ w ∈ T, Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ) / e) + d := by
  classical
  let j : Fin m := ⟨0,by omega⟩
  let x := (y j)⁻¹ • y
  have hx (i) : x i ≠ 0 := mul_ne_zero (inv_ne_zero (hy j)) (hy i)
  have h1 : x j = 1 := inv_mul_cancel₀ (hy j)
  have hz : ∑ i, x i = 0 := by simp only [x,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,hs,mul_zero]
  have hmin : ∀ s : Finset (Fin m), s.Nonempty → s ≠ Finset.univ → ∑ i ∈ s, x i ≠ 0 := by
    intro s hne hpr
    simp only [x,Pi.smul_apply,smul_eq_mul, ← Finset.mul_sum]
    exact mul_ne_zero (inv_ne_zero (hy j)) (hn s hne hpr)
  let T := (finite_contacts hx).toFinset
  have hT : (T : Set _) = contacts x := Set.Finite.coe_toFinset _
  refine ⟨T,fun w => ?_,?_⟩
  · change w ∈ (T : Set _) ↔ _
    rw [hT]
    exact contact_iff y j (hy j) w
  let c : Context := ⟨K,fun i => if h : i < m then x ⟨i,h⟩ else 0,unionCost T⟩
  have hv (i : ℕ) (hi : i < m) : c.x i = x ⟨i,hi⟩ := dite_eq_left hi
  have ht : total c m = ∑ i, height (x i) :=
    Finset.sum_congr rfl fun i _ => congrArg height (hv _ i.isLt)
  have hb : total c m ≤ (d : ℝ) * scale c := by
    by_contra! h
    apply ready c
    refine ⟨hk,unionCost_nonneg T,by exact j.isLt,(hv _ j.isLt).trans h1,?_,?_,?_,h⟩
    · intro i hi
      rw [hv i hi]
      exact ⟨hx _,covers T hT _⟩
    · exact Eq.trans (Finset.sum_congr rfl fun i _ => hv _ i.isLt) hz
    · intro z hmask hzero
      have hp (i : Fin m) : z i = 0 ∨ z i = x i :=
        (hmask _ i.isLt).imp_right fun he => he.trans (hv _ i.isLt)
      rcases mask x (fun i => z i.val) hmin hp hzero with ha | ha
      · exact Or.inl fun i hi => ha ⟨i,hi⟩
      · exact Or.inr fun i hi => (ha ⟨i,hi⟩).trans (hv i hi).symm
  rw [ht] at hb
  rw [← Height.logHeight_smul_eq_logHeight y (inv_ne_zero (hy j))]
  refine (tupleHeight x).trans (hb.trans_eq ?_)
  change (d:ℝ) * (Real.log |(NumberField.discr K : ℝ)| / (Module.finrank ℚ K : ℝ) +
    mean (unionCost T) + 1) = _
  rw [mean_unionCost,mul_add,mul_one]

end SkolemActiveIndexUR.Search
end

open SkolemActiveIndexUR.Search

theorem SkolemActiveIndexUR.uniformRadical : (by
  classical
  exact
    ∃ A B : ℕ × ℕ → ℕ, Computable A ∧ Computable B ∧
    ∀ m b : ℕ, 2 ≤ m → 1 ≤ b → ∀ (K : Type) [Field K] [NumberField K],
    Module.finrank ℚ K ≤ b → ∀ y : Fin m → K, (∀ i, y i ≠ 0) →
    (∑ i, y i) = 0 →
    (∀ I : Finset (Fin m), I.Nonempty → I ≠ Finset.univ → (∑ i ∈ I, y i) ≠ 0) →
    let e := (Module.finrank ℚ K : ℝ)
    ∃ T : Finset (NumberField.FinitePlace K),
      (∀ w, w ∈ T ↔ ∃ i j, w (y i) ≠ w (y j)) ∧
      Height.logHeight y / e ≤ (A (m,b) : ℝ) *
        (Real.log |(NumberField.discr K : ℝ)| / e +
        ∑ w ∈ T, Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ) / e) + (B (m,b) : ℝ)) := by
  classical
  refine ⟨depth, depth, computable_depth, computable_depth, ?_⟩
  intro m b hm _ K _ _ hk y hy hs hn
  exact standard_bound (sufficient consistent m b) hm hk y hy hs hn
