import Conjectures.Erdos.Oai14Beal.BosePart01
import Conjectures.Erdos.Oai14Beal.ConePart01
import Conjectures.Erdos.Oai14Beal.DegreePart02
import Conjectures.Erdos.Oai14Beal.PowerPricePart01
import Conjectures.Erdos.Oai14Beal.ProbeCalculusPart06
import Conjectures.Erdos.Oai14Beal.ProfilePart01
import Conjectures.Erdos.Oai14Beal.ProfilePart03
import Conjectures.Erdos.Oai14Beal.Projection
import Conjectures.Erdos.Oai14Beal.WindowPricePart01
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithPlace
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Subring.Defs

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/

/- OAI/NumberTheory/Beal/Segre/Coefficients.lean -/
section
section

namespace OAI.NumberTheory.Beal.Segre

variable {n : ℕ} {F : Type*} [NonUnitalNonAssocSemiring F]

def coeff (x : Bool × Fin n → F) (k : ℕ) : F :=
  ∑ i : Fin n, ∑ j : Fin n,
    if (i : ℕ) + (j : ℕ) = k then x (false,i) * x (true,j) else 0

lemma map_coeff {F' : Type*} [NonUnitalNonAssocSemiring F']
    {G : Type*} [FunLike G F F'] [AddMonoidHomClass G F F'] [MulHomClass G F F']
    (f : G) (x : Bool × Fin n → F) (k : ℕ) :
    f (coeff x k) = coeff (fun i => f (x i)) k := by
  simp only [coeff, map_sum, apply_ite f, map_mul, map_zero]

lemma coeff_of_ge (x : Bool × Fin n → F) {k : ℕ} (hk : 2*n-1 ≤ k) :
    coeff x k = 0 :=
  Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
    ite_eq_right (by omega)

end OAI.NumberTheory.Beal.Segre

end
end

/- OAI/NumberTheory/Beal/Segre/Content.lean -/
section
namespace OAI.NumberTheory.Beal.Segre

open Submodule

variable {R : Type*} [CommRing R]

noncomputable section
variable {m n : ℕ}

private def cont {ι : Type*} (x : ι → R) : Submodule ℤ R :=
  span ℤ (Set.range x)

private theorem elt {ι : Type*} (x : ι → R) (i : ι) : x i ∈ cont x :=
  subset_span (Set.mem_range_self i)

private theorem cont_le {ι : Type*} {x : ι → R} {C : Submodule ℤ R}
    (h : ∀ i, x i ∈ C) : cont x ≤ C :=
  span_le.mpr (Set.range_subset_iff.mpr h)

private theorem cont_zero (x : Fin 0 → R) : cont x = 0 :=
  le_antisymm (cont_le fun i => Fin.elim0 i) bot_le

private theorem cont_succ (x : Fin (m+1) → R) :
    cont x = cont (Fin.tail x) + ℤ ∙ (x 0) := by
  rw [Submodule.add_eq_sup]
  apply le_antisymm
  · refine cont_le <| Fin.cases ?_ ?_
    · exact mem_sup_right (mem_span_singleton_self _)
    · exact fun i => mem_sup_left (elt (Fin.tail x) i)
  · exact sup_le (cont_le fun i => elt x i.succ)
      ((span_singleton_le_iff_mem ..).mpr (elt x 0))

private def conv0 (x : Fin m → R) (y : Fin n → R) (k : ℕ) : R :=
  ∑ i : Fin m, ∑ j : Fin n,
    if (i : ℕ) + (j : ℕ) = k then x i * y j else 0

private theorem conv0_comm (x : Fin m → R) (y : Fin n → R) :
    conv0 x y = conv0 y x := by
  ext
  unfold conv0
  rw [Finset.sum_comm]
  simp [add_comm, mul_comm]

private theorem first_term (x : Fin (m+1) → R) (y : Fin (n+1) → R) :
    (ℤ ∙ (x 0)) * (ℤ ∙ (y 0)) ≤ cont (conv0 x y) := by
  have he : conv0 x y 0 = x 0*y 0 := by
    simp [conv0, Fin.sum_univ_succ]
  rw [span_mul_span, Set.singleton_mul_singleton, span_singleton_le_iff_mem, ← he]
  exact elt _ _

private theorem tail (x : Fin (m+1) → R) (y : Fin n → R) :
    cont (conv0 (Fin.tail x) y) ≤ cont (conv0 x y) + (ℤ ∙ (x 0)) * cont y := by
  refine cont_le fun k => ?_
  let c := ∑ j : Fin n, if (j:ℕ) = k+1 then x 0 * y j else 0
  have he : conv0 (Fin.tail x) y k = conv0 x y (k+1) - c := by
    unfold conv0
    rw [Fin.sum_univ_succ]
    simp [c, Fin.tail, add_right_comm _ 1]
  rw [he, Submodule.add_eq_sup]
  refine Submodule.sub_mem _ (mem_sup_left <| elt _ _) (mem_sup_right ?_)
  refine Submodule.sum_mem _ fun j _ => ?_
  split
  · exact mul_mem_mul (mem_span_singleton_self _) (elt _ _)
  · exact Submodule.zero_mem _

section
variable {S : Type*} [IdemCommSemiring S]

private theorem expand {a A A' : S} (h : A = A' + a) (k : ℕ) :
    A^(k+1) ≤ A'^(k+1) + a*A^k := by
  have h' : A' ≤ A := h ▸ le_self_add
  induction k with
  | zero => simp [h]
  | succ k ih =>
    rw [pow_succ, show A^(k+1)*A = A^(k+1)*A' + a*A^(k+1) by rw [mul_comm a, ← mul_add, h]]
    apply add_le _ le_add_self
    refine (mul_le_mul_left ih _).trans ?_
    rw [add_mul, ← pow_succ, mul_assoc, pow_succ A]
    exact add_le_add le_rfl (mul_le_mul_right (mul_le_mul_right h' _) _)

private theorem step {A A' B B' C a b : S}
    (hA : A = A' + a) (hB : B = B' + b) (hab : a*b ≤ C)
    (ihA : A'^(n+1+1)*B ≤ A'^(n+1)*(C+a*B))
    (ihB : A^(n+1)*B' ≤ A^n*(C+b*A)) :
    A^(n+1+1)*B ≤ A^(n+1)*C := by
  have ha : a ≤ A := hA ▸ le_add_self
  have h' : A' ≤ A := hA ▸ le_self_add
  have H : A^(n+1)*(a*B) ≤ A^(n+1)*C := by
    rw [hB, mul_add, mul_add]
    apply add_le _ (mul_le_mul_right hab _)
    rw [mul_left_comm]
    refine (mul_le_mul_right ihB a).trans ?_
    rw [mul_left_comm, pow_succ, mul_assoc]
    apply mul_le_mul_right
    rw [mul_add, ← mul_assoc _ b, mul_comm (a*b)]
    exact add_le (mul_le_mul_left ha _) (mul_le_mul_right hab _)
  refine (mul_le_mul_left (expand hA (n+1)) B).trans ?_
  rw [add_mul, mul_comm a, mul_assoc]
  apply add_le _ H
  refine ihA.trans ((mul_le_mul_left (pow_le_pow_left' h' (n+1)) _).trans ?_)
  rw [mul_add]
  exact add_le le_rfl H
end

private theorem extract (x : Fin m → R) (y : Fin n → R) :
    cont x ^ (n+1) * cont y ≤ cont x ^ n * cont (conv0 x y) := by
  induction m generalizing n with
  | zero =>
    rw [cont_zero x, pow_succ, mul_zero, zero_mul]
    exact bot_le
  | succ m ih =>
    induction n with
    | zero =>
      rw [cont_zero y, mul_zero]
      exact bot_le
    | succ n ih' =>
      apply step (cont_succ x) (cont_succ y) (first_term x y)
      · exact (ih _ _).trans (mul_le_mul_right (tail x y) _)
      · refine (ih' _).trans (mul_le_mul_right ?_ _)
        rw [conv0_comm, conv0_comm x y]
        exact tail y x

section
variable {S : Type*} [IdemCommSemiring S]

private theorem extract_all {A B C c D : S} {i j d : ℕ}
    (h : A^(n+1)*B ≤ A^n*C)
    (hA : A ≤ D) (hB : B ≤ D) (hC : c*C ≤ D)
    (h1 : 1 ≤ D) (hm : D*D ≤ D)
    (hd : d ≤ min (i-n) j) :
    c^d*(A^i*B^j) ≤ D := by
  induction d generalizing i j with
  | zero =>
    have hp (x : S) (hx : x ≤ D) (l : ℕ) : x^l ≤ D := by
      induction l with
      | zero => simpa only [pow_zero]
      | succ _ ih => rw [pow_succ]; exact (mul_le_mul' ih hx).trans hm
    rw [pow_zero, one_mul]
    exact (mul_le_mul' (hp _ hA i) (hp _ hB j)).trans hm
  | succ d ih =>
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (show n+1 ≤ i by omega)
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ j by omega)
    have hh := ih (i := n+u) (j := v) (by omega)
    rw [pow_add A] at hh
    rw [pow_succ c, pow_add A, pow_add B, pow_one, mul_mul_mul_comm _ (A^u)]
    refine (mul_le_mul_right (mul_le_mul_left h _) _).trans ?_
    refine le_of_eq_of_le ?_ ((mul_le_mul' hh hC).trans hm)
    ac_rfl

end

private theorem monomial (x : Fin n → R) (k : Fin n → ℕ) (t : Finset (Fin n)) :
    ∏ i ∈ t, (x i)^k i ∈ cont x ^ (∑ i ∈ t, k i) := by
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, pow_zero]
    exact Submodule.one_le.mp le_rfl
  | @insert i t h ih =>
    rw [Finset.prod_insert h, Finset.sum_insert h, pow_add]
    exact mul_mem_mul (pow_mem_pow _ (elt _ _) _) ih

theorem synthesize (D : Subring R) (x : Bool × Fin n → R)
    (hx : ∀ i, x i ∈ D) (r : R) (hc : ∀ i : Fin (2*n-1), r * coeff x i ∈ D)
    (k : Bool × Fin n → ℕ) {d : ℕ}
    (hd : d ≤ min ((∑ i, k (false,i))-n) (∑ i, k (true,i))) :
    r^d * ∏ i, (x i)^k i ∈ D := by
  let f (b : Bool) (i : Fin n) := x (b, i)
  let D' := AddSubgroup.toIntSubmodule D.toAddSubgroup
  have hA (b) : cont (f b) ≤ D' := cont_le fun i => hx (b, i)
  have hC : (ℤ ∙ r) * cont (coeff x) ≤ D' := by
    rw [cont, span_mul_span, span_le]
    rintro t ⟨s, hs, _, ⟨i,rfl⟩, rfl⟩
    have hs' : s = r := hs
    subst s
    change r * coeff x i ∈ D
    rcases lt_or_ge i (2*n-1) with hi | hi
    · exact hc ⟨i,hi⟩
    · rw [coeff_of_ge _ hi, mul_zero]
      exact D.zero_mem
  rw [Fintype.prod_prod_type, Fintype.prod_bool, mul_comm (∏ i, _)]
  apply extract_all (extract (f false) (f true)) (hA _) (hA _) hC
      (Submodule.one_le.mpr D.one_mem)
      (Submodule.mul_le.mpr fun _ ha _ hb => D.mul_mem ha hb) hd
  exact mul_mem_mul (pow_mem_pow _ (mem_span_singleton_self _) _)
    (mul_mem_mul (monomial _ _ _) (monomial _ _ _))

end
end OAI.NumberTheory.Beal.Segre

end

/- OAI/NumberTheory/Beal/Segre/Labels.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Segre
open Filter Polynomial

abbrev Modp (p : Nat.Primes) (R : Type) [CommRing R] :=
  R ⧸ Ideal.span {(p.val : R)}

abbrev modp (p : Nat.Primes) {R : Type} [CommRing R] : R →+* Modp p R :=
  Ideal.Quotient.mk _

lemma modp_eq_zero {p : Nat.Primes} {R : Type} [CommRing R] {x : R} :
    modp p x = 0 ↔ (p.val : R) ∣ x :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

private lemma map_int_eval {A R : Type} [CommRing A] [CommRing R]
    (f : A →+* R) (x : A) (g : ℤ[X]) :
    f (aeval x g) = aeval (f x) g :=
  (aeval_algHom_apply f.toIntAlgHom x g).symm

private lemma exists_model (p : Nat.Primes) (F : Type) [Field F] [Finite F] [CharP F p.val] :
    ∃ (g : ℤ[X]) (s : F → ℤ[X]), g.Monic ∧ 0 < g.natDegree ∧
      ∀ (R : Type) [CommRing R] (x : R), (p.val : R) = 0 → aeval x g = 0 →
        ∃ φ : F →+* R, ∀ y, aeval x (s y) = φ y := by
  have : Fact p.val.Prime := ⟨p.prop⟩
  let := (ZMod.castHom (dvd_refl p.val) F).toAlgebra
  let pb := Field.powerBasisOfFiniteOfSeparable (ZMod p.val) F
  have hmono := minpoly.monic pb.isIntegral_gen
  have hsurj : Function.Surjective (algebraMap ℤ (ZMod p.val)) := ZMod.intCast_surjective
  obtain ⟨g,hg,hd,hm⟩ := lifts_and_natDegree_eq_and_monic
    ((lifts_iff_coeff_lifts _).mpr (fun _ => hsurj _)) hmono
  have hrep (y : F) : ∃ f : ℤ[X], aeval pb.gen (f.map (algebraMap ℤ (ZMod p.val))) = y := by
    obtain ⟨r,-,hr⟩ := pb.exists_eq_aeval y
    obtain ⟨f,rfl⟩ := map_surjective _ hsurj r
    exact ⟨f,hr.symm⟩
  choose s hs using hrep
  refine ⟨g,s,hm,hd.symm ▸ minpoly.natDegree_pos pb.isIntegral_gen,?_⟩
  intro R _ x hp hx
  let := (ZMod.castHom (ringChar.dvd hp) R).toAlgebra
  have he : aeval x (minpoly (ZMod p.val) pb.gen) = 0 := by
    rw [← hg, aeval_map_algebraMap, hx]
  refine ⟨(pb.lift _ he).toRingHom, fun y => ?_⟩
  have e := pb.lift_aeval _ he ((s y).map (algebraMap ℤ (ZMod p.val)))
  rw [hs, aeval_map_algebraMap] at e
  exact e.symm

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes} (L : LocalModel B p)
variable (F : Type) [Field F] [Finite F]

private lemma small (z : L.O) (hz : modp p z = 0) : L.av z < 1 := by
  obtain ⟨z',rfl⟩ := modp_eq_zero.mp hz
  rw [Subring.coe_mul, Subring.coe_natCast, map_mul]
  exact (mul_le_of_le_one_right (L.av.nonneg _) (L.av_le_one z'.prop)).trans_lt L.av_p_lt

private lemma large (z z' : L.O) (hz : modp p z * modp p z' = 1) :
    L.av z = 1 := by
  have h := small L (z*z'-1) (by rw [map_sub, map_mul, map_one, hz, sub_self])
  change L.av ((z : B) * z' - 1) < 1 at h
  have he : L.av z * L.av z' = 1 := by
    simpa using L.ultra.add_eq_right_of_lt (AbsoluteValue.map_neg _) (h.trans_eq (map_one L.av).symm)
  refine le_antisymm (L.av_le_one z.prop) ?_
  exact he.ge.trans (mul_le_of_le_one_right (L.av.nonneg _) (L.av_le_one z'.prop))

omit [CharZero B] in
private lemma root {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    (e : K →+* B) (g : ℤ[X]) (hd : 0 < g.natDegree) :
    ∃ x : B, aeval x g = 0 := by
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_aeval_eq_zero K g
    (natDegree_pos_iff_degree_pos.mp hd).ne'
  exact ⟨e y, by rw [← map_int_eval, hy, map_zero]⟩

lemma labels [CharP F p.val] :
    ∃ l : F → B,
      ((∀ x, l x ∈ L.O) ∧
       (∀ x, L.av (l x ^ Nat.card F - l x) < 1) ∧
       (∀ x y, x ≠ y → L.av (l x - l y) = 1)) ∧
      ∀ᶠ i in LocalModel.U B,
        ∃ φ : F →+* Modp p (L.R i), ∀ x, modp p (L.red i (l x)) = φ x := by
  obtain ⟨g,s,hm,hd,rep⟩ := exists_model p F
  obtain ⟨x,hx⟩ := root (Classical.choice L.hasQbar) g hd
  have hxO : x ∈ L.O := L.mem_O_of_isIntegral ⟨g,hm,hx⟩
  let l (y) := aeval x (s y)
  have special (A : Subring B) (hxA : x ∈ A) (R : Type) [CommRing R] (f : A →+* R) :
      ∃ (r : F → A) (φ : F →+* Modp p R),
        (∀ y, l y = (r y : B)) ∧ ∀ y, modp p (f (r y)) = φ y := by
    let a : A := ⟨x,hxA⟩
    have hg : aeval a g = 0 := Subtype.ext ((map_int_eval A.subtype a g).trans hx)
    have hp : (p.val : Modp p R) = 0 :=
      (map_natCast (modp (R := R) p) _).symm.trans (modp_eq_zero.mpr dvd_rfl)
    let t := (modp p).comp f
    obtain ⟨φ,hφ⟩ := rep _ (t a) hp
      ((map_int_eval t a g).symm.trans (by rw [hg, map_zero]))
    exact ⟨fun y => aeval a (s y), φ, fun y => (map_int_eval A.subtype a _).symm,
      fun y => (map_int_eval t a _).trans (hφ y)⟩
  refine ⟨l,?_,?_⟩
  · obtain ⟨r,φ,hr,hφ⟩ := special L.O hxO _ (.id _)
    change ∀ y, modp p (r y) = φ y at hφ
    simp only [hr]
    refine ⟨fun y => (r y).prop, fun y => ?_, fun y z hyz => ?_⟩
    · let := Fintype.ofFinite F
      refine small L (r y ^ Nat.card F - r y) ?_
      rw [map_sub, map_pow, hφ, ← map_pow, Nat.card_eq_fintype_card,
        FiniteField.pow_card, sub_self]
    · refine large L (r y - r z) (r (y-z)⁻¹) ?_
      rw [map_sub, hφ, hφ, hφ, ← map_sub, ← map_mul, mul_inv_cancel₀ (sub_ne_zero.mpr hyz), map_one]
  · filter_upwards [L.eventually_mem_S hxO] with i hi
    obtain ⟨r,φ,hr,hφ⟩ := special _ hi _ (L.π i)
    exact ⟨φ, by simpa only [hr, LocalModel.red_coe] using hφ⟩

end OAI.NumberTheory.Beal.Segre

end
end
end

/- OAI/NumberTheory/Beal/Segre/Mesh.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Segre

open Cone Profile MeasureTheory Set

structure Mesh where
  J : Type
  [fin : Fintype J]
  [ne : Nonempty J]
  h : J → ℝ
  s : J → ℝ
  e : J → ℝ
  inj : Function.Injective h
  hpos : ∀ j, 0 < h j
  spos : ∀ j, 0 < s j
  enonneg : ∀ j, 0 ≤ e j
  ele : ∀ j, e j ≤ s j

instance instNumberTheoryBealSegreMeshMeshfin : OAI.fieldType (@Mesh.fin) := @Mesh.fin
instance instNumberTheoryBealSegreMeshMeshne : OAI.fieldType (@Mesh.ne) := @Mesh.ne

namespace Mesh
variable (M : Mesh)

def so (j : M.J) : ℝ := 2 * M.s j - M.e j

lemma sopos (j : M.J) : 0 < M.so j := by
  unfold so; linarith [M.spos j, M.ele j]

def G : ℝ → ℝ := roof M.h M.s
def F : ℝ → ℝ := roof M.h M.so

def G2 (r : ℝ) : ℝ := 2 * M.G r
def residual (w : ℝ → ℝ) (r : ℝ) : ℝ := max 0 (2 * M.F r - w r)

lemma radial_G : Radial 0 M.G := radial_roof M.h M.s M.spos
lemma radial_F : Radial 0 M.F := radial_roof M.h M.so M.sopos
lemma radial_G2 : Radial 0 M.G2 := by
  unfold G2
  simpa using M.radial_G.const_mul (show (0:ℝ) ≤ 2 by norm_num)

lemma continuousAt_G2 {r : ℝ} (hr : 0 < r) : ContinuousAt M.G2 r :=
  continuousAt_const.mul (continuousAt_roof _ _ hr)

lemma radial_residual {w : ℝ → ℝ} (hw : Radial 0 w) : Radial 0 (M.residual w) := by
  have h : Radial 0 (fun r => 2 * M.F r) := by
    simpa using M.radial_F.const_mul (show (0:ℝ) ≤ 2 by norm_num)
  exact h.of_le (measurable_const.max (h.measurable.sub hw.measurable))
    (fun _ _ => le_max_left ..)
    (fun _ hr => max_le (h.le hr) (sub_le_self _ (hw.le hr)))

lemma residual_mid (w : ℝ → ℝ) (r : ℝ) :
    M.F r ≤ (1 - 1/2)*w r + (1/2)*M.residual w r := by
  linarith [show 2*M.F r - w r ≤ M.residual w r from le_max_right ..]

def exposure (j : M.J) : ℝ := ∫ r, load M.h M.s j r ∂logHaar

lemma exposure_nonneg (j : M.J) : 0 ≤ M.exposure j :=
  integral_nonneg_of_ae (logHaar_ae_pos.mono fun _ hr => load_nonneg _ _ _ hr)

def gain : ℝ := ∑ j, M.e j * M.exposure j

def gap (j : M.J) (r : ℝ) : ℝ := r*M.G r - (r*M.h j - M.s j)

lemma gap_nonneg (j : M.J) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ M.gap j r := by
  unfold gap G
  rcases hr.eq_or_lt with rfl | hr
  · simpa using (M.spos j).le
  · rw [sub_nonneg, ← div_le_iff₀' hr, sub_div, mul_div_cancel_left₀ _ hr.ne']
    exact line_le_roof ..

def Fits (g : Angle) (D : Band) (t : ℝ) : Prop :=
  ∀ x ∈ g.left, ∀ y ∈ g.right, ∀ z r₁ r₂ r : ℝ,
    0 ≤ r₁ → 0 ≤ r₂ → 0 < r → r₁ + r₂ = r → r₁*x + r₂*y = r*z →
    ∀ j, M.gap j r₁ + M.gap j r₂ < M.e j →
      z ∈ Ioo g.wide.lo g.wide.hi ∧ r ∈ D ∧ 2 * M.e j ≤ r * t

variable {M} {g : Angle} {D : Band} {t : ℝ}

lemma Fits.energy (h : M.Fits g D t) (K : Sector)
    {w : ℝ → ℝ} (hw : Radial 0 w)
    (ok : ∀ z ∈ K, z ∈ Ioo g.wide.lo g.wide.hi → ∀ r ∈ D, t ≤ w r) :
    EnergyLe g.left g.right K M.G2 M.G2 (M.residual w) := by
  intro x hx y hy z hz r₁ r₂ r h₁ h₂ hr hadd hs
  unfold residual G2
  rw [mul_max_of_nonneg _ _ hr.le, mul_zero, max_le_iff]
  have hn : 0 ≤ r₁ * (2 * M.G r₁) + r₂ * (2 * M.G r₂) :=
    (add_nonneg) (mul_nonneg h₁ (mul_nonneg zero_le_two (roof_nonneg ..)))
      (mul_nonneg h₂ (mul_nonneg zero_le_two (roof_nonneg ..)))
  refine ⟨hn, ?_⟩
  unfold F
  have hw0 : 0 ≤ r * w r := mul_nonneg hr.le (hw.le hr)
  rcases roof_choice M.h M.so r with he | ⟨j,he⟩
  · rw [he]
    linarith only [hw0,hn]
  have hh : 2 * M.e j ≤ 2 * (M.gap j r₁ + M.gap j r₂) + r * w r := by
    rcases lt_or_ge (M.gap j r₁ + M.gap j r₂) (M.e j) with ha | ha
    · obtain ⟨hz',hr',he'⟩ := h x hx y hy z _ _ _ h₁ h₂ hr hadd hs j ha
      exact he'.trans ((mul_le_mul_of_nonneg_left (ok z hz hz' r hr') hr.le).trans
        (le_add_of_nonneg_left (mul_nonneg zero_le_two
          (add_nonneg (M.gap_nonneg j h₁) (M.gap_nonneg j h₂)))))
    · exact (mul_le_mul_of_nonneg_left ha zero_le_two).trans (le_add_of_nonneg_right hw0)
  rw [he, mul_sub, mul_left_comm, mul_sub, mul_div_cancel₀ _ hr.ne', so]
  unfold gap at hh
  subst r
  linear_combination hh

lemma gain_ge (M : Mesh) (A : Band) (c : ℝ)
    (h : ∀ r ∈ A, ∃ j, M.G r = M.h j - M.s j / r ∧ c * r ≤ M.e j) :
    A.len * c ≤ M.gain := by
  classical
  let p (j : M.J) (r : ℝ) := M.e j * load M.h M.s j r
  have hp (j) : Integrable (p j) logHaar :=
    (Segre.exposure _ _ M.inj j (M.hpos j) (M.spos j)).1.const_mul _
  have hn (j) {r : ℝ} (hr : 0 < r) : 0 ≤ p j r :=
    mul_nonneg (M.enonneg j) (load_nonneg _ _ _ hr)
  calc
    _ = ∫ r, (A : Set ℝ).indicator (fun _ => c) r ∂logHaar := by
        rw [integral_indicator A.measurableSet, setIntegral_const, A.logHaar_real, smul_eq_mul]
    _ ≤ ∫ r, ∑ j, p j r ∂logHaar := by
        apply integral_mono_ae
        · exact (integrable_indicator_iff A.measurableSet).mpr
            (integrableOn_const A.logHaar_lt_top.ne)
        · exact integrable_finsetSum _ fun j _ => hp j
        · filter_upwards [logHaar_ae_pos] with r hr
          by_cases hr' : r ∈ (A : Set ℝ)
          · obtain ⟨j,hj,hc⟩ := h r hr'
            unfold G at hj
            refine le_trans ?_ (Finset.single_le_sum (fun i _ => hn i hr) (Finset.mem_univ j))
            unfold p
            rw [indicator_of_mem hr', load, ite_eq_left hj, ← div_eq_mul_inv]
            exact (le_div_iff₀ hr).mpr hc
          · rw [indicator_of_notMem hr']
            exact Finset.sum_nonneg fun i _ => hn i hr
    _ = _ := by
        rw [integral_finsetSum _ (fun j _ => hp j)]
        simp only [p, integral_const_mul, gain, exposure]

end Mesh
end OAI.NumberTheory.Beal.Segre

end
end
end

/- OAI/NumberTheory/Beal/Segre/Period.lean -/
section
noncomputable section

namespace OAI.NumberTheory.Beal.Segre
open Profile Real

variable (g : Angle) {q k t : ℝ}

private lemma length_loss (hq : 2 ≤ q) :
    log ((1+g.η)/(1-g.η)) ≤ 6*g.η * log q := by
  have lq : 1/2 ≤ log q := calc
    _ = 1 - (2:ℝ)⁻¹ := by norm_num
    _ ≤ log 2 := one_sub_inv_le_log_of_pos (by norm_num)
    _ ≤ _ := log_le_log (by norm_num) hq
  have hp := g.pos
  have hm : 0 < 1 - g.η := by linarith [g.small]
  calc
    _ ≤ (1+g.η)/(1-g.η) - 1 := log_le_sub_one_of_pos (div_pos (by positivity) hm)
    _ ≤ 6*g.η * (1/2) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hm]
      nlinarith [g.small]
    _ ≤ _ := mul_le_mul_of_nonneg_left lq (by positivity)

lemma periods (hq : 2 ≤ q) (hk : 0 < k) (ht : 0 ≤ t) :
    ∃ D E : Band,
      Covers q E ∧ E.len = log q ∧
      (1 - 6*g.η) * log q ≤ D.len ∧
      (∀ r, 0 < r → r * (D.up 0 t r - 0) ≤ k) ∧
      ∀ b : Bool, EnergyLe (g.side b) (g.side (!b)) g.wide
        (E.up 0 (3*t)) (fun _ => 0) (D.up 0 t) := by
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  let c := (1-g.η)/2
  let d := (1+g.η)/2
  have hc3 : 1/3 ≤ c := by unfold c; linarith [g.small]
  have hc : 0 < c := by linarith
  have hd : 0 < d := by unfold d; linarith [g.pos]
  have hcd : d < c*q := calc
    _ < c*2 := by unfold c d; linarith [g.small]
    _ ≤ _ := mul_le_mul_of_nonneg_left hq hc.le
  let a := k/(t+1)
  have ha : 0 < a := div_pos hk (by linarith)
  let E : Band :=
    ⟨d*a/q, d*a, by positivity, div_lt_self (mul_pos hd ha) hq1⟩
  let D : Band :=
    ⟨E.lo/c, a, div_pos E.pos hc, (div_lt_iff₀ hc).mpr <|
      (div_lt_iff₀ hq0).mpr (by linear_combination mul_lt_mul_of_pos_right hcd ha)⟩
  refine ⟨D,E,E.covers hq1 (mul_div_cancel₀ _ hq0.ne').le,?_,?_,?_,?_⟩
  · exact congrArg log (show d*a/(d*a/q) = q by field_simp)
  · have hratio : D.hi/D.lo = q/(d/c) := by
      change a/(d*a/q/c) = _
      field_simp
    rw [Band.len, hratio, log_div hq0.ne' (div_pos hd hc).ne']
    unfold d c
    rw [div_div_div_cancel_right₀ (show (2:ℝ) ≠ 0 by norm_num)]
    linarith only [length_loss g hq]
  · intro r hr
    rw [sub_zero]
    by_cases h : r ∈ D
    · rw [D.up_of_mem _ _ h, max_eq_right ht]
      have := (lt_div_iff₀ (by positivity : 0 < t+1)).mp h.2
      linarith only [this, hr]
    · simpa [D.up_of_notMem _ _ h] using hk.le
  · intro b x hx y hy z hz r₁ r₂ r h₁ _ hr hadd hs
    rw [mul_zero, add_zero]
    by_cases h : r ∈ D
    · have hrad : r₁ ∈ Set.Icc (c*r) (d*r) := by
        cases b
        · exact (g.radii_wide hx hy hz hr.le hadd hs).1
        · exact (g.radii_wide hy hx hz hr.le
            ((add_comm r₂ r₁).trans hadd) ((add_comm ..).trans hs)).2
      have he : r₁ ∈ E :=
        ⟨((div_le_iff₀' hc).mp h.1).trans hrad.1,
         hrad.2.trans_lt (mul_lt_mul_of_pos_left h.2 hd)⟩
      rw [D.up_of_mem _ _ h, E.up_of_mem _ _ he, max_eq_right ht,
        max_eq_right (by positivity), ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ ht
      linarith only [hrad.1, mul_le_mul_of_nonneg_right hc3 hr.le]
    · rw [D.up_of_notMem _ _ h, mul_zero]
      rcases h₁.eq_or_lt with e | h₁
      · rw [← e, zero_mul]
      · exact mul_nonneg h₁.le ((E.window_up ..).toRadial.le h₁)

end OAI.NumberTheory.Beal.Segre

end
end

/- OAI/NumberTheory/Beal/Segre/Grid.lean -/
section
noncomputable section
namespace OAI.NumberTheory.Beal.Segre
open Real Set Filter
open scoped Topology

namespace Mesh

private structure Small (g : Angle) (D : Band) (d : ℝ) : Prop where
  pos : 0 < d
  dlo : 8*d < D.lo
  width : D.lo/2 + 4*d < D.hi/2 - 4*d
  low : 12*d < D.lo * (g.left.lo + g.right.lo - 2*g.wide.lo)
  high : 12*d < D.lo * (2*g.wide.hi - (g.left.hi + g.right.hi))

variable {g : Angle} {D : Band} {d t : ℝ}

private lemma margin_lo (g : Angle) : 0 < g.left.lo + g.right.lo - 2*g.wide.lo := by
  linarith [g.mean_lo]

private lemma margin_hi (g : Angle) : 0 < 2*g.wide.hi - (g.left.hi + g.right.hi) := by
  linarith [g.mean_hi]

private lemma eventually_small (g : Angle) (D : Band) : ∀ᶠ d in 𝓝[>] 0, Small g D d := by
  have H (m a : ℝ) (ha : 0 < a) : ∀ᶠ d in 𝓝[>] 0, m*d < a :=
    (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.const_mul m)).eventually
      (gt_mem_nhds (by simpa using ha))
  filter_upwards [self_mem_nhdsWithin,
    H 8 _ D.pos, H 16 _ (sub_pos.mpr D.lt),
    H 12 _ (mul_pos D.pos (margin_lo g)),
    H 12 _ (mul_pos D.pos (margin_hi g))] with d h1 h2 h3 h4 h5
  exact ⟨h1,h2,by linarith only [h3],h4,h5⟩

private lemma angle_ok (hd : Small g D d) {x y z r₁ r₂ r : ℝ}
    (hx : x ∈ g.left) (hy : y ∈ g.right) (hr : D.lo ≤ r)
    (he : r₁+r₂=r) (hz : r₁*x+r₂*y=r*z)
    (h : |r₁-r₂| ≤ 6*d) :
    z ∈ Ioo g.wide.lo g.wide.hi := by
  have hr' := D.pos.trans_le hr
  have hxy : |x-y| ≤ 2 := by
    obtain ⟨hx₁,hx₂⟩ := g.left_le hx
    obtain ⟨hy₁,hy₂⟩ := g.right_le hy
    rw [abs_le]
    constructor <;> linarith [g.all_lo, g.all_hi]
  have herr : |r * (2*z-(x+y))| ≤ 12*d := by
    have hId : r * (2*z-(x+y)) = (r₁-r₂)*(x-y) := by
      linear_combination (x+y)*he - 2*hz
    rw [hId, abs_mul, show 12*d = 6*d*2 by ring]
    exact mul_le_mul h hxy (abs_nonneg _) (le_trans (abs_nonneg _) h)
  rw [abs_mul, abs_of_pos hr'] at herr
  constructor
  · have h1 := herr.trans_lt hd.low
    have h2 := h1.trans_le (mul_le_mul_of_nonneg_right hr (margin_lo g).le)
    have h3 := (abs_lt.mp (lt_of_mul_lt_mul_left h2 hr'.le)).1
    linarith only [hx.1, hy.1, h3]
  · have h1 := herr.trans_lt hd.high
    have h2 := h1.trans_le (mul_le_mul_of_nonneg_right hr (margin_hi g).le)
    have h3 := (abs_lt.mp (lt_of_mul_lt_mul_left h2 hr'.le)).2
    linarith only [hx.2, hy.2, h3]

private structure Grid (g : Angle) (D : Band) (d t : ℝ) where
  small : Small g D d
  ht : 0 ≤ t
  C : ℝ
  pos : 0 < C
  large : t * D.hi ≤ C * d^2
  net : Finset ℝ
  subset : (net : Set ℝ) ⊆ Icc (D.lo/2) (D.hi/2)
  dense : ∀ r ∈ Icc (D.lo/2) (D.hi/2), ∃ j : net, |r-j.val| ≤ d

private lemma exists_grid (hd : Small g D d) (ht : 0 ≤ t) :
    Nonempty (Grid g D d t) := by
  obtain ⟨C,hC⟩ := exists_gt (max 0 (t*D.hi / d^2))
  obtain ⟨N,hN,hf,h⟩ :=
    (isCompact_Icc (a := D.lo/2) (b := D.hi/2)).finite_cover_balls hd.pos
  obtain ⟨hp,hC⟩ := max_lt_iff.mp hC
  refine ⟨hd,ht,C,hp,(div_le_iff₀ (sq_pos_of_pos hd.pos)).mp hC.le,hf.toFinset,
    by simpa using hN, ?_⟩
  intro r hr
  obtain ⟨w,hw,hwr⟩ := mem_iUnion₂.mp (h hr)
  rw [Metric.mem_ball, Real.dist_eq] at hwr
  exact ⟨⟨w,hf.mem_toFinset.mpr hw⟩,hwr.le⟩

namespace Grid
variable (G : Grid g D d t)

private abbrev paid (j : G.net) : Prop :=
  D.lo/2 ≤ j.val - 3*d ∧ j.val + 3*d ≤ D.hi/2

private lemma positive (j : G.net) : 0 < j.val :=
  (half_pos D.pos).trans_le (G.subset j.prop).1

private def bonus (j : G.net) : ℝ :=
  if G.paid j then t * (j.val - 3*d) else 0

private lemma bonus_le (j : G.net) : G.bonus j ≤ t * D.hi := by
  unfold bonus
  split
  next h => exact mul_le_mul_of_nonneg_left (by linarith [h.2, G.small.pos, D.hi_pos]) G.ht
  exact mul_nonneg G.ht D.hi_pos.le

private abbrev mesh : Mesh where
  J := G.net
  ne := by
    obtain ⟨j,_⟩ := G.dense _ (left_mem_Icc.mpr (by linarith [D.lt]))
    exact ⟨j⟩
  h j := 2 * G.C * j.val
  s j := G.C * j.val^2
  e := G.bonus
  inj := fun _ _ he => Subtype.ext (mul_left_cancel₀ (mul_pos two_pos G.pos).ne' he)
  hpos j := mul_pos (mul_pos two_pos G.pos) (G.positive j)
  spos j := mul_pos G.pos (sq_pos_of_pos (G.positive j))
  enonneg j := by
    unfold bonus
    split
    next h => exact mul_nonneg G.ht ((half_pos D.pos).le.trans h.1)
    exact le_rfl
  ele j := by
    refine (G.bonus_le j).trans (G.large.trans (mul_le_mul_of_nonneg_left ?_ G.pos.le))
    exact pow_le_pow_left₀ G.small.pos.le
      ((show d ≤ D.lo/2 by linarith [G.small.dlo, G.small.pos]).trans (G.subset j.prop).1) _

private lemma challenge (j k : G.net) {r : ℝ} (hr : 0 ≤ r) :
    G.C * ((r-j.val)^2 - (r-k.val)^2) ≤ G.mesh.gap j r := by
  have h : 0 ≤ r * G.mesh.G r - (r * (2*G.C*k.val) - G.C * k.val^2) :=
    G.mesh.gap_nonneg k hr
  change _ ≤ r * G.mesh.G r - (r * (2*G.C*j.val) - G.C * j.val^2)
  linear_combination h

private lemma closer (j : G.net) (hp : G.paid j) {r : ℝ} (h : 3*d ≤ |r - j.val|) :
    ∃ k : G.net, |r - k.val| + d ≤ |r - j.val| := by
  obtain ⟨hp₁,hp₂⟩ := hp
  have := G.small.pos
  rcases le_abs.mp h with h' | h'
  · obtain ⟨k,hk⟩ := G.dense (j.val + 2*d) ⟨by linarith, by linarith⟩
    obtain ⟨h1,h2⟩ := abs_le.mp hk
    refine ⟨k, le_trans ?_ (le_abs_self _)⟩
    rw [abs_of_nonneg (by linarith)]
    linarith
  · obtain ⟨k,hk⟩ := G.dense (j.val - 2*d) ⟨by linarith, by linarith⟩
    obtain ⟨h1,h2⟩ := abs_le.mp hk
    refine ⟨k, le_trans ?_ (neg_le_abs _)⟩
    rw [abs_of_nonpos (by linarith)]
    linarith

private lemma close (j : G.net) {r : ℝ} (hr : 0 ≤ r)
    (hp : G.paid j) (hg : G.mesh.gap j r < G.bonus j) :
    |r-j.val| < 3*d := by
  by_contra! h
  obtain ⟨k,hk⟩ := G.closer j hp h
  apply hg.not_ge
  refine (G.bonus_le j).trans (G.large.trans (le_trans ?_ (G.challenge j k hr)))
  apply mul_le_mul_of_nonneg_left _ G.pos.le
  have hh := pow_le_pow_left₀ (add_nonneg (abs_nonneg _) G.small.pos.le) hk 2
  rw [add_sq, sq_abs, sq_abs] at hh
  linarith only [hh, mul_nonneg (abs_nonneg (r-k.val)) G.small.pos.le]

private lemma fits : G.mesh.Fits g D t := by
  intro x hx y hy z r₁ r₂ r h₁ h₂ _ he hz j hb
  change _ < G.bonus j at hb
  have h₁' := G.mesh.gap_nonneg j h₁
  have h₂' := G.mesh.gap_nonneg j h₂
  have hp : G.paid j := by
    by_contra hp
    rw [bonus, ite_eq_right hp] at hb
    exact hb.not_ge (add_nonneg h₁' h₂')
  obtain ⟨lo₁,hi₁⟩ := abs_lt.mp
    (G.close j h₁ hp ((le_add_of_nonneg_right h₂').trans_lt hb))
  obtain ⟨lo₂,hi₂⟩ := abs_lt.mp
    (G.close j h₂ hp ((le_add_of_nonneg_left h₁').trans_lt hb))
  have hr : r ∈ D :=
    ⟨by linarith only [lo₁,lo₂,he,hp.1], by linarith only [hi₁,hi₂,he,hp.2]⟩
  refine ⟨angle_ok G.small hx hy hr.1 he hz ?_, hr, ?_⟩
  · exact abs_le.mpr ⟨by linarith only [lo₁,hi₂], by linarith only [lo₂,hi₁]⟩
  · change 2 * G.bonus j ≤ r*t
    rw [bonus, ite_eq_left hp, mul_left_comm, mul_comm r]
    exact mul_le_mul_of_nonneg_left (by linarith only [lo₁,lo₂,he]) G.ht

private lemma active {r : ℝ} (hr : r ∈ Icc (D.lo/2) (D.hi/2)) :
    ∃ j : G.net, G.mesh.G r = G.mesh.h j - G.mesh.s j/r ∧ |r-j.val| ≤ d := by
  have hrd : d < r := by linarith [hr.1, G.small.dlo, G.small.pos]
  have hr' := G.small.pos.trans hrd
  obtain ⟨k,hk⟩ := G.dense r hr
  let : Nonempty G.mesh.J := G.mesh.ne
  rcases roof_choice G.mesh.h G.mesh.s r with hz | ⟨j,hj⟩
  · have h := line_le_roof G.mesh.h G.mesh.s k r
    rw [hz, sub_nonpos, le_div_iff₀ hr'] at h
    have hh : k.val < 2*r := by linarith [(abs_le.mp hk).1]
    apply False.elim (not_lt_of_ge h ?_)
    change G.C*k.val^2 < 2*G.C*k.val*r
    have h1 := mul_lt_mul_of_pos_left hh (mul_pos G.pos (G.positive k))
    linear_combination h1
  · refine ⟨j, hj, le_trans ?_ hk⟩
    have hh := G.challenge j k hr'.le
    rw [gap, Mesh.G, hj, mul_sub r, mul_div_cancel₀ _ hr'.ne', sub_self] at hh
    exact sq_le_sq.mp (sub_nonpos.mp (nonpos_of_mul_nonpos_right hh G.pos))

private lemma gain :
    Real.log ((D.hi/2 - 4*d)/(D.lo/2 + 4*d)) * (t * (1 - 8*d/D.lo)) ≤ G.mesh.gain := by
  let A : Band := ⟨_,_, by linarith [D.pos,G.small.pos], G.small.width⟩
  apply G.mesh.gain_ge A
  intro r hr
  obtain ⟨hlo,hhi⟩ : D.lo/2 + 4*d ≤ r ∧ r < D.hi/2 - 4*d := hr
  obtain ⟨j,hj,hclose⟩ := G.active (r:=r)
    ⟨by linarith [G.small.pos], by linarith [G.small.pos]⟩
  obtain ⟨hc,hc'⟩ := abs_le.mp hclose
  have hp : G.paid j := ⟨by linarith, by linarith⟩
  refine ⟨j,hj,?_⟩
  change _ ≤ G.bonus j
  rw [bonus, ite_eq_left hp, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ G.ht
  have h : 4*d ≤ 8*d/D.lo*r := by
    rw [div_mul_eq_mul_div, le_div_iff₀ D.pos]
    have hh := mul_le_mul_of_nonneg_left (show D.lo ≤ 2*r by linarith [G.small.pos]) G.small.pos.le
    linear_combination 4*hh
  rw [sub_mul]
  linarith

end Grid

lemma exists_gain_gt (g : Angle) (D : Band) {t b : ℝ} (ht : 0 ≤ t)
    (hb : b < D.len * t) :
    ∃ M : Mesh, M.Fits g D t ∧ b < M.gain := by
  let f (d : ℝ) := Real.log ((D.hi/2 - 4*d)/(D.lo/2 + 4*d)) * (t * (1 - 8*d/D.lo))
  have hf : ContinuousAt f 0 := by
    have := D.pos
    have := D.hi_pos
    unfold f
    fun_prop (disch := simp; positivity)
  have h0 : f 0 = D.len * t := by simp [f, Band.len, div_div_div_cancel_right₀ (show (2:ℝ) ≠ 0 by norm_num)]
  obtain ⟨d,hd,h⟩ := ((eventually_small g D).and
    (hf.continuousWithinAt.eventually (lt_mem_nhds (hb.trans_eq h0.symm)))).exists
  obtain ⟨G⟩ := exists_grid hd ht
  exact ⟨G.mesh, G.fits, (show b < f d from h).trans_le G.gain⟩

end Mesh
end OAI.NumberTheory.Beal.Segre

end
end

/- OAI/NumberTheory/Beal/Segre/Bonus.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Segre
open OAI.NumberTheory.Transcendence.Arith Cone Degree Real Filter

variable {n : ℕ}

section
variable (L : PriceModel) {X : Type}

private lemma closed_discount {A : Leg L X} (hA : A.Closed)
    (e : ℝ) (z : Bool × Fin n → X → L.K) (hz : ∀ i, z i ∈ A.space)
    (hc : ∀ i : Fin (2*n-1), L.scl (-e) • coeff z i ∈ A.space)
    (k : Bool × Fin n → ℕ) :
    L.scl (-(e * segreCount k)) • ∏ i, z i ^ k i ∈ A.space := by
  apply L.shrink (b := L.scl (-e) ^ segreCount k)
  · rw [L.av_scl, map_pow, L.av_scl, neg_neg, neg_neg, ← exp_nat_mul, mul_comm]
  let r : X → L.K := fun _ => L.scl (-e)
  have p := synthesize hA.subring z hz r hc k (d := segreCount k) le_rfl
  exact p

private lemma scaled_coeff (x : Bool × Fin n → X → L.K) (u : L.K) (j : ℕ) :
    coeff (fun i => u • x i) j = u^2 • coeff x j := by
  unfold coeff
  simp_rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  split
  · rw [smul_mul_smul_comm, sq]
  · rw [smul_zero]

private lemma has_power_term {I : Type} [Fintype I] [Finite X]
    (y : I → X → L.K) (hy : ∀ i x, y i x ∈ L.int)
    {s : ℝ} (hs : 0 ≤ s) (i : I) :
    L.scl s • y i ∈ (∑ j, Leg.power L (L.scl s • y j)).space := by
  apply Leg.le_iff.mp (Finset.single_le_sum (fun _ _ => Leg.nonneg _) (Finset.mem_univ i))
  exact Leg.mem_power (fun x => L.int.mul_mem (L.scl_mem_int.mpr hs) (hy i x))

private lemma bonus_at_line [Finite X] (x : Bool × Fin n → X → L.K)
    (hx : ∀ i z, x i z ∈ L.int) (hc : ∀ i z, coeff x i z ∈ L.int)
    (s so' e : ℝ) (hs : 0 ≤ s) (ho : 0 ≤ so') (he : so' = 2*s-e)
    (k : Bool × Fin n → ℕ) :
    L.scl (-(e * segreCount k)) • ∏ i, (L.scl s • x i) ^ k i ∈
      ((∑ i, Leg.power L (L.scl s • x i)) +
        (∑ j : Fin (2*n-1), Leg.power L (L.scl so' • coeff x j))).space := by
  apply closed_discount L
  · exact (Leg.Closed.sum (fun _ _ => Leg.closed_power ..)).add
      (Leg.Closed.sum (fun _ _ => Leg.closed_power ..))
  · exact fun i => Leg.le_add_left _ _ (has_power_term L x hx hs i)
  · intro j
    apply Leg.le_add_right
    rw [scaled_coeff, smul_smul]
    apply L.shrink _ (has_power_term L (fun j : Fin (2*n-1) => coeff x j) (fun _ => hc _) ho j)
    rw [map_mul, map_pow, L.av_scl, L.av_scl, L.av_scl,
      ← exp_nat_mul, ← exp_add, exp_le_exp, he]
    push_cast
    exact le_of_eq (by ring)

end

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ} (Z : ScaledModel v κ)

def convLift (n : ℕ) (z : Z.ι) (k : ℕ) : (Bool × Fin n → Z.R z) → Z.B :=
  coeff (fun i x => (Z.lab z.1).lift z.2 (x i)) k

lemma convLift_spec (z : Z.ι) (k : ℕ) (x : Bool × Fin n → Z.R z) :
    convLift Z n z k x ∈ (Z.lab z.1).S z.2 ∧
      Z.red z (convLift Z n z k x) = coeff x k := by
  let L := Z.lab z.1
  let y (i) : L.S z.2 := ⟨L.lift z.2 (x i), L.lift_mem _⟩
  have he : convLift Z n z k x = (coeff y k).val := by
    change Pi.evalRingHom _ x (convLift Z n z k) = (L.S z.2).subtype (coeff y k)
    rw [convLift, map_coeff, map_coeff]
    rfl
  rw [he]
  refine ⟨(coeff y k).prop, (L.red_coe _).trans ?_⟩
  rw [map_coeff, show (fun i => L.π z.2 (y i)) = x from funext fun i =>
    (L.red_coe _).symm.trans (L.red_lift (x i))]

namespace Mesh
variable (M : Mesh)

def trialLegs (n : ℕ) : Legs M.J (Bool × Fin n) Z.lab :=
  fun z j =>
    let L := (Z.lab z.1).lab
    plain Z.lab Z.b (fun _ => M.s) z j +
      ∑ k : Fin (2*n-1), Leg.power L (L.scl (M.so j / Z.b z.1) • convLift Z n z k)

lemma bonus (n : ℕ) :
    Bonus Z.u Z.lab Z.b (fun _ => M.s) (M.trialLegs Z n)
      (fun z j k => M.e j / Z.b z * segreCount k) :=
  Eventually.of_forall fun z j k =>
    bonus_at_line (X := Bool × Fin n → Z.R z) (n := n) (Z.lab z.1).lab
      (fun i x => (Z.lab z.1).lift z.2 (x i))
      (fun i x => (Z.lab z.1).lift_av (x i))
      (fun i x => (Z.lab z.1).av_le_one_of_mem (convLift_spec Z z i x).1)
      (M.s j / Z.b z.1) (M.so j / Z.b z.1) (M.e j / Z.b z.1)
      (div_nonneg (M.spos j).le (Z.b_pos _).le)
      (div_nonneg (M.sopos j).le (Z.b_pos _).le)
      (by rw [so, sub_div, mul_div_assoc]) k

end Mesh
end OAI.NumberTheory.Beal.Segre

end
end
end

/- OAI/NumberTheory/Beal/Segre/Laws.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Segre

open ProbeCalculus Cone Real

abbrev env (g : Angle) (n : ℕ) (R : Type) : Env (Bool × Fin n → R) :=
  Env.pi fun i => Env.atom (g.side i.1) R

lemma typed {g : Angle} {n : ℕ} {R Y : Type} (f : (Bool × Fin n → R) → Y) :
    (env g n R).Typed g.all f :=
  fun _ _ he => congrArg f <| funext fun i => he i (g.side_le i.1)

variable {ι : Type} {u : Ultrafilter ι}

def outputs {L : Series u} (g : Angle) (n : ℕ) {R : ι → Type}
    [∀ i, CommRing (R i)] [∀ i, Finite (R i)]
    (P : Probe L g.all R) : Read L (fun i => env g n (R i)) :=
  Finset.univ.sup fun k : Fin (2*n-1) => P.read fun _ x => coeff x k

def taps (L : Series u) (g : Angle) (n : ℕ) (F : Type) [CommRing F] [Finite F] (h : ℝ) :
    Read L (fun _ => env g n F) :=
  outputs g n (Probe.mask g.mid 0 (up h))

def Saturated (L : Series u) : Prop :=
  ∀ (g : Angle) (n : ℕ) (F : Type) [Field F] [Finite F] (h : ℝ), 0 ≤ h →
    Asymptotic.const u (h * g.ω * log (Nat.card F) *
        (2*(n:ℝ) * (1 - 10*g.η) - √(2*(n:ℝ)))) ≤
      (taps L g n F h).cost

end OAI.NumberTheory.Beal.Segre

end
end
end

/- OAI/NumberTheory/Beal/Segre/Read.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Segre

open Cone ProbeCalculus Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable (g : Angle) (n : ℕ) {R : ι → Type}
variable [∀ i, CommRing (R i)] [∀ i, Finite (R i)]

abbrev envs (g : Angle) (n : ℕ) (R : ι → Type) :=
  fun i => env g n (R i)

abbrev Sides (L : Series u) (g : Angle) (R : ι → Type)
    [∀ i, CommRing (R i)] [∀ i, Finite (R i)] :=
  ∀ b, Probe L (g.side b) R

def inputs (A : Sides L g R) : Read L (envs g n R) :=
  Finset.univ.sup fun i : Bool × Fin n => (A i.1).read fun _ x => x i

variable {g n}

abbrev Vector (W : World L) (n : ℕ) (R : ι → Type) :=
  W.Val fun i => Bool × Fin n → R i

abbrev get (W : World L) (x : Vector W n R) (i : Bool × Fin n) : W.Val R :=
  fun z w => x z w i

abbrev prodCoeff (W : World L) (x : Vector W n R) (k : ℕ) : W.Val R :=
  fun z w => coeff (x z w) k

omit [∀ i, CommRing (R i)] [∀ i, Finite (R i)] in
lemma typed_input (i : Bool × Fin n) :
    ∀ᶠ z in u, (env g n (R z)).Typed (g.side i.1) (fun x => x i) :=
  Eventually.of_forall fun _ _ _ h => h i le_rfl

omit [∀ i, Finite (R i)] in
lemma typed_output (k : ℕ) :
    ∀ᶠ z in u, (env g n (R z)).Typed g.all (fun x => coeff x k) :=
  Eventually.of_forall fun _ => typed _

variable {x y : Vector W n R} {P Q : Probe L g.all R}

lemma sees_outputs :
    W.Sees (outputs g n P) x ↔ W.Assigns (envs g n R) x ∧
      ∀ k : Fin (2*n-1), W.Has P (prodCoeff W x k) := by
  rw [outputs, World.sees_finset_sup]
  apply and_congr_right
  intro hx
  simp only [World.sees_read (typed_output _), hx, true_and, Finset.mem_univ, forall_true_left]

lemma sees_inputs {A : Sides L g R} :
    W.Sees (inputs g n A) x ↔ W.Assigns (envs g n R) x ∧
      ∀ i, W.Has (A i.1) (get W x i) := by
  rw [inputs, World.sees_finset_sup]
  apply and_congr_right
  intro hx
  simp only [World.sees_read (typed_input _), hx, true_and, Finset.mem_univ, forall_true_left]

lemma assigns_iff :
    W.Assigns (envs g n R) x ↔
      ∀ i, W.Has (Probe.tap 0 : Probe L (g.side i.1) R) (get W x i) := by
  simp only [World.assigns_pi, World.assigns_atom, World.has_tap]

lemma outputs_sup :
    outputs g n (P ⊔ Q) = outputs g n P ⊔ outputs g n Q := by
  refine Read.ext fun W x hx => ?_
  simp only [World.sees_sup, sees_outputs, hx, true_and, World.has_sup, forall_and]

lemma outputs_le (h : P ≤ Q) : outputs g n P ≤ outputs g n Q := by
  rw [← sup_eq_right, ← outputs_sup, sup_eq_right.mpr h]

lemma outputs_cost_le (P Q : Probe L g.all R) :
    (outputs g n P).cost ≤ (outputs g n Q).cost + (2*n-1) • P.defect Q := by
  have h : (outputs g n P).UB (outputs g n Q)
      (∑ _ : Fin (2*n-1), P.defect Q) :=
    Read.ub_finset_sup (fun k _ => Probe.read_ub (typed_output k) _ _)
  simpa using h.cost

lemma inputs_tap_zero (g : Angle) (n : ℕ) :
    inputs g n (fun _ => Probe.tap 0 : Sides L g R) = ⊥ := by
  refine Read.ext fun W x _ => ?_
  rw [World.sees_bot, sees_inputs, ← assigns_iff, and_self]

lemma inputs_cost (A : Sides L g R) :
    (inputs g n A).cost = ∑ i : Bool × Fin n, (A i.1).defect (Probe.tap 0) := by
  let F (i : Bool × Fin n) : Read L (fun z => Env.atom (g.side i.1) (R z)) :=
    (A i.1).read (fun _ => id)
  have he : inputs g n A = Read.pi F := by
    unfold inputs Read.pi
    refine Finset.sup_congr rfl fun i _ => ?_
    symm
    exact Read.comap_read (B := envs g n R) (f := fun _ x => x i)
      (.of_forall fun _ _ _ _ h => h i) (.of_forall fun _ => Env.typed_atom)
      (g := fun _ => id) (A i.1)
  rw [he, Read.pi_cost]
  exact Finset.sum_congr rfl fun i _ => Probe.cost_read_id (A i.1)

lemma has_coeff_diff
    (h : ∀ i j, W.Has P
      (get W x (false,i) * get W x (true,j) - get W y (false,i) * get W y (true,j))) (k : ℕ) :
    W.Has P (prodCoeff W x k - prodCoeff W y k) := by
  let p (x : Vector W n R) (i j) := get W x (false,i) * get W x (true,j)
  let q (x : Vector W n R) (i j : Fin n) := if i.val+j.val=k then p x i j else 0
  have he (x : Vector W n R) : prodCoeff W x k = ∑ i, ∑ j, q x i j := by
    funext z w
    simp only [prodCoeff, coeff, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      unfold q; split <;> rfl
  rw [he, he, ← Finset.sum_sub_distrib]
  refine World.has_sum fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine World.has_sum fun j _ => ?_
  unfold q
  split
  · exact h i j
  · rw [sub_zero]
    exact World.has_zero

lemma has_coeff
    (h : ∀ i j, W.Has P (get W x (false,i) * get W x (true,j))) (k : ℕ) :
    W.Has P (prodCoeff W x k) := by
  have hz : prodCoeff W (0 : Vector W n R) k = 0 := by
    funext z w
    simp [prodCoeff, coeff]
  rw [← sub_zero (prodCoeff W x k), ← hz]
  apply has_coeff_diff
  intro i j
  change W.Has P (_ - 0 * 0)
  rw [mul_zero, sub_zero]
  exact h i j

lemma outputs_le_inputs (A : Sides L g R)
    (h : ∀ (W : World L) (x y : W.Val R),
      W.Has (A false) x → W.Has (A true) y → W.Has P (x*y)) :
    outputs g n P ≤ inputs g n A :=
  Read.le_iff.mpr fun W _ hx =>
    let ha := sees_inputs.mp hx
    sees_outputs.mpr ⟨ha.1, fun k => has_coeff
      (fun i j => h W _ _ (ha.2 (false,i)) (ha.2 (true,j))) k⟩

lemma inputs_ub (A : Sides L g R) :
    (inputs g n A).UB ⊥ (inputs g n A).cost := by
  rw [inputs_cost, ← inputs_tap_zero g n]
  exact Read.ub_finset_sup fun i _ => Probe.read_ub (typed_input i) _ _

end OAI.NumberTheory.Beal.Segre

end
end
end

/- OAI/NumberTheory/Beal/Segre/Twin.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Segre

open Cone ProbeCalculus Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {g : Angle} {R S : ι → Type}
variable [∀ i, CommRing (R i)] [∀ i, Finite (R i)]
variable [∀ i, CommRing (S i)] [∀ i, Finite (S i)]

abbrev Base (W : World L) (J : Sector) (x : W.Val R) :=
  W.Has (Probe.tap 0 : Probe L J R) x

abbrev labelAll (W : World L) {n : ℕ} (label : ∀ i, S i → R i)
    (y : Vector W n S) : Vector W n R :=
  fun z w i => label z (y z w i)

structure Twin (n : ℕ) (A : Sides L g R) (B : Sides L g S)
    (P : Probe L g.all R) (Q : Probe L g.all S) (label : ∀ i, S i → R i) : Prop where
  match_cap (b : Bool) : (A b).defect (Probe.tap 0) ≤ (B b).defect (Probe.tap 0)
  recover (W : World L) (b : Bool) (y : W.Val S) :
    Base W (g.side b) y →
    W.Has (A b) (fun z w => label z (y z w)) → W.Has (B b) y
  mul (W : World L) (b : Bool) (x y : W.Val R) :
    W.Has (A b) x → Base W (g.side (!b)) y → W.Has P (x*y)
  descend (W : World L) (y : Vector W n S) (k : Fin (2*n-1)) :
    W.Assigns (envs g n S) y → W.Has Q (prodCoeff W y k) →
    W.Has P (prodCoeff W (labelAll W label y) k)

lemma base_map {W : World L} {J : Sector} {y : W.Val S} (h : Base W J y) (f : ∀ z, S z → R z) :
    Base W J (fun z w => f z (y z w)) := by
  obtain ⟨ht,ha⟩ := World.has_tap.mp h
  exact World.has_tap.mpr ⟨ht.map f, ha.map f⟩

namespace Twin

variable {n : ℕ} {A : Sides L g R} {B : Sides L g S}
  {P : Probe L g.all R} {Q : Probe L g.all S} {label : ∀ i, S i → R i}
  (h : Twin n A B P Q label)
include h

private lemma see_output {W : World L} {x : Vector W n R} {y : Vector W n S}
    (hx : W.Assigns (envs g n R) x) (hy : W.Sees (outputs g n Q) y)
    (he : W.Sees (inputs g n A) (x - labelAll W label y)) :
    W.Sees (outputs g n P) x := by
  let z := labelAll W label y
  have H (i) : W.Has (A i.1) (get W x i - get W z i) := (sees_inputs.mp he).2 i
  refine sees_outputs.mpr ⟨hx, fun k => ?_⟩
  have hm : W.Has P (prodCoeff W z k) :=
    h.descend W y k hy.assigns ((sees_outputs.mp hy).2 k)
  rw [← sub_add_cancel (prodCoeff W x k) (prodCoeff W z k)]
  refine World.Has.add ?_ hm
  refine has_coeff_diff (fun i j => ?_) k
  have hid (a b c d : W.Val R) : a*b-c*d = (a-c)*b+(b-d)*c := by ring
  rw [hid]
  exact (h.mul W false _ _ (H (false,i)) (assigns_iff.mp hx (true,j))).add
    (h.mul W true _ _ (H (true,j)) (base_map (assigns_iff.mp hy.assigns (false,i)) label))

private lemma see_recovery {W : World L} {x : Vector W n R} {y : Vector W n S}
    (hy : W.Assigns (envs g n S) y) (hx : W.Sees (inputs g n A) x)
    (he : W.Sees (inputs g n A) (x - labelAll W label y)) :
    W.Sees (inputs g n B) y := by
  let z := labelAll W label y
  refine sees_inputs.mpr ⟨hy, fun i => h.recover W i.1 _ (assigns_iff.mp hy i) ?_⟩
  change W.Has (A i.1) (get W z i)
  rw [← sub_sub_cancel (get W x i) (get W z i)]
  exact ((sees_inputs.mp hx).2 i).sub ((sees_inputs.mp he).2 i)

theorem compare : (outputs g n P).cost ≤ (outputs g n Q).cost := by
  let X := envs g n R
  let Y := envs g n S
  let XY := fun z => (X z).prod (Y z)
  let f (z : ι) (p : (Bool × Fin n → R z) × (Bool × Fin n → S z)) :=
    fun i => p.1 i - label z (p.2 i)
  have hf : ∀ᶠ z in u, (XY z).Local (X z) (f z) := .of_forall fun z _ _ _ h i hi =>
    congrArg₂ (· - label z ·) (h.1 i hi) (h.2 i hi)
  let D : Read L XY := (inputs g n A).comap f
  let Q' : Read L XY := (outputs g n Q).right X
  have hd : D.UB ⊥ (inputs g n A).cost := by
    have h₁ := (inputs_ub (n := n) A).comap hf
    rw [Read.comap_bot hf] at h₁
    exact h₁
  have hp : (outputs g n P).left Y ≤ D ⊔ Q' := by
    refine Read.le_iff.mpr fun W p hp => World.sees_left.mpr ⟨hp.assigns, ?_⟩
    obtain ⟨he,hy⟩ := World.sees_sup.mp hp
    exact h.see_output (World.assigns_prod.mp hp.assigns).1 (World.sees_right.mp hy).2
      ((World.sees_comap hf).mp he).2
  have hb : (inputs g n B).right X ≤ D ⊔ Q' ⊔ (inputs g n A).left Y := by
    refine Read.le_iff.mpr fun W p hp => World.sees_right.mpr ⟨hp.assigns, ?_⟩
    obtain ⟨he,hx⟩ := World.sees_sup.mp hp
    exact h.see_recovery (World.assigns_prod.mp hp.assigns).2 (World.sees_left.mp hx).2
      ((World.sees_comap hf).mp (World.sees_sup.mp he).1).2
  apply le_of_add_le_add_right
  refine (Read.cost_decouple' hp _ hb).trans ((hd.bound Q').trans ?_)
  rw [bot_sup_eq, show Q'.cost = _ from Read.cost_right ..]
  rw [inputs_cost, inputs_cost]
  exact add_le_add le_rfl (Finset.sum_le_sum fun _ _ => h.match_cap _)

end Twin
end OAI.NumberTheory.Beal.Segre

end
end
end

/- OAI/NumberTheory/Beal/Segre/Trial.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Segre

open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile ScaledModel Degree Filter MeasureTheory Real
open scoped Topology

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) (g : Angle) (n : ℕ)

def fresh (f : ℝ → ℝ) : Read Z.series (envs g n Z.R) :=
  inputs g n (fun _ => Z.win _ .id 0 f)

namespace Mesh

def trial (M : Mesh) : Read Z.series (envs g n Z.R) :=
  fresh Z g n M.G ⊔ outputs g n (Z.win g.all .id 0 M.F)

variable (M : Mesh) [Z.WindowLaws]

section roof
variable {I : Sector} {X : Z.ι → Type} [∀ z, Finite (X z)] [∀ z, Nonempty (X z)]
    {A : ∀ z, Env (X z)}

private lemma read_sup {J : Type} {x : ∀ z, X z → Z.R z}
    (hx : ∀ᶠ z in Z.U, (A z).Typed I (x z))
    (f : J → ℝ → ℝ) (hf : ∀ j, Radial 0 (f j)) {s : Finset J} (hs : s.Nonempty) :
    ((Z.win I .id 0 (s.sup' hs f)).read x : Read Z.series A) =
      s.sup (fun j => (Z.win I .id 0 (f j)).read x) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton j => simp
  | cons j s hj hs ih =>
    have hg : Radial 0 (s.sup' hs f) :=
      Finset.sup'_induction _ _ (fun _ hx _ hy => hx.sup hy) (fun j _ => hf j)
    rw [Finset.sup'_cons hs, Finset.sup_cons, ← ih, ← Probe.read_sup hx, win_sup (hf j) hg]
    rfl

private lemma realizes_roof [Bose] {s : M.J → ℝ} (hs : ∀ j, 0 < s j)
    (x : ∀ z, X z → Z.B) (y : ∀ z, X z → Z.R z)
    (hx : ∀ z, (A z).Typed I (x z))
    (hy : ∀ z w, x z w ∈ (Z.lab z.1).S z.2 ∧ Z.red z (x z w) = y z w) :
    ((Z.win I .id 0 (roof M.h s)).read y : Read Z.series A).Realizes
      (fun z => ∑ j, (Leg.power (Z.series.lab z)
        ((Z.series.lab z).scl (s j / Z.b z.1) • x z)).atSite (up (M.h j))) := by
  have e : (fun z w => Z.red z (x z w)) = y := funext fun z => funext fun w => (hy z w).2
  have ht : ∀ᶠ z in Z.U, (A z).Typed I (fun w => Z.red z (x z w)) :=
    .of_forall fun z _ _ h => congrArg _ (hx z h)
  rw [← e, roof_as_sup, read_sup Z ht _ (fun j => Radial.hinge _ _ (hs j))]
  exact Read.realizes_finset_sup fun j _ =>
    realizes_hinge (u := fun i => (Z.lab i).lab.scl _) (hs j)
      (.of_forall fun i => (Z.lab i).lab.av_scl _)
      (.of_forall fun z => ⟨hx z, fun w => (hy z w).1⟩)

end roof

variable [Bose]

private lemma oneCost_eq (I : Sector) {s : M.J → ℝ} (hs : ∀ j, 0 < s j) :
    oneCost Z.u Z.lab Z.b I 0 (fun j => up (M.h j)) s =
      (Z.win I .id 0 (roof M.h s)).cap 0 := by
  rw [Probe.cap, ← Probe.defect_of_ge (tap_le_win_zero (radial_roof _ _ hs)), ← Probe.cost_read_id]
  symm
  exact (realizes_roof Z M hs (fun z => (Z.lab z.1).lift z.2) (fun _ => id)
    (fun _ => Env.typed_atom) (fun z x => ⟨(Z.lab z.1).lift_mem x, (Z.lab z.1).red_lift x⟩)).cost

private lemma exposed [DecidableEq M.J] (I : Sector) :
    Exposed Z.u Z.lab Z.b I 0 (fun j => up (M.h j)) M.s (fun j => I.mass * M.exposure j) := by
  intro j
  have hd := (Segre.exposure _ _ M.inj j (M.hpos j) (M.spos j)).2.const_mul I.mass
  rw [mul_neg] at hd
  refine ⟨_,hd,?_⟩
  filter_upwards [lt_mem_nhds (neg_lt_zero.mpr (M.spos j))] with t ht
  have hs (i) : 0 < (M.s + Pi.single j t : M.J → ℝ) i := by
    rcases eq_or_ne i j with rfl | hij
    · simpa using (neg_lt_iff_pos_add'.mp ht)
    · simpa [hij] using M.spos i
  have h₁ := radial_roof M.h _ hs
  have h₂ := radial_roof M.h M.s M.spos
  have hi := h₁.logIntegrable_sub h₂ |t| fun _ hr => by
    simpa using roof_lip M.h M.s j t 0 hr
  have he :
      (Z.win I .id 0 (roof M.h (M.s + Pi.single j t))).cap 0 -
        (Z.win I .id 0 (roof M.h M.s)).cap 0 =
        Asymptotic.const Z.U (I.mass *
          ∫ r, roof M.h (M.s + Pi.single j t) r - roof M.h M.s r ∂logHaar) := by
    rw [Probe.cap, Probe.cap, sub_sub_sub_cancel_right,
      win_len_sub h₁ h₂ hi, Shape.card_id, Nat.cast_one, one_mul]
  exact (congrArg₂ (· - ·) (oneCost_eq Z M I hs) (oneCost_eq Z M I M.spos)).trans he

omit [Bose] in
private lemma batch {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {X : ι → Type} [∀ z, Finite (X z)] [∀ z, Nonempty (X z)] {A : ∀ z, Env (X z)}
    {J D : Type} [Fintype J] [Fintype D] (a : J → Plane)
    {R : D → Read L A} (p : ∀ z, J → D → Leg (L.lab z) (X z))
    (h : ∀ d, (R d).Realizes (fun z => ∑ j, (p z j d).atSite (a j))) :
    (Finset.univ.sup R).Realizes (fun z => ∑ j, (∑ d, p z j d).atSite (a j)) := by
  refine (Read.realizes_finset_sup (fun d _ => h d)).congr (.of_forall fun z => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  let f : Leg (L.lab z) (X z) →+ Body (L.lab z) (X z) :=
    ⟨⟨(·.atSite (a j)), Leg.atSite_zero _⟩, fun x y => x.atSite_add y _⟩
  exact (map_sum f (p z j) Finset.univ).symm

private lemma realizes_fresh :
    (fresh Z g n M.G).Realizes
      (fun z => ∑ j, (plain Z.lab Z.b (fun _ => M.s) z j).atSite (up (M.h j))) := by
  unfold fresh inputs
  refine batch (L := Z.series) (A := envs g n Z.R) (D := Bool × Fin n) (fun j => up (M.h j))
    (fun z j i => Leg.power _ (valAt Z.lab Z.b (fun _ => M.s) z j i)) fun i => ?_
  exact realizes_roof Z M (A := envs g n Z.R) (I := g.side i.1) M.spos
    (fun z x => (Z.lab z.1).lift z.2 (x i)) (fun _ x => x i)
    (fun _ _ _ he => congrArg _ (he i le_rfl))
    (fun z _ => ⟨(Z.lab z.1).lift_mem _, (Z.lab z.1).red_lift _⟩)

private lemma realizes_trial :
    (M.trial Z g n).Realizes
      (fun z => ∑ j, (M.trialLegs Z n z j).atSite (up (M.h j))) := by
  let p (z : Z.ι) (j) (k : Fin (2*n-1)) := Leg.power (Z.series.lab z)
    ((Z.series.lab z).scl (M.so j / Z.b z.1) • convLift Z n z k)
  have ho : (outputs g n (Z.win g.all .id 0 M.F)).Realizes
      (fun z => ∑ j, (∑ k, p z j k).atSite (up (M.h j))) := by
    unfold outputs
    refine batch (L := Z.series) (fun j => up (M.h j)) p fun k => ?_
    exact realizes_roof Z M (A := envs g n Z.R) (I := g.all) M.sopos (fun z => convLift Z n z k)
      (fun _ x => coeff x k) (fun _ => typed _) (fun _ => convLift_spec Z _ k)
  refine ((M.realizes_fresh Z g n).sup ho).congr (.of_forall fun z => ?_)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => (Leg.atSite_add _ _ _).symm

lemma trial_lower [SegreTheory] :
    Asymptotic.const Z.U ((2*(n:ℝ) - √(2*(n:ℝ)))/2 * (g.ω * M.gain)) ≤
      (M.trial Z g n).cost - (fresh Z g n M.G).cost := by
  classical
  rw [(M.realizes_trial Z g n).cost, (M.realizes_fresh Z g n).cost, gain, Finset.mul_sum]
  simp_rw [mul_left_comm g.ω (M.e _)]
  exact SegreTheory.bound Z.u Z.lab Z.b Z.rate (fun i => g.side i.1) 0
    (fun j => up (M.h j)) M.s (fun j => g.ω * M.exposure j) M.e (M.trialLegs Z n)
    M.spos M.ele M.enonneg (fun j => mul_nonneg g.omega_pos.le (M.exposure_nonneg j))
    (fun i => by simpa only [g.mass_side] using M.exposed Z (g.side i.1)) (M.bonus Z n)

end Mesh
end OAI.NumberTheory.Beal.Segre

end
end
end

/- OAI/NumberTheory/Beal/Segre/Comparison.lean -/
section
noncomputable section

namespace OAI.NumberTheory.Beal.Segre
open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile ScaledModel Degree Filter MeasureTheory Real
open scoped Topology

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) (g : Angle) (n : ℕ) (D : Band) (t : ℝ)

def window : Probe Z.series g.all Z.R :=
  Z.view ⟨_,_,g.wide_le⟩ .id 0 (D.up 0 t)

def mainTerm (n : ℕ) : ℝ := 2*n - √(2*(n:ℝ))

lemma mainTerm_nonneg : 0 ≤ mainTerm n := by
  rcases n with _ | n
  · simp [mainTerm]
  · refine sub_nonneg.mpr ((sqrt_le_left (by positivity)).mpr ?_)
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n]

private lemma glue {ι : Type} {u : Ultrafilter ι} {L : Series u} {X : ι → Type}
    [∀ z, Finite (X z)] [∀ z, AddCommGroup (X z)] {A B : Sector}
    (h : B ≤ A)
    (C : Probe L A X → Prop) (mono : ∀ ⦃P Q⦄, P ≤ Q → C Q → C P)
    (sup : ∀ ⦃P Q⦄, C P → C Q → C (P ⊔ Q)) (P : Probe L A X)
    (pieces : ∀ I ≤ A, B = I ∨ B.Apart I → ∃ Q, C Q ∧ P.res I ≤ Q.res I) :
    C P := by
  suffices aux : ∀ I, B ≤ I → I ≤ A → ∃ Q, C Q ∧ P.res I ≤ Q.res I by
    obtain ⟨Q,hQ,hPQ⟩ := aux A h le_rfl
    exact mono (by simpa using hPQ) hQ
  intro I hI
  induction hI using Sector.subsector_induction with
  | self => exact fun _ => pieces B h (.inl rfl)
  | @split I J K' s hJ _ ih =>
    intro hi
    obtain ⟨Q,hQ,hPQ⟩ := ih (s.left_le.trans hi)
    obtain ⟨R,hR,hPR⟩ := pieces K' (s.right_le.trans hi) (.inr (s.apart.mono hJ le_rfl))
    refine ⟨Q ⊔ R, sup hQ hR, ?_⟩
    have hj : (P.res I).res J ≤ ((Q ⊔ R).res I).res J := by
      rw [Probe.res_res _ hi s.left_le, Probe.res_res _ hi s.left_le]
      exact hPQ.trans (Probe.res_mono (s.left_le.trans hi) le_sup_left)
    have hk : (P.res I).res K' ≤ ((Q ⊔ R).res I).res K' := by
      rw [Probe.res_res _ hi s.right_le, Probe.res_res _ hi s.right_le]
      exact hPR.trans (Probe.res_mono (s.right_le.trans hi) le_sup_right)
    rcases s with s | s
    · exact (Probe.le_split s).mpr ⟨hj,hk⟩
    · exact (Probe.le_split s).mpr ⟨hk,hj⟩

variable [Z.WindowLaws]

private lemma half_mem : (1/2 : ℝ) ∈ Set.Icc 0 1 := by constructor <;> norm_num

namespace Mesh

private lemma fresh_interp (M : Mesh) :
    Read.Interp (1/2) ⊥ (fresh Z g n M.G2) (fresh Z g n M.G) := by
  rw [← inputs_tap_zero g n]
  unfold fresh inputs
  refine Read.interp_finset_sup fun i _ => ?_
  simpa only [win_const, up_zero] using!
    (Z.interp_win (S := .id) (.const 0) M.radial_G2 M.radial_G half_mem
      (fun _ _ => by unfold G2; exact le_of_eq (by ring)) (typed_input i))

variable {g D t} {M : Mesh}

private lemma piece (h : M.Fits g D t) {I} (hi : I ≤ g.all)
    {w : ℝ → ℝ} (hw : Radial 0 w)
    (ok : ∀ z ∈ I, z ∈ Set.Ioo g.wide.lo g.wide.hi → ∀ r ∈ D, t ≤ w r)
    (useWindow : Z.view ⟨_,_,hi⟩ .id 0 w ≤ window Z g D t) :
    Read.Interp (1/2) (outputs g n (window Z g D t)) (fresh Z g n M.G2)
      (outputs g n (Z.view ⟨_,_,hi⟩ .id 0 M.F)) := by
  let res := Z.view ⟨_,_,hi⟩ .id 0 (M.residual w)
  have hr := M.radial_residual hw
  have supply : outputs g n res ≤ fresh Z g n M.G2 :=
    outputs_le_inputs _ fun _ _ _ =>
      has_view_mul M.radial_G2 M.radial_G2 hr g.left_le g.right_le (h.energy I hw ok)
  refine Read.Interp.mono ?_ (outputs_le useWindow) supply le_rfl
  unfold outputs res
  exact Read.interp_finset_sup fun k _ =>
    interp_view hw hr M.radial_F half_mem (fun _ _ => M.residual_mid ..) (typed_output k)

private lemma trial_interp (h : M.Fits g D t) :
    Read.Interp (1/2) (outputs g n (window Z g D t)) (fresh Z g n M.G2) (M.trial Z g n) := by
  let C (P : Probe Z.series g.all Z.R) :=
    Read.Interp (1/2) (outputs g n (window Z g D t)) (fresh Z g n M.G2) (outputs g n P)
  suffices ho : C (Z.win g.all .id 0 M.F) by
    simpa only [bot_sup_eq, sup_idem, trial] using (fresh_interp Z g n M).sup ho
  refine glue g.wide_le C (fun _ _ he hq => hq.mono le_rfl le_rfl (outputs_le he)) ?_ _ ?_
  · unfold C
    intro P Q hp hq
    rw [outputs_sup]
    simpa only [sup_idem] using hp.sup hq
  intro I hi hi'
  refine ⟨Z.view ⟨_,_,hi⟩ .id 0 M.F, ?_, ?_⟩
  · have hw := (D.window_up 0 t).toRadial
    rcases hi' with rfl | ha
    · refine piece Z n h hi hw ?_ le_rfl
      intro _ _ _ _ hr
      rw [D.up_of_mem _ _ hr]
      exact le_max_right ..
    · refine piece Z n h hi (.const 0) ?_ ?_
      · intro z hz hzw
        rcases ha with ha | ha
        · exact False.elim (hzw.2.not_ge (ha.trans hz.1))
        · exact False.elim (hzw.1.not_ge (hz.2.trans ha))
      · rw [view_const]
        exact Z.tap_le_view (c := ⟨_,_,g.wide_le⟩) (S := .id) hw
  · exact (win_res M.radial_F hi).le.trans (view_res (c := ⟨_,_,hi⟩)).ge

private lemma fresh_cost (g : Angle) {f : ℝ → ℝ} (hf : Radial 0 f) :
    (fresh Z g n f).cost =
      ∑ i : Bool × Fin n, (Z.win (g.side i.1) .id 0 f).cap (up 0) := by
  rw [fresh, inputs_cost, up_zero]
  exact Finset.sum_congr rfl fun _ _ => Probe.defect_of_ge (Z.tap_le_win_zero (S := .id) hf)

private lemma fresh_double (g : Angle) (M : Mesh) :
    (fresh Z g n M.G2).cost = (2:ℝ) • (fresh Z g n M.G).cost := by
  rw [fresh_cost _ _ _ M.radial_G2, fresh_cost _ _ _ M.radial_G, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [win_cap_μ M.radial_G2, win_cap_μ M.radial_G]
  simp_rw [sub_zero, G2, integral_const_mul]
  exact Asymptotic.mk_const_mul 2 _

private lemma compare [Bose] [SegreTheory] (h : M.Fits g D t) :
    Asymptotic.const Z.U (mainTerm n * (g.ω * M.gain)) ≤
      (outputs g n (window Z g D t)).cost := by
  have hu := (trial_interp Z n h).cost half_mem
  rw [fresh_double, smul_smul, show (1/2:ℝ)*2=1 by norm_num, one_smul, ← sub_le_iff_le_add] at hu
  have hb := smul_le_smul_of_nonneg_left ((M.trial_lower Z g n).trans hu) (zero_le_two (α := ℝ))
  rw [smul_smul, show (2:ℝ)*(1 - 1/2)=1 by norm_num, one_smul,
    ← map_smul, smul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ (by norm_num)] at hb
  exact hb

end Mesh

lemma compare [Bose] [SegreTheory] (ht : 0 ≤ t) :
    Asymptotic.const Z.U (mainTerm n * (g.ω * (D.len * t))) ≤
      (outputs g n (window Z g D t)).cost := by
  apply Asymptotic.le_of_forall_le_add_const
  intro ε hε
  let f (b) := mainTerm n * (g.ω * b)
  have hc : ContinuousAt f (D.len * t) :=
    continuousAt_const.mul (continuousAt_const.mul continuousAt_id)
  obtain ⟨b,hb,hf⟩ := (eventually_mem_nhdsWithin.and
    ((hc.continuousWithinAt (s := Set.Iio (D.len * t))).eventually
      (lt_mem_nhds (sub_lt_self _ hε)))).exists
  obtain ⟨M,hfit,hg⟩ := Mesh.exists_gain_gt g D ht hb
  have hm : f b ≤ f M.gain := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hg.le g.omega_pos.le) (mainTerm_nonneg n)
  rw [← sub_le_iff_le_add, ← map_sub]
  exact (Asymptotic.const_le.mpr ((le_of_lt hf).trans hm)).trans (Mesh.compare Z n hfit)

end OAI.NumberTheory.Beal.Segre

end
end

/- OAI/NumberTheory/Beal/Segre/Thermal.lean -/
section
noncomputable section

namespace OAI.NumberTheory.Beal.Segre
open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile ScaledModel Degree Filter Real

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) [Z.WindowLaws] (g : Angle) (n : ℕ) (D E : Band) {t : ℝ}
variable (F : Type) [Field F] [Finite F]

local instance {p : Nat.Primes} {R : Type} [CommRing R] [Finite R] :
    Finite (Modp p R) :=
  Finite.of_surjective (modp p) Ideal.Quotient.mk_surjective

private abbrev low := ∀ r, 0 < r → r * (D.up 0 t r - 0) ≤ κ * log v.resPrime.val

private lemma window_le (ht : 0 ≤ t) (hl : low (v := v) (κ := κ) (t := t) D) :
    window Z g D t ≤
      (Probe.mask g.wide 0 (up t)).pull 0 (fun _ => (modp v.resPrime).toAddMonoidHom) := by
  rw [window, view, up_zero, Probe.mask, Probe.pull_focus _ _ _ g.wide_le]
  refine Probe.focus_mono g.wide_le ?_
  change Z.win g.wide .id 0 (D.up 0 t) ≤ _
  rw [← view_full]
  refine Probe.le_iff.mpr fun W x hx => ?_
  obtain ⟨h₀,h₁⟩ := World.has_pull.mp hx
  obtain ⟨ht₀,ha₀⟩ := World.has_tap.mp h₀
  obtain ⟨ht₁,ha₁⟩ := World.has_tap.mp h₁
  let f (j : Z.ι) := Function.invFun (modp (R := Z.R j) v.resPrime)
  have hy := World.has_tap.mpr ⟨ht₁.map f, ha₁.map f⟩
  have hw := (D.window_up 0 t).toRadial
  refine has_view_congr hw Z.val_p hl (hy.mono (view_le_tap hw ?_)) ht₀ (up_zero.symm ▸ ha₀) ?_
  · intro r _
    by_cases hr : r ∈ D
    · rw [D.up_of_mem _ _ hr, max_eq_right ht]
    · rw [D.up_of_notMem _ _ hr]; exact ht
  · refine .of_forall fun j ω => modp_eq_zero.mp ?_
    rw [map_sub]
    exact sub_eq_zero.mpr (Function.invFun_eq (Set.mem_range_self _)).symm

private lemma descend (ht : 0 ≤ t) (hl : low (v := v) (κ := κ) (t := t) D)
    (label : ∀ j, F → Z.R j)
    (hlabel : ∀ᶠ j in Z.U, ∃ φ : F →+* Modp v.resPrime (Z.R j),
      ∀ x, modp v.resPrime (label j x) = φ x)
    (W : World Z.series) (y : Vector W n (fun _ => F)) (k : ℕ)
    (hy : W.Assigns (envs g n (fun _ => F)) y)
    (h : W.Has (Probe.mask g.wide 0 (up t) : Probe Z.series g.all (fun _ => F))
      (prodCoeff W y k)) :
    W.Has (window Z g D t) (prodCoeff W (labelAll W label y) k) := by
  refine World.Has.mono ?_ (window_le Z g D ht hl)
  refine World.has_pull.mpr ⟨World.has_tap.mpr ?_, ?_⟩
  · let f (j : Z.ι) (x : Bool × Fin n → F) := coeff (label j ∘ x) k
    exact ⟨hy.typed (f := f) (.of_forall fun _ => typed _), hy.zero.map f⟩
  · let f (j : Z.ι) : F →+ Modp v.resPrime (Z.R j) :=
      Classical.epsilon fun f =>
        ∀ x : Bool × Fin n → F,
          f (coeff x k) = modp v.resPrime (coeff (label j ∘ x) k)
    refine (h.mask_map g.wide_le f).congr ?_
    filter_upwards [hlabel] with j hj
    obtain ⟨φ,hφ⟩ := hj
    have he : ∃ a : F →+ Modp v.resPrime (Z.R j),
        ∀ x : Bool × Fin n → F,
          a (coeff x k) = modp v.resPrime (coeff (label j ∘ x) k) := by
      refine ⟨φ.toAddMonoidHom, fun x => ?_⟩
      change φ _ = _
      simp only [map_coeff, Function.comp_apply, hφ]
    exact funext fun ω => Classical.epsilon_spec he (y j ω)

private lemma match_cap (ht : 0 ≤ t) (hlen : E.len = log (Nat.card F)) (I : Sector) :
    (Z.win I .id 0 (E.up 0 t)).defect (Probe.tap 0) =
      (Probe.tap (up t) : Probe Z.series I (fun _ => F)).defect (Probe.tap 0) := by
  rw [Probe.defect_of_ge (tap_le_win_zero (E.window_up ..).toRadial),
    Probe.defect_of_ge (Probe.tap_mono (by simpa using fun _ _ => ht)),
    Probe.len_tap_zero, Probe.len_tap_zero, sub_zero, sub_zero, Probe.len_tap, Asymptotic.mk_const,
    ← Probe.cap_zero, ← up_zero, win_cap_up, max_eq_right ht, sub_zero, hlen,
    Sector.dot_up, mul_right_comm]

private abbrev wide (t : ℝ) : Probe Z.series g.all (fun _ => F) :=
  Probe.mask g.wide 0 (up t)

private lemma transfer [CharP F v.resPrime.val] (ht : 0 ≤ t)
    (hl : low (v := v) (κ := κ) (t := t) D)
    (hc : Covers (Nat.card F) E) (hlen : E.len = log (Nat.card F))
    (he : ∀ b : Bool, EnergyLe (g.side b) (g.side (!b)) g.wide
      (E.up 0 (3*t)) (fun _ => 0) (D.up 0 t)) :
    (outputs g n (window Z g D t)).cost ≤
      (outputs g n (wide Z g F t)).cost := by
  have hq : ∃ n : ℕ, 0 < n ∧ Nat.card F = v.resPrime.val ^ n := by
    let := Fintype.ofFinite F
    obtain ⟨n,-,hn⟩ := FiniteField.card F v.resPrime.val
    rw [Nat.card_eq_fintype_card]
    exact ⟨n,n.pos,hn⟩
  choose l hla hlb using fun i => labels (Z.lab i) F
  refine Twin.compare (A := fun _ => Z.win _ .id 0 (E.up 0 (3*t)))
    (B := fun _ => Probe.tap (up (3*t))) (label := fun j x => Z.red j (l j.1 x))
    ⟨fun _ => (match_cap Z E F (by positivity) hlen _).le,?_,?_,?_⟩
  · intro W b y hy h
    exact World.has_tap.mpr
      ⟨hy.typed, at_of_win E.isBand hq hc l (.of_forall hla) h⟩
  · intro W b x y hx hy
    refine has_view_mul (c := ⟨_,_,g.wide_le⟩) (E.window_up ..).toRadial (.const _)
      (D.window_up ..).toRadial (g.side_le b) (g.side_le _) (he b) hx ?_
    rw [win_const, up_zero]; exact hy
  · exact fun W y k => descend Z g n D F ht hl _
      (Z.eventually_iff.mpr (.of_forall hlb)) W y k

omit [Z.WindowLaws] in
private lemma loss (ht : 0 ≤ t) :
    (outputs g n (wide Z g F t)).cost ≤ (taps Z.series g n F t).cost +
      Asymptotic.const Z.U (2*n*(g.η*g.ω * t * log (Nat.card F))) := by
  have hq : 0 ≤ log (Nat.card F) := log_nonneg (by exact_mod_cast Finite.one_lt_card.le)
  let P := wide Z g F t
  let Q : Probe Z.series g.all (fun _ => F) := Probe.mask g.mid 0 (up t)
  have hle : Q ≤ P := by
    unfold Q P wide Probe.mask
    rw [← Probe.focus_focus _ _ g.mid_le_wide g.wide_le]
    exact Probe.focus_mono g.wide_le
      (Probe.mask_le_tap g.mid_le_wide (by simpa using fun _ _ => ht))
  have len (I : Sector) (hI : I ≤ g.all) :
      (Probe.mask I 0 (up t) : Probe Z.series g.all (fun _ => F)).len =
        Asymptotic.const Z.U (I.mass * t * log (Nat.card F)) := by
    rw [← Probe.cap_zero, Probe.mask, Probe.cap_focus _ _ hI, Probe.cap_zero,
      Probe.len_tap, Asymptotic.mk_const, Sector.dot_up]
  have hd : P.defect Q ≤ Asymptotic.const Z.U (g.η*g.ω * t * log (Nat.card F)) := by
    rw [Probe.defect_of_ge hle]
    unfold P Q wide
    rw [len _ g.wide_le, len _ g.mid_le, g.mass_mid, ← map_sub, Asymptotic.const_le,
      ← sub_mul, ← sub_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith only [g.mass_wide_le]) ht) hq
  refine (outputs_cost_le P Q).trans (add_le_add le_rfl ?_)
  refine (nsmul_le_nsmul_left (P.defect_nonneg Q) (Nat.sub_le _ _)).trans ?_
  refine (nsmul_le_nsmul_right hd _).trans ?_
  rw [← map_nsmul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]

lemma thermal [Bose] [SegreTheory] [CharP F v.resPrime.val]
    (hk : 0 < κ) (ht : 0 ≤ t) :
    Asymptotic.const Z.U (t * g.ω * log (Nat.card F) *
        (2*n * (1 - 10*g.η) - √(2*(n:ℝ)))) ≤
      (taps Z.series g n F t).cost := by
  have hq : (2:ℝ) ≤ Nat.card F := by exact_mod_cast (Nat.succ_le_of_lt Finite.one_lt_card)
  have hp : 0 < κ * log v.resPrime.val :=
    mul_pos hk (log_pos (by exact_mod_cast v.resPrime.prop.one_lt))
  obtain ⟨D,E,hc,hlen,hD,hl,he⟩ := periods g hq hp ht
  have h := ((compare Z g n D t ht).trans
    (transfer Z g n D E F ht hl hc hlen he)).trans (loss Z g n F ht)
  refine le_of_add_le_add_right (le_trans ?_ h)
  rw [← map_add, Asymptotic.const_le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hD ht) g.omega_pos.le)
    (mainTerm_nonneg n))
  have hlog : 0 ≤ log (Nat.card F) := log_nonneg (one_le_two.trans hq)
  have hpos : 0 ≤ (6*n + 6*√(2*(n:ℝ))) * g.η * (t * g.ω * log (Nat.card F)) := by
    have := g.pos
    have := g.omega_pos
    positivity
  unfold mainTerm
  linear_combination hpos

end OAI.NumberTheory.Beal.Segre

end
end

/- OAI/NumberTheory/Beal/Segre.lean -/
section
noncomputable section

namespace OAI.NumberTheory.Beal.Segre
open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Degree WindowPrice Filter Real

variable (K : Type) [Field K] [NumberField K]

section
variable (F : Type) [Field F] [Finite F]

private lemma encode (p : ℕ) [Fact p.Prime] [CharP F p] :
    ∃ (n : ℕ) (e : F →+ (Fin n → ModO K p)), Function.Injective e := by
  have : Nontrivial (ModO K p) := by
    rw [← Finite.one_lt_card_iff_nontrivial, ModO.card]
    exact one_lt_pow₀ (Fact.out (p := p.Prime)).one_lt Module.finrank_pos.ne'
  let i : ZMod p →+* ModO K p := ZMod.castHom (ringChar.dvd (ModO.cast_self _)) _
  let := (ZMod.castHom (dvd_refl p) F).toAlgebra
  let b := Module.finBasis (ZMod p) F
  exact ⟨_, AddMonoidHom.pi (fun j => i.toAddMonoidHom.comp (b.coord j).toAddMonoidHom),
    fun _ _ h => b.equivFun.injective (funext fun j => i.injective (congrFun h j))⟩

private lemma mask_test (p : ℕ) [Fact p.Prime] [CharP F p]
    {X : Type} [Finite X] [Nonempty X] {A : Env X}
    (c : Cut) (f : X → F) (hf : A.Typed c.I f) (t : ℝ) :
    ∃ τ : Test K A, τ.Taps ∧
      ∀ (v : FinPlace K) (κ : ℝ) (Z : ScaledModel v κ), τ.read Z =
        (Probe.mask (I := c.I) c.J 0 (up t)).read (fun _ => f) := by
  obtain ⟨n,e,he⟩ := encode K F p
  choose lift hl using (modO_surjective (K := K) (n := p))
  let g (i : Fin n) (a : F) := lift (e a i)
  let τ (i) : Tap K A := ⟨c, g i ∘ f, hf.post _, p⟩
  refine ⟨∑ i, Test.tap (τ i) t, ?_, ?_⟩
  · exact (Test.all_sum ..).mpr fun _ _ => Test.all_tap _ _ _
  intro v κ Z
  rw [Test.read_sum]
  have hread (i) : (Test.tap (τ i) t).read Z =
      (Probe.mask (I := c.I) c.J 0 (up t)).read (fun _ x => e (f x) i) := by
    rw [Test.read_tap, Tap.read]
    dsimp only [τ]
    rw [Read.tapMod_ne_zero]
    simp only [Function.comp_apply, g, hl]
  simp_rw [hread]
  refine Read.ext fun W x hx => ?_
  have hg (i) : ∀ᶠ _ : Z.ι in Z.U, A.Typed c.I (fun y => e (f y) i) :=
    .of_forall fun _ => hf.post (fun z => e z i)
  rw [World.sees_finset_sup, World.sees_read (.of_forall fun _ => hf)]
  simp only [World.sees_read (hg _), hx, true_and, Finset.mem_univ, forall_true_left]
  refine (World.has_mask_pi c.le (fun j ω => e (f (x j ω)))).symm.trans ?_
  exact ⟨World.has_mask_of_injective c.le (fun _ => e) (.of_forall fun _ => he),
    fun h => h.mask_map c.le _⟩

private lemma standard {ι : Type} {u : Ultrafilter ι} (L : Series u)
    (g : Angle) (n : ℕ) (t : ℝ) :
    Asymptotic.const u (Asymptotic.st (taps L g n F t).cost) = (taps L g n F t).cost := by
  let P : Probe L g.all (fun _ => F) := Probe.mask g.mid 0 (up t)
  have h : (taps L g n F t).UB
      (Finset.univ.sup (fun _ : Fin (2*n-1) => ⊥))
      (∑ _ : Fin (2*n-1), P.defect (Probe.tap 0)) :=
    Read.ub_finset_sup (d := (Finset.univ : Finset (Fin (2*n-1))))
      fun k _ => Probe.read_ub_bot (typed_output k) P
  have hc := h.cost
  unfold P Probe.mask at hc
  rw [Finset.sup_bot, Read.cost_bot, zero_add,
    ← Probe.focus_tap 0 g.mid_le, Probe.defect_focus _ _ _ g.mid_le,
    Probe.defect_tap, Asymptotic.mk_const, ← map_sum] at hc
  exact Asymptotic.const_st_of_nonneg (Read.cost_nonneg _) hc

private lemma test (p : ℕ) [Fact p.Prime] [CharP F p]
    (g : Angle) (n : ℕ) (t : ℝ) :
    ∃ τ : Test K (env g n F), τ.Taps ∧
      ∀ {v : FinPlace K} {κ : ℝ} (Z : ScaledModel v κ),
        Asymptotic.const Z.U (Z.testPrice.cost τ) = (taps Z.series g n F t).cost := by
  choose τ ht hr using fun k : Fin (2*n-1) =>
    mask_test K F p ⟨_,_,g.mid_le⟩ (fun x => coeff x k)
      (typed (n := n) _) t
  refine ⟨∑ k, τ k, (Test.all_sum ..).mpr (fun k _ => ht k), ?_⟩
  intro v κ Z
  unfold ScaledModel.testPrice
  dsimp only
  rw [Test.read_sum]
  simp_rw [hr]
  exact standard ..

end

variable {K}

theorem saturated [Profiles] [Bose] [SegreTheory] (P : WindowPrice.PriceSystem K)
    {v : FinPlace K} {κ : ℝ} (Z : ScaledModel v κ)
    (h : Z.testPrice.SameTaps P.C) : Saturated Z.series := by
  intro g n F _ _ t ht
  have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  obtain ⟨w,hw⟩ := pPlaces_nonempty K (ringChar F)
  obtain ⟨τ,hτ,hr⟩ := test K F (ringChar F) g n t
  have : CharP F w.resPrime.val := (mem_pPlaces.mp hw).symm ▸ inferInstanceAs (CharP F (ringChar F))
  rw [← hr Z, Asymptotic.const_le, h hτ, ← P.taps w one_pos hτ]
  refine (P.W_transfer w one_pos).le (.const _) (.cost τ) fun L => ?_
  rw [← Asymptotic.const_le (u := L.U), hr]
  exact thermal L g n F one_pos ht

end OAI.NumberTheory.Beal.Segre

end
end
