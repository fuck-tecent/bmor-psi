import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part002Coords
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part043Slot
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finsupp.Weight

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.JetIndex
section

/-!
# Ordering a Taylor coefficient array

Following Main §`moves`, index the columns (apart from the first) of the
encoding's Taylor matrix by monomials of degree less than `s`. Assign to such a
column its block number `s - degree`, leaving block zero for the very first
column.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central

/-- Exponents for terms in `r` variables. -/
abbrev Multi (r : ℕ) := Fin r →₀ ℕ

/-- An indexing of the Taylor coefficients in decreasing degree order. -/
structure JetIndex (s r d : ℕ) where
  power : Fin d → Multi r
  lt (j) : (power j).degree < s
  anti : Antitone (fun j ↦ (power j).degree)
  inj : Function.Injective power
  cover (u : Multi r) : u.degree < s → ∃ j, power j = u

theorem jetIndex_exists (s r : ℕ) : ∃ d, Nonempty (JetIndex s r d) := by
  let T : Set (Multi r) := {u | u.degree < s}
  let : Fintype T := (Finsupp.finite_of_degree_lt s).fintype
  let e := (Fintype.equivFin T).symm
  let f i := OrderDual.toDual (e i).val.degree
  let p := (Tuple.sort f).trans e
  refine ⟨_, ⟨⟨fun i ↦ (p i).val, fun i ↦ (p i).property, ?_, ?_, ?_⟩⟩⟩
  · exact Tuple.monotone_sort f
  · exact Subtype.val_injective.comp p.injective
  · intro u hu
    exact ⟨p.symm ⟨u, hu⟩, congrArg Subtype.val (p.apply_symm_apply _)⟩

namespace JetIndex

variable {s r d : ℕ} (J : JetIndex s r d)

/-- Degreeing of matrix indices, i.e., assignment to blocks. -/
def wt : Fin (d + 1) → Fin (s + 1) :=
  Fin.cases 0 (fun j ↦ ⟨s - (J.power j).degree, by omega⟩)

@[simp] theorem wt_zero : J.wt 0 = 0 := rfl

@[simp] theorem val_wt_succ (j : Fin d) :
    (J.wt j.succ).val = s - (J.power j).degree := by simp [wt]

theorem monotone_wt : Monotone J.wt := by
  refine Fin.cases (fun i _ ↦ by simp) (fun i ↦ ?_)
  refine Fin.cases ?_ (fun j hij ↦ ?_)
  · simp
  rw [Fin.le_def, J.val_wt_succ, J.val_wt_succ]
  exact Nat.sub_le_sub_left (J.anti (Fin.succ_le_succ_iff.mp hij)) s

theorem wt_onto [NeZero r] : Function.Surjective J.wt := by
  refine Fin.cases ⟨0, rfl⟩ fun i ↦ ?_
  let u : Multi r := Finsupp.single 0 (s - i.val - 1)
  have deg : u.degree = s - i.val - 1 := Finsupp.degree_single ..
  obtain ⟨j, hj⟩ := J.cover u (by omega)
  refine ⟨j.succ, Fin.ext ?_⟩
  rw [J.val_wt_succ, hj, deg, Fin.val_succ]
  omega

include J in
theorem le [NeZero r] : s ≤ d := by
  simpa using Fintype.card_le_of_surjective _ J.wt_onto

/-- The center column is the constant coefficient. -/
theorem power_eq_zero_iff (j : Fin d) :
    J.power j = 0 ↔ j.succ = Fin.last d := by
  cases d with
  | zero => exact Fin.elim0 j
  | succ d =>
    have hs := J.lt j
    obtain ⟨k, hk⟩ := J.cover 0 (by simp; omega)
    have hl : J.power (Fin.last d) = 0 := by
      simpa [hk, Finsupp.degree_eq_zero_iff] using J.anti (Fin.le_last k)
    rw [← hl, J.inj.eq_iff, ← Fin.succ_inj]
    rfl

/-- An earlier exponent cannot be dominated by a later one. -/
theorem not_power_le {i j : Fin d} (h : i < j) : ¬ J.power i ≤ J.power j := by
  intro hij
  obtain ⟨u, hu⟩ := exists_add_of_le hij
  have deg : u.degree = 0 := by
    simpa [hu] using J.anti h.le
  rw [Finsupp.degree_eq_zero_iff] at deg
  rw [deg, add_zero] at hu
  exact h.ne' (J.inj hu)

end JetIndex

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central

end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.TaylorMatrix
section

/-!
# The Taylor-matrix motion

This is the horizontal motion `A_F` of Main, §“From a constant Taylor
expansion to a central translation”. The rows are the Taylor expansions
of a list of polynomials: `F`, followed by all monomials of degree
less than `s` in decreasing degree order. Therefore any linear combination
of rows is another Taylor expansion. In particular changing coordinates
by `A_F(t)⁻¹` gives polynomials with standard basis vectors as their
rows at `t`. At `t'` close to `t`, entries in each such row with lower
degrees than the designated entry must vanish to order at least the gap
in degree (for the top row, declared to have degree `s`, this follows
from vanishing through degrees less than `s` at `t`). This proves
horizontality.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central

open OAI.NumberTheory.ABC.Decoder OAI.LinearAlgebra MvPolynomial

namespace JetIndex

variable {s r d : ℕ} (J : JetIndex s r d)
variable (F : MvPolynomial (Fin r) ℤ)
variable {R A : Type*} [CommRing R] [CommRing A]

def row : Fin (d + 1) → MvPolynomial (Fin r) ℤ :=
  Fin.cases F fun i ↦ monomial (J.power i) 1

@[simp] theorem row_zero : J.row F 0 = F := rfl

@[simp] theorem row_succ (i : Fin d) :
    J.row F i.succ = monomial (J.power i) 1 := by simp [row]

/-- Matrix of Taylor coefficients (column 0 reserved). -/
def motion (t : Fin r → R) : G d R where
  toMatrix := Matrix.of fun i ↦ Fin.cases (if i = 0 then 1 else 0) fun j ↦
    eval₂Hom (Int.castRingHom R) t (hasse (J.power j) (J.row F i))
  diag_one := by
    refine Fin.cases (by simp) fun i ↦ ?_
    simp [hasse_monomial]
  below_diag_zero := by
    intro i j
    cases i using Fin.cases
    · simp
    cases j using Fin.cases
    · simp
    intro h
    simp [hasse_monomial_eq_zero (J.not_power_le (Fin.succ_lt_succ_iff.mp h))]

theorem motion_succ (t : Fin r → R) (i) (j : Fin d) :
    J.motion F t i j.succ =
      eval₂Hom (Int.castRingHom R) t (hasse (J.power j) (J.row F i)) := by
  simp [motion]

theorem map_motion (f : R →+* A) (t : Fin r → R) :
    Unitriangular.map f (J.motion F t) = J.motion F (f ∘ t) := by
  refine Unitriangular.ext_lt fun i ↦ Fin.cases (by simp) fun j _ ↦ ?_
  rw [Unitriangular.map_apply, motion_succ, motion_succ, ← RingHom.comp_apply, comp_eval₂Hom]
  rw [Subsingleton.elim (f.comp (Int.castRingHom R)) (Int.castRingHom A)]
  rfl

/-- Any combination of rows is another Taylor coefficient vector. -/
private theorem linear_combination (g : G d R) (i : Fin (d + 1)) :
    ∃ P : MvPolynomial (Fin r) R, ∀ t (j : Fin d),
      coeff (J.power j) (translate t P) = (g * J.motion F t) i j.succ := by
  refine ⟨∑ k, g i k • map (Int.castRingHom R) (J.row F k), fun t j ↦ ?_⟩
  rw [Unitriangular.mul_apply, map_sum, coeff_sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, coeff_smul_apply, coeff_translate, hasse_map, eval_map, motion_succ]
  rfl

/-- Translating a polynomial of high order by a multiple of `z`. -/
private theorem dvd_coeff_translate {n : ℕ} {P : MvPolynomial (Fin r) R}
    (ord : ∀ u ∈ P.support, n ≤ u.degree)
    {v : Fin r → R} {z : R} (hv : ∀ i, z ∣ v i) (u : Multi r) :
    z ^ (n - u.degree) ∣ coeff u (translate v P) := by
  rw [coeff_translate, (hasse u P).as_sum, map_sum]
  refine Finset.dvd_sum fun m hm ↦ ?_
  have hdeg : n - u.degree ≤ m.degree := by
    rw [Nat.sub_le_iff_le_add, ← map_add]
    exact ord _ (mem_support_of_mem_support_hasse hm)
  rw [eval_monomial]
  apply dvd_mul_of_dvd_right
  apply (pow_dvd_pow z hdeg).trans
  rw [Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ pow_dvd_pow_of_dvd (hv i) _

theorem dvd_motion {t t' : Fin r → R} {z : R} (ht : ∀ k, z ∣ t' k - t k)
    (i j : Fin (d + 1)) :
    z ^ ((J.wt j).val - (J.wt i).val) ∣ ((J.motion F t)⁻¹ * J.motion F t') i j := by
  obtain ⟨P, hP⟩ := J.linear_combination F (J.motion F t)⁻¹ i
  have ord : ∀ u ∈ (translate t P).support, s - (J.wt i).val ≤ u.degree := by
    intro u hu
    by_contra! hsmall
    obtain ⟨k, rfl⟩ := J.cover u (by omega)
    have hne : i ≠ k.succ := by
      rintro rfl
      rw [J.val_wt_succ] at hsmall
      omega
    rw [mem_support_iff] at hu
    change coeff (J.power k) (translate t P) ≠ 0 at hu
    rw [hP, inv_mul_cancel, Unitriangular.one_apply_ne hne] at hu
    exact hu rfl
  cases j using Fin.cases with
  | zero => simp
  | succ j =>
    rw [← hP, J.val_wt_succ, Nat.sub_right_comm]
    have step := dvd_coeff_translate (v := t' - t) ord ht (J.power j)
    rwa [translate_translate, sub_add_cancel] at step

/-- Adding a polynomial with prescribed constant jet adds only to the
central entry of the motion. -/
theorem motion_add [NeZero d] (t : Fin r → R)
    {f : MvPolynomial (Fin r) ℤ} {y : R}
    (h : ∀ u : Multi r, u.degree < s →
      eval₂Hom (Int.castRingHom R) t (hasse u f) = if u = 0 then y else 0) :
    J.motion (F + f) t = J.motion F t * central d y := by
  have rootExt {u v : Root d} : u = v ↔ u.i = v.i ∧ u.j = v.j :=
    ⟨by rintro rfl; exact ⟨rfl, rfl⟩, fun h => Root.ext h.1 h.2⟩
  apply entry_ext
  rintro ⟨i, j, hij⟩
  cases j using Fin.cases with
  | zero => simp at hij
  | succ j =>
    rw [entry_mul_central]
    simp only [entry, motion_succ]
    cases i using Fin.cases with
    | zero =>
      rw [row_zero, row_zero, map_add, map_add, h _ (J.lt _)]
      simp [J.power_eq_zero_iff, rootExt, Root.top, eq_comm (a := j.succ)]
    | succ i =>
      simp [rootExt, Root.top, Ne.symm (Fin.succ_ne_zero i)]

theorem degree_row (i) {D : ℕ} (hD : s ≤ D) (hF : totalDegree F ≤ D) :
    (J.row F i).totalDegree ≤ D := by
  cases i using Fin.cases with
  | zero => exact hF
  | succ i =>
    rw [row_succ]
    exact (totalDegree_monomial_le ..).trans ((J.lt _).le.trans hD)

end JetIndex

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central

end
end
end
