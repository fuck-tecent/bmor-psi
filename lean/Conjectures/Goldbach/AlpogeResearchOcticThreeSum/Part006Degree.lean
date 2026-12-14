import Mathlib.NumberTheory.FunctionField
import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.Part005Orders

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.Divisor
section

/-!
# Basic divisor API
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four

open Filter

variable {F : Type} [Field F] [Algebra K F]
variable {D E : Divisor F} {P : Place F} {x y : F}

theorem deg_apply (D : Divisor F) : deg D = ∑ P ∈ D.support, D P := rfl

theorem deg_eq_sum (D : Divisor F) {s : Finset (Place F)} (h : D.support ⊆ s) :
    deg D = ∑ P ∈ s, D P :=
  Finset.sum_subset h fun _ _ hP => Finsupp.notMem_support_iff.mp hP

@[simp] theorem deg_single (P : Place F) (n : ℤ) :
    deg (Finsupp.single P n) = n := Finsupp.degree_single P n

theorem single_le_divisor (h : 0 ≤ D) {n : ℤ} :
    Finsupp.single P n ≤ D ↔ n ≤ D P := by
  refine ⟨fun le => by simpa using le P, ?_⟩
  intro le Q
  by_cases e : Q = P
  · simpa [e]
  · rw [Finsupp.single_eq_of_ne e]
    exact h Q

theorem deg_nonneg (h : 0 ≤ D) : 0 ≤ deg D := Finset.sum_nonneg fun P _ => h P

theorem deg_mono (h : D ≤ E) : deg D ≤ deg E := by
  rw [← sub_nonneg, ← map_sub]
  exact deg_nonneg (sub_nonneg.mpr h)

theorem coeff_le_deg (h : 0 ≤ D) (P : Place F) : D P ≤ deg D := by
  rw [← deg_single P (D P)]
  exact deg_mono ((single_le_divisor h).mpr le_rfl)

theorem deg_eq_zero_iff (h : 0 ≤ D) : deg D = 0 ↔ D = 0 := by
  refine ⟨fun e => le_antisymm (fun P => (coeff_le_deg h P).trans e.le) h, ?_⟩
  rintro rfl
  exact map_zero _

theorem eq_of_le_of_deg_eq (h : D ≤ E) (e : deg D = deg E) : D = E := by
  rw [← sub_eq_zero, ← map_sub] at e
  have := (deg_eq_zero_iff (sub_nonneg.mpr h)).mp (by rwa [← neg_sub, map_neg, neg_eq_zero])
  exact (sub_eq_zero.mp this).symm

theorem deg_strictMono : StrictMono (deg (F := F)) :=
  fun _ _ h => lt_of_le_of_ne (deg_mono h.le) fun e => h.ne (eq_of_le_of_deg_eq h.le e)

theorem support_card_le_deg (h : 0 ≤ D) : (D.support.card : ℤ) ≤ deg D := by
  calc
    _ = ∑ _P ∈ D.support, (1 : ℤ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun P hp =>
      Int.add_one_le_iff.mpr (lt_of_le_of_ne' (h P) (Finsupp.mem_support_iff.mp hp))

theorem exists_coeff_pos (h : 0 < deg D) : ∃ P, 0 < D P := by
  by_contra! hn
  have hle : D ≤ 0 := hn
  exact (not_lt.mpr (by simpa using deg_mono hle)) h

theorem divisor_nonneg_induction {M : Divisor F → Prop} (zero : M 0)
    (add : ∀ D, 0 ≤ D → M D → ∀ P, M (D + Finsupp.single P 1)) :
    ∀ D, 0 ≤ D → M D := by
  intro D
  induction D using (measure (fun D : Divisor F => (deg D).toNat)).wf.induction with
  | h D ih =>
    intro hD
    rcases (deg_nonneg hD).eq_or_lt with he | hp
    · rwa [(deg_eq_zero_iff hD).mp he.symm]
    obtain ⟨P, hP⟩ := exists_coeff_pos hp
    let E := D - Finsupp.single P 1
    have hE : 0 ≤ E := sub_nonneg.mpr ((single_le_divisor hD).mpr (by omega))
    have lt : (deg E).toNat < (deg D).toNat := by
      rw [show deg E = _ from map_sub .., deg_single]
      omega
    simpa only [E, sub_add_cancel] using add E hE (ih E lt hE) P

theorem poles_nonneg (x : F) : 0 ≤ poles x := le_sup_right

theorem deg_poles (x : F) : deg (poles x) = fdeg x :=
  (Int.toNat_of_nonneg (deg_nonneg (poles_nonneg _))).symm

variable [FinitenessOfSupport] [IsCurve F]

theorem eventually_ord_eq_zero (x : F) : ∀ᶠ P : Place F in cofinite, P.ord x = 0 :=
  FinitenessOfSupport.finite x

theorem eventually_reg (x : F) : ∀ᶠ P : Place F in cofinite, P.Reg x :=
  (eventually_ord_eq_zero x).mono fun _ h => h.ge

theorem eventually_res_ne_zero (hx : x ≠ 0) :
    ∀ᶠ P : Place F in cofinite, P.res x ≠ 0 :=
  (eventually_ord_eq_zero x).mono fun P h => P.res_ne_zero_iff.mpr ⟨hx,h⟩

@[simp] theorem divs_apply (x : F) (P : Place F) : divs x P = P.ord x :=
  Classical.epsilon_spec (p := fun D : Divisor F => ∀ P, D P = P.ord x)
    ⟨Finsupp.ofSupportFinite _ (FinitenessOfSupport.finite x), fun _ => rfl⟩ P

@[simp] theorem divs_algebraMap (a : K) :
    divs (algebraMap K F a) = 0 := Finsupp.ext fun _ => by simp

@[simp] theorem divs_zero : divs (0 : F) = 0 := by simpa using divs_algebraMap (F := F) 0

@[simp] theorem divs_one : divs (1 : F) = 0 := by simpa using divs_algebraMap (F := F) 1

theorem divs_mul (hx : x ≠ 0) (hy : y ≠ 0) : divs (x * y) = divs x + divs y :=
  Finsupp.ext fun _ => by simp [Place.ord_mul _ hx hy]

@[simp] theorem divs_neg (x : F) : divs (-x) = divs x :=
  Finsupp.ext fun _ => by simp

@[simp] theorem divs_inv (x : F) : divs x⁻¹ = -divs x :=
  Finsupp.ext fun _ => by simp

theorem divs_div (hx : x ≠ 0) (hy : y ≠ 0) : divs (x / y) = divs x - divs y := by
  rw [div_eq_mul_inv, divs_mul hx (inv_ne_zero hy), divs_inv, sub_eq_add_neg]

theorem divs_pow (x : F) (n : ℕ) : divs (x ^ n) = n • divs x :=
  Finsupp.ext fun _ => by simp [Place.ord_pow]

theorem divs_zpow (x : F) (n : ℤ) : divs (x ^ n) = n • divs x :=
  Finsupp.ext fun _ => by simp [Place.ord_zpow]

theorem poles_apply (x : F) (P : Place F) : poles x P = max (-P.ord x) 0 := by
  simp [poles]

theorem poles_apply_of_neg (h : P.ord x < 0) : poles x P = -P.ord x := by
  rw [poles_apply, max_eq_left (neg_nonneg.mpr h.le)]

@[simp] theorem poles_apply_eq_zero : poles x P = 0 ↔ P.Reg x := by
  rw [poles_apply, max_eq_right_iff, neg_nonpos]

@[simp] theorem poles_apply_pos : 0 < poles x P ↔ P.ord x < 0 := by
  simp [poles_apply]

@[simp] theorem poles_algebraMap (a : K) : poles (algebraMap K F a) = 0 := by simp [poles]

@[simp] theorem poles_zero : poles (0 : F) = 0 := by simp [poles]

@[simp] theorem poles_one : poles (1 : F) = 0 := by simp [poles]

@[simp] theorem poles_neg (x : F) : poles (-x) = poles x := by simp [poles]

theorem poles_inv (x : F) : poles x⁻¹ = poles x + divs x := by
  simp [poles, sup_add, sup_comm]

omit [FinitenessOfSupport] [IsCurve F] in
theorem poles_le_iff (hD : 0 ≤ D) : poles x ≤ D ↔ - divs x ≤ D := by
  simp [poles, hD]

theorem poles_add_le (x y : F) : poles (x + y) ≤ poles x ⊔ poles y := by
  have h : 0 ≤ poles x ⊔ poles y := (poles_nonneg x).trans le_sup_left
  by_cases hxy : x + y = 0
  · simpa [hxy]
  rw [poles_le_iff h]
  intro P
  rw [Finsupp.neg_apply, divs_apply, Finsupp.sup_apply, poles_apply, poles_apply]
  have := P.min_ord_le hxy
  omega

theorem poles_mul_le (x y : F) : poles (x * y) ≤ poles x + poles y := by
  have h := add_nonneg (poles_nonneg x) (poles_nonneg y)
  by_cases hxy : x * y = 0
  · simpa [hxy]
  obtain ⟨hx, hy⟩ := mul_ne_zero_iff.mp hxy
  rw [poles_le_iff h, divs_mul hx hy, neg_add]
  exact add_le_add le_sup_left le_sup_left

@[simp] theorem poles_add_C (x : F) (a : K) :
    poles (x + algebraMap K F a) = poles x := by
  have le (y : F) (b : K) : poles (y + algebraMap K F b) ≤ poles y :=
    (poles_add_le y (algebraMap K F b)).trans (sup_le le_rfl (by rw [poles_algebraMap]; exact poles_nonneg _))
  refine le_antisymm (le x a) ?_
  simpa using le (x + algebraMap K F a) (-a)

@[simp] theorem poles_sub_C (x : F) (a : K) :
    poles (x - algebraMap K F a) = poles x := by
  rw [sub_eq_add_neg, ← map_neg, poles_add_C]

theorem poles_C_mul {a : K} (ha : a ≠ 0) (x : F) :
    poles (algebraMap K F a * x) = poles x :=
  Finsupp.ext fun P => by simp [poles_apply, P.ord_C_mul ha]

theorem poles_pow (x : F) (n : ℕ) : poles (x ^ n) = n • poles x :=
  Finsupp.ext fun P => by
    rw [poles_apply, P.ord_pow, Finsupp.smul_apply, poles_apply, nsmul_eq_mul,
      mul_max_of_nonneg _ _ (Int.natCast_nonneg n), mul_zero, mul_neg]

end OAI.NumberTheory.Vojta.Unbounded.Four

end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.Degree
section

/-!
# Degree of a function
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four

open IntermediateField Module

variable {F L : Type} [Field F] [Field L] [Algebra K F] [Algebra K L]
  {x y : F}

@[simp] theorem not_nonconstant_iff :
    ¬Nonconstant x ↔ ∃ a, algebraMap K F a = x := not_not

theorem nonconstant_iff_transcendental : Nonconstant x ↔ Transcendental K x := by
  rw [Transcendental, ← mem_algebraicClosure_iff,
    (algebraicClosure K F).eq_bot_of_isAlgClosed_of_isAlgebraic]
  rfl

theorem Nonconstant.transcendental (hx : Nonconstant x) : Transcendental K x :=
  nonconstant_iff_transcendental.mp hx

theorem Nonconstant.ne (hx : Nonconstant x) (a : K) : x ≠ algebraMap K F a :=
  fun h => hx ⟨a, h.symm⟩

theorem Nonconstant.ne_zero (hx : Nonconstant x) : x ≠ 0 := by simpa using hx.ne 0

theorem Nonconstant.sub_algebraMap (hx : Nonconstant x) (a : K) :
    Nonconstant (x - algebraMap K F a) := by
  rintro ⟨b, hb⟩
  exact hx ⟨b + a, by rw [map_add, hb, sub_add_cancel]⟩

theorem Nonconstant.inv (hx : Nonconstant x) : Nonconstant x⁻¹ := by
  rintro ⟨a, ha⟩
  exact hx ⟨a⁻¹, by rw [map_inv₀, ha, inv_inv]⟩

theorem nonconstant_map_iff (φ : F →ₐ[K] L) :
    Nonconstant (φ x) ↔ Nonconstant x := by
  refine not_congr (exists_congr fun a => ?_)
  rw [← φ.commutes]
  exact φ.injective.eq_iff

theorem Nonconstant.map (hx : Nonconstant x) (φ : F →ₐ[K] L) : Nonconstant (φ x) :=
  (nonconstant_map_iff φ).mpr hx

theorem Place.nonconstant_of_ord_ne (P : Place F) (h : P.ord x ≠ 0) :
    Nonconstant x := by
  rintro ⟨a, rfl⟩
  exact h (P.ord_algebraMap a)

variable [IsCurve F]

theorem exists_nonconstant (F : Type) [Field F] [Algebra K F] [IsCurve F] :
    ∃ x : F, Nonconstant x := by
  obtain ⟨x, hx, -⟩ := IsCurve.exists_nonconstant_finite (F := F)
  exact ⟨x, hx⟩

theorem Nonconstant.finite (hx : Nonconstant x) : Module.Finite K⟮x⟯ F := by
  obtain ⟨y, hy, fin⟩ := IsCurve.exists_nonconstant_finite (F := F)
  let e := RatFunc.algEquivOfTranscendental y hy.transcendental
  let f := K⟮y⟯.val.comp e.toAlgHom
  let := f.toRingHom.toAlgebra
  have : IsScalarTower K (RatFunc K) F := .of_algebraMap_eq fun a => (f.commutes a).symm
  have : FunctionField K F := RingHom.Finite.comp
    (RingHom.finite_algebraMap.mpr fin)
    (RingHom.Finite.of_surjective e.toAlgHom.toRingHom e.surjective)
  exact FunctionField.finiteDimensional_of_adjoin_transcendental hx.transcendental

variable [DivisorTheory]

theorem Nonconstant.fdeg_pos (hx : Nonconstant x) : 0 < fdeg x := by
  have := hx.finite
  rw [hx.fdeg_eq]
  exact finrank_pos

@[simp] theorem fdeg_algebraMap (a : K) : fdeg (algebraMap K F a) = 0 := by simp [fdeg]
@[simp] theorem fdeg_zero : fdeg (0 : F) = 0 := by simp [fdeg]
@[simp] theorem fdeg_one : fdeg (1 : F) = 0 := by simp [fdeg]
@[simp] theorem fdeg_neg (x : F) : fdeg (-x) = fdeg x := by simp [fdeg]

theorem fdeg_pos_iff : 0 < fdeg x ↔ Nonconstant x :=
  ⟨fun h => by rintro ⟨a, rfl⟩; simp at h, Nonconstant.fdeg_pos⟩

@[simp] theorem fdeg_inv (x : F) : fdeg x⁻¹ = fdeg x := by
  by_cases hx : Nonconstant x
  · have le (z : F) : K⟮z⁻¹⟯ ≤ K⟮z⟯ :=
      adjoin_simple_le_iff.mpr (K⟮z⟯.inv_mem (mem_adjoin_simple_self K z))
    have he : K⟮x⁻¹⟯ = K⟮x⟯ := le_antisymm (le x) (by simpa using le x⁻¹)
    rw [hx.inv.fdeg_eq, hx.fdeg_eq, he]
  · obtain ⟨a, rfl⟩ := not_nonconstant_iff.mp hx
    rw [← map_inv₀, fdeg_algebraMap, fdeg_algebraMap]

/-- Product formula on the curve. -/
@[simp] theorem deg_divs (x : F) : deg (divs x) = 0 := by
  have h := deg_poles x⁻¹
  rw [poles_inv, map_add, deg_poles, fdeg_inv] at h
  exact add_eq_left.mp h

theorem Nonconstant.exists_pole (hx : Nonconstant x) : ∃ P : Place F, P.ord x < 0 := by
  have : 0 < deg (poles x) := by rw [deg_poles]; exact_mod_cast hx.fdeg_pos
  simpa only [poles_apply_pos] using exists_coeff_pos this

theorem Nonconstant.exists_zero (hx : Nonconstant x) : ∃ P : Place F, 0 < P.ord x := by
  simpa using hx.inv.exists_pole

theorem constant_of_reg (h : ∀ P : Place F, P.Reg x) :
    ∃ a, algebraMap K F a = x := by
  by_contra hn
  obtain ⟨P, hp⟩ := Nonconstant.exists_pole hn
  exact hp.not_ge (h P)

theorem nonempty_place (F : Type) [Field F] [Algebra K F] [IsCurve F] :
    Nonempty (Place F) := by
  obtain ⟨x, hx⟩ := exists_nonconstant F
  obtain ⟨P, -⟩ := hx.exists_pole
  exact ⟨P⟩

theorem fdeg_eq_one_iff (hx : Nonconstant x) :
    fdeg x = 1 ↔ K⟮x⟯ = ⊤ := by rw [hx.fdeg_eq, finrank_eq_one_iff_eq_top]

variable [IsCurve L]

theorem fdeg_algebraMap_curve [Algebra F L] [IsScalarTower K F L] (x : F) :
    fdeg (algebraMap F L x) = fdeg x * finrank F L := by
  let φ : F →ₐ[K] L := IsScalarTower.toAlgHom K F L
  change fdeg (φ x) = _
  by_cases hx : Nonconstant x
  · rw [(hx.map φ).fdeg_eq, hx.fdeg_eq, finrank_mul_finrank]
    have h : K⟮φ x⟯ = K⟮x⟯.map φ := by rw [adjoin_map, Set.image_singleton]
    rw [h]
    exact (Algebra.finrank_eq_of_equiv_equiv (K⟮x⟯.equivMap φ).toRingEquiv
      (RingEquiv.refl L) rfl).symm
  · obtain ⟨a, rfl⟩ := not_nonconstant_iff.mp hx
    simp

theorem surjective_of_fdeg_le (φ : F →ₐ[K] L) (hx : Nonconstant x)
    (h : fdeg (φ x) ≤ fdeg x) : Function.Surjective φ := by
  let : Algebra F L := φ.toRingHom.toAlgebra
  have : IsScalarTower K F L := .of_algebraMap_eq fun _ => (φ.commutes _).symm
  have hp := (hx.map φ).fdeg_pos
  have he : fdeg (φ x) = fdeg x * finrank F L := fdeg_algebraMap_curve x
  have hr : finrank F L = 1 := by
    rw [he] at h hp
    exact le_antisymm ((Nat.mul_le_mul_left_iff hx.fdeg_pos).mp (by simpa))
      (Nat.pos_of_mul_pos_left hp)
  exact (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hr).2

end OAI.NumberTheory.Vojta.Unbounded.Four

end
end
end
