import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.LinearProofs
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part076Bounds

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PeriodRelations.Specialization.Polydisc.Slice
/-!
# Extraction to one bounded-degree small equation

For high index in LW. We select small factors, eliminate by discriminant,
and recurse to get a nonconstant integral equation with degree bounded
independently of the indices and scales.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Specialization.Polydisc
/- The scale inequalities below use the explicit linear combination proofs
of Arith.LiftBounds. Each final equality checks cancellation by arithmetic. -/
open OAI.NumberTheory.Transcendence.Arith.LiftBounds
open OAI.NumberTheory.Transcendence.Arith.LiftBounds.Pack

open scoped Classical
open MvPolynomial

variable {ι R S : Type*} [CommRing R] [CommRing S]

abbrev Rest (e : ι) := {i // i ≠ e}

lemma card_rest [Finite ι] (e : ι) : Nat.card (Rest e) + 1 = Nat.card ι := by
  let := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Fintype.card_option,
    Fintype.card_congr (Equiv.optionSubtypeNe e)]

/-- Extend a vector by 0 at e. -/
def extend (e : ι) (x : Rest e → R) (i : ι) : R :=
  if h : i = e then 0 else x ⟨i,h⟩

@[simp] lemma extend_eq (e : ι) (x : Rest e → R) : extend e x e = 0 := by simp [extend]

@[simp] lemma extend_coe (e : ι) (x : Rest e → R) (i : Rest e) : extend e x i = x i := by
  simp [extend, i.prop]

lemma excl_cases (e : ι) {P : ι → Prop} (he : P e) (ho : ∀ i : Rest e, P i) (i : ι) : P i := by
  by_cases h : i = e
  · exact h.symm ▸ he
  · exact ho ⟨i,h⟩

def slice (e : ι) (v : ι → ℤ) : MvPolynomial ι R →+* Polynomial (MvPolynomial (Rest e) R) :=
  ray C (extend e X) (fun i => ↑(v i))

/-- Specialization of slice to a fiber. -/
def fiber (e : ι) (v : ι → ℤ) (f : R →+* S) (x : Rest e → S) : MvPolynomial ι R →+* Polynomial S :=
  ray f (extend e x) (fun i => ↑(v i))

def point (e : ι) (v : ι → ℤ) (x : Rest e → R) (t : R) (i : ι) : R :=
  extend e x i + v i * t

variable {T : Type*} [CommRing T]
variable (e : ι) (v : ι → ℤ) (f : R →+* S) (x : Rest e → S) (p : MvPolynomial ι R)

lemma eval_fiber (t : S) :
    (fiber e v f x p).eval t = eval₂Hom f (point e v x t) p := eval_ray ..

lemma map_fiber (g : S →+* T) :
    (fiber e v f x p).map g = fiber e v (g.comp f) (g ∘ x) p := by
  unfold fiber; rw [map_ray]; congr 2
  · funext i; simp [extend]; split <;> simp
  · ext; simp

lemma fiber_map (g : S →+* T) (y : Rest e → T) :
    fiber e v g y (map f p) = fiber e v (g.comp f) y p := ray_map ..

lemma slice_eq_fiber : slice e v p = fiber e v C X p := rfl

lemma eval_slice :
    (slice e v p).map (eval₂Hom f x) = fiber e v f x p := by
  rw [slice_eq_fiber, map_fiber]; congr 2
  · ext; simp
  · ext; simp

lemma map_slice :
    (slice e v p).map (map f) = slice e v (map f p) := by
  rw [slice_eq_fiber, map_fiber, slice_eq_fiber, fiber_map]
  congr 2 <;> ext <;> simp

lemma degree_fiber :
    (fiber e v f x p).natDegree ≤ p.totalDegree := degree_ray_le ..

lemma coeff_top_fiber (p : MvPolynomial ι ℤ) :
    (fiber e v (Int.castRingHom S) x p).coeff p.totalDegree =
      ↑(eval v (homogeneousComponent p.totalDegree p)) := by
  change (ray (algebraMap ℤ S) (extend e x) ((algebraMap ℤ S) ∘ v) p).coeff p.totalDegree = _
  rw [ray_algebraMap, Shared.LinearNormalization.coeff_line_totalDegree]
  rfl

lemma degree_coeff_slice [Nontrivial R] (i : ℕ) :
    ((slice e v p).coeff i).totalDegree ≤ p.totalDegree := by
  let L : ι → MvPolynomial (Option (Rest e)) R :=
    fun j => extend e (fun k => X (R := R) (some k)) j + C (v j : R) * X none
  have : slice e v =
      (optionEquivLeft R (Rest e)).toRingEquiv.toRingHom.comp (bind₁ L).toRingHom := by
    ext : 1
    · ext : 1; simp [slice, ray_C]
    · simp [slice, ray_X, L, extend]
      split <;> simp
  rw [this, RingHom.comp_apply]
  refine (totalDegree_coeff_optionEquivLeft_le R (Rest e) (bind₁ L p) i).trans ?_
  nth_rw 1 [← Nat.mul_one p.totalDegree]
  refine totalDegree_bind₁_le (fun j => ?_) p
  dsimp [L]
  refine (totalDegree_add ..).trans (max_le ?_ ((totalDegree_mul ..).trans ?_))
  · unfold extend; split <;> simp
  · rw [totalDegree_C]; simp

def axis (e : ι) : ι → ℤ := fun i => if i = e then 1 else 0

lemma point_axis_eq (t : S) : point e (axis e) x t e = t := by simp [point, axis]

lemma point_axis_coe (t : S) (i : Rest e) : point e (axis e) x t i = x i := by simp [point, axis, i.prop]

lemma slice_axis : slice (R := R) e (axis e) =
    ((renameEquiv R (Equiv.optionSubtypeNe e).symm).trans
      (optionEquivLeft R (Rest e))).toRingEquiv.toRingHom := by
  ext : 1
  · ext : 1; simp [slice, ray_C]
  · rename_i j
    by_cases h : j = e
    · subst j; simp [slice, ray_X, axis]
    · simp [slice, ray_X, axis, h, extend, Equiv.optionSubtypeNe_symm_apply]

lemma degree_slice_axis :
    (slice e (axis e) p).natDegree = p.degreeOf e := by
  rw [slice_axis]
  change (optionEquivLeft R (Rest e) (renameEquiv R _ p)).natDegree = _
  rw [natDegree_optionEquivLeft, renameEquiv_apply]
  simpa using degreeOf_rename_of_injective (p := p) (Equiv.optionSubtypeNe e).symm.injective e

lemma prime_slice_axis (h : Prime p) : Prime (slice e (axis e) p) := by
  rw [slice_axis]; simp only [RingEquiv.toRingHom_eq_coe]
  exact (MulEquiv.prime_iff _).mpr h

lemma degree_fiber_axis :
    (fiber e (axis e) f x p).natDegree ≤ p.degreeOf e := by
  rw [← eval_slice, ← degree_slice_axis]
  exact Polynomial.natDegree_map_le

lemma degree_det {J : Type*} [DecidableEq J] [Fintype J] (M : Matrix J J (MvPolynomial ι R))
    (d : J → ℕ) (h : ∀ i j, (M i j).totalDegree ≤ d j) :
    M.det.totalDegree ≤ ∑ j, d j := by
  rw [Matrix.det_apply]
  refine (totalDegree_finsetSum ..).trans (Finset.sup_le ?_)
  intro σ _
  have sign (u : ℤˣ) (g : MvPolynomial ι R) : (u • g).totalDegree = g.totalDegree := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  rw [sign]
  exact (totalDegree_finsetProd ..).trans (Finset.sum_le_sum fun _ _ => h ..)

lemma degree_resultant {p q : Polynomial (MvPolynomial ι R)} {d b : ℕ}
    (hp : ∀ i, (p.coeff i).totalDegree ≤ d) (hq : ∀ i, (q.coeff i).totalDegree ≤ b) (m n : ℕ) :
    (p.resultant q m n).totalDegree ≤ m*b + n*d := by
  unfold Polynomial.resultant
  refine (degree_det _ (Fin.addCases (fun _ => b) (fun _ => d)) ?_).trans ?_
  · intro i j
    induction j using Fin.addCases <;> simp [Polynomial.sylvester] <;>
      split <;> simp [hp,hq]
  · simp [Fin.sum_univ_add]

/-! ## Resultant with derivative -/

namespace Uni
open Polynomial

def rd (p : Polynomial R) (b : ℕ) : R := p.resultant (derivative p) b (b-1)

lemma map_rd (p : Polynomial R) (b : ℕ) : f (rd p b) = rd (p.map f) b := by
  rw [rd, rd, ← resultant_map_map, derivative_map]

lemma ne_rd [IsDomain R] [CharZero R] [UniqueFactorizationMonoid R] {p : Polynomial R}
    (hp : Irreducible p) (hd : p.natDegree ≠ 0) : rd p p.natDegree ≠ 0 := by
  let k := algebraMap R (FractionRing R)
  have hq : Irreducible (p.map k) := by
    let := UniqueFactorizationMonoid.toGCDMonoid R
    exact (hp.isPrimitive hd).irreducible_iff_irreducible_map_fraction_map.mp hp
  have he : (p.map k).natDegree = p.natDegree :=
    natDegree_map_eq_of_injective (IsFractionRing.injective ..) _
  suffices k (rd p p.natDegree) ≠ 0 from fun h => this (by rw [h, map_zero])
  rw [map_rd, ← he, rd, ← natDegree_derivative]
  apply resultant_ne_zero
  rw [hq.coprime_iff_not_dvd]
  intro hv
  exact (degree_derivative_lt hq.ne_zero).not_ge
    (degree_le_of_dvd hv (derivative_ne_zero.mpr (he.trans_ne hd)))

lemma taylor_rd {p : Polynomial ℂ} {b : ℕ} (hb : 2 ≤ b) (hp : p.natDegree ≤ b) (z : ℂ) :
    rd (taylor z p) b = rd p b := by
  unfold rd
  rcases hp.lt_or_eq with hd|rfl
  · rw [resultant_eq_zero_of_lt_lt, resultant_eq_zero_of_lt_lt] <;>
      simp only [natDegree_derivative, natDegree_taylor, hd] <;> omega
  · have h : taylor z (derivative p) = derivative (taylor z p) := by simp [taylor_apply, derivative_comp]
    rw [← h]; simpa only [natDegree_derivative, natDegree_taylor] using resultant_taylor p (derivative p) z

lemma bitdet {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (c : Fin n → ℝ)
    (h : ∀ i j, ‖M i j‖ ≤ ((2 : ℝ) ^ (c i : ℝ))) :
    ‖M.det‖ ≤ ((2 : ℝ) ^ (n^2 + ∑ i, c i : ℝ)) := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  apply bitsum
  · rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    have hn := card_d n
    apply le_trans (Nat.cast_le.mpr (Nat.factorial_le_pow n))
    rw [Nat.cast_pow, sq, ← bit_pow]
    gcongr; linarith
  · intro σ _
    have : ‖∏ i, M i (σ i)‖ ≤ ((2 : ℝ) ^ (∑ i, c i : ℝ)) := bitprod fun i _ => h i (σ i)
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e <;> simpa [e]

lemma bitrd_aux (p : Polynomial ℂ) (b : ℕ) (c : Fin (b+(b-1)) → ℝ)
    (h : ∀ i, ∀ j ≤ (i.1 + 1), ‖p.coeff j‖ ≤ ((2 : ℝ) ^ (c i : ℝ))) :
    ‖rd p b‖ ≤ ((2 : ℝ) ^ (8*(b:ℝ)^2 + ∑ i, c i : ℝ)) := by
  unfold rd resultant
  refine up (bitdet _ (fun i => c i + ((b+(b-1):ℕ):ℝ)) ?_) ?_
  · intro i j
    induction j using Fin.addCases <;> simp [sylvester] <;> split
    · rw [coeff_derivative]
      refine bitmul (h i _ (by omega)) ?_
      rename_i j _
      have : ‖((↑(i.1-j.1):ℂ) + 1)‖ ≤ ((2 : ℝ) ^ ((i.1-j.1:ℕ) : ℝ)) := by
        rw [← Nat.cast_add_one, Complex.norm_natCast, Nat.cast_add_one]
        exact card_d _
      apply up this
      norm_cast; omega
    · simpa using (bit_pos _).le
    · exact up (h i _ (by omega)) (le_add_of_nonneg_right (by positivity))
    · simpa using (bit_pos _).le
  · rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    have : ((b+(b-1):ℕ):ℝ) ≤ 2*b := by exact_mod_cast (show b+(b-1) ≤ 2*b by omega)
    nlinarith

lemma bitrd {p : Polynomial ℂ} {b k : ℕ} {A B : ℝ} (hA : 0 ≤ A) (hk : k ≤ b)
    (hu : Bound p 0 A) (hs : k ≠ 0 → ∀ j ≤ k, ‖p.coeff j‖ ≤ ((2 : ℝ) ^ (-B : ℝ))) :
    ‖rd p b‖ ≤ ((2 : ℝ) ^ (8*b^2 + 2*b*A - k*B : ℝ)) := by
  refine up (bitrd_aux p b (fun i => A - if i.1 < k then B else 0) ?_) ?_
  · intro i j hj
    split
    · exact up (hs (by omega) j (by omega)) (by linarith)
    · simpa using hu.coeff j
  · rw [Finset.sum_sub_distrib, Fin.sum_univ_eq_sum_range (fun i => if i < k then B else 0),
      ← Finset.sum_filter]
    have : {i ∈ Finset.range (b+(b-1)) | i < k} = Finset.range k := by
      ext; simp; omega
    rw [this]
    simp
    have : ((b-1:ℕ):ℝ) ≤ b := Nat.cast_le.mpr (by omega)
    nlinarith

lemma bitrd0 {p : Polynomial ℂ} (b : ℕ) {A : ℝ} (hA : 0 ≤ A) (hu : Bound p 0 A) :
    ‖rd p b‖ ≤ ((2 : ℝ) ^ (8*b^2 + 2*b*A : ℝ)) := by
  simpa using bitrd (B := 0) hA (Nat.zero_le b) hu (by simp)

end Uni

def elim (e : ι) (p : MvPolynomial ι ℤ) : MvPolynomial (Rest e) ℤ :=
  Uni.rd (slice e (axis e) p) (p.degreeOf e)

section
variable {p : MvPolynomial ι ℤ}

lemma ne_elim (hp : Prime p) (hd : p.degreeOf e ≠ 0) : elim e p ≠ 0 := by
  rw [elim, ← degree_slice_axis]
  exact Uni.ne_rd (prime_slice_axis e p hp).irreducible (by rwa [degree_slice_axis])

lemma eval_elim (x : Rest e → ℂ) :
    eval₂Hom ic x (elim e p) = Uni.rd (fiber e (axis e) ic x p) (p.degreeOf e) := by
  rw [elim, Uni.map_rd, eval_slice]

lemma degree_elim : (elim e p).totalDegree ≤ 2*p.totalDegree^2 := by
  apply (degree_resultant (degree_coeff_slice e (axis e) p) (b := p.totalDegree) ?_ _ _).trans
  · have hb := degreeOf_le_totalDegree p e
    have h : p.degreeOf e - 1 ≤ p.totalDegree := by omega
    nlinarith
  · intro i
    rw [Polynomial.coeff_derivative, ← Nat.cast_add_one]
    refine (totalDegree_mul ..).trans ?_
    rw [← map_natCast (C (R := ℤ)), totalDegree_C, Nat.add_zero]
    apply degree_coeff_slice

lemma Bound.axis {z : ι → ℂ} {r A : ℝ} (h : Bound ic p z r A)
    {x : Rest e → ℂ} (hx : Disc (z ∘ Subtype.val) r x) :
    Uni.Bound (Polynomial.taylor (z e) (fiber e (axis e) ic x p)) r A := by
  intro t ht
  rw [Polynomial.taylor_eval, eval_fiber]
  apply h
  refine excl_cases e ?_ ?_
  · simpa [point_axis_eq]
  · intro i; rw [point_axis_coe]; exact hx i

variable {z : ι → ℂ} {D P W : ℝ}

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 1024 in
lemma elim_step (hd : 1000 ≤ D) (hp : 1 ≤ P) (hw : D^100*P ≤ W) (hz : Short (W/D^100) z)
    (h : Fitted D P W z p) (hbig : D^10 ≤ p.totalDegree)
    (he : (p.totalDegree : ℝ) ≤ D * p.degreeOf e) :
    ExtractIn (D^20) P W (p.totalDegree^2 : ℝ) (z ∘ Subtype.val) (elim e p) := by
  have h2 : 2 ≤ p.degreeOf e := by exact (let waa := @Rules.L true 2;
        let wab := stack (@Rules.Scale.K true 5 1) (stack (@Rules.Scale.K true 125 1) (stack (@Rules.Scale.K true 2
            1) (stack (@Rules.Scale.K true 1000 1) (stack (@Rules.L true ((Nat.cast p.totalDegree : ℝ))) (stack
            (@Rules.L true 1000) (stack (@Rules.L true ((Nat.cast (degreeOf e p) : ℝ))) (stack (@Rules.L true (D *
            (Nat.cast (degreeOf e p) : ℝ))) (stack (@Rules.L true D) (stack (@Rules.L true (D ^ 10)) (stack
            ((Nat.cast (degreeOf e p) : ℝ)) (stack waa (stack 2 (stack 1 (@Pack.Slots.nil 71905292))))))))))))));
        let wac := step (start wab);
        let wad := step (step wac);
        let wae := step (step wad);
        let waf := step (step wae);
        let wag := step (step waf);
        let wah := step (step wag);
        let wai := step (step wah);
        let waj := @Rules.one_rule;
        let wak := (@Rules.npowLit true D 10 rfl).2;
        let wal := @Rules.Scale.nat 1000;
        let wam := plusW (step waf);
        let wan := stack 1000 (stack 1 (@Pack.Slots.nil 4004));
        let wao := Pack.Env.mk 4004 (Pack.up 4004 (Pack.up 4004 1)) wan;
        let wap := step (start wan);
        let waq := endLT (Pack.zeroP wao) (minusW (start wan)) 0 (sumW (mulW 999 (testLT (Pack.zeroM wao) (plusW
            wap) waj)) (testRev (sM 1000 (minusW wap)) (plusW (start wan)) (@Rules.Scale.linear 1000 1 false 1000 0
            wal))) rfl;
        let war := @RealTerm.zero;
        let was := wak.1 (@chainSW war 1000 D waq hd);
        let wat := @chainSW war (D ^ 10) ((Nat.cast p.totalDegree : ℝ)) was hbig;
        Classical.byContradiction (fun hB390 => endW (sumW (sumW (sumW (testLT (sM 65536 (minusW (step wae))) (aP
            (plusW (step wag)) (sP 1048576 (plusW wai))) (((@Rules.log_rules true ((Nat.cast (degreeOf e p) :
            ℝ))).2).1 ((@Rules.nat_rules (degreeOf e p)).1))) (sumW (mulW 4826622 (testLT (Pack.zeroM (Pack.Env.mk
            71905292 (Pack.up 71905292 (Pack.up 71905292 (Pack.up 71905292 (Pack.up 71905292 (Pack.up 71905292
            (Pack.up 71905292 (Pack.up 71905292 (Pack.up 71905292 (Pack.up 71905292 (Pack.up 71905292 (Pack.up
            71905292 (Pack.up 71905292 (Pack.up 71905292 (Pack.up 71905292 1)))))))))))))) wab)) (plusW wai) waj))
            (testLE (aM (minusW (step wag)) (minusW wai)) (plusW (step wah)) ((@Asym.natNLe 2 (degreeOf e p)
            hB390).2)))) (sumW (sumW (testEq (minusW (step wah)) (sP 2 (plusW wai)) (@Rules.Scale.linear 2 1 false 2
            0 (@Rules.Scale.nat 2))) (mulW 5875199 (testRev (minusW wai) (plusW wah) (@Rules.Scale.linear waa 1
            false 1 0 @Rules.Scale.logTwo)))) (sumW (mulW 65535 (testRev (sM 10 (minusW (step waf))) (plusW wag)
            wak.2.1)) (mulW 589823 (testRev (minusW wad) (plusW wae) (@Rules.Scale.liftUnit true 1000 false 1000 1
            wal)))))) (sumW (sumW (sumW (mulW 589823 (testRev (aM (sM 3 (minusW (step wac))) (minusW wac)) (plusW
            wad) (@Rules.Scale.Kproduct true 1000 3 2 125 rfl rfl))) (mulW 1769471 (testRev (minusW wah) (plusW
            (step wac)) (@Rules.Scale.K2 true)))) (sumW (mulW 589823 (testRev (sM 3 (minusW (start wab))) (plusW
            wac) (@Rules.Scale.Kpower true 125 3 5 rfl))) (mulW 6911 (testLE (sM 594 (minusW wah)) (sP 256 (plusW
            (start wab))) ((@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1))))) (sumW (sumW (mulW 589823 (testLE
            (minusW wae) wam (@liftLe true 1000 D hd waq))) (mulW 65535 (testLE (minusW wag) (plusW (step wad))
            (@liftLe true (D ^ 10) ((Nat.cast p.totalDegree : ℝ)) hbig was)))) (sumW (mulW 65535 (testLE (minusW
            (step wad)) (plusW waf) (@liftLe true ((Nat.cast p.totalDegree : ℝ)) (D * (Nat.cast (degreeOf e p) : ℝ))
            he wat))) (mulW 65535 (testEq (minusW waf) (aP wam (plusW (step wae))) ((((((((((((@Rules.mul_rules true
            D ((Nat.cast (degreeOf e p) : ℝ))).2).2).2).2).2).2).2).2).2).2).1 (@chainSW war ((Nat.cast
            p.totalDegree : ℝ)) (D * (Nat.cast (degreeOf e p) : ℝ)) wat he)))))))) rfl))
  have hl : (p.degreeOf e : ℝ) ≤ p.totalDegree := Nat.cast_le.mpr (degreeOf_le_totalDegree ..)
  refine ⟨ne_elim e h.prime (by omega), ?_, ?_, ?_⟩
  · exact (let waa := @Rules.L true 2;
        let wab := stack (@Rules.Scale.K true 5 1) (stack (@Rules.Scale.K true 125 1) (stack (@Rules.Scale.K true 2
            1) (stack (@Rules.Scale.K true 1000 1) (stack (@Rules.L true ((Nat.cast (p.totalDegree ^ 2) : ℝ)))
            (stack (@Rules.L true ((Nat.cast 2 : ℝ) * (Nat.cast (p.totalDegree ^ 2) : ℝ))) (stack (@Rules.L true
            1000) (stack (@Rules.L true ((Nat.cast (2 * p.totalDegree ^ 2) : ℝ))) (stack (@Rules.L true ((Nat.cast
            (elim e p).totalDegree : ℝ))) (stack (@Rules.L true D) (stack (@Rules.L true ((Nat.cast p.totalDegree :
            ℝ) ^ 2)) (stack (@Rules.L true (D ^ 20)) (stack (@Rules.L true (D ^ 20 * (Nat.cast p.totalDegree : ℝ) ^
            2)) (stack waa (stack 1 (@Pack.Slots.nil 154480)))))))))))))));
        let wac := step (start wab);
        let wad := step (step wac);
        let wae := step (step wad);
        let waf := step (step wae);
        let wag := @Asym.natLe ((elim e p).totalDegree) (2 * p.totalDegree ^ 2) (degree_elim e);
        let wah := @RealTerm.zero;
        let wai := @Rules.mul_rules true (D ^ 20) ((Nat.cast p.totalDegree : ℝ) ^ 2);
        let waj := step (step waf);
        let wak := step (step waj);
        let wal := step (step wak);
        let wam := @Rules.one_rule;
        let wan := @Rules.nat_mul 2 (p.totalDegree ^ 2);
        let wao := (@Rules.npowLit true D 20 rfl).2;
        let wap := @Rules.nat_pow p.totalDegree 2;
        let waq := @Rules.Scale.nat 1000;
        let war := plusW (step wac);
        let was := stack 1000 (stack 1 (@Pack.Slots.nil 4004));
        let wat := Pack.Env.mk 4004 (Pack.up 4004 (Pack.up 4004 1)) was;
        let wau := step (start was);
        let wav := endLT (Pack.zeroP wat) (minusW (start was)) 0 (sumW (mulW 999 (testLT (Pack.zeroM wat) (plusW
            wau) wam)) (testRev (sM 1000 (minusW wau)) (plusW (start was)) (@Rules.Scale.linear 1000 1 false 1000 0
            waq))) rfl;
        let waw := @Rules.Scale.left ((Nat.cast 2 : ℝ)) ((Nat.cast (p.totalDegree ^ 2) : ℝ)) false 2 1
            (@Rules.Scale.nat 2);
        let wax := stack ((Nat.cast (p.totalDegree ^ 2) : ℝ)) (stack ((Nat.cast 2 : ℝ) * (Nat.cast (p.totalDegree ^
            2) : ℝ)) (@Pack.Slots.nil 12));
        let way := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 1)) wax;
        let waz := step (start wax);
        Classical.byContradiction (fun hB453 =>
        let waA := @Asym.realNLe ((Nat.cast (elim e p).totalDegree : ℝ)) (D ^ 20 * (Nat.cast p.totalDegree : ℝ) ^ 2)
            hB453;
        let waB := @chainWS wah (D ^ 20 * (Nat.cast p.totalDegree : ℝ) ^ 2) ((Nat.cast (elim e p).totalDegree : ℝ))
            (wai.2.2.2.2.1 ((@Rules.powEvenRules D 20 (@Rules.powEven 10)).1) ((@Rules.powEvenRules ((Nat.cast
            p.totalDegree : ℝ)) 2 (@Rules.powEven 1)).1)) waA;
        let waC := endLT (Pack.zeroP way) (minusW (start wax)) 1 (sumW (testLT (Pack.zeroM way) (plusW waz)
            (@chainSW wah ((Nat.cast (2 * p.totalDegree ^ 2) : ℝ)) ((Nat.cast 2 : ℝ) * (Nat.cast (p.totalDegree ^ 2)
            : ℝ)) (@chainSW wah ((Nat.cast (elim e p).totalDegree : ℝ)) ((Nat.cast (2 * p.totalDegree ^ 2) : ℝ)) waB
            wag) (@RealTerm.eqLe ((Nat.cast (2 * p.totalDegree ^ 2) : ℝ)) ((Nat.cast 2 : ℝ) * (Nat.cast
            (p.totalDegree ^ 2) : ℝ)) wan))) (testEq (minusW waz) (sP 2 (plusW (start wax))) (@Rules.Scale.linear
            ((Nat.cast 2 : ℝ) * (Nat.cast (p.totalDegree ^ 2) : ℝ)) ((Nat.cast (p.totalDegree ^ 2) : ℝ)) false 2 0
            waw))) rfl;
        let waD := wai.1 (wao.1 (@chainSW wah 1000 D wav hd)) (@chainSW wah ((Nat.cast (p.totalDegree ^ 2) : ℝ))
            ((Nat.cast p.totalDegree : ℝ) ^ 2) waC (@RealTerm.eqLe ((Nat.cast (p.totalDegree ^ 2) : ℝ)) ((Nat.cast
            p.totalDegree : ℝ) ^ 2) wap));
        endW (sumW (sumW (sumW (mulW 63 (testLE (minusW (step waf)) (plusW waf) (@liftLe true ((Nat.cast (elim e
            p).totalDegree : ℝ)) ((Nat.cast (2 * p.totalDegree ^ 2) : ℝ)) wag waB))) (sumW (mulW 12685 (testLT
            (Pack.zeroM (Pack.Env.mk 154480 (Pack.up 154480 (Pack.up 154480 (Pack.up 154480 (Pack.up 154480 (Pack.up
            154480 (Pack.up 154480 (Pack.up 154480 (Pack.up 154480 (Pack.up 154480 (Pack.up 154480 (Pack.up 154480
            (Pack.up 154480 (Pack.up 154480 (Pack.up 154480 (Pack.up 154480 1))))))))))))))) wab)) (plusW (step
            wal)) wam)) (mulW 12685 (testRev (minusW (step wal)) (plusW wal) (@Rules.Scale.linear waa 1 false 1 0
            @Rules.Scale.logTwo))))) (sumW (sumW (mulW 63 (testEq (minusW waf) (plusW wae) (@Rules.compareEq true
            ((Nat.cast (2 * p.totalDegree ^ 2) : ℝ)) ((Nat.cast 2 : ℝ) * (Nat.cast (p.totalDegree ^ 2) : ℝ)) wan)))
            (mulW 63 (testRev (sM 20 (minusW waj)) (plusW wak) wao.2.1))) (sumW (mulW 63 (testEq (minusW (step wad))
            (plusW (step waj)) (@Rules.compareEq true ((Nat.cast (p.totalDegree ^ 2) : ℝ)) ((Nat.cast p.totalDegree
            : ℝ) ^ 2) wap))) (mulW 1279 (testRev (minusW wad) (plusW (step wae)) (@Rules.Scale.liftUnit true 1000
            false 1000 1 waq)))))) (sumW (sumW (sumW (mulW 1279 (testRev (aM (sM 3 (minusW (step wac))) (minusW
            wac)) (plusW wad) (@Rules.Scale.Kproduct true 1000 3 2 125 rfl rfl))) (mulW 3775 (testRev (minusW wal)
            war (@Rules.Scale.K2 true)))) (sumW (mulW 1279 (testRev (sM 3 (minusW (start wab))) (plusW wac)
            (@Rules.Scale.Kpower true 125 3 5 rfl))) (mulW 14 (testLE (sM 594 (minusW wal)) (sP 256 (plusW (start
            wab))) ((@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1))))) (sumW (sumW (mulW 1279 (testLE (minusW
            (step wae)) (plusW waj) (@liftLe true 1000 D hd wav))) (mulW 63 (testEq (minusW wae) (aP (plusW (step
            wad)) war) ((@Rules.Scale.lift true ((Nat.cast 2 : ℝ) * (Nat.cast (p.totalDegree ^ 2) : ℝ)) ((Nat.cast
            (p.totalDegree ^ 2) : ℝ)) false 2 1 waw rfl).1 waC)))) (sumW (mulW 63 (testLT (minusW (step wak)) (plusW
            (step waf)) (@liftLt true (D ^ 20 * (Nat.cast p.totalDegree : ℝ) ^ 2) ((Nat.cast (elim e p).totalDegree
            : ℝ)) waA waD))) (mulW 63 (testRev (aM (minusW wak) (minusW (step waj))) (plusW (step wak))
            (wai.2.2.2.2.2.2.2.2.2.2.1 waD))))))) rfl))
  · intro x hx
    rw [eval_elim]
    have hu := h.unit.axis e hx
    simp only [Pi.zero_apply, Polynomial.taylor_zero] at hu
    apply up (Uni.bitrd0 _ (by exact (let waa := stack (D ^ 10 * (Nat.cast p.totalDegree : ℝ)) (@Pack.Slots.nil 4);
          let wab := Pack.Env.mk 4 (Pack.up 4 1) waa;
          let wac := @RealTerm.zero;
          let wad := @RealTerm.le wac (D ^ 10 * (Nat.cast p.totalDegree : ℝ));
          Classical.byContradiction (fun hB88 => endW (sumW (testLT (minusW (start waa)) (Pack.zeroP wab)
              (@RealTerm.notLe wac (D ^ 10 * (Nat.cast p.totalDegree : ℝ)) (@revLe wad wac (D ^ 10 * (Nat.cast
              p.totalDegree : ℝ) * P) (@skipGuard wad (@RealTerm.le wac P) (@RealTerm.le wac (D ^ 10 * (Nat.cast
              p.totalDegree : ℝ) * P)) ((((((@Rules.mul_rules true (D ^ 10 * (Nat.cast p.totalDegree : ℝ))
              P).2).2).2).2).1) (@RealTerm.weaken wac P (@chainSW wac 1 P @Rules.one_rule hp))) (@Asym.realNLe 0 (D
              ^ 10 * (Nat.cast p.totalDegree : ℝ) * P) hB88)))) (testLE (Pack.zeroM wab) (plusW (start waa))
              ((((((@Rules.mul_rules true (D ^ 10) ((Nat.cast p.totalDegree : ℝ))).2).2).2).2).1
              ((@Rules.powEvenRules D 10 (@Rules.powEven 5)).1) ((@Rules.nat_rules p.totalDegree).1)))) rfl))) hu)
    exact (let waa := @Rules.L true ((Nat.cast p.totalDegree : ℝ) ^ 2);
          let wab := @Rules.L true (D ^ 20);
          let wac := @Rules.L true (D ^ 20 * (Nat.cast p.totalDegree : ℝ) ^ 2);
          let wad := @Rules.L true (D ^ 20 * (Nat.cast p.totalDegree : ℝ) ^ 2 * P);
          let wae := @Rules.L true ((Nat.cast (degreeOf e p) : ℝ));
          let waf := @Rules.L true D;
          let wag := @Rules.Scale.K true 5 1;
          let wah := @Rules.Scale.K true 125 1;
          let wai := @Rules.L true P;
          let waj := @Rules.Scale.K true 1000 1;
          let wak := @Rules.L true 1000;
          let wal := @Rules.Scale.K true 2 1;
          let wam := @Rules.L true ((Nat.cast p.totalDegree : ℝ));
          let wan := @Rules.L true 2;
          let wao := stack waa (stack wab (stack wac (stack wad (stack wae (stack waf (stack (@Rules.L true (D ^
              10)) (stack wag (stack wah (stack wai (stack waj (stack wak (stack wal (stack (@Rules.L true (D ^ 10 *
              (Nat.cast p.totalDegree : ℝ))) (stack wam (stack (@Rules.L true (D ^ 10 * (Nat.cast p.totalDegree : ℝ)
              * P)) (stack (@Rules.L true (2 * (Nat.cast (degreeOf e p) : ℝ))) (stack wan (stack (@Rules.L true (2 *
              (Nat.cast (degreeOf e p) : ℝ) * (D ^ 10 * (Nat.cast p.totalDegree : ℝ) * P))) (stack 1
              (@Pack.Slots.nil 163440))))))))))))))))))));
          let wap := step (start wao);
          let waq := step (step wap);
          let war := step (step waq);
          let was := step (step war);
          let wat := step (step was);
          let wau := step (step wat);
          let wav := step (step wau);
          let waw := step (step wav);
          let wax := step (step waw);
          let way := (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1;
          let waz := step (step wax);
          let waA := @Rules.one_rule;
          let waB := @Rules.Scale.linear wan 1 false 1 0 @Rules.Scale.logTwo;
          let waC := (@Rules.npowLit true D 10 rfl).2;
          let waD := (@Rules.npowLit true D 20 rfl).2;
          let waE := (@Rules.npowLit true ((Nat.cast p.totalDegree : ℝ)) 2 rfl).2;
          let waF := plusW (step wau);
          let waG := @Rules.Scale.K2 true;
          let waH := @Rules.Scale.nat 1000;
          let waI := @Rules.Scale.liftUnit true 1000 false 1000 1 waH;
          let waJ := @Rules.Scale.Kproduct true 1000 3 2 125 rfl rfl;
          let waK := @Rules.Scale.Kpower true 125 3 5 rfl;
          let waL := stack 1000 (stack 1 (@Pack.Slots.nil 4004));
          let waM := Pack.Env.mk 4004 (Pack.up 4004 (Pack.up 4004 1)) waL;
          let waN := step (start waL);
          let waO := endLT (Pack.zeroP waM) (minusW (start waL)) 0 (sumW (mulW 999 (testLT (Pack.zeroM waM) (plusW
              waN) waA)) (testRev (sM 1000 (minusW waN)) (plusW (start waL)) (@Rules.Scale.linear 1000 1 false 1000
              0 waH))) rfl;
          let waP := @liftLe true 1000 D hd waO;
          let waQ := plusW (step wav);
          let waR := @RealTerm.zero;
          let waS := @Pack.Slots.nil 12;
          let waT := stack 2 (stack 1 waS);
          let waU := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 1)) waT;
          let waV := step (start waT);
          let waW := @Rules.Scale.nat 2;
          let waX := @chainSW waR 2 ((Nat.cast (degreeOf e p) : ℝ)) (endLT (Pack.zeroP waU) (minusW (start waT)) 0
              (sumW (mulW 1 (testLT (Pack.zeroM waU) (plusW waV) waA)) (testRev (sM 2 (minusW waV)) (plusW (start
              waT)) (@Rules.Scale.linear 2 1 false 2 0 waW))) rfl) (@Asym.natLe 2 (degreeOf e p) h2);
          let waY := @liftLe true ((Nat.cast (degreeOf e p) : ℝ)) ((Nat.cast p.totalDegree : ℝ)) hl waX;
          let waZ := @Rules.Scale.left 2 ((Nat.cast (degreeOf e p) : ℝ)) false 2 1 waW;
          let wba := @Rules.mul_rules true (D ^ 10) ((Nat.cast p.totalDegree : ℝ));
          let wbb := @chainSW waR 1000 D waO hd;
          let wbc := @chainSW waR ((Nat.cast (degreeOf e p) : ℝ)) ((Nat.cast p.totalDegree : ℝ)) waX hl;
          let wbd := wba.1 (waC.1 wbb) wbc;
          let wbe := @Rules.mul_rules true (D ^ 10 * (Nat.cast p.totalDegree : ℝ)) P;
          let wbf := @chainSW waR 1 P waA hp;
          let wbg := wbe.1 wbd wbf;
          let wbh := @Rules.mul_rules true (D ^ 20) ((Nat.cast p.totalDegree : ℝ) ^ 2);
          let wbi := wbh.1 (waD.1 wbb) (waE.1 wbc);
          let wbj := wbh.2.2.2.2.2.2.2.2.2.2.1 wbi;
          let wbk := @Rules.mul_rules true (2 * (Nat.cast (degreeOf e p) : ℝ)) (D ^ 10 * (Nat.cast p.totalDegree :
              ℝ) * P);
          let wbl := stack ((Nat.cast (degreeOf e p) : ℝ)) (stack (2 * (Nat.cast (degreeOf e p) : ℝ)) waS);
          let wbm := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 1)) wbl;
          let wbn := step (start wbl);
          let wbo := @Rules.mul_rules true (D ^ 20 * (Nat.cast p.totalDegree : ℝ) ^ 2) P;
          let wbp := wbo.1 wbi wbf;
          let wbq := wbo.2.2.2.2.2.2.2.2.2.2.1 wbp;
          let wbr := start (stack (8 * (Nat.cast (degreeOf e p) : ℝ) ^ 2 + 2 * (Nat.cast (degreeOf e p) : ℝ) * (D ^
              10 * (Nat.cast p.totalDegree : ℝ) * P)) (stack (D ^ 20 * (Nat.cast p.totalDegree : ℝ) ^ 2 * P) (stack
              (2 * (Nat.cast (degreeOf e p) : ℝ) * (D ^ 10 * (Nat.cast p.totalDegree : ℝ) * P)) (stack (8 *
              (Nat.cast (degreeOf e p) : ℝ) ^ 2) (stack ((Nat.cast (degreeOf e p) : ℝ) ^ 2) (@Pack.Slots.nil
              96))))));
          let wbs := plusW (step wbr);
          let wbt := step (step wbr);
          let wbu := step (step wbt);
          let wbv := @RealTerm.scale 16 ((Nat.cast (degreeOf e p) : ℝ) ^ 2);
          let wbw := @Rules.L true ((Nat.cast (degreeOf e p) : ℝ) ^ 2);
          let wbx := stack waa (stack wab (stack wac (stack wad (stack wae (stack waf (stack wag (stack wah (stack
              wai (stack waj (stack wak (stack wal (stack wbw (stack wam (stack wan (stack (@Rules.L true 1) (stack
              1 (@Pack.Slots.nil 154992)))))))))))))))));
          let wby := step (start wbx);
          let wbz := step (step wby);
          let wbA := step (step wbz);
          let wbB := step (step wbA);
          let wbC := step (step wbB);
          let wbD := step (step wbC);
          let wbE := step (step wbD);
          let wbF := plusW (step wbE);
          let wbG := minusW (step wbE);
          let wbH := Pack.zeroM (Pack.Env.mk 154992 (Pack.up 154992 (Pack.up 154992 (Pack.up 154992 (Pack.up 154992
              (Pack.up 154992 (Pack.up 154992 (Pack.up 154992 (Pack.up 154992 (Pack.up 154992 (Pack.up 154992
              (Pack.up 154992 (Pack.up 154992 (Pack.up 154992 (Pack.up 154992 (Pack.up 154992 (Pack.up 154992
              (Pack.up 154992 1))))))))))))))))) wbx);
          let wbI := step (step wbE);
          Classical.byContradiction (fun hB962 => endW (sumW (sumW (sumW (sumW (mulW 14 (testLE (sM 594 (minusW
              wax)) (sP 256 (plusW was)) way)) (mulW 12493 (testLT (Pack.zeroM (Pack.Env.mk 163440 (Pack.up 163440
              (Pack.up 163440 (Pack.up 163440 (Pack.up 163440 (Pack.up 163440 (Pack.up 163440 (Pack.up 163440
              (Pack.up 163440 (Pack.up 163440 (Pack.up 163440 (Pack.up 163440 (Pack.up 163440 (Pack.up 163440
              (Pack.up 163440 (Pack.up 163440 (Pack.up 163440 (Pack.up 163440 (Pack.up 163440 (Pack.up 163440
              (Pack.up 163440 1)))))))))))))))))))) wao)) (plusW waz) waA))) (sumW (mulW 12493 (testRev (minusW waz)
              (plusW wax) waB)) (mulW 127 (testEq (minusW (step war)) (sP 10 (plusW war)) waC.2.1)))) (sumW (sumW
              (mulW 127 (testRev (sM 20 (minusW war)) (plusW wap) waD.2.1)) (mulW 127 (testRev (sM 2 (minusW (step
              wav))) (plusW (start wao)) waE.2.1))) (sumW (mulW 3711 (testRev (minusW wax) waF waG)) (sumW (mulW
              1279 (testRev (minusW (step wat)) (plusW wau) waI)) (mulW 1279 (testRev (aM (sM 3 (minusW (step wau)))
              (minusW (step was))) (plusW (step wat)) waJ)))))) (sumW (sumW (sumW (mulW 1279 (testRev (sM 3 (minusW
              was)) (plusW (step was)) waK)) (mulW 1279 (testLE (minusW wau) (plusW war) waP))) (sumW (mulW 127
              (testLE (minusW (step waq)) waQ waY)) (sumW (mulW 127 (testEq (minusW (step waw)) (aP (plusW (step
              waq)) waF) ((@Rules.Scale.lift true (2 * (Nat.cast (degreeOf e p) : ℝ)) ((Nat.cast (degreeOf e p) :
              ℝ)) false 2 1 waZ rfl).1 waX))) (mulW 127 (testEq (minusW wav) (aP (plusW (step war)) waQ)
              (wba.2.2.2.2.2.2.2.2.2.2.1 wbd)))))) (sumW (sumW (mulW 127 (testEq (minusW waw) (aP (plusW wav) (plusW
              wat)) (wbe.2.2.2.2.2.2.2.2.2.2.1 wbg))) (mulW 127 (testRev (aM (minusW wap) (minusW (start wao)))
              (plusW (step wap)) wbj))) (sumW (mulW 127 (testEq (minusW (step wax)) (aP (plusW (step waw)) (plusW
              waw)) (wbk.2.2.2.2.2.2.2.2.2.2.1 (wbk.1 (endLT (Pack.zeroP wbm) (minusW wbn) 0 (sumW (mulW 1 (testLT
              (Pack.zeroM wbm) (plusW (start wbl)) waX)) (testRev (sM 2 (minusW (start wbl))) (plusW wbn)
              (@Rules.Scale.linear (2 * (Nat.cast (degreeOf e p) : ℝ)) ((Nat.cast (degreeOf e p) : ℝ)) false 2 0
              waZ))) rfl) wbg)))) (sumW (mulW 127 (testRev (aM (minusW (step wap)) (minusW wat)) (plusW waq) wbq))
              (mulW 127 (testLE (minusW waq) (aP (plusW (step wax)) (sP 1 (plusW wax))) (@Rules.compareLe true false
              false 0 1 (D ^ 20 * (Nat.cast p.totalDegree : ℝ) ^ 2 * P) (2 * (Nat.cast (degreeOf e p) : ℝ) * (D ^ 10
              * (Nat.cast p.totalDegree : ℝ) * P)) wbp (endLE wbs (sM 2 (minusW wbt)) 0 (sumW (sumW (mulW 1 (testLT
              (minusW (step wbr)) (plusW wbr) (@Asym.realNLe (8 * (Nat.cast (degreeOf e p) : ℝ) ^ 2 + 2 * (Nat.cast
              (degreeOf e p) : ℝ) * (D ^ 10 * (Nat.cast p.totalDegree : ℝ) * P)) (D ^ 20 * (Nat.cast p.totalDegree :
              ℝ) ^ 2 * P) hB962))) (mulW 1 (testEq (minusW wbr) (aP (plusW (step wbt)) (plusW wbt)) (@Rules.add_rule
              (8 * (Nat.cast (degreeOf e p) : ℝ) ^ 2) (2 * (Nat.cast (degreeOf e p) : ℝ) * (D ^ 10 * (Nat.cast
              p.totalDegree : ℝ) * P)))))) (sumW (mulW 1 (testEq (minusW (step wbt)) (sP 8 (plusW wbu))
              (@Rules.Scale.linear (8 * (Nat.cast (degreeOf e p) : ℝ) ^ 2) ((Nat.cast (degreeOf e p) : ℝ) ^ 2) false
              8 0 (@Rules.Scale.left 8 ((Nat.cast (degreeOf e p) : ℝ) ^ 2) false 8 1 (@Rules.Scale.nat 8)))))
              (testLT (sM 16 (minusW wbu)) wbs (@RealTerm.notLe (D ^ 20 * (Nat.cast p.totalDegree : ℝ) ^ 2 * P) wbv
              (@revLe (@RealTerm.le (D ^ 20 * (Nat.cast p.totalDegree : ℝ) ^ 2 * P) wbv) wad (@RealTerm.add wbw
              (@RealTerm.scale 4 wan)) (@Rules.compareLe true false false 0 4 (D ^ 20 * (Nat.cast p.totalDegree : ℝ)
              ^ 2 * P) ((Nat.cast (degreeOf e p) : ℝ) ^ 2) wbp) (endLT (aP (plusW (step wbD)) (sP 4 wbF)) (minusW
              wbz) 63 (sumW (sumW (sumW (sumW (mulW 14 (testLE (sM 594 wbG) (sP 256 (plusW (step wbA))) way)) (mulW
              12493 (testLT wbH (plusW (step wbI)) waA))) (sumW (mulW 63 (testRev wbH (plusW wbI)
              (@Rules.log_one_rule true))) (mulW 12493 (testRev (minusW (step wbI)) wbF waB)))) (sumW (sumW (mulW 63
              (testRev (sM 20 (minusW wbA)) (plusW wby) waD.2.1)) (mulW 63 (testRev (sM 2 (minusW wbE)) (plusW
              (start wbx)) waE.2.1))) (sumW (mulW 63 (testEq (minusW (step wbD)) (sP 2 (plusW (step wbz)))
              ((((@Rules.npowLit true ((Nat.cast (degreeOf e p) : ℝ)) 2 rfl).2).2).1))) (mulW 3839 (testRev wbG
              (plusW wbD) waG))))) (sumW (sumW (sumW (mulW 1279 (testRev (minusW wbC) (plusW (step wbC)) waI)) (mulW
              1279 (testRev (aM (sM 3 (minusW wbD)) (minusW wbB)) (plusW wbC) waJ))) (sumW (mulW 1279 (testRev (sM 3
              (minusW (step wbA))) (plusW wbB) waK)) (mulW 1279 (testLE (minusW (step wbC)) (plusW wbA) waP))))
              (sumW (sumW (mulW 63 (testLE (minusW wbI) (plusW (step wbB)) (@liftLe true 1 P hp waA))) (mulW 127
              (testLE (minusW (step wbz)) (plusW wbE) waY))) (sumW (mulW 63 (testRev (aM (minusW wby) (minusW (start
              wbx))) (plusW (step wby)) wbj)) (mulW 63 (testRev (aM (minusW (step wby)) (minusW (step wbB))) (plusW
              wbz) wbq)))))) rfl)))))) rfl))))))))) rfl))
  · intro x hx
    rw [eval_elim, ← Uni.taylor_rd h2 (degree_fiber_axis ..) (z e)]
    have hu := (h.unit.at_short hz (by exact (let waa := stack W (@Pack.Slots.nil 4);
          let wab := Pack.Env.mk 4 (Pack.up 4 1) waa;
          let wac := @RealTerm.zero;
          let wad := (@Rules.powEvenRules D 100 (@Rules.powEven 50)).1;
          let wae := @RealTerm.le wac W;
          Classical.byContradiction (fun hB93 => endW (sumW (testLE (Pack.zeroM wab) (plusW (start waa)) (@chainWW
              wac (D ^ 100 * P) W ((((((@Rules.mul_rules true (D ^ 100) P).2).2).2).2).1 wad (@RealTerm.weaken wac P
              (@chainSW wac 1 P @Rules.one_rule hp))) hw)) (testLT (minusW (start waa)) (Pack.zeroP wab)
              (@RealTerm.notLe wac W (@revLe wae wac (W * (D ^ 100)⁻¹) (@skipGuard wae (@RealTerm.le wac ((D ^
              100)⁻¹)) (@RealTerm.le wac (W * (D ^ 100)⁻¹)) ((((((@Rules.mul_rules true W ((D ^
              100)⁻¹)).2).2).2).2).1) (((((@Rules.inv_rules true (D ^ 100)).2).2).2).1 wad)) (@Asym.realNLe 0 (W / D
              ^ 100) hB93))))) rfl)))).axis e (hx.mono (by exact (let waa := stack (D ^ 100 * P) (@Pack.Slots.nil
              4);
          let wab := Pack.Env.mk 4 (Pack.up 4 1) waa;
          let wac := @RealTerm.zero;
          let wad := stack (-W) (stack W (@Pack.Slots.nil 8));
          let wae := step (start wad);
          let waf := Pack.zeroM (Pack.Env.mk 8 (Pack.up 8 (Pack.up 8 1)) wad);
          Classical.byContradiction (fun hB98 => endW (sumW (testLT (minusW (start waa)) (Pack.zeroP wab) (@chainWS
              (D ^ 100 * P) W wac hw (endLT (plusW wae) waf 0 (sumW (testLT waf (plusW (start wad)) (@Asym.realNLe
              (-W) 0 hB98)) (testEq (minusW (start wad)) (minusW wae) (@Rules.neg_rule W))) rfl))) (testLE
              (Pack.zeroM wab) (plusW (start waa)) ((((((@Rules.mul_rules true (D ^ 100) P).2).2).2).2).1
              ((@Rules.powEvenRules D 100 (@Rules.powEven 50)).1) (@RealTerm.weaken wac P (@chainSW wac 1 P
              @Rules.one_rule hp))))) rfl))))
    have hs := h.ball.axis e hx
    let k := ⌈p.totalDegree / D^4⌉₊
    have hk : k ≤ p.degreeOf e := by exact (let waa := @Rules.L true 2;
          let wab := stack (@Rules.L true 1000) (stack (@Rules.L true (D ^ 4)) (stack (@Rules.L true ((D ^ 4)⁻¹))
              (stack (@Rules.L true ((Nat.cast p.totalDegree : ℝ))) (stack (@Rules.L true ((Nat.cast p.totalDegree :
              ℝ) * (D ^ 4)⁻¹)) (stack (@Rules.L true ((Nat.cast (degreeOf e p) : ℝ))) (stack (@Rules.L true (D *
              (Nat.cast (degreeOf e p) : ℝ))) (stack (@Rules.L true D) (stack (@Rules.Scale.K true 5 1) (stack
              (@Rules.Scale.K true 125 1) (stack (@Rules.Scale.K true 2 1) (stack waa (stack (@Rules.Scale.K true
              1000 1) (stack (@Rules.L true (max ((Nat.cast p.totalDegree : ℝ) / D ^ 4) 0)) (stack (@Rules.L true
              (↑⌈(Nat.cast p.totalDegree : ℝ) / D ^ 4⌉₊)) (stack 1 (@Pack.Slots.nil 100112))))))))))))))));
          let wac := step (start wab);
          let wad := step (step wac);
          let wae := step (step wad);
          let waf := step (step wae);
          let wag := step (step waf);
          let wah := step (step wag);
          let wai := step (step wah);
          let waj := step (step wai);
          let wak := @Rules.one_rule;
          let wal := @Rules.Scale.nat 1000;
          let wam := stack 1000 (stack 1 (@Pack.Slots.nil 4004));
          let wan := Pack.Env.mk 4004 (Pack.up 4004 (Pack.up 4004 1)) wam;
          let wao := step (start wam);
          let wap := endLT (Pack.zeroP wan) (minusW (start wam)) 0 (sumW (mulW 999 (testLT (Pack.zeroM wan) (plusW
              wao) wak)) (testRev (sM 1000 (minusW wao)) (plusW (start wam)) (@Rules.Scale.linear 1000 1 false 1000
              0 wal))) rfl;
          let waq := @RealTerm.zero;
          let war := stack 1 (@Pack.Slots.nil 12);
          let was := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 1)) (stack 2 war);
          let wat := start (stack 2 war);
          let wau := @Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2);
          let wav := @Asym.natLe 2 (degreeOf e p) h2;
          let waw := @chainSW waq 2 ((Nat.cast (degreeOf e p) : ℝ)) (endLT (Pack.zeroP was) (minusW wat) 0 (sumW
              (mulW 1 (testLT (Pack.zeroM was) (plusW (step wat)) wak)) (testRev (sM 2 (minusW (step wat))) (plusW
              wat) wau)) rfl) wav;
          let wax := @Rules.mul_rules true D ((Nat.cast (degreeOf e p) : ℝ));
          let way := (@Rules.nat_ceil ((Nat.cast p.totalDegree : ℝ) / D ^ 4)).2;
          let waz := start (stack (↑⌈(Nat.cast p.totalDegree : ℝ) / D ^ 4⌉₊) (stack (max ((Nat.cast p.totalDegree :
              ℝ) / D ^ 4) 0) (stack 1 (@Pack.Slots.nil 16))));
          let waA := plusW (step waz);
          let waB := step (step waz);
          let waC := stack (max ((Nat.cast p.totalDegree : ℝ) / D ^ 4) 0) war;
          let waD := step (start waC);
          let waE := stack 1 (@Pack.Slots.nil 20);
          let waF := start (stack (↑⌈(Nat.cast p.totalDegree : ℝ) / D ^ 4⌉₊) (stack (max ((Nat.cast p.totalDegree :
              ℝ) / D ^ 4) 0) waE));
          let waG := step (step waF);
          let waH := start (stack (↑⌈(Nat.cast p.totalDegree : ℝ) / D ^ 4⌉₊) (stack ((Nat.cast (degreeOf e p) : ℝ))
              waE));
          let waI := step (step waH);
          let waJ := @RealTerm.scale 2 1;
          Classical.byContradiction (fun hB610 =>
          let waK := @Asym.natNLe (⌈(Nat.cast p.totalDegree : ℝ) / D ^ 4⌉₊) (degreeOf e p) hB610;
          let waL := @chainWS waq ((Nat.cast (degreeOf e p) : ℝ)) (↑⌈(Nat.cast p.totalDegree : ℝ) / D ^ 4⌉₊)
              ((@Rules.nat_rules (degreeOf e p)).1) waK.1;
          let waM := @RealTerm.notLe ((Nat.cast p.totalDegree : ℝ) * (D ^ 4)⁻¹) waq (@revEq (@RealTerm.le ((Nat.cast
              p.totalDegree : ℝ) * (D ^ 4)⁻¹) waq) (↑⌈(Nat.cast p.totalDegree : ℝ) / D ^ 4⌉₊) waq way.2 waL);
          endW (sumW (sumW (sumW (sumW (mulW 8 (testLE (sM 594 (minusW wah)) (sP 256 (plusW (step waf)))
              ((@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1))) (mulW 7393 (testLT (Pack.zeroM (Pack.Env.mk
              100112 (Pack.up 100112 (Pack.up 100112 (Pack.up 100112 (Pack.up 100112 (Pack.up 100112 (Pack.up 100112
              (Pack.up 100112 (Pack.up 100112 (Pack.up 100112 (Pack.up 100112 (Pack.up 100112 (Pack.up 100112
              (Pack.up 100112 (Pack.up 100112 (Pack.up 100112 (Pack.up 100112 1)))))))))))))))) wab)) (plusW waj)
              wak))) (sumW (mulW 7393 (testRev (minusW waj) (plusW wah) (@Rules.Scale.linear waa 1 false 1 0
              @Rules.Scale.logTwo))) (mulW 255 (testEq (minusW (step wac)) (minusW wac) ((@Rules.inv_rules true (D ^
              4)).1))))) (sumW (sumW (mulW 255 (testRev (sM 4 (minusW waf)) (plusW wac) ((((@Rules.npowLit true D 4
              rfl).2).2).1))) (mulW 767 (testRev (minusW (step wah)) (plusW (start wab)) (@Rules.Scale.liftUnit true
              1000 false 1000 1 wal)))) (sumW (mulW 767 (testRev (aM (sM 3 (minusW (step wag))) (minusW wag)) (plusW
              (step wah)) (@Rules.Scale.Kproduct true 1000 3 2 125 rfl rfl))) (mulW 2303 (testRev (minusW wah)
              (plusW (step wag)) (@Rules.Scale.K2 true)))))) (sumW (sumW (sumW (mulW 767 (testRev (sM 3 (minusW
              (step waf))) (plusW wag) (@Rules.Scale.Kpower true 125 3 5 rfl))) (mulW 767 (testLE (minusW (start
              wab)) (plusW waf) (@liftLe true 1000 D hd wap)))) (sumW (mulW 255 (testLE (minusW wad) (plusW (step
              wae)) (@liftLe true ((Nat.cast p.totalDegree : ℝ)) (D * (Nat.cast (degreeOf e p) : ℝ)) he (@chainSW
              waq ((Nat.cast (degreeOf e p) : ℝ)) ((Nat.cast p.totalDegree : ℝ)) waw hl)))) (mulW 255 (testLT
              (minusW wae) (plusW (step wai)) (@liftLt true ((Nat.cast (degreeOf e p) : ℝ)) (↑⌈(Nat.cast
              p.totalDegree : ℝ) / D ^ 4⌉₊) waK.1 waw))))) (sumW (sumW (mulW 255 (testEq (minusW (step wae)) (aP
              (plusW waf) (plusW wae)) (wax.2.2.2.2.2.2.2.2.2.2.1 (wax.1 (@chainSW waq 1000 D wap hd) waw)))) (mulW
              255 (testEq (minusW wai) (plusW (step wad)) (@Rules.compareEq true (max ((Nat.cast p.totalDegree : ℝ)
              / D ^ 4) 0) ((Nat.cast p.totalDegree : ℝ) * (D ^ 4)⁻¹) ((((@Rules.max_rules ((Nat.cast p.totalDegree :
              ℝ) / D ^ 4) 0).2).2).2 (@RealTerm.weaken waq ((Nat.cast p.totalDegree : ℝ) * (D ^ 4)⁻¹) waM))))))
              (sumW (mulW 255 (testEq (minusW (step wad)) (aP (plusW wad) (plusW (step wac)))
              ((((((((((((@Rules.mul_rules true ((Nat.cast p.totalDegree : ℝ)) ((D ^
              4)⁻¹)).2).2).2).2).2).2).2).2).2).2).1 waM))) (mulW 255 (testLT (minusW (step wai)) (aP (plusW wai)
              (sP 1 (plusW wah))) (@Rules.compareLt true false false 0 1 (↑⌈(Nat.cast p.totalDegree : ℝ) / D ^ 4⌉₊)
              (max ((Nat.cast p.totalDegree : ℝ) / D ^ 4) 0) waL (endLT (plusW waz) (sM 2 (minusW (step waz))) 0
              (sumW (testLT (minusW waz) (aP waA (plusW waB)) way.1) (testLE (minusW waB) waA (endLE (plusW waD)
              (minusW (start waC)) 0 (sumW (testLT (sM 2 (minusW waD)) (plusW (start waC)) (endLT (sP 2 (plusW waG))
              (minusW (step waF)) 0 (sumW (testLE (sM 3 (minusW waG)) (plusW waF) (endLE (sP 3 (plusW waI)) (minusW
              waH) 0 (sumW (testLE (sM 2 (minusW waI)) (plusW (step waH)) (@chainWW waJ 2 ((Nat.cast (degreeOf e p)
              : ℝ)) (@RealTerm.eqGe 2 waJ wau) wav)) (testLE (aM (minusW (step waH)) (minusW waI)) (plusW waH)
              waK.2)) rfl)) (testLT (minusW waF) (aP (plusW (step waF)) (plusW waG)) way.1)) rfl)) (testLT
              (Pack.zeroM (Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 1)) waC)) (plusW waD) wak)) rfl))) rfl))))))))
              rfl))
    refine up (Uni.bitrd (B := p.totalDegree*W/D^4) (by exact (let waa := @Pack.Slots.nil 12;
          let wab := stack (2 + W / D ^ 100) (stack 1 waa);
          let wac := step (start wab);
          let wad := stack (2 + W / D ^ 100) (stack 2 (stack 1 (stack (W * (D ^ 100)⁻¹) (@Pack.Slots.nil 20))));
          let wae := step (start wad);
          let waf := @Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2);
          let wag := step (step wae);
          let wah := @RealTerm.zero;
          let wai := (@Rules.powEvenRules D 100 (@Rules.powEven 50)).1;
          let waj := @Rules.one_rule;
          let wak := @chainSW wah 1 P waj hp;
          let wal := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 1)) wab;
          let wam := @RealTerm.lt wah (2 + W / D ^ 100);
          let wan := stack 2 (stack 1 waa);
          let wao := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 1)) wan;
          let wap := step (start wan);
          let waq := @chainSW wah ((Nat.cast (degreeOf e p) : ℝ)) ((Nat.cast p.totalDegree : ℝ)) (@chainSW wah 2
              ((Nat.cast (degreeOf e p) : ℝ)) (endLT (Pack.zeroP wao) (minusW (start wan)) 0 (sumW (mulW 1 (testLT
              (Pack.zeroM wao) (plusW wap) waj)) (testRev (sM 2 (minusW wap)) (plusW (start wan)) waf)) rfl)
              (@Asym.natLe 2 (degreeOf e p) h2)) hl;
          let war := stack (D ^ 10 * (Nat.cast p.totalDegree : ℝ) * P + (2 + W / D ^ 100) * (Nat.cast p.totalDegree
              : ℝ)) (stack ((2 + W / D ^ 100) * (Nat.cast p.totalDegree : ℝ)) (stack (D ^ 10 * (Nat.cast
              p.totalDegree : ℝ) * P) waa));
          let was := step (start war);
          let wat := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) war;
          let wau := Pack.zeroM wat;
          let wav := stack 1000 (stack 1 (@Pack.Slots.nil 4004));
          let waw := Pack.Env.mk 4004 (Pack.up 4004 (Pack.up 4004 1)) wav;
          let wax := step (start wav);
          Classical.byContradiction (fun hB317 => endW (sumW (testLE (sM 2 (minusW wac)) (plusW (start wab)) (endLE
              (sP 2 (plusW (step wae))) (minusW (start wad)) 0 (sumW (testLE (sM 2 (minusW (step wae))) (plusW wae)
              (@RealTerm.eqGe 2 (@RealTerm.scale 2 1) waf)) (sumW (testLE (Pack.zeroM (Pack.Env.mk 20 (Pack.up 20
              (Pack.up 20 (Pack.up 20 (Pack.up 20 1)))) wad)) (plusW wag) ((((((@Rules.mul_rules true W ((D ^
              100)⁻¹)).2).2).2).2).1 (@chainWW wah (D ^ 100 * P) W ((((((@Rules.mul_rules true (D ^ 100)
              P).2).2).2).2).1 wai (@RealTerm.weaken wah P wak)) hw) (((((@Rules.inv_rules true (D ^
              100)).2).2).2).1 wai))) (testRev (aM (minusW wae) (minusW wag)) (plusW (start wad)) (@Rules.add_rule 2
              (W / D ^ 100))))) rfl)) (sumW (mulW 1 (testLT (Pack.zeroM wal) (plusW wac) waj)) (testLE (minusW
              (start wab)) (Pack.zeroP wal) (@RealTerm.notLt wah (2 + W / D ^ 100) (@revLt wam wah ((2 + W / D ^
              100) * (Nat.cast p.totalDegree : ℝ)) (@skipGuard wam (@RealTerm.lt wah ((Nat.cast p.totalDegree : ℝ)))
              (@RealTerm.lt wah ((2 + W / D ^ 100) * (Nat.cast p.totalDegree : ℝ))) ((@Rules.mul_rules true (2 + W /
              D ^ 100) ((Nat.cast p.totalDegree : ℝ))).1) waq) (@RealTerm.weaken ((2 + W / D ^ 100) * (Nat.cast
              p.totalDegree : ℝ)) wah (endLT (plusW was) wau 0 (sumW (testLT wau (plusW (step was))
              ((@Rules.mul_rules true (D ^ 10 * (Nat.cast p.totalDegree : ℝ)) P).1 ((@Rules.mul_rules true (D ^ 10)
              ((Nat.cast p.totalDegree : ℝ))).1 (((@Rules.npowLit true D 10 rfl).2).1 (@chainSW wah 1000 D (endLT
              (Pack.zeroP waw) (minusW (start wav)) 0 (sumW (mulW 999 (testLT (Pack.zeroM waw) (plusW wax) waj))
              (testRev (sM 1000 (minusW wax)) (plusW (start wav)) (@Rules.Scale.linear 1000 1 false 1000 0
              (@Rules.Scale.nat 1000)))) rfl) hd)) waq) wak)) (sumW (testLE (minusW (start war)) (Pack.zeroP wat)
              (@RealTerm.weaken (D ^ 10 * (Nat.cast p.totalDegree : ℝ) * P + (2 + W / D ^ 100) * (Nat.cast
              p.totalDegree : ℝ)) wah (@Asym.realNLe 0 (D ^ 10 * (Nat.cast p.totalDegree : ℝ) * P + (2 + W / D ^
              100) * (Nat.cast p.totalDegree : ℝ)) hB317))) (testRev (aM (minusW (step was)) (minusW was)) (plusW
              (start war)) (@Rules.add_rule (D ^ 10 * (Nat.cast p.totalDegree : ℝ) * P) ((2 + W / D ^ 100) *
              (Nat.cast p.totalDegree : ℝ)))))) rfl))))))) rfl))) hk hu ?_) ?_
    · intro hkn j hj
      exact up (hs.coeff j) (by exact (let waa := @Rules.Scale.K true 5 1;
            let wab := @Rules.Scale.K true 125 1;
            let wac := @Rules.Scale.K true 2 1;
            let wad := @Rules.Scale.K true 1000 1;
            let wae := @Rules.L true (↑⌈(Nat.cast p.totalDegree : ℝ) / D ^ 4⌉₊);
            let waf := @Rules.L true 1000;
            let wag := @Rules.L true D;
            let wah := @Rules.L true ((Nat.cast j : ℝ) * W);
            let wai := @Rules.L true (D ^ 3);
            let waj := @Rules.L true ((D ^ 3)⁻¹);
            let wak := @Rules.L true W;
            let wal := @Rules.L true (D ^ 4);
            let wam := @Rules.L true ((Nat.cast j : ℝ));
            let wan := @Rules.L true ((Nat.cast p.totalDegree : ℝ) * W * (D ^ 3)⁻¹);
            let wao := @Rules.L true ((Nat.cast p.totalDegree : ℝ) * W);
            let wap := @Rules.L true ((D ^ 4)⁻¹);
            let waq := @Rules.L true ((Nat.cast p.totalDegree : ℝ));
            let war := @Rules.L true 2;
            let was := stack waa (stack wab (stack wac (stack wad (stack wae (stack waf (stack wag (stack wah (stack
                wai (stack waj (stack wak (stack wal (stack wam (stack wan (stack wao (stack wap (stack waq (stack
                war (stack (@Rules.L true ((Nat.cast p.totalDegree : ℝ) * (D ^ 4)⁻¹)) (stack 1 (@Pack.Slots.nil
                43952))))))))))))))))))));
            let wat := step (start was);
            let wau := step (step wat);
            let wav := step (step wau);
            let waw := step (step wav);
            let wax := step (step waw);
            let way := step (step wax);
            let waz := step (step way);
            let waA := step (step waz);
            let waB := step (step waA);
            let waC := (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1;
            let waD := step (step waB);
            let waE := @Rules.one_rule;
            let waF := @Rules.Scale.linear war 1 false 1 0 @Rules.Scale.logTwo;
            let waG := (@Rules.inv_rules true (D ^ 4)).1;
            let waH := (((@Rules.npowLit true D 4 rfl).2).2).1;
            let waI := @Rules.inv_rules true (D ^ 3);
            let waJ := plusW (step wav);
            let waK := (@Rules.npowLit true D 3 rfl).2;
            let waL := @Rules.Scale.nat 1000;
            let waM := @Rules.Scale.liftUnit true 1000 false 1000 1 waL;
            let waN := @Rules.Scale.Kproduct true 1000 3 2 125 rfl rfl;
            let waO := @Rules.Scale.K2 true;
            let waP := @Rules.Scale.Kpower true 125 3 5 rfl;
            let waQ := stack 1000 (stack 1 (@Pack.Slots.nil 4004));
            let waR := Pack.Env.mk 4004 (Pack.up 4004 (Pack.up 4004 1)) waQ;
            let waS := step (start waQ);
            let waT := endLT (Pack.zeroP waR) (minusW (start waQ)) 0 (sumW (mulW 999 (testLT (Pack.zeroM waR) (plusW
                waS) waE)) (testRev (sM 1000 (minusW waS)) (plusW (start waQ)) (@Rules.Scale.linear 1000 1 false
                1000 0 waL))) rfl;
            let waU := @liftLe true 1000 D hd waT;
            let waV := (((((@Rules.mul_rules true ((Nat.cast p.totalDegree : ℝ)) ((D ^ 4)⁻¹)).2).2).2).2).2;
            let waW := @RealTerm.zero;
            let waX := (@Rules.nat_ceil ((Nat.cast p.totalDegree : ℝ) / D ^ 4)).2;
            let waY := @Rules.Scale.zeroLinear ((Nat.cast 0 : ℝ)) 1 false 1 (@Rules.Scale.nat 0);
            let waZ := stack 1 (@Pack.Slots.nil 12);
            let wba := stack ((Nat.cast 0 : ℝ)) (stack (↑⌈(Nat.cast p.totalDegree : ℝ) / D ^ 4⌉₊) waZ);
            let wbb := step (start wba);
            let wbc := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) wba;
            let wbd := Pack.zeroM wbc;
            let wbe := @Rules.nat_rules (⌈(Nat.cast p.totalDegree : ℝ) / D ^ 4⌉₊);
            let wbf := @chainWS waW ((Nat.cast 0 : ℝ)) (↑⌈(Nat.cast p.totalDegree : ℝ) / D ^ 4⌉₊) (@RealTerm.eqGe
                ((Nat.cast 0 : ℝ)) waW waY) (@RealTerm.notLe (↑⌈(Nat.cast p.totalDegree : ℝ) / D ^ 4⌉₊) ((Nat.cast 0
                : ℝ)) (@revLe (@RealTerm.le (↑⌈(Nat.cast p.totalDegree : ℝ) / D ^ 4⌉₊) ((Nat.cast 0 : ℝ)))
                (@RealTerm.add (↑⌈(Nat.cast p.totalDegree : ℝ) / D ^ 4⌉₊) 1) ((Nat.cast 0 : ℝ)) ((@Asym.natNEq
                (⌈(Nat.cast p.totalDegree : ℝ) / D ^ 4⌉₊) 0 (hkn)).1) (endLT (plusW (start wba)) (aM (minusW wbb)
                (minusW (step wbb))) 0 (sumW (testLE (minusW (start wba)) (Pack.zeroP wbc) (@RealTerm.eqLe
                ((Nat.cast 0 : ℝ)) waW waY)) (sumW (testLE wbd (plusW wbb) wbe.1) (testLT wbd (plusW (step wbb))
                waE))) rfl)));
            let wbg := @RealTerm.notLe ((Nat.cast p.totalDegree : ℝ) * (D ^ 4)⁻¹) waW (@revEq (@RealTerm.le
                ((Nat.cast p.totalDegree : ℝ) * (D ^ 4)⁻¹) waW) (↑⌈(Nat.cast p.totalDegree : ℝ) / D ^ 4⌉₊) waW waX.2
                wbf);
            let wbh := @Rules.mul_rules true ((Nat.cast p.totalDegree : ℝ) * W) ((D ^ 3)⁻¹);
            let wbi := @Rules.mul_rules true ((Nat.cast p.totalDegree : ℝ)) W;
            let wbj := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 1)) (stack 2 waZ);
            let wbk := start (stack 2 waZ);
            let wbl := @Rules.mul_rules true (D ^ 100) P;
            let wbm := (@Rules.npowLit true D 100 rfl).2;
            let wbn := @chainSW waW 1000 D waT hd;
            let wbo := wbl.1 (wbm.1 wbn) (@chainSW waW 1 P waE hp);
            let wbp := @chainSW waW (D ^ 100 * P) W wbo hw;
            let wbq := wbi.1 (@chainSW waW ((Nat.cast (degreeOf e p) : ℝ)) ((Nat.cast p.totalDegree : ℝ)) (@chainSW
                waW 2 ((Nat.cast (degreeOf e p) : ℝ)) (endLT (Pack.zeroP wbj) (minusW wbk) 0 (sumW (mulW 1 (testLT
                (Pack.zeroM wbj) (plusW (step wbk)) waE)) (testRev (sM 2 (minusW (step wbk))) (plusW wbk)
                (@Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2)))) rfl) (@Asym.natLe 2 (degreeOf e p) h2))
                hl) wbp;
            let wbr := wbh.1 wbq (waI.2.1 (waK.1 wbn));
            let wbs := wbh.2.2.2.2.2.2.2.2.2.2.1 wbr;
            let wbt := wbi.2.2.2.2.2.2.2.2.2.2.1 wbq;
            let wbu := stack W (stack 1 (@Pack.Slots.nil 73786976294838206468));
            let wbv := step (start wbu);
            let wbw := @RealTerm.scale 18446744073709551616 1;
            let wbx := @Rules.L true 1;
            let wby := stack war (stack wbx (stack 1 (stack wak (@Pack.Slots.nil 135948))));
            let wbz := step (start wby);
            let wbA := step (step wbz);
            let wbB := Pack.Env.mk 135948 (Pack.up 135948 (Pack.up 135948 (Pack.up 135948 (Pack.up 135948 1)))) wby;
            let wbC := @Rules.log_one_rule true;
            let wbD := plusW (step wbz);
            let wbE := @Rules.L true (D ^ 100 * P);
            let wbF := start (stack wbE (stack 1 (stack wak (@Pack.Slots.nil 127756))));
            let wbG := step (step wbF);
            let wbH := @Rules.L true P;
            let wbI := @Rules.L true (D ^ 100);
            let wbJ := stack wbH (stack wbI (stack wbE (stack 1 (@Pack.Slots.nil 127884))));
            let wbK := step (start wbJ);
            let wbL := step (step wbK);
            let wbM := start (stack wag (stack wbI (stack 1 (@Pack.Slots.nil 561712))));
            let wbN := step (step wbM);
            let wbO := stack 1 (@Pack.Slots.nil 6124);
            let wbP := start (stack waf (stack wag wbO));
            let wbQ := step (step wbP);
            let wbR := start (stack wad (stack waf wbO));
            let wbS := step (step wbR);
            let wbT := start (stack wab (stack wac (stack wad (stack 1 (@Pack.Slots.nil 7660)))));
            let wbU := step (step wbT);
            let wbV := minusW (step wbU);
            let wbW := @RealTerm.eqGe war 1 waF;
            let wbX := start (stack waa (stack wab (stack 1 (@Pack.Slots.nil 5612))));
            let wbY := step (step wbX);
            let wbZ := start (stack waa (stack war (stack 1 (@Pack.Slots.nil 5776))));
            let wca := step (step wbZ);
            let wcb := @RealTerm.eqGe wbx waW wbC;
            let wcc := (@Rules.weak_mul_rules true ((Nat.cast j : ℝ)) W).1 (endLE (plusW wbv) (minusW (start wbu)) 0
                (sumW (testLT (sM 18446744073709551616 (minusW wbv)) (plusW (start wbu)) (@RealTerm.notLe W wbw
                (@revLe (@RealTerm.le W wbw) wak (@RealTerm.add wbx (@RealTerm.scale 64 war)) (@Rules.compareLe true
                false false 0 64 W 1 wbp) (endLT (aP (plusW wbz) (sP 64 (plusW (start wby)))) (minusW wbA) 31 (sumW
                (sumW (mulW 31 (testLE (minusW wbz) (Pack.zeroP wbB) (@RealTerm.eqLe wbx waW wbC))) (mulW 2047
                (testLE (minusW (start wby)) wbD (@RealTerm.eqLe war 1 waF)))) (sumW (testLE (sM 31875 (minusW (step
                wbz))) (sP 32 (plusW wbA)) (endLE (sP 31875 (plusW (step wbF))) (sM 32 (minusW wbG)) 0 (sumW (testLE
                (sM 31875 (minusW (step wbF))) (sP 32 (plusW wbF)) (endLE (sP 31875 (plusW wbL)) (sM 32 (minusW
                (step wbK))) 0 (sumW (testLE (sM 31875 (minusW wbL)) (sP 32 (plusW wbK)) (endLE (sP 31875 (plusW
                wbN)) (sM 32 (minusW (step wbM))) 3 (sumW (mulW 99 (testLE (sM 1275 (minusW wbN)) (sP 128 (plusW
                wbM)) (endLE (sP 1275 (plusW wbQ)) (sM 128 (minusW (step wbP))) 0 (sumW (testLE (sM 1275 (minusW
                wbQ)) (sP 128 (plusW wbP)) (endLE (sP 1275 (plusW wbS)) (sM 128 (minusW (step wbR))) 0 (sumW (testLE
                (sM 1275 (minusW wbS)) (sP 128 (plusW wbR)) (endLE (sP 1275 (plusW (step wbU))) (sM 128 (minusW
                wbU)) 0 (sumW (mulW 383 (testLE wbV (plusW (step wbT)) (@chainWW 1 war wac wbW (@RealTerm.eqGe wac
                war waO)))) (sumW (testLE (sM 891 wbV) (sP 128 (plusW wbT)) (endLE (sP 891 (plusW wbY)) (sM 128
                (minusW (step wbX))) 0 (sumW (mulW 2 (testLE (sM 297 (minusW wbY)) (sP 128 (plusW wbX)) (endLE (sP
                297 (plusW wca)) (sM 128 (minusW wbZ)) 1 (sumW (mulW 593 (testLE (minusW wca) (plusW (step wbZ))
                wbW)) (testLE (sM 594 (minusW (step wbZ))) (sP 256 (plusW wbZ)) waC)) rfl))) (mulW 127 (testRev (sM
                3 (minusW wbX)) (plusW (step wbX)) waP))) rfl)) (mulW 127 (testRev (aM (sM 3 (minusW (step wbT)))
                (minusW wbT)) (plusW wbU) waN)))) rfl)) (mulW 127 (testRev (minusW wbR) (plusW (step wbR)) waM)))
                rfl)) (mulW 127 (testLE (minusW wbP) (plusW (step wbP)) waU))) rfl))) (mulW 127 (testRev (sM 100
                (minusW wbM)) (plusW (step wbM)) wbm.2.1))) rfl)) (sumW (mulW 31 (testLE (Pack.zeroM (Pack.Env.mk
                127884 (Pack.up 127884 (Pack.up 127884 (Pack.up 127884 (Pack.up 127884 1)))) wbJ)) (plusW (start
                wbJ)) (@chainWW waW wbx wbH wcb (@liftLe true 1 P hp waE)))) (mulW 31 (testRev (aM (minusW wbK)
                (minusW (start wbJ))) (plusW (step wbK)) (wbl.2.2.2.2.2.2.2.2.2.2.1 wbo))))) rfl)) (mulW 31 (testLE
                (minusW wbF) (plusW wbG) (@liftLe true (D ^ 100 * P) W hw wbo)))) rfl)) (mulW 29826 (testLT
                (Pack.zeroM wbB) wbD waE)))) rfl)))) (mulW 18446744073709551614 (testLT (Pack.zeroM (Pack.Env.mk
                73786976294838206468 (Pack.up 73786976294838206468 (Pack.up 73786976294838206468 1)) wbu)) (plusW
                wbv) waE))) rfl);
            let wcd := @Asym.natLe j (⌈(Nat.cast p.totalDegree : ℝ) / D ^ 4⌉₊) hj;
            let wce := (@Rules.nat_rules j).1;
            let wcf := sP 1 (plusW waB);
            let wcg := start (stack (-((Nat.cast p.totalDegree : ℝ) * W / D ^ 3)) (stack ((Nat.cast p.totalDegree :
                ℝ) * W * (D ^ 4)⁻¹) (stack ((Nat.cast p.totalDegree : ℝ) * W * (D ^ 3)⁻¹) (stack ((Nat.cast j : ℝ) *
                W) (stack (-((Nat.cast p.totalDegree : ℝ) * W / D ^ 3) - -W * (Nat.cast j : ℝ)) (stack (-((Nat.cast
                p.totalDegree : ℝ) * W / D ^ 4)) (stack (-W * (Nat.cast j : ℝ)) (@Pack.Slots.nil 56))))))));
            let wch := step (step wcg);
            let wci := step (step wch);
            let wcj := step (step wci);
            let wck := @Monomial.Proof.single ((Nat.cast j : ℝ));
            let wcl := @Monomial.Proof.single (-W);
            let wcm := @RealTerm.scale 2 ((Nat.cast p.totalDegree : ℝ) * W * (D ^ 4)⁻¹);
            let wcn := @Rules.L true ((Nat.cast p.totalDegree : ℝ) * W * (D ^ 4)⁻¹);
            let wco := stack waa (stack wab (stack wcn (stack wac (stack wad (stack waf (stack wag (stack wai (stack
                waj (stack wal (stack wan (stack wao (stack wap (stack war (stack 1 (@Pack.Slots.nil
                39856)))))))))))))));
            let wcp := step (start wco);
            let wcq := step (step wcp);
            let wcr := step (step wcq);
            let wcs := step (step wcr);
            let wct := step (step wcs);
            let wcu := step (step wct);
            let wcv := step (step wcu);
            let wcw := plusW (step wcr);
            let wcx := @Rules.mul_rules true ((Nat.cast p.totalDegree : ℝ) * W) ((D ^ 4)⁻¹);
            let wcy := stack waa (stack wab (stack wac (stack wad (stack (max ((Nat.cast p.totalDegree : ℝ) / D ^ 4)
                0) (stack ((Nat.cast p.totalDegree : ℝ) * (D ^ 4)⁻¹) (stack waf (stack wag (stack (@Rules.L true (D
                ^ 10)) (stack wah (stack wai (stack waj (stack wak (stack ((Nat.cast j : ℝ)) (stack (↑⌈(Nat.cast
                p.totalDegree : ℝ) / D ^ 4⌉₊) (stack wam (stack wan (stack wao (stack war (stack waq (stack 1
                (@Pack.Slots.nil 57790492)))))))))))))))))))));
            let wcz := step (start wcy);
            let wcA := step (step wcz);
            let wcB := step (step wcA);
            let wcC := step (step wcB);
            let wcD := step (step wcC);
            let wcE := step (step wcD);
            let wcF := step (step wcE);
            let wcG := plusW (step wcF);
            let wcH := step (step wcF);
            let wcI := step (step wcH);
            let wcJ := step (step wcI);
            let wcK := plusW (step wcJ);
            let wcL := plusW (step wcI);
            let wcM := (@Rules.npowLit true D 10 rfl).2;
            let wcN := minusW (step wcI);
            Classical.byContradiction (fun hB1873 =>
            let wcO := @Rules.compareLt true false false 0 1 ((Nat.cast p.totalDegree : ℝ) * W * (D ^ 3)⁻¹)
                ((Nat.cast j : ℝ) * W) wbr (endLT (plusW wch) (sM 2 (minusW (step wch))) 0 (sumW (sumW (mulW 1
                (testLT (minusW (step wci)) (plusW wci) (@Asym.realNLe (-((Nat.cast p.totalDegree : ℝ) * W / D ^ 3)
                - -W * (Nat.cast j : ℝ)) (-((Nat.cast p.totalDegree : ℝ) * W / D ^ 4)) hB1873))) (sumW (mulW 1
                (testRev (nM (plusW (step wcg))) (plusW (step wci)) (@Rules.neg_rule ((Nat.cast p.totalDegree : ℝ) *
                W / D ^ 4)))) (mulW 1 (testEq (minusW wci) (aP (plusW wcg) (minusW wcj)) (@Rules.sub_rule
                (-((Nat.cast p.totalDegree : ℝ) * W / D ^ 3)) (-W * (Nat.cast j : ℝ))))))) (sumW (mulW 1 (testEq
                (minusW wcg) (minusW wch) (@Rules.neg_rule ((Nat.cast p.totalDegree : ℝ) * W / D ^ 3)))) (sumW (mulW
                1 (testRev (nM (plusW (step wch))) (plusW wcj) (@Monomial.Proof.dist ((Nat.cast j : ℝ)) (-W)
                (@RealTerm.neg W) (-W * (Nat.cast j : ℝ)) (@RealTerm.neg ((Nat.cast j : ℝ) * W))
                (@Monomial.Proof.join ((Nat.cast j : ℝ) * -W) (-W * (Nat.cast j : ℝ)) ((Nat.cast j : ℝ) * (-W * 1))
                (@Monomial.Proof.merge ((Nat.cast j : ℝ)) (-W) ((Nat.cast j : ℝ) * 1) (-W * 1) ((Nat.cast j : ℝ) *
                (-W * 1)) wck wcl (@Monomial.Proof.takeL ((Nat.cast j : ℝ)) 1 (-W * 1) (-W * 1)
                (@Monomial.Proof.left (-W * 1)))) (@Monomial.Proof.merge (-W) ((Nat.cast j : ℝ)) (-W * 1) ((Nat.cast
                j : ℝ) * 1) ((Nat.cast j : ℝ) * (-W * 1)) wcl wck (@Monomial.Proof.takeR ((Nat.cast j : ℝ)) (-W * 1)
                1 (-W * 1) (@Monomial.Proof.right (-W * 1))))) (@Monomial.Proof.neg ((Nat.cast j : ℝ)) W ((Nat.cast
                j : ℝ) * W) (@Monomial.Proof.rfl' ((Nat.cast j : ℝ) * W))) (@Rules.neg_rule W)))) (testLT (sM 2
                (minusW (step wcg))) (plusW wch) (@RealTerm.notLe ((Nat.cast p.totalDegree : ℝ) * W * (D ^ 3)⁻¹) wcm
                (@revLe (@RealTerm.le ((Nat.cast p.totalDegree : ℝ) * W * (D ^ 3)⁻¹) wcm) wan (@RealTerm.add wcn
                (@RealTerm.scale 1 war)) (@Rules.compareLe true false false 0 1 ((Nat.cast p.totalDegree : ℝ) * W *
                (D ^ 3)⁻¹) ((Nat.cast p.totalDegree : ℝ) * W * (D ^ 4)⁻¹) wbr) (endLT (aP (plusW (step wcp)) (sP 1
                (plusW wcv))) (minusW (step wct)) 255 (sumW (sumW (sumW (mulW 2 (testLE (sM 594 (minusW wcv)) (sP
                256 (plusW (start wco))) waC)) (sumW (mulW 2293 (testLT (Pack.zeroM (Pack.Env.mk 39856 (Pack.up
                39856 (Pack.up 39856 (Pack.up 39856 (Pack.up 39856 (Pack.up 39856 (Pack.up 39856 (Pack.up 39856
                (Pack.up 39856 (Pack.up 39856 (Pack.up 39856 (Pack.up 39856 (Pack.up 39856 (Pack.up 39856 (Pack.up
                39856 (Pack.up 39856 1))))))))))))))) wco)) (plusW (step wcv)) waE)) (mulW 2293 (testRev (minusW
                (step wcv)) (plusW wcv) waF)))) (sumW (sumW (mulW 255 (testEq (minusW (step wcu)) (minusW wct) waG))
                (mulW 255 (testRev (sM 4 (minusW (step wcr))) (plusW wct) waH))) (sumW (mulW 255 (testRev (nM (plusW
                wcs)) (plusW (step wcs)) waI.1)) (mulW 255 (testEq (minusW wcs) (sP 3 wcw) waK.2.1))))) (sumW (sumW
                (mulW 255 (testRev (minusW (step wcq)) (plusW wcr) waM)) (sumW (mulW 255 (testRev (aM (sM 3 (minusW
                wcq)) (minusW wcp)) (plusW (step wcq)) waN)) (mulW 767 (testRev (minusW wcv) (plusW wcq) waO))))
                (sumW (sumW (mulW 255 (testRev (sM 3 (minusW (start wco))) (plusW wcp) waP)) (mulW 255 (testLE
                (minusW wcr) wcw waU))) (sumW (mulW 255 (testRev (aM (minusW wcu) (minusW (step wcs))) (plusW (step
                wct)) wbs)) (mulW 255 (testEq (minusW (step wcp)) (aP (plusW wcu) (plusW (step wcu)))
                (wcx.2.2.2.2.2.2.2.2.2.2.1 (wcx.1 wbq (@RealTerm.notLe ((D ^ 4)⁻¹) waW (@revLe (@RealTerm.le ((D ^
                4)⁻¹) waW) ((Nat.cast p.totalDegree : ℝ) * (D ^ 4)⁻¹) waW (waV.1 ((@Rules.nat_rules
                p.totalDegree).1)) wbg)))))))))) rfl))))))) rfl);
            endW (sumW (sumW (sumW (sumW (mulW 2 (testLE (sM 594 (minusW waB)) (sP 256 (plusW (start was))) waC))
                (mulW 2037 (testLT (Pack.zeroM (Pack.Env.mk 43952 (Pack.up 43952 (Pack.up 43952 (Pack.up 43952
                (Pack.up 43952 (Pack.up 43952 (Pack.up 43952 (Pack.up 43952 (Pack.up 43952 (Pack.up 43952 (Pack.up
                43952 (Pack.up 43952 (Pack.up 43952 (Pack.up 43952 (Pack.up 43952 (Pack.up 43952 (Pack.up 43952
                (Pack.up 43952 (Pack.up 43952 (Pack.up 43952 (Pack.up 43952 1)))))))))))))))))))) was)) (plusW waD)
                waE))) (sumW (mulW 2037 (testRev (minusW waD) (plusW waB) waF)) (mulW 255 (testEq (minusW waA)
                (minusW way) waG)))) (sumW (sumW (mulW 255 (testRev (sM 4 (minusW (step wav))) (plusW way) waH))
                (mulW 255 (testRev (nM (plusW (step waw))) (plusW wax) waI.1))) (sumW (mulW 255 (testEq (minusW
                (step waw)) (sP 3 waJ) waK.2.1)) (sumW (mulW 255 (testRev (minusW wau) (plusW wav) waM)) (mulW 255
                (testRev (aM (sM 3 (minusW (step wat))) (minusW wat)) (plusW wau) waN)))))) (sumW (sumW (sumW (mulW
                767 (testRev (minusW waB) (plusW (step wat)) waO)) (mulW 255 (testRev (sM 3 (minusW (start was)))
                (plusW wat) waP))) (sumW (mulW 255 (testLE (minusW wav) waJ waU)) (sumW (mulW 255 (testEq (minusW
                (step waB)) (aP (plusW (step waA)) (plusW waA)) (waV.2.2.2.2.2.1 wbg))) (mulW 255 (testRev (aM
                (minusW (step waz)) (minusW wax)) (plusW waz) wbs))))) (sumW (sumW (mulW 255 (testRev (aM (minusW
                (step waA)) (minusW (step wax))) (plusW (step waz)) wbt)) (mulW 255 (testLE (minusW waw) (aP (plusW
                (step way)) (plusW (step wax))) wcc))) (sumW (mulW 255 (testLE (minusW (step way)) (plusW (step
                wau)) (@Rules.weak_le true ((Nat.cast j : ℝ)) (↑⌈(Nat.cast p.totalDegree : ℝ) / D ^ 4⌉₊) wcd wce
                (@chainWW waW wbx wae wcb (@liftLe true 1 (↑⌈(Nat.cast p.totalDegree : ℝ) / D ^ 4⌉₊) (wbe.2 wbf)
                waE))))) (sumW (mulW 255 (testLT (minusW waz) (aP (plusW waw) wcf) wcO)) (mulW 255 (testLE (minusW
                (step wau)) (aP (plusW (step waB)) wcf) (@Rules.compareLe true false false 0 1 (↑⌈(Nat.cast
                p.totalDegree : ℝ) / D ^ 4⌉₊) ((Nat.cast p.totalDegree : ℝ) * (D ^ 4)⁻¹) wbf (endLE wcG (sM 2
                (minusW wcB)) 0 (sumW (sumW (sumW (sumW (testLE (minusW wcF) wcG wcd) (mulW 3455485 (testLT
                (Pack.zeroM (Pack.Env.mk 57790492 (Pack.up 57790492 (Pack.up 57790492 (Pack.up 57790492 (Pack.up
                57790492 (Pack.up 57790492 (Pack.up 57790492 (Pack.up 57790492 (Pack.up 57790492 (Pack.up 57790492
                (Pack.up 57790492 (Pack.up 57790492 (Pack.up 57790492 (Pack.up 57790492 (Pack.up 57790492 (Pack.up
                57790492 (Pack.up 57790492 (Pack.up 57790492 (Pack.up 57790492 (Pack.up 57790492 (Pack.up 57790492
                (Pack.up 57790492 1))))))))))))))))))))) wcy)) wcK waE))) (sumW (mulW 4504063 (testRev (minusW (step
                wcJ)) wcL waF)) (sumW (mulW 65535 (testRev (sM 10 (minusW wcC)) (plusW (step wcC)) wcM.2.1)) (mulW 1
                (testLT (minusW (step wcF)) (aP (plusW (step wcA)) wcK) waX.1))))) (sumW (sumW (mulW 65535 (testRev
                (nM (plusW (step wcD))) (plusW wcE) waI.1)) (mulW 65535 (testEq (minusW (step wcD)) (sP 3 (plusW
                wcC)) waK.2.1))) (sumW (mulW 458751 (testRev (minusW wcA) (plusW (step wcB)) waM)) (sumW (mulW
                458751 (testRev (aM (sM 3 (minusW (step wcz))) (minusW wcz)) (plusW wcA) waN)) (mulW 1376255
                (testRev wcN (plusW (step wcz)) waO)))))) (sumW (sumW (sumW (mulW 458751 (testRev (sM 3 (minusW
                (start wcy))) (plusW wcz) waP)) (mulW 5375 (testLE (sM 594 wcN) (sP 256 (plusW (start wcy))) waC)))
                (sumW (mulW 458751 (testLE (minusW (step wcB)) (plusW wcC) waU)) (sumW (testLT (sM 65536 (minusW
                wcH)) (aP (plusW wcF) (sP 1048576 wcK)) (((@Rules.log_rules true ((Nat.cast j : ℝ))).2).1 wce))
                (mulW 65535 (testLE (minusW (step wcC)) (plusW wcJ) (@liftLe true (D ^ 10) ((Nat.cast p.totalDegree
                : ℝ)) hbig (wcM.1 wbn))))))) (sumW (sumW (mulW 1 (testEq (minusW (step wcA)) (plusW wcB)
                ((((@Rules.max_rules ((Nat.cast p.totalDegree : ℝ) / D ^ 4) 0).2).2).2 (@RealTerm.weaken waW
                ((Nat.cast p.totalDegree : ℝ) * (D ^ 4)⁻¹) wbg)))) (mulW 65535 (testRev (aM (minusW wcI) (minusW
                wcE)) (plusW (step wcH)) wbs))) (sumW (mulW 65535 (testRev (aM (minusW wcJ) (minusW (step wcE)))
                (plusW wcI) wbt)) (sumW (mulW 65535 (testLE (minusW wcD) (aP (plusW wcH) (plusW (step wcE))) wcc))
                (mulW 65535 (testLT (minusW (step wcH)) (aP (plusW wcD) (sP 1 wcL)) wcO))))))) rfl))))))))) rfl)))
    · exact (let waa := @Rules.Scale.K true 2 1;
          let wab := @Rules.Scale.K true 5 1;
          let wac := @Rules.Scale.K true 125 1;
          let wad := @Rules.L true ((Nat.cast p.totalDegree : ℝ) * W);
          let wae := @Rules.Scale.K true 1000 1;
          let waf := @Rules.L true ((Nat.cast (degreeOf e p) : ℝ));
          let wag := @Rules.L true D;
          let wah := @Rules.L true 1000;
          let wai := @Rules.L true (D ^ 100);
          let waj := @Rules.L true ((Nat.cast (degreeOf e p) : ℝ) * ((2 + W / D ^ 100) * (Nat.cast p.totalDegree :
              ℝ)));
          let wak := @Rules.L true W;
          let wal := @Rules.L true (D ^ 4);
          let wam := @Rules.L true ((Nat.cast p.totalDegree : ℝ) * W * (D ^ 4)⁻¹);
          let wan := @Rules.L true (↑⌈(Nat.cast p.totalDegree : ℝ) / D ^ 4⌉₊);
          let wao := @Rules.L true (↑⌈(Nat.cast p.totalDegree : ℝ) / D ^ 4⌉₊ * ((Nat.cast p.totalDegree : ℝ) * W / D
              ^ 4));
          let wap := @Rules.L true (2 + W / D ^ 100);
          let waq := @Rules.L true ((2 + W / D ^ 100) * (Nat.cast p.totalDegree : ℝ));
          let war := @Rules.L true 2;
          let was := @Rules.L true ((D ^ 4)⁻¹);
          let wat := @Rules.L true ((Nat.cast p.totalDegree : ℝ));
          let wau := @Rules.L true ((Nat.cast p.totalDegree : ℝ) * (D ^ 4)⁻¹);
          let wav := stack waa (stack wab (stack wac (stack wad (stack wae (stack waf (stack wag (stack wah (stack
              wai (stack waj (stack wak (stack wal (stack wam (stack wan (stack wao (stack (@Rules.L true ((D ^
              100)⁻¹)) (stack (@Rules.L true (W * (D ^ 100)⁻¹)) (stack wap (stack waq (stack war (stack was (stack
              wat (stack 1 (stack wau (@Pack.Slots.nil 710608))))))))))))))))))))))));
          let waw := step (start wav);
          let wax := step (step waw);
          let way := step (step wax);
          let waz := step (step way);
          let waA := step (step waz);
          let waB := step (step waA);
          let waC := step (step waB);
          let waD := step (step waC);
          let waE := step (step waD);
          let waF := step (step waE);
          let waG := @Pack.Slots.nil 12;
          let waH := stack (W * (D ^ 100)⁻¹) (stack (2 + W / D ^ 100) (stack 2 waG));
          let waI := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) waH;
          let waJ := step (start waH);
          let waK := Pack.zeroM waI;
          let waL := stack 2 (stack 1 waG);
          let waM := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 1)) waL;
          let waN := step (start waL);
          let waO := @Rules.one_rule;
          let waP := @Rules.Scale.nat 2;
          let waQ := @Rules.Scale.linear 2 1 false 2 0 waP;
          let waR := endLT (Pack.zeroP waM) (minusW (start waL)) 0 (sumW (mulW 1 (testLT (Pack.zeroM waM) (plusW
              waN) waO)) (testRev (sM 2 (minusW waN)) (plusW (start waL)) waQ)) rfl;
          let waS := @Rules.mul_rules true W ((D ^ 100)⁻¹);
          let waT := @RealTerm.zero;
          let waU := @Rules.mul_rules true (D ^ 100) P;
          let waV := (@Rules.powEvenRules D 100 (@Rules.powEven 50)).1;
          let waW := @chainSW waT 1 P waO hp;
          let waX := @Rules.inv_rules true (D ^ 100);
          let waY := @Rules.add_rule 2 (W / D ^ 100);
          let waZ := endLT (Pack.zeroP waI) (minusW waJ) 0 (sumW (testLT waK (plusW (step waJ)) waR) (sumW (testLE
              waK (plusW (start waH)) (waS.2.2.2.2.1 (@chainWW waT (D ^ 100 * P) W (waU.2.2.2.2.1 waV
              (@RealTerm.weaken waT P waW)) hw) (waX.2.2.2.1 waV))) (testRev (aM (minusW (step waJ)) (minusW (start
              waH))) (plusW waJ) waY))) rfl;
          let wba := @Rules.L true P;
          let wbb := @Rules.L true (D ^ 100 * P);
          let wbc := @Rules.L true 1;
          let wbd := stack waa (stack wad (stack wak (stack wal (stack wam (stack wan (stack wao (stack was (stack
              wat (stack wau (stack wab (stack wac (stack wae (stack waf (stack wag (stack wba (stack wah (stack wai
              (stack waj (stack wbb (stack (W * (D ^ 100)⁻¹) (stack wap (stack waq (stack war (stack (2 + W / D ^
              100) (stack 2 (stack wbc (stack 1 (@Pack.Slots.nil 728186904))))))))))))))))))))))))))));
          let wbe := step (start wbd);
          let wbf := step (step wbe);
          let wbg := step (step wbf);
          let wbh := step (step wbg);
          let wbi := step (step wbh);
          let wbj := step (step wbi);
          let wbk := step (step wbj);
          let wbl := step (step wbk);
          let wbm := step (step wbl);
          let wbn := step (step wbm);
          let wbo := step (step wbn);
          let wbp := step (step wbo);
          let wbq := plusW (step wbp);
          let wbr := Pack.zeroM (Pack.Env.mk 728186904 (Pack.up 728186904 (Pack.up 728186904 (Pack.up 728186904
              (Pack.up 728186904 (Pack.up 728186904 (Pack.up 728186904 (Pack.up 728186904 (Pack.up 728186904
              (Pack.up 728186904 (Pack.up 728186904 (Pack.up 728186904 (Pack.up 728186904 (Pack.up 728186904
              (Pack.up 728186904 (Pack.up 728186904 (Pack.up 728186904 (Pack.up 728186904 (Pack.up 728186904
              (Pack.up 728186904 (Pack.up 728186904 (Pack.up 728186904 (Pack.up 728186904 (Pack.up 728186904
              (Pack.up 728186904 (Pack.up 728186904 (Pack.up 728186904 (Pack.up 728186904 (Pack.up 728186904
              1)))))))))))))))))))))))))))) wbd);
          let wbs := step (step wbp);
          let wbt := step (step wbs);
          let wbu := @Rules.log_one_rule true;
          let wbv := @Rules.Scale.linear war 1 false 1 0 @Rules.Scale.logTwo;
          let wbw := (@Rules.npowLit true D 100 rfl).2;
          let wbx := @Rules.inv_rules true (D ^ 4);
          let wby := plusW (step wbk);
          let wbz := (@Rules.npowLit true D 4 rfl).2;
          let wbA := @Rules.Scale.K2 true;
          let wbB := @Rules.Scale.nat 1000;
          let wbC := @Rules.Scale.liftUnit true 1000 false 1000 1 wbB;
          let wbD := @Rules.Scale.Kproduct true 1000 3 2 125 rfl rfl;
          let wbE := @Rules.Scale.Kpower true 125 3 5 rfl;
          let wbF := (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1;
          let wbG := stack 1000 (stack 1 (@Pack.Slots.nil 4004));
          let wbH := Pack.Env.mk 4004 (Pack.up 4004 (Pack.up 4004 1)) wbG;
          let wbI := step (start wbG);
          let wbJ := endLT (Pack.zeroP wbH) (minusW (start wbG)) 0 (sumW (mulW 999 (testLT (Pack.zeroM wbH) (plusW
              wbI) waO)) (testRev (sM 1000 (minusW wbI)) (plusW (start wbG)) (@Rules.Scale.linear 1000 1 false 1000
              0 wbB))) rfl;
          let wbK := @liftLe true 1000 D hd wbJ;
          let wbL := @liftLe true 1 P hp waO;
          let wbM := plusW (step wbh);
          let wbN := @chainSW waT 2 ((Nat.cast (degreeOf e p) : ℝ)) waR (@Asym.natLe 2 (degreeOf e p) h2);
          let wbO := @liftLe true ((Nat.cast (degreeOf e p) : ℝ)) ((Nat.cast p.totalDegree : ℝ)) hl wbN;
          let wbP := @chainSW waT 1000 D wbJ hd;
          let wbQ := waU.1 (wbw.1 wbP) waW;
          let wbR := @liftLe true (D ^ 100 * P) W hw wbQ;
          let wbS := waU.2.2.2.2.2.2.2.2.2.2.1 wbQ;
          let wbT := (@Rules.nat_ceil ((Nat.cast p.totalDegree : ℝ) / D ^ 4)).1;
          let wbU := @Rules.mul_rules true ((Nat.cast p.totalDegree : ℝ)) ((D ^ 4)⁻¹);
          let wbV := @chainSW waT ((Nat.cast (degreeOf e p) : ℝ)) ((Nat.cast p.totalDegree : ℝ)) wbN hl;
          let wbW := wbx.2.1 (wbz.1 wbP);
          let wbX := wbU.1 wbV wbW;
          let wbY := @liftLe true ((Nat.cast p.totalDegree : ℝ) * (D ^ 4)⁻¹) (↑⌈(Nat.cast p.totalDegree : ℝ) / D ^
              4⌉₊) wbT wbX;
          let wbZ := minusW (step wbh);
          let wca := wbU.2.2.2.2.2.2.2.2.2.2.1 wbX;
          let wcb := @Rules.mul_rules true ((Nat.cast p.totalDegree : ℝ)) W;
          let wcc := @chainSW waT (D ^ 100 * P) W wbQ hw;
          let wcd := wcb.1 wbV wcc;
          let wce := wcb.2.2.2.2.2.2.2.2.2.2.1 wcd;
          let wcf := @Rules.mul_rules true (2 + W / D ^ 100) ((Nat.cast p.totalDegree : ℝ));
          let wcg := wcf.1 waZ wbV;
          let wch := wcf.2.2.2.2.2.2.2.2.2.2.1 wcg;
          let wci := @Rules.mul_rules true ((Nat.cast p.totalDegree : ℝ) * W) ((D ^ 4)⁻¹);
          let wcj := wci.1 wcd wbW;
          let wck := wci.2.2.2.2.2.2.2.2.2.2.1 wcj;
          let wcl := @Rules.mul_rules true ((Nat.cast (degreeOf e p) : ℝ)) ((2 + W / D ^ 100) * (Nat.cast
              p.totalDegree : ℝ));
          let wcm := wcl.2.2.2.2.2.2.2.2.2.2.1 (wcl.1 wbN wcg);
          let wcn := @Rules.mul_rules true (↑⌈(Nat.cast p.totalDegree : ℝ) / D ^ 4⌉₊) ((Nat.cast p.totalDegree : ℝ)
              * W / D ^ 4);
          let wco := wcn.1 (@chainSW waT ((Nat.cast p.totalDegree : ℝ) * (D ^ 4)⁻¹) (↑⌈(Nat.cast p.totalDegree : ℝ)
              / D ^ 4⌉₊) wbX wbT) wcj;
          let wcp := wcn.2.2.2.2.2.2.2.2.2.2.1 wco;
          let wcq := step (step waF);
          let wcr := plusW (step way);
          let wcs := step (step wcq);
          let wct := minusW (step waF);
          let wcu := stack waa (stack wab (stack wac (stack (@Rules.L true ((Nat.cast p.totalDegree : ℝ) ^ 2 * W *
              (D ^ 20)⁻¹)) (stack wad (stack wae (stack wag (stack wah (stack (@Rules.L true (D ^ 20)) (stack wak
              (stack (@Rules.L true ((Nat.cast p.totalDegree : ℝ) ^ 2)) (stack wal (stack wam (stack wan (stack wao
              (stack (@Rules.L true ((D ^ 20)⁻¹)) (stack (@Rules.L true ((Nat.cast p.totalDegree : ℝ) ^ 2 * W))
              (stack war (stack was (stack wat (stack 1 (stack wau (@Pack.Slots.nil 97808))))))))))))))))))))));
          let wcv := step (start wcu);
          let wcw := step (step wcv);
          let wcx := step (step wcw);
          let wcy := step (step wcx);
          let wcz := step (step wcy);
          let wcA := step (step wcz);
          let wcB := step (step wcA);
          let wcC := step (step wcB);
          let wcD := step (step wcC);
          let wcE := step (step wcD);
          let wcF := @Rules.inv_rules true (D ^ 20);
          let wcG := plusW (step wcx);
          let wcH := (@Rules.npowLit true ((Nat.cast p.totalDegree : ℝ)) 2 rfl).2;
          let wcI := (@Rules.npowLit true D 20 rfl).2;
          let wcJ := step (step wcE);
          let wcK := minusW (step wcD);
          let wcL := @Rules.mul_rules true ((Nat.cast p.totalDegree : ℝ) ^ 2) W;
          let wcM := wcL.1 (wcH.1 wbV) wcc;
          let wcN := @Rules.mul_rules true ((Nat.cast p.totalDegree : ℝ) ^ 2 * W) ((D ^ 20)⁻¹);
          let wcO := start (stack (8 * (Nat.cast (degreeOf e p) : ℝ) ^ 2 + 2 * (Nat.cast (degreeOf e p) : ℝ) * (D ^
              10 * (Nat.cast p.totalDegree : ℝ) * P + (2 + W / D ^ 100) * (Nat.cast p.totalDegree : ℝ)) -
              ↑⌈(Nat.cast p.totalDegree : ℝ) / D ^ 4⌉₊ * ((Nat.cast p.totalDegree : ℝ) * W / D ^ 4)) (stack
              (-((Nat.cast p.totalDegree : ℝ) ^ 2 * W / D ^ 20)) (stack (↑⌈(Nat.cast p.totalDegree : ℝ) / D ^ 4⌉₊ *
              ((Nat.cast p.totalDegree : ℝ) * W / D ^ 4)) (stack ((Nat.cast (degreeOf e p) : ℝ) * ((2 + W / D ^ 100)
              * (Nat.cast p.totalDegree : ℝ))) (stack (8 * (Nat.cast (degreeOf e p) : ℝ) ^ 2 + 2 * (Nat.cast
              (degreeOf e p) : ℝ) * (D ^ 10 * (Nat.cast p.totalDegree : ℝ) * P + (2 + W / D ^ 100) * (Nat.cast
              p.totalDegree : ℝ))) (stack ((Nat.cast (degreeOf e p) : ℝ) * (D ^ 10 * (Nat.cast p.totalDegree : ℝ) *
              P)) (stack ((Nat.cast p.totalDegree : ℝ) ^ 2 * W * (D ^ 20)⁻¹) (stack ((D ^ 10 * (Nat.cast
              p.totalDegree : ℝ) * P + (2 + W / D ^ 100) * (Nat.cast p.totalDegree : ℝ)) * (Nat.cast (degreeOf e p)
              : ℝ)) (stack (2 * (Nat.cast (degreeOf e p) : ℝ) * (D ^ 10 * (Nat.cast p.totalDegree : ℝ) * P + (2 + W
              / D ^ 100) * (Nat.cast p.totalDegree : ℝ))) (stack (8 * (Nat.cast (degreeOf e p) : ℝ) ^ 2) (stack
              ((Nat.cast (degreeOf e p) : ℝ) ^ 2) (@Pack.Slots.nil 336))))))))))));
          let wcP := step (step wcO);
          let wcQ := step (step wcP);
          let wcR := step (step wcQ);
          let wcS := step (step wcR);
          let wcT := step (step wcS);
          let wcU := @Monomial.Proof.single (D ^ 10 * (Nat.cast p.totalDegree : ℝ) * P + (2 + W / D ^ 100) *
              (Nat.cast p.totalDegree : ℝ));
          let wcV := @Monomial.Proof.single (2 * (Nat.cast (degreeOf e p) : ℝ));
          let wcW := @Monomial.Proof.right ((D ^ 10 * (Nat.cast p.totalDegree : ℝ) * P + (2 + W / D ^ 100) *
              (Nat.cast p.totalDegree : ℝ)) * 1);
          let wcX := @Monomial.Proof.left ((D ^ 10 * (Nat.cast p.totalDegree : ℝ) * P + (2 + W / D ^ 100) *
              (Nat.cast p.totalDegree : ℝ)) * 1);
          let wcY := @Monomial.Proof.single ((Nat.cast (degreeOf e p) : ℝ));
          let wcZ := @RealTerm.scale 8 ((Nat.cast (degreeOf e p) : ℝ) * (D ^ 10 * (Nat.cast p.totalDegree : ℝ) *
              P));
          let wda := @Rules.L true ((Nat.cast (degreeOf e p) : ℝ) * (D ^ 10 * (Nat.cast p.totalDegree : ℝ) * P));
          let wdb := stack waa (stack wad (stack wak (stack wal (stack wam (stack wan (stack wao (stack was (stack
              wat (stack wau (stack wab (stack wac (stack wae (stack waf (stack wag (stack (@Rules.L true (D ^ 10))
              (stack wba (stack wah (stack wai (stack wbb (stack wda (stack war (stack (@Rules.L true (D ^ 10 *
              (Nat.cast p.totalDegree : ℝ))) (stack (@Rules.L true (D ^ 10 * (Nat.cast p.totalDegree : ℝ) * P))
              (stack 1 (@Pack.Slots.nil 1274160)))))))))))))))))))))))));
          let wdc := step (start wdb);
          let wdd := step (step wdc);
          let wde := step (step wdd);
          let wdf := step (step wde);
          let wdg := step (step wdf);
          let wdh := step (step wdg);
          let wdi := step (step wdh);
          let wdj := step (step wdi);
          let wdk := step (step wdj);
          let wdl := step (step wdk);
          let wdm := step (step wdl);
          let wdn := plusW (step wdf);
          let wdo := step (step wdm);
          let wdp := plusW (step wdi);
          let wdq := (@Rules.npowLit true D 10 rfl).2;
          let wdr := @Rules.mul_rules true (D ^ 10) ((Nat.cast p.totalDegree : ℝ));
          let wds := wdr.1 (wdq.1 wbP) wbV;
          let wdt := @Rules.mul_rules true (D ^ 10 * (Nat.cast p.totalDegree : ℝ)) P;
          let wdu := wdt.1 wds waW;
          let wdv := @Rules.mul_rules true ((Nat.cast (degreeOf e p) : ℝ)) (D ^ 10 * (Nat.cast p.totalDegree : ℝ) *
              P);
          let wdw := minusW (step wdf);
          let wdx := @RealTerm.scale 32 ((Nat.cast (degreeOf e p) : ℝ) ^ 2);
          let wdy := @Rules.L true ((Nat.cast (degreeOf e p) : ℝ) ^ 2);
          let wdz := stack waa (stack wab (stack wdy (stack wac (stack wad (stack wae (stack waf (stack wag (stack
              wah (stack wba (stack wai (stack wak (stack wbb (stack wal (stack wam (stack wan (stack wao (stack war
              (stack was (stack wbc (stack wat (stack 1 (stack wau (@Pack.Slots.nil 710352)))))))))))))))))))))));
          let wdA := step (start wdz);
          let wdB := step (step wdA);
          let wdC := step (step wdB);
          let wdD := step (step wdC);
          let wdE := step (step wdD);
          let wdF := step (step wdE);
          let wdG := step (step wdF);
          let wdH := step (step wdG);
          let wdI := step (step wdH);
          let wdJ := step (step wdI);
          let wdK := Pack.zeroM (Pack.Env.mk 710352 (Pack.up 710352 (Pack.up 710352 (Pack.up 710352 (Pack.up 710352
              (Pack.up 710352 (Pack.up 710352 (Pack.up 710352 (Pack.up 710352 (Pack.up 710352 (Pack.up 710352
              (Pack.up 710352 (Pack.up 710352 (Pack.up 710352 (Pack.up 710352 (Pack.up 710352 (Pack.up 710352
              (Pack.up 710352 (Pack.up 710352 (Pack.up 710352 (Pack.up 710352 (Pack.up 710352 (Pack.up 710352
              (Pack.up 710352 1))))))))))))))))))))))) wdz);
          let wdL := step (step wdJ);
          let wdM := minusW (step wdJ);
          let wdN := minusW (step wdI);
          Classical.byContradiction (fun hB2594 => @splitGuard (↑⌈(Nat.cast p.totalDegree : ℝ) / D ^ 4⌉₊ *
              ((Nat.cast p.totalDegree : ℝ) * W / D ^ 4)) (@RealTerm.scale 8 ((Nat.cast (degreeOf e p) : ℝ) * ((2 +
              W / D ^ 100) * (Nat.cast p.totalDegree : ℝ)))) (fun hB1242 =>
          let wdO := @Rules.compareLe true false false 0 3 (↑⌈(Nat.cast p.totalDegree : ℝ) / D ^ 4⌉₊ * ((Nat.cast
              p.totalDegree : ℝ) * W / D ^ 4)) ((Nat.cast (degreeOf e p) : ℝ) * ((2 + W / D ^ 100) * (Nat.cast
              p.totalDegree : ℝ))) wco hB1242;
          endW (sumW (sumW (sumW (sumW (mulW 63 (testLE (minusW waE) (aP (plusW (step waD)) (sP 1 (plusW waF)))
              (@Rules.compareLe true false false 0 1 (2 + W / D ^ 100) (W * (D ^ 100)⁻¹) waZ (endLE wbq (sM 2
              (minusW (step wbn))) 0 (sumW (sumW (sumW (sumW (mulW 58812411 (testLT wbr (plusW wbt) waO)) (sumW
              (mulW 65535 (testRev wbr (plusW (step wbs)) wbu)) (mulW 1 (testEq (minusW wbs) (sP 2 (plusW wbt))
              waQ)))) (sumW (mulW 59860991 (testRev (minusW wbt) (plusW wbp) wbv)) (sumW (mulW 65535 (testRev (sM
              100 (minusW (step wbk))) (plusW wbm) wbw.2.1)) (mulW 131071 (testRev (nM (plusW wbf)) (plusW wbh)
              wbx.1))))) (sumW (sumW (mulW 131071 (testEq (minusW wbf) (sP 4 wby) wbz.2.1)) (sumW (mulW 18087935
              (testRev (minusW wbp) (plusW (start wbd)) wbA)) (mulW 1 (testEq (minusW (step wbp)) (aP (plusW wbs)
              (plusW (step wbn))) waY)))) (sumW (sumW (mulW 6029311 (testRev (minusW (step wbj)) (plusW (step wbl))
              wbC)) (mulW 6029311 (testRev (aM (sM 3 (minusW (start wbd))) (minusW wbj)) (plusW (step wbj)) wbD)))
              (sumW (mulW 6029311 (testRev (sM 3 (minusW (step wbi))) (plusW wbj) wbE)) (mulW 70655 (testLE (sM 594
              (minusW wbp)) (sP 256 (plusW (step wbi))) wbF)))))) (sumW (sumW (sumW (mulW 6029311 (testLE (minusW
              (step wbl)) wby wbK)) (sumW (mulW 65535 (testLE (minusW (step wbs)) (plusW wbl) wbL)) (mulW 65535
              (testLE (minusW wbk) wbM wbO)))) (sumW (sumW (mulW 65535 (testLE (minusW wbn) (plusW (step wbe)) wbR))
              (mulW 65535 (testRev (aM (minusW wbm) (minusW wbl)) (plusW wbn) wbS))) (sumW (mulW 65535 (testLE
              (minusW wbi) (plusW wbg) wbY)) (mulW 65535 (testRev (aM wbZ (minusW wbh)) (plusW wbi) wca))))) (sumW
              (sumW (testLT (sM 65536 (minusW wbo)) (aP wbq (sP 1048576 (plusW wbt))) (((@Rules.log_rules true (2 +
              W / D ^ 100)).2).1 (@RealTerm.weaken waT (2 + W / D ^ 100) waZ))) (sumW (mulW 65535 (testRev (aM wbZ
              (minusW (step wbe))) (plusW wbe) wce)) (mulW 65535 (testEq (minusW (step wbo)) (aP (plusW wbo) wbM)
              wch)))) (sumW (sumW (mulW 65535 (testRev (aM (minusW wbe) (minusW wbh)) (plusW (step wbf)) wck)) (mulW
              65535 (testEq (minusW (step wbm)) (aP (plusW wbk) (plusW (step wbo))) wcm))) (sumW (mulW 65535
              (testRev (aM (minusW wbg) (minusW (step wbf))) (plusW (step wbg)) wcp)) (mulW 65535 (testLE (minusW
              (step wbg)) (aP (plusW (step wbm)) (sP 3 (plusW wbp))) wdO))))))) rfl)))) (mulW 58393 (testLT
              (Pack.zeroM (Pack.Env.mk 710608 (Pack.up 710608 (Pack.up 710608 (Pack.up 710608 (Pack.up 710608
              (Pack.up 710608 (Pack.up 710608 (Pack.up 710608 (Pack.up 710608 (Pack.up 710608 (Pack.up 710608
              (Pack.up 710608 (Pack.up 710608 (Pack.up 710608 (Pack.up 710608 (Pack.up 710608 (Pack.up 710608
              (Pack.up 710608 (Pack.up 710608 (Pack.up 710608 (Pack.up 710608 (Pack.up 710608 (Pack.up 710608
              (Pack.up 710608 (Pack.up 710608 1)))))))))))))))))))))))) wav)) (plusW (step wcq)) waO))) (sumW (mulW
              58393 (testRev (minusW (step wcq)) (plusW waF) wbv)) (sumW (mulW 63 (testRev (sM 100 (minusW (step
              way))) (plusW (step waz)) wbw.2.1)) (mulW 127 (testRev (nM (plusW waB)) (plusW (step waF)) wbx.1)))))
              (sumW (sumW (mulW 127 (testEq (minusW waB) (sP 4 wcr) wbz.2.1)) (sumW (mulW 17663 (testRev (minusW
              waF) (plusW (start wav)) wbA)) (mulW 63 (testEq (minusW waD) (minusW (step waz)) waX.1)))) (sumW (mulW
              5887 (testRev (minusW (step wax)) (plusW waz) wbC)) (sumW (mulW 5887 (testRev (aM (sM 3 (minusW (start
              wav))) (minusW (step waw))) (plusW (step wax)) wbD)) (mulW 5887 (testRev (sM 3 (minusW waw)) (plusW
              (step waw)) wbE)))))) (sumW (sumW (sumW (mulW 68 (testLE (sM 594 (minusW waF)) (sP 256 (plusW waw))
              wbF)) (sumW (mulW 5887 (testLE (minusW waz) wcr wbK)) (mulW 63 (testLE (minusW way) (plusW wcq)
              wbO)))) (sumW (mulW 63 (testLE (minusW wcs) (plusW waC) wbY)) (sumW (mulW 63 (testRev (aM (minusW wcq)
              wct) (plusW wcs) wca)) (mulW 63 (testRev (aM (minusW wcq) (minusW (step waA))) (plusW wax) wce)))))
              (sumW (sumW (mulW 63 (testEq (minusW (step waE)) (aP (plusW waE) (plusW wcq)) wch)) (sumW (mulW 63
              (testEq (minusW (step waD)) (aP (plusW (step waA)) (plusW waD)) (waS.2.2.2.2.2.2.2.2.2.2.1 (waS.1 wcc
              (waX.2.1 (wbw.1 wbP)))))) (mulW 63 (testRev (aM (minusW wax) wct) (plusW (step waB)) wck)))) (sumW
              (mulW 63 (testEq (minusW waA) (aP (plusW way) (plusW (step waE))) wcm)) (sumW (mulW 63 (testRev (aM
              (minusW waC) (minusW (step waB))) (plusW (step waC)) wcp)) (mulW 63 (testLE (minusW (step waC)) (aP
              (plusW waA) (sP 3 (plusW waF))) wdO))))))) rfl) (fun hB2592 => endW (sumW (sumW (sumW (sumW (mulW 8
              (testLE (sM 594 (minusW wcD)) (sP 256 (plusW wcv)) wbF)) (mulW 7521 (testLT (Pack.zeroM (Pack.Env.mk
              97808 (Pack.up 97808 (Pack.up 97808 (Pack.up 97808 (Pack.up 97808 (Pack.up 97808 (Pack.up 97808
              (Pack.up 97808 (Pack.up 97808 (Pack.up 97808 (Pack.up 97808 (Pack.up 97808 (Pack.up 97808 (Pack.up
              97808 (Pack.up 97808 (Pack.up 97808 (Pack.up 97808 (Pack.up 97808 (Pack.up 97808 (Pack.up 97808
              (Pack.up 97808 (Pack.up 97808 (Pack.up 97808 1)))))))))))))))))))))) wcu)) (plusW (step wcE)) waO)))
              (sumW (mulW 7521 (testRev (minusW (step wcE)) (plusW wcD) wbv)) (sumW (mulW 127 (testRev (nM (plusW
              wcA)) (plusW (step wcD)) wbx.1)) (mulW 63 (testEq (minusW wcC) (minusW (step wcy)) wcF.1))))) (sumW
              (sumW (mulW 127 (testEq (minusW wcA) (sP 4 wcG) wbz.2.1)) (mulW 63 (testEq (minusW (step wcz)) (sP 2
              (plusW wcE)) wcH.2.1))) (sumW (mulW 63 (testRev (sM 20 (minusW (step wcx))) (plusW (step wcy))
              wcI.2.1)) (sumW (mulW 2303 (testRev (minusW wcD) (plusW (start wcu)) wbA)) (mulW 767 (testRev (minusW
              wcx) (plusW wcy) wbC)))))) (sumW (sumW (sumW (mulW 767 (testRev (aM (sM 3 (minusW (start wcu)))
              (minusW (step wcv))) (plusW wcx) wbD)) (mulW 767 (testRev (sM 3 (minusW wcv)) (plusW (step wcv))
              wbE))) (sumW (mulW 767 (testLE (minusW wcy) wcG wbK)) (sumW (mulW 63 (testLE (minusW wcJ) (plusW wcB)
              wbY)) (mulW 63 (testRev (aM (minusW wcE) wcK) (plusW wcJ) wca))))) (sumW (sumW (mulW 63 (testEq
              (minusW (step wcC)) (aP (plusW (step wcz)) (plusW wcz)) (wcL.2.2.2.2.2.2.2.2.2.2.1 wcM))) (sumW (mulW
              63 (testRev (aM (minusW wcE) (minusW wcz)) (plusW (step wcw)) wce)) (mulW 63 (testEq (minusW wcw) (aP
              (plusW (step wcC)) (plusW wcC)) (wcN.2.2.2.2.2.2.2.2.2.2.1 (wcN.1 wcM (wcF.2.1 (wcI.1 wbP))))))))
              (sumW (mulW 63 (testRev (aM (minusW (step wcw)) wcK) (plusW (step wcA)) wck)) (sumW (mulW 63 (testRev
              (aM (minusW wcB) (minusW (step wcA))) (plusW (step wcB)) wcp)) (mulW 63 (testLE (minusW (step wcB))
              (aP (plusW wcw) (sP 2 (plusW wcD))) (@Rules.compareLe true false false 0 2 (↑⌈(Nat.cast p.totalDegree
              : ℝ) / D ^ 4⌉₊ * ((Nat.cast p.totalDegree : ℝ) * W / D ^ 4)) ((Nat.cast p.totalDegree : ℝ) ^ 2 * W *
              (D ^ 20)⁻¹) wco (endLE (plusW wcP) (sM 4 (minusW wcR)) 0 (sumW (sumW (sumW (mulW 3 (testLT (minusW
              (step wcO)) (plusW wcO) (@Asym.realNLe (8 * (Nat.cast (degreeOf e p) : ℝ) ^ 2 + 2 * (Nat.cast
              (degreeOf e p) : ℝ) * (D ^ 10 * (Nat.cast p.totalDegree : ℝ) * P + (2 + W / D ^ 100) * (Nat.cast
              p.totalDegree : ℝ)) - ↑⌈(Nat.cast p.totalDegree : ℝ) / D ^ 4⌉₊ * ((Nat.cast p.totalDegree : ℝ) * W / D
              ^ 4)) (-((Nat.cast p.totalDegree : ℝ) ^ 2 * W / D ^ 20)) hB2594))) (mulW 3 (testRev (nM (plusW wcR))
              (plusW (step wcO)) (@Rules.neg_rule ((Nat.cast p.totalDegree : ℝ) ^ 2 * W / D ^ 20))))) (sumW (mulW 3
              (testEq (minusW wcO) (aP (plusW wcQ) (minusW wcP)) (@Rules.sub_rule (8 * (Nat.cast (degreeOf e p) : ℝ)
              ^ 2 + 2 * (Nat.cast (degreeOf e p) : ℝ) * (D ^ 10 * (Nat.cast p.totalDegree : ℝ) * P + (2 + W / D ^
              100) * (Nat.cast p.totalDegree : ℝ))) (↑⌈(Nat.cast p.totalDegree : ℝ) / D ^ 4⌉₊ * ((Nat.cast
              p.totalDegree : ℝ) * W / D ^ 4))))) (sumW (mulW 3 (testEq (minusW wcQ) (aP (plusW (step wcS)) (plusW
              wcS)) (@Rules.add_rule (8 * (Nat.cast (degreeOf e p) : ℝ) ^ 2) (2 * (Nat.cast (degreeOf e p) : ℝ) * (D
              ^ 10 * (Nat.cast p.totalDegree : ℝ) * P + (2 + W / D ^ 100) * (Nat.cast p.totalDegree : ℝ)))))) (mulW
              3 (testEq (minusW (step wcS)) (sP 8 (plusW wcT)) (@Rules.Scale.linear (8 * (Nat.cast (degreeOf e p) :
              ℝ) ^ 2) ((Nat.cast (degreeOf e p) : ℝ) ^ 2) false 8 0 (@Rules.Scale.left 8 ((Nat.cast (degreeOf e p) :
              ℝ) ^ 2) false 8 1 (@Rules.Scale.nat 8)))))))) (sumW (sumW (mulW 3 (testEq (minusW wcS) (sP 2 (plusW
              (step wcR))) (@Monomial.Proof.dist (D ^ 10 * (Nat.cast p.totalDegree : ℝ) * P + (2 + W / D ^ 100) *
              (Nat.cast p.totalDegree : ℝ)) (2 * (Nat.cast (degreeOf e p) : ℝ)) (@RealTerm.scale 2 ((Nat.cast
              (degreeOf e p) : ℝ))) (2 * (Nat.cast (degreeOf e p) : ℝ) * (D ^ 10 * (Nat.cast p.totalDegree : ℝ) * P
              + (2 + W / D ^ 100) * (Nat.cast p.totalDegree : ℝ))) (@RealTerm.scale 2 ((D ^ 10 * (Nat.cast
              p.totalDegree : ℝ) * P + (2 + W / D ^ 100) * (Nat.cast p.totalDegree : ℝ)) * (Nat.cast (degreeOf e p)
              : ℝ))) (@Monomial.Proof.join ((D ^ 10 * (Nat.cast p.totalDegree : ℝ) * P + (2 + W / D ^ 100) *
              (Nat.cast p.totalDegree : ℝ)) * (2 * (Nat.cast (degreeOf e p) : ℝ))) (2 * (Nat.cast (degreeOf e p) :
              ℝ) * (D ^ 10 * (Nat.cast p.totalDegree : ℝ) * P + (2 + W / D ^ 100) * (Nat.cast p.totalDegree : ℝ)))
              (2 * (Nat.cast (degreeOf e p) : ℝ) * ((D ^ 10 * (Nat.cast p.totalDegree : ℝ) * P + (2 + W / D ^ 100) *
              (Nat.cast p.totalDegree : ℝ)) * 1)) (@Monomial.Proof.merge (D ^ 10 * (Nat.cast p.totalDegree : ℝ) * P
              + (2 + W / D ^ 100) * (Nat.cast p.totalDegree : ℝ)) (2 * (Nat.cast (degreeOf e p) : ℝ)) ((D ^ 10 *
              (Nat.cast p.totalDegree : ℝ) * P + (2 + W / D ^ 100) * (Nat.cast p.totalDegree : ℝ)) * 1) (2 *
              (Nat.cast (degreeOf e p) : ℝ) * 1) (2 * (Nat.cast (degreeOf e p) : ℝ) * ((D ^ 10 * (Nat.cast
              p.totalDegree : ℝ) * P + (2 + W / D ^ 100) * (Nat.cast p.totalDegree : ℝ)) * 1)) wcU wcV
              (@Monomial.Proof.takeR (2 * (Nat.cast (degreeOf e p) : ℝ)) ((D ^ 10 * (Nat.cast p.totalDegree : ℝ) * P
              + (2 + W / D ^ 100) * (Nat.cast p.totalDegree : ℝ)) * 1) 1 ((D ^ 10 * (Nat.cast p.totalDegree : ℝ) * P
              + (2 + W / D ^ 100) * (Nat.cast p.totalDegree : ℝ)) * 1) wcW)) (@Monomial.Proof.merge (2 * (Nat.cast
              (degreeOf e p) : ℝ)) (D ^ 10 * (Nat.cast p.totalDegree : ℝ) * P + (2 + W / D ^ 100) * (Nat.cast
              p.totalDegree : ℝ)) (2 * (Nat.cast (degreeOf e p) : ℝ) * 1) ((D ^ 10 * (Nat.cast p.totalDegree : ℝ) *
              P + (2 + W / D ^ 100) * (Nat.cast p.totalDegree : ℝ)) * 1) (2 * (Nat.cast (degreeOf e p) : ℝ) * ((D ^
              10 * (Nat.cast p.totalDegree : ℝ) * P + (2 + W / D ^ 100) * (Nat.cast p.totalDegree : ℝ)) * 1)) wcV
              wcU (@Monomial.Proof.takeL (2 * (Nat.cast (degreeOf e p) : ℝ)) 1 ((D ^ 10 * (Nat.cast p.totalDegree :
              ℝ) * P + (2 + W / D ^ 100) * (Nat.cast p.totalDegree : ℝ)) * 1) ((D ^ 10 * (Nat.cast p.totalDegree :
              ℝ) * P + (2 + W / D ^ 100) * (Nat.cast p.totalDegree : ℝ)) * 1) wcX))) (@Monomial.Proof.scale (D ^ 10
              * (Nat.cast p.totalDegree : ℝ) * P + (2 + W / D ^ 100) * (Nat.cast p.totalDegree : ℝ)) 2 ((Nat.cast
              (degreeOf e p) : ℝ)) ((D ^ 10 * (Nat.cast p.totalDegree : ℝ) * P + (2 + W / D ^ 100) * (Nat.cast
              p.totalDegree : ℝ)) * (Nat.cast (degreeOf e p) : ℝ)) (@Monomial.Proof.rfl' ((D ^ 10 * (Nat.cast
              p.totalDegree : ℝ) * P + (2 + W / D ^ 100) * (Nat.cast p.totalDegree : ℝ)) * (Nat.cast (degreeOf e p)
              : ℝ)))) (@Rules.Scale.linear (2 * (Nat.cast (degreeOf e p) : ℝ)) ((Nat.cast (degreeOf e p) : ℝ)) false
              2 0 (@Rules.Scale.left 2 ((Nat.cast (degreeOf e p) : ℝ)) false 2 1 waP))))) (mulW 7 (testEq (minusW
              (step wcR)) (aP (plusW (step wcQ)) (plusW (step wcP))) (@Monomial.Proof.dist ((Nat.cast (degreeOf e p)
              : ℝ)) (D ^ 10 * (Nat.cast p.totalDegree : ℝ) * P + (2 + W / D ^ 100) * (Nat.cast p.totalDegree : ℝ))
              (@RealTerm.add (D ^ 10 * (Nat.cast p.totalDegree : ℝ) * P) ((2 + W / D ^ 100) * (Nat.cast
              p.totalDegree : ℝ))) ((D ^ 10 * (Nat.cast p.totalDegree : ℝ) * P + (2 + W / D ^ 100) * (Nat.cast
              p.totalDegree : ℝ)) * (Nat.cast (degreeOf e p) : ℝ)) (@RealTerm.add ((Nat.cast (degreeOf e p) : ℝ) *
              (D ^ 10 * (Nat.cast p.totalDegree : ℝ) * P)) ((Nat.cast (degreeOf e p) : ℝ) * ((2 + W / D ^ 100) *
              (Nat.cast p.totalDegree : ℝ)))) (@Monomial.Proof.join ((Nat.cast (degreeOf e p) : ℝ) * (D ^ 10 *
              (Nat.cast p.totalDegree : ℝ) * P + (2 + W / D ^ 100) * (Nat.cast p.totalDegree : ℝ))) ((D ^ 10 *
              (Nat.cast p.totalDegree : ℝ) * P + (2 + W / D ^ 100) * (Nat.cast p.totalDegree : ℝ)) * (Nat.cast
              (degreeOf e p) : ℝ)) ((Nat.cast (degreeOf e p) : ℝ) * ((D ^ 10 * (Nat.cast p.totalDegree : ℝ) * P + (2
              + W / D ^ 100) * (Nat.cast p.totalDegree : ℝ)) * 1)) (@Monomial.Proof.merge ((Nat.cast (degreeOf e p)
              : ℝ)) (D ^ 10 * (Nat.cast p.totalDegree : ℝ) * P + (2 + W / D ^ 100) * (Nat.cast p.totalDegree : ℝ))
              ((Nat.cast (degreeOf e p) : ℝ) * 1) ((D ^ 10 * (Nat.cast p.totalDegree : ℝ) * P + (2 + W / D ^ 100) *
              (Nat.cast p.totalDegree : ℝ)) * 1) ((Nat.cast (degreeOf e p) : ℝ) * ((D ^ 10 * (Nat.cast p.totalDegree
              : ℝ) * P + (2 + W / D ^ 100) * (Nat.cast p.totalDegree : ℝ)) * 1)) wcY wcU (@Monomial.Proof.takeL
              ((Nat.cast (degreeOf e p) : ℝ)) 1 ((D ^ 10 * (Nat.cast p.totalDegree : ℝ) * P + (2 + W / D ^ 100) *
              (Nat.cast p.totalDegree : ℝ)) * 1) ((D ^ 10 * (Nat.cast p.totalDegree : ℝ) * P + (2 + W / D ^ 100) *
              (Nat.cast p.totalDegree : ℝ)) * 1) wcX)) (@Monomial.Proof.merge (D ^ 10 * (Nat.cast p.totalDegree : ℝ)
              * P + (2 + W / D ^ 100) * (Nat.cast p.totalDegree : ℝ)) ((Nat.cast (degreeOf e p) : ℝ)) ((D ^ 10 *
              (Nat.cast p.totalDegree : ℝ) * P + (2 + W / D ^ 100) * (Nat.cast p.totalDegree : ℝ)) * 1) ((Nat.cast
              (degreeOf e p) : ℝ) * 1) ((Nat.cast (degreeOf e p) : ℝ) * ((D ^ 10 * (Nat.cast p.totalDegree : ℝ) * P
              + (2 + W / D ^ 100) * (Nat.cast p.totalDegree : ℝ)) * 1)) wcU wcY (@Monomial.Proof.takeR ((Nat.cast
              (degreeOf e p) : ℝ)) ((D ^ 10 * (Nat.cast p.totalDegree : ℝ) * P + (2 + W / D ^ 100) * (Nat.cast
              p.totalDegree : ℝ)) * 1) 1 ((D ^ 10 * (Nat.cast p.totalDegree : ℝ) * P + (2 + W / D ^ 100) * (Nat.cast
              p.totalDegree : ℝ)) * 1) wcW))) (@Monomial.Proof.add ((Nat.cast (degreeOf e p) : ℝ)) (D ^ 10 *
              (Nat.cast p.totalDegree : ℝ) * P) ((2 + W / D ^ 100) * (Nat.cast p.totalDegree : ℝ)) ((Nat.cast
              (degreeOf e p) : ℝ) * (D ^ 10 * (Nat.cast p.totalDegree : ℝ) * P)) ((Nat.cast (degreeOf e p) : ℝ) *
              ((2 + W / D ^ 100) * (Nat.cast p.totalDegree : ℝ))) (@Monomial.Proof.rfl' ((Nat.cast (degreeOf e p) :
              ℝ) * (D ^ 10 * (Nat.cast p.totalDegree : ℝ) * P))) (@Monomial.Proof.rfl' ((Nat.cast (degreeOf e p) :
              ℝ) * ((2 + W / D ^ 100) * (Nat.cast p.totalDegree : ℝ))))) (@Rules.add_rule (D ^ 10 * (Nat.cast
              p.totalDegree : ℝ) * P) ((2 + W / D ^ 100) * (Nat.cast p.totalDegree : ℝ))))))) (sumW (testLT (sM 8
              (minusW (step wcQ))) (plusW wcP) (@RealTerm.notLe (↑⌈(Nat.cast p.totalDegree : ℝ) / D ^ 4⌉₊ *
              ((Nat.cast p.totalDegree : ℝ) * W / D ^ 4)) wcZ (@revLe (@RealTerm.le (↑⌈(Nat.cast p.totalDegree : ℝ)
              / D ^ 4⌉₊ * ((Nat.cast p.totalDegree : ℝ) * W / D ^ 4)) wcZ) wao (@RealTerm.add wda (@RealTerm.scale 3
              war)) (@Rules.compareLe true false false 0 3 (↑⌈(Nat.cast p.totalDegree : ℝ) / D ^ 4⌉₊ * ((Nat.cast
              p.totalDegree : ℝ) * W / D ^ 4)) ((Nat.cast (degreeOf e p) : ℝ) * (D ^ 10 * (Nat.cast p.totalDegree :
              ℝ) * P)) wco) (endLT (aP (plusW (step wdl)) (sP 3 (plusW wdm))) (minusW (step wde)) 127 (sumW (sumW
              (sumW (sumW (mulW 127 (testLE (minusW wdi) wdn wbO)) (mulW 104165 (testLT (Pack.zeroM (Pack.Env.mk
              1274160 (Pack.up 1274160 (Pack.up 1274160 (Pack.up 1274160 (Pack.up 1274160 (Pack.up 1274160 (Pack.up
              1274160 (Pack.up 1274160 (Pack.up 1274160 (Pack.up 1274160 (Pack.up 1274160 (Pack.up 1274160 (Pack.up
              1274160 (Pack.up 1274160 (Pack.up 1274160 (Pack.up 1274160 (Pack.up 1274160 (Pack.up 1274160 (Pack.up
              1274160 (Pack.up 1274160 (Pack.up 1274160 (Pack.up 1274160 (Pack.up 1274160 (Pack.up 1274160 (Pack.up
              1274160 (Pack.up 1274160 1))))))))))))))))))))))))) wdb)) (plusW (step wdo)) waO))) (sumW (mulW 104165
              (testRev (minusW (step wdo)) (plusW wdm) wbv)) (sumW (mulW 127 (testEq (minusW wdj) (sP 10 wdp)
              wdq.2.1)) (mulW 127 (testRev (sM 100 (minusW (step wdi))) (plusW (step wdk)) wbw.2.1))))) (sumW (sumW
              (mulW 255 (testRev (nM (plusW wdd)) (plusW wdf) wbx.1)) (sumW (mulW 255 (testEq (minusW wdd) (sP 4
              wdp) wbz.2.1)) (mulW 31487 (testRev (minusW wdm) (plusW (start wdb)) wbA)))) (sumW (mulW 10495
              (testRev (minusW (step wdh)) (plusW wdk) wbC)) (sumW (mulW 10495 (testRev (aM (sM 3 (minusW (start
              wdb))) (minusW wdh)) (plusW (step wdh)) wbD)) (mulW 10495 (testRev (sM 3 (minusW (step wdg))) (plusW
              wdh) wbE)))))) (sumW (sumW (sumW (mulW 122 (testLE (sM 594 (minusW wdm)) (sP 256 (plusW (step wdg)))
              wbF)) (sumW (mulW 10495 (testLE (minusW wdk) wdp wbK)) (mulW 127 (testEq (minusW (step wdm)) (aP
              (plusW wdj) wdn) (wdr.2.2.2.2.2.2.2.2.2.2.1 wds))))) (sumW (mulW 127 (testEq (minusW wdo) (aP (plusW
              (step wdm)) (plusW (step wdj))) (wdt.2.2.2.2.2.2.2.2.2.2.1 wdu))) (sumW (mulW 127 (testEq (minusW
              (step wdl)) (aP (plusW wdi) (plusW wdo)) (wdv.2.2.2.2.2.2.2.2.2.2.1 (wdv.1 wbN wdu)))) (mulW 127
              (testLE (minusW wdl) (plusW (step wdc)) wbR))))) (sumW (sumW (mulW 127 (testRev (aM (minusW (step
              wdk)) (minusW (step wdj))) (plusW wdl) wbS)) (sumW (mulW 127 (testLE (minusW wdg) (plusW wde) wbY))
              (mulW 127 (testRev (aM wdw (minusW wdf)) (plusW wdg) wca)))) (sumW (mulW 127 (testRev (aM wdw (minusW
              (step wdc))) (plusW wdc) wce)) (sumW (mulW 127 (testRev (aM (minusW wdc) (minusW wdf)) (plusW (step
              wdd)) wck)) (mulW 127 (testRev (aM (minusW wde) (minusW (step wdd))) (plusW (step wde)) wcp)))))))
              rfl)))) (sumW (testLT (sM 8 (minusW (step wcP))) (plusW wcP) hB2592) (testLT (sM 32 (minusW wcT))
              (plusW wcP) (@RealTerm.notLe (↑⌈(Nat.cast p.totalDegree : ℝ) / D ^ 4⌉₊ * ((Nat.cast p.totalDegree : ℝ)
              * W / D ^ 4)) wdx (@revLe (@RealTerm.le (↑⌈(Nat.cast p.totalDegree : ℝ) / D ^ 4⌉₊ * ((Nat.cast
              p.totalDegree : ℝ) * W / D ^ 4)) wdx) wao (@RealTerm.add wdy (@RealTerm.scale 5 war))
              (@Rules.compareLe true false false 0 5 (↑⌈(Nat.cast p.totalDegree : ℝ) / D ^ 4⌉₊ * ((Nat.cast
              p.totalDegree : ℝ) * W / D ^ 4)) ((Nat.cast (degreeOf e p) : ℝ) ^ 2) wco) (endLT (aP (plusW (step
              wdA)) (sP 5 (plusW wdI))) (minusW (step wdH)) 63 (sumW (sumW (sumW (sumW (mulW 127 (testLE (minusW
              (step wdC)) (plusW (step wdJ)) wbO)) (mulW 58329 (testLT wdK (plusW wdL) waO))) (sumW (mulW 63
              (testRev wdK (plusW wdJ) wbu)) (sumW (mulW 58329 (testRev (minusW wdL) (plusW wdI) wbv)) (mulW 63
              (testRev (sM 100 (minusW wdD)) (plusW (step wdE)) wbw.2.1))))) (sumW (sumW (mulW 127 (testRev (nM
              (plusW wdG)) (plusW (step wdI)) wbx.1)) (sumW (mulW 127 (testEq (minusW wdG) (sP 4 (plusW wdD))
              wbz.2.1)) (mulW 63 (testEq (minusW (step wdA)) (sP 2 (plusW (step wdC))) ((((@Rules.npowLit true
              ((Nat.cast (degreeOf e p) : ℝ)) 2 rfl).2).2).1))))) (sumW (mulW 17663 (testRev (minusW wdI) (plusW
              (start wdz)) wbA)) (sumW (mulW 5887 (testRev (minusW wdC) (plusW (step wdD)) wbC)) (mulW 5887 (testRev
              (aM (sM 3 (minusW (start wdz))) (minusW wdB)) (plusW wdC) wbD)))))) (sumW (sumW (sumW (mulW 5887
              (testRev (sM 3 (minusW wdA)) (plusW wdB) wbE)) (mulW 68 (testLE (sM 594 (minusW wdI)) (sP 256 (plusW
              wdA)) wbF))) (sumW (mulW 5887 (testLE (minusW (step wdD)) (plusW wdD) wbK)) (sumW (mulW 63 (testLE
              (minusW wdJ) (plusW wdE) wbL)) (mulW 63 (testLE (minusW (step wdF)) (plusW wdF) wbR))))) (sumW (sumW
              (mulW 63 (testRev (aM (minusW (step wdE)) (minusW wdE)) (plusW (step wdF)) wbS)) (sumW (mulW 63
              (testLE (minusW (step wdL)) (plusW wdH) wbY)) (mulW 63 (testRev (aM wdM wdN) (plusW (step wdL))
              wca)))) (sumW (mulW 63 (testRev (aM wdM (minusW wdF)) (plusW (step wdB)) wce)) (sumW (mulW 63 (testRev
              (aM (minusW (step wdB)) wdN) (plusW (step wdG)) wck)) (mulW 63 (testRev (aM (minusW wdH) (minusW (step
              wdG))) (plusW (step wdH)) wcp))))))) rfl)))))))) rfl))))))))) rfl)))

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 1024 in
lemma big_degree [Finite ι] (hp : 0 < p.totalDegree) (hn : (Nat.card ι : ℝ) ≤ D) :
    ∃ i, (p.totalDegree : ℝ) ≤ D * p.degreeOf i := by
  let := Fintype.ofFinite ι
  have : p.totalDegree ≤ ∑ i, p.degreeOf i := by
    rw [totalDegree_le_iff]
    intro m hm
    rw [Finsupp.degree_eq_sum]
    exact Finset.sum_le_sum fun i _ => monomial_le_degreeOf i hm
  cases isEmpty_or_nonempty ι
  · simp at this; omega
  obtain ⟨i, hi, hi'⟩ := Finset.exists_max_image Finset.univ (fun i => p.degreeOf i) Finset.univ_nonempty
  have : p.totalDegree ≤ Nat.card ι * p.degreeOf i := by
    simpa [Nat.card_eq_fintype_card] using this.trans (Finset.sum_le_sum hi')
  refine ⟨i, (Nat.cast_le.mpr this).trans ?_⟩
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg _)

/-! ## Extraction -/

structure Equation (D P W : ℝ) (z : ι → ℂ) (p : MvPolynomial ι ℤ) : Prop where
  pos : 0 < p.totalDegree
  degree : (p.totalDegree : ℝ) ≤ D
  unit : Small ic p (D*P)
  center : ‖eval₂Hom ic z p‖ ≤ ((2 : ℝ) ^ (-(W/D) : ℝ))

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 1024 in
lemma Equation.mono {D' : ℝ} (h : Equation D P W z p)
    (hd : 1 ≤ D) (hdd : D ≤ D') (hp : 1 ≤ P) (hw : 0 ≤ W) :
    Equation D' P W z p :=
  ⟨h.pos, h.degree.trans hdd, h.unit.mono (mul_le_mul_of_nonneg_right hdd (zero_le_one.trans hp)),
    up h.center (neg_le_neg (div_le_div_of_nonneg_left hw (zero_lt_one.trans_le hd) hdd))⟩

lemma Equation.rename {κ : Type*} (g : ι → κ) (hg : Function.Injective g) {y : κ → ℂ}
    (h : Equation D P W (y ∘ g) p) : Equation D P W y (rename g p) := by
  refine ⟨?_, le_trans (Nat.cast_le.mpr (totalDegree_rename_le ..)) h.degree, ?_, ?_⟩
  · by_contra! hd
    have hc := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hd)
    rw [← rename_C (f := g)] at hc
    have hgc := rename_injective _ hg hc
    exact h.pos.ne' (by conv_lhs => arg 1; rw [hgc]
                        exact totalDegree_C _)
  · intro x hx
    rw [eval₂Hom_rename]
    exact h.unit _ (fun i => hx (g i))
  · rw [eval₂Hom_rename]; exact h.center

def extCost (D : ℝ) (n : ℕ) : ℝ := D ^ ((1000:ℝ)^(n+1))

lemma ext_lb (hd : 1000 ≤ D) (n : ℕ) : D^100 ≤ extCost D n := by
  unfold extCost
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by linarith)
  exact le_trans (by norm_num : (↑(100 : ℕ) : ℝ) ≤ 1000)
    (le_self_pow₀ (by norm_num) (Nat.succ_ne_zero n))

lemma ext_step (hd : 1000 ≤ D) {n k : ℕ} (h : k < n) : extCost (D^20) k ≤ extCost D n := by
  unfold extCost
  rw [← Real.rpow_natCast_mul (by linarith : 0 ≤ D)]
  apply Real.rpow_le_rpow_of_exponent_le (by linarith)
  calc
    _ ≤ (1000 : ℝ) * 1000^(k+1) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = (1000 : ℝ)^((k+1)+1) := by rw [pow_succ _ (k+1), mul_comm]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma extract [Finite ι] {n : ℕ} {m : ℝ}
    (hd : 1000 ≤ D) (hn : Nat.card ι ≤ n) (hn' : (Nat.card ι : ℝ) ≤ D)
    (hp : 1 ≤ P) (hm : 1 ≤ m) (hw : extCost D n * P ≤ W) (hz : Short (W/extCost D n) z)
    (h : ExtractIn D P W m z p) : ∃ q, Equation (extCost D n) P W z q := by
  induction n using Nat.strong_induction_on generalizing D ι m with
  | ind n ih =>
    have hc := ext_lb hd n
    have hd1 : 1 ≤ D := le_trans (by norm_num) hd
    have hd0 := zero_lt_one.trans_le hd1
    have hp0 := zero_lt_one.trans_le hp
    have hc1 : 1 ≤ extCost D n := (one_le_pow₀ hd1).trans hc
    have hw0 := le_trans (mul_nonneg (zero_le_one.trans hc1) hp0.le) hw
    have hw' := (mul_le_mul_of_nonneg_right hc hp0.le).trans hw
    have hz' := hz.mono (div_le_div_of_nonneg_left hw0 (pow_pos hd0 100) hc)
    obtain ⟨q,hq⟩ := fit hd hn' hp hw' hm
      (hz'.mono (div_le_self hw0 (one_le_pow₀ hd1))) h
    have hq' : (1 : ℝ) ≤ q.totalDegree := by exact_mod_cast (show 1 ≤ q.totalDegree from hq.pos)
    rcases le_total (q.totalDegree : ℝ) (D^10) with hs | hb
    · refine ⟨q, hq.pos, hs.trans ((pow_le_pow_right₀ hd1 (by decide : 10 ≤ 100)).trans hc),
        hq.unit.mono ?_, up hq.ball.center ?_⟩
      · apply mul_le_mul_of_nonneg_right _ hp0.le
        calc
          _ ≤ D^10 * D^10 := mul_le_mul_of_nonneg_left hs (pow_pos hd0 10).le
          _ = D^(10+10) := (pow_add ..).symm
          _ ≤ _ := (pow_le_pow_right₀ hd1 (by decide : 10+10 ≤ 100)).trans hc
      · apply neg_le_neg
        exact (div_le_div_of_nonneg_left hw0 (pow_pos hd0 3)
          ((pow_le_pow_right₀ hd1 (by decide : 3 ≤ 100)).trans hc)).trans
          (div_le_div_of_nonneg_right (le_mul_of_one_le_left hw0 hq') (pow_pos hd0 3).le)
    obtain ⟨i,hi⟩ := big_degree hq.pos hn'
    have he := elim_step i hd hp hw' hz' hq hb hi
    have hnr := card_rest i
    have hlt : Nat.card (Rest i) < n := by omega
    have hstep := ext_step hd hlt
    have hD := le_self_pow₀ hd1 (by decide : 20 ≠ 0)
    have hd' := hd.trans hD
    have hc' := ext_lb hd' (Nat.card (Rest i))
    have hsmall : 1 ≤ extCost (D^20) (Nat.card (Rest i)) :=
      (one_le_pow₀ (hd1.trans hD)).trans hc'
    have hcard : (Nat.card (Rest i) : ℝ) ≤ D^20 :=
      (Nat.cast_le.mpr (show Nat.card (Rest i) ≤ Nat.card ι by omega)).trans (hn'.trans hD)
    obtain ⟨g,hg⟩ := ih _ hlt hd' le_rfl hcard (one_le_pow₀ hq')
      ((mul_le_mul_of_nonneg_right hstep hp0.le).trans hw)
      (fun j => up (hz j) (div_le_div_of_nonneg_left hw0 (zero_lt_one.trans_le hsmall) hstep)) he
    exact ⟨_, (hg.rename _ Subtype.val_injective).mono hsmall hstep hp hw0⟩

end

end OAI.NumberTheory.Transcendence.PeriodRelations.Specialization.Polydisc

end
end
