import Conjectures.Erdos.Ms19VojtaProductCount.NumberField
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaManySortedSearch.EffectiveVojta_ManySortedModel_Formulas
import Conjectures.EmberEdisonNumberTheory.OaiVojtaRelativeJacobianFromRationalCase.Vojta_Geometry_ArithmeticJacobian_MarkedPrimes
import Conjectures.Erdos.Ms19VojtaProductCount.HeightSubfields
import Mathlib.Algebra.Group.MinimalAxioms
import Conjectures.EmberEdisonNumberTheory.OaiVojtaRelativeJacobianFromRationalCase.Vojta_Geometry_ArithmeticJacobian_GaloisUltraproduct
import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcAffineNormalization.Arith_AlgHeight_Basic
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaManySortedSearch.EffectiveVojta_ManySortedModel_TheoryExtension
import Mathlib.FieldTheory.Fixed

/-
Adapted from OpenAI, openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Modified for the published arithmetic libraries and explicit proof terms.
-/

-- Prime Markers

section

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Transfer
open ManySortedModel

universe u
variable {C : Type u}

variable (N : Fam C) [∀ c, Field (N c)] [∀ c, NumberField (N c)]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def Markers (M : ManySortedModel C) [M.Basic] : Prop :=
  ∀ (H : M.R) {I : Type} [Finite I] (x : I → M.ty N), (∀ i, Modest H (M.height (x i))) →
  ∃ r : M.Q, Modest H (M.height (M.ratHom N r)) ∧
    ∀ (v : M.Place N), 0 < v.logP → ∀ i, M.logAbs (x i) v ≠ 0 →
      M.logAbs (M.ratHom N r) v = -v.logP

namespace Markers

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def step : Event fun M : ManySortedModel C =>
    ∀ a b : M.ty N, ∃ r : M.Q,
      M.height (M.ratHom N r) ≤ M.ofNat (M.degree N) * (2 * (M.height a + M.height b)) ∧
      ∀ (v : M.Place N), 0 < v.logP →
        (M.logAbs a v ≠ 0 ∨ M.logAbs b v ≠ 0) →
        M.logAbs (M.ratHom N r) v = -v.logP := by
  let code0 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := N) (Shallow.F.all (A := N) (Shallow.F.ex (A := Fam.rat) (Shallow.F.and (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.app (Shallow.T.fn (Fam.arr N Fam.real) (Tag.atom 595495112736654585685582174) (fun x => Transcendence.Arith.height)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr (Fam.rat.hom N) (Fam.arr Fam.rat N)) (Tag.atom 456884355152711472733328050) (fun c f x => f x)) (Shallow.T.fn (Fam.rat.hom N) (Tag.atom 42888608794655816846556885) (fun c => Rat.castHom (N.ty c)))) (Shallow.T.var Shallow.V.zero)))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.real)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.real) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.fn Fam.nat ((Tag.atom 319761681799235783144942505).join N.tag) (fun c => Module.finrank ℚ (N.ty c))))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.real)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.real) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 1000127001206004014004635) (fun x => Nat.succ)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 1000127001206004014004635) (fun x => Nat.succ)) (Shallow.T.fn Fam.nat (Tag.atom 1000134001253004122004737) (fun c => 0)))))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.real)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.app (Shallow.T.fn (Fam.arr N Fam.real) (Tag.atom 595495112736654585685582174) (fun x => Transcendence.Arith.height)) (Shallow.T.var Shallow.V.zero.succ.succ))) (Shallow.T.app (Shallow.T.fn (Fam.arr N Fam.real) (Tag.atom 595495112736654585685582174) (fun x => Transcendence.Arith.height)) (Shallow.T.var Shallow.V.zero.succ))))))) (Shallow.F.all (A := N.place) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.prop)) (Tag.atom 1000114000449) (fun c a b => a < b)) (Shallow.T.fn Fam.real (Tag.atom 1000134001253004122004737) (fun c => 0))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000117000786001435) (fun x => Real.log)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.real) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.app (Shallow.T.fn (Fam.arr N.place Fam.nat) (Tag.atom 471884537153532474366329239) (fun x => StandardArithmetic.prime)) (Shallow.T.var Shallow.V.zero)))))) (Shallow.F.imp (Shallow.F.or (Shallow.F.imp (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr N.cost (Fam.arr N.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.app (Shallow.T.fn (Fam.arr N N.cost) (Tag.atom 262258640031860251577660148) (fun x => StandardArithmetic.logAbs)) (Shallow.T.var Shallow.V.zero.succ.succ.succ))) (Shallow.T.var Shallow.V.zero)) (Shallow.T.fn Fam.real (Tag.atom 1000134001253004122004737) (fun c => 0))) Shallow.F.false) (Shallow.F.imp (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr N.cost (Fam.arr N.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.app (Shallow.T.fn (Fam.arr N N.cost) (Tag.atom 262258640031860251577660148) (fun x => StandardArithmetic.logAbs)) (Shallow.T.var Shallow.V.zero.succ.succ))) (Shallow.T.var Shallow.V.zero)) (Shallow.T.fn Fam.real (Tag.atom 1000134001253004122004737) (fun c => 0))) Shallow.F.false)) (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr N.cost (Fam.arr N.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.app (Shallow.T.fn (Fam.arr N N.cost) (Tag.atom 262258640031860251577660148) (fun x => StandardArithmetic.logAbs)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr (Fam.rat.hom N) (Fam.arr Fam.rat N)) (Tag.atom 456884355152711472733328050) (fun c f x => f x)) (Shallow.T.fn (Fam.rat.hom N) (Tag.atom 42888608794655816846556885) (fun c => Rat.castHom (N.ty c)))) (Shallow.T.var Shallow.V.zero.succ)))) (Shallow.T.var Shallow.V.zero)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000119000788001423) (fun c a => -a)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000117000786001435) (fun x => Real.log)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.real) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.app (Shallow.T.fn (Fam.arr N.place Fam.nat) (Tag.atom 471884537153532474366329239) (fun x => StandardArithmetic.prime)) (Shallow.T.var Shallow.V.zero)))))))))))))
  refine Shallow.transfer code0 ?_
  dsimp only [code0, Shallow.pred, Shallow.F.all, Shallow.F.ex, Shallow.F.eq, Shallow.F.truth, Shallow.F.like, Shallow.F.imp, Shallow.F.and, Shallow.F.or, Shallow.F.iff, Shallow.F.true, Shallow.F.false, Shallow.T.app, Shallow.T.var, Shallow.T.fn, Shallow.V.zero, Shallow.V.succ, std, Fam.arr, Fam.nat, Fam.int, Fam.rat, Fam.real, Fam.prop]
  intro c a b
  obtain ⟨r, -, hr, hh⟩ := OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.exists_marker ![a, b]
  refine ⟨r, ?_⟩
  rw [map_natCast]
  refine ⟨by simpa [Fin.sum_univ_two] using hh, ?_⟩
  rintro (_ | v) hP h
  · change 0 < Real.log ((0 : ℕ) : ℝ) at hP
    simp at hP
  change Real.log (v.abv r) = -Real.log (v.resPrime.val : ℝ)
  rcases hr v with ⟨_, hunit⟩ | hm
  · have he (i) : Real.log (v.abv (![a, b] i)) = 0 := by
      by_cases hn : ![a, b] i = 0
      · rw [hn, map_zero, Real.log_zero]
      · rw [hunit i hn, Real.log_one]
    exact (h.elim (· (he 0)) (· (he 1))).elim
  · rw [hm, Real.log_inv]

end Markers

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def markers : Event fun M : ManySortedModel C => ∀ [M.Basic] [M.NumberFieldTheory N],
    (∃ n : ℕ, M.degree N ≤ n) → Markers N M := by
  refine (Event.mp (Markers.step N) (Event.of_forall ?_))
  intro M hstep
  rintro _ _ ⟨n, hn⟩ H I _ x hx
  have hd : Limited (M.ofNat (M.degree N) : M.R) := by
    obtain ⟨k, hk⟩ := M.exists_natCast_of_le hn
    rw [hk, M.ofNat_natCast]
    exact Limited.natCast k

  suffices h : ∀ s : Finset I, ∃ r : M.Q, Modest H (M.height (M.ratHom N r)) ∧
      ∀ (v : M.Place N), 0 < v.logP → ∀ i ∈ s, M.logAbs (x i) v ≠ 0 →
        M.logAbs (M.ratHom N r) v = -v.logP by
    let := Fintype.ofFinite I
    simpa only [Finset.mem_univ, forall_true_left] using h Finset.univ
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_, fun _ _ _ hi => (Finset.notMem_empty _ hi).elim⟩
    rw [M.ratHom_apply, M.ofRat_zero, M.height_zero]
    exact .zero
  | @insert i s _ ih =>
    obtain ⟨r, hr, hm⟩ := ih
    obtain ⟨r', hr', hm'⟩ := hstep (x i) (M.ratHom N r)
    refine ⟨r', (hd.mul_modest ((Limited.ofNat 2).mul_modest
      ((hx i).add hr))).of_le (M.height_nonneg _) hr', ?_⟩
    intro v hv j hj hj'
    apply hm' v hv
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact Or.inl hj'
    · right
      rw [hm v hv j hj hj']
      exact neg_ne_zero.mpr hv.ne'

end OAI.NumberTheory.EffectiveVojta.Transfer

end
end
end

-- Galois Action

section

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Transfer
open ManySortedModel

universe u
variable {C : Type u}
variable (F : Fam C) [∀ c, Field (F c)] [∀ c, NumberField (F c)]
variable (N : Fam C) [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
structure Symmetry (M : ManySortedModel C) [M.Basic] [M.NumberFieldTheory N] where
  G : Type
  [group : Group G]
  [finite : Finite G]
  [act : MulSemiringAction G (M.ty N)]
  e : G → M.Hom F N
  smul_e (g h x) : g • e h x = e (g * h) x
  e_rat (g q) : e g (M.ratHom F q) = M.ratHom N q
  height_smul (g : G) (x : M.ty N) : M.height (g • x) = M.height x
  fixed (x : M.ty N) : (∀ g : G, g • x = x) ↔ x ∈ Set.range (M.ratHom N)
  lift (g : G) (x : M.ty N) (h : ∀ j : G, (∀ a, j • e g a = e g a) → j • x = x) :
    x ∈ Set.range (e g)

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
instance projectGaloisActionSymmetry_group : (fun {α : Sort _} (_ : α) => α) @Symmetry.group := @Symmetry.group
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
instance projectGaloisActionSymmetry_finite : (fun {α : Sort _} (_ : α) => α) @Symmetry.finite := @Symmetry.finite
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
instance projectGaloisActionSymmetry_act : (fun {α : Sort _} (_ : α) => α) @Symmetry.act := @Symmetry.act

namespace Galois

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
abbrev gal : Fam C where
  tag := .join ((OAI.NumberTheory.EffectiveVojta.Tag.atom 462419421060751030391200350)) N.tag
  ty c := N c ≃ₐ[ℚ] N c
  nonempty _ := ⟨1⟩

variable {N} {M : ManySortedModel C}

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
local instance : SMul (M.ty (gal N)) (M.ty N) where
  smul g x :=
    M.fn (Fam.arr (gal N) (Fam.arr N N)) ((OAI.NumberTheory.EffectiveVojta.Tag.atom 67074345622188335617153626)) (fun c (g : N c ≃ₐ[ℚ] N c) x => g x) g x

variable (N)

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
lemma finite_of_internal_injection [M.Basic] {α : Type} (i : α → M.N) (n : ℕ)
    (hi : Function.Injective i) (h : ∀ x, i x < n) : Finite α := by
  choose j hj using fun x => M.exists_natCast_of_le (h x).le
  have hj' (x) : j x < n := by
    simpa only [hj, Nat.cast_lt] using h x
  exact Finite.of_injective (fun x => (⟨j x, hj' x⟩ : Fin n)) fun _ _ e =>
    hi (by rw [hj, hj]; exact congrArg Nat.cast (congrArg Fin.val e))

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def finite [∀ c, IsGalois ℚ (N c)] :
    Event fun M : ManySortedModel C => ∀ [M.Basic] (n : ℕ), M.degree N ≤ n → Finite (M.ty (gal N)) := by
  let code0 : Shallow.F (C := C) [] :=
    (Shallow.F.ex (A := (Fam.arr (gal N) Fam.nat)) (Shallow.F.and (Shallow.F.all (A := (gal N)) (Shallow.F.all (A := (gal N)) (Shallow.F.imp (Shallow.F.eq (A := Fam.nat) (Shallow.T.app (Shallow.T.var Shallow.V.zero.succ.succ) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.app (Shallow.T.var Shallow.V.zero.succ.succ) (Shallow.T.var Shallow.V.zero))) (Shallow.F.eq (A := (gal N)) (Shallow.T.var Shallow.V.zero.succ) (Shallow.T.var Shallow.V.zero))))) (Shallow.F.all (A := (gal N)) (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.prop)) (Tag.atom 1000114000449) (fun c a b => a < b)) (Shallow.T.app (Shallow.T.var Shallow.V.zero.succ) (Shallow.T.var Shallow.V.zero))) (Shallow.T.fn Fam.nat ((Tag.atom 319761681799235783144942505).join N.tag) (fun c => Module.finrank ℚ (N.ty c))))))))
  refine Event.mono (Shallow.transfer code0 ?std0) ?package
  case package =>
    intro M ht0
    intro _ n hn
    have h : ∃ i : M.ty (Fam.arr (gal N) .nat),
        (∀ g h, i g = i h → g = h) ∧ ∀ g, i g < M.degree N := by
      exact @ht0
    obtain ⟨i, hi, hi'⟩ := h
    exact finite_of_internal_injection i n (fun _ _ => hi _ _) (fun g => (hi' g).trans_le hn)
  case std0 =>
    dsimp only [code0, Shallow.pred, Shallow.F.all, Shallow.F.ex, Shallow.F.eq, Shallow.F.truth, Shallow.F.like, Shallow.F.imp, Shallow.F.and, Shallow.F.or, Shallow.F.iff, Shallow.F.true, Shallow.F.false, Shallow.T.app, Shallow.T.var, Shallow.T.fn, Shallow.V.zero, Shallow.V.succ, std, Fam.arr, Fam.nat, Fam.int, Fam.rat, Fam.real, Fam.prop]
    intro c
    let j := Finite.equivFinOfCardEq (IsGalois.card_aut_eq_finrank ℚ (N c))
    exact ⟨fun g => j g, fun _ _ e => j.injective (Fin.ext e), fun g => (j g).isLt⟩

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def symmetry [∀ c, IsGalois ℚ (N c)] :
    Event fun M : ManySortedModel C => ∀ [M.Basic] [M.NumberFieldTheory N],
      (∃ n : ℕ, M.degree N ≤ n) → Nonempty (Symmetry F N M) := by
  let code0 : Shallow.F (C := C) [] :=
    (Shallow.F.and (Shallow.F.all (A := (gal N)) (Shallow.F.all (A := (gal N)) (Shallow.F.all (A := (gal N)) (Shallow.F.eq (A := (gal N)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr (gal N) (Fam.arr (gal N) (gal N))) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr (gal N) (Fam.arr (gal N) (gal N))) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.var Shallow.V.zero)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr (gal N) (Fam.arr (gal N) (gal N))) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr (gal N) (Fam.arr (gal N) (gal N))) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))))))) (Shallow.F.and (Shallow.F.all (A := (gal N)) (Shallow.F.eq (A := (gal N)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr (gal N) (Fam.arr (gal N) (gal N))) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.fn (gal N) (Tag.atom 1000120000803001457) (fun c => 1))) (Shallow.T.var Shallow.V.zero)) (Shallow.T.var Shallow.V.zero))) (Shallow.F.and (Shallow.F.all (A := (gal N)) (Shallow.F.eq (A := (gal N)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr (gal N) (Fam.arr (gal N) (gal N))) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.app (Shallow.T.fn (Fam.arr (gal N) (gal N)) (Tag.atom 1000114000767001420) (fun c a => a⁻¹)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.var Shallow.V.zero)) (Shallow.T.fn (gal N) (Tag.atom 1000120000803001457) (fun c => 1)))) (Shallow.F.and (Shallow.F.all (A := (gal N)) (Shallow.F.all (A := (gal N)) (Shallow.F.all (A := N) (Shallow.F.eq (A := N) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr (gal N) (Fam.arr N N)) (Tag.atom 67074345622188335617153626) (fun c g x => g x)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr (gal N) (Fam.arr (gal N) (gal N))) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.var Shallow.V.zero)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr (gal N) (Fam.arr N N)) (Tag.atom 67074345622188335617153626) (fun c g x => g x)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr (gal N) (Fam.arr N N)) (Tag.atom 67074345622188335617153626) (fun c g x => g x)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))))))) (Shallow.F.and (Shallow.F.all (A := N) (Shallow.F.eq (A := N) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr (gal N) (Fam.arr N N)) (Tag.atom 67074345622188335617153626) (fun c g x => g x)) (Shallow.T.fn (gal N) (Tag.atom 1000120000803001457) (fun c => 1))) (Shallow.T.var Shallow.V.zero)) (Shallow.T.var Shallow.V.zero))) (Shallow.F.and (Shallow.F.all (A := (gal N)) (Shallow.F.eq (A := N) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr (gal N) (Fam.arr N N)) (Tag.atom 67074345622188335617153626) (fun c g x => g x)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.fn N (Tag.atom 1000134001253004122004737) (fun c => 0))) (Shallow.T.fn N (Tag.atom 1000134001253004122004737) (fun c => 0)))) (Shallow.F.and (Shallow.F.all (A := (gal N)) (Shallow.F.all (A := N) (Shallow.F.all (A := N) (Shallow.F.eq (A := N) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr (gal N) (Fam.arr N N)) (Tag.atom 67074345622188335617153626) (fun c g x => g x)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr N (Fam.arr N N)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr N (Fam.arr N N)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr (gal N) (Fam.arr N N)) (Tag.atom 67074345622188335617153626) (fun c g x => g x)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr (gal N) (Fam.arr N N)) (Tag.atom 67074345622188335617153626) (fun c g x => g x)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero))))))) (Shallow.F.and (Shallow.F.all (A := (gal N)) (Shallow.F.eq (A := N) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr (gal N) (Fam.arr N N)) (Tag.atom 67074345622188335617153626) (fun c g x => g x)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.fn N (Tag.atom 1000120000803001457) (fun c => 1))) (Shallow.T.fn N (Tag.atom 1000120000803001457) (fun c => 1)))) (Shallow.F.all (A := (gal N)) (Shallow.F.all (A := N) (Shallow.F.all (A := N) (Shallow.F.eq (A := N) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr (gal N) (Fam.arr N N)) (Tag.atom 67074345622188335617153626) (fun c g x => g x)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr N (Fam.arr N N)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr N (Fam.arr N N)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr (gal N) (Fam.arr N N)) (Tag.atom 67074345622188335617153626) (fun c g x => g x)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr (gal N) (Fam.arr N N)) (Tag.atom 67074345622188335617153626) (fun c g x => g x)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero)))))))))))))))
  let code1 : Shallow.F (C := C) [] :=
    (Shallow.F.ex (A := (Fam.arr (gal N) (F.hom N))) (Shallow.F.and (Shallow.F.all (A := (gal N)) (Shallow.F.all (A := (gal N)) (Shallow.F.all (A := F) (Shallow.F.eq (A := N) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr (gal N) (Fam.arr N N)) (Tag.atom 67074345622188335617153626) (fun c g x => g x)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr (F.hom N) (Fam.arr F N)) (Tag.atom 456884355152711472733328050) (fun c f x => f x)) (Shallow.T.app (Shallow.T.var Shallow.V.zero.succ.succ.succ) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr (F.hom N) (Fam.arr F N)) (Tag.atom 456884355152711472733328050) (fun c f x => f x)) (Shallow.T.app (Shallow.T.var Shallow.V.zero.succ.succ.succ) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr (gal N) (Fam.arr (gal N) (gal N))) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero.succ)))) (Shallow.T.var Shallow.V.zero)))))) (Shallow.F.and (Shallow.F.all (A := (gal N)) (Shallow.F.all (A := Fam.rat) (Shallow.F.eq (A := N) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr (F.hom N) (Fam.arr F N)) (Tag.atom 456884355152711472733328050) (fun c f x => f x)) (Shallow.T.app (Shallow.T.var Shallow.V.zero.succ.succ) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr (Fam.rat.hom F) (Fam.arr Fam.rat F)) (Tag.atom 456884355152711472733328050) (fun c f x => f x)) (Shallow.T.fn (Fam.rat.hom F) (Tag.atom 42888608794655816846556885) (fun c => Rat.castHom (F.ty c)))) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr (Fam.rat.hom N) (Fam.arr Fam.rat N)) (Tag.atom 456884355152711472733328050) (fun c f x => f x)) (Shallow.T.fn (Fam.rat.hom N) (Tag.atom 42888608794655816846556885) (fun c => Rat.castHom (N.ty c)))) (Shallow.T.var Shallow.V.zero))))) (Shallow.F.all (A := (gal N)) (Shallow.F.all (A := N) (Shallow.F.imp (Shallow.F.all (A := (gal N)) (Shallow.F.imp (Shallow.F.all (A := F) (Shallow.F.eq (A := N) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr (gal N) (Fam.arr N N)) (Tag.atom 67074345622188335617153626) (fun c g x => g x)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr (F.hom N) (Fam.arr F N)) (Tag.atom 456884355152711472733328050) (fun c f x => f x)) (Shallow.T.app (Shallow.T.var Shallow.V.zero.succ.succ.succ.succ) (Shallow.T.var Shallow.V.zero.succ.succ.succ))) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr (F.hom N) (Fam.arr F N)) (Tag.atom 456884355152711472733328050) (fun c f x => f x)) (Shallow.T.app (Shallow.T.var Shallow.V.zero.succ.succ.succ.succ) (Shallow.T.var Shallow.V.zero.succ.succ.succ))) (Shallow.T.var Shallow.V.zero)))) (Shallow.F.eq (A := N) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr (gal N) (Fam.arr N N)) (Tag.atom 67074345622188335617153626) (fun c g x => g x)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero.succ)))) (Shallow.F.ex (A := F) (Shallow.F.eq (A := N) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr (F.hom N) (Fam.arr F N)) (Tag.atom 456884355152711472733328050) (fun c f x => f x)) (Shallow.T.app (Shallow.T.var Shallow.V.zero.succ.succ.succ) (Shallow.T.var Shallow.V.zero.succ.succ))) (Shallow.T.var Shallow.V.zero)) (Shallow.T.var Shallow.V.zero.succ)))))))))
  let code2 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := (gal N)) (Shallow.F.all (A := N) (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.fn (Fam.arr N Fam.real) (Tag.atom 595495112736654585685582174) (fun x => Transcendence.Arith.height)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr (gal N) (Fam.arr N N)) (Tag.atom 67074345622188335617153626) (fun c g x => g x)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.fn (Fam.arr N Fam.real) (Tag.atom 595495112736654585685582174) (fun x => Transcendence.Arith.height)) (Shallow.T.var Shallow.V.zero)))))
  let code3 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := N) (Shallow.F.iff (Shallow.F.all (A := (gal N)) (Shallow.F.eq (A := N) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr (gal N) (Fam.arr N N)) (Tag.atom 67074345622188335617153626) (fun c g x => g x)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.F.ex (A := Fam.rat) (Shallow.F.eq (A := N) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr (Fam.rat.hom N) (Fam.arr Fam.rat N)) (Tag.atom 456884355152711472733328050) (fun c f x => f x)) (Shallow.T.fn (Fam.rat.hom N) (Tag.atom 42888608794655816846556885) (fun c => Rat.castHom (N.ty c)))) (Shallow.T.var Shallow.V.zero)) (Shallow.T.var Shallow.V.zero.succ)))))
  refine Event.mono (Event.and (Shallow.transfer code0 ?std0)
      (Event.and (Shallow.transfer code1 ?std1)
      (Event.and (Shallow.transfer code2 ?std2)
      (Event.and (Shallow.transfer code3 ?std3)
      ((finite N)))))) ?package
  case package =>
    intro M allEvents
    obtain ⟨ht0,ht1,ht2,ht3,he0⟩ := allEvents
    rintro _ _ ⟨n, hn⟩
    have := he0 n hn
    have laws :
        (∀ g h i : M.ty (gal N), g * h * i = g * (h * i)) ∧
        (∀ g : M.ty (gal N), 1 * g = g) ∧
        (∀ g : M.ty (gal N), g⁻¹ * g = 1) ∧
        (∀ (g h : M.ty (gal N)) (x : M.ty N), (g * h) • x = g • h • x) ∧
        (∀ x : M.ty N, (1 : M.ty (gal N)) • x = x) ∧
        (∀ g : M.ty (gal N), g • (0 : M.ty N) = 0) ∧
        (∀ (g : M.ty (gal N)) (x y : M.ty N), g • (x + y) = g • x + g • y) ∧
        (∀ g : M.ty (gal N), g • (1 : M.ty N) = 1) ∧
        (∀ (g : M.ty (gal N)) (x y : M.ty N), g • (x * y) = g • x * g • y) := by
      exact @ht0
    have he :
        ∃ e : M.ty (Fam.arr (gal N) ((F.hom N))),
        (∀ g h x, g • (e h) x = (e (g * h)) x) ∧
        (∀ g q, (e g) (M.ratHom F q) = M.ratHom N q) ∧
        ∀ g z, (∀ j : M.ty (gal N), (∀ x, j • (e g) x = (e g) x) → j • z = z) →
          ∃ y, (e g) y = z := by
      exact @ht1
    have ht : ∀ (g : M.ty (gal N)) (x : M.ty N), M.height (g • x) = M.height x := by
      exact @ht2
    have fix : ∀ x, (∀ g : M.ty (gal N), g • x = x) ↔ ∃ q, M.ratHom N q = x := by
      exact @ht3
    obtain ⟨assoc, om, im, ms, os, sz, sa, so, sm⟩ := laws

    let := Group.ofLeftAxioms assoc om im
    let : MulSemiringAction (M.ty (gal N)) (M.ty N) := {
      mul_smul := ms
      one_smul := os
      smul_zero := sz
      smul_add := sa
      smul_one := so
      smul_mul := sm
    }
    obtain ⟨e, h₁, h₂, h₃⟩ := he
    exact ⟨⟨_, e, h₁, h₂, ht, fix, h₃⟩⟩
  case std3 =>
    dsimp only [code3, Shallow.pred, Shallow.F.all, Shallow.F.ex, Shallow.F.eq, Shallow.F.truth, Shallow.F.like, Shallow.F.imp, Shallow.F.and, Shallow.F.or, Shallow.F.iff, Shallow.F.true, Shallow.F.false, Shallow.T.app, Shallow.T.var, Shallow.T.fn, Shallow.V.zero, Shallow.V.succ, std, Fam.arr, Fam.nat, Fam.int, Fam.rat, Fam.real, Fam.prop]
    exact fun _ x => (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) x).symm
  case std2 =>
    dsimp only [code2, Shallow.pred, Shallow.F.all, Shallow.F.ex, Shallow.F.eq, Shallow.F.truth, Shallow.F.like, Shallow.F.imp, Shallow.F.and, Shallow.F.or, Shallow.F.iff, Shallow.F.true, Shallow.F.false, Shallow.T.app, Shallow.T.var, Shallow.T.fn, Shallow.V.zero, Shallow.V.succ, std, Fam.arr, Fam.nat, Fam.int, Fam.rat, Fam.real, Fam.prop]
    intro c g x
    exact OAI.NumberTheory.Transcendence.Arith.height_map g x
  case std1 =>
    dsimp only [code1, Shallow.pred, Shallow.F.all, Shallow.F.ex, Shallow.F.eq, Shallow.F.truth, Shallow.F.like, Shallow.F.imp, Shallow.F.and, Shallow.F.or, Shallow.F.iff, Shallow.F.true, Shallow.F.false, Shallow.T.app, Shallow.T.var, Shallow.T.fn, Shallow.V.zero, Shallow.V.succ, std, Fam.arr, Fam.nat, Fam.int, Fam.rat, Fam.real, Fam.prop]
    intro c
    obtain ⟨i⟩ := Embeds.nonempty (K := F) (L := N) c
    refine ⟨fun g => g.toAlgHom.toRingHom.comp i, fun _ _ _ => rfl, fun _ _ => map_ratCast .., ?_⟩
    intro g z h
    let L := (g.toAlgHom.toRingHom.comp i).toRatAlgHom.fieldRange
    change z ∈ L
    rw [← IsGalois.fixedField_fixingSubgroup L]
    intro j
    exact h j (fun x => (L.mem_fixingSubgroup_iff _).mp j.property _ ⟨x, rfl⟩)
  case std0 =>
    dsimp only [code0, Shallow.pred, Shallow.F.all, Shallow.F.ex, Shallow.F.eq, Shallow.F.truth, Shallow.F.like, Shallow.F.imp, Shallow.F.and, Shallow.F.or, Shallow.F.iff, Shallow.F.true, Shallow.F.false, Shallow.T.app, Shallow.T.var, Shallow.T.fn, Shallow.V.zero, Shallow.V.succ, std, Fam.arr, Fam.nat, Fam.int, Fam.rat, Fam.real, Fam.prop]
    exact fun _ => ⟨mul_assoc, one_mul, inv_mul_cancel,
      fun _ _ _ => rfl, fun _ => rfl, map_zero, map_add, map_one, map_mul⟩

end Galois

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
structure Extension where
  N : Fam C
  [field : ∀ c, Field (N c)]
  [nf : ∀ c, NumberField (N c)]
  [galois : ∀ c, IsGalois ℚ (N c)]
  [embeds : Embeds F N]
  bound (c) : Module.finrank ℚ (N c) ≤ Module.finrank ℚ (F c) ^ Module.finrank ℚ (F c)

namespace Extension
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
instance projectGaloisActionfield : (fun {α : Sort _} (_ : α) => α) @field := @field
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
instance projectGaloisActionnf : (fun {α : Sort _} (_ : α) => α) @nf := @nf
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
instance projectGaloisActiongalois : (fun {α : Sort _} (_ : α) => α) @galois := @galois
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
instance projectGaloisActionembeds : (fun {α : Sort _} (_ : α) => α) @embeds := @embeds

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def chosen : Extension F :=
  let L (c : C) := Classical.choice (OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.exists_closure (F c))
  { N :=
      { tag := .join ((OAI.NumberTheory.EffectiveVojta.Tag.atom 42205070589675876029664826)) F.tag
        ty c := (L c).N
        nonempty c := ⟨(0 : (L c).N)⟩ }
    field c := (L c).field
    nf c := (L c).nf
    galois c := (L c).galois
    embeds := ⟨fun c => ⟨(L c).emb⟩⟩
    bound c := (L c).bound }

variable {F}

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def bounded (X : Extension F) : Event fun M : ManySortedModel C => ∀ [M.Basic],
    (∃ n : ℕ, M.degree F ≤ n) → ∃ n : ℕ, M.degree X.N ≤ n := by
  let code0 : Shallow.F (C := C) [] :=
    (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.fn Fam.nat ((Tag.atom 319761681799235783144942505).join X.N.tag) (fun c => Module.finrank ℚ (X.N.ty c)))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.nat)) (Tag.atom 1000121000810001487) (fun c a k => a ^ k)) (Shallow.T.fn Fam.nat ((Tag.atom 319761681799235783144942505).join F.tag) (fun c => Module.finrank ℚ (F.ty c)))) (Shallow.T.fn Fam.nat ((Tag.atom 319761681799235783144942505).join F.tag) (fun c => Module.finrank ℚ (F.ty c))))))
  refine Event.mono (Shallow.transfer code0 ?std0) ?package
  case package =>
    intro M ht0
    rintro _ ⟨n, hn⟩
    have h : M.degree X.N ≤ M.pow (M.degree F) (M.degree F) := by
      exact @ht0
    obtain ⟨k, hk⟩ := M.exists_natCast_of_le hn
    exact ⟨k^k, by rw [Nat.cast_pow]; rw [hk] at h; exact h⟩
  case std0 =>
    dsimp only [code0, Shallow.pred, Shallow.F.all, Shallow.F.ex, Shallow.F.eq, Shallow.F.truth, Shallow.F.like, Shallow.F.imp, Shallow.F.and, Shallow.F.or, Shallow.F.iff, Shallow.F.true, Shallow.F.false, Shallow.T.app, Shallow.T.var, Shallow.T.fn, Shallow.V.zero, Shallow.V.succ, std, Fam.arr, Fam.nat, Fam.int, Fam.rat, Fam.real, Fam.prop]
    exact X.bound

end Extension
end OAI.NumberTheory.EffectiveVojta.Transfer

end
end
end

-- Northcott

section

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Transfer
open ManySortedModel

universe u
variable {C : Type u}

namespace Northcott

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def Rational (M : ManySortedModel C) [M.Basic] : Prop :=
  ∀ q : M.Q, Limited (M.height q) → ∃ r : ℚ, q = r

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def rational (C : Type u) : Event fun M : ManySortedModel C => ∀ [M.Basic], Rational M := by
  let code0 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.rat) (Shallow.F.ex (A := Fam.nat) (Shallow.F.ex (A := Fam.nat) (Shallow.F.and (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.real) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000110000753001408) (fun x => Real.exp)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat Fam.real) (Tag.atom 595495112736654585685582174) (fun x => Transcendence.Arith.height)) (Shallow.T.var Shallow.V.zero.succ.succ))))) (Shallow.F.and (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.real) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000110000753001408) (fun x => Real.exp)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat Fam.real) (Tag.atom 595495112736654585685582174) (fun x => Transcendence.Arith.height)) (Shallow.T.var Shallow.V.zero.succ.succ))))) (Shallow.F.eq (A := Fam.rat) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat (Fam.arr Fam.rat Fam.rat)) (Tag.atom 1000118000778001419) (fun c a b => max a b)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat Fam.rat) (Tag.atom 1000119000788001423) (fun c a => -a)) (Shallow.T.var Shallow.V.zero.succ.succ))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat (Fam.arr Fam.rat Fam.rat)) (Tag.atom 1000109000732001360) (fun c a b => a / b)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.rat) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.rat) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero)))))))))
  refine Event.mono (Shallow.transfer code0 ?std0) ?package
  case package =>
    intro M ht0
    intro _ q hq
    have h : ∃ a b : M.N,
        M.ofNat a ≤ M.exp (M.height q) ∧ M.ofNat b ≤ M.exp (M.height q) ∧
        |q| = M.ofNat a / M.ofNat b := by
      exact @ht0 (q)
    obtain ⟨a, b, ha, hb, he⟩ := h
    obtain ⟨a, rfl⟩ := M.exists_natCast_of_limited (hq.exp.of_le (M.ofNat_nonneg _) ha)
    obtain ⟨b, rfl⟩ := M.exists_natCast_of_limited (hq.exp.of_le (M.ofNat_nonneg _) hb)
    simp only [ofNat_natCast] at he
    let r : ℚ := a / b
    have hr : |q| = r := by simp only [r, Rat.cast_div, Rat.cast_natCast, he]
    rcases abs_choice q with h | h
    · exact ⟨r, h.symm.trans hr⟩
    · exact ⟨-r, by rw [Rat.cast_neg, ← hr, h, neg_neg]⟩
  case std0 =>
    dsimp only [code0, Shallow.pred, Shallow.F.all, Shallow.F.ex, Shallow.F.eq, Shallow.F.truth, Shallow.F.like, Shallow.F.imp, Shallow.F.and, Shallow.F.or, Shallow.F.iff, Shallow.F.true, Shallow.F.false, Shallow.T.app, Shallow.T.var, Shallow.T.fn, Shallow.V.zero, Shallow.V.succ, std, Fam.arr, Fam.nat, Fam.int, Fam.rat, Fam.real, Fam.prop]
    intro c q
    rw [OAI.NumberTheory.Transcendence.Arith.height_eq, Module.finrank_self, Nat.cast_one, div_one,
      Rat.logHeight₁_eq_log_max, Real.exp_log]
    · refine ⟨q.num.natAbs, q.den, Nat.cast_le.mpr (le_max_left _ _),
        Nat.cast_le.mpr (le_max_right _ _), ?_⟩
      change |q| = _
      rw [Rat.abs_def, Rat.divInt_eq_div]
      simp
    · exact Nat.cast_pos.mpr (q.den_pos.trans_le (le_max_right _ _))

variable (F : Fam C) [∀ c, Field (F c)] [∀ c, NumberField (F c)]
variable (N : Fam C) [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N]
variable {F N} {M : ManySortedModel C} [M.Basic] [M.NumberFieldTheory F] [M.NumberFieldTheory N] [M.NumberFieldTheory .rat]
variable [M.NFHom F N] [M.NFHom .rat N]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
lemma algebraic (h : Rational M) (S : Symmetry F N M)
    (x : M.ty F) (hx : Limited (M.height x)) : IsAlgebraic ℚ x := by
  let B := M.limitedField N
  have : IsInvariantSubfield S.G B := by
    constructor
    intro g y hy
    change Limited (M.height _)
    rw [S.height_smul]
    exact hy
  let L := FixedPoints.subfield S.G B
  have : Module.Finite ℚ L := by
    refine Module.Finite.of_surjective (Algebra.linearMap ℚ L) ?_
    intro y
    obtain ⟨q, eq⟩ := (S.fixed y.val.val).mp (fun g => congrArg Subtype.val (y.property g))
    obtain ⟨r, rfl⟩ := h q (by rw [← (M.ratHom N).height_map, eq]; exact y.val.property)
    refine ⟨r, (B.subtype.comp L.subtype).injective ?_⟩
    change (B.subtype.comp L.subtype) (r : L) = y.val.val
    change (M.ratHom N).map r = _ at eq
    rw [← eq, map_ratCast, map_ratCast]
  have : Module.Finite ℚ B := Module.Finite.trans L _

  have y : S.e 1 x ∈ B := by
    change Limited (M.height _)
    rwa [(S.e 1).height_map]
  refine (isAlgebraic_algHom_iff (S.e 1).map.toRatAlgHom (S.e 1).injective).mp ?_
  exact (isAlgebraic_algHom_iff B.subtype.toRatAlgHom B.subtype.injective).mpr
    (Algebra.IsAlgebraic.isAlgebraic (⟨_, y⟩ : B))

end Northcott
end OAI.NumberTheory.EffectiveVojta.Transfer

end
end
end
