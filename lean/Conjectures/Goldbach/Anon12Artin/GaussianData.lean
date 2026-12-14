import Conjectures.Goldbach.Anon12Artin.Orientation
import Conjectures.Goldbach.Anon12Artin.GaussianBase

namespace Conjectures.Goldbach.Anon12Artin_aux.Ray

open NumberField GaussianChen

noncomputable section

lemma automorphism (f : GaussianInt ≃+* GaussianInt) :
    (∀ z, f z = z) ∨ (∀ z, f z = star z) := by
  let j : GaussianInt := Zsqrtd.sqrtd
  have hs : f j ^ 2 = j ^ 2 := by rw [← map_pow,sq,Zsqrtd.dmuld,map_intCast]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with he | he
  · left
    rintro ⟨x,y⟩
    rw [Zsqrtd.decompose,map_add,map_mul,map_intCast,map_intCast,he]
  · right
    rintro ⟨x,y⟩
    rw [Zsqrtd.star_mk,Zsqrtd.decompose,Zsqrtd.decompose,map_add,map_mul,map_intCast,map_intCast,he,
      Int.cast_neg,neg_mul,mul_neg]

variable {q d : ℕ} {K : IntermediateField ℚ ℂ} [NumberField K]

lemma ComesFrom.unit {u : Source q d} {z : GaussianInt} (hu : ComesFrom u z) (either : Bool)
    (hz : IsUnit z) : project either q d u = 1 := by
  apply Prod.ext
  · apply Units.ext
    rw [hu.norm, ← gnorm_coe_int,gnorm_unit hz]
    simp
  · change (project either q d u).2 = 1
    rw [hu.line_test]
    have h := (mem_gUnits_iff z).mpr hz
    simp only [gUnits,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl <;> simp [gi,show (-1 : ZMod 2) = 1 by decide]

structure Setup (K : IntermediateField ℚ ℂ) [NumberField K] (q d : ℕ) where
  equiv : GaussianInt ≃+* 𝓞 K
  prime : q.Prime
  nonzero : d ≠ 0
  cop : q.Coprime d
  odd : Nat.Coprime 2 (q*d)

namespace Setup

variable (S : Setup K q d)

def reduction := (reduce (2*(q*d))).comp S.equiv.symm.toRingHom

lemma onto : Function.Surjective S.reduction :=
  (reduce_onto _).comp S.equiv.symm.surjective

def extract : (𝓞 K ⧸ RingHom.ker S.reduction)ˣ ≃* Source q d :=
  (Units.mapEquiv (RingHom.quotientKerEquivOfSurjective S.onto).toMulEquiv).trans (combine S.cop S.odd)

lemma extract_from {u : (𝓞 K ⧸ RingHom.ker S.reduction)ˣ} {z : 𝓞 K}
    (hu : u.val = Ideal.Quotient.mk (RingHom.ker S.reduction) z) : ComesFrom (S.extract u) (S.equiv.symm z) := by
  apply combine_from S.cop S.odd
  change RingHom.quotientKerEquivOfSurjective S.onto u.val = _
  rw [hu]
  rfl

def data (either : Bool) : Data K (Target either q d) (2*(q*d)) where
  modulus := RingHom.ker S.reduction
  proper := by
    have hq := S.prime.pos
    have hd := Nat.pos_of_ne_zero S.nonzero
    have : Fact (1 < 2*(q*d)) := ⟨by have := Nat.mul_pos hq hd; omega⟩
    intro h
    have he : S.reduction 1 = 0 := RingHom.mem_ker.mp (by rw [h]; trivial)
    rw [map_one] at he
    exact one_ne_zero (congrArg QuadraticAlgebra.re he : (1 : ZMod (2*(q*d))) = 0)
  pos := mul_ne_zero (by decide) (mul_ne_zero S.prime.ne_zero S.nonzero)
  divides := by
    rw [RingHom.mem_ker,map_natCast]
    exact QuadraticAlgebra.ext (ZMod.natCast_self _) rfl
  send := (project either q d).comp S.extract.toMonoidHom
  onto := (project_onto either S.prime d).comp S.extract.surjective
  trivial := fun u => (S.extract_from (u := Units.map (Ideal.Quotient.mk _).toMonoidHom u)
    (z := u.val) rfl).unit either (u.isUnit.map S.equiv.symm)

lemma coming (either : Bool) {z : 𝓞 K} (hu : IsUnit ((S.data either).red z)) :
    ComesFrom (S.extract hu.unit) (S.equiv.symm z) := S.extract_from rfl

lemma records (either : Bool) : (S.data either).RecordsNorm q (MonoidHom.fst _ _) := by
  intro z hz
  rw [norm_gaussian S.equiv]
  exact ((S.coming either hz).norm either).trans (GaussianInt.natCast_natAbs_norm _).symm

lemma stable (either : Bool) : (S.data either).Stable := by
  intro e
  rcases automorphism ((S.equiv.trans e).trans S.equiv.symm) with ha | ha
  · refine ⟨MonoidHom.id _,fun z hu hv => ?_⟩
    have he : e z = z := S.equiv.symm.injective (by simpa using ha (S.equiv.symm z))
    change (S.data either).send hv.unit = (S.data either).send hu.unit
    exact congrArg _ (Units.ext (congrArg (S.data either).red he))
  · refine ⟨reverse either q d,fun z hu hv => ?_⟩
    have he : S.equiv.symm (e z) = star (S.equiv.symm z) := by simpa using ha (S.equiv.symm z)
    have hw := S.coming either hv
    rw [he] at hw
    exact (S.coming either hu).conjugate hw either

end Setup

end

end Conjectures.Goldbach.Anon12Artin_aux.Ray
