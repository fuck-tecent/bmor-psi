import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Module.SpanRankOperations
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part011Residue

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Shared.AffineDimension
section

/-!
# Dimension and altitude for affine domains over fields

Through `affineDomain_point_height` is a modified port (extract,

`OAI/Computability/BorderVNP/BranchCurveAffineDimension.lean`
in OpenAI's November release; Apache License 2.0 (see LICENSE).
-/

section

namespace OAI.NumberTheory.Transcendence.AffineDimension

/-- Every closed point of affine space in dimension `n` has height `n`. -/
theorem affineSpace_point_height {K : Type*} [Field K] (n : ℕ)
    (m : Ideal (MvPolynomial (Fin n) K)) [m.IsMaximal] : m.height = n := by
  induction n with
  | zero =>
    have h := Ideal.height_le_ringKrullDim_of_ne_top (Ideal.IsPrime.ne_top' (I := m))
    simpa using h
  | succ n ih =>
    let e := (MvPolynomial.finSuccEquiv K n).toRingEquiv
    let Q := m.map e
    have : Q.IsMaximal := Ideal.map_isMaximal_of_equiv e
    let p := Q.under (MvPolynomial (Fin n) K)
    have : p.IsMaximal := Polynomial.isMaximal_comap_C_of_isJacobsonRing Q
    have hm : Q.height = m.height := e.height_map m
    rw [← hm, Polynomial.height_eq_height_add_one p Q, ih p, Nat.cast_succ]

/-- An integral Noether normalization gives both the dimension and the
height of each closed point of the affine domain. -/
theorem dimension_of_normalization {K A : Type*} [Field K] [CommRing A] [IsDomain A]
    [Algebra K A] [Algebra.FiniteType K A] (m : Ideal A) [m.IsMaximal]
    (n : ℕ) (g : MvPolynomial (Fin n) K →ₐ[K] A)
    (hinj : Function.Injective g) (hint : g.toRingHom.IsIntegral) :
    (m.height : WithBot ℕ∞) = ringKrullDim A ∧ ringKrullDim A = n := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  let R := MvPolynomial (Fin n) K
  let : Algebra R A := g.toRingHom.toAlgebra
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have : Algebra.IsIntegral R A := ⟨hint⟩
  have : IsIntegrallyClosed R := inferInstanceAs (IsIntegrallyClosed (MvPolynomial (Fin n) K))
  let p := m.under R
  have : p.IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal m
  have hheight : (n : ℕ∞) ≤ m.height := by
    rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p m, affineSpace_point_height n p]
    exact le_self_add
  have hdim : ringKrullDim A ≤ ringKrullDim R := by
    apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R A))
    intro P Q hPQ
    exact Ideal.IsIntegral.under_lt_under (R := R) (I := P.asIdeal) (J := Q.asIdeal) hPQ
  have hR : ringKrullDim R = n := by simp [R]
  rw [hR] at hdim
  have low : (n : WithBot ℕ∞) ≤ m.height := by exact_mod_cast hheight
  have high : (m.height : WithBot ℕ∞) ≤ ringKrullDim A :=
    Ideal.height_le_ringKrullDim_of_ne_top Ideal.IsPrime.ne_top'
  exact ⟨le_antisymm high (hdim.trans low), le_antisymm hdim (low.trans high)⟩

/-- Closed points of an affine domain all have the full Krull dimension.
Noether normalization gives a finite polynomial subring; going down lifts
the full chain at the contracted closed point. -/
theorem affineDomain_point_height {K A : Type*} [Field K] [CommRing A] [IsDomain A]
    [Algebra K A] [Algebra.FiniteType K A] (m : Ideal A) [m.IsMaximal] :
    (m.height : WithBot ℕ∞) = ringKrullDim A := by
  obtain ⟨n, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg K A
  exact (dimension_of_normalization m n g hinj hint).1

end OAI.NumberTheory.Transcendence.AffineDimension

/-- Krull dimension via transcendence degree. -/
theorem Algebra.FiniteType.ringKrullDim_eq_trdeg
    (k A : Type*) [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] :
    ringKrullDim A = (Algebra.trdeg k A).toENat := by
  obtain ⟨n, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k A
  obtain ⟨m,hm⟩ := Ideal.exists_maximal A
  rw [(OAI.NumberTheory.Transcendence.AffineDimension.dimension_of_normalization m n g hinj hint).2]
  let R := MvPolynomial (Fin n) k
  let := g.toRingHom.toAlgebra
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have : Algebra.IsIntegral R A := ⟨hint⟩
  have : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq fun x => (g.commutes x).symm
  have e := lift_trdeg_add_eq k R A
  rw [trdeg_eq_zero (R := R), MvPolynomial.trdeg_of_isDomain] at e
  have h := congrArg Cardinal.toENat e
  simp at h
  simp [← h]

private theorem isolated_maximal {A : Type*} [CommRing A]
    [IsNoetherianRing A] [IsJacobsonRing A] {J p : Ideal A}
    (h : p ∈ J.minimalPrimes) :
    ∃ m : Ideal A, m.IsMaximal ∧ p ≤ m ∧
      ∀ q : Ideal A, q.IsPrime → J ≤ q → q ≤ m → p ≤ q := by
  have hf := (Ideal.finite_minimalPrimes_of_isNoetherianRing _ J).sdiff (t := {p})
  let I := hf.toFinset.prod id
  have hIp : ¬ I ≤ p.jacobson := by
    rw [IsJacobsonRing.out' _ h.1.1.isRadical]
    intro hle
    obtain ⟨q,hq,hqp⟩ := h.1.1.prod_le.mp hle
    rw [hf.mem_toFinset] at hq
    exact hq.2 (le_antisymm hqp (h.2 hq.1.1 hqp))
  rw [Ideal.jacobson, le_sInf_iff] at hIp
  push Not at hIp
  obtain ⟨m, ⟨hpm,hm⟩, hIm⟩ := hIp
  refine ⟨m, hm, hpm, fun q hq hJq hqm => ?_⟩
  obtain ⟨p',hp',hle⟩ := Ideal.exists_minimalPrimes_le hJq
  by_cases eq : p' = p
  · exact eq ▸ hle
  · exact (hIm (hm.isPrime.prod_le.mpr
      ⟨p', hf.mem_toFinset.mpr ⟨hp',eq⟩, hle.trans hqm⟩)).elim

/-- Altitude via isolated specialization to a maximal ideal. -/
theorem PrimeSpectrum.height_add_coheight_eq_of_jacobson
    {A : Type*} [CommRing A] [IsNoetherianRing A] [IsJacobsonRing A]
    (he : ∀ m : Ideal A, m.IsMaximal → (m.height : WithBot ℕ∞) = ringKrullDim A)
    (p : PrimeSpectrum A) :
    ((Order.height p + Order.coheight p : ℕ∞) : WithBot ℕ∞) = ringKrullDim A := by
  apply le_antisymm
  · have : Nonempty (PrimeSpectrum A) := ⟨p⟩
    rw [ringKrullDim, Order.krullDim_eq_iSup_height_add_coheight_of_nonempty, WithBot.coe_le_coe]
    exact le_iSup (fun q : PrimeSpectrum A => Order.height q + Order.coheight q) p
  obtain ⟨s,hp,hs⟩ := Ideal.exists_finset_card_eq_height_of_isNoetherianRing p.asIdeal
  let J := Ideal.span (s : Set A)
  obtain ⟨m,hm,hpm,iso⟩ := isolated_maximal hp
  rw [← he m hm, WithBot.coe_le_coe, add_comm]
  have hJm : J ≤ m := hp.le.trans hpm
  let q := Ideal.Quotient.mk J
  let z : PrimeSpectrum (A ⧸ J) := ⟨m.map q, Ideal.isPrime_map_quotientMk_of_isPrime hJm⟩
  have hd : m.height ≤ Order.height z + Order.height p := by
    rw [← z.height_eq_orderHeight, ← p.height_eq_orderHeight, ← hs]
    simpa using Ideal.height_le_height_add_encard_of_subset (p := m)
      (s : Set A) (Ideal.span_le.mp hJm)
  refine hd.trans (add_le_add_left ?_ _)
  rw [← WithBot.coe_le_coe, Order.height_eq_krullDim_Iic, Order.coheight_eq_krullDim_Ici]
  have hz : Ideal.comap q z.asIdeal = m := by
    rw [show z.asIdeal = _ from rfl, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
    apply sup_eq_left.mpr
    exact fun x hx => hJm (Ideal.Quotient.eq_zero_iff_mem.mp hx)
  let φ (w : Set.Iic z) : Set.Ici p :=
    ⟨comap q w, by
      refine iso _ (comap q w).isPrime ?_ ?_
      · intro x hx
        change q x ∈ w.val.asIdeal
        rw [show q x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx]
        exact Ideal.zero_mem _
      · exact le_trans (Ideal.comap_mono w.property) hz.le⟩
  apply Order.krullDim_le_of_strictMono φ
  intro w w' hw
  change Ideal.comap q _ < Ideal.comap q _
  simp only [lt_iff_le_not_ge, Ideal.comap_le_comap_iff_of_surjective q
    Ideal.Quotient.mk_surjective]
  exact lt_iff_le_not_ge.mp hw

theorem Algebra.FiniteType.height_add_coheight_eq
    (k : Type*) [Field k] {A : Type*} [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A]
    (p : PrimeSpectrum A) :
    ((Order.height p + Order.coheight p : ℕ∞) : WithBot ℕ∞) = ringKrullDim A :=
  have := Algebra.FiniteType.isNoetherianRing k A
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
  PrimeSpectrum.height_add_coheight_eq_of_jacobson
    (fun m _ => OAI.NumberTheory.Transcendence.AffineDimension.affineDomain_point_height (K := k) m) p

lemma Algebra.FiniteType.ringKrullDim_lt_top
    (k A : Type*) [Field k] [CommRing A] [Algebra k A] [h : Algebra.FiniteType k A] :
    ringKrullDim A < ⊤ := by
  obtain ⟨n,f,hf⟩ := iff_quotient_mvPolynomial''.mp h
  refine lt_of_le_of_lt (ringKrullDim_le_of_surjective f.toRingHom hf) ?_
  simp
  exact WithBot.coe_lt_coe.mpr (show (n : ℕ∞) < ⊤ by simp)

end
end

-- OAI.NumberTheory.Transcendence.Geo.Smooth.Dimension
section

/-!
# Dimension and transcendence degree for schemes

`Order.height x` is dimension of the closure, `Order.coheight x`
dimension of stalk; both in ℕ∞. `topologicalKrullDim X = Order.krullDim X`,
supremum of heights or coheights in `WithBot ℕ∞`.

For schemes locally of finite type over a field:

* height equals residual transcendence degree;
* height plus codimension in any larger irreducible subset
  equals height of that subset;
* finite dimension if quasi-compact.
-/

section

noncomputable section

open CategoryTheory

namespace RingHom

universe u

variable {R A : Type*} [CommRing R] [CommRing A]

def trdegENat (f : R →+* A) : ℕ∞ :=
  letI := f.toAlgebra
  (Algebra.trdeg R A).toENat

lemma trdegENat_algebraMap (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] :
    (algebraMap R A).trdegENat = (Algebra.trdeg R A).toENat := by
  unfold trdegENat
  rw [toAlgebra_algebraMap]

lemma trdegENat_comp {B : Type*} [CommRing B] [Nontrivial R] [NoZeroDivisors B]
    (f : R →+* A) (g : A →+* B) (hf : Function.Injective f) (hg : Function.Injective g) :
    (g.comp f).trdegENat = f.trdegENat + g.trdegENat := by
  let := f.toAlgebra
  let := g.toAlgebra
  let := (g.comp f).toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective _ _).mpr hf
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective _ _).mpr hg
  have h := congrArg Cardinal.toENat (lift_trdeg_add_eq R A B)
  simpa [trdegENat] using h.symm

variable {K L M : Type*} [Field K] [Field L] [Field M]

lemma trdegENat_comp_field (f : K →+* L) (g : L →+* M) :
    (g.comp f).trdegENat = f.trdegENat + g.trdegENat :=
  trdegENat_comp f g f.injective g.injective

lemma trdegENat_of_finite [Nontrivial R] {f : R →+* A} (h : f.Finite) : f.trdegENat = 0 := by
  let := f.toAlgebra
  have : Module.Finite R A := h
  simp [trdegENat, trdeg_eq_zero]

lemma trdegENat_of_surjective [Nontrivial R] {f : R →+* A} (h : Function.Surjective f) :
    f.trdegENat = 0 :=
  trdegENat_of_finite (Finite.of_surjective f h)

end RingHom

namespace AlgebraicGeometry

universe u
variable {X Y Z : Scheme.{u}}
variable {A : Type u} [CommRing A] {k : Type u} [Field k]

namespace Scheme

lemma topologicalKrullDim_eq (X : Scheme.{u}) :
    topologicalKrullDim X = Order.krullDim X :=
  Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints

lemma height_le_dim (x : X) : (Order.height x : WithBot ℕ∞) ≤ topologicalKrullDim X := by
  rw [topologicalKrullDim_eq]
  exact Order.height_le_krullDim x

lemma coheight_le_dim (x : X) : (Order.coheight x : WithBot ℕ∞) ≤ topologicalKrullDim X := by
  rw [topologicalKrullDim_eq]
  exact Order.coheight_le_krullDim x

namespace Hom

lemma le_iff_of_isPreimmersion (f : X ⟶ Y) [IsPreimmersion f] {x y : X} :
    f x ≤ f y ↔ x ≤ y :=
  f.isEmbedding.isInducing.specializes_iff

lemma lt_iff_of_isPreimmersion (f : X ⟶ Y) [IsPreimmersion f] {x y : X} :
    f x < f y ↔ x < y := by
  simp only [lt_iff_le_not_ge, f.le_iff_of_isPreimmersion]

lemma strictMono_of_isPreimmersion (f : X ⟶ Y) [IsPreimmersion f] : StrictMono f :=
  fun _ _ => f.lt_iff_of_isPreimmersion.mpr

lemma height_le_of_isPreimmersion (f : X ⟶ Y) [IsPreimmersion f] (x : X) :
    Order.height x ≤ Order.height (f x) :=
  Order.height_le_height_apply_of_strictMono _ f.strictMono_of_isPreimmersion _

lemma coheight_le_of_isPreimmersion (f : X ⟶ Y) [IsPreimmersion f] (x : X) :
    Order.coheight x ≤ Order.coheight (f x) :=
  Order.coheight_le_coheight_apply_of_strictMono _ f.strictMono_of_isPreimmersion _

lemma height_of_isClosedImmersion (f : X ⟶ Y) [IsClosedImmersion f] (x : X) :
    Order.height (f x) = Order.height x := by
  refine (Order.height_eq_of_strictMono f f.strictMono_of_isPreimmersion ?_ x).symm
  intro a b h
  obtain ⟨c,rfl⟩ := (show f a ⤳ b from h.le).mem_closed f.isClosedEmbedding.isClosed_range
    (Set.mem_range_self a)
  exact ⟨c, f.lt_iff_of_isPreimmersion.mp h, rfl⟩

end Hom

end Scheme

lemma topologicalKrullDim_sp (A : Type u) [CommRing A] :
    topologicalKrullDim (Sp A) = ringKrullDim A :=
  (Scheme.topologicalKrullDim_eq _).trans
    ((Order.krullDim_eq_of_orderIso (specOrderIsoPrimeSpectrum _)).trans
      Order.krullDim_orderDual)

lemma Scheme.dim_eq_height {x : X} (hx : ∀ y, y ≤ x) :
    topologicalKrullDim X = Order.height x := by
  refine le_antisymm ?_ (Scheme.height_le_dim x)
  rw [Scheme.topologicalKrullDim_eq, Order.krullDim_eq_iSup_height]
  exact iSup_le fun y => WithBot.coe_le_coe.mpr (Order.height_mono (hx y))

/-- Residual transcendence degree. -/
def Scheme.Hom.resTrdeg (f : X ⟶ Sp k) (x : X) : ℕ∞ :=
  (f.pt (X.ptRes x)).toRingHom.trdegENat

lemma Scheme.Hom.resTrdeg_comp (i : X ⟶ Y) (f : Y ⟶ Sp k) (x : X) :
    (i ≫ f).resTrdeg x = f.resTrdeg (i x) + (i.mapRes x).trdegENat := by
  rw [resTrdeg, ← pt.mapRes_comp_pt_ptRes, RingHom.trdegENat_comp_field, resTrdeg]

lemma Scheme.Hom.resTrdeg_comp_of_isPreimmersion (i : X ⟶ Y) [IsPreimmersion i]
    (f : Y ⟶ Sp k) (x : X) :
    (i ≫ f).resTrdeg x = f.resTrdeg (i x) := by
  rw [resTrdeg_comp, RingHom.trdegENat_of_surjective (i.bijective_mapRes x).surjective, add_zero]

namespace Sp

lemma height_eq_ringKrullDim (x : Sp A) :
    (Order.height x : WithBot ℕ∞) = ringKrullDim (A ⧸ x.asIdeal) := by
  let i := map (Ideal.Quotient.mk x.asIdeal)
  have : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have : x.asIdeal.IsPrime := x.isPrime
  let η : Sp (A ⧸ x.asIdeal) := ⟨⊥, inferInstance⟩
  have e : i η = x := PrimeSpectrum.ext (Ideal.mk_ker)
  rw [← topologicalKrullDim_sp, Scheme.dim_eq_height (x := η) (fun y =>
      (specOrderIsoPrimeSpectrum _).le_iff_le.mp (show ⊥ ≤ y.asIdeal from bot_le)),
    ← i.height_of_isClosedImmersion, e]

private lemma presentation (f : Sp A ⟶ Sp k) [LocallyOfFiniteType f] :
    ∃ g : k →+* A, g.FiniteType ∧ map g = f := by
  let a : (Sp k).pt A := ⟨f⟩
  have e : map a.toRingHom = f := congrArg Scheme.pt.hom (pt_toRingHom a)
  exact ⟨_, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)
      (φ := CommRingCat.ofHom a.toRingHom) |>.mp (show LocallyOfFiniteType (map _) from e.symm ▸ inferInstance), e⟩

private lemma height_affine (f : Sp A ⟶ Sp k) [LocallyOfFiniteType f] (x : Sp A) :
    Order.height x = f.resTrdeg x := by
  obtain ⟨g,hg,rfl⟩ := presentation f
  let := g.toAlgebra
  have : Algebra.FiniteType k A := hg
  let P : Ideal A := x.asIdeal
  have : P.IsPrime := x.isPrime
  let q := algebraMap k (A ⧸ P)
  let j := algebraMap (A ⧸ P) P.ResidueField
  have e : (resEquiv x).toRingHom.comp ((map g).pt ((Sp A).ptRes x)).toRingHom = j.comp q := by
    rw [map_pt, toRingHom_pt]
    ext t
    change resEquiv x _ = j (algebraMap _ _ t)
    rw [RingHom.comp_apply, resEquiv_ptRes, IsScalarTower.algebraMap_apply k A (A ⧸ P)]
    exact IsScalarTower.algebraMap_apply A (A ⧸ P) P.ResidueField _
  have ej : j.trdegENat = 0 := by
    have := IsLocalization.isAlgebraic P.ResidueField (nonZeroDivisors (A ⧸ P))
    rw [RingHom.trdegENat_algebraMap, trdeg_eq_zero, map_zero]
  have h := congrArg RingHom.trdegENat e
  rw [RingHom.trdegENat_comp_field,
    RingHom.trdegENat_of_surjective (show Function.Surjective (resEquiv x).toRingHom
      from (resEquiv x).surjective),
    RingHom.trdegENat_comp _ _ q.injective (IsFractionRing.injective ..),
    ej, add_zero, add_zero] at h
  rw [Scheme.Hom.resTrdeg, h, ← WithBot.coe_eq_coe, height_eq_ringKrullDim,
    Algebra.FiniteType.ringKrullDim_eq_trdeg k, RingHom.trdegENat_algebraMap]

private lemma finite_affine (f : Sp A ⟶ Sp k) [LocallyOfFiniteType f] :
    topologicalKrullDim (Sp A) < ⊤ := by
  obtain ⟨g,hg,rfl⟩ := presentation f
  let := g.toAlgebra
  have : Algebra.FiniteType k A := hg
  rw [topologicalKrullDim_sp]
  exact Algebra.FiniteType.ringKrullDim_lt_top k A

private lemma altitude_affine [IsIntegral (Sp A)] (f : Sp A ⟶ Sp k) [LocallyOfFiniteType f]
    (x : Sp A) :
    ((Order.height x + Order.coheight x : ℕ∞) : WithBot ℕ∞) =
      topologicalKrullDim (Sp A) := by
  obtain ⟨g,hg,rfl⟩ := presentation f
  let := g.toAlgebra
  have : Algebra.FiniteType k A := hg
  have : IsDomain A := (affine_isIntegral_iff (.of A)).mp ‹_›
  rw [topologicalKrullDim_sp, ← Order.height_orderIso (specOrderIsoPrimeSpectrum _) x,
    ← Order.coheight_orderIso (specOrderIsoPrimeSpectrum _) x, add_comm]
  exact Algebra.FiniteType.height_add_coheight_eq k x

end Sp

namespace Scheme.Hom

private lemma through_affine (x : X) :
    ∃ (A : CommRingCat.{u}) (i : Sp A ⟶ X), IsOpenImmersion i ∧ x ∈ Set.range i := by
  obtain ⟨j,y,rfl⟩ := X.affineCover.exists_eq x
  exact ⟨_, X.affineCover.f j, inferInstanceAs (IsOpenImmersion (X.affineCover.f j)), y, rfl⟩

variable (f : X ⟶ Sp k) [LocallyOfFiniteType f]

lemma strictMono_resTrdeg : StrictMono f.resTrdeg := by
  intro x y h
  obtain ⟨A,i,hi,a,rfl⟩ := through_affine x
  obtain ⟨b,rfl⟩ := (show y ⤳ i a from h.le).mem_open i.isOpenEmbedding.isOpen_range
    (Set.mem_range_self a)
  rw [← i.resTrdeg_comp_of_isPreimmersion, ← i.resTrdeg_comp_of_isPreimmersion,
    ← Sp.height_affine, ← Sp.height_affine]
  refine Order.height_strictMono (i.lt_iff_of_isPreimmersion.mp h) ?_
  exact WithBot.coe_lt_coe.mp (lt_of_le_of_lt (height_le_dim a) (Sp.finite_affine (i ≫ f)))

lemma height_eq_resTrdeg (x : X) : Order.height x = f.resTrdeg x := by
  refine le_antisymm ?_ ?_
  · simpa using Order.height_le_height_apply_of_strictMono _ f.strictMono_resTrdeg x
  · obtain ⟨A,i,hi,a,rfl⟩ := through_affine x
    rw [← i.resTrdeg_comp_of_isPreimmersion, ← Sp.height_affine]
    exact i.height_le_of_isPreimmersion _

lemma height_eq_trdeg (x : X) : Order.height x =
    (f.pt (X.ptRes x)).toRingHom.trdegENat :=
  f.height_eq_resTrdeg x

include f in
lemma height_lt_top (x : X) : Order.height x < ⊤ := by
  obtain ⟨A,i,hi,a,rfl⟩ := through_affine x
  rw [height_eq_resTrdeg f, ← i.resTrdeg_comp_of_isPreimmersion, ← Sp.height_affine]
  exact WithBot.coe_lt_coe.mp (lt_of_le_of_lt (height_le_dim a) (Sp.finite_affine (i ≫ f)))

include f in
lemma coheight_lt_top (x : X) : Order.coheight x < ⊤ := by
  obtain ⟨A,i,hi,a,rfl⟩ := through_affine x
  rw [coheight_eq_of_isOpenImmersion]
  exact WithBot.coe_lt_coe.mp (lt_of_le_of_lt (coheight_le_dim a) (Sp.finite_affine (i ≫ f)))

include f
lemma height_add (i : Y ⟶ X) [LocallyOfFiniteType i] (y : Y) :
    Order.height (i y) + (i.mapRes y).trdegENat = Order.height y := by
  rw [height_eq_resTrdeg f, height_eq_resTrdeg (i ≫ f), resTrdeg_comp]

lemma height_apply_le (i : Y ⟶ X) [LocallyOfFiniteType i] (y : Y) :
    Order.height (i y) ≤ Order.height y :=
  (f.height_add i y).le.trans' le_self_add

lemma height_eq_of_isPreimmersion (i : Y ⟶ X) [IsPreimmersion i] [LocallyOfFiniteType i]
    (y : Y) :
    Order.height (i y) = Order.height y :=
  le_antisymm (f.height_apply_le i y) (i.height_le_of_isPreimmersion y)

lemma height_eq_of_isOpenImmersion (i : Y ⟶ X) [IsOpenImmersion i] (y : Y) :
    Order.height (i y) = Order.height y :=
  f.height_eq_of_isPreimmersion i y

lemma topologicalKrullDim_lt_top [CompactSpace X] : topologicalKrullDim X < ⊤ := by
  choose A i hi hr using through_affine (X := X)
  obtain ⟨s,h⟩ := CompactSpace.elim_nhds_subcover (fun x => Set.range (i x))
    (fun x => (i x).isOpenEmbedding.isOpen_range.mem_nhds (hr x))
  refine lt_of_le_of_lt (b := s.sup (fun x => topologicalKrullDim (Sp (A x)))) ?_
    ((Finset.sup_lt_iff bot_lt_top).mpr (fun x _ => Sp.finite_affine (i x ≫ f)))
  rw [Scheme.topologicalKrullDim_eq, Order.krullDim_eq_iSup_coheight]
  refine iSup_le fun y => ?_
  obtain ⟨x,hx,z,rfl⟩ := Set.mem_iUnion₂.mp (h.ge (Set.mem_univ y))
  rw [coheight_eq_of_isOpenImmersion]
  exact (Scheme.coheight_le_dim z).trans (Finset.le_sup (f := fun x => topologicalKrullDim (Sp (A x))) hx)

lemma height_add_coheight [IsIntegral X] (x : X) :
    ((Order.height x + Order.coheight x : ℕ∞) : WithBot ℕ∞) = topologicalKrullDim X := by
  obtain ⟨A,i,hi,a,rfl⟩ := through_affine x
  have : Nonempty (Sp A) := ⟨a⟩
  have := isIntegral_of_isOpenImmersion i
  obtain ⟨η,hη⟩ := (show (⊤ : X) ⤳ i a from show i a ≤ ⊤ by exact le_top).mem_open i.isOpenEmbedding.isOpen_range
    (Set.mem_range_self a)
  rw [f.height_eq_of_isOpenImmersion, coheight_eq_of_isOpenImmersion,
    Sp.altitude_affine (i ≫ f), Scheme.dim_eq_height (x := η)]
  · rw [← f.height_eq_of_isOpenImmersion i, hη, Scheme.dim_eq_height (x := (⊤ : X)) (fun _ => le_top)]
  · intro b
    rw [← i.le_iff_of_isPreimmersion, hη]
    exact le_top

end Scheme.Hom

open Scheme.IdealSheafData TopologicalSpace

namespace Scheme.IdealSheafData

instance (s : Closeds X) : IsReduced (vanishingIdeal s).subscheme := by
  rw [IsReduced.iff_of_openCover _ (vanishingIdeal s).subschemeCover.openCover]
  intro U
  apply (affine_isReduced_iff _).mpr
  exact (Ideal.isRadical_iff_quotient_reduced _).mp (PrimeSpectrum.isRadical_vanishingIdeal _)

lemma integral_vanishingIdeal {s : Closeds X} (h : IsIrreducible (s : Set X)) :
    IsIntegral (vanishingIdeal s).subscheme := by
  have : IrreducibleSpace (vanishingIdeal s).subscheme := by
    change IrreducibleSpace ((vanishingIdeal s).support : Set X)
    rw [coe_support_vanishingIdeal]
    exact isIrreducible_iff_irreducibleSpace.mp h
  exact isIntegral_of_irreducibleSpace_of_isReduced _

instance (x : X) : IsIntegral (vanishingIdeal (Closeds.closure {x})).subscheme :=
  integral_vanishingIdeal isIrreducible_singleton.closure

end Scheme.IdealSheafData

namespace Scheme.Hom

variable (f : X ⟶ Sp k) [LocallyOfFiniteType f]
include f

/-- Codimension in any larger irreducible subset. -/
lemma altitude (y : X) (x : Set.Iic y) :
    Order.height x.val + Order.coheight x = Order.height y := by
  let I := vanishingIdeal (Closeds.closure {y})
  let i := I.subschemeι
  have hi (z : X) : z ∈ Set.range i ↔ z ≤ y := by
    rw [range_subschemeι, coe_support_vanishingIdeal]
    exact specializes_iff_mem_closure.symm
  obtain ⟨η,hη⟩ := (hi y).mpr le_rfl
  obtain ⟨z,hz⟩ := (hi x.val).mpr x.property
  have hd : topologicalKrullDim I.subscheme = Order.height y := by
    rw [dim_eq_height (x := η), ← i.height_of_isClosedImmersion, hη]
    intro w
    rw [← i.le_iff_of_isPreimmersion, hη]
    exact (hi _).mp (Set.mem_range_self _)
  let emb : I.subscheme ↪o Set.Iic y :=
    ⟨⟨fun w => ⟨i w,(hi _).mp (Set.mem_range_self _)⟩,
      fun _ _ e => i.isEmbedding.injective (congrArg (fun p : Set.Iic y => p.val) e)⟩,
      i.le_iff_of_isPreimmersion⟩
  let e := OrderIso.ofSurjective emb (fun p => by
    obtain ⟨w,hw⟩ := (hi _).mpr p.property
    exact ⟨w,Subtype.ext hw⟩)
  have h := (i ≫ f).height_add_coheight z
  rw [← i.height_of_isClosedImmersion, hz, ← Order.coheight_orderIso e,
    show e z = x from Subtype.ext hz, hd, WithBot.coe_eq_coe] at h
  exact h

/-- Every specialization jump costs exactly 1. -/
lemma height_add_one_of_covBy {x y : X} (h : x ⋖ y) : Order.height x + 1 = Order.height y := by
  let a : Set.Iic y := ⟨x,h.le⟩
  let b : Set.Iic y := ⟨y,Set.mem_Iic.mpr le_rfl⟩
  have ht (z : Set.Iic y) : z ≤ b := z.property
  have hz : Order.coheight b = 0 := Order.coheight_eq_zero.mpr (fun z _ => ht z)
  have he : Order.coheight a = 1 := by
    refine le_antisymm ?_ (by simpa [hz] using Order.coheight_add_one_le (show a < b from h.1))
    rw [Order.coheight_eq_iSup_gt_coheight]
    refine iSup_le fun z => iSup_le fun haz => ?_
    have hb : b ≤ z := by by_contra n; exact h.2 haz (lt_of_le_not_ge (ht z) n)
    simpa [hz] using add_le_add_left (Order.coheight_anti hb) 1
  simpa [he] using f.altitude y a

lemma height_le_height_add_coheight {x y : X} (h : x ≤ y) :
    Order.height y ≤ Order.height x + Order.coheight x := by
  let a : Set.Iic y := ⟨x,h⟩
  rw [← f.altitude y a]
  exact add_le_add le_rfl (Order.coheight_le_coheight_apply_of_strictMono _
    (Subtype.strictMono_coe _) a)

/-- Choose a component of maximal dimension through x. -/
lemma exists_height_eq_height_add_coheight (x : X) :
    ∃ y, x ≤ y ∧ IsMax y ∧ Order.height y = Order.height x + Order.coheight x := by
  obtain ⟨p,hp,hℓ⟩ := Order.exists_series_of_coheight_eq_coe x
    (ENat.natCast_toNat (f.coheight_lt_top x).ne).symm
  let q := LTSeries.mk p.length (fun i => (⟨p i,p.strictMono.monotone (Fin.le_last _)⟩ :
    Set.Iic p.last)) (fun _ _ h => p.strictMono h)
  have he : (p.length : ℕ∞) = Order.coheight x := by
    rw [hℓ, ENat.natCast_toNat (f.coheight_lt_top x).ne]
  have hxy : x ≤ p.last := by rw [← hp]; exact p.head_le_last
  have ht : Order.height p.last = Order.height x + Order.coheight x := by
    refine le_antisymm (f.height_le_height_add_coheight hxy) ?_
    rw [← f.altitude p.last q.head, show q.head.val = x from hp, ← he]
    exact add_le_add le_rfl (Order.length_le_coheight_head (p := q))
  refine ⟨_,hxy,fun y h => ?_,ht⟩
  by_contra n
  have hlt := Order.height_strictMono (lt_of_le_not_ge h n) (f.height_lt_top _)
  rw [ht] at hlt
  exact hlt.not_ge (f.height_le_height_add_coheight (hxy.trans h))

/-- Dimension is height of the generic point on an irreducible scheme,
without reducedness. -/
lemma height_add_coheight_of_irreducible [IrreducibleSpace X] (x : X) :
    ((Order.height x + Order.coheight x : ℕ∞) : WithBot ℕ∞) = topologicalKrullDim X := by
  obtain ⟨y,_,hy,he⟩ := f.exists_height_eq_height_add_coheight x
  rw [← he]
  exact (dim_eq_height (x := y) (fun z => by
    have ht (w : X) : w ≤ genericPoint X :=
      (genericPoint_spec X).specializes trivial
    exact (ht z).trans (hy (ht y)))).symm

end Scheme.Hom

end AlgebraicGeometry

end
end
end
