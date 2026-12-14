import Mathlib
import Conjectures.Goldbach.PolynomialEighthMomentSupport.Cartier
import Conjectures.Goldbach.PolynomialEighthMomentSupport.Congruences
import Conjectures.Goldbach.PolynomialEighthMomentSupport.Specialization

-- EightReduce
section
/-! Uniform independence of integral monomials after reduction.
No degree cutoff is needed. Clear leading coefficients in the given finite
algebra, then reduce a monic relation after scaling its roots by p. -/
namespace EightReduce
noncomputable section
open Filter

theorem clears {R H : Type} [CommRing R] [IsDomain R] [Field H] [Algebra R H]
    [Algebra.IsAlgebraic R H] (A : Subalgebra ℤ H) (hA : A.FG) :
    ∃ d : R, d ≠ 0 ∧ ∀ y ∈ A, ∃ i : ℕ, IsIntegral R (d^i • y) := by
  classical
  obtain ⟨s,hs,rfl⟩ := Subalgebra.fg_def.mp hA
  let : Fintype ↥s := hs.fintype
  choose c hc ht using fun z : ↥s =>
    (Algebra.IsAlgebraic.isAlgebraic (R := R) (z : H)).exists_integral_multiple
  let d := ∏ z, c z
  refine ⟨d,Finset.prod_ne_zero_iff.mpr (fun z _ => hc z),?_⟩
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem z hz =>
    let w : ↥s := ⟨z,hz⟩
    obtain ⟨b,hb⟩ := Finset.dvd_prod_of_mem c (Finset.mem_univ w)
    refine ⟨1,?_⟩
    rw [pow_one,show d = c w * b from hb,mul_comm,mul_smul]
    exact (ht w).smul b
  | algebraMap n =>
    refine ⟨0,?_⟩
    rw [pow_zero,one_smul]
    exact isIntegral_intCast n
  | add x y _ _ hx hy =>
    obtain ⟨i,hi⟩ := hx
    obtain ⟨j,hj⟩ := hy
    refine ⟨i+j,?_⟩
    rw [smul_add,pow_add,mul_smul,mul_smul]
    exact (by simpa only [← mul_smul,mul_comm] using hi.smul (d^j) : IsIntegral R
      (d^i • d^j • x)).add (hj.smul (d^i))
  | mul x y _ _ hx hy =>
    obtain ⟨i,hi⟩ := hx
    obtain ⟨j,hj⟩ := hy
    refine ⟨i+j,?_⟩
    simpa only [Algebra.smul_def,pow_add,map_mul,mul_mul_mul_comm] using hi.mul hj

theorem scale {R H S : Type} [CommRing R] [Field H] [Algebra R H]
    [CommRing S] [IsDomain S] (hinj : Function.Injective (algebraMap R H))
    (φ : R →+* S) {p : ℕ} [CharP S p] {y : H} (hy : IsIntegral R y)
    {f : R} (he : algebraMap R H f = (p : H) * y) : φ f = 0 := by
  obtain ⟨q,hq,h⟩ := hy
  have hp := Polynomial.scaleRoots_aeval_eq_zero (r := (p:R))
    (show Polynomial.aeval y q = 0 from h)
  rw [map_natCast,← he,Polynomial.aeval_def,Polynomial.eval₂_at_apply] at hp
  have heval := hinj (hp.trans (map_zero _).symm)
  have hm : φ q.leadingCoeff ≠ 0 := by rw [hq.leadingCoeff,map_one]; exact one_ne_zero
  have ht := congrArg φ heval
  rw [map_zero,← Polynomial.eval_map_apply,Polynomial.map_scaleRoots _ _ _ hm,map_natCast,
    CharP.cast_eq_zero S p,Polynomial.scaleRoots_zero,(hq.map φ).leadingCoeff,one_smul,
    Polynomial.eval_pow,Polynomial.eval_X] at ht
  exact (isNilpotent_iff_eq_zero.mp ⟨_,ht⟩)

open MvPolynomial
variable {σ H : Type} [Field H] [Algebra ℚ H] {x : σ → H}
  {P : ℕ → ℕ}

theorem mod_ne {p : ℕ} {z : ℤ} (hz : z ≠ 0) (hp : z.natAbs < p) :
    algebraMap ℤ (ZMod p) z ≠ 0 := by
  change (z : ZMod p) ≠ 0
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, ← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
  exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hz) hp

theorem survive (hP : Tendsto P atTop atTop)
    (D : MvPolynomial σ ℤ) (hd : D ≠ 0) :
    ∀ᶠ n in atTop, MvPolynomial.map (algebraMap ℤ (ZMod (P n))) D ≠ 0 := by
  obtain ⟨m,hm⟩ := support_nonempty.mpr hd
  filter_upwards [hP.eventually (eventually_gt_atTop (D.coeff m).natAbs)] with n hn
  apply support_nonempty.mp
  refine ⟨m,mem_support_iff.mpr ?_⟩
  rw [coeff_map]
  exact mod_ne (mem_support_iff.mp hm) hn

theorem detect (hx : IsTranscendenceBasis ℚ x)
    (hp : ∀ n, (P n).Prime) (hP : Tendsto P atTop atTop)
    (f : ℕ → MvPolynomial σ ℤ)
    (hf : CE.Vanish P (fun n => aeval x (f n))) :
    ∀ᶠ n in atTop, MvPolynomial.map (algebraMap ℤ (ZMod (P n))) (f n) = 0 := by
  let : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  have hx' : IsTranscendenceBasis ℤ x :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℤ ℚ).mpr hx
  let R := Algebra.adjoin ℤ (Set.range x)
  let : Algebra.IsAlgebraic R H := hx'.isAlgebraic
  let e : MvPolynomial σ ℤ ≃ₐ[ℤ] R := hx'.1.aevalEquiv
  obtain ⟨A,hA,hv⟩ := hf
  obtain ⟨d,hd,hi⟩ := clears (R:=R) A hA
  have hd' : e.symm d ≠ 0 := (map_ne_zero_iff _ e.symm.injective).mpr hd
  filter_upwards [survive hP _ hd',hv] with n hn he
  let : Fact (P n).Prime := ⟨hp n⟩
  obtain ⟨y,hy,hy'⟩ := he
  obtain ⟨j,hj⟩ := hi y hy
  let φ := (MvPolynomial.map (algebraMap ℤ (ZMod (P n))) (σ := σ)).comp e.symm.toRingHom
  have heq : algebraMap (↥R) H (d ^ j * e (f n)) = (P n : H) * (d^j • y) := by
    rw [map_mul, Algebra.smul_def]
    have he' : algebraMap (↥R) H (e (f n)) = (P n : H) * y :=
      (hx'.1.aevalEquiv_apply_coe (f n)).trans hy'
    rw [he',mul_left_comm]
  have h := scale (R:=R) (H:=H) (p:=P n) Subtype.val_injective φ hj heq
  rw [map_mul,map_pow] at h
  have hz : φ (e (f n)) = 0 := (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hn)
  change MvPolynomial.map (algebraMap ℤ (ZMod (P n))) (e.symm (e (f n))) = 0 at hz
  rwa [AlgEquiv.symm_apply_apply] at hz

theorem detect_independent (hx : AlgebraicIndependent ℚ x)
    (hp : ∀ n, (P n).Prime) (hP : Tendsto P atTop atTop)
    (f : ℕ → MvPolynomial σ ℤ)
    (hf : CE.Vanish P (fun n => aeval x (f n))) :
    ∀ᶠ n in atTop, MvPolynomial.map (algebraMap ℤ (ZMod (P n))) (f n) = 0 := by
  have h : AlgebraicIndepOn ℚ id (Set.range x) :=
    (algebraicIndependent_subtype_range hx.injective).mpr hx
  obtain ⟨s,hs,hs'⟩ := exists_isTranscendenceBasis_superset h
  let e : σ → ↥s := fun i => ⟨x i,hs ⟨i,rfl⟩⟩
  have hei : Function.Injective e := fun i j h' => hx.injective (congrArg Subtype.val h')
  have h' : CE.Vanish P (fun n => aeval (Subtype.val : ↥s → H) (rename e (f n))) := by
    simp only [aeval_rename]
    exact hf
  filter_upwards [detect hs' hp hP (fun n => rename e (f n)) h'] with n hn
  apply rename_injective e hei
  rwa [map_zero, ← map_rename]

end
end EightReduce

end

-- EightRadical
section
/-! Removal of powers in bounded congruence classes by separability.
The varying p-th powers suffice, by the binomial theorem. Trace duality
reduces the assertion to polynomial numerators on a transcendence basis. -/
noncomputable section
namespace EightRadical
open Filter CE
variable {R S : Type} [CommRing R] [CommRing S] {P : ℕ → ℕ}

theorem vanish_congr {f g : ℕ → R} (h : Vanish P f) (hfg : f =ᶠ[atTop] g) :
    Vanish P g := by
  obtain ⟨A,hA,h⟩ := h
  refine ⟨A,hA,?_⟩
  filter_upwards [h,hfg] with n hn he
  rwa [← he]

theorem pth {f : ℕ → R} (ht : Tendsto P atTop atTop) (hb : Bounded f)
    (q : ℕ) (h : Vanish P (fun n => f n ^ q)) :
    Vanish P (fun n => f n ^ P n) := by
  apply vanish_congr (h.mul (hb.pow (fun n => P n - q)))
  filter_upwards [ht.eventually (eventually_ge_atTop q)] with n hn
  rw [← pow_add,Nat.add_sub_of_le hn]

theorem vanish_map {f : ℕ → R} (φ : R →+* S) (h : Vanish P f) :
    Vanish P (fun n => φ (f n)) := by
  obtain ⟨A,ha,h⟩ := h
  refine ⟨_,ha.map φ.toIntAlgHom,?_⟩
  filter_upwards [h] with n hn
  obtain ⟨y,hy,e⟩ := hn
  exact ⟨φ y, ⟨y,hy,rfl⟩, by rw [e,map_mul,map_natCast]⟩

theorem bounded_map {f : ℕ → R} (φ : R →+* S) (h : Bounded f) :
    Bounded (fun n => φ (f n)) := by
  obtain ⟨A,ha,h⟩ := h
  refine ⟨_,ha.map φ.toIntAlgHom,?_⟩
  filter_upwards [h] with n hn
  exact ⟨_,hn,rfl⟩

theorem sum_pth (hp : ∀ n, (P n).Prime) {I : Type} (s : Finset I)
    (f : I → ℕ → R) (hf : ∀ i, Bounded (f i))
    (hv : ∀ i, Vanish P (fun n => f i n ^ P n)) :
    Vanish P (fun n => (∑ i ∈ s, f i n) ^ P n) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    apply Vanish.of_eq_zero
    exact Eventually.of_forall fun n => by simp [(hp n).ne_zero]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (CE.freshman_pow_add hp (hf i) (Bounded.sum s f (fun i _ => hf i))).vanish
      ((hv i).add ih)

section Trace
variable {K H L : Type} [Field K] [Field H] [Field L] [Algebra K H] [Algebra K L]
  [FiniteDimensional K H] [Algebra.IsSeparable K H] [IsAlgClosed L]

theorem trace_pth (hp : ∀ n, (P n).Prime) {f : ℕ → H} (hf : Bounded f)
    (hv : Vanish P (fun n => f n ^ P n)) :
    Vanish P (fun n => (algebraMap K L (Algebra.trace K H (f n))) ^ P n) := by
  classical
  simp only [trace_eq_sum_embeddings L]
  apply sum_pth hp Finset.univ (fun i : H →ₐ[K] L => fun n => i (f n))
  · exact fun i => bounded_map i.toRingHom hf
  · intro i
    have h := vanish_map i.toRingHom hv
    simp only [map_pow] at h
    exact h
end Trace

section Poly
open MvPolynomial
variable {σ H : Type} [Field H] {x : σ → H}

theorem poly_dvd (p : ℕ) (F : MvPolynomial σ ℤ)
    (hF : MvPolynomial.map (algebraMap ℤ (ZMod p)) F = 0) :
    (p : MvPolynomial σ ℤ) ∣ F := by
  rw [MvPolynomial.as_sum F]
  refine Finset.dvd_sum fun m _ => ?_
  have h : (p:ℤ) ∣ F.coeff m := by
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
    change algebraMap ℤ (ZMod p) (F.coeff m) = 0
    rw [← coeff_map, hF]
    simp
  obtain ⟨c,hc⟩ := h
  refine ⟨monomial m c,?_⟩
  change monomial m (MvPolynomial.coeff m F) = _
  rw [hc,←C_mul_monomial,map_natCast]

theorem poly_vanish [Finite σ] (x : σ → H) (F : ℕ → MvPolynomial σ ℤ)
    (h : ∀ᶠ n in atTop, MvPolynomial.map (algebraMap ℤ (ZMod (P n))) (F n) = 0) :
    Vanish P (fun n => aeval x (F n)) := by
  refine ⟨Algebra.adjoin ℤ (Set.range x), Subalgebra.fg_def.mpr ⟨_,Set.finite_range x,rfl⟩,?_⟩
  filter_upwards [h] with n hn
  obtain ⟨g,hg⟩ := poly_dvd (P n) _ hn
  refine ⟨aeval x g,?_,by rw [hg,map_mul,map_natCast]⟩
  rw [← aeval_range]
  exact ⟨g,rfl⟩

end Poly

section Detect
open MvPolynomial
variable {σ H : Type} [Field H] [Algebra ℚ H] [Finite σ] {x : σ → H}
   {L : Type} [Field L] [Algebra H L] [Algebra ℚ L] [IsScalarTower ℚ H L]

theorem recover_poly (hx : AlgebraicIndependent ℚ x)
    (hp : ∀ n, (P n).Prime) (ht : Tendsto P atTop atTop)
    (F : ℕ → MvPolynomial σ ℤ)
    (hv : Vanish P (fun n => (algebraMap H L
        (aeval x (F n))) ^ P n)) :
    Vanish P (fun n => aeval x (F n)) := by
  have hi : AlgebraicIndependent ℚ (algebraMap H L ∘ x) :=
    hx.map' (f := IsScalarTower.toAlgHom ℚ H L) (IsScalarTower.toAlgHom ℚ H L).injective
  have h : Vanish P (fun n => aeval (algebraMap H L ∘ x) (F n ^ P n)) := by
    simp only [aeval_algebraMap_apply,map_pow]
    exact hv
  apply poly_vanish
  filter_upwards [EightReduce.detect_independent hi hp ht _ h] with n hn
  let : Fact (P n).Prime := ⟨hp n⟩
  rw [map_pow] at hn
  exact isNilpotent_iff_eq_zero.mp ⟨_,hn⟩

theorem recover (hx : AlgebraicIndependent ℚ x)
    (hp : ∀ n, (P n).Prime) (ht : Tendsto P atTop atTop)
    {f : ℕ → H}
    (hv : Vanish P (fun n => (algebraMap H L (f n)) ^ P n))
    {d : H} (hd : d ≠ 0)
    (hi : ∀ᶠ n in atTop, ∃ i : ℕ, d^i * f n ∈ Algebra.adjoin ℤ (Set.range x)) :
    Vanish P f := by
  classical
  have hex (n : ℕ) : ∃ (i : ℕ) (g : MvPolynomial σ ℤ),
      (∃ i : ℕ, d^i * f n ∈ Algebra.adjoin ℤ (Set.range x)) →
      aeval x g = d^i * f n := by
    by_cases h : ∃ i : ℕ, d^i * f n ∈ Algebra.adjoin ℤ (Set.range x)
    · obtain ⟨i,h⟩ := h
      rw [← aeval_range] at h
      obtain ⟨g,hg⟩ := h
      exact ⟨i,g,fun _ => hg⟩
    · exact ⟨0,0,fun he => (h he).elim⟩
  choose e g he using hex
  have h' : Vanish P (fun n => aeval x (g n)) := by
    apply recover_poly (L:=L) hx hp ht
    apply vanish_congr (hv.mul (((Bounded.const (algebraMap H L d)).pow e).pow P))
    filter_upwards [hi] with n hn
    rw [he n hn,map_mul,map_pow,mul_pow,mul_comm]
  apply vanish_congr (h'.mul ((Bounded.const d⁻¹).pow e))
  filter_upwards [hi] with n hn
  rw [he n hn,inv_pow,mul_comm _ (f n),mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hd),mul_one]

end Detect

section Descent
open MvPolynomial
variable {σ H K : Type} [Field H] [Field K] [Algebra ℚ H] [Finite σ]
  [Algebra K H] [FiniteDimensional K H] [Algebra.IsSeparable K H]
  {x : σ → H} {f : ℕ → H}

theorem trace_recover (L : Type) [Field L] [Algebra H L] [Algebra K L] [Algebra ℚ L]
    [IsScalarTower K H L] [IsScalarTower ℚ H L] [IsAlgClosed L]
    (hx : AlgebraicIndependent ℚ x)
    [Algebra (Algebra.adjoin ℤ (Set.range x)) K]
    [IsScalarTower (Algebra.adjoin ℤ (Set.range x)) K H]
    [IsFractionRing (Algebra.adjoin ℤ (Set.range x)) K]
    [Algebra.IsAlgebraic (Algebra.adjoin ℤ (Set.range x)) H]
    (hp : ∀ n, (P n).Prime) (ht : Tendsto P atTop atTop)
    (hf : Bounded f) (hv : Vanish P (fun n => f n ^ P n)) :
    Vanish P (fun n => algebraMap K H (Algebra.trace K H (f n))) := by
  let R := Algebra.adjoin ℤ (Set.range x)
  have hr : AlgebraicIndependent ℤ x :=
    hx.restrictScalars (R := ℤ) (show Function.Injective (algebraMap ℤ ℚ) from Int.cast_injective)
  let : IsIntegrallyClosed R := IsIntegrallyClosed.of_equiv hr.aevalEquiv.toRingEquiv
  have hz : Vanish P (fun n => (algebraMap H L
      (algebraMap K H (Algebra.trace K H (f n)))) ^ P n) := by
    simp only [← IsScalarTower.algebraMap_apply K H L]
    exact trace_pth hp hf hv
  obtain ⟨A,hA,hf⟩ := hf
  obtain ⟨d,hd,hi⟩ := EightReduce.clears (R:=R) A hA
  have hd' : (d : H) ≠ 0 := fun h => hd (Subtype.ext h)
  apply recover hx hp ht hz hd'
  filter_upwards [hf] with n hn
  obtain ⟨i,hi⟩ := hi (f n) hn
  have h := Algebra.isIntegral_trace (L:=K) hi
  rw [← IsScalarTower.algebraMap_smul K, map_smul, smul_eq_mul] at h
  obtain ⟨r,he⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  have h' := congrArg (algebraMap K H) he
  rw [map_mul,←IsScalarTower.algebraMap_apply R K H,
    ← IsScalarTower.algebraMap_apply R K H,map_pow] at h'
  refine ⟨i,?_⟩
  change (r : H) = (d : H) ^ i * algebraMap K H (Algebra.trace K H (f n)) at h'
  rw [← h']
  exact r.2

theorem descend (L : Type) [Field L] [Algebra H L] [Algebra K L] [Algebra ℚ L]
    [IsScalarTower K H L] [IsScalarTower ℚ H L] [IsAlgClosed L]
    (hx : AlgebraicIndependent ℚ x)
    [Algebra (Algebra.adjoin ℤ (Set.range x)) K]
    [IsScalarTower (Algebra.adjoin ℤ (Set.range x)) K H]
    [IsFractionRing (Algebra.adjoin ℤ (Set.range x)) K]
    [Algebra.IsAlgebraic (Algebra.adjoin ℤ (Set.range x)) H]
    (hp : ∀ n, (P n).Prime) (ht : Tendsto P atTop atTop)
    (hf : Bounded f) (hv : Vanish P (fun n => f n ^ P n)) :
    Vanish P f := by
  let b := Module.finBasis K H
  let c := b.traceDual
  have h (i) : Vanish P (fun n => c.repr (f n) i • c i) := by
    have hv' : Vanish P (fun n => (f n * b i) ^ P n) := by
      simp only [mul_pow]
      exact hv.mul ((Bounded.const _).pow P)
    have ht' := trace_recover (K:=K) L hx hp ht (hf.mul (.const (b i))) hv'
    simp only [c,Module.Basis.traceDual_repr_apply,Algebra.traceForm_apply,Algebra.smul_def]
    exact ht'.mul (.const (b.traceDual i))
  simpa only [Module.Basis.sum_repr] using
    Vanish.sum Finset.univ (fun i n => c.repr (f n) i • c i) (fun i _ => h i)
end Descent

end EightRadical
end

namespace CE
open Filter

theorem Vanish.of_pth {H : Type} [Field H] [Algebra ℚ H] [Algebra.EssFiniteType ℚ H]
    {P : ℕ → ℕ} (hp : ∀ n, (P n).Prime) (ht : Tendsto P atTop atTop)
    {f : ℕ → H} (hf : Bounded f) (hv : Vanish P (fun n => f n ^ P n)) :
    Vanish P f := by
  classical
  obtain ⟨s,hx⟩ := exists_finset_isTranscendenceBasis ℚ H
  let x : ↥s → H := Subtype.val
  let : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  have hz : IsTranscendenceBasis ℤ x :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℤ ℚ).mpr hx
  let R := Algebra.adjoin ℤ (Set.range x)
  let : Algebra.IsAlgebraic R H := hz.isAlgebraic
  let K := FractionRing R
  have hi : Function.Injective (algebraMap R H) := Subtype.val_injective
  let e : K →+* H := IsFractionRing.lift hi
  let : Algebra K H := e.toAlgebra
  let : IsScalarTower R K H := IsScalarTower.of_algebraMap_eq fun r =>
    (IsFractionRing.lift_algebraMap (K:=K) hi r).symm
  let : Algebra.IsAlgebraic K H :=
    Algebra.IsAlgebraic.extendScalars (IsFractionRing.injective R K)
  let : CharZero H := charZero_of_injective_algebraMap (algebraMap ℚ H).injective
  let : CharZero K := e.charZero
  let : Algebra ℚ K := (Rat.castHom K).toAlgebra
  let : IsScalarTower ℚ K H := IsScalarTower.of_algebraMap_eq' (R:=ℚ) (S:=K) (A:=H) (Subsingleton.elim _ _)
  let : Algebra.EssFiniteType K H := Algebra.EssFiniteType.of_comp ℚ K H
  let : FiniteDimensional K H := Algebra.finite_of_essFiniteType_of_isAlgebraic
  exact EightRadical.descend (K:=K) (AlgebraicClosure H) (x:=x) hx.1 hp ht hf
    hv

theorem Vanish.of_pow {H : Type} [Field H] [Algebra ℚ H] [Algebra.EssFiniteType ℚ H]
    {P : ℕ → ℕ} (hp : ∀ n, (P n).Prime) (ht : Tendsto P atTop atTop)
    {f : ℕ → H} (hf : Bounded f) (q : ℕ) (hv : Vanish P (fun n => f n ^ q)) :
    Vanish P f :=
  Vanish.of_pth hp ht hf (EightRadical.pth ht hf q hv)

end CE

end

-- CLinear
section
namespace CE
open Filter
noncomputable section
open scoped Classical
variable {K R S I : Type} [Field K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    [Fintype I] [DecidableEq I] {P : ℕ → ℕ}

theorem expand_matrix (b : Module.Basis I K R) (L : R →ₗ[K] S) (x : R) :
    L x = ∑ i, algebraMap K S (∑ j, Algebra.leftMulMatrix b x i j * b.repr 1 j) * L (b i) := by
  have h (i : I) : ∑ j, Algebra.leftMulMatrix b x i j * b.repr 1 j = b.repr x i := by
    simpa only [Matrix.mulVec,dotProduct,mul_one] using
      congrFun (Algebra.leftMulMatrix_mulVec_repr b x 1) i
  simp_rw [h,← Algebra.smul_def]
  simpa only [map_sum,map_smul] using
    congrArg L (b.sum_repr x).symm

theorem finite_image [FiniteDimensional K R] (L : R →ₗ[K] S)
    (A : Subalgebra ℤ R) (ha : A.FG) :
    ∃ D : Subalgebra ℤ S, D.FG ∧ ∀ x ∈ A, L x ∈ D := by
  obtain ⟨s,rfl⟩ := ha
  let b := Module.finBasis K R
  let I := Fin (Module.finrank K R)
  let φ := algebraMap K S
  let u := fun p : (↥s × I × I) => φ (Algebra.leftMulMatrix b p.1.val p.2.1 p.2.2)
  let t := Set.range u ∪ Set.range (fun i => φ (b.repr 1 i)) ∪ Set.range (fun i => L (b i))
  let D := Algebra.adjoin ℤ t
  have hd : D.FG := Subalgebra.fg_def.mpr ⟨_,
    ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _),rfl⟩
  refine ⟨D,hd,fun x hx => ?_⟩
  have hm : ∀ i j, φ (Algebra.leftMulMatrix b x i j) ∈ D := by
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      intro i j
      apply Algebra.subset_adjoin
      exact Or.inl (Or.inl ⟨(⟨x,hx⟩,i,j),rfl⟩)
    | algebraMap z =>
      intro i j
      rw [show algebraMap ℤ R z = (z:R) from by simp, map_intCast,Matrix.intCast_apply,map_intCast]
      exact D.intCast_mem _
    | add x y _ _ h k =>
      intro i j
      rw [map_add,Matrix.add_apply,map_add]
      exact D.add_mem (h i j) (k i j)
    | mul x y _ _ h k =>
      intro i j
      rw [map_mul,Matrix.mul_apply,map_sum]
      exact D.sum_mem fun l _ => by rw [map_mul]; exact D.mul_mem (h i l) (k l j)
  rw [expand_matrix b L x]
  refine D.sum_mem fun i _ => D.mul_mem ?_ (Algebra.subset_adjoin (Or.inr ⟨i,rfl⟩))
  rw [map_sum]
  refine D.sum_mem fun j _ => ?_
  rw [map_mul]
  exact D.mul_mem (hm i j) (Algebra.subset_adjoin (Or.inl (Or.inr ⟨j,rfl⟩)))

theorem Vanish.linear [FiniteDimensional K R] (L : R →ₗ[K] S)
    {x : ℕ → R} (h : Vanish P x) : Vanish P (fun n => L (x n)) := by
  obtain ⟨A,ha,h⟩ := h
  obtain ⟨D,hd,hl⟩ := finite_image L A ha
  refine ⟨D,hd,?_⟩
  filter_upwards [h] with n hn
  obtain ⟨y,hy,he⟩ := hn
  refine ⟨L y,hl _ hy,?_⟩
  rw [he,← nsmul_eq_mul,map_nsmul,nsmul_eq_mul]

end
end CE

end

-- CTensor
section
namespace CE
open Filter Algebra.FormallyUnramified
open scoped TensorProduct Classical
noncomputable section
variable {K H : Type} [Field K] [Field H] [Algebra K H]
  {P : ℕ → ℕ}

def contract (L : H →ₗ[K] K) : H ⊗[K] H →ₗ[K] H :=
  (TensorProduct.rid K H).toLinearMap.comp (TensorProduct.map LinearMap.id L)

theorem contract_tmul (L : H →ₗ[K] K) (a b : H) :
    contract L (a ⊗ₜ[K] b) = a * algebraMap K H (L b) := by
  simp only [contract,LinearMap.comp_apply,LinearEquiv.coe_coe,TensorProduct.map_tmul,
    LinearMap.id_apply,TensorProduct.rid_tmul,Algebra.smul_def,mul_comm]

theorem contract_left (L : H →ₗ[K] K) (x : H) (u : H ⊗[K] H) :
    contract L (x ⊗ₜ[K] 1 * u) = x * contract L u := by
  induction u using TensorProduct.inductionOn with
  | tmul a b => rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul,contract_tmul,contract_tmul,mul_assoc]
  | add u v hu hv => rw [mul_add,map_add,hu,hv,map_add,mul_add]

theorem contract_split [FiniteDimensional K H] (u : H ⊗[K] H)
    (hu : Algebra.TensorProduct.lmul' K u = 1) :
    ∃ L : H →ₗ[K] K, contract L u ≠ 0 := by
  let b := Module.finBasis K H
  have he : ∑ i, contract (b.coord i) u * b i = Algebra.TensorProduct.lmul' K u := by
    clear hu
    induction u using TensorProduct.inductionOn with
    | tmul x y =>
      simp only [contract_tmul,Algebra.TensorProduct.lmul'_apply_tmul,mul_assoc,
        ← Algebra.smul_def,Module.Basis.coord_apply,← Finset.mul_sum,b.sum_repr]
    | add u v hu hv => simp only [map_add,add_mul,Finset.sum_add_distrib,hu,hv]
  by_contra! h
  simp [h,hu] at he

omit [Algebra K H] in
theorem ring_pow_sum {R I : Type} [CommRing R] (hp : ∀ n, (P n).Prime)
    (s : Finset I) (x : I → R) :
    Cong P (fun n => (∑ j ∈ s, x j) ^ P n) (fun n => ∑ j ∈ s, x j ^ P n) := by
  induction s using Finset.induction_on with
  | empty =>
    apply Vanish.of_eq_zero
    exact Eventually.of_forall fun n => by simp [(hp n).ne_zero]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    apply (freshman_pow_add hp (Bounded.const (x a)) (Bounded.const (∑ j ∈ s, x j))).trans
    simpa only [Cong,add_sub_add_left_eq_sub] using ih

omit [Algebra K H] in
theorem Bounded.map {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) {x : ℕ → R} (hx : Bounded x) : Bounded (fun n => φ (x n)) := by
  obtain ⟨A,hA,h⟩ := hx
  exact ⟨_,hA.map φ.toIntAlgHom,h.mono fun _ h => ⟨_,h,rfl⟩⟩

/-- Frobenius expansion by the idempotent of a finite separable diagonal. -/
theorem split_frob (K H : Type) [Field K] [Field H] [Algebra K H]
    [FiniteDimensional K H] [Algebra.IsSeparable K H] (hp : ∀ n, (P n).Prime) :
    ∃ (I : Type) (_ : Fintype I) (a b : I → H) (L : H →ₗ[K] K),
      ∀ f : ℕ → H, Bounded f → Cong P f
        (fun n => ∑ i, a i ^ P n * algebraMap K H (L (b i ^ P n * f n))) := by
  let : Algebra.FormallyUnramified K H := Algebra.FormallyUnramified.of_isSeparable K H
  obtain ⟨L,hL⟩ := contract_split (elem K H) lmul_elem
  let c := contract L (elem K H)
  have hc : c ≠ 0 := hL
  obtain ⟨s,hs⟩ := TensorProduct.exists_finset (elem K H)
  let a : ↥s → H := fun i => i.val.1
  let b : ↥s → H := fun i => i.val.2
  let L' := L.comp (LinearMap.mulLeft K c⁻¹)
  refine ⟨↥s,inferInstance,a,b,L',fun f hf => ?_⟩
  have he : elem K H = ∑ i, a i ⊗ₜ[K] b i := by
    rw [hs,Finset.univ_eq_attach]
    exact (s.sum_attach (fun i => i.1 ⊗ₜ[K] i.2)).symm
  have hu : Cong P (fun _ => elem K H) (fun n => ∑ i, (a i ^ P n) ⊗ₜ[K] (b i ^ P n)) := by
    have h := ring_pow_sum hp Finset.univ (fun i => a i ⊗ₜ[K] b i)
    have h0 (n : ℕ) : (elem K H) ^ P n = elem K H := (isIdempotentElem_elem K H).pow_eq (hp n).ne_zero
    simpa only [← he,h0,Algebra.TensorProduct.tmul_pow] using h
  let x := fun n => c⁻¹ * f n
  have hx : Bounded (fun n => (1:H) ⊗ₜ[K] x n) :=
    Bounded.map (Algebra.TensorProduct.includeRight (R := K) (A := H)).toRingHom
      ((Bounded.const c⁻¹).mul hf)
  have h := Vanish.linear (contract L) (Vanish.mul hu hx)
  unfold Cong
  convert h using 1
  funext n
  rw [mul_comm, mul_sub,map_sub,one_tmul_mul_elem, contract_left,Finset.mul_sum,map_sum]
  rw [show x n * contract L (elem K H) = f n by
    change c⁻¹ * f n * c = _; rw [mul_comm c⁻¹, mul_assoc,inv_mul_cancel₀ hc,mul_one]]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul,contract_tmul]
  simp only [L',LinearMap.comp_apply,LinearMap.mulLeft_apply,x,mul_comm,mul_assoc,mul_left_comm]

end
end CE

end

-- CCost
section
namespace CE
open Filter
noncomputable section
open scoped Classical
variable {R : Type} [CommRing R] {s t : Set R}
  {m n : ℕ} {x y : R}

/-- A filtered presentation of an affine ring using integer coefficients. -/
inductive Cost (s : Set R) : ℕ → R → Prop
  | int (a : ℤ) : Cost s 0 (a:R)
  | gen {x : R} (hx : x ∈ s) : Cost s 1 x
  | plus {n : ℕ} {x y : R} (a : Cost s n x) (b : Cost s n y) : Cost s n (x+y)
  | times {m n : ℕ} {x y : R} (a : Cost s m x) (b : Cost s n y) : Cost s (m+n) (x*y)
  | raise {m n : ℕ} {x : R} (a : Cost s m x) (h : m ≤ n) : Cost s n x

namespace Cost

theorem zero (s : Set R) (n : ℕ) : Cost s n 0 := by
  simpa using (Cost.int (s := s) 0).raise (Nat.zero_le n)

theorem one (s : Set R) (n : ℕ) : Cost s n 1 := by
  simpa using (Cost.int (s := s) 1).raise (Nat.zero_le n)

theorem neg (hx : Cost s n x) : Cost s n (-x) := by
  simpa using (Cost.int (s := s) (-1)).times hx

theorem sub (hx : Cost s n x) (hy : Cost s n y) : Cost s n (x-y) := by
  simpa only [sub_eq_add_neg] using hx.plus hy.neg

theorem pow (hx : Cost s n x) (k : ℕ) : Cost s (n*k) (x^k) := by
  induction k with
  | zero => rw [pow_zero]; exact one _ _
  | succ k ih => rw [pow_succ,Nat.mul_succ]; exact ih.times hx

theorem prod {I : Type} (u : Finset I) (f : I → R)
    (h : ∀ i ∈ u, Cost s n (f i)) : Cost s (u.card*n) (∏ i ∈ u, f i) := by
  induction u using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact one _ _
  | @insert a u ha ih =>
    rw [Finset.prod_insert ha,Finset.card_insert_of_notMem ha,Nat.succ_mul,add_comm]
    exact (h a (Finset.mem_insert_self _ _)).times (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem sum {I : Type} (u : Finset I) (f : I → R)
    (h : ∀ i ∈ u, Cost s n (f i)) : Cost s n (∑ i ∈ u, f i) := by
  induction u using Finset.induction_on with
  | empty => simpa using zero s n
  | @insert a u ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).plus (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem mono (hx : Cost s n x) (h : s ⊆ t) : Cost t n x := by
  induction hx with
  | int a => exact .int a
  | gen hx => exact .gen (h hx)
  | plus _ _ h k => exact h.plus k
  | times _ _ h k => exact h.times k
  | raise _ e h => exact h.raise e

theorem into (hx : Cost s n x) : x ∈ Algebra.adjoin ℤ s := by
  induction hx with
  | int a => exact Subalgebra.intCast_mem _ _
  | gen hx => exact Algebra.subset_adjoin hx
  | plus _ _ h k => exact Subalgebra.add_mem _ h k
  | times _ _ h k => exact Subalgebra.mul_mem _ h k
  | raise _ _ h => exact h

theorem of_mem (hx : x ∈ Algebra.adjoin ℤ s) : ∃ n, Cost s n x := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact ⟨_,.gen hx⟩
  | algebraMap a => exact ⟨0,by simpa using (Cost.int (s := s) a)⟩
  | add x y _ _ h k =>
    obtain ⟨i,h⟩ := h
    obtain ⟨j,k⟩ := k
    exact ⟨max i j,(h.raise (le_max_left ..)).plus (k.raise (le_max_right ..))⟩
  | mul x y _ _ h k =>
    obtain ⟨i,h⟩ := h
    obtain ⟨j,k⟩ := k
    exact ⟨_,h.times k⟩

theorem uniform {I : Type} [Finite I] (f : I → R)
    (h : ∀ i, f i ∈ Algebra.adjoin ℤ s) : ∃ n, ∀ i, Cost s n (f i) := by
  choose n hn using fun i => of_mem (h i)
  obtain ⟨a,ha⟩ := (Set.finite_range n).bddAbove
  exact ⟨a,fun i => (hn i).raise (ha (Set.mem_range_self i))⟩

theorem polynomial {I : Type} {t : I → R} (hx : Cost (Set.range t) n x) :
    ∃ f : MvPolynomial I ℤ, f.totalDegree ≤ n ∧ MvPolynomial.aeval t f = x := by
  open MvPolynomial in
    induction hx with
    | int a => exact ⟨C a,(totalDegree_C _).le,by simp⟩
    | gen hx =>
      obtain ⟨i,rfl⟩ := hx
      exact ⟨X i,by simp,by simp⟩
    | plus _ _ h k =>
      obtain ⟨f,hf,rfl⟩ := h
      obtain ⟨g,hg,rfl⟩ := k
      exact ⟨f+g,totalDegree_add _ _ |>.trans (max_le hf hg),map_add _ _ _⟩
    | times _ _ h k =>
      obtain ⟨f,hf,rfl⟩ := h
      obtain ⟨g,hg,rfl⟩ := k
      exact ⟨f*g,totalDegree_mul _ _ |>.trans (Nat.add_le_add hf hg),map_mul _ _ _⟩
    | raise _ h k =>
      obtain ⟨f,hf,he⟩ := k
      exact ⟨f,hf.trans h,he⟩

end Cost
end
end CE

end

-- CClear
section
namespace CE
open Filter
noncomputable section
open scoped Classical
variable {K H I : Type} [Field K] [Field H] [Algebra K H] [Fintype I] [DecidableEq I]
    {u s : Set H}

/-- The coefficients of scalar multiplication are rational functions in u. -/
def Chart (K : Type) {H : Type} [Field K] [Field H] [Algebra K H] (u : Set H) : Prop :=
  ∀ a : K, ∃ d ∈ Algebra.adjoin ℤ u, d ≠ 0 ∧ d * algebraMap K H a ∈ Algebra.adjoin ℤ u

theorem Chart.common (h : Chart K u) (z : Set K) (hz : z.Finite) :
    ∃ (d : H) (N : ℕ), d ≠ 0 ∧ Cost u N d ∧
      ∀ y ∈ z, Cost u N (d * algebraMap K H y) := by
  induction z, hz using Set.Finite.induction_on with
  | empty => exact ⟨1,0,one_ne_zero,Cost.one _ _,by simp⟩
  | @insert a t _ _ ih =>
    obtain ⟨d,N,hd,hC,hy⟩ := ih
    obtain ⟨x,hx,h0,ha⟩ := h a
    obtain ⟨i,hi⟩ := Cost.of_mem hx
    obtain ⟨j,hj⟩ := Cost.of_mem ha
    refine ⟨d*x,N+max i j,mul_ne_zero hd h0,hC.times (hi.raise (le_max_left ..)),?_⟩
    intro y hmem
    rcases Set.mem_insert_iff.mp hmem with rfl|hin
    · rw [mul_assoc]
      exact hC.times (hj.raise (le_max_right ..))
    · rw [mul_right_comm]
      exact (hy y hin).times (hi.raise (le_max_left ..))

theorem multiply_cost (b : Module.Basis I K H) (d : H) (N : ℕ) (hd : Cost u N d)
    (h : ∀ y ∈ s, ∀ i j, Cost u N (d * algebraMap K H (Algebra.leftMulMatrix b y i j)))
    {n : ℕ} {x : H} (hx : Cost s n x) :
    ∀ i j, Cost u (N*n) (d^n * algebraMap K H (Algebra.leftMulMatrix b x i j)) := by
  induction hx with
  | int a =>
    intro i j
    rw [map_intCast,Matrix.intCast_apply,map_intCast,pow_zero,one_mul,mul_zero]
    exact Cost.int _
  | gen hy =>
    intro i j
    rw [pow_one,mul_one]
    exact h _ hy i j
  | plus _ _ ha hb =>
    intro i j
    rw [map_add,Matrix.add_apply,map_add,mul_add]
    exact (ha i j).plus (hb i j)
  | @times l r x y _ _ ha hb =>
    intro i j
    rw [map_mul,Matrix.mul_apply,map_sum,Finset.mul_sum,Nat.mul_add,pow_add]
    apply Cost.sum
    intro k _
    rw [map_mul,mul_mul_mul_comm]
    exact (ha i k).times (hb k j)
  | @raise m n y _ hmn ih =>
    intro i j
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hmn
    rw [pow_add,Nat.mul_add,mul_right_comm]
    exact (ih i j).times (hd.pow k)

theorem linear_cost [FiniteDimensional K H] (h : Chart K u) (hs : s.Finite)
    (L : H →ₗ[K] K) :
    ∃ (d : H) (N : ℕ), d ≠ 0 ∧ ∀ {n : ℕ} {x : H}, Cost s n x →
      Cost u (N*(n+2)) (d^(n+2) * algebraMap K H (L x)) := by
  let b := Module.finBasis K H
  let I := Fin (Module.finrank K H)
  let y := fun p : (↥s × I × I) => Algebra.leftMulMatrix b p.1.val p.2.1 p.2.2
  let T := Set.range y ∪ Set.range (fun i => b.repr 1 i) ∪ Set.range (fun i => L (b i))
  let : Finite ↥s := hs
  obtain ⟨d,N,h0,hd,ht⟩ := h.common T
    (((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _))
  have hm : ∀ x ∈ s, ∀ i j, Cost u N (d * algebraMap K H (Algebra.leftMulMatrix b x i j)) :=
    fun x hx i j => ht _ (Or.inl (Or.inl ⟨(⟨x,hx⟩,i,j),rfl⟩))
  refine ⟨d,N,h0,fun {n x} hx => ?_⟩
  rw [expand_matrix b L x,map_sum,Finset.mul_sum]
  rw [show n+2 = (n+1)+1 from rfl,pow_succ,pow_succ,Nat.mul_succ,Nat.mul_succ]
  apply Cost.sum
  intro i _
  rw [map_mul,mul_mul_mul_comm,Algebra.algebraMap_self_apply]
  refine Cost.times ?_ (ht _ (Or.inr ⟨i,rfl⟩))
  rw [map_sum,Finset.mul_sum]
  apply Cost.sum
  intro j _
  rw [map_mul,mul_mul_mul_comm]
  exact (multiply_cost b d N hd hm hx i j).times (ht _ (Or.inl (Or.inr ⟨j,rfl⟩)))

omit [Algebra K H] in
theorem chart_adjoin [Algebra ℚ H] (t : Set H) :
    Chart (↥(IntermediateField.adjoin ℚ t)) t := by
  let S := Algebra.adjoin ℤ t
  let : CharZero H := charZero_of_injective_algebraMap (algebraMap ℚ H).injective
  rintro ⟨x,hx⟩
  change ∃ d ∈ S, d ≠ 0 ∧ d * x ∈ S
  induction hx using IntermediateField.adjoin_induction ℚ with
  | mem x hx => exact ⟨1,S.one_mem,one_ne_zero,by rw [one_mul]; exact Algebra.subset_adjoin hx⟩
  | algebraMap q =>
    have h0 : (q.den:H) ≠ 0 := by exact_mod_cast q.den_ne_zero
    refine ⟨(q.den:H),S.natCast_mem _,h0,?_⟩
    have hm := congrArg (algebraMap ℚ H) (Rat.num_div_den q)
    rw [← hm,map_div₀,map_natCast,map_intCast,mul_div_cancel₀ _ h0]
    exact S.intCast_mem _
  | add x y _ _ h k =>
    obtain ⟨a,ha,ha0,h⟩ := h
    obtain ⟨b,hb,hb0,k⟩ := k
    refine ⟨a*b,S.mul_mem ha hb,mul_ne_zero ha0 hb0,?_⟩
    rw [mul_add,mul_comm a b,mul_assoc,mul_comm b a,mul_assoc a]
    exact S.add_mem (S.mul_mem hb h) (S.mul_mem ha k)
  | inv x _ h =>
    by_cases h0 : x = 0
    · exact ⟨1,S.one_mem,one_ne_zero,by simp [h0]⟩
    obtain ⟨a,ha,ha0,h⟩ := h
    exact ⟨_,h,mul_ne_zero ha0 h0,by rw [mul_inv_cancel_right₀ h0]; exact ha⟩
  | mul x y _ _ h k =>
    obtain ⟨a,ha,ha0,h⟩ := h
    obtain ⟨b,hb,hb0,k⟩ := k
    refine ⟨a*b,S.mul_mem ha hb,mul_ne_zero ha0 hb0,?_⟩
    rw [mul_mul_mul_comm]
    exact S.mul_mem h k

end
end CE

end

-- CDegree
section
namespace CE
open Filter
noncomputable section
open scoped Classical
variable {F H I J U : Type} [Field F] [Field H] [Algebra F H]
    {s : Set H} {n c : ℕ} {x : H}

theorem Cost.deriv (D : Derivation F H H) (hd : ∀ y ∈ s, Cost s c (D y))
    (hx : Cost s n x) : Cost s (n+c) (D x) := by
  induction hx with
  | int a => rw [D.map_intCast]; exact .zero _ _
  | gen hx => exact (hd _ hx).raise (Nat.le_add_left ..)
  | plus _ _ ih ik => rw [map_add]; exact ih.plus ik
  | @times l r x y hx hy ih ik =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact ((hx.times ik).raise (by omega)).plus ((hy.times ih).raise (by omega))
  | raise _ h ih => exact ih.raise (by omega)

theorem Cost.iterate (D : Derivation F H H) (hd : ∀ y ∈ s, Cost s c (D y))
    (hx : Cost s n x) (k : ℕ) : Cost s (n+c*k) (D^[k] x) := by
  induction k with
  | zero => simpa using hx
  | succ k ih => rw [Function.iterate_succ_apply',Nat.mul_succ,← add_assoc]; exact ih.deriv D hd

theorem Cost.project (D : J → Derivation F H H) (hd : ∀ j y, y ∈ s → Cost s c (D j y))
    (hx : Cost s n x) (k : ℕ) (L : List J) :
    Cost s (n+c*k*L.length) (Cartier.project k (fun j => ⇑(D j)) L x) := by
  induction L with
  | nil => simpa using hx
  | cons a L ih =>
    rw [List.length_cons,Nat.mul_succ,← add_assoc,Cartier.project_cons,Cartier.one]
    exact (ih.raise (Nat.le_add_right ..)).sub
      ((ih.iterate (D a) (hd a) (k-1)).raise (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _))

variable [CharZero H] {z : J → H}

theorem proj_cost [Fintype J] (hz : IsTranscendenceBasis F z) (g : H) (L : List J) :
    ∃ (s : Set H) (k : ℕ), s.Finite ∧ ∀ (P : ℕ → ℕ) n, 1 ≤ P n →
      Cost s (k*P n) (Cartier.proj hz L P (fun _ => g) n) := by
  obtain ⟨U,S,hs,h,hm⟩ := Cartier.model_exists hz hz _ (Subalgebra.fg_adjoin_finset (R := ℤ) {g})
  obtain ⟨s,rfl⟩ := hs
  obtain ⟨m,hg⟩ := Cost.of_mem (h (Algebra.subset_adjoin (Finset.mem_singleton_self g)))
  have hD (p : J × ↥s) : Cartier.euler hz p.1 p.2.val ∈ Algebra.adjoin ℤ (s : Set H) :=
    hm.euler_stable hz p.1 _ (Algebra.subset_adjoin p.2.property)
  obtain ⟨c,hc⟩ := Cost.uniform _ hD
  refine ⟨s,m+c*L.length,Finset.finite_toSet _,?_⟩
  intro P n hn
  apply (hg.project (Cartier.euler hz) (c := c) (fun j y hy => hc (j,⟨y,hy⟩)) (P n) L).raise
  rw [add_mul,mul_right_comm c]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hn) _

variable [Algebra ℚ H] {b : U → H}

/-- The scalar multiplier is chosen after this affine presentation. Its
degree is absorbed by passing to sufficiently large primes. -/
theorem input_cost [Fintype J] [Fintype I] (hz : IsTranscendenceBasis F z)
    (ha : IsTranscendenceBasis ℚ b) (t : I → F) (L : List J) (N : List U)
    (P : ℕ → ℕ) (hp : ∀ n, (P n).Prime) (ht : Tendsto P atTop atTop) (g : H) (q : ℕ) :
    ∃ (s : Set H) (k : ℕ), s.Finite ∧
      ∀ A ∈ Algebra.adjoin ℤ (Set.range t), ∀ i : ℕ → I → ℕ, (∀ n j, i n j < P n) →
        ∃ f : ℕ → H, (∀ᶠ n in atTop, Cost s (k*P n) (f n)) ∧
          twice hz ha L N P (shift (algebraMap F H ∘ t) i) q (algebraMap F H A * g)
            (algebraMap F H A * g) = Cartier.proj ha N P f := by
  obtain ⟨s,k,hs,hk⟩ := proj_cost hz g L
  let t' := algebraMap F H ∘ t
  let S := insert g (s ∪ Set.range t')
  have hg : Cost S 1 g := .gen (Set.mem_insert _ _)
  have hS : S.Finite := (hs.union (Set.finite_range _)).insert _
  have hut : Set.range t' ⊆ S := fun _ h => Or.inr (Or.inr h)
  refine ⟨S,Fintype.card I+((1+k)*q+(1+1)),hS,?_⟩
  intro A hA i hi
  have hA' : algebraMap F H A ∈ Algebra.adjoin ℤ S := by
    induction hA using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨j,rfl⟩ := hx
      exact Algebra.subset_adjoin (hut (Set.mem_range_self j))
    | algebraMap a => simp
    | add x y _ _ h k => rw [map_add]; exact Subalgebra.add_mem _ h k
    | mul x y _ _ h k => rw [map_mul]; exact Subalgebra.mul_mem _ h k
  obtain ⟨m,hm⟩ := Cost.of_mem hA'
  let f := fun n => shift t' i n * ((algebraMap F H A * Cartier.proj hz L P (fun _ => g) n)^q *
    (algebraMap F H A * g))
  refine ⟨f,?_,?_⟩
  · filter_upwards [ht.eventually (eventually_ge_atTop m)] with n hn
    have hT : Cost S (Fintype.card I * P n) (shift t' i n) := by
      apply Cost.prod
      intro j _
      exact ((Cost.gen (hut (Set.mem_range_self j))).pow (i n j)).raise (by simpa using (hi n j).le)
    have hg' := hg.raise (show 1 ≤ P n from (hp n).pos)
    have ha' := hm.raise hn
    have hw := (hk P n (hp n).pos).mono (t := S) (fun _ h => Or.inr (Or.inl h))
    have Hf := hT.times (((ha'.times hw).pow q).times (ha'.times hg'))
    convert Hf using 1
    ring
  · unfold twice
    rw [Cartier.mul_ground hz L P (fun _ => g) (fun _ => A)]

end
end CE

end
