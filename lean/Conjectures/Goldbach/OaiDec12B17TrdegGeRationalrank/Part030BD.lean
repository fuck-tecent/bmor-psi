import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part046Adic
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Perfectoid.BDeRham
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.SetTheory.Cardinal.Continuum
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part020Invert

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Deep.Fontaine.Plus
section

/-!
# The positive de Rham ring over Cp

`BDPlus p` is a complete DVR with residue θ to Cp.
Qpbar scalars by formal étale lifting. Galois action.
-/

section

namespace OAI.NumberTheory.Transcendence.Deep

noncomputable section

open Arith.Local

namespace Whole

variable {K L R S : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsSeparable K L]
  [CommRing R] [CommRing S] [Algebra K R] [Algebra K S] {r : R}

lemma ext_sep (h : Whole r) {i j : L →ₐ[K] R} (he : ∀ a, r ∣ i a - j a) :
    i = j := by
  let := Algebra.FormallyEtale.of_isSeparable K L
  apply Algebra.FormallyUnramified.ext_of_iInf (Ideal.span {r})
  · apply le_bot_iff.mp
    intro x hx
    exact h.sep (fun n => by
      rw [Submodule.mem_iInf] at hx
      have := hx n
      rwa [Ideal.span_singleton_pow,Ideal.mem_span_singleton] at this)
  · intro a
    exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (he a))

lemma lift_sep (h : Whole r) (f : R →ₐ[K] S) (ker : ∀ x, f x = 0 ↔ r ∣ x)
    (surj : Function.Surjective f) (g : L →ₐ[K] S) :
    ∃ i : L →ₐ[K] R, ∀ x, f (i x) = g x := by
  let := Algebra.FormallyEtale.of_isSeparable K L
  have ke : RingHom.ker f = Ideal.span {r} := by
    ext x; rw [RingHom.mem_ker,ker,Ideal.mem_span_singleton]
  have : IsAdicComplete (RingHom.ker f) R := by rw [ke,← Whole.iff]; exact h
  obtain ⟨i,hi⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete
    ((Ideal.quotientKerAlgEquivOfSurjective surj).symm.toAlgHom.comp g)
  refine ⟨i, fun x => ?_⟩
  have hi' : Ideal.Quotient.mk _ (i x) =
      (Ideal.quotientKerAlgEquivOfSurjective surj).symm (g x) :=
    DFunLike.congr_fun hi x
  rw [← Ideal.quotientKerAlgEquivOfSurjective_mk surj,hi',AlgEquiv.apply_symm_apply]

end Whole

/-- A complete DVR presented by residue and parameter. -/
structure Trait {R k : Type*} [CommRing R] [Field k] (r : R) (f : R →+* k) : Prop where
  whole : Whole r
  regular : IsRegular r
  ker : ∀ x, f x = 0 ↔ r ∣ x
  surj : Function.Surjective f

namespace Trait

variable {R k : Type*} [CommRing R] [Field k] {r : R} {f : R →+* k}

lemma isUnit (t : Trait r f) (x : R) : IsUnit x ↔ f x ≠ 0 := by
  refine ⟨fun h => (h.map f).ne_zero, fun h => ?_⟩
  obtain ⟨a,ha⟩ := t.surj (f x)⁻¹
  have hu : IsUnit (x*a) := t.whole.unit ((t.ker _).mp (by
    rw [map_sub,map_mul,map_one,ha,mul_inv_cancel₀ h,sub_self]))
  exact isUnit_of_mul_isUnit_left hu

lemma prime (t : Trait r f) : Prime r := by
  let := f.domain_nontrivial
  refine ⟨t.regular.ne_zero, fun h => (t.isUnit r).mp h ((t.ker r).mpr dvd_rfl), ?_⟩
  intro a b
  rw [← t.ker,← t.ker,← t.ker,map_mul]
  exact mul_eq_zero.mp

lemma factor (t : Trait r f) {x : R} (hx : x ≠ 0) :
    ∃ (n : ℕ) (u : Rˣ), x = r^n * (u : R) := by
  classical
  have hw : ∃ n : ℕ, ¬ r^(n+1) ∣ x := by
    by_contra! h
    exact hx (t.whole.sep fun n => (pow_dvd_pow _ (Nat.le_succ _)).trans (h n))
  have hd : r^Nat.find hw ∣ x := by
    cases he : Nat.find hw with
    | zero => simp
    | succ m => exact not_not.mp (Nat.find_min hw (show m < _ by omega))
  obtain ⟨u,hu⟩ := hd
  have hi : IsUnit u := (t.isUnit u).mpr (fun hz => Nat.find_spec hw
    (by rw [pow_succ]; exact (mul_dvd_mul_left _ ((t.ker u).mp hz)).trans (dvd_of_eq hu.symm)))
  exact ⟨_, hi.unit, hu⟩

lemma domain (t : Trait r f) : IsDomain R := by
  let := f.domain_nontrivial
  have : NoZeroDivisors R := ⟨by
    intro x y h
    refine or_iff_not_imp_left.mpr fun hx => ?_
    obtain ⟨n,u,rfl⟩ := t.factor hx
    exact ((t.regular.pow n).mul u.isUnit.isRegular).left (h.trans (mul_zero _).symm)⟩
  exact NoZeroDivisors.to_isDomain _

lemma dvr [IsDomain R] (t : Trait r f) : IsDiscreteValuationRing R := by
  apply IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
  exact ⟨r,t.prime.irreducible, fun hx => by
    obtain ⟨n,u,h⟩ := t.factor hx; exact ⟨n,u,h.symm⟩⟩

end Trait

/-! Integer rings of normed p-adic fields. -/

variable {p : ℕ} [Fact p.Prime]

namespace PA

variable (p) (K : Type*) [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]

lemma reg_int : IsRegular (p : integers K) := by
  have := Arith.Local.charZero p K
  exact IsRegular.of_ne_zero (Nat.cast_ne_zero.mpr (Fact.out (p:=p.Prime)).ne_zero)

open Filter Topology

lemma inversion_int : Inversion (p : integers K) (algebraMap (integers K) K) where
  unit := by rw [map_natCast]; exact qp_unit p K
  clear x := by
    have ht : Tendsto (fun n : ℕ => ‖(p : K)‖^n * ‖x‖) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (norm_p_lt_one p K)).mul_const ‖x‖
    obtain ⟨n,hn⟩ := (ht.eventually (ge_mem_nhds zero_lt_one)).exists
    exact ⟨n, ⟨(p : K)^n*x, mem_integers.mpr (by rw [norm_mul,norm_pow]; exact hn)⟩,
      by rw [map_natCast]; rfl⟩
  reflect h := ⟨0, by rw [Subtype.ext h]⟩

lemma whole_int [CompleteSpace K] : Whole (p : integers K) := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (norm_p_integers_lt_one p K)
  constructor
  · intro x hx
    apply norm_le_zero_iff.mp
    exact ge_of_tendsto' ht fun n => by rw [← norm_pow]; exact dvd_iff_norm_le.mp (hx n)
  · intro a ha
    have hc : CauchySeq a := by
      apply Metric.cauchySeq_iff.mpr
      intro ε hε
      obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
      refine ⟨n, fun i hi j hj => ?_⟩
      rw [dist_eq_norm]
      exact lt_of_le_of_lt (by
        rw [← norm_pow]
        exact dvd_iff_norm_le.mp (tri (chain a ha hi) (rev (chain a ha hj)))) hn
    obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hc
    exact ⟨x, fun n => dvd_iff_norm_le.mpr
      (le_of_tendsto (hx.sub_const (a n)).norm
        ((eventually_ge_atTop n).mono fun _ hm => dvd_iff_norm_le.mp (chain a ha hm)))⟩

omit [IsUltrametricDist K] in
lemma cyclo_field [IsAlgClosed K] : Nonempty (Cyclo p K) := by
  have hp := Fact.out (p:=p.Prime)
  have := Arith.Local.charZero p K
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K p
  choose g hg using fun x : K => IsAlgClosed.exists_pow_nat_eq x hp.pos
  exact ⟨⟨(fun | 0 => 1 | n+1 => g^[n] ζ), rfl,
    (by rintro (_|n); exact hζ.pow_eq_one
        change (g^[n+1] ζ)^p = _
        rw [Function.iterate_succ_apply',hg]),
    hζ.geom_sum_eq_zero hp.one_lt⟩⟩

end PA

namespace Cyclo

section

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

def integral (e : Cyclo p K) : Cyclo p (integers K) where
  z n := ⟨e.z n, mem_integers.mpr (le_of_pow_le_pow_left₀
    (pow_ne_zero n (Fact.out (p:=p.Prime)).ne_zero)
    zero_le_one (by rw [← norm_pow,e.pow_root,norm_one,one_pow]))⟩
  start := Subtype.ext e.start
  compat n := Subtype.ext (e.compat n)
  primitive := by
    apply Subtype.ext
    change algebraMap (integers K) K _ = 0
    rw [map_sum]
    simp only [map_pow]
    exact e.primitive

lemma integral_z (e : Cyclo p K) (n) : (e.integral.z n : K) = e.z n := by rfl

end

end Cyclo

instance (K : Type*) [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [IsAlgClosed K] :
    FontaineBase p (integers K) where
  regular := PA.reg_int p K
  cyclo := ⟨(PA.cyclo_field p K).some.integral⟩
  surj x := by
    have hp := Fact.out (p:=p.Prime)
    obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (x : K) hp.pos
    have ym : y ∈ integers K := mem_integers.mpr (le_of_pow_le_pow_left₀ hp.ne_zero
      zero_le_one (by rw [← norm_pow,hy,one_pow]; exact norm_coe_le_one x))
    have he : x = (⟨y,ym⟩ : integers K)^p := Subtype.ext hy.symm
    exact ⟨⟨y,ym⟩, by rw [he,sub_self]; exact dvd_zero _⟩
  closed x n hx := dvd_iff_norm_le.mpr <|
    le_of_pow_le_pow_left₀ (pow_ne_zero n (Fact.out (p:=p.Prime)).ne_zero) (norm_nonneg _)
      (by rw [← norm_pow,← norm_pow]; exact dvd_iff_norm_le.mp hx)

abbrev BDPlus (p : ℕ) [Fact p.Prime] := BPos p (integers ℂ_[p])

namespace PA

variable (p) (K : Type*) [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

def fieldUn : PadicFinish p (integers K) →+* K :=
  (algebraMap (integers K) K).comp (PadicFinish.un (whole_int p K))

lemma fieldUn_of (x : (integers K)) : fieldUn p K (PadicFinish.of p (integers K) x) = (x : K) := by
  rw [fieldUn,RingHom.comp_apply,PadicFinish.un_of]
  rfl

lemma inversion_fieldUn : Inversion (p : PadicFinish p (integers K)) (fieldUn p K) where
  unit := by rw [map_natCast]; exact qp_unit p K
  clear x := by
    obtain ⟨n,a,h⟩ := (inversion_int p K).clear x
    rw [map_natCast] at h
    exact ⟨n,PadicFinish.of p (integers K) a, by rw [fieldUn_of,map_natCast]; exact h⟩
  reflect := by
    intro a b h
    have he : PadicFinish.un (whole_int p K) a = PadicFinish.un (whole_int p K) b :=
      Subtype.ext h
    have := congrArg (PadicFinish.of p (integers K)) he
    rw [PadicFinish.of_un,PadicFinish.of_un] at this
    exact ⟨0, by rw [this]⟩

private lemma exists_fieldIso :
    ∃ e : Invert p (PadicFinish p (integers K)) ≃ₐ[ℚ_[p]] K,
      ∀ x, e (Invert.of p _ x) = fieldUn p K x := by
  let f := Invert.lift (fieldUn p K) (qp_unit p K)
  have hf x : f (Invert.of p _ x) = fieldUn p K x := Invert.lift_of _ _ _
  have hb : Function.Bijective f := (Invert.inversion p _).map_bijective
    (inversion_fieldUn p K) f (RingHom.id _) Function.bijective_id rfl hf
  have hc := Invert.qp_ext f (fun a => by
    rw [hf,fieldUn,RingHom.comp_apply,(whole_int p K).map_zp]
    exact coe_algebraMap_zp_integers p _)
  let g : Invert p (PadicFinish p (integers K)) →ₐ[ℚ_[p]] K := { f with commutes' := hc }
  exact ⟨AlgEquiv.ofBijective g hb, hf⟩

def fieldIso : Invert p (PadicFinish p (integers K)) ≃ₐ[ℚ_[p]] K :=
  (exists_fieldIso p K).choose

lemma fieldIso_of (x) : fieldIso p K (Invert.of p _ x) = fieldUn p K x :=
  (exists_fieldIso p K).choose_spec x

lemma fieldIso_of_of (x : (integers K)) :
    fieldIso p K (Invert.of p _ (PadicFinish.of p (integers K) x)) = (x : K) := by
  rw [fieldIso_of,fieldUn_of]

end PA

lemma PA.fieldIso_map {K L : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    [NormedField L] [IsUltrametricDist L] [NormedAlgebra ℚ_[p] L] [CompleteSpace L]
    (f : integers K →+* integers L) (g : K →+* L)
    (h : ∀ a : integers K, (f a : L) = g a) (x) :
    fieldIso p L (Invert.map p (PadicFinish.map p f) x) = g (fieldIso p K x) := by
  refine Invert.ext (f := (fieldIso p L).toAlgHom.toRingHom.comp (Invert.map p _))
    (g := g.comp (fieldIso p K).toAlgHom.toRingHom) ?_ x
  intro y
  change fieldIso p L (Invert.map p _ _) = g (fieldIso p K _)
  rw [← PadicFinish.of_un (whole_int p K) y,Invert.map_of,
    PadicFinish.map_of,fieldIso_of_of,fieldIso_of_of,h]

namespace BDPlus

def ξ (e : Cyclo p (integers ℂ_[p])) : BDPlus p :=
  BPos.of (Ainf.ξ e)

lemma ξ_def (e : Cyclo p (integers ℂ_[p])) : ξ e = BPos.of (Ainf.ξ e) := by rfl

private def thetaQ (p : ℕ) [Fact p.Prime] : BDPlus p →ₐ[ℚ_[p]] ℂ_[p] :=
  (PA.fieldIso p ℂ_[p]).toAlgHom.comp BPos.theta

private lemma traitQ (e : Cyclo p (integers ℂ_[p])) : Trait (ξ e) (thetaQ p).toRingHom where
  whole := BPos.ξ_whole e
  regular := BPos.ξ_regular e
  ker x := by
    change PA.fieldIso p ℂ_[p] (BPos.theta x) = 0 ↔ _
    rw [map_eq_zero_iff _ (PA.fieldIso p ℂ_[p]).injective,BPos.theta_zero e,ξ_def]
  surj y := by
    obtain ⟨a,rfl⟩ := (PA.fieldIso p ℂ_[p]).surjective y
    obtain ⟨x,rfl⟩ := BPos.theta_surj a
    exact ⟨x,rfl⟩

variable (p) in
private lemma exists_alg :
    ∃ i : Qpbar p →ₐ[ℚ_[p]] BDPlus p,
      ∀ x, thetaQ p (i x) = algebraMap (Qpbar p) ℂ_[p] x := by
  have t := traitQ (FontaineBase.root p (integers ℂ_[p]))
  exact t.whole.lift_sep (thetaQ p) t.ker t.surj
    (IsScalarTower.toAlgHom ℚ_[p] (Qpbar p) ℂ_[p])

variable (p) in
def liftAlg : Qpbar p →ₐ[ℚ_[p]] BDPlus p :=
  (exists_alg p).choose

instance : Algebra (Qpbar p) (BDPlus p) :=
  (liftAlg p).toRingHom.toAlgebra

instance : IsScalarTower ℚ_[p] (Qpbar p) (BDPlus p) :=
  IsScalarTower.of_algebraMap_eq fun x => ((liftAlg p).commutes x).symm

variable (p) in
def θ : BDPlus p →ₐ[Qpbar p] ℂ_[p] where
  __ := thetaQ p
  commutes' x := (exists_alg p).choose_spec x

lemma θ_def (x : BDPlus p) :
    θ p x = PA.fieldIso p ℂ_[p] (BPos.theta x) := by rfl

lemma θ_of (x : Ainf p (integers ℂ_[p])) :
    θ p (BPos.of x) = (Ainf.full (PA.whole_int p ℂ_[p]) x : ℂ_[p]) := by
  rw [θ_def,BPos.theta_of,← Ainf.of_full (PA.whole_int p ℂ_[p]),PA.fieldIso_of_of]

lemma trait (e : Cyclo p (integers ℂ_[p])) : Trait (ξ e) (θ p).toRingHom := by
  exact traitQ e

variable (p) in
lemma θ_surj : Function.Surjective (θ p) :=
  (trait (FontaineBase.root p (integers ℂ_[p]))).surj

lemma θ_zero (e : Cyclo p (integers ℂ_[p])) (x) : θ p x = 0 ↔ ξ e ∣ x :=
  (trait e).ker x

lemma isUnit (x : BDPlus p) : IsUnit x ↔ θ p x ≠ 0 :=
  (trait (FontaineBase.root p (integers ℂ_[p]))).isUnit x

instance : IsDomain (BDPlus p) := (trait (FontaineBase.root p (integers ℂ_[p]))).domain
instance : IsDiscreteValuationRing (BDPlus p) := (trait (FontaineBase.root p (integers ℂ_[p]))).dvr

end BDPlus

def galInt (g : GQp p) : integers ℂ_[p] →+* integers ℂ_[p] :=
  MulSemiringAction.toRingHom _ _ g

lemma galInt_def (g : GQp p) : galInt g = MulSemiringAction.toRingHom _ _ g := by rfl

lemma galInt_apply (g : GQp p) (a) : galInt g a = g • a := by rfl

lemma galInt_coe (g : GQp p) (a : integers ℂ_[p]) :
    (galInt g a : ℂ_[p]) = g • (a : ℂ_[p]) := by rfl

lemma galInt_one : galInt (1 : GQp p) = RingHom.id _ :=
  RingHom.ext (fun _ => by rw [galInt_apply,one_smul,RingHom.id_apply])

lemma galInt_mul (g h : GQp p) : galInt (g*h) = (galInt g).comp (galInt h) :=
  RingHom.ext (fun _ => by rw [RingHom.comp_apply,galInt_apply,mul_smul,galInt_apply,galInt_apply])

namespace BDPlus

def act (g : GQp p) : BDPlus p ≃ₐ[ℚ_[p]] BDPlus p where
  __ := BPos.map p (galInt g)
  invFun := BPos.map p (galInt g⁻¹)
  left_inv x := by
    change BPos.map p _ (BPos.map p _ _) = _
    rw [← BPos.map_comp,← galInt_mul,inv_mul_cancel,galInt_one,BPos.map_id]
  right_inv x := by
    change BPos.map p _ (BPos.map p _ _) = _
    rw [← BPos.map_comp,← galInt_mul,mul_inv_cancel,galInt_one,BPos.map_id]

lemma act_def (g : GQp p) (x) : act g x = BPos.map p (galInt g) x := by rfl

lemma act_mul (g h : GQp p) (x) : act (g*h) x = act g (act h x) := by
  rw [act_def,act_def,act_def,galInt_mul,BPos.map_comp]

lemma act_one (x : BDPlus p) : act (1 : GQp p) x = x := by
  rw [act_def,galInt_one,BPos.map_id]

lemma act_inv (g : GQp p) : act g⁻¹ = (act g).symm :=
  AlgEquiv.ext (fun _ => by rfl)

lemma act_ξ (g : GQp p) (e : Cyclo p (integers ℂ_[p])) :
    act g (ξ e) = ξ (e.map (galInt g)) := by
  rw [act_def,ξ_def,BPos.map_of_ξ,ξ_def]

lemma act_fil (g : GQp p) (n) (x) :
    act g x ∈ BPos.fil p (integers ℂ_[p]) n ↔ x ∈ BPos.fil p (integers ℂ_[p]) n := by
  constructor
  · intro hx
    rw [← (act g).symm_apply_apply x,← act_inv,act_def]
    exact BPos.map_fil _ hx
  · intro hx; rw [act_def]; exact BPos.map_fil _ hx

lemma θ_act (g : GQp p) (x) : θ p (act g x) = g • θ p x := by
  rw [act_def,θ_def,BPos.theta_map,θ_def]
  exact PA.fieldIso_map (galInt g) (MulSemiringAction.toRingHom _ _ g)
    (galInt_coe g) _

lemma liftAlg_apply (x : Qpbar p) : liftAlg p x = algebraMap (Qpbar p) (BDPlus p) x :=
  by rfl

lemma act_alg (g : GQp p) (x : Qpbar p) :
    act g (algebraMap (Qpbar p) _ x) = algebraMap (Qpbar p) _ (g x) := by
  have hh : (act g).toAlgHom.comp (liftAlg p) = (liftAlg p).comp g.toAlgHom := by
    apply (trait (FontaineBase.root p (integers ℂ_[p]))).whole.ext_sep
    intro a
    rw [← θ_zero]
    change θ p (act g (liftAlg p a) - liftAlg p (g a)) = _
    rw [liftAlg_apply,liftAlg_apply,map_sub,θ_act,(θ p).commutes,
      (θ p).commutes,algebraMap_gqp_apply,sub_self]
  exact DFunLike.congr_fun hh x

lemma act_smul (g : GQp p) (a : Qpbar p) (x : BDPlus p) :
    act g (a • x) = (g a) • act g x := by
  rw [Algebra.smul_def,map_mul,act_alg,Algebra.smul_def]

end BDPlus

/-! Replacing integer rings along dense extensions. -/

namespace PA

variable (p) {K L : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedField L] [IsUltrametricDist L] [NormedAlgebra ℚ_[p] L]

lemma red_dense (f : K →+* L) (hf : Isometry f) (hd : DenseRange f) :
    Function.Bijective (Red.map p (mapInt f hf)) := by
  constructor
  · intro x y e
    obtain ⟨a,rfl⟩ := Red.surj _ _ x
    obtain ⟨b,rfl⟩ := Red.surj _ _ y
    rw [Red.map_of,Red.map_of,Red.eql,dvd_iff_norm_le,← map_sub,
      ← map_natCast (mapInt f hf)] at e
    have hm := (mapInt_isometry f hf).norm_map_of_map_zero (map_zero _)
    rwa [Red.eql,dvd_iff_norm_le,← hm (a-b),← hm (p : integers K)]
  · intro y
    obtain ⟨b,rfl⟩ := Red.surj _ _ y
    have hp : 0 < ‖(p : L)‖ := norm_pos_iff.mpr (qp_unit p L).ne_zero
    obtain ⟨a,ha⟩ := hd.exists_dist_lt (b : L) hp
    rw [dist_comm,dist_eq_norm] at ha
    have hm : a ∈ integers K := by
      rw [mem_integers,← hf.norm_map_of_map_zero (map_zero _)]
      calc
        _ = ‖(f a-b)+(b:L)‖ := by rw [sub_add_cancel]
        _ ≤ _ := (IsUltrametricDist.norm_add_le_max ..).trans
          (max_le (ha.le.trans (norm_p_lt_one p L).le) (norm_coe_le_one b))
    refine ⟨Red.of p _ ⟨a,hm⟩, ?_⟩
    rw [Red.map_of,Red.eql,dvd_iff_norm_le]
    exact ha.le

lemma redQbar :
    Function.Bijective (Red.map p (algebraMap (integers (Qpbar p)) (integers ℂ_[p]))) := by
  rw [← mapInt_algebraMap]
  exact red_dense p _ _ UniformSpace.Completion.denseRange_coe

lemma qbar_bij :
    Function.Bijective (BPos.map p (algebraMap (integers (Qpbar p)) (integers ℂ_[p]))) :=
  BPos.map_bij _ (redQbar p)

end PA

/-! Size. -/

namespace PA

open Cardinal

lemma cardSeq {A : Type} (h : #A ≤ 𝔠) : #(ℕ → A) ≤ 𝔠 := by
  rw [mk_arrow,lift_id,lift_id,mk_nat]
  exact (power_le_power_right h).trans (by simp)

open Filter Topology in
lemma cardDense {A B : Type} [MetricSpace B] {f : A → B}
    (h : DenseRange f) (ha : #A ≤ 𝔠) : #B ≤ 𝔠 := by
  have H (x : B) : ∃ u : ℕ → A, Tendsto (f ∘ u) atTop (𝓝 x) := by
    obtain ⟨z,hz,ht⟩ := mem_closure_iff_seq_limit.mp (h x)
    choose u hu using hz
    exact ⟨u, by rwa [show f ∘ u = z from funext hu]⟩
  choose g hg using H
  exact (mk_le_of_injective (show Function.Injective g from fun x y e =>
    tendsto_nhds_unique (hg x) (by rw [e]; exact hg y))).trans (cardSeq ha)

lemma cardQp (p : ℕ) [Fact p.Prime] : #ℚ_[p] ≤ 𝔠 :=
  cardDense (Padic.denseRange_ratCast p)
    (mk_le_aleph0.trans aleph0_lt_continuum.le)

lemma cardQpbar (p : ℕ) [Fact p.Prime] : #(Qpbar p) ≤ 𝔠 :=
  (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] (Qpbar p)).trans
    (max_le (cardQp p) aleph0_lt_continuum.le)

lemma cardCp (p : ℕ) [Fact p.Prime] : #ℂ_[p] ≤ 𝔠 :=
  cardDense UniformSpace.Completion.denseRange_coe (cardQpbar p)

end PA

open Cardinal in
lemma Trait.card {R k : Type} [CommRing R] [Field k] {r : R} {f : R →+* k}
    (t : Trait r f) (h : #k ≤ 𝔠) : #R ≤ 𝔠 := by
  choose g hg using t.surj
  choose d hd using fun x => show ∃ y, x-g (f x) = r*y from
    (t.ker _).mp (by rw [map_sub,hg,sub_self])
  let c (x : R) (n : ℕ) := f (d^[n] x)
  refine (mk_le_of_injective (f := c) ?_).trans (PA.cardSeq h)
  intro x y e
  apply t.whole.eq
  intro n
  induction n generalizing x y with
  | zero => simp
  | succ n ih =>
    have estep : c (d x) = c (d y) := funext (fun m => congrFun e (m+1))
    have ef : f x = f y := congrFun e 0
    rw [← sub_sub_sub_cancel_right x y (g (f x)),hd,ef,hd,← mul_sub,pow_succ']
    exact mul_dvd_mul_left _ (ih estep)

open Cardinal in
lemma BDPlus.card (p : ℕ) [Fact p.Prime] : #(BDPlus p) ≤ 𝔠 :=
  (trait (FontaineBase.root p _)).card (PA.cardCp p)

end

end OAI.NumberTheory.Transcendence.Deep

end
end

-- OAI.NumberTheory.Transcendence.Deep.Fontaine.BD
section

/-!
# The de Rham field

BD is the fraction field of BDPlus; algebra tower over Qpbar.
Characterized by inverting any parameter. Filtration `BD.fil p i`
for integer i. Local Galois action. Canonical isomorphisms to
Mathlib's positive and full rings.
-/

section

namespace OAI.NumberTheory.Transcendence.Deep

noncomputable section

open Arith.Local

def BD (p : ℕ) [Fact p.Prime] := FractionRing (BDPlus p)
deriving Field

variable {p : ℕ} [Fact p.Prime]

instance : IsScalarTower ℤ_[p] (Qpbar p) (BDPlus p) :=
  IsScalarTower.to₁₃₄ _ ℚ_[p] _ _

namespace BD

instance : Algebra (BDPlus p) (BD p) :=
  inferInstanceAs (Algebra (BDPlus p) (FractionRing (BDPlus p)))

instance : Algebra (Qpbar p) (BD p) := Algebra.compHom _ (algebraMap _ (BDPlus p))
instance : Algebra ℚ_[p] (BD p) := Algebra.compHom _ (algebraMap _ (BDPlus p))
instance : Algebra ℤ_[p] (BD p) := Algebra.compHom _ (algebraMap _ (BDPlus p))

instance : IsScalarTower (Qpbar p) (BDPlus p) (BD p) :=
  IsScalarTower.of_algebraMap_eq fun _ => by rfl
instance : IsScalarTower ℚ_[p] (BDPlus p) (BD p) :=
  IsScalarTower.of_algebraMap_eq fun _ => by rfl
instance : IsScalarTower ℤ_[p] (BDPlus p) (BD p) :=
  IsScalarTower.of_algebraMap_eq fun _ => by rfl

instance : IsScalarTower ℚ_[p] (Qpbar p) (BD p) :=
  IsScalarTower.to₁₂₄ _ _ (BDPlus p) _
instance : IsScalarTower ℤ_[p] ℚ_[p] (BD p) :=
  IsScalarTower.to₁₂₄ _ _ (BDPlus p) _
instance : IsScalarTower ℤ_[p] (Qpbar p) (BD p) :=
  IsScalarTower.to₁₃₄ _ ℚ_[p] _ _

instance : CharZero (BD p) :=
  (RingHom.charZero_iff (algebraMap ℚ_[p] (BD p)).injective).mp inferInstance

instance : IsFractionRing (BDPlus p) (BD p) := by
  change IsFractionRing (BDPlus p) (FractionRing (BDPlus p))
  infer_instance

def inc (p : ℕ) [Fact p.Prime] : BDPlus p →ₐ[Qpbar p] BD p :=
  IsScalarTower.toAlgHom _ _ _

lemma inc_apply (x : BDPlus p) : inc p x = algebraMap _ _ x := by rfl

lemma inj (p : ℕ) [Fact p.Prime] : Function.Injective (inc p) := by
  simp only [Function.Injective,inc_apply]
  exact IsFractionRing.injective _ _

lemma inc_ne {x : BDPlus p} (hx : x ≠ 0) : inc p x ≠ 0 :=
  (map_ne_zero_iff _ (inj p)).mpr hx

/-- A parameter of the DVR. -/
abbrev Parameter (r : BDPlus p) := Trait r (BDPlus.θ p).toRingHom

variable {r s : BDPlus p}

lemma parameter_ne (hr : Parameter r) : inc p r ≠ 0 :=
  inc_ne hr.regular.ne_zero

lemma inversion (hr : Parameter r) : Inversion r (inc p).toRingHom where
  unit := isUnit_iff_ne_zero.mpr (parameter_ne hr)
  clear x := by
    obtain ⟨a,b,b0,h⟩ := IsFractionRing.div_surjective (BDPlus p) x
    have bn := nonZeroDivisors.ne_zero b0
    have hx : x * inc p b = inc p a :=
      (div_eq_iff (inc_ne bn)).mp h |>.symm
    obtain ⟨n,u,rfl⟩ := hr.factor bn
    refine ⟨n, a * (↑u⁻¹), ?_⟩
    change (inc p r)^n * x = inc p _
    rw [mul_comm,map_mul (inc p) a,← hx,mul_assoc,← map_mul,
      mul_assoc,Units.mul_inv,mul_one,map_pow]
  reflect h := ⟨0, by rw [inj p h]⟩

def std (p : ℕ) [Fact p.Prime] : BDPlus p :=
  BDPlus.ξ (FontaineBase.root p _)

lemma std_param (p : ℕ) [Fact p.Prime] : Parameter (std p) := by
  unfold std; exact BDPlus.trait _

lemma param_dvd (hr : Parameter r) (hs : Parameter s) : r ∣ s :=
  (hr.ker s).mp ((hs.ker s).mpr dvd_rfl)

lemma parameter_of_dvd (hr : Parameter r) (h₁ : r ∣ s) (h₂ : s ∣ r) : Parameter s where
  whole := hr.whole.associate h₁ h₂
  regular := IsRegular.of_ne_zero (ne_zero_of_dvd_ne_zero hr.regular.ne_zero h₂)
  ker x := (hr.ker x).trans ⟨fun h => h₂.trans h, fun h => h₁.trans h⟩
  surj := hr.surj

lemma ext {S : Type*} [CommRing S] {i j : BD p →+* S}
    (h : ∀ a, i (inc p a) = j (inc p a)) (x) : i x = j x :=
  (inversion (std_param p)).ext h x

lemma factor (hr : Parameter r) {x : BD p} (h : x ≠ 0) :
    ∃ (i : ℤ) (u : (BDPlus p)ˣ), x = inc p r ^ i * inc p u := by
  have rn := parameter_ne hr
  obtain ⟨m,a,e⟩ := (inversion hr).clear x
  change inc p r ^ m * x = inc p a at e
  have an : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at e
    exact mul_ne_zero (pow_ne_zero m rn) h e
  obtain ⟨n,u,rfl⟩ := hr.factor an
  refine ⟨(n:ℤ)-m,u,mul_left_cancel₀ (pow_ne_zero m rn) ?_⟩
  rw [e,map_mul,map_pow,← mul_assoc,← zpow_natCast _ m,
    ← zpow_add₀ rn,add_sub_cancel,zpow_natCast]

private lemma span_mem (y x : BD p) :
    x ∈ Submodule.span (BDPlus p) {y} ↔ ∃ a, x = y * inc p a := by
  rw [Submodule.mem_span_singleton]
  exact exists_congr fun a => by rw [Algebra.smul_def,inc_apply,mul_comm]; exact eq_comm

private lemma span_le (hr : Parameter r) (hs : Parameter s) (i : ℤ) :
    Submodule.span (BDPlus p) {inc p s ^ i} ≤ Submodule.span (BDPlus p) {inc p r ^ i} := by
  rw [Submodule.span_singleton_le_iff_mem,span_mem]
  cases i with
  | ofNat n =>
    obtain ⟨u,e⟩ := pow_dvd_pow_of_dvd (param_dvd hr hs) n
    exact ⟨u, by rw [Int.ofNat_eq_natCast,zpow_natCast,zpow_natCast,← map_pow,e,map_mul,map_pow]⟩
  | negSucc n =>
    obtain ⟨u,e⟩ := pow_dvd_pow_of_dvd (param_dvd hs hr) (n+1)
    have rn := pow_ne_zero (n+1) (parameter_ne hr)
    have sn := pow_ne_zero (n+1) (parameter_ne hs)
    refine ⟨u, ?_⟩
    rw [zpow_negSucc,zpow_negSucc,eq_inv_mul_iff_mul_eq₀ rn,
      mul_inv_eq_iff_eq_mul₀ sn,← map_pow,e,map_mul,map_pow,mul_comm]

def fil (p : ℕ) [Fact p.Prime] (i : ℤ) : Submodule (BDPlus p) (BD p) :=
  Submodule.span _ {inc p (std p) ^ i}

lemma fil_eq (hr : Parameter r) (i : ℤ) : fil p i = Submodule.span _ {inc p r ^ i} :=
  le_antisymm (span_le hr (std_param p) _) (span_le (std_param p) hr _)

lemma mem_fil (hr : Parameter r) (i : ℤ) (x) :
    x ∈ fil p i ↔ ∃ a, x = inc p r ^ i * inc p a :=
  by rw [fil_eq hr,span_mem]

lemma fil_zero (x : BD p) : x ∈ fil p 0 ↔ ∃ a, inc p a = x := by
  rw [mem_fil (std_param p)]
  exact exists_congr fun _ => by rw [zpow_zero,one_mul,eq_comm]

lemma inc_fil_zero (a : BDPlus p) : inc p a ∈ fil p 0 :=
  (fil_zero _).mpr ⟨_, rfl⟩

lemma mul_fil {i j : ℤ} {x y : BD p} (hx : x ∈ fil p i) (hy : y ∈ fil p j) :
    x*y ∈ fil p (i+j) := by
  rw [mem_fil (std_param p)] at hx hy ⊢
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a*b, by rw [zpow_add₀ (parameter_ne (std_param p)),map_mul,mul_mul_mul_comm]⟩

lemma zpow_fil (hr : Parameter r) (i : ℤ) : inc p r ^ i ∈ fil p i :=
  (mem_fil hr _ _).mpr ⟨1, by rw [map_one,mul_one]⟩

lemma shift_fil (hr : Parameter r) (i j : ℤ) (x) :
    inc p r ^ i * x ∈ fil p (i+j) ↔ x ∈ fil p j := by
  refine ⟨fun h => ?_, mul_fil (zpow_fil hr i)⟩
  have := mul_fil (zpow_fil hr (-i)) h
  rwa [← mul_assoc,← zpow_add₀ (parameter_ne hr),neg_add_cancel,zpow_zero,
    one_mul,neg_add_cancel_left] at this

lemma inc_fil (hr : Parameter r) (n : ℕ) (a) :
    inc p a ∈ fil p (n : ℤ) ↔ r ^ n ∣ a := by
  rw [mem_fil hr,zpow_natCast,← map_pow,dvd_def]
  exact exists_congr fun _ => by rw [← map_mul,(inj p).eq_iff]

lemma inc_fil_nat (n : ℕ) (a : BDPlus p) :
    inc p a ∈ fil p (n : ℤ) ↔ a ∈ BPos.fil p _ n := by
  let e := FontaineBase.root p (integers ℂ_[p])
  rw [inc_fil (BDPlus.trait e),BPos.mem_fil e,BDPlus.ξ_def]

lemma inc_fil_one (a : BDPlus p) : inc p a ∈ fil p 1 ↔ BDPlus.θ p a = 0 := by
  rw [← Int.natCast_one,inc_fil (std_param p),pow_one]
  exact ((std_param p).ker a).symm

lemma fil_anti (p : ℕ) [Fact p.Prime] : Antitone (fil p) := by
  intro i j hij x hx
  let n := (j-i).toNat
  have he : j = i+(n : ℤ) := by dsimp [n]; omega
  rw [mem_fil (std_param p)] at hx ⊢
  obtain ⟨a,rfl⟩ := hx
  refine ⟨std p ^ n * a, ?_⟩
  nth_rw 1 [he]
  rw [zpow_add₀ (parameter_ne (std_param p)),zpow_natCast,map_mul,map_pow,mul_assoc]

lemma factor_fil (hr : Parameter r) (u : BDPlus p) (hu : IsUnit u) (i j : ℤ) :
    inc p r ^ i * inc p u ∈ fil p j ↔ j ≤ i := by
  constructor
  · intro h
    by_contra! hj
    have hw := fil_anti p (show i+1 ≤ j by omega) h
    rw [shift_fil hr,inc_fil_one] at hw
    exact (BDPlus.isUnit u).mp hu hw
  · intro h
    exact fil_anti p h ((mem_fil hr _ _).mpr ⟨_,rfl⟩)

lemma alg_fil (a : Qpbar p) (i : ℤ) :
    algebraMap (Qpbar p) (BD p) a ∈ fil p i ↔ i ≤ 0 ∨ a = 0 := by
  by_cases ha : a = 0
  · simp [ha]
  rw [← (inc p).commutes,or_iff_left ha]
  have h := factor_fil (std_param p) _ ((isUnit_iff_ne_zero.mpr ha).map (algebraMap _ _)) 0 i
  rwa [zpow_zero,one_mul] at h

lemma smul_fil (a : Qpbar p) {i x} (h : x ∈ fil p i) :
    a • x ∈ fil p i :=
  ((fil p i).restrictScalars (Qpbar p)).smul_mem a h

lemma sep {x : BD p} (h : ∀ i, x ∈ fil p i) : x = 0 := by
  by_contra hn
  obtain ⟨i,u,rfl⟩ := factor (std_param p) hn
  have := (factor_fil (std_param p) _ u.isUnit i (i+1)).mp (h _)
  omega

lemma exhaustive (x : BD p) : ∃ i, x ∈ fil p i := by
  by_cases h : x = 0
  · exact ⟨0,h ▸ (fil p 0).zero_mem⟩
  obtain ⟨i,u,e⟩ := factor (std_param p) h
  exact ⟨i,(mem_fil (std_param p) i x).mpr ⟨_,e⟩⟩

/-! Galois action. -/

private lemma exists_act (g : GQp p) :
    ∃ σ : BD p ≃ₐ[ℚ_[p]] BD p, ∀ a, σ (inc p a) = inc p (BDPlus.act g a) := by
  let e := FontaineBase.root p (integers ℂ_[p])
  let d := e.map (galInt g)
  let s := (BDPlus.act g).toAlgHom.toRingHom
  have hs : s (BDPlus.ξ e) = BDPlus.ξ d := BDPlus.act_ξ g e
  have i := inversion (BDPlus.trait e)
  have j := inversion (BDPlus.trait d)
  let f := (inc p).toRingHom.comp s
  have u : IsUnit (f (BDPlus.ξ e)) := by
    rw [show f _ = (inc p).toRingHom (s (BDPlus.ξ e)) from rfl, hs]
    exact j.unit
  let a := i.lift f u
  have h (x) : a (inc p x) = inc p (s x) := i.lift_of _ _ _
  have hb := i.map_bijective j a s (BDPlus.act g).bijective hs h
  have hc (x : ℚ_[p]) : a (algebraMap _ _ x) = algebraMap _ _ x := by
    rw [IsScalarTower.algebraMap_apply _ (BDPlus p), ← inc_apply,h]
    rw [show s _ = algebraMap ℚ_[p] _ x from (BDPlus.act g).commutes x]
  let a' : BD p →ₐ[ℚ_[p]] BD p := { a with commutes' := hc }
  exact ⟨AlgEquiv.ofBijective a' hb,h⟩

def act (g : GQp p) : BD p ≃ₐ[ℚ_[p]] BD p := (exists_act g).choose

lemma act_inc (g : GQp p) (a) : act g (inc p a) = inc p (BDPlus.act g a) :=
  (exists_act g).choose_spec a

lemma act_mul (g h : GQp p) (x) : act (g*h) x = act g (act h x) := by
  refine ext (i := (act (g*h)).toAlgHom.toRingHom)
    (j := ((act h).trans (act g)).toAlgHom.toRingHom) ?_ x
  intro a
  change act (g*h) _ = act g (act h _)
  rw [act_inc,BDPlus.act_mul,act_inc,act_inc]

lemma act_one (x : BD p) : act (1 : GQp p) x = x := by
  refine ext (i := (act (1 : GQp p)).toAlgHom.toRingHom) (j := RingHom.id _) ?_ x
  intro a
  change act (1 : GQp p) _ = inc p a
  rw [act_inc,BDPlus.act_one]

lemma act_inv (g : GQp p) : act g⁻¹ = (act g).symm := by
  apply AlgEquiv.ext
  intro x
  apply (act g).injective
  rw [← act_mul,mul_inv_cancel,act_one,AlgEquiv.apply_symm_apply]

lemma act_alg (g : GQp p) (a : Qpbar p) :
    act g (algebraMap (Qpbar p) _ a) = algebraMap (Qpbar p) _ (g a) := by
  rw [← (inc p).commutes,act_inc,BDPlus.act_alg,(inc p).commutes]

lemma act_smul (g : GQp p) (a : Qpbar p) (x : BD p) :
    act g (a • x) = (g a) • act g x := by
  rw [Algebra.smul_def,map_mul,act_alg,Algebra.smul_def]

private lemma act_mem (g : GQp p) {i x} (h : x ∈ fil p i) : act g x ∈ fil p i := by
  let e := FontaineBase.root p (integers ℂ_[p])
  rw [mem_fil (BDPlus.trait e)] at h
  obtain ⟨a,rfl⟩ := h
  rw [map_mul,map_zpow₀,act_inc,act_inc,BDPlus.act_ξ,
    mem_fil (BDPlus.trait (e.map (galInt g)))]
  exact ⟨_,rfl⟩

lemma act_fil (g : GQp p) (i x) : act g x ∈ fil p i ↔ x ∈ fil p i := by
  refine ⟨fun h => ?_, act_mem g⟩
  have := act_mem g⁻¹ h
  rwa [← act_mul,inv_mul_cancel,act_one] at this

open Cardinal in
lemma card (p : ℕ) [Fact p.Prime] : #(BD p) ≤ 𝔠 := by
  have h : Function.Surjective (fun a : BDPlus p × BDPlus p => inc p a.1 / inc p a.2) := by
    intro x
    obtain ⟨a,b,_,e⟩ := IsFractionRing.div_surjective (BDPlus p) x
    exact ⟨(a,b),e⟩
  refine (mk_le_of_surjective h).trans ?_
  rw [mk_prod,lift_id]
  exact (mul_le_mul' (BDPlus.card p) (BDPlus.card p)).trans (by simp)

end BD

/-! Identification with Mathlib. We characterize the isomorphisms
on the maps from Ainf (via its canonical Witt identification). -/

namespace Inversion

variable {R S T U : Type*} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

lemma exists_iso {r : R} {f : R →+* S} {t : T} {j : T →+* U}
    (h : Inversion r f) (hj : Inversion t j) (e : R ≃+* T) (hr : e r = t) :
    ∃ i : S ≃+* U, ∀ a, i (f a) = j (e a) := by
  have hu : IsUnit ((j.comp e.toRingHom) r) := by
    change IsUnit (j (e r))
    rw [hr]
    exact hj.unit
  let i := h.lift _ hu
  have hi a : i (f a) = j (e a) := h.lift_of _ hu a
  exact ⟨RingEquiv.ofBijective i (h.map_bijective hj i e.toRingHom e.bijective hr hi), hi⟩

lemma kernel {r : R} {f : R →+* S} (h : Inversion r f) (j : S →+* T)
    (a : R) (k : ∀ x, j (f x) = 0 ↔ a ∣ x) :
    RingHom.ker j = Ideal.span {f a} := by
  ext y
  rw [RingHom.mem_ker,Ideal.mem_span_singleton]
  constructor
  · intro hy
    obtain ⟨n,x,e⟩ := h.clear y
    have hd := map_dvd f ((k x).mp (by rw [← e,map_mul,hy,mul_zero]))
    rw [← e] at hd
    exact (h.unit.pow n).dvd_mul_left.mp hd
  · rintro ⟨z,rfl⟩
    rw [map_mul,(k a).mpr dvd_rfl,zero_mul]

lemma closure (s : Set R) {r : R} (hr : r ∈ s) (hd : ∀ a ∈ s, a ∣ r) :
    Inversion r (algebraMap R (Localization (Submonoid.closure s))) := by
  let M := Submonoid.closure s
  have hp {a : R} (ha : a ∈ M) : ∃ n : ℕ, a ∣ r ^ n := by
    refine Submonoid.closure_induction (motive := fun x _ => ∃ n : ℕ, x ∣ r ^ n)
      (fun x hx => ⟨1,by rw [pow_one]; exact hd x hx⟩) ⟨0,one_dvd _⟩ ?_ ha
    rintro x y _ _ ⟨n,h⟩ ⟨m,k⟩
    exact ⟨n+m, by rw [pow_add]; exact mul_dvd_mul h k⟩
  constructor
  · exact IsLocalization.map_units (Localization M) (⟨r,Submonoid.subset_closure hr⟩ : M)
  · intro x
    obtain ⟨⟨a,b⟩,e⟩ := IsLocalization.surj M x
    obtain ⟨n,c,hc⟩ := hp b.prop
    exact ⟨n,a*c,by
      rw [← map_pow,hc,mul_comm _ x,map_mul,map_mul,← mul_assoc]
      exact congrArg (· * _) e⟩
  · intro a b e
    obtain ⟨d,h⟩ := IsLocalization.exists_of_eq (M := M) e
    obtain ⟨n,c,hc⟩ := hp d.prop
    exact ⟨n,by rw [hc,mul_comm _ c,mul_assoc,mul_assoc,h]⟩

end Inversion

namespace BDModel

variable {R : Type*} [CommRing R] [Fact ¬ IsUnit (p : R)]
    [IsAdicComplete (Ideal.span {(p : R)}) R]

def plusRaw : (Localization.Away (p : (WittVector p (PreTilt R p)))) →+* (BDeRhamPlus R p) :=
  algebraMap _ (AdicCompletion (RingHom.ker (fontaineThetaInvertP R p)) (Localization.Away (p : (WittVector p (PreTilt R p)))))

/-- Mathlib positive ring's map from our Ainf. -/
def plusOf : Ainf p R →+* (BDeRhamPlus R p) :=
  plusRaw.comp ((algebraMap (WittVector p (PreTilt R p)) (Localization.Away (p : (WittVector p (PreTilt R p))))).comp Ainf.mathlib.toRingHom)

private lemma theta_raw (x : (WittVector p (PreTilt R p))) :
    fontaineThetaInvertP R p (algebraMap (WittVector p (PreTilt R p)) (Localization.Away (p : (WittVector p (PreTilt R p)))) x) =
      algebraMap R (Localization.Away (p : R)) (WittVector.fontaineTheta R p x) := by
  unfold fontaineThetaInvertP Localization.awayLift
  rw [IsLocalization.Away.lift_eq,RingHom.comp_apply]

variable [hb : FontaineBase p R]

private lemma theta_ker (e : Cyclo p R) :
    (RingHom.ker (fontaineThetaInvertP R p)) = Ideal.span {algebraMap (WittVector p (PreTilt R p)) (Localization.Away (p : (WittVector p (PreTilt R p)))) (Ainf.mathlib (Ainf.ξ e))} := by
  apply (Inversion.mathlib _).kernel
  intro y
  rw [theta_raw,map_eq_zero_iff _ ((Inversion.mathlib _).inj hb.regular)]
  obtain ⟨x,rfl⟩ := Ainf.mathlib.surjective y
  have hw := (Whole.iff (p : R)).mpr inferInstance
  rw [← Ainf.full_mathlib hw,Ainf.full_zero _ e]
  refine ⟨map_dvd _, fun h => ?_⟩
  simpa only [RingEquiv.symm_apply_apply] using map_dvd Ainf.mathlib.symm h

lemma exists_plusIso :
    ∃ i : BPos p R ≃+* (BDeRhamPlus R p), ∀ x, i (BPos.of x) = plusOf x := by
  let e := FontaineBase.root p R
  obtain ⟨j,hj⟩ := (Invert.inversion p (Ainf p R)).exists_iso (Inversion.mathlib (p : (WittVector p (PreTilt R p))))
    Ainf.mathlib (map_natCast _ _)
  have had : AdicOf (j (Invert.of p _ (Ainf.ξ e))) plusRaw := by
    rw [hj]
    exact adicOf_mathlib _ (theta_ker e)
  obtain ⟨i,hi⟩ := (BPos.adic e).exists_iso plusRaw j had
  refine ⟨i, fun x => ?_⟩
  rw [← BPos.inc_of,hi,hj]
  rfl

def plusIso : BPos p R ≃+* (BDeRhamPlus R p) :=
  exists_plusIso.choose

lemma plusIso_of (x : Ainf p R) :
    plusIso (BPos.of x) = plusOf x :=
  exists_plusIso.choose_spec x

def generators : Set (BDeRhamPlus R p) :=
  plusRaw '' {a | (RingHom.ker (fontaineThetaInvertP R p)) = Ideal.span {a}}

scoped instance : CommRing (BDeRham R p) :=
  inferInstanceAs (CommRing (Localization (Submonoid.closure (generators : Set (BDeRhamPlus R p)))))

def inc : (BDeRhamPlus R p) →+* BDeRham R p :=
  algebraMap (BDeRhamPlus R p) (Localization (Submonoid.closure (generators : Set (BDeRhamPlus R p))))

lemma inversion (e : Cyclo p R) : Inversion (plusOf (Ainf.ξ e)) inc := by
  let x := algebraMap (WittVector p (PreTilt R p)) (Localization.Away (p : (WittVector p (PreTilt R p)))) (Ainf.mathlib (Ainf.ξ e))
  change Inversion (plusRaw x) (algebraMap (BDeRhamPlus R p) (Localization (Submonoid.closure (generators : Set (BDeRhamPlus R p)))))
  apply Inversion.closure generators
  · exact ⟨x,theta_ker e,rfl⟩
  · rintro _ ⟨a,ha,rfl⟩
    change (RingHom.ker (fontaineThetaInvertP R p)) = Ideal.span {a} at ha
    apply map_dvd
    rw [← Ideal.mem_span_singleton,← ha,theta_ker e]
    exact Ideal.mem_span_singleton.mpr dvd_rfl

lemma plus_unique (i : BPos p R →+* (BDeRhamPlus R p)) (h : ∀ x, i (BPos.of x) = plusOf x) (y) :
    plusIso y = i y := by
  let e := FontaineBase.root p R
  refine BPos.ext e (i := plusIso.toRingHom) ?_ (fun _ => (plusIso_of _).trans (h _).symm) y
  change Whole (plusIso _)
  rw [plusIso_of]
  exact (adicOf_mathlib _ (theta_ker e)).whole

end BDModel

namespace BDModel

scoped instance : Fact ¬ IsUnit (p : (integers ℂ_[p])) :=
  ⟨fun h => (norm_p_integers_lt_one p _).ne (isUnit_iff_norm.mp h)⟩

scoped instance : IsAdicComplete (Ideal.span {(p : (integers ℂ_[p]))}) (integers ℂ_[p]) :=
  (Whole.iff _).mp (PA.whole_int p _)

lemma exists_iso :
    ∃ i : BD p ≃+* BDeRham (integers ℂ_[p]) p, ∀ x, i (BD.inc p x) = inc (plusIso x) := by
  let e := FontaineBase.root p (integers ℂ_[p])
  exact (BD.inversion (BDPlus.trait e)).exists_iso (inversion e)
    plusIso (by rw [BDPlus.ξ_def,plusIso_of])

def iso : BD p ≃+* BDeRham (integers ℂ_[p]) p :=
  exists_iso.choose

lemma iso_inc (x : BDPlus p) : iso (BD.inc p x) = inc (plusIso x) :=
  exists_iso.choose_spec x

lemma unique (i : BD p →+* BDeRham (integers ℂ_[p]) p) (h : ∀ x, i (BD.inc p x) = inc (plusIso x)) (y) :
    iso y = i y :=
  BD.ext (i := iso.toRingHom) (fun _ => (iso_inc _).trans (h _).symm) y

end BDModel

end

end OAI.NumberTheory.Transcendence.Deep

end
end
