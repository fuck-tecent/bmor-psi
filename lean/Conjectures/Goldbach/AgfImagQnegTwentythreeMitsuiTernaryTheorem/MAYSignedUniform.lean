import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.MAYPrincipalAngular
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMLatticeDefs
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMGeometry
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.MAYRayGeneratorUniform

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on sudaoer, goldbach-proofs, Maynard2020IncompleteNormFormsAsymptotic4k,
-- revision f4ef75465d2f098184841c6659f81293635ed421.

namespace MaynardFiniteRay

open NumberField CMGold MaynardMixedKernel MaynardMixedShape MaynardPeriodic MaynardScaleContinuation
open Filter Topology
open scoped Classical nonZeroDivisors ContDiff

noncomputable section

variable {K : Type} [Field K] [NumberField K] {ψ : Arch K → ℂ} {L : ℝ}

def ModeSmooth (ψ : Arch K → ℂ) : Prop :=
  ∀ {x : Arch K}, (∀ v, x v ≠ 0) → ContDiffAt ℝ ∞ ψ x

def angularShape (ψ : Arch K → ℂ) (s : ℂ) (x : Arch K) : ℂ := ψ x * shapeKernel s x

theorem angularShape_smooth (hs : ModeSmooth ψ) :
    ContDiff ℝ ∞ (Function.uncurry (angularShape ψ)) := by
  apply contDiff_iff_contDiffAt.mpr
  rintro ⟨s,x⟩
  by_cases hx : x = 0
  · subst x
    have hc : ContinuousAt (fun p : ℂ × Arch K => shapeEnergy p.2) (s,0) :=
      ((contDiff_shapeEnergy K).continuous.comp continuous_snd).continuousAt
    have hlt : shapeEnergy (0 : Arch K) < 1/2 := by rw [shapeEnergy_zero]; norm_num
    refine (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [hc.eventually (gt_mem_nhds hlt)] with p hp
    have hzero : Real.smoothTransition (2*shapeEnergy p.2-1) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith only [hp])
    rw [Function.uncurry_apply_pair,angularShape,shapeKernel,hzero,zero_mul,
      Complex.ofReal_zero,zero_mul,mul_zero]
  by_cases h : ∀ v, x v ≠ 0
  · exact ((hs h).comp (f:=fun p : ℂ × Arch K => p.2) (s,x) contDiffAt_snd).mul
      (contDiff_uncurry_shapeKernel K).contDiffAt
  push Not at h
  obtain ⟨_,hv⟩ := h
  have heq : (fun p : ℂ × Arch K => shape p.2) =ᶠ[𝓝 (s,x)] fun _ => 0 :=
    (shape_eventually_zero hx hv).comp_tendsto continuous_snd.continuousAt
  refine (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq ?_
  filter_upwards [heq] with p hp
  rw [Function.uncurry_apply_pair,angularShape,shapeKernel,hp,mul_zero,
    Complex.ofReal_zero,zero_mul,mul_zero]

theorem angularShape_scale (hψ : GoodMode ψ L) (s : ℂ) (r : ℝ) (hr : 1 ≤ r)
    (x : Arch K) (hx : 1 < ‖x‖) :
    angularShape ψ s (r • x) = (((r ^ deg K : ℝ) : ℂ) ^ (-s)) * angularShape ψ s x := by
  rw [angularShape,angularShape,shapeKernel_scale s r hr x hx]
  by_cases h : ∀ v, x v ≠ 0
  · rw [hψ.scale x h r (zero_lt_one.trans_le hr),mul_left_comm]
  push Not at h
  obtain ⟨v,hv⟩ := h
  rw [shapeKernel,shape_of_zero hv,mul_zero,Complex.ofReal_zero,zero_mul,mul_zero,mul_zero,mul_zero,mul_zero]

def angularKernel (hψ : GoodMode ψ L) (hs : ModeSmooth ψ) : Kernel K where
  g := angularShape ψ
  hol x := (differentiable_const _).mul (differentiable_shapeKernel x)
  smooth s := (angularShape_smooth hs).comp (f := fun x : Arch K => (s,x))
    (contDiff_const.prodMk contDiff_id)
  bound := compact_deriv_bound (deg_pos K)
    (homogeneous_deriv_bound (angularShape_smooth hs) (deg K) (deg K) (angularShape_scale hψ))
  summable s hre := by
    apply Summable.of_norm_bounded (summable_shapeKernel K s hre).norm
    intro x
    rw [angularShape,norm_mul]
    by_cases hx : x = 0
    · rw [hx,emb_zero,shapeKernel_zero,norm_zero,mul_zero]
    rw [hψ.norm _ (emb_ne_zero hx),one_mul]

private theorem angularShape_emb_dilate (hψ : GoodMode ψ L)
    (s : ℂ) {a : ℕ} (ha : 1 < a) (x : 𝓞 K) :
    angularShape ψ s (emb ((a:𝓞 K)*x)) = ((a^deg K : ℕ) : ℂ)^(-s) * angularShape ψ s (emb x) := by
  have ha0 := zero_lt_one.trans ha
  have hr : 0 < (a:ℝ) := by exact_mod_cast ha0
  by_cases hx : x = 0
  · rw [hx,mul_zero,emb_zero,angularShape,shapeKernel_zero,mul_zero,mul_zero]
  have he : emb ((a:𝓞 K)*x) = (a:ℝ) • emb x := by
    ext v
    simp [emb,Complex.real_smul]
  rw [angularShape,angularShape,shapeKernel_emb_all,shapeKernel_emb_all,nrm_mul,nrm_natCast,he,
    hψ.scale _ (emb_ne_zero hx) _ hr,shape_smul hr,Nat.cast_mul,Complex.natCast_mul_natCast_cpow]
  ring

private theorem span_sum_dilate (hψ : GoodMode ψ L) (s : ℂ) {a : ℕ} (ha : 1 < a) :
    (∑' z : ↥(spanI (a:𝓞 K)), angularShape ψ s (emb z.val)) =
      ((a^deg K:ℕ):ℂ)^(-s) * ∑' z : 𝓞 K, angularShape ψ s (emb z) := by
  let f : 𝓞 K → ↥(spanI (a:𝓞 K)) :=
    fun x => ⟨a*x,Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)⟩
  have hn : (a:𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr (zero_lt_one.trans ha).ne'
  have hf : Function.Bijective f := by
    refine ⟨fun x y he => mul_left_cancel₀ hn (congrArg Subtype.val he),?_⟩
    intro z
    obtain ⟨x,hx⟩ := Ideal.mem_span_singleton.mp z.property
    exact ⟨x,Subtype.ext hx.symm⟩
  rw [← (Equiv.ofBijective f hf).tsum_eq,←tsum_mul_left]
  exact tsum_congr (angularShape_emb_dilate hψ s ha)

theorem angular_lattice_continuation (hψ : GoodMode ψ L) (hs : ModeSmooth ψ) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {s : ℂ | 0 < s.re} ∧
      ∀ s : ℂ, 1 < s.re → F s = (s-1) * ∑' x : 𝓞 K, angularShape ψ s (emb x) := by
  apply remove_dilation_poles (deg_pos K)
  intro a ha
  have hn : (a:𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr (zero_lt_one.trans ha).ne'
  let J : (Ideal (𝓞 K))⁰ := ⟨spanI (a:𝓞 K),mem_nonZeroDivisors_of_ne_zero (mt spanI_eq_zero.mp hn)⟩
  have hnorm : J.val.absNorm = a^deg K := (absNorm_spanI _).trans (nrm_natCast K a)
  obtain ⟨E,hd,he⟩ := sublattice_continuation (angularKernel hψ hs) J
  refine ⟨E,hd,fun s hre => ?_⟩
  rw [he s hre,hnorm]
  dsimp only [angularKernel,J]
  rw [span_sum_dilate hψ s ha,sub_mul,one_mul,mul_assoc]

end
end MaynardFiniteRay

namespace MaynardFiniteRay

open NumberField CMGold MaynardMixedKernel MaynardPeriodic MaynardOrbitSeries MaynardClassOrbit
open MaynardClassChar Filter Topology
open scoped Classical nonZeroDivisors

noncomputable section

variable {K : Type} [Field K] [NumberField K] {ψ : Arch K → ℂ} {L : ℝ}
variable {d : Ideal (𝓞 K)} {χ : MulChar (𝓞 K ⧸ d) ℂ} {ξ : Ideal (𝓞 K) →*₀ ℂ}

theorem angular_periodic_continuation {A : Type} [AddCommGroup A] [Fintype A]
    (hψ : GoodMode ψ L) (hs : ModeSmooth ψ) (π : 𝓞 K →+ A)
    (hπ : Function.Surjective π) (w : A → ℂ) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {s : ℂ | 0 < s.re} ∧
      ∀ s : ℂ, 1 < s.re → F s = (s-1)*∑' x : 𝓞 K, w (π x) * angularShape ψ s (emb x) := by
  let c := (∑ a, w a)/(Fintype.card A : ℂ)
  have hzero : ∑ a, (w a-c) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact sub_eq_zero.mpr (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')).symm
  obtain ⟨F,hF,he⟩ := periodic_continuation (angularKernel hψ hs) π hπ _ hzero
  obtain ⟨G,hG,hg⟩ := angular_lattice_continuation hψ hs
  refine ⟨fun s => (s-1)*F s+c*G s,
    ((differentiableOn_id.sub_const (1:ℂ)).mul hF).add (hG.const_mul c),fun s hre => ?_⟩
  let f : 𝓞 K → ℂ := fun x => angularShape ψ s (emb x)
  have hf : Summable f := (angularKernel hψ hs).summable s hre
  have hsum : Summable (fun x : 𝓞 K => w (π x)*f x) := by
    apply Summable.of_norm_bounded (hf.norm.mul_left (∑ a, ‖w a‖))
    intro x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f:=fun a => ‖w a‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ (π x)))
      (norm_nonneg _)
  change (s-1)*F s + c*G s = _
  rw [he s hre,hg s hre]
  change (s-1)*(∑' x, (w (π x)-c)*f x) + c*((s-1)*∑' x, f x) =
    (s-1)*∑' x, w (π x)*f x
  simp_rw [sub_mul (w _) c]
  rw [hsum.tsum_sub (hf.mul_left c),tsum_mul_left]
  ring

theorem angular_ideal_continuation (hψ : GoodMode ψ L) (hs : ModeSmooth ψ)
    (hd : d ≠ 0) (χ : MulChar (𝓞 K ⧸ d) ℂ) (J : (Ideal (𝓞 K))⁰) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {s : ℂ | 0 < s.re} ∧
      ∀ s : ℂ, 1 < s.re → F s = (s-1)*∑' x : ↥J.val, χ (Ideal.Quotient.mk d x.val) *
        ψ (emb x.val) * shapeKernel s (emb x.val) := by
  let e := J.val*d
  have he : e ≠ 0 := mul_ne_zero (nonZeroDivisors.coe_ne_zero J) hd
  let : Finite (𝓞 K ⧸ e) := Ring.HasFiniteQuotients.finiteQuotient he
  let : Fintype (𝓞 K ⧸ e) := Fintype.ofFinite _
  let π := (Ideal.Quotient.mk e).toAddMonoidHom
  let α : 𝓞 K ⧸ e →+* 𝓞 K ⧸ J.val := Ideal.Quotient.factor Ideal.mul_le_left
  let β : 𝓞 K ⧸ e →+* 𝓞 K ⧸ d := Ideal.Quotient.factor Ideal.mul_le_right
  let w (a : 𝓞 K ⧸ e) := if α a = 0 then χ (β a) else 0
  obtain ⟨F,hF,hf⟩ := angular_periodic_continuation hψ hs π Ideal.Quotient.mk_surjective w
  refine ⟨F,hF,fun s hre => ?_⟩
  rw [hf s hre]
  let f (x : 𝓞 K) := χ (Ideal.Quotient.mk d x) * ψ (emb x) * shapeKernel s (emb x)
  change _ = (s-1)*∑' x : (J.val : Set (𝓞 K)), f x.val
  rw [tsum_subtype (J.val : Set (𝓞 K)) f]
  apply congrArg ((s-1)*·)
  apply tsum_congr
  intro x
  have hw : w (π x) = if x ∈ J.val then χ (Ideal.Quotient.mk d x) else 0 := by
    change (if Ideal.Quotient.mk J.val x = 0 then χ (Ideal.Quotient.mk d x) else 0) = _
    rw [Ideal.Quotient.eq_zero_iff_mem]
  by_cases hx : x ∈ J.val <;> simp [hw,hx,angularShape,f,mul_assoc]

theorem angular_class_series (h : AngularRealizes χ ψ ξ) (hψ : GoodMode ψ L) (hd : d ≠ 0)
    (J : (Ideal (𝓞 K))⁰) (s : ℂ) (hs : 1 < s.re) :
    (∑' x : ↥J.val, χ (Ideal.Quotient.mk d x.val) * ψ (emb x.val) * shapeKernel s (emb x.val)) =
      ξ J.val * (J.val.absNorm:ℂ)^(-s) * twistedClassSeries ξ (ClassGroup.mk0 J)⁻¹ s := by
  let W := fun x : ↥J.val => shapeKernel s (emb x.val)
  have hW : Summable W := (summable_shapeKernel K s hs).subtype (· ∈ J.val)
  have hz : W 0 = 0 := by
    change shapeKernel s (emb (0:𝓞 K)) = 0
    rw [emb_zero, shapeKernel_zero]
  rw [angular_weighted_orbit_sum h hd hψ J W hW hz]
  let S := {I : Ideal (𝓞 K) | idealClass I = (ClassGroup.mk0 J)⁻¹}
  let f := fun I : Ideal (𝓞 K) => ξ I * (I.absNorm:ℂ)^(-s)
  change _ = ξ J.val * (J.val.absNorm:ℂ)^(-s) * ∑' I : S, f I.val
  rw [tsum_subtype S f, ← tsum_mul_left]
  apply tsum_congr
  intro I
  dsimp only [W, f]
  rw [lattice_fiber J s (shapeKernel s) (shapeKernel_emb_all s), Set.indicator_apply]
  by_cases hi : I = 0
  · rw [hi,map_zero]
    simp only [zero_mul]
    split <;> ring
  by_cases hc : idealClass I = (ClassGroup.mk0 J)⁻¹
  · rw [ite_eq_left ⟨hi,hc⟩,ite_eq_left (show I∈S from hc)]
    ring
  rw [ite_eq_right (show ¬ (I≠0 ∧ idealClass I = (ClassGroup.mk0 J)⁻¹) from fun H => hc H.2),
    ite_eq_right (show I∉S from hc),mul_zero,mul_zero,mul_zero]

theorem angular_class_continuation (h : AngularRealizes χ ψ ξ) (hd : d ≠ 0)
    (hψ : GoodMode ψ L) (hs : ModeSmooth ψ)
    (C : ClassGroup (𝓞 K)) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {s : ℂ | 0 < s.re} ∧
      ∀ s : ℂ, 1 < s.re → F s = (s-1)*twistedClassSeries ξ C s := by
  obtain ⟨J,hJ,hc⟩ := ClassGroup.exists_mk0_eq_and_isCoprime C⁻¹ hd
  have hne := (h.support hψ (nonZeroDivisors.coe_ne_zero J)).mpr hc
  obtain ⟨E,hE,he⟩ := angular_ideal_continuation hψ hs hd χ J
  let D := fun s : ℂ => ξ J.val * (J.val.absNorm:ℂ)^(-s)
  have hn : (J.val.absNorm:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Ideal.absNorm_pos_of_nonZeroDivisors J).ne'
  have hdn (s : ℂ) : D s ≠ 0 := mul_ne_zero hne (Complex.cpow_ne_zero_iff.mpr (Or.inl hn))
  have hdD : Differentiable ℂ D := by
    unfold D
    simp_rw [Complex.cpow_def_of_ne_zero hn]
    exact (differentiable_const _).mul ((differentiable_const _).mul differentiable_neg).cexp
  refine ⟨fun s => E s / D s, hE.div hdD.differentiableOn (fun s _ => hdn s),fun s hre => ?_⟩
  change E s / D s = _
  rw [he s hre,angular_class_series h hψ hd J s hre,hJ,inv_inv,
    mul_left_comm (s-1),mul_div_cancel_left₀ _ (hdn s)]

theorem angular_polar_continuation (h : AngularRealizes χ ψ ξ) (hd : d ≠ 0)
    (hψ : GoodMode ψ L) (hs : ModeSmooth ψ) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {s : ℂ | 0 < s.re} ∧
      ∀ s : ℂ, 1 < s.re → F s = (s-1)*LSeries (qDirCoeff ξ) s := by
  choose E hE he using angular_class_continuation h hd hψ hs
  refine ⟨fun s => ∑ C, E C s, DifferentiableOn.fun_sum (fun C _ => hE C),fun s hre => ?_⟩
  rw [class_decomposition ξ (h.norm_le hd hψ) s hre, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun C _ => he C s hre)

theorem angular_continuation (h : AngularRealizes χ ψ ξ) (hd : d ≠ 0)
    (hψ : GoodMode ψ L) (hs : ModeSmooth ψ)
    (hc : ContinuousAt (qLFunction ξ) 1) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {s : ℂ | 0 < s.re} ∧
      ∀ s : ℂ, 1 < s.re → F s = LSeries (qDirCoeff ξ) s := by
  obtain ⟨F,hF,he⟩ := angular_polar_continuation h hd hψ hs
  have hright : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[>] 1) (𝓝 1) := by
    simpa using (Complex.continuous_ofReal.continuousWithinAt (x:=1) (s:=Set.Ioi 1)).tendsto
  have hneigh : {s : ℂ | 0 < s.re} ∈ 𝓝 (1:ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
  have hf1 := (hF.differentiableAt hneigh).continuousAt
  have ht : Tendsto (fun x : ℝ => ((x:ℂ)-1)*qLFunction ξ (x:ℂ)) (𝓝[>] 1) (𝓝 0) := by
    simpa only [Function.comp_def,sub_self,zero_mul] using
      ((hright.sub_const (1:ℂ)).mul (hc.tendsto.comp hright))
  have hz : F 1 = 0 := by
    apply tendsto_nhds_unique_of_eventuallyEq (hf1.tendsto.comp hright) ht
    filter_upwards [self_mem_nhdsWithin] with x hx
    change F (x:ℂ) = _
    rw [he x hx,qLFunction_eq_LSeries (h.norm_le hd hψ) (s:=x) hx]
  refine ⟨dslope F 1,(Complex.differentiableOn_dslope hneigh).mpr hF,fun s hre => ?_⟩
  have hn : s ≠ 1 := fun heq => by simp [heq] at hre
  rw [dslope_of_ne _ hn,slope_def_field,hz,sub_zero,he s hre,
    mul_div_cancel_left₀ _ (sub_ne_zero.mpr hn)]

theorem angular_real_nonzero (h : AngularRealizes χ ψ ξ) (hd : d ≠ 0)
    (hψ : GoodMode ψ L) (hs : ModeSmooth ψ)
    (hc : ContinuousAt (qLFunction ξ) 1) (hr : MaynardHeckeBoundary.RealTwist ξ) :
    qLFunction ξ 1 ≠ 0 := by
  obtain ⟨Z,hZ,hz⟩ := dedekind_continuation K
  obtain ⟨F,hF,he⟩ := angular_continuation h hd hψ hs hc
  exact MaynardHeckeBoundary.quadratic_qLFunction_nonzero hr hZ hF hz he hc

end
end MaynardFiniteRay

namespace MaynardFiniteRay

open NumberField CMGold Finset
open scoped Classical ContDiff

noncomputable section

abbrev RealIndex (K : Type) [Field K] := {v : InfinitePlace K // v.IsReal}
abbrev Signs (K : Type) [Field K] := RealIndex K → ℤˣ

variable {K : Type} [Field K] [NumberField K]

instance signGroupFintype (K : Type) [Field K] [NumberField K] : Fintype (Signs K) :=
  inferInstanceAs (Fintype ({v : InfinitePlace K // v.IsReal} → ℤˣ))

def realValue (v : RealIndex K) (x : 𝓞 K) : ℝ :=
  InfinitePlace.embedding_of_isReal v.property (x:K)

def signature (x : 𝓞 K) : Signs K :=
  fun v => if realValue v x < 0 then -1 else 1

omit [NumberField K] in
theorem realValue_cast (v : RealIndex K) (x : 𝓞 K) :
    (realValue v x:ℂ) = v.val.embedding (x:K) :=
  InfinitePlace.embedding_of_isReal_apply v.property _

omit [NumberField K] in
theorem realValue_ne_zero (v : RealIndex K) {x : 𝓞 K} (hx : x ≠ 0) : realValue v x ≠ 0 :=
  (map_ne_zero _).mpr (by simpa using hx)

omit [NumberField K] in
theorem signature_mul {x y : 𝓞 K} (hx : x ≠ 0) (hy : y ≠ 0) :
    signature (x*y) = signature x * signature y := by
  funext v
  have hm : realValue v (x*y) = realValue v x * realValue v y := by simp [realValue]
  simp only [Pi.mul_apply,signature,hm]
  rcases lt_or_gt_of_ne (realValue_ne_zero v hx) with h|h <;>
    rcases lt_or_gt_of_ne (realValue_ne_zero v hy) with g|g
  · simp [h,g,(mul_pos_of_neg_of_neg h g).not_gt]
  · simp [h,g.not_gt,mul_neg_of_neg_of_pos h g]
  · simp [h.not_gt,g,mul_neg_of_pos_of_neg h g]
  · simp [h.not_gt,g.not_gt,(mul_pos h g).not_gt]

theorem signature_one (K : Type) [Field K] :
    signature (1:𝓞 K) = 1 := by
  funext v
  simp [signature,realValue]

theorem signature_zero (K : Type) [Field K] :
    signature (0:𝓞 K) = 1 := by
  funext v
  simp [signature,realValue]

omit [NumberField K] in
theorem signature_sq (s : Signs K) : s^2 = 1 := by
  funext v
  exact Int.units_sq (s v)

omit [NumberField K] in
theorem signature_eq_one {x : 𝓞 K} (hx : x ≠ 0) :
    signature x = 1 ↔ ∀ v : InfinitePlace K, v.IsReal → 0 < (v.embedding (x:K)).re := by
  constructor
  · intro h v hv
    let w : RealIndex K := ⟨v,hv⟩
    rw [←show (realValue w x:ℂ) = v.embedding (x:K) from realValue_cast w x,Complex.ofReal_re]
    have hh := congrFun h w
    rcases lt_or_gt_of_ne (realValue_ne_zero w hx) with hneg|hpos
    · simp [signature,hneg] at hh
    exact hpos
  · intro h
    funext v
    have hp := h v.val v.property
    rw [←realValue_cast v x, Complex.ofReal_re] at hp
    simp [signature,hp.not_gt]

theorem round_mixed (x : mixedEmbedding.mixedSpace K) :
    ∃ z : 𝓞 K, ‖mixedEmbedding K (z:K)-x‖ ≤ ‖(mixedCoord K).symm.toContinuousLinearMap‖ := by
  let v := mixedCoord K x
  let y := fun i => ⌊v i⌋
  let z := (NumberField.RingOfIntegers.basis K).equivFun.symm y
  have hcoord (i : Idx K) : coord z i = y i :=
    congrFun ((NumberField.RingOfIntegers.basis K).equivFun.apply_symm_apply y) i
  have he : mixedEmbedding K (z:K) - x = (mixedCoord K).symm ((fun i => (y i:ℝ))-v) := by
    apply (mixedCoord K).injective
    rw [map_sub,mixedCoord_apply,ContinuousLinearEquiv.apply_symm_apply]
    simp only [hcoord]
    rfl
  have hnorm : ‖(fun i => (y i:ℝ))-v‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    rw [Pi.sub_apply,Real.norm_eq_abs,abs_le]
    change -1 ≤ (⌊v i⌋:ℝ)-v i ∧ (⌊v i⌋:ℝ)-v i ≤ 1
    exact ⟨by linarith [Int.lt_floor_add_one (v i)],by linarith [Int.floor_le (v i)]⟩
  exact ⟨z,he ▸ ((mixedCoord K).symm.toContinuousLinearMap.le_opNorm _).trans
    (mul_le_of_le_one_right (norm_nonneg _) hnorm)⟩

theorem signature_surjective (s : Signs K) : ∃ x : 𝓞 K, x ≠ 0 ∧ signature x = s := by
  by_cases hs : s = 1
  · exact ⟨1,one_ne_zero,(signature_one K).trans hs.symm⟩
  let M := ‖(mixedCoord K).symm.toContinuousLinearMap‖
  let f := fun v : RealIndex K => if s v = 1 then M+1 else -(M+1)
  let t : mixedEmbedding.mixedSpace K := (f,0)
  obtain ⟨z,hz⟩ := round_mixed t
  have he (v : RealIndex K) : |realValue v z - f v| ≤ M := by
    have h := (norm_le_pi_norm (mixedEmbedding K (z:K)-t).1 v).trans
      ((norm_fst_le (mixedEmbedding K (z:K)-t)).trans hz)
    simp only [Pi.sub_apply,Prod.fst_sub,Real.norm_eq_abs,
      mixedEmbedding.mixedEmbedding_apply_isReal] at h
    exact h
  have hsig : signature z = s := by
    funext v
    have h := abs_le.mp (he v)
    rcases Int.units_eq_one_or (s v) with e|e
    · simp [f,e] at h
      have hp : 0 < realValue v z := by linarith
      simp [signature,hp.not_gt,e]
    · simp [f,e] at h
      have hp : realValue v z < 0 := by linarith
      simp [signature,hp,e]
  exact ⟨z,fun h => hs (hsig.symm.trans (h ▸ signature_zero K)),hsig⟩

def signLimit (K : Type) [Field K] [NumberField K] : ℝ :=
  1 + 2 * (Fintype.card (RealIndex K):ℝ)

def signPlaces (ψ : Signs K →* ℂ) : Finset (RealIndex K) :=
  univ.filter fun v => ψ (Pi.mulSingle v (-1)) ≠ 1

def signPhase (z : ℂ) : ℂ := z/(‖z‖:ℂ)

def signMode (ψ : Signs K →* ℂ) (x : Arch K) : ℂ :=
  ∏ v ∈ signPlaces ψ, signPhase (x v.val)

private theorem signPhase_norm {z : ℂ} (hz : z ≠ 0) : ‖signPhase z‖ = 1 := by
  rw [signPhase,norm_div, Complex.norm_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr hz)]

private theorem signPhase_mul (x y : ℂ) : signPhase (x*y) = signPhase x * signPhase y := by
  rw [signPhase,signPhase,signPhase,norm_mul,Complex.ofReal_mul,div_mul_div_comm]

private theorem signPhase_scale (z : ℂ) {r : ℝ} (hr : 0 < r) :
    signPhase (r • z) = signPhase z := by
  rw [Complex.real_smul,signPhase_mul,show signPhase (r:ℂ) = 1 by
    rw [signPhase,Complex.norm_of_nonneg hr.le,div_self (Complex.ofReal_ne_zero.mpr hr.ne')],one_mul]

private theorem signPhase_lip {z w : ℂ} {r : ℝ} (hr : 0 < r) (hz : r ≤ ‖z‖) (hw : r ≤ ‖w‖) :
    ‖signPhase z-signPhase w‖ ≤ 2*‖z-w‖/r := by
  have hzn := hr.trans_le hz
  have hwn := hr.trans_le hw
  have he : (‖z‖:ℂ) * (signPhase z-signPhase w) =
      (z-w) + ((‖w‖-‖z‖:ℝ):ℂ) * signPhase w := by
    rw [Complex.ofReal_sub,sub_mul,mul_sub,signPhase,signPhase,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hzn.ne'),
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hwn.ne')]
    ring
  apply (le_div_iff₀ hr).mpr
  rw [mul_comm]
  apply (mul_le_mul_of_nonneg_right hz (norm_nonneg _)).trans
  rw [← Complex.norm_of_nonneg hzn.le,← norm_mul,he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,signPhase_norm (norm_pos_iff.mp hwn),mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_sub_comm ‖w‖,two_mul]
  exact add_le_add le_rfl (abs_norm_sub_norm_le z w)

private theorem prod_lip {ι : Type} (S : Finset ι) (f g : ι → ℂ)
    (hf : ∀ i, ‖f i‖ = 1) (hg : ∀ i, ‖g i‖ = 1) :
    ‖∏ i ∈ S, f i - ∏ i ∈ S, g i‖ ≤ ∑ i ∈ S, ‖f i-g i‖ := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi,prod_insert hi,sum_insert hi]
    let F := ∏ j ∈ S, f j
    let G := ∏ j ∈ S, g j
    have hF : ‖F‖ = 1 := by simp [F,norm_prod,hf]
    rw [show f i*F-g i*G = (f i-g i)*F + g i*(F-G) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,hF,hg,mul_one,one_mul]
    exact add_le_add le_rfl ih

theorem signMode_good (ψ : Signs K →* ℂ) : GoodMode (signMode ψ) (signLimit K) where
  one_le := le_add_of_nonneg_right (by positivity)
  norm x hx := by
    rw [signMode,norm_prod]
    exact prod_eq_one fun v _ => signPhase_norm (hx _)
  mul _ _ := by simp only [signMode,Pi.mul_apply,signPhase_mul,Finset.prod_mul_distrib]
  scale x _ r hr := by simp only [signMode,Pi.smul_apply,signPhase_scale _ hr]
  lip x y r hr hx hy := by
    have hxn (v : RealIndex K) := signPhase_norm (norm_pos_iff.mp (hr.trans_le (hx v.val)))
    have hyn (v : RealIndex K) := signPhase_norm (norm_pos_iff.mp (hr.trans_le (hy v.val)))
    unfold signMode
    apply (prod_lip (signPlaces ψ) _ _ hxn hyn).trans
    calc
      _ ≤ ∑ _v ∈ signPlaces ψ, 2*‖x-y‖/r := by
        apply sum_le_sum
        intro v _
        apply (signPhase_lip hr (hx v.val) (hy v.val)).trans
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (norm_le_pi_norm (x-y) v.val) (by norm_num)) hr.le
      _ = (2*((signPlaces ψ).card:ℝ))*‖x-y‖/r := by rw [sum_const,nsmul_eq_mul]; ring
      _ ≤ _ := by
        have hcard : ((signPlaces ψ).card:ℝ) ≤ Fintype.card (RealIndex K) := by
          exact_mod_cast card_le_univ (signPlaces ψ)
        unfold signLimit
        apply div_le_div_of_nonneg_right _ hr.le
        exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

theorem signMode_smooth (ψ : Signs K →* ℂ) {y : Arch K} (hy : ∀ v, y v ≠ 0) :
    ContDiffAt ℝ ∞ (signMode ψ) y := by
  unfold signMode
  apply contDiffAt_prod
  intro v _
  have hc : ContDiffAt ℝ ∞ (fun x : Arch K => x v.val) y :=
    (contDiff_apply ℝ (fun _ : InfinitePlace K => ℂ) v.val).contDiffAt
  have hnorm : ContDiffAt ℝ ∞ (fun x : Arch K => (‖x v.val‖:ℂ)) y :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp y (hc.norm ℝ (hy _))
  simp only [signPhase,div_eq_mul_inv]
  exact hc.mul (hnorm.inv (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hy _))))

theorem signMode_emb (ψ : Signs K →* ℂ) {x : 𝓞 K} (hx : x ≠ 0) :
    signMode ψ (emb x) = ψ (signature x) := by
  have hs : ψ (signature x) = ∏ v, ψ (Pi.mulSingle v (signature x v)) := by
    rw [←map_prod,univ_prod_mulSingle]
  rw [hs,signMode,signPlaces,prod_filter]
  apply prod_congr rfl
  intro v _
  have he : emb x v.val = (realValue v x:ℂ) := (realValue_cast v x).symm
  rw [he]
  rcases lt_or_gt_of_ne (realValue_ne_zero v hx) with h|h
  · have hh : signPhase (realValue v x:ℂ) = -1 := by
      rw [signPhase,Complex.norm_real, Real.norm_eq_abs, abs_of_neg h, Complex.ofReal_neg, div_neg,
        div_self (Complex.ofReal_ne_zero.mpr h.ne)]
    let t : Signs K := Pi.mulSingle v (-1)
    have hsq : ψ t ^ 2 = 1 := by rw [←map_pow,signature_sq,map_one]
    simp only [signature,h,↓reduceIte,hh]
    change (if ψ t ≠ 1 then (-1:ℂ) else 1) = ψ t
    rcases sq_eq_one_iff.mp hsq with hψ|hψ <;> norm_num [hψ]
  · have hh : signPhase (realValue v x:ℂ) = 1 := by
      rw [signPhase,Complex.norm_of_nonneg h.le,div_self (Complex.ofReal_ne_zero.mpr h.ne')]
    simp [signature,h.not_gt,hh]

end
end MaynardFiniteRay

namespace MaynardFiniteRay

open NumberField CMGold MaynardClassChar MaynardHeckeBoundary
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K] {d e : Ideal (𝓞 K)}
variable {χ : MulChar (𝓞 K ⧸ d) ℂ} {χ' : MulChar (𝓞 K ⧸ e) ℂ}
variable {ξ η : Ideal (𝓞 K) →*₀ ℂ} {ψ : Signs K →* ℂ}

omit [NumberField K] in
theorem sign_value_square (ψ : Signs K →* ℂ) (x : Signs K) : ψ x * ψ x = 1 := by
  rw [←sq,← map_pow,signature_sq,map_one]

theorem sign_trivial_iff : AngularRealizes χ (signMode 1) ξ ↔ Realizes χ ξ := by
  constructor <;> intro h x hx
  · simpa only [signMode_emb _ hx,MonoidHom.one_apply,mul_one] using h x hx
  rw [signMode_emb _ hx,MonoidHom.one_apply,mul_one,h x hx]

theorem signed_product (h : AngularRealizes χ (signMode ψ) ξ)
    (h' : AngularRealizes χ' (signMode ψ) η) :
    Realizes (productCharacter χ χ') (ξ*η) := by
  intro x hx
  change ξ (spanI x) * η (spanI x) = _
  rw [productCharacter_apply,h _ hx,h' _ hx,signMode_emb _ hx,mul_mul_mul_comm,
    sign_value_square,mul_one]

theorem signed_square (h : AngularRealizes χ (signMode ψ) ξ) : Realizes (χ^2) (ξ*ξ) := by
  intro x hx
  change ξ (spanI x) * ξ (spanI x) = _
  rw [sq χ,MulChar.mul_apply,h _ hx,signMode_emb _ hx,mul_mul_mul_comm,sign_value_square,mul_one]

theorem nontrivial_sign_mode (hψ : ψ ≠ 1) : ∃ x : 𝓞 K, x ≠ 0 ∧ signMode ψ (emb x) ≠ 1 := by
  by_contra! h
  apply hψ
  apply MonoidHom.ext
  intro s
  obtain ⟨x,hx,rfl⟩ := signature_surjective s
  rw [MonoidHom.one_apply,← signMode_emb ψ hx,h _ hx]

def SignedBounds (K : Type) [Field K] [NumberField K] (C : ℝ) (M : ℕ) : Prop :=
  ∀ d : Ideal (𝓞 K), d ≠ 0 →
    ∀ (χ : MulChar (𝓞 K ⧸ d) ℂ) (ψ : Signs K →* ℂ), (χ ≠ 1 ∨ ψ ≠ 1) →
    ∀ ξ, AngularRealizes χ (signMode ψ) ξ →
    let D := C*(d.absNorm:ℝ)^(M+1)
    (d.absNorm:ℝ) ≤ D ∧ DirBound ξ (saving K) D ∧
      (RealTwist ξ ∨ ∃ η, PairBound ξ η (saving K) D)

theorem signed_bounds (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, ∃ M : ℕ, 1 ≤ C ∧ SignedBounds K C M := by
  obtain ⟨A,M,hA,h⟩ := angular_dir_bound K
  obtain ⟨B,hB,hb⟩ := class_dir_bound K
  have hL := (signMode_good (1:Signs K →* ℂ)).one_le
  have hC : 1 ≤ max (A*signLimit K) B :=
    (one_le_mul_of_one_le_of_one_le hA hL).trans (le_max_left _ _)
  refine ⟨max (A*signLimit K) B,M,hC,fun d hd χ ψ hp ξ hξ => ?_⟩
  let D := max (A*signLimit K) B * (d.absNorm:ℝ)^(M+1)
  have hn : 1 ≤ (d.absNorm:ℝ) := by exact_mod_cast CMGold.absNorm_pos hd
  have hD : (d.absNorm:ℝ) ≤ D :=
    (le_self_pow₀ hn (Nat.succ_ne_zero _)).trans (le_mul_of_one_le_left (by positivity) hC)
  have hAD : A * signLimit K * (d.absNorm:ℝ)^M ≤ D :=
    mul_le_mul (le_max_left _ _) (pow_le_pow_right₀ hn (Nat.le_succ _)) (by positivity)
      (zero_le_one.trans hC)
  have hBD : B ≤ D := (le_max_right _ B).trans (le_mul_of_one_le_right (zero_le_one.trans hC)
    (one_le_pow₀ hn))
  have hdir := enlarge_dir_bound (h d hd χ (signMode_good ψ)
    (hp.imp_right nontrivial_sign_mode) ξ hξ) hAD
  have hnorm := hξ.norm_le hd (signMode_good ψ)
  refine ⟨hD,hdir,?_⟩
  have hsq := signed_square hξ
  by_cases hχ : χ^2 = 1
  · rw [hχ] at hsq
    obtain ⟨ρ,hρ⟩ := principal_descent hd hsq
    have hs (J : Ideal (𝓞 K)) (hJ : ξ J ≠ 0) : idealTwist ρ J = ξ J ^ 2 := by
      rw [hρ J (mul_ne_zero hJ hJ),sq]
      rfl
    by_cases he : ρ = 1
    · left
      intro J hJ
      have hj : J ≠ 0 := fun heq => hJ (heq ▸ map_zero ξ)
      rw [← hs J hJ,he,idealTwist_apply _ hj,MonoidHom.one_apply]
    exact Or.inr ⟨idealTwist ρ,hn.trans hD,hnorm,norm_idealTwist _,hs,hdir,
      enlarge_dir_bound (hb ρ he) hBD⟩
  have hsq' := sign_trivial_iff.mpr hsq
  have hsqb := h d hd _ (signMode_good 1) (Or.inl hχ) _ hsq'
  exact Or.inr ⟨ξ*ξ,hn.trans hD,hnorm,hsq.norm_le hd,fun J _ => (sq (ξ J)).symm,hdir,
    enlarge_dir_bound hsqb hAD⟩

theorem signed_at_one (h : AngularRealizes χ (signMode ψ) ξ)
    (hd : d ≠ 0) (hp : χ ≠ 1 ∨ ψ ≠ 1) :
    ContinuousAt (qLFunction ξ) 1 ∧ qLFunction ξ 1 ≠ 0 := by
  obtain ⟨A,M,_,hA⟩ := signed_bounds K
  obtain ⟨hd',hb,hcases⟩ := hA d hd χ ψ hp ξ h
  obtain ⟨hδ,hu⟩ := saving_bounds K
  have hn : 1 ≤ (d.absNorm:ℝ) := by exact_mod_cast CMGold.absNorm_pos hd
  have hc : ContinuousAt (qLFunction ξ) 1 :=
    (qLFunction_differentiableAt hδ hu (hn.trans hd') hb (by simp [hδ])).continuousAt
  refine ⟨hc,?_⟩
  rcases hcases with hr|⟨η,he⟩
  · exact angular_real_nonzero h hd (signMode_good ψ) (fun hy => signMode_smooth ψ hy) hc hr
  exact nonzero_closed he.norm (nonzero_of_dir_bounds he.norm he.square_norm he.square
    hδ hu he.one_le he.bound hδ hu he.one_le he.square_bound) (by simp)

end
end MaynardFiniteRay

namespace MaynardFiniteRay

open NumberField CMGold MaynardClassChar MaynardHeckeBoundary MaynardPrimePowerWindow
open scoped Classical
noncomputable section

structure SignedQuadratic {K : Type} [Field K] [NumberField K] (ψ : Signs K →* ℂ) where
  d : Ideal (𝓞 K)
  hd : d ≠ 0
  χ : MulChar (𝓞 K ⧸ d) ℂ
  nonprincipal : χ ≠ 1 ∨ ψ ≠ 1
  ξ : Ideal (𝓞 K) →*₀ ℂ
  eval : AngularRealizes χ (signMode ψ) ξ
  realTwist : RealTwist ξ

namespace SignedQuadratic

variable {K : Type} [Field K] [NumberField K] {ψ : Signs K →* ℂ}

def size (r : SignedQuadratic ψ) : ℝ := r.d.absNorm

theorem size_ge_one (r : SignedQuadratic ψ) : 1 ≤ r.size := by
  unfold size
  exact_mod_cast (show 1 ≤ r.d.absNorm from CMGold.absNorm_pos r.hd)

theorem size_pos (r : SignedQuadratic ψ) : 0 < r.size := zero_lt_one.trans_le r.size_ge_one

def independent (r s : SignedQuadratic ψ) : Prop := productCharacter r.χ s.χ ≠ 1

def product (r s : SignedQuadratic ψ) (h : independent r s) : QuadraticRay K where
  d := r.d*s.d
  hd := mul_ne_zero r.hd s.hd
  χ := productCharacter r.χ s.χ
  nonprincipal := h
  ξ := r.ξ*s.ξ
  eval := signed_product r.eval s.eval
  realTwist := r.realTwist.mul s.realTwist

theorem size_product (r s : SignedQuadratic ψ) (h : independent r s) :
    (product r s h).size = r.size*s.size := by
  simp only [QuadraticRay.size,size,product,map_mul,Nat.cast_mul]

theorem related_twist (r s : SignedQuadratic ψ) (h : ¬ independent r s) :
    ∃ ρ : Character K, ∀ J : Ideal (𝓞 K), J ≠ 0 → IsCoprime J (r.d*s.d) →
      s.ξ J = (idealTwist ρ*r.ξ) J := by
  have he := signed_product r.eval s.eval
  have hc : productCharacter r.χ s.χ = 1 := not_ne_iff.mp h
  rw [hc] at he
  obtain ⟨ρ,hρ⟩ := principal_descent (mul_ne_zero r.hd s.hd) he
  refine ⟨ρ,fun J hJ hcop => ?_⟩
  have hn : (r.ξ*s.ξ) J ≠ 0 := (he.support hJ).mpr hcop
  have hr : r.ξ J ≠ 0 := left_ne_zero_of_mul hn
  change s.ξ J = idealTwist ρ J * r.ξ J
  rw [hρ J hn]
  change s.ξ J = (r.ξ J*s.ξ J)*r.ξ J
  rw [mul_comm (r.ξ J),mul_assoc,←sq,r.realTwist J hr,mul_one]

theorem related_lower (r : SignedQuadratic ψ) (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : SignedQuadratic ψ, ¬ independent r s →
      c * s.size^(-ε) ≤ ‖qLFunction s.ξ 1‖ := by
  let : Finite (Character K) := Finite.of_equiv _ (dual K).toEquiv
  let W := fun ρ : Character K => ‖qLFunction (idealTwist ρ * r.ξ) 1‖
  obtain ⟨ρ₀,hρ₀⟩ := Finite.exists_min W
  have hW : 0 < W ρ₀ := norm_pos_iff.mpr
    (signed_at_one (r.eval.twist ρ₀) r.hd r.nonprincipal).2
  let L := 4*(deg K:ℝ)
  obtain ⟨A,hA,hsub⟩ := omega_subpower ⌈Real.exp L⌉₊ ε hε
  have hr := r.size_pos
  refine ⟨W ρ₀ / (A*r.size^ε),by positivity,?_⟩
  intro s hs
  have ht := s.size_pos
  obtain ⟨ρ,hρ⟩ := related_twist r s hs
  have htwist := r.eval.twist ρ
  have hmod := mul_ne_zero r.hd s.hd
  have hcomp := QuadraticRay.comparison_one
    (htwist.norm_le r.hd (signMode_good ψ)) s.realTwist.norm_bound
    (signed_at_one htwist r.hd r.nonprincipal).1 (signed_at_one s.eval s.hd s.nonprincipal).1 hmod
    (fun J hn hc => (hρ J hn hc).symm)
  let N := (r.d*s.d).absNorm
  have hN : 0 < N := CMGold.absNorm_pos hmod
  have hN' : (N:ℝ) = r.size*s.size := by unfold N size; rw [map_mul,Nat.cast_mul]
  have hbound : Real.exp ((N.primeFactors.card:ℝ)*L) ≤ A*(r.size^ε*s.size^ε) := by
    rw [Real.exp_nat_mul,← Real.mul_rpow hr.le ht.le,←hN']
    exact (pow_le_pow_left₀ (Real.exp_pos L).le (Nat.le_ceil _) _).trans (hsub N hN)
  rw [Real.rpow_neg ht.le,←div_eq_mul_inv,div_div]
  apply (div_le_iff₀ (by positivity)).mpr
  refine (hρ₀ ρ).trans (hcomp.trans ?_)
  rw [mul_comm ‖qLFunction s.ξ 1‖,mul_assoc A]
  exact mul_le_mul_of_nonneg_right hbound (norm_nonneg _)

theorem siegel (ψ : Signs K →* ℂ) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : SignedQuadratic ψ, c * r.size ^ (-ε) ≤ ‖qLFunction r.ξ 1‖ := by
  obtain ⟨C,M,hC,h⟩ := signed_bounds K
  let R := QuadraticRay.AnalyticRay K (saving K) C (M+1)
  let f (r : SignedQuadratic ψ) : R :=
    ⟨r.size,r.size_ge_one,r.ξ,r.realTwist,(signed_at_one r.eval r.hd r.nonprincipal).2,
      (h r.d r.hd r.χ ψ r.nonprincipal r.ξ r.eval).2.1⟩
  let g (r : QuadraticRay K) : R :=
    ⟨r.size,r.size_ge_one,r.ξ,r.realTwist,r.nonzero_one,
      (h r.d r.hd r.χ 1 (Or.inl r.nonprincipal) r.ξ (sign_trivial_iff.mpr r.eval)).2.1⟩
  have hrel : ∀ r₀, r₀ ∈ Set.range f → ∃ c : ℝ, 0 < c ∧ ∀ r, r ∈ Set.range f →
      c * r.size ^ (-ε) ≤ ‖qLFunction r.ξ 1‖ ∨
      ∃ t : R, t.size = r₀.size*r.size ∧ t.ξ = r₀.ξ*r.ξ := by
    rintro _ ⟨r₀,rfl⟩
    obtain ⟨c,hc,hl⟩ := related_lower r₀ ε hε
    refine ⟨c,hc,?_⟩
    rintro _ ⟨r,rfl⟩
    by_cases h' : independent r₀ r
    · exact Or.inr ⟨g (product r₀ r h'),size_product r₀ r h',rfl⟩
    exact Or.inl (hl r h')
  obtain ⟨c,hc,hlo⟩ := QuadraticRay.siegel_family K hC ε hε hε' (· ∈ Set.range f) hrel
  exact ⟨c,hc,fun r => hlo (f r) (Set.mem_range_self _)⟩

theorem uniform_siegel (K : Type) [Field K] [NumberField K]
    (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ ψ : Signs K →* ℂ, ∀ r : SignedQuadratic ψ,
      c * r.size ^ (-ε) ≤ ‖qLFunction r.ξ 1‖ := by
  let : NeZero (Monoid.exponent (Signs K)) :=
    ⟨Monoid.exponent_ne_zero_of_finite (G:=Signs K)⟩
  let : Finite (Signs K →* ℂ) := Finite.of_equiv (Signs K)
    (MonoidHom.toHomUnitsMulEquiv.trans
      (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity (Signs K) ℂ).some).symm.toEquiv
  choose c hc hlo using fun ψ : Signs K →* ℂ => siegel ψ ε hε hε'
  obtain ⟨ψ₀,hψ₀⟩ := Finite.exists_min c
  refine ⟨c ψ₀,hc _,fun ψ r => ?_⟩
  have hr := r.size_pos
  exact (mul_le_mul_of_nonneg_right (hψ₀ ψ) (by positivity)).trans (hlo ψ r)

end SignedQuadratic
end
end MaynardFiniteRay

namespace MaynardFiniteRay

open NumberField CMGold MaynardClassChar MaynardHeckeBoundary Filter
open scoped Classical
noncomputable section

def signedRayFamily (K : Type) [Field K] [NumberField K] (C : ℝ) (M : ℕ)
    (D : ℝ) (ξ : Ideal (𝓞 K) →*₀ ℂ) : Prop :=
  ∃ d : Ideal (𝓞 K), d ≠ 0 ∧ ∃ (χ : MulChar (𝓞 K ⧸ d) ℂ) (ψ : Signs K →* ℂ),
    (χ ≠ 1 ∨ ψ ≠ 1) ∧ AngularRealizes χ (signMode ψ) ξ ∧
    D = C * (d.absNorm:ℝ)^(M+1)

theorem signed_uniform_strip (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, ∃ M : ℕ, 1 ≤ C ∧ UniformStrip (saving K) (signedRayFamily K C M) := by
  obtain ⟨C,M,hC,hs⟩ := signed_bounds K
  obtain ⟨hδ,hu⟩ := saving_bounds K
  refine ⟨C,M,hC,?_,?_⟩
  · rintro _ ξ ⟨d,hd,χ,ψ,hχ,hξ,rfl⟩
    obtain ⟨hD,hb,_⟩ := hs d hd χ ψ hχ ξ hξ
    have hn : 1 ≤ (d.absNorm:ℝ) := by exact_mod_cast CMGold.absNorm_pos hd
    exact ⟨hn.trans hD,hξ.norm_le hd (signMode_good ψ),hb⟩
  intro ε hε hε'
  obtain ⟨v,hv,hv'⟩ := SignedQuadratic.uniform_siegel K (ε/32) (by positivity) (by linarith)
  obtain ⟨c,hc,hr⟩ := real_lower_of_one K hδ hu ε hε hε' hv
  obtain ⟨c',hc',hnr⟩ := nonquadratic_lower K hδ hu ε hε hε'
  refine ⟨min c c',lt_min hc hc',?_⟩
  rintro _ ξ ⟨d,hd,χ,ψ,hχ,hξ,rfl⟩ σ t hσ huσ
  let D := C * (d.absNorm:ℝ)^(M+1)
  obtain ⟨hD,hb,hcases⟩ := hs d hd χ ψ hχ ξ hξ
  have hn : 1 ≤ (d.absNorm:ℝ) := by exact_mod_cast CMGold.absNorm_pos hd
  have hD0 : 0 < D := zero_lt_one.trans_le (hn.trans hD)
  rcases hcases with hreal|⟨η,hη⟩
  · let r : SignedQuadratic ψ := ⟨d,hd,χ,hχ,ξ,hξ,hreal⟩
    have hr0 := r.size_pos
    have hlo : v / D^(ε/32) ≤ ‖qLFunction ξ 1‖ := by
      apply le_trans _ (hv' ψ r)
      rw [Real.rpow_neg hr0.le,←div_eq_mul_inv]
      exact div_le_div_of_nonneg_left hv.le (by positivity)
        (Real.rpow_le_rpow hr0.le hD (by positivity))
    exact (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)).trans
      (hr D ξ (hn.trans hD) hreal hb hlo σ t hσ huσ)
  exact (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)).trans
    (hnr D ξ η hη σ t hσ huσ)

theorem signed_log_saving (K : Type) [Field K] [NumberField K]
    (ε : ℝ) (hε : 0 < ε) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ d : Ideal (𝓞 K), d ≠ 0 →
      ∀ (χ : MulChar (𝓞 K ⧸ d) ℂ) (ψ : Signs K →* ℂ), (χ ≠ 1 ∨ ψ ≠ 1) →
      ∀ ξ, AngularRealizes χ (signMode ψ) ξ →
      ‖∑ J ∈ idealBall K ⌊x⌋₊, (vm J:ℂ)*ξ J‖ ≤
        C * (d.absNorm:ℝ)^ε * x / (Real.log x)^A := by
  obtain ⟨B,M,hB,h⟩ := signed_uniform_strip K
  obtain ⟨hδ,hu⟩ := saving_bounds K
  let E := ε / ((M+1:ℕ):ℝ)
  have hE : 0 < E := by unfold E; positivity
  have hB0 := zero_lt_one.trans_le hB
  obtain ⟨C,hC,hc⟩ := saving_of_uniform_strip K hδ hu h E hE A hA
  refine ⟨C*B^E,by positivity,?_⟩
  filter_upwards [hc] with x hx
  intro d hd χ ψ hχ ξ hξ
  have hsx := hx _ ξ ⟨d,hd,χ,ψ,hχ,hξ,rfl⟩
  rw [Real.mul_rpow hB0.le (by positivity),← Real.rpow_natCast_mul (by positivity),
    show ((M+1 : ℕ):ℝ)*E = ε by unfold E; field_simp,← mul_assoc] at hsx
  exact hsx

theorem signed_log_uniform (K : Type) [Field K] [NumberField K]
    (A B : ℝ) (hA : 0 < A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ d : Ideal (𝓞 K), d ≠ 0 →
      (d.absNorm:ℝ) ≤ (Real.log x)^B →
      ∀ (χ : MulChar (𝓞 K ⧸ d) ℂ) (ψ : Signs K →* ℂ), (χ ≠ 1 ∨ ψ ≠ 1) →
      ∀ ξ, AngularRealizes χ (signMode ψ) ξ →
      ‖∑ J ∈ idealBall K ⌊x⌋₊, (vm J:ℂ)*ξ J‖ ≤ C * x / (Real.log x)^A := by
  obtain ⟨C,hC,h⟩ := signed_log_saving K 1 zero_lt_one (B+A) (by positivity)
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with x hx hx1
  intro d hd hnorm χ ψ hχ ξ hξ
  have hx0 := zero_lt_one.trans hx1
  have hl := Real.log_pos hx1
  have hbound := hx d hd χ ψ hχ ξ hξ
  rw [Real.rpow_one, Real.rpow_add hl] at hbound
  refine hbound.trans ?_
  calc
    _ ≤ C * (Real.log x)^B * x / ((Real.log x)^B * (Real.log x)^A) := by gcongr
    _ = _ := by field_simp

end
end MaynardFiniteRay
