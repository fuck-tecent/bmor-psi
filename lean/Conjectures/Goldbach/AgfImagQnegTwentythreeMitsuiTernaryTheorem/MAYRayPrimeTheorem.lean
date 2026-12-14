import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.MAYClassPrimeTheorem
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.MAYExceptionalCharacterSum

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on sudaoer, goldbach-proofs, Maynard2020IncompleteNormFormsAsymptotic4k,
-- revision f4ef75465d2f098184841c6659f81293635ed421.

namespace MaynardFiniteRay

open NumberField CMGold MaynardExceptional MaynardClassOrbit MaynardPeriodic
open Finset hiding tsum_subtype
open scoped Classical nonZeroDivisors

noncomputable section

variable {K : Type} [Field K] [NumberField K] {d : Ideal (𝓞 K)}
variable {χ : MulChar (𝓞 K ⧸ d) ℂ} {ξ : Ideal (𝓞 K) →*₀ ℂ}

def Realizes {d : Ideal (𝓞 K)} (χ : MulChar (𝓞 K ⧸ d) ℂ) (ξ : Ideal (𝓞 K) →*₀ ℂ) : Prop :=
  ∀ x : 𝓞 K, x ≠ 0 → ξ (spanI x) = χ (Ideal.Quotient.mk d x)

omit [NumberField K] in
theorem unit_residue (x : 𝓞 K) : IsUnit (Ideal.Quotient.mk d x) ↔ IsCoprime (spanI x) d := by
  rw [Ideal.isCoprime_iff_exists, isUnit_iff_exists_inv]
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective u
    refine ⟨x*y,Ideal.mem_span_singleton.mpr (dvd_mul_right _ _),1-x*y,?_,by ring⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,map_one,map_mul,hu,sub_self]
  · rintro ⟨u,hu,v,hv,h⟩
    obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp hu
    refine ⟨Ideal.Quotient.mk d y,?_⟩
    have hm := congrArg (Ideal.Quotient.mk d) h
    rwa [map_add,map_one,map_mul,Ideal.Quotient.eq_zero_iff_mem.mpr hv,add_zero] at hm

theorem principal_power {J : Ideal (𝓞 K)} (hJ : J ≠ 0) :
    ∃ z : 𝓞 K, z ≠ 0 ∧ J^classNumber K = spanI z := by
  let t : (Ideal (𝓞 K))⁰ := ⟨J,mem_nonZeroDivisors_of_ne_zero hJ⟩
  have he : ClassGroup.mk0 (t ^ classNumber K) = 1 := by rw [map_pow]; exact pow_card_eq_one
  have hp := (ClassGroup.mk0_eq_one_iff (t ^ classNumber K).property).mp he
  obtain ⟨z,hz⟩ := (Submodule.isPrincipal_iff _).mp hp
  rw [SubmonoidClass.coe_pow] at hz
  refine ⟨z,?_,hz⟩
  intro h
  have hm : J ^ classNumber K = spanI z := hz
  exact pow_ne_zero _ hJ (hm.trans (spanI_eq_zero.mpr h))

theorem Realizes.support (h : Realizes χ ξ) {J : Ideal (𝓞 K)} (hJ : J ≠ 0) :
    ξ J ≠ 0 ↔ IsCoprime J d := by
  obtain ⟨z,hz,he⟩ := principal_power hJ
  have hpow : ξ J ^ classNumber K ≠ 0 ↔ IsCoprime (J ^ classNumber K) d := by
    rw [← map_pow,he,h z hz,MulChar.apply_ne_zero_iff,unit_residue]
  constructor
  · intro hξ
    exact (hpow.mp (pow_ne_zero _ hξ)).of_isCoprime_of_dvd_left
      (dvd_pow_self _ (classNumber_ne_zero K))
  · intro hc hξ
    exact (hpow.mpr hc.pow_left) (by rw [hξ,zero_pow (classNumber_ne_zero K)])

theorem Realizes.norm_le (h : Realizes χ ξ) (hd : d ≠ 0) (J : Ideal (𝓞 K)) : ‖ξ J‖ ≤ 1 := by
  by_cases hJ : J = 0
  · rw [hJ, map_zero,norm_zero]; exact zero_le_one
  let : Finite (𝓞 K ⧸ d) := Ring.HasFiniteQuotients.finiteQuotient hd
  let : Fintype (𝓞 K ⧸ d) := Fintype.ofFinite _
  obtain ⟨z,hz,he⟩ := principal_power hJ
  apply (pow_le_one_iff_of_nonneg (norm_nonneg _) (classNumber_ne_zero K)).mp
  rw [← norm_pow, ← map_pow, he, h _ hz]
  exact character_norm_le_one _ _

theorem Realizes.norm_of_coprime (h : Realizes χ ξ) (hd : d ≠ 0)
    (J : (Ideal (𝓞 K))⁰) (hc : IsCoprime J.val d) : ‖ξ J.val‖ = 1 := by
  let : Finite (𝓞 K ⧸ d) := Ring.HasFiniteQuotients.finiteQuotient hd
  let : Fintype (𝓞 K ⧸ d) := Fintype.ofFinite _
  obtain ⟨z,hz,he⟩ := principal_power (nonZeroDivisors.coe_ne_zero J)
  have hu : IsUnit (Ideal.Quotient.mk d z) := (unit_residue _).mpr (he ▸ hc.pow_left)
  apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) (classNumber_ne_zero K)).mp
  rw [← norm_pow, ← map_pow, he, h _ hz]
  exact character_norm_unit χ hu.unit

omit [NumberField K] in
theorem Realizes.mul {η : Ideal (𝓞 K) →*₀ ℂ} {ψ : MulChar (𝓞 K ⧸ d) ℂ}
    (h : Realizes χ ξ) (h' : Realizes ψ η) : Realizes (χ*ψ) (ξ*η) := by
  intro x hx
  change ξ (spanI x) * η (spanI x) = _
  rw [h _ hx,h' _ hx,MulChar.mul_apply]

omit [NumberField K] in
theorem lift_in_ideal {J : Ideal (𝓞 K)} (hc : IsCoprime J d) :
    ∃ u : (𝓞 K ⧸ d) → 𝓞 K, (∀ a, u a ∈ J) ∧ ∀ a, Ideal.Quotient.mk d (u a) = a := by
  obtain ⟨x,hx,y,hy,hxy⟩ := Ideal.isCoprime_iff_exists.mp hc
  have hm := congrArg (Ideal.Quotient.mk d) hxy
  rw [map_add,map_one,Ideal.Quotient.eq_zero_iff_mem.mpr hy,add_zero] at hm
  choose r hr using (Ideal.Quotient.mk_surjective (I:=d))
  refine ⟨fun a => r a*x,fun a => J.mul_mem_left _ hx,fun a => ?_⟩
  rw [map_mul,hr,hm,mul_one]

def latticeWeight (χ : MulChar (𝓞 K ⧸ d) ℂ) (J : Ideal (𝓞 K)) (x : 𝓞 K) : ℂ :=
  if x ∈ J then χ (Ideal.Quotient.mk d x) else 0

theorem latticeWeight_bound (χ : MulChar (𝓞 K ⧸ d) ℂ) (hd : d ≠ 0) (J : Ideal (𝓞 K)) (x : 𝓞 K) :
    ‖latticeWeight χ J x‖ ≤ 1 := by
  let : Finite (𝓞 K ⧸ d) := Ring.HasFiniteQuotients.finiteQuotient hd
  let : Fintype (𝓞 K ⧸ d) := Fintype.ofFinite _
  rw [latticeWeight]
  split
  · exact character_norm_le_one _ _
  rw [norm_zero]
  exact zero_le_one

omit [NumberField K] in
theorem sum_shifts [Fintype (𝓞 K ⧸ d)] (hχ : χ ≠ 1) {J : Ideal (𝓞 K)}
    (u : (𝓞 K ⧸ d) → 𝓞 K) (hu : ∀ a, u a ∈ J)
    (hrep : ∀ a, Ideal.Quotient.mk d (u a) = a) (x : 𝓞 K) :
    ∑ a, latticeWeight χ J (x-u a) = 0 := by
  have he (a : 𝓞 K ⧸ d) : x-u a ∈ J ↔ x ∈ J := by
    refine ⟨fun h => ?_,fun h => J.sub_mem h (hu a)⟩
    simpa only [sub_add_cancel] using J.add_mem h (hu a)
  by_cases hx : x ∈ J
  · refine (Fintype.sum_equiv (Equiv.subLeft (Ideal.Quotient.mk d x)) _ (fun a => χ a) ?_).trans
      (MulChar.sum_eq_zero_of_ne_one hχ)
    intro a
    rw [latticeWeight,ite_eq_left ((he a).mpr hx),map_sub,hrep,Equiv.subLeft_apply]
  exact sum_eq_zero fun a _ => ite_eq_right (mt (he a).mp hx)

theorem twisted_lattice_continuation (g : Kernel K) (hd : d ≠ 0) (hχ : χ ≠ 1)
    {J : Ideal (𝓞 K)} (hc : IsCoprime J d) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {s : ℂ | 0 < s.re} ∧ ∀ s : ℂ, 1 < s.re →
      F s = ∑' x : ↥J, χ (Ideal.Quotient.mk d x.val) * g.g s (emb x.val) := by
  let : Finite (𝓞 K ⧸ d) := Ring.HasFiniteQuotients.finiteQuotient hd
  let : Fintype (𝓞 K ⧸ d) := Fintype.ofFinite _
  obtain ⟨u,hu,hrep⟩ := lift_in_ideal hc
  obtain ⟨F,hF,he⟩ := continuation_of_shifts g _ (latticeWeight_bound χ hd J) u (sum_shifts hχ u hu hrep)
  refine ⟨F,hF,fun s hs => ?_⟩
  let f (x : 𝓞 K) := χ (Ideal.Quotient.mk d x) * g.g s (emb x)
  rw [he s hs]
  change _ = ∑' x : (J : Set (𝓞 K)), f x.val
  rw [tsum_subtype (J : Set (𝓞 K)) f]
  apply tsum_congr
  intro x
  by_cases hx : x ∈ J <;> simp [latticeWeight,f,hx]

end
end MaynardFiniteRay

namespace MaynardFiniteRay

open NumberField CMGold MaynardClassOrbit MaynardClassChar
open scoped nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] {d : Ideal (𝓞 K)}
  {ξ : Ideal (𝓞 K) →*₀ ℂ}

private theorem principal_value
    (h : Realizes (1 : MulChar (𝓞 K ⧸ d) ℂ) ξ) (J : (Ideal (𝓞 K))⁰)
    (hJ : ξ J.val ≠ 0) (hc : ClassGroup.mk0 J = 1) : ξ J.val = 1 := by
  have hp := (ClassGroup.mk0_eq_one_iff J.property).mp hc
  obtain ⟨z,hz⟩ := (Submodule.isPrincipal_iff _).mp hp
  change J.val = spanI z at hz
  have hz0 : z ≠ 0 := fun he => nonZeroDivisors.coe_ne_zero J (hz.trans (spanI_eq_zero.mpr he))
  rw [hz,h z hz0] at hJ ⊢
  exact MulChar.one_apply (MulChar.apply_ne_zero_iff.mp hJ)

private theorem equal_on_class (hd : d ≠ 0)
    (h : Realizes (1 : MulChar (𝓞 K ⧸ d) ℂ) ξ)
    (J L : (Ideal (𝓞 K))⁰) (hJ : ξ J.val ≠ 0) (hL : ξ L.val ≠ 0)
    (hc : ClassGroup.mk0 J = ClassGroup.mk0 L) : ξ J.val = ξ L.val := by
  obtain ⟨A,hA,hcop⟩ := ClassGroup.exists_mk0_eq_and_isCoprime (ClassGroup.mk0 J)⁻¹ hd
  have ha : ξ A.val ≠ 0 := (h.support (nonZeroDivisors.coe_ne_zero A)).mpr hcop
  have hv (B : (Ideal (𝓞 K))⁰) (hB : ξ B.val ≠ 0) (he : ClassGroup.mk0 B = ClassGroup.mk0 J) :
      ξ B.val * ξ A.val = 1 := by
    have hb : ξ (B*A).val ≠ 0 := by
      change ξ (B.val*A.val) ≠ 0
      rw [map_mul]
      exact mul_ne_zero hB ha
    rw [← map_mul]
    exact principal_value h (B*A) hb (by rw [map_mul,hA,he,mul_inv_cancel])
  exact mul_right_cancel₀ ha ((hv J hJ rfl).trans (hv L hL hc.symm).symm)

theorem principal_descent (hd : d ≠ 0)
    (h : Realizes (1 : MulChar (𝓞 K ⧸ d) ℂ) ξ) :
    ∃ ψ : Character K, ∀ J, ξ J ≠ 0 → idealTwist ψ J = ξ J := by
  choose rep hrep hcop using
    (fun C : ClassGroup (𝓞 K) => ClassGroup.exists_mk0_eq_and_isCoprime C hd)
  have hn (C) : ξ (rep C).val ≠ 0 :=
    (h.support (nonZeroDivisors.coe_ne_zero (rep C))).mpr (hcop C)
  let ψ : Character K :=
    { toFun := fun C => ξ (rep C).val
      map_one' := principal_value h (rep 1) (hn 1) (hrep 1)
      map_mul' := by
        intro A B
        rw [← map_mul]
        refine equal_on_class hd h (rep (A*B)) (rep A * rep B) (hn _) ?_ ?_
        · change ξ ((rep A).val * (rep B).val) ≠ 0
          rw [map_mul]
          exact mul_ne_zero (hn A) (hn B)
        · rw [hrep,map_mul,hrep,hrep] }
  refine ⟨ψ, fun J hJ => ?_⟩
  have h0 : J ≠ 0 := fun hz => hJ (hz ▸ map_zero ξ)
  rw [idealTwist_apply ψ h0, idealClass_eq h0]
  let j : (Ideal (𝓞 K))⁰ := ⟨J,mem_nonZeroDivisors_of_ne_zero h0⟩
  exact equal_on_class hd h (rep (ClassGroup.mk0 j)) j (hn _) hJ (hrep _)

theorem square_descent (hd : d ≠ 0) {χ : MulChar (𝓞 K ⧸ d) ℂ}
    (h : Realizes χ ξ) (hχ : χ ^ 2 = 1) :
    ∃ ψ : Character K, ∀ J, ξ J ≠ 0 → idealTwist ψ J = ξ J ^ 2 := by
  have hsq := h.mul h
  rw [← sq χ,hχ] at hsq
  obtain ⟨ψ,hψ⟩ := principal_descent hd hsq
  refine ⟨ψ,fun J hJ => ?_⟩
  rw [sq]
  exact hψ J (mul_ne_zero hJ hJ)

end MaynardFiniteRay

namespace MaynardFiniteRay

open NumberField CMGold MaynardExceptional MaynardClassOrbit MaynardOrbitSeries
open MaynardMixedKernel MaynardClassContinuation
open scoped Classical nonZeroDivisors

noncomputable section

variable {K : Type} [Field K] [NumberField K] {d : Ideal (𝓞 K)}
variable {χ : MulChar (𝓞 K ⧸ d) ℂ} {ξ : Ideal (𝓞 K) →*₀ ℂ}

theorem weighted_orbit_sum (h : Realizes χ ξ) (hd : d ≠ 0)
    (J : (Ideal (𝓞 K))⁰) (W : ↥J.val → ℂ) (hW : Summable W) (hz : W 0 = 0) :
    (∑' x : ↥J.val, χ (Ideal.Quotient.mk d x.val) * W x) =
      ∑' I : Ideal (𝓞 K), ξ I * ξ J.val *
        ∑' x : {x : ↥J.val // quotientIdeal J x = I}, W x.val := by
  let : Finite (𝓞 K ⧸ d) := Ring.HasFiniteQuotients.finiteQuotient hd
  let : Fintype (𝓞 K ⧸ d) := Fintype.ofFinite _
  let f := fun x : ↥J.val => χ (Ideal.Quotient.mk d x.val) * W x
  have hs : Summable f := by
    apply Summable.of_norm_bounded hW.norm
    intro x
    unfold f
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (character_norm_le_one χ _)
  rw [← (hs.hasSum.tsum_fiberwise (quotientIdeal J)).tsum_eq]
  apply tsum_congr
  intro I
  rw [← tsum_mul_left]
  apply tsum_congr
  intro x
  change χ (Ideal.Quotient.mk d x.val.val) * W x.val = _
  by_cases hx : x.val.val = 0
  · have hx' : x.val = 0 := Subtype.ext hx
    rw [hx',hz,mul_zero,mul_zero]
  rw [← h _ hx, ← quotientIdeal_mul J x.val, x.property, map_mul]

theorem lattice_class_series (h : Realizes χ ξ) (hd : d ≠ 0)
    (J : (Ideal (𝓞 K))⁰) (s : ℂ) (hs : 1 < s.re) :
    (∑' x : ↥J.val, χ (Ideal.Quotient.mk d x.val) * shapeKernel s (emb x.val)) =
      ξ J.val * (J.val.absNorm:ℂ)^(-s) * twistedClassSeries ξ (ClassGroup.mk0 J)⁻¹ s := by
  let W := fun x : ↥J.val => shapeKernel s (emb x.val)
  have hW : Summable W := (summable_shapeKernel K s hs).subtype (· ∈ J.val)
  have hz : W 0 = 0 := by
    change shapeKernel s (emb (0:𝓞 K)) = 0
    rw [emb_zero, shapeKernel_zero]
  rw [weighted_orbit_sum h hd J W hW hz]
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

theorem twisted_class_continuation (h : Realizes χ ξ) (hd : d ≠ 0) (hχ : χ ≠ 1)
    (C : ClassGroup (𝓞 K)) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {s : ℂ | 0 < s.re} ∧
      ∀ s : ℂ, 1 < s.re → F s = twistedClassSeries ξ C s := by
  obtain ⟨J,hJ,hc⟩ := ClassGroup.exists_mk0_eq_and_isCoprime C⁻¹ hd
  have hne := (h.support (nonZeroDivisors.coe_ne_zero J)).mpr hc
  obtain ⟨E,hE,he⟩ := twisted_lattice_continuation (mixedKernel K) hd hχ hc
  let D := fun s : ℂ => ξ J.val * (J.val.absNorm:ℂ)^(-s)
  have hn : (J.val.absNorm:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Ideal.absNorm_pos_of_nonZeroDivisors J).ne'
  have hdn (s : ℂ) : D s ≠ 0 := mul_ne_zero hne (Complex.cpow_ne_zero_iff.mpr (Or.inl hn))
  have hdD : Differentiable ℂ D := by
    unfold D
    simp_rw [Complex.cpow_def_of_ne_zero hn]
    exact (differentiable_const _).mul ((differentiable_const _).mul differentiable_neg).cexp
  refine ⟨fun s => E s / D s, hE.div hdD.differentiableOn (fun s _ => hdn s),fun s hs => ?_⟩
  change E s / D s = _
  rw [he s hs]
  dsimp only [mixedKernel]
  rw [lattice_class_series h hd J s hs,hJ,inv_inv,mul_div_cancel_left₀ _ (hdn s)]

theorem finite_ray_continuation (h : Realizes χ ξ) (hd : d ≠ 0) (hχ : χ ≠ 1) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {s : ℂ | 0 < s.re} ∧
      ∀ s : ℂ, 1 < s.re → F s = LSeries (qDirCoeff ξ) s := by
  choose E hE he using twisted_class_continuation h hd hχ
  refine ⟨fun s => ∑ C, E C s, DifferentiableOn.fun_sum (fun C _ => hE C),fun s hs => ?_⟩
  rw [class_decomposition ξ (h.norm_le hd) s hs]
  exact Finset.sum_congr rfl (fun C _ => he C s hs)

end
end MaynardFiniteRay

namespace MaynardFiniteRay

open NumberField CMGold MaynardClassChar MaynardHeckeBoundary Filter Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {d : Ideal (𝓞 K)}
variable {χ : MulChar (𝓞 K ⧸ d) ℂ} {ξ : Ideal (𝓞 K) →*₀ ℂ}

private theorem diff_on_axis {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {s : ℂ | 0 < s.re})
    {s : ℂ} (hs : 1 ≤ s.re) : DifferentiableAt ℂ F s :=
  hF.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show s ∈ {z : ℂ | 0 < z.re} from zero_lt_one.trans_le hs))

private theorem boundary_off_real_case (hξ : ∀ J, ‖ξ J‖ ≤ 1)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {s : ℂ | 0 < s.re})
    (hf : ∀ s : ℂ, 1 < s.re → F s = LSeries (qDirCoeff ξ) s)
    {η : Ideal (𝓞 K) →*₀ ℂ} (hη : ∀ J, ‖η J‖ ≤ 1)
    (hsq : ∀ J, ξ J ≠ 0 → η J = ξ J ^ 2)
    (hG : ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s : ℂ | 0 < s.re} ∧
      ∀ s : ℂ, 1 < s.re → G s = LSeries (qDirCoeff η) s)
    (t : ℝ) : F (1+Complex.I*t) ≠ 0 := by
  obtain ⟨G,hG,hg⟩ := hG
  exact nonzero_of_continuation hξ hη hsq t (diff_on_axis hF (by simp))
    (diff_on_axis hG (by simp)).continuousAt hf hg

theorem finite_ray_nonzero (h : Realizes χ ξ) (hd : d ≠ 0)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {s : ℂ | 0 < s.re})
    (hf : ∀ s : ℂ, 1 < s.re → F s = LSeries (qDirCoeff ξ) s)
    {s : ℂ} (hs : 1 ≤ s.re) : F s ≠ 0 := by
  rcases hs.eq_or_lt with h1 | h1
  · have he : s = 1 + Complex.I*s.im := by apply Complex.ext <;> simp [← h1]
    rw [he]
    by_cases hsq : χ^2 = 1
    · obtain ⟨ψ,hψ⟩ := square_descent hd h hsq
      by_cases hp : ψ = 1
      · have hr : RealTwist ξ := by
          intro J hJ
          have hn : J ≠ 0 := fun hh => hJ (hh ▸ map_zero ξ)
          rw [← hψ J hJ, hp, idealTwist_apply _ hn, MonoidHom.one_apply]
        by_cases ht : s.im = 0
        · rw [ht, Complex.ofReal_zero,mul_zero,add_zero]
          obtain ⟨Z,hZ,hz⟩ := dedekind_continuation K
          exact quadratic_at_one_of_continuation hr hZ hF hz hf
        exact quadratic_continuation_nonzero hr ht (diff_on_axis hF (by simp)) hf
      exact boundary_off_real_case (h.norm_le hd) hF hf (norm_idealTwist ψ) hψ
        (class_character_continuation hp) s.im
    have hmul := h.mul h
    rw [← sq χ] at hmul
    exact boundary_off_real_case (h.norm_le hd) hF hf (hmul.norm_le hd)
      (fun J _ => (sq (ξ J)).symm) (finite_ray_continuation hmul hd hsq) s.im
  rw [hf s h1]
  exact LSeries_qDirCoeff_ne_zero (h.norm_le hd) h1

theorem finite_ray_log_derivative (h : Realizes χ ξ) (hd : d ≠ 0) (hχ : χ ≠ 1) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G {s : ℂ | 1 ≤ s.re} ∧
      ∀ s : ℂ, 1 < s.re → G s = LSeries (qPrimeCoeff ξ) s := by
  obtain ⟨F,hF,hf⟩ := finite_ray_continuation h hd hχ
  refine ⟨fun s => -deriv F s / F s, ?_, fun s hs => ?_⟩
  · intro s hs
    change 1 ≤ s.re at hs
    have ha := hF.analyticAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show s ∈ {z : ℂ | 0 < z.re} from zero_lt_one.trans_le hs))
    exact ha.deriv.neg.div ha (finite_ray_nonzero h hd hF hf hs)
  have he : F =ᶠ[𝓝 s] LSeries (qDirCoeff ξ) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show s ∈ {z : ℂ | 1 < z.re} from hs)] with z hz
    exact hf z hz
  change -deriv F s / F s = _
  rw [he.deriv_eq,hf s hs,LSeries_qPrimeCoeff_eq_neg_logDeriv (h.norm_le hd) hs]

theorem finite_ray_psi (h : Realizes χ ξ) (hd : d ≠ 0) (hχ : χ ≠ 1) :
    Tendsto (fun x : ℝ =>
      (∑ J ∈ idealBall K ⌊x⌋₊, (vm J:ℂ)*ξ J) / (x:ℂ)) atTop (𝓝 0) := by
  obtain ⟨G,hg,he⟩ := finite_ray_log_derivative h hd hχ
  exact twisted_average_of_log_extension (h.norm_le hd)
    (fun s hs => (hg s hs).continuousAt.continuousWithinAt) he

theorem finite_ray_prime (h : Realizes χ ξ) (hd : d ≠ 0) (hχ : χ ≠ 1) :
    Tendsto (fun x : ℝ =>
      (∑ J ∈ idealBall K ⌊x⌋₊ with J.absNorm.Prime, ξ J) * (Real.log x:ℂ) / (x:ℂ))
        atTop (𝓝 0) := by
  apply unweighted_of_weighted (h.norm_le hd)
  refine weighted_prime_average (h.norm_le hd) (fun J => J.absNorm.Prime)
    (fun _ hp => hp) ?_ (finite_ray_psi h hd hχ)
  intro J hJ
  exact UniqueFactorizationMonoid.irreducible_iff_prime.mp
    (Ideal.irreducible_of_irreducible_absNorm ((Nat.irreducible_iff_nat_prime _).mpr hJ))

end MaynardFiniteRay
