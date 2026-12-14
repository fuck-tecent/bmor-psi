import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.MixedOrbitWindow
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.CellDispersion
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.RoughOrbitBrun
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.MeshSupport
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.SliceOscillation

/- Adapted for the range 3*k < n from Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.PartialPrimeContrast (goldbach-proofs, commit 2089407, Apache-2.0). -/

namespace MaynardMixedModes

open NumberField CMGold Finset MaynardClassOrbit MaynardIdealLift MaynardBalanced MaynardFiniteRay
open scoped Classical nonZeroDivisors

noncomputable section

variable {K : Type} [Field K] [NumberField K] {I J V : (Ideal (𝓞 K))⁰} {d : Ideal (𝓞 K)}
variable {a : 𝓞 K} {B R : ℝ} {F : Arch K → ℂ} {g : Ideal (𝓞 K) → 𝓞 K}

def relativeResidue (I : (Ideal (𝓞 K))⁰) (d : Ideal (𝓞 K)) (r : ↥I.val)
    (F : Arch K → ℂ) (z : 𝓞 K) : ℂ :=
  ∑ᶠ u : (𝓞 K)ˣ, if z*(u:𝓞 K)-r.val ∈ d*I.val then F (emb (u:𝓞 K)*normDir (emb z)) else 0

theorem mem_relative_iff (d : Ideal (𝓞 K)) (x : ↥I.val) :
    x.val ∈ d*I.val ↔ d ∣ quotientIdeal I x := by
  rw [←Ideal.span_singleton_le_iff_mem,←Ideal.dvd_iff_le]
  change d*I.val ∣ spanI x.val ↔ _
  rw [← quotientIdeal_mul,mul_dvd_mul_iff_right (nonZeroDivisors.coe_ne_zero I)]

theorem primitive_relative_iff (d : Ideal (𝓞 K)) (x : ↥I.val) :
    IsCoprime (quotientIdeal I x) d ↔ spanI x.val ⊔ d*I.val = I.val := by
  rw [← quotientIdeal_mul,←Ideal.sup_mul,mul_eq_right₀ (nonZeroDivisors.coe_ne_zero I),
    Ideal.one_eq_top,Ideal.isCoprime_iff_sup_eq]

theorem primitive_relative_congr {x y : ↥I.val} (h : x.val-y.val ∈ d*I.val) :
    IsCoprime (quotientIdeal I x) d ↔ IsCoprime (quotientIdeal I y) d := by
  have hle (a b : 𝓞 K) (hab : a-b ∈ d*I.val) :
      spanI a ⊔ d*I.val ≤ spanI b ⊔ d*I.val := by
    apply sup_le _ le_sup_right
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    have h₁ : a-b ∈ spanI b ⊔ d*I.val := le_sup_right (a:=spanI b) hab
    have h₂ : b ∈ spanI b ⊔ d*I.val := (Ideal.span_singleton_le_iff_mem _).mp le_sup_left
    simpa only [sub_add_cancel] using add_mem h₁ h₂
  rw [primitive_relative_iff,primitive_relative_iff,
    le_antisymm (hle _ _ h) (hle _ _ (by rw [←neg_sub];exact neg_mem h))]

theorem relativeResidue_zero {z : 𝓞 K} {D : Ideal (𝓞 K)} (hc : IsCoprime V.val d)
    (hD : IsCoprime D d) (he : D*(I*V).val = spanI z)
    {r : ↥I.val} (hr : ¬ IsCoprime (quotientIdeal I r) d) (F : Arch K → ℂ) :
    relativeResidue I d r F z = 0 := by
  unfold relativeResidue
  refine (finsum_congr (g:=fun _ => (0:ℂ)) fun u => ?_).trans finsum_zero
  apply ite_eq_right
  intro hu
  have hm : spanI (z*(u:𝓞 K)) = D*V.val*I.val := by
    rw [spanI_mul,show spanI (u:𝓞 K) = 1 by
      rw [spanI,Ideal.span_singleton_eq_top.mpr u.isUnit,Ideal.one_eq_top],mul_one,←he]
    change D*(I.val*V.val) = D*V.val*I.val
    ac_rfl
  let x : ↥I.val := ⟨z*(u:𝓞 K),(Ideal.span_singleton_le_iff_mem _).mp
    (hm.le.trans Ideal.mul_le_right)⟩
  have hx : quotientIdeal I x = D*V.val := (quotientIdeal_eq_iff ..).mpr hm.symm
  apply hr
  apply (primitive_relative_congr (x:=x) (y:=r) hu).mp
  rw [hx]
  exact hD.mul_left hc

variable (I J) (ha : spanI a = J.val * (paired I).val)

theorem transport_mem (hc : IsCoprime J.val d) (x : ↥I.val) :
    (generatorEquiv I J ha x).val ∈ d ↔ x.val ∈ d*I.val := by
  rw [mem_relative_iff,←Ideal.span_singleton_le_iff_mem,←Ideal.dvd_iff_le]
  change d ∣ spanI (generatorEquiv I J ha x).val ↔ _
  rw [← quotientIdeal_mul,generatorEquiv_quotient]
  exact ⟨hc.symm.dvd_of_dvd_mul_right,fun h => h.trans (dvd_mul_right ..)⟩

theorem transport_congr (hc : IsCoprime J.val d) (x r : ↥I.val) :
    Ideal.Quotient.mk d (generatorEquiv I J ha x).val =
      Ideal.Quotient.mk d (generatorEquiv I J ha r).val ↔ x.val-r.val ∈ d*I.val := by
  rw [←sub_eq_zero,←map_sub,Ideal.Quotient.eq_zero_iff_mem]
  have h := transport_mem I J ha hc (x-r)
  rw [map_sub] at h
  exact h

theorem transport_unit (hc : IsCoprime J.val d) (r : ↥I.val) :
    IsUnit (Ideal.Quotient.mk d (generatorEquiv I J ha r).val) ↔ IsCoprime (quotientIdeal I r) d := by
  rw [unit_residue,←quotientIdeal_mul,generatorEquiv_quotient,IsCoprime.mul_left_iff,and_iff_left hc]

theorem transport_class (hclass : ClassGroup.mk0 J = ClassGroup.mk0 I)
    (V : (Ideal (𝓞 K))⁰) (N : ℕ) :
    classBall (I*V) N = classBall (J*V) N := by
  simp only [classBall,map_mul,hclass]

def transportValue (x : 𝓞 K) : 𝓞 K :=
  if hx : x ∈ I.val then (generatorEquiv I J ha ⟨x,hx⟩).val else 0

theorem transportValue_eq {x : 𝓞 K} (hx : x ∈ I.val) :
    transportValue I J ha x = (generatorEquiv I J ha ⟨x,hx⟩).val := dite_eq_left hx

omit [NumberField K] in
theorem generator_mem {D : Ideal (𝓞 K)} {z : 𝓞 K} (h : D*(I*V).val = spanI z) : z ∈ I.val :=
  (Ideal.span_singleton_le_iff_mem _).mp (h.symm.le.trans (Ideal.mul_le_right.trans Ideal.mul_le_left))

theorem transport_generators (hclass : ClassGroup.mk0 J = ClassGroup.mk0 I)
    (hg : HasGenerators (I*V) g) :
    HasGenerators (J*V) (fun D => transportValue I J ha (g D)) := by
  intro D hD hc
  have h := hg D hD (by simpa only [map_mul,hclass] using hc)
  change D * (J*V).val = spanI (transportValue I J ha (g D))
  rw [transportValue_eq I J ha (generator_mem I h)]
  let x : ↥I.val := ⟨g D,generator_mem I h⟩
  have hq : quotientIdeal I x = D*V.val := by
    rw [quotientIdeal_eq_iff]
    change D*V.val*I.val = spanI (g D)
    rw [←h]
    change D*V.val*I.val = D*(I.val*V.val)
    ac_rfl
  change D*(J.val*V.val) = spanI (generatorEquiv I J ha x).val
  rw [←quotientIdeal_mul,generatorEquiv_quotient,hq]
  ac_rfl


theorem normDir_mul {x y : Arch K} (hx : ∀ v, x v ≠ 0) (hy : ∀ v, y v ≠ 0) :
    normDir (x*y) = normDir x * normDir y := by
  rw [normDir,normDir,normDir,weightedMean_mul hx hy,neg_add,Real.exp_add,smul_mul_assoc,
    mul_smul_comm,smul_smul]

theorem transport_normDir (ha₀ : a ≠ 0) (x : ↥I.val) (hx : x.val ≠ 0) :
    normDir (emb (generatorEquiv I J ha x).val) = normDir (emb a)*normDir (emb x.val) := by
  let y := (generatorEquiv I J ha x).val
  have he : a*x.val = (I.val.absNorm:𝓞 K)*y := generatorEquiv_mul I J ha x
  have hy : y ≠ 0 := fun h => mul_ne_zero ha₀ hx (he.trans (by rw [h,mul_zero]))
  have hp : 0 < (I.val.absNorm:ℝ) := Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors I)
  have h : emb a * emb x.val = (I.val.absNorm:ℝ) • emb y := by
    rw [←emb_mul,he,emb_mul]
    funext v
    simp [emb,Complex.real_smul]
  rw [←normDir_mul (emb_ne_zero ha₀) (emb_ne_zero hx),h,normDir_smul (emb_ne_zero hy) hp]

def shiftWeight (a : 𝓞 K) (F : Arch K → ℂ) (x : Arch K) : ℂ :=
  F ((normDir (emb a))⁻¹ * x)

theorem transport_weight (ha₀ : a ≠ 0) (F : Arch K → ℂ) (x : ↥I.val) (hx : x.val ≠ 0)
    (u : (𝓞 K)ˣ) :
    shiftWeight a F (emb (u:𝓞 K)*normDir (emb (generatorEquiv I J ha x).val)) =
      F (emb (u:𝓞 K)*normDir (emb x.val)) := by
  rw [shiftWeight,transport_normDir I J ha ha₀ x hx]
  congr 1
  funext v
  have h : normDir (emb a) v ≠ 0 := smul_ne_zero (Real.exp_pos _).ne' (emb_ne_zero ha₀ v)
  simp only [Pi.mul_apply,Pi.inv_apply]
  rw [mul_left_comm,inv_mul_cancel_left₀ h]

theorem transport_orbit (ha₀ : a ≠ 0) {x : 𝓞 K} (hx : x ∈ I.val) (hx₀ : x ≠ 0) :
    orbitSum (shiftWeight a F) (transportValue I J ha x) = orbitSum F x := by
  rw [orbitSum,orbitSum,transportValue_eq I J ha hx]
  exact finsum_congr (transport_weight I J ha ha₀ F ⟨x,hx⟩ hx₀)

theorem transport_residue (ha₀ : a ≠ 0) (hc : IsCoprime J.val d)
    (r : ↥I.val) {r' : (𝓞 K ⧸ d)ˣ} (hr : r'.val = Ideal.Quotient.mk d (generatorEquiv I J ha r).val)
    {x : 𝓞 K} (hx : x ∈ I.val) (hx₀ : x ≠ 0) :
    orbitResidue r' (shiftWeight a F) (transportValue I J ha x) = relativeResidue I d r F x := by
  let z : ↥I.val := ⟨x,hx⟩
  rw [orbitResidue,relativeResidue,transportValue_eq I J ha hx]
  apply finsum_congr
  intro u
  have he : Ideal.Quotient.mk d ((generatorEquiv I J ha z).val*(u:𝓞 K)) = r'.val ↔
      x*(u:𝓞 K) - r.val ∈ d*I.val := by
    have h := transport_congr I J ha hc ((u:𝓞 K) • z) r
    rw [map_smul] at h
    rw [hr,mul_comm _ (u:𝓞 K),mul_comm x (u:𝓞 K)]
    exact h
  change (if Ideal.Quotient.mk d ((generatorEquiv I J ha z).val*(u:𝓞 K)) = r'.val
      then shiftWeight a F (emb (u:𝓞 K)*normDir (emb (generatorEquiv I J ha z).val)) else 0) =
    (if x*(u:𝓞 K)-r.val ∈ d*I.val then F (emb (u:𝓞 K)*normDir (emb x)) else 0)
  rw [transport_weight I J ha ha₀ F z hx₀ u]
  exact if_congr he rfl rfl


theorem shell_shift {a : 𝓞 K} (ha₀ : a ≠ 0) (hB : 1 ≤ B)
    (h₁ : ‖normDir (emb a)‖ ≤ B) (h₂ : ‖(normDir (emb a))⁻¹‖ ≤ B)
    (hR : 0 ≤ R) (hF : ShellWeight F R) : ShellWeight (shiftWeight a F) (B*R) where
  support x hx := by
    apply hF.support
    by_contra! h
    have hb := zero_le_one.trans hB
    have he := (norm_mul_le (normDir (emb a)) _).trans
      (mul_le_mul h₁ h (norm_nonneg _) hb)
    have heq : normDir (emb a) * ((normDir (emb a))⁻¹ * x) = x := by
      funext v
      have h : normDir (emb a) v ≠ 0 := smul_ne_zero (Real.exp_pos _).ne' (emb_ne_zero ha₀ v)
      simp only [Pi.mul_apply,Pi.inv_apply,mul_inv_cancel_left₀ h]
    rw [heq] at he
    exact hx.not_ge he
  bound x := (hF.bound _).trans (le_mul_of_one_le_left hR hB)
  lip x y := by
    apply (hF.lip _ _).trans
    rw [←mul_sub]
    apply (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))) hR).trans_eq
    ring

theorem balanced_shift (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ I J : (Ideal (𝓞 K))⁰, ClassGroup.mk0 J = ClassGroup.mk0 I →
      ∃ a : 𝓞 K, a ≠ 0 ∧ spanI a = J.val * (paired I).val ∧
        ‖normDir (emb a)‖ ≤ C ∧ ‖(normDir (emb a))⁻¹‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := balanced_generator K
  have hc := zero_lt_one.trans_le hC
  refine ⟨C,hC,fun I J he => ?_⟩
  have hj := nonZeroDivisors.coe_ne_zero J
  have hne := mul_ne_zero hj (nonZeroDivisors.coe_ne_zero (paired I))
  have hpr := class_product_principal I hj ((idealClass_eq hj).trans he)
  obtain ⟨a,ha,hb⟩ := h _ hne hpr
  have ha₀ : a ≠ 0 := fun hz => hne (ha.symm.trans (spanI_eq_zero.mpr hz))
  rw [←ha,absNorm_spanI] at hb
  let Q := (nrm a:ℝ)^(1/(deg K:ℝ))
  have hp : 0 < Q := Real.rpow_pos_of_pos
    (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt nrm_eq_zero.mp ha₀))) _
  have hnorm (v : InfinitePlace K) : ‖normDir (emb a) v‖ = ‖emb a v‖/Q := by
    rw [normDir_emb ha₀,Pi.smul_apply,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hp),div_eq_inv_mul]
  refine ⟨a,ha₀,ha,(pi_norm_le_iff_of_nonneg hc.le).mpr (fun v => ?_),
    (pi_norm_le_iff_of_nonneg hc.le).mpr (fun v => ?_)⟩
  · rw [hnorm,div_le_iff₀ hp]
    exact (hb v).2
  · rw [Pi.inv_apply,norm_inv,hnorm,inv_div,div_le_iff₀ (norm_pos_iff.mpr (emb_ne_zero ha₀ v)),mul_comm]
    exact (div_le_iff₀ hc).mp (hb v).1


theorem relative_transfer (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {d : Ideal (𝓞 K)}, d ≠ 0 →
      ∀ {I V : (Ideal (𝓞 K))⁰}, IsCoprime V.val d →
      ∀ {g : Ideal (𝓞 K) → 𝓞 K}, HasGenerators (I*V) g →
      ∀ r : ↥I.val, IsCoprime (quotientIdeal I r) d →
      ∃ (J : (Ideal (𝓞 K))⁰) (g' : Ideal (𝓞 K) → 𝓞 K) (r' : (𝓞 K ⧸ d)ˣ) (a : 𝓞 K),
        ClassGroup.mk0 J = ClassGroup.mk0 (I*V) ∧ IsCoprime J.val d ∧ HasGenerators J g' ∧
        (∀ {F : Arch K → ℂ} {R : ℝ}, 0 ≤ R → ShellWeight F R → ShellWeight (shiftWeight a F) (C*R)) ∧
        ∀ N : ℕ, ∀ D ∈ classBall (I*V) N, ∀ F : Arch K → ℂ,
          orbitSum (shiftWeight a F) (g' D) = orbitSum F (g D) ∧
          orbitResidue r' (shiftWeight a F) (g' D) = relativeResidue I d r F (g D) := by
  obtain ⟨C,hC,hbound⟩ := balanced_shift K
  refine ⟨C,hC,?_⟩
  intro d hd I V hc g hg r hr
  obtain ⟨J,hJ,hcop⟩ := ClassGroup.exists_mk0_eq_and_isCoprime (ClassGroup.mk0 I) hd
  obtain ⟨a,ha₀,ha,h₁,h₂⟩ := hbound I J hJ
  obtain ⟨r',hr'⟩ := (transport_unit I J ha hcop r).mpr hr
  refine ⟨J*V,fun D => transportValue I J ha (g D),r',a,by rw [map_mul,map_mul,hJ],
    hcop.mul_left hc,transport_generators I J ha hJ hg,
    fun hR hf => shell_shift ha₀ hC h₁ h₂ hR hf,fun N D hD F => ?_⟩
  obtain ⟨hn,he⟩ := hg.on_ball hD
  have hx := generator_mem I he
  exact ⟨transport_orbit I J ha ha₀ hx hn,transport_residue I J ha ha₀ hcop r hr' hx hn⟩

theorem relative_ball_transfer (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {d : Ideal (𝓞 K)}, d ≠ 0 →
      ∀ {I V : (Ideal (𝓞 K))⁰}, IsCoprime V.val d →
      ∀ {g : Ideal (𝓞 K) → 𝓞 K}, HasGenerators (I*V) g →
      ∀ r : ↥I.val, IsCoprime (quotientIdeal I r) d →
      ∀ (F : Arch K → ℂ) {R : ℝ}, 0 ≤ R → ShellWeight F R →
      ∃ (J : (Ideal (𝓞 K))⁰) (g' : Ideal (𝓞 K) → 𝓞 K) (r' : (𝓞 K ⧸ d)ˣ) (F' : Arch K → ℂ),
        IsCoprime J.val d ∧ HasGenerators J g' ∧ ShellWeight F' (C*R) ∧
        ∀ (N : ℕ) (W : Ideal (𝓞 K) → ℂ),
          (∑ D ∈ classBall (I*V) N, W D * relativeResidue I d r F (g D)) =
            (∑ D ∈ classBall J N, W D * orbitResidue r' F' (g' D)) ∧
          (∑ D ∈ classBall (I*V) N, W D * orbitSum F (g D)) =
            (∑ D ∈ classBall J N, W D * orbitSum F' (g' D)) := by
  obtain ⟨C,hC,ht⟩ := relative_transfer K
  refine ⟨C,hC,?_⟩
  intro d hd I V hc g hg r hr F R hR hF
  obtain ⟨J,g',r',a,hJ,hcop,hg',hf,he⟩ := ht hd hc hg r hr
  refine ⟨J,g',r',shiftWeight a F,hcop,hg',hf hR hF,fun N W => ?_⟩
  have hs : classBall J N = classBall (I*V) N := by simp only [classBall,hJ]
  rw [hs]
  exact ⟨sum_congr rfl (fun D hD => by rw [(he N D hD F).2]),
    sum_congr rfl (fun D hD => by rw [(he N D hD F).1])⟩

end
end MaynardMixedModes

namespace MaynardMixedModes

open NumberField CMGold Finset Filter MaynardClassOrbit MaynardComplexSift
open MaynardTruncated MaynardQuantitativeBrun
open scoped Classical nonZeroDivisors

noncomputable section

variable {K : Type} [Field K] [NumberField K] {d : Ideal (𝓞 K)} {I V : (Ideal (𝓞 K))⁰}
  {F : Arch K → ℂ} {g : Ideal (𝓞 K) → 𝓞 K}

theorem relative_polylog_transfer (K : Type) [Field K] [NumberField K] (B : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ {d : Ideal (𝓞 K)}, d ≠ 0 → (d.absNorm:ℝ) ≤ (Real.log H)^B →
      ∀ {I V : (Ideal (𝓞 K))⁰}, IsCoprime V.val d →
      ∀ {g : Ideal (𝓞 K) → 𝓞 K}, HasGenerators (I*V) g →
      ∀ (r : ↥I.val), IsCoprime (quotientIdeal I r) d →
      ∀ F : Arch K → ℂ, ShellWeight F ((Real.log H)^B) →
      (d.absNorm:ℝ) ≤ (Real.log H)^(B+1) ∧
      ∃ (J : (Ideal (𝓞 K))⁰) (g' : Ideal (𝓞 K) → 𝓞 K) (r' : (𝓞 K ⧸ d)ˣ) (F' : Arch K → ℂ),
        ClassGroup.mk0 J = ClassGroup.mk0 (I*V) ∧ IsCoprime J.val d ∧ HasGenerators J g' ∧
        ShellWeight F' ((Real.log H)^(B+1)) ∧ (∀ M : ℝ, (∀ x, ‖F x‖ ≤ M) → ∀ x, ‖F' x‖ ≤ M) ∧
        ∀ N : ℕ, ∀ D ∈ classBall (I*V) N,
          orbitSum F' (g' D) = orbitSum F (g D) ∧
          orbitResidue r' F' (g' D) = relativeResidue I d r F (g D) := by
  obtain ⟨C,hC,ht⟩ := relative_transfer K
  have hl : Tendsto (fun H : ℕ => Real.log H) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hl.eventually_ge_atTop C] with H hlog
  intro d hd hn I V hc g hg r hr F hF
  obtain ⟨J,g',r',a,hJ,hcop,hg',hf,he⟩ := ht hd hc hg r hr
  have hl1 := hC.trans hlog
  have hl0 := zero_lt_one.trans_le hl1
  have hB' : C*(Real.log H)^B ≤ (Real.log H)^(B+1) := by
    rw [Real.rpow_add_one hl0.ne',mul_comm C]
    exact mul_le_mul_of_nonneg_left hlog (by positivity)
  exact ⟨hn.trans (Real.rpow_le_rpow_of_exponent_le hl1 (le_add_of_nonneg_right zero_le_one)),
    J,g',r',shiftWeight a F,hJ,hcop,hg',(hf (by positivity) hF).mono hB',
    fun _ h x => h _,fun N D hD => he N D hD F⟩

theorem relative_vm_orbit_uniform (K : Type) [Field K] [NumberField K]
    (a : ℝ) (ha : 0 < a) (A B : ℝ) (hA : 0 < A) (hB : 0 ≤ B) :
    ∀ᶠ H : ℕ in atTop, ∀ X : ℝ, (H:ℝ)^a ≤ X → ∀ d : Ideal (𝓞 K), d ≠ 0 →
      (d.absNorm:ℝ) ≤ (Real.log H)^B → ∀ {I V : (Ideal (𝓞 K))⁰}, IsCoprime V.val d →
      ∀ {g : Ideal (𝓞 K) → 𝓞 K}, HasGenerators (I*V) g →
      ∀ (r : ↥I.val), IsCoprime (quotientIdeal I r) d →
      ∀ F : Arch K → ℂ, ShellWeight F ((Real.log H)^B) →
      ‖(∑ D ∈ classBall (I*V) ⌊X⌋₊, (vm D:ℂ) * relativeResidue I d r F (g D)) -
        primeFactor d * ∑ D ∈ classBall (I*V) ⌊X⌋₊, orbitSum F (g D)‖ ≤ X/(Real.log H)^A := by
  filter_upwards [relative_polylog_transfer K B,
    vm_orbit_uniform K a ha A (B+1) hA (by positivity)] with H ht hv
  intro X hX d hd hn I V hc g hg r hr F hF
  obtain ⟨hn',J,g',r',F',hJ,hcop,hg',hf,_,he⟩ := ht hd hn hc hg r hr F hF
  have h := hv X hX d hd hn' hcop hg' r' F' hf
  have hs : classBall J ⌊X⌋₊ = classBall (I*V) ⌊X⌋₊ := by simp only [classBall,hJ]
  rw [hs,sum_congr rfl (fun D hD => congrArg ((vm D:ℂ) * ·) (he _ D hD).2),
    sum_congr rfl (fun D hD => (he _ D hD).1)] at h
  exact h

theorem relative_rough_orbit_discrepancy (K : Type) [Field K] [NumberField K]
    (a : ℝ) (ha : 0 < a) (A B : ℝ) (hA : 0 < A) (hB : 0 ≤ B) :
    ∃ κ₀ C₀ : ℝ, 0 < κ₀ ∧ 0 < C₀ ∧ ∀ κ C : ℝ, 0 < κ → κ ≤ κ₀ → C₀ ≤ C →
      ∀ᶠ H : ℕ in atTop, ∀ X : ℝ, (H:ℝ)^a ≤ X →
      ∀ {d : Ideal (𝓞 K)}, d ≠ 0 → (d.absNorm:ℝ) ≤ (Real.log H)^B →
      ∀ {I V : (Ideal (𝓞 K))⁰}, IsCoprime V.val d →
      ∀ {g : Ideal (𝓞 K) → 𝓞 K}, HasGenerators (I*V) g →
      ∀ (r : ↥I.val), IsCoprime (quotientIdeal I r) d →
      ∀ F : Arch K → ℂ, ShellWeight F ((Real.log H)^B) →
      let z := cutoff κ C H
      ‖(∑ D ∈ classBall (I*V) ⌊X⌋₊, (roughWeight z D:ℂ) * relativeResidue I d r F (g D)) -
        (idealProduct K z:ℂ)/(Nat.card (𝓞 K ⧸ d)ˣ:ℂ) *
          ∑ D ∈ classBall (I*V) ⌊X⌋₊, orbitSum F (g D)‖ ≤ X/(Real.log H)^A := by
  obtain ⟨κ₀,C₀,hκ₀,hC₀,hv⟩ := rough_orbit_discrepancy K a ha A (B+1) hA (by positivity)
  refine ⟨κ₀,C₀,hκ₀,hC₀,fun κ C hκ hκ' hC => ?_⟩
  filter_upwards [relative_polylog_transfer K B,hv κ C hκ hκ' hC] with H ht hw
  intro X hX d hd hn I V hc g hg r hr F hF z
  obtain ⟨hn',J,g',r',F',hJ,hcop,hg',hf,_,he⟩ := ht hd hn hc hg r hr F hF
  have h := hw X hX hd hn' hcop hg' r' F' hf
  dsimp only at h
  have hs : classBall J ⌊X⌋₊ = classBall (I*V) ⌊X⌋₊ := by simp only [classBall,hJ]
  rw [hs,sum_congr rfl (fun D hD => congrArg ((roughWeight z D:ℂ) * ·) (he _ D hD).2),
    sum_congr rfl (fun D hD => (he _ D hD).1)] at h
  exact h

end
end MaynardMixedModes

namespace MaynardMixedModes

open NumberField CMGold MaynardFiniteRay MaynardClassPower MaynardClassChar MaynardClassOrbit
open Filter Finset
open scoped Classical nonZeroDivisors
noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem class_ball_mass (K : Type) [Field K] [NumberField K] :
    ∃ D : ℝ, 0 < D ∧ ∀ X : ℝ, 1 ≤ X → ∀ J : (Ideal (𝓞 K))⁰,
      ((classBall J ⌊X⌋₊).card:ℝ) ≤ D*X := by
  obtain ⟨C,hC,h⟩ := class_count_power K
  have hD := classDensity_pos K
  have hC0 := zero_lt_one.trans_le hC
  refine ⟨C+classDensity K,by positivity,fun X hx J => ?_⟩
  have hp : X^(1-saving K) ≤ X :=
    (Real.rpow_le_rpow_of_exponent_le hx (sub_le_self _ (saving_bounds K).1.le)).trans_eq
      (Real.rpow_one _)
  have h' := (le_abs_self _).trans ((h X hx J).trans (mul_le_mul_of_nonneg_left hp hC0.le))
  linarith only [h']

private theorem profile_aggregate {ι α : Type} (S : Finset ι) (D : Finset α)
    (f : ι → ℂ) (c m : α → ℂ) (p : α → ι → ℂ) (X : ℝ) {U T V E : ℝ}
    (hU : (S.card:ℝ) ≤ U) (hT : 0 ≤ T) (hE : 0 ≤ E)
    (hc : ∀ j, ‖c j‖ ≤ T)
    (hp : ∀ j ∈ D, c j ≠ 0 → ‖(∑ i ∈ S, p j i) - (X:ℂ)*m j‖ ≤ V)
    (hV : 0 ≤ V)
    (he : ∀ i ∈ S, ‖f i - ∑ j ∈ D, c j*p j i‖ ≤ E) :
    ‖(∑ i ∈ S, f i) - (X:ℂ)*∑ j ∈ D, c j*m j‖ ≤ U*E+D.card*T*V := by
  let P (i : ι) := ∑ j ∈ D, c j*p j i
  have h₁ : ‖(∑ i ∈ S, f i) - ∑ i ∈ S, P i‖ ≤ U*E := by
    rw [←sum_sub_distrib]
    apply (norm_sum_le_of_le _ he).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hU hE
  apply (norm_sub_le_norm_sub_add_norm_sub _ (∑ i ∈ S, P i) _).trans
  apply add_le_add h₁
  simp only [P]
  rw [sum_comm,mul_sum,← sum_sub_distrib,mul_assoc _ T,←nsmul_eq_mul,←sum_const]
  apply norm_sum_le_of_le
  intro j hj
  rw [←mul_sum,mul_left_comm (X:ℂ),←mul_sub,norm_mul]
  by_cases hz : c j = 0
  · rw [hz,norm_zero,zero_mul]; positivity
  exact mul_le_mul (hc j) (hp j hj hz) (norm_nonneg _) hT

private theorem plain_mode_uniform (K : Type) [Field K] [NumberField K]
    (a : ℝ) (ha : 0 < a) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℕ in atTop, ∀ X : ℝ, (H:ℝ)^a ≤ X →
      ∀ {ψ : Arch K → ℂ} {L : ℝ}, GoodMode ψ L → L ≤ (Real.log H)^B →
      (∀ u : (𝓞 K)ˣ, ψ (emb (u:𝓞 K)) = 1) →
      ∀ {J : (Ideal (𝓞 K))⁰} {g : Ideal (𝓞 K) → 𝓞 K}, HasGenerators J g →
      ‖(∑ I ∈ classBall J ⌊X⌋₊, ψ (emb (g I))) -
        (X:ℂ)*(if TrivialOnLattice ψ then (classDensity K:ℂ) else 0)‖ ≤ C*X/(Real.log H)^A := by
  obtain ⟨C,hC,h⟩ := plain_mode_log K (2*A) (2*B)
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.mp h
  have ht := (tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨C,hC,?_⟩
  filter_upwards [polylog_range ha,ht.eventually_ge_atTop X₀,eventually_gt_atTop (1:ℕ)]
    with H hpoly hH hh
  intro X hx ψ L hψ hL hu J g hg
  obtain ⟨hX,hp⟩ := hpoly X hx
  have h0 := zero_lt_one.trans hX
  have hlog := Real.log_pos (show 1 < (H:ℝ) by exact_mod_cast hh)
  have h' := hX₀ X (hH.trans hx) hψ (hL.trans (hp B hB)) hu hg
  rw [mul_ite,mul_zero,← Complex.ofReal_mul]
  exact h'.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (hp A hA))

theorem profile_common_main (K : Type) [Field K] [NumberField K]
    (a : ℝ) (ha : 0 < a) (A B : ℝ) (hA : 0 < A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℕ in atTop, ∀ F : Arch K → ℂ,
      ArchProfile (1:MulChar (𝓞 K ⧸ (1:Ideal (𝓞 K))) ℂ) F ((Real.log H)^B) →
      ∃ m : ℂ, ∀ X : ℝ, (H:ℝ)^a ≤ X →
      ∀ {J : (Ideal (𝓞 K))⁰} {g : Ideal (𝓞 K) → 𝓞 K}, HasGenerators J g →
      ‖(∑ I ∈ classBall J ⌊X⌋₊, F (emb (g I))) - (X:ℂ)*m‖ ≤ C*X/(Real.log H)^A := by
  obtain ⟨C,hC,hmass⟩ := class_ball_mass K
  obtain ⟨U,hU,happrox⟩ := MaynardMixedModes.exists_mode_approx K
  obtain ⟨W,hW,hgood⟩ := idealMode_good K
  let L := 2*(A+B)+1
  have hL : 0 < L := by unfold L; positivity
  let S := L * Fintype.card (DIdx K)
  have hS : 0 ≤ S := by unfold S; positivity
  obtain ⟨V,hV,hmode⟩ := plain_mode_uniform K a ha (S+B+A) (L+1) (by positivity) (by positivity)
  have hU0 := zero_lt_one.trans_le hU
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨2*C*U+V,by positivity,?_⟩
  filter_upwards [hmode,polylog_range ha,hlog.eventually_ge_atTop 5,hlog.eventually_ge_atTop W]
    with H hH hpoly hl hw
  intro F hF
  let ℓ := Real.log H
  change 5 ≤ ℓ at hl
  change W ≤ ℓ at hw
  have hℓ : 0 < ℓ := by linarith
  let M := ⌈(ℓ^(A+B))^2⌉₊
  obtain ⟨hM,hM',hcard,hfreq⟩ := freq_budget (ι:=DIdx K) hl hA hB
  have hMN : 0 < (M:ℝ) := Nat.cast_pos.mpr hM
  let χ := (1:MulChar (𝓞 K ⧸ (1:Ideal (𝓞 K))) ℂ)
  obtain ⟨c,hc,hcompat,herr⟩ := happrox one_ne_zero χ F (ℓ^B) (ℓ^B)
    (by positivity) (by positivity) hF.bound hF.scale hF.unit hF.lip M hM
  let m (j : DIdx K → ℤ) : ℂ :=
    if TrivialOnLattice (idealMode χ j) then (classDensity K:ℂ) else 0
  refine ⟨∑ j ∈ freqBox (DIdx K) M,c j*m j,?_⟩
  intro X hx J g hg
  have hx0 := zero_lt_one.trans (hpoly X hx).1
  refine (profile_aggregate (classBall J ⌊X⌋₊) (freqBox (DIdx K) M)
    (fun I => F (emb (g I))) c m (fun j I => idealMode χ j (emb (g I))) X
    (V:=V*X/ℓ^(S+B+A)) (E:=U*(ℓ^B+ℓ^B)/Real.sqrt M)
    (hmass _ (hpoly X hx).1.le J) (by positivity) (by positivity) hc ?_ (by positivity)
    (fun _ hi => herr _ (emb_ne_zero (hg.on_ball hi).1))).trans
      (balance hx0.le hℓ hC hU0 hV hM' hcard)
  intro j hj hne
  have hcomp : Compatible χ j := by_contra fun h => hne (hcompat j h)
  have hu (u : (𝓞 K)ˣ) : idealMode χ j (emb (u:𝓞 K)) = 1 := by
    have ht := hcomp u
    change (1:MulChar (𝓞 K ⧸ (1:Ideal (𝓞 K))) ℂ) (Ideal.Quotient.mk _ u) * _ = 1 at ht
    rwa [MulChar.one_apply (u.isUnit.map _),one_mul] at ht
  have hLip : W*(‖fun i => (j i:ℝ)‖+1) ≤ ℓ^(L+1) := by
    rw [Real.rpow_add_one hℓ.ne',mul_comm (ℓ^L)]
    exact mul_le_mul hw (hfreq _ hj) (by positivity) hℓ.le
  exact hH X hx (hgood χ j) hLip hu hg

theorem orbit_common_main (K : Type) [Field K] [NumberField K]
    (a : ℝ) (ha : 0 < a) (A B : ℝ) (hA : 0 < A) (hB : 0 ≤ B) :
    ∀ᶠ H : ℕ in atTop, ∀ F : Arch K → ℂ, ShellWeight F ((Real.log H)^B) →
      ∃ m : ℂ, ∀ X : ℝ, (H:ℝ)^a ≤ X →
      ∀ {J : (Ideal (𝓞 K))⁰} {g : Ideal (𝓞 K) → 𝓞 K}, HasGenerators J g →
      ‖(∑ I ∈ classBall J ⌊X⌋₊, orbitSum F (g I)) - (X:ℂ)*m‖ ≤ X/(Real.log H)^A := by
  obtain ⟨D,M,hD,hp⟩ := profile_regular K
  obtain ⟨C,hC,h⟩ := profile_common_main K a ha (A+1) (1+B*M) (by positivity) (by positivity)
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h,polylog_range ha,ht.eventually_ge_atTop D,ht.eventually_ge_atTop C]
    with H hh hr hD' hC'
  intro F hF
  change D ≤ Real.log H at hD'
  change C ≤ Real.log H at hC'
  have hl := hD.trans hD'
  have hl0 := zero_lt_one.trans_le hl
  let χ := (1:MulChar (𝓞 K ⧸ (1:Ideal (𝓞 K))) ℂ)
  obtain ⟨hb,hlip⟩ := hp one_ne_zero χ F (Real.one_le_rpow hl hB) hF.support hF.bound hF.lip
  have hconst : D*((Real.log H)^B)^M ≤ (Real.log H)^(1+B*M) := by
    rw [Real.rpow_add hl0,Real.rpow_one,Real.rpow_mul_natCast hl0.le]
    exact mul_le_mul_of_nonneg_right hD' (by positivity)
  have hprof : ArchProfile χ (profile χ F) ((Real.log H)^(1+B*M)) :=
    ⟨fun s hs => (hb s hs).trans hconst,profile_scale χ F,profile_unit χ F,
     fun s t hs ht => (hlip s t hs ht).trans (mul_le_mul_of_nonneg_right hconst (norm_nonneg _))⟩
  obtain ⟨m,hm⟩ := hh _ hprof
  refine ⟨m,?_⟩
  intro X hx J g hg
  have he := hm X hx hg
  simp only [χ,profile_trivial] at he
  apply he.trans
  have hx0 := zero_lt_one.trans (hr X hx).1
  rw [Real.rpow_add_one hl0.ne',div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hC' (by positivity : 0 ≤ X*(Real.log H)^A)]

theorem orbit_window_main (K : Type) [Field K] [NumberField K]
    (a : ℝ) (ha : 0 < a) (A B : ℝ) (hA : 0 < A) (hB : 0 ≤ B) :
    ∀ᶠ H : ℕ in atTop, ∀ F : Arch K → ℂ, ShellWeight F ((Real.log H)^B) →
      ∃ m : ℂ, ∀ X Y : ℝ, (H:ℝ)^a ≤ X → X ≤ Y →
      ∀ {J : (Ideal (𝓞 K))⁰} {g : Ideal (𝓞 K) → 𝓞 K}, HasGenerators J g →
      ‖(∑ I ∈ classWindow J X Y, orbitSum F (g I)) - ((Y-X:ℝ):ℂ)*m‖ ≤ Y/(Real.log H)^A := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [orbit_common_main K a ha (A+1) B (by positivity) hB,
    ht.eventually_ge_atTop 2,polylog_range ha] with H hh hlog hpoly
  intro F hF
  obtain ⟨m,hm⟩ := hh F hF
  refine ⟨m,?_⟩
  intro X Y hx hxy J g hg
  have he := hm X hx hg
  have he' := hm Y (hx.trans hxy) hg
  rw [classWindow_sum hxy,Complex.ofReal_sub,sub_mul,sub_sub_sub_comm]
  apply (norm_sub_le _ _).trans
  apply (add_le_add he' he).trans
  have hy := zero_lt_one.trans ((hpoly X hx).1.trans_le hxy)
  change 2 ≤ Real.log H at hlog
  have hl : 0 < Real.log H := by linarith
  rw [←add_div,Real.rpow_add_one hl.ne',←div_div,div_le_iff₀ hl,
    div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (by linarith only [hxy,mul_le_mul_of_nonneg_left hlog hy.le]) (by positivity)

theorem orbit_window_comparison (K : Type) [Field K] [NumberField K]
    (a : ℝ) (ha : 0 < a) (A B : ℝ) (hA : 0 < A) (hB : 0 ≤ B) :
    ∀ᶠ H : ℕ in atTop, ∀ X Y : ℝ, (H:ℝ)^a ≤ X → X ≤ Y → Y ≤ 2*X →
      ∀ D : ℝ, 1 ≤ D → ∀ {J I : (Ideal (𝓞 K))⁰} {g f : Ideal (𝓞 K) → 𝓞 K},
      HasGenerators J g → HasGenerators I f →
      ∀ F : Arch K → ℂ, ShellWeight F ((Real.log H)^B) →
      ‖(∑ P ∈ classWindow J X Y, orbitSum F (g P)) -
        (D:ℂ)⁻¹ * ∑ Q ∈ classWindow I (X*D) (Y*D), orbitSum F (f Q)‖ ≤ X/(Real.log H)^A := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [orbit_window_main K a ha (A+1) B (by positivity) hB,
    ht.eventually_ge_atTop 4,polylog_range ha] with H hh hlog hpoly
  intro X Y hx hxy hy D hD J I g f hg hf F hF
  obtain ⟨m,hm⟩ := hh F hF
  have hx0 := zero_lt_one.trans (hpoly X hx).1
  have hd := zero_lt_one.trans_le hD
  have hb := hm X Y hx hxy hg
  have hc := hm (X*D) (Y*D) (hx.trans (le_mul_of_one_le_right hx0.le hD))
    (mul_le_mul_of_nonneg_right hxy hd.le) hf
  let S := ∑ Q ∈ classWindow I (X*D) (Y*D), orbitSum F (f Q)
  have hne := Complex.ofReal_ne_zero.mpr hd.ne'
  have he : ‖(D:ℂ)⁻¹*S-((Y-X:ℝ):ℂ)*m‖ ≤ Y/(Real.log H)^(A+1) := by
    rw [show (D:ℂ)⁻¹*S-((Y-X:ℝ):ℂ)*m =
      (D:ℂ)⁻¹*(S-((Y*D-X*D:ℝ):ℂ)*m) by push_cast;field_simp,
      norm_mul,norm_inv,Complex.norm_of_nonneg hd.le]
    exact (mul_le_mul_of_nonneg_left hc (inv_pos.mpr hd).le).trans_eq
      (by rw [←mul_div_assoc,mul_comm Y D,inv_mul_cancel_left₀ hd.ne'])
  apply (norm_sub_le_norm_sub_add_norm_sub _ (((Y-X:ℝ):ℂ)*m) _).trans
  rw [norm_sub_rev (_ * m)]
  apply (add_le_add hb he).trans
  change 4 ≤ Real.log H at hlog
  have hl : 0 < Real.log H := by linarith
  rw [←add_div,Real.rpow_add_one hl.ne',←div_div,div_le_iff₀ hl,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (by linarith only [hy,mul_le_mul_of_nonneg_left hlog hx0.le]) (by positivity)

end
end MaynardMixedModes

namespace MaynardMixedModes

open NumberField CMGold MaynardFiniteRay MaynardClassPower MaynardClassOrbit Filter Finset
open scoped Classical nonZeroDivisors
noncomputable section

theorem narrow_width (D : ℝ) (hD : 0 < D) {H : ℕ} (hH : 1 ≤ Real.log H) :
    0 < (Real.log H)^(-D) ∧ (Real.log H)^(-D) ≤ 1 := by
  have hp := zero_lt_one.trans_le hH
  exact ⟨by positivity,(Real.rpow_le_rpow_of_exponent_le hH (neg_nonpos.mpr hD.le)).trans_eq
    (Real.rpow_zero _)⟩

theorem narrow_card (K : Type) [Field K] [NumberField K]
    (a : ℝ) (ha : 0 < a) (D : ℝ) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℕ in atTop, ∀ X : ℝ, (H:ℝ)^a ≤ X →
      ∀ J : (Ideal (𝓞 K))⁰, let w : ℝ := (Real.log H)^(-D)
      ((classWindow J X (X*(1+w))).card:ℝ) ≤ C*w*X := by
  obtain ⟨C,hC,h⟩ := class_count_log K (2*D)
  have hc := classDensity_pos K
  have ht := (tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.mp h
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨classDensity K+3*C,by positivity,?_⟩
  filter_upwards [ht.eventually_ge_atTop X₀,polylog_range ha,hlog.eventually_ge_atTop 1]
    with H hh hpoly hl
  intro X hx J w
  change 1 ≤ Real.log H at hl
  have hp := zero_lt_one.trans_le hl
  obtain ⟨hw,hw'⟩ := narrow_width D hD hl
  have hx0 := zero_lt_one.trans (hpoly X hx).1
  let Y := X*(1+w)
  have hxy : X ≤ Y := le_mul_of_one_le_right hx0.le (le_add_of_nonneg_right hw.le)
  have hy : Y ≤ 2*X := by unfold Y;dsimp only [w];nlinarith only [hw',hx0]
  have he (t : ℝ) (ht : X ≤ t) :
      |((classBall J ⌊t⌋₊).card:ℝ)-t*classDensity K| ≤ C*t*w := by
    have ht0 := hx0.trans_le ht
    have h' := hX₀ t ((hh.trans hx).trans ht) J
    unfold w
    rw [Real.rpow_neg hp.le,←div_eq_mul_inv]
    exact h'.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      ((hpoly t (hx.trans ht)).2 D hD.le))
  have hb := (abs_le.mp (he X le_rfl)).1
  have hy' := (abs_le.mp (he Y hxy)).2
  have hsub := classBall_mono J hxy
  rw [classWindow,Finset.card_sdiff_of_subset hsub,Nat.cast_sub (card_le_card hsub)]
  have hmul := mul_le_mul_of_nonneg_left hy (mul_nonneg hC.le (show 0 ≤ w from hw.le))
  unfold Y at hy' hmul
  linarith only [hb,hy',hmul]

theorem orbit_log_small (K : Type) [Field K] [NumberField K]
    (a : ℝ) (ha : 0 < a) (B : ℝ) (hB : 0 ≤ B) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, ∀ X : ℝ, (H:ℝ)^a ≤ X →
      ∀ {d : Ideal (𝓞 K)}, d ≠ 0 → ∀ u : (𝓞 K ⧸ d)ˣ,
      ∀ {F : Arch K → ℂ}, ShellWeight F ((Real.log H)^B) → (∀ x, ‖F x‖ ≤ 1) →
      ∀ {z : 𝓞 K}, z ≠ 0 →
      ‖orbitSum F z‖ ≤ ε*Real.log X ∧ ‖orbitResidue u F z‖ ≤ ε*Real.log X := by
  obtain ⟨C,hC,h⟩ := orbit_unit_bound K
  have hC0 := zero_lt_one.trans_le hC
  let M := C*(1+B)^deg K
  have hM : 0 < M := by unfold M;positivity
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ht := (isLittleO_log_rpow_rpow_atTop (deg K:ℝ) zero_lt_one).tendsto_div_nhds_zero.comp hlog
  filter_upwards [ht.eventually_le_const (show 0 < ε*a/M by positivity),
    (Real.tendsto_log_atTop.comp hlog).eventually_ge_atTop 1,
    hlog.eventually_ge_atTop 1,eventually_gt_atTop (1:ℕ)] with H hH hL hl hh
  intro X hx d hd u F hF hb z hz
  change (Real.log (Real.log H))^(deg K:ℝ)/(Real.log H)^(1:ℝ) ≤ ε*a/M at hH
  change 1 ≤ Real.log (Real.log H) at hL
  change 1 ≤ Real.log H at hl
  have h₁ := zero_lt_one.trans_le hl
  have h₂ := zero_lt_one.trans_le hL
  have h₀ : 0 < (H:ℝ) := by exact_mod_cast zero_lt_one.trans hh
  have hx' : a*Real.log H ≤ Real.log X := by
    simpa only [Real.log_rpow h₀] using Real.log_le_log (Real.rpow_pos_of_pos h₀ _) hx
  rw [Real.rpow_natCast,Real.rpow_one,div_le_div_iff₀ h₁ hM] at hH
  have hS : C*(1+Real.log ((Real.log H)^B))^deg K ≤ ε*Real.log X := by
    rw [Real.log_rpow h₁]
    calc
      _ ≤ C * ((1+B)*Real.log (Real.log H))^deg K :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (by linarith only [hL]) _) hC0.le
      _ = (Real.log (Real.log H))^deg K * M := by unfold M;rw [mul_pow];ring
      _ ≤ ε*a*Real.log H := hH
      _ ≤ _ := by rw [mul_assoc];exact mul_le_mul_of_nonneg_left hx' hε.le
  obtain ⟨h₃,h₄⟩ := h hd u (Real.one_le_rpow hl hB) hF hb hz
  exact ⟨h₃.trans hS,h₄.trans hS⟩

variable {K : Type} [Field K] [NumberField K] {d : Ideal (𝓞 K)}

theorem narrow_log_variation {X w C : ℝ} (hx : 1 < X) (hw : 0 < w) (hC : 0 < C)
    {J : (Ideal (𝓞 K))⁰} {U : Ideal (𝓞 K) → ℂ}
    (hc : ((classWindow J X (X*(1+w))).card:ℝ) ≤ C*w*X)
    (hb : ∀ I ∈ classWindow J X (X*(1+w)), ‖U I‖ ≤ 1/(2*C)*Real.log X) :
    ‖∑ I ∈ classWindow J X (X*(1+w)) with I.absNorm.Prime,
      ((Real.log I.absNorm:ℂ) - (Real.log X:ℂ))*U I‖ ≤ w^2*X*Real.log X/2 := by
  let S := classWindow J X (X*(1+w))
  have hx0 := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  have hterm (I : Ideal (𝓞 K)) (hi : I ∈ S) :
      ‖((Real.log I.absNorm:ℂ) - (Real.log X:ℂ))*U I‖ ≤ w*(1/(2*C)*Real.log X) := by
    obtain ⟨_,hlow,hup⟩ := (mem_classWindow hx0.le (by positivity : 0 ≤ X*(1+w))).mp hi
    rw [norm_mul,←Complex.ofReal_sub,Complex.norm_of_nonneg
      (sub_nonneg.mpr (Real.log_le_log hx0 hlow.le))]
    apply mul_le_mul _ (hb I hi) (norm_nonneg _) hw.le
    have he := Real.log_le_log (hx0.trans hlow) hup
    rw [Real.log_mul hx0.ne' (by positivity)] at he
    linarith only [he,Real.log_le_sub_one_of_pos (by positivity : 0 < 1+w)]
  apply (norm_sum_le_of_le _ (fun I hi => hterm I (mem_filter.mp hi).1)).trans
  rw [sum_const,nsmul_eq_mul]
  have hsub := Nat.cast_le (α:=ℝ) |>.mpr
    (card_le_card (filter_subset (fun I : Ideal (𝓞 K) => I.absNorm.Prime) S))
  exact (mul_le_mul_of_nonneg_right (hsub.trans hc) (by positivity)).trans_eq (by field_simp)

theorem theta_remove_log {J : (Ideal (𝓞 K))⁰} {g : Ideal (𝓞 K) → 𝓞 K}
    (u : (𝓞 K ⧸ d)ˣ) (F : Arch K → ℂ) {X w : ℝ} (hx : 1 < X)
    (he : ‖∑ I ∈ classWindow J X (X*(1+w)), thetaError u F g I‖ ≤ w^2*X*Real.log X/2)
    (hv : ‖∑ I ∈ classWindow J X (X*(1+w)) with I.absNorm.Prime,
      ((Real.log I.absNorm:ℂ) - (Real.log X:ℂ))*orbitResidue u F (g I)‖ ≤ w^2*X*Real.log X/2) :
    ‖(∑ I ∈ classWindow J X (X*(1+w)) with I.absNorm.Prime, orbitResidue u F (g I)) -
      primeFactor d/(Real.log X:ℂ) * ∑ I ∈ classWindow J X (X*(1+w)), orbitSum F (g I)‖ ≤
      w^2*X := by
  have hl := Real.log_pos hx
  have hl' := Complex.ofReal_ne_zero.mpr hl.ne'
  apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hl')).mp
  rw [←norm_mul,mul_sub,←mul_assoc (Real.log X:ℂ) (_/_),
    mul_div_cancel₀ _ hl',Complex.norm_of_nonneg hl.le]
  let S := classWindow J X (X*(1+w))
  let p (I : Ideal (𝓞 K)) := I.absNorm.Prime
  have heq : (Real.log X:ℂ)*(∑ I ∈ S with p I, orbitResidue u F (g I)) -
      primeFactor d * ∑ I ∈ S, orbitSum F (g I) =
      (∑ I ∈ S, thetaError u F g I) - (∑ I ∈ S with p I,
        ((Real.log I.absNorm:ℂ) - (Real.log X:ℂ))*orbitResidue u F (g I)) := by
    simp only [thetaError,sub_mul,sum_sub_distrib]
    rw [←sum_filter (s:=S) (fun I : Ideal (𝓞 K) => I.absNorm.Prime),←mul_sum,←mul_sum]
    unfold p
    ring
  rw [heq]
  exact (norm_sub_le _ _).trans ((add_le_add he hv).trans_eq (by ring))

theorem narrow_prefix_error {X w D ℓ : ℝ} (hx : 1 ≤ Real.log X) (hx0 : 0 < X)
    (hℓ : 6 ≤ ℓ) (hw : w = ℓ^(-D)) (hw' : w ≤ 1) :
    X*(1+w)/ℓ^(2*D+1) + X/ℓ^(2*D+1) ≤ w^2*X*Real.log X/2 := by
  have hl : 0 < ℓ := by linarith
  have he : w^2 = (ℓ^(2*D))⁻¹ := by
    rw [hw,Real.rpow_neg hl.le,inv_pow,mul_comm (2:ℝ),Real.rpow_mul hl.le,Real.rpow_two]
  have he' : w^2*X*Real.log X/2 = (X*Real.log X*ℓ/2) / ℓ^(2*D+1) := by
    rw [he,Real.rpow_add_one hl.ne']
    field_simp
  rw [he',←add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hh : 6 ≤ Real.log X * ℓ := hℓ.trans (le_mul_of_one_le_left hl.le hx)
  linarith only [mul_le_mul_of_nonneg_left hw' hx0.le,mul_le_mul_of_nonneg_left hh hx0.le]

theorem prime_orbit_narrow (K : Type) [Field K] [NumberField K]
    (a : ℝ) (ha : 0 < a) (D B : ℝ) (hD : 0 < D) (hB : 0 ≤ B) :
    ∀ᶠ H : ℕ in atTop, ∀ X : ℝ, (H:ℝ)^a ≤ X → ∀ d : Ideal (𝓞 K), d ≠ 0 →
      (d.absNorm:ℝ) ≤ (Real.log H)^B → ∀ {J : (Ideal (𝓞 K))⁰}, IsCoprime J.val d →
      ∀ {g : Ideal (𝓞 K) → 𝓞 K}, HasGenerators J g →
      ∀ (u : (𝓞 K ⧸ d)ˣ) (F : Arch K → ℂ), ShellWeight F ((Real.log H)^B) →
      (∀ x, ‖F x‖ ≤ 1) → let w : ℝ := (Real.log H)^(-D)
      ‖(∑ I ∈ classWindow J X (X*(1+w)) with I.absNorm.Prime, orbitResidue u F (g I)) -
        primeFactor d/(Real.log X:ℂ) * ∑ I ∈ classWindow J X (X*(1+w)), orbitSum F (g I)‖ ≤
        w^2*X := by
  obtain ⟨C,hC,hcard⟩ := narrow_card K a ha D hD
  have hb := orbit_log_small K a ha B hB (1/(2*C)) (by positivity)
  have he := theta_orbit_uniform K a ha (2*D+1) B (by positivity) hB
  have ht := (tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hcard,hb,he,polylog_range ha,hl.eventually_ge_atTop 6,
    (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 1,eventually_gt_atTop (0:ℕ)]
    with H hc hh he' hp hl' hx' hH
  intro X hx d hd hn J hJ g hg u F hF hFu w
  change 6 ≤ Real.log H at hl'
  have hx1 := (hp X hx).1
  have hx0 := zero_lt_one.trans hx1
  have hX : 1 ≤ Real.log X :=
    hx'.trans (Real.log_le_log (Real.rpow_pos_of_pos (by positivity) _) hx)
  obtain ⟨hw,hw'⟩ := narrow_width D hD (by linarith only [hl'] : 1 ≤ Real.log H)
  have hy : X ≤ X*(1+w) := le_mul_of_one_le_right hx0.le (le_add_of_nonneg_right hw.le)
  apply theta_remove_log u F hx1
  · rw [classWindow_sum hy]
    apply (norm_sub_le _ _).trans
    apply (add_le_add (he' _ (hx.trans hy) d hd hn hJ hg u F hF) (he' _ hx d hd hn hJ hg u F hF)).trans
    exact narrow_prefix_error hX hx0 hl' rfl hw'
  apply narrow_log_variation hx1 hw hC (hc X hx J)
  intro I hi
  exact (hh X hx hd u hF hFu (hg.on_ball (Finset.mem_sdiff.mp hi).1).1).2

end
end MaynardMixedModes

namespace MaynardMixedModes

open NumberField CMGold Finset Filter MaynardClassOrbit MaynardComplexSift
open MaynardTruncated MaynardQuantitativeBrun
open scoped Classical nonZeroDivisors

noncomputable section

theorem relative_rough_orbit_window (K : Type) [Field K] [NumberField K]
    (a : ℝ) (ha : 0 < a) (A B : ℝ) (hA : 0 < A) (hB : 0 ≤ B) :
    ∃ κ₀ C₀ : ℝ, 0 < κ₀ ∧ 0 < C₀ ∧ ∀ κ C : ℝ, 0 < κ → κ ≤ κ₀ → C₀ ≤ C →
      ∀ᶠ H : ℕ in atTop, ∀ X Y : ℝ, (H:ℝ)^a ≤ X → X ≤ Y → Y ≤ 2*X →
      ∀ {d : Ideal (𝓞 K)}, d ≠ 0 → (d.absNorm:ℝ) ≤ (Real.log H)^B →
      ∀ {I V : (Ideal (𝓞 K))⁰}, IsCoprime V.val d →
      ∀ {g : Ideal (𝓞 K) → 𝓞 K}, HasGenerators (I*V) g →
      ∀ (r : ↥I.val), IsCoprime (quotientIdeal I r) d →
      ∀ F : Arch K → ℂ, ShellWeight F ((Real.log H)^B) →
      let z := cutoff κ C H
      ‖(∑ D ∈ classWindow (I*V) X Y, (roughWeight z D:ℂ) * relativeResidue I d r F (g D)) -
        (idealProduct K z:ℂ)/(Nat.card (𝓞 K ⧸ d)ˣ:ℂ) *
          ∑ D ∈ classWindow (I*V) X Y, orbitSum F (g D)‖ ≤ X/(Real.log H)^A := by
  obtain ⟨κ₀,C₀,hκ₀,hC₀,hv⟩ := relative_rough_orbit_discrepancy K a ha (A+1) B (by positivity) hB
  refine ⟨κ₀,C₀,hκ₀,hC₀,fun κ C hκ hκ' hC => ?_⟩
  have hl : Tendsto (fun H : ℕ => Real.log H) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hv κ C hκ hκ' hC,hl.eventually_ge_atTop 3] with H hw hlog
  intro X Y hX hXY hY d hd hn I V hc g hg r hr F hF z
  have h₁ := hw X hX hd hn hc hg r hr F hF
  have h₂ := hw Y (hX.trans hXY) hd hn hc hg r hr F hF
  have hx := (Real.rpow_nonneg (Nat.cast_nonneg H) a).trans hX
  have hp : 0 < Real.log H := by linarith
  rw [classWindow_sum hXY,classWindow_sum hXY,mul_sub,sub_sub_sub_comm]
  apply (norm_sub_le _ _).trans
  apply (add_le_add h₂ h₁).trans
  rw [←add_div,Real.rpow_add_one hp.ne',←div_div,div_le_iff₀ hp,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith only [hY,mul_le_mul_of_nonneg_left hlog hx])
    (by positivity)

theorem relative_rough_orbit_narrow (K : Type) [Field K] [NumberField K]
    (a : ℝ) (ha : 0 < a) (D B : ℝ) (hD : 0 < D) (hB : 0 ≤ B) :
    ∃ κ₀ C₀ : ℝ, 0 < κ₀ ∧ 0 < C₀ ∧ ∀ κ C : ℝ, 0 < κ → κ ≤ κ₀ → C₀ ≤ C →
      ∀ᶠ H : ℕ in atTop, ∀ X : ℝ, (H:ℝ)^a ≤ X →
      ∀ {d : Ideal (𝓞 K)}, d ≠ 0 → (d.absNorm:ℝ) ≤ (Real.log H)^B →
      ∀ {I V : (Ideal (𝓞 K))⁰}, IsCoprime V.val d →
      ∀ {g : Ideal (𝓞 K) → 𝓞 K}, HasGenerators (I*V) g →
      ∀ (r : ↥I.val), IsCoprime (quotientIdeal I r) d →
      ∀ F : Arch K → ℂ, ShellWeight F ((Real.log H)^B) →
      let z := cutoff κ C H
      let w : ℝ := (Real.log H)^(-D)
      ‖(∑ N ∈ classWindow (I*V) X (X*(1+w)), (roughWeight z N:ℂ) * relativeResidue I d r F (g N)) -
        (idealProduct K z:ℂ)/(Nat.card (𝓞 K ⧸ d)ˣ:ℂ) *
          ∑ N ∈ classWindow (I*V) X (X*(1+w)), orbitSum F (g N)‖ ≤ w^2*X := by
  obtain ⟨κ₀,C₀,hκ₀,hC₀,hv⟩ := relative_rough_orbit_window K a ha (2*D) B (by positivity) hB
  refine ⟨κ₀,C₀,hκ₀,hC₀,fun κ C hκ hκ' hC => ?_⟩
  have hl : Tendsto (fun H : ℕ => Real.log H) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hv κ C hκ hκ' hC,hl.eventually_ge_atTop 1] with H hw hlog
  intro X hX d hd hn I V hc g hg r hr F hF z w
  have hx := (Real.rpow_nonneg (Nat.cast_nonneg H) a).trans hX
  have hp := zero_lt_one.trans_le hlog
  have hw1 : w ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hlog (neg_nonpos.mpr hD.le)
  have hw0 : 0 < w := Real.rpow_pos_of_pos hp _
  apply (hw X (X*(1+w)) hX (le_mul_of_one_le_right hx (by linarith))
    (by nlinarith) hd hn hc hg r hr F hF).trans_eq
  unfold w
  rw [Real.rpow_neg hp.le,inv_pow,←Real.rpow_mul_natCast hp.le,Nat.cast_ofNat,mul_comm D 2,div_eq_inv_mul]


theorem relative_prime_orbit_window (K : Type) [Field K] [NumberField K]
    (a : ℝ) (ha : 0 < a) (A B : ℝ) (hA : 0 < A) (hB : 0 ≤ B) :
    ∀ᶠ H : ℕ in atTop, ∀ X Y : ℝ, (H:ℝ)^a ≤ X → X ≤ Y →
      ∀ d : Ideal (𝓞 K), d ≠ 0 → (d.absNorm:ℝ) ≤ (Real.log H)^B →
      ∀ {I V : (Ideal (𝓞 K))⁰}, IsCoprime V.val d →
      ∀ {g : Ideal (𝓞 K) → 𝓞 K}, HasGenerators (I*V) g →
      ∀ (r : ↥I.val), IsCoprime (quotientIdeal I r) d →
      ∀ F : Arch K → ℂ, ShellWeight F ((Real.log H)^B) →
      ‖(∑ D ∈ classWindow (I*V) X Y with D.absNorm.Prime, relativeResidue I d r F (g D)) -
        primeFactor d * ∑ D ∈ classWindow (I*V) X Y, orbitSum F (g D)/(Real.log D.absNorm:ℂ)‖ ≤
        Y/(Real.log H)^A := by
  filter_upwards [relative_polylog_transfer K B,
    prime_orbit_window K a ha A (B+1) hA (by positivity)] with H ht hv
  intro X Y hX hXY d hd hn I V hc g hg r hr F hF
  obtain ⟨hn',J,g',r',F',hJ,hcop,hg',hf,_,he⟩ := ht hd hn hc hg r hr F hF
  have h := hv X Y hX hXY d hd hn' hcop hg' r' F' hf
  have hs : classWindow J X Y = classWindow (I*V) X Y := by simp only [classWindow,classBall,hJ]
  have hsum : (∑ D ∈ classWindow (I*V) X Y with D.absNorm.Prime, orbitResidue r' F' (g' D)) =
      ∑ D ∈ classWindow (I*V) X Y with D.absNorm.Prime, relativeResidue I d r F (g D) :=
    sum_congr rfl fun D hD => (he _ D (mem_sdiff.mp (mem_filter.mp hD).1).1).2
  have hmain : (∑ D ∈ classWindow (I*V) X Y, orbitSum F' (g' D)/(Real.log D.absNorm:ℂ)) =
      ∑ D ∈ classWindow (I*V) X Y, orbitSum F (g D)/(Real.log D.absNorm:ℂ) :=
    sum_congr rfl fun D hD => by rw [(he _ D (mem_sdiff.mp hD).1).1]
  rwa [hs,hsum,hmain] at h


theorem relative_prime_orbit_narrow (K : Type) [Field K] [NumberField K]
    (a : ℝ) (ha : 0 < a) (D B : ℝ) (hD : 0 < D) (hB : 0 ≤ B) :
    ∀ᶠ H : ℕ in atTop, ∀ X : ℝ, (H:ℝ)^a ≤ X → ∀ d : Ideal (𝓞 K), d ≠ 0 →
      (d.absNorm:ℝ) ≤ (Real.log H)^B → ∀ {I V : (Ideal (𝓞 K))⁰}, IsCoprime V.val d →
      ∀ {g : Ideal (𝓞 K) → 𝓞 K}, HasGenerators (I*V) g →
      ∀ (r : ↥I.val), IsCoprime (quotientIdeal I r) d →
      ∀ F : Arch K → ℂ, ShellWeight F ((Real.log H)^B) → (∀ x, ‖F x‖ ≤ 1) →
      let w : ℝ := (Real.log H)^(-D)
      ‖(∑ N ∈ classWindow (I*V) X (X*(1+w)) with N.absNorm.Prime, relativeResidue I d r F (g N)) -
        primeFactor d/(Real.log X:ℂ) * ∑ N ∈ classWindow (I*V) X (X*(1+w)), orbitSum F (g N)‖ ≤
        w^2*X := by
  filter_upwards [relative_polylog_transfer K B,
    prime_orbit_narrow K a ha D (B+1) hD (by positivity)] with H ht hv
  intro X hX d hd hn I V hc g hg r hr F hF hb w
  obtain ⟨hn',J,g',r',F',hJ,hcop,hg',hf,hb',he⟩ := ht hd hn hc hg r hr F hF
  have h := hv X hX d hd hn' hcop hg' r' F' hf (hb' 1 hb)
  let Y := X*(1+w)
  have hs : classWindow J X Y = classWindow (I*V) X Y := by simp only [classWindow,classBall,hJ]
  have hsum : (∑ N ∈ classWindow (I*V) X Y with N.absNorm.Prime, orbitResidue r' F' (g' N)) =
      ∑ N ∈ classWindow (I*V) X Y with N.absNorm.Prime, relativeResidue I d r F (g N) :=
    sum_congr rfl fun N hN => (he _ N (mem_sdiff.mp (mem_filter.mp hN).1).1).2
  have hmain : (∑ N ∈ classWindow (I*V) X Y, orbitSum F' (g' N)) =
      ∑ N ∈ classWindow (I*V) X Y, orbitSum F (g N) :=
    sum_congr rfl fun N hN => (he _ N (mem_sdiff.mp hN).1).1
  dsimp only at h
  rwa [hs,hsum,hmain] at h

end
end MaynardMixedModes

namespace MaynardMixedModes

open NumberField CMGold MaynardClassOrbit MaynardQuantitativeBrun Filter Finset
open scoped Classical nonZeroDivisors
noncomputable section

variable {K : Type} [Field K] [NumberField K] {I V : (Ideal (𝓞 K))⁰}
    {f : Ideal (𝓞 K) → 𝓞 K} {d : Ideal (𝓞 K)}

def relativeWeight (I : (Ideal (𝓞 K))⁰) (f : Ideal (𝓞 K) → 𝓞 K)
    (d : Ideal (𝓞 K)) (r : ↥I.val) (F : Arch K → ℂ) (Q : Ideal (𝓞 K)) : ℂ :=
  if idealClass Q = (ClassGroup.mk0 I)⁻¹ then relativeResidue I d r F (f Q) else 0

theorem orbit_natural_bound (K : Type) [Field K] [NumberField K] (B : ℝ) (hB : 0 ≤ B) :
    ∀ᶠ H : ℕ in atTop, ∀ {d : Ideal (𝓞 K)}, d ≠ 0 → ∀ u : (𝓞 K ⧸ d)ˣ,
      ∀ {F : Arch K → ℂ}, ShellWeight F ((Real.log H)^B) → (∀ x, ‖F x‖ ≤ 1) →
      ∀ {z : 𝓞 K}, z ≠ 0 →
      ‖orbitSum F z‖ ≤ Real.log H ∧ ‖orbitResidue u F z‖ ≤ Real.log H := by
  filter_upwards [orbit_log_small K 1 zero_lt_one B hB 1 zero_lt_one] with H hh
  intro d hd u F hF hb z hz
  simpa only [one_mul] using hh H (by rw [Real.rpow_one]) hd u hF hb hz

theorem relative_weight_bound (K : Type) [Field K] [NumberField K] (B : ℝ) (hB : 0 ≤ B) :
    ∀ᶠ H : ℕ in atTop, ∀ {d : Ideal (𝓞 K)}, d ≠ 0 → (d.absNorm:ℝ) ≤ (Real.log H)^B →
      ∀ {I : (Ideal (𝓞 K))⁰} {f : Ideal (𝓞 K) → 𝓞 K}, HasGenerators I f →
      ∀ r : ↥I.val, IsCoprime (quotientIdeal I r) d →
      ∀ F : Arch K → ℂ, ShellWeight F ((Real.log H)^B) → (∀ x, ‖F x‖ ≤ 1) →
      ∀ Q : Ideal (𝓞 K), Q ≠ 0 → ‖relativeWeight I f d r F Q‖ ≤ Real.log H := by
  filter_upwards [relative_polylog_transfer K B,orbit_natural_bound K (B+1) (by positivity),
    eventually_ge_atTop (1:ℕ)] with H ht hv hH
  intro d hd hn I f hf r hr F hF hb Q hQ
  have hf' : HasGenerators (I*1) f := by rwa [mul_one]
  obtain ⟨_,J,g,r',F',hc,_,hg,hF',hFb,he⟩ := ht hd hn (V:=1) isCoprime_one_left hf' r hr F hF
  rw [relativeWeight]
  split
  next hq =>
    have hm : Q ∈ classBall (I*1) Q.absNorm := by
      rw [mul_one]
      exact mem_filter.mpr ⟨mem_idealBall.mpr ⟨hQ,le_rfl⟩,hq⟩
    have hm' : Q ∈ classBall J Q.absNorm := by simpa only [classBall,hc] using hm
    rw [←(he _ Q hm).2]
    exact (hv hd r' hF' (hFb 1 hb) (hg.on_ball hm').1).2
  rw [norm_zero]
  exact Real.log_nonneg (by exact_mod_cast hH)

theorem idealClass_mul_iff (I V : (Ideal (𝓞 K))⁰) {P : Ideal (𝓞 K)} (hP : P ≠ 0) :
    idealClass (P*V.val) = (ClassGroup.mk0 I)⁻¹ ↔ idealClass P = (ClassGroup.mk0 (I*V))⁻¹ := by
  let p : (Ideal (𝓞 K))⁰ := ⟨P,mem_nonZeroDivisors_of_ne_zero hP⟩
  rw [idealClass_eq (mul_ne_zero hP (nonZeroDivisors.coe_ne_zero V)), idealClass_eq hP]
  change ClassGroup.mk0 (p*V) = _ ↔ ClassGroup.mk0 p = _
  rw [map_mul,map_mul,mul_inv,eq_mul_inv_iff_mul_eq]

theorem HasGenerators.mul (hf : HasGenerators I f) (V : (Ideal (𝓞 K))⁰) :
    HasGenerators (I*V) (fun P => f (P*V.val)) := by
  intro P hP hc
  change P * (I.val*V.val) = _
  rw [mul_comm I.val,←mul_assoc]
  exact hf _ (mul_ne_zero hP (nonZeroDivisors.coe_ne_zero V)) ((idealClass_mul_iff I V hP).mpr hc)

end
end MaynardMixedModes

namespace MaynardMixedModes

open NumberField Finset Filter MaynardQuantitativeBrun MaynardBilinear
open scoped Classical nonZeroDivisors

noncomputable section

variable {K : Type} [Field K] [NumberField K] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NumberField K] in
theorem contrast_card (A G : Finset (Ideal (𝓞 K))) (V : Ideal (𝓞 K)) (W : Ideal (𝓞 K) → E)
    {L : ℝ} (hL : 0 ≤ L) (hA : ∀ P ∈ A, ‖W (P*V)‖ ≤ L) (hG : ∀ Q ∈ G, ‖W Q‖ ≤ L) :
    ‖primeContrast A G V W‖ ≤ 2*(A.card:ℝ)*L := by
  have h₁ : ‖∑ P ∈ A, W (P*V)‖ ≤ (A.card:ℝ)*L := by
    apply (norm_sum_le_of_le A hA).trans_eq
    rw [sum_const,nsmul_eq_mul]
  have h₂ : ‖((A.card:ℝ)/G.card) • ∑ Q ∈ G, W Q‖ ≤ (A.card:ℝ)*L := by
    by_cases h : G.card = 0
    · rw [h,Nat.cast_zero,div_zero,zero_smul,norm_zero]
      positivity
    have hg : 0 < (G.card:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    rw [norm_smul_of_nonneg (by positivity : 0 ≤ (A.card:ℝ)/G.card)]
    apply (mul_le_mul_of_nonneg_left (norm_sum_le_of_le G hG) (by positivity : 0 ≤ (A.card:ℝ)/G.card)).trans_eq
    rw [sum_const,nsmul_eq_mul,←mul_assoc,div_mul_cancel₀ _ hg.ne']
  rw [primeContrast,mul_assoc,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add h₁ h₂)

theorem partial_prime_card (K : Type) [Field K] [NumberField K] (a : ℝ) (ha : 0 < a)
    (D : ℝ) (hD : 1 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℕ in atTop, ∀ X : ℝ, (H:ℝ)^a ≤ X →
      let w := (Real.log H)^(-D)
      ∀ A ⊆ primeWindow K X w, (A.card:ℝ)*Real.log H ≤ C*w*X := by
  obtain ⟨M,hM,h⟩ := prime_mesh_count K ha hD
  refine ⟨1/a+M,by positivity,?_⟩
  have hl : Tendsto (fun H : ℕ => Real.log H) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h,hl.eventually_ge_atTop 1,eventually_gt_atTop 0] with H hm ht hH
  intro X hX w A hA
  have ht0 := zero_lt_one.trans_le ht
  have hH0 : 0 < (H:ℝ) := Nat.cast_pos.mpr hH
  have hx0 := (Real.rpow_pos_of_pos hH0 a).trans_le hX
  have hw : 0 < w := Real.rpow_pos_of_pos ht0 _
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hH0 a) hX
  rw [Real.log_rpow hH0] at hlog
  have hcnt : (A.card:ℝ) ≤ X*w/Real.log X + M*(X*w/(Real.log H)^2) := by
    apply (Nat.cast_le.mpr (card_le_card hA)).trans
    have hp := (abs_le.mp (hm X hX)).2
    exact (sub_le_iff_le_add'.mp hp)
  apply (mul_le_mul_of_nonneg_right hcnt ht0.le).trans
  calc
    _ ≤ (X*w/(a*Real.log H) + M*(X*w/(Real.log H)^2))*Real.log H :=
      mul_le_mul_of_nonneg_right (add_le_add (div_le_div_of_nonneg_left
        (by positivity) (by positivity) hlog) le_rfl) ht0.le
    _ = (1/a+M/Real.log H)*w*X := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (div_le_self hM.le ht)) hw.le) hx0.le


theorem partial_contrast_bound (K : Type) [Field K] [NumberField K] (a : ℝ) (ha : 0 < a)
    (D : ℝ) (hD : 1 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℕ in atTop, ∀ X : ℝ, (H:ℝ)^a ≤ X →
      let w := (Real.log H)^(-D)
      ∀ V : Ideal (𝓞 K), V ≠ 0 → ∀ (z : ℕ) (W : Ideal (𝓞 K) → E),
      (∀ Q : Ideal (𝓞 K), Q ≠ 0 → ‖W Q‖ ≤ Real.log H) →
      ∀ A ⊆ primeWindow K X w,
        ‖primeContrast A (screenedWindow K z (X*V.absNorm) w) V W‖ ≤ C*w*X := by
  obtain ⟨C,hC,h⟩ := partial_prime_card K a ha D hD
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with H hh hH
  intro X hx w V hV z W hW A hA
  have hlog := Real.log_nonneg (by exact_mod_cast hH : (1:ℝ) ≤ H)
  have hx0 := (Real.rpow_nonneg (Nat.cast_nonneg H) a).trans hx
  have hw : 0 ≤ w := Real.rpow_nonneg hlog _
  apply (contrast_card _ _ _ _ hlog _ _).trans
  · rw [mul_assoc,mul_assoc 2,mul_assoc 2]
    exact mul_le_mul_of_nonneg_left (hh X hx A hA) (by norm_num)
  · intro P hp
    have hP := ((mem_primeWindow K hx0 hw P).mp (hA hp)).1
    exact hW _ (mul_ne_zero hP.ne_zero hV)
  · intro Q hQ
    exact hW Q ((mem_screenedWindow K (by positivity) hw Q).mp hQ).1

open CMGold MaynardClassOrbit in
theorem partial_prime_contrast (K : Type) [Field K] [NumberField K] (a : ℝ) (ha : 0 < a)
    (D : ℝ) (hD : 1 < D) (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℕ in atTop, ∀ X : ℝ, (H:ℝ)^a ≤ X →
      ∀ {d : Ideal (𝓞 K)}, d ≠ 0 → (d.absNorm:ℝ) ≤ (Real.log H)^B →
      ∀ {I : (Ideal (𝓞 K))⁰} {f : Ideal (𝓞 K) → 𝓞 K}, HasGenerators I f →
      ∀ r : ↥I.val, IsCoprime (quotientIdeal I r) d →
      ∀ F : Arch K → ℂ, ShellWeight F ((Real.log H)^B) → (∀ x, ‖F x‖ ≤ 1) →
      ∀ (V : (Ideal (𝓞 K))⁰) (z : ℕ), let w := (Real.log H)^(-D)
      ∀ A ⊆ primeWindow K X w,
        ‖primeContrast A (screenedWindow K z (X*V.val.absNorm) w) V.val
          (relativeWeight I f d r F)‖ ≤ C*w*X := by
  obtain ⟨C,hC,h⟩ := partial_contrast_bound (E:=ℂ) K a ha D hD
  refine ⟨C,hC,?_⟩
  filter_upwards [h,relative_weight_bound K B hB] with H hh hb
  intro X hx d hd hn I f hf r hr F hF hF' V z w A hA
  exact hh X hx V.val (nonZeroDivisors.coe_ne_zero V) z _ (hb hd hn hf r hr F hF hF') A hA

open CMGold MaynardClassOrbit MaynardComplexSift

theorem relativeWeight_zero {d Q : Ideal (𝓞 K)} {I : (Ideal (𝓞 K))⁰}
    {f : Ideal (𝓞 K) → 𝓞 K} (hf : HasGenerators I f) {r : ↥I.val}
    (hr : ¬ IsCoprime (quotientIdeal I r) d) (F : Arch K → ℂ) (hQ : Q ≠ 0)
    (hc : IsCoprime Q d) : relativeWeight I f d r F Q = 0 := by
  unfold relativeWeight
  split
  next he =>
    apply relativeResidue_zero (V:=1) isCoprime_one_left hc _ hr F
    rw [mul_one]
    exact hf Q hQ he
  rfl

theorem nonprimitive_contrast (K : Type) [Field K] [NumberField K] {a κ C : ℝ}
    (ha : 0 < a) (hκ : 0 < κ) (hC : 0 < C) (B : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ X : ℝ, (H:ℝ)^a ≤ X → ∀ w : ℝ, 0 ≤ w →
      ∀ {d : Ideal (𝓞 K)}, d ≠ 0 → (d.absNorm:ℝ) ≤ (Real.log H)^B →
      ∀ {I V : (Ideal (𝓞 K))⁰}, IsCoprime V.val d →
      ∀ {f : Ideal (𝓞 K) → 𝓞 K}, HasGenerators I f →
      ∀ r : ↥I.val, ¬ IsCoprime (quotientIdeal I r) d →
      ∀ F : Arch K → ℂ, ∀ A ⊆ primeWindow K X w,
        let z := cutoff κ C H
        primeContrast A (screenedWindow K z (X*V.val.absNorm) w) V.val
          (relativeWeight I f d r F) = 0 := by
  filter_upwards [prime_subset_screened K ha hκ hC,cutoff_log_lower hκ hC B 1] with H hp hz
  intro X hX w hw d hd hn I V hc f hf r hr F A hA z
  rw [one_mul] at hz
  have hdz : d.absNorm ≤ z := Nat.cast_le.mp (hn.trans hz)
  have hx := (Real.rpow_nonneg (Nat.cast_nonneg H) a).trans hX
  have h₁ (P) (hP : P ∈ A) : relativeWeight I f d r F (P*V.val) = 0 := by
    obtain ⟨hp₀,hcop,_⟩ := (mem_screenedWindow K hx hw P).mp (hp X hX w hw (hA hP))
    exact relativeWeight_zero hf hr F (mul_ne_zero hp₀ (nonZeroDivisors.coe_ne_zero V))
      ((rough_coprime hd hdz hcop).mul_left hc)
  have h₂ (Q) (hQ : Q ∈ screenedWindow K z (X*V.val.absNorm) w) :
      relativeWeight I f d r F Q = 0 := by
    obtain ⟨hq₀,hcop,_⟩ := (mem_screenedWindow K (by positivity) hw Q).mp hQ
    exact relativeWeight_zero hf hr F hq₀ (rough_coprime hd hdz hcop)
  rw [primeContrast,sum_eq_zero h₁,sum_eq_zero h₂,smul_zero,sub_zero]

end
end MaynardMixedModes
