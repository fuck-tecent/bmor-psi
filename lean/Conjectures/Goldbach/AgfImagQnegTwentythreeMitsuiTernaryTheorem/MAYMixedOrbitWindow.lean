import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.MAYMixedApprox
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.MAYShortVectorAverage
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.MAYExceptionalCharacterSum
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.MAYMixedDiscrepancy
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.MAYRayShortInterval

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on sudaoer, goldbach-proofs, Maynard2020IncompleteNormFormsAsymptotic4k,
-- revision f4ef75465d2f098184841c6659f81293635ed421.

namespace MaynardMixedModes

open NumberField CMGold Finset MaynardUnitMultiplicity
open scoped Classical

noncomputable section

variable {K : Type} [Field K] [NumberField K] {d : Ideal (𝓞 K)}
variable {B L R T D : ℝ}

def normDir (x : Arch K) : Arch K := Real.exp (-weightedMean x) • x

def profile (χ : MulChar (𝓞 K ⧸ d) ℂ) (F : Arch K → ℂ) (x : Arch K) : ℂ :=
  ∑ᶠ u : (𝓞 K)ˣ, χ (Ideal.Quotient.mk d (u:𝓞 K)) * F (emb (u:𝓞 K) * normDir x)

theorem normDir_smul {x : Arch K} (hx : ∀ v, x v ≠ 0) {r : ℝ} (hr : 0 < r) :
    normDir (r • x) = normDir x := by
  rw [normDir,normDir,weightedMean_smul hx hr,Real.exp_neg,Real.exp_add,Real.exp_log hr,
    mul_inv_rev,smul_smul,mul_assoc,inv_mul_cancel₀ hr.ne',mul_one,Real.exp_neg]

theorem normDir_unit {x : Arch K} (hx : ∀ v, x v ≠ 0) (u : (𝓞 K)ˣ) :
    normDir (emb (u:𝓞 K) * x) = emb (u:𝓞 K) * normDir x := by
  rw [normDir,normDir,weightedMean_mul (arch_emb_unit_ne_zero u) hx,weightedMean_unit,
    zero_add,mul_smul_comm]

theorem normDir_archPoint (s : DIdx K → ℝ) : normDir (archPoint s) = archPoint s := by
  rw [normDir,weightedMean_archPoint,neg_zero,Real.exp_zero,one_smul]

theorem normDir_emb {z : 𝓞 K} (hz : z ≠ 0) :
    normDir (emb z) = ((nrm z:ℝ)^(1/(deg K:ℝ)))⁻¹ • emb z := by
  rw [normDir,Real.exp_neg,exp_weightedMean_emb hz]

theorem profile_scale (χ : MulChar (𝓞 K ⧸ d) ℂ) (F : Arch K → ℂ)
    (x : Arch K) (hx : ∀ v, x v ≠ 0) (r : ℝ) (hr : 0 < r) :
    profile χ F (r • x) = profile χ F x := by
  simp only [profile,normDir_smul hx hr]

theorem profile_unit (χ : MulChar (𝓞 K ⧸ d) ℂ) (F : Arch K → ℂ)
    (x : Arch K) (hx : ∀ v, x v ≠ 0) (u : (𝓞 K)ˣ) :
    χ (Ideal.Quotient.mk d (u:𝓞 K)) * profile χ F (emb (u:𝓞 K) * x) = profile χ F x := by
  rw [profile,profile,normDir_unit hx u,mul_finsum]
  apply finsum_eq_of_bijective (Equiv.mulRight u) (Equiv.mulRight u).bijective
  intro v
  rw [Equiv.coe_mulRight,Units.val_mul,map_mul,map_mul,emb_mul,mul_assoc (emb (v:𝓞 K))]
  ring

def unitBox (K : Type) [Field K] [NumberField K] (T : ℝ) : Finset (𝓞 K)ˣ :=
  (generators K 1 T).preimage (Units.val : (𝓞 K)ˣ → 𝓞 K) Units.val_injective.injOn

theorem mem_unitBox {u : (𝓞 K)ˣ} :
    u ∈ unitBox K T ↔ ∀ v, ‖emb (u:𝓞 K) v‖ ≤ T := by
  rw [unitBox,mem_preimage,mem_generators,← InfinitePlace.le_iff_le]
  simp only [emb, InfinitePlace.norm_embedding_eq,
    Ideal.span_singleton_eq_top.mpr u.isUnit, Ideal.one_eq_top, true_and]

theorem unitBox_card (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T → ((unitBox K T).card:ℝ) ≤ C*(1+Real.log T)^(deg K) := by
  obtain ⟨C,hC,h⟩ := generator_multiplicity K
  refine ⟨C,hC,fun T hT => ?_⟩
  have he : (unitBox K T).card ≤ (generators K 1 T).card :=
    card_le_card_of_injOn Units.val (fun _ hu => mem_preimage.mp hu) Units.val_injective.injOn
  rw [deg_eq]
  exact (Nat.cast_le.mpr he).trans (h 1 T one_ne_zero hT)

theorem profile_support_subset (χ : MulChar (𝓞 K ⧸ d) ℂ) (F : Arch K → ℂ)
    (hF : ∀ x, T < ‖x‖ → F x = 0) {x : Arch K}
    (hD : 1 ≤ D) (hx : ∀ v, 1/D ≤ ‖normDir x v‖) :
    Function.support (fun u : (𝓞 K)ˣ =>
      χ (Ideal.Quotient.mk d (u:𝓞 K)) * F (emb (u:𝓞 K) * normDir x)) ⊆
      (unitBox K (T*D) : Set (𝓞 K)ˣ) := by
  intro u hu
  have he : ‖emb (u:𝓞 K) * normDir x‖ ≤ T := by
    by_contra! h
    exact hu (by simp only [hF _ h,mul_zero])
  apply mem_unitBox.mpr
  intro v
  have h := (norm_le_pi_norm _ v).trans he
  rw [Pi.mul_apply,norm_mul] at h
  rw [← div_le_iff₀ (zero_lt_one.trans_le hD),div_eq_mul_one_div]
  exact (mul_le_mul_of_nonneg_left (hx v) (norm_nonneg _)).trans h

theorem profile_support_finite (χ : MulChar (𝓞 K ⧸ d) ℂ) (F : Arch K → ℂ)
    (hF : ∀ x, T < ‖x‖ → F x = 0) {x : Arch K} (hx : ∀ v, x v ≠ 0) :
    Set.Finite (Function.support (fun u : (𝓞 K)ˣ =>
      χ (Ideal.Quotient.mk d (u:𝓞 K)) * F (emb (u:𝓞 K) * normDir x))) := by
  obtain ⟨v,_,hv⟩ := exists_min_image univ (fun v => ‖normDir x v‖) univ_nonempty
  let D := max 1 (‖normDir x v‖⁻¹)
  have hD : 1 ≤ D := le_max_left ..
  have hp : 0 < ‖normDir x v‖ := norm_pos_iff.mpr (smul_ne_zero (Real.exp_pos _).ne' (hx v))
  have h : 1/D ≤ ‖normDir x v‖ := by
    rw [one_div,inv_le_comm₀ (zero_lt_one.trans_le hD) hp]
    exact le_max_right ..
  exact (unitBox K (T*D)).finite_toSet.subset
    (profile_support_subset χ F hF hD (fun w => h.trans (hv w (mem_univ w))))

theorem profile_sum (χ : MulChar (𝓞 K ⧸ d) ℂ) (F : Arch K → ℂ)
    (hF : ∀ x, T < ‖x‖ → F x = 0) {s : DIdx K → ℝ}
    (hD : 1 ≤ D) (hs : ∀ v, 1/D ≤ ‖archPoint s v‖) :
    profile χ F (archPoint s) =
      ∑ u ∈ unitBox K (T*D), χ (Ideal.Quotient.mk d (u:𝓞 K)) * F (emb (u:𝓞 K) * archPoint s) := by
  rw [profile,finsum_eq_sum_of_support_subset _
    (profile_support_subset χ F hF (x:=archPoint s) hD (by rw [normDir_archPoint]; exact hs)),
    normDir_archPoint]

theorem archPoint_bounds (K : Type) [Field K] [NumberField K] :
    ∃ D : ℝ, 1 ≤ D ∧
      (∀ s : DIdx K → ℝ, ‖s‖ ≤ 2 → ∀ v, 1/D ≤ ‖archPoint s v‖) ∧
      (∀ s t : DIdx K → ℝ, ‖s‖ ≤ 2 → ‖t‖ ≤ 2 → ‖archPoint s - archPoint t‖ ≤ D*‖s-t‖) := by
  let S := Metric.closedBall (0 : DIdx K → ℝ) 2
  have hc : IsCompact S := isCompact_closedBall _ _
  have hp : ContDiff ℝ 1 (archPoint (K:=K)) := by
    refine contDiff_pi.mpr fun v => ?_
    simp only [archPoint,dirE_exp,logLin,phaseLin,←Complex.ofRealCLM_apply]
    fun_prop
  obtain ⟨L,hL⟩ := hp.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall _ _) hc
  have hi : Continuous (fun s : DIdx K → ℝ => (archPoint s)⁻¹) :=
    continuous_pi fun v => ((continuous_apply v).comp hp.continuous).inv₀
      (fun s => archPoint_ne_zero s v)
  obtain ⟨T,hT⟩ := hc.exists_bound_of_continuousOn hi.continuousOn
  let D := max 1 (max T (L:ℝ))
  have hD : 1 ≤ D := le_max_left ..
  have ht : T ≤ D := (le_max_left ..).trans (le_max_right ..)
  have hl : (L:ℝ) ≤ D := (le_max_right ..).trans (le_max_right ..)
  have hmem (s : DIdx K → ℝ) (hs : ‖s‖ ≤ 2) : s ∈ S := by
    simpa only [S,Metric.mem_closedBall,dist_zero_right] using hs
  refine ⟨D,hD,fun s hs v => ?_,fun s t hs ht' => ?_⟩
  · have h := (norm_le_pi_norm _ v).trans ((hT s (hmem s hs)).trans ht)
    rw [Pi.inv_apply,norm_inv] at h
    rw [one_div,inv_le_comm₀ (zero_lt_one.trans_le hD) (norm_pos_iff.mpr (archPoint_ne_zero s v))]
    exact h
  · have h := hL.dist_le_mul s (hmem s hs) t (hmem t ht')
    rw [dist_eq_norm_sub,dist_eq_norm_sub] at h
    exact h.trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))

private theorem unit_count (K : Type) [Field K] [NumberField K] (hD : 1 ≤ D) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ T : ℝ, 1 ≤ T →
      ((unitBox K (T*D)).card:ℝ)*D^2 ≤ C*(1+Real.log T)^(deg K) := by
  obtain ⟨A,hA,h⟩ := unitBox_card K
  have hd := zero_lt_one.trans_le hD
  have hld := Real.log_nonneg hD
  refine ⟨max 1 (A*(1+Real.log D)^(deg K)*D^2),le_max_left ..,fun T hT => ?_⟩
  have ht := zero_lt_one.trans_le hT
  have hlt := Real.log_nonneg hT
  have hTD := one_le_mul_of_one_le_of_one_le hT hD
  have hl : 1+Real.log (T*D) ≤ (1+Real.log T)*(1+Real.log D) := by
    rw [Real.log_mul ht.ne' hd.ne']
    nlinarith
  calc
    _ ≤ A*(1+Real.log (T*D))^(deg K)*D^2 := mul_le_mul_of_nonneg_right (h _ hTD) (sq_nonneg _)
    _ ≤ A*((1+Real.log T)*(1+Real.log D))^(deg K)*D^2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (add_nonneg zero_le_one (Real.log_nonneg hTD)) hl _) hA.le) (sq_nonneg _)
    _ = A*(1+Real.log D)^(deg K)*D^2*(1+Real.log T)^(deg K) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)

theorem profile_bounds (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {d : Ideal (𝓞 K)}, d ≠ 0 → ∀ (χ : MulChar (𝓞 K ⧸ d) ℂ)
      (F : Arch K → ℂ) {T B L : ℝ}, 1 ≤ T → 0 ≤ B → 0 ≤ L →
      (∀ x, T < ‖x‖ → F x = 0) → (∀ x, ‖F x‖ ≤ B) →
      (∀ x y, ‖F x-F y‖ ≤ L*‖x-y‖) →
      (∀ s : DIdx K → ℝ, ‖s‖ ≤ 2 → ‖profile χ F (archPoint s)‖ ≤ C*(1+Real.log T)^(deg K)*B) ∧
      (∀ s t : DIdx K → ℝ, ‖s‖ ≤ 2 → ‖t‖ ≤ 2 →
        ‖profile χ F (archPoint s)-profile χ F (archPoint t)‖ ≤
          C*(1+Real.log T)^(deg K)*T*L*‖s-t‖) := by
  obtain ⟨D,hD,hlo,hlip⟩ := archPoint_bounds K
  obtain ⟨C,hC,hcard⟩ := unit_count K hD
  refine ⟨C,hC,?_⟩
  intro d hd χ F T B L hT hB hL hF hb hl
  let : Finite (𝓞 K ⧸ d) := Ring.HasFiniteQuotients.finiteQuotient hd
  let : Fintype (𝓞 K ⧸ d) := Fintype.ofFinite _
  let U := unitBox K (T*D)
  have hχ (u : (𝓞 K)ˣ) : ‖χ (Ideal.Quotient.mk d (u:𝓞 K))‖ ≤ 1 :=
    MaynardExceptional.character_norm_le_one χ _
  have ht := zero_lt_one.trans_le hT
  have hdp := zero_lt_one.trans_le hD
  constructor
  · intro s hs
    rw [profile_sum χ F hF hD (hlo s hs)]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _u ∈ U, B := by
        apply sum_le_sum
        intro u _
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hχ u)).trans (hb _)
      _ = (U.card:ℝ)*B := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hD)).trans (hcard T hT)) hB
  · intro s t hs ht'
    rw [profile_sum χ F hF hD (hlo s hs),profile_sum χ F hF hD (hlo t ht'),←sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _u ∈ U, L*(T*D*(D*‖s-t‖)) := by
        apply sum_le_sum
        intro u hu
        have he : ‖emb (u:𝓞 K)‖ ≤ T*D := (pi_norm_le_iff_of_nonneg (by positivity)).mpr
          (mem_unitBox.mp hu)
        rw [←mul_sub,norm_mul]
        apply (mul_le_of_le_one_left (norm_nonneg _) (hχ u)).trans
        apply (hl _ _).trans
        rw [←mul_sub]
        exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
          (mul_le_mul he (hlip s t hs ht') (norm_nonneg _) (by positivity))) hL
      _ = (U.card:ℝ)*D^2*T*L*‖s-t‖ := by rw [sum_const,nsmul_eq_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hcard T hT) ht.le) hL) (norm_nonneg _)

theorem profile_regular (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, ∃ D : ℕ, 1 ≤ C ∧ ∀ {d : Ideal (𝓞 K)}, d ≠ 0 →
      ∀ (χ : MulChar (𝓞 K ⧸ d) ℂ) (F : Arch K → ℂ) {R : ℝ}, 1 ≤ R →
      (∀ x, R < ‖x‖ → F x = 0) → (∀ x, ‖F x‖ ≤ R) →
      (∀ x y, ‖F x-F y‖ ≤ R*‖x-y‖) →
      (∀ s : DIdx K → ℝ, ‖s‖ ≤ 2 → ‖profile χ F (archPoint s)‖ ≤ C*R^D) ∧
      (∀ s t : DIdx K → ℝ, ‖s‖ ≤ 2 → ‖t‖ ≤ 2 →
        ‖profile χ F (archPoint s)-profile χ F (archPoint t)‖ ≤ C*R^D*‖s-t‖) := by
  obtain ⟨C,hC,h⟩ := profile_bounds K
  refine ⟨C,deg K+2,hC,?_⟩
  intro d hd χ F R hR hF hb hl
  have hr := zero_lt_one.trans_le hR
  have hc := zero_lt_one.trans_le hC
  have hlog := Real.log_nonneg hR
  have hlog' : 1+Real.log R ≤ R := by linarith [Real.log_le_sub_one_of_pos hr]
  have hh : C*(1+Real.log R)^(deg K)*R*R ≤ C*R^(deg K+2) := by
    rw [pow_succ,pow_succ,←mul_assoc C,←mul_assoc C]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlog' _) hc.le) hr.le) hr.le
  obtain ⟨h₁,h₂⟩ := h hd χ F hR hr.le hr.le hF hb hl
  exact ⟨fun s hs => (h₁ s hs).trans ((le_mul_of_one_le_right (by positivity) hR).trans hh),
    fun s t hs ht => (h₂ s t hs ht).trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))⟩

end
end MaynardMixedModes

namespace MaynardMixedModes

open NumberField CMGold MaynardFiniteRay MaynardClassOrbit MaynardExceptional Filter Finset
open scoped Classical nonZeroDivisors
noncomputable section

variable {K : Type} [Field K] [NumberField K] {d : Ideal (𝓞 K)}

def orbitSum (F : Arch K → ℂ) (z : 𝓞 K) : ℂ :=
  ∑ᶠ u : (𝓞 K)ˣ, F (emb (u:𝓞 K) * normDir (emb z))

def orbitResidue (a : (𝓞 K ⧸ d)ˣ) (F : Arch K → ℂ) (z : 𝓞 K) : ℂ :=
  ∑ᶠ u : (𝓞 K)ˣ, if Ideal.Quotient.mk d (z*(u:𝓞 K)) = a.val then
    F (emb (u:𝓞 K) * normDir (emb z)) else 0

theorem profile_trivial (F : Arch K → ℂ) (z : 𝓞 K) :
    profile (1:MulChar (𝓞 K ⧸ d) ℂ) F (emb z) = orbitSum F z := by
  have he (u : (𝓞 K)ˣ) :
      (1:MulChar (𝓞 K ⧸ d) ℂ) (Ideal.Quotient.mk d u) = 1 :=
    MulChar.one_apply (u.isUnit.map _)
  simp only [profile,orbitSum,he,one_mul]

theorem orbit_support_finite {F : Arch K → ℂ} {T : ℝ} (hF : ∀ x, T < ‖x‖ → F x = 0)
    {z : 𝓞 K} (hz : z ≠ 0) :
    Set.Finite (Function.support (fun u : (𝓞 K)ˣ => F (emb (u:𝓞 K)*normDir (emb z)))) := by
  have h := profile_support_finite (1:MulChar (𝓞 K ⧸ (1:Ideal (𝓞 K))) ℂ) F hF (emb_ne_zero hz)
  have he (u : (𝓞 K)ˣ) :
      (1:MulChar (𝓞 K ⧸ (1:Ideal (𝓞 K))) ℂ) (Ideal.Quotient.mk _ u) = 1 :=
    MulChar.one_apply (u.isUnit.map _)
  simpa only [he,one_mul] using h

theorem char_sum_unit {R : Type} [CommRing R] [Fintype R] [Fintype (MulChar R ℂ)]
    (a : Rˣ) (y : R) :
    ∑ χ : MulChar R ℂ, χ (↑(a⁻¹)) * χ y =
      if y = a.val then (Fintype.card (MulChar R ℂ):ℂ) else 0 := by
  simp only [←map_mul]
  by_cases hy : y = a.val
  · simp [hy]
  have hne : (↑(a⁻¹):R) * y ≠ 1 := mt Units.inv_mul_eq_one.mp (Ne.symm hy)
  obtain ⟨ρ,hρ⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity R ℂ hne
  rw [ite_eq_right hy]
  apply eq_zero_of_mul_eq_self_left hρ
  rw [Finset.mul_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft ρ) _ _ (fun χ => (MulChar.mul_apply ρ χ _).symm)

section Finite

variable [Fintype (𝓞 K ⧸ d)] [Fintype (MulChar (𝓞 K ⧸ d) ℂ)]

theorem orbit_projection (a : (𝓞 K ⧸ d)ˣ) {F : Arch K → ℂ} {T : ℝ}
    (hF : ∀ x, T < ‖x‖ → F x = 0) {z : 𝓞 K} (hz : z ≠ 0) :
    (∑ χ : MulChar (𝓞 K ⧸ d) ℂ, χ (↑(a⁻¹)) *
      (χ (Ideal.Quotient.mk d z) * profile χ F (emb z))) =
      (Fintype.card (MulChar (𝓞 K ⧸ d) ℂ):ℂ) * orbitResidue a F z := by
  let w (u : (𝓞 K)ˣ) := F (emb (u:𝓞 K) * normDir (emb z))
  let S := (orbit_support_finite hF hz).toFinset
  have hS (u : (𝓞 K)ˣ) : u ∈ S ↔ w u ≠ 0 := by
    simp only [S,w,Set.Finite.mem_toFinset,Function.mem_support]
  have hp (χ : MulChar (𝓞 K ⧸ d) ℂ) :
      profile χ F (emb z) = ∑ u ∈ S, χ (Ideal.Quotient.mk d u)*w u := by
    apply finsum_eq_sum_of_support_subset
    exact fun u hu => (hS u).mpr (right_ne_zero_of_mul hu)
  have hr : orbitResidue a F z = ∑ u ∈ S,
      if Ideal.Quotient.mk d (z*(u:𝓞 K)) = a.val then w u else 0 := by
    apply finsum_eq_sum_of_support_subset
    intro u hu
    apply (hS u).mpr
    intro hn
    exact hu (by change (if Ideal.Quotient.mk d (z*(u:𝓞 K)) = a.val then w u else 0) = 0; simp [hn])
  simp only [hp,hr,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  have hχ (χ : MulChar (𝓞 K ⧸ d) ℂ) :
      χ (↑(a⁻¹)) * (χ (Ideal.Quotient.mk d z) * (χ (Ideal.Quotient.mk d u) * w u)) =
        χ (↑(a⁻¹)) * χ (Ideal.Quotient.mk d (z*(u:𝓞 K))) * w u := by
    rw [map_mul,map_mul]; ring
  rw [sum_congr rfl (fun χ _ => hχ χ),← sum_mul,char_sum_unit]
  split <;> simp

theorem cross_projection (a : (𝓞 K ⧸ d)ˣ) {F : Arch K → ℂ} {T : ℝ}
    (hF : ∀ x, T < ‖x‖ → F x = 0) {J : (Ideal (𝓞 K))⁰}
    {g : Ideal (𝓞 K) → 𝓞 K} (hg : HasGenerators J g)
    (W : Ideal (𝓞 K) → ℝ) (κ : ℝ) (N : ℕ) :
    (∑ χ : MulChar (𝓞 K ⧸ d) ℂ, χ (↑(a⁻¹)) *
      ∑ I ∈ classBall J N, cross W κ χ g I * profile χ F (emb (g I))) =
      (Fintype.card (MulChar (𝓞 K ⧸ d) ℂ):ℂ) *
        ∑ I ∈ classBall J N, (W I:ℂ) * orbitResidue a F (g I) -
      (κ:ℂ) * ∑ I ∈ classBall J N, orbitSum F (g I) := by
  simp only [mul_sum]
  rw [sum_comm,←sum_sub_distrib]
  apply sum_congr rfl
  intro I hi
  have hn := (hg.on_ball hi).1
  have hterm (χ : MulChar (𝓞 K ⧸ d) ℂ) :
      χ (↑(a⁻¹)) * (cross W κ χ g I * profile χ F (emb (g I))) =
        (W I:ℂ)*(χ (↑(a⁻¹))*(χ (Ideal.Quotient.mk d (g I))*profile χ F (emb (g I)))) -
        if χ=1 then (κ:ℂ)*orbitSum F (g I) else 0 := by
    unfold cross
    by_cases he : χ=1
    · subst χ
      rw [ite_eq_left rfl,ite_eq_left rfl,MulChar.one_apply_coe,profile_trivial]
      ring
    rw [ite_eq_right he,ite_eq_right he]
    ring
  rw [sum_congr rfl (fun χ _ => hterm χ),sum_sub_distrib,←mul_sum,orbit_projection a hF hn,
    Fintype.sum_ite_eq' 1 (fun _ => (κ:ℂ)*orbitSum F (g I)),mul_left_comm]

end Finite

theorem orbit_discrepancy_of_cross (hd : d ≠ 0) (a : (𝓞 K ⧸ d)ˣ)
    {F : Arch K → ℂ} {T : ℝ} (hF : ∀ x, T < ‖x‖ → F x = 0) {J : (Ideal (𝓞 K))⁰}
    {g : Ideal (𝓞 K) → 𝓞 K} (hg : HasGenerators J g)
    (W : Ideal (𝓞 K) → ℝ) (κ : ℝ) (N : ℕ) {E : ℝ}
    (h : ∀ χ : MulChar (𝓞 K ⧸ d) ℂ,
      ‖∑ I ∈ classBall J N, cross W κ χ g I * profile χ F (emb (g I))‖ ≤ E) :
    ‖(∑ I ∈ classBall J N, (W I:ℂ)*orbitResidue a F (g I)) -
      (κ:ℂ)/(Nat.card (𝓞 K ⧸ d)ˣ:ℂ) * ∑ I ∈ classBall J N, orbitSum F (g I)‖ ≤ E := by
  let : Finite (𝓞 K ⧸ d) := Ring.HasFiniteQuotients.finiteQuotient hd
  let : Fintype (𝓞 K ⧸ d) := Fintype.ofFinite _
  let R := MulChar (𝓞 K ⧸ d) ℂ
  let : Fintype (MulChar (𝓞 K ⧸ d) ℂ) := Fintype.ofFinite _
  have hcard : Nat.card (𝓞 K ⧸ d)ˣ = Fintype.card R :=
    (MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity (𝓞 K ⧸ d) ℂ).symm.trans
      Nat.card_eq_fintype_card
  have hne : (Fintype.card R:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hnorm : ‖∑ χ : MulChar (𝓞 K ⧸ d) ℂ, χ (↑(a⁻¹)) *
      ∑ I ∈ classBall J N, cross W κ χ g I * profile χ F (emb (g I))‖ ≤ ∑ _ : R, E := by
    apply norm_sum_le_of_le
    intro χ _
    rw [norm_mul,character_norm_unit χ (a⁻¹),one_mul]
    exact h χ
  rw [cross_projection a hF hg W κ N,sum_const,card_univ,nsmul_eq_mul] at hnorm
  apply (mul_le_mul_iff_right₀ (show 0 < (Fintype.card R:ℝ) by positivity)).mp
  rw [hcard,←Complex.norm_natCast,←norm_mul,mul_sub,←mul_assoc (Fintype.card R:ℂ) (_/_),
    mul_div_cancel₀ _ hne,Complex.norm_natCast]
  exact hnorm

structure ShellWeight (F : Arch K → ℂ) (T : ℝ) : Prop where
  support : ∀ x, T < ‖x‖ → F x = 0
  bound : ∀ x, ‖F x‖ ≤ T
  lip : ∀ x y, ‖F x-F y‖ ≤ T*‖x-y‖

theorem transfer_orbit (K : Type) [Field K] [NumberField K]
    (A B : ℝ) (hA : 0 < A) (hB : 0 ≤ B) :
    ∃ A' B' U : ℝ, 0 < A' ∧ B ≤ B' ∧ 0 < U ∧ ∀ᶠ H : ℝ in atTop, ∀ X : ℝ, 0 ≤ X →
      ∀ {d : Ideal (𝓞 K)}, d ≠ 0 → (d.absNorm:ℝ) ≤ (Real.log H)^B →
      ∀ {J : (Ideal (𝓞 K))⁰} {g : Ideal (𝓞 K) → 𝓞 K}, HasGenerators J g →
      ∀ (W : Ideal (𝓞 K) → ℝ) (κ C V : ℝ), 0 < C → 0 < V →
      (∀ χ : MulChar (𝓞 K ⧸ d) ℂ, (∑ I ∈ classBall J ⌊X⌋₊, ‖cross W κ χ g I‖) ≤ C*X) →
      (∀ (χ : MulChar (𝓞 K ⧸ d) ℂ) {ψ : Arch K → ℂ} {L : ℝ}, GoodMode ψ L →
        L ≤ (Real.log H)^B' →
        (∀ u : (𝓞 K)ˣ, χ (Ideal.Quotient.mk d u) * ψ (emb (u:𝓞 K)) = 1) →
        ‖∑ I ∈ classBall J ⌊X⌋₊, cross W κ χ g I * ψ (emb (g I))‖ ≤ V*X/(Real.log H)^A') →
      ∀ (a : (𝓞 K ⧸ d)ˣ) (F : Arch K → ℂ), ShellWeight F ((Real.log H)^B) →
      ‖(∑ I ∈ classBall J ⌊X⌋₊, (W I:ℂ) * orbitResidue a F (g I)) -
        (κ:ℂ)/(Nat.card (𝓞 K ⧸ d)ˣ:ℂ) * ∑ I ∈ classBall J ⌊X⌋₊, orbitSum F (g I)‖ ≤
        (2*C*U+V)*X/(Real.log H)^A := by
  obtain ⟨D,M,hD,hp⟩ := profile_regular K
  let B₀ := B + (1 + B*M)
  have hB₀ : B ≤ B₀ := le_add_of_nonneg_right (by positivity)
  obtain ⟨A',B',U,hA',hB',hU,ht⟩ := transfer_discrepancy K A B₀ hA (hB.trans hB₀)
  refine ⟨A',B',U,hA',hB₀.trans hB',hU,?_⟩
  filter_upwards [ht,Real.tendsto_log_atTop.eventually_ge_atTop D] with H hH hlog
  intro X hx d hd hn J g hg W κ C V hC hV hmass hmode a F hF
  have hl := hD.trans hlog
  have hl0 := zero_lt_one.trans_le hl
  have hn' := hn.trans (Real.rpow_le_rpow_of_exponent_le hl hB₀)
  apply orbit_discrepancy_of_cross hd a hF.support hg
  intro χ
  obtain ⟨hb,hlip⟩ := hp hd χ F (Real.one_le_rpow hl hB) hF.support hF.bound hF.lip
  have hconst : D*((Real.log H)^B)^M ≤ (Real.log H)^B₀ := by
    apply le_trans _ (Real.rpow_le_rpow_of_exponent_le hl
      (le_add_of_nonneg_left hB : 1+B*M ≤ B₀))
    rw [Real.rpow_add hl0,Real.rpow_one,Real.rpow_mul_natCast hl0.le]
    exact mul_le_mul_of_nonneg_right hlog (by positivity)
  have hprof : ArchProfile χ (profile χ F) ((Real.log H)^B₀) :=
    ⟨fun s hs => (hb s hs).trans hconst,profile_scale χ F,profile_unit χ F,
     fun s t hs ht => (hlip s t hs ht).trans (mul_le_mul_of_nonneg_right hconst (norm_nonneg _))⟩
  exact hH X hx hd hn' χ _ hprof hg _ C V hC hV (hmass χ) (hmode χ)

end
end MaynardMixedModes

namespace MaynardMixedModes

open NumberField CMGold MaynardFiniteRay MaynardClassOrbit MaynardIdealAnalytic Filter Finset
open scoped Classical nonZeroDivisors
noncomputable section

variable {K : Type} [Field K] [NumberField K] {d : Ideal (𝓞 K)}

def primeFactor (d : Ideal (𝓞 K)) : ℂ :=
  (((dedekindZeta_residue K)⁻¹ : ℝ):ℂ) / (Nat.card (𝓞 K ⧸ d)ˣ:ℂ)

theorem ShellWeight.mono {F : Arch K → ℂ} {T U : ℝ} (h : ShellWeight F T) (ht : T ≤ U) :
    ShellWeight F U where
  support x hx := h.support x (ht.trans_lt hx)
  bound x := (h.bound x).trans ht
  lip x y := (h.lip x y).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))

theorem vm_orbit_log (K : Type) [Field K] [NumberField K]
    (A B : ℝ) (hA : 0 < A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ d : Ideal (𝓞 K), d ≠ 0 →
      (d.absNorm:ℝ) ≤ (Real.log X)^B → ∀ {J : (Ideal (𝓞 K))⁰}, IsCoprime J.val d →
      ∀ {g : Ideal (𝓞 K) → 𝓞 K}, HasGenerators J g →
      ∀ (a : (𝓞 K ⧸ d)ˣ) (F : Arch K → ℂ), ShellWeight F ((Real.log X)^B) →
      ‖(∑ I ∈ classBall J ⌊X⌋₊, (vm I:ℂ) * orbitResidue a F (g I)) -
        primeFactor d * ∑ I ∈ classBall J ⌊X⌋₊, orbitSum F (g I)‖ ≤ C*X/(Real.log X)^A := by
  obtain ⟨A',B',U,hA',hB',hU,ht⟩ := transfer_orbit K A B hA hB
  obtain ⟨C,hC,hm⟩ := discrepancy_mass K
  obtain ⟨V,hV,hv⟩ := mode_discrepancy K A' B' hA' (hB.trans hB')
  refine ⟨2*C*U+V,by positivity,?_⟩
  filter_upwards [ht,hm,hv,eventually_ge_atTop (0:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with X htx hmx hvx hx hl
  intro d hd hn J hc g hg
  have hn' := hn.trans (Real.rpow_le_rpow_of_exponent_le hl hB')
  refine htx X hx hd hn hg vm (dedekindZeta_residue K)⁻¹ C V hC hV ?_ ?_
  · intro χ
    rw [← discrepancy_eq_cross]
    exact hmx _ hd χ g J
  intro χ ψ L hψ hL hu
  rw [← discrepancy_eq_cross]
  exact hvx d hd hn' χ hψ hL hu hc hg

theorem polylog_range {a : ℝ} (ha : 0 < a) :
    ∀ᶠ H : ℕ in atTop, ∀ X : ℝ, (H:ℝ)^a ≤ X → 1 < X ∧
      ∀ b : ℝ, 0 ≤ b → (Real.log H)^b ≤ (Real.log X)^(2*b) := by
  filter_upwards [eventually_gt_atTop (1:ℕ),
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop
      (1/a^2)] with H hH hL
  intro X hx
  have hH1 : 1 < (H:ℝ) := by exact_mod_cast hH
  have hH0 := zero_lt_one.trans hH1
  have hX := (Real.one_lt_rpow hH1 ha).trans_le hx
  refine ⟨hX,fun b hb => ?_⟩
  have hl := Real.log_pos hH1
  have hlx := Real.log_pos hX
  have h₁ : a*Real.log H ≤ Real.log X := by
    simpa only [Real.log_rpow hH0] using Real.log_le_log (Real.rpow_pos_of_pos hH0 a) hx
  have h₂ : Real.log H ≤ (a*Real.log H)^2 := by
    change 1/a^2 ≤ Real.log H at hL
    rw [mul_pow,sq (Real.log H),←mul_assoc]
    exact le_mul_of_one_le_left hl.le ((div_le_iff₀ (by positivity)).mp hL |>.trans_eq (mul_comm _ _))
  rw [Real.rpow_mul hlx.le,Real.rpow_two]
  exact Real.rpow_le_rpow hl.le (h₂.trans (pow_le_pow_left₀ (by positivity) h₁ _)) hb

theorem vm_orbit_uniform (K : Type) [Field K] [NumberField K]
    (a : ℝ) (ha : 0 < a) (A B : ℝ) (hA : 0 < A) (hB : 0 ≤ B) :
    ∀ᶠ H : ℕ in atTop, ∀ X : ℝ, (H:ℝ)^a ≤ X → ∀ d : Ideal (𝓞 K), d ≠ 0 →
      (d.absNorm:ℝ) ≤ (Real.log H)^B → ∀ {J : (Ideal (𝓞 K))⁰}, IsCoprime J.val d →
      ∀ {g : Ideal (𝓞 K) → 𝓞 K}, HasGenerators J g →
      ∀ (u : (𝓞 K ⧸ d)ˣ) (F : Arch K → ℂ), ShellWeight F ((Real.log H)^B) →
      ‖(∑ I ∈ classBall J ⌊X⌋₊, (vm I:ℂ) * orbitResidue u F (g I)) -
        primeFactor d * ∑ I ∈ classBall J ⌊X⌋₊, orbitSum F (g I)‖ ≤ X/(Real.log H)^A := by
  obtain ⟨C,hC,h⟩ := vm_orbit_log K (2*(A+1)) (2*B) (by positivity) (by positivity)
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.mp h
  have ht := (tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [polylog_range ha,ht.eventually_ge_atTop X₀,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop C]
    with H hpoly hH hlog
  intro X hx d hd hn J hc g hg u F hF
  obtain ⟨hX,hp⟩ := hpoly X hx
  have hx0 := zero_lt_one.trans hX
  change C ≤ Real.log H at hlog
  have hl := hC.trans_le hlog
  apply (hX₀ X (hH.trans hx) d hd (hn.trans (hp B hB)) hc hg u F (hF.mono (hp B hB))).trans
  apply (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hlog hx0.le)
    (by positivity) (hp (A+1) (by positivity))).trans_eq
  rw [Real.rpow_add_one hl.ne']
  field_simp

end
end MaynardMixedModes

namespace MaynardMixedModes

open NumberField CMGold MaynardFiniteRay MaynardClassOrbit MaynardIdealAnalytic MaynardHeckeBoundary MaynardExceptional Filter Finset
open scoped Classical nonZeroDivisors
noncomputable section

variable {K : Type} [Field K] [NumberField K] {d : Ideal (𝓞 K)}

theorem ArchProfile.global_norm {χ : MulChar (𝓞 K ⧸ d) ℂ} {F : Arch K → ℂ} {T : ℝ}
    (h : ArchProfile χ F T) {B : ℝ} (hb : ∀ s : DIdx K → ℝ, ‖s‖ ≤ 2 → ‖F (archPoint s)‖ ≤ B)
    (hd : d ≠ 0) {x : Arch K} (hx : ∀ v, x v ≠ 0) : ‖F x‖ ≤ B := by
  let s := mixedDir x
  let n (i : DIdx K) := -⌊s i⌋
  have he : ‖s+fun i => (n i:ℝ)‖ ≤ 2 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro i
    simp only [n,Pi.add_apply,Real.norm_eq_abs,Int.cast_neg,abs_le]
    constructor <;> linarith [Int.floor_le (s i),Int.lt_floor_add_one (s i)]
  have hn : (d.absNorm:𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr (CMGold.absNorm_pos hd).ne'
  have hp := congrArg norm (archLift_periodic hn (liftLevel χ) F
    (fun y hy u => by rw [liftLevel_unit,h.unit y hy u]) s n)
  rw [archLift_norm,archLift_norm,show archPoint s = _ from archPoint_mixedDir hx,
    h.scale _ hx _ (Real.exp_pos _)] at hp
  exact hp.symm.trans_le (hb _ he)

theorem ArchProfile.global_bound {χ : MulChar (𝓞 K ⧸ d) ℂ} {F : Arch K → ℂ} {T : ℝ}
    (h : ArchProfile χ F T) (hd : d ≠ 0) {x : Arch K} (hx : ∀ v, x v ≠ 0) : ‖F x‖ ≤ T :=
  h.global_norm h.bound hd hx

theorem orbit_of_profile (hd : d ≠ 0) (a : (𝓞 K ⧸ d)ˣ)
    {F : Arch K → ℂ} {R E : ℝ} (hF : ShellWeight F R) {z : 𝓞 K} (hz : z ≠ 0)
    (he : ∀ χ : MulChar (𝓞 K ⧸ d) ℂ, ‖profile χ F (emb z)‖ ≤ E) :
    ‖orbitSum F z‖ ≤ E ∧ ‖orbitResidue a F z‖ ≤ E := by
  refine ⟨by simpa only [profile_trivial] using he 1,?_⟩
  let : Finite (𝓞 K ⧸ d) := Ring.HasFiniteQuotients.finiteQuotient hd
  let : Fintype (𝓞 K ⧸ d) := Fintype.ofFinite _
  let : Fintype (MulChar (𝓞 K ⧸ d) ℂ) := Fintype.ofFinite _
  let N := Fintype.card (MulChar (𝓞 K ⧸ d) ℂ)
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply (mul_le_mul_iff_right₀ hN).mp
  rw [←Complex.norm_natCast,←norm_mul,←orbit_projection a hF.support hz,
    Complex.norm_natCast,←nsmul_eq_mul]
  change _ ≤ (Fintype.card (MulChar (𝓞 K ⧸ d) ℂ)) • _
  rw [← card_univ,←sum_const]
  apply norm_sum_le_of_le
  intro χ _
  rw [norm_mul,character_norm_unit,one_mul,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (character_norm_le_one χ _)).trans (he χ)

theorem orbit_bound (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, ∃ D : ℕ, 1 ≤ C ∧ ∀ {d : Ideal (𝓞 K)}, d ≠ 0 → ∀ a : (𝓞 K ⧸ d)ˣ,
      ∀ {F : Arch K → ℂ} {R : ℝ}, 1 ≤ R → ShellWeight F R → ∀ {z : 𝓞 K}, z ≠ 0 →
      ‖orbitSum F z‖ ≤ C*R^D ∧ ‖orbitResidue a F z‖ ≤ C*R^D := by
  obtain ⟨C,D,hC,h⟩ := profile_regular K
  refine ⟨C,D,hC,?_⟩
  intro d hd a F R hR hF z hz
  have he (χ : MulChar (𝓞 K ⧸ d) ℂ) : ‖profile χ F (emb z)‖ ≤ C*R^D := by
    obtain ⟨hb,hl⟩ := h hd χ F hR hF.support hF.bound hF.lip
    exact ArchProfile.global_bound ⟨hb,profile_scale χ F,profile_unit χ F,hl⟩ hd (emb_ne_zero hz)
  exact orbit_of_profile hd a hF hz he

theorem orbit_unit_bound (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {d : Ideal (𝓞 K)}, d ≠ 0 → ∀ a : (𝓞 K ⧸ d)ˣ,
      ∀ {F : Arch K → ℂ} {R : ℝ}, 1 ≤ R → ShellWeight F R → (∀ x, ‖F x‖ ≤ 1) →
      ∀ {z : 𝓞 K}, z ≠ 0 →
      ‖orbitSum F z‖ ≤ C*(1+Real.log R)^deg K ∧
      ‖orbitResidue a F z‖ ≤ C*(1+Real.log R)^deg K := by
  obtain ⟨C,hC,h⟩ := profile_bounds K
  obtain ⟨D,M,_,hp⟩ := profile_regular K
  refine ⟨C,hC,?_⟩
  intro d hd a F R hR hF hb z hz
  apply orbit_of_profile hd a hF hz
  intro χ
  obtain ⟨h₁,h₂⟩ := hp hd χ F hR hF.support hF.bound hF.lip
  have h₃ := (h hd χ F hR zero_le_one (zero_le_one.trans hR) hF.support hb hF.lip).1
  simp only [mul_one] at h₃
  exact ArchProfile.global_norm ⟨h₁,profile_scale χ F,profile_unit χ F,h₂⟩ h₃ hd (emb_ne_zero hz)

theorem nonprime_mass (K : Type) [Field K] [NumberField K] :
    ∃ D : ℝ, 0 < D ∧ ∀ x : ℝ, 0 ≤ x → ∀ J : (Ideal (𝓞 K))⁰,
      ∑ I ∈ classBall J ⌊x⌋₊ with ¬I.absNorm.Prime, vm I ≤ D*Real.sqrt x := by
  obtain ⟨B,hB⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let n := (Module.finrank ℚ K:ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  refine ⟨n*|B|+1,by positivity,fun x _ J => ?_⟩
  have hsub : ((classBall J ⌊x⌋₊).filter (fun I => ¬ I.absNorm.Prime)) ⊆
      (idealBall K ⌊x⌋₊).filter (fun I => ¬ I.absNorm.Prime) :=
    filter_subset_filter _ (filter_subset _ _)
  apply (sum_le_sum_of_subset_of_nonneg hsub (fun I _ _ => vm_nonneg I)).trans
  apply (nonprime_norm_mass K x).trans
  change n * _ ≤ _
  apply (mul_le_mul_of_nonneg_left (hB x) hn).trans
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (le_abs_self B) hn).trans
    (le_add_of_nonneg_right zero_le_one)) (Real.sqrt_nonneg _)

theorem nonprime_orbit_error (K : Type) [Field K] [NumberField K]
    (a : ℝ) (ha : 0 < a) (A B : ℝ) (hB : 0 ≤ B) :
    ∀ᶠ H : ℕ in atTop, ∀ X : ℝ, (H:ℝ)^a ≤ X → ∀ d : Ideal (𝓞 K), d ≠ 0 →
      ∀ {J : (Ideal (𝓞 K))⁰} {g : Ideal (𝓞 K) → 𝓞 K}, HasGenerators J g →
      ∀ (u : (𝓞 K ⧸ d)ˣ) (F : Arch K → ℂ), ShellWeight F ((Real.log H)^B) →
      ‖∑ I ∈ classBall J ⌊X⌋₊ with ¬ I.absNorm.Prime, (vm I:ℂ) * orbitResidue u F (g I)‖ ≤
        X/(Real.log H)^A := by
  obtain ⟨C,D,hC,hb⟩ := orbit_bound K
  obtain ⟨U,hU,h⟩ := nonprime_mass K
  have hC0 := zero_lt_one.trans_le hC
  let E := B*D+A
  have ht := (isLittleO_log_rpow_rpow_atTop E (half_pos ha)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually_le_const (show 0 < 1/(U*C) by positivity),polylog_range ha,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1,
    eventually_gt_atTop (1:ℕ)] with H hH hpoly hlog hh
  intro X hx d hd J g hg u F hF
  have hx0 := zero_lt_one.trans (hpoly X hx).1
  have hH0 : 0 < (H:ℝ) := by exact_mod_cast zero_lt_one.trans hh
  change 1 ≤ Real.log H at hlog
  have hl := zero_lt_one.trans_le hlog
  have hs : U*C*(Real.log H)^E ≤ Real.sqrt X := by
    change (Real.log H)^E/(H:ℝ)^(a/2) ≤ 1/(U*C) at hH
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm] at hH
    have he : (H:ℝ)^(a/2) = Real.sqrt ((H:ℝ)^a) := by
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul hH0.le,show a*(1/2)=a/2 by ring]
    exact hH.trans (he.trans_le (Real.sqrt_le_sqrt hx))
  let S := (classBall J ⌊X⌋₊).filter (fun I => ¬I.absNorm.Prime)
  have hnorm (I : Ideal (𝓞 K)) (hi : I ∈ S) :
      ‖(vm I:ℂ)*orbitResidue u F (g I)‖ ≤ vm I*(C*((Real.log H)^B)^D) := by
    rw [norm_mul,Complex.norm_of_nonneg (vm_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hb hd u (Real.one_le_rpow hlog hB) hF
      (hg.on_ball (mem_filter.mp hi).1).1).2 (vm_nonneg _)
  apply (norm_sum_le_of_le S hnorm).trans
  rw [←sum_mul]
  apply (mul_le_mul_of_nonneg_right (h _ hx0.le J) (by positivity)).trans
  rw [le_div_iff₀ (by positivity)]
  have he : U*Real.sqrt X*(C*((Real.log H)^B)^D)*(Real.log H)^A =
      U*C*(Real.log H)^E * Real.sqrt X := by
    unfold E
    rw [Real.rpow_add hl,Real.rpow_mul_natCast hl.le]
    ring
  rw [he]
  exact (mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hx0.le)

end
end MaynardMixedModes

namespace MaynardMixedModes

open NumberField CMGold MaynardFiniteRay MaynardClassOrbit Filter Finset
open scoped Classical nonZeroDivisors
noncomputable section

variable {K : Type} [Field K] [NumberField K] {d : Ideal (𝓞 K)}

def thetaError (a : (𝓞 K ⧸ d)ˣ) (F : Arch K → ℂ) (g : Ideal (𝓞 K) → 𝓞 K)
    (I : Ideal (𝓞 K)) : ℂ :=
  (if I.absNorm.Prime then (Real.log I.absNorm:ℂ) * orbitResidue a F (g I) else 0) -
    primeFactor d * orbitSum F (g I)

theorem theta_orbit_uniform (K : Type) [Field K] [NumberField K]
    (a : ℝ) (ha : 0 < a) (A B : ℝ) (hA : 0 < A) (hB : 0 ≤ B) :
    ∀ᶠ H : ℕ in atTop, ∀ X : ℝ, (H:ℝ)^a ≤ X → ∀ d : Ideal (𝓞 K), d ≠ 0 →
      (d.absNorm:ℝ) ≤ (Real.log H)^B → ∀ {J : (Ideal (𝓞 K))⁰}, IsCoprime J.val d →
      ∀ {g : Ideal (𝓞 K) → 𝓞 K}, HasGenerators J g →
      ∀ (u : (𝓞 K ⧸ d)ˣ) (F : Arch K → ℂ), ShellWeight F ((Real.log H)^B) →
      ‖∑ I ∈ classBall J ⌊X⌋₊, thetaError u F g I‖ ≤ X/(Real.log H)^A := by
  have h := vm_orbit_uniform K a ha (A+1) B (by positivity) hB
  have h' := nonprime_orbit_error K a ha (A+1) B hB
  filter_upwards [h,h',polylog_range ha,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 2]
    with H h₀ h₁ hpoly hl
  intro X hx d hd hn J hc g hg u F hF
  have hw := h₀ X hx d hd hn hc hg u F hF
  have he := h₁ X hx d hd hg u F hF
  let S := classBall J ⌊X⌋₊
  let p (I : Ideal (𝓞 K)) := I.absNorm.Prime
  let w (I : Ideal (𝓞 K)) := (vm I:ℂ) * orbitResidue u F (g I)
  have hid : (∑ I ∈ S, thetaError u F g I) =
      ((∑ I ∈ S, w I) - primeFactor d*∑ I ∈ S, orbitSum F (g I)) -
       ∑ I ∈ S with ¬p I, w I := by
    rw [←sum_filter_add_sum_filter_not S p w,sub_right_comm,add_sub_cancel_right]
    simp only [thetaError,sum_sub_distrib,←mul_sum]
    rw [← sum_filter (p:=fun I : Ideal (𝓞 K) => I.absNorm.Prime)]
    refine congrArg (· - _) (sum_congr rfl fun I hi => ?_)
    have hp : Prime I := UniqueFactorizationMonoid.irreducible_iff_prime.mp
      (Ideal.irreducible_of_irreducible_absNorm ((Nat.irreducible_iff_nat_prime _).mpr (mem_filter.mp hi).2))
    dsimp only [w]
    rw [vm_prime hp]
  change ‖∑ I ∈ S, thetaError u F g I‖ ≤ _
  rw [hid]
  apply (norm_sub_le _ _).trans
  apply (add_le_add hw he).trans
  change 2 ≤ Real.log H at hl
  have hp : 0 < Real.log H := by linarith
  have hx0 := zero_lt_one.trans (hpoly X hx).1
  rw [←add_div,Real.rpow_add_one hp.ne',div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ X*(Real.log H)^A)]

theorem classBall_mono (J : (Ideal (𝓞 K))⁰) {x y : ℝ} (hxy : x ≤ y) :
    classBall J ⌊x⌋₊ ⊆ classBall J ⌊y⌋₊ := by
  intro I hi
  obtain ⟨hm,hc⟩ := mem_filter.mp hi
  obtain ⟨hn,hb⟩ := mem_idealBall.mp hm
  exact mem_filter.mpr ⟨mem_idealBall.mpr ⟨hn,hb.trans (Nat.floor_mono hxy)⟩,hc⟩

def classWindow (J : (Ideal (𝓞 K))⁰) (x y : ℝ) :=
  classBall J ⌊y⌋₊ \ classBall J ⌊x⌋₊

theorem mem_classWindow {J : (Ideal (𝓞 K))⁰} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    {I : Ideal (𝓞 K)} :
    I ∈ classWindow J x y ↔ idealClass I = (ClassGroup.mk0 J)⁻¹ ∧
      x < (I.absNorm:ℝ) ∧ (I.absNorm:ℝ) ≤ y := by
  simp only [classWindow,classBall,Finset.mem_sdiff,mem_filter, mem_idealBall,
    Nat.le_floor_iff hx,Nat.le_floor_iff hy]
  constructor
  · rintro ⟨⟨⟨hn,hb⟩,hc⟩,hnot⟩
    exact ⟨hc,lt_of_not_ge (fun he => hnot ⟨⟨hn,he⟩,hc⟩),hb⟩
  rintro ⟨hc,hx',hy'⟩
  have hn : I ≠ 0 := fun h => (hx.trans_lt hx').ne' (by simp [h])
  exact ⟨⟨⟨hn,hy'⟩,hc⟩,fun he => hx'.not_ge he.1.2⟩

theorem classWindow_sum {J : (Ideal (𝓞 K))⁰} {x y : ℝ} (hxy : x ≤ y)
    (W : Ideal (𝓞 K) → ℂ) :
    ∑ I ∈ classWindow J x y, W I =
      (∑ I ∈ classBall J ⌊y⌋₊, W I) - ∑ I ∈ classBall J ⌊x⌋₊, W I :=
  sum_sdiff_eq_sub (classBall_mono J hxy)

end
end MaynardMixedModes

namespace MaynardMixedModes

open NumberField CMGold MaynardFiniteRay MaynardClassOrbit Filter Finset
open scoped Classical nonZeroDivisors
noncomputable section

variable {K : Type} [Field K] [NumberField K]

private theorem telescope (f : ℕ → ℝ) {i N : ℕ} (hi : i ≤ N) :
    f i = f N + ∑ n ∈ range N, if i ≤ n then f n-f (n+1) else 0 := by
  have he : (range N).filter (fun n => i ≤ n) = Ico i N := by
    ext n
    simp only [mem_filter,mem_range,mem_Ico,and_comm]
  rw [←sum_filter (s:=range N) (fun n => i ≤ n) (fun n => f n-f (n+1)),he]
  have h := sum_Ico_sub (fun n => -f n) hi
  simp only [neg_sub_neg] at h
  rw [h]
  ring

theorem antitone_weight_bound {ι : Type} (S : Finset ι) (k : ι → ℕ) (w : ι → ℂ)
    {N : ℕ} (hk : ∀ i ∈ S, k i ≤ N) (f : ℕ → ℝ) (hf : Antitone f) (hN : 0 ≤ f N)
    {E : ℝ} (h : ∀ n ≤ N, ‖∑ i ∈ S with k i ≤ n, w i‖ ≤ E) :
    ‖∑ i ∈ S, (f (k i):ℂ)*w i‖ ≤ f 0 * E := by
  let d (n : ℕ) := f n-f (n+1)
  let P (n : ℕ) := ∑ i ∈ S with k i ≤ n, w i
  have hid : (∑ i ∈ S, (f (k i):ℂ)*w i) =
      (f N:ℂ)*P N + ∑ n ∈ range N, (d n:ℂ)*P n := by
    have hp : P N = ∑ i ∈ S, w i := by unfold P;rw [filter_true_of_mem hk]
    rw [hp,mul_sum]
    have he (n : ℕ) : (d n:ℂ)*P n = ∑ i ∈ S, if k i ≤ n then (d n:ℂ)*w i else 0 := by
      unfold P
      rw [mul_sum,sum_filter]
    simp_rw [he]
    rw [sum_comm,←sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [telescope f (hk _ hi),Complex.ofReal_add,Complex.ofReal_sum,add_mul,sum_mul]
    congr 1
    apply sum_congr rfl
    intro n _
    split <;> simp [d]
  have he : f 0 = f N + ∑ n ∈ range N, d n := by
    simpa only [Nat.zero_le,↓reduceIte,d] using telescope f (Nat.zero_le N)
  rw [hid,he,add_mul,sum_mul]
  apply (norm_add_le _ _).trans
  refine add_le_add ?_ (norm_sum_le_of_le _ ?_)
  · rw [norm_mul,Complex.norm_of_nonneg hN]
    exact mul_le_mul_of_nonneg_left (h N le_rfl) hN
  intro n hn
  have hd : 0 ≤ d n := sub_nonneg.mpr (hf (Nat.le_succ n))
  rw [norm_mul,Complex.norm_of_nonneg hd]
  exact mul_le_mul_of_nonneg_left (h n (mem_range.mp hn).le) hd

theorem classWindow_antitone {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    {J : (Ideal (𝓞 K))⁰} (w : Ideal (𝓞 K) → ℂ)
    (f : ℕ → ℝ) (hf : Antitone f) (hf' : 0 ≤ f ⌊y⌋₊)
    {E : ℝ} (h : ∀ t : ℝ, x ≤ t → t ≤ y → ‖∑ I ∈ classBall J ⌊t⌋₊, w I‖ ≤ E) :
    ‖∑ I ∈ classWindow J x y, (f I.absNorm:ℂ)*w I‖ ≤ f 0 * (E+E) := by
  have hy := hx.trans hxy
  let S := classWindow J x y
  have hk (I) (hi : I ∈ S) : I.absNorm ≤ ⌊y⌋₊ :=
    Nat.le_floor ((mem_classWindow hx hy).mp hi).2.2
  apply antitone_weight_bound S Ideal.absNorm w hk f hf hf'
  intro n hn
  let t := max x (n:ℝ)
  have ht : x ≤ t := le_max_left ..
  have ht' : t ≤ y := max_le hxy ((Nat.le_floor_iff hy).mp hn)
  have he : S.filter (fun I => I.absNorm ≤ n) = classWindow J x t := by
    ext I
    simp only [S,mem_filter,mem_classWindow hx hy,mem_classWindow hx (hx.trans ht)]
    constructor
    · rintro ⟨⟨hc,hi,_⟩,hn'⟩
      exact ⟨hc,hi,(Nat.cast_le.mpr hn').trans (le_max_right _ _)⟩
    rintro ⟨hc,hi,hb⟩
    refine ⟨⟨hc,hi,hb.trans ht'⟩,Nat.cast_le (α:=ℝ) |>.mp ?_⟩
    exact (le_max_iff.mp hb).resolve_left hi.not_ge
  rw [he,classWindow_sum ht]
  exact (norm_sub_le _ _).trans (add_le_add (h t ht ht') (h x le_rfl hxy))

theorem classWindow_div_log {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y)
    {J : (Ideal (𝓞 K))⁰} (w : Ideal (𝓞 K) → ℂ)
    {E : ℝ} (h : ∀ t : ℝ, x ≤ t → t ≤ y → ‖∑ I ∈ classBall J ⌊t⌋₊, w I‖ ≤ E) :
    ‖∑ I ∈ classWindow J x y, w I / (Real.log I.absNorm:ℂ)‖ ≤ (E+E)/Real.log x := by
  let f (n : ℕ) := (Real.log (max x (n:ℝ)))⁻¹
  have hx0 := zero_lt_one.trans hx
  have hp (n : ℕ) : 0 < Real.log (max x (n:ℝ)) := Real.log_pos (hx.trans_le (le_max_left ..))
  have hf : Antitone f := by
    intro m n hmn
    simpa only [f,one_div] using one_div_le_one_div_of_le (hp m)
      (Real.log_le_log (hx0.trans_le (le_max_left ..)) (max_le_max le_rfl (Nat.cast_le.mpr hmn)))
  have ht := classWindow_antitone hx0.le hxy w f hf (inv_pos.mpr (hp _)).le h
  have he : (∑ I ∈ classWindow J x y, w I / (Real.log I.absNorm:ℂ)) =
      ∑ I ∈ classWindow J x y, (f I.absNorm:ℂ)*w I := by
    apply sum_congr rfl
    intro I hi
    have hI := ((mem_classWindow hx0.le (hx0.le.trans hxy)).mp hi).2.1
    rw [show f I.absNorm = _ by unfold f;rw [max_eq_right hI.le],
      Complex.ofReal_inv,inv_mul_eq_div]
  have he' : f 0 = (Real.log x)⁻¹ := by simp only [f,Nat.cast_zero,max_eq_left hx0.le]
  rw [he',inv_mul_eq_div] at ht
  rw [he]
  exact ht

end
end MaynardMixedModes

namespace MaynardMixedModes

open NumberField CMGold MaynardFiniteRay MaynardClassOrbit Filter Finset
open scoped Classical nonZeroDivisors

theorem prime_orbit_window (K : Type) [Field K] [NumberField K]
    (a : ℝ) (ha : 0 < a) (A B : ℝ) (hA : 0 < A) (hB : 0 ≤ B) :
    ∀ᶠ H : ℕ in atTop, ∀ X Y : ℝ, (H:ℝ)^a ≤ X → X ≤ Y →
      ∀ d : Ideal (𝓞 K), d ≠ 0 → (d.absNorm:ℝ) ≤ (Real.log H)^B →
      ∀ {J : (Ideal (𝓞 K))⁰}, IsCoprime J.val d →
      ∀ {g : Ideal (𝓞 K) → 𝓞 K}, HasGenerators J g →
      ∀ (u : (𝓞 K ⧸ d)ˣ) (F : Arch K → ℂ), ShellWeight F ((Real.log H)^B) →
      ‖(∑ I ∈ classWindow J X Y with I.absNorm.Prime, orbitResidue u F (g I)) -
        primeFactor d * ∑ I ∈ classWindow J X Y, orbitSum F (g I)/(Real.log I.absNorm:ℂ)‖ ≤
        Y/(Real.log H)^A := by
  have h := theta_orbit_uniform K a ha A B hA hB
  have ht := (tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h,polylog_range ha,(Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 2,
    eventually_gt_atTop (1:ℕ)] with H h₁ hpoly h₂ hH
  intro X Y hx hxy d hd hn J hc g hg u F hF
  have hX := (hpoly X hx).1
  have hx0 := zero_lt_one.trans hX
  have hy0 := hx0.trans_le hxy
  have hL := Real.log_pos (show 1 < (H:ℝ) by exact_mod_cast hH)
  have hz : 2 ≤ Real.log X := h₂.trans (Real.log_le_log
    (Real.rpow_pos_of_pos (show 0 < (H:ℝ) by exact_mod_cast zero_lt_one.trans hH) _) hx)
  have he (t : ℝ) (hl : X ≤ t) (hu : t ≤ Y) :
      ‖∑ I ∈ classBall J ⌊t⌋₊, thetaError u F g I‖ ≤ Y/(Real.log H)^A :=
    (h₁ t (hx.trans hl) d hd hn hc hg u F hF).trans
      (div_le_div_of_nonneg_right hu (by positivity))
  have bound := classWindow_div_log hX hxy (thetaError u F g) he
  have hid : (∑ I ∈ classWindow J X Y, thetaError u F g I / (Real.log I.absNorm:ℂ)) =
      (∑ I ∈ classWindow J X Y with I.absNorm.Prime, orbitResidue u F (g I)) -
       primeFactor d * ∑ I ∈ classWindow J X Y, orbitSum F (g I)/(Real.log I.absNorm:ℂ) := by
    rw [sum_filter,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro I hi
    have hI := (mem_classWindow hx0.le hy0.le).mp hi
    have hne : (Real.log I.absNorm:ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.log_pos (hX.trans hI.2.1)).ne'
    rw [thetaError,sub_div,mul_div_assoc]
    split
    · rw [mul_div_cancel_left₀ _ hne]
    rw [zero_div]
  rw [← hid]
  apply bound.trans
  rw [div_le_iff₀ (Real.log_pos hX),←two_mul,mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left hz (by positivity)

end MaynardMixedModes
