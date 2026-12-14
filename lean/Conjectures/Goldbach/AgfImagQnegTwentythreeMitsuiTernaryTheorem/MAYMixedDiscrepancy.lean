import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.MAYSignedUniform
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.MAYRayGeneratorUniform
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.MAYMixedApprox

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on sudaoer, goldbach-proofs, Maynard2020IncompleteNormFormsAsymptotic4k,
-- revision f4ef75465d2f098184841c6659f81293635ed421.

namespace MaynardFiniteRay

open NumberField CMGold Filter Topology
open scoped Classical

noncomputable section

variable {K : Type} [Field K] [NumberField K] {ψ : Arch K → ℂ} {L : ℝ}

def InMixedSpace (y : Arch K) : Prop := ∀ v : InfinitePlace K, v.IsReal → (y v).im = 0

theorem mixed_round {y : Arch K} (hy : InMixedSpace y) (t : ℝ) :
    ∃ z : 𝓞 K, ‖emb z - t • y‖ ≤ ‖(mixedCoord K).symm.toContinuousLinearMap‖ := by
  let u : mixedEmbedding.mixedSpace K :=
    (fun v => (t • y v.val).re, fun v => t • y v.val)
  obtain ⟨z,hz⟩ := round_mixed u
  refine ⟨z,(pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_⟩
  intro v
  rw [Pi.sub_apply,Pi.smul_apply]
  rcases v.isReal_or_isComplex with hv|hv
  · let w : RealIndex K := ⟨v,hv⟩
    have h := (norm_le_pi_norm (mixedEmbedding K (z:K)-u).1 w).trans
      ((norm_fst_le (mixedEmbedding K (z:K)-u)).trans hz)
    change ‖realValue w z - (t • y v).re‖ ≤ _ at h
    have hy' : ((t • y v).re:ℂ) = t • y v := by
      refine Complex.ext rfl ?_
      simp [Complex.real_smul,hy v hv]
    rw [←Complex.norm_real,Complex.ofReal_sub,realValue_cast,hy'] at h
    exact h
  · let w : {w : InfinitePlace K // w.IsComplex} := ⟨v,hv⟩
    exact (norm_le_pi_norm (mixedEmbedding K (z:K)-u).2 w).trans
      ((norm_snd_le (mixedEmbedding K (z:K)-u)).trans hz)

theorem mixed_approx {y : Arch K} (hy : InMixedSpace y) :
    ∃ z : ℝ → 𝓞 K, Tendsto (fun t : ℝ => t⁻¹ • emb (z t)) atTop (𝓝 y) := by
  choose z hz using mixed_round hy
  refine ⟨z,tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  let M := ‖(mixedCoord K).symm.toContinuousLinearMap‖
  have ht : Tendsto (fun t : ℝ => t⁻¹*M) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜:=ℝ)).mul_const M
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ ht
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have he : t⁻¹ • emb (z t)-y = t⁻¹ • (emb (z t) - t • y) := by
    rw [smul_sub,inv_smul_smul₀ ht.ne']
  rw [he,norm_smul_of_nonneg (by positivity : 0 ≤ t⁻¹)]
  exact mul_le_mul_of_nonneg_left (hz t) (by positivity)

theorem mixed_root {x : 𝓞 K} (hx : x ≠ 0) (hs : signature x = 1) :
    ∃ y : Arch K, InMixedSpace y ∧ (∀ v, y v ≠ 0) ∧ y*y = emb x := by
  have h (v : InfinitePlace K) : ∃ a : ℂ, (v.IsReal → a.im = 0) ∧ a*a = emb x v := by
    by_cases hv : v.IsReal
    · let w : RealIndex K := ⟨v,hv⟩
      have hp := (signature_eq_one hx).mp hs v hv
      rw [← show (realValue w x:ℂ) = v.embedding (x:K) from realValue_cast w x,
        Complex.ofReal_re] at hp
      refine ⟨(Real.sqrt (realValue w x):ℂ),fun _ => Complex.ofReal_im _,?_⟩
      rw [← Complex.ofReal_mul,←sq,Real.sq_sqrt hp.le,realValue_cast]
      rfl
    obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (emb x v) (by decide : 0 < 2)
    exact ⟨a,fun hv' => (hv hv').elim,(sq a).symm.trans ha⟩
  choose y hy he using h
  refine ⟨y,hy,fun v hv => emb_ne_zero hx v ?_,funext he⟩
  rw [←he,hv,mul_zero]

theorem mode_continuous (hψ : GoodMode ψ L) {y : Arch K} (hy : ∀ v, y v ≠ 0) :
    ContinuousAt ψ y := by
  obtain ⟨v, _, hv⟩ := Finset.exists_min_image Finset.univ (fun v => ‖y v‖) Finset.univ_nonempty
  let r := ‖y v‖/2
  have hr : 0 < r := half_pos (norm_pos_iff.mpr (hy v))
  have ht (w : InfinitePlace K) : r < ‖y w‖ :=
    (half_lt_self (norm_pos_iff.mpr (hy v))).trans_le (hv w (Finset.mem_univ _))
  have he : ∀ᶠ x : Arch K in 𝓝 y, ∀ w, r < ‖x w‖ := eventually_all.mpr
    (fun w => ((continuous_apply w).norm.continuousAt.eventually (lt_mem_nhds (ht w))))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hd : Tendsto (fun x : Arch K => L * ‖x-y‖ / r) (𝓝 y) (𝓝 0) := by
    simpa using ((((continuousAt_id (x:=y)).sub_const y).norm.const_mul L).div_const r)
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hd
  filter_upwards [he] with x hx
  exact hψ.lip x y r hr (fun w => (hx w).le) (fun w => (ht w).le)

theorem mode_square_one_positive (hψ : GoodMode ψ L)
    (hsq : ∀ x : 𝓞 K, x ≠ 0 → ψ (emb x)^2 = 1)
    {x : 𝓞 K} (hx : x ≠ 0) (hs : signature x = 1) : ψ (emb x) = 1 := by
  obtain ⟨y,hm,hy,he⟩ := mixed_root hx hs
  obtain ⟨z,hz⟩ := mixed_approx hm
  have ht := ((mode_continuous hψ hy).tendsto.comp hz).pow 2
  have hy0 : y ≠ 0 := by
    obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace K))
    exact fun h => hy v (congrFun h v)
  rw [←he,hψ.mul hy hy,←sq]
  apply tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds
  filter_upwards [hz.eventually_ne hy0,eventually_gt_atTop (0:ℝ)] with t hne ht0
  have hn : z t ≠ 0 := fun h => hne (by rw [h,emb_zero,smul_zero])
  change ψ (t⁻¹ • emb (z t)) ^ 2 = 1
  rw [hψ.scale _ (emb_ne_zero hn) _ (by positivity),hsq _ hn]

theorem mode_depends_on_signature (hψ : GoodMode ψ L)
    (hsq : ∀ x : 𝓞 K, x ≠ 0 → ψ (emb x)^2 = 1)
    {x y : 𝓞 K} (hx : x ≠ 0) (hy : y ≠ 0) (he : signature x = signature y) :
    ψ (emb x) = ψ (emb y) := by
  have hsig : signature (x*y) = 1 := by rw [signature_mul hx hy,he,←sq,signature_sq]
  have hprod := mode_square_one_positive hψ hsq (mul_ne_zero hx hy) hsig
  rw [emb_mul,hψ.mul (emb_ne_zero hx) (emb_ne_zero hy)] at hprod
  exact mul_right_cancel₀ (angular_mode_ne_zero hψ hy) (hprod.trans
    ((sq _).symm.trans (hsq y hy)).symm)

theorem classify_real_mode (hψ : GoodMode ψ L) (hsq : ∀ x : 𝓞 K, x ≠ 0 → ψ (emb x)^2 = 1) :
    ∃ ρ : Signs K →* ℂ, ∀ x : 𝓞 K, x ≠ 0 → ψ (emb x) = ρ (signature x) := by
  choose f hf he using (signature_surjective (K:=K))
  let ρ : Signs K →* ℂ :=
    { toFun := fun s => ψ (emb (f s))
      map_one' := mode_square_one_positive hψ hsq (hf 1) (he 1)
      map_mul' := by
        intro a b
        rw [←hψ.mul (emb_ne_zero (hf a)) (emb_ne_zero (hf b)),←emb_mul]
        exact mode_depends_on_signature hψ hsq (hf _) (mul_ne_zero (hf a) (hf b))
          (by rw [signature_mul (hf a) (hf b),he,he,he]) }
  exact ⟨ρ,fun x hx => mode_depends_on_signature hψ hsq hx (hf _) (he _).symm⟩

theorem all_modes_log_uniform (K : Type) [Field K] [NumberField K]
    (A B : ℝ) (hA : 0 < A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ d : Ideal (𝓞 K), d ≠ 0 →
      (d.absNorm:ℝ) ≤ (Real.log x)^B →
      ∀ (χ : MulChar (𝓞 K ⧸ d) ℂ) {ψ : Arch K → ℂ} {L : ℝ}, GoodMode ψ L →
      L ≤ (Real.log x)^B → (χ ≠ 1 ∨ ∃ a : 𝓞 K, a ≠ 0 ∧ ψ (emb a) ≠ 1) →
      ∀ ξ, AngularRealizes χ ψ ξ →
      ‖∑ J ∈ idealBall K ⌊x⌋₊, (vm J:ℂ)*ξ J‖ ≤ C*x/(Real.log x)^A := by
  obtain ⟨C,hC,h⟩ := angular_log_uniform_of_mode K A B hA hB
  obtain ⟨D,hD,h'⟩ := signed_log_uniform K A B hA hB
  refine ⟨max C D,hC.trans_le (le_max_left ..),?_⟩
  filter_upwards [h,h',eventually_gt_atTop (1:ℝ)] with x hx hx' hx1
  intro d hd hn χ ψ L hψ hL hnon ξ hξ
  have hx0 := zero_lt_one.trans hx1
  have hl := Real.log_pos hx1
  by_cases hs : ∃ a : 𝓞 K, a ≠ 0 ∧ ψ (emb a)^2 ≠ 1
  · apply (hx d hd hn χ hψ hL (Or.inr hs) ξ hξ).trans
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hx0.le) (by positivity)
  push Not at hs
  obtain ⟨ρ,he⟩ := classify_real_mode hψ hs
  have hp : χ ≠ 1 ∨ ρ ≠ 1 := by
    rcases hnon with hχ|⟨a,ha,hv⟩
    · exact Or.inl hχ
    exact Or.inr (fun hρ => hv (by rw [he a ha,hρ,MonoidHom.one_apply]))
  have he' : AngularRealizes χ (signMode ρ) ξ := by
    intro a ha
    rw [hξ _ ha,he a ha,signMode_emb _ ha]
  apply (hx' d hd hn χ ρ hp ξ he').trans
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hx0.le) (by positivity)

end
end MaynardFiniteRay

namespace MaynardMixedModes

open NumberField CMGold MaynardFiniteRay MaynardClassChar MaynardClassPower MaynardClassOrbit
open MaynardHeckeBoundary Finset Filter OAI.LargePrimeGaps
open scoped Classical nonZeroDivisors
noncomputable section

variable {K : Type} [Field K] [NumberField K] {J : (Ideal (𝓞 K))⁰}
    {g : Ideal (𝓞 K) → 𝓞 K} {d : Ideal (𝓞 K)} {χ : MulChar (𝓞 K ⧸ d) ℂ}
    {ψ : Arch K → ℂ} {ξ : Ideal (𝓞 K) →*₀ ℂ}

def HasGenerators (J : (Ideal (𝓞 K))⁰) (g : Ideal (𝓞 K) → 𝓞 K) : Prop :=
  ∀ I : Ideal (𝓞 K), I ≠ 0 → idealClass I = (ClassGroup.mk0 J)⁻¹ → I * J.val = spanI (g I)

theorem exists_generators (J : (Ideal (𝓞 K))⁰) : ∃ g, HasGenerators J g := by
  have h (I : Ideal (𝓞 K)) :
      ∃ z : 𝓞 K, I ≠ 0 → idealClass I = (ClassGroup.mk0 J)⁻¹ → I * J.val = spanI z := by
    by_cases hI : I = 0
    · exact ⟨0,fun h _ => (h hI).elim⟩
    by_cases he : idealClass I = (ClassGroup.mk0 J)⁻¹
    · rw [idealClass_eq hI] at he
      obtain ⟨z,_,hz⟩ := ClassGroup.mk0_eq_mk0_inv_iff.mp he
      exact ⟨z,fun _ _ => hz⟩
    exact ⟨0,fun _ h => (he h).elim⟩
  choose g hg using h
  exact ⟨g,hg⟩

theorem HasGenerators.on_ball (hg : HasGenerators J g) {I : Ideal (𝓞 K)} {N : ℕ}
    (hi : I ∈ classBall J N) : g I ≠ 0 ∧ I*J.val = spanI (g I) := by
  obtain ⟨hm,hc⟩ := mem_filter.mp hi
  have hI := (mem_idealBall.mp hm).1
  have he := hg _ hI hc
  exact ⟨fun h => mul_ne_zero hI (nonZeroDivisors.coe_ne_zero J) (he.trans (spanI_eq_zero.mpr h)),he⟩

theorem angular_vm_eq (hg : HasGenerators J g) (hξ : AngularRealizes χ ψ ξ) (N : ℕ) :
    (∑ I ∈ classBall J N, (vm I:ℂ) * χ (Ideal.Quotient.mk d (g I)) * ψ (emb (g I))) =
      ξ J.val * ∑ I ∈ classBall J N, (vm I:ℂ)*ξ I := by
  rw [mul_sum]
  apply sum_congr rfl
  intro I hi
  obtain ⟨hn,he⟩ := hg.on_ball hi
  rw [mul_assoc,←hξ _ hn,←he,map_mul]
  ring

theorem class_projection_plain {N : ℕ} {E : ℝ} (J : (Ideal (𝓞 K))⁰)
    (h : ∀ ρ : Character K, ‖∑ I ∈ idealBall K N, (idealTwist ρ*ξ) I‖ ≤ E) :
    ‖∑ I ∈ classBall J N, ξ I‖ ≤ E := by
  let F (D : ClassGroup (𝓞 K)) := ∑ I ∈ idealBall K N, (idealTwist (dual K D)*ξ) I
  let C := (ClassGroup.mk0 J)⁻¹
  have he : dual K 1 C⁻¹ = 1 := by rw [map_one,MonoidHom.one_apply]
  have hf : ∑ D, dual K D C⁻¹ * F D = (classNumber K:ℂ) * ∑ I ∈ classBall J N, ξ I := by
    simp only [F,mul_sum,classBall]
    rw [sum_comm,sum_filter]
    apply sum_congr rfl
    intro I hi
    have hn := (mem_idealBall.mp hi).1
    have hd (D : ClassGroup (𝓞 K)) :
        dual K D C⁻¹ * (idealTwist (dual K D)*ξ) I =
          dual K D (C⁻¹ * idealClass I) * ξ I := by
      change dual K D C⁻¹ * (idealTwist (dual K D) I * ξ I) = _
      rw [idealTwist_apply _ hn, ← mul_assoc,← map_mul]
    rw [sum_congr rfl (fun D _ => hd D),← sum_mul,sum_dual,inv_mul_eq_one]
    change _ = if idealClass I=C then (classNumber K:ℂ) * ξ I else 0
    by_cases hc : idealClass I = C
    · simp [hc]
    simp [hc,Ne.symm hc]
  have ht := average_projection_bound (F:=F) (w:=fun D => dual K D C⁻¹) (E:=E)
    (g:=0) (fun D => norm_class_char _ _) he hf
    (by simpa only [F,sub_zero] using h (dual K 1)) (fun D _ => h (dual K D))
  simpa only [zero_div,sub_zero] using ht

theorem class_count_power (K : Type) [Field K] [NumberField K] :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x : ℝ, 1 ≤ x → ∀ J : (Ideal (𝓞 K))⁰,
      |((classBall J ⌊x⌋₊).card:ℝ) - x*classDensity K| ≤ B * x^(1-saving K) := by
  obtain ⟨B,hB,h⟩ := class_error K
  have hc := classDensity_pos K
  have he : 0 ≤ 1-saving K := by linarith [(saving_bounds K).2]
  refine ⟨B+classDensity K,by linarith,fun x hx J => ?_⟩
  have hN : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have hb := h (ClassGroup.mk0 J) _ hN
  rw [classBall,mk_representative] at hb
  rw [add_mul]
  apply (abs_sub_le _ ((⌊x⌋₊:ℝ)*classDensity K) _).trans
  apply add_le_add
  · exact hb.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le (zero_le_one.trans hx)) he)
      (zero_le_one.trans hB))
  rw [← sub_mul,abs_mul,abs_of_pos hc,abs_of_nonpos
    (sub_nonpos.mpr (Nat.floor_le (zero_le_one.trans hx))),mul_comm]
  exact mul_le_mul_of_nonneg_left ((show -((⌊x⌋₊:ℝ)-x) ≤ 1 by
    linarith [Nat.lt_floor_add_one x]).trans (Real.one_le_rpow hx he)) hc.le

theorem class_count_log (K : Type) [Field K] [NumberField K] (A : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ x : ℝ in atTop, ∀ J : (Ideal (𝓞 K))⁰,
      |((classBall J ⌊x⌋₊).card:ℝ) - x*classDensity K| ≤ B*x/(Real.log x)^A := by
  obtain ⟨B,hB,h⟩ := class_count_power K
  have hB0 := zero_lt_one.trans_le hB
  refine ⟨B,hB0,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ),
    eventually_log_rpow_le_rpow A (saving_bounds K).1] with x hx hl
  intro J
  have hx0 := zero_lt_one.trans hx
  apply (h x hx.le J).trans
  rw [le_div_iff₀ (Real.rpow_pos_of_pos (Real.log_pos hx) _),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hB0.le
  exact (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ x^(1-saving K))).trans_eq
    (by rw [←Real.rpow_add hx0,sub_add_cancel,Real.rpow_one])

def TrivialOnLattice (ψ : Arch K → ℂ) : Prop := ∀ x : 𝓞 K, x ≠ 0 → ψ (emb x) = 1

theorem plain_mode_power (K : Type) [Field K] [NumberField K] :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {ψ : Arch K → ℂ} {L : ℝ}, GoodMode ψ L →
      (∀ u : (𝓞 K)ˣ, ψ (emb (u:𝓞 K)) = 1) → ¬ TrivialOnLattice ψ →
      ∀ {J : (Ideal (𝓞 K))⁰} {g : Ideal (𝓞 K) → 𝓞 K}, HasGenerators J g →
      ∀ N : ℕ, 1 ≤ N → ‖∑ I ∈ classBall J N, ψ (emb (g I))‖ ≤ D*L*(N:ℝ)^(1-saving K) := by
  obtain ⟨C,hC,h⟩ := pure_dir_bound K
  refine ⟨C,hC,?_⟩
  intro ψ L hψ hu hn J g hg N hN
  let e := (1:Ideal (𝓞 K))
  have hχ (u : (𝓞 K)ˣ) :
      (1:MulChar (𝓞 K ⧸ e) ℂ) (Ideal.Quotient.mk e u) * ψ (emb (u:𝓞 K)) = 1 := by
    rw [MulChar.one_apply (u.isUnit.map _),hu,one_mul]
  obtain ⟨ξ,hξ⟩ := exists_angular_realizing _ hψ hχ
  have he (ρ : Ideal (𝓞 K) →*₀ ℂ) (hρ : AngularRealizes (1:MulChar (𝓞 K ⧸ e) ℂ) ψ ρ)
      (x : 𝓞 K) (hx : x ≠ 0) : ρ (spanI x) = ψ (emb x) := by
    rw [hρ x hx,MulChar.one_apply ((unit_residue x).mpr isCoprime_one_right),one_mul]
  have hsum : ∑ I ∈ classBall J N, ψ (emb (g I)) = ξ J.val * ∑ I ∈ classBall J N, ξ I := by
    rw [mul_sum]
    apply sum_congr rfl
    intro I hi
    obtain ⟨hn,he'⟩ := hg.on_ball hi
    rw [←he _ hξ _ hn,←he',map_mul,mul_comm]
  rw [hsum,norm_mul,hξ.norm_of_coprime one_ne_zero hψ J isCoprime_one_right,one_mul]
  apply class_projection_plain
  intro ρ
  unfold TrivialOnLattice at hn
  push Not at hn
  simpa only [saving,deg_eq] using h hψ _ (he _ (hξ.twist ρ)) hn N hN

theorem plain_mode_log (K : Type) [Field K] [NumberField K]
    (A B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      ∀ {ψ : Arch K → ℂ} {L : ℝ}, GoodMode ψ L → L ≤ (Real.log x)^B →
      (∀ u : (𝓞 K)ˣ, ψ (emb (u:𝓞 K)) = 1) →
      ∀ {J : (Ideal (𝓞 K))⁰} {g : Ideal (𝓞 K) → 𝓞 K}, HasGenerators J g →
      ‖(∑ I ∈ classBall J ⌊x⌋₊, ψ (emb (g I))) -
        (if TrivialOnLattice ψ then ((x*classDensity K:ℝ):ℂ) else 0)‖ ≤ C*x/(Real.log x)^A := by
  obtain ⟨C,hC,h⟩ := plain_mode_power K
  obtain ⟨D,hD,h'⟩ := class_count_log K A
  have hC0 := zero_lt_one.trans_le hC
  refine ⟨max C D,hC0.trans_le (le_max_left ..),?_⟩
  filter_upwards [h',eventually_gt_atTop (1:ℝ),
    eventually_log_rpow_le_rpow (B+A) (saving_bounds K).1] with x hx' hx hl
  intro ψ L hψ hL hu J g hg
  have hx0 := zero_lt_one.trans hx
  have hlog := Real.log_pos hx
  by_cases hn : TrivialOnLattice ψ
  · have he : ∑ I ∈ classBall J ⌊x⌋₊, ψ (emb (g I)) = ((classBall J ⌊x⌋₊).card:ℂ) := by
      rw [←nsmul_one,←sum_const]
      exact sum_congr rfl (fun I hi => hn _ (hg.on_ball hi).1)
    rw [ite_eq_left hn,he,← Complex.ofReal_natCast,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact (hx' J).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hx0.le) (by positivity))
  rw [ite_eq_right hn,sub_zero]
  have hN : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx.le)
  have he : 0 ≤ 1-saving K := by linarith [(saving_bounds K).2]
  have hL0 := zero_le_one.trans hψ.one_le
  apply (h hψ hu hn hg _ hN).trans
  calc
    _ ≤ max C D * (Real.log x)^B * x^(1-saving K) :=
      mul_le_mul (mul_le_mul (le_max_left ..) hL hL0 (by positivity))
        (Real.rpow_le_rpow (by positivity) (Nat.floor_le hx0.le) he) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [le_div_iff₀ (by positivity),mul_assoc,mul_assoc,← mul_assoc ((Real.log x)^B),
        mul_right_comm ((Real.log x)^B),
        ←Real.rpow_add hlog]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ x^(1-saving K))).trans_eq
        (by rw [←Real.rpow_add hx0,show saving K+(1-saving K)=1 by ring,Real.rpow_one])

end
end MaynardMixedModes

namespace MaynardMixedModes

open NumberField CMGold MaynardFiniteRay MaynardClassChar MaynardClassPower MaynardClassOrbit
open Finset Filter
open scoped Classical nonZeroDivisors
noncomputable section

theorem mode_vm_log (K : Type) [Field K] [NumberField K]
    (A B : ℝ) (hA : 0 < A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ d : Ideal (𝓞 K), d ≠ 0 →
      (d.absNorm:ℝ) ≤ (Real.log x)^B →
      ∀ (χ : MulChar (𝓞 K ⧸ d) ℂ) {ψ : Arch K → ℂ} {L : ℝ}, GoodMode ψ L →
      L ≤ (Real.log x)^B →
      (∀ u : (𝓞 K)ˣ, χ (Ideal.Quotient.mk d u) * ψ (emb (u:𝓞 K)) = 1) →
      ∀ {J : (Ideal (𝓞 K))⁰}, IsCoprime J.val d →
      ∀ {g : Ideal (𝓞 K) → 𝓞 K}, HasGenerators J g →
      ‖(∑ I ∈ classBall J ⌊x⌋₊, (vm I:ℂ) * χ (Ideal.Quotient.mk d (g I)) * ψ (emb (g I))) -
        (if χ = 1 ∧ TrivialOnLattice ψ then (x:ℂ)/(classNumber K:ℂ) else 0)‖ ≤
        C*x/(Real.log x)^A := by
  obtain ⟨C,hC,h⟩ := all_modes_log_uniform K A B hA hB
  obtain ⟨D,hD,hp⟩ := principal_uniform K 1 zero_lt_one (B+A) (by positivity)
  refine ⟨max C D,hC.trans_le (le_max_left ..),?_⟩
  filter_upwards [h,hp,eventually_gt_atTop (1:ℝ)] with x hx hx' hx1
  intro d hd hn χ ψ L hψ hL hu J hc g hg
  have hx0 := zero_lt_one.trans hx1
  have hl := Real.log_pos hx1
  obtain ⟨ξ,hξ⟩ := exists_angular_realizing χ hψ hu
  rw [angular_vm_eq hg hξ]
  by_cases hm : χ = 1 ∧ TrivialOnLattice ψ
  · rw [ite_eq_left hm]
    obtain ⟨rfl,ht⟩ := hm
    have hreal : Realizes (1:MulChar (𝓞 K ⧸ d) ℂ) ξ := by
      intro x hx
      rw [hξ _ hx,ht _ hx,mul_one]
    apply (hx' d hd ξ hreal J hc).trans
    rw [Real.rpow_one,Real.rpow_add hl]
    calc
      _ ≤ max C D*(Real.log x)^B*x/((Real.log x)^B*(Real.log x)^A) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul (le_max_right ..) hn (by positivity) (by positivity)) hx0.le) (by positivity)
      _ = _ := by field_simp
  have hn' : χ ≠ 1 ∨ ∃ a : 𝓞 K, a ≠ 0 ∧ ψ (emb a) ≠ 1 := by
    by_contra! he
    exact hm ⟨he.1,he.2⟩
  rw [ite_eq_right hm,sub_zero,norm_mul,hξ.norm_of_coprime hd hψ J hc,one_mul]
  apply le_trans _ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left C D) hx0.le) (by positivity))
  exact uniform_class_projection _ (fun ρ => hx d hd hn χ hψ hL hn' _ (hξ.twist ρ))

variable {K : Type} [Field K] [NumberField K] {d : Ideal (𝓞 K)}

def discrepancy (χ : MulChar (𝓞 K ⧸ d) ℂ) (g : Ideal (𝓞 K) → 𝓞 K)
    (I : Ideal (𝓞 K)) : ℂ :=
  (vm I:ℂ)*χ (Ideal.Quotient.mk d (g I)) -
    if χ = 1 then ((dedekindZeta_residue K:ℂ))⁻¹ else 0

theorem mode_discrepancy (K : Type) [Field K] [NumberField K]
    (A B : ℝ) (hA : 0 < A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ d : Ideal (𝓞 K), d ≠ 0 →
      (d.absNorm:ℝ) ≤ (Real.log x)^B →
      ∀ (χ : MulChar (𝓞 K ⧸ d) ℂ) {ψ : Arch K → ℂ} {L : ℝ}, GoodMode ψ L →
      L ≤ (Real.log x)^B →
      (∀ u : (𝓞 K)ˣ, χ (Ideal.Quotient.mk d u) * ψ (emb (u:𝓞 K)) = 1) →
      ∀ {J : (Ideal (𝓞 K))⁰}, IsCoprime J.val d →
      ∀ {g : Ideal (𝓞 K) → 𝓞 K}, HasGenerators J g →
      ‖∑ I ∈ classBall J ⌊x⌋₊, discrepancy χ g I * ψ (emb (g I))‖ ≤ C*x/(Real.log x)^A := by
  obtain ⟨C,hC,h⟩ := mode_vm_log K A B hA hB
  obtain ⟨D,hD,hp⟩ := plain_mode_log K A B
  let R := dedekindZeta_residue K
  have hR : 0 < R := dedekindZeta_residue_pos K
  refine ⟨C+R⁻¹*D,by positivity,?_⟩
  filter_upwards [h,hp,eventually_gt_atTop (1:ℝ)] with x hx hx' hx1
  intro d hd hn χ ψ L hψ hL hu J hc g hg
  have hmain := hx d hd hn χ hψ hL hu hc hg
  have hx0 := zero_lt_one.trans hx1
  have hl := Real.log_pos hx1
  by_cases hχ : χ = 1
  · subst χ
    have hu' (u : (𝓞 K)ˣ) : ψ (emb (u:𝓞 K)) = 1 := by
      have he := hu u
      rwa [MulChar.one_apply (u.isUnit.map _),one_mul] at he
    have hplain := hx' hψ hL hu' hg
    let a : ℂ := if TrivialOnLattice ψ then ((x*classDensity K:ℝ):ℂ) else 0
    have he : (if TrivialOnLattice ψ then (x:ℂ)/(classNumber K:ℂ) else 0) =
        (R:ℂ)⁻¹*a := by
      unfold a
      split
      · have hR' := Complex.ofReal_ne_zero.mpr hR.ne'
        rw [classDensity,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_natCast]
        change _ = (R:ℂ)⁻¹ * ((x:ℂ)*((R:ℂ)/(classNumber K:ℂ)))
        field_simp
      · rw [mul_zero]
    simp only [true_and,he] at hmain
    simp only [discrepancy,↓reduceIte,sub_mul,sum_sub_distrib,← Finset.mul_sum]
    let W := ∑ I ∈ classBall J ⌊x⌋₊, (vm I:ℂ) * (1:MulChar (𝓞 K ⧸ d) ℂ)
      (Ideal.Quotient.mk d (g I)) * ψ (emb (g I))
    let U := ∑ I ∈ classBall J ⌊x⌋₊, ψ (emb (g I))
    change ‖W - (R:ℂ)⁻¹*U‖ ≤ _
    rw [show W - (R:ℂ)⁻¹*U = (W-(R:ℂ)⁻¹*a) - (R:ℂ)⁻¹*(U-a) by ring]
    apply (norm_sub_le _ _).trans
    rw [norm_mul,norm_inv,Complex.norm_of_nonneg hR.le,add_mul,add_div,
      mul_assoc R⁻¹,mul_div_assoc R⁻¹]
    exact add_le_add hmain (mul_le_mul_of_nonneg_left hplain (by positivity))
  simp only [hχ,false_and,↓reduceIte,sub_zero] at hmain
  simp only [discrepancy,ite_eq_right hχ,sub_zero]
  exact hmain.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hx0.le) (by positivity))

end
end MaynardMixedModes

namespace MaynardMixedModes

open NumberField CMGold MaynardFiniteRay MaynardClassChar MaynardClassPower MaynardClassOrbit
open MaynardExceptional Finset Filter
open scoped Classical nonZeroDivisors
noncomputable section

variable {K : Type} [Field K] [NumberField K] {d : Ideal (𝓞 K)}

structure ArchProfile (χ : MulChar (𝓞 K ⧸ d) ℂ) (F : Arch K → ℂ) (T : ℝ) : Prop where
  bound : ∀ s : DIdx K → ℝ, ‖s‖ ≤ 2 → ‖F (archPoint s)‖ ≤ T
  scale : ∀ x : Arch K, (∀ v, x v ≠ 0) → ∀ r : ℝ, 0 < r → F (r • x) = F x
  unit : ∀ x : Arch K, (∀ v, x v ≠ 0) → ∀ u : (𝓞 K)ˣ,
    χ (Ideal.Quotient.mk d u) * F (emb (u:𝓞 K)*x) = F x
  lip : ∀ s t : DIdx K → ℝ, ‖s‖ ≤ 2 → ‖t‖ ≤ 2 →
    ‖F (archPoint s) - F (archPoint t)‖ ≤ T * ‖s-t‖

theorem discrepancy_mass (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ d : Ideal (𝓞 K), d ≠ 0 →
      ∀ (χ : MulChar (𝓞 K ⧸ d) ℂ) (g : Ideal (𝓞 K) → 𝓞 K) (J : (Ideal (𝓞 K))⁰),
      ∑ I ∈ classBall J ⌊x⌋₊, ‖discrepancy χ g I‖ ≤ C*x := by
  obtain ⟨C,hC,h⟩ := class_vm_uniform K 1 zero_lt_one
  obtain ⟨D,hD,h'⟩ := class_count_log K 1
  let μ := (classNumber K:ℝ)⁻¹
  let R := dedekindZeta_residue K
  have hμ : 0 < μ := inv_pos.mpr (Nat.cast_pos.mpr (classNumber_pos K))
  have hR : 0 < R := dedekindZeta_residue_pos K
  have hdens := classDensity_pos K
  refine ⟨μ+C+(classDensity K + D)*R⁻¹,by positivity,?_⟩
  filter_upwards [h,h',eventually_gt_atTop (1:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with x hc hd hx hl
  intro d hmod χ g J
  have hx0 := zero_lt_one.trans hx
  let : Finite (𝓞 K ⧸ d) := Ring.HasFiniteQuotients.finiteQuotient hmod
  let : Fintype (𝓞 K ⧸ d) := Fintype.ofFinite _
  let S := classBall J ⌊x⌋₊
  have him (I : Ideal (𝓞 K)) : ‖discrepancy χ g I‖ ≤ vm I + R⁻¹ := by
    apply (norm_sub_le _ _).trans
    apply add_le_add
    · rw [norm_mul,Complex.norm_of_nonneg (vm_nonneg _)]
      exact mul_le_of_le_one_right (vm_nonneg _) (character_norm_le_one χ _)
    split
    · rw [norm_inv,Complex.norm_of_nonneg hR.le]
    rw [norm_zero]
    exact (inv_pos.mpr hR).le
  have h₁ : (∑ I ∈ S, vm I) ≤ (μ+C)*x := by
    have h₀ := hc (ClassGroup.mk0 J)⁻¹
    rw [Real.rpow_one] at h₀
    have he : (∑ I ∈ S, vm I)-μ*x ≤ C*x :=
      (le_abs_self _).trans (h₀.trans (div_le_self (by positivity) hl))
    linarith only [he]
  have h₂ : (S.card:ℝ) ≤ (classDensity K+D)*x := by
    have h₀ := hd J
    rw [Real.rpow_one] at h₀
    have he : (S.card:ℝ)-x*classDensity K ≤ D*x :=
      (le_abs_self _).trans (h₀.trans (div_le_self (by positivity) hl))
    linarith only [he]
  apply (sum_le_sum (s:=S) (fun I _ => him I)).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,add_mul,mul_right_comm (classDensity K+D)]
  exact add_le_add h₁ (mul_le_mul_of_nonneg_right h₂ (by positivity))

private theorem aggregate {ι α : Type} {U V E T : ℝ} (S : Finset ι) (D : Finset α)
    (w f : ι → ℂ) (c : α → ℂ) (p : α → ι → ℂ) (hV : 0 ≤ V) (hT : 0 ≤ T) (hE : 0 ≤ E)
    (hw : ∑ i ∈ S, ‖w i‖ ≤ U)
    (hc : ∀ m, ‖c m‖ ≤ T)
    (hp : ∀ m ∈ D, c m ≠ 0 → ‖∑ i ∈ S, w i*p m i‖ ≤ V)
    (he : ∀ i ∈ S, ‖f i - ∑ m ∈ D, c m*p m i‖ ≤ E) :
    ‖∑ i ∈ S, w i * f i‖ ≤ U*E + D.card*T*V := by
  let P (i : ι) := ∑ m ∈ D, c m*p m i
  have h₁ : ‖∑ i ∈ S, w i * (f i-P i)‖ ≤ U*E := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hw hE)
    rw [sum_mul]
    exact norm_sum_le_of_le _ fun i hi => by
      rw [norm_mul];exact mul_le_mul_of_nonneg_left (he i hi) (norm_nonneg _)
  have h₂ : ‖∑ i ∈ S, w i * P i‖ ≤ D.card*T*V := by
    have hsum : ∑ i ∈ S, w i * P i = ∑ m ∈ D, c m * ∑ i ∈ S, w i*p m i := by
      simp only [P,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun m _ => sum_congr rfl fun i _ => mul_left_comm _ _ _
    rw [hsum,mul_assoc,←nsmul_eq_mul,←sum_const]
    apply norm_sum_le_of_le
    intro m hm
    by_cases hz : c m = 0
    · rw [hz,zero_mul,norm_zero]; positivity
    rw [norm_mul]
    exact mul_le_mul (hc m) (hp m hm hz) (norm_nonneg _) hT
  simp only [mul_sub,sum_sub_distrib] at h₁
  exact (norm_le_norm_sub_add _ _).trans (add_le_add h₁ h₂)

theorem freq_budget {ι : Type} [Fintype ι] {ℓ A B : ℝ}
    (hℓ : 5 ≤ ℓ) (hA : 0 < A) (hB : 0 ≤ B) :
    let M := ⌈(ℓ^(A+B))^2⌉₊
    let H := 2*(A+B)+1
    1 ≤ M ∧ ℓ^(A+B) ≤ Real.sqrt M ∧ ((freqBox ι M).card:ℝ) ≤ ℓ^(H*Fintype.card ι) ∧
      ∀ m ∈ freqBox ι M, ‖fun i => (m i:ℝ)‖ + 1 ≤ ℓ^H := by
  intro M H
  let P := ℓ^(A+B)
  have hℓ0 : 0 < ℓ := by linarith
  have hP : 1 ≤ P := Real.one_le_rpow (by linarith) (by positivity)
  have hP0 := zero_lt_one.trans_le hP
  have hP2 := one_le_pow₀ (n:=2) hP
  have hM : P^2 ≤ M := Nat.le_ceil _
  have hM' : (M:ℝ) < P^2+1 := Nat.ceil_lt_add_one (by positivity)
  have hM1 : 1 ≤ M := by exact_mod_cast hP2.trans hM
  have hbound : 2*(M:ℝ)+1 ≤ ℓ^H := by
    rw [show H = (A+B)*2+1 by unfold H;ring, Real.rpow_add_one hℓ0.ne',
      Real.rpow_mul hℓ0.le, Real.rpow_two]
    change _ ≤ P^2*ℓ
    linarith only [hM',hP2,mul_le_mul_of_nonneg_left hℓ (sq_nonneg P)]
  refine ⟨hM1, (Real.sqrt_sq hP0.le).symm.trans_le (Real.sqrt_le_sqrt hM),?_,?_⟩
  · rw [card_freqBox,Real.rpow_mul_natCast hℓ0.le]
    push_cast
    exact pow_le_pow_left₀ (by positivity) hbound _
  intro m hm
  have hnorm : ‖fun i => (m i:ℝ)‖ ≤ (M:ℝ) := by
    refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr fun i => ?_
    have hi := mem_Icc.mp (Fintype.mem_piFinset.mp hm i)
    rw [Real.norm_eq_abs,abs_le]
    exact_mod_cast hi
  linarith [Nat.cast_nonneg (α:=ℝ) M]

theorem balance {x ℓ A B C U V S M T : ℝ}
    (hx : 0 ≤ x) (hℓ : 0 < ℓ) (hC : 0 < C) (hU : 0 < U) (hV : 0 < V)
    (hM : ℓ^(A+B) ≤ Real.sqrt M) (hT : T ≤ ℓ^S) :
    C*x * (U*(ℓ^B+ℓ^B)/Real.sqrt M) + T*ℓ^B*(V*x/ℓ^(S+B+A)) ≤
      (2*C*U+V)*x/ℓ^A := by
  rw [add_mul,add_div (2*C*U*x)]
  apply add_le_add
  · refine (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hM) (mul_nonneg hC.le hx)).trans ?_
    rw [Real.rpow_add hℓ]
    exact le_of_eq (by field_simp;ring)
  · refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hT (by positivity : 0 ≤ ℓ^B))
      (by positivity : 0 ≤ V*x/ℓ^(S+B+A))).trans_eq ?_
    rw [Real.rpow_add hℓ,Real.rpow_add hℓ]
    field_simp

def cross (W : Ideal (𝓞 K) → ℝ) (κ : ℝ) (χ : MulChar (𝓞 K ⧸ d) ℂ)
    (g : Ideal (𝓞 K) → 𝓞 K) (I : Ideal (𝓞 K)) : ℂ :=
  (W I:ℂ)*χ (Ideal.Quotient.mk d (g I)) - if χ = 1 then (κ:ℂ) else 0

theorem discrepancy_eq_cross (χ : MulChar (𝓞 K ⧸ d) ℂ) (g : Ideal (𝓞 K) → 𝓞 K) :
    discrepancy χ g = cross vm (dedekindZeta_residue K)⁻¹ χ g := by
  ext I
  simp only [discrepancy,cross,Complex.ofReal_inv]

theorem transfer_discrepancy (K : Type) [Field K] [NumberField K]
    (A B : ℝ) (hA : 0 < A) (hB : 0 ≤ B) :
    ∃ A' B' U : ℝ, 0 < A' ∧ B ≤ B' ∧ 0 < U ∧ ∀ᶠ H : ℝ in atTop, ∀ X : ℝ, 0 ≤ X →
      ∀ {d : Ideal (𝓞 K)}, d ≠ 0 → (d.absNorm:ℝ) ≤ (Real.log H)^B →
      ∀ (χ : MulChar (𝓞 K ⧸ d) ℂ) (F : Arch K → ℂ), ArchProfile χ F ((Real.log H)^B) →
      ∀ {J : (Ideal (𝓞 K))⁰} {g : Ideal (𝓞 K) → 𝓞 K}, HasGenerators J g →
      ∀ (w : Ideal (𝓞 K) → ℂ) (C V : ℝ), 0 < C → 0 < V →
      (∑ I ∈ classBall J ⌊X⌋₊, ‖w I‖) ≤ C*X →
      (∀ {ψ : Arch K → ℂ} {L : ℝ}, GoodMode ψ L → L ≤ (Real.log H)^B' →
        (∀ u : (𝓞 K)ˣ, χ (Ideal.Quotient.mk d u) * ψ (emb (u:𝓞 K)) = 1) →
        ‖∑ I ∈ classBall J ⌊X⌋₊, w I * ψ (emb (g I))‖ ≤ V*X/(Real.log H)^A') →
      ‖∑ I ∈ classBall J ⌊X⌋₊, w I * F (emb (g I))‖ ≤ (2*C*U+V)*X/(Real.log H)^A := by
  obtain ⟨U,hU,happrox⟩ := MaynardMixedModes.exists_mode_approx K
  obtain ⟨W,hW,hgood⟩ := idealMode_good K
  let H := 2*(A+B)+1
  have hH : 0 < H := by unfold H; positivity
  let S := H * Fintype.card (DIdx K)
  have hS : 0 ≤ S := by unfold S; positivity
  have hU0 := zero_lt_one.trans_le hU
  refine ⟨S+B+A,H+1,U,by positivity,by unfold H;linarith,hU0,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 5,
    Real.tendsto_log_atTop.eventually_ge_atTop W] with x hx hl hw
  intro X hx0 d hd _ χ F hF J g hg w C V hC hV hmass hvx
  let ℓ := Real.log x
  have hℓ : 0 < ℓ := Real.log_pos hx
  have hℓ1 := hW.trans hw
  let M := ⌈(ℓ^(A+B))^2⌉₊
  obtain ⟨hM,hM',hcard,hfreq⟩ := freq_budget (ι:=DIdx K) hl hA hB
  have hMN : 0 < (M:ℝ) := Nat.cast_pos.mpr hM
  obtain ⟨c,hc',hcompat,herr⟩ := happrox hd χ F (ℓ^B) (ℓ^B) (by positivity) (by positivity)
    hF.bound hF.scale hF.unit hF.lip M hM
  refine (aggregate (classBall J ⌊X⌋₊) (freqBox (DIdx K) M) w
    (fun I => F (emb (g I))) c (fun m I => idealMode χ m (emb (g I)))
    (V:=V*X/ℓ^(S+B+A)) (E:=U*(ℓ^B+ℓ^B)/Real.sqrt M)
    (by positivity) (by positivity) (by positivity) hmass hc' ?_
    (fun _ hi => herr _ (emb_ne_zero (hg.on_ball hi).1))).trans
      (balance hx0 hℓ hC hU0 hV hM' hcard)
  intro m hm hne
  have hcomp : Compatible χ m := by_contra fun h => hne (hcompat m h)
  have hLip : W*(‖fun i => (m i:ℝ)‖+1) ≤ ℓ^(H+1) := by
    rw [Real.rpow_add_one hℓ.ne',mul_comm (ℓ^H)]
    exact mul_le_mul hw (hfreq _ hm) (by positivity) hℓ.le
  exact hvx (hgood χ m) hLip hcomp

theorem uniform_discrepancy (K : Type) [Field K] [NumberField K]
    (A B : ℝ) (hA : 0 < A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ d : Ideal (𝓞 K), d ≠ 0 →
      (d.absNorm:ℝ) ≤ (Real.log x)^B →
      ∀ (χ : MulChar (𝓞 K ⧸ d) ℂ) (F : Arch K → ℂ), ArchProfile χ F ((Real.log x)^B) →
      ∀ {J : (Ideal (𝓞 K))⁰}, IsCoprime J.val d →
      ∀ {g : Ideal (𝓞 K) → 𝓞 K}, HasGenerators J g →
      ‖∑ I ∈ classBall J ⌊x⌋₊, discrepancy χ g I * F (emb (g I))‖ ≤ C*x/(Real.log x)^A := by
  obtain ⟨C,hC,hmass⟩ := discrepancy_mass K
  obtain ⟨A',B',U,hA',hB',hU,ht⟩ := transfer_discrepancy K A B hA hB
  obtain ⟨V,hV,hmode⟩ := mode_discrepancy K A' B' hA' (hB.trans hB')
  refine ⟨2*C*U+V,by positivity,?_⟩
  filter_upwards [hmass,hmode,ht,eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with x hcx hvx htx hx hl
  intro d hd hn χ F hF J hc g hg
  have hnd := hn.trans (Real.rpow_le_rpow_of_exponent_le hl hB')
  exact htx x (zero_le_one.trans hx.le) hd hn χ F hF hg _ C V hC hV (hcx _ hd χ g J)
    (fun hψ hL hcomp => hvx d hd hnd χ hψ hL hcomp hc hg)

end
end MaynardMixedModes
