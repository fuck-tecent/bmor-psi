import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part015OppositeHaarChord
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part010PowerWindow
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part003SwitchedDivisorRectangle
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part014BandPowers
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part016RSGaussian
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part004AngleHeatExtend
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part008SecondDecay

-- HeckeParameterProfile
section
open Set MeasureTheory Filter
open scoped ContDiff Topology
namespace YoungWu
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem partial_smooth (F : E × ℝ → ℂ) (hf : ContDiff ℝ ∞ F) (n : ℕ) :
    ContDiff ℝ ∞ (fun v : E × ℝ => iteratedDeriv n (fun x : ℝ => F (v.1,x)) v.2) := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    let G := fun v : E × ℝ => iteratedDeriv n (fun x : ℝ => F (v.1,x)) v.2
    have gd : ContDiff ℝ ∞ G := ih
    have form (v : E × ℝ) : iteratedDeriv (n+1) (fun x : ℝ => F (v.1,x)) v.2 =
        fderiv ℝ G v (0,1) := by
      have aff : HasDerivAt (fun x:ℝ => (v.1,x)) (0,1) v.2 :=
        (hasDerivAt_const v.2 v.1).prodMk (hasDerivAt_id _)
      have h := ((gd.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt v.2 aff
      rw [iteratedDeriv_succ]
      exact h.deriv
    simp_rw [form]
    exact (gd.fderiv_right (by simp)).clm_apply contDiff_const

theorem hurwitz_hecke_parameter_profile (K : Set E) (hk : IsCompact K)
    (F : E × ℝ → ℂ) (hf : ContDiff ℝ ∞ F) {R:ℝ}
    (hz : ∀ a ∈ K, ∀ z : ℝ, z ∉ Icc (-R) R → F (a,z)=0) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ K,
      (∫ z : ℝ, ‖iteratedDeriv n (fun t : ℝ => F (a,t)) z‖) ≤ C := by
  obtain ⟨B,hB⟩ := (hk.prod (isCompact_Icc (a := -R) (b:=R))).exists_bound_of_continuousOn
    (partial_smooth F hf n).continuous.continuousOn
  let I := Icc (-R) R
  refine ⟨max B 0 * volume.real I, by positivity, ?_⟩
  intro a ha
  have sup (z : ℝ) (out : z ∉ I) : iteratedDeriv n (fun t : ℝ => F (a,t)) z = 0 := by
    have ev : (fun t : ℝ => F (a,t)) =ᶠ[𝓝 z] (fun _ : ℝ => (0:ℂ)) := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds out] with t ht using hz a ha t ht
    simpa using ev.iteratedDeriv_eq n
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero (fun z h => by rw [sup z h,norm_zero])]
  apply (le_abs_self _).trans
  rw [←Real.norm_eq_abs]
  apply norm_setIntegral_le_of_norm_le_const (s:=I) (μ:=volume) (f:=fun z : ℝ => ‖iteratedDeriv n (fun t : ℝ => F (a,t)) z‖) isCompact_Icc.measure_lt_top
  intro z hz'
  exact (by simpa using hB (a,z) ⟨ha,hz'⟩ : ‖‖iteratedDeriv n (fun t : ℝ => F (a,t)) z‖‖ ≤ B) |>.trans (le_max_left ..)

theorem hurwitz_hecke_centered_derivative_cost (n : ℕ) (F : ℝ → ℂ) (hf : ContDiff ℝ ∞ F)
    {η : ℝ} (ep : 0<η) :
    (∫ u : ℝ, ‖iteratedDeriv n (fun t : ℝ => F ((t-1)/η)) u‖) =
      (η*η⁻¹^n) * ∫ z : ℝ, ‖iteratedDeriv n F z‖ := by
  let G := fun t : ℝ => F (η⁻¹*t)
  have form : (fun t : ℝ => F ((t-1)/η)) = fun t : ℝ => G (t-1) := by
    funext t; dsimp only [G]; rw [div_eq_inv_mul]
  rw [form,iteratedDeriv_comp_sub_const,show iteratedDeriv n G =
      fun t:ℝ => η⁻¹^n • iteratedDeriv n F (η⁻¹*t) from iteratedDeriv_comp_const_smul
        (hf.of_le (by exact_mod_cast (le_top : (n:ℕ∞)≤⊤))) _]
  simp_rw [norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos (inv_pos.mpr ep) n)]
  rw [integral_const_mul]
  have shift : (∫ u : ℝ, ‖iteratedDeriv n F (η⁻¹*(u-1))‖) =
      ∫ u : ℝ, ‖iteratedDeriv n F (η⁻¹*u)‖ :=
    integral_add_right_eq_self (fun u:ℝ => ‖iteratedDeriv n F (η⁻¹*u)‖) (-1)
  rw [shift,show (∫ u : ℝ, ‖iteratedDeriv n F (η⁻¹*u)‖)= |(η⁻¹)⁻¹| • (∫u:ℝ,‖iteratedDeriv n F u‖) from
    Measure.integral_comp_mul_left (fun u : ℝ => ‖iteratedDeriv n F u‖) η⁻¹,inv_inv,abs_of_pos ep,smul_eq_mul]
  ring

end YoungWu
end

-- HeckeDeterminantProfile
section
open Complex Set MeasureTheory
open scoped ContDiff
namespace YoungWu
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def hurwitzHeckeDetProfile (F : E × ℝ → ℂ)
    (v : (E × ℝ × ℝ) × ℝ) : ℂ :=
  let η := v.1.2.2
  let D := 1+η*v.2
  let J := (hurwitzHeckeLocalModulus D)⁻¹
  (hurwitzHeckeLocalWindow D * J^2 : ℝ) *
    exp (2*(Real.pi:ℂ)*I*((-(v.1.2.1)*v.2*J:ℝ):ℂ)) * F (v.1.1,v.2)

theorem hurwitz_hecke_det_profile_smooth (F : E × ℝ → ℂ) (hf : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (hurwitzHeckeDetProfile F) := by
  let D := fun v : (E × ℝ × ℝ) × ℝ => 1+v.1.2.2*v.2
  have ds : ContDiff ℝ ∞ D := by dsimp only [D];fun_prop
  have hJ : ContDiff ℝ ∞ (fun v => (hurwitzHeckeLocalModulus (D v))⁻¹) :=
    (hurwitz_hecke_local_modulus_smooth.comp ds).inv fun v => (hurwitz_hecke_local_modulus_pos _).ne'
  have hR := hurwitz_hecke_local_window_smooth.comp ds
  change ContDiff ℝ ∞ (fun v : (E × ℝ × ℝ) × ℝ =>
    ((hurwitzHeckeLocalWindow (D v) * ((hurwitzHeckeLocalModulus (D v))⁻¹)^2 : ℝ):ℂ) *
      exp (2*(Real.pi:ℂ)*I*((-(v.1.2.1)*v.2*((hurwitzHeckeLocalModulus (D v))⁻¹):ℝ):ℂ)) * F (v.1.1,v.2))
  have R' : ContDiff ℝ ∞ (fun v => hurwitzHeckeLocalWindow (D v)) := hR
  have coe : ContDiff ℝ ∞ (fun x : ℝ => (x:ℂ)) := Complex.ofRealCLM.contDiff
  fun_prop

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in

theorem hurwitz_hecke_det_profile_phase (F : E × ℝ → ℂ) (a:E) (ℓ η z:ℝ)
    (small : |(1+η*z)-1|≤1/8) :
    (dyadicWindow (1+η*z):ℂ)*exp (2*(Real.pi:ℂ)*I*(ℓ:ℂ))*
      hurwitzHeckeDetProfile F ((a,η*ℓ,η),z)=
    exp (2*(Real.pi:ℂ)*I*((ℓ/(1+η*z):ℝ):ℂ)) * F (a,z) / ((1+η*z:ℝ):ℂ)^2 := by
  let D := 1+η*z
  have dn: D ≠ 0 := (hurwitz_hecke_local_modulus_eq small ▸ hurwitz_hecke_local_modulus_pos D).ne'
  have W : (dyadicWindow D : ℂ)*(hurwitzHeckeLocalWindow D : ℂ)=1 := by
    exact_mod_cast hurwitz_hecke_local_window_eq small
  have ph : ℓ + (-(η*ℓ)*z*D⁻¹)=ℓ/D := by dsimp only [D] at *;field_simp;ring
  have phase : exp (2*(Real.pi:ℂ)*I*(ℓ:ℂ)) * exp (2*(Real.pi:ℂ)*I*((-(η*ℓ)*z*D⁻¹:ℝ):ℂ)) =
      exp (2*(Real.pi:ℂ)*I*((ℓ/D:ℝ):ℂ)) := by
    rw [←Complex.exp_add,←mul_add,←Complex.ofReal_add,ph]
  dsimp only [hurwitzHeckeDetProfile]
  change (dyadicWindow D:ℂ)*_*
    (((hurwitzHeckeLocalWindow D*(hurwitzHeckeLocalModulus D)⁻¹^2:ℝ):ℂ) *
     exp (2*(Real.pi:ℂ)*I*((-(η*ℓ)*z*(hurwitzHeckeLocalModulus D)⁻¹:ℝ):ℂ))*F (a,z))=_
  rw [hurwitz_hecke_local_modulus_eq small,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_inv]
  calc
    _ = ((dyadicWindow D:ℂ)*(hurwitzHeckeLocalWindow D:ℂ))*
        (exp (2*(Real.pi:ℂ)*I*(ℓ:ℂ))*exp (2*(Real.pi:ℂ)*I*((-(η*ℓ)*z*D⁻¹:ℝ):ℂ))) * F (a,z)/ (D:ℂ)^2 := by ring
    _ = _ := by rw [W,one_mul,phase]

theorem hurwitz_hecke_det_profile_cost (K : Set E) (hk : IsCompact K)
    (F : E × ℝ → ℂ) (hf : ContDiff ℝ ∞ F) (R T:ℝ)
    (supp : ∀ a∈K,∀ z:ℝ,z∉Icc (-R) R → F (a,z)=0) :
    ∃ C:ℝ, 0≤C ∧ ∀ a∈K,∀ e∈Icc (-T) T,∀ η∈Icc (0:ℝ) 1,
      let f := fun z:ℝ=>hurwitzHeckeDetProfile F ((a,e,η),z)
      (∫z:ℝ,‖f z‖) + (∫z:ℝ,‖iteratedDeriv 9 f z‖) ≤ C := by
  let S := K ×ˢ (Icc (-T) T ×ˢ Icc (0:ℝ) 1)
  have ks : IsCompact S := hk.prod (isCompact_Icc.prod isCompact_Icc)
  have sp (a:E×ℝ×ℝ) (h:a∈S) (z:ℝ) (out:z∉Icc (-R) R) :
      hurwitzHeckeDetProfile F (a,z)=0 := by simp [hurwitzHeckeDetProfile,supp _ h.1 _ out]
  obtain ⟨A,ap,ac⟩ := hurwitz_hecke_parameter_profile S ks _ (hurwitz_hecke_det_profile_smooth F hf) sp 0
  obtain ⟨B,bp,bc⟩ := hurwitz_hecke_parameter_profile S ks _ (hurwitz_hecke_det_profile_smooth F hf) sp 9
  refine ⟨A+B,add_nonneg ap bp,?_⟩
  intro a ha e he η hη
  have m : (a,e,η)∈S := ⟨ha,he,hη⟩
  simpa using add_le_add (ac _ m) (bc _ m)

end YoungWu
end

-- HeckeCenteredBand
section
open Complex MeasureTheory Set Finset
open scoped ContDiff SchwartzMap
namespace YoungWu
open private est_swap from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part015OppositeHaarChord

theorem hurwitz_hecke_physical_kloosterman (p q k:ℕ) (b τ:ℤ) (sg : τ=1 ∨ τ= -1) :
    integerEstKloosterman q (-τ*b) (-((p^2:ℕ):ℤ)*(τ*(k:ℤ))) =
      integerEstKloosterman q (((p^2:ℕ):ℤ)*k) b := by
  by_cases z : q=0
  · simp [z,integerEstKloosterman]
  let : NeZero q := ⟨z⟩
  simp only [integerEstKloosterman,dite_eq_right z]
  rcases sg with rfl|rfl
  · simp only [Int.cast_mul,Int.cast_neg,one_mul,neg_mul]
    rw [est_kloosterman_neg_first,neg_neg,est_swap]
  · simp only [Int.cast_mul,neg_neg,one_mul,neg_one_mul,neg_mul_neg]
    rw [est_swap]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem hurwitz_hecke_centered_nonzero_band (K : Set E) (hk : IsCompact K)
    (P : E × ℝ → ℂ) (hd : ContDiff ℝ ∞ P) (R T:ℝ)
    (supp : ∀ a∈K,∀ z:ℝ,z∉Set.Icc (-R) R → P (a,z)=0) {ε:ℝ} (he : 0<ε) :
    ∃ D:ℝ,0≤D ∧ ∀ (p:ℕ) [Fact p.Prime] (F J η:ℝ)
      (S:Finset (ℕ×ℤ)) (a:ℕ×ℤ→E) (ℓ:ℕ×ℤ→ℝ) (τ:ℤ),
      0≤F → 0≤J → F*J≤p → 0<η → η≤1 → η*R≤1/8 → (τ=1 ∨ τ= -1) →
      (∀ z∈S,z.1<p) →
      (∀ z∈S,(z.1:ℝ)∈Set.Ioc F (2*F) ∧ (z.2.natAbs:ℝ)∈Set.Ioc J (2*J)) →
      (∀ z∈S,a z∈K ∧ |η*ℓ z|≤T) →
      let u:=fun i:ℕ=>((i+1:ℕ):ℝ)/p
      ‖∑ z∈S,∑ i∈range ⌈(5/2:ℝ)*(p:ℝ)⌉₊,
        (exp (2*(Real.pi:ℂ)*I*((ℓ z/u i:ℝ):ℂ))*P (a z,(u i-1)/η)/(u i:ℂ)^2) *
          integerEstKloosterman (i+1) (-τ*z.2) (-((p^2:ℕ):ℤ)*(τ*(z.1:ℤ)))‖≤
      D*((p:ℝ)^2*(4*F*J)*p)^ε*(8*F*J)^ε*(η*η⁻¹^9)*Real.sqrt (F*J)*
        (p:ℝ)*Real.sqrt p*(1+Real.log p) := by
  classical
  obtain ⟨C,cp,cost⟩:=hurwitz_hecke_det_profile_cost K hk P hd R T supp
  obtain ⟨D,dp,spectral⟩:=hurwitz_hecke_square_profiles he
  let H := 1 + ((2*Real.pi)^9)⁻¹
  have hp : 0 ≤ H := by dsimp [H];positivity
  refine ⟨D*(H*C),by positivity,?_⟩
  intro p _ F J η S a ℓ τ f0 j0 cap ep e1 small sg sh bx par u
  let G := fun z : ℕ×ℤ => fun t : ℝ => hurwitzHeckeDetProfile P ((a z,η*ℓ z,η),t)
  let A := fun z : ℕ×ℤ => exp (2*(Real.pi:ℂ)*I*(ℓ z:ℂ))
  have au (z : ℕ×ℤ) : ‖A z‖=1 := by simp [A,norm_exp]
  let raw := fun z : ℕ×ℤ => fun t:ℝ => A z*G z ((t-1)/η)
  have gd (z : ℕ×ℤ) : ContDiff ℝ ∞ (G z) :=
    (hurwitz_hecke_det_profile_smooth P hd).comp (by fun_prop)
  have rd (z : ℕ×ℤ) : ContDiff ℝ ∞ (raw z) := by dsimp only [raw];fun_prop
  have out (z:ℕ×ℤ) (hz:z∈S) (x:ℝ) (bad:x∉Set.Icc (-R) R) : G z x=0 := by
    simp [G,hurwitzHeckeDetProfile,supp _ (par z hz).1 x bad]
  have cs (z : ℕ×ℤ) (hz:z∈S) : HasCompactSupport (raw z) := by
    apply HasCompactSupport.intro' (isCompact_Icc (a:=1-η*R) (b:=1+η*R)) isClosed_Icc
    intro x outside
    apply mul_eq_zero_of_right
    apply out z hz
    intro h
    have lower: -R*η≤x-1 := (le_div_iff₀ ep).mp h.1
    have upper: x-1≤R*η := (div_le_iff₀ ep).mp h.2
    exact outside ⟨by nlinarith only [lower],by nlinarith only [upper]⟩
  let tests := fun z : ℕ×ℤ => if hz:z∈S then (cs z hz).toSchwartzMap (rd z) else 0
  have tests_eq (z : ℕ×ℤ) (hz:z∈S) : (tests z : ℝ→ℂ)=raw z := by dsimp only [tests];rw [dite_eq_left hz];rfl
  have V0 : 0≤(H*C)*(η*η⁻¹^9) := by positivity
  have testcost (z : ℕ×ℤ) (hz:z∈S) :
      (∫u:ℝ,‖tests z u‖)+((2*Real.pi)^9)⁻¹*(∫u:ℝ,‖iteratedDeriv 9 (tests z:ℝ→ℂ) u‖)
      ≤ H*C*(η*η⁻¹^9) := by
    have cost' := cost (a z) (par z hz).1 (η*ℓ z) (abs_le.mp (par z hz).2) η ⟨ep.le,e1⟩
    change (∫ x:ℝ,‖G z x‖)+(∫ x:ℝ,‖iteratedDeriv 9 (G z) x‖)≤C at cost'
    have nz := integral_nonneg (μ:=volume) (fun x:ℝ => norm_nonneg (G z x))
    have nd := integral_nonneg (μ:=volume) (fun x:ℝ => norm_nonneg (iteratedDeriv 9 (G z) x))
    have c0 : (∫ x:ℝ,‖G z x‖) ≤ C := by linarith
    have c9 : (∫ x:ℝ,‖iteratedDeriv 9 (G z) x‖) ≤ C := by linarith
    have calcN (n:ℕ) : (∫ x:ℝ,‖iteratedDeriv n (raw z) x‖)=
        η*η⁻¹^n*(∫ x:ℝ, ‖iteratedDeriv n (G z) x‖) := by
      have cf : ContDiff ℝ ∞ (fun x:ℝ => G z ((x-1)/η)) := by fun_prop
      have pt (x:ℝ) : ‖iteratedDeriv n (raw z) x‖ =
          ‖iteratedDeriv n (fun x:ℝ=>G z ((x-1)/η)) x‖ := by
        rw [show iteratedDeriv n (raw z) x=A z*iteratedDeriv n (fun x:ℝ=>G z ((x-1)/η)) x from
          iteratedDeriv_const_mul _ ((cf.of_le (by exact_mod_cast (le_top : (n:ℕ∞)≤⊤))).contDiffAt),norm_mul,au,one_mul]
      simp_rw [pt]
      exact hurwitz_hecke_centered_derivative_cost n _ (gd z) ep
    have c0' : (∫ x:ℝ,‖raw z x‖)=η*(∫x:ℝ,‖G z x‖) := by simpa using calcN 0
    simp_rw [tests_eq z hz]
    rw [c0',calcN 9]
    have ηpow : η ≤ η*η⁻¹^9 :=
      le_mul_of_one_le_right ep.le (one_le_pow₀ ((one_le_inv₀ ep).mpr e1))
    calc
      _ ≤ (η*η⁻¹^9)*C + ((2*Real.pi)^9)⁻¹*(η*η⁻¹^9*C) := by gcongr
      _ = _ := by dsimp [H];ring
  have est:=spectral p F J ((H*C)*(η*η⁻¹^9)) S tests f0 j0 cap V0 sh bx
    (fun z hz => tests_eq z hz ▸ cs z hz) testcost
  have idn (z:ℕ×ℤ) (hz:z∈S) (x:ℝ) :
      (dyadicWindow x:ℂ)*tests z x =
        exp (2*(Real.pi:ℂ)*I*((ℓ z/x:ℝ):ℂ))*P (a z,(x-1)/η)/(x:ℂ)^2 := by
    rw [show tests z x=raw z x from congrFun (tests_eq z hz) x]
    let t := (x-1)/η
    have ex : 1+η*t=x := by dsimp [t];field_simp;ring
    by_cases h:t∈Set.Icc (-R) R
    · have xh : |(1+η*t)-1|≤1/8 := by
        rw [add_sub_cancel_left,abs_mul,abs_of_pos ep]
        exact (mul_le_mul_of_nonneg_left (abs_le.mpr h) ep.le).trans small
      have eqn:=hurwitz_hecke_det_profile_phase P (a z) (ℓ z) η t xh
      rw [ex,mul_assoc] at eqn
      exact eqn
    · rw [show raw z x=0 from by dsimp only [raw];rw [out z hz t h,mul_zero],supp _ (par z hz).1 _ h];simp
  apply (le_of_eq (congrArg norm ?_)).trans (est.trans_eq ?_)
  · apply sum_congr rfl;intro z hz;apply sum_congr rfl;intro i _
    rw [idn z hz,hurwitz_hecke_physical_kloosterman _ _ _ _ τ sg]
  · ring

end YoungWu
end

-- HeckePhysicalFourierBand
section
open Finset Complex
open scoped ContDiff
namespace YoungWu

noncomputable def hurwitzHeckePhysicalPhase (p:ℕ) (τ:ℤ) (v:ℤ×ℤ) (z:ℕ×ℤ) : ℝ :=
  ((-(v.1*(-τ*z.2)+v.2*(τ*(z.1:ℤ))):ℤ):ℝ)/p

theorem hurwitz_hecke_physical_fourier_band {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (hk : IsCompact K) (P : E×ℝ→ℂ) (hd:ContDiff ℝ ∞ P) (R T:ℝ)
    (supp:∀ a∈K,∀ z:ℝ,z∉Set.Icc (-R) R → P (a,z)=0) {ε:ℝ} (he:0<ε) :
    ∃ D:ℝ,0≤D ∧ ∀ (p:ℕ) [Fact p.Prime] (F J η:ℝ)
      (S:Finset (ℕ×ℤ)) (M:Finset (ℤ×ℤ)) (a:ℤ×ℤ→E) (τ:ℤ),
      0≤F → 0≤J → F*J≤p → 0<η → η≤1 → η*R≤1/8 → (τ=1 ∨ τ= -1) →
      (∀ z∈S,z.1<p) →
      (∀ z∈S,(z.1:ℝ)∈Set.Ioc F (2*F) ∧ (z.2.natAbs:ℝ)∈Set.Ioc J (2*J)) →
      (∀ v∈M,a v∈K) → (∀ v∈M,∀ z∈S, |η*hurwitzHeckePhysicalPhase p τ v z|≤T) →
      let u:=fun i:ℕ=>((i+1:ℕ):ℝ)/p
      ‖∑ z∈S,∑ i∈range ⌈(5/2:ℝ)*(p:ℝ)⌉₊,
        (hurwitzHeckeDoubleDft (q:=i+1)
          (hurwitzHeckeResidueWeight M (fun v=>P (a v,(u i-1)/η)))
          ((-τ*z.2:ℤ):ZMod (i+1)) ((τ*(z.1:ℤ):ℤ):ZMod (i+1)))/((i+1:ℕ):ℂ)^2 *
        integerEstKloosterman (i+1) (-τ*z.2) (-((p^2:ℕ):ℤ)*(τ*(z.1:ℤ)))‖≤
      (M.card:ℝ)/(p:ℝ)^2 *
      (D*((p:ℝ)^2*(4*F*J)*p)^ε*(8*F*J)^ε*(η*η⁻¹^9)*Real.sqrt (F*J)*
        (p:ℝ)*Real.sqrt p*(1+Real.log p)) := by
  obtain ⟨D,dp,band⟩:=hurwitz_hecke_centered_nonzero_band K hk P hd R T supp he
  refine ⟨D,dp,?_⟩
  intro p _ F J η S M a τ f0 j0 cap ep e1 small sg short box par phase u
  let H:=range ⌈(5/2:ℝ)*(p:ℝ)⌉₊
  let C:=D*((p:ℝ)^2*(4*F*J)*p)^ε*(8*F*J)^ε*(η*η⁻¹^9)*Real.sqrt (F*J)*
        (p:ℝ)*Real.sqrt p*(1+Real.log p)
  let A:=fun (v:ℤ×ℤ) (z:ℕ×ℤ) (i:ℕ) =>
    (exp (2*(Real.pi:ℂ)*I*((hurwitzHeckePhysicalPhase p τ v z/u i:ℝ):ℂ))*
      P (a v,(u i-1)/η)/(u i:ℂ)^2) *
      integerEstKloosterman (i+1) (-τ*z.2) (-((p^2:ℕ):ℤ)*(τ*(z.1:ℤ)))
  have bd (v:ℤ×ℤ) (hv:v∈M) : ‖∑ z∈S,∑ i∈H,A v z i‖≤C :=
    band p F J η S (fun _=>a v) (hurwitzHeckePhysicalPhase p τ v) τ f0 j0 cap ep e1 small sg short box
      (fun z hz=>⟨par v hv,phase v hv z hz⟩)
  have pp:(p:ℂ)≠0 := by exact_mod_cast (Fact.out:p.Prime).ne_zero
  have term (z:ℕ×ℤ) (i:ℕ) :
        (hurwitzHeckeDoubleDft (q:=i+1)
          (hurwitzHeckeResidueWeight M (fun v=> P (a v,(u i-1)/η)))
          ((-τ*z.2:ℤ):ZMod (i+1)) ((τ*(z.1:ℤ):ℤ):ZMod (i+1)))/((i+1:ℕ):ℂ)^2 *
        integerEstKloosterman (i+1) (-τ*z.2) (-((p^2:ℕ):ℤ)*(τ*(z.1:ℤ))) =
        (p:ℂ)⁻¹^2*∑ v∈M,A v z i := by
    let w:=fun v : ℤ×ℤ => fun _D : ℝ=>P (a v,(u i-1)/η)
    rw [hurwitz_hecke_dft_integer_phase (q:=i+1) M w,hurwitzHeckeIntegerPhase,sum_div,sum_mul,mul_sum]
    apply sum_congr rfl;intro v _
    have qi: ((i+1:ℕ):ℂ)≠0 := by exact_mod_cast i.succ_ne_zero
    have exp_eq : 2*(Real.pi:ℂ)*I*((-(v.1*(-τ*z.2)+v.2*(τ*(z.1:ℤ))):ℤ):ℂ)/((i+1:ℕ):ℂ)=
        2*(Real.pi:ℂ)*I*((hurwitzHeckePhysicalPhase p τ v z/u i:ℝ):ℂ) := by
      dsimp only [hurwitzHeckePhysicalPhase,u];push_cast;field_simp
    dsimp only [w,A]
    rw [Complex.ofReal_natCast,exp_eq,show (u i:ℂ)=((i+1:ℕ):ℂ)/p by dsimp only [u];push_cast;rfl]
    field_simp
  change ‖∑ z∈S,∑ i∈H,_‖ ≤ _
  simp_rw [term,←mul_sum]
  simp_rw [sum_comm (s:=H) (t:=M)]
  rw [sum_comm (s:=S) (t:=M)]
  rw [norm_mul,norm_pow,norm_inv,Complex.norm_natCast]
  have check := (norm_sum_le M (fun v=>∑z∈S,∑i∈H,A v z i)).trans
    ((sum_le_sum bd).trans_eq (by rw [sum_const,nsmul_eq_mul] : (∑ _v∈M,C)=(M.card:ℝ)*C))
  exact (mul_le_mul_of_nonneg_left check (by positivity)).trans_eq (by dsimp only [C];ring)

end YoungWu
end

-- Adapted from RamanujanSumBasics and RamanujanSumBounds, Apache-2.0.
-- Restrict to the primitive sum, its divisor expansion and the sharp bound.
-- The modulus one case is handled directly for the complete sum.
namespace YoungWu.UnitCharacter

noncomputable def E (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

noncomputable def cR (q k : ℕ) : ℂ :=
  Finset.sum ((Finset.Icc 0 q).filter (fun a => Nat.Coprime a q))
    (fun a => E ((a : ℝ) * (k : ℝ) / (q : ℝ)))

lemma E_eq (x : ℝ) : E x = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) := by
  unfold E
  congr 1
  push_cast
  ring

lemma E_add (x y : ℝ) : E (x + y) = E x * E y := by
  have h : ((2 * Real.pi * (x + y) : ℝ) : ℂ) * Complex.I
      = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I + ((2 * Real.pi * y : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  unfold E
  rw [h, Complex.exp_add]

lemma E_zero : E 0 = 1 := by
  simp [E]

lemma E_div_eq_one_iff (k n : ℕ) (hn : n ≠ 0) :
    E ((k : ℝ) / (n : ℝ)) = 1 ↔ n ∣ k := by
  have hcast : (((k : ℝ) / (n : ℝ) : ℝ) : ℂ) = (k : ℂ) / (n : ℂ) := by
    push_cast
    ring
  rw [E_eq, hcast, ← mul_div_assoc]
  exact Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hn

lemma filter_coprime_Icc_eq_range (q : ℕ) (hq : 2 ≤ q) :
    (Finset.Icc 0 q).filter (fun a => Nat.Coprime a q) =
      (Finset.range q).filter (fun a => Nat.Coprime a q) := by
  ext a
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, ha⟩, hcop⟩
    have ha0 : a ≠ 0 := by
      intro h0
      subst h0
      rw [Nat.coprime_zero_left] at hcop
      omega
    have haq : a ≠ q := by
      intro h1
      rw [h1] at hcop
      have h3 : Nat.gcd q q = 1 := Nat.coprime_iff_gcd_eq_one.mp hcop
      rw [Nat.gcd_self] at h3
      omega
    omega
  · rintro ⟨ha, hcop⟩
    exact ⟨⟨Nat.zero_le a, by omega⟩, hcop⟩

lemma sum_E_range_mul (n k : ℕ) (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range n, E ((j : ℝ) * (k : ℝ) / (n : ℝ)) =
      if n ∣ k then (n : ℂ) else 0 := by
  have hn0 : n ≠ 0 := by omega
  have hr : ∀ j : ℕ, E ((j : ℝ) * (k : ℝ) / (n : ℝ)) = (E ((k : ℝ) / (n : ℝ))) ^ j := by
    intro j
    induction j with
    | zero => simp [E_zero]
    | succ j ih =>
      have h1 : ((j + 1 : ℕ) : ℝ) * (k : ℝ) / (n : ℝ)
          = ((j : ℝ) * (k : ℝ) / (n : ℝ)) + ((k : ℝ) / (n : ℝ)) := by
        push_cast
        ring
      rw [h1, E_add, ih, pow_succ]
  simp_rw [hr]
  by_cases hdiv : n ∣ k
  · rw [if_pos hdiv]
    have h1 : E ((k : ℝ) / (n : ℝ)) = 1 := (E_div_eq_one_iff k n hn0).mpr hdiv
    simp_rw [h1, one_pow]
    simp
  · rw [if_neg hdiv]
    have hne : E ((k : ℝ) / (n : ℝ)) ≠ 1 := fun h => hdiv ((E_div_eq_one_iff k n hn0).mp h)
    have hpow : (E ((k : ℝ) / (n : ℝ))) ^ n = 1 := by
      have h2 : E ((k : ℝ) / (n : ℝ))
          = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) / (n : ℂ))) := by
        rw [E_eq]
        push_cast
        ring
      rw [h2, ← Complex.exp_nat_mul]
      have h3 : (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) / (n : ℂ)))
          = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
        calc (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) / (n : ℂ)))
            = (2 * (Real.pi : ℂ) * Complex.I) * ((n : ℂ) * ((k : ℂ) / (n : ℂ))) := by ring
          _ = (2 * (Real.pi : ℂ) * Complex.I) * (k : ℂ) := by rw [mul_div_cancel₀ _ hnC]
          _ = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
      rw [h3, Complex.exp_nat_mul_two_pi_mul_I]
    have hgeom := geom_sum_mul_neg (E ((k : ℝ) / (n : ℝ))) n
    rw [hpow, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr (Ne.symm hne))

lemma sum_moebius_divisors (m : ℕ) (hm : 1 ≤ m) :
    ∑ d ∈ m.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) = if m = 1 then 1 else 0 := by
  have hm0 : m ≠ 0 := by omega
  have hconv : ∑ d ∈ m.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ)
      = ∑ x ∈ m.divisorsAntidiagonal,
          ((ArithmeticFunction.moebius : ArithmeticFunction ℂ) x.fst) *
            ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) x.snd) := by
    refine Finset.sum_nbij (fun d => (d, Nat.div m d)) ?_ ?_ ?_ ?_
    · intro d hd
      have hdvd : d ∣ m := (Nat.mem_divisors.mp hd).1
      rw [Nat.mem_divisorsAntidiagonal]
      exact ⟨Nat.mul_div_cancel' hdvd, hm0⟩
    · intro d1 _ d2 _ h
      exact congrArg Prod.fst h
    · intro x hx
      rcases x with ⟨a, b⟩
      have hx' : (a, b) ∈ m.divisorsAntidiagonal := Finset.mem_coe.mp hx
      rw [Nat.mem_divisorsAntidiagonal] at hx'
      have ha : 0 < a := by
        by_contra h0
        have ha0 : a = 0 := by omega
        subst ha0
        rw [zero_mul] at hx'
        omega
      refine ⟨a, Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨⟨b, hx'.1.symm⟩, hm0⟩), ?_⟩
      have hx'' : a * b = m := by simpa using hx'.1
      have hb' : Nat.div (a * b) a = b := Nat.mul_div_cancel_left b ha
      simp only [Prod.fst, Prod.snd]
      rw [← hx'', hb']
    · intro d hd
      have hdvd : d ∣ m := (Nat.mem_divisors.mp hd).1
      have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
      have h1 : 0 < Nat.div m d := Nat.div_pos (Nat.le_of_dvd hm hdvd) hdpos
      dsimp only [Prod.fst, Prod.snd]
      have hz : ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) (Nat.div m d)) = 1 := by
        rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne (by omega)]
        simp
      rw [hz, mul_one, ArithmeticFunction.intCoe_apply]
  rw [hconv, ← ArithmeticFunction.mul_apply, ArithmeticFunction.coe_moebius_mul_coe_zeta,
    ArithmeticFunction.one_apply]

lemma sum_moebius_indicator (a q : ℕ) (hq : 1 ≤ q) :
    ∑ d ∈ (q.divisors).filter (fun d => d ∣ a), ((ArithmeticFunction.moebius d : ℤ) : ℂ)
      = if Nat.Coprime a q then 1 else 0 := by
  have hq0 : q ≠ 0 := by omega
  have hqpos : 0 < q := by omega
  have hpos : 0 < Nat.gcd a q := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right a q) hqpos
  have hdiv : (Nat.gcd a q).divisors = (q.divisors).filter (fun d => d ∣ a) := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter]
    constructor
    · rintro ⟨hd, -⟩
      have hd' := Nat.dvd_gcd_iff.mp hd
      exact ⟨⟨hd'.2, hq0⟩, hd'.1⟩
    · rintro ⟨⟨hdq, -⟩, hda⟩
      exact ⟨Nat.dvd_gcd_iff.mpr ⟨hda, hdq⟩, hpos.ne'⟩
  rw [← hdiv, sum_moebius_divisors (Nat.gcd a q) (by omega)]

lemma sum_indicator_mul (q k : ℕ) (hq : 1 ≤ q) (a : ℕ) :
    (if Nat.Coprime a q then E ((a : ℝ) * (k : ℝ) / (q : ℝ)) else 0)
      = ∑ d ∈ q.divisors, if d ∣ a then
          ((ArithmeticFunction.moebius d : ℤ) : ℂ) * E ((a : ℝ) * (k : ℝ) / (q : ℝ)) else 0 := by
  by_cases hcop : Nat.Coprime a q
  · rw [if_pos hcop]
    have h2 : ∑ d ∈ (q.divisors).filter (fun d => d ∣ a),
        ((ArithmeticFunction.moebius d : ℤ) : ℂ) = 1 := by
      have h3 := sum_moebius_indicator a q hq
      rwa [if_pos hcop] at h3
    have h4 : ∑ d ∈ q.divisors,
        (if d ∣ a then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) = 1 := by
      rw [← Finset.sum_filter]
      exact h2
    calc E ((a : ℝ) * (k : ℝ) / (q : ℝ))
        = (∑ d ∈ q.divisors,
            if d ∣ a then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
            E ((a : ℝ) * (k : ℝ) / (q : ℝ)) := by rw [h4, one_mul]
      _ = ∑ d ∈ q.divisors, if d ∣ a then
            ((ArithmeticFunction.moebius d : ℤ) : ℂ) * E ((a : ℝ) * (k : ℝ) / (q : ℝ)) else 0 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl ?_
          intro d _
          split_ifs <;> ring
  · rw [if_neg hcop]
    have h2 : ∑ d ∈ (q.divisors).filter (fun d => d ∣ a),
        ((ArithmeticFunction.moebius d : ℤ) : ℂ) = 0 := by
      have h3 := sum_moebius_indicator a q hq
      rwa [if_neg hcop] at h3
    have h4 : ∑ d ∈ q.divisors,
        (if d ∣ a then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) = 0 := by
      rw [← Finset.sum_filter]
      exact h2
    calc (0 : ℂ)
        = (∑ d ∈ q.divisors,
            if d ∣ a then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
            E ((a : ℝ) * (k : ℝ) / (q : ℝ)) := by rw [h4, zero_mul]
      _ = ∑ d ∈ q.divisors, if d ∣ a then
            ((ArithmeticFunction.moebius d : ℤ) : ℂ) * E ((a : ℝ) * (k : ℝ) / (q : ℝ)) else 0 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl ?_
          intro d _
          split_ifs <;> ring

lemma cR_eq_sum_divisors (q k : ℕ) (hq : 2 ≤ q) :
    cR q k = ∑ d ∈ q.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
      (if Nat.div q d ∣ k then ((Nat.div q d : ℕ) : ℂ) else 0) := by
  have hq1 : 1 ≤ q := by omega
  have hS : (Finset.Icc 0 q).filter (fun a => Nat.Coprime a q) =
      (Finset.range q).filter (fun a => Nat.Coprime a q) := filter_coprime_Icc_eq_range q hq
  unfold cR
  rw [hS, Finset.sum_filter]
  have h1 : ∀ a ∈ Finset.range q,
      (if Nat.Coprime a q then E ((a : ℝ) * (k : ℝ) / (q : ℝ)) else 0)
        = ∑ d ∈ q.divisors, if d ∣ a then
            ((ArithmeticFunction.moebius d : ℤ) : ℂ) * E ((a : ℝ) * (k : ℝ) / (q : ℝ)) else 0 := by
    intro a _
    exact sum_indicator_mul q k hq1 a
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro d hd
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  have hdq : d ∣ q := (Nat.mem_divisors.mp hd).1
  have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
  have hmul : q = d * Nat.div q d := (Nat.mul_div_cancel' hdq).symm
  have hn : 1 ≤ Nat.div q d := Nat.div_pos (Nat.le_of_dvd hq1 hdq) hdpos
  have hinner : ∑ a ∈ (Finset.range q).filter (fun a => d ∣ a),
      E ((a : ℝ) * (k : ℝ) / (q : ℝ)) =
      ∑ j ∈ Finset.range (Nat.div q d),
        E ((j : ℝ) * (k : ℝ) / ((Nat.div q d : ℕ) : ℝ)) := by
    refine Finset.sum_nbij (fun a => Nat.div a d) ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_range] at ha
      rw [Finset.mem_range]
      have e1 : d * Nat.div a d = a := Nat.mul_div_cancel' ha.2
      have e2 : d * Nat.div q d = q := Nat.mul_div_cancel' hdq
      have hlt : d * Nat.div a d < d * Nat.div q d := by
        rw [e1, e2]
        exact ha.1
      exact (Nat.mul_lt_mul_left hdpos).mp hlt
    · intro a1 ha1 a2 ha2 h
      have h1 : d ∣ a1 := (Finset.mem_filter.mp (Finset.mem_coe.mp ha1)).2
      have h2 : d ∣ a2 := (Finset.mem_filter.mp (Finset.mem_coe.mp ha2)).2
      have e1 : d * Nat.div a1 d = a1 := Nat.mul_div_cancel' h1
      have e2 : d * Nat.div a2 d = a2 := Nat.mul_div_cancel' h2
      have h' : Nat.div a1 d = Nat.div a2 d := h
      rw [← e1, ← e2, h']
    · intro b hb
      have hb' : b ∈ Finset.range (Nat.div q d) := Finset.mem_coe.mp hb
      rw [Finset.mem_range] at hb'
      refine ⟨d * b, Finset.mem_coe.mpr ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨?_, dvd_mul_right d b⟩
        rw [hmul]
        exact (Nat.mul_lt_mul_left hdpos).mpr hb'
      · exact Nat.mul_div_cancel_left b hdpos
    · intro a ha
      have hda : d ∣ a := (Finset.mem_filter.mp ha).2
      have h1 : d * Nat.div a d = a := Nat.mul_div_cancel' hda
      have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hdpos.ne'
      have hnR : ((Nat.div q d : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (by omega : Nat.div q d ≠ 0)
      have hmulR : (q : ℝ) = (d : ℝ) * ((Nat.div q d : ℕ) : ℝ) := by exact_mod_cast hmul
      have h1R : (a : ℝ) = (d : ℝ) * ((Nat.div a d : ℕ) : ℝ) := by exact_mod_cast h1.symm
      congr 1
      rw [hmulR, h1R]
      field_simp
  rw [hinner, sum_E_range_mul (Nat.div q d) k hn]

lemma cR_mul_of_coprime {a b k : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : Nat.Coprime a b) :
    cR (a * b) k = cR a k * cR b k := by
  have hab2 : 2 ≤ a * b := by nlinarith
  rw [cR_eq_sum_divisors (a * b) k hab2, cR_eq_sum_divisors a k ha, cR_eq_sum_divisors b k hb,
    Finset.sum_mul_sum]
  have hsplit : ∀ G : ℕ → ℂ, ∑ d ∈ (a * b).divisors, G d =
      ∑ p ∈ a.divisors ×ˢ b.divisors, G (p.1 * p.2) := by
    intro G
    have h1 : ∑ d ∈ (a * b).divisors, G d =
        ∑ p ∈ (a.divisors ×ˢ b.divisors).attach, G (p.val.1 * p.val.2) := by
      rw [Nat.Coprime.divisors_mul hab]
      exact Finset.sum_map _ _ _
    exact h1.trans (Finset.sum_attach (a.divisors ×ˢ b.divisors) (fun p => G (p.1 * p.2)))
  rw [hsplit, Finset.sum_product]
  refine Finset.sum_congr rfl ?_
  intro x hx
  refine Finset.sum_congr rfl ?_
  intro y hy
  have hx' : x ∣ a ∧ a ≠ 0 := Nat.mem_divisors.mp hx
  have hy' : y ∣ b ∧ b ≠ 0 := Nat.mem_divisors.mp hy
  have hxycop : Nat.Coprime x y := hab.coprime_dvd_left hx'.1 |>.coprime_dvd_right hy'.1
  have hμZ : (ArithmeticFunction.moebius (x * y) : ℤ) =
      (ArithmeticFunction.moebius x : ℤ) * (ArithmeticFunction.moebius y : ℤ) :=
    ArithmeticFunction.IsMultiplicative.map_mul_of_coprime
      ArithmeticFunction.isMultiplicative_moebius hxycop.gcd_eq_one
  have hdiv : Nat.div (a * b) (x * y) = Nat.div a x * Nat.div b y := by
    have hxa : x * Nat.div a x = a := Nat.mul_div_cancel' hx'.1
    have hyb : y * Nat.div b y = b := Nat.mul_div_cancel' hy'.1
    have hmul : a * b = (x * y) * (Nat.div a x * Nat.div b y) := by
      calc a * b = (x * Nat.div a x) * (y * Nat.div b y) :=
            (congrArg₂ (fun u v => u * v) hxa hyb).symm
        _ = (x * y) * (Nat.div a x * Nat.div b y) := by ring
    rw [hmul]
    exact Nat.mul_div_cancel_left _ (Nat.mul_pos (Nat.pos_of_dvd_of_pos hx'.1 (by omega))
      (Nat.pos_of_dvd_of_pos hy'.1 (by omega)))
  have hdvd : Nat.div a x * Nat.div b y ∣ k ↔ Nat.div a x ∣ k ∧ Nat.div b y ∣ k := by
    have hcop : Nat.Coprime (Nat.div a x) (Nat.div b y) :=
      hab.coprime_dvd_left (Nat.div_dvd_of_dvd hx'.1) |>.coprime_dvd_right
        (Nat.div_dvd_of_dvd hy'.1)
    constructor
    · intro h
      exact ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩
    · rintro ⟨h1, h2⟩
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h1 h2
  rw [hμZ, Int.cast_mul, hdiv]
  by_cases h1 : Nat.div a x ∣ k
  · by_cases h2 : Nat.div b y ∣ k
    · rw [ite_eq_left (hdvd.mpr ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2]
      push_cast
      ring
    · rw [ite_eq_right (fun h => h2 (hdvd.mp h).2), ite_eq_left h1, ite_eq_right h2]
      ring
  · by_cases h2 : Nat.div b y ∣ k
    · rw [ite_eq_right (fun h => h1 (hdvd.mp h).1), ite_eq_right h1, ite_eq_left h2]
      ring
    · rw [ite_eq_right (fun h => h1 (hdvd.mp h).1), ite_eq_right h1, ite_eq_right h2]
      ring

lemma cR_prime_pow {p n k : ℕ} (hp : p.Prime) (hn : 0 < n) :
    cR (p ^ n) k =
      (if p ^ n ∣ k then ((p ^ n : ℕ) : ℂ) else 0) -
        (if p ^ (n - 1) ∣ k then ((p ^ (n - 1) : ℕ) : ℂ) else 0) := by
  have hnpow : p ^ n = p ^ (n - 1) * p := by
    conv_lhs => rw [← Nat.sub_add_cancel hn]
    exact (pow_succ p (n - 1)).symm
  have hq : 2 ≤ p ^ n := by
    rw [hnpow]
    calc 2 ≤ p := hp.two_le
      _ = 1 * p := (one_mul p).symm
      _ ≤ p ^ (n - 1) * p := Nat.mul_le_mul_right p (Nat.one_le_pow (n - 1) p hp.pos)
  rw [cR_eq_sum_divisors (p ^ n) k hq, Nat.sum_divisors_prime_pow hp]
  have hterm : ∀ x ∈ Finset.range (n + 1),
      ((ArithmeticFunction.moebius (p ^ x) : ℤ) : ℂ) *
        (if Nat.div (p ^ n) (p ^ x) ∣ k then ((Nat.div (p ^ n) (p ^ x) : ℕ) : ℂ) else 0) =
      if x = 0 then (if p ^ n ∣ k then ((p ^ n : ℕ) : ℂ) else 0)
      else if x = 1 then -(if p ^ (n - 1) ∣ k then ((p ^ (n - 1) : ℕ) : ℂ) else 0)
      else 0 := by
    intro x hx
    rw [Finset.mem_range] at hx
    rcases Nat.eq_zero_or_pos x with rfl | hxpos
    · have h1 : Nat.div (p ^ n) 1 = p ^ n := Nat.div_one (p ^ n)
      rw [pow_zero, ArithmeticFunction.moebius_apply_one, h1, ite_eq_left rfl]
      simp
    · rcases eq_or_ne x 1 with rfl | hx1
      · have hdiv : Nat.div (p ^ n) p = p ^ (n - 1) := by
          calc Nat.div (p ^ n) p = Nat.div (p ^ (n - 1) * p) p := by rw [hnpow]
            _ = Nat.div (p * p ^ (n - 1)) p := by rw [Nat.mul_comm]
            _ = p ^ (n - 1) := Nat.mul_div_cancel_left (p ^ (n - 1)) hp.pos
        rw [pow_one, ArithmeticFunction.moebius_apply_prime hp, hdiv,
          ite_eq_right (by decide : ¬ ((1 : ℕ) = 0)), ite_eq_left rfl]
        push_cast
        ring
      · have hne : x ≠ 0 := by omega
        have hμ : ((ArithmeticFunction.moebius (p ^ x) : ℤ) : ℂ) = 0 := by
          rw [ArithmeticFunction.moebius_apply_prime_pow hp hne, ite_eq_right hx1]
          simp
        rw [hμ, zero_mul, ite_eq_right hne, ite_eq_right hx1]
  rw [Finset.sum_congr rfl hterm]
  have hsplit : ∀ x : ℕ,
      (if x = 0 then (if p ^ n ∣ k then ((p ^ n : ℕ) : ℂ) else 0)
        else if x = 1 then -(if p ^ (n - 1) ∣ k then ((p ^ (n - 1) : ℕ) : ℂ) else 0) else 0) =
      (if x = 0 then (if p ^ n ∣ k then ((p ^ n : ℕ) : ℂ) else 0) else 0) +
        (if x = 1 then -(if p ^ (n - 1) ∣ k then ((p ^ (n - 1) : ℕ) : ℂ) else 0) else 0) := by
    intro x
    by_cases h0 : x = 0 <;> by_cases h1 : x = 1 <;> simp [h0, h1]
  rw [Finset.sum_congr rfl (fun x _ => hsplit x), Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq']
  have hm0 : (0 : ℕ) ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  have hm1 : (1 : ℕ) ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  rw [ite_eq_left hm0, ite_eq_left hm1]
  ring

lemma norm_cR_prime_pow_le {p n k : ℕ} (hp : p.Prime) (hn : 0 < n) :
    ‖cR (p ^ n) k‖ ≤ (Nat.gcd (p ^ n) k : ℝ) := by
  rw [cR_prime_pow hp hn]
  by_cases hdiv : p ^ n ∣ k
  · have hprev : p ^ (n - 1) ∣ k := dvd_trans (pow_dvd_pow p (by omega)) hdiv
    rw [ite_eq_left hdiv, ite_eq_left hprev]
    have hle : p ^ (n - 1) ≤ p ^ n := Nat.pow_le_pow_right hp.pos (by omega)
    rw [← Nat.cast_sub hle, Complex.norm_natCast, Nat.gcd_eq_left hdiv]
    exact_mod_cast Nat.sub_le _ _
  · by_cases hprev : p ^ (n - 1) ∣ k
    · rw [ite_eq_right hdiv, ite_eq_left hprev, zero_sub, norm_neg, Complex.norm_natCast]
      have hg : Nat.gcd (p ^ n) k ∣ p ^ n := Nat.gcd_dvd_left _ _
      obtain ⟨j, hj, hgj⟩ := (Nat.dvd_prime_pow hp).mp hg
      have hle : n - 1 ≤ j := by
        have hd : p ^ (n - 1) ∣ p ^ j := by
          rw [← hgj]
          exact Nat.dvd_gcd (pow_dvd_pow p (by omega)) hprev
        exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hd
      have hjn : j ≠ n := by
        intro hjn
        apply hdiv
        have h1 : Nat.gcd (p ^ n) k ∣ k := Nat.gcd_dvd_right _ _
        rw [hgj, hjn] at h1
        exact h1
      have hj1 : j = n - 1 := by omega
      rw [hgj, hj1]
    · rw [ite_eq_right hdiv, ite_eq_right hprev, sub_self]
      simp

lemma norm_cR_le_gcd (q k : ℕ) (hq : 2 ≤ q) : ‖cR q k‖ ≤ (Nat.gcd q k : ℝ) := by
  revert hq
  induction q using Nat.recOnPosPrimePosCoprime with
  | prime_pow p n hp hn =>
    intro _
    exact norm_cR_prime_pow_le hp hn
  | zero => intro h; omega
  | one => intro h; omega
  | coprime a b ha hb hab iha ihb =>
    intro _
    have ha2 : 2 ≤ a := by omega
    have hb2 : 2 ≤ b := by omega
    rw [cR_mul_of_coprime ha2 hb2 hab, norm_mul]
    have h1 := iha ha2
    have h2 := ihb hb2
    have hga : Nat.gcd a k ∣ a := Nat.gcd_dvd_left _ _
    have hgb : Nat.gcd b k ∣ b := Nat.gcd_dvd_left _ _
    have hgk1 : Nat.gcd a k ∣ k := Nat.gcd_dvd_right _ _
    have hgk2 : Nat.gcd b k ∣ k := Nat.gcd_dvd_right _ _
    have hcop : Nat.Coprime (Nat.gcd a k) (Nat.gcd b k) :=
      hab.coprime_dvd_left hga |>.coprime_dvd_right hgb
    have hprod : Nat.gcd a k * Nat.gcd b k ∣ Nat.gcd (a * b) k :=
      Nat.dvd_gcd (Nat.mul_dvd_mul hga hgb)
        (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hgk1 hgk2)
    have hpos : 0 < Nat.gcd (a * b) k :=
      Nat.gcd_pos_of_pos_left k (Nat.mul_pos (by omega) (by omega))
    calc ‖cR a k‖ * ‖cR b k‖ ≤ (Nat.gcd a k : ℝ) * (Nat.gcd b k : ℝ) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = ((Nat.gcd a k * Nat.gcd b k : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (Nat.gcd (a * b) k : ℝ) := by exact_mod_cast Nat.le_of_dvd hpos hprod

end YoungWu.UnitCharacter

-- RamanujanZero
section
open Real Finset
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Conjectures.Goldbach
namespace YoungWu
open private std_int from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part003SwitchedDivisorRectangle

theorem hurwitz_reciprocal_ramanujan_zero (q : ℕ) [NeZero q] (d : ℤ) :
    ‖completeKloosterman q 0 d‖ ≤ (q.gcd d.natAbs:ℝ) := by
  classical
  by_cases q1:q=1
  · subst q;simpa using completeKloosterman_weil_zmod 1 (0:ZMod 1) d
  have q2:2≤q:=by have:=NeZero.pos q;omega
  let v:ZMod q:=d
  let S:=(univ:Finset (ZMod q)).filter IsUnit
  have inv {u:ZMod q} (iu:IsUnit u):IsUnit u⁻¹ ∧ (u⁻¹)⁻¹=u:=by
    obtain ⟨t,rfl⟩:=iu;rw [ZMod.inv_coe_unit,ZMod.inv_coe_unit,inv_inv];exact ⟨Units.isUnit _,rfl⟩
  have switch : (∑ u∈S,ZMod.stdAddChar (v*u⁻¹))=∑ u∈S,ZMod.stdAddChar (v*u):=by
    apply sum_bij' (fun u _=>u⁻¹) (fun u _=>u⁻¹)
    · intro u hu;exact (inv (mem_filter.mp hu).2).2
    · intro u hu;exact (inv (mem_filter.mp hu).2).2
    · intros;rfl
    · intro u hu;exact mem_filter.mpr ⟨mem_univ _,(inv (mem_filter.mp hu).2).1⟩
    · intro u hu;exact mem_filter.mpr ⟨mem_univ _,(inv (mem_filter.mp hu).2).1⟩
  have ze : completeKloosterman q 0 d=∑ u∈S,ZMod.stdAddChar (v*u):=by
    rw [completeKloosterman_eq];simp only [zero_mul,zero_add];rw [←sum_filter];exact switch
  have qr : (∑ x∈S,ZMod.stdAddChar (v*x))=UnitCharacter.cR q v.val:=by
    let f (x:ZMod q):=if IsUnit x then ZMod.stdAddChar (v*x) else 0
    have range_eq : (∑ x : ZMod q,f x)=∑ i∈range q,f (i:ZMod q):=by
      obtain ⟨r,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
      rw [←Fin.sum_univ_eq_sum_range];exact sum_congr rfl (fun i _=>congrArg f (ZMod.natCast_zmod_val i).symm)
    have sets : (range q).filter (fun i=>i.Coprime q)=(Icc 0 q).filter (fun i=>i.Coprime q):=by
      ext i;simp only [mem_filter,mem_range,mem_Icc,zero_le,true_and];constructor
      · rintro ⟨lt,co⟩;exact ⟨lt.le,co⟩
      · rintro ⟨le,co⟩;exact ⟨lt_of_le_of_ne le (fun eq=>by subst i;simp at co;omega),co⟩
    dsimp only [S];rw [sum_filter];change (∑ x:ZMod q,f x)=_;rw [range_eq]
    simp only [f,ZMod.isUnit_iff_coprime,←sum_filter,sets,UnitCharacter.cR]
    apply sum_congr rfl;intro n _
    rw [show v*(n:ZMod q)=((v.val*(n:ℤ):ℤ):ZMod q) by push_cast;rw [ZMod.natCast_zmod_val]]
    rw [std_int,UnitCharacter.E_eq];unfold hurwitzCirclePhase;congr 1;push_cast;ring
  have gz : q.gcd v.val=q.gcd d.natAbs:=by
    have nat (n:ℕ):q.gcd (n:ZMod q).val=q.gcd n:=by rw [ZMod.val_natCast,Nat.gcd_comm q (n % q),←Nat.gcd_rec]
    have neg (u:ZMod q):q.gcd (-u).val=q.gcd u.val:=by
      by_cases z:u=0
      · simp [z]
      · let _:NeZero u:=⟨z⟩;rw [ZMod.val_neg_of_ne_zero u,Nat.gcd_self_sub_right u.val_le]
    dsimp only [v];cases d with
    | ofNat n => simpa using nat n
    | negSucc n => rw [Int.cast_negSucc,neg];exact nat (n+1)
  rw [ze,qr,←gz];exact UnitCharacter.norm_cR_le_gcd q _ q2

theorem hurwitz_reciprocal_gcd_mean {n:ℕ} (np:0<n) (K:ℕ) :
    (∑ k∈Ioc 0 K,(n.gcd k:ℝ))≤(n.divisors.card:ℝ)*K:=by
  have pt(k:ℕ):(n.gcd k:ℝ)≤∑ d∈n.divisors,if d∣k then (d:ℝ) else 0:=by
    have gm:n.gcd k∈n.divisors:=Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left ..,np.ne'⟩
    simpa only [ite_eq_left (Nat.gcd_dvd_right n k)] using
      (single_le_sum (f:=fun d:ℕ=>if d∣k then (d:ℝ) else 0) (fun d _=>by split <;> positivity) gm)
  apply (sum_le_sum (fun k _=>pt k)).trans;rw [sum_comm]
  calc
    _ ≤ ∑ _d∈n.divisors,(K:ℝ):=by
      apply sum_le_sum;intro d _;rw [←sum_filter,sum_const,nsmul_eq_mul,Nat.Ioc_filter_dvd_card_eq_div]
      exact_mod_cast Nat.div_mul_le_self K d
    _ = _ := by simp

end YoungWu
end

-- RSParity
section
open Complex Finset
namespace YoungWu.Band.Split
open private YoungWu.hz_normalized_kernel from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part014BandPowers
noncomputable section

variable {p : ℕ} [Fact p.Prime]

def parityFactor (p : ℕ) [Fact p.Prime] (n m κ : ℕ) : ℂ :=
  ((p-1:ℕ):ℂ)⁻¹ * primeParityKernel (n:ZMod p) (m:ZMod p) (fun i => if i=κ then 2 else 0)

def mix (p : ℕ) [Fact p.Prime] (n m : ℕ) (a b : ℂ) : ℂ :=
  parityFactor p n m 0 * a + parityFactor p n m 1 * b

theorem parityFactor_bound (p : ℕ) [Fact p.Prime] (n m κ : ℕ) :
    ‖parityFactor p n m κ‖ ≤ 2 := by
  apply (YoungWu.hz_normalized_kernel (n:ZMod p) (m:ZMod p) _).trans
  by_cases h : κ=0
  · simp [h]
  by_cases l : κ=1
  · simp [l]
  · simp [Ne.symm h,Ne.symm l]

theorem mix_eval (p : ℕ) [Fact p.Prime] (n m : ℕ) (f : ℕ → ℂ) :
    mix p n m (f 0) (f 1) =
      ((p-1:ℕ):ℂ)⁻¹ * primeParityKernel (n:ZMod p) (m:ZMod p) (fun i => 2*f i) := by
  simp only [mix,parityFactor,primeParityKernel,ite_true,ite_eq_right Nat.zero_ne_one,
    ite_eq_right Nat.one_ne_zero]
  by_cases h : (n:ZMod p) = 0 ∨ (m:ZMod p) = 0
  · simp [h]
  · simp only [ite_eq_right h]
    ring

theorem mix_char (p : ℕ) [Fact p.Prime] (n m : ℕ) (f : ℕ → ℂ) :
    mix p n m (f 0) (f 1) =
      ((p-1:ℕ):ℂ)⁻¹ * ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ p)).erase 1,
        χ (n:ZMod p) * χ⁻¹ (m:ZMod p) * (2*f (parity χ)) := by
  rw [mix_eval,← sum_prime_parity]

def raw (p n m : ℕ) (a b : ℂ) : ℂ :=
  if p ∣ m then 0 else
    (if (m:ZMod p) = (n:ZMod p) then a+b else 0) +
    (if (m:ZMod p) = -(n:ZMod p) then a-b else 0)

theorem mix_formula (p : ℕ) [Fact p.Prime] (n m : ℕ) (a b : ℂ) :
    mix p n m a b =
      raw p n m a b - (2*((p-1:ℕ):ℂ)⁻¹) * (if p ∣ n ∨ p ∣ m then 0 else a) := by
  have hn : ((p-1:ℕ):ℂ) ≠ 0 := by
    have h := (Fact.out : p.Prime).two_le
    exact Nat.cast_ne_zero.mpr (by omega)
  have e := mix_eval p n m (fun i => if i=0 then a else b)
  simp only [ite_true,ite_eq_right Nat.one_ne_zero] at e
  rw [e,primeParityKernel,raw]
  by_cases hm : p ∣ m
  · simp [hm,(ZMod.natCast_eq_zero_iff m p).mpr hm]
  have mm := mt (ZMod.natCast_eq_zero_iff m p).mp hm
  by_cases hl : p ∣ n
  · simp [hl,(ZMod.natCast_eq_zero_iff n p).mpr hl,hm,mm]
  have nn := mt (ZMod.natCast_eq_zero_iff n p).mp hl
  simp only [mm,nn,hm,hl,or_self,ite_false,ite_true,ite_eq_right Nat.one_ne_zero]
  split_ifs <;> field_simp <;> ring

end
end YoungWu.Band.Split
end

-- RSJoin
section
open MeasureTheory Set
namespace YoungWu.Band.Split
noncomputable section

variable {p : ℕ} [Fact p.Prime]

def pair (p : ℕ) [Fact p.Prime] (x y : ℝ) (v : ℕ × ℕ) :=
  mix p v.1 v.2 (oneTerm 0 p x y v) (oneTerm 1 p x y v)
def full (p : ℕ) [Fact p.Prime] (x y : ℝ) : ℂ := ∑' v, pair p x y v

theorem prime_pos (p : ℕ) [Fact p.Prime] : 0 < (p:ℝ) :=
  Nat.cast_pos.mpr (Fact.out : p.Prime).pos

theorem pair_bound (p : ℕ) [Fact p.Prime] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℝ, ∀ v,
      ‖pair p x y v‖ ≤ C * Real.exp (x+y) * pairCost v := by
  obtain ⟨A,ha,a⟩ := oneTerm_bound 0 p (prime_pos p)
  obtain ⟨B,hb,b⟩ := oneTerm_bound 1 p (prime_pos p)
  refine ⟨2*A+2*B,by positivity,fun x y v => ?_⟩
  rw [pair,mix]
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul]
  apply (add_le_add (mul_le_mul (parityFactor_bound ..) (a x y v) (norm_nonneg _) (by norm_num))
    (mul_le_mul (parityFactor_bound ..) (b x y v) (norm_nonneg _) (by norm_num))).trans_eq
  ring

theorem pair_summable (p : ℕ) [Fact p.Prime] (x y : ℝ) : Summable (pair p x y) := by
  obtain ⟨C,_,h⟩ := pair_bound p
  exact (pairCost_sum.mul_left _).of_norm_bounded (h x y)

theorem pair_cont (p : ℕ) [Fact p.Prime] {f : ℝ → ℝ} (hf : Continuous f)
    (v : ℕ × ℕ) : Continuous (fun y => pair p (f y) y v) :=
  (continuous_const.mul (oneTerm_cont (prime_pos p) (show 0≤1 by decide) hf v)).add
    (continuous_const.mul (oneTerm_cont (prime_pos p) le_rfl hf v))

structure Strip (f : ℝ → ℝ) (S : Set ℝ) : Prop where
  cont : Continuous f
  exp : IntegrableOn (fun y => Real.exp (f y+y)) S

theorem front_strip (a b : ℝ) : Strip (fun y => -y) (Ioc a b) := by
  refine ⟨continuous_neg,?_⟩
  simp only [neg_add_cancel,Real.exp_zero]
  exact integrableOn_const (by rw [Real.volume_Ioc];exact ENNReal.ofReal_ne_top)

theorem back_strip (b : ℝ) : Strip (fun y => y-2*b) (Iic b) := by
  refine ⟨by fun_prop,?_⟩
  have h := (integrableOn_exp_mul_Iic (by norm_num : (0:ℝ)<2) b).mul_const
    (Real.exp (-(2*b)))
  apply h.congr
  exact .of_forall fun y => by dsimp only;rw [← Real.exp_add];congr 1;ring

variable {f : ℝ → ℝ} {S : Set ℝ}

theorem oneTerm_int (hs : Strip f S) {κ : ℕ} (hk : κ ≤ 1)
    (p : ℕ) [Fact p.Prime] (v : ℕ × ℕ) :
    IntegrableOn (fun y => oneTerm κ p (f y) y v) S := by
  obtain ⟨C,_,h⟩ := oneTerm_bound κ p (prime_pos p)
  exact ((hs.exp.const_mul C).mul_const (pairCost v)).mono'
    (oneTerm_cont (prime_pos p) hk hs.cont v).aestronglyMeasurable
    (.of_forall fun y => h (f y) y v)

theorem integral_pair (hs : Strip f S) (p : ℕ) [Fact p.Prime] (v : ℕ × ℕ) :
    (∫ y in S, pair p (f y) y v) =
      mix p v.1 v.2 (∫ y in S, oneTerm 0 p (f y) y v)
        (∫ y in S, oneTerm 1 p (f y) y v) := by
  have ha := (oneTerm_int hs (show 0 ≤ 1 by decide) p v).const_mul (parityFactor p v.1 v.2 0)
  have hb := (oneTerm_int hs le_rfl p v).const_mul (parityFactor p v.1 v.2 1)
  simp only [pair,mix,integral_add ha hb,integral_const_mul]

theorem full_sum (hs : Strip f S) (p : ℕ) [Fact p.Prime] :
    HasSum (fun v => ∫ y in S, pair p (f y) y v) (∫ y in S, full p (f y) y) := by
  obtain ⟨C,_,h⟩ := pair_bound p
  apply hasSum_integral_of_dominated_convergence
    (fun v y => C * Real.exp (f y+y) * pairCost v)
  · exact fun v => (pair_cont p hs.cont v).aestronglyMeasurable
  · exact fun v => .of_forall fun y => h _ _ v
  · exact .of_forall fun _ => pairCost_sum.mul_left _
  · simpa only [tsum_mul_left] using (hs.exp.const_mul C).mul_const (∑' v, pairCost v)
  · exact .of_forall fun y => (pair_summable p (f y) y).hasSum

theorem full_integrable (hs : Strip f S) (p : ℕ) [Fact p.Prime] :
    IntegrableOn (fun y => full p (f y) y) S := by
  obtain ⟨C,_,h⟩ := pair_bound p
  have hm : AEStronglyMeasurable (fun y => full p (f y) y) (volume.restrict S) := by
    apply aestronglyMeasurable_of_tendsto_ae (Filter.atTop : Filter (Finset (ℕ × ℕ)))
      (f:=fun l y => ∑ v ∈ l, pair p (f y) y v)
    · exact fun l => (continuous_finsetSum _ fun v _ => pair_cont p hs.cont v).aestronglyMeasurable
    · exact .of_forall fun y => (pair_summable p (f y) y).hasSum
  apply ((hs.exp.const_mul C).mul_const (∑' v, pairCost v)).mono' hm
  filter_upwards with y
  rw [full,← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm (pair_summable p (f y) y).norm).trans
    ((pair_summable p (f y) y).norm.tsum_le_tsum (h _ _) (pairCost_sum.mul_left _))

end
end YoungWu.Band.Split
end

-- RSRows
section
open Real
namespace YoungWu.Band.Split
noncomputable section

theorem home_sum (N : ℝ) : Summable (home N) := by
  obtain ⟨C,hc,h⟩ := density_exp 1
  apply (damp_summable.mul_left (C*exp (log N))).of_norm_bounded
  intro n
  rcases eq_zero_or_pos n with rfl|np
  · simp
  rw [home,norm_mul,mass_norm]
  apply (mul_le_mul_of_nonneg_left (h _) (mass_nonneg n)).trans_eq
  rw [one_mul,exp_sub,exp_log (by positivity : 0<(n:ℝ)),damp]
  ring

theorem unit_home {η : ℝ} (he : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℕ, ∀ N : ℝ, ‖∑' n, onUnit p (home N) n‖ ≤
      C * exp ((1/2+η)*log N) := by
  obtain ⟨A,ha,h⟩ := home_bound (1/2+η)
  obtain ⟨B,hb,d⟩ := QuarticEqualGapDivisors.card_divisors_le_rpow
    (show 0 < η/2 by positivity)
  let s := -1-η/2
  have hs : Summable (ep s) := ep_sum (by unfold s;linarith)
  have u : 0 ≤ ∑' n, ep s n := tsum_nonneg (fun n => (ep_pos s n).le)
  refine ⟨A*B*∑' n,ep s n,by positivity,fun p N => ?_⟩
  have j := (unit_sum p (home_sum N)).norm
  apply (norm_tsum_le_tsum_norm j).trans
  apply (j.tsum_le_tsum _ (hs.mul_left (A*B*exp ((1/2+η)*log N)))).trans_eq
  · rw [tsum_mul_left];ring
  · intro n
    have v := ep_pos s n
    rw [onUnit]
    split
    · rw [norm_zero];positivity
    · rename_i hn
      have np : 0 < n := Nat.pos_of_ne_zero (by rintro rfl;exact hn (dvd_zero _))
      apply (h N n).trans
      apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (d n np.ne') ha) (Real.exp_pos _).le)
        (ep_pos _ _).le).trans_eq
      rw [← ep_real (η/2) np]
      have q : ep s n = ep (η/2) n * ep (-(1/2+(1/2+η))) n := by
        rw [ep,ep,ep,← Real.exp_add];unfold s;congr 1;ring
      rw [q];ring

def admitted (p : ℕ) (N X : ℝ) (b : Bool) (v : ℕ × ℕ) :=
  home N v.1 * onUnit p (branch b X) v.2

def principal (p : ℕ) (N X : ℝ) : ℂ :=
  2*((p-1:ℕ):ℂ)⁻¹ * ((∑' n, onUnit p (home N) n) * ∑' m, onUnit p (row 0 X) m)

def forward (p : ℕ) (N X : ℝ) (b : Bool) (v : ℕ × ℕ) :=
  admitted p N X b (if b then opposite p v else above p v)

def backRow (p : ℕ) (N X : ℝ) (v : ℕ × ℕ) :=
  admitted p N X false (below p v)

theorem admitted_sum (p : ℕ) (N : ℝ) {X : ℝ} (hx : 0<X) (b : Bool) :
    Summable (admitted p N X b) :=
  summable_mul_of_summable_norm (home_sum N).norm (unit_sum p (branch_sum b hx)).norm

theorem forward_sum {p : ℕ} (hp : 0<p) (N : ℝ) {X : ℝ} (hx : 0<X) (b : Bool) :
    Summable (forward p N X b) := by
  cases b
  · exact (above_sum hp (admitted_sum p N hx false)).summable
  · exact (opposite_sum hp (admitted_sum p N hx true) (fun m => by simp [admitted])).summable

theorem backRow_sum {p : ℕ} (hp : 0<p) (N : ℝ) {X : ℝ} (hx : 0<X) :
    Summable (backRow p N X) :=
  (below_sum hp (admitted_sum p N hx false)).summable

def principalPair (p : ℕ) (N X : ℝ) (v : ℕ × ℕ) :=
  2*((p-1:ℕ):ℂ)⁻¹ * (onUnit p (home N) v.1 * onUnit p (row 0 X) v.2)

theorem principal_sum (p : ℕ) (N : ℝ) {X : ℝ} (hx : 0<X) :
    HasSum (principalPair p N X) (principal p N X) := by
  have a := unit_sum p (home_sum N)
  have b := unit_sum p (row_summable 0 hx)
  exact (a.hasSum.mul b.hasSum (summable_mul_of_summable_norm a.norm b.norm)).mul_left _

variable (p : ℕ) [Fact p.Prime]

theorem heavy_home (y : ℝ) (n : ℕ) :
    heavy p y n = home (p*exp y) n := by
  rw [heavy,home,Real.log_mul (prime_pos p).ne' (exp_pos y).ne',Real.log_exp,
    show log p+y-log n=y+(log p-log n) by ring]

set_option maxHeartbeats 600000 in
theorem pair_rows (x y : ℝ) (v : ℕ × ℕ) :
    pair p x y v =
      greaterRow p (admitted p (p*exp y) (p*exp x) false) v +
      reverseRow p (admitted p (p*exp y) (p*exp x) false) v +
      oppositeRow p (admitted p (p*exp y) (p*exp x) true) v -
      principalPair p (p*exp y) (p*exp x) v := by
  rcases v with ⟨n,m⟩
  simp only [pair,mix_formula,oneTerm,heavy_home,greaterRow,reverseRow,oppositeRow,
    principalPair,admitted,onUnit,branch,Bool.false_eq_true,ite_false,ite_true,raw]
  by_cases hm : p ∣ m
  · simp [hm]
  simp only [hm,or_false,ite_false,mul_add,mul_sub]
  by_cases hl : m < n
  · simp [hl,not_le.mpr hl,ite_mul]
  · simp [hl,le_of_not_gt hl,ite_mul]

theorem full_rows (x y : ℝ) :
    full p x y =
      (∑' v, forward p (p*exp y) (p*exp x) false v) +
      (∑' v, backRow p (p*exp y) (p*exp x) v) +
      (∑' v, forward p (p*exp y) (p*exp x) true v) -
      principal p (p*exp y) (p*exp x) := by
  have hp := (Fact.out : p.Prime).pos
  have hx := mul_pos (prime_pos p) (exp_pos x)
  have hf := admitted_sum p (p*exp y) hx false
  have ht := admitted_sum p (p*exp y) hx true
  have a := above_sum hp hf
  have b := below_sum hp hf
  have c := opposite_sum hp ht (fun m => by simp [admitted])
  have sa : Summable (greaterRow p (admitted p (p*exp y) (p*exp x) false)) :=
    sum_if hf (fun v => (v.2:ZMod p) = (v.1:ZMod p) ∧ v.2 < v.1)
  have sb : Summable (reverseRow p (admitted p (p*exp y) (p*exp x) false)) :=
    sum_if hf (fun v => (v.2:ZMod p) = (v.1:ZMod p) ∧ v.1 ≤ v.2)
  have sc : Summable (oppositeRow p (admitted p (p*exp y) (p*exp x) true)) :=
    sum_if ht (fun v => (v.2:ZMod p) = -(v.1:ZMod p))
  have h := ((sa.hasSum.add sb.hasSum).add sc.hasSum).sub (principal_sum p (p*exp y) hx)
  rw [← a.tsum_eq,← b.tsum_eq,← c.tsum_eq] at h
  exact (h.congr_fun (g:=pair p x y) (pair_rows p x y)).tsum_eq

end
end YoungWu.Band.Split
end

-- AngleSelbergBase
section
open Finset
namespace YoungWu.Angle
open YoungWu.Divided

private theorem unit_flip (c j : ℕ) :
    integerEstKloosterman c 1 j = kl c j 1 := by
  by_cases hc : c = 0
  · simp [integerEstKloosterman, kl, hc]
  let : NeZero c := ⟨hc⟩
  rw [integerEstKloosterman, dite_eq_right hc, kl, dite_eq_right hc, estKloosterman,
    Erdos287.MaassPoincare.kloostermanSum]
  refine Fintype.sum_equiv (Equiv.inv (ZMod c)ˣ) _ _ ?_
  intro x
  simp [add_comm]

theorem kl_selberg {a b : ℕ} (hb : 0 < b) (c : ℕ) :
    kl c a b = ∑ d ∈ (a.gcd b).divisors, if d ∣ c then
      (d : ℂ) * kl (c / d) (a / d * (b / d)) 1 else 0 := by
  by_cases hc : c = 0
  · simp [kl, hc]
  let : NeZero c := ⟨hc⟩
  have hg := (Nat.gcd_pos_of_pos_right a hb).ne'
  have inter : c.divisors.filter (fun d => d ∣ a ∧ d ∣ b) =
      (a.gcd b).divisors.filter (fun d => d ∣ c) := by
    ext d
    simp [Nat.mem_divisors, hc, hg, Nat.dvd_gcd_iff, and_comm]
  have per := est_shift_selberg (q := c) 1 a b (Nat.coprime_one_left _)
  simp only [Nat.cast_one, one_mul, Int.cast_natCast, Int.natCast_dvd_natCast] at per
  rw [kl, dite_eq_right hc, Erdos287.MaassPoincare.kloostermanSum]
  simp only [Int.cast_natCast]
  change estKloosterman (a : ZMod c) (b : ZMod c) = _
  rw [per, ← sum_filter, inter, ← sum_filter]
  apply sum_congr rfl
  intro d _
  rw [← Int.natCast_ediv, ← Nat.cast_mul, unit_flip]

theorem divisor_delta {a b : ℕ} (ha : 0 < a) :
    (if a = b then (1 : ℂ) else 0) =
      ∑ d ∈ (a.gcd b).divisors, if a / d * (b / d) = 1 then (1 : ℂ) else 0 := by
  have uniq (d : ℕ) (hd : d ∈ (a.gcd b).divisors) (h : a / d * (b / d) = 1) :
      d = a ∧ d = b := by
    have div := Nat.dvd_of_mem_divisors hd
    have da : a / d = 1 := Nat.dvd_one.mp (by rw [← h]; exact dvd_mul_right _ _)
    have db : b / d = 1 := Nat.dvd_one.mp (by rw [← h]; exact dvd_mul_left _ _)
    exact ⟨by simpa [da] using Nat.mul_div_cancel' (div.trans (Nat.gcd_dvd_left ..)),
      by simpa [db] using Nat.mul_div_cancel' (div.trans (Nat.gcd_dvd_right ..))⟩
  by_cases e : a = b
  · subst b
    rw [sum_eq_single_of_mem a (by simp [ha.ne'])]
    · simp [Nat.div_self ha]
    · intro d hd ne
      exact ite_eq_right (fun h => ne (uniq d hd h).1)
  · rw [ite_eq_right e]
    symm
    apply sum_eq_zero
    intro d hd
    exact ite_eq_right fun h => e ((uniq d hd h).1.symm.trans (uniq d hd h).2)

end YoungWu.Angle
end

-- AngleSelberg
section
open Finset Real
namespace YoungWu.Angle
open YoungWu.Divided

private theorem lift_term {w a b c d : ℕ} (hd : 0 < d)
    (da : d ∣ a) (db : d ∣ b) (dc : d ∣ c) :
    ((d : ℂ) * kl (c / d) (a / d * (b / d)) 1) * ((2 * π / (c : ℝ) : ℝ) : ℂ) *
      signedJ w (4 * π * sqrt ((a : ℝ) * b) / c) =
      term w (a / d * (b / d)) 1 (c / d) := by
  obtain ⟨x, rfl⟩ := da
  obtain ⟨y, rfl⟩ := db
  obtain ⟨z, rfl⟩ := dc
  by_cases hz : z = 0
  · simp [hz, term]
  have e : sqrt (((d : ℝ) * x) * ((d : ℝ) * y)) = d * sqrt ((x : ℝ) * y) := by
    rw [show ((d : ℝ) * x) * ((d : ℝ) * y) = (d : ℝ) ^ 2 * (x * (y : ℝ)) by ring,
      sqrt_mul (by positivity), sqrt_sq (by positivity)]
  have arg : 4 * π * sqrt (((d : ℝ) * x) * ((d : ℝ) * y)) / (d * (z : ℝ)) =
      4 * π * sqrt ((x : ℝ) * y) / z := by rw [e]; field_simp
  simp only [term, Nat.mul_div_cancel_left _ hd, Nat.cast_one, Nat.cast_mul, mul_one, arg]
  push_cast
  field_simp [show (d : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr hd.ne']

private theorem term_selberg {w a b : ℕ} (hb : 0 < b) (c : ℕ) :
    term w a b c = ∑ d ∈ (a.gcd b).divisors, if d ∣ c then
      term w (a / d * (b / d)) 1 (c / d) else 0 := by
  rw [term, kl_selberg hb, sum_mul, sum_mul]
  refine sum_congr rfl fun d hd => ?_
  have div := Nat.dvd_of_mem_divisors hd
  by_cases dc : d ∣ c
  · rw [ite_eq_left dc, ite_eq_left dc]
    exact lift_term (Nat.pos_of_mem_divisors hd) (div.trans (Nat.gcd_dvd_left ..))
      (div.trans (Nat.gcd_dvd_right ..)) dc
  · simp [dc]

private theorem multiples_sum {w d : ℕ} (hw : 2 ≤ w) (hd : 0 < d) (j : ℕ) :
    HasSum (fun c : ℕ => if d ∣ c then term w j 1 (c / d) else 0) (∑' c : ℕ, term w j 1 c) := by
  have inj : Function.Injective (fun n : ℕ => d * n) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hd h
  apply (inj.hasSum_iff (f := fun c : ℕ => if d ∣ c then term w j 1 (c / d) else 0)
    (fun c hc => ite_eq_right fun h => hc (by obtain ⟨n, rfl⟩ := h; exact ⟨n, rfl⟩))).mp
  simpa only [Function.comp_def, dvd_mul_right, ite_true, Nat.mul_div_cancel_left _ hd]
    using (term_summable hw j 1).hasSum

theorem diagonal {w a b : ℕ} (hw : 2 ≤ w) (ha : 0 < a) (hb : 0 < b) :
    pet w a b = ∑ d ∈ (Nat.gcd a b).divisors, pet w (a / d * (b / d)) 1 := by
  simp only [pet, sum_add_distrib]
  rw [divisor_delta ha]
  congr 1
  have row (d : ℕ) (hd : d ∈ (a.gcd b).divisors) :
      HasSum (fun c : ℕ => if d ∣ c then term w (a / d * (b / d)) 1 (c / d) else 0)
        (∑' c : ℕ, term w (a / d * (b / d)) 1 c) :=
    multiples_sum hw (Nat.pos_of_mem_divisors hd) _
  exact ((hasSum_sum row).congr_fun fun c => term_selberg hb c).tsum_eq

end YoungWu.Angle
end

-- AngleCluster
section
open MeasureTheory
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu.Angle
open YoungWu.Divided

variable {p K D s m R:ℕ} {M:ℝ}

theorem Width.limit (w:Width p K D s M) (ru:(R:ℝ)≤(p:ℝ)^(64/119:ℝ)): R≤ p:=by
  apply Nat.cast_le (α:=ℝ) |>.mp
  exact ru.trans ((rpow_le_rpow_of_exponent_le w.pp
    (by norm_num:(64/119:ℝ)≤1)).trans_eq (rpow_one _))

end YoungWu.Angle
end

-- AngleGram
section
open MeasureTheory
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu.Angle
open YoungWu.Divided

variable {p K D s N m:ℕ} {M:ℝ}

theorem Width.below (w:Width p K D s M) (hp:p.Prime) (nu:((N^2:ℕ):ℝ)≤(p:ℝ)^(64/119:ℝ))
    (hm:m∈Icc 1 N):m.Coprime p:=by
  have bound:=w.limit nu
  have h:=(mem_Icc.mp hm).2
  have l:0< m:=(mem_Icc.mp hm).1
  have i:=hp.one_lt
  have j:m< p:=by nlinarith
  exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt l j)).symm

end YoungWu.Angle
end

-- AnglePolar
section
open Finset
open scoped ComplexConjugate
open Erdos287.HolomorphicPoincare

namespace YoungWu.Angle

theorem pet_re_nonneg {p w : ℕ} (pp : 0 < p) (wp : 0 < w) : 0 ≤ (pet w p p).re := by
  simpa only [sum_singleton, map_one, one_mul] using
    positive wp {1} (fun _ => p) (fun _ => 1) (fun _ _ => pp)

end YoungWu.Angle
end

-- AngleHeatArithmetic
section
open Finset

namespace YoungWu.Angle.Heat.Hecke

variable {p a b w : ℕ} {M : Type*} [AddCommMonoid M]

noncomputable def divSum (f : ℕ → M) (a b : ℕ) : M :=
  ∑ d ∈ (a.gcd b).divisors, f (a / d * (b / d))

noncomputable def away (f : ℕ → M) (p a b : ℕ) : M :=
  ∑ d ∈ (a.gcd b).divisors.filter (fun d => ¬ p ∣ d), f (p * (a / d) * (b / d))

theorem divSum_swap (f : ℕ → M) (a b : ℕ) : divSum f a b = divSum f b a := by
  rw [divSum, divSum, Nat.gcd_comm]
  exact sum_congr rfl fun d _ => congrArg f (mul_comm _ _)

theorem away_swap (f : ℕ → M) (p a b : ℕ) : away f p a b = away f p b a := by
  rw [away, away, Nat.gcd_comm]
  exact sum_congr rfl fun d _ => congrArg f (mul_right_comm _ _ _)

theorem divSum_at (f : ℕ → M) (hp : p.Prime) (ha : 0 < a) (b : ℕ) :
    (∑ d ∈ ((p*a).gcd b).divisors.filter (fun d => p ∣ d),
        f (p*a / d * (b / d))) =
      if p ∣ b then divSum f a (b/p) else 0 := by
  by_cases pb : p ∣ b
  · rw [ite_eq_left pb]
    obtain ⟨c, rfl⟩ := pb
    rw [Nat.gcd_mul_left, Nat.mul_div_cancel_left _ hp.pos, divSum]
    have e (g : ℕ) (gp : 0 < g) :
        (p*g).divisors.filter (fun d => p ∣ d) = g.divisors.image (p * ·) := by
      ext d
      constructor
      · intro h
        obtain ⟨hd, pd⟩ := mem_filter.mp h
        obtain ⟨x, rfl⟩ := pd
        exact mem_image.mpr ⟨x, Nat.mem_divisors.mpr
          ⟨(Nat.mul_dvd_mul_iff_left hp.pos).mp (Nat.dvd_of_mem_divisors hd), gp.ne'⟩, rfl⟩
      · intro h
        obtain ⟨x, hx, rfl⟩ := mem_image.mp h
        exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
          ⟨(Nat.mul_dvd_mul_iff_left hp.pos).mpr (Nat.dvd_of_mem_divisors hx),
            (mul_pos hp.pos gp).ne'⟩, dvd_mul_right ..⟩
    rw [e _ (Nat.gcd_pos_of_pos_left _ ha), sum_image
      (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)]
    exact sum_congr rfl fun d _ => by simp only [Nat.mul_div_mul_left _ _ hp.pos]
  · rw [ite_eq_right pb]
    apply sum_eq_zero
    intro d hd
    obtain ⟨h, pd⟩ := mem_filter.mp hd
    exact (pb (pd.trans ((Nat.dvd_of_mem_divisors h).trans (Nat.gcd_dvd_right ..)))).elim

theorem divSum_away (f : ℕ → M) (hp : p.Prime) (ha : 0 < a) (b : ℕ) :
    (∑ d ∈ ((p*a).gcd b).divisors.filter (fun d => ¬ p ∣ d),
        f (p*a / d * (b / d))) = away f p a b := by
  have e : ((p*a).gcd b).divisors.filter (fun d => ¬ p ∣ d) =
      (a.gcd b).divisors.filter (fun d => ¬ p ∣ d) := by
    ext d
    by_cases pd : p ∣ d
    · simp [pd]
    have h := (hp.coprime_iff_not_dvd.mpr pd).symm
    simp [Nat.mem_divisors, Nat.dvd_gcd_iff, h.dvd_mul_left,
      (Nat.gcd_pos_of_pos_left b ha).ne', (Nat.gcd_pos_of_pos_left b (mul_pos hp.pos ha)).ne']
  rw [e, away]
  refine sum_congr rfl fun d hd => ?_
  rw [Nat.mul_div_assoc p ((Nat.dvd_of_mem_divisors (mem_filter.mp hd).1).trans
    (Nat.gcd_dvd_left ..))]

theorem divSum_prime (f : ℕ → M) (hp : p.Prime) (ha : 0 < a) (b : ℕ) :
    divSum f (p*a) b = (if p ∣ b then divSum f a (b/p) else 0) + away f p a b := by
  rw [divSum, ← sum_filter_add_sum_filter_not _ (fun d => p ∣ d),
    divSum_at f hp ha b, divSum_away f hp ha b]

theorem divSum_shift (f : ℕ → M) (hp : p.Prime) (ha : 0 < a) (hb : 0 < b) :
    divSum f (p*a) b + (if p ∣ a then divSum f (a/p) b else 0) =
      divSum f a (p*b) + (if p ∣ b then divSum f a (b/p) else 0) := by
  rw [divSum_prime f hp ha, divSum_swap f a (p*b), divSum_prime f hp hb,
    divSum_swap f b (a/p), away_swap f p b a]
  ac_rfl

theorem pet_shift (hw : 2 ≤ w) (hp : p.Prime) (ha : 0 < a) (hb : 0 < b) :
    pet w (p*a) b + (if p ∣ a then pet w (a/p) b else 0) =
      pet w a (p*b) + (if p ∣ b then pet w a (b/p) else 0) := by
  let f := fun n => pet w n 1
  have h {x y : ℕ} (hx : 0 < x) (hy : 0 < y) : pet w x y = divSum f x y :=
    YoungWu.Angle.diagonal hw hx hy
  have la : (if p ∣ a then pet w (a/p) b else 0) =
      if p ∣ a then divSum f (a/p) b else 0 := by
    split
    · rename_i pa; exact h (Nat.div_pos (Nat.le_of_dvd ha pa) hp.pos) hb
    · rfl
  have lb : (if p ∣ b then pet w a (b/p) else 0) =
      if p ∣ b then divSum f a (b/p) else 0 := by
    split
    · rename_i pb; exact h ha (Nat.div_pos (Nat.le_of_dvd hb pb) hp.pos)
    · rfl
  rw [la, lb, h (mul_pos hp.pos ha) hb, h ha (mul_pos hp.pos hb), divSum_shift f hp ha hb]

end YoungWu.Angle.Heat.Hecke
end

-- AngleHeatMultiplication
section
namespace YoungWu.Angle.Heat.Hecke

variable {p q a b : ℕ}

theorem prime_induction {P : ℕ → Prop} (one : P 1)
    (step : ∀ {p a : ℕ}, p.Prime → 0 < a → P a → (p ∣ a → P (a/p)) → P (p*a))
    (n : ℕ) (np : 0 < n) : P n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases e : n = 1
    · rwa [e]
    obtain ⟨p, hp, a, rfl⟩ := Nat.exists_prime_and_dvd e
    have ap : 0 < a := Nat.pos_of_mul_pos_left np
    have lt : a < p * a := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt ap
    exact step hp ap (ih a lt ap) (fun pa => ih (a / p) ((Nat.div_le_self ..).trans_lt lt)
      (Nat.div_pos (Nat.le_of_dvd ap pa) hp.pos))

theorem eigen_product {R : Type*} [CommRing R] (f : ℕ → R) (one : f 1 = 1)
    (step : ∀ {p a : ℕ}, p.Prime → 0 < a →
      f (p*a) + (if p ∣ a then f (a/p) else 0) = f p * f a)
    (ha : 0 < a) (hb : 0 < b) :
    f a * f b = divSum f a b := by
  revert b
  refine prime_induction (P := fun a => ∀ {b}, 0 < b → f a * f b = divSum f a b)
    ?_ ?_ a ha
  · intro b _
    simp [one, divSum]
  intro p x hp hx ih ih' b hb
  have t := divSum_shift f hp hx hb
  have s : (if p ∣ x then divSum f (x/p) b else 0) =
      (if p ∣ x then f (x/p) else 0) * f b := by
    split
    · rename_i px; exact (ih' px hb).symm
    · exact (zero_mul _).symm
  have u : (if p ∣ b then divSum f x (b/p) else 0) =
      f x * (if p ∣ b then f (b/p) else 0) := by
    split
    · rename_i pb; exact (ih (Nat.div_pos (Nat.le_of_dvd hb pb) hp.pos)).symm
    · exact (mul_zero _).symm
  rw [s, u, ← ih (mul_pos hp.pos hb), ← mul_add, step hp hb] at t
  apply add_right_cancel (b := (if p ∣ x then f (x/p) else 0) * f b)
  rw [t, ← add_mul, step hp hx]
  ring

theorem eigen_coprime {R : Type*} [CommRing R] (f : ℕ → R) (one : f 1 = 1)
    (step : ∀ {p a : ℕ}, p.Prime → 0 < a →
      f (p*a) + (if p ∣ a then f (a/p) else 0) = f p * f a)
    (ha : 0 < a) (hb : 0 < b) (ab : a.Coprime b) :
    f (a*b) = f a * f b := by
  rw [eigen_product f one step ha hb, divSum, ab.gcd_eq_one]
  simp

end YoungWu.Angle.Heat.Hecke
end

-- AngleHeatPrimeMaps
section
open scoped InnerProductSpace ComplexConjugate

namespace YoungWu.Angle.Heat.Hecke

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {v u : ℕ → E}

open scoped Function

noncomputable def swing (v : ℕ → E) (p a : ℕ) : E :=
  v (p * a) + if p ∣ a then v (a / p) else 0

theorem dvd_quotient {p q n : ℕ} (pq : p.Coprime q) (qn : q ∣ n) :
    p ∣ n / q ↔ p ∣ n := by
  conv_rhs => rw [← Nat.mul_div_cancel' qn, pq.dvd_mul_left]

omit [InnerProductSpace ℂ E] in
theorem swing_comm {p q : ℕ} (pq : p.Coprime q) (v : ℕ → E) (n : ℕ) :
    swing (swing v p) q n = swing (swing v q) p n := by
  simp only [swing, pq.dvd_mul_left, pq.symm.dvd_mul_left, mul_left_comm p q]
  by_cases pn : p ∣ n
  · by_cases qn : q ∣ n
    · simp only [pn, qn, dvd_quotient pq qn, dvd_quotient pq.symm pn, ite_true,
        Nat.mul_div_assoc q pn, Nat.mul_div_assoc p qn, Nat.div_div_eq_div_mul,
        mul_comm p q]
      simp only [add_assoc, add_left_comm, add_comm]
    · simp [pn, qn, dvd_quotient pq.symm pn, Nat.mul_div_assoc q pn]
  · by_cases qn : q ∣ n
    · simp [pn, qn, dvd_quotient pq qn, Nat.mul_div_assoc p qn]
    · simp [pn, qn]

theorem end_comm {p q : ℕ} (pq : p.Coprime q)
    (sp : Submodule.span ℂ (Set.range v) = ⊤) {T S : Module.End ℂ E}
    (tp : ∀ n, T (v n) = swing v p n) (sq : ∀ n, S (v n) = swing v q n) :
    Commute T S := by
  apply (Submodule.linearMap_eq_iff_of_span_eq_top _ _ sp).mpr
  rintro ⟨_, n, rfl⟩
  change T (S (v n)) = S (T (v n))
  rw [sq, tp]
  have h (p q : ℕ) (U : Module.End ℂ E) (hu : ∀ n, U (v n) = swing v p n) :
      U (swing v q n) = swing (swing v p) q n := by
    unfold swing
    rw [map_add, hu]
    split
    · rw [hu]
      rfl
    · rw [map_zero]
      rfl
  rw [h p q T tp, h q p S sq, swing_comm pq]

theorem prime_maps (sp : Submodule.span ℂ (Set.range v) = ⊤)
    (hs : ∀ (p : ℕ), p.Prime → ∀ a b, ⟪swing v p a, v b⟫_ℂ = ⟪v a, swing v p b⟫_ℂ) :
    ∃ T : Nat.Primes → Module.End ℂ E,
      (∀ p n, T p (v n) = swing v p n) ∧
        (∀ p, (T p).IsSymmetric) ∧ Pairwise (Commute on T) := by
  choose T hT st using (fun p : Nat.Primes => symmetric_extension sp (hs p p.property))
  refine ⟨T, hT, st, ?_⟩
  intro p q ne
  have pq := (Nat.coprime_primes p.property q.property).mpr (fun h => ne (Subtype.ext h))
  exact end_comm pq sp (hT p) (hT q)

end YoungWu.Angle.Heat.Hecke
end

-- AngleHeatJoint
section
open scoped InnerProductSpace ComplexConjugate

namespace YoungWu.Angle.Heat.Hecke

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {v u : ℕ → E}

open scoped Function
open Module.End

variable [FiniteDimensional ℂ E]

theorem simultaneous {ι : Type} {T : ι → Module.End ℂ E} (st : ∀ i, (T i).IsSymmetric)
    (comm : Pairwise (Commute on T)) :
    ∃ J : Type, ∃ _ : Fintype J, ∃ b : OrthonormalBasis J ℂ E, ∃ μ : J → ι → ℝ,
      ∀ j i, T i (b j) = (μ j i : ℂ) • b j := by
  classical
  let W : (ι → ℂ) → Submodule ℂ E := fun χ => ⨅ i, eigenspace (T i) (χ i)
  let α : (ι → ℂ) → Type := fun χ => Fin (Module.finrank ℂ (W χ))
  let o (χ : ι → ℂ) : OrthonormalBasis (α χ) ℂ (W χ) := stdOrthonormalBasis ℂ (W χ)
  have hs : DirectSum.IsInternal W :=
    LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute st comm
  have ho : OrthogonalFamily ℂ (fun χ => W χ) (fun χ => (W χ).subtypeₗᵢ) :=
    LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces st
  let J := Σ χ, α χ
  let : Finite J := (hs.collectedBasis (fun χ => (o χ).toBasis)).linearIndependent.finite
  let : Fintype J := Fintype.ofFinite J
  let b : OrthonormalBasis J ℂ E :=
    (hs.collectedBasis (fun χ => (o χ).toBasis)).toOrthonormalBasis
      (hs.collectedBasis_orthonormal ho (fun χ => (o χ).orthonormal))
  refine ⟨J, inferInstance, b, fun j i => (j.1 i).re, ?_⟩
  intro j i
  have hm : b j ∈ W j.1 := by
    simpa only [b, Module.Basis.coe_toOrthonormalBasis] using
      hs.collectedBasis_mem (fun χ => (o χ).toBasis) j
  have h : b j ∈ eigenspace (T i) (j.1 i) :=
    (Submodule.mem_iInf fun i => eigenspace (T i) (j.1 i)).mp hm i
  have he : HasEigenvalue (T i) (j.1 i) :=
    hasEigenvalue_of_hasEigenvector ⟨h, b.orthonormal.ne_zero j⟩
  have hr : ((j.1 i).re : ℂ) = j.1 i :=
    RCLike.conj_eq_iff_re.mp ((st i).conj_eigenvalue_eq_self he)
  rw [hr]
  exact mem_eigenspace_iff.mp h

theorem prime_basis (sp : Submodule.span ℂ (Set.range v) = ⊤)
    (hs : ∀ (p : ℕ), p.Prime → ∀ a b, ⟪swing v p a, v b⟫_ℂ = ⟪v a, swing v p b⟫_ℂ) :
    ∃ J : Type, ∃ _ : Fintype J, ∃ b : OrthonormalBasis J ℂ E, ∃ μ : J → Nat.Primes → ℝ,
      ∀ j (p : Nat.Primes) n, ⟪b j, swing v p n⟫_ℂ = (μ j p : ℂ) * ⟪b j, v n⟫_ℂ := by
  obtain ⟨T, act, st, comm⟩ := prime_maps sp hs
  obtain ⟨J, fj, b, μ, h⟩ := simultaneous st comm
  refine ⟨J, fj, b, μ, ?_⟩
  intro j p n
  rw [← act p n, ← st p, h, inner_smul_left, Complex.conj_ofReal]

end YoungWu.Angle.Heat.Hecke
end

-- AngleHeatRatios
section
open scoped InnerProductSpace ComplexConjugate

namespace YoungWu.Angle.Heat.Hecke

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {v u : ℕ → E}

structure IsHecke (l : ℕ → ℝ) : Prop where
  zero : l 0 = 0
  one : l 1 = 1
  step : ∀ {p n : ℕ}, p.Prime → 0 < n →
    l (p*n) + (if p ∣ n then l (n/p) else 0) = l p * l n

theorem eigen_scalars (c : ℕ → ℂ) (μ : Nat.Primes → ℝ) (zero : c 0 = 0)
    (step : ∀ (p : Nat.Primes) n,
      c (p*n) + (if (p:ℕ) ∣ n then c (n/p) else 0) = (μ p : ℂ) * c n) (n : ℕ) :
    ∃ r : ℝ, c n = (r : ℂ) * c 1 := by
  rcases n.eq_zero_or_pos with rfl | np
  · exact ⟨0, by simp [zero]⟩
  refine prime_induction (P := fun n => ∃ r : ℝ, c n = (r : ℂ) * c 1) ⟨1, by simp⟩ ?_ n np
  rintro p a hp _ ⟨r, hr⟩ ih
  have h := step ⟨p, hp⟩ a
  change c (p*a) + (if p ∣ a then c (a/p) else 0) = (μ ⟨p, hp⟩ : ℂ) * c a at h
  by_cases pa : p ∣ a
  · obtain ⟨s, hs⟩ := ih pa
    refine ⟨μ ⟨p, hp⟩ * r - s, ?_⟩
    rw [ite_eq_left pa, hr, hs] at h
    rw [eq_sub_of_add_eq h]
    push_cast
    ring
  · refine ⟨μ ⟨p, hp⟩ * r, ?_⟩
    rw [ite_eq_right pa, add_zero, hr] at h
    rw [h, Complex.ofReal_mul, mul_assoc]

theorem eigen_rules (c : ℕ → ℂ) (μ : Nat.Primes → ℝ) (zero : c 0 = 0)
    (step : ∀ (p : Nat.Primes) n,
      c (p*n) + (if (p:ℕ) ∣ n then c (n/p) else 0) = (μ p : ℂ) * c n)
    (l : ℕ → ℝ) (hl : ∀ n, c n = (l n : ℂ) * c 1) (nz : c 1 ≠ 0) :
    IsHecke l := by
  have h1 : l 1 = 1 := by
    apply Complex.ofReal_injective
    apply mul_right_cancel₀ nz
    rw [← hl, Complex.ofReal_one, one_mul]
  have hp (p : Nat.Primes) : l p = μ p := by
    apply Complex.ofReal_injective
    apply mul_right_cancel₀ nz
    have pn : ¬ (p : ℕ) ∣ 1 := p.property.not_dvd_one
    simpa only [← hl, mul_one, ite_eq_right pn, add_zero] using step p 1
  refine ⟨?_, h1, ?_⟩
  · apply Complex.ofReal_injective
    apply mul_right_cancel₀ nz
    rw [← hl, zero, Complex.ofReal_zero, zero_mul]
  intro p n pp _
  have h := step ⟨p, pp⟩ n
  rw [← hp ⟨p, pp⟩] at h
  change c (p*n) + (if p ∣ n then c (n/p) else 0) = (l p : ℂ) * c n at h
  apply Complex.ofReal_injective
  apply mul_right_cancel₀ nz
  rw [Complex.ofReal_add, Complex.ofReal_mul, add_mul, mul_assoc, ← hl, ← hl]
  by_cases pn : p ∣ n
  · rw [ite_eq_left pn, ← hl]
    simpa only [ite_eq_left pn] using h
  · rw [ite_eq_right pn, Complex.ofReal_zero, zero_mul]
    simpa only [ite_eq_right pn] using h

theorem eigen_row (sp : Submodule.span ℂ (Set.range v) = ⊤) (vz : v 0 = 0)
    {x : E} (xn : x ≠ 0) (μ : Nat.Primes → ℝ)
    (h : ∀ (p : Nat.Primes) n, ⟪x, swing v p n⟫_ℂ = (μ p : ℂ) * ⟪x, v n⟫_ℂ) :
    ⟪x, v 1⟫_ℂ ≠ 0 ∧ ∃ l : ℕ → ℝ, IsHecke l ∧
      ∀ n, ⟪x, v n⟫_ℂ = (l n : ℂ) * ⟪x, v 1⟫_ℂ := by
  let c (n : ℕ) := ⟪x, v n⟫_ℂ
  have z : c 0 = 0 := by simp [c, vz]
  have s (p : Nat.Primes) (n : ℕ) :
      c (p*n) + (if (p:ℕ) ∣ n then c (n/p) else 0) = (μ p : ℂ) * c n := by
    simpa [c, swing, inner_add_right, apply_ite (inner ℂ x)] using h p n
  choose l hl using eigen_scalars c μ z s
  have nz : c 1 ≠ 0 := by
    intro bad
    apply xn
    apply span_ext sp
    intro n
    rw [inner_zero_right, ← inner_eq_zero_symm]
    change c n = 0
    rw [hl, bad, mul_zero]
  exact ⟨nz, l, eigen_rules c μ z s l hl nz, hl⟩

end YoungWu.Angle.Heat.Hecke
end

-- RSAverage
section
open MeasureTheory Complex Set Finset
namespace YoungWu.Band.Split
noncomputable section
open scoped Classical

variable {T U : ℝ} {p : ℕ} [Fact p.Prime]

def integralBand (H : ℝ → ℝ → ℂ) (a b : ℝ) : ℂ :=
  (∫ y in Set.Ioc a b, H (-y) y) - (∫ y in Set.Iic b, H (y-2*b) y)
    + (∫ y in Set.Iic a, H (y-2*a) y)

theorem term_band (ht : 0 < T) (htu : T ≤ U) (p : ℕ) [Fact p.Prime]
    {κ : ℕ} (hk : κ ≤ 1) (v : ℕ × ℕ) :
    integralBand (fun x y => oneTerm κ p x y v) (Real.log T) (Real.log U) =
      (mass v.1:ℂ)*(mass v.2:ℂ)*folded κ T U p v.1 v.2 := by
  rcases v with ⟨n,m⟩
  change _ = (mass n:ℂ) * (mass m:ℂ) * folded κ T U p n m
  rcases eq_or_ne n 0 with rfl|hn
  · simp [integralBand,oneTerm]
  rcases eq_or_ne m 0 with rfl|hm
  · simp [integralBand,oneTerm]
  rw [integralBand,folded_eq (prime_pos p) (by positivity) (by positivity) ht htu hk]
  simp only [oneTerm_repr (prime_pos p),integral_const_mul,difference,endpoint]
  ring

theorem pair_band (ht : 0 < T) (htu : T ≤ U) (p : ℕ) [Fact p.Prime] (v : ℕ × ℕ) :
    integralBand (fun x y => pair p x y v) (Real.log T) (Real.log U) =
      mix p v.1 v.2 ((mass v.1:ℂ)*(mass v.2:ℂ)*folded 0 T U p v.1 v.2)
        ((mass v.1:ℂ)*(mass v.2:ℂ)*folded 1 T U p v.1 v.2) := by
  rw [← term_band ht htu p (show 0≤1 by decide) v,
    ← term_band ht htu p le_rfl v]
  simp only [integralBand,integral_pair (front_strip _ _),integral_pair (back_strip _),mix]
  ring

theorem divisor_product {p : ℕ} [Fact p.Prime] (χ : DirichletCharacter ℂ p)
    (n m : ℕ) (d : ℂ) :
    divisorCoeff χ n * divisorCoeff χ⁻¹ m * (2*((n:ℂ)*m)^(-(1/2:ℂ))*d) =
      χ (n:ZMod p) * χ⁻¹ (m:ZMod p) * (2*((mass n:ℂ)*(mass m:ℂ)*d)) := by
  have e : ((n:ℂ)*m)^(-(1/2:ℂ)) = (n:ℂ)^(-(1/2:ℂ)) * (m:ℂ)^(-(1/2:ℂ)) := by
    simpa only [ofReal_natCast] using
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg m) (-(1/2:ℂ))
  rw [e,← mass_eq,← mass_eq,divisorCoeff,divisorCoeff]
  ring

theorem average_integral (ht : 0 < T) (htu : T ≤ U) (p : ℕ) [Fact p.Prime] :
    average T U p = integralBand (full p) (Real.log T) (Real.log U) := by
  let Ω := (univ : Finset (DirichletCharacter ℂ p)).erase 1
  let F := fun (v : ℕ × ℕ) κ => (mass v.1:ℂ)*(mass v.2:ℂ)*folded κ T U p v.1 v.2
  have hs (χ : DirichletCharacter ℂ p) (hχ : χ ∈ Ω) :
      HasSum (fun v : ℕ × ℕ =>
        χ (v.1:ZMod p) * χ⁻¹ (v.2:ZMod p) * (2 * F v (parity χ))) (projection T U χ) := by
    have he := (mem_erase.mp hχ).1
    apply (fourth_projection (prime_primitive he) he ht (ht.trans_le htu)).congr_fun
    intro v
    exact (divisor_product χ v.1 v.2 (folded (parity χ) T U p v.1 v.2)).symm
  have ha := (hasSum_sum hs).mul_left ((p-1:ℕ):ℂ)⁻¹
  have hb := ((full_sum (front_strip (Real.log T) (Real.log U)) p).sub
    (full_sum (back_strip (Real.log U)) p)).add (full_sum (back_strip (Real.log T)) p)
  have av : average T U p = ((p-1:ℕ):ℂ)⁻¹ * ∑ χ ∈ Ω, projection T U χ := by
    unfold average
    apply congrArg (fun z : ℂ => ((p-1:ℕ):ℂ)⁻¹ * z)
    exact Finset.sum_congr (by ext χ; simp [Ω]) (fun _ _ => rfl)
  rw [av]
  refine ha.unique ?_
  apply hb.congr_fun
  intro v
  refine Eq.trans ?_ ((pair_band ht htu p v).trans (mix_char p v.1 v.2 (F v))).symm
  apply congrArg (fun z : ℂ => ((p-1:ℕ):ℂ)⁻¹ * z)
  exact Finset.sum_congr (by ext χ; simp [Ω]) (fun _ _ => rfl)

end
end YoungWu.Band.Split
end
