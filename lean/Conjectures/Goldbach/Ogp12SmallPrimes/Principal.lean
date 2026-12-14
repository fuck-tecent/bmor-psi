import Conjectures.Goldbach.Ogp12SmallPrimes.Reciprocal
import Conjectures.Goldbach.Ogp12SmallPrimes.RayErh

namespace Conjectures.Goldbach.Ogp12SmallPrimes_aux.Uniform

open NumberField Complex Filter Finset Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
open CMGold MaynardIdealAnalytic MaynardFiniteRay IsDedekindDomain
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical nonZeroDivisors
noncomputable section

variable {K : Type} [Field K] [NumberField K] {ξ : Ideal (𝓞 K) →*₀ ℂ} {d : Ideal (𝓞 K)}

def PrincipalAt (d : Ideal (𝓞 K)) (ξ : Ideal (𝓞 K) →*₀ ℂ) : Prop :=
  ∀ I, I ≠ 0 → ξ I = if IsCoprime I d then 1 else 0

lemma principal_factors (hd : d ≠ 0) (hp : PrincipalAt d ξ) :
    ∃ E : ℂ → ℂ, (∀ s : ℂ, 1 < s.re → qLFunction ξ s = E s * dedekindZeta K s) ∧
    (∀ s : ℂ, 0 < s.re → AnalyticAt ℂ E s ∧ E s ≠ 0 ∧ ‖E s‖ ≤ d.absNorm) := by
  let support : Set (FinPlace K) := {v | v.asIdeal ∣ d}
  have hf : support.Finite :=
    (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (S := 𝓞 K) d.absNorm).subset
      fun _ hv => absNorm_le_of_dvd hd hv
  let S := hf.toFinset
  have hS (v : FinPlace K) : v ∈ S ↔ v.asIdeal ∣ d := hf.mem_toFinset
  have hcop (I : Ideal (𝓞 K)) : (∀ v ∈ S, ¬ v.asIdeal ∣ I) ↔ IsCoprime I d := by
    rw [Ideal.isCoprime_iff_sup_eq]
    constructor
    · intro h
      by_contra hne
      obtain ⟨P,hP,hle⟩ := Ideal.exists_le_maximal (I ⊔ d) hne
      have hdP : d ≤ P := le_sup_right.trans hle
      let v : FinPlace K := ⟨P,hP.isPrime,ne_bot_of_le_ne_bot hd hdP⟩
      exact h v ((hS v).mpr (Ideal.dvd_iff_le.mpr hdP)) (Ideal.dvd_iff_le.mpr (le_sup_left.trans hle))
    · intro h v hv hi
      have hle := sup_le (Ideal.dvd_iff_le.mp hi) (Ideal.dvd_iff_le.mp ((hS v).mp hv))
      rw [h] at hle
      exact v.isPrime.ne_top (top_le_iff.mp hle)
  let E := fun s : ℂ => ∏ v ∈ S, (1 - (v.asIdeal.absNorm : ℂ)^(-s))
  have hn (v : FinPlace K) : 2 ≤ (v.asIdeal.absNorm : ℝ) := by
    have hne : v.asIdeal.absNorm ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
    have hh := CMGold.absNorm_pos v.ne_bot
    exact_mod_cast (show 2 ≤ v.asIdeal.absNorm by omega)
  refine ⟨E,?_,?_⟩
  · intro s hs
    have hξ (I : Ideal (𝓞 K)) : ‖ξ I‖ ≤ 1 := by
      by_cases hi : I = 0
      · rw [hi,map_zero,norm_zero]; exact zero_le_one
      rw [hp I hi]; split <;> simp
    have hz := (Conjectures.EmberEdisonNumberTheory.OaiHeckeIdealSeriesEulerProduct K
      (idealOne K) norm_idealOne_le_one s hs).2.2 S
    have hze : (∑' I : Ideal (𝓞 K), idealOne K I * (I.absNorm : ℂ)^(-s)) = dedekindZeta K s := by
      rw [← Ray.series norm_idealOne_le_one hs,qLFunction_eq_LSeries norm_idealOne_le_one hs,
        qDirCoeff_idealOne,LSeries_qRepCount_eq_dedekindZeta]
    change (∑' I : Ideal (𝓞 K), if ∀ v ∈ S, ¬ v.asIdeal ∣ I then
        idealOne K I * (I.absNorm : ℂ)^(-s) else 0) =
      (∏ v ∈ S, (1 - idealOne K v.asIdeal * (v.asIdeal.absNorm : ℂ)^(-s))) *
      (∑' I : Ideal (𝓞 K), idealOne K I * (I.absNorm : ℂ)^(-s)) at hz
    have hv (v : FinPlace K) : idealOne K v.asIdeal = 1 := idealOne_apply v.ne_bot
    simp only [hze,hv,one_mul,hcop] at hz
    rw [Ray.series hξ hs]
    refine Eq.trans (tsum_congr ?_) hz
    intro I
    by_cases hi : I = 0
    · rw [hi,map_zero ξ,map_zero (idealOne K),zero_mul,ite_self]
    rw [hp I hi, idealOne_apply hi]; split <;> simp
  intro s hs
  have hlt (v : FinPlace K) : ‖(v.asIdeal.absNorm : ℂ)^(-s)‖ < 1 := by
    have hv : 1 < (v.asIdeal.absNorm : ℝ) := by linarith [hn v]
    rw [← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hv),neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg hv (neg_lt_zero.mpr hs)
  refine ⟨?_,?_,?_⟩
  · unfold E
    apply Finset.analyticAt_fun_prod
    intro v _
    have hv : (v.asIdeal.absNorm : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (CMGold.absNorm_pos v.ne_bot).ne'
    simp only [Complex.cpow_def_of_ne_zero hv]
    exact (show Differentiable ℂ (fun w : ℂ => 1 - Complex.exp (Complex.log (v.asIdeal.absNorm : ℂ) * -w))
      by fun_prop).analyticAt _
  · refine prod_ne_zero_iff.mpr fun v _ => sub_ne_zero.mpr ?_
    intro he
    have ht := hlt v
    rw [← he,norm_one] at ht
    exact lt_irrefl _ ht
  · have hdv : (∏ v ∈ S, v.asIdeal) ∣ d := by
      refine Finset.prod_dvd_of_coprime ?_ (fun v hv => (hS v).mp hv)
      intro v _ w _ hne
      exact HeightOneSpectrum.isCoprime_of_ne v w hne
    have he := Nat.cast_le (α := ℝ) |>.mpr (absNorm_le_of_dvd hd hdv)
    rw [map_prod,Nat.cast_prod] at he
    unfold E
    rw [norm_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_).trans he
    intro v _
    exact (norm_sub_le _ _).trans (by rw [norm_one];linarith [hlt v,hn v])

set_option maxHeartbeats 800000 in
theorem principal_envelope (hk : Module.finrank ℚ K = 2) (hd : d ≠ 0) (hp : PrincipalAt d ξ)
    {P δ : ℝ} (hu : δ ≤ 1/2) (hP : 6^2 * |(discr K : ℝ)| * 3^3 * d.absNorm ≤ P) :
    Envelope ξ δ P := by
  obtain ⟨E,he,hE⟩ := principal_factors hd hp
  obtain ⟨Z,hz,ha,hn⟩ := Conjectures.Goldbach.AlpogeExtendedRiemannHypothesis K
  have hnz (s : ℂ) (hs : 1/2 < s.re) : Z s ≠ 0 := fun h => hs.ne' (hn s (by linarith) h)
  have hc : IsContinuation K Z := ⟨hz,hnz 1 (by simp; norm_num),ha⟩
  refine ⟨fun z => Z z * E z / (z+1),fun z => (z-1)/(z+1),?_,?_,?_⟩
  · intro z hs
    dsimp only
    have h1 : 0 < z.re - 1 := by linarith
    have h2 : z.re - 1 ≤ ‖z-1‖ := by simpa using Complex.re_le_norm (z-1)
    have h3 := h1.trans_le h2
    have h4 := Complex.ne_zero_of_re_pos (show 0 < (z+1).re by simp; linarith)
    rw [ha z hs, he z hs]
    refine ⟨by ring,div_ne_zero (norm_pos_iff.mp h3) h4,?_⟩
    rw [norm_div,inv_div]
    have h5 : ‖z+1‖ ≤ ‖z-1‖ + 2 := by
      simpa [show z-1+2 = z+1 by ring] using norm_add_le (z-1) (2:ℂ)
    apply (div_le_div_of_nonneg_right h5 h3.le).trans
    rw [add_div,div_self h3.ne'];gcongr
  · intro z hs
    dsimp only
    have hz1 : 1/2 < z.re := by linarith
    have h4 := Complex.ne_zero_of_re_pos (show 0 < (z+1).re by simp; linarith)
    obtain ⟨he',he0,_⟩ := hE z (by linarith)
    have hplus : AnalyticAt ℂ (fun w : ℂ => w+1) z := analyticAt_id.add analyticAt_const
    have hminus : AnalyticAt ℂ (fun w : ℂ => w-1) z := analyticAt_id.sub analyticAt_const
    refine ⟨((hz.analyticAt z).mul he').div hplus h4,
      div_ne_zero (mul_ne_zero (hnz z hz1) he0) h4,
      hminus.div hplus h4,?_⟩
    rw [norm_div,div_le_one (norm_pos_iff.mpr h4)]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    simp only [Complex.sq_norm,Complex.normSq_apply,add_re,add_im,sub_re,sub_im,one_re,one_im]
    nlinarith
  intro z hs hs'
  dsimp only
  have hg := Beal55Split.norm_continuation_strip_le K hc (z := z) (by linarith) (by linarith)
  rw [hk] at hg
  have ht : 1 ≤ ‖z+1‖ := (show 1 ≤ (z+1).re by simp;linarith).trans (Complex.re_le_norm _)
  rw [norm_div,norm_mul]
  apply (div_le_self (by positivity) ht).trans
  apply (mul_le_mul hg (hE z (by linarith)).2.2 (norm_nonneg _) (by positivity)).trans
  calc
    _ ≤ 6^2 * |(discr K : ℝ)| * (3 * (‖z‖+2)) ^ 3 * d.absNorm := by
      gcongr; linarith [Complex.abs_im_le_norm z,norm_nonneg z]
    _ = 6^2 * |(discr K : ℝ)| * 3^3 * d.absNorm * (‖z‖+2)^3 := by ring
    _ ≤ P * (‖z‖+2)^4 := mul_le_mul hP
      (pow_le_pow_right₀ (by linarith [norm_nonneg z]) (by decide)) (by positivity)
      (le_trans (by positivity) hP)

end
end Conjectures.Goldbach.Ogp12SmallPrimes_aux.Uniform
