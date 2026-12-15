import Conjectures.Goldbach.Anon16Fermat5p29.Part2Characters

noncomputable section
namespace Fermat529.HalfPlane
open NumberField Ideal IsDedekindDomain Filter Set
open scoped Real Topology nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]

/- The argument for convergence here follows Levent Alpöge and Claude,
   grh_show_term, Lib.ClassField.HeckeL.EulerProduct, summable_absNorm_rpow. -/
lemma ideal_summable {s : ℝ} (hs : 1 < s) :
    Summable fun I : Ideal (𝓞 K) => (absNorm I : ℝ) ^ (-s) := by
  obtain ⟨t, ht, -, hts⟩ : ∃ t : ℝ, (t - 1 : ℂ) * dedekindZeta K t ≠ 0 ∧ t ∈ Ioc 1 s :=
    (((tendsto_sub_one_mul_dedekindZeta_nhdsGT K).eventually_ne
      (mod_cast dedekindZeta_residue_ne_zero K)).and (Ioc_mem_nhdsGT hs)).exists
  have ha : LSeriesSummable (fun n => Nat.card {I : Ideal (𝓞 K) // absNorm I = n}) s := by
    refine LSeriesSummable.of_re_le_re (s := (t : ℂ)) (by simpa using hts) ?_
    by_contra hn
    exact right_ne_zero_of_mul ht (LSeries.eq_zero_of_not_LSeriesSummable _ _ hn)
  have hp (I : Ideal (𝓞 K)) : ∃! n : ℕ, I ∈ {J : Ideal (𝓞 K) | absNorm J = n} := by simp
  rw [summable_partition (fun I => by positivity) hp]
  refine ⟨fun n => (Ring.HasFiniteQuotients.finite_absNorm_eq n).summable (fun I => (absNorm I : ℝ) ^ (-s)),
    ha.norm.congr fun n => ?_⟩
  have he (I : {J : Ideal (𝓞 K) | absNorm J = n}) :
      (absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-s) = (n : ℝ) ^ (-s) :=
    congrArg (fun m : ℕ => (m : ℝ) ^ (-s)) I.property
  rw [tsum_congr he, tsum_const, nsmul_eq_mul]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Real.zero_rpow (neg_neg_of_pos (zero_lt_one.trans hs)).ne]
  · simp [LSeries.term_of_ne_zero hn, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
      Real.rpow_neg, div_eq_mul_inv, Set.coe_ofPred]

lemma injective_power : Function.Injective (fun i : Powers K => (powerIdeal i : Ideal (𝓞 K))) := by
  rintro ⟨v,m⟩ ⟨w,n⟩ (h : v.asIdeal ^ (m+1) = w.asIdeal ^ (n+1))
  have hp := Ideal.prime_of_isPrime v.ne_bot v.isPrime
  have hd : v.asIdeal ∣ w.asIdeal ^ (n+1) := by
    rw [← h]
    exact dvd_pow_self _ (by omega)
  have he : w = v := HeightOneSpectrum.asIdeal_injective
    ((w.isPrime.isMaximal w.ne_bot).eq_of_le v.isPrime.ne_top
      (Ideal.dvd_iff_le.mp (hp.dvd_of_dvd_pow hd)))
  subst w
  have hn := congrArg absNorm h
  rw [map_pow,map_pow] at hn
  have ht := (pow_right_strictMono₀ (HeightOneSpectrum.one_lt_absNorm v)).injective hn
  rw [Nat.succ.inj ht]

lemma summable_term {x : ℝ} (hx : 11/10 ≤ x) :
    Summable (fun i : Powers K => term i x) := by
  have hs := (ideal_summable (K := K) (s := 21/20) (by norm_num)).comp_injective injective_power
  apply (hs.mul_left 20).of_nonneg_of_le (fun i => term_nonneg i x)
  intro i
  have hp := HeightOneSpectrum.one_lt_absNorm i.1
  have hq : (i.1.asIdeal.absNorm:ℝ) ≤ (absNorm (powerIdeal i : Ideal (𝓞 K)) : ℝ) := by
    change _ ≤ (absNorm (i.1.asIdeal ^ (i.2+1)) : ℝ)
    rw [map_pow]
    exact_mod_cast Nat.le_self_pow (by omega : i.2+1 ≠ 0) _
  have hp' : (1:ℝ) < i.1.asIdeal.absNorm := by exact_mod_cast hp
  have ht : 0 < (absNorm (powerIdeal i : Ideal (𝓞 K)) : ℝ) := by linarith
  have hl : 0 ≤ logNorm i := Real.log_nonneg (by linarith)
  have hm : Real.log (i.1.asIdeal.absNorm:ℝ) ≤ logNorm i :=
    Real.log_le_log (by linarith) hq
  have hu := Real.add_one_le_exp (logNorm i * (x - 21/20))
  have hb : Real.log (i.1.asIdeal.absNorm:ℝ) ≤ 20 * Real.exp (logNorm i * (x - 21/20)) := by
    nlinarith
  apply (mul_le_mul_of_nonneg_right hb (Real.exp_pos (-(logNorm i * x))).le).trans
  rw [mul_assoc, ←Real.exp_add, Function.comp_apply, Real.rpow_def_of_pos ht]
  unfold logNorm
  exact le_of_eq (by ring_nf)

open NumberField.InfinitePlace

def arch (K : Type*) [Field K] [NumberField K] (x : ℝ) : ℝ :=
  Real.log |(discr K : ℝ)| / 2 + 1/x +
    (nrRealPlaces K : ℝ)/2 * (deriv (Real.log ∘ Real.Gamma) (x/2) - Real.log π) +
    (nrComplexPlaces K : ℝ) * (deriv (Real.log ∘ Real.Gamma) x - Real.log (2*π))

lemma psi_le {x : ℝ} (hx : 0 < x) : deriv (Real.log ∘ Real.Gamma) x ≤ Real.log x := by
  have hg := Real.differentiableOn_Gamma_Ioi.differentiableAt (Ioi_mem_nhds hx)
  have hp := (Real.Gamma_pos_of_pos hx).ne'
  have hd : DifferentiableAt ℝ (Real.log ∘ Real.Gamma) x := hg.log hp
  have hs := Real.convexOn_log_Gamma.deriv_le_slope (x := x) (y := x+1) hx (show 0 < x + 1 by linarith)
    (by linarith) hd
  rw [slope_def_field,Function.comp_apply,Function.comp_apply,Real.Gamma_add_one hx.ne',
    Real.log_mul hx.ne' hp] at hs
  simpa using hs

lemma arch_le : arch K (11/10) ≤ Real.log |(discr K : ℝ)| / 2 + 10/11 := by
  have ha := (psi_le (by norm_num : (0:ℝ) < 11/10/2)).trans
    (Real.log_le_log (by norm_num) (by linarith [Real.pi_gt_three] : (11:ℝ)/10/2 ≤ π))
  have hb := (psi_le (by norm_num : (0:ℝ) < 11/10)).trans
    (Real.log_le_log (by norm_num) (by linarith [Real.pi_gt_three] : (11:ℝ)/10 ≤ 2*π))
  unfold arch
  linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (nrRealPlaces K : ℝ)/2)
      (sub_nonpos.mpr ha),
    mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (nrComplexPlaces K : ℝ))
      (sub_nonpos.mpr hb)]


lemma summable_twisted (χ : ClassGroup (𝓞 K) →* ℂˣ) {x : ℝ} (hx : 11/10 ≤ x) :
    Summable (fun i : Powers K => sign χ i * term i x) := by
  apply (summable_term (K := K) hx).of_norm_bounded
  intro i
  rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (term_nonneg _ _)]
  unfold sign
  split <;> simp

/-- On the real ray the two functions are specified by absolutely convergent
series. The remaining condition is holomorphic continuation of these values
into the right half-plane with positive real part. -/
def PositiveContinuation (χ : ClassGroup (𝓞 K) →* ℂˣ) : Prop :=
  ∃ F G : ℂ → ℂ, Right F ∧ Right G ∧ ∀ x : ℝ, 11/10 ≤ x →
    F x = ↑(arch K x + 1 / (x-1) - ∑' i : Powers K, term i x) ∧
    G x = ↑(arch K x - ∑' i : Powers K, sign χ i * term i x)

theorem euler_of_continuation {χ : ClassGroup (𝓞 K) →* ℂˣ} (h : PositiveContinuation χ) :
    EulerData χ := by
  obtain ⟨F,G,hf,hg,he⟩ := h
  refine ⟨F,G,arch K,hf,hg,arch_le,fun x hx => ?_⟩
  exact ⟨_,_,(he x hx).1,(he x hx).2,(summable_term hx).hasSum,(summable_twisted χ hx).hasSum⟩

theorem log_discr_bound (hd : |discr K| ≤ 29^29 * 10^28) :
    Real.log |(discr K : ℝ)| ≤ 173 := by
  apply (Real.log_le_iff_le_exp (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))).mpr
  have h : |(discr K : ℝ)| ≤ 29^29 * 10^28 := by exact_mod_cast hd
  rw [show (173:ℝ) = (↑(173:ℕ):ℝ) * 1 by norm_num, Real.exp_nat_mul]
  apply h.trans
  refine le_trans ?_ (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 27/10)
    (by linarith [Real.exp_one_gt_d9] : (27:ℝ)/10 ≤ Real.exp 1) 173)
  norm_num

theorem generation_of_continuation
    (hd : ∀ χ : ClassGroup (𝓞 K) →* ℂˣ, χ ≠ 1 → (∀ x, χ (x^2) = 1) →
      PositiveContinuation χ)
    (hb : |discr K| ≤ 29^29 * 10^28)
    {P : (Ideal (𝓞 K))⁰} (h : Certificate.Obstruction P) :
    absNorm (P : Ideal (𝓞 K)) ≤ 500000 :=
  generation_of_euler (fun χ hn hq => euler_of_continuation (hd χ hn hq))
    (log_discr_bound hb) h

end Fermat529.HalfPlane
end
