import Conjectures.Goldbach.Anon16Fermat5p43.Arch
import Conjectures.Goldbach.Anon16Fermat5p43.Kernel

/- Adapted from quietsmile's Anon16Fermat5p43 Arch, Bounds and Kernel
   and Anon16Fermat5p29 Part2HalfPlane. At degree 23 the shift 44
   keeps the larger of the two cutoffs below the square of 229. -/
noncomputable section
namespace Fermat523.Bounds
open NumberField InfinitePlace Ideal IsDedekindDomain Fermat529.Certificate
open Fermat529.HalfPlane Complex
open OAI.NumberTheory.Transcendence.Arith
open scoped Real Topology Classical nonZeroDivisors
variable {K : Type} [Field K] [NumberField K]

lemma arch23 (hd : Module.finrank ℚ K = 23) :
    commonArch K (11/10) ≤ Real.log |(discr K:ℝ)| / 2 - 21.9 := by
  have ht (w : InfinitePlace K) : archTerm w (11/10) ≤ -(w.mult : ℝ) := by
    unfold archTerm
    split
    · next h =>
      rw [h.mult_eq_one, Nat.cast_one]
      have hc : 2.719 * ((11/10/2:ℝ)+1) / π ≤ 1.4 :=
        (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_d20])
      linarith [Fermat543.Bounds.psi_shift (by norm_num : (0:ℝ) < 11/10/2),
        Fermat543.Bounds.log_est (by norm_num : 0 < (11/10/2:ℝ)+1) Real.pi_pos]
    · next h =>
      rw [(not_isReal_iff_isComplex.mp h).mult_eq_two,Nat.cast_ofNat]
      have hc : 2.719 * ((11/10:ℝ)+1) / (2*π) ≤ 10/11 :=
        (div_le_iff₀ (by positivity : 0 < 2*π)).mpr (by linarith [Real.pi_gt_d20])
      linarith [Fermat543.Bounds.psi_shift (by norm_num : (0:ℝ) < 11/10),
        Fermat543.Bounds.log_est (by norm_num : 0 < (11/10:ℝ)+1) (by positivity : 0 < 2*π)]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun v _ => ht v)
  rw [Finset.sum_neg_distrib,← Nat.cast_sum, sum_mult_eq,hd] at hs
  unfold commonArch
  linarith

def kernel (F G : ℂ → ℂ) (z : ℂ) : ℂ :=
  (((z - 1) / z) * (F z - G z) - 1 / z) / ((F z + 44) * (G z + 44))

lemma shift {u : ℂ} (hu : 0 < u.re) : 44 ≤ ‖u + 44‖ := by
  apply le_trans _ (re_le_norm _)
  norm_num
  linarith

lemma shift_ne {u : ℂ} (hu : 0 < u.re) : u + 44 ≠ 0 :=
  norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 44).trans_le (shift hu))

lemma separation {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) :
    44 * ‖u - v‖ ≤ ‖u + 44‖ * ‖v + 44‖ := by
  have ha : ‖u - 44‖ ≤ ‖u + 44‖ := by
    simpa using cayley hu (show (0 : ℝ) < 44 by norm_num)
  have hb : ‖v - 44‖ ≤ ‖v + 44‖ := by
    simpa using cayley hv (show (0 : ℝ) < 44 by norm_num)
  have he := norm_sub_le ((u-44)*(v+44)) ((v-44)*(u+44))
  rw [show (u-44)*(v+44)-(v-44)*(u+44) = 88*(u-v) by ring,
    norm_mul,norm_mul,norm_mul] at he
  norm_num at he
  nlinarith [mul_le_mul_of_nonneg_right ha (norm_nonneg (v+44)),
    mul_le_mul_of_nonneg_right hb (norm_nonneg (u+44))]

lemma kernel_bound {F G : ℂ → ℂ} (hf : Right F) (hg : Right G)
    (z : ℂ) (hz : 1/2 < z.re) : ‖kernel F G z‖ ≤ 46 / 1936 := by
  have hu := (hf z hz).2
  have hv := (hg z hz).2
  have hp := mul_le_mul (shift hu) (shift hv) (by norm_num) (norm_nonneg _)
  have h1 : ‖1 / z‖ ≤ 2 := by
    rw [norm_div,norm_one]
    have h := hz.trans_le (re_le_norm z)
    rw [div_le_iff₀ (by linarith : 0 < ‖z‖)]
    linarith
  unfold kernel
  rw [norm_div,norm_mul,div_le_iff₀ (by linarith)]
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  have h2 := mul_le_of_le_one_left (norm_nonneg (F z - G z)) (blaschke hz)
  linarith [separation hu hv]

lemma kernel_diff {F G : ℂ → ℂ} (hf : Right F) (hg : Right G)
    (z : ℂ) (hz : 1/2 < z.re) : DifferentiableAt ℂ (kernel F G) z := by
  obtain ⟨hf',hu⟩ := hf z hz
  obtain ⟨hg',hv⟩ := hg z hz
  have hn : z ≠ 0 := by rintro rfl; norm_num at hz
  have he := mul_ne_zero (shift_ne hu) (shift_ne hv)
  unfold kernel
  fun_prop (disch := assumption)


set_option maxHeartbeats 800000 in
theorem poleN {n : ℕ} (hn : 0 < n) {F G : ℂ → ℂ} (hf : Right F) (hg : Right G)
    {u v : ℝ} (hu : F (11/10) = u) (hv : G (11/10) = v) (hs : 46 / 1936 * (44 + 3/5*(u+v))^2 < Real.sqrt n)
    (hr : ∃ A : ℝ, ∀ x : ℝ, 2 ≤ x →
      Real.exp (Real.log (n:ℝ) * x) * ‖F x - G x - 1 / ((x : ℂ)-1)‖ ≤ A) : False := by
  obtain ⟨A,hA⟩ := hr
  have ht : ∃ A : ℝ, ∀ x : ℝ, 2 ≤ x →
      Real.exp (Real.log (n:ℝ) * x) * ‖kernel F G x‖ ≤ A := by
    refine ⟨A,fun x hx => le_trans ?_ (hA x hx)⟩
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have hz : 1 / 2 < (x:ℂ).re := by rw [ofReal_re]; linarith
    have hn : (x:ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
    have hn' : (x:ℂ) - 1 ≠ 0 := by
      rw [sub_ne_zero,Ne,ofReal_eq_one]
      linarith
    unfold kernel
    have he : ((x:ℂ)-1)/x * (F x - G x) - 1/x =
        ((x:ℂ)-1)/x * (F x - G x - 1/((x:ℂ)-1)) := by field_simp
    rw [he,norm_div,norm_mul,norm_mul]
    have hd := mul_le_mul (shift (hf x hz).2) (shift (hg x hz).2)
      (by norm_num) (norm_nonneg _)
    exact (div_le_self (by positivity) (by linarith)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (blaschke hz))
  have hh := transfer (Real.log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ (n:ℝ)))
    (kernel_diff hf hg) (kernel_bound hf hg) ht
  rw [Real.exp_half,Real.exp_log (by exact_mod_cast hn : (0:ℝ) < (n:ℝ))] at hh
  have hv' : ‖kernel F G 1‖ = 1 / (‖F 1 + 44‖ * ‖G 1 + 44‖) := by
    simp [kernel]
  have hp := mul_le_mul (shift (hf 1 (by norm_num)).2)
    (shift (hg 1 (by norm_num)).2) (by norm_num) (norm_nonneg _)
  rw [hv',←mul_div_assoc,mul_one,div_le_iff₀ (by linarith)] at hh

  have hsum : ‖F 1 + 44‖ + ‖G 1 + 44‖ ≤ 2 * (44 + 3/5*(u+v)) := by
    have ha := norm_add_le (F 1) 44
    have hb := norm_add_le (G 1) 44
    norm_num at ha hb
    linarith [Fermat543.Bounds.harnack6 hf hu, Fermat543.Bounds.harnack6 hg hv]
  have hprod : ‖F 1 + 44‖ * ‖G 1 + 44‖ ≤ (44 + 3/5*(u+v))^2 := by
    nlinarith [sq_nonneg (‖F 1 + 44‖ - ‖G 1 + 44‖),
      pow_le_pow_left₀ (by positivity) hsum 2]
  linarith

set_option maxHeartbeats 1000000 in
theorem detects23 {n : ℕ} (hn : 0 < n) (d : ℝ) (hd : Module.finrank ℚ K = 23)
    (hb : Real.log |(discr K : ℝ)| ≤ d)
    (hs : 46 / 1936 * (44 + 3/5*(d-33.8))^2 < Real.sqrt n)
    (χ : ClassGroup (𝓞 K) →* ℂˣ) (hχ₀ : χ ≠ 1) (hq : ∀ x, χ (x^2) = 1) :
    ∃ I : (Ideal (𝓞 K))⁰, absNorm (I:Ideal (𝓞 K)) ≤ n ∧ χ (ClassGroup.mk0 I) ≠ 1 := by
  by_contra! hχ
  have hc : ∀ ψ : CFT.Hecke K, (∀ v, ψ.Unramified v) → (∀ w, ψ.parityBit w = 0) →
      ψ⁻¹ = ψ → CompletionData ψ := by
    intro ψ hu hp hi
    obtain ⟨H,hd,hs,⟨C,_,hC⟩,he⟩ := completed_exists ψ hu hp hi
    exact ⟨H,hd,hs,⟨C,0,fun z _ => hC z⟩,he⟩
  obtain ⟨F,hf,he⟩ := compare_one hc 1 (by simp)
  obtain ⟨G,hg,he'⟩ := compare_one hc χ hq
  have hh (x : ℝ) (hx : 11/10 ≤ x) :
      ∃ u v : ℝ, F x = ↑(commonArch K x + 1 / (x-1) - u) ∧
        G x = ↑(commonArch K x - v) ∧
        HasSum (fun i : Powers K => term i x) u ∧
        HasSum (fun i : Powers K => sign χ i * term i x) v := by
    refine ⟨_,_,?_,?_,(summable_term hx).hasSum,(summable_twisted χ hx).hasSum⟩
    · simpa [sign] using he x hx
    · simpa only [ite_eq_right hχ₀,add_zero] using he' x hx
  obtain ⟨u,v,hu,hv,hu',hv'⟩ := hh (11/10) le_rfl
  rw [Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_ofNat] at hu hv
  apply poleN hn hf hg hu hv
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ 2)
      (by norm_num : (0:ℝ) ≤ 46/1936)) hs
    · have hp := (hf (11/10) (by norm_num)).2
      have hp' := (hg (11/10) (by norm_num)).2
      rw [hu,ofReal_re] at hp
      rw [hv,ofReal_re] at hp'
      linarith
    · linarith [arch23 hd,initial_bound hu' hv']
  obtain ⟨u₂,v₂,hu₂,hv₂,hu₂',hv₂'⟩ := hh 2 (by norm_num)
  refine ⟨Real.exp (Real.log n * 2) *
    ‖F (↑(2:ℝ)) - G (↑(2:ℝ)) - 1 / ((↑(2:ℝ):ℂ)-1)‖, fun x hx => ?_⟩
  obtain ⟨uₓ,vₓ,huₓ,hvₓ,huₓ',hvₓ'⟩ := hh x (by linarith)
  exact hasSum_le (fun i => Fermat543.Bounds.term_boundN hn hχ i hx)
    ((difference huₓ hvₓ huₓ' hvₓ').mul_left _) ((difference hu₂ hv₂ hu₂' hv₂').mul_left _)

theorem least23 {n : ℕ} (hn : 0 < n) (d : ℝ) (hd : Module.finrank ℚ K = 23)
    (hb : Real.log |(discr K : ℝ)| ≤ d)
    (hs : 46 / 1936 * (44 + 3/5*(d-33.8))^2 < Real.sqrt n)
    {P : (Ideal (𝓞 K))⁰} (h : Obstruction P) :
    absNorm (P : Ideal (𝓞 K)) ≤ n := by
  obtain ⟨χ,hχ,hq⟩ := separate h.bad
  obtain ⟨I,hI,hne⟩ := detects23 hn d hd hb hs χ (by rintro rfl; exact hχ rfl) hq
  by_contra! hp
  obtain ⟨x,hx⟩ := (isSquare_iff_exists_sq _).mp (h.least I (hI.trans_lt hp))
  exact hne (hx.symm ▸ hq x)

theorem leastC (hd : Module.finrank ℚ K = 23) (hb : |discr K| ≤ 23^23 * 2^22)
    {P : (Ideal (𝓞 K))⁰} (h : Obstruction P) :
    absNorm (P : Ideal (𝓞 K)) ≤ 19400 := by
  refine least23 (by decide) 88 hd ?_ ?_ h
  · apply (Real.log_le_iff_le_exp (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))).mpr
    have hh : |(discr K : ℝ)| ≤ 23^23 * 2^22 := by exact_mod_cast hb
    rw [show (88:ℝ) = (↑(88:ℕ):ℝ) * 1 by norm_num, Real.exp_nat_mul]
    apply hh.trans
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2718/1000)
      (by linarith [Real.exp_one_gt_d9] : (2718:ℝ)/1000 ≤ Real.exp 1) 88)
    norm_num
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num

theorem leastD (hd : Module.finrank ℚ K = 23) (hb : |discr K| ≤ 23^23 * 10^22)
    {P : (Ideal (𝓞 K))⁰} (h : Obstruction P) :
    absNorm (P : Ideal (𝓞 K)) ≤ 51100 := by
  refine least23 (by decide) 123 hd ?_ ?_ h
  · apply (Real.log_le_iff_le_exp (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))).mpr
    have hh : |(discr K : ℝ)| ≤ 23^23 * 10^22 := by exact_mod_cast hb
    rw [show (123:ℝ) = (↑(123:ℕ):ℝ) * 1 by norm_num, Real.exp_nat_mul]
    apply hh.trans
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2718/1000)
      (by linarith [Real.exp_one_gt_d9] : (2718:ℝ)/1000 ≤ Real.exp 1) 123)
    norm_num
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num

end Fermat523.Bounds
end
