import Conjectures.Goldbach.Anon16Fermat5p47.Part7Class
import Conjectures.Goldbach.Anon16Fermat5p47.Part2Class
import Conjectures.Goldbach.Anon16Fermat5p29.Part2Detect

/- Adapted from the verified exponent 29 comparison. For the larger
   discriminants, use the full half-plane in Schwarz's lemma and retain
   the negative contribution of every archimedean factor. -/
noncomputable section
namespace Fermat547.HalfPlane
open Complex Filter Metric Fermat529.HalfPlane
open scoped Topology

set_option maxHeartbeats 1000000 in
lemma sharpHarnack {F : ℂ → ℂ} (h : Right F) {t : ℝ} (ht : F (11 / 10) = t) :
    ‖F 1‖ ≤ 6 / 5 * t := by
  have hp : 0 < t := by
    have h' := (h (11 / 10) (by norm_num)).2
    rwa [ht, ofReal_re] at h'
  let m := fun z : ℂ => 1/2 + (3/5)*((1+z)/(1-z))
  let g := fun z => (F (m z) - t) / (F (m z) + t)
  have hball {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) : 1 / 2 < (m z).re := by
    rw [mem_ball_zero_iff] at hz
    have hn : 1-z ≠ 0 := sub_ne_zero.mpr fun he => by rw [←he,norm_one] at hz; exact lt_irrefl _ hz
    have hh : 0 < ((1+z)/(1-z)).re := by
      rw [Complex.div_re]
      simp only [add_re,add_im,sub_re,sub_im,one_re,one_im,zero_add,zero_sub]
      have hsq : Complex.normSq z < 1 := by rw [← Complex.sq_norm]; nlinarith [norm_nonneg z]
      rw [normSq_apply] at hsq
      rw [← add_div]
      exact div_pos (by nlinarith) (Complex.normSq_pos.mpr hn)
    dsimp only [m]
    rw [add_re,mul_re]
    norm_num
    linarith
  have hd : DifferentiableOn ℂ g (ball 0 1) := by
    intro z hz
    obtain ⟨hd,hp'⟩ := h (m z) (hball hz)
    have hn : F (m z) + t ≠ 0 := by
      intro he
      have := congrArg re he
      simp only [add_re, ofReal_re, zero_re] at this
      linarith
    have hm : DifferentiableAt ℂ m z := by
      rw [mem_ball_zero_iff] at hz
      have hn' : 1-z ≠ 0 := sub_ne_zero.mpr fun he => by rw [←he,norm_one] at hz; exact lt_irrefl _ hz
      unfold m
      fun_prop (disch := assumption)
    exact (((hd.comp z hm).sub_const _).div ((hd.comp z hm).add_const _) hn).differentiableWithinAt
  have hm0 : m 0 = 11/10 := by norm_num [m]
  have hg : g 0 = 0 := by simp [g,hm0,ht]
  have hm : Set.MapsTo g (ball 0 1) (closedBall (g 0) 1) := by
    intro z hz
    rw [hg,mem_closedBall_zero_iff]
    dsimp [g]
    rw [norm_div]
    exact div_le_one_of_le₀ (cayley (h (m z) (hball hz)).2 hp) (norm_nonneg _)
  have he : dist (-1/11 : ℂ) 0 = 1 / 11 := by norm_num [dist_zero_right, norm_div]
  have hb := dist_le_div_mul_dist_of_mapsTo_ball hd hm
    (show (-1 / 11 : ℂ) ∈ ball 0 1 by rw [mem_ball, he]; norm_num)
  rw [he, hg, dist_zero_right] at hb
  have hm1 : m (-1/11) = 1 := by norm_num [m]
  dsimp only [g] at hb
  rw [hm1] at hb
  have hn : F 1 + t ≠ 0 := by
    intro h0
    have := congrArg re h0
    simp only [add_re, ofReal_re, zero_re] at this
    linarith [(h 1 (by norm_num)).2]
  change ‖(F 1 - t) / (F 1 + t)‖ ≤ _ at hb
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr hn)] at hb
  have ha := norm_sub_norm_le (F 1) (t:ℂ)
  have hc := norm_add_le (F 1) (t:ℂ)
  rw [Complex.norm_of_nonneg hp.le] at ha hc
  linarith

def Budget (N : ℕ) (B : ℝ) : Prop :=
  1 ≤ N ∧ 132/16900 * ((6/5 * (B-66) + 260)^2 / 4) < Real.sqrt N

variable {N : ℕ} {B : ℝ}
/-- A pole of residue one cannot be hidden by two positive real part functions
whose difference away from the pole is supported beyond the indicated norm. -/
theorem pole (hk : Budget N B) {F G : ℂ → ℂ} (hf : Right F) (hg : Right G)
    {u v : ℝ} (hu : F (11/10) = u) (hv : G (11/10) = v) (hs : u + v ≤ B-66)
    (hr : ∃ A : ℝ, ∀ x : ℝ, 2 ≤ x →
      Real.exp (Real.log (N:ℝ) * x) * ‖F x - G x - 1 / ((x : ℂ)-1)‖ ≤ A) : False := by
  obtain ⟨A,hA⟩ := hr
  have ht : ∃ A : ℝ, ∀ x : ℝ, 2 ≤ x →
      Real.exp (Real.log (N:ℝ) * x) * ‖kernel F G x‖ ≤ A := by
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
  have hh := transfer (Real.log_nonneg (by exact_mod_cast hk.1 : (1:ℝ) ≤ (N:ℝ)))
    (kernel_diff hf hg) (kernel_bound hf hg) ht
  rw [Real.exp_half,Real.exp_log (by exact_mod_cast hk.1 : (0:ℝ) < (N:ℝ))] at hh
  have hv' : ‖kernel F G 1‖ = 1 / (‖F 1 + 130‖ * ‖G 1 + 130‖) := by
    simp [kernel]
  have hp := mul_le_mul (shift (hf 1 (by norm_num)).2)
    (shift (hg 1 (by norm_num)).2) (by norm_num) (norm_nonneg _)
  rw [hv',←mul_div_assoc,mul_one,div_le_iff₀ (by linarith)] at hh
  have hsum : ‖F 1 + 130‖ + ‖G 1 + 130‖ ≤ 6/5 * (B-66) + 260 := by
    have ha := norm_add_le (F 1) 130
    have hb := norm_add_le (G 1) 130
    norm_num at ha hb
    linarith [sharpHarnack hf hu, sharpHarnack hg hv]
  have hprod : ‖F 1 + 130‖ * ‖G 1 + 130‖ ≤ (6/5 * (B-66) + 260)^2 / 4 := by
    nlinarith [sq_nonneg (‖F 1 + 130‖ - ‖G 1 + 130‖),
      pow_le_pow_left₀ (by positivity) hsum 2]
  linarith [hk.2]

open NumberField Ideal IsDedekindDomain Fermat547.Certificate InfinitePlace
open scoped nonZeroDivisors Real Classical
variable {K : Type} [Field K] [NumberField K]

set_option maxHeartbeats 1000000 in
lemma arch_est (hd : Module.finrank ℚ K = 47) :
    commonArch K (11/10) ≤ Real.log |(discr K:ℝ)| / 2 - 38 := by
  have aux {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : 4*x ≤ 704/1000*y) :
      Real.log x - Real.log y ≤ -(42/25) := by
    have h₁ := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < (2^2*x)/y)
    rw [Real.log_div (by positivity) hy.ne', Real.log_mul (by norm_num) hx.ne', Real.log_pow] at h₁
    have h₂ : 2^2*x/y ≤ 704/1000 := (div_le_iff₀ hy).mpr (by linarith)
    norm_num at h₁
    linarith [Real.log_two_gt_d9]
  have ht (w : InfinitePlace K) : archTerm w (11/10) ≤ -(21/25)*(w.mult:ℝ) := by
    unfold archTerm mult
    split
    · norm_num
      linarith [aux (by norm_num : (0:ℝ)<11/10/2) Real.pi_pos (by linarith [Real.pi_gt_d20]),
        psi_le (by norm_num : (0:ℝ) < 11/10/2)]
    · norm_num
      linarith [aux (by norm_num : (0:ℝ)<11/10) (by positivity : (0:ℝ)<2*π)
        (by linarith [Real.pi_gt_d20]), psi_le (by norm_num : (0:ℝ) < 11/10)]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun v _ => ht v)
  rw [← Finset.mul_sum,← Nat.cast_sum,sum_mult_eq,hd] at hs
  unfold commonArch
  linarith

def SharpData (χ : ClassGroup (𝓞 K) →* ℂˣ) : Prop :=
  ∃ (F G : ℂ → ℂ) (a : ℝ → ℝ), Right F ∧ Right G ∧
    a (11/10) ≤ Real.log |(discr K : ℝ)| / 2 - 38 ∧
    ∀ x : ℝ, 11/10 ≤ x → ∃ u v : ℝ,
      F x = ↑(a x + 1 / (x-1) - u) ∧ G x = ↑(a x - v) ∧
      HasSum (fun i : Powers K => term i x) u ∧
      HasSum (fun i : Powers K => sign χ i * term i x) v

lemma term_bound (hN : 1 ≤ N) {χ : ClassGroup (𝓞 K) →* ℂˣ}
    (hχ : ∀ I : (Ideal (𝓞 K))⁰, absNorm (I:Ideal (𝓞 K)) ≤ N →
      χ (ClassGroup.mk0 I) = 1) (i : Powers K) {x : ℝ} (hx : 2 ≤ x) :
    Real.exp (Real.log N * x) * ((1 - sign χ i) * term i x) ≤
    Real.exp (Real.log N * 2) * ((1 - sign χ i) * term i 2) := by
  by_cases h : absNorm (powerIdeal i : Ideal (𝓞 K)) ≤ N
  · simp [sign,hχ _ h]
  have hl : Real.log N ≤ logNorm i := by
    apply Real.log_le_log (by exact_mod_cast hN)
    exact_mod_cast le_of_not_ge h
  have hp : 0 ≤ 1 - sign χ i := by unfold sign; split <;> norm_num
  have hq : 1 ≤ i.1.asIdeal.absNorm :=
    absNorm_pos_of_nonZeroDivisors ⟨i.1.asIdeal, mem_nonZeroDivisors_of_ne_zero i.1.ne_bot⟩
  have hm : 0 ≤ Real.log (i.1.asIdeal.absNorm : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hq)
  have he (y : ℝ) : Real.exp (Real.log N * y) * ((1 - sign χ i) * term i y) =
      ((1 - sign χ i) * Real.log (i.1.asIdeal.absNorm : ℝ)) *
        Real.exp ((Real.log N - logNorm i) * y) := by
    unfold term
    rw [sub_mul (Real.log N), sub_eq_add_neg (Real.log N * y), Real.exp_add]
    ring
  rw [he,he]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hp hm)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hx (sub_nonpos.mpr hl))

theorem detects (hk : Budget N B) {χ : ClassGroup (𝓞 K) →* ℂˣ} (hd : SharpData χ)
    (hb : Real.log |(discr K : ℝ)| ≤ B) :
    ∃ I : (Ideal (𝓞 K))⁰, absNorm (I:Ideal (𝓞 K)) ≤ N ∧ χ (ClassGroup.mk0 I) ≠ 1 := by
  by_contra! hχ
  obtain ⟨F,G,a,hf,hg,ha,he⟩ := hd
  obtain ⟨u,v,hu,hv,hu',hv'⟩ := he (11/10) le_rfl
  rw [Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_ofNat] at hu hv
  apply pole hk hf hg hu hv
  · linarith [initial_bound hu' hv']
  obtain ⟨u₂,v₂,hu₂,hv₂,hu₂',hv₂'⟩ := he 2 (by norm_num)
  refine ⟨Real.exp (Real.log N * 2) *
    ‖F (↑(2:ℝ)) - G (↑(2:ℝ)) - 1 / ((↑(2:ℝ):ℂ)-1)‖, fun x hx => ?_⟩
  obtain ⟨uₓ,vₓ,huₓ,hvₓ,huₓ',hvₓ'⟩ := he x (by linarith)
  exact hasSum_le (fun i => term_bound hk.1 hχ i hx)
    ((difference huₓ hvₓ huₓ' hvₓ').mul_left _) ((difference hu₂ hv₂ hu₂' hv₂').mul_left _)

theorem generation_of_euler (hk : Budget N B)
    (hd : ∀ χ : ClassGroup (𝓞 K) →* ℂˣ, χ ≠ 1 → (∀ x, χ (x^2) = 1) → SharpData χ)
    (hb : Real.log |(discr K : ℝ)| ≤ B)
    {P : (Ideal (𝓞 K))⁰} (h : Obstruction P) :
    absNorm (P : Ideal (𝓞 K)) ≤ N := by
  obtain ⟨χ,hχ,hq⟩ := separate h.bad
  obtain ⟨I,hI,hne⟩ := detects hk (hd χ (by rintro rfl; exact hχ rfl) hq) hb
  by_contra! hn
  obtain ⟨x,hx⟩ := (isSquare_iff_exists_sq _).mp (h.least I (hI.trans_lt hn))
  exact hne (hx.symm ▸ hq x)

theorem log_discr_boundD (hd : |discr K| ≤ 47^47 * 10^46) :
    Real.log |(discr K : ℝ)| ≤ 287 := by
  apply (Real.log_le_iff_le_exp (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))).mpr
  have h : |(discr K : ℝ)| ≤ 47^47 * 10^46 := by exact_mod_cast hd
  rw [show (287:ℝ) = (↑(287:ℕ):ℝ) * 1 by norm_num, Real.exp_nat_mul]
  apply h.trans
  refine le_trans ?_ (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2718/1000)
    (by linarith [Real.exp_one_gt_d9] : (2718:ℝ)/1000 ≤ Real.exp 1) 287)
  rw [show (287:ℕ) = 200+87 by decide,pow_add]
  norm_num


theorem log_discr_boundC (hd : |discr K| ≤ 47^47 * 2^46) :
    Real.log |(discr K : ℝ)| ≤ 213 := by
  apply (Real.log_le_iff_le_exp (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))).mpr
  have h : |(discr K : ℝ)| ≤ 47^47 * 2^46 := by exact_mod_cast hd
  rw [show (213:ℝ) = (↑(213:ℕ):ℝ) * 1 by norm_num, Real.exp_nat_mul]
  apply h.trans
  refine le_trans ?_ (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2718/1000)
    (by linarith [Real.exp_one_gt_d9] : (2718:ℝ)/1000 ≤ Real.exp 1) 213)
  rw [show (213:ℕ) = 200+13 by decide,pow_add]
  norm_num


open OAI.NumberTheory.Transcendence.Arith

theorem least_bound (hk : Budget N B) (hdg : Module.finrank ℚ K = 47) (hb : Real.log |(discr K : ℝ)| ≤ B)
    {P : (Ideal (𝓞 K))⁰} (h : Certificate.Obstruction P) :
    Ideal.absNorm (P : Ideal (𝓞 K)) ≤ N := by
  apply generation_of_euler hk _ hb h
  intro χ hn hq
  have hc : ∀ ψ : CFT.Hecke K, (∀ v, ψ.Unramified v) → (∀ w, ψ.parityBit w = 0) →
      ψ⁻¹ = ψ → CompletionData ψ := by
    intro ψ hu hp hi
    obtain ⟨H,hd,hs,⟨C,_,hC⟩,he⟩ := completed_exists ψ hu hp hi
    exact ⟨H,hd,hs,⟨C,0,fun z _ => hC z⟩,he⟩
  obtain ⟨F,hf,he⟩ := compare_one hc 1 (by simp)
  obtain ⟨G,hg,he'⟩ := compare_one hc χ hq
  refine ⟨F,G,commonArch K,hf,hg,arch_est hdg,fun x hx => ?_⟩
  refine ⟨_,_,?_,?_,(summable_term hx).hasSum,(summable_twisted χ hx).hasSum⟩
  · simpa [sign] using he x hx
  · simpa only [ite_eq_right hn,add_zero] using he' x hx


theorem budgetC : Budget 140000 213 := by
  constructor
  · decide
  · norm_num
    apply (Real.lt_sqrt (by norm_num)).mpr
    norm_num

theorem budgetD : Budget 300000 287 := by
  constructor
  · decide
  · norm_num
    apply (Real.lt_sqrt (by norm_num)).mpr
    norm_num

end Fermat547.HalfPlane
end
namespace Fermat547.Cert
open Fermat547.Certificate NumberField Ideal
open scoped nonZeroDivisors
theorem generation_bound {E : Type} [Field E] [NumberField E] {b : 𝓞 E}
    (hd : Module.finrank ℚ E = 47) (hb : b^47 = 2)
    (P : (Ideal (𝓞 E))⁰) (h : Obstruction P) (_hc : Candidate 0 P)
    (_hn : absNorm (P : Ideal (𝓞 E)) ≤ 285095602218781289289344359527) :
    absNorm (P : Ideal (𝓞 E)) ≤ 140000 :=
  HalfPlane.least_bound HalfPlane.budgetC hd (HalfPlane.log_discr_boundC (discr_bound hd hb)) h

end Fermat547.Cert
namespace Fermat547.D47
open Fermat547.Certificate NumberField Ideal
open scoped nonZeroDivisors
theorem generation_bound
    (P : (Ideal (𝓞 K))⁰) (h : Obstruction P) (_hc : Candidate 26 P)
    (_hn : absNorm (P : Ideal (𝓞 K)) ≤ 3398604419455305210224918836680479898451243552) :
    absNorm (P : Ideal (𝓞 K)) ≤ 300000 :=
  HalfPlane.least_bound HalfPlane.budgetD field_degree (HalfPlane.log_discr_boundD discr_bound) h

end Fermat547.D47
