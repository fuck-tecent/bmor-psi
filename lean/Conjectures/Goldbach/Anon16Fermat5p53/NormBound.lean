import Conjectures.Goldbach.Anon16Fermat5p53.CurveField
import Conjectures.Goldbach.Anon16Fermat5p29.Part2Detect
import Conjectures.Goldbach.Anon16Fermat5p29.Part2Characters

/- Adapted from quietsmile, Anon16Fermat5p43 (77218fb19). -/
noncomputable section
namespace Fermat553.Bounds
open NumberField InfinitePlace Complex Fermat529.HalfPlane
open scoped Real Classical
variable {K : Type} [Field K] [NumberField K]

theorem psi_shift {x : ℝ} (hx : 0 < x) :
    deriv (Real.log ∘ Real.Gamma) x + x⁻¹ ≤ Real.log (x+1) := by
  have h : deriv (Real.log ∘ Real.Gamma) x + x⁻¹ =
      deriv (Real.log ∘ Real.Gamma) (x+1) := by
    apply Complex.ofReal_injective
    rw [ofReal_add, ofReal_inv, ← gamma_real hx, ← gamma_real (by linarith : 0 < x+1),
      ofReal_add,ofReal_one]
    exact (Complex.digamma_apply_add_one x (fun n h => by
      have := congrArg re h
      simp at this
      linarith [(Nat.cast_nonneg (α:=ℝ) n)])).symm
  rw [h]
  exact psi_le (by linarith)

lemma log_est {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log a - Real.log b ≤ 2.719 * a / b - 2 := by
  have he := Real.log_le_sub_one_of_pos (by positivity : 0 < Real.exp 1 * a / b)
  rw [Real.log_div (by positivity) hb.ne',Real.log_mul (by positivity) ha.ne',Real.log_exp] at he
  have h := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 2.719) ha.le) hb.le
  linarith

lemma arch53 (hd : Module.finrank ℚ K = 53) :
    commonArch K (11/10) ≤ Real.log |(discr K:ℝ)| / 2 - 51.9 := by
  have ht (w : InfinitePlace K) : archTerm w (11/10) ≤ -(w.mult : ℝ) := by
    unfold archTerm
    split
    · next h =>
      rw [h.mult_eq_one, Nat.cast_one]
      have hc : 2.719 * ((11/10/2:ℝ)+1) / π ≤ 1.4 :=
        (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_d20])
      linarith [psi_shift (by norm_num : (0:ℝ) < 11/10/2),
        log_est (by norm_num : 0 < (11/10/2:ℝ)+1) Real.pi_pos]
    · next h =>
      rw [(not_isReal_iff_isComplex.mp h).mult_eq_two,Nat.cast_ofNat]
      have hc : 2.719 * ((11/10:ℝ)+1) / (2*π) ≤ 10/11 :=
        (div_le_iff₀ (by positivity : 0 < 2*π)).mpr (by linarith [Real.pi_gt_d20])
      linarith [psi_shift (by norm_num : (0:ℝ) < 11/10),
        log_est (by norm_num : 0 < (11/10:ℝ)+1) (by positivity : 0 < 2*π)]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun v _ => ht v)
  rw [Finset.sum_neg_distrib,← Nat.cast_sum, sum_mult_eq,hd] at hs
  unfold commonArch
  linarith

end Fermat553.Bounds
end
/- Refinement of Anon16Fermat5p29 Parts 2HalfPlane and 2Characters.
   Use the whole half-plane in the Schwarz estimate. -/
noncomputable section
namespace Fermat553.Bounds
open Fermat529.HalfPlane Complex Metric

def disk (z : ℂ) := 1/2 + (3/5)*((1+z)/(1-z))

lemma disk_pos {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) : 1/2 < (disk z).re := by
  rw [mem_ball_zero_iff] at hz
  have hn : 1-z ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at hz)
  have hs : z.re*z.re + z.im*z.im < 1 := by
    rw [← normSq_apply, ← Complex.sq_norm]
    nlinarith [norm_nonneg z]
  have hp : 0 < ((1+z)/(1-z)).re := by
    rw [Complex.div_re, ← add_div]
    apply div_pos _ (Complex.normSq_pos.mpr hn)
    simp only [add_re,sub_re,one_re,add_im,sub_im,one_im]
    nlinarith
  unfold disk
  rw [show (1/2:ℂ) = ((1/2 : ℝ):ℂ) by norm_num,
    show (3/5:ℂ) = ((3/5 : ℝ):ℂ) by norm_num, add_re,ofReal_re,re_ofReal_mul]
  linarith

set_option maxHeartbeats 600000 in
lemma harnack6 {F : ℂ → ℂ} (h : Right F) {t : ℝ} (ht : F (11 / 10) = t) :
    ‖F 1‖ ≤ 6 / 5 * t := by
  have hp : 0 < t := by
    have h' := (h (11 / 10) (by norm_num)).2
    rwa [ht, ofReal_re] at h'
  let g := fun z => (F (disk z) - t) / (F (disk z) + t)
  have hd : DifferentiableOn ℂ g (ball 0 1) := by
    intro z hz
    obtain ⟨hd,hp'⟩ := h _ (disk_pos hz)
    have hn : F (disk z) + t ≠ 0 := by
      intro he
      have := congrArg re he
      simp only [add_re, ofReal_re, zero_re] at this
      linarith
    have he : 1-z ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at hz)
    have ha : DifferentiableAt ℂ disk z := by unfold disk; fun_prop (disch := assumption)
    have hb := hd.comp z ha
    exact ((hb.sub_const _).div (hb.add_const _) hn).differentiableWithinAt
  have hg : g 0 = 0 := by simp [g,show disk 0 = 11/10 by unfold disk; norm_num,ht]
  have hm : Set.MapsTo g (ball 0 1) (closedBall (g 0) 1) := by
    intro z hz
    rw [hg,mem_closedBall_zero_iff]
    dsimp [g]
    rw [norm_div]
    exact div_le_one_of_le₀ (cayley (h _ (disk_pos hz)).2 hp) (norm_nonneg _)
  have hb := dist_le_div_mul_dist_of_mapsTo_ball hd hm
    (show (-1/11 : ℂ) ∈ ball 0 1 by rw [mem_ball_zero_iff]; norm_num)
  rw [hg,dist_zero_right,dist_zero_right] at hb
  have hn : F 1 + t ≠ 0 := by
    intro h0
    have := congrArg re h0
    simp only [add_re, ofReal_re, zero_re] at this
    linarith [(h 1 (by norm_num)).2]
  unfold g at hb
  rw [show disk (-1/11) = 1 by unfold disk; norm_num, norm_div,
    div_le_iff₀ (norm_pos_iff.mpr hn)] at hb
  norm_num at hb
  have ha := norm_sub_norm_le (F 1) (t:ℂ)
  have hc := norm_add_le (F 1) (t:ℂ)
  rw [Complex.norm_of_nonneg hp.le] at ha hc
  linarith

set_option maxHeartbeats 800000 in
theorem poleN {n : ℕ} (hn : 0 < n) {F G : ℂ → ℂ} (hf : Right F) (hg : Right G)
    {u v : ℝ} (hu : F (11/10) = u) (hv : G (11/10) = v) (hs : 132 / 16900 * (130 + 3/5*(u+v))^2 < Real.sqrt n)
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
  have hv' : ‖kernel F G 1‖ = 1 / (‖F 1 + 130‖ * ‖G 1 + 130‖) := by
    simp [kernel]
  have hp := mul_le_mul (shift (hf 1 (by norm_num)).2)
    (shift (hg 1 (by norm_num)).2) (by norm_num) (norm_nonneg _)
  rw [hv',←mul_div_assoc,mul_one,div_le_iff₀ (by linarith)] at hh

  have hsum : ‖F 1 + 130‖ + ‖G 1 + 130‖ ≤ 2 * (130 + 3/5*(u+v)) := by
    have ha := norm_add_le (F 1) 130
    have hb := norm_add_le (G 1) 130
    norm_num at ha hb
    linarith [harnack6 hf hu, harnack6 hg hv]
  have hprod : ‖F 1 + 130‖ * ‖G 1 + 130‖ ≤ (130 + 3/5*(u+v))^2 := by
    nlinarith [sq_nonneg (‖F 1 + 130‖ - ‖G 1 + 130‖),
      pow_le_pow_left₀ (by positivity) hsum 2]
  linarith

open NumberField Ideal IsDedekindDomain
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K]
lemma term_boundN {n : ℕ} (hn : 0 < n) {χ : ClassGroup (𝓞 K) →* ℂˣ}
    (hχ : ∀ I : (Ideal (𝓞 K))⁰, absNorm (I:Ideal (𝓞 K)) ≤ n →
      χ (ClassGroup.mk0 I) = 1) (i : Powers K) {x : ℝ} (hx : 2 ≤ x) :
    Real.exp (Real.log (n:ℝ) * x) * ((1 - sign χ i) * term i x) ≤
    Real.exp (Real.log (n:ℝ) * 2) * ((1 - sign χ i) * term i 2) := by
  by_cases h : absNorm (powerIdeal i : Ideal (𝓞 K)) ≤ n
  · simp [sign,hχ _ h]
  have hl : Real.log (n:ℝ) ≤ logNorm i := by
    apply Real.log_le_log (by exact_mod_cast hn)
    exact_mod_cast le_of_not_ge h
  have hp : 0 ≤ 1 - sign χ i := by unfold sign; split <;> norm_num
  have hq : 1 ≤ i.1.asIdeal.absNorm :=
    absNorm_pos_of_nonZeroDivisors ⟨i.1.asIdeal, mem_nonZeroDivisors_of_ne_zero i.1.ne_bot⟩
  have hm : 0 ≤ Real.log (i.1.asIdeal.absNorm : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hq)
  have he (y : ℝ) : Real.exp (Real.log (n:ℝ) * y) * ((1 - sign χ i) * term i y) =
      ((1 - sign χ i) * Real.log (i.1.asIdeal.absNorm : ℝ)) *
        Real.exp ((Real.log (n:ℝ) - logNorm i) * y) := by
    unfold term
    rw [sub_mul (Real.log (n:ℝ)), sub_eq_add_neg (Real.log (n:ℝ) * y), Real.exp_add]
    ring
  rw [he,he]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hp hm)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hx (sub_nonpos.mpr hl))


end Fermat553.Bounds
end
/- Based on Parts 2Detect and 2Characters of Anon16Fermat5p29. -/
noncomputable section
namespace Fermat553.Bounds
open NumberField Ideal IsDedekindDomain Fermat529.Certificate
open Fermat529.HalfPlane Complex
open OAI.NumberTheory.Transcendence.Arith
open scoped Real Topology Classical nonZeroDivisors

variable {K : Type} [Field K] [NumberField K]

set_option maxHeartbeats 1000000 in
theorem detects53 {n : ℕ} (hn : 0 < n) (d : ℝ) (hd : Module.finrank ℚ K = 53)
    (hb : Real.log |(discr K : ℝ)| ≤ d)
    (hs : 132 / 16900 * (130 + 3/5*(d-93))^2 < Real.sqrt n)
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
      (by norm_num : (0:ℝ) ≤ 132/16900)) hs
    · have hp := (hf (11/10) (by norm_num)).2
      have hp' := (hg (11/10) (by norm_num)).2
      rw [hu,ofReal_re] at hp
      rw [hv,ofReal_re] at hp'
      linarith
    · linarith [arch53 hd,initial_bound hu' hv']
  obtain ⟨u₂,v₂,hu₂,hv₂,hu₂',hv₂'⟩ := hh 2 (by norm_num)
  refine ⟨Real.exp (Real.log n * 2) *
    ‖F (↑(2:ℝ)) - G (↑(2:ℝ)) - 1 / ((↑(2:ℝ):ℂ)-1)‖, fun x hx => ?_⟩
  obtain ⟨uₓ,vₓ,huₓ,hvₓ,huₓ',hvₓ'⟩ := hh x (by linarith)
  exact hasSum_le (fun i => term_boundN hn hχ i hx)
    ((difference huₓ hvₓ huₓ' hvₓ').mul_left _) ((difference hu₂ hv₂ hu₂' hv₂').mul_left _)

theorem least53 {n : ℕ} (hn : 0 < n) (d : ℝ) (hd : Module.finrank ℚ K = 53)
    (hb : Real.log |(discr K : ℝ)| ≤ d)
    (hs : 132 / 16900 * (130 + 3/5*(d-93))^2 < Real.sqrt n)
    {P : (Ideal (𝓞 K))⁰} (h : Obstruction P) :
    absNorm (P : Ideal (𝓞 K)) ≤ n := by
  obtain ⟨χ,hχ,hq⟩ := separate h.bad
  obtain ⟨I,hI,hne⟩ := detects53 hn d hd hb hs χ (by rintro rfl; exact hχ rfl) hq
  by_contra! hp
  obtain ⟨x,hx⟩ := (isSquare_iff_exists_sq _).mp (h.least I (hI.trans_lt hp))
  exact hne (hx.symm ▸ hq x)

theorem noTwo {n : ℕ}
    (hl : ∀ P : (Ideal (𝓞 K))⁰, Obstruction P → absNorm (P : Ideal (𝓞 K)) ≤ n)
    (hr : ∀ P : (Ideal (𝓞 K))⁰, Prime (P:Ideal (𝓞 K)) →
      absNorm (P : Ideal (𝓞 K)) ≤ n → Relation P)
    (c : ClassGroup (𝓞 K)) (hc : c^2 = 1) : c = 1 := by
  by_contra hn
  obtain ⟨P,h,_⟩ := obstruction_exists (K := K) (n := ⌊(4 / π) ^ InfinitePlace.nrComplexPlaces K *
      (((Module.finrank ℚ K).factorial : ℝ) / (Module.finrank ℚ K) ^ (Module.finrank ℚ K) *
        Real.sqrt |(discr K:ℝ)|)⌋₊)
    (by
      intro g
      obtain ⟨I,rfl,hI⟩ := NumberField.exists_ideal_in_class_of_norm_le g
      exact ⟨I,rfl,Nat.le_floor hI⟩) hc hn
  exact h.excludes (hr P h.prime (hl P h))

end Fermat553.Bounds
end
noncomputable section
open NumberField Ideal IsDedekindDomain Fermat529.Certificate Fermat553.Bounds
open scoped Real nonZeroDivisors

namespace Fermat553.C53

theorem log_bound : Real.log |(discr K : ℝ)| ≤ 247 := by
  apply (Real.log_le_iff_le_exp (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))).mpr
  have h : |(discr K : ℝ)| ≤ 53^53 * 2^52 := by exact_mod_cast discr_bound
  rw [show (247:ℝ) = (↑(247:ℕ):ℝ) * 1 by norm_num, Real.exp_nat_mul]
  apply h.trans
  refine le_trans ?_ (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2718/1000)
    (by linarith [Real.exp_one_gt_d9] : (2718:ℝ)/1000 ≤ Real.exp 1) 247)
  norm_num

theorem least_bound (P : (Ideal (𝓞 K))⁰) (h : Obstruction P) :
    absNorm (P : Ideal (𝓞 K)) ≤ 152100 := by
  refine least53 (by decide) 247 field_degree log_bound ?_ h
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

theorem no_two_of_relations
    (hr : ∀ P : (Ideal (𝓞 K))⁰, Prime (P:Ideal (𝓞 K)) →
      absNorm (P : Ideal (𝓞 K)) ≤ 152100 → Relation P) :
    ∀ c : ClassGroup (𝓞 K), c^2 = 1 → c = 1 :=
  noTwo least_bound hr

end Fermat553.C53

end
