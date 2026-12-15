import Conjectures.Goldbach.Anon16Fermat5p41.Part1Parity
import Conjectures.Goldbach.Anon16Fermat5p41.Part2Bound

noncomputable section
namespace Fermat541.HalfPlane
open Complex Filter Metric Fermat529.HalfPlane
open scoped Topology Classical Real
open NumberField Ideal IsDedekindDomain Fermat541.Certificate
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K]

def Improved (χ : ClassGroup (𝓞 K) →* ℂˣ) : Prop :=
  ∃ (F G : ℂ → ℂ) (a : ℝ → ℝ), Right F ∧ Right G ∧
    a (11/10) ≤ Real.log |(discr K : ℝ)| / 2 - 89/2 ∧
    ∀ x : ℝ, 11/10 ≤ x → ∃ u v : ℝ,
      F x = ↑(a x + 1 / (x-1) - u) ∧ G x = ↑(a x - v) ∧
      HasSum (fun i : Powers K => term i x) u ∧
      HasSum (fun i : Powers K => sign χ i * term i x) v

lemma term_bound41 {χ : ClassGroup (𝓞 K) →* ℂˣ}
    (hχ : ∀ I : (Ideal (𝓞 K))⁰, absNorm (I:Ideal (𝓞 K)) ≤ 166464 →
      χ (ClassGroup.mk0 I) = 1) (i : Powers K) {x : ℝ} (hx : 2 ≤ x) :
    Real.exp (Real.log 166464 * x) * ((1 - sign χ i) * term i x) ≤
    Real.exp (Real.log 166464 * 2) * ((1 - sign χ i) * term i 2) := by
  by_cases h : absNorm (powerIdeal i : Ideal (𝓞 K)) ≤ 166464
  · simp [sign,hχ _ h]
  have hl : Real.log 166464 ≤ logNorm i := by
    apply Real.log_le_log (by norm_num)
    exact_mod_cast le_of_not_ge h
  have hp : 0 ≤ 1 - sign χ i := by unfold sign; split <;> norm_num
  have hq : 1 ≤ i.1.asIdeal.absNorm :=
    absNorm_pos_of_nonZeroDivisors ⟨i.1.asIdeal, mem_nonZeroDivisors_of_ne_zero i.1.ne_bot⟩
  have hm : 0 ≤ Real.log (i.1.asIdeal.absNorm : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hq)
  have he (y : ℝ) : Real.exp (Real.log 166464 * y) * ((1 - sign χ i) * term i y) =
      ((1 - sign χ i) * Real.log (i.1.asIdeal.absNorm : ℝ)) *
        Real.exp ((Real.log 166464 - logNorm i) * y) := by
    unfold term
    rw [sub_mul (Real.log 166464), sub_eq_add_neg (Real.log 166464 * y), Real.exp_add]
    ring
  rw [he,he]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hp hm)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hx (sub_nonpos.mpr hl))

theorem detects41 {χ : ClassGroup (𝓞 K) →* ℂˣ} (hd : Improved χ)
    (hb : Real.log |(discr K : ℝ)| ≤ 245) :
    ∃ I : (Ideal (𝓞 K))⁰, absNorm (I:Ideal (𝓞 K)) ≤ 166464 ∧ χ (ClassGroup.mk0 I) ≠ 1 := by
  by_contra! hχ
  obtain ⟨F,G,a,hf,hg,ha,he⟩ := hd
  obtain ⟨u,v,hu,hv,hu',hv'⟩ := he (11/10) le_rfl
  rw [Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_ofNat] at hu hv
  apply Fermat541.HalfPlane.pole hf hg hu hv
  · linarith [initial_bound hu' hv']
  obtain ⟨u₂,v₂,hu₂,hv₂,hu₂',hv₂'⟩ := he 2 (by norm_num)
  refine ⟨Real.exp (Real.log 166464 * 2) *
    ‖F (↑(2:ℝ)) - G (↑(2:ℝ)) - 1 / ((↑(2:ℝ):ℂ)-1)‖, fun x hx => ?_⟩
  obtain ⟨uₓ,vₓ,huₓ,hvₓ,huₓ',hvₓ'⟩ := he x (by linarith)
  exact hasSum_le (fun i => term_bound41 hχ i hx)
    ((difference huₓ hvₓ huₓ' hvₓ').mul_left _) ((difference hu₂ hv₂ hu₂' hv₂').mul_left _)

theorem generation41
    (hd : ∀ χ : ClassGroup (𝓞 K) →* ℂˣ, χ ≠ 1 → (∀ x, χ (x^2) = 1) → Improved χ)
    (hb : Real.log |(discr K : ℝ)| ≤ 245)
    {P : (Ideal (𝓞 K))⁰} (h : Obstruction P) :
    absNorm (P : Ideal (𝓞 K)) ≤ 166464 := by
  obtain ⟨χ,hχ,hq⟩ := separate h.bad
  obtain ⟨I,hI,hne⟩ := detects41 (hd χ (by rintro rfl; exact hχ rfl) hq) hb
  by_contra! hn
  obtain ⟨x,hx⟩ := (isSquare_iff_exists_sq _).mp (h.least I (hI.trans_lt hn))
  exact hne (hx.symm ▸ hq x)

theorem log_discr_bound (hd : |discr K| ≤ 41^41 * 10^40) :
    Real.log |(discr K : ℝ)| ≤ 245 := by
  apply (Real.log_le_iff_le_exp (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))).mpr
  have h : |(discr K : ℝ)| ≤ 41^41 * 10^40 := by exact_mod_cast hd
  rw [show (245:ℝ) = (↑(245:ℕ):ℝ) * 1 by norm_num, Real.exp_nat_mul]
  apply h.trans
  refine le_trans ?_ (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2718/1000)
    (by linarith [Real.exp_one_gt_d9] : (2718:ℝ)/1000 ≤ Real.exp 1) 245)
  norm_num

open OAI.NumberTheory.Transcendence.Arith
variable (hc : ∀ ψ : CFT.Hecke K, (∀ v, ψ.Unramified v) → (∀ w, ψ.parityBit w = 0) →
    ψ⁻¹ = ψ → CompletionData ψ)
include hc

theorem compare41 (hd : Module.finrank ℚ K = 41) (χ : ClassGroup (𝓞 K) →* ℂˣ) (hn : χ ≠ 1)
    (hq : ∀ x, χ (x^2) = 1) : Improved χ := by
  obtain ⟨F,hf,he⟩ := compare_one hc 1 (by simp)
  obtain ⟨G,hg,he'⟩ := compare_one hc χ hq
  refine ⟨F,G,commonArch K,hf,hg,commonSaving hd,fun x hx => ?_⟩
  refine ⟨_,_,?_,?_,(summable_term hx).hasSum,(summable_twisted χ hx).hasSum⟩
  · simpa [sign] using he x hx
  · simpa only [ite_eq_right hn,add_zero] using he' x hx

omit hc in
theorem least_bound (hd : Module.finrank ℚ K = 41) (hb : |discr K| ≤ 41^41 * 10^40)
    {P : (Ideal (𝓞 K))⁰} (h : Certificate.Obstruction P) :
    Ideal.absNorm (P : Ideal (𝓞 K)) ≤ 166464 := by
  apply generation41 _ (Fermat541.HalfPlane.log_discr_bound hb) h
  refine compare41 ?_ hd
  intro ψ hu hp hi
  obtain ⟨H,hd,hs,⟨C,_,hC⟩,he⟩ := completed_exists ψ hu hp hi
  exact ⟨H,hd,hs,⟨C,0,fun z _ => hC z⟩,he⟩

end Fermat541.HalfPlane
end
