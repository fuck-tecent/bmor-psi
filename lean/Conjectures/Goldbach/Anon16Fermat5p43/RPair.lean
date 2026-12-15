import Conjectures.Goldbach.Anon16Fermat5p43.RChar
import Conjectures.Goldbach.Anon16Fermat5p43.RFE

noncomputable section
namespace Fermat543.Analytic
open NumberField OAI.NumberTheory.Transcendence.Arith CFT Fermat529.HalfPlane
open Complex Completed
open scoped Classical ComplexConjugate
variable {K : Type} [Field K] [NumberField K] (ψ : Hecke K)

set_option maxHeartbeats 600000 in
lemma good (hu : ∀ w, ψ.Unramified w) (hp : ∀ w, ψ.parityBit w = 0) :
    Right (fun z => (adjust ψ (H ψ) z + adjust ψ⁻¹ (H ψ⁻¹) z)/2) := by
  have hu' : ∀ w, ψ⁻¹.Unramified w := fun v => by rw [Hecke.unramified_inv]; exact hu v
  have hp' : ∀ w, ψ⁻¹.parityBit w = 0 := fun w => by rw [Hecke.parityBit_inv,hp]
  have hn := completed_ne ψ (entire ψ) (value ψ)
  have hn' := completed_ne ψ⁻¹ (entire ψ⁻¹) (value ψ⁻¹)
  let G := H ψ * H ψ⁻¹
  have hd : Differentiable ℂ G := (entire ψ).mul (entire ψ⁻¹)
  have he : ∀ z, ‖G (1-z)‖ = ‖G z‖ := by
    intro z
    simp only [G,Pi.mul_apply,norm_mul,H,reflect_pair ψ hu hp,reflect_pair ψ⁻¹ hu' hp',inv_inv,mul_comm]
  have hg : ∀ z : ℂ, 1/2 < z.re → G z ≠ 0 :=
    fun z hz => mul_ne_zero (hn z hz) (hn' z hz)
  have hb : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖G z‖ ≤ Real.exp (C * (1 + ‖z‖ ^ (3/2 : ℝ))) := by
    obtain ⟨C,_,hc⟩ := bound ψ hu hp
    obtain ⟨D,_,hd⟩ := bound ψ⁻¹ hu' hp'
    refine ⟨C+D,0,fun z _ => ?_⟩
    unfold G
    rw [Pi.mul_apply,norm_mul,add_mul,Real.exp_add]
    exact mul_le_mul (hc z) (hd z) (norm_nonneg _) (Real.exp_pos _).le
  intro z hz
  have h0 : z ≠ 0 := by rintro rfl; norm_num at hz
  have hpos := logDeriv_nonneg hd he hb hg hz
  rw [show G = H ψ * H ψ⁻¹ from rfl,logDeriv_mul _ (hn z hz) (hn' z hz)
    (entire ψ _) (entire ψ⁻¹ _),add_re] at hpos
  have hinv : 0 < (1/z).re := by
    rw [one_div,inv_re]
    exact div_pos (by linarith) (normSq_pos.mpr h0)
  have hdiff (a : Hecke K) (h : H a z ≠ 0) : DifferentiableAt ℂ (logDeriv (H a)) z :=
    ((entire a).deriv z).div (entire a z) h
  have h := hdiff ψ (hn z hz)
  have h' := hdiff ψ⁻¹ (hn' z hz)
  simp only [adjust,inv_eq_one]
  constructor
  · have hdif : DifferentiableAt ℂ (fun t : ℂ => if ψ = 1 then (0:ℂ) else 1/t) z := by
      split
      · exact differentiableAt_const _
      · exact (differentiableAt_const _).div differentiableAt_id h0
    exact (((h.add hdif).add_const _).add ((h'.add hdif).add_const _)).div_const _
  · split <;> simp only [div_ofNat_re,add_re,zero_re,one_re] <;> linarith

def weight (χ : ClassGroup (𝓞 K) →* ℂˣ) (i : Powers K) : ℝ := (twist χ i).re

set_option maxHeartbeats 600000 in
theorem compare {m : ℕ} (hm : 0 < m) (χ : ClassGroup (𝓞 K) →* ℂˣ)
    (hχ : χ ≠ 1) (hq : ∀ c, χ (c^m) = 1) :
    ∃ G : ℂ → ℂ, Right G ∧ ∀ x : ℝ, 11/10 ≤ x →
      ∃ v : ℝ, G x = ↑(commonArch K x - v) ∧
      HasSum (fun i : Powers K => weight χ i * term i x) v := by
  obtain ⟨ψ,hu,hp,ht,he⟩ := lift_character hm χ hq
  have hn : ψ ≠ 1 := mt ht.mp hχ
  have hu' : ∀ w, ψ⁻¹.Unramified w := fun v => by rw [Hecke.unramified_inv]; exact hu v
  have hp' : ∀ w, ψ⁻¹.parityBit w = 0 := fun w => by rw [Hecke.parityBit_inv,hp]
  have he' : ∀ v, (ψ⁻¹.euler v : ℂ) = χ⁻¹ (primeClass v) := by
    intro v
    rw [MonoidHom.inv_apply,Units.val_inv_eq_inv_val,←he,(hu v).euler_eq,(hu' v).euler_eq]
    simp [Hecke.component_apply]
  refine ⟨_,good ψ hu hp,fun x hx => ?_⟩
  have h := log_sum hm χ hq ψ he hx
  have h' := log_sum hm χ⁻¹ (fun g => by rw [MonoidHom.inv_apply,hq,inv_one]) ψ⁻¹ he' hx
  have hs := (h.add h').div_const (2:ℂ)
  have hw : HasSum (fun i : Powers K => ((weight χ i * term i x : ℝ) : ℂ))
      ((-logDeriv (ψ.L ∅) x + -logDeriv (ψ⁻¹.L ∅) x)/2) := by
    refine hs.congr_fun ?_
    intro i
    have ht' : twist χ⁻¹ i = conj (twist χ i) := by
      unfold twist
      rw [MonoidHom.inv_apply,Units.val_inv_eq_inv_val]
      symm
      apply mul_left_cancel₀ (Units.ne_zero _)
      rw [Complex.mul_conj',norm_value hm χ hq,mul_inv_cancel₀ (Units.ne_zero _)]
      norm_num
    simp only [ht',weight,Complex.ofReal_mul]
    rw [←add_mul,Complex.add_conj,Complex.ofReal_mul,Complex.ofReal_ofNat]
    ring
  have hv := (Complex.summable_ofReal.mp hw.summable).hasSum
  have hve := (Complex.hasSum_ofReal.mpr hv).unique hw
  refine ⟨_,?_,hv⟩
  have hx' : 1 < x := by linarith
  rw [adjust_value ψ hp (value ψ) hx',adjust_value ψ⁻¹ hp' (value ψ⁻¹) hx',
    if_neg hn, if_neg (mt inv_eq_one.mp hn),Complex.ofReal_sub]
  linear_combination hve

end Fermat543.Analytic
end
