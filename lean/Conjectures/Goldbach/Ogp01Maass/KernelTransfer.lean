import Conjectures.Goldbach.Ogp01Maass.UniformQuadrature
import Conjectures.Goldbach.Ogp01Maass.PacketIntegral
import Conjectures.Goldbach.Ogp01Maass.GridAssembly

noncomputable section
namespace MaassReduction.Harcos
open Finset Filter MaassMode

def sampleZ (r L : ℕ) (z : ℕ → ℂ) (v : ℕ × ℕ) : ℂ := (z v.1 + mesh L v.2) / r
def sampleC (T L : ℕ) (c : ℕ → ℕ → ℂ) (v : ℕ × ℕ) : ℂ :=
  ((1/(L:ℝ):ℝ):ℂ) * kernel T (c v.1) (mesh L v.2)

def KernelBudget (f : ℂ → ℂ) (r R T : ℕ) (J K : ℝ) (W : ℝ → ℝ) : Prop :=
  ∃ (s : Finset ℕ) (z : ℕ → ℂ) (c : ℕ → ℕ → ℂ), (∀ i ∈ s, 0 < (z i).im) ∧
    (∀ n ∈ Icc 1 T, ∑ i ∈ s, c i n * mode (horizontal f (n*z i)) 1 =
      (W (r*n) : ℂ) * Real.sqrt n) ∧
    ∀ᶠ L : ℕ in atTop,
      1 + (∑ v ∈ s ×ˢ range L, ‖sampleC T L c v‖ * J) ≤ (R:ℝ)^216 ∧
      ∀ q : ℕ, 0 < q → q ≤ R^257 →
        (∑ v ∈ s ×ˢ range L, ‖sampleC T L c v‖ * (K * cost q r (sampleZ r L z v))) ≤ (R:ℝ)^259

variable {N : ℕ} {χ : DirichletCharacter ℂ N} {f : ℂ → ℂ} {a : ℕ → ℂ}
  {r R T : ℕ} {J K : ℝ} {W : ℝ → ℝ}

def integrand (f : ℂ → ℂ) (r T : ℕ) (z : ℂ) (c : ℕ → ℂ) (x t : ℝ) : ℂ :=
  kernel T c t * f ((r:ℂ)*x + z + t)

lemma integrand_cont (H : Form χ f a) {z : ℂ} (hz : 0 < z.im) (c : ℕ → ℂ) :
    Continuous (Function.uncurry (integrand f r T z c)) := by
  unfold Function.uncurry integrand kernel
  apply Continuous.mul
  · exact continuous_finsetSum _ fun n _ =>
      continuous_const.mul (e_cont.comp (continuous_const.mul continuous_snd))
  · apply H.smooth.continuousOn.comp_continuous
    · fun_prop
    · intro x
      simpa using hz

lemma integrand_per (H : Form χ f a) {z : ℂ} (hz : 0 < z.im) (c : ℕ → ℂ) (t : ℝ) :
    Function.Periodic (fun x => integrand f r T z c x t) 1 := by
  intro x
  have h := (H.modular 1 r 0 1 (by ring)).1 (dvd_zero _) ((r:ℂ)*x+z+t) (by simpa using hz)
  simp only [Int.cast_one,Int.cast_natCast,Int.cast_zero,one_mul,zero_mul,zero_add,div_one,map_one] at h
  simp only [integrand]
  rw [Complex.ofReal_add,Complex.ofReal_one,show (r:ℂ)*(x+1)+z+t = r*x+z+t+r by ring,h]

theorem model_of_kernel (H : Form χ f a) (hn : Normalized f a) (hr : 0 < r)
    (hb : KernelBudget f r R T J K W) : Model f r R J K (packet a T r W) := by
  obtain ⟨s,z,c,hz,hc,hbudget⟩ := hb
  let F (x t : ℝ) := ∑ i ∈ s, integrand f r T (z i) (c i) x t
  have hcont : Continuous (Function.uncurry F) :=
    continuous_finsetSum s (fun i hi => integrand_cont H (hz i hi) (c i))
  have hper (t : ℝ) : Function.Periodic (fun x => F x t) 1 := by
    intro x
    exact sum_congr rfl (fun i hi => integrand_per H (hz i hi) (c i) t x)
  obtain ⟨L,⟨hw,hw'⟩,hL⟩ := (hbudget.and (uniform_quadrature F hcont hper)).exists
  let E := Nat.pairEquiv
  let S := s ×ˢ range L
  refine ⟨S.map E.toEmbedding, sampleZ r L z ∘ E.symm, sampleC T L c ∘ E.symm, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hi
    have h := hz v.1 (mem_product.mp hv).1
    simp only [Function.comp_apply,Equiv.toEmbedding_apply,Equiv.symm_apply_apply,sampleZ]
    rw [← Complex.ofReal_natCast,Complex.div_ofReal_im,Complex.add_im,Complex.ofReal_im,add_zero]
    exact div_pos h (by positivity)
  · intro x
    have he : packet a T r W (-x) = ∫ t in (-(1/2:ℝ))..(1/2:ℝ), F x t := by
      rw [kernel_identity H hn T r W s z c hz hc]
      unfold F
      rw [intervalIntegral.integral_finsetSum]
      · rfl
      intro i hi
      exact ((integrand_cont (r := r) (T := T) H (hz i hi) (c i)).comp
        (continuous_const.prodMk continuous_id')).intervalIntegrable _ _
    rw [he,sum_map]
    simp only [Function.comp_apply,Equiv.toEmbedding_apply,Equiv.symm_apply_apply]
    have h := hL x
    unfold F at h
    simp_rw [mul_sum] at h
    rw [sum_comm] at h
    refine le_trans (le_of_eq (congrArg norm (congrArg (fun v : ℂ => (∫ t in (-(1/2:ℝ))..(1/2:ℝ), F x t) - v) ?_))) h
    rw [sum_product]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [sampleC,sampleZ,integrand,mul_add,mul_div_cancel₀ _
      (show (r:ℂ) ≠ 0 by exact_mod_cast hr.ne'),← add_assoc,mul_assoc]
  · simpa only [sum_map,Function.comp_apply,Equiv.toEmbedding_apply,Equiv.symm_apply_apply] using hw
  · intro q hq hq'
    simpa only [sum_map,Function.comp_apply,Equiv.toEmbedding_apply,Equiv.symm_apply_apply] using hw' q hq hq'

def KernelInput : Prop :=
  ∀ {N : ℕ} {χ : DirichletCharacter ℂ N} {f : ℂ → ℂ} {a : ℕ → ℂ},
    Form χ f a → Normalized f a → MaassMode.LinearSecond a →
    ∀ D : ℕ → ℝ, ∀ J K : ℝ, 0 < J → 0 < K → ∃ k L : ℕ, ∀ R : ℕ, L ≤ R →
    ∀ U M : ℝ, (R:ℝ)^430 ≤ U → U ≤ 2*(R:ℝ)^430 → 1 ≤ M → M^k ≤ U →
    ∀ T r : ℕ, Dilation N M U T r → ∀ W : ℝ → ℝ, Test D M U W →
    (∀ n : ℕ, T < n → W (r*n) = 0) →
    N*r ≤ R^254 ∧ KernelBudget f r R T J K W

theorem packet_of_kernel (h : KernelInput) : PacketInput := by
  intro N χ f a H hn h2 D J K hJ hK
  obtain ⟨k,L,hb⟩ := h H hn h2 D J K hJ hK
  refine ⟨k,L,?_⟩
  intro R hR U M hu hv hm hk T r hr W hw hw'
  obtain ⟨hsize,hb'⟩ := hb R hR U M hu hv hm hk T r hr W hw hw'
  exact ⟨hsize,model_of_kernel H hn hr.1.pos hb'⟩

end MaassReduction.Harcos
end
