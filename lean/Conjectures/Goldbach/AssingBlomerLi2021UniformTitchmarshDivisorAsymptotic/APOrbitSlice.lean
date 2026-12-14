import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APOrbitWindow

/-! Symmetry of the doubly scaled amplitude and derivative bounds before transforming the second variable. -/

noncomputable section
open Dwork.Tau.Mean.Geom Finset
open scoped Classical

namespace TDAP.Complete


open Goldbach.Dyadic2k.HighModulus
open scoped SchwartzMap FourierTransform
open scoped ContDiff Topology

variable {S r a b v x P : ℝ}

def slice (S r a b v x : ℝ) : ℂ :=
  (cutC S r v * invp v) * (cutC S r x * invp x) *
    majorHat (a*invp v*invp x) * expo (b*invp v*invp x)

theorem slice_comm (S r a b v x : ℝ) : slice S r a b v x = slice S r a b x v := by
  unfold slice
  rw [mul_right_comm a, mul_right_comm b, mul_comm (cutC S r v * _)]

theorem slice_eq (hS : 0 < S) (hr : r ≤ 2) (a b v x : ℝ) :
    slice S r a b v x =
    cutC S r v * cutC S r x / ((x*v : ℝ):ℂ) *
      majorHat (a/(x*v)) * expo (b/(x*v)) := by
  by_cases hv : cutC S r v = 0
  · simp [slice,hv]
  by_cases hx : cutC S r x = 0
  · simp [slice,hx]
  rw [slice,invp_eq (cut_support hS hr hv),invp_eq (cut_support hS hr hx),
    div_eq_mul_inv a,div_eq_mul_inv b,mul_inv_rev,← mul_assoc a,← mul_assoc b]
  push_cast
  ring

theorem slice_support (hS : 0 < S) (hr : r ≤ 2) (a b v : ℝ) :
    Function.support (slice S r a b v) ⊆ Set.Icc (1/2:ℝ) 3 :=
  fun _ hx => cut_support hS hr (fun h => hx (by simp [slice,h]))

theorem slice_sup (hS : 0 < S) (hr : r ≤ 2) (a b v : ℝ) :
    Supported (slice S r a b v) := by
  intro x hx
  have h := slice_support hS hr a b v hx
  constructor <;> linarith [h.1,h.2]

theorem slice_smooth (S r a b v : ℝ) : ContDiff ℝ ∞ (slice S r a b v) := by
  have ht : ContDiff ℝ ∞ (cutC S r) := by
    exact Complex.ofRealCLM.contDiff.comp (show ContDiff ℝ ∞ (cut S r) by unfold cut; fun_prop)
  have hi := invp_smooth
  have hh : ContDiff ℝ ∞ majorHat := (𝓕 majorant).smooth ⊤
  obtain ⟨_,hf⟩ := reg_exp 0
  exact ((contDiff_const.mul (ht.mul (Complex.ofRealCLM.contDiff.comp hi))).mul
    (hh.comp (contDiff_const.mul hi))).mul (hf.smooth.comp (contDiff_const.mul hi))

def sliceSch (hS : 0 < S) (hr : r ≤ 2) (a b v : ℝ) : 𝓢(ℝ,ℂ) :=
  (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (slice_support hS hr a b v)).toSchwartzMap (slice_smooth S r a b v)

theorem reg_pull (n : ℕ) {F : ℝ → ℂ} {D : ℝ} (hF : Reg n D 1 F) :
    ∃ C : ℝ, ∀ {P d : ℝ}, 1 ≤ P → |d| ≤ P → Reg n C P (fun x => F (d*invp x)) := by
  obtain ⟨E,hE⟩ := invp_reg n
  refine ⟨(n.factorial:ℝ)*D*E^n,fun {P d} hP hd => ?_⟩
  simpa only [Function.comp_def,add_zero] using (hF.affine d 0 hd hP).comp hE

theorem invp_abs (hv : v ∈ Set.Icc (1/2:ℝ) 3) : |invp v| ≤ 2 := by
  have hp : 0 < v := by linarith [hv.1]
  rw [invp_eq hv,abs_of_pos (inv_pos.mpr hp),inv_le_comm₀ hp (by norm_num : (0:ℝ)<2)]
  linarith [hv.1]

theorem slice_reg (n : ℕ) :
    ∃ C : ℝ, ∀ {S r a b v P : ℝ}, 1 ≤ S → S ≤ P → |a| * 2 ≤ P → |b| * 2 ≤ P →
      v ∈ Set.Icc (1/2:ℝ) 3 → Reg n C P (slice S r a b v) := by
  obtain ⟨D,hD⟩ := cut_reg n
  obtain ⟨E,hE⟩ := invp_c_reg n
  obtain ⟨I,hI⟩ := reg_schwartz (𝓕 majorant) n
  obtain ⟨J,hJ⟩ := reg_exp n
  obtain ⟨A,hA⟩ := reg_pull n (F:=majorHat) hI
  obtain ⟨B,hB⟩ := reg_pull n hJ
  refine ⟨2^n*(2^n*(2^n*2*(2^n*D*E))*A)*B,?_⟩
  intro S r a b v P hs hsp ha hb hv
  have hp := hs.trans hsp
  have hc : ‖cutC S r v * (invp v : ℂ)‖ ≤ 2 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (abs_nonneg _) (cut_norm _ _ _)).trans (invp_abs hv)
  have hw := ((hD hs r).le le_rfl hsp).mul (hE.le le_rfl hp)
  have h₀ := (Reg.const (n:=n) _ hc (by norm_num) hp).mul hw
  have aux (t : ℝ) (ht : |t| * 2 ≤ P) : |t*invp v| ≤ P := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (invp_abs hv) (abs_nonneg _)).trans ht
  exact (h₀.mul (hA hp (aux a ha))).mul (hB hp (aux b hb))

end TDAP.Complete
end
