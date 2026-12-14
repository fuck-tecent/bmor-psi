import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APOrbitCut

/-! Smooth cutoffs from inside each closed interval of moduli. The discrepancy is confined to two strips. -/

noncomputable section
open Dwork.Tau.Mean.Geom Finset
open scoped Classical

namespace TDAP.Complete


open Goldbach.Dyadic2k.HighModulus
open scoped SchwartzMap FourierTransform
open scoped ContDiff Topology

open Real

private def step (x : ℝ) : ℂ := smoothTransition x

private theorem reg_step (n : ℕ) : ∃ C : ℝ, Reg n C 1 step := by
  have hc : ContDiff ℝ ∞ step := Complex.ofRealCLM.contDiff.comp smoothTransition.contDiff
  have h : ∀ i : Fin (n+1), ∃ c : ℝ, ∀ x : ℝ, ‖iteratedDeriv i.val step x‖ ≤ c := by
    intro i
    have hi := hc.continuous_iteratedDeriv i.val (show (i.val:WithTop ℕ∞) ≤ ∞ by simp)
    obtain ⟨D,hD⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn
      hi.continuousOn
    refine ⟨max 1 D,fun x => ?_⟩
    rcases lt_or_ge x 0 with hx|hx
    · have he : step =ᶠ[𝓝 x] (fun _ => 0) := by
        filter_upwards [gt_mem_nhds hx] with y hy
        simp [step,smoothTransition.zero_of_nonpos hy.le]
      rw [he.iteratedDeriv_eq,iteratedDeriv_const,ite_self,norm_zero]
      exact zero_le_one.trans (le_max_left _ _)
    rcases le_or_gt x 1 with hy|hy
    · exact (hD x ⟨hx,hy⟩).trans (le_max_right _ _)
    · have he : step =ᶠ[𝓝 x] (fun _ => 1) := by
        filter_upwards [lt_mem_nhds hy] with y h
        simp [step,smoothTransition.one_of_one_le h.le]
      rw [he.iteratedDeriv_eq,iteratedDeriv_const]
      split
      · rw [norm_one]
        exact le_max_left _ _
      · rw [norm_zero]
        exact zero_le_one.trans (le_max_left _ _)
  choose c hc' using h
  obtain ⟨D,hD⟩ := (Set.finite_range c).bddAbove
  refine ⟨max 1 D,hc,le_max_left _ _,le_rfl,?_⟩
  intro x j hj
  rw [one_pow,mul_one]
  exact (hc' ⟨j,Nat.lt_succ_iff.mpr hj⟩ x).trans
    ((hD (Set.mem_range_self _)).trans (le_max_right _ _))

def cut (S r x : ℝ) : ℝ :=
  smoothTransition (S*(x-1)) * smoothTransition (S*(r-x))

def cutC (S r x : ℝ) : ℂ := cut S r x

variable {S r x : ℝ}

theorem cut_bound (S r x : ℝ) : cut S r x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
    (mul_le_of_le_one_left (smoothTransition.nonneg _) (smoothTransition.le_one _)).trans
      (smoothTransition.le_one _)⟩

theorem cut_one (hS : 0 < S) (h1 : 1+1/S ≤ x) (h2 : x ≤ r-1/S) : cut S r x = 1 := by
  have ha : 1 ≤ S*(x-1) := (div_le_iff₀' hS).mp (by linarith)
  have hb : 1 ≤ S*(r-x) := (div_le_iff₀' hS).mp (by linarith)
  rw [cut, smoothTransition.one_of_one_le ha, smoothTransition.one_of_one_le hb, one_mul]

theorem cut_mem (hS : 0 < S) (hx : cut S r x ≠ 0) : 1 < x ∧ x < r := by
  constructor
  · contrapose! hx
    rw [cut,smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hS.le
      (sub_nonpos.mpr hx)),zero_mul]
  · contrapose! hx
    rw [cut,smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hS.le
      (sub_nonpos.mpr hx)),mul_zero]

theorem cut_support (hS : 0 < S) (hr : r ≤ 2) :
    Function.support (cutC S r) ⊆ Set.Icc (1/2:ℝ) 3 := by
  intro x hx
  obtain ⟨h₁,h₂⟩ := cut_mem (x:=x) (r:=r) hS (fun h => hx (by simp [cutC,h]))
  constructor <;> linarith

theorem cut_norm (S r x : ℝ) : ‖cutC S r x‖ ≤ 1 := by
  rw [cutC,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (cut_bound _ _ _).1]
  exact (cut_bound _ _ _).2

theorem cut_reg (n : ℕ) :
    ∃ D : ℝ, ∀ {S : ℝ}, 1 ≤ S → ∀ r, Reg n D S (cutC S r) := by
  obtain ⟨C,hC⟩ := reg_step n
  refine ⟨2^n*C*C,fun {S} hS r => ?_⟩
  have he : cutC S r = fun x => step (S*x+(-S)) * step (-S*x+(S*r)) := by
    funext x
    rw [cutC,cut,Complex.ofReal_mul,mul_sub,mul_one,mul_sub,sub_eq_add_neg,
      show S*r-S*x = -S*x + S*r by ring]
    rfl
  rw [he]
  have hs : |S| ≤ S := (abs_of_nonneg (zero_le_one.trans hS)).le
  exact (hC.affine S (-S) hs hS).mul (hC.affine (-S) (S*r) (by rwa [abs_neg]) hS)

end TDAP.Complete
end
