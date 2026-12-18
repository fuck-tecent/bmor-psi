import Conjectures.TriangleLogSaving.SM12.JDefs
import Conjectures.TriangleLogSaving.SM12.Weight

open Metric Set
noncomputable section

namespace Mesh12

theorem window {t l a c L : ℝ} (ha : 0<a) (hL : 100 ≤ L)
    (hl : t+a+2 ≤ c) (hr : c+a+2 ≤ t+l) :
    IsCompact (box t l) ∧ Jensen.Test (box t l) (w a c L) ∧
      (∀ f : ℂ → ℂ, W t l a c L f = Jensen.trace (box t l) (w a c L) f) := by
  classical
  have hLp : 0 < L := by linarith
  have hheight : 1/L ≤ (1:ℝ)/100 :=
    (div_le_div_iff_of_pos_left one_pos hLp (by norm_num)).2 hL
  have hb : box t l =
      Complex.equivRealProdCLM.symm '' (Icc t (t+l) ×ˢ Icc (-(1/8:ℝ)) (1/8:ℝ)) := by
    ext z
    constructor
    · intro hz
      change t ≤ z.re ∧ z.re ≤ t+l ∧ |z.im| ≤ 1/8 at hz
      refine ⟨Complex.equivRealProdCLM z, ?_, Complex.equivRealProdCLM.symm_apply_apply z⟩
      exact ⟨⟨hz.1, hz.2.1⟩, abs_le.mp hz.2.2⟩
    · rintro ⟨p, hp, rfl⟩
      change t ≤ (Complex.equivRealProdCLM.symm p).re ∧
        (Complex.equivRealProdCLM.symm p).re ≤ t+l ∧
        |(Complex.equivRealProdCLM.symm p).im| ≤ 1/8
      simpa [Complex.equivRealProdCLM_symm_apply, Complex.mul_re, Complex.mul_im] using
        And.intro hp.1.1 (And.intro hp.1.2 (abs_le.mpr hp.2))
  have hcpt : IsCompact (box t l) := by
    rw [hb]
    exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
  obtain ⟨hw, hzero, hquad⟩ := weight a c L ha hLp
  have hs (z : ℂ) (hz : w a c L z ≠ 0) : |z.re-c| ≤ a ∧ |z.im| ≤ 1/L := by
    constructor
    · exact le_of_not_gt (fun h => hz (hzero z (Or.inl h)))
    · exact le_of_not_gt (fun h => hz (hzero z (Or.inr h)))
  have hball (z : ℂ) (hz : w a c L z ≠ 0) : closedBall z (1/10) ⊆ box t l := by
    intro y hy
    have hdist : ‖y-z‖ ≤ (1:ℝ)/10 := by simpa [mem_closedBall, dist_eq_norm] using hy
    have hre : |y.re-z.re| ≤ (1:ℝ)/10 := by
      exact (Complex.abs_re_le_norm (y-z)).trans hdist
    have him : |y.im-z.im| ≤ (1:ℝ)/10 := by
      exact (Complex.abs_im_le_norm (y-z)).trans hdist
    obtain ⟨hzr, hzi⟩ := hs z hz
    have hleft := (abs_le.mp hre).1
    have hright := (abs_le.mp hre).2
    have hzleft := (abs_le.mp hzr).1
    have hzright := (abs_le.mp hzr).2
    change t ≤ y.re ∧ y.re ≤ t+l ∧ |y.im| ≤ 1/8
    refine ⟨by linarith, by linarith, ?_⟩
    calc
      |y.im| = |(y.im-z.im)+z.im| := by rw [sub_add_cancel]
      _ ≤ (1:ℝ)/10 + 1/100 := (abs_add_le _ _).trans (add_le_add him (hzi.trans hheight))
      _ ≤ _ := by norm_num
  have hsupp : Function.support (w a c L) ⊆ box t l := by
    intro z hz
    apply hball z (Function.mem_support.mp hz)
    exact mem_closedBall_self (by norm_num)
  have hcomp : HasCompactSupport (w a c L) :=
    hcpt.of_isClosed_subset (isClosed_tsupport _) (closure_minimal hsupp hcpt.isClosed)
  refine ⟨hcpt, ⟨hw, hcomp, ⟨1/10, by norm_num, hball⟩, hquad⟩, ?_⟩
  intro f
  unfold W Jensen.trace
  congr 1
  funext z
  by_cases hz : w a c L z = 0
  · simp [hz]
  · have hbz := hsupp (Function.mem_support.mpr hz)
    obtain ⟨_, hzi⟩ := hs z hz
    change t ≤ z.re ∧ z.re ≤ t+l ∧ |z.im| ≤ 1/8 at hbz
    have hbox : z ∈ box t l := hbz
    rw [ite_eq_left ⟨hbz.1, hbz.2.1, hzi⟩, ite_eq_left hbox]

end Mesh12
