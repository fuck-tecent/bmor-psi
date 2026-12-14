import Conjectures.Goldbach.AntoMatSltwoEisensteinPrimeDetUniversalConjecture.Arc
import Conjectures.Goldbach.AntoMatSltwoEisensteinPrimeDetUniversalConjecture.Masked
import Conjectures.Goldbach.AntoMatSltwoEisensteinPrimeDetUniversalConjecture.Packing

/-!
# Contribution outside the major arcs

Only a second moment for primes is needed, since the quadratic
factor is uniformly small there.
-/
open NumberField CMGold CMGold.MajorMethod Finset Filter
open scoped Classical Topology
noncomputable section
namespace SLEis
variable {f : Profile} {D X Y Q W m n P : ℕ} {r b h t : Fr K}

variable {c : ℤ} {C E : ℝ}

def minorSet (P Q X : ℕ) := (tors K P).filter (fun t => ¬ major Q X t)
def minorConst (m : ℕ) (C : ℝ) := weylC * (m:ℝ)^4 * C

lemma mask_square (A : O) (hm : 0 < m) (hp : 0 < P) (hd : m ∣ P)
    (hpw : ∑ t ∈ tors K P, ‖pSum c X t‖^2 ≤ E) :
    ∑ t ∈ minorSet P Q X, ‖mask m A c X t‖^2 ≤ (m:ℝ)^4 * E := by
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans ?_
  have h₁ (t : Fr K) : ‖mask m A c X t‖^2 ≤
      (#(tors K m):ℝ) * ∑ s ∈ tors K m, ‖pSum c X (t+s)‖^2 := by
    have he : ‖mask m A c X t‖ ≤ ∑ s ∈ tors K m, ‖pSum c X (t+s)‖ := by
      apply (norm_sum_le _ _).trans
      simp only [norm_mul,norm_wave,mul_one,le_rfl]
    exact (pow_le_pow_left₀ (norm_nonneg _) he 2).trans sq_sum_le_card_mul_sum_sq
  refine (sum_le_sum (fun t _ => h₁ t)).trans ?_
  rw [← mul_sum,sum_comm]
  have h₂ (s : Fr K) (hs : s ∈ tors K m) : ∑ t ∈ tors K P, ‖pSum c X (t+s)‖^2 ≤ E :=
    (sum_tors_add (tors_mono hp hd hs) (fun t => ‖pSum c X t‖^2)).le.trans hpw
  refine (mul_le_mul_of_nonneg_left (sum_le_sum h₂) (by positivity)).trans ?_
  rw [sum_const,nsmul_eq_mul,card_tors K hm,deg_eq,rankTwo]
  push_cast
  exact le_of_eq (by ring)

theorem minor_error_bound (hr : Regime f D X Y Q) (hf : f.ready W) (hg : Grid X Q P)
    (hC : 0 < C)
    (hpw : ∑ t ∈ tors K P, ‖pSum c X t‖^2 ≤ C * volume P X * (Real.log X)^2) :
    ‖∑ t ∈ minorSet P Q X, integrand f c X Y t‖ ≤
       minorConst f.m C / Real.log X * volume P X := by
  have hv := volume_pos hr.xpos hg.large
  have hp := hg.pos hr.xpos
  have hd := (Nat.dvd_factorial hf.1 hr.mult).trans hg.cover
  have h₁ := mask_square (Q:=Q) f.A hf.1 hp hd hpw
  have h₂ := mask_square (Q:=Q) f.B hf.1 hp hd hpw
  have hw := weylC_pos
  have hl : 1 ≤ Real.log X := by linarith [hr.log_big]
  have hl' : 0 < Real.log X := zero_lt_one.trans_le hl
  have h₃ : ∑ t ∈ minorSet P Q X,
      ‖mask f.m f.A c X t‖ * ‖mask f.m f.B c X t‖ ≤
      (f.m:ℝ)^4 * (C * volume P X * Real.log X ^ 2) := by
    have h₄ := sum_nonneg (s:=minorSet P Q X)
      (fun t _ => sq_nonneg (‖mask f.m f.A c X t‖ - ‖mask f.m f.B c X t‖))
    simp only [sub_sq,sum_add_distrib,sum_sub_distrib,mul_assoc,← mul_sum] at h₄
    linarith only [h₁,h₂,h₄]
  refine (norm_sum_le _ _).trans ?_
  apply le_trans (b:=(∑ t ∈ minorSet P Q X,
    ‖mask f.m f.A c X t‖ * ‖mask f.m f.B c X t‖) * (weylC / Real.log X ^ 5))
  · rw [sum_mul]
    apply sum_le_sum
    intro t ht
    simp only [integrand,norm_mul,norm_star]
    exact mul_le_mul_of_nonneg_left (minor_quad hr hf (mem_filter.mp ht).2) (by positivity)
  · refine (mul_le_mul_of_nonneg_right h₃ (by positivity)).trans ?_
    have hc : 0 ≤ minorConst f.m C := by unfold minorConst;positivity
    apply le_trans (b:=minorConst f.m C / Real.log X ^ 3 * volume P X)
    · unfold minorConst
      exact le_of_eq (by field_simp)
    · apply mul_le_mul_of_nonneg_right _ hv.le
      have h₅ : Real.log X ≤ Real.log X ^ 3 := by
        simpa only [pow_one] using pow_le_pow_right₀ hl (by decide : (1:ℕ) ≤ 3)
      exact div_le_div_of_nonneg_left hc hl' h₅

end SLEis
end
