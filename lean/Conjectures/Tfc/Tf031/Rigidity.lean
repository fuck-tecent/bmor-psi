import Conjectures.Tfc.Tf031.Variation

namespace Tf031Proof

section
open MeasureTheory Metric Set Filter Function Topology Real
open scoped ENNReal RealInnerProductSpace
open TfcTf000

noncomputable section
namespace Transfer031

theorem clamp_edge {s : ℝ} (hs : 1 ≤ s) : clamp s = edge := by
  apply Subtype.ext
  change (clamp s : ℝ) = 1
  rw [clamp_pos (zero_le_one.trans hs),min_eq_right hs]

theorem clamp_zero : clamp 0 = axis := by
  apply Subtype.ext
  simp [clamp,axis]

theorem shrink {N : ℕ} {α n c L : ℝ} {e : Space N} {T : E →L[ℝ] E} {u f : E}
    (hN : 2 ≤ N) (hα : 0 < α) (ha : α < 2) (hn : 1 < n) (he : ‖e‖ = 1)
    (hT : Samples N α e T) (hu : ProfileLimit T n c u f) (hL : 1 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℝ, 1 < k → k ≤ L → ∃ v g : E,
      (∀ r, g r = (max (v r) 0)^n) ∧
      Antitone v ∧ Antitone (fun r => max (v r) 0) ∧
      v axis = k*u axis ∧ (∀ r, v r = T g r-k*c) ∧
      v edge ≤ -C*(k-1) ∧ (∀ r, max (v r) 0 ≤ k*u axis) := by
  have hαN : α < N := ha.trans_le (by exact_mod_cast hN)
  have hn0 : 0 < n := zero_lt_one.trans hn
  have hf (r : Segment) : 0 ≤ f r := by
    rw [hu.pow]
    exact Real.rpow_nonneg (hu.nn r) n
  have hfa : Antitone f := by
    intro r s hrs
    rw [hu.pow r,hu.pow s]
    exact Real.rpow_le_rpow (hu.nn s) (hu.anti hrs) hn0.le
  have hf0 : 0 < f axis := by
    by_contra! hv
    have hz : ∀ r, f r = 0 := fun r =>
      le_antisymm ((hfa (show axis ≤ r from r.property.1)).trans hv) (hf r)
    have h := hu.eq axis
    rw [hT f axis] at h
    simp_rw [hz,mul_zero,integral_zero,zero_sub] at h
    linarith [hu.nn axis,hu.pos]
  have hfe : f edge = 0 := by
    rw [hu.pow,hu.tip,Real.zero_rpow hn0.ne']
  have hbe : ballPotential N α e f 1 = c := by
    have h := hu.eq edge
    rw [hu.tip,hT f edge] at h
    change 0 = ballPotential N α e f 1-c at h
    linarith
  let β := (n-1)/α
  have hβ : 0 < β := div_pos (sub_pos.mpr hn) hα
  let M := L^β
  have hM : 1 ≤ M := by
    simpa only [M,one_rpow] using Real.rpow_le_rpow zero_le_one hL.le hβ.le
  obtain ⟨A,hA,Aprop⟩ := ballPotential_gap (by omega : 1 ≤ N) hα hαN he hf hf0 hM
  let B := β*min 1 (L^(β-1))
  have hLL : 0 < L := zero_lt_one.trans hL
  have hB : 0 < B := mul_pos hβ (lt_min zero_lt_one (Real.rpow_pos_of_pos hLL _))
  refine ⟨A*B,mul_pos hA hB,?_⟩
  intro k hk hkL
  have hkp : 0 < k := zero_lt_one.trans hk
  let t := k^β
  have ht : 1 ≤ t := by
    simpa only [t,one_rpow] using Real.rpow_le_rpow zero_le_one hk.le hβ.le
  have htp := zero_lt_one.trans_le ht
  have htM : t ≤ M := Real.rpow_le_rpow hkp.le hkL hβ.le
  have htpow : t^α = k^(n-1) := by
    unfold t
    rw [← Real.rpow_mul hkp.le]
    congr 1
    dsimp [β]
    field_simp
  have hquot : k^n*(t^α)⁻¹ = k := by
    rw [htpow,← div_eq_mul_inv,← Real.rpow_sub hkp]
    rw [show n-(n-1)=1 by ring,Real.rpow_one]
  let g := compProfile f t (k^n)
  let v : E := ⟨fun r => T g r-k*c,(T g).continuous.sub continuous_const⟩
  have hv_eq (r : Segment) : v r = T g r-k*c := rfl
  have hv_cov (r : Segment) :
      v r = k*(ballPotential N α e f (t*(r:ℝ))-c) := by
    rw [hv_eq,hT g r]
    change ballPotential N α e g (r:ℝ)-k*c = _
    rw [show ballPotential N α e g (r:ℝ) = k^n*(t^α)⁻¹ *
      ballPotential N α e f (t*(r:ℝ)) from capped_ball_covariance f hfe ht]
    rw [hquot,mul_sub]
  have hinner (r : Segment) (hr : t*(r:ℝ) ≤ 1) :
      v r = k*u (clamp (t*(r:ℝ))) := by
    have hx : (clamp (t*(r:ℝ)) : ℝ) = t*(r:ℝ) := by
      rw [clamp_pos (mul_nonneg htp.le r.property.1),min_eq_left hr]
    have hs : T f (clamp (t*(r:ℝ))) = ballPotential N α e f (t*(r:ℝ)) := by
      rw [hT f (clamp (t*(r:ℝ)))]
      change ballPotential N α e f (clamp (t*(r:ℝ)):ℝ) = _
      rw [hx]
    rw [hv_cov,← hs,← hu.eq]
  have houter (r : Segment) (hr : 1 ≤ t*(r:ℝ)) : v r ≤ 0 := by
    have h := outside_ballPotential_le (by omega : 1 ≤ N) hα hαN he hf le_rfl hr
    rw [hbe] at h
    rw [hv_cov]
    exact mul_nonpos_of_nonneg_of_nonpos hkp.le (sub_nonpos.mpr h)
  have hvaxis : v axis = k*u axis := by
    have h : t*(axis:ℝ) ≤ 1 := by change t*0 ≤ 1; simpa only [mul_zero] using zero_le_one
    rw [hinner axis h]
    change k*u (clamp (t*0)) = _
    rw [mul_zero,clamp_zero]
  have hva : Antitone v := by
    intro r s hrs
    have hrr : t*(r:ℝ) ≤ t*(s:ℝ) := mul_le_mul_of_nonneg_left hrs htp.le
    by_cases hs : t*(s:ℝ) ≤ 1
    · rw [hinner s hs,hinner r (hrr.trans hs)]
      exact mul_le_mul_of_nonneg_left (clamp_anti_comp hu.anti htp.le hrs) hkp.le
    · by_cases hr : t*(r:ℝ) ≤ 1
      · refine (houter s (le_of_not_ge hs)).trans ?_
        rw [hinner r hr]
        exact mul_nonneg hkp.le (hu.nn _)
      · rw [hv_cov s,hv_cov r]
        have h := outside_ballPotential_le (by omega : 1 ≤ N) hα hαN he hf (le_of_not_ge hr) hrr
        exact mul_le_mul_of_nonneg_left (sub_le_sub_right h _) hkp.le
  have hgp (r : Segment) : g r = (max (v r) 0)^n := by
    change k^n*f (clamp (t*(r:ℝ))) = _
    by_cases hr : t*(r:ℝ) ≤ 1
    · rw [hinner r hr,max_eq_left (mul_nonneg hkp.le (hu.nn _)),hu.pow,
        Real.mul_rpow hkp.le (hu.nn _)]
    · rw [clamp_edge (le_of_not_ge hr),hfe,mul_zero,
        max_eq_right (houter r (le_of_not_ge hr)),Real.zero_rpow hn0.ne']
  have hvedge : v edge ≤ -(A*B)*(k-1) := by
    have h1 : B*(k-1) ≤ t-1 := positive_power_gain hβ hk hkL
    have h2 := (mul_le_mul_of_nonneg_left h1 hA.le).trans (Aprop t ht htM)
    rw [hbe] at h2
    have h3 : 0 ≤ c-ballPotential N α e f t :=
      (mul_nonneg hA.le (mul_nonneg hB.le (sub_nonneg.mpr hk.le))).trans h2
    have h4 := le_mul_of_one_le_left h3 hk.le
    rw [hv_cov]
    change k*(ballPotential N α e f (t*1)-c) ≤ _
    rw [mul_one]
    calc
      _ = -(k*(c-ballPotential N α e f t)) := by ring
      _ ≤ -(c-ballPotential N α e f t) := neg_le_neg h4
      _ ≤ -(A*(B*(k-1))) := neg_le_neg h2
      _ = _ := by ring
  refine ⟨v,g,hgp,hva,(fun _ _ h => max_le_max (hva h) le_rfl),hvaxis,hv_eq,hvedge,?_⟩
  intro r
  have h := hva (show axis ≤ r from r.property.1)
  rw [hvaxis] at h
  exact max_le h (mul_nonneg hkp.le (hu.nn axis))


end Transfer031
end
end

section
open MeasureTheory Set Filter Function Topology Real TfcTf000
noncomputable section
namespace Transfer031

theorem p2_rigidity {N : ℕ} {α n : ℝ}
    (hN : 2 ≤ N) (hα : 0 < α) (ha : α < 2) (hn : 1 < n) : Rigid N α n := by
  refine rigid_of_two hN hα ha hn ?_ ?_
  · intro e T he hT h V z w hV hn' hVe hz hw heq
    exact center_zero hN hα ha he hT hV hn' hVe hz hw heq
  · intro e T he hT c L u f hu hL
    obtain ⟨C,hC,hr⟩ := shrink hN hα ha hn he hT hu hL
    refine ⟨C,hC,?_⟩
    intro k hk hk'
    obtain ⟨v,g,hg,hv,_,ha',heq,hd,_⟩ := hr k hk hk'
    have ht : v edge ≤ 0 :=
      hd.trans (mul_neg_of_neg_of_pos (neg_neg_of_pos hC) (sub_pos.mpr hk)).le
    exact ⟨v,g,⟨hg,hv,heq,ht⟩,ha',hd⟩


end Transfer031
end
end

end Tf031Proof
