import Conjectures.TriangleLogSaving.SM24.Local

open Real Filter Finset

namespace Mesh24

def Disks : Prop :=
  ∀ᶠ q : ℝ in atTop, ∀ (Z Y : ℂ → ℂ) (a c L : ℝ),
    4 ≤ a → a ≤ 6 → q^16 ≤ L → L ≤ 3*q^16 →
    Local q a c Z Y → WeightBound q a c L ∧ DiskBound q a c L Z Y

def Windows : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℝ in atTop, ∀ (Z Y : ℂ → ℂ) (t l a c L : ℝ),
    4 ≤ a → a ≤ 6 → q^16 ≤ L → L ≤ 3*q^16 →
    t+a+2 ≤ c → c+a+2 ≤ t+l → Local q a c Z Y → Counted q c Z →
    WeightBound q a c L → DiskBound q a c L Z Y →
    ‖W t l a c L Z - W t l a c L Y‖ ≤ C * q^8

/- The comparison is local. The endpoint exclusions in the sum leave an
extra half-cell on each side, which is used by the analytic estimates. -/
set_option maxHeartbeats 1000000 in
theorem total (rh : RiemannHypothesis) (hdisk : Disks) (hwindows : Windows) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℝ in atTop, ∀ (K : ℕ) (t d : ℝ) (θ Y : ℂ → ℂ),
    log K = q^16 → 1000 ≤ K → 0 < t → 2 ≤ d → d ≤ 3 →
    let l := 2*√t
    let a := l/(K:ℝ)
    let v := (deriv θ ((t+l/2:ℝ):ℂ)).re
    let L := 2*v+d
    let c : ℕ → ℝ := fun j => t+((j:ℝ)+1/2)*a
    (∀ u ∈ Set.Icc t (t+l), Fits K u) → GammaData q θ → Reflects (trueZ θ) →
    Strip q t l (trueZ θ) Y →
    (∀ c : ℝ, 2*q^16 ≤ Real.log c → Real.log c ≤ 2*q^16+5 → 100 ≤ c →
      Counted q c (trueZ θ)) →
    (∑ j ∈ Icc 1 (K-2), ‖W t l a (c j) L (trueZ θ)-W t l a (c j) L Y‖^2) ≤
      C*(K:ℝ)*(a*v/Real.pi) := by
  obtain ⟨A,hA,hwin⟩ := hwindows
  refine ⟨2*A^2, by positivity, ?_⟩
  filter_upwards [local_control rh, hwin, show ∀ᶠ _ in _, _ from hdisk,
    eventually_ge_atTop (10000:ℝ)] with q hloc hw hd hq
  intro K t d θ Y hlog hK ht hd₁ hd₂ l a v L c hf hg hr hs hc
  have hl : 0 < l := by unfold l; positivity
  have hq₁ : 1 ≤ q := by linarith
  have hq' : 10000 ≤ q^16 := hq.trans (le_self_pow₀ hq₁ (by decide : (16:ℕ) ≠ 0))
  have hmid := hf (t+l/2) ⟨by linarith, by linarith⟩
  obtain ⟨hm,hm₁,hm₂⟩ := coord hK hlog (by linarith : 0 < t+l/2) hmid
  obtain ⟨hv,hv'⟩ := (hg (t+l/2) hm₁ hm₂ (by linarith)).1
  change q^16 * 3 / 4 ≤ v at hv
  change v ≤ q^16 * 5 / 4 at hv'
  have hL : q^16 ≤ L := by unfold L; linarith
  have hL' : L ≤ 3*q^16 := by unfold L; linarith
  have ha₀ := scale_a hK ht (hf t ⟨le_rfl,by linarith⟩)
  change 4 ≤ a ∧ a ≤ 6 at ha₀
  obtain ⟨ha,ha'⟩ := ha₀
  have hj (j : ℕ) (hj : j ∈ Icc 1 (K-2)) :
      ‖W t l a (c j) L (trueZ θ)-W t l a (c j) L Y‖ ≤ A*q^8 := by
    obtain ⟨hj₁,hj₂⟩ := centers (t := t) (l := l) hK ha (by rfl) j hj
    change t + a + 2 ≤ c j at hj₁
    change c j + a + 2 ≤ t + l at hj₂
    have hlocal := hloc K t l a (c j) θ Y hlog hK ht hf hj₁ hj₂ hg hr hs
    obtain ⟨hm',h₁,h₂⟩ := coord hK hlog (show 0 < c j by linarith)
      (hf _ ⟨by linarith,by linarith⟩)
    obtain ⟨h₃,h₄⟩ := hd _ _ _ _ _ ha ha' hL hL' hlocal
    exact hw _ _ _ _ _ _ _ ha ha' hL hL' hj₁ hj₂ hlocal (hc _ h₁ h₂ hm') h₃ h₄
  have hcard : ((Icc 1 (K-2)).card:ℝ) ≤ K := by
    exact_mod_cast (show (Icc 1 (K-2)).card ≤ K by rw [Nat.card_Icc]; omega)
  have hν : q^16 ≤ 2*(a*v/Real.pi) := by
    rw [← mul_div_assoc, le_div_iff₀ pi_pos]
    nlinarith only [hq', mul_le_mul_of_nonneg_left Real.pi_lt_four.le (show 0 ≤ q^16 by positivity),
      mul_le_mul ha hv (by positivity) (by linarith only [ha])]
  apply (sum_le_sum (fun j hj' => pow_le_pow_left₀ (norm_nonneg _) (hj j hj') 2)).trans
  rw [sum_const,nsmul_eq_mul]
  calc
    _ ≤ (K:ℝ)*(A*q^8)^2 := by gcongr
    _ = (K:ℝ)*A^2*q^16 := by ring
    _ ≤ (K:ℝ)*A^2*(2*(a*v/Real.pi)) := mul_le_mul_of_nonneg_left hν (by positivity)
    _ = _ := by ring

end Mesh24
