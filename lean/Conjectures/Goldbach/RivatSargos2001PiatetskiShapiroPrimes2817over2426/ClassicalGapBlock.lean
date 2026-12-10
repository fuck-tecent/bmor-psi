import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.ModeFrequencyScale
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.PhysicalLambdaScale

namespace RivatSargos2001
open Finset
noncomputable section

/-- Sum the original stationary modes with the tent and the power amplitude.
    A uniform bound on the actual upper cuts is multiplied by the square
    root of U M^γ, uniformly in the endpoints and additive twist. -/
theorem rs_dual_block_of_cuts (B : Finset ℕ) {a b γ ξ W U M C : ℝ} (h k : ℕ)
    (P : ℝ → Prop) [DecidablePred P] (hg : 0 < γ) (hg1 : γ < 1)
    (hU : 0 < U) (hM : 0 < M) (hW : 0 < W) (hC : 0 ≤ C)
    (hl : M ≤ a) (hh : b ≤ 2*M) (hab : a ≤ b)
    (hP : ∀ v, P v → U ≤ v ∧ v ≤ W ∧ v ≤ 2*U) :
    let S := bandPairs B γ h k P
    let u (p : ℕ × ℕ) := frequencyGap γ ((h,k),p)
    let t (ν : ℤ) := modePairs S u γ a b ν
    (∀ ν ∈ dualModes S u γ a b, ∀ p ∈ t ν,
      ‖∑ q ∈ (t ν).filter (fun q => u p ≤ u q), modePhase γ (u q) ξ q ν‖ ≤ C) →
    ‖dualGapBlock B a b γ ξ W h k P‖ ≤
      (2*2^dualExponent γ*rsModeSumConstant γ)*(U*M^γ)^((1:ℝ)/2)*C := by
  intro S u t hcuts
  have hP' (v : ℝ) (hv : P v) : 0 ≤ v ∧ v ≤ W ∧ v ≤ 2*U :=
    ⟨hU.le.trans (hP v hv).1,(hP v hv).2⟩
  have h := dualGapBlock_bound_of_modes B h k P hU hW hg1 hP' (fun _ => C) (fun _ => hC) hcuts
  have hp (p : ℕ × ℕ) (hp : p ∈ S) : U ≤ u p ∧ u p ≤ 2*U := by
    have hv := hP (u p) (mem_filter.mp hp).2
    exact ⟨hv.1,hv.2.2⟩
  have hs := rs_mode_amplitude_sum hg hg1 hU hM hp hl hh hab
  apply h.trans
  change (∑ ν ∈ dualModes S u γ a b, |modeFactor γ ν| * (U^dualExponent γ*(2*2^dualExponent γ*C))) ≤ _
  rw [← sum_mul]
  calc
    _ = ((∑ ν ∈ dualModes S u γ a b, |modeFactor γ ν|)*U^dualExponent γ)*(2*2^dualExponent γ*C) := by ring
    _ ≤ (rsModeSumConstant γ*(U*M^γ)^((1:ℝ)/2))*(2*2^dualExponent γ*C) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by ring

end
end RivatSargos2001

namespace RivatSargos2001
open Finset
open scoped Classical
noncomputable section

theorem rs_lambda_constant_pos {γ ζ η : ℝ} (hg : 0 < γ) (hg1 : γ < 1) (hζ : 0 < ζ) (hη : 0 < η) :
    0 < rsLambdaConstant γ ζ η := by
  unfold rsLambdaConstant
  have hg' := sub_pos.mpr hg1
  positivity

/-- With denominator at most N, counting the planar mode along rational
    rows already gives the uniform cap used in the weighted Farey average. -/
theorem rs_trivial_gap_block {γ : ℝ} (hg : 1/2 ≤ γ) (hg1 : γ < 1)
    {H N h k a b : ℕ} {lo hi δ ξ M W : ℝ} {V : Set ℝ}
    (hN : 0 < N) (hH : 0 < H) (hab : a.Coprime b) (hb : 0 < b) (hbN : b ≤ N)
    (hM : 0 < M) (hW : 0 < W) (hlo : M ≤ lo) (hhi : hi ≤ 2*M) (hlh : lo ≤ hi)
    (hV : Set.OrdConnected V) (hδ : 0 < δ) (hh : h ∈ Ico H (2*H)) (hk : k ∈ Ico H (2*H))
    (hs : |(a:ℝ)/b-((h:ℝ)/k)^(1/γ)| ≤ δ/8)
    (hband : ∀ v ∈ V, δ*H*(N:ℝ)^γ ≤ v ∧ v ≤ W ∧ v ≤ 2*(δ*H*(N:ℝ)^γ)) :
    let U := δ*H*(N:ℝ)^γ
    ‖dualGapBlock (Ioc N (2*N)) lo hi γ ξ W h k (fun v => v ∈ V)‖ ≤
      (2*2^dualExponent γ*rsModeSumConstant γ)*(U*M^γ)^((1:ℝ)/2)*(198*δ*(N:ℝ)^2) := by
  intro U
  have hU : 0 < U := by dsimp only [U]; positivity
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have hlen : 1 ≤ (N:ℝ)/b := (one_le_div hb').mpr (by exact_mod_cast hbN)
  apply rs_dual_block_of_cuts (Ioc N (2*N)) h k (fun v => v ∈ V) (by linarith) hg1
    hU hM hW (by positivity) hlo hhi hlh hband
  intro ν hν p hp
  let u (q : ℕ × ℕ) := frequencyGap γ ((h,k),q)
  let z (q : ℕ × ℕ) := modePhase γ (u q) ξ q ν
  have hband' (v : ℝ) (hv : v ∈ V) : δ*H*(N:ℝ)^γ ≤ v ∧ v ≤ 2*δ*H*(N:ℝ)^γ := by
    simpa only [mul_assoc] using And.intro (hband v hv).1 (hband v hv).2.2
  have hline (d : ℤ) (p₀ : ℕ × ℕ) (_ : p₀ ∈ modeRow N h k a b d ν γ lo hi (u p) V)
      (l r : ℕ) (hlr : l ≤ r) (hr : r ≤ N/b)
      (_ : ∀ j ∈ Icc l r, rowPoint a b p₀ j ∈ modeRow N h k a b d ν γ lo hi (u p) V) :
      ‖∑ j ∈ Icc l r, z (rowPoint a b p₀ j)‖ ≤ 2*((N:ℝ)/b) := by
    apply (norm_sum_le _ _).trans
    have hnorm (j : ℕ) : ‖z (rowPoint a b p₀ j)‖=1 :=
      LeanLab.BakerHarmanPintz1997.PortedVanDerCorput.eK_norm _
    simp only [hnorm,sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc]
    have hn : r+1-l ≤ r+1 := Nat.sub_le _ _
    have h1 : ((r+1-l:ℕ):ℝ) ≤ (r:ℝ)+1 := by exact_mod_cast hn
    have h2 : (r:ℝ) ≤ (N/b:ℕ) := by exact_mod_cast hr
    have h3 : ((N/b:ℕ):ℝ) ≤ (N:ℝ)/b := Nat.cast_div_le
    linarith only [h1,h2,h3,hlen]
  have ht := modeCut_lattice_bound hN hH hab hb hg hg1 (hM.le.trans hlo) (hM.le.trans (hlo.trans hlh)) hV
    (by positivity : 0 ≤ 2*((N:ℝ)/b)) hδ hh hk hs hband' z hline
  apply ht.trans_eq
  field_simp
  ring

/-- A complete stationary gap block at a fixed pair of Fourier indices:
    sum all lines and dual modes and retain the Fourier height in both
    derivative terms. This form uses the classical fifth derivative test. -/
theorem rs_classical_gap_block {γ : ℝ} (hg : 1/2 ≤ γ) (hg1 : γ < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/2 ∧ ∀ {H N h k a b : ℕ} {lo hi δ ξ M W : ℝ} {V : Set ℝ},
    let m := (a:ℝ)/b
    let U := δ*H*(N:ℝ)^γ
    let K := ((b:ℝ)/N)^5*(δ*H*(M*N)^γ)
    let len := (N:ℝ)/b
    let C := 1+64*121*(len*(rsLambdaConstant γ (γ/2) 528*K)^(1/30:ℝ)+
      len^(7/8:ℝ)*(rsLambdaConstant γ 2 (1/20)*K)^(-(1/30:ℝ)))
    0 < N → 0 < H → a.Coprime b → 0 < a → 0 < b → 0 < M → 0 < W →
    M ≤ lo → hi ≤ 2*M → lo ≤ hi → Set.OrdConnected V → 0 < δ → δ ≤ 1 →
    h ∈ Ico H (2*H) → k ∈ Ico H (2*H) →
    33*δ < ε*m → |m-((h:ℝ)/k)^(1/γ)| < ε*δ/4 →
    (∀ v ∈ V, U ≤ v ∧ v ≤ W ∧ v ≤ 2*U) →
    ‖dualGapBlock (Ioc N (2*N)) lo hi γ ξ W h k (fun v => v ∈ V)‖ ≤
      (2*2^dualExponent γ*rsModeSumConstant γ)*(U*M^γ)^((1:ℝ)/2)*(99*(b:ℝ)*δ*N*C) := by
  obtain ⟨ε,hε,hhalf,hcut⟩ := rs_good_mode_cut hg hg1
  refine ⟨ε,hε,hhalf,?_⟩
  intro H N h k a b lo hi δ ξ M W V m U K len C hN hH hab ha hb hM hW hlo hhi hlh hV hδ hδ1 hh hk hthin hslope hband
  have hγ : 0 < γ := by linarith
  have hNr : 0 < (N:ℝ) := by exact_mod_cast hN
  have hHr : 0 < (H:ℝ) := by exact_mod_cast hH
  have hbr : 0 < (b:ℝ) := by exact_mod_cast hb
  have hU : 0 < U := by dsimp only [U]; positivity
  have hK : 0 < K := by dsimp only [K]; positivity
  have hlen : 0 < len := div_pos hNr hbr
  have hconst₀ := rs_lambda_constant_pos hγ hg1 (by norm_num : 0 < (2:ℝ)) (by norm_num : 0 < (1:ℝ)/20)
  have hconst₁ := rs_lambda_constant_pos hγ hg1 (half_pos hγ) (by norm_num : 0 < (528:ℝ))
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hhar : (H:ℝ) ≤ h := by exact_mod_cast (mem_Ico.mp hh).1
  have hhbr : (h:ℝ) ≤ 2*H := by exact_mod_cast (mem_Ico.mp hh).2.le
  have hkar : (H:ℝ) ≤ k := by exact_mod_cast (mem_Ico.mp hk).1
  have hkbr : (k:ℝ) ≤ 2*H := by exact_mod_cast (mem_Ico.mp hk).2.le
  have hnear : |m-((h:ℝ)/k)^(1/γ)| ≤ 1/8 := by
    have ht := mul_le_mul hhalf hδ1 hδ.le (by norm_num : (0:ℝ) ≤ 1/2)
    linarith only [ht,hslope]
  obtain ⟨hm,hm'⟩ := rs_approx_slope_range hg hHr hhar hhbr hkar hkbr hnear
  have hband' (v : ℝ) (hv : v ∈ V) := And.intro (hband v hv).1 (hband v hv).2.2
  apply rs_dual_block_of_cuts (Ioc N (2*N)) h k (fun v => v ∈ V) hγ hg1 hU hM hW (by positivity) hlo hhi hlh hband
  intro ν hν p hp
  let u (q : ℕ × ℕ) := frequencyGap γ ((h,k),q)
  obtain ⟨p',hp',huν⟩ := mem_biUnion.mp hν
  obtain ⟨hu,hu'⟩ := hband' (u p') (mem_filter.mp hp').2
  have hbds := rs_stationary_frequency_range hγ hg1 hU hM hu hu' hlo hhi hlh huν
  have hν' : ν < 0 := by
    have hpos : 0 < γ*(U*M^(γ-1))/2 := by positivity
    have hn := hpos.trans_le hbds.1
    exact_mod_cast (neg_pos.mp hn)
  have hb₀ := rs_row_lambda_bounds hγ hg1 (rfl : U=δ*H*(N:ℝ)^γ) hδ hHr hM hNr hbr hu hu' hlo hhi hlh huν
    hkar hkbr hm hm' (r := δ*(N:ℝ)/4) le_rfl (by nlinarith only [mul_pos hδ hNr])
  have hb₁ := rs_row_lambda_bounds hγ hg1 (rfl : U=δ*H*(N:ℝ)^γ) hδ hHr hM hNr hbr hu hu' hlo hhi hlh huν
    hkar hkbr hm hm' (r := 33*δ*(N:ℝ)) (by nlinarith only [mul_pos hδ hNr]) le_rfl
  let A := rsModeCoefficient γ ν
  let l₀ := rsRowLambda γ A k m N b (δ*N/4)
  let l₁ := rsRowLambda γ A k m N b (33*δ*N)
  have hcut' := hcut (N := N) (lo := lo) (hi := hi) (cut := u p) (ξ := ξ) hN hH hab ha hb hν' (hM.le.trans hlo) (hM.le.trans (hlo.trans hlh)) hV hδ hh hk hthin hslope (fun v hv => by simpa only [U,mul_assoc] using hband' v hv)
  apply hcut'.trans
  have hpos₀ : 0 < rsLambdaConstant γ 2 (1/20)*K := mul_pos hconst₀ hK
  have hpos₁ := (hpos₀.trans_le hb₁.1).le
  have hpow₀ := Real.rpow_le_rpow_of_nonpos hpos₀ hb₀.1 (by norm_num : -(1/30:ℝ) ≤ 0)
  have hpow₁ := Real.rpow_le_rpow hpos₁ hb₁.2 (by norm_num : (0:ℝ) ≤ 1/30)
  dsimp only [C]
  gcongr

end
end RivatSargos2001
