import Conjectures.QuantumProblems.SicAllDimensions.P034
import Conjectures.QuantumProblems.SicAllDimensions.P077
import Conjectures.QuantumProblems.SicAllDimensions.P078
import Conjectures.QuantumProblems.SicAllDimensions.P079

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
open Complex Filter Set
open scoped Topology
namespace SIC
set_option maxHeartbeats 600000 in
private lemma principalFiveTerm_strip_position_algebra (ε c H D z m S : ℝ)
    (hc : c ≠ 0) (hH : H ≠ 0) (he : ε - 1 ≠ 0)
    (hq : (ε - 1) ^ 2 = D * H * ε)
    (hb : (c * z + m * ε) * (ε - 1) = -D * S * ε) :
    z + m * ε / c = -(ε - 1) * S / (c * H) := by
  have hqS := congrArg (fun t : ℝ => t * S) hq
  have hbH := congrArg (fun t : ℝ => t * H) hb
  have hz : (H * (c * z + m * ε) + (ε - 1) * S) * (ε - 1) = 0 := by
    nlinarith [hqS, hbH]
  have hz' := (mul_eq_zero.mp hz).resolve_right he
  field_simp [hc, hH]
  nlinarith [hz']
set_option maxHeartbeats 600000 in
private lemma principalFiveTerm_strip_base_algebra (ε c D z m S : ℝ) (hε : ε ≠ 0)
    (he : ε - 1 ≠ 0) (hb : c * z / ε + m = -(D * S / (ε - 1))) :
    (c * z + m * ε) * (ε - 1) = -D * S * ε := by
  calc
    _ = (c * z / ε + m) * ε * (ε - 1) := by
      congr 1
      calc
        _ = (c * z / ε) * ε + m * ε := by rw [div_mul_cancel₀ _ hε]
        _ = _ := by ring
    _ = _ := by
      rw [hb]
      calc
        _ = -(D * S / (ε - 1)) * (ε - 1) * ε := by ring
        _ = _ := by rw [neg_mul, div_mul_cancel₀ _ he]; ring
set_option maxHeartbeats 600000 in
theorem principalFiveTermLatticeArgument_add_mul_eq (d : ℕ) (hd : 3 < d) (m k : ℤ) :
    principalFiveTermLatticeArgument d m k +
        (m : ℝ) * principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ) =
      -(principalRoot d ^ 3 - 1) * (principalFiveTermLatticeIndex d m k : ℝ) /
        (((principalA d) 1 0 : ℝ) * (principalFiveTermUpperIndexBound d : ℝ)) := by
  have hc₀ : ((principalA d) 1 0 : ℝ) = (d : ℝ) * ((d : ℝ) - 2) := by
    simp [coe_principalA]
  have hH₀ : (principalFiveTermUpperIndexBound d : ℝ) =
      (d : ℝ) * ((d : ℝ) - 3) := by
    simp [principalFiveTermUpperIndexBound]
  rw [hc₀, hH₀]
  have hd3 : (3 : ℝ) < d := by exact_mod_cast hd
  have hc : (d : ℝ) * ((d : ℝ) - 2) ≠ 0 := by nlinarith
  have hH : (d : ℝ) * ((d : ℝ) - 3) ≠ 0 := by nlinarith
  have hε : principalRoot d ^ 3 ≠ 0 := (pow_pos (principalRoot_pos d hd) _).ne'
  have he : principalRoot d ^ 3 - 1 ≠ 0 := by
    exact ne_of_gt (sub_pos.mpr (one_lt_principalRoot_pow_three d hd))
  have hq : (principalRoot d ^ 3 - 1) ^ 2 =
      (d : ℝ) * ((d : ℝ) * ((d : ℝ) - 3)) * principalRoot d ^ 3 := by
    rw [principalRoot_pow_three_sub_one_sq d hd, cast_principalDilogOrder_eq d hd]
    ring
  have hb := principalFiveTermLatticeArgument_baseRate d hd m k
  rw [principalFiveTermLatticeRate_eq_index] at hb
  exact principalFiveTerm_strip_position_algebra _ _ _ _ _ _ _ hc hH he hq
    (principalFiveTerm_strip_base_algebra _ _ _ _ _ _ hε he hb)
set_option maxHeartbeats 600000 in
theorem meromorphic_principalFiveTermResidueKernel (d : ℕ) (hd : 3 < d) (ℓ p : ℤ) (w y : ℝ)
    (m : ℤ) : Meromorphic (principalFiveTermResidueKernel d ℓ p w y m) := by
  intro z
  have h₁ := meromorphicAt_principalFiveTermKernel d hd ℓ p m w y z
  have h₂ : AnalyticAt ℂ (fun ζ : ℂ =>
      1 - Complex.exp (2 * Real.pi * I * (ζ + m * (principalRoot d : ℂ)))) z := by fun_prop
  have h₃ : AnalyticAt ℂ (principalFiveTermPoleFactor d m) z := by
    unfold principalFiveTermPoleFactor
    fun_prop
  exact (h₁.mul h₂.meromorphicAt).div h₃.meromorphicAt
set_option maxHeartbeats 600000 in
private lemma eps_linear (d : ℕ) (hd : 3 < d) :
    ((principalA d) 1 0 : ℝ) * principalRoot d + 1 - d = principalRoot d ^ 3 := by
  simpa [coe_principalA, sub_eq_add_neg, add_assoc] using
    (principalRoot_pow_three_eq d hd).symm
set_option maxHeartbeats 600000 in
private lemma zero_re_bound (d : ℕ) (hd : 3 < d) (m k l : ℤ)
    (hK : k + m ≤ 0)
    (hL : 0 < (1 - (d : ℤ)) * k - (d : ℤ) * ((d : ℤ) - 2) * l) :
    (k : ℝ) * principalRoot d + l <
      (-(m : ℝ)) * principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ) := by
  have hc : 0 < ((principalA d) 1 0 : ℝ) := by exact_mod_cast principalA_lowerLeft_pos d hd
  have he : 0 < principalRoot d ^ 3 := pow_pos (principalRoot_pos d hd) _
  have hJ := eps_linear d hd
  have hKr : (k : ℝ) ≤ -(m : ℝ) := by
    have hKi : k ≤ -m := by omega
    exact_mod_cast hKi
  have hLr : ((principalA d) 1 0 : ℝ) * l < (1 - (d : ℝ)) * k := by
    have hLr' : (0 : ℝ) < (1 - (d : ℝ)) * k -
        (d : ℝ) * ((d : ℝ) - 2) * l := by exact_mod_cast hL
    rw [show ((principalA d) 1 0 : ℝ) = (d : ℝ) * ((d : ℝ) - 2) by
      simp [coe_principalA]]
    linarith
  apply (lt_div_iff₀ hc).2
  have hJk := congrArg (fun t : ℝ => t * (k : ℝ)) hJ
  have hmul : 0 ≤ (-(m : ℝ) - (k : ℝ)) * principalRoot d ^ 3 :=
    mul_nonneg (sub_nonneg.mpr hKr) he.le
  nlinarith [hJk, hmul]
set_option maxHeartbeats 600000 in
lemma meromorphicOrderAt_principalFaddeev_add_nonpos (d : ℕ) (hd : 3 < d) (m p : ℤ) (y : ℝ)
    (ζ : ℂ) (hζ : (-(m + p : ℤ) : ℝ) * principalRoot d ^ 3 /
      ((principalA d) 1 0 : ℝ) - y ≤ ζ.re) :
    meromorphicOrderAt (fun z : ℂ => principalFaddeev d (m + p) 0 (z + y)) ζ ≤ 0 := by
  rw [meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt]
  by_cases hlat : IsPeriodLatticePoint (principalRoot d : ℂ) (ζ + y)
  · rcases hlat with ⟨l, k, hk⟩
    apply le_of_not_gt
    intro hpos
    rw [hk] at hpos
    have hpos' : 0 < meromorphicOrderAt (principalFaddeev d (m + p) 0)
        ((k : ℂ) * (principalRoot d : ℂ) + l) := by
      simpa only [add_comm] using hpos
    obtain ⟨hK, hL⟩ :=
      (meromorphicOrderAt_principalFaddeev_pos_iff d hd (m + p) 0 k l).mp hpos'
    have hb := zero_re_bound d hd (m + p) k l hK (by simpa using hL)
    have hre : (ζ + (y : ℂ)).re = ζ.re + y := by simp
    have hre' : (((l : ℂ) + (k : ℂ) * (principalRoot d : ℂ)).re) =
        (k : ℝ) * principalRoot d + l := by simp [Complex.mul_re, add_comm]
    rw [hk, hre'] at hre
    linarith
  · rw [meromorphicOrderAt_principalFaddeev_eq_zero
      d hd (m + p) 0 (ζ + y) hlat]
set_option maxHeartbeats 600000 in
lemma meromorphicOrderAt_principalFiveTermResidueKernel (d : ℕ) (hd : 3 < d)
    (ℓ m p : ℤ) (w y : ℝ)
    (ζ : ℂ) (hζ : ∀ k : ℤ, ζ ≠ principalFiveTermLatticeArgument d m k) :
    meromorphicOrderAt (principalFiveTermResidueKernel d ℓ p w y m) ζ =
      meromorphicOrderAt (principalFaddeev d m 0) ζ -
        meromorphicOrderAt (fun z : ℂ => principalFaddeev d (m + p) 0 (z + y)) ζ := by
  let N : ℂ → ℂ := principalFaddeev d m 0
  let D : ℂ → ℂ := fun z => principalFaddeev d (m + p) 0 (z + y)
  let P : ℂ → ℂ := principalFiveTermPoleFactor d m
  let E : ℂ → ℂ := fun z => Complex.exp (2 * Real.pi * I * principalFiveTermPhase d ℓ w m z)
  have hN : MeromorphicAt N ζ := meromorphicAt_principalFaddeev d hd m 0 ζ
  have hD : MeromorphicAt D ζ := by
    have h := (meromorphicAt_principalFaddeev d hd (m + p) 0 (ζ + y)).comp_analyticAt
      (g := fun z : ℂ => z + (y : ℂ))
      (show AnalyticAt ℂ (fun z : ℂ => z + (y : ℂ)) ζ by fun_prop)
    simpa only [Function.comp_def] using h
  have hP : AnalyticAt ℂ P ζ := by unfold P principalFiveTermPoleFactor; fun_prop
  have hE : AnalyticAt ℂ E ζ := by dsimp [E, principalFiveTermPhase]; fun_prop
  have hPne : P ζ ≠ 0 := by
    intro hz
    obtain ⟨k, hk⟩ := (principalFiveTermPoleFactor_eq_zero_iff d hd m ζ).mp hz
    exact hζ k hk
  have hEne : E ζ ≠ 0 := Complex.exp_ne_zero _
  have hPord : meromorphicOrderAt P ζ = 0 := by
    simp [hP.meromorphicOrderAt_eq, (hP.analyticOrderAt_eq_zero).mpr hPne]
  have hEord : meromorphicOrderAt E ζ = 0 := by
    simp [hE.meromorphicOrderAt_eq, (hE.analyticOrderAt_eq_zero).mpr hEne]
  rw [meromorphicOrderAt_congr (principalFiveTermResidueKernel_eventuallyEq d hd ℓ p w y m ζ)]
  change meromorphicOrderAt ((N / D * E) / P) ζ =
    meromorphicOrderAt N ζ - meromorphicOrderAt D ζ
  rw [meromorphicOrderAt_div ((hN.div hD).mul hE.meromorphicAt) hP.meromorphicAt,
    meromorphicOrderAt_mul (hN.div hD) hE.meromorphicAt,
    meromorphicOrderAt_div hN hD, hPord, hEord]
  simp
set_option maxHeartbeats 600000 in
theorem meromorphic_principalFiveTermResidueSum (d : ℕ) (hd : 3 < d)
    (ℓ p : ℤ) (w y : ℝ) : Meromorphic (principalFiveTermResidueSum d ℓ p w y) := by
  intro z
  unfold principalFiveTermResidueSum
  apply MeromorphicAt.fun_sum
  intro m _
  let c : ℂ := ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 /
    ((principalA d) 1 0 : ℂ)
  have h := (meromorphic_principalFiveTermResidueKernel d hd ℓ p w y
    ((m : ℕ) : ℤ) (z - c)).comp_analyticAt
    (g := fun ζ : ℂ => ζ - c)
    (show AnalyticAt ℂ (fun ζ : ℂ => ζ - c) z by fun_prop)
  simpa only [Function.comp_def, c] using h
set_option maxHeartbeats 600000 in
lemma principalFiveTermResidueSum_bdd_of_order_nonneg (d : ℕ) (hd : 3 < d)
    (ℓ p : ℤ) (w y : ℝ) (z : ℂ)
    (horder : ∀ m : FiveTermIndex (principalA d),
      0 ≤ meromorphicOrderAt
        (fun ζ => principalFiveTermResidueKernel d ℓ p w y ((m : ℕ) : ℤ)
          (ζ - ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 /
            ((principalA d) 1 0 : ℂ))) z) :
    IsBoundedUnder (· ≤ ·) (𝓝[≠] z)
      (fun ζ => ‖principalFiveTermResidueSum d ℓ p w y ζ‖) := by
  let F (m : FiveTermIndex (principalA d)) (ζ : ℂ) :=
    principalFiveTermResidueKernel d ℓ p w y ((m : ℕ) : ℤ)
      (ζ - ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 /
        ((principalA d) 1 0 : ℂ))
  have hterm (m : FiveTermIndex (principalA d)) : MeromorphicAt (F m) z := by
    let c : ℂ := ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 / ((principalA d) 1 0 : ℂ)
    exact (meromorphic_principalFiveTermResidueKernel d hd ℓ p w y
      ((m : ℕ) : ℤ) (z - c)).comp_analyticAt (g := fun ζ : ℂ => ζ - c)
        (show AnalyticAt ℂ (fun ζ : ℂ => ζ - c) z by fun_prop)
  have hlim (m : FiveTermIndex (principalA d)) :
      ∃ c : ℂ, Tendsto (F m) (𝓝[≠] z) (𝓝 c) :=
    tendsto_nhds_of_meromorphicOrderAt_nonneg (hterm m) (horder m)
  choose c hc using hlim
  have hsum := tendsto_finsetSum Finset.univ (fun m _ => hc m)
  have hsum' : Tendsto (principalFiveTermResidueSum d ℓ p w y)
      (𝓝[≠] z) (𝓝 (∑ m : FiveTermIndex (principalA d), c m)) := by
    exact hsum
  exact hsum'.norm.isBoundedUnder_le
def principalFiveTermStripPolePosition (d : ℕ) (m k : ℤ) : ℂ :=
  (principalFiveTermLatticeArgument d m k +
    (m : ℝ) * principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ) : ℝ)
set_option maxHeartbeats 600000 in
lemma principalFiveTermStripPolePosition_injective (d : ℕ) (hd : 3 < d)
    (m : ℤ) : Function.Injective (principalFiveTermStripPolePosition d m) := by
  intro k l hkl
  have hδ : (principalRoot d ^ 3)⁻¹ - 1 ≠ 0 := by
    have hε : 1 < principalRoot d ^ 3 :=
      one_lt_principalRoot_pow_three d hd
    exact ne_of_lt (sub_neg.mpr ((inv_lt_one₀ (by positivity)).2 hε))
  have hr : principalFiveTermLatticeArgument d m k =
      principalFiveTermLatticeArgument d m l := by
    have h := congrArg Complex.re hkl
    simp only [principalFiveTermStripPolePosition, Complex.ofReal_re] at h
    linarith
  unfold principalFiveTermLatticeArgument at hr
  have hk : (k : ℝ) = (l : ℝ) := by
    apply (div_left_inj₀ hδ).mp at hr
    linarith
  exact_mod_cast hk
set_option maxHeartbeats 600000 in
lemma principalFiveTermIndex_range (d : ℕ) (hd : 3 < d)
    (m : FiveTermIndex (principalA d)) :
    0 ≤ (((m : ℕ) : ℤ)) ∧ (((m : ℕ) : ℤ)) < (d : ℤ) * ((d : ℤ) - 2) := by
  have hc := principalA_lowerLeft_pos d hd
  constructor
  · exact_mod_cast Nat.zero_le m.val
  · have hm' : (((m : ℕ) : ℤ)) < (((principalA d) 1 0).toNat : ℤ) := by
      exact_mod_cast m.isLt
    rw [Int.toNat_of_nonneg hc.le] at hm'
    simpa [coe_principalA] using hm'
set_option maxHeartbeats 600000 in
lemma tendsto_sub_mul_principalFiveTermResidueKernel_sub (d : ℕ) (hd : 3 < d)
    (ℓ : ℤ) (w : ℝ) (m k v₁ v₂ : ℤ) :
    Tendsto (fun z : ℂ => (z - principalFiveTermStripPolePosition d m k) *
      principalFiveTermResidueKernel d ℓ v₁ w
        (principalFiveTermLatticeArgument d v₁ v₂) m
        (z - (m : ℂ) * (principalRoot d : ℂ) ^ 3 / ((principalA d) 1 0 : ℂ)))
      (𝓝[≠] (principalFiveTermStripPolePosition d m k))
      (𝓝 (principalFiveTermKernelResidue d ℓ v₁ w
        (principalFiveTermLatticeArgument d v₁ v₂) m
        (principalFiveTermLatticeArgument d m k))) := by
  let c : ℂ := (m : ℂ) * (principalRoot d : ℂ) ^ 3 / ((principalA d) 1 0 : ℂ)
  let z₀ : ℂ := principalFiveTermLatticeArgument d m k
  have hp : principalFiveTermStripPolePosition d m k = z₀ + c := by
    dsimp [principalFiveTermStripPolePosition, z₀, c]
    push_cast
    ring
  have ht : Tendsto (fun z : ℂ => z - c)
      (𝓝[≠] (principalFiveTermStripPolePosition d m k)) (𝓝[≠] z₀) := by
    simpa only [hp, sub_eq_add_neg, add_neg_cancel_right] using
      SIC.tendsto_add_const_nhdsNE (-c) (principalFiveTermStripPolePosition d m k)
  have hr := (tendsto_sub_mul_principalFiveTermResidueKernel d hd ℓ w m k v₁ v₂).comp ht
  convert hr using 1
  funext z
  rw [hp]
  simp only [Function.comp_def]
  ring
def principalFiveTermWindowResidueFiber (d : ℕ) (a ℓ p : ℤ) (w y : ℝ)
    (m : FiveTermIndex (principalA d)) (s : ℂ) : ℂ :=
  ∑ mk ∈ principalFiveTermWindow d a with
    mk.1 = ((m : ℕ) : ℤ) ∧ principalFiveTermStripPolePosition d mk.1 mk.2 = s,
    principalFiveTermKernelResidue d ℓ p w y mk.1
      (principalFiveTermLatticeArgument d mk.1 mk.2)
set_option maxHeartbeats 600000 in
theorem principalFiveTermWindowResidueFiber_eq_of_pole (d : ℕ) (hd : 3 < d)
    (a ℓ p : ℤ) (w y : ℝ) (m : FiveTermIndex (principalA d)) (k : ℤ)
    (hmem : (((m : ℕ) : ℤ), k) ∈ principalFiveTermWindow d a) :
    principalFiveTermWindowResidueFiber d a ℓ p w y m
        (principalFiveTermStripPolePosition d ((m : ℕ) : ℤ) k) =
      principalFiveTermKernelResidue d ℓ p w y ((m : ℕ) : ℤ)
        (principalFiveTermLatticeArgument d ((m : ℕ) : ℤ) k) := by
  unfold principalFiveTermWindowResidueFiber
  rw [Finset.sum_filter]
  calc
    _ = if (((m : ℕ) : ℤ), k).1 = ((m : ℕ) : ℤ) ∧
          principalFiveTermStripPolePosition d (((m : ℕ) : ℤ), k).1
            (((m : ℕ) : ℤ), k).2 =
            principalFiveTermStripPolePosition d ((m : ℕ) : ℤ) k then
          principalFiveTermKernelResidue d ℓ p w y (((m : ℕ) : ℤ), k).1
            (principalFiveTermLatticeArgument d (((m : ℕ) : ℤ), k).1
              (((m : ℕ) : ℤ), k).2) else 0 := by
        apply Finset.sum_eq_single_of_mem (((m : ℕ) : ℤ), k) hmem
        intro mk hmk hne
        by_cases hp : mk.1 = ((m : ℕ) : ℤ) ∧
            principalFiveTermStripPolePosition d mk.1 mk.2 =
              principalFiveTermStripPolePosition d ((m : ℕ) : ℤ) k
        · have hk : mk.2 = k := by
            have hs : principalFiveTermStripPolePosition d ((m : ℕ) : ℤ) mk.2 =
                principalFiveTermStripPolePosition d ((m : ℕ) : ℤ) k := by
              simpa only [hp.1] using hp.2
            exact (principalFiveTermStripPolePosition_injective d hd ((m : ℕ) : ℤ)) hs
          exact (hne (Prod.ext hp.1 hk)).elim
        · simp [hp]
    _ = _ := by simp
set_option maxHeartbeats 600000 in
theorem principalFiveTermWindowResidueFiber_eq_zero (d : ℕ)
    (a ℓ p : ℤ) (w y : ℝ) (m : FiveTermIndex (principalA d)) (s : ℂ)
    (hnot : ∀ k : ℤ, s ≠ principalFiveTermStripPolePosition d ((m : ℕ) : ℤ) k) :
    principalFiveTermWindowResidueFiber d a ℓ p w y m s = 0 := by
  unfold principalFiveTermWindowResidueFiber
  rw [Finset.sum_filter]
  apply Finset.sum_eq_zero
  intro mk hmk
  have hn : ¬(mk.1 = ((m : ℕ) : ℤ) ∧
      principalFiveTermStripPolePosition d mk.1 mk.2 = s) := by
    rintro ⟨hm, hs⟩
    exact hnot mk.2 (hm ▸ hs.symm)
  simp [hn]
set_option maxHeartbeats 600000 in
private lemma principalFiveTerm_upper_segment_bound (d : ℕ) (hd : 3 < d)
    (ℓ p m : ℤ) (w y a b s : ℝ)
    (hRate : (principalRoot d ^ 3)⁻¹ < principalFiveTermUpperRate d ℓ w) :
    ∃ g : ℝ → ℝ, Tendsto g atTop (𝓝 0) ∧
      ∀ᶠ Y : ℝ in atTop, ∀ t ∈ uIcc a b,
        ‖principalFiveTermResidueKernel d ℓ p w y m
          ((t : ℂ) + Y * I - (s : ℂ))‖ ≤ g Y := by
  obtain ⟨C, κ, R, hκ, hbound⟩ :=
    exists_norm_principalFiveTermResidueKernel_upper d hd ℓ p m w y 1 hRate
  simpa using
    (exists_horizontal_segment_bound_of_sector
      (principalFiveTermResidueKernel d ℓ p w y m) a b s 1 C κ R
      (by norm_num) hκ (by simpa only [one_mul] using hbound))
set_option maxHeartbeats 600000 in
private lemma principalFiveTerm_lower_segment_bound (d : ℕ) (hd : 3 < d)
    (ℓ p m : ℤ) (w y a b s : ℝ)
    (hRate : principalFiveTermLowerRate d ℓ p w y < 0) :
    ∃ g : ℝ → ℝ, Tendsto g atTop (𝓝 0) ∧
      ∀ᶠ Y : ℝ in atTop, ∀ t ∈ uIcc a b,
        ‖principalFiveTermResidueKernel d ℓ p w y m
          ((t : ℂ) + (-Y) * I - (s : ℂ))‖ ≤ g Y := by
  obtain ⟨C, κ, R, hκ, hbound⟩ :=
    exists_norm_principalFiveTermResidueKernel_lower d hd ℓ p m w y 1 hRate
  simpa using
    (exists_horizontal_segment_bound_of_sector
      (principalFiveTermResidueKernel d ℓ p w y m) a b s (-1) C κ R
      (by norm_num) hκ (by simpa only [neg_one_mul, one_mul] using hbound))
set_option maxHeartbeats 600000 in
lemma tendsto_intervalIntegral_principalFiveTermResidueSum_upper (d : ℕ) (hd : 3 < d)
    (ℓ p : ℤ) (w y a b : ℝ)
    (hupper : (principalRoot d ^ 3)⁻¹ < principalFiveTermUpperRate d ℓ w) :
    Tendsto (fun Y : ℝ => ∫ t : ℝ in a..b,
      principalFiveTermResidueSum d ℓ p w y ((t : ℂ) + Y * I)) atTop (𝓝 0) := by
  let F (m : FiveTermIndex (principalA d)) (t Y : ℝ) :=
    principalFiveTermResidueKernel d ℓ p w y ((m : ℕ) : ℤ)
      ((t : ℂ) + Y * I - ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 /
        ((principalA d) 1 0 : ℂ))
  have h (m : FiveTermIndex (principalA d)) :
      ∃ g : ℝ → ℝ, Tendsto g atTop (𝓝 0) ∧
        ∀ᶠ Y : ℝ in atTop, ∀ t ∈ uIcc a b, ‖F m t Y‖ ≤ g Y := by
    let s : ℝ := ((m : ℕ) : ℝ) * principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ)
    obtain ⟨g, hg, hb⟩ := principalFiveTerm_upper_segment_bound d hd ℓ p
      ((m : ℕ) : ℤ) w y a b s hupper
    refine ⟨g, hg, ?_⟩
    have hc : ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 /
        ((principalA d) 1 0 : ℂ) = (s : ℂ) := by norm_cast
    simpa only [F, hc] using hb
  change Tendsto (fun Y : ℝ => ∫ t : ℝ in a..b, ∑ m, F m t Y) atTop (𝓝 0)
  exact tendsto_intervalIntegral_sum_of_bounds F a b h
set_option maxHeartbeats 600000 in
lemma tendsto_intervalIntegral_principalFiveTermResidueSum_lower (d : ℕ) (hd : 3 < d)
    (ℓ p : ℤ) (w y a b : ℝ)
    (hlower : principalFiveTermLowerRate d ℓ p w y < 0) :
    Tendsto (fun Y : ℝ => ∫ t : ℝ in a..b,
      principalFiveTermResidueSum d ℓ p w y ((t : ℂ) + (-Y) * I)) atTop (𝓝 0) := by
  let F (m : FiveTermIndex (principalA d)) (t Y : ℝ) :=
    principalFiveTermResidueKernel d ℓ p w y ((m : ℕ) : ℤ)
      ((t : ℂ) + (-Y) * I - ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 /
        ((principalA d) 1 0 : ℂ))
  have h (m : FiveTermIndex (principalA d)) :
      ∃ g : ℝ → ℝ, Tendsto g atTop (𝓝 0) ∧
        ∀ᶠ Y : ℝ in atTop, ∀ t ∈ uIcc a b, ‖F m t Y‖ ≤ g Y := by
    let s : ℝ := ((m : ℕ) : ℝ) * principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ)
    obtain ⟨g, hg, hb⟩ := principalFiveTerm_lower_segment_bound d hd ℓ p
      ((m : ℕ) : ℤ) w y a b s hlower
    refine ⟨g, hg, ?_⟩
    have hc : ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 /
        ((principalA d) 1 0 : ℂ) = (s : ℂ) := by norm_cast
    simpa only [F, hc] using hb
  change Tendsto (fun Y : ℝ => ∫ t : ℝ in a..b, ∑ m, F m t Y) atTop (𝓝 0)
  exact tendsto_intervalIntegral_sum_of_bounds F a b h
set_option maxHeartbeats 600000 in
private lemma principalFiveTerm_strip_shift_real (d : ℕ) (hd : 3 < d)
    (m m' M : ℤ)
    (hm : m + (principalA d) 0 0 - M * (principalA d) 1 0 = m' + 1)
    (x : ℝ) :
    x + (principalRoot d ^ 3 - 1) / ((principalA d) 1 0 : ℝ) -
        (m : ℝ) * principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ) =
      x - (m' : ℝ) * principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ) +
        (((principalA d) 0 0 - M * (principalA d) 1 0 : ℤ) : ℝ) * principalRoot d +
          (((principalA d) 0 1 + M * ((d : ℤ) - 1) : ℤ) : ℝ) := by
  have hcoord : x + (principalRoot d ^ 3 - 1) / ((principalA d) 1 0 : ℝ) -
      (m : ℝ) * principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ) =
      (x - (m' : ℝ) * principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ)) +
        (((principalA d) 0 0 : ℝ) * principalRoot d + ((principalA d) 0 1 : ℝ)) -
          M * principalRoot d ^ 3 := by
    exact_mod_cast (principalFiveTermShift_coordinate d hd m m' M hm (x : ℂ))
  have hε := principalRoot_pow_three_eq d hd
  have hc : ((principalA d) 1 0 : ℝ) = (d : ℝ) * ((d : ℝ) - 2) := by
    simp [coe_principalA]
  push_cast
  linear_combination hcoord - (M : ℝ) * hε +
    (M : ℝ) * principalRoot d * hc
set_option maxHeartbeats 600000 in
private lemma principalFiveTerm_strip_pole_shift_algebra (ε c ρ a b d m m' M k : ℝ)
    (hε0 : ε ≠ 0) (hδ : ε⁻¹ - 1 ≠ 0)
    (hρ : a * ρ + b = ρ * ε)
    (hε : ε = c * ρ + 1 - d)
    (hm : m + a - M * c = m' + 1) :
    (m * ρ + k) / (ε⁻¹ - 1) =
      (m' * ρ + (k + b + M * d)) / (ε⁻¹ - 1) +
        (a - M * c) * ρ + b + M * (d - 1) := by
  have hshift : (a - M * c) * ρ + b + M * (d - 1) = (ρ - M) * ε := by
    have hεM := congrArg (fun t : ℝ => M * t) hε
    nlinarith [hρ, hεM]
  have hmρ := congrArg (fun t : ℝ => t * ρ) hm
  have hεM := congrArg (fun t : ℝ => M * t) hε
  have hδs : (ε⁻¹ - 1) * ((a - M * c) * ρ + b + M * (d - 1)) =
      (m - m') * ρ - b - M * d := by
    rw [hshift]
    have hbasic : (ε⁻¹ - 1) * ((ρ - M) * ε) = (1 - ε) * (ρ - M) := by
      field_simp [hε0]
    rw [hbasic]
    nlinarith [hρ, hεM, hmρ]
  apply (div_eq_iff hδ).2
  calc
    m * ρ + k = m' * ρ + (k + b + M * d) +
        (ε⁻¹ - 1) * ((a - M * c) * ρ + b + M * (d - 1)) := by
      rw [hδs]
      ring
    _ = ((m' * ρ + (k + b + M * d)) / (ε⁻¹ - 1)) * (ε⁻¹ - 1) +
        ((a - M * c) * ρ + b + M * (d - 1)) * (ε⁻¹ - 1) := by
      rw [div_mul_cancel₀ _ hδ]
      ring
    _ = _ := by ring
set_option maxHeartbeats 600000 in
private lemma principalFiveTerm_strip_latticeArgument_shift (d : ℕ) (hd : 3 < d)
    (m m' M k : ℤ)
    (hm : m + (principalA d) 0 0 - M * (principalA d) 1 0 = m' + 1) :
    principalFiveTermLatticeArgument d m k =
      principalFiveTermLatticeArgument d m'
        (k + (principalA d) 0 1 + M * d) +
        (((principalA d) 0 0 - M * (principalA d) 1 0 : ℤ) : ℝ) * principalRoot d +
          (((principalA d) 0 1 + M * ((d : ℤ) - 1) : ℤ) : ℝ) := by
  have hε0 : principalRoot d ^ 3 ≠ 0 := (pow_pos (principalRoot_pos d hd) 3).ne'
  have hδ : (principalRoot d ^ 3)⁻¹ - 1 ≠ 0 := by
    have hε : 1 < principalRoot d ^ 3 :=
      one_lt_principalRoot_pow_three d hd
    exact ne_of_lt (sub_neg.mpr ((inv_lt_one₀ (by positivity)).2 hε))
  have hmR : (m : ℝ) + ((principalA d) 0 0 : ℝ) -
      (M : ℝ) * ((principalA d) 1 0 : ℝ) = (m' : ℝ) + 1 := by
    exact_mod_cast hm
  have h := principalFiveTerm_strip_pole_shift_algebra (principalRoot d ^ 3)
    ((principalA d) 1 0 : ℝ) (principalRoot d) ((principalA d) 0 0 : ℝ)
    ((principalA d) 0 1 : ℝ) d m m' M k hε0 hδ
    (principalA_numerator_principalRoot d hd) (eps_linear d hd).symm hmR
  simp only [principalFiveTermLatticeArgument]
  push_cast
  convert h using 1
  ring
set_option maxHeartbeats 600000 in
lemma principalFiveTerm_strip_right_crossing (d : ℕ) (hd : 3 < d)
    (v₁ v₂ : ℤ) (x : ℝ)
    (hreg : ∀ m : FiveTermIndex (principalA d),
      IsPrincipalFiveTermResidueCrossing d ((m : ℕ) : ℤ)
        (principalFiveTermLatticeArgument d v₁ v₂)
        (x - ((m : ℕ) : ℝ) * principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ)))
    (m : FiveTermIndex (principalA d)) :
    IsPrincipalFiveTermResidueCrossing d ((m : ℕ) : ℤ)
      (principalFiveTermLatticeArgument d v₁ v₂)
      (x + (principalRoot d ^ 3 - 1) / ((principalA d) 1 0 : ℝ) -
        ((m : ℕ) : ℝ) * principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ)) := by
  let m' := principalFiveTermReindex d hd m
  obtain ⟨M, hm⟩ := principalFiveTermReindex_exists_quotient d hd m
  let K : ℤ := (principalA d) 0 0 - M * (principalA d) 1 0
  let L : ℤ := (principalA d) 0 1 + M * ((d : ℤ) - 1)
  let xl := x - ((m' : ℕ) : ℝ) * principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ)
  let xr := x + (principalRoot d ^ 3 - 1) / ((principalA d) 1 0 : ℝ) -
    ((m : ℕ) : ℝ) * principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ)
  have hshift : xr = xl + (K : ℝ) * principalRoot d + L := by
    convert principalFiveTerm_strip_shift_real d hd
      ((m : ℕ) : ℤ) ((m' : ℕ) : ℤ) M hm x using 1
  have hleft := hreg m'
  refine ⟨?_, ?_⟩
  · simpa only [xr, xl, hshift] using
      IsRegularPeriodLatticeCrossing.add_int_mul_add_int (principalRoot d)
        (principalFiveTermLatticeArgument d v₁ v₂) xl K L hleft.lattice
  · intro k hk
    have harg := principalFiveTerm_strip_latticeArgument_shift d hd
      ((m : ℕ) : ℤ) ((m' : ℕ) : ℤ) M k hm
    have hleftEq : xl = principalFiveTermLatticeArgument d ((m' : ℕ) : ℤ)
        (k + (principalA d) 0 1 + M * d) := by
      dsimp [xr, xl, K, L] at hshift hk
      linarith [harg]
    exact hleft.pole _ hleftEq
end SIC
end
end

section
noncomputable section
open Complex Filter MeasureTheory
open scoped Topology
namespace SIC
def principalFiveTermShiftedParameter (d : ℕ) (y : ℝ) : ℝ :=
  y + (((principalA d) 0 0 : ℝ) * principalRoot d ^ 3 - 1) / ((principalA d) 1 0 : ℝ)
set_option maxHeartbeats 600000 in
theorem principalFiveTermShiftedParameter_eq (d : ℕ) (hd : 3 < d) (y : ℝ) :
    (principalFiveTermShiftedParameter d y : ℂ) =
      (y : ℂ) + (((principalA d) 0 0 : ℂ) * (principalRoot d : ℂ) + ((principalA d) 0 1 : ℂ)) := by
  have hc : ((principalA d) 1 0 : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (principalA_lowerLeft_pos d hd))
  have hJ : ((principalA d) 1 0 : ℝ) * principalRoot d +
      ((principalA d) 1 1 : ℝ) = principalRoot d ^ 3 := by
    simpa [principalJacobiFactor, coe_principalA] using
      principalJacobiFactor_eq_principalRoot_pow_three d hd
  have hdet : ((principalA d) 0 0 : ℝ) * ((principalA d) 1 1 : ℝ) -
      ((principalA d) 0 1 : ℝ) * ((principalA d) 1 0 : ℝ) = 1 := by
    simp [coe_principalA]
    ring
  have hreal : (((principalA d) 0 0 : ℝ) * principalRoot d ^ 3 - 1) /
      ((principalA d) 1 0 : ℝ) =
      ((principalA d) 0 0 : ℝ) * principalRoot d + ((principalA d) 0 1 : ℝ) := by
    apply (div_eq_iff hc).2
    linear_combination -((principalA d) 0 0 : ℝ) * hJ + hdet
  simp only [principalFiveTermShiftedParameter, hreal]
  push_cast
  ring
set_option maxHeartbeats 600000 in
theorem principalFiveTermDifferenceKernel_eventuallyEq (d : ℕ) (hd : 3 < d)
    (ℓ p : ℤ) (w y : ℝ) (m : ℤ) (z : ℂ) :
    principalFiveTermDifferenceKernel d ℓ p w y m =ᶠ[𝓝[≠] z]
      (fun ζ => (1 - Complex.exp (2 * Real.pi * I * ((y : ℂ) + p * (principalRoot d : ℂ)))) *
        principalFiveTermKernel d ℓ (p - (principalA d) 0 0) w
          (principalFiveTermShiftedParameter d y) m ζ) := by
  have ht : Tendsto (fun ζ : ℂ => ζ + (y : ℂ)) (𝓝[≠] z) (𝓝[≠] (z + y)) := by
    simpa only [Function.id_def] using
      ((hasDerivAt_id z).add_const (y : ℂ)).tendsto_nhdsNE one_ne_zero
  have hshift := (principalFaddeev_add_lattice_eventuallyEq d hd
    (m + p - (principalA d) 0 0) 0 ((principalA d) 0 0) ((principalA d) 0 1)
    (z + y)).comp_tendsto ht
  filter_upwards [hshift] with ζ hζ
  have hden : principalFaddeev d
      (m + p - (principalA d) 0 0) 0
      (ζ + (principalFiveTermShiftedParameter d y : ℂ)) =
      principalFaddeev d (m + p) 1 (ζ + y) := by
    convert hζ using 1 <;>
      simp [principalFiveTermShiftedParameter_eq d hd y] <;> ring_nf
  simp only [principalFiveTermDifferenceKernel, principalFiveTermKernel]
  rw [show m + (p - (principalA d) 0 0) = m + p - (principalA d) 0 0 by omega,
    ← hden]
  ring
set_option maxHeartbeats 600000 in
theorem ae_principalFiveTermDifferenceSum_eq (d : ℕ) (hd : 3 < d) (ℓ p : ℤ) (w y x : ℝ) :
    ∀ᵐ t : ℝ,
      principalFiveTermDifferenceSum d ℓ p w y ((x : ℂ) + t * I) =
        (1 - Complex.exp (2 * Real.pi * I * ((y : ℂ) + p * (principalRoot d : ℂ)))) *
          ∑ m : FiveTermIndex (principalA d),
            principalFiveTermKernel d ℓ (p - (principalA d) 0 0) w
              (principalFiveTermShiftedParameter d y) ((m : ℕ) : ℤ)
              (((x - ((m : ℕ) : ℝ) * principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ) : ℝ) : ℂ) +
                t * I) := by
  have h_each (m : FiveTermIndex (principalA d)) :
      ∀ᵐ t : ℝ, principalFiveTermDifferenceKernel d ℓ p w y ((m : ℕ) : ℤ)
          (((x : ℂ) + t * I) -
            ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 / ((principalA d) 1 0 : ℂ)) =
        (1 - Complex.exp (2 * Real.pi * I * ((y : ℂ) + p * (principalRoot d : ℂ)))) *
          principalFiveTermKernel d ℓ (p - (principalA d) 0 0) w
            (principalFiveTermShiftedParameter d y) ((m : ℕ) : ℤ)
            (((x - ((m : ℕ) : ℝ) * principalRoot d ^ 3 /
              ((principalA d) 1 0 : ℝ) : ℝ) : ℂ) + t * I) := by
    have h := ae_eq_comp_affine_of_forall_eventuallyEq_nhdsNE
      (fun z => principalFiveTermDifferenceKernel_eventuallyEq d hd ℓ p w y
        ((m : ℕ) : ℤ) z) I
      (x - ((m : ℕ) : ℝ) * principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ)) I_ne_zero
    filter_upwards [h] with t ht
    convert ht using 1 <;> push_cast <;> ring_nf
  filter_upwards [Filter.eventually_all.mpr h_each] with t ht
  simp only [principalFiveTermDifferenceSum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  exact ht m
set_option maxHeartbeats 600000 in
theorem principalFiveTermLowerRate_shifted (d : ℕ) (hd : 3 < d)
    (ℓ p : ℤ) (w y : ℝ) :
    principalFiveTermLowerRate d ℓ (p - (principalA d) 0 0) w
        (principalFiveTermShiftedParameter d y) =
      principalFiveTermLowerRate d ℓ p w y - 1 / principalRoot d ^ 3 := by
  have hε : principalRoot d ^ 3 ≠ 0 :=
    ne_of_gt (pow_pos (principalRoot_pos d hd) _)
  have hc : ((principalA d) 1 0 : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (principalA_lowerLeft_pos d hd))
  have hentry : ((principalA d) 1 0 : ℝ) = (d : ℝ) * ((d : ℝ) - 2) := by
    simp [coe_principalA]
  have hcore (a c e l q w y : ℝ) (hc : c ≠ 0) (he : e ≠ 0) :
      c * (w + (y + (a * e - 1) / c)) / e + l + (q - a) - 1 =
        c * (w + y) / e + l + q - 1 - 1 / e := by
    field_simp [hc, he]
    ring
  simpa only [principalFiveTermLowerRate, principalFiveTermShiftedParameter,
    Int.cast_sub, hentry] using
    hcore (((principalA d) 0 0 : ℤ) : ℝ) ((principalA d) 1 0 : ℝ)
      (principalRoot d ^ 3) ℓ p w y hc hε
set_option maxHeartbeats 600000 in
theorem not_isPeriodLatticePoint_shiftedParameter (d : ℕ) (hd : 3 < d)
    (v₁ v₂ : ℤ) (hv : principalFiveTermCharacteristicResidue d v₁ v₂ ≠ 0) :
    ¬ IsPeriodLatticePoint (principalRoot d : ℂ)
      (principalFiveTermShiftedParameter d (principalFiveTermLatticeArgument d v₁ v₂) : ℂ) := by
  rw [principalFiveTermShiftedParameter_eq d hd, ← add_assoc,
    isPeriodLatticePoint_add_int_mul_add_int_iff]
  exact (not_isPeriodLatticePoint_latticeArgument_iff d hd v₁ v₂).2 hv
set_option maxHeartbeats 600000 in
private theorem not_isPeriodLatticePoint_shiftedSum (d : ℕ) (hd : 3 < d)
    (u₁ u₂ v₁ v₂ : ℤ)
    (huv : principalFiveTermCharacteristicResidue d (u₁ + v₁) (u₂ + v₂) ≠ 0) :
    ¬ IsPeriodLatticePoint (principalRoot d : ℂ)
      ((principalFiveTermLatticeArgument d u₁ u₂ : ℂ) +
        (principalFiveTermShiftedParameter d (principalFiveTermLatticeArgument d v₁ v₂) : ℂ)) := by
  rw [principalFiveTermShiftedParameter_eq d hd]
  simp only [← add_assoc, ← Complex.ofReal_add,
    ← principalFiveTermLatticeArgument_add d u₁ u₂ v₁ v₂,
    isPeriodLatticePoint_add_int_mul_add_int_iff]
  exact (not_isPeriodLatticePoint_latticeArgument_iff d hd
    (u₁ + v₁) (u₂ + v₂)).2 huv
set_option maxHeartbeats 600000 in
theorem integral_principalFiveTermDifferenceSum_eq
    (d : ℕ) (hd : 3 < d) (ℓ p : ℤ) (w y x : ℝ)
    (hInt : ∀ m : FiveTermIndex (principalA d),
      Integrable (fun t : ℝ =>
        principalFiveTermKernel d ℓ (p - (principalA d) 0 0) w
          (principalFiveTermShiftedParameter d y) ((m : ℕ) : ℤ)
          (((x - ((m : ℕ) : ℝ) * principalRoot d ^ 3 /
            ((principalA d) 1 0 : ℝ) : ℝ) : ℂ) + t * I))) :
    (∫ t : ℝ, principalFiveTermDifferenceSum d ℓ p w y ((x : ℂ) + t * I) * I) =
      (1 - Complex.exp (2 * Real.pi * I * ((y : ℂ) + p * (principalRoot d : ℂ)))) *
        principalFiveTermIntegralSum d ℓ (p - (principalA d) 0 0) w
          (principalFiveTermShiftedParameter d y)
          (fun m => x - ((m : ℕ) : ℝ) * principalRoot d ^ 3 /
            ((principalA d) 1 0 : ℝ)) := by
  have hAE := ae_principalFiveTermDifferenceSum_eq d hd ℓ p w y x
  calc
    _ = ∫ t : ℝ,
        ((1 - Complex.exp (2 * Real.pi * I * ((y : ℂ) + p * (principalRoot d : ℂ)))) *
          ∑ m : FiveTermIndex (principalA d),
            principalFiveTermKernel d ℓ (p - (principalA d) 0 0) w
              (principalFiveTermShiftedParameter d y) ((m : ℕ) : ℤ)
              (((x - ((m : ℕ) : ℝ) * principalRoot d ^ 3 /
                ((principalA d) 1 0 : ℝ) : ℝ) : ℂ) + t * I)) * I :=
      integral_congr_ae (hAE.mono fun t ht => congrArg (· * I) ht)
    _ = _ := by
      rw [integral_mul_const, integral_const_mul,
        MeasureTheory.integral_finsetSum Finset.univ (by intro m hm; exact hInt m)]
      rw [principalFiveTermIntegralSum_def, mul_assoc, Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro m hm
      ring
set_option maxHeartbeats 600000 in
theorem principalFiveTermLowerRate_shifted_neg (d : ℕ) (hd : 3 < d)
    (ℓ p : ℤ) (w y : ℝ) (hlower : principalFiveTermLowerRate d ℓ p w y < 0) :
    principalFiveTermLowerRate d ℓ (p - (principalA d) 0 0) w
      (principalFiveTermShiftedParameter d y) < 0 := by
  rw [principalFiveTermLowerRate_shifted d hd]
  have hε : 0 < principalRoot d ^ 3 := pow_pos (principalRoot_pos d hd) _
  have : 0 < 1 / principalRoot d ^ 3 := one_div_pos.mpr hε
  linarith
set_option maxHeartbeats 600000 in
private theorem principalFaddeev_add_principalMatrixShift
    (d : ℕ) (hd : 3 < d) (m : ℤ) (z : ℂ)
    (hz : ¬ IsPeriodLatticePoint (principalRoot d : ℂ) z) :
    principalFaddeev d (m - (principalA d) 0 0) 0
        (z + (((principalA d) 0 0 : ℂ) * (principalRoot d : ℂ) +
          ((principalA d) 0 1 : ℂ))) =
      principalFaddeev d m 1 z := by
  have h := principalFaddeev_add_lattice_of_notMem d hd
    (m - (principalA d) 0 0) 0 ((principalA d) 0 0) ((principalA d) 0 1) z hz
  convert h using 1
  all_goals simp [coe_principalA]
  all_goals ring_nf
set_option maxHeartbeats 600000 in
private theorem principalFaddeev_lattice_indices_one
    (d : ℕ) (hd : 3 < d) (u₁ u₂ : ℤ)
    (hu : principalFiveTermCharacteristicResidue d u₁ u₂ ≠ 0) :
    principalFaddeev d (u₁ + 1) 1 (principalFiveTermLatticeArgument d u₁ u₂) =
      principalFaddeev d u₁ 0 (principalFiveTermLatticeArgument d u₁ u₂) := by
  have hz := (not_isPeriodLatticePoint_latticeArgument_iff d hd u₁ u₂).2 hu
  have hshift := etaMultiplier_mul_principalFaddeevContinued_indices_add
    d hd u₁ u₂ 1
  have hbase := etaMultiplier_mul_principalFaddeevContinued_indices_add
    d hd u₁ u₂ 0
  rw [principalFaddeevContinued_eq_of_notMem d hd _ _ _ hz] at hshift hbase
  simp only [principalDilogEMinus_of_ne_zero d hd hu, ite_self] at hshift hbase
  exact mul_left_cancel₀ (etaMultiplier_ne_zero (principalA d))
    (hshift.trans (by simpa only [add_zero] using hbase.symm))
set_option maxHeartbeats 600000 in
private theorem principalFiveTerm_factor_div_product (d : ℕ) (hd : 3 < d)
    (v₁ v₂ : ℤ) (hv : principalFiveTermCharacteristicResidue d v₁ v₂ ≠ 0) :
    (1 - Complex.exp (2 * Real.pi * I *
      ((principalFiveTermLatticeArgument d v₁ v₂ : ℂ) + v₁ * (principalRoot d : ℂ)))) /
        principalFaddeev d v₁ 1 (principalFiveTermLatticeArgument d v₁ v₂) =
      1 / principalFaddeev d v₁ 0
        (principalFiveTermLatticeArgument d v₁ v₂) := by
  have hz := (not_isPeriodLatticePoint_latticeArgument_iff d hd v₁ v₂).2 hv
  have hreg := (principalFaddeevGammaRegular_of_notMem d hd
    (v₁ + 1) 1 _ hz).last
  have hgamma : barnesDoubleGammaInv
      (-((principalFiveTermLatticeArgument d v₁ v₂ : ℂ) + v₁ * (principalRoot d : ℂ)))
      1 (principalRoot d) ≠ 0 := by
    convert hreg using 1
    all_goals push_cast
    all_goals ring_nf
  have hshift := principalFaddeev_index_add_one_left d hd v₁ 1
    (principalFiveTermLatticeArgument d v₁ v₂) hgamma
  have hdiag := principalFaddeev_lattice_indices_one d hd v₁ v₂ hv
  rw [← hdiag]
  apply (div_eq_div_iff
    (principalFaddeev_ne_zero_of_notMem d hd v₁ 1 _ hz)
    (principalFaddeev_ne_zero_of_notMem d hd (v₁ + 1) 1 _ hz)).2
  simpa [mul_comm] using hshift
set_option maxHeartbeats 600000 in
private theorem principalFaddeev_shifted_latticeArgument
    (d : ℕ) (hd : 3 < d) (m u₁ u₂ : ℤ)
    (hu : principalFiveTermCharacteristicResidue d u₁ u₂ ≠ 0) :
    principalFaddeev d (m - (principalA d) 0 0) 0
        (principalFiveTermShiftedParameter d (principalFiveTermLatticeArgument d u₁ u₂)) =
      principalFaddeev d m 1 (principalFiveTermLatticeArgument d u₁ u₂) := by
  rw [principalFiveTermShiftedParameter_eq d hd]
  exact principalFaddeev_add_principalMatrixShift d hd m _
    ((not_isPeriodLatticePoint_latticeArgument_iff d hd u₁ u₂).2 hu)
set_option maxHeartbeats 600000 in
private theorem principalFaddeev_shifted_latticeSum
    (d : ℕ) (hd : 3 < d) (u₁ u₂ v₁ v₂ : ℤ)
    (huv : principalFiveTermCharacteristicResidue d (u₁ + v₁) (u₂ + v₂) ≠ 0) :
    principalFaddeev d ((v₁ - (principalA d) 0 0) + (u₁ + 1)) 0
        ((principalFiveTermLatticeArgument d u₁ u₂ : ℂ) +
          (principalFiveTermShiftedParameter d (principalFiveTermLatticeArgument d v₁ v₂) : ℂ)) =
      principalFaddeev d (u₁ + v₁ + 1) 1
        (principalFiveTermLatticeArgument d (u₁ + v₁) (u₂ + v₂)) := by
  have harg : (principalFiveTermLatticeArgument d u₁ u₂ : ℂ) +
      (principalFiveTermShiftedParameter d (principalFiveTermLatticeArgument d v₁ v₂) : ℂ) =
      (principalFiveTermLatticeArgument d (u₁ + v₁) (u₂ + v₂) : ℂ) +
        (((principalA d) 0 0 : ℂ) * (principalRoot d : ℂ) + ((principalA d) 0 1 : ℂ)) := by
    rw [principalFiveTermShiftedParameter_eq d hd]
    simp only [← add_assoc, ← Complex.ofReal_add,
      ← principalFiveTermLatticeArgument_add d u₁ u₂ v₁ v₂]
  rw [harg]
  simpa only [show (v₁ - (principalA d) 0 0) + (u₁ + 1) =
    u₁ + v₁ + 1 - (principalA d) 0 0 by omega] using
    (principalFaddeev_add_principalMatrixShift d hd (u₁ + v₁ + 1) _
      ((not_isPeriodLatticePoint_latticeArgument_iff d hd _ _).2 huv))
set_option maxHeartbeats 600000 in
private theorem closedForm_shifted_eq_products
    (d : ℕ) (hd : 3 < d) (u₁ u₂ v₁ v₂ : ℤ)
    (hu0 : principalFiveTermCharacteristicResidue d u₁ u₂ ≠ 0)
    (hv0 : principalFiveTermCharacteristicResidue d v₁ v₂ ≠ 0)
    (huv0 : principalFiveTermCharacteristicResidue d (u₁ + v₁) (u₂ + v₂) ≠ 0) :
    (1 - Complex.exp (2 * Real.pi * I *
        ((principalFiveTermLatticeArgument d v₁ v₂ : ℂ) + v₁ * (principalRoot d : ℂ)))) *
      principalFiveTermClosedForm d (u₁ + 1) (v₁ - (principalA d) 0 0)
        (principalFiveTermLatticeArgument d u₁ u₂)
        (principalFiveTermShiftedParameter d (principalFiveTermLatticeArgument d v₁ v₂)) =
      (Real.sqrt (principalRoot d ^ 3) : ℂ) / etaMultiplier (principalA d) *
        (principalFaddeev d (u₁ + v₁) 0
          (principalFiveTermLatticeArgument d (u₁ + v₁) (u₂ + v₂)) /
          (principalFaddeev d v₁ 0 (principalFiveTermLatticeArgument d v₁ v₂) *
            principalFaddeev d u₁ 0 (principalFiveTermLatticeArgument d u₁ u₂))) := by
  rw [principalFiveTermClosedForm_eq_etaMultiplier d hd,
    principalFaddeev_shifted_latticeSum d hd u₁ u₂ v₁ v₂ huv0,
    principalFaddeev_shifted_latticeArgument d hd v₁ v₁ v₂ hv0,
    principalFaddeev_lattice_indices_one d hd (u₁ + v₁) (u₂ + v₂) huv0,
    principalFaddeev_lattice_indices_one d hd u₁ u₂ hu0]
  exact FiniteFiveTerm.closedForm_algebra _ _ _ _ _ _ _
    (principalFiveTerm_factor_div_product d hd v₁ v₂ hv0)
set_option maxHeartbeats 600000 in
theorem principalFiveTermClosedForm_shifted_eq (d : ℕ) (hd : 3 < d) (u₁ u₂ v₁ v₂ : ℤ)
    (hu0 : principalFiveTermCharacteristicResidue d u₁ u₂ ≠ 0)
    (hv0 : principalFiveTermCharacteristicResidue d v₁ v₂ ≠ 0)
    (huv0 : principalFiveTermCharacteristicResidue d (u₁ + v₁) (u₂ + v₂) ≠ 0) :
    (1 - Complex.exp (2 * Real.pi * I *
        ((principalFiveTermLatticeArgument d v₁ v₂ : ℂ) + v₁ * (principalRoot d : ℂ)))) *
      principalFiveTermClosedForm d (u₁ + 1) (v₁ - (principalA d) 0 0)
        (principalFiveTermLatticeArgument d u₁ u₂)
        (principalFiveTermShiftedParameter d (principalFiveTermLatticeArgument d v₁ v₂)) =
      (Real.sqrt (principalRoot d ^ 3) : ℂ) *
        principalDilogE d (principalFiveTermCharacteristicResidue d (u₁ + v₁) (u₂ + v₂)) /
          (principalDilogE d (principalFiveTermCharacteristicResidue d u₁ u₂) *
            principalDilogE d (principalFiveTermCharacteristicResidue d v₁ v₂)) := by
  have hμ := etaMultiplier_ne_zero (principalA d)
  have huF := principalFaddeev_ne_zero_of_notMem d hd u₁ 0 _
    ((not_isPeriodLatticePoint_latticeArgument_iff d hd _ _).2 hu0)
  have hvF := principalFaddeev_ne_zero_of_notMem d hd v₁ 0 _
    ((not_isPeriodLatticePoint_latticeArgument_iff d hd _ _).2 hv0)
  calc
    _ = (Real.sqrt (principalRoot d ^ 3) : ℂ) / etaMultiplier (principalA d) *
        (principalFaddeev d (u₁ + v₁) 0
          (principalFiveTermLatticeArgument d (u₁ + v₁) (u₂ + v₂)) /
          (principalFaddeev d v₁ 0 (principalFiveTermLatticeArgument d v₁ v₂) *
            principalFaddeev d u₁ 0 (principalFiveTermLatticeArgument d u₁ u₂))) :=
      closedForm_shifted_eq_products d hd u₁ u₂ v₁ v₂ hu0 hv0 huv0
    _ = _ := by
      rw [principalDilogE_characteristicResidue d hd u₁ u₂ hu0,
        principalDilogE_characteristicResidue d hd v₁ v₂ hv0,
        principalDilogE_characteristicResidue d hd
          (u₁ + v₁) (u₂ + v₂) huv0]
      field_simp [hμ, huF, hvF]
set_option maxHeartbeats 600000 in
theorem principalFiveTerm_shifted_factor_ne_zero
    (d : ℕ) (hd : 3 < d) (v₁ v₂ : ℤ)
    (hv : principalFiveTermCharacteristicResidue d v₁ v₂ ≠ 0) :
    (1 : ℂ) - Complex.exp (2 * Real.pi * I *
      ((principalFiveTermLatticeArgument d v₁ v₂ : ℂ) +
        v₁ * (principalRoot d : ℂ))) ≠ 0 := by
  have hlat : SigmaSLatticeFree (principalRoot d)
      (principalFiveTermLatticeArgument d v₁ v₂) :=
    (sigmaSLatticeFree_iff_not_isPeriodLatticePoint _ _).2
      ((not_isPeriodLatticePoint_latticeArgument_iff d hd v₁ v₂).2 hv)
  exact hlat.one_sub_exp_ne_zero v₁
set_option maxHeartbeats 600000 in
private theorem principalFiveTerm_shifted_sum_origin (d : ℕ) (hd : 3 < d)
    (u₁ u₂ v₁ v₂ : ℤ)
    (h₁ : u₁ + v₁ = (principalA d) 0 0 - 1)
    (h₂ : u₂ + v₂ = (principalA d) 0 1) :
    (principalFiveTermLatticeArgument d u₁ u₂ : ℂ) +
      (principalFiveTermShiftedParameter d
        (principalFiveTermLatticeArgument d v₁ v₂) : ℂ) = 0 := by
  have hε : principalRoot d ^ 3 ≠ 0 :=
    ne_of_gt (pow_pos (principalRoot_pos d hd) _)
  have hρ : principalRoot d ≠ 0 := (principalRoot_pos d hd).ne'
  have hε' : (principalRoot d ^ 3)⁻¹ - 1 ≠ 0 := by
    have h := one_lt_principalRoot_pow_three d hd
    exact ne_of_lt (sub_neg.mpr ((inv_lt_one₀ (by positivity)).2 h))
  have hsource : (((principalA d) 0 0 - 1 : ℤ) : ℝ) * principalRoot d +
      ((principalA d) 0 1 : ℝ) =
      (principalRoot d ^ 3 - 1) * principalRoot d := by
    have h := principalA_numerator_principalRoot d hd
    push_cast at h ⊢
    linear_combination h
  have harg : principalFiveTermLatticeArgument d
      ((principalA d) 0 0 - 1) ((principalA d) 0 1) =
      -(((principalA d) 0 0 : ℝ) * principalRoot d +
        ((principalA d) 0 1 : ℝ)) := by
    rw [principalFiveTermLatticeArgument, hsource,
      principalA_numerator_principalRoot d hd]
    apply (div_eq_iff hε').2
    field_simp [hρ]
    ring
  rw [principalFiveTermShiftedParameter_eq d hd]
  simp only [← add_assoc, ← Complex.ofReal_add,
    ← principalFiveTermLatticeArgument_add d u₁ u₂ v₁ v₂, h₁, h₂]
  rw [harg]
  push_cast
  ring
set_option maxHeartbeats 600000 in
private theorem principalFiveTerm_shifted_zero_left_value (d : ℕ) (hd : 3 < d)
    (v₁ v₂ : ℤ) (hv : principalFiveTermCharacteristicResidue d v₁ v₂ ≠ 0) :
    (1 - Complex.exp (2 * Real.pi * I *
      ((principalFiveTermLatticeArgument d v₁ v₂ : ℂ) + v₁ * (principalRoot d : ℂ)))) *
      ((principalRoot d : ℂ) ^ 3 *
        principalFaddeev d (v₁ - (principalA d) 0 0 + 1) 0
          (principalFiveTermShiftedParameter d (principalFiveTermLatticeArgument d v₁ v₂)) /
        principalFaddeev d (v₁ - (principalA d) 0 0) 0
          (principalFiveTermShiftedParameter d (principalFiveTermLatticeArgument d v₁ v₂))) =
      (Real.sqrt (principalRoot d ^ 3) : ℂ) *
        principalDilogE d (principalFiveTermCharacteristicResidue d v₁ v₂) /
          (principalDilogEMinus d 0 *
            principalDilogEMinus d (principalFiveTermCharacteristicResidue d v₁ v₂)) := by
  have hshiftNum := principalFaddeev_shifted_latticeArgument d hd
    (v₁ + 1) v₁ v₂ hv
  have hshiftDen := principalFaddeev_shifted_latticeArgument d hd
    v₁ v₁ v₂ hv
  have hdiag := principalFaddeev_lattice_indices_one d hd v₁ v₂ hv
  have hfactor := principalFiveTerm_factor_div_product d hd v₁ v₂ hv
  have hz := (not_isPeriodLatticePoint_latticeArgument_iff d hd v₁ v₂).2 hv
  have hF : principalFaddeev d v₁ 0
      (principalFiveTermLatticeArgument d v₁ v₂) ≠ 0 :=
    principalFaddeev_ne_zero_of_notMem d hd _ _ _ hz
  have hs : (Real.sqrt (principalRoot d ^ 3) : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr (pow_pos (principalRoot_pos d hd) _)
  have hE : principalDilogE d (principalFiveTermCharacteristicResidue d v₁ v₂) ≠ 0 :=
    principalDilogE_ne_zero d hd (principalFiveTermCharacteristicResidue_mem d hd v₁ v₂)
  have hsq : (Real.sqrt (principalRoot d ^ 3) : ℂ) ^ 2 =
      (principalRoot d : ℂ) ^ 3 := by
    exact_mod_cast Real.sq_sqrt (pow_nonneg (le_of_lt (principalRoot_pos d hd)) 3)
  rw [show v₁ - (principalA d) 0 0 + 1 = (v₁ + 1) - (principalA d) 0 0 by omega,
    hshiftNum, hshiftDen, hdiag]
  calc
    _ = (principalRoot d : ℂ) ^ 3 *
        principalFaddeev d v₁ 0 (principalFiveTermLatticeArgument d v₁ v₂) *
          ((1 - Complex.exp (2 * Real.pi * I *
            ((principalFiveTermLatticeArgument d v₁ v₂ : ℂ) +
              v₁ * (principalRoot d : ℂ)))) /
            principalFaddeev d v₁ 1 (principalFiveTermLatticeArgument d v₁ v₂)) := by
      ring
    _ = (principalRoot d : ℂ) ^ 3 := by
      rw [hfactor]
      field_simp [hF]
    _ = _ := by
      rw [principalDilogEMinus_zero,
        principalDilogEMinus_of_ne_zero d hd hv,
        principalJacobiFactor_eq_principalRoot_pow_three d hd]
      field_simp [hs, hE]
      rw [← hsq]
      push_cast
      field_simp [hs]
set_option maxHeartbeats 600000 in
private theorem principalFiveTerm_shifted_zero_sum_value
    (d : ℕ) (hd : 3 < d) (u₁ u₂ v₁ v₂ : ℤ)
    (hu : principalFiveTermCharacteristicResidue d u₁ u₂ ≠ 0)
    (hv : principalFiveTermCharacteristicResidue d v₁ v₂ ≠ 0)
    (hzero : principalFiveTermCharacteristicResidue d (u₁ + v₁) (u₂ + v₂) = 0)
    (h₁ : u₁ + v₁ = (principalA d) 0 0 - 1)
    (h₂ : u₂ + v₂ = (principalA d) 0 1) :
    (1 - Complex.exp (2 * Real.pi * I *
      ((principalFiveTermLatticeArgument d v₁ v₂ : ℂ) + v₁ * (principalRoot d : ℂ)))) *
      principalFiveTermClosedForm d (u₁ + 1) (v₁ - (principalA d) 0 0)
        (principalFiveTermLatticeArgument d u₁ u₂)
        (principalFiveTermShiftedParameter d (principalFiveTermLatticeArgument d v₁ v₂)) =
      (Real.sqrt (principalRoot d ^ 3) : ℂ) *
        principalDilogE d (principalFiveTermCharacteristicResidue d (u₁ + v₁) (u₂ + v₂)) /
          (principalDilogEMinus d (principalFiveTermCharacteristicResidue d u₁ u₂) *
            principalDilogEMinus d (principalFiveTermCharacteristicResidue d v₁ v₂)) := by
  have harg := principalFiveTerm_shifted_sum_origin d hd u₁ u₂ v₁ v₂ h₁ h₂
  have hidx : (v₁ - (principalA d) 0 0) + (u₁ + 1) = 0 := by omega
  have hshift := principalFaddeev_shifted_latticeArgument d hd v₁ v₁ v₂ hv
  have hdiag := principalFaddeev_lattice_indices_one d hd u₁ u₂ hu
  have hfactor := principalFiveTerm_factor_div_product d hd v₁ v₂ hv
  have hμ := etaMultiplier_ne_zero (principalA d)
  have hFu : principalFaddeev d u₁ 0
      (principalFiveTermLatticeArgument d u₁ u₂) ≠ 0 :=
    principalFaddeev_ne_zero_of_notMem d hd _ _ _
      ((not_isPeriodLatticePoint_latticeArgument_iff d hd u₁ u₂).2 hu)
  have hFv : principalFaddeev d v₁ 0
      (principalFiveTermLatticeArgument d v₁ v₂) ≠ 0 :=
    principalFaddeev_ne_zero_of_notMem d hd _ _ _
      ((not_isPeriodLatticePoint_latticeArgument_iff d hd v₁ v₂).2 hv)
  calc
    _ = (Real.sqrt (principalRoot d ^ 3) : ℂ) / etaMultiplier (principalA d) *
          ((Real.sqrt (principalRoot d ^ 3) : ℂ) / etaMultiplier (principalA d) /
            (principalFaddeev d v₁ 0 (principalFiveTermLatticeArgument d v₁ v₂) *
              principalFaddeev d u₁ 0
                (principalFiveTermLatticeArgument d u₁ u₂))) := by
      rw [principalFiveTermClosedForm_eq_etaMultiplier d hd,
        hidx, harg, principalFaddeev_zero_eq_etaMultiplier d hd,
        hshift, hdiag]
      exact FiniteFiveTerm.closedForm_algebra _ _ _ _ _ _ _ hfactor
    _ = _ := by
      rw [hzero, principalDilogE_zero,
        principalJacobiFactor_eq_principalRoot_pow_three d hd,
        principalDilogEMinus_of_ne_zero d hd hu,
        principalDilogEMinus_of_ne_zero d hd hv,
        principalDilogE_characteristicResidue d hd u₁ u₂ hu,
        principalDilogE_characteristicResidue d hd v₁ v₂ hv]
      field_simp [hμ, hFu, hFv]
set_option maxHeartbeats 600000 in
private theorem principalFiveTerm_shifted_sum_admissible (d : ℕ) (hd : 3 < d)
    (u₁ u₂ v₁ v₂ : ℤ)
    (huvZero : principalFiveTermCharacteristicResidue d (u₁ + v₁) (u₂ + v₂) = 0 →
      u₁ + v₁ = (principalA d) 0 0 - 1 ∧ u₂ + v₂ = (principalA d) 0 1) :
    ¬ IsPeriodLatticePoint (principalRoot d : ℂ)
      ((principalFiveTermLatticeArgument d u₁ u₂ : ℂ) +
        (principalFiveTermShiftedParameter d (principalFiveTermLatticeArgument d v₁ v₂) : ℂ)) ∨
      ((principalFiveTermLatticeArgument d u₁ u₂ : ℂ) +
        (principalFiveTermShiftedParameter d (principalFiveTermLatticeArgument d v₁ v₂) : ℂ) =
        0 ∧ (v₁ - (principalA d) 0 0) + (u₁ + 1) = 0) := by
  by_cases hzero : principalFiveTermCharacteristicResidue d (u₁ + v₁) (u₂ + v₂) = 0
  · obtain ⟨h₁, h₂⟩ := huvZero hzero
    exact Or.inr ⟨principalFiveTerm_shifted_sum_origin d hd u₁ u₂ v₁ v₂ h₁ h₂, by omega⟩
  · exact Or.inl (not_isPeriodLatticePoint_shiftedSum d hd u₁ u₂ v₁ v₂ hzero)
set_option maxHeartbeats 600000 in
theorem tendsto_closedFormUHPContinued_principalA_shifted
    (d : ℕ) (hd : 3 < d) (u₁ u₂ v₁ v₂ : ℤ)
    (hv0 : principalFiveTermCharacteristicResidue d v₁ v₂ ≠ 0)
    (huZero : principalFiveTermCharacteristicResidue d u₁ u₂ = 0 → u₁ = 0 ∧ u₂ = 0)
    (huvZero : principalFiveTermCharacteristicResidue d (u₁ + v₁) (u₂ + v₂) = 0 →
      u₁ + v₁ = (principalA d) 0 0 - 1 ∧ u₂ + v₂ = (principalA d) 0 1) :
    Tendsto (fun τ : ℂ => fiveTermClosedFormUHPContinued (principalA d)
      (u₁ + 1) (v₁ - (principalA d) 0 0)
      (principalFiveTermShiftedParameter d (principalFiveTermLatticeArgument d v₁ v₂)) τ
      (principalFiveTermLatticeArgument d u₁ u₂))
      (𝓝[{τ : ℂ | 0 < τ.im}] (principalRoot d : ℂ))
      (𝓝 (((Real.sqrt (principalRoot d ^ 3) : ℂ) *
        principalDilogE d (principalFiveTermCharacteristicResidue d (u₁ + v₁) (u₂ + v₂)) /
          (principalDilogEMinus d (principalFiveTermCharacteristicResidue d u₁ u₂) *
            principalDilogEMinus d (principalFiveTermCharacteristicResidue d v₁ v₂))) /
        (1 - Complex.exp (2 * Real.pi * I *
          ((principalFiveTermLatticeArgument d v₁ v₂ : ℂ) + v₁ * (principalRoot d : ℂ)))))) := by
  let P : ℂ := 1 - Complex.exp (2 * Real.pi * I *
    ((principalFiveTermLatticeArgument d v₁ v₂ : ℂ) + v₁ * (principalRoot d : ℂ)))
  let Q : ℂ := (Real.sqrt (principalRoot d ^ 3) : ℂ) *
    principalDilogE d (principalFiveTermCharacteristicResidue d (u₁ + v₁) (u₂ + v₂)) /
      (principalDilogEMinus d (principalFiveTermCharacteristicResidue d u₁ u₂) *
        principalDilogEMinus d (principalFiveTermCharacteristicResidue d v₁ v₂))
  change Tendsto _ _ (𝓝 (Q / P))
  have hP : P ≠ 0 := principalFiveTerm_shifted_factor_ne_zero d hd v₁ v₂ hv0
  have hy := not_isPeriodLatticePoint_shiftedParameter d hd v₁ v₂ hv0
  by_cases hu : principalFiveTermCharacteristicResidue d u₁ u₂ = 0
  · obtain ⟨hu₁, hu₂⟩ := huZero hu
    subst u₁
    subst u₂
    have hzero : principalFiveTermCharacteristicResidue d 0 0 = 0 := by
      funext i
      fin_cases i <;>
        simp [principalFiveTermCharacteristicResidue, principalDilogOfLattice_apply]
    have hvalue : (principalRoot d : ℂ) ^ 3 *
        principalFaddeev d (v₁ - (principalA d) 0 0 + 1) 0
          (principalFiveTermShiftedParameter d (principalFiveTermLatticeArgument d v₁ v₂)) /
        principalFaddeev d (v₁ - (principalA d) 0 0) 0
          (principalFiveTermShiftedParameter d (principalFiveTermLatticeArgument d v₁ v₂)) =
        Q / P := by
      apply (eq_div_iff hP).2
      simpa only [P, Q, zero_add, hzero, mul_comm] using
        principalFiveTerm_shifted_zero_left_value d hd v₁ v₂ hv0
    have hlim := tendsto_closedFormUHPContinued_principalA_zero_left
      d hd (v₁ - (principalA d) 0 0)
      (principalFiveTermShiftedParameter d (principalFiveTermLatticeArgument d v₁ v₂)) hy
    rw [hvalue] at hlim
    simpa only [zero_add, show principalFiveTermLatticeArgument d 0 0 = 0 by
      simp [principalFiveTermLatticeArgument], Complex.ofReal_zero] using hlim
  · have hw := (not_isPeriodLatticePoint_latticeArgument_iff
      d hd u₁ u₂).2 hu
    have hlim := tendsto_closedFormUHPContinued_principalA d hd
      (u₁ + 1) (v₁ - (principalA d) 0 0)
      (principalFiveTermLatticeArgument d u₁ u₂)
      (principalFiveTermShiftedParameter d (principalFiveTermLatticeArgument d v₁ v₂))
      hw hy (principalFiveTerm_shifted_sum_admissible d hd u₁ u₂ v₁ v₂ huvZero)
    have hvalue : principalFiveTermClosedForm d (u₁ + 1)
        (v₁ - (principalA d) 0 0)
        (principalFiveTermLatticeArgument d u₁ u₂)
        (principalFiveTermShiftedParameter d (principalFiveTermLatticeArgument d v₁ v₂)) =
        Q / P := by
      apply (eq_div_iff hP).2
      by_cases huv : principalFiveTermCharacteristicResidue d (u₁ + v₁) (u₂ + v₂) = 0
      · obtain ⟨h₁, h₂⟩ := huvZero huv
        simpa only [P, Q, mul_comm] using
          principalFiveTerm_shifted_zero_sum_value d hd u₁ u₂ v₁ v₂ hu hv0 huv h₁ h₂
      · simpa only [P, Q, mul_comm, principalDilogEMinus_of_ne_zero d hd hu,
          principalDilogEMinus_of_ne_zero d hd hv0] using
          principalFiveTermClosedForm_shifted_eq d hd u₁ u₂ v₁ v₂ hu hv0 huv
    rw [hvalue] at hlim
    exact hlim
end SIC
end
end

section
noncomputable section
open scoped MatrixGroups
namespace SIC
def principalPseudolattice (d : RankOneDimension) :
    PseudolatticeBasis (rankOneRealQuadraticFieldData d) where
  tau := rankOneFieldRoot d
  scale := 1
  other_lt := by
    let F := rankOneRealQuadraticFieldData d
    have hroot : 1 < rankOneRoot d := one_lt_rankOneRoot d d.property
    have hselected : realEmbeddingAt (RankOneField d) F.place (rankOneFieldRoot d) =
        rankOneRoot d := by
      simp [F, rankOneRealQuadraticFieldData, realEmbeddingAt_rankOneInfinitePlace]
    have hprod : rankOneRoot d *
        realEmbeddingAt (RankOneField d) F.otherPlace (rankOneFieldRoot d) = 1 := by
      simpa [hselected, rankOneFieldRoot_norm] using
        F.mul_realEmbeddingAt_otherPlace_eq_norm (rankOneFieldRoot d)
    have hother : realEmbeddingAt (RankOneField d) F.otherPlace (rankOneFieldRoot d) =
        (rankOneRoot d)⁻¹ := by
      calc
        _ = (rankOneRoot d)⁻¹ * (rankOneRoot d *
            realEmbeddingAt (RankOneField d) F.otherPlace (rankOneFieldRoot d)) := by
          field_simp [ne_of_gt (zero_lt_one.trans hroot)]
        _ = (rankOneRoot d)⁻¹ := by rw [hprod, mul_one]
    change realEmbeddingAt (RankOneField d) F.otherPlace (rankOneFieldRoot d) <
      realEmbeddingAt (RankOneField d) F.place (rankOneFieldRoot d)
    rw [hother, hselected]
    exact (inv_lt_one₀ (zero_lt_one.trans hroot)).mpr hroot |>.trans hroot
  scale_pos := ⟨by simp, by simp⟩
set_option maxHeartbeats 600000 in
theorem principalPseudolattice_beta (d : RankOneDimension) :
    (principalPseudolattice d).beta = principalRoot d := by
  simp [PseudolatticeBasis.beta, principalPseudolattice, rankOneRealQuadraticFieldData,
    realEmbeddingAt_rankOneInfinitePlace, principalRoot]
set_option maxHeartbeats 600000 in
private theorem principalU_isPairMap (d : RankOneDimension) :
    IsPairMap (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) (rankOneFieldRoot d)
      (rankOneFieldRoot d) (rankOneFieldRoot d) := by
  apply IsPairMap.intro
  · have hq : rankOneFieldRoot d ^ 2 -
        ((d : RankOneField d) - 1) * rankOneFieldRoot d + 1 = 0 := by
      simpa using rankOneFieldRoot_quadratic d
    have hrow : ((d : RankOneField d) - 1) * rankOneFieldRoot d - 1 =
        rankOneFieldRoot d * rankOneFieldRoot d := by
      linear_combination -hq
    simpa [coe_principalU, sub_eq_add_neg] using hrow
  · simp [fltDenominator, coe_principalU]
set_option maxHeartbeats 600000 in
private theorem principalA_isPairMap (d : RankOneDimension) :
    IsPairMap (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) (rankOneFieldRoot d)
      (rankOneFieldRoot d ^ 3) (rankOneFieldRoot d) := by
  have hU := principalU_isPairMap d
  have hA := (hU.mul hU).mul hU
  simpa [principalA, Matrix.SpecialLinearGroup.coe_pow, pow_succ, pow_two,
    mul_assoc] using hA
set_option maxHeartbeats 600000 in
theorem principalPseudolattice_isPeriod (d : RankOneDimension) :
    (principalPseudolattice d).IsPeriod (rankOneFieldRoot d ^ 3) := by
  have hA := principalA_isPairMap d
  have hroot : 1 < rankOneRoot d := one_lt_rankOneRoot d d.property
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Submodule.mem_span_pair.mpr
    exact ⟨(principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) 0 0, (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) 0 1,
      by simpa [principalPseudolattice, zsmul_eq_mul] using hA.first_row⟩
  · apply Submodule.mem_span_pair.mpr
    exact ⟨(principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) 1 0, (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) 1 1,
      by simpa [principalPseudolattice, zsmul_eq_mul, fltDenominator] using
        hA.denominator_eq⟩
  · simp [map_pow, rankOneFieldRoot_norm]
  · rw [map_pow]
    simpa [rankOneRealQuadraticFieldData, realEmbeddingAt_rankOneInfinitePlace] using
      one_lt_pow₀ hroot (by norm_num : 3 ≠ 0)
set_option maxHeartbeats 600000 in
theorem principalPseudolattice_matrix (d : RankOneDimension) :
    (principalPseudolattice_isPeriod d).matrix = principalA d := by
  exact ((principalPseudolattice_isPeriod d).matrix_eq_of_isPairMap
    (principalA_isPairMap d)).symm
set_option maxHeartbeats 600000 in
theorem pseudolatticeDilog_principal_eq (d : RankOneDimension) (x : RankOneField d) :
    pseudolatticeDilog (principalPseudolattice_isPeriod d) x =
      principalDilogValue d ((principalPseudolattice d).characteristic x) := by
  unfold pseudolatticeDilog
  rw [principalPseudolattice_matrix, principalPseudolattice_beta,
    finiteDilogValue_principalA]
def principalShiftElement (d : RankOneDimension) (p : IntPhaseSpace) : RankOneField d :=
  fracSymplecticFormRat (shiftRationalPoint d p) (rankOneFieldRoot d)
set_option maxHeartbeats 600000 in
theorem characteristic_principalShiftElement (d : RankOneDimension) (p : IntPhaseSpace) :
    (principalPseudolattice d).characteristic (principalShiftElement d p) =
      shiftRationalPoint d p := by
  apply (principalPseudolattice d).characteristic_eq_of_eq
  simp [principalPseudolattice, principalShiftElement]
set_option maxHeartbeats 600000 in
theorem mul_principalShiftElement_mem (d : RankOneDimension) (p : IntPhaseSpace) :
    (rankOneFieldRoot d ^ 3 - 1) * principalShiftElement d p ∈
      (principalPseudolattice d).submodule := by
  apply ((principalPseudolattice_isPeriod d).mem_gammaSubgroup_characteristic_iff _).mp
  rw [principalPseudolattice_matrix, characteristic_principalShiftElement]
  exact principalA_mem_gammaSubgroup_shiftRationalPoint d d.property p
set_option maxHeartbeats 600000 in
theorem pseudolatticeDilog_principalShiftElement (d : RankOneDimension) (p : IntPhaseSpace) :
    pseudolatticeDilog (principalPseudolattice_isPeriod d) (principalShiftElement d p) =
      principalDilogValue d (shiftRationalPoint d p) := by
  rw [pseudolatticeDilog_principal_eq, characteristic_principalShiftElement]
end SIC
end
end
