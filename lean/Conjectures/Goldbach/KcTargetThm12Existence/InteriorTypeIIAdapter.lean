import Conjectures.Goldbach.KcTargetThm12Existence.InteriorElementary
import Conjectures.Goldbach.KcTargetThm12Existence.InteriorKappa
import Conjectures.Goldbach.KcTargetThm12Existence.InteriorTypeI
import Conjectures.Goldbach.KcTargetThm12Existence.InteriorAFacts
import Conjectures.Goldbach.KcTargetThm12Existence.InteriorExtraction

-- From InteriorPositivity.
section

namespace KcSieveInterior

open Filter Finset
open scoped Topology

/-- Only the two interior errors are needed. The weights are the prime weight
and the coprime integer model, both on the fixed middle half of the target range. -/
def InteriorTypeII (ζ ε : ℝ) : Prop :=
  (∀ τ : ℝ, 0 < τ → ∀ᶠ N : ℕ in atTop, Even N →
    ‖T3 ζ N (Fc ε (1 / 4) N 7 (c1 N))‖ ≤ τ * ((N : ℝ) / Real.log (N : ℝ))) ∧
  (∀ τ : ℝ, 0 < τ → ∀ᶠ N : ℕ in atTop, Even N →
    ‖T3 ζ N (Fc ε (1 / 4) N 7 (c2 N))‖ ≤ τ * (N : ℝ))

/-- The analytic identity differs from the original only by the parameter ζ. -/
def VaughanPartition (ζ : ℝ) : Prop :=
  ∀ N : ℕ, 3 ≤ N → Even N → ∀ F : ℕ → ℂ,
    (∀ v : ℕ, F v ≠ 0 → V0 N < (v : ℝ) ∧ (v : ℝ) ≤ (N : ℝ)) →
    Phi ζ N F = T1 ζ N F - T2 ζ N F + T3 ζ N F

private theorem middle_length_lower (N : ℕ) (hN : 4 ≤ N)
    (hJ : |((v0 (1 / 4) N + 1 - u0 (1 / 4) N : ℕ) : ℝ) - (1 - 2 * (1 / 4)) * (N : ℝ)| ≤ 1) :
    (N : ℝ) / 4 ≤ ((v0 (1 / 4) N + 1 - u0 (1 / 4) N : ℕ) : ℝ) := by
  have hNr : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have h := (abs_le.mp hJ).1
  linarith

private theorem inv_totient_sum_lower {ζ ε : ℝ} {N k : ℕ} (hA : AGood ζ ε N k) :
    Vn ε N k ≤ ∑ a ∈ Aset ε N k, (1 : ℝ) / (a.totient : ℝ) := by
  rw [← hA.sum_inv]
  refine Finset.sum_le_sum fun a ha => one_div_le_one_div_of_le ?_ ?_
  · exact_mod_cast Nat.totient_pos.mpr (Aset_pos ha)
  · exact_mod_cast Nat.totient_le a

/-- Positivity on the middle half, using the already verified model and Type I
routes. A lower bound for kappa suffices because the model error has the same
kappa multiplier as its main term. -/
theorem eventually_positive_middle_of_errors {ζ ε : ℝ}
    (hζ₀ : 0 < ζ) (hζ₁ : ζ < 1) (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (hscale : ε / 2 < ζ) (C : ℝ) (hC : 0 < C) (hAP : ProgressionEstimate C)
    (hMertens : MertensBand) (hVaughan : VaughanPartition ζ) (hII : InteriorTypeII ζ ε) :
    ∀ᶠ N : ℕ in atTop, Even N → 0 < Tmid ε (1 / 4) N 7 := by
  obtain ⟨c, hc, hκlo⟩ := kappa_uniform_lower
  let vmin : ℝ := (1 / 2 : ℝ) ^ (7 : ℕ)
  have hvmin : 0 < vmin := by dsimp [vmin]; positivity
  have hent := eventually_atTop.mpr
    (aGood_eventually hMertens ε hε hε2 hscale 7 (by norm_num))
  have hlink := eventually_atTop.mpr (link hζ₁ ε 7 (1 / 4) (by norm_num) (by norm_num))
  have hphi2 := eventually_atTop.mpr (phi2_eval hζ₁ C hC hAP ε 7 (1 / 4) (by norm_num) (by norm_num))
  have htypeI := eventually_atTop.mpr
    (typeI_main hζ₀ hζ₁ C hC.le hAP ε hε 7 (1 / 4) (by norm_num) (by norm_num))
  have hbasic := eventually_atTop.mpr (basic_large (1 / 4) (by norm_num) (by norm_num))
  have hpowModel := eventually_atTop.mpr (eventually_pow_le (1 / 8) (by norm_num))
  have hpowLink := eventually_atTop.mpr (eventually_pow_le (vmin * c / 64) (by positivity))
  have hlogTrend : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlogSmall : ∀ᶠ N : ℕ in atTop, (Real.log (N : ℝ)) ^ (-(9 : ℝ)) ≤ c / 64 :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 9)).comp hlogTrend).eventually_le_const
      (by positivity)
  have hlin := hII.1 (c / 64) (by positivity)
  have hmod := hII.2 (1 / 16) (by norm_num)
  filter_upwards [eventually_ge_atTop (4 : ℕ), hlogTrend.eventually_ge_atTop 1, hent, hlink, hphi2,
    htypeI, hbasic, hpowModel, hpowLink, hlogSmall, hlin, hmod]
    with N hN4 hL1 hA hlink hphi2 htypeI hbasic hpM hpL hsmall hlin hmod
  intro hEven
  obtain ⟨hN3, -, hvN, hV0u, hJ⟩ := hbasic
  have h := hA hEven
  let L := Real.log (N : ℝ)
  let V := Vn ε N 7
  let κ := kappa ζ N
  let X : ℝ := (N : ℝ) / L
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLpos : 0 < L := zero_lt_one.trans_le hL1
  have hXpos : 0 < X := div_pos hNpos hLpos
  have hK : c ≤ κ := hκlo ζ N hEven
  have hκpos : 0 < κ := hc.trans_le hK
  have hVlo : vmin ≤ V := h.V_lo
  have hVpos : 0 < V := hvmin.trans_le hVlo
  let F1 := Fc ε (1 / 4) N 7 (c1 N)
  let F2 := Fc ε (1 / 4) N 7 (c2 N)
  let Φ1 := Phi ζ N F1
  let Φ2 := Phi ζ N F2
  let A1 := T1 ζ N F1 - T2 ζ N F1
  let A2 := T1 ζ N F2 - T2 ζ N F2
  let B1 := T3 ζ N F1
  let B2 := T3 ζ N F2
  have hEq1 : Φ1 = A1 + B1 := hVaughan N hN3 hEven F1 (Fc_support ε (1 / 4) N 7 hvN hV0u _)
  have hEq2 : Φ2 = A2 + B2 := hVaughan N hN3 hEven F2 (Fc_support ε (1 / 4) N 7 hvN hV0u _)
  have hT : ‖A1 - ((κ / L : ℝ) : ℂ) * A2‖ ≤ (N : ℝ) * L ^ (-(10 : ℝ)) := htypeI hEven h
  have hBI : ‖B1‖ ≤ c / 64 * X := hlin hEven
  have hBII : ‖B2‖ ≤ (1 / 16 : ℝ) * (N : ℝ) := hmod hEven
  have hTI : (N : ℝ) * L ^ (-(10 : ℝ)) ≤ c / 64 * X := by
    have he : L * L ^ (-(10 : ℝ)) = L ^ (-(9 : ℝ)) := by
      calc _ = L ^ (1 : ℝ) * L ^ (-(10 : ℝ)) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hLpos]; norm_num
    rw [show c / 64 * X = (c / 64 * (N : ℝ)) / L by dsimp [X]; ring]
    apply (le_div_iff₀ hLpos).mpr
    calc
      _ = (N : ℝ) * (L * L ^ (-(10 : ℝ))) := by ring
      _ ≤ (N : ℝ) * (c / 64) := by rw [he]; exact mul_le_mul_of_nonneg_left hsmall hNpos.le
      _ = _ := mul_comm _ _
  let J : ℝ := ((v0 (1 / 4) N + 1 - u0 (1 / 4) N : ℕ) : ℝ)
  let Z : ℝ := ∑ a ∈ Aset ε N 7, (1 : ℝ) / (Nat.totient a : ℝ)
  let Model : ℝ := (1 / V) * J * Z
  have hJlo : (N : ℝ) / 4 ≤ J := middle_length_lower N hN4 hJ
  have hJ0 : 0 ≤ J := Nat.cast_nonneg _
  have hModel : (N : ℝ) / 4 ≤ Model := by
    calc
      _ ≤ J := hJlo
      _ = (1 / V) * J * V := by field_simp
      _ ≤ Model := mul_le_mul_of_nonneg_left (inv_totient_sum_lower h) (by positivity)
  have hEModel : ‖Φ2 - (Model : ℂ)‖ ≤ (N : ℝ) ^ (3 / 5 : ℝ) := hphi2 hEven h
  have hΦ₂ : (N : ℝ) / 8 ≤ Φ2.re := by
    have hA := (Complex.abs_re_le_norm (Φ2 - (Model : ℂ))).trans (hEModel.trans hpM)
    simp only [Complex.sub_re, Complex.ofReal_re] at hA
    linarith [(abs_le.mp hA).1]
  have hA₂ : (N : ℝ) / 16 ≤ A2.re := by
    have hB := (Complex.abs_re_le_norm B2).trans hBII
    have hΦ := congrArg Complex.re hEq2
    simp only [Complex.add_re] at hΦ
    linarith [(abs_le.mp hB).2]
  have hAim : c / 16 * X ≤ (κ / L) * A2.re := by
    have hA20 : 0 ≤ A2.re := by linarith
    calc
      _ = (c / L) * ((N : ℝ) / 16) := by dsimp [X]; ring
      _ ≤ (κ / L) * A2.re := mul_le_mul
        (div_le_div_of_nonneg_right hK hLpos.le) hA₂ (by linarith) (by positivity)
  have hA₁ : 3 * (c / 64 * X) ≤ A1.re := by
    have hA := (Complex.abs_re_le_norm (A1 - ((κ / L : ℝ) : ℂ) * A2)).trans (hT.trans hTI)
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at hA
    linarith [(abs_le.mp hA).1]
  have hΦ₁ : c / 32 * X ≤ Φ1.re := by
    have hB := (Complex.abs_re_le_norm B1).trans hBI
    have hΦ := congrArg Complex.re hEq1
    simp only [Complex.add_re] at hΦ
    linarith [(abs_le.mp hB).1]
  have hLink : ‖(Tmid ε (1 / 4) N 7 : ℂ) - ((V * L : ℝ) : ℂ) * Φ1‖ ≤
      (N : ℝ) ^ (3 / 5 : ℝ) := hlink hEven h
  have hm : (vmin * c / 32) * (N : ℝ) ≤ (V * L) * Φ1.re := by
    calc
      _ ≤ (V * c / 32) * (N : ℝ) := by gcongr
      _ = (V * L) * (c / 32 * X) := by dsimp [X]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hΦ₁ (by positivity)
  have hFinal := (Complex.abs_re_le_norm _).trans (hLink.trans hpL)
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hFinal
  have hmpos : 0 < (vmin * c / 64) * (N : ℝ) := by positivity
  have hgoal : (vmin * c / 64) * (N : ℝ) ≤ Tmid ε (1 / 4) N 7 := by
    linarith [(abs_le.mp hFinal).1]
  exact hmpos.trans_le hgoal

/-- The full count dominates its middle portion without any upper bound on the endpoints. -/
theorem Tmid_le_Tfull (ε η : ℝ) (N k : ℕ) : Tmid ε η N k ≤ Tfull ε N k := by
  classical
  unfold Tmid Tfull
  refine Finset.sum_le_sum fun a _ => ?_
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ =>
    mul_nonneg (Real.log_natCast_nonneg p) (Real.log_natCast_nonneg _)
  intro p hp
  obtain ⟨hp1, hpP, -, hdiv, hq⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hp1, hpP, Nat.cast_nonneg p,
    by exact_mod_cast (Finset.mem_Icc.mp hp1).2, hdiv, hq⟩

private theorem Pset_eq_markSet (ε : ℝ) (N : ℕ) (i : Fin 7) :
    Pset ε N 7 i = KcSevenFactors.markSet ε N i := by
  classical
  ext p
  simp [Pset, KcSevenFactors.markSet, KcSevenFactors.markSize, lam]

theorem Tfull_eq_frozen_count (ε : ℝ) (N : ℕ) :
    Tfull ε N 7 = KcSevenFactors.weightedCount ε N := by
  classical
  have ha : Aset ε N 7 = KcSevenFactors.multipliers ε N := by
    ext a
    simp only [Aset, KcSevenFactors.multipliers, Finset.mem_filter, inA, KcSevenFactors.IsMultiplier]
    simp_rw [Pset_eq_markSet]
  unfold Tfull KcSevenFactors.weightedCount
  rw [ha]
  refine Finset.sum_congr rfl fun a ha => ?_
  apply Finset.sum_congr _ fun _ _ => rfl
  ext p
  rfl

/-- Quantify over the cutoff chosen by the Type II estimate. -/
def EventualSevenTypeII : Prop :=
  ZeroFree → ∀ ε : ℝ, 0 < ε → ε < 1 / 9 →
    ∃ ζ : ℝ, 0 < ζ ∧ ζ < 1 ∧ ε / 2 < ζ ∧ InteriorTypeII ζ ε

/-- The task’s exact frozen proposition. -/
def FrozenExistence : Prop :=
  (∃ β₀ : ℝ, β₀ < 1 ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ), β₀ < s.re → DirichletCharacter.LFunction χ s ≠ 0) →
  ∀ ε : ℝ, 0 < ε → ε < 1 / 9 → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    ∃ (p q : ℕ) (r : Fin 7 → ℕ),
      Nat.Prime p ∧ Nat.Prime q ∧
      (∀ i : Fin 7, Nat.Prime (r i) ∧ ¬ (r i ∣ N) ∧
        Real.exp ((7 : ℝ) ^ ((i : ℕ) : ℝ) * (Real.log (N : ℝ)) ^ (ε / 2)) < (r i : ℝ) ∧
        (r i : ℝ) ≤ Real.exp (2 * ((7 : ℝ) ^ ((i : ℕ) : ℝ) * (Real.log (N : ℝ)) ^ (ε / 2)))) ∧
      (∏ i : Fin 7, (r i : ℝ)) ≤ Real.exp ((Real.log (N : ℝ)) ^ ε) ∧
      N = p + (∏ i : Fin 7, r i) * q

/-- The two Type II errors close the frozen existence claim once the established
analytic inputs are supplied. -/
theorem frozen_of_typeII_inputs
    (hΨ : PsiEstimate)
    (hMertens : ZeroFree → MertensBand)
    (hVaughan : ∀ ζ : ℝ, 0 < ζ → ζ < 1 → VaughanPartition ζ)
    (hII : EventualSevenTypeII) :
    FrozenExistence := by
  apply KcSevenFactors.exists_of_positivity
  intro hZ ε hε hε9
  obtain ⟨ζ, hζ₀, hζ₁, hscale, herr⟩ := hII hZ ε hε hε9
  obtain ⟨C, hC, hAP⟩ := progressionEstimate_of_psi hΨ
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_positive_middle_of_errors
    hζ₀ hζ₁ hε (by linarith) hscale C hC hAP (hMertens hZ) (hVaughan ζ hζ₀ hζ₁) herr)
  refine ⟨N₀, fun N hN hEven => ?_⟩
  rw [← Tfull_eq_frozen_count]
  exact (hN₀ N hN hEven).trans_le (Tmid_le_Tfull ε (1 / 4) N 7)

end KcSieveInterior

end

-- From InteriorTypeIIAdapter.
section

namespace KcSieveInterior

open Filter
open scoped Topology

private theorem eventually_const_log_rpow_le {C s τ : ℝ}
    (hs : 0 < s) (hτ : 0 < τ) :
    ∀ᶠ N : ℕ in atTop, C * Real.log (N : ℝ) ^ (-s) ≤ τ := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun N : ℕ => C * Real.log (N : ℝ) ^ (-s)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using ((tendsto_rpow_neg_atTop hs).comp hlog).const_mul C
  exact hlim.eventually_le_const hτ

/-- Absolute logarithmic power savings close the two interior Type II inputs. -/
theorem interiorTypeII_of_log_bounds {ζ ε C₁ C₂ a b : ℝ}
    (ha : 1 < a) (hb : 0 < b)
    (h₁ : ∀ᶠ N : ℕ in atTop, Even N →
      ‖T3 ζ N (Fc ε (1 / 4) N 7 (c1 N))‖ ≤ C₁ * (N : ℝ) * Real.log (N : ℝ) ^ (-a))
    (h₂ : ∀ᶠ N : ℕ in atTop, Even N →
      ‖T3 ζ N (Fc ε (1 / 4) N 7 (c2 N))‖ ≤ C₂ * (N : ℝ) * Real.log (N : ℝ) ^ (-b)) :
    InteriorTypeII ζ ε := by
  constructor
  · intro τ hτ
    have hs : 0 < a - 1 := sub_pos.mpr ha
    filter_upwards [h₁, eventually_const_log_rpow_le (C := C₁) hs hτ,
      eventually_ge_atTop (2 : ℕ)] with N h₁N hsmall hN hEven
    let L := Real.log (N : ℝ)
    have hL : 0 < L := Real.log_pos (by exact_mod_cast show 1 < N by omega)
    have hpow : L ^ (-a) = L ^ (-(a - 1)) * L⁻¹ := by
      have hinv : L⁻¹ = L ^ (-(1 : ℝ)) := by rw [Real.rpow_neg hL.le, Real.rpow_one]
      rw [hinv, ← Real.rpow_add hL]
      congr 1
      ring
    calc
      ‖T3 ζ N (Fc ε (1 / 4) N 7 (c1 N))‖ ≤ C₁ * (N : ℝ) * L ^ (-a) := h₁N hEven
      _ = (C₁ * L ^ (-(a - 1))) * ((N : ℝ) / L) := by rw [hpow, div_eq_mul_inv]; ring
      _ ≤ τ * ((N : ℝ) / L) :=
        mul_le_mul_of_nonneg_right hsmall (div_nonneg (Nat.cast_nonneg N) hL.le)
  · intro τ hτ
    filter_upwards [h₂, eventually_const_log_rpow_le (C := C₂) hb hτ] with N h₂N hsmall hEven
    calc
      ‖T3 ζ N (Fc ε (1 / 4) N 7 (c2 N))‖ ≤ C₂ * (N : ℝ) * Real.log (N : ℝ) ^ (-b) := h₂N hEven
      _ = (C₂ * Real.log (N : ℝ) ^ (-b)) * (N : ℝ) := by ring
      _ ≤ τ * (N : ℝ) := mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg N)

end KcSieveInterior

end
