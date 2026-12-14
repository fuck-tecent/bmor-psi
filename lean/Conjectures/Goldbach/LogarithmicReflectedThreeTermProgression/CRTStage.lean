import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.CRTUniform
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.CRTDensity
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.CRTDecoupleDefs
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.EulerDensity

/-! Simultaneous uniform estimates for all products used at a fixed accuracy. -/
noncomputable section
namespace ShortAP.CRT
open Filter Finset
open scoped BigOperators Classical

private theorem budget_bounds {x ε : ℝ} (he : 0 < ε) (hx : 32^2 ≤ x)
    (hb : 20 * 43^32 * 32^2 / (ε/2) ≤ x) :
    20 * (43*x)^32 * (32^2 * (1/x^100)) ≤ ε/2 ∧ 32^2 * (1/x^100) ≤ 1/x^80 := by
  have h1 : 1 ≤ x := (by norm_num : (1:ℝ) ≤ 32^2).trans hx
  have hp : 0 < x := by linarith
  have h20 : 32^2 ≤ x^20 :=
    hx.trans (le_self_pow₀ h1 (by decide : 20 ≠ 0))
  have h68 : 20 * 43^32 * 32^2 ≤ ε/2 * x^68 := by
    rw [← div_le_iff₀' (by positivity)]
    exact hb.trans (le_self_pow₀ h1 (by decide : 68 ≠ 0))
  constructor
  · rw [mul_one_div, ← mul_div_assoc, div_le_iff₀ (by positivity), mul_pow,
      show 100 = 68 + 32 by decide, pow_add, ← mul_assoc (ε/2)]
    convert mul_le_mul_of_nonneg_right h68 (pow_nonneg hp.le 32) using 1
    ring
  · rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
      show 100 = 20 + 80 by decide, pow_add]
    exact mul_le_mul_of_nonneg_right h20 (by positivity)

theorem eventually_stage (B : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ X in atTop, ∀ {ν : ℤ → ℝ}, Sieve X ν → Stage X B η ε ν := by
  obtain ⟨η,hη,hr⟩ := eventually_regular (show 0 < ε/2 by positivity)
  refine ⟨η,hη, ?_⟩
  have ht : Tendsto (fun X => (L X:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp L_tendsto
  filter_upwards [eventually_ge_atTop 1, L_tendsto.eventually (eventually_ge_atTop 2),
    eventually_pow_le 1 8, hr, eventually_eulerGood_short 9 hη, euler_density₂ B 100 hη,
    ht.eventually (eventually_ge_atTop (32^2)),
    ht.eventually (eventually_ge_atTop (20 * 43^32 * 32^2 / (ε/2)))] with
      X hX hL hm hreg hshort htail hx hb
  intro ν hν
  rw [one_mul] at hm
  have h := budget_bounds hε hx hb
  exact ⟨hX, hL, hm, hε, hν, hreg hν, hshort, htail, h.1, h.2⟩

theorem Stage.clean_tails {X B : ℕ} {η ε : ℝ} {ν : ℤ → ℝ} (st : Stage X B η ε ν)
    {E : Finset ℤ} (he : Wide X B E) {ι : Type} [Fintype ι] (hi : Fintype.card ι ≤ 6)
    (A : ι → ℤ) (ha : ∀ i, (A i).natAbs ≤ L X ^ 8) :
    (𝔼 n ∈ E, 𝔼 m ∈ E, if Decouple.Clean X η A (m-n) then (0:ℝ) else 1) ≤
      1 / (L X:ℝ)^80 := by
  let G := Sum.elim (fun _ : Unit => (0:ℤ)) A
  have hG : ∀ i, (G i).natAbs ≤ X := by
    rintro (_|i)
    · exact Nat.zero_le _
    · exact (ha i).trans st.medium
  have hcard : Fintype.card (Unit ⊕ ι) ≤ 32 := by
    rw [Fintype.card_sum, Fintype.card_unit]
    omega
  apply le_trans _ st.extra
  refine union_bound hcard (fun i j n m => EulerGood X η (m-n+G i-G j)) ?_
  intro i j
  refine st.shift_gap he (fun n m => m-n+G i-G j) ?_ (.inl ?_)
  · intro n hn m hm
    obtain ⟨h₁,h₂⟩ := abs_le.mp (he.sub n hn)
    obtain ⟨h₃,h₄⟩ := abs_le.mp (he.sub m hm)
    have := hG i
    have := hG j
    rw [abs_le]
    omega
  · intro n _ m _ m' _ h
    change m-n+G i-G j = m'-n+G i-G j at h
    omega

end ShortAP.CRT
