import Mathlib
import Conjectures.Erdos.ProgressionsPort.G0202

/- The quantitative density bound comes from OpenAI,
Quasipolynomial Bounds for Arithmetic Progressions.
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/Combinatorics/Progressions
See Model.lean and Results/Conclusions.lean, manuscriptQuantitativeDensityTheorem.
The local port adapts the upstream code to v4.36.0 under Apache-2.0.
The deduction here handles length two, compares the two extremal quantities
and converts the logarithmic bound into the required asymptotic estimate.
The selected comparison theorem in upstream group 159 concerns reciprocal sums. -/

open Filter

namespace ErdosP142

theorem shortProgression (B : Finset ℕ) (hB : OAI.Erdos3.APFree (B : Set ℕ) 2) :
    B.card ≤ 1 := by
  have noPair : ∀ a ∈ B, ∀ b ∈ B, a < b → False := by
    intro a ha b hb hab
    apply hB
    refine ⟨a, b - a, Nat.sub_pos_of_lt hab, ?_⟩
    intro i hi
    change a + i * (b - a) ∈ B
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · simpa using ha
    · simpa [Nat.add_sub_of_le hab.le] using hb
  apply Finset.card_le_one.mpr
  intro a ha b hb
  exact le_antisymm (le_of_not_gt (noPair b hb a ha)) (le_of_not_gt (noPair a ha b hb))

theorem quantitativeStep (k : ℕ) (hd : OAI.Erdos3.QuantitativeDensityBound k)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (OAI.Erdos3.extremalNumber k N : ℝ) * Real.log N ≤ ε * N := by
  obtain ⟨C, c, η, hC, hc, hη, hcount⟩ := hd
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun N : ℕ => Real.log (Real.log N)) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hg : Tendsto (fun N : ℕ => c * (Real.log (Real.log N)) ^ η) atTop atTop :=
    ((tendsto_rpow_atTop hη).comp ht).const_mul_atTop hc
  filter_upwards [eventually_ge_atTop 3, hlog.eventually (eventually_ge_atTop (C / ε)),
      ht.eventually (eventually_gt_atTop 0), hg.eventually (eventually_ge_atTop 2)]
    with N hN hlarge htpos hgrowth
  let t := Real.log (Real.log N)
  have hpos : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hsmall : C * Real.exp (-t) ≤ ε := by
    rw [Real.exp_neg, Real.exp_log hpos, ← div_eq_mul_inv, div_le_iff₀ hpos, mul_comm]
    exact (div_le_iff₀ hε).mp hlarge
  have hexp : -c * t ^ (1 + η) + t ≤ -t := by
    rw [Real.rpow_add htpos, Real.rpow_one]
    change 2 ≤ c * t ^ η at hgrowth
    linarith only [mul_le_mul_of_nonneg_right hgrowth htpos.le]
  calc
    _ ≤ C * N * Real.exp (-c * t ^ (1 + η)) * Real.log N :=
      mul_le_mul_of_nonneg_right (hcount N hN) hpos.le
    _ = C * Real.exp (-c * t ^ (1 + η) + t) * N := by
      rw [Real.exp_add, show Real.exp t = Real.log N from Real.exp_log hpos]
      ring
    _ ≤ C * Real.exp (-t) * N :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hC.le) (Nat.cast_nonneg N)
    _ ≤ ε * N := mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg N)

end ErdosP142

open ErdosP142

theorem Conjectures.Erdos.P142 : ((
letI := Classical.propDecidable;
let APFree (B : Finset ℕ) (k : ℕ) : Prop :=
  ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < k → a + i * d ∈ B;
let r (k N : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ B : Finset ℕ, (∀ b ∈ B, 1 ≤ b ∧ b ≤ N) ∧ APFree B k ∧ B.card = m};
∀ k : ℕ, 1 < k →
  Asymptotics.IsLittleO Filter.atTop (fun N : ℕ => (r k N : ℝ)) (fun N : ℕ => (N : ℝ) / Real.log (N : ℝ))
)) := by
  classical
  have hd := OAI.Erdos3.manuscriptQuantitativeDensityTheorem
  intro _APFree r k hk
  have hr : ∀ N : ℕ, r k N ≤ OAI.Erdos3.extremalNumber k N := by
    intro N
    apply csSup_le'
    rintro _ ⟨B, hB, hf, rfl⟩
    unfold OAI.Erdos3.extremalNumber
    apply Finset.le_sup
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (fun b hb => Finset.mem_Icc.mpr (hB b hb)), hf⟩
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  have he : ∀ᶠ N : ℕ in atTop,
      (OAI.Erdos3.extremalNumber k N : ℝ) * Real.log N ≤ ε * N := by
    by_cases h : k = 2
    · subst k
      have hlog := (Asymptotics.isLittleO_iff.mp Real.isLittleO_log_id_atTop) hε
      filter_upwards [eventually_ge_atTop 2,
        tendsto_natCast_atTop_atTop.eventually hlog] with N hN hsmall
      have hpos : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      have hcard : OAI.Erdos3.extremalNumber 2 N ≤ 1 := by
        unfold OAI.Erdos3.extremalNumber
        apply Finset.sup_le
        intro B hB
        exact shortProgression B (Finset.mem_filter.mp hB).2
      change ‖Real.log N‖ ≤ ε * ‖(N : ℝ)‖ at hsmall
      rw [Real.norm_of_nonneg hpos.le, Real.norm_of_nonneg (Nat.cast_nonneg N)] at hsmall
      exact (mul_le_of_le_one_left hpos.le (by exact_mod_cast hcard)).trans hsmall
    · exact quantitativeStep k (hd k (by omega)) hε
  filter_upwards [eventually_ge_atTop 2, he] with N hN hsmall
  have hpos : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) hpos.le),
    ← mul_div_assoc, le_div_iff₀ hpos]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hr N)) hpos.le).trans hsmall
