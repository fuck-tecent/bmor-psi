import Conjectures.Erdos.P710V2.Part05

open Filter

-- ---------------------------------------------------------------------------
-- Frozen target L-erdos-p710-v2, module Conjectures.Erdos.P710V2.
-- The upper-bound half of the asymptotic formula proved above.
-- ---------------------------------------------------------------------------
set_option maxHeartbeats 4000000 in
theorem p710V2_bound :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
      (OMA.E710.SourceStatement.f n : ℝ) ≤
        (Real.sqrt 2 / Real.exp 1 + ε) * (n : ℝ) * Real.sqrt (Real.log n) := by
  intro ε hε
  have hT : Tendsto
      (fun n : ℕ => (OMA.E710.SourceStatement.f n : ℝ) /
        ((n : ℝ) * Real.sqrt (Real.log (n : ℝ))))
      Filter.atTop (nhds (Real.sqrt 2 / Real.exp 1)) := Conjectures.Erdos.P710
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      (OMA.E710.SourceStatement.f n : ℝ) /
        ((n : ℝ) * Real.sqrt (Real.log (n : ℝ))) <
        Real.sqrt 2 / Real.exp 1 + ε :=
    (tendsto_order.1 hT).2 _ (by linarith)
  filter_upwards [hev, Filter.eventually_ge_atTop 2] with n hn hn2
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hl : (0 : ℝ) < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hr : (0 : ℝ) < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.2 hl
  have hpos : (0 : ℝ) < (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) := mul_pos hn0 hr
  rw [div_lt_iff₀ hpos] at hn
  calc (OMA.E710.SourceStatement.f n : ℝ)
      ≤ (Real.sqrt 2 / Real.exp 1 + ε) * ((n : ℝ) * Real.sqrt (Real.log (n : ℝ))) :=
        le_of_lt hn
    _ = (Real.sqrt 2 / Real.exp 1 + ε) * (n : ℝ) * Real.sqrt (Real.log n) := by ring

set_option maxHeartbeats 4000000 in
theorem Conjectures.Erdos.P710V2 :
    (
letI := Classical.propDecidable;
let HasTuple (n L : ℕ) : Prop :=
  ∃ a : Fin n → ℕ, Function.Injective a ∧
    ∀ i : Fin n, n < a i ∧ a i < n + L ∧ (i.val + 1) ∣ a i;
let f (n : ℕ) : ℕ := sInf {L : ℕ | HasTuple n L};
∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
  (f n : ℝ) ≤ (Real.sqrt 2 / Real.exp 1 + ε) * (n : ℝ) * Real.sqrt (Real.log n)
) := p710V2_bound
