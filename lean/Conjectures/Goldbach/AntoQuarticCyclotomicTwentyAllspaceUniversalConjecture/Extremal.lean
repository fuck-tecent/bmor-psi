import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.Tighten
import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.Limits

/-!
The four-position endpoint.

We combine the conductor-twenty estimates with the finite Fourier identities
adapted from @zhengjieji, Seven. The signed comparison and variable error
parameters follow the conductor-nine development. The nonnegative difference
away from the principal characters is kept in the identity below.

Licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
-/

open Filter Finset CMGold
open scoped Classical BigOperators

namespace Twenty
noncomputable section
open Twenty.Aux Twenty.ConeSelection

variable {m : ℕ} {z : O} {ε δ c C t θ η : ℝ}

theorem high_bound_sharp (hz : z ≠ 0) (hη : 0 < η) : HighBoundAt z (4+η) :=
  fun _ hθ => Window.high_component_sharp hz hθ hη

theorem signed_bound_sharp (hz : z ≠ 0) (hη : 0 < η) : SignedBoundAt z (4+η) :=
  signed_bound_of_high (high_bound_sharp hz hη)

section Finite
variable {G : Type*} [AddCommGroup G] [Fintype G] (π : O →+ G) (z : O) (U : Finset O)
    (F : Fin 4 → G → ℝ) (Δ : AddSubgroup G)

/-- The difference in the spectral lower bound on each nonprincipal character. -/
def spectralGapTerm (ξ : AddChar G ℂ) : ℝ :=
  if trivialOn Δ ξ then 0 else
    edgeForm π z (positions realPeriod) U F ξ + loss π z (positions realPeriod) U F ξ

lemma spectralGapTerm_nonneg (ξ : AddChar G ℂ) : 0 ≤ spectralGapTerm π z U F Δ ξ := by
  unfold spectralGapTerm
  split
  · exact le_rfl
  rw [add_comm, ← neg_le_iff_add_nonneg]
  exact offForm_cost6 _ _

lemma signed_gap_le (ξ : AddChar G ℂ) (θ : ℝ) :
    highLoss π z (positions realPeriod) U F θ ξ - signedLoss π z U F Δ θ ξ ≤
      spectralGapTerm π z U F Δ ξ := by
  by_cases h : trivialOn Δ ξ
  · simp [spectralGapTerm, signedLoss, h]
  by_cases hc : θ < cost6 (edgeSymbol π z (positions realPeriod) U ξ)
  · simp only [spectralGapTerm, signedLoss, highLoss, ite_eq_right h, ite_eq_left hc, sub_neg_eq_add]
    exact (add_comm _ _).le
  simpa only [signedLoss, highLoss, ite_eq_right h, ite_eq_right hc, sub_zero] using
    spectralGapTerm_nonneg π z U F Δ ξ

lemma spectralGapTerm_identity (hu : U.Nonempty) (hs : ∀ i x, x ∉ Δ → F i x = 0)
    (hd : ∀ i j, ∀ u ∈ U, π (displacement z (positions realPeriod) i j u) ∈ Δ) :
    totalMass F ^ 2 / Fintype.card Δ + (𝔼 ξ, spectralGapTerm π z U F Δ ξ) =
      (𝔼 ξ, edgeForm π z (positions realPeriod) U F ξ) +
      (𝔼 ξ, loss π z (positions realPeriod) U F ξ) := by
  rw [div_eq_mul_one_div, ← trivialOn_density, mul_expect,
    ← expect_add_distrib, ← expect_add_distrib]
  refine expect_congr rfl fun ξ _ => ?_
  by_cases h : trivialOn Δ ξ
  · rw [ite_eq_left h, mul_one, spectralGapTerm, ite_eq_left h, add_zero]
    exact (corrected_on_major π z (positions realPeriod) hu F hs hd h).symm
  rw [ite_eq_right h, mul_zero, zero_add, spectralGapTerm, ite_eq_right h]

end Finite

def totalLoss (q : FiberShell m z ε δ c C t) (g : UnitGridChoice q)
    [Fintype (Γ g.n)] : ℝ :=
  𝔼 ξ, loss (gridMap g.n) z (positions realPeriod) (unitPool m (scaleT t)) (q.F g.n) ξ

def spectralGap (q : FiberShell m z ε δ c C t) (g : UnitGridChoice q)
    [Fintype (Γ g.n)] : ℝ :=
  𝔼 ξ, spectralGapTerm (gridMap g.n) z (unitPool m (scaleT t)) (q.F g.n) (q.Δ g.n) ξ

lemma spectralGap_nonneg (q : FiberShell m z ε δ c C t) (g : UnitGridChoice q)
    [Fintype (Γ g.n)] : 0 ≤ spectralGap q g :=
  expect_nonneg fun _ _ => spectralGapTerm_nonneg _ _ _ _ _ _

lemma signed_gap_bound (q : FiberShell m z ε δ c C t) (g : UnitGridChoice q)
    [Fintype (Γ g.n)] (θ : ℝ) :
    tail q g θ - signedTail q g θ ≤ spectralGap q g := by
  rw [tail, signedTail, ← expect_sub_distrib]
  exact expect_le_expect fun _ _ => signed_gap_le _ _ _ _ _ _ _

lemma totalLoss_split (q : FiberShell m z ε δ c C t) (g : UnitGridChoice q)
    [Fintype (Γ g.n)] (θ : ℝ) :
    totalLoss q g = tail q g θ + lowTail q g θ := loss_split _ _ _ _ _ _

lemma lowTail_nonneg (q : FiberShell m z ε δ c C t) (g : UnitGridChoice q)
    [Fintype (Γ g.n)] (θ : ℝ) : 0 ≤ lowTail q g θ := by
  apply expect_nonneg
  intro ξ _
  unfold lowLoss
  split
  · exact mul_nonneg (cost6_nonneg _) (spectralPower_nonneg _ _)
  exact le_rfl

set_option maxHeartbeats 600000 in
theorem missing_gap (h : ¬ Represents z) (q : FiberShell m z ε δ c C t)
    (g : UnitGridChoice q) [Fintype (Γ g.n)] :
    totalMass (q.F g.n)^2 / Fintype.card (q.Δ g.n) + spectralGap q g ≤ totalLoss q g := by
  have hu : (unitPool m (scaleT t)).Nonempty :=
    (card_pos.mp (by rw [unitSquare_card]; positivity :
      0 < (unitSquare m (scaleT t)).card)).image _
  rw [spectralGap, spectralGapTerm_identity _ _ _ _ _ hu (q.F_support g.n) (q.displacement_mem g.n)]
  apply add_le_of_nonpos_left
  apply le_of_not_gt
  intro he
  exact h (represents_of_edge_pos (gridMap g.n) z q.b₀ (positions realPeriod) q.cell
    (unitPool m (scaleT t)) q.P (positions_units realPeriod period_equation)
    (unitPool_units m _) q.P_prime q.P_support (grid_displacement _ _ _ _ g.inj) he)

/-- The unconditional estimate for the entire Fourier loss has no cutoff in the conclusion. -/
theorem total_loss_sharp (hz : z ≠ 0) (hη : 0 < η) :
    ∀ᶠ Y : ℕ in atTop, ∀ {ε δ c C : ℝ}, 0 < ε → ε ≤ 1/1000 → 0 < δ → 0 < c → 0 < C →
      ∀ᶠ t : ℝ in atTop, Good t →
        ∀ (q : FiberShell (freezeStep Y) z ε δ c C t)
          (g : UnitGridChoice q) [Fintype (Γ g.n)],
        totalLoss q g ≤ (4+η) * q.density * totalMass (q.F g.n) := by
  obtain ⟨θ,hθ,_,hl⟩ := low_tail_limit (show 0 < η/6 by positivity) hz
  filter_upwards [hl,high_bound_sharp hz (half_pos hη) θ hθ] with Y hlo hhi ε δ c C he he' hd hc hC
  filter_upwards [hlo he he' hd hc hC,hhi (C:=C) he he' hd hc] with t h₁ h₂ ht q g inst
  rw [totalLoss_split q g θ]
  linarith only [h₁ ht q g,h₂ q g]

/-- Simultaneous conclusions at a single grid. The denominators in these bounds
are positive by the first two fields and the nonemptiness of the subgroup. -/
structure Saturated (q : FiberShell m z ε δ c C t) (g : UnitGridChoice q)
    [Fintype (Γ g.n)] (θ η : ℝ) : Prop where
  density_pos : 0 < q.density
  mass_pos : 0 < totalMass (q.F g.n)
  mass : |totalMass (q.F g.n) / (q.density * Fintype.card (q.Δ g.n)) - 4| ≤ η
  total : |totalLoss q g / (q.density * totalMass (q.F g.n)) - 4| ≤ η
  high : |tail q g θ / (q.density * totalMass (q.F g.n)) - 4| ≤ η
  signed : |signedTail q g θ / (q.density * totalMass (q.F g.n)) - 4| ≤ η
  gap : spectralGap q g ≤ η * q.density * totalMass (q.F g.n)
  comparison : tail q g θ - signedTail q g θ ≤ η * q.density * totalMass (q.F g.n)
  low : lowTail q g θ ≤ η * q.density * totalMass (q.F g.n)

private lemma normalized_close {X Y a : ℝ} (hy : 0 < Y)
    (hl : (4-a)*Y ≤ X) (hu : X ≤ (4+a)*Y) : |X/Y - 4| ≤ a := by
  rw [abs_le]
  constructor <;> linarith only [(le_div_iff₀ hy).mpr hl,(div_le_iff₀ hy).mpr hu]

private lemma saturation_arithmetic {d V M L G H S B r : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1) (hrη : 4*r ≤ η) (hd : 0 < d) (hv : 0 < V)
    (hm : (4-r) * d * V ≤ M) (hl : L = H+B) (hG : 0 ≤ G)
    (hgap : M^2 / V + G ≤ L) (hs : S ≤ H) (hs' : H-S ≤ G)
    (hB : 0 ≤ B) (hb : B ≤ r*d*M) (hh : H ≤ (4+r)*d*M) :
    0 < M ∧ |M / (d*V) - 4| ≤ η ∧ |L / (d*M) - 4| ≤ η ∧
    |H / (d*M) - 4| ≤ η ∧ |S / (d*M) - 4| ≤ η ∧
    G ≤ η*d*M ∧ H-S ≤ η*d*M ∧ B ≤ η*d*M := by
  have hp : 0 < M := lt_of_lt_of_le (mul_pos (mul_pos (by linarith only [hr']) hd) hv) hm
  have h₁ : (4-r)*d*M ≤ M^2 / V := by
    rw [le_div_iff₀ hv, mul_right_comm, sq M]
    exact mul_le_mul_of_nonneg_right hm hp.le
  have h₂ : M ≤ (4+2*r)*d*V := by
    apply le_of_mul_le_mul_right _ hp
    rw [sq] at hgap
    have hx := (div_le_iff₀ hv).mp (show M*M/V ≤ (4+2*r)*d*M by
      linarith only [hG,hgap,hb,hh,hl])
    linarith only [hx]
  have h₃ := mul_le_mul_of_nonneg_right hrη (mul_pos hd hp).le
  have h₄ := mul_pos hr (mul_pos hd hp)
  have h₅ := mul_le_mul_of_nonneg_right hrη (mul_pos hd hv).le
  have h₆ := mul_pos hr (mul_pos hd hv)
  refine ⟨hp,normalized_close (mul_pos hd hv) ?_ ?_,
    normalized_close (mul_pos hd hp) ?_ ?_,normalized_close (mul_pos hd hp) ?_ ?_,
    normalized_close (mul_pos hd hp) ?_ ?_,?_,?_,?_⟩
  all_goals linarith only [hm,hl,hG,hgap,hs,hs',hB,hb,hh,h₁,h₂,h₃,h₄,h₅,h₆]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- If the target were missing, the four bounds would all have to be sharp
on every sufficiently late admissible grid for the selected parameters. -/
theorem saturation_of_missing (h : ¬ Represents z) (hη : 0 < η) :
    ∃ ε θ : ℝ, 0 < ε ∧ ε ≤ 1/1000 ∧ 0 < θ ∧ θ ≤ 1 ∧
      ∀ᶠ Y : ℕ in atTop, ∀ {δ c C : ℝ}, 0 < δ → 0 < c → 0 < C →
        ∀ᶠ t : ℝ in atTop, Good t →
        ∀ (q : FiberShell (freezeStep Y) z ε δ c C t)
          (g : UnitGridChoice q) [Fintype (Γ g.n)], Saturated q g θ η := by
  have hz : z ≠ 0 := by rintro rfl; exact h represents_zero
  let r := min 1 (η/4)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 := min_le_left _ _
  have hrη : 4*r ≤ η := by linarith only [show r ≤ η/4 from min_le_right _ _]
  obtain ⟨ε,he,he',hmass⟩ := mass_near_four (show 4-r < 4 by linarith)
  obtain ⟨θ,hθ,hθ',hlow⟩ := low_tail_limit (show 0 < r/3 by positivity) hz
  refine ⟨ε,θ,he,he',hθ,hθ',?_⟩
  filter_upwards [hlow,high_bound_sharp hz hr θ hθ] with Y hl hh δ c C hd hc hC
  filter_upwards [hl he he' hd hc hC,hh (C:=C) he he' hd hc,scaleT_log,
    hmass (m:=freezeStep Y) (z:=z) (c:=c) (C:=C) hd] with t hb hu ht hm hg q g inst
  have hb' := hb hg q g
  rw [show 3*(r/3) = r by ring] at hb'
  have hp := q.density_pos ht.1
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := saturation_arithmetic hr hr' hrη hp
    (by positivity : (0:ℝ) < Fintype.card (q.Δ g.n)) (hm q g) (totalLoss_split q g θ)
    (spectralGap_nonneg q g) (missing_gap h q g) (signed_le_tail q g θ)
    (signed_gap_bound q g θ) (lowTail_nonneg q g θ) hb' (hu q g)
  exact ⟨hp,h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩

/-- Arbitrarily late examples with the same four ratios and the same small
spectral difference, giving an explicit nonvacuity statement. -/
theorem saturated_grids_of_missing (h : ¬ Represents z) (hη : 0 < η) :
    ∃ ε θ : ℝ, 0 < ε ∧ ε ≤ 1/1000 ∧ 0 < θ ∧ θ ≤ 1 ∧
      ∀ᶠ Y : ℕ in atTop, ∃ δ c C : ℝ, 0 < δ ∧ 0 < c ∧ 0 < C ∧
        ∃ᶠ t : ℝ in atTop, Good t ∧
          ∃ (q : FiberShell (freezeStep Y) z ε δ c C t) (g : UnitGridChoice q),
          let _ : Fintype (Γ g.n) := @Fintype.ofFinite _ g.finite
          Saturated q g θ η := by
  have hz : z ≠ 0 := by rintro rfl; exact h represents_zero
  obtain ⟨ε,θ,he,he',hθ,hθ',hY⟩ := saturation_of_missing h hη
  refine ⟨ε,θ,he,he',hθ,hθ',?_⟩
  filter_upwards [hY] with Y h₁
  obtain ⟨δ,c,C,hd,hc,hC,hg⟩ := scaleT_unit_grid (freezeStep_pos Y) hz he he'
  refine ⟨δ,c,C,hd,hc,hC,?_⟩
  intro hn
  obtain ⟨t,ht,⟨q,⟨g⟩⟩,h₂,h₃⟩ := good_late (hg.and ((h₁ hd hc hC).and hn))
  let _ : Fintype (Γ g.n) := @Fintype.ofFinite _ g.finite
  exact h₃ ⟨ht,q,g,h₂ ht q g⟩

end
end Twenty
