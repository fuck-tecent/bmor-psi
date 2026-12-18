import Mathlib
import Conjectures.Erdos.P1101.BlockParamsSetup
import Conjectures.Erdos.P1101.ModularExclusion
import Conjectures.Erdos.P1101.DeletionTelescope

noncomputable section
open scoped Classical

namespace Conjectures.Erdos.P1101
open GeoParams

namespace GeoLarge

variable {K m : ℕ} {δ ξ α : ℝ} (large : GeoLarge K δ ξ m)

def blockParams (ha : (3 : ℝ) / 4 ≤ α) (haK : α ≤ (K : ℝ)) : BlockParams where
  toBlockSchedule := large.schedule
  r := rVal K
  δ := δ
  g := gVal K
  γ := gammaVal K
  ε := epsVal K δ
  a := aVal K
  θ := thetaVal K
  β := betaVal K δ
  c_star := cStarVal K δ
  α := α
  X := XVal K m
  Y := YVal m
  b := bVal K m
  R0 := R0Val m
  t := tVal K m
  ρ := rhoVal K m
  h_bit := BlockEnergy.energyHeight m
  hm_two := large.hm
  hα := ha
  hαK := haK
  hβ := beta_pos K δ
  hg := g_pos K
  hγ := gamma_pos large.hK
  hcost := cStar_pos K δ
  hε := eps_pos K large.hδ
  ha := a_pos K
  hθ := (theta_pos K).le
  hdepth := radius_nonneg (K := K) le_rfl
  hX := rfl
  hY := zero_lt_one.trans (Y_gt_one large.hm)
  hb := rfl
  hscale := large.depth_scale
  hradius := R0_pos large.hm
  hshort := large.short
  hsize := large.size_bound ha
  hrank := large.rank_small
  ht := rfl
  ht_top := large.t_le
  hρ := rho_pos K large.hm
  hρ_top := large.rho_le
  hbit := rfl
  hcontract := large.energy_contract
  henergy := large.energy_error
  hcharge := charge_bound K large.hδ
  hfinal := large.rho_last
  horders := large.orders
  hbudget := large.budget
  hclue := large.clue_rpow
  hinit_cost := large.init_cost ha haK
  hcarry_cost := large.carry_cost ha haK

theorem uniform_supply {Q U : Finset ℕ} {ha : (3 : ℝ) / 4 ≤ α} {haK : α ≤ (K : ℝ)}
    (data : BlockData (large.blockParams ha haK) Q U) (coeff : ℕ → ℤ)
    (hU : (m : ℝ) ^ (1 + ξ) ≤ (U.card : ℝ))
    (hsparse : SparseResidueAt (2 * K) (rVal K) (cStarVal K δ) (ξ / 2) m) :
    UniformBgSupply data coeff := by
  intro π noise stage depth hstage hdepth hprior
  obtain ⟨haxis, hfinite, hheight, hcost⟩ :=
    prior_stage_bg_bounds data coeff π noise hstage hdepth hprior
  exact large.bad_pool_le_of_sparse hU data.pairU hfinite haxis hheight hcost hsparse

end GeoLarge

theorem geo_control (K : ℕ) (hK : 1 ≤ K) (δ : ℝ) (hδ : 0 < δ) :
    ∃ β : ℝ, 0 < β ∧ ∀ ξ : ℝ, 0 < ξ → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
    ∃ s : ℕ, 4 * s ≤ m ∧
    ∀ (Q U : Finset ℕ) (α : ℝ) (c : ℕ → ℤ) (L : ℕ),
      Disjoint Q U →
      (∀ a ∈ Q ∪ U, 0 < a) →
      (∀ a ∈ Q ∪ U, ∀ b ∈ Q ∪ U, a ≠ b → Nat.Coprime a b) →
      m ≤ 4 * Q.card → Q.card ≤ m →
      (m : ℝ) ^ (1 + ξ) ≤ (U.card : ℝ) →
      (3 : ℝ) / 4 ≤ α → α ≤ (K : ℝ) →
      (∀ q ∈ Q, (m : ℝ) ^ α ≤ (q : ℝ) ∧ (q : ℝ) ≤ (m : ℝ) ^ K) →
      (∀ y ∈ U, (m : ℝ) ^ α ≤ (y : ℝ) ∧ (y : ℝ) ≤ (m : ℝ) ^ K ∧
        (y : ℝ) ≤ (m : ℝ) ^ (α + β)) →
      (L : ℝ) ≤ (m : ℝ) ^ (β * (m : ℝ)) →
      ((((U.powersetCard s).filter (fun T =>
        ∃ l : ℕ, 1 ≤ l ∧ l ≤ L ∧ ∀ q ∈ Q, ∃ v : ℤ,
          (l : ℤ) * (∏ y ∈ U \ T, (y : ℤ)) ≡ c q * v [ZMOD (q : ℤ)] ∧
          |(v : ℝ)| ≤ (q : ℝ) * (m : ℝ) ^ ((-1 : ℝ) + 1 / 20000))).card : ℝ) /
        ((U.powersetCard s).card : ℝ)) ≤ δ := by
  refine ⟨betaVal K δ, beta_pos K δ, ?_⟩
  intro ξ hξ
  obtain ⟨first, hfirst⟩ := exists_geo_m0 hK hδ hξ
  obtain ⟨second, hsecond⟩ := sparse_residue_planes (2 * K) (rVal K) (cStarVal K δ) (ξ / 2)
    (cStar_pos K δ) (half_pos hξ)
  refine ⟨max first second, ?_⟩
  intro m hm
  have large := hfirst m ((le_max_left _ _).trans hm)
  have hsparse : SparseResidueAt (2 * K) (rVal K) (cStarVal K δ) (ξ / 2) m :=
    hsecond m ((le_max_right _ _).trans hm)
  refine ⟨large.schedule.s_total, large.sample_room, ?_⟩
  intro Q U α coeff L hdisj hpos hpair hlow hhigh hU ha haK hQrange hUrange hL
  have data : BlockData (large.blockParams ha haK) Q U :=
    ⟨hdisj, hpos, fun _ hleft _ hright => hpair _ hleft _ hright, hlow, hhigh,
      large.m_lt_card hU, hQrange, hUrange⟩
  exact clue_prob_le_of_supply data coeff (large.uniform_supply data coeff hU hsparse) hL

end Conjectures.Erdos.P1101
