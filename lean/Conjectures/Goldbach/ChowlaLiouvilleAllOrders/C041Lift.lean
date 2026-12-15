import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C039CentralLift

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.Lift.Loss
/-! # Absorbing the two mixing errors with a uniform polynomial density loss -/

noncomputable section

namespace Chowla.Lift

open Filter Chowla.PrimeTwist.Spectrum
noncomputable section

def maxDen (k : ℕ) (t : ℝ) := (2 * residueCost k / t)^2

def retained (k : ℕ) (t : ℝ) := t^2 / maxDen k t

def errorBound (k : ℕ) (t : ℝ) := errorCost k locationCost (retained k t)

variable {Y Q t : ℝ} {k N : ℕ}

theorem maxDen_pos (hk : 0 < k) (ht : 0 < t) : 0 < maxDen k t := by
  have := residueCost_pos hk
  unfold maxDen
  positivity

theorem retained_pos (hk : 0 < k) (ht : 0 < t) : 0 < retained k t :=
  div_pos (pow_pos ht _) (maxDen_pos hk ht)

theorem errorBound_pos (hk : 0 < k) (ht : 0 < t) : 0 < errorBound k t := by
  have := retained_pos hk ht
  have := locationCost_pos
  have := zero_lt_one.trans_le (cost_pos k)
  unfold errorBound errorCost gain
  positivity

theorem retained_eq (k : ℕ) (t : ℝ) :
    retained k t = t^4 / (2*residueCost k)^2 := by
  unfold retained maxDen
  rw [div_pow,div_div_eq_mul_div]
  ring

/-- Numerical conditions at the last height. No condition here depends on
the graph, frequency values, initial height, or prescribed density. -/
structure MixingSize (N : ℝ) (k : ℕ) : Prop where
  residue : 4 * (discrepancyConst * 2) * N^(-(2:ℝ)/3) ≤ N^(-(1:ℝ)/10)
  modulus : 4 * (2 * residueCost k)^2 * N^((1:ℝ)/5) ≤ N^((1:ℝ))
  location : (2 * (2 * residueCost k)^2 *
    (2 * (discrepancyConst * (4*(2*width k+1)+1)) + locationCost)) * N^(-(2:ℝ)/3) ≤
      N^(-(2:ℝ)/5)

theorem eventually_mixing_size (k : ℕ) : ∀ᶠ N : ℝ in atTop, MixingSize N k := by
  filter_upwards [Paths.absorb (by norm_num : -(2:ℝ)/3 < -1/10)
    (4 * (discrepancyConst * 2)),
    Paths.absorb (by norm_num : (1:ℝ)/5 < 1) (4 * (2 * residueCost k)^2),
    Paths.absorb (by norm_num : -(2:ℝ)/3 < -2/5)
      (2 * (2 * residueCost k)^2 *
        (2 * (discrepancyConst * (4*(2*width k+1)+1)) + locationCost))] with N h1 h2 h3
  exact ⟨h1,h2,h3⟩

theorem MixingSize.residue_le (h : MixingSize N k)
    (ht : (N:ℝ)^(-(1:ℝ)/10) ≤ t) : residueError N ≤ t/4 := by
  unfold residueError
  linarith only [h.residue,ht]

theorem MixingSize.den_lt (h : MixingSize N k) (hs : Scale Y Q N)
    (ht : (N:ℝ)^(-(1:ℝ)/10) ≤ t) : maxDen k t < Q := by
  have hn := hs.npos
  have ht0 := (Real.rpow_pos_of_pos hn _).trans_le ht
  have h1 : t⁻¹ ≤ (N:ℝ)^((1:ℝ)/10) := by
    rw [neg_div,Real.rpow_neg hn.le] at ht
    exact inv_le_of_inv_le₀ (by positivity) ht
  have h2 : (t⁻¹)^2 ≤ (N:ℝ)^((1:ℝ)/5) := by
    apply (pow_le_pow_left₀ (by positivity) h1 2).trans
    rw [← Real.rpow_mul_natCast hn.le]
    norm_num
  have hm := h.modulus
  rw [Real.rpow_one] at hm
  unfold maxDen
  rw [div_eq_mul_inv,mul_pow]
  linarith only [mul_le_mul_of_nonneg_left h2 (sq_nonneg (2 * residueCost k)),
    hm,hs.count,hs.qpos]

theorem MixingSize.location_le (h : MixingSize N k) (hs : Scale Y Q N) (hk : 0 < k)
    (ht : (N:ℝ)^(-(1:ℝ)/10) ≤ t) :
    locationError (width k) N + locationCost / Y ≤ retained k t / 2 := by
  have hn := hs.npos
  have hY := hs.ypos
  have ha := residueCost_pos hk
  have hb := locationCost_pos
  have hu : Y⁻¹ ≤ (N:ℝ)^(-(2:ℝ)/3) := by
    have hdiv := one_div_le_one_div_of_le hn hs.size
    rw [one_div,one_div] at hdiv
    apply hdiv.trans
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [hs.n16]) (by norm_num)
  have h4 : (N:ℝ)^(-(2:ℝ)/5) ≤ t^4 := by
    apply le_trans _ (pow_le_pow_left₀ (by positivity) ht 4)
    rw [← Real.rpow_mul_natCast hn.le]
    norm_num
  have hε := h.location.trans h4
  have hcost := mul_le_mul_of_nonneg_left hu hb.le
  rw [retained_eq, le_div_iff₀ (by norm_num), le_div_iff₀ (by positivity)]
  unfold locationError
  rw [div_eq_mul_inv locationCost Y]
  linarith only [hε,mul_le_mul_of_nonneg_right hcost (sq_nonneg (2*residueCost k))]

end
end Chowla.Lift
end

-- Chowla.Lift.Density
/-! # Polynomial dependence on the density of the prescribed graph -/

noncomputable section

namespace Chowla.Lift

open Filter Chowla.Paths Chowla.PrimeTwist.Spectrum
noncomputable section

/-- The universal choices are deliberately small. -/
def densityGap : ℝ := 1 / 10^12

def cutFraction : ℝ := 1 / (1000 * arithmeticConst)

def cutoff (δ : ℝ) := testCut arithmeticConst cutFraction (δ/8) 0

def degree (δ : ℝ) := (floorDeg arithmeticConst (δ/8) (cutoff δ) / 2) / 2

theorem arith_ge : 1 ≤ arithmeticConst := by unfold arithmeticConst; norm_num
theorem cut_pos : 0 < cutFraction := by
  have := arithmeticConst_pos
  unfold cutFraction
  positivity

theorem cut_small : 192 * cutFraction ≤ 1 ∧ 4 * arithmeticConst * cutFraction ≤ 1 := by
  unfold cutFraction arithmeticConst
  norm_num

variable {δ : ℝ}

theorem cutoff_bounds (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    0 < cutoff δ ∧ arithmeticConst * cutoff δ ≤ (side arithmeticConst (δ/8) / 2) / 2 :=
  testCut_small arith_ge (by positivity) (by linarith) cut_pos cut_small.2 le_rfl

theorem degree_le_one (hδ : 0 < δ) (hδ' : δ ≤ 1) : degree δ ≤ 1 := by
  have hs := side_le_one arith_ge (by positivity : 0 < δ/8) (by linarith)
  unfold degree
  linarith [show floorDeg arithmeticConst (δ/8) (cutoff δ) ≤ side arithmeticConst (δ/8)
    from min_le_left _ _]

theorem degree_lower : ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    c * δ^256 ≤ degree δ := by
  obtain ⟨A,hA,h⟩ := testCut_range arithmeticConst_pos cut_pos
  obtain ⟨c,hc,hc'⟩ := ((bound_floorDeg hA 29 arithmeticConst_pos).div
    (by norm_num : (0:ℝ) < 2)).div (by norm_num : (0:ℝ) < 2)
  refine ⟨c/8^256,by positivity,?_⟩
  intro δ hδ hδ'
  rw [div_mul_eq_mul_div, mul_div_assoc, ← div_pow]
  exact hc' (δ/8) _ (h _ 0 (by positivity) (by linarith) le_rfl (by linarith))

theorem eventually_degree :
    ∀ᶠ N : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → N^(-densityGap) ≤ δ →
      N^(-(1:ℝ)/10) ≤ degree δ := by
  obtain ⟨A,hA,h⟩ := testCut_range arithmeticConst_pos cut_pos
  have hp := ((bound_floorDeg hA 29 arithmeticConst_pos).div
    (by norm_num : (0:ℝ) < 2)).div (by norm_num : (0:ℝ) < 2)
  have hg : densityGap * ((24 + 8 * 29 : ℕ) : ℝ) < 1/10 := by
    unfold densityGap; norm_num
  filter_upwards [hp.absorb hg] with N hN
  intro δ hδ hδ' hlo
  have hh := hN (δ/8) (cutoff δ)
    (h _ 0 (by positivity) (by linarith) le_rfl (by linarith)) (by linarith)
  simpa only [neg_div,degree] using hh

end
end Chowla.Lift
end

-- Chowla.Lift.Finish
/-! # Applying both mixing estimates to the last surviving graph -/

noncomputable section

namespace Chowla.Lift

open Finset Filter Chowla.Paths
noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α] {E G : Edges α}
  {X φ ψ : α → ℝ} {P : Finset ℕ} {U W : Finset α} {V : ℕ → Finset α}
  {Y Q H t D σ β : ℝ} {k m : ℕ}

omit [Fintype α] [DecidableEq α] in
theorem Synchronized.larger (h : Synchronized G U X φ P k Y Q H t D σ)
    (hle : G ≤ E) (hu : U ⊆ W) : Synchronized E W X φ P k Y Q H t D σ := by
  obtain ⟨S,b,z,hb,hB,hS,hc,hz,hφ⟩ := h
  refine ⟨S,b,z,hb,hB,hS.trans hu,hc.trans ?_,hz,hφ⟩
  exact Nat.cast_le.mpr (sum_le_sum fun x _ => sum_le_sum fun y _ => card_le_card (hle x y))

theorem left_reserve (h : Design (1/Y) (kernel Y P E) U W V t D σ β)
    (hy : 0 < Y) (ht : t ≤ 1) (hs : 24 * σ ≤ t^3) :
    U ⊆ V 4 ∧ D/2 * Y + 2 * (σ*Y) ≤ U.card := by
  have ht0 := h.dpos.le.trans h.small
  have hl : t^3 ≤ t := by
    simpa only [pow_one] using pow_le_pow_of_le_one ht0 ht (show 1 ≤ 3 by decide)
  have hle : D/2 + 2*σ ≤ t := by linarith [h.small]
  refine ⟨?_,?_⟩
  · apply subset_trans _ (h.nested (Nat.zero_le 4))
    rw [h.start]
    exact subset_union_left
  rw [← mul_assoc,← add_mul]
  exact (mul_le_mul_of_nonneg_right hle hy.le).trans ((mass_ge hy).mp h.left)

/-- All remaining quantitative data at the terminal height. -/
structure LastScale (Y Q : ℝ) (P : Finset ℕ) (k : ℕ) : Prop where
  scale : Scale Y Q P.card
  exponent_small : 16 * (exponent k : ℝ) ≤ Real.log Y
  wide : 2 * width k ≤ Y
  loss : MixingSize P.card k

theorem LastScale.apply (h : LastScale Y Q P k) (hk : 0 < k)
    (hp : Positions E X P Y Q) (hH : 1 ≤ H)
    (hφ : Phase E ψ k (1 / (10*(m*H)))) (hm : Q^(rounds Y) ≤ (m:ℝ))
    (hψ : ∀ x, Near (m * ψ x - φ x) 0)
    (hd : Design (1/Y) (kernel Y P E) U W V t D σ β)
    (ht : t ≤ 1) (hs : 24 * σ ≤ t^3) (hσ : 0 < σ) (hβ : 0 < β)
    (hD : (P.card:ℝ)^(-(1:ℝ)/10) ≤ D/2)
    (htwist : TwistedMix E (V 4) P k (Y^(exponent k)) (residueError P.card) (residueCost k))
    (hspace : SpatialMix E (V 4) X P Y Q (width k) (locationError (width k) P.card) locationCost) :
    Synchronized E (V 4) X φ P k Y Q (1 / (10*H)) (maxDen k (D/2))
      (errorBound k (D/2)) (retained k (D/2)) := by
  have hy := hp.ypos
  have hm' := (pow_pos hp.qpos (rounds Y)).trans_le hm
  have hH' := zero_lt_one.trans_le hH
  have hP := Nat.cast_pos.mp h.scale.npos
  obtain ⟨hu,hU⟩ := left_reserve hd hy ht hs
  have hd' : 0 < D/2 := half_pos hd.dpos
  have hmin (x) (hx : x ∈ V 4) : D/2*(P.card : ℝ)^2 ≤ (row E (V 4) x).card :=
    (mul_le_mul_of_nonneg_right (half_le_self hd.dpos.le) (sq_nonneg _)).trans
      (design_minimum hy hP hd x hx)
  have hwalk := h.scale.walk_size _ (hp.card_bound (V 4))
  have hfinal := hp.high_lift hk hP hφ (by positivity)
    (fun x hx => h.scale.degree hD (hmin x hx)) hwalk
    (h.scale.power_bound k) (h.scale.small_error h.exponent_small hm hH)
    hd' hmin (design_reaches hy hP hβ hd) hu hU (by positivity)
    (h.scale.factors hD h.exponent_small) htwist (h.loss.residue_le hD)
    (maxDen_pos hk hd') le_rfl (h.loss.den_lt h.scale hD)
    h.wide locationCost_pos.le (h.loss.location_le h.scale hk hD) hspace
  have hret := hfinal.return_scale (fun x _ => hψ x)
  rw [show (m:ℝ) * (1/(10*(m*H))) = 1/(10*H) by field_simp] at hret
  exact hret

/-- Terminal statement including its coefficient and denominator constants. -/
def Terminal (Y Q : ℝ) (P : Finset ℕ) (k : ℕ) : Prop :=
  ∀ {α : Type*} [Fintype α] [DecidableEq α] {E : Edges α} {X φ ψ : α → ℝ}
    {U W : Finset α} {V : ℕ → Finset α} {H t D σ β : ℝ} {m : ℕ},
    Positions E X P Y Q → 1 ≤ H →
    Phase E ψ k (1 / (10*(m*H))) → Q^(rounds Y) ≤ (m:ℝ) →
    (∀ x, Near (m * ψ x - φ x) 0) →
    Design (1/Y) (kernel Y P E) U W V t D σ β →
    t ≤ 1 → 24 * σ ≤ t^3 → 0 < σ → 0 < β → (P.card:ℝ)^(-(1:ℝ)/10) ≤ D/2 →
    Synchronized E (V 4) X φ P k Y Q (1 / (10*H)) (maxDen k (D/2))
      (errorBound k (D/2)) (retained k (D/2))

open ErdosGRH Chowla.PrimeTwist

theorem eventually_terminal (hGRH : DirichletLNonvanishingRightOfHalf) (hk : 0 < k) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 1000000 ≤ Q → Q ^ 3 ≤ Y →
      Terminal Y Q (dyadicPrimes Q) k := by
  filter_upwards [eventually_scale hGRH,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (16 * (exponent k : ℝ))),
    eventually_ge_atTop (2*width k),
    eventually_counts hGRH (eventually_mixing_size k),
    eventually_twisted hGRH (exponent k) (Nat.cast_nonneg _),
    eventually_spatial hGRH] with Y hs hex hw hm htw hsp
  intro Q hq hu α inst dec E X φ ψ U W V H t D σ β m hp hH hφ hl hψ hd ht hs' hσ hβ hD
  have hlast : LastScale Y Q (dyadicPrimes Q) k := ⟨hs Q hq hu,hex,hw,hm Q hq hu⟩
  have hQ := hlast.scale
  have hN := Nat.cast_pos.mp hQ.npos
  refine hlast.apply hk hp hH hφ hl hψ hd ht hs' hσ hβ hD ?_ ?_
  · have hh := htw Q hQ.lower hQ.upper hN E X hp (V 4) k hk
    rw [Real.rpow_natCast] at hh
    exact hh
  exact hsp Q hQ.lower hQ.upper hN E X hp (V 4) (width k) (by unfold width cost; positivity)

end
end Chowla.Lift
end

-- Chowla.Lift.Polynomial
/-! # One common polynomial loss for all three conclusions -/

noncomputable section

namespace Chowla.Lift

noncomputable section

variable {k : ℕ} {δ K Y Q H t : ℝ}

theorem density_retained (hk : 0 < k) :
    ∃ K : ℝ, 0 < K ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      0 < degree δ ∧ δ^1024 ≤ K * retained k (degree δ) := by
  obtain ⟨c,hc,h⟩ := degree_lower
  have hr := residueCost_pos hk
  refine ⟨(2*residueCost k)^2 / c^4,by positivity,?_⟩
  intro δ hδ hu
  have hd := h δ hδ hu
  refine ⟨(by positivity : 0 < c*δ^256).trans_le hd,?_⟩
  rw [retained_eq, div_mul_div_comm, mul_comm (c^4),mul_div_mul_left _ _ (by positivity),
    le_div_iff₀ (by positivity)]
  rw [show δ^1024 * c^4 = (c * δ^256)^4 by
    rw [mul_pow,← pow_mul, mul_comm]]
  exact pow_le_pow_left₀ (by positivity) hd 4

def polynomialCost (k : ℕ) (K : ℝ) :=
  (2 * cost k)^5 * (1 + (1 + 2*locationCost*K) * 4^k)

theorem density_costs (hk : 0 < k) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hK : 0 < K) (ht : 0 < t) (ht' : t ≤ 1)
    (h : δ^1024 ≤ K * retained k t) :
    maxDen k t ≤ K/δ^1024 ∧ errorBound k t ≤ polynomialCost k K / δ^1024 := by
  have hb := maxDen_pos hk ht
  have hμ := retained_pos hk ht
  have h1 : δ^1024 ≤ 1 := pow_le_one₀ hδ.le hδ'
  have h2 : δ^1024 / retained k t ≤ K := (div_le_iff₀ hμ).mpr h
  constructor
  · rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ maxDen k t * (K * retained k t) := mul_le_mul_of_nonneg_left h hb.le
      _ = K * t^2 := by unfold retained; field_simp
      _ ≤ K := mul_le_of_le_one_right hK.le (pow_le_one₀ ht.le ht')
  have hl := locationCost_pos
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2*locationCost)
  rw [le_div_iff₀ (by positivity)]
  unfold errorBound errorCost polynomialCost gain
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by unfold cost; positivity)
  have h4 : (1 + 2 * locationCost / retained k t) * δ^1024 ≤ 1 + 2*locationCost*K := by
    rw [add_mul,one_mul,div_mul_eq_mul_div,mul_div_assoc]
    exact add_le_add h1 h3
  rw [add_mul,one_mul,mul_right_comm _ ((4:ℝ)^k)]
  exact add_le_add h1 (mul_le_mul_of_nonneg_right h4 (by positivity))

variable {α : Type*} {E : Edges α} {V : Finset α} {X φ : α → ℝ} {P : Finset ℕ}
  {B C μ B' C' μ' : ℝ}

theorem Synchronized.weaken
    (h : Synchronized E V X φ P k Y Q H B C μ)
    (hy : 0 ≤ Y) (hq : 0 ≤ Q) (hH : 0 ≤ H)
    (hb : B ≤ B') (hc : C ≤ C') (hμ : μ' ≤ μ) :
    Synchronized E V X φ P k Y Q H B' C' μ' := by
  obtain ⟨S,b,z,hb0,hb1,hs,he,hz,hp⟩ := h
  refine ⟨S,b,z,hb0,hb1.trans hb,hs,le_trans ?_ he,hz.trans ?_,?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hμ hy) (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity))
      (by positivity)
  intro x hx
  obtain ⟨a,ha⟩ := hp x hx
  exact ⟨a,ha.trans (mul_le_mul_of_nonneg_right hc (by positivity))⟩

/-- Uniform power 1024. Its multiplicative constant is independent of Y, Q,
the phases and the graph. -/
theorem polynomial (hk : 0 < k) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {α : Type*} {E : Edges α} {V : Finset α}
      {X φ : α → ℝ} {P : Finset ℕ} {Y Q H δ : ℝ},
      0 < Y → 0 < Q → 0 < H → 0 < δ → δ ≤ 1 →
      Synchronized E V X φ P k Y Q H (maxDen k (degree δ))
        (errorBound k (degree δ)) (retained k (degree δ)) →
      Synchronized E V X φ P k Y Q H (A / δ^1024) (A / δ^1024) (δ^1024 / A) := by
  obtain ⟨K,hK,h⟩ := density_retained hk
  let A := max 1 (max K (polynomialCost k K))
  have ha : 1 ≤ A := le_max_left _ _
  have hka : K ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hca : polynomialCost k K ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨A,ha,?_⟩
  intro α E V X φ P Y Q H δ hy hq hh hd hd' hsync
  obtain ⟨ht,hμ⟩ := h δ hd hd'
  obtain ⟨hb,hc⟩ := density_costs hk hd hd' hK ht (degree_le_one hd hd') hμ
  exact hsync.weaken hy.le hq.le hh.le
    (hb.trans (div_le_div_of_nonneg_right hka (by positivity)))
    (hc.trans (div_le_div_of_nonneg_right hca (by positivity)))
    ((div_le_iff₀ (zero_lt_one.trans_le ha)).mpr (hμ.trans (by
      rw [mul_comm _ A]
      exact mul_le_mul_of_nonneg_right hka (retained_pos hk ht).le)))

end
end Chowla.Lift
end

-- Chowla.Lift.Iterate
/-! # Iterating the scalar lift and descending to the prescribed frequencies -/

noncomputable section

namespace Chowla.Lift

open Filter Finset Chowla.Paths Chowla.PrimeTwist.Spectrum
noncomputable section

universe u
variable {α : Type u} [Fintype α] [DecidableEq α] {E : Edges α} {U W : Finset α}
  {V : ℕ → Finset α} {X φ : α → ℝ} {P : Finset ℕ} {Y Q H δ : ℝ} {k : ℕ}

/-- All steps use the same side, degree, and path thresholds. -/
def LiftParams (N δ : ℝ) :=
  Round N (side arithmeticConst (δ/8) / 2) (floorDeg arithmeticConst (δ/8) (cutoff δ) / 2)
    (cutoff δ) (beta arithmeticConst (δ/8) (cutoff δ) / 2)

def strong (δ : ℝ) :=
  supply (side arithmeticConst (δ/8) / 2) (beta arithmeticConst (δ/8) (cutoff δ) / 2)

theorem eventually_params : ∀ᶠ N : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    N ^ (-densityGap) ≤ δ → LiftParams N δ := by
  have hg : densityGap * 1557 < 1/20000 := by unfold densityGap; norm_num
  filter_upwards [eventually_stage arith_ge cut_pos cut_small.1 hg] with N hN
  intro δ hd hd' hl
  exact hN (δ/8) 0 (by positivity) (by linarith) le_rfl (by linarith) (by linarith)

set_option maxHeartbeats 700000 in
theorem iterate (hk : 0 < k) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hp : Positions E X P Y Q) (hsym : Balanced E) (hH : 0 < H)
    (hφ : Phase E φ k (1/(10*H)))
    (hP : 0 < P.card) (hn : (rounds Y : ℝ)*stageLoss P.card ≤ totalLoss P.card)
    (hseed : Sized (frame hp k hH φ) (cutoff δ) (strong δ))
    (hparams : LiftParams P.card δ)
    (hprep : Prepared Y P E (δ/8) (cutoff δ) U W V) :
    ∃ G : Edges α, G ≤ E ∧ Progress (frame hp k hH φ) (cutoff δ) (strong δ) (rounds Y) G ∧
      ∃ U' W' V', Paths.Ready Y P G (δ/8) (cutoff δ) U' W' V' := by
  have hs := cutoff_bounds hd hd'
  have hb := beta_pos arithmeticConst_pos (by positivity : 0 < δ/8) hs.1
  let F := frame hp k hH φ
  let T := Progress F (cutoff δ) (strong δ)
  have hi : T 0 E := Progress.initial hseed (frame_respects hp hH hφ)
  have hsub : ∀ ⦃i G L⦄, T i G → L ≤ G → T i L :=
    fun _ _ _ ht he => Progress.sub ht he
  have hstep := hprep.iterate hp hsym hP T hi hsub (rounds Y) hn
  suffices h : ∃ G : Edges α, G ≤ E ∧ Balanced G ∧ T (rounds Y) G ∧
      ∃ U' W' V', Paths.Ready Y P G (δ/8) (cutoff δ) U' W' V' by
    obtain ⟨G,hG,_,ht,hr⟩ := h
    exact ⟨G,hG,ht,hr⟩
  apply hstep
  intro j _ G hG hsym' ht U' W' V' hr
  have nextRound := Progress.advance (F := F) (n := j) (E := G)
    (t := side arithmeticConst (δ/8) / 2)
    (d := floorDeg arithmeticConst (δ/8) (cutoff δ) / 2)
    (σ := cutoff δ) (β := beta arithmeticConst (δ/8) (cutoff δ) / 2)
    (C := arithmeticConst) (Y := Y) (U := U') (W := W') (V := V')
    ht hk hsym' (hp.sub hG) hr.design (half_pos hb) hr.majorant hs.2 hparams
  exact nextRound

theorem descend (hd : 0 < δ) (hd' : δ ≤ 1)
    (hp : Positions E X P Y Q) (hH : 1 ≤ H)
    (hparams : LiftParams P.card δ) (hdeg : (P.card:ℝ)^(-(1:ℝ)/10) ≤ degree δ)
    (ht : Terminal.{u} Y Q P k) (G : Edges α) (hle : G ≤ E)
    (hpr : Progress (frame hp k (zero_lt_one.trans_le hH) φ) (cutoff δ) (strong δ) (rounds Y) G)
    (hr : Paths.Ready Y P G (δ/8) (cutoff δ) U W V) :
    Synchronized E univ X φ P k Y Q (1/(10*H)) (maxDen k (degree δ))
      (errorBound k (degree δ)) (retained k (degree δ)) := by
  have hs := (cutoff_bounds hd hd').1
  have hb := beta_pos arithmeticConst_pos (by positivity : 0 < δ/8) hs
  have hle' := side_le_one arith_ge (by positivity : 0 < δ/8) (by linarith)
  obtain ⟨m,ψ,hm,hψ,hphase⟩ := hpr.final
  apply Synchronized.larger (U := V 4) _ hle (subset_univ _)
  unfold LiftParams Round at hparams
  exact ht (hp.sub hle) hH hphase hm hψ hr.design (by linarith)
    hparams.small hs (half_pos hb) hdeg

end
end Chowla.Lift
end

-- Chowla.Lift.Scalar
/-! # The scalar synchronization theorem for prescribed labelled edges -/

noncomputable section

namespace Chowla.Lift

open Filter Finset ErdosGRH Chowla.PrimeTwist Chowla.PrimeTwist.Spectrum
noncomputable section

/-- A simultaneously synchronized subset with polynomial dependence on δ.
Each vertex has its own numerator. The denominator and the real coefficient
are common to the entire set, and the count is in the original graph. -/
def Scalar (Y Q H δ A : ℝ) (k : ℕ) {α : Type*} [Fintype α]
    (E : Edges α) (X φ : α → ℝ) : Prop :=
  Synchronized E univ X φ (dyadicPrimes Q) k Y Q (1/(10*H))
    (A/δ^1024) (A/δ^1024) (δ^1024/A)

universe u

/-- Quantitative scalar frequency synchronization. The dyadic label set consists
of all primes Q ≤ p < 2Q, and the edge set may use any subset of the labels.
The hypothesis on Dirichlet L-functions enters only through the estimates for
those prime labels. -/
theorem scalar (hGRH : DirichletLNonvanishingRightOfHalf) (k : ℕ) (hk : 0 < k) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 1000000 ≤ Q → Q ^ 3 ≤ Y →
      let P := dyadicPrimes Q
      ∀ {α : Type u} [Fintype α] [DecidableEq α] [Nonempty α]
        {E : Edges α} {X φ : α → ℝ} {H δ : ℝ},
        Positions E X P Y Q → Balanced E → Q^(3*k) ≤ H →
        (P.card : ℝ)^(-densityGap) ≤ δ → δ ≤ 1 →
        δ * (Fintype.card α : ℝ) * (P.card : ℝ)^2 ≤ countEdges E univ univ →
        Phase E φ k (1/(10*H)) → Scalar Y Q H δ A k E X φ := by
  obtain ⟨A,hA,hpoly⟩ := polynomial.{u} hk
  refine ⟨A,hA,?_⟩
  have hg : densityGap * 512 < 1/40000 := by unfold densityGap; norm_num
  filter_upwards [eventually_scale hGRH,
    Paths.eventually_ready.{u} hGRH cut_pos hg,
    Real.tendsto_log_atTop.eventually (eventually_sized.{u} hk),
    eventually_counts hGRH eventually_params, eventually_counts hGRH eventually_degree,
    eventually_terminal.{u} hGRH hk] with Y hscale hprep hsized hparams hdeg ht
  intro Q hQ hu P α inst dec ne E X φ H δ hp hsym hH hd hd' he hφ
  have hs := hscale Q hQ hu
  have hδ := (Real.rpow_pos_of_pos hs.npos _).trans_le hd
  have hH' := (one_le_pow₀ hp.hQ).trans hH
  have hH0 := zero_lt_one.trans_le hH'
  have hδ8 : 0 < δ/8 := by positivity
  have hD : (P.card : ℝ)^(-densityGap) ≤ 8*(δ/8) := by linarith
  have hcount : 8 * (δ/8) * (Fintype.card α : ℝ) * (P.card : ℝ)^2 ≤ countEdges E univ univ := by
    rw [show 8*(δ/8) = δ by ring]
    exact he
  obtain ⟨hP,hn,hprep'⟩ := hprep Q hQ hu
  obtain ⟨U,W,V,hinit⟩ := hprep' hp hsym hδ8 (by linarith) (J := 0) le_rfl
    (by linarith) hD hcount
  have hpar := hparams Q hQ hu δ hδ hd' hd
  have hseed : Sized (frame hp k hH0 φ) (cutoff δ) (strong δ) := by
    unfold LiftParams Round at hpar
    exact hsized (frame hp k hH0 φ) rfl hs.log_q hs.log_n hH (cutoff δ) (strong δ)
      hpar.start hpar.strong hpar.fraction
  obtain ⟨G,hle,hpr,U',W',V',hr⟩ := iterate hk hδ hd' hp hsym hH0 hφ hP hn hseed hpar hinit
  have hs' := descend hδ hd' hp hH' hpar (hdeg Q hQ hu δ hδ hd' hd) (ht Q hQ hu) G hle hpr hr
  exact hpoly hp.ypos hp.qpos (by positivity) hδ hd' hs'

end
end Chowla.Lift
end

-- Chowla.Lift.Margin
/-! # Power margins for a bounded number of density losses -/

noncomputable section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

open Filter

variable {a b N δ A Q : ℝ} {n : ℕ}

/-- A finite loss A/δ^n still leaves an inverse power of the number of primes.
The threshold depends only on the fixed parameters A, a, b, n. -/
theorem eventually_shrink (ha : a*(n:ℝ) < b) (hA : 0 < A) :
    ∀ᶠ N : ℝ in atTop, ∀ δ : ℝ, 0 < δ → N^(-a) ≤ δ →
      N^(-b) ≤ δ^n/A := by
  filter_upwards [eventually_gt_atTop 0,Paths.absorb
    (by linarith : -b < -a*(n:ℝ)) A] with N hN h
  intro δ _ hd
  rw [le_div_iff₀ hA,mul_comm]
  rw [Real.rpow_mul_natCast hN.le] at h
  exact h.trans (pow_le_pow_left₀ (by positivity) hd n)

theorem eventually_afford (ha : a*(n:ℝ) < 1) (hA : 0 < A) :
    ∀ᶠ N : ℝ in atTop, ∀ δ Q : ℝ, 0 < δ → 0 < Q → N ≤ 3*Q →
      N^(-a) ≤ δ → A/δ^n ≤ Q := by
  filter_upwards [eventually_gt_atTop 0, eventually_shrink ha
    (by positivity : 0 < 3*A)] with N hN h
  intro δ Q hd _ hle hlo
  have h1 := h δ hd hlo
  rw [Real.rpow_neg_one, ← one_div,div_le_div_iff₀ hN (by positivity)] at h1
  rw [div_le_iff₀ (by positivity)]
  linarith only [h1,mul_le_mul_of_nonneg_left hle (pow_nonneg hd.le n)]

theorem next_margin (ha : 0 < a) (n : ℕ) :
    0 < min densityGap (a/(n+1)) ∧ min densityGap (a/(n+1)) * n < a := by
  have hg : 0 < densityGap := by unfold densityGap; positivity
  have hp : 0 < a/(n+1) := by positivity
  refine ⟨lt_min hg hp,?_⟩
  have h := (le_div_iff₀ (by positivity : 0 < (n:ℝ)+1)).mp
    (min_le_right densityGap (a/(n+1)))
  linarith [lt_min hg hp]

theorem one_le_loss (hA : 1 ≤ A) (hd : 0 < δ) (hd' : δ ≤ 1) (n : ℕ) :
    1 ≤ A/δ^n := (one_le_div (by positivity)).mpr ((pow_le_one₀ hd.le hd').trans hA)

theorem density_pos (hN : 0 < N) (hd : N^(-a) ≤ δ) : 0 < δ :=
  (Real.rpow_pos_of_pos hN _).trans_le hd

theorem gap_mono (hN : 1 ≤ N) (ha : a ≤ b) (hd : N^(-a) ≤ δ) : N^(-b) ≤ δ :=
  (Real.rpow_le_rpow_of_exponent_le hN (neg_le_neg ha)).trans hd

end Poly
end
end Chowla.Lift
end

-- Chowla.Lift.Centers
/-! # Local coordinates on the two ends of a labelled edge -/

noncomputable section

namespace Chowla.Lift

namespace Poly

variable {α : Type*} {E : Edges α} {X : α → ℝ} {P : Finset ℕ}
  {Y Q h m t : ℝ} {x y : α} {p q : ℕ}

theorem align (hp : Positions E X P Y Q) (he : (p,q) ∈ E x y) (hh : 0 < h) :
    |h*X x/q - h*X y/p| ≤ h/Q := by
  obtain ⟨h1,h2⟩ := hp.labels he
  have hQ := hp.qpos
  have hp0 := hQ.trans_le (hp.band _ h1).1
  have hq0 := hQ.trans_le (hp.band _ h2).1
  have hs : h*X x/q - h*X y/p = h / (p*q:ℝ) * (p * X x - q * X y) := by
    field_simp
  rw [hs,abs_mul,abs_of_pos (by positivity : 0 < h/(p*q:ℝ))]
  have hl : |p * X x - q * X y| ≤ Q := (hp.loc he).trans (by linarith)
  have hmul := mul_le_mul (hp.band _ h1).1 (hp.band _ h2).1 hQ.le hp0.le
  exact (mul_le_mul (div_le_div_of_nonneg_left hh.le (by positivity) hmul) hl
    (abs_nonneg _) (by positivity)).trans (le_of_eq (by field_simp))

theorem two_centers (hp : Positions E X P Y Q) (he : (p,q) ∈ E x y) (hh : 0 < h)
    (hm : |m - h*X x/q| ≤ h/Q) (ht : |t-m| ≤ h/Q) :
    |q*t - h*X x| ≤ 6*h ∧ |p*t - h*X y| ≤ 6*h := by
  obtain ⟨h1,h2⟩ := hp.labels he
  have hQ := hp.qpos
  have hdiv := div_pos hh hQ
  have hl := (abs_sub_le t m (h*X x/q)).trans (add_le_add ht hm)
  have hr := (abs_sub_le t (h*X x/q) (h*X y/p)).trans (add_le_add hl (align hp he hh))
  have aux (r : ℕ) (hr : r ∈ P) (u : ℝ) (hle : |t-h*u/r| ≤ 3*(h/Q)) :
      |r*t-h*u| ≤ 6*h := by
    have h0 := hQ.trans_le (hp.band _ hr).1
    rw [← mul_div_cancel₀ (h*u) h0.ne', ← mul_sub,abs_mul,abs_of_pos h0]
    exact (mul_le_mul (hp.band _ hr).2 hle (abs_nonneg _) (by positivity)).trans
      (le_of_eq (by field_simp; ring))
  exact ⟨aux q h2 _ (by linarith),aux p h1 _ (by linarith)⟩

end Poly
end Chowla.Lift
end

-- Chowla.Lift.EdgePoly
/-! # Edge bounds for leading coefficients and local logarithms -/

noncomputable section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

variable {α : Type*} {E : Edges α} {x : α → ℝ} {f g : α → ℝ[X]}
  {P : Finset ℕ} {k b p q i : ℕ} {a l : α} {m t y h Y Q L K T : ℝ}

theorem edge_degree (hf : ∀ r, (f r).natDegree ≤ k) (a l : α) (p q : ℕ) :
    (edge f a l p q).natDegree ≤ k :=
  (natDegree_sub_le _ _).trans (max_le ((dilation_degree _ _).trans (hf a))
    ((dilation_degree _ _).trans (hf l)))

theorem edge_eval (f : α → ℝ[X]) (a l : α) (p q : ℕ) (t : ℝ) :
    (edge f a l p q).eval t = (f a).eval (q*t) - (f l).eval (p*t) := by
  simp [edge]

theorem top_phase (hk : 0 < k) (hf : ∀ r, (f r).natDegree ≤ k)
    (hc : Compatible E x f k 1 Q h L) :
    Phase E (fun r => (f r).coeff k) k (L * (Q/h)^k) := by
  intro a l p q he
  obtain ⟨m,_,hm⟩ := hc he
  have h1 := hm k hk le_rfl
  rw [Nat.cast_one,one_mul,Chowla.PrimeTwist.Spectrum.shift_top (edge_degree hf _ _ _ _),
    edge,coeff_sub,comp_C_mul_X_coeff,comp_C_mul_X_coeff,
    mul_comm _ ((q:ℝ)^k),mul_comm _ ((p:ℝ)^k)] at h1
  exact h1

theorem dilated_logs (hp : Positions E x P Y Q) (he : (p,q) ∈ E a l)
    (hy : 12 ≤ Y) (hh : 0 < h) (ht : |q*t-h*x a| ≤ 6*h) :
    Real.log (q*t/(h*x a)) - Real.log (p*t/(h*x l)) =
      Real.log (q*x l/(p*x a)) := by
  have ha := hp.xpos a
  have hl := hp.xpos l
  have hq := hp.qpos.trans_le (hp.band _ (hp.labels he).2).1
  have hr := hp.qpos.trans_le (hp.band _ (hp.labels he).1).1
  have ht' : 0 < t := by
    have h1 : 12 ≤ x a := hy.trans (hp.scale a).1
    have h2 := (abs_le.mp ht).1
    have h3 : 0 < q*t := by nlinarith
    exact pos_of_mul_pos_right h3 hq.le
  rw [← Real.log_div (by positivity) (by positivity)]
  congr 1
  field_simp

/-- If each correction agrees locally with a common multiple of log, its edge
has tiny positive coefficients about any allowed integral center. -/
theorem error_edge (hp : Positions E x P Y Q) (he : (p,q) ∈ E a l)
    (hy : 12 ≤ Y) (hh : 0 < h)
    (hg : ∀ r, (g r).natDegree ≤ k)
    (ha : ∀ t : ℝ, |t-h*x a| ≤ 6*h → |(g a).eval t - T * Real.log (t/(h*x a))| ≤ K)
    (hl : ∀ t : ℝ, |t-h*x l| ≤ 6*h → |(g l).eval t - T * Real.log (t/(h*x l))| ≤ K)
    (hm : |m-h*x a/q| ≤ h/Q) (hi : 0 < i) (hik : i ≤ k) :
    |(taylor m (edge g a l p q)).coeff i| ≤ (interpolation k * (2*K)) * (Q/h)^i := by
  let c := T * Real.log (q*x l/(p*x a))
  let r := edge g a l p q - C c
  have hd : r.natDegree ≤ k :=
    (natDegree_sub_le _ _).trans (max_le (edge_degree hg _ _ _ _) (by simp))
  have hr (t : ℝ) (ht : |t-m| ≤ h/Q) : |r.eval t| ≤ 2*K := by
    obtain ⟨h1,h2⟩ := two_centers hp he hh hm ht
    have hc : c = T*Real.log (q*t/(h*x a)) - T*Real.log (p*t/(h*x l)) := by
      rw [← mul_sub,dilated_logs hp he hy hh h1]
    rw [show r = _ from rfl,eval_sub,eval_C,edge_eval,hc,sub_sub_sub_comm]
    exact (abs_sub _ _).trans ((add_le_add (ha _ h1) (hl _ h2)).trans_eq (two_mul _).symm)
  have hQ := hp.qpos
  have hval := translated_bound hd (div_pos hh hQ) hr hik
  unfold r at hval
  rw [map_sub,taylor_C,coeff_sub,coeff_C,ite_eq_right hi.ne',sub_zero] at hval
  rw [show (Q/h)^i = ((h/Q)^i)⁻¹ by rw [← inv_pow,inv_div], ← div_eq_mul_inv]
  exact (le_div_iff₀ (by positivity)).mpr hval

end Poly
end
end Chowla.Lift
end

-- Chowla.Lift.Reduce
/-! # Exact removal of a rational leading term -/

noncomputable section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

variable {α : Type*} {f g : α → ℝ[X]} {a : α → ℤ} {k b p q i : ℕ}
  {u v : α} {m : ℤ} {S : Finset α}

def mono (k : ℕ) (z : ℤ) : ℤ[X] := C z * X^k

theorem mono_degree (k : ℕ) (z : ℤ) : (mono k z).natDegree ≤ k :=
  (natDegree_C_mul_le _ _).trans (by simp)

@[simp] theorem integer_mono (k : ℕ) (z : ℤ) :
    integerPart (mono k z) = C (z:ℝ) * X^k := by
  simp [integerPart,mono]

@[simp] theorem eval_mono (k : ℕ) (z : ℤ) (t : ℝ) :
    (integerPart (mono k z)).eval t = (z:ℝ) * t^k := by simp

theorem integer_comp (R : ℤ[X]) (q : ℕ) :
    integerPart (R.comp (C (q:ℤ)*X)) = (integerPart R).comp (C (q:ℝ) * X) := by
  simp [integerPart,map_comp]

theorem integer_taylor (R : ℤ[X]) (m : ℤ) (i : ℕ) :
    (taylor (m:ℝ) (integerPart R)).coeff i = ((taylor m R).coeff i : ℝ) := by
  have h := coeff_map (p := taylor m R) (Int.castRingHom ℝ) i
  simpa [integerPart,map_taylor] using h

theorem integral_edge (R : α → ℤ[X]) (u v : α) (p q : ℕ) (m : ℤ) (i : ℕ) :
    Near ((taylor (m:ℝ) (edge (fun x => integerPart (R x)) u v p q)).coeff i) 0 := by
  rw [edge,← integer_comp,← integer_comp,map_sub,coeff_sub,integer_taylor,integer_taylor]
  exact Near.of_eq ((taylor m ((R u).comp (C (q:ℤ) * X))).coeff i -
    (taylor m ((R v).comp (C (p:ℤ) * X))).coeff i) (by push_cast; rfl)

/-- Lower-degree polynomial after clearing the common denominator. -/
def reduced [DecidableEq α] (S : Finset α) (k b : ℕ)
    (f g : α → ℝ[X]) (a : α → ℤ) (u : α) :=
  if u ∈ S then C (b:ℝ) * (f u - g u) - integerPart (mono k (a u)) else 0

variable [DecidableEq α]

theorem reduced_degree (hf : ∀ u, (f u).natDegree ≤ k+1)
    (hg : ∀ u, (g u).natDegree ≤ k+1)
    (ht : ∀ u ∈ S, (b:ℝ)*((f u).coeff (k+1) - (g u).coeff (k+1)) = a u) (u : α) :
    (reduced S (k+1) b f g a u).natDegree ≤ k := by
  unfold reduced
  split
  · rename_i hu
    rw [integer_mono]
    have hdeg := (natDegree_sub_le _ _).trans (max_le
      ((natDegree_C_mul_le (b:ℝ) _).trans ((natDegree_sub_le _ _).trans
        (max_le (hf u) (hg u))))
      ((natDegree_C_mul_le (a u:ℝ) (X^(k+1))).trans (by simp)))
    exact natDegree_le_pred hdeg (by simp [ht u hu])
  · simp

theorem reduced_edge (hu : u ∈ S) (hv : v ∈ S) (p q k b : ℕ)
    (f g : α → ℝ[X]) (a : α → ℤ) :
    edge (reduced S k b f g a) u v p q =
      C (b:ℝ) * (edge f u v p q - edge g u v p q) -
        edge (fun r => integerPart (mono k (a r))) u v p q := by
  simp only [edge,reduced,ite_eq_left hu,ite_eq_left hv,sub_comp,C_mul_comp]
  ring

theorem reduced_near {L M : ℝ} (hu : u ∈ S) (hv : v ∈ S) (k b : ℕ) (a : α → ℤ)
    (hf : Near ((taylor (m:ℝ) (edge f u v p q)).coeff i) L)
    (hg : |(taylor (m:ℝ) (edge g u v p q)).coeff i| ≤ M) :
    Near ((taylor (m:ℝ) (edge (reduced S k b f g a) u v p q)).coeff i) (b*(L+M)) := by
  have hr := integral_edge (fun r => mono k (a r)) u v p q m i
  have h := ((hf.sub (Near.of_abs hg)).nat_mul b).sub hr
  rw [reduced_edge hu hv, map_sub,taylor_mul,taylor_C,map_sub,coeff_sub,coeff_C_mul,coeff_sub]
  rwa [add_zero] at h

theorem reduced_eval (hu : u ∈ S) (k b : ℕ) (f g : α → ℝ[X]) (a : α → ℤ) (t : ℝ) :
    (reduced S k b f g a u).eval t =
      b * ((f u).eval t - (g u).eval t) - (a u:ℝ) * t^k := by
  simp [reduced,hu]

end Poly
end
end Chowla.Lift
end

-- Chowla.Lift.Raw
/-! # Rational edge comparisons before horizontal normalization -/

noncomputable section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

open Chowla.PrimeTwist.Spectrum

variable {α ι : Type*} [Fintype ι]

/-- Rational horizontal coordinate with a prescribed common denominator. -/
def rightVector (d b : ℕ) (c : ℕ → ι → ℤ) (t : ℝ) : ι → ℝ :=
  fun i => rightEval d (fun j => c j i) t / b

/-- Polynomial edge data before removal of the rational horizontal part.
The right factor may vary from edge to edge, but b is common. -/
structure RawEdge (B : Bracket ι) (d b : ℕ) (vx vy : ℕ → ι → ℝ)
    (zx zy : ℕ → ℝ) (p q : ℕ) (c : ℕ → ι → ℤ) (D : ℕ → ℤ) (K m r : ℝ) where
  e : ι → Polynomial ℝ
  g : Polynomial ℝ
  edeg : ∀ i, (e i).natDegree ≤ d
  gdeg : g.natDegree ≤ d
  esmall : ∀ t : ℝ, |t - m| ≤ r → ∀ i, |(e i).eval t| ≤ K
  gsmall : ∀ t : ℝ, |t - m| ≤ r → |g.eval t| ≤ K
  horizontal : ∀ t : ℝ, vectorEval d vx (q * t) =
    (fun i => (e i).eval t) + vectorEval d vy (p * t) + rightVector d b c t
  central : ∀ t : ℝ,
    coeffEval d zx (q * t) - coeffEval d zy (p * t) = rightEval d D t / b + g.eval t +
      B.apply (fun i => (e i).eval t) (vectorEval d vy (p * t)) +
      B.apply ((fun i => (e i).eval t) + vectorEval d vy (p * t)) (rightVector d b c t)

/-- All prescribed edges have rational polynomial comparisons. -/
def Raw (B : Bracket ι) (d b : ℕ) (E : α → α → Finset (ℕ × ℕ))
    (x : α → ℝ) (v : α → ℕ → ι → ℝ) (z : α → ℕ → ℝ) (Q h K : ℝ) : Prop :=
  ∀ ⦃a l p q⦄, (p,q) ∈ E a l → ∃ c D,
    Nonempty (RawEdge B d b (v a) (v l) (z a) (z l) p q c D K (h*x a/q) (h/Q))

end Poly
end
end Chowla.Lift
end

-- Chowla.Lift.Correction
/-! # Logarithmic and monomial corrections for the leading coefficient -/

noncomputable section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

variable {d : ℕ} {h x Y B L τ T e z t : ℝ}

def drift (d : ℕ) (τ h : ℝ) := (-1:ℝ)^d * (d+1:ℝ) * τ * h^(d+1)

def correction (k : ℕ) (z T e : ℝ) : ℝ[X] :=
  C T * jet z k + C e * (X - C z)^k

theorem correction_degree (k : ℕ) (z T e : ℝ) :
    (correction k z T e).natDegree ≤ k := by
  apply (natDegree_add_le _ _).trans
  exact max_le ((natDegree_C_mul_le _ _).trans (jet_degree _ _))
    ((natDegree_C_mul_le _ _).trans (by simp [natDegree_pow]))

theorem correction_top (d : ℕ) (τ e : ℝ) (hh : 0 < h) (hx : 0 < x) :
    (correction (d+1) (h*x) (drift d τ h) e).coeff (d+1) = τ / x^(d+1) + e := by
  have hm := ((monic_X_sub_C (h*x)).pow (d+1)).coeff_natDegree
  rw [natDegree_pow,natDegree_X_sub_C,mul_one] at hm
  rw [correction,coeff_add,coeff_C_mul,jet_top,coeff_C_mul,hm,mul_one]
  congr 1
  unfold drift
  rw [mul_pow]
  have hsign : ((-1:ℝ)^d)^2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  field_simp
  linear_combination τ * hsign

theorem drift_bound (hh : 0 < h)
    (ht : |τ| ≤ B * Y^((d+1)+1) * (L/h^(d+1))) :
    |drift d τ h| ≤ (d+1:ℝ) * B * L * Y^((d+1)+1) := by
  unfold drift
  rw [abs_mul,abs_mul,abs_mul,abs_pow,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_nonneg (by positivity : 0 ≤ (d:ℝ)+1),abs_of_pos hh]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht
    (by positivity : 0 ≤ (d:ℝ)+1)) (pow_pos hh _).le).trans (le_of_eq (by field_simp))

theorem relative_shift {s : ℝ} (hh : 0 < h) (hy : 0 < Y)
    (hx : Y ≤ x) (hs : 0 ≤ s) (ht : |t-h*x| ≤ s*h) :
    |(t-h*x)/(h*x)| ≤ s/Y := by
  have hx0 := hy.trans_le hx
  rw [abs_div,abs_of_pos (mul_pos hh hx0)]
  calc
    _ ≤ s*h / (h*Y) := by gcongr
    _ = _ := by field_simp

theorem scaled_log_error {s : ℝ} (d : ℕ) (hh : 0 < h) (hy : 0 < Y)
    (hx : Y ≤ x) (hs : 0 ≤ s) (hs' : 2*s ≤ Y)
    (hB : 0 ≤ B) (hT : |T| ≤ B * Y^(d+1)) (ht : |t-h*x| ≤ s*h) :
    |T * (jet (h*x) d).eval t - T * Real.log (t/(h*x))| ≤ 2 * B * s^(d+1) := by
  have hz := mul_pos hh (hy.trans_le hx)
  have hr := relative_shift hh hy hx hs ht
  have hr' : s/Y ≤ 1/2 := (div_le_iff₀ hy).mpr (by linarith)
  rw [← mul_sub,abs_mul]
  calc
    _ ≤ (B * Y^(d+1)) * (2 * |(t-h*x)/(h*x)|^(d+1)) :=
      mul_le_mul hT (jet_error hz d (hr.trans hr')) (abs_nonneg _) (by positivity)
    _ ≤ (B * Y^(d+1)) * (2 * (s/Y)^(d+1)) := by gcongr
    _ = _ := by rw [div_pow]; field_simp

def localCost (d : ℕ) : ℝ := 2 * (d:ℝ) * 6^(d+1) + 6^d

theorem localCost_pos (d : ℕ) : 0 < localCost d := by unfold localCost; positivity

theorem correction_bound (hh : 0 < h) (hy : 12 ≤ Y) (hx : Y ≤ x)
    (hB : 0 < B) (hL : 0 < L)
    (hT : |T| ≤ (d:ℝ) * B * L * Y^(d+1)) (he : |e| ≤ B * (L/h^d))
    (ht : |t-h*x| ≤ 6*h) :
    |(correction d (h*x) T e).eval t - T * Real.log (t/(h*x))| ≤ localCost d * B * L := by
  rw [correction,eval_add,eval_mul,eval_C,eval_mul,eval_C,eval_pow,eval_sub,eval_X,eval_C,
    (add_sub_right_comm)]
  apply (abs_add_le _ _).trans
  have h1 := scaled_log_error d hh (by linarith : 0 < Y) hx (by norm_num : (0:ℝ) ≤ 6)
    (by linarith) (by positivity) hT ht
  rw [abs_mul e,abs_pow]
  apply (add_le_add h1 (mul_le_mul he (pow_le_pow_left₀ (abs_nonneg _) ht d)
    (by positivity) (by positivity))).trans
  unfold localCost
  exact le_of_eq (by rw [mul_pow]; field_simp)

end Poly
end
end Chowla.Lift
end

-- Chowla.Lift.Stage
/-! # Transferring edge hypotheses to one lower degree -/

noncomputable section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

def expense (d : ℕ) : ℝ :=
  10 + d + localCost d + 2 * interpolation d * localCost d

def price (d : ℕ) (M : ℝ) := expense d * M^2

variable {α : Type*} [DecidableEq α] {S : Finset α} {E : Edges α}
  {f g : α → ℝ[X]} {x : α → ℝ} {P : Finset ℕ} {k b : ℕ}
  {Y Q h L T M : ℝ}

theorem expense_lb (d : ℕ) :
    10 ≤ expense d ∧ (d:ℝ) ≤ expense d ∧ localCost d ≤ expense d ∧
      1 + 2 * interpolation d * localCost d ≤ expense d := by
  have hi := zero_lt_one.trans_le (interpolation_ge d)
  have hf := localCost_pos d
  have hp := mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) hi) hf
  have hd := Nat.cast_nonneg (α := ℝ) d
  unfold expense
  constructor
  · linarith
  exact ⟨by linarith,by linarith,by linarith⟩

theorem price_ge (k : ℕ) (hm : 1 ≤ M) : 10*M ≤ price k M := by
  have hm0 := zero_le_one.trans hm
  exact (mul_le_mul (expense_lb k).1 (by nlinarith : M ≤ M^2) hm0
    ((by norm_num : (0:ℝ) ≤ 10).trans (expense_lb k).1))

theorem price_le (d : ℕ) (hm : 1 ≤ M) : M ≤ price d M :=
  (le_mul_of_one_le_left (zero_le_one.trans hm) (by norm_num : (1:ℝ) ≤ 10)).trans
    (price_ge _ hm)

theorem price_scale (d : ℕ) (hm : 1 ≤ M) :
    (d:ℝ) * M ≤ price d M ∧ localCost d * M ≤ price d M := by
  have hle : M ≤ M^2 := by nlinarith
  have h0 := zero_le_one.trans hm
  have he := (by norm_num : (0:ℝ) ≤ 10).trans (expense_lb d).1
  exact ⟨mul_le_mul (expense_lb d).2.1 hle h0 he,mul_le_mul (expense_lb d).2.2.1 hle h0 he⟩

theorem price_bound (d : ℕ) (hm : 1 ≤ M) (hb : (b:ℝ) ≤ M) (hL : 0 < L) :
    (b:ℝ) * (L + interpolation d * (2 * (localCost d * M * L))) ≤ price d M * L := by
  have hi := zero_lt_one.trans_le (interpolation_ge d)
  have hf := localCost_pos d
  have hm0 := zero_lt_one.trans_le hm
  calc
    _ ≤ M * (M*L + interpolation d * (2 * (localCost d * M * L))) :=
      mul_le_mul hb (add_le_add (le_mul_of_one_le_left hL.le hm) le_rfl)
        (by positivity) hm0.le
    _ = (1 + 2 * interpolation d * localCost d) * M^2 * L := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (expense_lb d).2.2.2 (sq_nonneg _)) hL.le

theorem compatible_reduced (hp : Positions E x P Y Q)
    (hy : 12 ≤ Y) (hh : 0 < h) (hL : 0 < L) (hm : 1 ≤ M) (hb : (b:ℝ) ≤ M)
    (hc : Compatible E x f (k+1) 1 Q h L)
    (hg : ∀ r, (g r).natDegree ≤ k+1)
    (he : ∀ r ∈ S, ∀ t : ℝ, |t-h*x r| ≤ 6*h →
      |(g r).eval t - T*Real.log (t/(h*x r))| ≤ localCost (k+1) * M * L)
    (a : α → ℤ) :
    Compatible (induced E S) x (reduced S (k+1) b f g a) k 1 Q h (price (k+1) M * L) := by
  intro u v p q huv
  obtain ⟨hu,hv,hpq⟩ := mem_induced.mp huv
  obtain ⟨m,h1,h2⟩ := hc hpq
  refine ⟨m,h1,?_⟩
  intro i hi hik
  have hik' := hik.trans (Nat.le_succ k)
  have h₁ := h2 i hi hik'
  have h₂ := error_edge hp hpq hy hh hg (he u hu) (he v hv) h1 hi hik'
  rw [Nat.cast_one,one_mul] at h₁ ⊢
  apply (reduced_near hu hv (k+1) b a h₁ h₂).mono
  rw [← add_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (price_bound _ hm hb hL)
    (pow_nonneg (div_pos hp.qpos hh).le _)

/-- All algebraic and metric data for one step of degree descent. -/
structure Descends (S : Finset α) (E : Edges α) (x : α → ℝ) (f g : α → ℝ[X]) (a : α → ℤ)
    (k b : ℕ) (Y Q h L M T : ℝ) : Prop where
  bpos : 0 < b
  ble : (b:ℝ) ≤ M
  size : |T| ≤ price (k+1) M * L * Y^((k+1)+1)
  degree : ∀ r, (reduced S (k+1) b f g a r).natDegree ≤ k
  comparison : Compatible (induced E S) x (reduced S (k+1) b f g a) k 1 Q h (price (k+1) M * L)
  correction : ∀ r ∈ S, ∀ t : ℝ, |t-h*x r| ≤ 6*h →
    |(g r).eval t - T * Real.log (t/(h*x r))| ≤ price (k+1) M * L

end Poly
end
end Chowla.Lift
end

-- Chowla.Lift.Descend
/-! # From a synchronized leading frequency to one lower degree -/

noncomputable section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

variable {α : Type*} [DecidableEq α] {S : Finset α} {E : Edges α}
  {f : α → ℝ[X]} {x : α → ℝ} {P : Finset ℕ} {k b : ℕ}
  {Y Q h L τ M : ℝ}

theorem descend_of_scalar (hp : Positions E x P Y Q)
    (hy : 12 ≤ Y) (hh : 0 < h) (hL : 0 < L) (hm : 1 ≤ M)
    (hf : ∀ r, (f r).natDegree ≤ k+1)
    (hc : Compatible E x f (k+1) 1 Q h L)
    (hb : 0 < b) (hle : (b:ℝ) ≤ M)
    (hτ : |τ| ≤ M * Y^((k+1)+1) * (L/h^(k+1)))
    (hs : ∀ r ∈ S, ∃ a : ℤ,
      |(f r).coeff (k+1) - ((a:ℝ)/b + τ/(x r)^(k+1))| ≤ M * (L/h^(k+1))) :
    ∃ g a T, Descends S E x f g a k b Y Q h L M T := by
  classical
  have aux (r) : ∃ a : ℤ, r ∈ S →
      |(f r).coeff (k+1) - ((a:ℝ)/b + τ/(x r)^(k+1))| ≤ M * (L/h^(k+1)) := by
    by_cases h : r ∈ S
    · obtain ⟨a,ha⟩ := hs r h
      exact ⟨a,fun _ => ha⟩
    exact ⟨0,fun hr => (h hr).elim⟩
  choose a ha using aux
  let T := drift k τ h
  let e := fun r => (f r).coeff (k+1) - ((a r:ℝ)/b + τ/(x r)^(k+1))
  let g := fun r => correction (k+1) (h*x r) T (e r)
  have hg (r) : (g r).natDegree ≤ k+1 := correction_degree _ _ _ _
  have hT : |T| ≤ ((k+1:ℕ):ℝ) * M * L * Y^((k+1)+1) := by
    rw [Nat.cast_succ]
    exact drift_bound hh hτ
  have he (r) (hr : r ∈ S) (t : ℝ) (ht : |t-h*x r| ≤ 6*h) :
      |(g r).eval t - T*Real.log (t/(h*x r))| ≤ localCost (k+1) * M * L :=
    correction_bound hh hy (hp.scale _).1 (zero_lt_one.trans_le hm) hL hT (ha r hr) ht
  obtain ⟨h1,h2⟩ := price_scale (k+1) hm
  refine ⟨g,a,T,hb,hle,hT.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h1 hL.le) (pow_nonneg hp.ypos.le _)),?_,
    compatible_reduced hp hy hh hL hm hle hc hg he a,?_⟩
  · apply reduced_degree hf hg
    intro r _
    unfold g T e
    rw [correction_top _ _ _ hh (hp.xpos r)]
    field_simp
    ring
  exact fun r hr t ht => (he r hr t ht).trans (mul_le_mul_of_nonneg_right h2 hL.le)

end Poly
end
end Chowla.Lift
end

-- Chowla.Lift.Precision
/-! # Rescaling the top comparison to the scalar theorem -/

noncomputable section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

open Chowla.PrimeTwist

def height (k : ℕ) (h Q L : ℝ) := (h/Q)^k / (10*L)

variable {Y Q h L M δ : ℝ} {k : ℕ}

theorem height_ge (hk : 0 < k) (hQ : 0 < Q) (hL : 1 ≤ L) (hh : Q^4 * (10*L) ≤ h) :
    Q^(3*k) ≤ height k h Q L := by
  have hL0 := zero_lt_one.trans_le hL
  have h1 : 10*L ≤ (10*L)^k := by
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ 10*L) (show 1 ≤ k from hk)
  have h2 : Q^3 * (10*L) ≤ h / Q := (le_div_iff₀ hQ).mpr
    ((le_of_eq (by ring : Q^3 * (10*L) * Q = Q^4 * (10*L))).trans hh)
  rw [height,le_div_iff₀ (by positivity),pow_mul]
  exact (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (Q^3)^k)).trans
    (by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h2 _)

theorem precision_eq (k : ℕ) (hQ : 0 < Q) (hh : 0 < h) (hL : 0 < L) :
    1 / (10 * height k h Q L) = L * (Q/h)^k := by
  rw [height, div_pow,div_pow]
  field_simp

theorem precision_top (k : ℕ) (hQ : 0 < Q) (hh : 0 < h) (hL : 0 < L) :
    1 / (10 * height k h Q L) / Q^k = L / h^k := by
  rw [precision_eq _ hQ hh hL,div_pow]
  field_simp

/-- A single application of scalar synchronization with all losses denoted by M. -/
def Top (Y Q δ M : ℝ) (k : ℕ) : Prop :=
  let P := dyadicPrimes Q
  ∀ {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] {E : Edges α} {x φ : α → ℝ}
    {H : ℝ}, Positions E x P Y Q → Balanced E → Q^(3*k) ≤ H →
    δ * (Fintype.card α : ℝ) * (P.card : ℝ)^2 ≤ countEdges E univ univ →
    Phase E φ k (1 / (10*H)) →
    Synchronized E univ x φ P k Y Q (1 / (10*H)) M M (1/M)

universe u

variable {α : Type u} [Fintype α] [DecidableEq α] [Nonempty α]
  {E : Edges α} {x : α → ℝ} {f : α → ℝ[X]} {P : Finset ℕ}

theorem Top.step (hs : Top.{u} Y Q δ M (k+1))
    (hp : Positions E x (dyadicPrimes Q) Y Q) (hsym : Balanced E)
    (hy : 12 ≤ Y) (hL : 1 ≤ L) (hh : Q^4 * (10*L) ≤ h) (hm : 1 ≤ M)
    (he : δ * (Fintype.card α:ℝ) * ((dyadicPrimes Q).card:ℝ)^2 ≤ countEdges E univ univ)
    (hf : ∀ r, (f r).natDegree ≤ k+1) (hc : Compatible E x f (k+1) 1 Q h L) :
    ∃ S b g a T, Y * ((dyadicPrimes Q).card:ℝ)^2 / M ≤ countEdges E S S ∧
      Descends S E x f g a k b Y Q h L M T := by
  have hq := hp.qpos
  have hl := zero_lt_one.trans_le hL
  have hh' := (by positivity : 0 < Q^4 * (10*L)).trans_le hh
  have ht := top_phase (Nat.succ_pos k) hf hc
  rw [← precision_eq _ hq hh' hl] at ht
  obtain ⟨S,b,τ,hb,hb',_,hc',hτ,hS⟩ := hs hp hsym
    (height_ge (Nat.succ_pos k) hq hL hh) he ht
  rw [precision_top _ hq hh' hl] at hτ
  have hS' : ∀ r ∈ S, ∃ a : ℤ,
      |(f r).coeff (k+1) - ((a:ℝ)/b + τ/(x r)^(k+1))| ≤ M * (L/h^(k+1)) := by
    intro r hr
    rw [← precision_top _ hq hh' hl]
    exact hS r hr
  obtain ⟨g,a,T,hdesc⟩ := descend_of_scalar hp hy hh' hl hm hf hc hb hb' hτ hS'
  refine ⟨S,b,g,a,T,?_,hdesc⟩
  exact le_trans (le_of_eq (by ring)) hc'

end Poly
end
end Chowla.Lift
end

-- Chowla.Lift.Output
/-! # A common polynomial denominator and a logarithmic approximation -/

noncomputable section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

variable {α : Type*} {E : Edges α} {x : α → ℝ} {f : α → ℝ[X]}
  {P : Finset ℕ} {k b : ℕ} {S V : Finset α} {Y h T M M' L : ℝ}

def Approx (p : ℝ[X]) (k b : ℕ) (z h T K : ℝ) : Prop :=
  ∃ (c : ℝ) (R : ℤ[X]), R.natDegree ≤ k ∧
    ∀ t : ℝ, |t-z| ≤ h →
      |p.eval t - (c + (integerPart R).eval t / b + T * Real.log (t/z))| ≤ K

/-- The input L bounds the edge error. M measures the accumulated losses. -/
def Result (E : Edges α) (x : α → ℝ) (f : α → ℝ[X]) (P : Finset ℕ)
    (k : ℕ) (Y h L M : ℝ) : Prop :=
  ∃ (S : Finset α) (b : ℕ) (T : ℝ), Y * (P.card:ℝ)^2 / M ≤ countEdges E S S ∧
    0 < b ∧ (b:ℝ) ≤ M ∧ |T| ≤ M * L * Y^(k+1) ∧
    ∀ a ∈ S, Approx (f a) k b (h*x a) h T (M*L)

theorem Result.mono (hr : Result E x f P k Y h L M) (hy : 0 < Y)
    (hl : 0 < L) (hm : 0 < M) (hle : M ≤ M') : Result E x f P k Y h L M' := by
  obtain ⟨S,b,T,hc,hb,hb',ht,hf⟩ := hr
  refine ⟨S,b,T,(div_le_div_of_nonneg_left (by positivity) hm hle).trans hc,hb,
    hb'.trans hle,ht.trans ?_,?_⟩
  · gcongr
  intro a ha
  obtain ⟨c,R,hR,h⟩ := hf a ha
  exact ⟨c,R,hR,fun t ht => (h t ht).trans (mul_le_mul_of_nonneg_right hle hl.le)⟩

theorem count_induced [DecidableEq α] (E : Edges α) (S V : Finset α) :
    countEdges (induced E S) V V = countEdges E (V ∩ S) (V ∩ S) := by
  have hx : V ∩ S = V.filter fun z => z ∈ S := by ext z; simp
  rw [countEdges,countEdges,hx]
  congr 1
  rw [sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : x ∈ S
  · rw [sum_filter,ite_eq_left h]
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : y ∈ S <;> simp [induced,h,hy]
  simp [induced,h]

theorem count_mono {S' V' : Finset α} (E : Edges α) (hs : S ⊆ S') (hv : V ⊆ V') :
    countEdges E S V ≤ countEdges E S' V' := by
  unfold countEdges
  apply Nat.cast_le.mpr
  exact (sum_le_sum (fun x _ => sum_le_sum_of_subset hv)).trans
    (sum_le_sum_of_subset hs)

theorem next_density [Fintype α] [DecidableEq α]
    (hsize : (Fintype.card α : ℝ) ≤ 2 * Y) (hm : 0 < M)
    (hedge : Y * (P.card : ℝ)^2 / M ≤ countEdges E S S) :
    (1/(2*M)) * (Fintype.card α : ℝ) * (P.card : ℝ)^2 ≤
      countEdges (induced E S) univ univ := by
  rw [count_induced,univ_inter]
  apply le_trans _ hedge
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsize (by positivity : 0 ≤ 1/(2*M)))
    (sq_nonneg _)).trans (le_of_eq (by field_simp))

end Poly
end
end Chowla.Lift
end

-- Chowla.Lift.Clear
/-! # Clearing a common denominator before degree descent -/

noncomputable section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

variable {α : Type*} {f : α → ℝ[X]} {E : Edges α} {x : α → ℝ}
  {Y Q h L M T δ : ℝ} {P : Finset ℕ} {k b b₀ : ℕ}

def clear (b : ℕ) (f : α → ℝ[X]) := fun a => C (b:ℝ) * f a

theorem clear_degree (hf : ∀ r, (f r).natDegree ≤ k) (b : ℕ) :
    ∀ r, (clear b f r).natDegree ≤ k :=
  fun r => (natDegree_C_mul_le _ _).trans (hf r)

theorem clear_input (hc : Compatible E x f k b₀ Q h L) :
    Compatible E x (clear b₀ f) k 1 Q h L := by
  intro a l p q he
  obtain ⟨m,hm,hcoeff⟩ := hc he
  refine ⟨m,hm,?_⟩
  intro i hi hik
  have h : edge (clear b₀ f) a l p q = C (b₀:ℝ) * edge f a l p q := by
    rw [edge,edge,clear,clear,C_mul_comp,C_mul_comp,mul_sub]
  rw [h,taylor_mul,taylor_C,coeff_C_mul,Nat.cast_one,one_mul]
  exact hcoeff i hi hik

theorem clear_output (hb : 0 < b₀) (hy : 0 < Y) (hl : 0 < L) (hm : 0 < M)
    (hr : Result E x (clear b₀ f) P k Y h L M) :
    Result E x f P k Y h L (M*b₀) := by
  obtain ⟨S,b,T,hedge,hb',hle,ht,hf⟩ := hr
  have hnn : |(b₀:ℝ)| = (b₀:ℝ) := abs_of_nonneg (Nat.cast_nonneg b₀)
  have hb1 : (1:ℝ) ≤ b₀ := by exact_mod_cast hb
  have hle' := le_mul_of_one_le_right hm.le hb1
  refine ⟨S,b*b₀,T/b₀,(div_le_div_of_nonneg_left (by positivity) hm hle').trans hedge,
    Nat.mul_pos hb' hb,?_,?_,?_⟩
  · rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)
  · rw [abs_div,hnn]
    exact ((div_le_self (abs_nonneg _) hb1).trans ht).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle' hl.le) (by positivity))
  intro a ha
  obtain ⟨c,R,hR,herr⟩ := hf a ha
  refine ⟨c/b₀,R,hR,?_⟩
  intro t ht'
  specialize herr t ht'
  rw [clear,eval_mul,eval_C] at herr
  rw [Nat.cast_mul,show (f a).eval t -
      (c/b₀+(integerPart R).eval t/((b:ℝ)*b₀)+T/b₀*Real.log (t/(h*x a))) =
      (b₀*(f a).eval t-(c+(integerPart R).eval t/b+T*Real.log (t/(h*x a))))/b₀ by
        field_simp,abs_div,hnn]
  exact ((div_le_self (abs_nonneg _) hb1).trans herr).trans
    (mul_le_mul_of_nonneg_right hle' hl.le)

end Poly
end
end Chowla.Lift
end

-- Chowla.Lift.Enlargement
/-! # All derivatives of logarithmic polynomial remainders on larger intervals -/

noncomputable section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

section

open Filter Topology

def deviation (p : ℝ[X]) (T z s : ℝ) := p.eval s - T * Real.log (s/z)

def formal (p : ℝ[X]) (T : ℝ) (n : ℕ) (s : ℝ) :=
  (derivative^[n+1] p).eval s - T * ((-1:ℝ)^n * n.factorial / s^(n+1))

variable {s z : ℝ}

theorem deviation_first (p : ℝ[X]) (T : ℝ) (hz : 0 < z) (hs : 0 < s) :
    HasDerivAt (deviation p T z) (formal p T 0 s) s := by
  have hlog : HasDerivAt (fun u => Real.log (u/z)) (1/s) s := by
    convert ((hasDerivAt_id' s).div_const z).log (div_pos hs hz).ne' using 1
    field_simp
  simpa only [deviation,formal,Nat.zero_add,Function.iterate_one,pow_zero,Nat.factorial_zero,Nat.cast_one,
    one_mul,pow_one] using! ((p.hasDerivAt s).sub (hlog.const_mul T))

theorem formal_next (p : ℝ[X]) (T : ℝ) (n : ℕ) (hs : 0 < s) :
    HasDerivAt (formal p T n) (formal p T (n+1) s) s := by
  have hpow :
      HasDerivAt (fun u : ℝ => (-1:ℝ)^n * n.factorial / u^(n+1))
        ((-1:ℝ)^(n+1) * (n+1).factorial / s^((n+1)+1)) s := by
    convert (hasDerivAt_const s ((-1:ℝ)^n * n.factorial)).fun_div
      ((hasDerivAt_id' s).pow (n+1)) (pow_ne_zero _ hs.ne') using 1
    simp only [Pi.pow_apply,Nat.cast_succ,Nat.add_sub_cancel,Nat.factorial_succ,Nat.cast_mul,pow_succ,
      zero_mul,zero_sub,mul_one]
    field_simp
  have h := ((derivative^[n+1] p).hasDerivAt s).sub (hpow.const_mul T)
  unfold formal
  rw [Function.iterate_succ_apply' derivative (n+1)]
  exact h

theorem deviation_iterate (p : ℝ[X]) (T : ℝ) (n : ℕ) (hz : 0 < z) (hs : 0 < s) :
    iteratedDeriv (n+1) (deviation p T z) s = formal p T n s := by
  induction n generalizing s with
  | zero =>
    rw [iteratedDeriv_succ,iteratedDeriv_zero]
    exact (deviation_first p T hz hs).deriv
  | succ n ih =>
    have he : iteratedDeriv (n+1) (deviation p T z) =ᶠ[𝓝 s] formal p T n := by
      filter_upwards [lt_mem_nhds hs] with t ht
      exact ih ht
    rw [iteratedDeriv_succ,he.deriv_eq]
    exact (formal_next p T n hs).deriv

theorem eval_formal (p : ℝ[X]) (n : ℕ) (s : ℝ) :
    (derivative^[n] p).eval s = n.factorial * (taylor s p).coeff n := by
  rw [← factorial_smul_hasseDeriv,LinearMap.smul_apply,nsmul_eq_mul,eval_natCast_mul,taylor_coeff]

theorem jet_coeff (s : ℝ) {d n : ℕ} (hd : n+1 ≤ d) :
    (taylor s (jet s d)).coeff (n+1) = (-1:ℝ)^n / ((n+1:ℝ)*s^(n+1)) := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [jet,map_add (taylor s),taylor_mul,taylor_C,taylor_pow,map_sub,taylor_X,taylor_C,
      (add_sub_cancel_right),coeff_add,coeff_C_mul,coeff_X_pow]
    by_cases h : n = d
    · subst d
      have hl : (taylor s (jet s n)).natDegree ≤ n := by
        rw [natDegree_taylor]
        exact jet_degree _ _
      rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hl),ite_eq_left rfl,mul_one,zero_add]
    rw [ite_eq_right (show n+1 ≠ d+1 by omega),mul_zero,add_zero]
    exact ih (by omega)

def localJet (p : ℝ[X]) (T z t : ℝ) (d : ℕ) :=
  p - C (T * Real.log (t/z)) - C T * jet t d

theorem localJet_degree {p : ℝ[X]} {d : ℕ} (hp : p.natDegree ≤ d) (T z t : ℝ) :
    (localJet p T z t d).natDegree ≤ d :=
  (natDegree_sub_le _ _).trans (max_le
    ((natDegree_sub_le _ _).trans (max_le hp (by rw [natDegree_C]; omega)))
    ((natDegree_C_mul_le _ _).trans (jet_degree _ _)))

theorem deviation_coefficient (p : ℝ[X]) (T : ℝ) {d i : ℕ}
    (hi : i ≤ d) (hz : 0 < z) (hs : 0 < s) :
    iteratedDeriv i (deviation p T z) s =
      i.factorial * (taylor s (localJet p T z s d)).coeff i := by
  cases i with
  | zero =>
    simp [localJet,iteratedDeriv_zero,taylor_coeff_zero,deviation,jet_eval]
  | succ n =>
    rw [deviation_iterate p T n hz hs,formal,eval_formal,localJet,map_sub,map_sub,taylor_C,
      taylor_mul,taylor_C,coeff_sub,coeff_sub,coeff_C,ite_eq_right (Nat.succ_ne_zero _),
      sub_zero,coeff_C_mul,jet_coeff _ hi,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    field_simp

end

section

open Chowla.PrimeTwist.Spectrum

def windowFactor (k : ℕ) (Z : ℝ) :=
  windowCost k * 3 * (((k:ℝ)+1)*Z)^k + 2*Z^(k+1)

def smoothCost (k i : ℕ) (C : ℝ) :=
  let d := max k i
  i.factorial * interpolation d * (windowFactor k (C+1) + 2*2^(d+1))

variable {p : ℝ[X]} {T z h B x Y s t Z R : ℝ} {k d i : ℕ}

theorem window_pos (k : ℕ) (hz : 0 < Z) : 0 < windowFactor k Z := by
  have := windowCost_pos k
  unfold windowFactor
  positivity

theorem smooth_pos (k i : ℕ) (hR : 0 ≤ R) : 0 < smoothCost k i R := by
  have := window_pos k (by positivity : 0 < R+1)
  have := zero_lt_one.trans_le (interpolation_ge (max k i))
  have := Nat.factorial_pos i
  unfold smoothCost
  positivity

/-- Subtracting the Taylor polynomial at the original center permits
polynomial extrapolation from the unit window. -/
theorem enlarge_error (hp : p.natDegree ≤ k)
    (hh : 0 < h) (hz : 1 ≤ Z) (hy : 2*Z ≤ Y) (hx : Y ≤ x) (hb : 0 < B)
    (hT : |T| ≤ B * Y^(k+1))
    (hs : ∀ t : ℝ, |t-h*x| ≤ h → |deviation p T (h*x) t| ≤ B)
    (ht : |t-h*x| ≤ Z*h) :
    |deviation p T (h*x) t| ≤ windowFactor k Z * B := by
  have hy' : 0 < Y := by linarith
  let q := p - C T * jet (h*x) k
  have hq : q.natDegree ≤ k :=
    (natDegree_sub_le _ _).trans (max_le hp ((natDegree_C_mul_le _ _).trans (jet_degree _ _)))
  have he (u : ℝ) :
      deviation p T (h*x) u = q.eval u +
        (T * (jet (h*x) k).eval u - T * Real.log (u/(h*x))) := by
    simp only [deviation,q,eval_sub,eval_mul,eval_C]
    ring
  have hsmall (u) (hu : |u-h*x| ≤ h) : |q.eval u| ≤ 3*B := by
    have hj := scaled_log_error k hh hy' hx zero_le_one (by linarith) hb.le hT
      (by simpa only [one_mul] using hu : |u-h*x| ≤ 1*h)
    rw [one_pow,mul_one] at hj
    rw [eq_sub_of_add_eq (he u).symm]
    exact (abs_sub _ _).trans ((add_le_add (hs u hu) hj).trans (le_of_eq (by ring)))
  have hlarge := window_extension hq (by positivity) hh hsmall ht hz
  have hj := scaled_log_error k hh hy' hx (zero_le_one.trans hz) hy hb.le hT ht
  rw [he]
  exact (abs_add_le _ _).trans ((add_le_add hlarge hj).trans
    (le_of_eq (by unfold windowFactor; ring)))

/-- Near t we may compare with a higher Taylor polynomial at t itself. -/
theorem local_eval (hh : 0 < h) (hy : 4 ≤ Y) (hz : 0 < z) (hb : 0 < B)
    (ht : h*(Y/2) ≤ t) (hs : |s-t| ≤ h) (hT : |T| ≤ B * Y^(d+1)) :
    |(localJet p T z t d).eval s - deviation p T z s| ≤ 2 * (B * 2^(d+1)) := by
  have hy0 : 0 < Y := by linarith
  have ht0 := (by positivity : 0 < h*(Y/2)).trans_le ht
  have hs0 : 0 < s := by nlinarith [(abs_le.mp hs).1]
  have hratio : Y/2 ≤ t/h := (le_div_iff₀ hh).mpr (by linarith)
  have ht' : h * (t/h) = t := mul_div_cancel₀ _ hh.ne'
  have hT' : |T| ≤ (B * 2^(d+1)) * (Y/2)^(d+1) := by
    rw [mul_assoc,← mul_pow,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact hT
  have he := scaled_log_error d hh (by linarith : 0 < Y/2) hratio zero_le_one
    (by linarith) (by positivity) hT' (by simpa only [ht',one_mul] using hs :
      |s-h*(t/h)| ≤ 1*h)
  rw [ht',one_pow,mul_one] at he
  rw [abs_sub_comm] at he
  apply le_trans (le_of_eq _) he
  congr 1
  simp only [localJet,eval_sub,eval_C,eval_mul,deviation,
    Real.log_div ht0.ne' hz.ne',Real.log_div hs0.ne' hz.ne',Real.log_div hs0.ne' ht0.ne']
  ring

theorem abs_add_back (u v : ℝ) : |u| ≤ |u-v|+|v| := by
  simpa only [sub_add_cancel] using abs_add_le (u-v) v

/-- All derivatives have polynomial losses on every fixed enlargement,
including orders above the original degree. -/
theorem smooth (hp : p.natDegree ≤ k) (hh : 0 < h) (hr : 0 ≤ R) (hy : 2*(R+2) ≤ Y)
    (hx : Y ≤ x) (hb : 0 < B) (hT : |T| ≤ B * Y^(k+1))
    (hs : ∀ s : ℝ, |s-h*x| ≤ h → |deviation p T (h*x) s| ≤ B)
    (ht : |t-h*x| ≤ R*h) (i : ℕ) :
    h^i * |iteratedDeriv i (deviation p T (h*x)) t| ≤ smoothCost k i R * B := by
  let d := max k i
  have hj : k ≤ d := le_max_left _ _
  have hi : i ≤ d := le_max_right _ _
  have hy1 : 1 ≤ Y := by linarith
  have hY := zero_lt_one.trans_le hy1
  have hz := mul_pos hh (hY.trans_le hx)
  have h1 : h*(Y/2) ≤ t := by nlinarith [(abs_le.mp ht).1]
  have ht0 := (by positivity : 0 < h*(Y/2)).trans_le h1
  have hT' := hT.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hy1 (Nat.succ_le_succ hj)) hb.le)
  have he (s : ℝ) (hs' : |s-t| ≤ h) : |(localJet p T (h*x) t d).eval s| ≤
      (windowFactor k (R+1) + 2*2^(d+1))*B := by
    have hl := local_eval (p := p) hh (by linarith) hz hb h1 hs' hT'
    have hs'' : |s-h*x| ≤ (R+1)*h :=
      (abs_sub_le _ t _).trans ((add_le_add hs' ht).trans (le_of_eq (by ring)))
    have hu := enlarge_error hp hh (by linarith : 1 ≤ R+1) (by linarith) hx hb hT hs hs''
    exact (abs_add_back _ _).trans ((add_le_add hl hu).trans (le_of_eq (by ring)))
  rw [deviation_coefficient p T hi hz ht0,abs_mul,abs_of_nonneg (Nat.cast_nonneg i.factorial)]
  have hv := translated_bound (localJet_degree (hp.trans hj) T (h*x) t) hh he hi
  exact (le_of_eq (by ring : h^i * ((i.factorial:ℝ) * |(taylor t (localJet p T (h*x) t d)).coeff i|) =
    i.factorial * (|(taylor t (localJet p T (h*x) t d)).coeff i| * h^i))).trans
    ((mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg i.factorial)).trans
      (le_of_eq (by unfold smoothCost; dsimp [d]; ring)))

end

section

variable {p : ℝ[X]} {k b : ℕ} {Y x T h K : ℝ}

/-- Subtracting the rational and constant terms keeps the degree bound. -/
def resid (p : ℝ[X]) (c : ℝ) (R : ℤ[X]) (b : ℕ) : ℝ[X] :=
  p - C c - C (1/(b:ℝ)) * integerPart R

theorem resid_degree (c : ℝ) (b : ℕ) (hp : p.natDegree ≤ k)
    {R : ℤ[X]} (hR : R.natDegree ≤ k) : (resid p c R b).natDegree ≤ k :=
  (natDegree_sub_le _ _).trans (max_le
    ((natDegree_sub_le _ _).trans (max_le hp (by simp)))
    ((natDegree_C_mul_le _ _).trans (natDegree_map_le.trans hR)))

theorem resid_formula (p : ℝ[X]) (c : ℝ) (R : ℤ[X]) (b : ℕ) (T z s : ℝ) :
    deviation (resid p c R b) T z s =
      p.eval s - (c + (integerPart R).eval s/b + T * Real.log (s/z)) := by
  simp only [deviation,resid,eval_sub,eval_mul,eval_C]
  ring

/-- One and the same function works for every order and enlargement.
The condition on Y makes the interval stay in the positive half-line. -/
def Smooth (p : ℝ[X]) (k b : ℕ) (z h Y T K : ℝ) : Prop :=
  ∃ (c : ℝ) (R : ℤ[X]) (F : ℝ → ℝ), R.natDegree ≤ k ∧
    (∀ t : ℝ, p.eval t = c + (integerPart R).eval t / b + T * Real.log (t/z) + F t) ∧
    (∀ t : ℝ, |t-z| ≤ h → |F t| ≤ K) ∧
    (∀ t : ℝ, 0 < t → DifferentiableAt ℝ F t) ∧
    ∀ (C : ℝ) (i : ℕ) (t : ℝ), 0 ≤ C → 2*(C+2) ≤ Y → |t-z| ≤ C*h →
      h^i * |iteratedDeriv i F t| ≤ smoothCost k i C * K

theorem Approx.toSmooth (ha : Approx p k b (h*x) h T K) (hd : p.natDegree ≤ k)
    (hh : 0 < h) (hy : 0 < Y) (hx : Y ≤ x) (hk : 0 < K) (ht : |T| ≤ K*Y^(k+1)) :
    Smooth p k b (h*x) h Y T K := by
  obtain ⟨c,R,hR,he⟩ := ha
  let q := resid p c R b
  have hsmall (t : ℝ) (hlt : |t-h*x| ≤ h) : |deviation q T (h*x) t| ≤ K := by
    unfold q
    rw [resid_formula]
    exact he _ hlt
  refine ⟨c,R,deviation q T (h*x),hR,?_,hsmall,?_,?_⟩
  · intro t
    unfold q
    rw [resid_formula]
    ring
  · intro t ht'
    exact (deviation_first q T (mul_pos hh (hy.trans_le hx)) ht').differentiableAt
  intro C i t hC hy' hlt
  exact smooth (resid_degree c b hd hR) hh hC hy' hx hk ht hsmall hlt i

def lipFactor (k : ℕ) := max 1 (smoothCost k 1 1)

theorem Smooth.toLocal (ha : Smooth p k b (h*x) h Y T K)
    (hh : 0 < h) (hy : 6 ≤ Y) (hx : Y ≤ x) (hk : 0 < K) :
    Local p k b (h*x) h T (lipFactor k * K) := by
  obtain ⟨c,R,F,hR,he,hsmall,hd,hs⟩ := ha
  refine ⟨c,R,F,hR,fun t ht => ⟨he t,(hsmall t ht).trans
    (le_mul_of_one_le_left hk.le (le_max_left _ _))⟩,?_⟩
  intro u v hu hv
  let S := Set.Icc (h*x-h) (h*x+h)
  have hS (t : ℝ) : t ∈ S ↔ |t-h*x| ≤ h := by
    unfold S
    rw [Set.mem_Icc,abs_le]
    exact and_congr (by constructor <;> intro <;> linarith) (by constructor <;> intro <;> linarith)
  have hd' (t) (ht : t ∈ S) := hd t (by nlinarith [ht.1])
  have hbound (t) (ht : t ∈ S) : ‖deriv F t‖ ≤ lipFactor k * K / h := by
    have hb := hs 1 1 t zero_le_one (by linarith) (by rw [one_mul]; exact (hS t).mp ht)
    rw [pow_one,iteratedDeriv_succ,iteratedDeriv_zero] at hb
    rw [Real.norm_eq_abs,le_div_iff₀ hh,mul_comm]
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hk.le)
  have hm := Convex.norm_image_sub_le_of_norm_deriv_le hd' hbound (convex_Icc _ _)
    ((hS _).mpr hu) ((hS _).mpr hv)
  simpa only [Real.norm_eq_abs,div_mul_eq_mul_div] using hm

end

end Poly
end
end Chowla.Lift
end

-- Chowla.Lift.Induction
/-! # Fixed-parameter induction from scalar comparisons to polynomial comparisons -/

noncomputable section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

section

variable {α : Type*} [DecidableEq α] {S : Finset α} {E : Edges α}
  {f g : α → ℝ[X]} {x : α → ℝ} {a : α → ℤ} {k b b' : ℕ}
  {Y Q h L T M T' M' : ℝ}

def join (k b' : ℕ) (a : ℤ) (R : ℤ[X]) := R + C (b':ℤ) * mono (k+1) a

theorem join_degree {R : ℤ[X]} (hR : R.natDegree ≤ k) (b' : ℕ) (z : ℤ) :
    (join k b' z R).natDegree ≤ k+1 :=
  (natDegree_add_le _ _).trans (max_le (hR.trans (Nat.le_succ k))
    ((natDegree_C_mul_le _ _).trans (mono_degree _ _)))

theorem join_eval (k b' : ℕ) (z : ℤ) (R : ℤ[X]) (t : ℝ) :
    (integerPart (join k b' z R)).eval t = (integerPart R).eval t + b' * (z * t^(k+1)) := by
  simp [integerPart,join,mono]

def accumulated (k : ℕ) (M M' : ℝ) := 2 * price (k+1) M * M'

theorem pair_bound {v w B : ℝ} (hb : 0 < b) (hm : 1 ≤ M') (hB : 0 ≤ B)
    (hv : |v| ≤ M' * B) (hw : |w| ≤ B) :
    |v / b + w| ≤ 2 * B * M' := by
  have hb1 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have h1 : |v / b| ≤ |v| := by
    have hnn : |(b:ℝ)| = (b:ℝ) := abs_of_nonneg (Nat.cast_nonneg b)
    rw [abs_div,hnn]
    exact div_le_self (abs_nonneg _) hb1
  exact (abs_add_le _ _).trans ((add_le_add (h1.trans hv)
    (hw.trans (le_mul_of_one_le_left hB hm))).trans (le_of_eq (by ring)))

theorem Descends.reconstruct (hs : Descends S E x f g a k b Y Q h L M T)
    (hh : 0 < h) (hl : 0 < L) (hm : 1 ≤ M) (hm' : 1 ≤ M') (hb' : 0 < b')
    {u : α} (hu : u ∈ S)
    (hr : Approx (reduced S (k+1) b f g a u) k b' (h*x u) h T' (M' * (price (k+1) M * L))) :
    Approx (f u) (k+1) (b*b') (h*x u) h (T'/b + T) (accumulated k M M' * L) := by
  obtain ⟨c,R,hdeg,herr⟩ := hr
  have hb := hs.bpos
  have hcost := zero_lt_one.trans_le (hm.trans (price_le (k+1) hm))
  refine ⟨c/b,join k b' (a u) R,join_degree hdeg _ _,?_⟩
  intro t ht
  have h1 := herr t ht
  rw [reduced_eval hu] at h1
  have h2 := hs.correction u hu t (by linarith)
  have h3 := pair_bound hb hm' (mul_pos hcost hl).le h1 h2
  rw [join_eval,Nat.cast_mul]
  refine le_trans (le_of_eq ?_) (h3.trans (le_of_eq (by unfold accumulated; ring)))
  congr 1
  field_simp
  ring

theorem accumulated_ge (k : ℕ) (hm : 1 ≤ M) (hm' : 1 ≤ M') :
    M' ≤ accumulated k M M' := by
  have h := hm.trans (price_le (k+1) hm)
  exact le_mul_of_one_le_left (zero_le_one.trans hm') (by linarith)

theorem Descends.combine (hs : Descends S E x f g a k b Y Q h L M T)
    (hy : 1 ≤ Y) (hh : 0 < h) (hl : 0 < L) (hm : 1 ≤ M) (hm' : 1 ≤ M')
    (P : Finset ℕ) (hr : Result (induced E S) x (reduced S (k+1) b f g a) P
      k Y h (price (k+1) M * L) M') :
    Result E x f P (k+1) Y h L (accumulated k M M') := by
  obtain ⟨V,b',T',hv,hb',hb'',ht',hf⟩ := hr
  rw [count_induced] at hv
  have hp := zero_lt_one.trans_le (hm.trans (price_le (k+1) hm))
  have hY := zero_lt_one.trans_le hy
  have hM := zero_lt_one.trans_le hm'
  refine ⟨V ∩ S,b*b',T'/b+T,?_,Nat.mul_pos hs.bpos hb',?_,?_,?_⟩
  · exact (div_le_div_of_nonneg_left (by positivity) hM (accumulated_ge k hm hm')).trans hv
  · rw [Nat.cast_mul]
    apply mul_le_mul _ hb'' (Nat.cast_nonneg _) (by positivity)
    linarith [hs.ble,price_le (k+1) hm]
  · have h1 : |T'| ≤ M' * (price (k+1) M * L * Y^((k+1)+1)) := by
      rw [← mul_assoc M']
      exact ht'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy (Nat.le_succ _))
        (by positivity))
    exact (pair_bound hs.bpos hm' (by positivity) h1 hs.size).trans
      (le_of_eq (by unfold accumulated; ring))
  intro u hu
  obtain ⟨hu',hu⟩ := mem_inter.mp hu
  exact hs.reconstruct hh hl hm hm' hb' hu (hf u hu')

end

open Chowla.PrimeTwist
universe u

variable {Y Q δ M M' : ℝ} {k : ℕ}

/-- The extra factor M in the lower bound on h pays for all future scale changes.
A single spare power of Q will absorb it uniformly. -/
def Works (k : ℕ) (Y Q δ M : ℝ) : Prop :=
  let P := dyadicPrimes Q
  ∀ {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] {E : Edges α}
    {x : α → ℝ} {f : α → ℝ[X]} {h L : ℝ}, Positions E x P Y Q → Balanced E →
    δ * (Fintype.card α:ℝ) * (P.card:ℝ)^2 ≤ countEdges E univ univ →
    1 ≤ L → Q^4 * (M * L) ≤ h → (∀ r, (f r).natDegree ≤ k) → Compatible E x f k 1 Q h L →
    Result E x f P k Y h L M

theorem work_zero (ht : Top.{u} Y Q δ M 1) (hm : 1 ≤ M) : Works.{u} 0 Y Q δ M := by
  intro α inst dec ne E x f h L hp hsym hc hL _ hf _
  have hq := hp.qpos
  have hphi : Phase E (fun _ => 0) 1 (1/(10*Q^(3*1))) := by
    intro a l p q _
    apply Near.of_abs
    simp only [mul_zero,sub_zero,abs_zero]
    positivity
  obtain ⟨S,_,_,_,_,_,hedge,_,_⟩ := ht hp hsym le_rfl hc hphi
  have hY := hp.ypos
  have hM := zero_lt_one.trans_le hm
  have hl := zero_lt_one.trans_le hL
  refine ⟨S,1,0,le_trans (le_of_eq (by ring)) hedge,by decide,by simpa using hm,?_,?_⟩
  · rw [abs_zero]; positivity
  intro r _
  refine ⟨(f r).coeff 0,0,by simp,?_⟩
  intro t _
  have he : (f r).eval t = (f r).coeff 0 := by
    conv_lhs => rw [eq_C_of_natDegree_le_zero (hf r),eval_C]
  simp [integerPart,he,mul_nonneg hM.le hl.le]

theorem work_step (hy : 12 ≤ Y) (ht : Top.{u} Y Q δ M (k+1))
    (hm : 1 ≤ M) (hm' : 1 ≤ M')
    (ih : Works.{u} k Y Q (1/(2*M)) M') :
    Works.{u} (k+1) Y Q δ (accumulated k M M') := by
  intro α inst dec ne E x f h L hp hsym he hL hh hf hc
  have hY := hp.ypos
  have hQ := hp.qpos
  have hl := zero_lt_one.trans_le hL
  have hM := zero_lt_one.trans_le hm
  have hprice := hm.trans (price_le (k+1) hm)
  have hprice0 := zero_lt_one.trans_le hprice
  have hp' : price (k+1) M * M' ≤ accumulated k M M' := by
    unfold accumulated
    exact mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans hm')
  have hn : 10 ≤ accumulated k M M' := by
    have hn' := (le_mul_of_one_le_right hprice0.le hm').trans hp'
    linarith [price_ge (k+1) hm]
  have hh' : Q^4 * (10*L) ≤ h := by
    apply le_trans _ hh
    gcongr
  obtain ⟨S,b,g,a,T,hs,hd⟩ := ht.step hp hsym hy hL hh' hm he hf hc
  have hsize : (Fintype.card α:ℝ) ≤ 2*Y := by simpa using hp.card_bound univ
  have hnext := next_density hsize hM hs
  have hscale : Q^4 * (M' * (price (k+1) M * L)) ≤ h := by
    apply le_trans _ hh
    rw [← mul_assoc M',mul_comm M']
    gcongr
  have hout := ih (hp.sub (induced_le E S)) (hsym.induced S) hnext
    (one_le_mul_of_one_le_of_one_le hprice hL) hscale hd.degree hd.comparison
  exact hd.combine hp.hY (lt_of_lt_of_le (by positivity) hh') hl hm hm' (dyadicPrimes Q) hout

end Poly
end
end Chowla.Lift
end
