import Mathlib

/- Copyright 2026 Tianbao Zhou, Lutong Zou, Kairui Yang, Xu Miao and Tong Yang
CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
Adapted from https://github.com/czynb666/goldbach-19-8/tree/a1e203b0e313cec3c4027392e8e6724ce1237891/lean
Changed module layout, namespaces and large power calculations.
Omitted diagnostic commands. -/

/- Goldbach19.EndpointPowers -/
section
noncomputable section
namespace HXEX19.EndpointPowers

set_option maxHeartbeats 800000 in
structure Params where
  u : ℝ
  w : ℝ
  d : ℝ
  σ : ℝ
  e₀ : ℝ
  π₀ : ℝ
  ξ : ℝ
  hu : 0 ≤ u
  hw : 0 ≤ w
  budget : u + w ≤ 1 / 20
  dlo : -(4 * w) / 3 ≤ d
  dhi : d ≤ 0
  slo : 0 ≤ σ
  shi : σ ≤ u
  elo : 0 ≤ e₀
  ehi : e₀ ≤ u - π₀
  plo : 0 ≤ π₀
  phi : π₀ ≤ σ
  xlo : 0 ≤ ξ

namespace Params

variable (p : Params)

set_option maxHeartbeats 800000 in
def v : ℝ := (p.w + 1 / 5) / 2
set_option maxHeartbeats 800000 in
def ν : ℝ := 6 / 5 + p.w
set_option maxHeartbeats 800000 in
def g : ℝ := 4 / 5 - p.w
set_option maxHeartbeats 800000 in
def a : ℝ := 2 / 5 + p.d
set_option maxHeartbeats 800000 in
def b : ℝ := 2 - p.a
set_option maxHeartbeats 800000 in
def A : ℝ := p.b + 2 * p.a
set_option maxHeartbeats 800000 in
def n : ℝ := p.ν - 2 * p.σ - p.e₀
set_option maxHeartbeats 800000 in
def r₀ : ℝ := p.u - p.e₀
set_option maxHeartbeats 800000 in
def nStar : ℝ := p.ν - 2 * p.u + p.e₀
set_option maxHeartbeats 800000 in
def lam : ℝ := max 0 (2 * p.d + p.w - 2 * p.σ)
set_option maxHeartbeats 800000 in
def mStar : ℝ := p.nStar + 2 * p.π₀ + p.ξ
set_option maxHeartbeats 800000 in
def H : ℝ := 2 * p.r₀ + 2 * p.σ - 3 * p.π₀ - p.ξ + p.lam
set_option maxHeartbeats 800000 in
def zStar : ℝ := p.mStar + 2 * p.H
set_option maxHeartbeats 800000 in
def gap : ℝ := 1 / 20 - p.u - p.w
set_option maxHeartbeats 800000 in
def fourth : ℝ := p.ν - p.u - 2 + 4 * (3 / 2 - p.v)

set_option maxHeartbeats 800000 in
theorem fourth_eq : p.fourth = 24 / 5 - p.u - p.w ∧
    p.fourth = 19 / 4 + p.gap ∧ p.fourth / 2 = 19 / 8 + p.gap / 2 := by
  unfold fourth ν v gap
  exact ⟨by ring, by ring, by ring⟩

set_option maxHeartbeats 800000 in
theorem scales :
    p.ν = 1 + 2 * p.v ∧ p.g = 1 - 2 * p.v ∧
    1 / 3 ≤ p.a ∧ p.a ≤ 2 / 5 ∧ 8 / 5 ≤ p.b ∧ 7 / 3 ≤ p.A := by
  simp only [ν, g, v, A, b, a]
  refine ⟨by ring, by ring, ?_, ?_, ?_, ?_⟩ <;>
    linarith only [p.dlo, p.dhi, p.hu, p.budget]

set_option maxHeartbeats 800000 in
theorem sample_tests {r : ℝ} (hr : 1 - p.u ≤ r) (hr' : r ≤ 1) :
    2 * p.a < r ∧ p.b < 2 * r ∧ 2 * (r - p.a) < p.b ∧
    p.v < p.a / 2 ∧ 2 - r < 3 / 2 - p.v ∧
    1 / 12 ≤ p.a - 2 * p.v - 2 * p.u ∧ p.ν - p.u ≤ p.b := by
  simp only [ν, v, b, a]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    linarith only [p.dlo, p.dhi, p.hu, p.hw, p.budget, hr, hr']

set_option maxHeartbeats 800000 in
theorem lam_bounds : 0 ≤ p.lam ∧ p.lam ≤ p.w := by
  unfold lam
  exact ⟨le_max_left _ _, max_le p.hw (by linarith only [p.dhi, p.slo])⟩

set_option maxHeartbeats 800000 in
theorem fejer_tests :
    p.lam = max 0 (p.ν - 2 * p.σ + p.a - p.b) ∧
    p.n + p.a - p.b - p.π₀ ≤ p.lam ∧
    p.σ < p.a - p.r₀ + p.π₀ ∧
    p.σ < p.a - 2 * p.r₀ + 2 * p.π₀ + p.ξ - p.lam := by
  have hf : p.ν - 2 * p.σ + p.a - p.b = 2 * p.d + p.w - 2 * p.σ := by
    unfold ν b a
    ring
  have hl : 2 * p.d + p.w - 2 * p.σ ≤ p.lam := le_max_right _ _
  refine ⟨congrArg (max (0 : ℝ)) hf.symm, ?_, ?_, ?_⟩
  · unfold n
    linarith only [hf, hl, p.elo, p.plo]
  · unfold r₀
    linarith only [p.scales.2.2.1, p.elo, p.plo, p.shi, p.budget, p.hw]
  · unfold r₀
    linarith only [p.scales.2.2.1, p.elo, p.plo, p.shi, p.budget, p.hw,
      p.xlo, p.lam_bounds.2]

set_option maxHeartbeats 800000 in
theorem transposition :
    p.ν - p.u + p.a - p.σ = p.n + p.a + p.σ - p.r₀ ∧
    2 * (p.ν - p.u + p.a - p.σ) - (p.ν - p.u) = p.n + 2 * p.a - p.r₀ ∧
    2 * (p.n + 2 * p.a - p.r₀) - (p.a - p.π₀ + p.n) =
      p.n + 3 * p.a - 2 * p.r₀ + p.π₀ ∧
    2 * (p.n + 3 * p.a - 2 * p.r₀ + p.π₀) -
      (p.n + 2 * p.a - p.π₀ - p.ξ + p.lam) =
      p.n + 4 * p.a - 4 * p.r₀ + 3 * p.π₀ + p.ξ - p.lam ∧
    (p.n + 4 * p.a - 4 * p.r₀ + 3 * p.π₀ + p.ξ - p.lam) -
      (p.nStar + 2 * p.a) = 2 * p.a - p.H := by
  simp only [H, nStar, n, r₀]
  exact ⟨by ring, by ring, by ring, by ring, by ring⟩

set_option maxHeartbeats 800000 in
theorem H_bounds : p.H ≤ 4 * p.u + p.w ∧ 4 * p.u + p.w ≤ 1 / 5 - 3 * p.w := by
  unfold H r₀
  constructor
  · linarith only [p.elo, p.plo, p.xlo, p.shi, p.lam_bounds.2]
  · linarith only [p.budget]

set_option maxHeartbeats 800000 in
theorem zStar_eq :
    p.zStar = p.ν + 2 * p.u + 4 * p.σ - 3 * p.e₀ - 4 * p.π₀ - p.ξ + 2 * p.lam := by
  unfold zStar mStar nStar H r₀
  ring

set_option maxHeartbeats 800000 in
theorem z_bounds :
    p.zStar ≤ 6 / 5 + 6 * p.u + 3 * p.w ∧
    p.zStar ≤ 3 / 2 - 3 * p.w ∧ p.zStar ≤ 3 / 2 := by
  have h := p.zStar_eq
  unfold ν at h
  have h₁ : p.zStar ≤ 6 / 5 + 6 * p.u + 3 * p.w := by
    linarith only [h, p.elo, p.plo, p.xlo, p.shi, p.lam_bounds.2]
  exact ⟨h₁, by linarith only [h₁, p.budget], by linarith only [h₁, p.budget, p.hw]⟩

set_option maxHeartbeats 800000 in
theorem plane_gaps : p.zStar ≤ 4 * p.a - 1 / 12 ∧ p.zStar ≤ p.b - 1 / 10 := by
  constructor
  · have h := p.zStar_eq
    unfold ν lam at h
    unfold a
    rcases le_total (2 * p.d + p.w - 2 * p.σ) 0 with h₀ | h₁
    · rw [max_eq_left h₀] at h
      linarith only [h, p.elo, p.plo, p.xlo, p.dlo, p.shi, p.budget, p.hu]
    · rw [max_eq_right h₁] at h
      linarith only [h, p.elo, p.plo, p.xlo, p.budget, p.hu]
  · linarith only [p.z_bounds.2.2, p.scales.2.2.2.2.1]

set_option maxHeartbeats 800000 in
theorem rich_pairs {vertices edges paths z : ℝ}
    (hV : vertices ≤ p.mStar) (hE : vertices + 2 * p.a - p.H ≤ edges)
    (hP : edges + 2 * p.a - p.H ≤ paths)
    (hD : paths ≤ 2 * vertices + (4 * p.a - z)) :
    z ≤ p.zStar ∧ 1 / 12 ≤ 4 * p.a - z ∧
    (6 * p.a - p.A) + 1 / 10 ≤ 4 * p.a - z := by
  have hz : z ≤ p.zStar := by
    unfold zStar
    linarith only [hV, hE, hP, hD]
  refine ⟨hz, by linarith only [hz, p.plane_gaps.1], ?_⟩
  unfold A
  linarith only [hz, p.plane_gaps.2]

set_option maxHeartbeats 800000 in
theorem shift_bounds :
    p.zStar - p.a ≤ 4 / 5 + 6 * p.u + 13 * p.w / 3 ∧
    p.zStar - p.a ≤ 11 / 10 ∧
    p.zStar - 2 * p.a ≤ 2 / 5 + 6 * p.u + 17 * p.w / 3 ∧
    p.zStar - 2 * p.a ≤ 7 / 10 := by
  unfold a
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [p.z_bounds.1, p.dlo, p.budget, p.hw]

set_option maxHeartbeats 800000 in
theorem denominator_bounds {r : ℝ} (hr : 1 - p.u ≤ r) :
    2 * p.zStar - p.A ≤ 3 / 5 - 6 * p.w - p.d ∧
    3 / 5 - 6 * p.w - p.d ≤ 3 / 5 ∧ p.zStar - r ≤ 11 / 20 ∧
    max (2 * p.zStar - p.A) (p.zStar - r) ≤ 3 / 5 := by
  have h₁ : 2 * p.zStar - p.A ≤ 3 / 5 - 6 * p.w - p.d := by
    unfold A b a
    linarith only [p.z_bounds.2.1]
  have h₂ : 3 / 5 - 6 * p.w - p.d ≤ 3 / 5 := by
    linarith only [p.hw, p.dlo]
  have h₃ : p.zStar - r ≤ 11 / 20 := by
    linarith only [hr, p.budget, p.hw, p.z_bounds.2.2]
  exact ⟨h₁, h₂, h₃, max_le (h₁.trans h₂) (by linarith only [h₃])⟩

set_option maxHeartbeats 800000 in
theorem deletion_bounds :
    max 0 (2 * (6 / 5) - p.A) = -p.d ∧
    2 * p.H + 3 / 5 - p.g - p.a ≤ -1 / 5 - 11 * p.w / 3 ∧
    2 * p.H - p.d - p.g ≤ -2 / 5 - 11 * p.w / 3 := by
  simp only [A, b, a, g]
  refine ⟨?_, ?_, ?_⟩
  · rw [max_eq_right (by linarith only [p.dhi])]
    ring
  · linarith only [p.H_bounds.1, p.H_bounds.2, p.dlo]
  · linarith only [p.H_bounds.1, p.H_bounds.2, p.dlo]

set_option maxHeartbeats 800000 in
theorem label_gap {z t : ℝ} (ht : 6 / 5 ≤ t) (hz : z ≤ p.zStar) :
    z - t - p.a ≤ -1 / 30 ∧
    max 0 (4 * p.a - t - p.a) ≤ (4 * p.a - z) - 1 / 30 := by
  have h : z - t - p.a ≤ -1 / 30 := by
    linarith only [p.scales.2.2.1, p.z_bounds.2.2, ht, hz]
  exact ⟨h, max_le (by linarith only [p.plane_gaps.1, hz]) (by linarith only [h])⟩

set_option maxHeartbeats 800000 in
def sharp : ℝ := p.H - p.g / 2 + 2 * p.zStar - 3 * p.a - p.b
set_option maxHeartbeats 800000 in
def rankOne (z t : ℝ) : ℝ := p.H - p.g / 2 + (z - t) / 2
set_option maxHeartbeats 800000 in
def rankTwo (z t : ℝ) : ℝ := p.rankOne z t + (2 * t - p.a - p.A)
set_option maxHeartbeats 800000 in
def row (z t : ℝ) : ℝ := max (p.rankOne z t) (p.rankTwo z t)

set_option maxHeartbeats 800000 in
theorem sharp_eq :
    p.sharp = -4 / 5 + 6 * p.u + 10 * p.σ - 8 * p.e₀ - 11 * p.π₀ - 3 * p.ξ +
      5 * p.lam + (5 / 2) * p.w - 2 * p.d := by
  unfold sharp
  rw [p.zStar_eq]
  unfold H r₀ ν g b a
  ring

set_option maxHeartbeats 800000 in
theorem sharp_loss :
    p.sharp ≤ -16 * p.gap - (35 / 6) * p.w - 10 * (p.u - p.σ) -
      8 * p.e₀ - 11 * p.π₀ - 3 * p.ξ := by
  unfold gap
  linarith only [p.sharp_eq, p.dlo, p.lam_bounds.2]

set_option maxHeartbeats 800000 in
theorem sharp_bound :
    p.sharp ≤ -4 / 5 + 16 * p.u + (61 / 6) * p.w ∧
    p.sharp ≤ -16 * p.gap := by
  have h := p.sharp_loss
  unfold gap at h ⊢
  constructor <;> linarith only [h, p.shi, p.elo, p.plo, p.xlo, p.hw]

set_option maxHeartbeats 800000 in
theorem strict_tests {r : ℝ} (hr : 1 - p.u ≤ r) (hs : p.u + p.w < 1 / 20) :
    p.H + p.σ < p.a ∧ p.zStar < min (4 * p.a) p.b ∧ 2 * p.H + p.a < p.g ∧
    p.zStar - p.a < p.A / 2 ∧ p.zStar - 2 * p.a < r ∧
    p.H + 2 * p.zStar - 3 * p.a - p.b < p.g / 2 := by
  obtain ⟨_, _, ha, ha', _, hA⟩ := p.scales
  refine ⟨?_, lt_min ?_ ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [ha, p.H_bounds.1, p.shi, hs, p.hw]
  · linarith only [p.plane_gaps.1]
  · linarith only [p.plane_gaps.2]
  · unfold g
    linarith only [p.H_bounds.1, ha', hs, p.hw]
  · linarith only [p.shift_bounds.2.1, hA]
  · linarith only [p.shift_bounds.2.2.2, hr, hs, p.hw]
  · have h := p.sharp_bound.2
    unfold sharp gap at h
    linarith only [h, hs]

set_option maxHeartbeats 800000 in
theorem row_formula (z t : ℝ) :
    (t - p.g) / 2 + (4 * p.a - t) - (4 * p.a - z) / 2 +
      max 0 (2 * t - p.a - p.A) - (2 * p.a - p.H) = p.row z t := by
  unfold row rankTwo
  rcases le_total 0 (2 * t - p.a - p.A) with h | h
  · have h' : p.rankOne z t ≤ p.rankOne z t + (2 * t - p.a - p.A) := by
      linarith only [h]
    rw [max_eq_right h, max_eq_right h']
    unfold rankOne
    ring
  · have h' : p.rankOne z t + (2 * t - p.a - p.A) ≤ p.rankOne z t := by
      linarith only [h]
    rw [max_eq_left h, max_eq_left h']
    unfold rankOne
    ring

set_option maxHeartbeats 800000 in
theorem rankOne_bound {z t : ℝ} (ht : 6 / 5 ≤ t) (hz : z ≤ p.zStar) :
    p.rankOne z t ≤ -1 / 20 := by
  unfold rankOne g
  linarith only [p.H_bounds.1, p.H_bounds.2, p.z_bounds.2.2, p.hw, ht, hz]

set_option maxHeartbeats 800000 in
theorem rankTwo_eq (z t : ℝ) :
    p.rankTwo z t = p.sharp - 2 * (p.zStar - z) - (3 / 2) * (z - t) := by
  unfold rankTwo rankOne sharp A
  ring

set_option maxHeartbeats 800000 in
theorem row_bound {z t : ℝ} (ht : 6 / 5 ≤ t) (htz : t ≤ z) (hz : z ≤ p.zStar) :
    p.row z t ≤ -min (1 / 20) (16 * p.gap) := by
  apply max_le
  · linarith only [p.rankOne_bound ht hz, min_le_left (1 / 20 : ℝ) (16 * p.gap)]
  · linarith only [p.rankTwo_eq z t, p.sharp_bound.2, htz, hz,
      min_le_right (1 / 20 : ℝ) (16 * p.gap)]

set_option maxHeartbeats 800000 in
theorem row_strict {z t : ℝ} (ht : 6 / 5 ≤ t) (htz : t ≤ z) (hz : z ≤ p.zStar)
    (hs : p.u + p.w < 1 / 20) : p.row z t < 0 := by
  have h : 0 < min (1 / 20) (16 * p.gap) := by
    unfold gap
    exact lt_min (by norm_num) (by linarith only [hs])
  linarith only [p.row_bound ht htz hz, h]

set_option maxHeartbeats 800000 in
theorem no_excess {vertices edges paths z t : ℝ}
    (hV : vertices ≤ p.mStar) (hE : vertices + 2 * p.a - p.H ≤ edges)
    (hP : edges + 2 * p.a - p.H ≤ paths)
    (hD : paths ≤ 2 * vertices + (4 * p.a - z))
    (ht : 6 / 5 ≤ t) (htz : t ≤ z)
    (hR : paths ≤ edges + (t - p.g) / 2 + (4 * p.a - t) -
      (4 * p.a - z) / 2 + max 0 (2 * t - p.a - p.A))
    (hs : p.u + p.w < 1 / 20) : False := by
  have hz := (p.rich_pairs hV hE hP hD).1
  linarith only [p.row_formula z t, p.row_strict ht htz hz hs, hR, hP]

set_option maxHeartbeats 800000 in
theorem fourth_bound {z t : ℝ} (ht : 6 / 5 ≤ t) (htz : t ≤ z) (hz : z ≤ p.zStar)
    (hR : 0 ≤ p.row z t) :
    p.fourth ≤ 19 / 4 ∧ p.fourth / 2 ≤ 19 / 8 := by
  have hs : 1 / 20 ≤ p.u + p.w :=
    le_of_not_gt fun h => (not_lt_of_ge hR) (p.row_strict ht htz hz h)
  constructor <;> linarith only [hs, p.fourth_eq.1]

set_option maxHeartbeats 800000 in
def Boundary (z t : ℝ) : Prop :=
  p.u = 1 / 20 ∧ p.σ = 1 / 20 ∧ p.w = 0 ∧ p.d = 0 ∧ p.e₀ = 0 ∧
  p.π₀ = 0 ∧ p.ξ = 0 ∧ z = 3 / 2 ∧ t = 3 / 2

set_option maxHeartbeats 800000 in
theorem boundary_of_nonneg {z t : ℝ} (ht : 6 / 5 ≤ t) (htz : t ≤ z) (hz : z ≤ p.zStar)
    (hR : 0 ≤ p.row z t) : p.Boundary z t := by
  have h₂ : 0 ≤ p.rankTwo z t := by
    by_contra h
    apply (not_lt_of_ge hR)
    exact max_lt (by linarith only [p.rankOne_bound ht hz]) (lt_of_not_ge h)
  have h₀ : 0 ≤ p.gap := by
    unfold gap
    linarith only [p.budget]
  have hsum : 16 * p.gap + (35 / 6) * p.w + 10 * (p.u - p.σ) + 8 * p.e₀ +
      11 * p.π₀ + 3 * p.ξ + 2 * (p.zStar - z) + (3 / 2) * (z - t) ≤ 0 := by
    linarith only [h₂, p.rankTwo_eq z t, p.sharp_loss]
  have hvan : p.gap = 0 ∧ p.w = 0 ∧ p.u = p.σ ∧ p.e₀ = 0 ∧
      p.π₀ = 0 ∧ p.ξ = 0 ∧ p.zStar = z ∧ z = t := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith only [hsum, h₀, p.hw, p.shi, p.elo, p.plo, p.xlo, hz, htz]
  obtain ⟨hgap, hw, hus, he, hp, hx, hzz, hzt⟩ := hvan
  unfold gap at hgap
  have hu : p.u = 1 / 20 := by linarith only [hgap, hw]
  have hs : p.σ = 1 / 20 := by linarith only [hus, hu]
  have hd : p.d = 0 := by linarith only [hw, p.dlo, p.dhi]
  have hl : p.lam = 0 := by linarith only [hw, p.lam_bounds.1, p.lam_bounds.2]
  have hz' := p.zStar_eq
  unfold ν at hz'
  have hZ : z = 3 / 2 := by linarith only [hz', hzz, hu, hw, hs, he, hp, hx, hl]
  exact ⟨hu, hs, hw, hd, he, hp, hx, hZ, hzt.symm.trans hZ⟩

set_option maxHeartbeats 800000 in
theorem equality_iff {z t : ℝ} (ht : 6 / 5 ≤ t) (htz : t ≤ z) (hz : z ≤ p.zStar) :
    p.row z t = 0 ↔ p.Boundary z t := by
  constructor
  · intro hR
    exact p.boundary_of_nonneg ht htz hz (le_of_eq hR.symm)
  · rintro ⟨hu, hs, hw, hd, he, hp, hx, hZ, hT⟩
    have hl : p.lam = 0 := by linarith only [hw, p.lam_bounds.1, p.lam_bounds.2]
    norm_num [row, rankTwo, rankOne, A, b, a, g, H, r₀, max_def, hl,
      hu, hs, hw, hd, he, hp, hx, hZ, hT]

set_option maxHeartbeats 800000 in
theorem boundary_scales {z t : ℝ} (h : p.Boundary z t) :
    p.v = 1 / 10 ∧ p.a = 2 / 5 ∧ p.H = 1 / 5 ∧ p.mStar = 11 / 10 ∧
    p.zStar = 3 / 2 ∧ 4 * p.a - z = 1 / 10 ∧ t - p.g = 7 / 10 ∧
    p.fourth = 19 / 4 := by
  obtain ⟨hu, hs, hw, hd, he, hp, hx, hZ, hT⟩ := h
  have hl : p.lam = 0 := by linarith only [hw, p.lam_bounds.1, p.lam_bounds.2]
  norm_num [v, a, zStar, mStar, nStar, H, r₀, ν, g, fourth, hl,
    hu, hs, hw, hd, he, hp, hx, hZ, hT]

set_option maxHeartbeats 800000 in
theorem minimum_loss_zero {z t loss : ℝ} (h : p.Boundary z t) (h₀ : 0 ≤ loss)
    (hs : p.σ ≤ p.u - loss) : loss = 0 := by
  linarith only [h.1, h.2.1, h₀, hs]

set_option maxHeartbeats 800000 in
theorem graph_at_equality {z t vertices edges paths : ℝ} (h : p.Boundary z t)
    (hV : vertices ≤ p.mStar) (hE : vertices + 2 * p.a - p.H ≤ edges)
    (hP : edges + 2 * p.a - p.H ≤ paths)
    (hD : paths ≤ 2 * vertices + (4 * p.a - z)) :
    vertices = 11 / 10 ∧ edges = 17 / 10 ∧ paths = 23 / 10 := by
  obtain ⟨_, ha, hH, hm, _, hD₁, _, _⟩ := p.boundary_scales h
  refine ⟨?_, ?_, ?_⟩ <;> linarith only [ha, hH, hm, hD₁, hV, hE, hP, hD]

end Params
end HXEX19.EndpointPowers
end
end

/- Goldbach19.PathArithmetic -/
section
namespace PathArithmetic

variable {q x y z z' s t l f s' t' l' f' j k j' k' U V U' V' J J' : ℤ}

theorem primitive_of_primes {a b c d : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    IsCoprime ((a : ℤ) * b) ((c : ℤ) * d) := by
  have ac := ((Nat.coprime_primes ha hc).mpr hac).isCoprime
  have ad := ((Nat.coprime_primes ha hd).mpr had).isCoprime
  have bc := ((Nat.coprime_primes hb hc).mpr hbc).isCoprime
  have bd := ((Nat.coprime_primes hb hd).mpr hbd).isCoprime
  exact (ac.mul_right ad).mul_left (bc.mul_right bd)

theorem unreduced_dvd {d : ℤ}
    (hprim : ∃ a b c : ℤ, a * q + b * x + c * y = 1)
    (hdq : d ∣ q) (hdx : d ∣ x) (h : U * x - V * y = q * J) : d ∣ V := by
  obtain ⟨a, b, c, habc⟩ := hprim
  obtain ⟨m, hm⟩ := hdq
  obtain ⟨n, hn⟩ := hdx
  rw [hm, hn] at habc h
  have hdy : IsCoprime d y := by
    refine ⟨a * m + b * n, c, ?_⟩
    linear_combination habc
  apply hdy.dvd_of_dvd_mul_right
  refine ⟨U * n - m * J, ?_⟩
  linear_combination -h

private theorem unit_product (huv : IsCoprime U V) (hy : IsCoprime y q)
    (h : U * x - V * y = q * J) : IsCoprime U q := by
  obtain ⟨a, b, hab⟩ := huv
  obtain ⟨c, d, hcd⟩ := hy
  refine ⟨a + b * c * x, b * (d * V - c * J), ?_⟩
  linear_combination b * c * h + b * V * hcd + hab

theorem products_coprime (huv : IsCoprime U V) (hx : IsCoprime x q)
    (hy : IsCoprime y q) (h : U * x - V * y = q * J) :
    IsCoprime U q ∧ IsCoprime V q := by
  have hr : V * y - U * x = q * (-J) := by linear_combination -h
  exact ⟨unit_product huv hy h, unit_product huv.symm hx hr⟩

theorem primitive_line {A B : ℤ} (htl : IsCoprime t l) (h : l * A = t * B) :
    ∃! m : ℤ, A = t * m ∧ B = l * m := by
  obtain ⟨a, b, hab⟩ := htl
  refine ⟨a * A + b * B, ⟨?_, ?_⟩, ?_⟩
  · linear_combination b * h - A * hab
  · linear_combination -a * h - B * hab
  · rintro w ⟨hA, hB⟩
    linear_combination -a * hA - b * hB - w * hab

theorem positive_primitive_unique (huv : IsCoprime U V) (huv' : IsCoprime U' V')
    (hu : 0 < U) (hu' : 0 < U') (h : U * V' = U' * V) : U = U' ∧ V = V' := by
  have hd : U ∣ U' := huv.dvd_of_dvd_mul_right ⟨V', h.symm⟩
  have hd' : U' ∣ U := huv'.dvd_of_dvd_mul_right ⟨V, h⟩
  have he := Int.dvd_antisymm hu.le hu'.le hd hd'
  rw [← he] at h
  exact ⟨he, mul_left_cancel₀ hu.ne' h.symm⟩

theorem exact_middle (hp : IsCoprime (s * l) (t * f)) (hx : IsCoprime x q)
    (hy : IsCoprime y q) (h : s * l * x - t * f * y = q * (l * j + t * k)) :
    ∃! z : ℤ, s * x - t * z = q * j ∧ l * z - f * y = q * k ∧ IsCoprime z q := by
  have hs := (products_coprime hp hx hy h).1.of_mul_left_left
  have htl := hp.of_mul_left_right.of_mul_right_left.symm
  have he : l * (s * x - q * j) = t * (f * y + q * k) := by linear_combination h
  obtain ⟨w, ⟨hw, hw'⟩, huniq⟩ := primitive_line htl he
  have htw : IsCoprime (t * w) q := by
    rw [← hw]
    exact IsCoprime.sub_mul_left_left_iff.mpr (hs.mul_left hx)
  refine ⟨w, ⟨?_, ?_, htw.of_mul_left_right⟩, ?_⟩
  · linear_combination hw
  · linear_combination -hw'
  · rintro v ⟨h₁, h₂, _⟩
    exact huniq v ⟨by linear_combination h₁, by linear_combination -h₂⟩

theorem compose (h₁ : s * x - t * z = q * j) (h₂ : l * z - f * y = q * k) :
    s * l * x - t * f * y = q * (l * j + t * k) := by
  linear_combination l * h₁ + t * h₂

theorem edge_index {q' x' : ℤ} (hst : IsCoprime s t)
    (h : s * x - t * z = q * j) (h' : s * x' - t * z' = q' * j) :
    t ∣ q * x' - q' * x := by
  apply hst.symm.dvd_of_dvd_mul_left
  refine ⟨q * z' - q' * z, ?_⟩
  linear_combination q * h' - q' * h

theorem edge_residues (hst : IsCoprime s t) (q j r : ℤ) :
    ∃ x z : ℤ, s * x - q * j = r + t * z := by
  obtain ⟨a, b, hab⟩ := hst
  refine ⟨a * (r + q * j), -b * (r + q * j), ?_⟩
  linear_combination (r + q * j) * hab

theorem row_determinant (hx : IsCoprime x q)
    (h : U * x - V * y = q * J) (h' : U' * x - V' * y = q * J') :
    q ∣ U * V' - V * U' := by
  apply hx.symm.dvd_of_dvd_mul_right
  refine ⟨V' * J - V * J', ?_⟩
  linear_combination V' * h - V * h'

theorem shared_determinant {p : ℤ} (huv : IsCoprime U V) (hx : IsCoprime x q)
    (hy : IsCoprime y q) (h : U * x - V * y = q * J) (h' : U' * x - V' * y = q * J')
    (hp : (p ∣ U ∧ p ∣ U') ∨ (p ∣ V ∧ p ∣ V')) :
    q * p ∣ U * V' - V * U' := by
  obtain ⟨hu, hv⟩ := products_coprime huv hx hy h
  have hd := row_determinant hx h h'
  rcases hp with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact (hu.of_isCoprime_of_dvd_left h₁).symm.mul_dvd hd
      (dvd_sub (h₁.mul_right V') (h₂.mul_left V))
  · exact (hv.of_isCoprime_of_dvd_left h₁).symm.mul_dvd hd
      (dvd_sub (h₂.mul_left U) (h₁.mul_right U'))

theorem rotated_primitive
    (hp : IsCoprime (s * l) (t * f)) (hp' : IsCoprime (s' * l') (t' * f'))
    (hU : IsCoprime (s * l) (s' * l')) (hV : IsCoprime (t * f) (t' * f')) :
    IsCoprime (t * s') (s * t') ∧ IsCoprime (l * f') (f * l') := by
  have hst := hp.of_mul_left_left.of_mul_right_left
  have hlf := hp.of_mul_left_right.of_mul_right_right
  have hst' := hp'.of_mul_left_left.of_mul_right_left
  have hlf' := hp'.of_mul_left_right.of_mul_right_right
  have hss := hU.of_mul_left_left.of_mul_right_left
  have htt := hV.of_mul_left_left.of_mul_right_left
  have hll := hU.of_mul_left_right.of_mul_right_right
  have hff := hV.of_mul_left_right.of_mul_right_right
  exact ⟨(hst.symm.mul_right htt).mul_left (hss.symm.mul_right hst'),
    (hlf.mul_right hll).mul_left (hff.symm.mul_right hlf'.symm)⟩

theorem rotated_exact (h₁ : s * x - t * z = q * j) (h₂ : l * z - f * y = q * k)
    (h₁' : s' * x - t' * z' = q * j') (h₂' : l' * z' - f' * y = q * k') :
    t * s' * z - s * t' * z' = q * (s * j' - s' * j) ∧
    l * f' * z - f * l' * z' = q * (f' * k - f * k') := by
  constructor
  · linear_combination s * h₁' - s' * h₁
  · linear_combination f' * h₂ - f * h₂'

theorem determinant_fiber {a b c d : ℤ} (hp : IsCoprime U V)
    (he : U * b - V * a = U * d - V * c) :
    ∃! m : ℤ, a - c = U * m ∧ b - d = V * m := by
  apply primitive_line hp
  linear_combination -he

private theorem narrow_strip {a c B : ℤ} (hB : 0 < B) (hU : B ≤ U)
    (he : a / B = c / B) (hd : U ∣ a - c) : a = c := by
  have ha := (Int.le_ediv_iff_mul_le hB).mp (le_refl (a / B))
  have hc := (Int.le_ediv_iff_mul_le hB).mp he.le
  have ha' := (Int.ediv_lt_iff_lt_mul hB).mp (show a / B < a / B + 1 by omega)
  have hc' := (Int.ediv_lt_iff_lt_mul hB).mp (show c / B < a / B + 1 by omega)
  rw [add_mul, one_mul] at ha' hc'
  have : a - c = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
  omega

theorem card_products {B d : ℤ} {N : ℕ} (hB : 0 < B) (hU : B ≤ U)
    (hp : IsCoprime U V) (hd : 0 < d) (S : Finset (ℤ × ℤ))
    (hbox : ∀ w ∈ S, B ≤ w.1 ∧ w.1 < 4 * B)
    (hdet : ∀ w ∈ S, d ∣ U * w.2 - V * w.1)
    (hsize : ∀ w ∈ S, |U * w.2 - V * w.1| ≤ (N : ℤ) * d) :
    S.card ≤ 3 * (2 * N + 1) := by
  let F : ℤ × ℤ → ℤ × ℤ := fun w => (w.1 / B, (U * w.2 - V * w.1) / d)
  let T := Finset.Ico (1 : ℤ) 4 ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hmaps : Set.MapsTo F (S : Set (ℤ × ℤ)) (T : Set (ℤ × ℤ)) := by
    intro w hw
    obtain ⟨hlo, hhi⟩ := hbox w hw
    obtain ⟨hneg, hpos⟩ := abs_le.mp (hsize w hw)
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
    · exact (Int.le_ediv_iff_mul_le hB).mpr (by simpa only [one_mul] using hlo)
    · exact (Int.ediv_lt_iff_lt_mul hB).mpr hhi
    · apply (Int.mul_le_mul_iff_of_pos_right hd).mp
      change -(N : ℤ) * d ≤ (U * w.2 - V * w.1) / d * d
      rw [neg_mul, Int.ediv_mul_cancel (hdet w hw)]
      exact hneg
    · apply (Int.mul_le_mul_iff_of_pos_right hd).mp
      change (U * w.2 - V * w.1) / d * d ≤ (N : ℤ) * d
      rw [Int.ediv_mul_cancel (hdet w hw)]
      exact hpos
  have hinj : Set.InjOn F (S : Set (ℤ × ℤ)) := by
    intro w hw v hv he
    have hdiv : w.1 / B = v.1 / B := congrArg Prod.fst he
    have heq : U * w.2 - V * w.1 = U * v.2 - V * v.1 := by
      have hh := congrArg (fun p : ℤ × ℤ => p.2 * d) he
      change (U * w.2 - V * w.1) / d * d = (U * v.2 - V * v.1) / d * d at hh
      rwa [Int.ediv_mul_cancel (hdet w hw), Int.ediv_mul_cancel (hdet v hv)] at hh
    obtain ⟨m, ⟨hm, _⟩, _⟩ := determinant_fiber hp heq
    have hfst := narrow_strip hB hU hdiv ⟨m, hm⟩
    rw [hfst] at heq
    apply Prod.ext hfst
    apply mul_left_cancel₀ (lt_of_lt_of_le hB hU).ne'
    linear_combination heq
  refine (Finset.card_le_card_of_injOn F hmaps hinj).trans ?_
  dsimp only [T]
  rw [Finset.card_product, Int.card_Ico, Int.card_Icc]
  apply Nat.mul_le_mul_left 3
  omega

end PathArithmetic
end
