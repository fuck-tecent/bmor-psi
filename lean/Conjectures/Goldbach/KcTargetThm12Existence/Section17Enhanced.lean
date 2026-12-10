import Mathlib

namespace KCSevenEnhanced

noncomputable section

structure Parameters where
  C : ℝ
  E : ℝ
  theta : ℝ
  iota : ℝ
  zeta : ℝ
  rho : ℝ

def parameters (ε : ℝ) : Parameters :=
  let g := 1 - 9 * ε
  let C := min (1 / 100 : ℝ) (g / 32)
  ⟨C, 5 + ε + g / 8, ε / 2 + g / 112, 1 - ε - g / 28, 1 - C, 1 - ε / 2 - g / 56⟩

def Parameters.F (p : Parameters) : ℝ :=
  p.E + 4 * p.C - p.zeta - p.zeta

def Parameters.t (p : Parameters) : ℝ :=
  p.F + min 1 (min ((7 * p.iota / 2 - p.F) / 2) ((7 * p.iota - p.rho - p.F) / 2))

def Parameters.A0 (p : Parameters) : ℝ :=
  p.t + 1

def Parameters.A1 (p : Parameters) : ℝ :=
  p.E + 17 * p.A0 + 4 * p.C + 5

def Parameters.c0 (p : Parameters) : ℝ :=
  14 + 3 * p.A0 + 1

def Parameters.B0 (p : Parameters) : ℝ :=
  max (50 * (14 * p.iota + p.E + 4 * p.C + 3 * p.A0 + 3))
    (max (p.A1 + 2) (max (10 * (p.c0 + p.t + 2)) 2800))

theorem parameters_admissible (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1 / 9) :
    let p := parameters ε
    0 < p.C ∧ 0 < p.E ∧
    0 < p.theta ∧ p.theta < 1 / 2 ∧ p.theta < p.zeta ∧ p.zeta < 1 ∧
    0 < p.iota ∧ p.theta + p.iota < p.rho ∧ p.rho < 1 - p.theta ∧
    3 < p.F ∧ p.F < p.t ∧ p.t ≤ p.F + 1 ∧
    2 * p.t < 7 * p.iota ∧ p.t + p.rho < 7 * p.iota := by
  let g : ℝ := 1 - 9 * ε
  let C : ℝ := min (1 / 100) (g / 32)
  let theta : ℝ := ε / 2 + g / 112
  let iota : ℝ := 1 - ε - g / 28
  let zeta : ℝ := 1 - C
  let rho : ℝ := 1 - ε / 2 - g / 56
  let F : ℝ := 5 + ε + g / 8 + 4 * C - zeta - zeta
  let s : ℝ := (7 * iota / 2 - F) / 2
  let u : ℝ := (7 * iota - rho - F) / 2
  let d : ℝ := min 1 (min s u)
  change 0 < C ∧ 0 < 5 + ε + g / 8 ∧ 0 < theta ∧ theta < 1 / 2 ∧ theta < zeta ∧
    zeta < 1 ∧ 0 < iota ∧ theta + iota < rho ∧ rho < 1 - theta ∧
    3 < F ∧ F < F + d ∧ F + d ≤ F + 1 ∧ 2 * (F + d) < 7 * iota ∧
    F + d + rho < 7 * iota
  have hg : 0 < g := by dsimp [g]; linarith
  have hg' : g < 1 := by dsimp [g]; linarith
  have hC : 0 < C := lt_min (by norm_num) (by positivity)
  have hC₁ : C ≤ 1 / 100 := min_le_left _ _
  have hC₂ : C ≤ g / 32 := min_le_right _ _
  have hF : 3 < F := by dsimp [F, zeta]; linarith
  have hiotaF : 2 * F < 7 * iota := by
    dsimp [F, zeta, iota]
    dsimp [g] at hg hC₂ ⊢
    linarith
  have hrho : rho < 1 := by dsimp [rho]; linarith
  have hiotaF' : F + rho < 7 * iota := by linarith
  have hs : 0 < s := by dsimp [s]; linarith
  have hu : 0 < u := by dsimp [u]; linarith
  have hd : 0 < d := lt_min (by norm_num) (lt_min hs hu)
  have hdone : d ≤ 1 := min_le_left _ _
  have hds : d ≤ s := (min_le_right _ _).trans (min_le_left _ _)
  have hdu : d ≤ u := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨hC, by linarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hF,
    by linarith, by linarith, ?_, ?_⟩
  · dsimp [theta]
    linarith
  · dsimp [theta]
    linarith
  · dsimp [theta, zeta]
    linarith
  · dsimp [zeta]
    linarith
  · dsimp [iota]
    linarith
  · dsimp [theta, iota, rho]
    linarith
  · dsimp [theta, rho]
    linarith
  · dsimp [s] at hs hds
    linarith
  · dsimp [u] at hu hdu
    linarith

theorem parameter_box_exponent (ε σ : ℝ) :
    (parameters ε).E / 2 + σ / 2 - ε / 2 - (1 - 9 * ε) / 32 =
      5 / 2 + σ / 2 + (1 - 9 * ε) / 32 := by
  unfold parameters
  dsimp
  ring


end

end KCSevenEnhanced
