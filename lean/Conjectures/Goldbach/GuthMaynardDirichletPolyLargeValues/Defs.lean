import Mathlib
import Main
import Conjectures.Goldbach.GuthMaynardDirichletPolyLargeValues.ToolkitZeta
import Conjectures.Goldbach.GuthMaynardDirichletPolyLargeValues.ToolkitLargeValues

/-!
Core definitions and elementary helpers for the Guth-Maynard Dirichlet polynomial
large-values and zero-density pillar (`L-goldbach-guth-maynard-dirichlet-poly-large-values`).
-/

namespace GMProof

noncomputable section

open Complex MeasureTheory Finset Filter Topology
open scoped BigOperators FourierTransform

/-- Dirichlet polynomial `∑_{N < n ≤ 2N} a_n n^{-i τ}` as in the frozen statement. -/
def dirPoly (N : ℕ) (a : ℕ → ℂ) (τ : ℝ) : ℂ :=
  Finset.sum (Finset.Icc (N + 1) (2 * N))
    (fun n => a n * ((n : ℝ) : ℂ) ^ (-(τ : ℂ) * Complex.I))

/-- Coefficient `ℓ²` energy `G = ∑_{N < n ≤ 2N} ‖a_n‖²`. -/
def dirEnergy (N : ℕ) (a : ℕ → ℂ) : ℝ :=
  Finset.sum (Finset.Icc (N + 1) (2 * N)) (fun n => ‖a n‖ ^ 2)

/-- Conjugated Dirichlet polynomial `∑_{N < n ≤ 2N} b_n n^{i τ}` matching arXiv:2405.20552. -/
def posDirPoly (N : ℕ) (b : ℕ → ℂ) (τ : ℝ) : ℂ :=
  Finset.sum (Finset.Icc (N + 1) (2 * N))
    (fun n => b n * ((n : ℝ) : ℂ) ^ ((τ : ℂ) * Complex.I))

/-- Point set `t : Fin R → ℝ` lies in `[0, T]`. -/
def InIcc (T : ℝ) {R : ℕ} (t : Fin R → ℝ) : Prop :=
  ∀ i : Fin R, t i ∈ Set.Icc 0 T

/-- Point set `t : Fin R → ℝ` is `δ`-separated. -/
def IsSep (δ : ℝ) {R : ℕ} (t : Fin R → ℝ) : Prop :=
  ∀ i j : Fin R, i ≠ j → δ ≤ |t i - t j|

/-- Canonical `C^∞` bump `gmBump : ℝ → ℝ` equal to `1` on `[1, 2]` and supported on `(1/2, 5/2)`. -/
def gmBumpObj : ContDiffBump (3 / 2 : ℝ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

def gmBump (u : ℝ) : ℝ := gmBumpObj u

lemma gmBump_nonneg (u : ℝ) : 0 ≤ gmBump u := gmBumpObj.nonneg

lemma gmBump_le_one (u : ℝ) : gmBump u ≤ 1 := gmBumpObj.le_one

lemma gmBump_contDiff : ContDiff ℝ (⊤ : ℕ∞) gmBump := gmBumpObj.contDiff

lemma gmBump_hasCompactSupport : HasCompactSupport gmBump := gmBumpObj.hasCompactSupport

lemma gmBump_one_of_mem_Icc {u : ℝ} (hu : u ∈ Set.Icc (1 : ℝ) 2) : gmBump u = 1 := by
  apply gmBumpObj.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq]
  change |u - (3 / 2 : ℝ)| ≤ (1 / 2 : ℝ)
  exact abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩

lemma gmBump_eq_zero_of_not_mem_Ioo {u : ℝ} (hu : u ∉ Set.Ioo (1 / 2 : ℝ) (5 / 2)) :
    gmBump u = 0 := by
  by_contra hne
  have hmem : u ∈ Function.support (gmBumpObj : ℝ → ℝ) := hne
  rw [gmBumpObj.support_eq, Metric.mem_ball, Real.dist_eq] at hmem
  change |u - (3 / 2 : ℝ)| < (1 : ℝ) at hmem
  have habs := abs_lt.mp hmem
  exact hu ⟨by linarith [habs.1], by linarith [habs.2]⟩

/-- Smooth oscillatory kernel `h_t(u) = w(u)^2 u^{i t}` supported on `(1/2, 5/2)`. -/
def gmH (t : ℝ) (u : ℝ) : ℂ :=
  if 0 < u then ((gmBump u ^ 2 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I * (Real.log u : ℂ))
  else 0

/-- 1D Fourier integral `𝓕 f ξ = ∫ u, exp(-2π i u ξ) f(u) du`. -/
def gmFourier (f : ℝ → ℂ) (ξ : ℝ) : ℂ := 𝓕 f ξ

/-- Fourier transform `ĥ_t(ξ)` of `gmH t`. -/
def gmHhat (t : ℝ) (ξ : ℝ) : ℂ := gmFourier (gmH t) ξ

/-- Smoothly weighted Dirichlet sum `W(τ) = ∑_{1 ≤ n ≤ 3N} w(n/N)^2 n^{i τ}`. -/
def gmSmoothW (N : ℕ) (τ : ℝ) : ℂ :=
  Finset.sum (Finset.Icc 1 (3 * N))
    (fun n => ((gmBump ((n : ℝ) / (N : ℝ)) ^ 2 : ℝ) : ℂ) *
      Complex.exp ((τ : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)))

/-- Exponential sum `R(v) = ∑_{i} |v|^{i t_i}` over frequencies `t : Fin R → ℝ`. -/
def gmR {R : ℕ} (t : Fin R → ℝ) (v : ℝ) : ℂ :=
  Finset.sum Finset.univ (fun i : Fin R =>
    Complex.exp ((t i : ℂ) * Complex.I * (Real.log |v| : ℂ)))

/-- Approximate additive energy `E(W) = #{(i,j,k,l) : |t_i + t_j - t_k - t_l| ≤ 1}`. -/
def gmEnergy {R : ℕ} (t : Fin R → ℝ) : ℝ :=
  (((Finset.univ : Finset (Fin R × Fin R × Fin R × Fin R)).filter
    (fun q => |t q.1 + t q.2.1 - t q.2.2.1 - t q.2.2.2| ≤ 1)).card : ℝ)

/-- Cubic Poisson term `I_m` for `m = (m₁, m₂, m₃) ∈ ℤ³`. -/
def gmIm (N : ℕ) {R : ℕ} (t : Fin R → ℝ) (m₁ m₂ m₃ : ℤ) : ℂ :=
  ((N : ℂ) ^ 3) *
    Finset.sum Finset.univ (fun i : Fin R =>
      Finset.sum Finset.univ (fun j : Fin R =>
        Finset.sum Finset.univ (fun k : Fin R =>
          gmHhat (t i - t j) ((m₁ : ℝ) * (N : ℝ)) *
          gmHhat (t j - t k) ((m₂ : ℝ) * (N : ℝ)) *
          gmHhat (t k - t i) ((m₃ : ℝ) * (N : ℝ)))))

/-- Finite truncated `S₃` sum over `0 < |m_i| ≤ M_max`. -/
def gmS3Trunc (N M_max : ℕ) {R : ℕ} (t : Fin R → ℝ) : ℂ :=
  Finset.sum (Finset.Icc (-(M_max : ℤ)) (M_max : ℤ)) (fun m₁ =>
    Finset.sum (Finset.Icc (-(M_max : ℤ)) (M_max : ℤ)) (fun m₂ =>
      Finset.sum (Finset.Icc (-(M_max : ℤ)) (M_max : ℤ)) (fun m₃ =>
        if m₁ ≠ 0 ∧ m₂ ≠ 0 ∧ m₃ ≠ 0 then gmIm N t m₁ m₂ m₃ else 0)))

/-- Dyadic affine-transformation `L²` functional `J(f)` from Guth-Maynard Sec. 9. -/
def gmAffineSum (M₁ M₂ M₃ : ℕ) (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  Finset.sum ((Finset.Icc (-(2 * M₁ : ℤ)) (2 * M₁ : ℤ)).filter
      (fun m₁ => (M₁ : ℤ) ≤ |m₁| ∧ |m₁| ≤ (2 * M₁ : ℤ))) (fun m₁ =>
    Finset.sum (Finset.Icc M₂ (2 * M₂)) (fun m₂ =>
      Finset.sum (Finset.Icc (-(20 * M₃ : ℤ)) (20 * M₃ : ℤ)) (fun m₃ =>
        f (((m₁ : ℝ) * u + (m₃ : ℝ)) / (m₂ : ℝ)))))

def gmAffineEnergy (M₁ M₂ M₃ : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∫ u : ℝ, (gmAffineSum M₁ M₂ M₃ f u) ^ 2

/-- Fourier-regularity class `GoodAffineFn T K f` normalized by `∫ f` (invariant under `f ↦ f * ψ_T`). -/
def GoodAffineFn (T : ℝ) (K : ℕ → ℝ → ℝ) (f : ℝ → ℝ) : Prop :=
  Continuous f ∧
  (∀ u : ℝ, 0 ≤ f u) ∧
  (∀ u : ℝ, u ∉ Set.Icc (1 / 20 : ℝ) 20 → f u = 0) ∧
  (∀ (j : ℕ) (ε : ℝ), 0 < ε → ∀ ξ : ℝ, ξ ≠ 0 →
    ‖gmFourier (fun u => (f u : ℂ)) ξ‖ ≤
      K j ε * T ^ ε * (T / |ξ|) ^ j * (T ^ 2 * ∫ u : ℝ, f u))

lemma dirEnergy_nonneg (N : ℕ) (a : ℕ → ℂ) : 0 ≤ dirEnergy N a :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma dirEnergy_le_of_norm_le_one (N : ℕ) (a : ℕ → ℂ)
    (ha : ∀ n ∈ Finset.Icc (N + 1) (2 * N), ‖a n‖ ≤ 1) :
    dirEnergy N a ≤ (N : ℝ) := by
  have h1 : dirEnergy N a ≤ ∑ _n ∈ Finset.Icc (N + 1) (2 * N), (1 : ℝ) := by
    apply Finset.sum_le_sum
    intro n hn
    have hle := ha n hn
    nlinarith [norm_nonneg (a n)]
  have hcard : (Finset.Icc (N + 1) (2 * N)).card = N := by
    rw [Nat.card_Icc]
    omega
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard] at h1
  exact h1

lemma norm_dirPoly_le_of_norm_le_one (N : ℕ) (a : ℕ → ℂ) (τ : ℝ)
    (ha : ∀ n ∈ Finset.Icc (N + 1) (2 * N), ‖a n‖ ≤ 1) :
    ‖dirPoly N a τ‖ ≤ (N : ℝ) := by
  have htri := norm_sum_le (Finset.Icc (N + 1) (2 * N))
    (fun n => a n * ((n : ℝ) : ℂ) ^ (-(τ : ℂ) * Complex.I))
  have hterm : ∀ n ∈ Finset.Icc (N + 1) (2 * N),
      ‖a n * ((n : ℝ) : ℂ) ^ (-(τ : ℂ) * Complex.I)‖ ≤ 1 := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have hm := (Finset.mem_Icc.mp hn).1
      exact_mod_cast (by omega : 0 < n)
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
    have hre : (-(τ : ℂ) * Complex.I).re = 0 := by simp
    rw [hre, Real.rpow_zero, mul_one]
    exact ha n hn
  have hle : ‖dirPoly N a τ‖ ≤ ∑ _n ∈ Finset.Icc (N + 1) (2 * N), (1 : ℝ) :=
    htri.trans (Finset.sum_le_sum hterm)
  have hcard : (Finset.Icc (N + 1) (2 * N)).card = N := by
    rw [Nat.card_Icc]; omega
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard] at hle
  exact hle

lemma norm_posDirPoly_star_eq (N : ℕ) (a : ℕ → ℂ) (τ : ℝ) :
    ‖posDirPoly N (fun n => star (a n)) τ‖ = ‖dirPoly N a τ‖ := by
  have hconj : posDirPoly N (fun n => star (a n)) τ = star (dirPoly N a τ) := by
    unfold posDirPoly dirPoly
    rw [star_sum]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have hm := (Finset.mem_Icc.mp hn).1
      exact_mod_cast (by omega : 0 < n)
    have hn_ne : ((n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
    rw [star_mul', Complex.cpow_def_of_ne_zero hn_ne, Complex.cpow_def_of_ne_zero hn_ne]
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 2
    rw [map_mul, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I,
      ← Complex.ofReal_log hn_pos.le, Complex.conj_ofReal]
    ring
  rw [hconj, norm_star]

lemma card_le_of_isSep_inIcc {R : ℕ} {T δ : ℝ} {t : Fin R → ℝ}
    (hT : 0 ≤ T) (hδ : 0 < δ) (hI : InIcc T t) (hS : IsSep δ t) :
    (R : ℝ) ≤ T / δ + 1 := by
  let f : Fin R → ℕ := fun i => Nat.floor (t i / δ)
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hsep := hS i j hne
    have hi0 : 0 ≤ t i / δ := div_nonneg (hI i).1 hδ.le
    have hj0 : 0 ≤ t j / δ := div_nonneg (hI j).1 hδ.le
    have hfi1 : (f i : ℝ) ≤ t i / δ := Nat.floor_le hi0
    have hfi2 : t i / δ < (f i : ℝ) + 1 := Nat.lt_floor_add_one (t i / δ)
    have hfj1 : (f j : ℝ) ≤ t j / δ := Nat.floor_le hj0
    have hfj2 : t j / δ < (f j : ℝ) + 1 := Nat.lt_floor_add_one (t j / δ)
    have hfeq : (f i : ℝ) = (f j : ℝ) := by exact_mod_cast hij
    have hdiff : |t i / δ - t j / δ| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hdiv : |t i - t j| / δ < 1 := by
      rwa [← sub_div, abs_div, abs_of_pos hδ] at hdiff
    have : |t i - t j| < δ := (div_lt_one hδ).mp hdiv
    linarith
  let M : ℕ := Nat.floor (T / δ) + 1
  have hmaps : ∀ i : Fin R, f i ∈ Finset.range M := by
    intro i
    rw [Finset.mem_range]
    have hle : t i / δ ≤ T / δ := div_le_div_of_nonneg_right (hI i).2 hδ.le
    have hfl : f i ≤ Nat.floor (T / δ) := Nat.floor_mono hle
    omega
  have hcard : R ≤ M := by
    have h1 : (Finset.univ.image f).card ≤ (Finset.range M).card :=
      Finset.card_le_card (fun x hx => by
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        exact hmaps i)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
      Finset.card_range] at h1
    exact h1
  have hM : (M : ℝ) ≤ T / δ + 1 := by
    have hfl : (Nat.floor (T / δ) : ℝ) ≤ T / δ := Nat.floor_le (div_nonneg hT hδ.le)
    simp only [M, Nat.cast_add, Nat.cast_one]
    linarith
  exact le_trans (by exact_mod_cast hcard) hM

lemma gmEnergy_nonneg {R : ℕ} (t : Fin R → ℝ) : 0 ≤ gmEnergy t := by
  unfold gmEnergy
  positivity

end
end GMProof
