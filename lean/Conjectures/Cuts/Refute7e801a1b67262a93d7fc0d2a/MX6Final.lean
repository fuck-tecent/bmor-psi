import Conjectures.Cuts.Refute7e801a1b67262a93d7fc0d2a.MX6Asymptotic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Lattice.Fold

open scoped BigOperators ComplexConjugate

namespace TMX6

def move (f g : ℂ → ℂ) : Prop :=
  ∃ α : ℂ, ‖α‖ < 1 ∧ ∀ z : ℂ, (z-α)*g z = (1-(star α)*z)*f z

noncomputable def F (a : ℕ → ℝ) (N : ℕ) (z : ℂ) : ℂ :=
  ∑ i ∈ Finset.Icc 1 N, (a i : ℂ)*z^i

def poly (N : ℕ) (f : ℂ → ℂ) : Prop :=
  ∃ w : ℕ → ℂ, ∀ z : ℂ, f z = ∑ i ∈ Finset.Icc 1 N, w i*z^i

noncomputable def S (a : ℕ → ℝ) (N t : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 (min N t), a i * ∑ j ∈ Finset.Icc 1 (min N (t-i)), a j

noncomputable def P (a : ℕ → ℝ) (N : ℕ) : ℝ :=
  (Finset.range (2*N+1)).sup' (by simp) (fun t => |S a N t|)

noncomputable def C (a : ℕ → ℝ) (N k : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 (N-k), a i*a (i+k)

noncomputable def D (a : ℕ → ℝ) (N h x : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ioc (x-h) (min x N), a j

def Energy (a : ℕ → ℝ) (N : ℕ) (B : ℝ) : Prop :=
  ∀ h : ℕ, 1 ≤ h → h ≤ N →
  (∑ x ∈ Finset.Icc 1 (2*N), (D a N h x)^2) ≤ B*h*N*Real.log (2*(N:ℝ)/h)^2

def Good (a : ℕ → ℝ) (N : ℕ) (B : ℝ) : Prop :=
  Energy a N B ∧ (∀ i ∈ Finset.Icc 1 N, |a i| ≤ 1) ∧
    (∑ i ∈ Finset.Icc 1 N, a i) = 0

def FrozenClaim : Prop :=
  ∃ K B u v : ℝ, 0 < K ∧ 0 < B ∧ 0 < u ∧ 0 < v ∧
  ∀ X : ℕ, ∃ N : ℕ, 16 ≤ N ∧ X ≤ N ∧
  ∃ a d : ℕ → ℝ, Good a N B ∧ Good d N B ∧
  a 1 = 1 ∧ a N = 1 ∧ d 1 = 1 ∧ d N = 1 ∧
  (∀ k < N, C a N k = C d N k) ∧
  u*N*Real.log N^3 ≤ P a N ∧ P d N ≤ v*N*Real.log N^2 ∧
  ∃ (k : ℕ) (f : ℕ → ℂ → ℂ) (w : ℂ), (k:ℝ) ≤ K*Real.log (Real.log N) ∧
  ‖w‖ = 1 ∧ f 0 = F a N ∧ (∀ z, f k z = w * F d N z) ∧
  (∀ j ≤ k, poly N (f j)) ∧
  ∀ j < k, move (f j) (f (j+1)) ∨ move (f (j+1)) (f j)


def PeakDistortion : Prop :=
  ∀ (N : ℕ) (a d : ℕ → ℝ) (k : ℕ) (f : ℕ → ℂ → ℂ) (w : ℂ),
    (∑ i ∈ Finset.Icc 1 N, a i) = 0 →
    (∑ i ∈ Finset.Icc 1 N, d i) = 0 →
    ‖w‖ = 1 → f 0 = F a N → (∀ z, f k z = w * F d N z) →
    (∀ j ≤ k, poly N (f j)) →
    (∀ j < k, move (f j) (f (j+1)) ∨ move (f (j+1)) (f j)) →
    P a N ≤ (1 + 2 * (k : ℝ)) ^ 2 * P d N

theorem log_comparison_of_peak_bounds (N k : ℕ) (K u v A B : ℝ)
    (hN : 16 ≤ N) (hv : 0 ≤ v)
    (hk : (k : ℝ) ≤ K * Real.log (Real.log (N : ℝ)))
    (hlo : u * N * Real.log (N : ℝ)^3 ≤ A)
    (hhi : B ≤ v * N * Real.log (N : ℝ)^2)
    (hdist : A ≤ (1 + 2 * (k : ℝ))^2 * B) :
    u * Real.log (N : ℝ) ≤ v * (1 + 2 * K * Real.log (Real.log (N : ℝ)))^2 := by
  have hNr : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos hNr
  have hscale : 0 < (N : ℝ) * Real.log (N : ℝ)^2 := mul_pos (by linarith) (sq_pos_of_pos hlog)
  have hfac : (1 + 2 * (k : ℝ))^2 ≤
      (1 + 2 * K * Real.log (Real.log (N : ℝ)))^2 := by
    apply pow_le_pow_left₀ (by positivity)
    linarith
  have hbound : u * N * Real.log (N : ℝ)^3 ≤
      (1 + 2 * K * Real.log (Real.log (N : ℝ)))^2 *
        (v * N * Real.log (N : ℝ)^2) :=
    hlo.trans (hdist.trans ((mul_le_mul_of_nonneg_left hhi (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hfac (by positivity))))
  apply (mul_le_mul_iff_left₀ hscale).mp
  nlinarith only [hbound]

theorem not_unbounded_log_comparison (K u v : ℝ) (hu : 0 < u) :
    ¬ (∀ X : ℕ, ∃ N : ℕ, X ≤ N ∧
      u * Real.log (N : ℝ) ≤ v * (1 + 2 * K * Real.log (Real.log (N : ℝ)))^2) :=
  MX6Asymptotic.not_unbounded_log_comparison K u v hu

theorem refute_of_peak_distortion (hdist : PeakDistortion) : ¬ FrozenClaim := by
  rintro ⟨K, B, u, v, hK, hB, hu, hv, hall⟩
  apply not_unbounded_log_comparison K u v hu
  intro X
  obtain ⟨N, hN, hXN, a, d, ha, hd, ha1, haN, hd1, hdN, hC,
    hlo, hhi, k, f, w, hk, hw, hf0, hfk, hpoly, hmove⟩ := hall X
  refine ⟨N, hXN, ?_⟩
  exact log_comparison_of_peak_bounds N k K u v (P a N) (P d N) hN hv.le hk hlo hhi
    (hdist N a d k f w ha.2.2 hd.2.2 hw hf0 hfk hpoly hmove)

end TMX6
