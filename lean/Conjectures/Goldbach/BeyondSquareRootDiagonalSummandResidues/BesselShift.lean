import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.BesselMeans
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.ShiftMean

/- A residual row and its adjoint. Away from the diagonal, a short integral solution
of the translation equation places both long averages on almost the same box. -/
namespace GBDiag.Bessel
open Finset Function
open scoped BigOperators
noncomputable section

def dual (N M : ℕ) (k L : ℤ) (g : ℤ → ℝ) : ℤ → ℝ :=
  P N (-k) (res M (-L) g)

theorem finite_dual (N M : ℕ) (k L : ℤ) {f : ℤ → ℝ} (hf : HasFiniteSupport f) :
    HasFiniteSupport (dual N M k L f) :=
  finite_P _ _ (finite_res _ _ hf)

theorem pair_dual (N M : ℕ) (k L : ℤ) {f g : ℤ → ℝ}
    (hf : HasFiniteSupport f) (hg : HasFiniteSupport g) :
    pair f (dual N M k L g) = pair g (res M L (P N k f)) := by
  have hi := finite_P N k hf
  rw [dual, pair_adjoint N k hf (finite_res M (-L) hg), res, pair_sub _ hg
    (finite_P M (-L) hg), pair_adjoint M L hi hg, res, pair_sub _ hi (finite_P M L hi),
    pair_comm g (P N k f), pair_comm g (P M L _)]

theorem mass_dual (N M : ℕ) (k L : ℤ) {g : ℤ → ℝ} (hg : HasFiniteSupport g) :
    mass (dual N M k L g) ≤ 4 * mass g :=
  (mass_P _ _ (finite_res _ _ hg)).trans (mass_res _ _ hg)

theorem pair_expansion (N : ℕ) (a b u : ℤ) {f : ℤ → ℝ} (hf : HasFiniteSupport f)
    (g : ℤ → ℝ) :
    pair f (fun x => P N a (P N (-b) g) (x+u)) =
    𝔼 s ∈ seg N, 𝔼 t ∈ seg N, pair f (fun x => g (x+(a*s-b*t+u))) := by
  simp only [pair, P, mul_expect]
  rw [finsum_expect (seg N) (fun x s => 𝔼 t ∈ seg N, f x * g (x+u+a*s + -b*t))
    (fun s _ => by
      simp only [← mul_expect]
      exact hf.mul_left (fun x => 𝔼 t ∈ seg N, g (x+u+a*s + -b*t)))]
  apply expect_congr rfl
  intro s _
  rw [finsum_expect (seg N) (fun x t => f x * g (x+u+a*s + -b*t))
    (fun t _ => hf.mul_left (fun x => g (x+u+a*s + -b*t)))]
  apply expect_congr rfl
  intro t _
  apply finsum_congr
  intro x
  rw [show x+u+a*s + -b*t = x+(a*s-b*t+u) by ring]

theorem pair_offdiag {N M : ℕ} {a b L : ℤ} {f g : ℤ → ℝ} {β : ℝ}
    (hN : 0 < N) (hM : 0 < M) (hβ : 0 ≤ β)
    (hf : HasFiniteSupport f) (hg : HasFiniteSupport g)
    (hb : ∀ m ∈ seg M, ∃ x y : ℤ, a*x - b*y = L*m ∧ ((|x| + |y| : ℤ) : ℝ) ≤ β*N) :
    pair (dual N M a L f) (dual N M b L g) ≤ 4 * β * (mass f + mass g) := by
  have hd := finite_dual N M b L hg
  have hi := finite_P N a hd
  rw [pair_comm, pair_dual N M a L hd hf, res, pair_sub _ hi (finite_P M L hi),
    pair_P M L hf]
  have hdif (r : ℝ) (F : ℤ → ℝ) :
      r - (𝔼 m ∈ seg M, F m) = 𝔼 m ∈ seg M, (r - F m) := by
    rw [expect_sub_distrib, expect_const (seg_ne hM)]
  rw [hdif]
  apply expect_le (seg_ne hM)
  intro m hm
  let z : ℤ → ℝ := fun u => pair f (fun x => res M (-L) g (x+u))
  have hz (u : ℤ) : |z u| ≤ 2 * (mass f + mass g) := by
    refine (pair_abs hf (finite_shift (finite_res M (-L) hg) u)).trans ?_
    rw [mass_shift]
    linarith [mass_res M (-L) hg, mass_nn f]
  have he := shift_mean_bound hN hβ
    (by linarith [mass_nn f, mass_nn g] : 0 ≤ 2 * (mass f + mass g))
    (hb m hm) z hz
  have h0 := pair_expansion N a b 0 hf (res M (-L) g)
  simp only [add_zero] at h0
  unfold dual
  rw [h0, pair_expansion N a b (L*m) hf (res M (-L) g)]
  exact (le_abs_self _).trans (he.trans (by ring_nf; exact le_rfl))

end
end GBDiag.Bessel
