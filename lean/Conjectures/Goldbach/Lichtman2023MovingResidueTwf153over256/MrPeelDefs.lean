import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrCellDefs

/-! A dyadic block after moving both smooth parts to the first modulus. -/
noncomputable section
open Goldbach.Dyadic2k.HighModulus Finset Filter WangS1
open Wang2.Pack (Weight save)
open JointTenth.Variance (Budget)
open scoped Classical
namespace MR
namespace Peel

def bs (Q : ℕ) (x : Shell) := (Ico Q (2*Q)).filter fun b => x.L.Coprime b

def ds (H b : ℕ) := b.divisors.filter fun d : ℕ =>
  (d : ℝ) ≤ r3Y H ∧ smoothMask (r3Primes H : Set ℕ) d = 1

def aw (A H : ℕ) (x : Shell) (s : ℕ) (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  if PrimeSupport H n ∧ x.L.Coprime n ∧ n ∈ Ico A (2*A) then g (s*n) else 0

def ak (K H : ℕ) (x : Shell) (t : ℕ) (j : ℕ → ℝ) (n : ℕ) : ℝ :=
  if PrimeSupport H n ∧ x.L.Coprime n ∧ n ∈ Ico K (2*K) ∧ Squarefree n then j (t*n) else 0

def block (H Q R A K : ℕ) (x : Shell) (f g j P : ℕ → ℝ) : ℝ :=
  ∑ b ∈ bs Q x, ∑ d ∈ ds H b, ∑ s ∈ d.divisors,
    f (b/d) * ∑ r ∈ r4Rs H R,
      divisorConvolution (aw A H x s g) (ak K H x (d/s) j) r *
        (if threshold H < b*r then P (b*r) else 0)

end Peel

def PeelBound (ε : ℝ) : Prop :=
  ∀ p : ℕ, ∃ u : ℕ, ∀ᶠ k : ℕ in atTop, let H := (2^k : ℕ)
    ∀ x : Shell, Site ε H x → ∀ (M N : ℕ) (B α : Weight),
      Rect H M N x B α → Budget 1 u H N α →
      ∀ Q R A K : ℕ, Params ε H M N Q R A K →
      ∀ f g j : ℕ → ℝ, (∀ n, |f n| ≤ 1) → (∀ n, |g n| ≤ 1) → (∀ n, |j n| ≤ 1) →
      |Peel.block H Q R A K x f g j (fun q => centered H x.J q (α * B))| ≤ save H p

end MR
end
