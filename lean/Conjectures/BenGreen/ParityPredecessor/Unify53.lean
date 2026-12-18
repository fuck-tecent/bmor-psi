import Conjectures.BenGreen.ParityPredecessor.Vaughan53
import Conjectures.BenGreen.ParityPredecessor.TypeI53
import Conjectures.BenGreen.ParityPredecessor.TypeII53

open Filter Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius
noncomputable section
namespace BG53

/-- The Type I input for one fixed set of prime pools. -/
def Strip (H : ℕ) (R : ℕ → Prop) (g : ℕ → ℝ) : Prop :=
  ∀ q a b : ℕ, 1 ≤ q → (q:ℝ) ≤ (H:ℝ)^((3:ℝ)/50) → a ≤ b → q*b < H →
    |∑ m ∈ Ioc a b, if R m then g (q*m) else 0| ≤
      ((b-a:ℕ):ℝ) / Real.log (H:ℝ)^20 + (H:ℝ)^((85:ℝ)/100)

/-- The Type II input. The second coefficient may be restricted to any columns. -/
def Boxes (H : ℕ) (R : ℕ → Prop) (g : ℕ → ℝ) : Prop :=
  ∀ M N : ℕ, (H:ℝ)^((1:ℝ)/50) ≤ M → (H:ℝ)^((1:ℝ)/50) ≤ N → M*N ≤ H →
  ∀ b : ℕ → ℝ, (∀ n ∈ Ioc N (2*N), |b n| ≤ Real.log (H:ℝ)) →
    (∀ m ∈ Ioc M (2*M), ∀ n ∈ Ioc N (2*N), b n ≠ 0 → m*n < H) →
    |∑ m ∈ Ioc M (2*M), ∑ n ∈ Ioc N (2*N), alpha R m * b n * g (m*n)| ≤
      (H:ℝ)/(Real.log (H:ℝ))^20

theorem alpha_bound (R : ℕ → Prop) (m : ℕ) : |alpha R m| ≤ 1 := by
  unfold alpha
  split
  · exact_mod_cast abs_moebius_le_one (n := m)
  · simp

theorem unify53 (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, ∀ W : ℕ, 1 ≤ W → (W:ℝ)^2 ≤ (H:ℝ)^((3:ℝ)/50) →
    (H:ℝ)^((1:ℝ)/40) ≤ W → ∀ R : ℕ → Prop, (∀ a b, R (a*b) ↔ R a ∧ R b) →
    ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) → Strip H R g → Boxes H R g →
    |weighted H R g| ≤ ε*H := by
  have he' : 0 < ε/2 := half_pos he
  filter_upwards [typeI53 _ he', typeII53 _ he', eventually_ge_atTop 1] with H hi hii hH
  intro W hW hW' hW'' R hR g hg hs hb
  have hi' := hi W R g hW hW' hg (fun q a b hq hqw ha hx => hs q a b hq (by
    apply le_trans _ hW'
    rw [sq]
    exact_mod_cast hqw) ha hx)
  have hb' : ∀ n ∈ Ioc W H, |beta R W n| ≤ Real.log (H:ℝ) := by
    intro n hn
    obtain ⟨hsn, hle⟩ := mem_Ioc.mp hn
    exact (beta_le R W n (by omega)).trans
      (Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) (by exact_mod_cast hle))
  have hii' := hii W (alpha R) (beta R W) g hW'' (alpha_bound R) hb' hg hb
  rw [split53 H W hH hW R hR g]
  exact (abs_add_le _ _).trans ((add_le_add hi' hii').trans_eq (by ring))

end BG53
