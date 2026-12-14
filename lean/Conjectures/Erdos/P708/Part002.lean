import Conjectures.Erdos.P708.Part001

-- John Tripodo, Apache-2.0. Modified for P708; see P708.lean.

-- SlimClockChain.lean
section
namespace Erdos708.ProductClock.Compact
noncomputable section
structure SignedBound (g f h L : ℝ → ℝ) (z : ℝ) (E : ℝ → ℝ → ℝ) : Prop where
  lower : ∀ r T : ℝ, 0 < T → E r T ≤ charge g h (L T) z
  upper : ∀ r T : ℝ, 0 < T → 19/20 ≤ time (L T) z → -E r T ≤ charge f h (L T) z
namespace SignedBound
variable {g f h L : ℝ → ℝ} {a b x p κ : ℝ} {E F : ℝ → ℝ → ℝ}
theorem extend (B : SignedBound g f h L b E) (r : PrimeStep a b x p)
    (D : Profiles g f h 2) (A : Profiles f g h (19/20))
    (init : ∀ t : ℝ, t < 2 → g t = κ)
    (cap : ∀ r T : ℝ, 0 < T → F r T ≤ a*κ)
    (next : ∀ r T : ℝ, 0 < T → F r T = E r T + (-E (r/p) (T/p))/p)
    (log_step : ∀ T : ℝ, 0 < T → L (T/p) = L T - x) :
    SignedBound g f h L a F := by
  obtain ⟨ha,hab,_,_,_⟩ := r.bounds
  have hp : 0 < p := by linarith [r.large]
  constructor
  · intro y T hT
    rcases lt_or_ge (time (L T) a) 2 with h0 | h0
    · unfold charge
      rw [init _ h0]
      exact (cap y T hT).trans (le_add_of_nonneg_right
        (mul_nonneg (by positivity) (D.h_nonneg _)))
    have hT' := div_pos hT hp
    have hu : 19/20 ≤ time (L (T/p)) b := by
      rw [log_step _ hT]
      have ht : 0 < time (L T) a := by linarith only [h0]
      obtain ⟨h1,_,h2,_⟩ := r.child_time ht
        (show a ∈ Set.Icc a b from ⟨le_rfl,hab⟩)
      linarith only [h0,h1,h2]
    have child := B.upper (y/p) (T/p) hT' hu
    rw [log_step _ hT] at child
    rw [next y T hT]
    exact D.signed r h0 (B.lower _ _ hT) child
  · intro y T hT h0
    have child := B.lower (y/p) (T/p) (div_pos hT hp)
    rw [log_step _ hT] at child
    rw [next y T hT,show -(E y T + -E (y/p) (T/p)/p) =
         -E y T + E (y/p) (T/p)/p by ring]
    exact A.signed r h0 (B.upper _ _ hT ((h0.trans
      (time_up ha (by linarith only [h0]) hab)))) child
theorem chain {n₀ : ℕ} {z : ℕ → ℝ} {err : ℕ → ℝ → ℝ → ℝ}
    (D : Profiles g f h 2) (A : Profiles f g h (19/20))
    (init : ∀ t : ℝ, t < 2 → g t = κ)
    (base : SignedBound g f h L (z n₀) (err n₀))
    (cap : ∀ n ≥ n₀, ∀ r T : ℝ, 0 < T → err (n+1) r T ≤ z (n+1)*κ)
    (rel : ∀ n ≥ n₀,
      (z (n+1) = z n ∧ err (n+1) = err n) ∨
      ∃ x p : ℝ, PrimeStep (z (n+1)) (z n) x p ∧
        (∀ r T : ℝ, 0 < T → err (n+1) r T =
          err n r T + (-err n (r/p) (T/p))/p) ∧
        (∀ T : ℝ, 0 < T → L (T/p) = L T - x))
    {N : ℕ} (hn : n₀ ≤ N) : SignedBound g f h L (z N) (err N) := by
  induction N, hn using Nat.le_induction with
  | base => exact base
  | succ n h ih =>
    rcases rel n h with ⟨hz,he⟩ | ⟨x,p,hp,he,hl⟩
    · rw [hz,he]
      exact ih
    · exact ih.extend hp D A init (cap n h) he hl
end SignedBound
end
end Erdos708.ProductClock.Compact
end

-- SlimClockSieve.lean
section
namespace Erdos708.ProductClock.Compact
noncomputable section
structure Estimates (κ : ℝ) (log : ℝ → ℝ) : Prop where
  pos : 0 < κ
  large : ∀ p : ℕ, 600 < p → p.Prime → 639/100 < log p
  upper : ∀ p : ℕ, 600 < p → p.Prime →
    (density (p-1)/κ)*log p ≤ 1 + 1/(2*(log p)^2)
  lower : ∀ p : ℕ, 600 < p → p.Prime →
    1 - 1/(2*(log p)^2) ≤ (density p/κ)*log p
variable {κ : ℝ} {g f h L log : ℝ → ℝ}
theorem Estimates.step (E : Estimates κ log) {n : ℕ} (hn : 600 ≤ n)
    (hp : (n+1).Prime) :
    PrimeStep (density (n+1)/κ) (density n/κ) (log (n+1:ℕ)) (n+1:ℕ) := by
  have hl : 600 < n+1 := by omega
  refine ⟨by exact_mod_cast hl,E.large _ hl hp,div_pos (density_pos n) E.pos,?_,
    E.upper _ hl hp,E.lower _ hl hp⟩
  rw [density,ite_eq_left hp]
  ring
theorem sieve_chain (E : Estimates κ log)
    (D : Profiles g f h 2) (A : Profiles f g h (19/20))
    (init : ∀ t : ℝ, t < 2 → g t = κ)
    (base : SignedBound g f h L (density 600 / κ) (error (density 600) 600))
    (log_step : ∀ p : ℕ, 600 < p → p.Prime → ∀ T : ℝ, 0 < T →
      L (T/p) = L T - log p)
    {N : ℕ} (hn : 600 ≤ N) :
    SignedBound g f h L (density N / κ) (error (density N) N) := by
  refine SignedBound.chain (z := fun n ↦ density n / κ) (err := fun n ↦ error (density n) n)
    D A init base ?_ ?_ hn
  · intro n _ r T hT
    rw [div_mul_cancel₀ _ E.pos.ne']
    exact error_le _ _ _ _ hT
  intro n hn
  by_cases hp : (n+1).Prime
  · right
    refine ⟨_,_,E.step hn hp,?_, log_step _ (by omega) hp⟩
    intro r T hT
    rw [density,ite_eq_left hp]
    exact error_step hp _ _ _ hT
  left
  rw [density,ite_eq_right hp]
  refine ⟨rfl,?_⟩
  funext r T
  exact error_not_prime hp _ _ _
end
end Erdos708.ProductClock.Compact
end
