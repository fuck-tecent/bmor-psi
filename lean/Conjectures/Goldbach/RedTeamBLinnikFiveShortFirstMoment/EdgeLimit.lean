import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.EdgeLimitBounds
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.Finish
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.EdgePhysical

/-! Passing from the finite estimate for one cyclic interval to an estimate
for the ordered sum on all sufficiently large even integers. -/

noncomputable section
open Filter
namespace Five.Line

theorem edge_limit_of {Q d : ℕ} [NeZero Q] [NeZero d]
    (h : Fitted Q d)
    (hphys : ∀ (n T m L : ℕ) [NeZero T] [NeZero m],
      Ready Q T d m → Even n → 2*Q*T ≤ n → d*m ≤ L → 5*2^L < n →
      2 * ((n - 2*Q*T : ℕ) + 5*2^L + 1 : ℝ) * (Real.log n)^2 ≤
        0.0005 * (T:ℝ) →
      0.0005 * (T:ℝ) * (m:ℝ)^5 ≤ Five.total n L) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, Even n →
      c * (n:ℝ) * ((Nat.log 2 n / 20 : ℕ):ℝ)^5 ≤ total n (Nat.log 2 n / 20) := by
  have hQ := NeZero.pos Q
  have hd := NeZero.pos d
  let c : ℝ := 0.0005 / (4 * Q * (2 * (d:ℝ))^5)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c, hc, ?_⟩
  obtain ⟨K, hK⟩ := eventually_atTop.mp h
  filter_upwards [edge_rounding Q d K] with n hr he
  let L := Nat.log 2 n / 20
  let T := n / (2*Q)
  let m := L / d
  obtain ⟨hk, ht, hm, ha, hlog, hn, hl, hs, hcost, ht', hm'⟩ := hr
  have : NeZero T := ⟨ht.ne'⟩
  have : NeZero m := ⟨hm.ne'⟩
  have hready : Ready Q T d m := hK T hk m ha hlog
  have hn' : (n:ℝ) ≤ 4 * Q * (T:ℝ) := by exact_mod_cast ht'
  have hl' : (L:ℝ) ≤ 2 * d * (m:ℝ) := by exact_mod_cast hm'
  calc
    _ ≤ c * (4 * Q * (T:ℝ)) * (2 * d * (m:ℝ))^5 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hn' hc.le)
        (pow_le_pow_left₀ (by positivity) hl' 5) (by positivity) (by positivity)
    _ = 0.0005 * (T:ℝ) * (m:ℝ)^5 := by
      unfold c
      field_simp
    _ ≤ total n L := hphys n T m L hready he hn hl hs hcost

/-- Uniform lower bound for the ordered count obtained by rounding down to complete periods. -/
theorem edge_limit {Q d : ℕ} [NeZero Q] [NeZero d]
    (ho : Odd Q) (hp : 2^d ≡ 1 [MOD Q]) (h : Fitted Q d) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, Even n →
      c * (n:ℝ) * ((Nat.log 2 n / 20 : ℕ):ℝ)^5 ≤ total n (Nat.log 2 n / 20) := by
  apply edge_limit_of h
  intro n T m L _ _
  exact edge_physical n Q T d m L ho hp

/-- Round to complete periods, then discard the repeated exponents. -/
theorem target_of_fitted {Q d : ℕ} [NeZero Q] [NeZero d]
    (ho : Odd Q) (hp : 2^d ≡ 1 [MOD Q]) (h : Fitted Q d) :
    Five.Target :=
  Five.finish (edge_limit ho hp h)

end Five.Line
