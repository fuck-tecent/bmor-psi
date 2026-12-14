import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenInitial
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenUniversal
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenWeights
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenSquares

/-!
# Combining the estimates

The counts are on the original scale. After allowing for the two
mark totals, the switched triples and the exceptional squares, the
surplus over twice the normalizing function is at least 0.02745 times that function.
-/

namespace ChenMass
open Finset Filter
open scoped Classical

theorem count_lower
    (hbase : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
      (9356847524533 / 750000000000 : ℝ) - ε ≤ WangSieve.normalizedSieve N)
    (hfirst : ∀ᶠ N : ℕ in atTop, Even N →
      (∑ j ∈ range 100, Grid.charge N (Grid.first j)) ≤ (1253/1000:ℝ) * WangSieve.H N)
    (hsecond : ∀ᶠ N : ℕ in atTop, Even N →
      (∑ j ∈ range 700, Grid.charge N (Grid.second j)) ≤ (149028/10000:ℝ) * WangSieve.H N)
    (htriple : ∀ᶠ N : ℕ in atTop, Even N →
      ((switched N).card:ℝ) ≤ (6975/1000:ℝ) * WangSieve.H N) :
    ∀ᶠ N : ℕ in atTop, Even N → (2027/1000:ℝ) * WangSieve.H N ≤ ((ordinary N).card:ℝ) := by
  obtain ⟨n₀,hn₀⟩ := hbase (1/100000) (by norm_num)
  filter_upwards [eventually_ge_atTop n₀,eventually_ge_atTop 2,hfirst,hsecond,htriple,
    square_bound] with N hg hN hr hm ht hs hev
  have hpos := scale_pos hN
  have lower : (124757/10000:ℝ) * WangSieve.H N ≤ ((picked N (9/100)).card:ℝ) := by
    refine le_trans ?_ (initial_survivors hev)
    apply (le_div_iff₀ hpos).mp
    exact le_trans (by norm_num) (hn₀ N hg hev)
  have hraise := (raised hN).trans (add_le_add_right (hr hev) _)
  have hcost := (paid hN).trans (hm hev)
  linarith only [lower,hraise,hcost,ht hev,hs,combinatorial N,hpos]

theorem normalize (N : ℕ) : WangSieve.H N =
    (∏' l : Nat.Primes, if 2 < l.1 then 1 - 1/((l.1:ℝ) - 1)^2 else 1) *
      (∏ l ∈ N.primeFactors.filter (2 < ·), ((l:ℝ)-1)/((l:ℝ)-2)) * (N:ℝ) /
      (Real.log (N:ℝ))^2 := by
  rw [WangSieve.H,WangSieve.sing,universal_eq]
  rfl

theorem at_threshold
    (hcount : ∀ᶠ N : ℕ in atTop, Even N → (2027/1000:ℝ) * WangSieve.H N ≤ ((ordinary N).card:ℝ))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      ((1233/625:ℝ)-ε)*((∏' l : Nat.Primes, if 2 < l.1 then 1-1/((l.1:ℝ)-1)^2 else 1) *
        (∏ l ∈ N.primeFactors.filter (2 < ·), ((l:ℝ)-1)/((l:ℝ)-2)) * (N:ℝ) /
        (Real.log (N:ℝ))^2) ≤ ((ordinary N).card:ℝ) := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 hcount
  refine ⟨max 4 n,le_max_left _ _,fun N hN hev => ?_⟩
  rw [← normalize]
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith only [hε])
    (scale_pos (N:=N) (by omega)).le) (hn N (by omega) hev)

end ChenMass
