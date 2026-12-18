import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.MarkGrid
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenInitial
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenDistributionTotals
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise
import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.Bridge

noncomputable section
open Finset Filter ChenMass
open scoped Classical
namespace Wedge717

def live (N p : ℕ) : Prop := p ∈ WangSieve.primeInputs N ∧ WangSieve.hasSurvived N (N-p)
instance (N p : ℕ) : Decidable (live N p) :=
  @instDecidableAnd _ _ (Finset.decidableMem p (WangSieve.primeInputs N))
    (Classical.propDecidable (WangSieve.hasSurvived N (N-p)))
def inputs (N : ℕ) := (range N).filter (live N)
def weigh (N : ℕ) (w : ℕ → ℕ → ℝ) :=
  (∑ p ∈ range N, if live N p then w N (N-p) else 0) / WangSieve.H N

def A (N m : ℕ) := interval N m (9/100) (31/200)
def B (N m : ℕ) := interval N m (31/200) (25/128)
def C (N m : ℕ) := interval N m (25/128) (29/125)
def D (N m : ℕ) := interval N m (29/125) (1/3)
def U (N m : ℕ) := interval N m (9/100) (25/128)

theorem mem_picked {N p : ℕ} (he : Even N) (h : p ∈ inputs N) :
    p ∈ picked N (9/100) := by
  obtain ⟨hp, hpi, hs⟩ := mem_filter.mp h
  obtain ⟨_,hpr,hnd⟩ := mem_filter.mp hpi
  have hpN := mem_range.mp hp
  refine mem_filter.mpr ⟨hp,hpr,hnd,fun q hq hdiv => ?_⟩
  have hqn : ¬ q ∣ N := by
    intro hn
    have hd := Nat.dvd_sub hn hdiv
    rw [show N-(N-p) = p by omega] at hd
    exact hnd ((Nat.prime_dvd_prime_iff_eq hq hpr).mp hd ▸ hn)
  have hq2 : 2 < q := lt_of_le_of_ne hq.two_le (by
    rintro rfl
    exact hqn (even_iff_two_dvd.mp he))
  have hqN : q ≤ N := (Nat.le_of_dvd (by omega) hdiv).trans (Nat.sub_le _ _)
  have hqa : q ∈ WangSieve.allowed N := mem_filter.mpr
    ⟨mem_range.mpr (by omega),hq,hq2,hqn⟩
  exact le_of_not_gt (fun h => hs q hqa h hdiv)

theorem last_est :
    ∀ᶠ N : ℕ in atTop, Even N → weigh N (fun n m => (D n m).card) ≤ 5.246 := by
  filter_upwards [Grid.sum_of_total valid (show (Grid.total markRow 304:ℝ) / 10^9 < 5.246 by
    rw [total_marks]; norm_num),eventually_gt_atTop 1] with N hu hn he
  unfold weigh
  rw [div_le_iff₀ (scale_pos hn), ← sum_filter]
  refine le_trans ?_ ((paid_last hn).trans (hu he))
  exact sum_le_sum_of_subset_of_nonneg (s:=inputs N) (t:=picked N (9/100)) (f:=fun p => ((D N (N-p)).card:ℝ))
    (fun _ h => mem_picked he h) (fun _ _ _ => Nat.cast_nonneg _)

def poly (a b c d : ℕ) : ℝ :=
  8 - 5 * ((a:ℝ) + b) - 4 * c - 3 * d +
    2 * (a.choose 2 : ℝ) + 2 * (b.choose 2 : ℝ) + 2 * b * (a:ℝ) + c * (a:ℝ)

def score (N m : ℕ) := poly (A N m).card (B N m).card (C N m).card (D N m).card

theorem u_eq (N m : ℕ) : (U N m).card = (A N m).card + (B N m).card := by
  have hu : U N m = A N m ∪ B N m := by
    ext p
    simp only [U,A,B,interval,mem_filter,mem_union]
    by_cases hn : N = 0
    · subst N
      norm_num [Real.zero_rpow]
    have hn' : 1 ≤ (N:ℝ) := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hn)
    have h₁ := Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (9:ℝ)/100 ≤ 31/200)
    have h₂ := Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (31:ℝ)/200 ≤ 25/128)
    rcases lt_or_ge (p:ℝ) ((N:ℝ) ^ (31/200:ℝ)) with h|h <;> grind
  rw [hu,card_union_of_disjoint]
  exact disjoint_left.mpr fun _ ha hb => (mem_filter.mp ha).2.2.not_ge (mem_filter.mp hb).2.1

end Wedge717
end
