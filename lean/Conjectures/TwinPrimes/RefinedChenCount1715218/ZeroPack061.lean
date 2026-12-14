import Conjectures.TwinPrimes.RefinedChenCount1715218.ZeroPack057
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispDyad
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPower

open TwinSwitch.Disp

noncomputable section
open Finset Real TwinSwitch.RChenDisp
open scoped Classical
namespace Chen1715.High

theorem residue_row_card {J : Finset ℕ} {i d n : ℕ}
    (hs : ∀ j ∈ J, j ≤ n ∧ j ≡ i [MOD d]) :
    (J.card:ℝ) ≤ (n:ℝ)/d + 1 := by
  have h : J.card ≤ n/d+1 := by
    rw [← card_range (n/d+1)]
    refine card_le_card_of_injOn (fun j => j / d) ?_ ?_
    · intro j hj
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hs j hj).1))
    · intro j hj k hk hdiv
      have hm : j % d = k % d := (hs j hj).2.trans (hs k hk).2.symm
      change j/d = k/d at hdiv
      simpa only [hdiv,hm,Nat.mod_add_div] using (Nat.mod_add_div j d).symm
  refine (Nat.cast_le.mpr h).trans ?_
  rw [Nat.cast_add,Nat.cast_one]
  exact add_le_add_left Nat.cast_div_le _

theorem rough_row_card {J : Finset ℕ} {i d n a : ℕ} {w : ℝ}
    (ha : 0 < a) (hd : 0 < d) (hw : 0 < w)
    (hs : ∀ j ∈ J, 1 ≤ j ∧ j ≤ n ∧
      ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ w ≤ (p:ℝ) ∧ j ≡ i [MOD d*p]) :
    (J.card:ℝ) ≤ (a.divisors.card:ℝ) * ((n:ℝ)/(d*w)+1) := by
  let P := a.divisors.filter (fun p : ℕ => w ≤ (p:ℝ))
  let S (p : ℕ) := J.filter (fun j => j ≡ i [MOD d*p])
  have hsub : J ⊆ P.biUnion S := by
    intro j hj
    obtain ⟨p,_,hp,hw',h⟩ := (hs j hj).2.2
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hp,ha.ne'⟩,hw'⟩,
      mem_filter.mpr ⟨hj,h⟩⟩
  have hp (p : ℕ) (h : p ∈ P) : ((S p).card:ℝ) ≤ (n:ℝ)/(d*w)+1 := by
    refine (residue_row_card (i := i) (d := d*p) (n := n) (J := S p)
      (fun j hj => ⟨(hs j (mem_filter.mp hj).1).2.1,(mem_filter.mp hj).2⟩)).trans ?_
    rw [Nat.cast_mul]
    exact add_le_add_left (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (mem_filter.mp h).2 (by positivity))) _
  refine (Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum hp).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) (by positivity)

end Chen1715.High
end
