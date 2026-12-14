import Conjectures.Goldbach.GranvilleUniformHighTwistSmoothPairPrefixDecay.ShortDefs
import Conjectures.Goldbach.MatomakiRadziwill2016ShortIntervalsAndMrtChowla.Blk2Scales

noncomputable section
namespace GranTwist
open Mr2016

def masked (X H : ℝ) (f : ℕ → ℂ) (n : ℕ) :=
  (mrInd (smallP X) (smallQ H) X n : ℂ) * f n

variable {X H : ℝ}

theorem Scale.jOne (h : Scale X H) : mrJ (smallP X) (smallQ H) X = 1 := by
  have hp : 0 < smallP X := lt_of_lt_of_le (Real.exp_pos 1) h.expP
  have hq := hp.trans_le h.PQ
  obtain ⟨hj, _, hmin⟩ := mrJ_spec (Y:=X) h.expP h.PQ
  apply le_antisymm _ hj
  by_contra! hlt
  have h1 := hmin 1 le_rfl hlt
  rw [(mrP_mrQ_one hp hq).1] at h1
  rw [smallP_eq] at h1
  exact h1.not_ge (pow_le_pow_right₀ h.lx (by decide : 20 ≤ 6000))

theorem Scale.tZero (h : Scale X H) : mrT0 (smallP X) (smallQ H) X = smallQ H := by
  have hp : 0 < smallP X := lt_of_lt_of_le (Real.exp_pos 1) h.expP
  rw [mrT0, h.jOne, (mrP_mrQ_one hp (hp.trans_le h.PQ)).2]

theorem Scale.ind (h : Scale X H) (n : ℕ) :
    mrInd (smallP X) (smallQ H) X n = 1 - roughInd (smallP X) (smallQ H) n := by
  have hp : 0 < smallP X := lt_of_lt_of_le (Real.exp_pos 1) h.expP
  obtain ⟨hp1,hq1⟩ := mrP_mrQ_one hp (hp.trans_le h.PQ)
  have he : mrSet (smallP X) (smallQ H) X n ↔
      ¬ ∀ p : ℕ, p.Prime → smallP X ≤ (p:ℝ) → (p:ℝ) ≤ smallQ H → ¬p ∣ n := by
    simp only [mrSet, h.jOne, Finset.Icc_self, Finset.mem_singleton, forall_eq, hp1, hq1]
    push Not
    rfl
  unfold mrInd roughInd
  by_cases hm : mrSet (smallP X) (smallQ H) X n
  · rw [ite_eq_left hm, ite_eq_right (he.mp hm)]
    norm_num
  have hm' := not_not.mp (mt he.mpr hm)
  rw [ite_eq_right hm, ite_eq_left hm']
  norm_num

end GranTwist
