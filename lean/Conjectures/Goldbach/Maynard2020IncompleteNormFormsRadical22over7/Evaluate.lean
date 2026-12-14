import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.AlternateCount

namespace RadicalSieve.Mesh
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ}

variable {w : Fin m → ℝ} {L : ℕ → Bool}

def weightLoss (w : Fin m → ℝ) :=
  max 0 ((∑ T ∈ mid w border univ, charge w border T) -
    (1 - sign (univ : Finset (Fin m))) / 2 * alt w border univ)

theorem tally_formula (h : represents w L) :
    (tally m L : ℝ) = weightLoss w := by
  have hc : (addN (2^m) (debit m L) : ℝ) =
      ∑ T ∈ mid w border univ, charge w border T := by
    rw [addN_spec,Nat.cast_sum,mid,sum_filter,powerset_sum,←sum_faces]
    refine sum_congr rfl fun j _ => ?_
    have hn (k : ℕ) (hk : k<2^m) :
        (!L k) = true ↔ border ≤ mass w (face m k) := by
      rw [Bool.not_eq_true',← Bool.not_eq_true,h k hk, not_lt]
    have hf : fullMask m < 2^m := Nat.sub_lt (by positivity) (by decide)
    have hg : fullMask m ^^^ j.val < 2^m := Nat.xor_lt_two_pow hf j.isLt
    simp only [debit, Bool.and_eq_true,hn _ j.isLt, hn _ hg,face_compl,decide_eq_true_eq,
      singles_correct h, face_card, subset_univ, if_true, Nat.cast_ite, Nat.cast_zero,
      sat_sub, portion_correct h,charge]
    simp only [← ite_and,and_assoc]
  rw [tally,weightLoss,← hc]
  have hm : sign (univ : Finset (Fin m)) = (-1:ℝ)^m := by simp [sign]
  have e := portion_correct h (fullMask m)
  rw [face_univ] at e
  rcases Nat.even_or_odd m with h₁|h₁
  · have hz : Nat.mod m 2 = 0 := Nat.even_iff.mp h₁
    rw [hm,h₁.neg_one_pow,hz]
    norm_num [max_eq_right (Nat.cast_nonneg (addN (2^m) (debit m L)))]
  · have hz : Nat.mod m 2 = 1 := Nat.odd_iff.mp h₁
    rw [hm,h₁.neg_one_pow,hz, if_pos (by decide), sat_sub,Nat.cast_add,← e]
    congr 1
    ring

theorem weight_rough (w : Fin m → ℝ) : weightLoss w ≤ rough m := by
  have ha : -(1 - sign (univ : Finset (Fin m))) / 2 * alt w border univ ≤ (2:ℝ)^m := by
    have hu := (neg_le_abs (alt w border univ)).trans (alt_abs w border univ)
    rw [card_univ,Fintype.card_fin] at hu
    rcases sign_unit (univ : Finset (Fin m)) with he|he <;> rw [he] <;>
      linarith [show (0:ℝ) ≤ 2^m by positivity]
  have hb : (∑ T ∈ mid w border univ, charge w border T) ≤ (3:ℝ)^m := by
    calc
      _ ≤ ∑ T ∈ mid w border univ, (2:ℝ)^T.card := by
        refine sum_le_sum fun T _ => ?_
        rw [charge]
        split
        · exact max_le (by positivity) ((le_abs_self _).trans (alt_abs ..))
        · positivity
      _ ≤ ∑ T ∈ (univ : Finset (Fin m)).powerset, (2:ℝ)^T.card :=
        sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun i _ _ => by positivity)
      _ = _ := by
        simpa [show (1:ℝ)+2=3 by norm_num] using (prod_one_add (s:=univ) (f:=fun _ : Fin m => (2:ℝ))).symm
  unfold weightLoss rough
  push_cast
  exact max_le (by positivity) (by linarith only [ha,hb])

theorem weight_sieve (hm : 0<m) (hs : sized w univ) (ha : ¬accessible w univ)
    (ht : ∀ i, tiny ≤ w i) : max 0 (-sieve w univ) = weightLoss w := by
  have h' : sieve w univ = ∑ T ∈ (univ : Finset (Fin m)).powerset, weight w border univ T :=
    sum_congr rfl fun _ h => full_weight hs ha (fun i _ => ht i) (mem_powerset.mp h)
  have hv : 2*border ≤ mass w univ := by
    unfold border
    linarith [hs.1]
  rw [h',weight_total ⟨⟨0,hm⟩,mem_univ _⟩ hv,neg_sub,weightLoss]

end
end RadicalSieve.Mesh
