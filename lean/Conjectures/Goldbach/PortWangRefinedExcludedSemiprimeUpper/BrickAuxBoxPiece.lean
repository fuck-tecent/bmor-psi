import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.PackExpansion
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxSortFrame

/- BrickAuxBoxPiece -/
section

/-!
A single unmarked upper Rosser box. The pointwise Fourier expansion
is adapted from BB.Mark.fourier in PortWangSieveSbbSameBandPairLowerPremise
and WangS1.Split.fourier_tuple in PortWangSieveS1BaseCountLowerPremise
(goldbach-proofs contributors, d4e785c37e7733e64e175f86b07156eb324f7f0f,
Apache-2.0). The support bounds follow WeakChenLi2026S2SieveLower
(goldbach-proofs, af9cab63c3166acd61386b8627e2019becb05e4d, Apache-2.0).
-/

open Finset Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open WangS1.Split (Bounded Length Grid cost)
open scoped Classical
noncomputable section
namespace EXBrick.Box

open private row row_apply from
  Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Expansion

variable {r k D J : ℕ} {θ ν : ℝ} {P : Finset ℕ} {seed : ArithmeticFunction ℂ}

private theorem pointwise (f : EXBrick.Sort.Frame θ k D P) (j : Fin r → ℕ) :
    let S := fun i => primeBin P (j i)
    ∃ (w : Grid k r → ℂ) (g : Grid k r → Fin r → ArithmeticFunction ℂ),
      (8 * ∑ a, ‖w a‖) ≤ cost k r ∧
      (∀ a i n, ‖g a i n‖ ≤ 1 ∧ (g a i n ≠ 0 → n ∈ S i)) ∧
      ∀ x ∈ Fintype.piFinset S, (∑ a, w a * ∏ i, g a i (x i)) =
        if tupleRosserCut D true x then 1 else 0 := by
  intro S
  let H := 2^k
  let U := rosserGridScale H r
  let T := rowCutoff H D U (r := r)
  let v := rowCoordinate H U true (r := r)
  obtain ⟨ht,hv⟩ := rosser_grid_size (r := r) (f.level₂.trans f.level_cap)
    f.level₂ f.level_cap true
  obtain ⟨w,hw,he⟩ := multiple_box_cuts (ι := Fin r) T ht
  let c (a : Grid k r) (i : Fin r) (p : ℕ) := ∏ t, boxPhase (a t) (v t i p)
  let g (a : Grid k r) (i : Fin r) := row (S i) (c a i)
  refine ⟨w,g,mul_le_mul_of_nonneg_left hw (by norm_num),?_,?_⟩
  · intro a i n
    rw [show g a i = row (S i) (c a i) from rfl,row_apply]
    split
    · rename_i h
      exact ⟨by simp [c,norm_prod,boxPhase,ZMod.stdAddChar_apply],fun _ => h.1⟩
    exact ⟨by simp,fun h => False.elim (h rfl)⟩
  intro x hx
  have hm := Fintype.mem_piFinset.mp hx
  have hp (i : Fin r) : x i ∈ P := (mem_filter.mp (hm i)).1
  have hb (i : Fin r) : 0 < x i ∧ x i ≤ H := ⟨(f.prime _ (hp i)).pos, f.cap' _ (hp i)⟩
  have hval (a : Grid k r) (i : Fin r) : g a i (x i) = c a i (x i) := by
    rw [show g a i = row (S i) (c a i) from rfl,row_apply,ite_eq_left ⟨hm i,(hb i).1.ne'⟩]
  simp only [hval]
  have hmasks := he (fun t i => v t i (x i)) (hv x hb)
  have hu : (r + 4) * D ≤ U := Nat.mul_le_mul_left _ (f.level_cap.trans (Nat.le_succ _))
  have hiff := rosser_rows_iff (by unfold H; positivity) f.level₂ hu true x hb
  refine hmasks.symm.trans ?_
  split
  · rename_i h
    exact prod_eq_one (fun t _ => ite_eq_left (hiff.mp h t))
  · rename_i h
    obtain ⟨t, ht⟩ := not_forall.mp (fun h' => h (hiff.mpr h'))
    exact prod_eq_zero (mem_univ t) (ite_eq_right ht)

private lemma support (f : EXBrick.Sort.Frame θ k D P) (hk : 0 < k)
    {j p : ℕ} (hp : p ∈ primeBin P j) :
    (p:ℝ) ≤ (2^k:ℝ) ^ Wang2.Sort.tagWeight k j ∧
    Wang2.Sort.tagWeight k j * Real.log (2^k:ℝ) ≤ Real.log (p:ℝ) + Real.log 2 := by
  obtain ⟨hm,he⟩ := mem_filter.mp hp
  have hw : Wang2.Sort.tagWeight k j = JointTenth.Sort.bin k p := by
    simp [JointTenth.Sort.bin,Wang2.Sort.tagWeight,JointTenth.Sort.tagWeight,he]
  rw [hw]
  exact ⟨JointTenth.Sort.bin_covers hk (f.cap p hm),JointTenth.Sort.bin_log hk (f.prime _ hm).pos⟩

theorem piece (f : EXBrick.Sort.Frame θ k D P) (hk : (r+2)*100000 ≤ k)
    (hJ : r+1 ≤ J) (hrough : ∀ p ∈ P, p ∉ r3Primes (2^k))
    (hs : Bounded 0 seed) (hl : Length k (1/100000) seed)
    {j : Fin r → ℕ}
    (hp : let v := fun i => Wang2.Sort.tagWeight k (j i)
          ∃ l b d : List (Fin r), (List.finRange r).Perm (l ++ b ++ d) ∧
            BB.Pack.Limits ν (WangS1.Split.mass v l) (WangS1.Split.mass v b) (WangS1.Split.mass v d)) :
    BB.Pack.Expansion k J ν
      (fun n => (∑ d ∈ n.divisors, seed d * rosserBoxCount P j D true (n/d)).re)
      (cost k r) := by
  obtain ⟨l,b,d,hperm,hz⟩ := hp
  obtain ⟨w,g,hw,hg,hcut⟩ := pointwise f j
  have hS (i p) (h : p ∈ primeBin P (j i)) :=
    And.intro (f.prime p (mem_filter.mp h).1)
      (And.intro (hrough p (mem_filter.mp h).1) (support f (by omega) h))
  refine (BB.Pack.box_expansion w g (c := rosserBoxCount P j D true) hk hJ
    hperm hz hs hl hS hg ?_ ?_).transfer hw (fun _ => rfl)
  · intro x hx hne
    rw [hcut x hx] at hne
    have h : tupleRosserCut D true x := of_not_not fun h => hne (ite_eq_right h)
    exact h.1.injective
  intro n
  rw [rosserBoxCount]
  refine sum_congr rfl fun x hx => ?_
  rw [hcut x hx]
  simp only [ite_and,ite_mul,one_mul,zero_mul,eq_comm]

end EXBrick.Box
end

end
