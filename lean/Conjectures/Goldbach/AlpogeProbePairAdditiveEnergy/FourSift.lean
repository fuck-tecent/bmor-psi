import Conjectures.Goldbach.AlpogeProbePairAdditiveEnergy.FourRoots

/-! An excluded prime divisor of any of the four primes equals that prime. -/
noncomputable section
open Finset
namespace ProbeSieve

private theorem prime_hit {p y : ℕ} (hp : p.Prime) (hy : y.Prime)
    (he : (y : ZMod p) = 0) : p = y :=
  (Nat.prime_dvd_prime_iff_eq hp hy).mp ((ZMod.natCast_eq_zero_iff y p).mp he)

theorem four_sift (N t D : ℕ) :
    ((ways N t).card : ℝ) ≤ (sift N (ps N D) (roots N t)).card + 12 * cut N := by
  classical
  let P := Icc 1 ⌊cut N⌋₊
  let S := sift N (ps N D) (roots N t)
  let B := P.image (fun p => N-p)
  let C := P.image (fun p => t-p)
  let E := P.image (fun p => t-(N-p))
  have hsub : ways N t ⊆ S ∪ (P ∪ (B ∪ (C ∪ E))) := by
    intro x hx
    obtain ⟨hx,hxt,hy⟩ := mem_filter.mp hx
    obtain ⟨hr,hx₁,hx₂⟩ := mem_filter.mp hx
    obtain ⟨hs,hy₁,hy₂⟩ := mem_filter.mp hy
    obtain ⟨h1,h2⟩ := mem_Icc.mp hr
    obtain ⟨h3,h4⟩ := mem_Icc.mp hs
    have hxN : x ≤ N := by omega
    have hyN : t-x ≤ N := by omega
    by_cases hh : ∀ p ∈ ps N D, ¬hit (roots N t) p x
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega),hh⟩)
    push Not at hh
    obtain ⟨p,hp,he⟩ := hh
    obtain ⟨hpB,hp⟩ := Nat.mem_primesLE.mp (mem_filter.mp hp).1
    have hpP : p ∈ P := mem_Icc.mpr ⟨hp.one_lt.le,hpB⟩
    let _ : NeZero p := ⟨hp.ne_zero⟩
    simp only [hit,roots,mem_insert,mem_singleton] at he
    refine mem_union_right _ ?_
    rcases he with he|he|he|he
    · have ep : p = x := (Nat.prime_dvd_prime_iff_eq hp hx₁).mp (Nat.dvd_of_mod_eq_zero he)
      exact mem_union_left _ (ep ▸ hpP)
    · have hz : (x:ZMod p) = (N:ZMod p) := by
        apply ZMod.val_injective p
        simpa only [ZMod.val_natCast] using he
      have ep := prime_hit hp hx₂ (by rw [Nat.cast_sub hxN, hz, sub_self])
      exact mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨p,hpP,by omega⟩))
    · have hz : (x:ZMod p) = (t:ZMod p) := by
        apply ZMod.val_injective p
        simpa only [ZMod.val_natCast] using he
      have ep := prime_hit hp hy₁ (by rw [Nat.cast_sub hxt, hz, sub_self])
      exact mem_union_right _ (mem_union_right _ (mem_union_left _
        (mem_image.mpr ⟨p,hpP,by omega⟩)))
    · have hz : (x:ZMod p) = t - (N:ZMod p) := by
        apply ZMod.val_injective p
        simpa only [ZMod.val_natCast] using he
      have ep := prime_hit hp hy₂ (by rw [Nat.cast_sub hyN,Nat.cast_sub hxt,hz]; ring)
      exact mem_union_right _ (mem_union_right _ (mem_union_right _
        (mem_image.mpr ⟨p,hpP,by omega⟩)))
  have hB : B.card ≤ P.card := card_image_le
  have hC : C.card ≤ P.card := card_image_le
  have hE : E.card ≤ P.card := card_image_le
  have hP : P.card = ⌊cut N⌋₊ := by simp [P,Nat.card_Icc]
  have hc : (ways N t).card ≤ S.card + 4 * ⌊cut N⌋₊ := by
    have h := (card_le_card hsub).trans (card_union_le _ _)
    have h₁ := card_union_le P (B ∪ (C ∪ E))
    have h₂ := card_union_le B (C ∪ E)
    have h₃ := card_union_le C E
    omega
  have hc' : ((ways N t).card:ℝ) ≤ (S.card:ℝ) + 4 * (⌊cut N⌋₊:ℝ) := by exact_mod_cast hc
  have hp : 0 ≤ cut N := (Real.exp_pos _).le
  change ((ways N t).card : ℝ) ≤ (S.card:ℝ) + 12 * cut N
  linarith [Nat.floor_le hp]

end ProbeSieve
