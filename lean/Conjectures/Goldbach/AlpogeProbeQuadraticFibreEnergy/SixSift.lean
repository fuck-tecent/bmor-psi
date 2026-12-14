import Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy.SixDefs

/-! Each pair of opposite roots contributes at most one exceptional ray per small prime. -/
noncomputable section
open Finset
namespace ProbeSieve

private def exceptional (N c d : ℕ) : Finset ℕ :=
  (Icc 1 ⌊cut N⌋₊).image fun p : ℕ => ((c:ℤ) - 2 * p).natAbs / d

private theorem exceptional_card (N c d : ℕ) :
    (exceptional N c d).card ≤ ⌊cut N⌋₊ :=
  card_image_le.trans (by simp [Nat.card_Icc])

private theorem twice_hit {p : ℕ} {x : ℤ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ht : TwicePrime x) (hz : (x : ZMod p) = 0) : x = 2 * p := by
  obtain ⟨y,hy,hxy⟩ := ht
  have hd : p ∣ 2 * y := by
    apply (ZMod.natCast_eq_zero_iff (2 * y) p).mp
    rw [hxy] at hz
    push_cast at hz ⊢
    exact hz
  have hnd : ¬p ∣ 2 := mt (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
  have he := (Nat.prime_dvd_prime_iff_eq hp hy).mp ((hp.dvd_mul.mp hd).resolve_left hnd)
  exact he.symm ▸ hxy

private theorem exceptional_hit {N p c d g b : ℕ} (hp : p.Prime)
    (hpB : p ≤ ⌊cut N⌋₊) (hd : 0 < d) (hgate : Gate N (g*d) b)
    (s : ℤ) (hs : |s| = 1) (hc : (c:ℤ) = N + s * b)
    (he : g % p ∈ rootPair p c d) : g ∈ exceptional N c d := by
  let _ : Fact p.Prime := ⟨hp⟩
  unfold rootPair at he
  split at he
  · simp at he
  next h =>
    obtain ⟨hp2,hnd⟩ := not_or.mp h
    have hd0 : (d : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff d p).mp hnd
    refine mem_image.mpr ⟨p,mem_Icc.mpr ⟨hp.one_lt.le,hpB⟩,?_⟩
    rw [mem_insert,mem_singleton] at he
    rcases he with he|he
    · have hz : (g : ZMod p) = (c : ZMod p) * (d : ZMod p)⁻¹ := by
        apply ZMod.val_injective p
        simpa only [ZMod.val_natCast] using he
      have ht : TwicePrime ((c:ℤ) - (g*d:ℕ)) := by
        convert hgate (-1) s (by decide) hs using 1
        rw [hc]
        ring
      have hq := twice_hit hp hp2 ht (by
        push_cast
        rw [hz,mul_assoc,inv_mul_cancel₀ hd0,mul_one,sub_self])
      rw [← hq,sub_sub_cancel,Int.natAbs_natCast,Nat.mul_div_cancel _ hd]
    · have hz : (g : ZMod p) = -((c : ZMod p) * (d : ZMod p)⁻¹) := by
        apply ZMod.val_injective p
        simpa only [ZMod.val_natCast] using he
      have ht : TwicePrime ((c:ℤ) + (g*d:ℕ)) := by
        convert hgate 1 s (by decide) hs using 1
        rw [hc]
        ring
      have hq := twice_hit hp hp2 ht (by
        push_cast
        rw [hz,neg_mul,mul_assoc,inv_mul_cancel₀ hd0,mul_one,add_neg_cancel])
      rw [← hq, sub_add_cancel_left, Int.natAbs_neg,Int.natAbs_natCast,Nat.mul_div_cancel _ hd]

theorem six_sift {N u v h : ℕ} (hb : ValidBase N u v h) (D : ℕ) :
    ((rays N u v h).card:ℝ) ≤ (sift (Width N u) (ps N D) (six N u v h)).card + 12 * cut N := by
  classical
  obtain ⟨hv,hvu,_,hh,hhu⟩ := hb
  have hu := hv.trans hvu
  have hhv := (Nat.mul_lt_mul_of_pos_left hvu hh).trans hhu
  let A := exceptional N (N-h*v) u
  let B := exceptional N (N+h*v) u
  let C := exceptional N (N+h*u) v
  let S := sift (Width N u) (ps N D) (six N u v h)
  have hsub : rays N u v h ⊆ S ∪ (A ∪ B ∪ C) := by
    intro g hg
    obtain ⟨hg,h₁,h₂⟩ := mem_filter.mp hg
    by_cases hs : ∀ p ∈ ps N D, ¬hit (six N u v h) p g
    · exact mem_union_left _ (mem_filter.mpr ⟨hg,hs⟩)
    push Not at hs
    obtain ⟨p,hp,he⟩ := hs
    obtain ⟨hpB,hp⟩ := Nat.mem_primesLE.mp (mem_filter.mp hp).1
    simp only [hit,six,mem_union] at he
    refine mem_union_right _ ?_
    rw [mem_union,mem_union]
    rcases he with ((he|he)|he)
    · exact Or.inl (Or.inl (exceptional_hit hp hpB hu h₁ (-1) (by decide)
        (by rw [Nat.cast_sub hhv.le]; ring) he))
    · exact Or.inl (Or.inr (exceptional_hit hp hpB hu h₁ 1 (by decide)
        (by rw [Nat.cast_add,one_mul]) he))
    · exact Or.inr (exceptional_hit hp hpB hv h₂ 1 (by decide)
        (by rw [Nat.cast_add,one_mul]) he)
  have hA : A.card ≤ ⌊cut N⌋₊ := exceptional_card _ _ _
  have hB : B.card ≤ ⌊cut N⌋₊ := exceptional_card _ _ _
  have hC : C.card ≤ ⌊cut N⌋₊ := exceptional_card _ _ _
  have hc : (rays N u v h).card ≤ S.card + 3 * ⌊cut N⌋₊ := by
    have h₀ := (card_le_card hsub).trans (card_union_le _ _)
    have h₁ := card_union_le (A ∪ B) C
    have h₂ := card_union_le A B
    omega
  have hc' : ((rays N u v h).card:ℝ) ≤ (S.card:ℝ) + 3 * (⌊cut N⌋₊:ℝ) := by exact_mod_cast hc
  have hp : 0 ≤ cut N := (Real.exp_pos _).le
  change ((rays N u v h).card : ℝ) ≤ (S.card:ℝ) + 12 * cut N
  linarith [Nat.floor_le hp]

end ProbeSieve
