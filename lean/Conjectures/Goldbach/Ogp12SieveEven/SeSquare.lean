import Conjectures.Goldbach.Ogp12SieveEven.SeBudget
import Conjectures.Goldbach.Ogp12SieveShift.SsASquare

namespace Conjectures.Goldbach.Ogp12SieveEven_aux
open Conjectures.Goldbach.Ogp12SieveShift_aux
open Finset Filter
open scoped Classical
noncomputable section

theorem se_nonsq (h : SsVolume) :
    ∀ᶠ X : ℕ in atTop, (((seRough X).filter (fun p => ¬ Squarefree (seN X p))).card:ℝ)
      ≤ 0.00005 * ssScale X X := by
  let cost := fun q : ℕ => 2 * (q:ℝ)^(-(3/2:ℝ))
  have hs : Summable cost :=
    (Real.summable_nat_rpow.mpr (show -(3/2:ℝ) < -1 by norm_num)).mul_left 2
  filter_upwards [eventually_ge_atTop 1,
    sePowSmall h (b:=1-1/112) (by norm_num) (∑' q, cost q)
      (by norm_num : (0:ℝ) < 0.00005)] with X hx hbudget
  let B := (seRough X).filter (fun p => ¬ Squarefree (seN X p))
  let Q : Finset ℕ := (Icc 1 (2*X)).filter (fun q : ℕ => ssZ X ≤ (q:ℝ))
  let T := fun q : ℕ => (range (2*X).succ).filter (fun k => k ≠ 0 ∧ q^2 ∣ k)
  have ht : B.image (seN X) ⊆ Q.biUnion T := by
    intro m hm
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
    obtain ⟨hp,hn⟩ := mem_filter.mp hp
    obtain ⟨ha,hrough⟩ := seRough_mem.mp hp
    have hpos := seN_pos ha
    have hle : seN X p ≤ 2*X := by have := seN_le ha; omega
    rw [Nat.squarefree_iff_prime_squarefree] at hn
    push Not at hn
    obtain ⟨q,hq,hd⟩ := hn
    have hd' : q ∣ seN X p := (dvd_mul_right q q).trans hd
    have hq' : q ∈ (seN X p).primeFactors := Nat.mem_primeFactors.mpr ⟨hq,hd',hpos.ne'⟩
    refine mem_biUnion.mpr ⟨q,mem_filter.mpr ⟨mem_Icc.mpr
      ⟨hq.pos,(Nat.le_of_dvd hpos hd').trans hle⟩, hrough q hq'⟩, ?_⟩
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hle), hpos.ne', by rwa [sq]⟩
  have hi : Set.InjOn (seN X) ↑B := by
    intro p hp q hq he
    exact seN_inj X (seRough_mem.mp (mem_filter.mp hp).1).1
      (seRough_mem.mp (mem_filter.mp hq).1).1 he
  have ht' : B.card ≤ ∑ q ∈ Q, (T q).card := by
    rw [← card_image_of_injOn hi]
    exact (card_le_card ht).trans card_biUnion_le
  calc
    _ ≤ ((∑ q ∈ Q, (T q).card : ℕ):ℝ) := by exact_mod_cast ht'
    _ ≤ ∑ q ∈ Q, cost q * (X:ℝ)^(1-1/112:ℝ) := by
      rw [Nat.cast_sum]
      refine sum_le_sum fun q hq => ?_
      have hm := mem_filter.mp hq
      rw [show (T q).card = 2*X / q^2 from Nat.card_multiples' (2*X) (q^2)]
      exact ss_square_point hx (mem_Icc.mp hm.1).1 hm.2
    _ ≤ _ := by
      rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right (hs.sum_le_tsum Q
        (fun q _ => by dsimp [cost]; positivity)) (by positivity)).trans hbudget

end
end Conjectures.Goldbach.Ogp12SieveEven_aux
