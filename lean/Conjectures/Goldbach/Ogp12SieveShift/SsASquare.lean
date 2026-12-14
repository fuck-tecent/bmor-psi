import Conjectures.Goldbach.Ogp12SieveShift.SsRough

namespace Conjectures.Goldbach.Ogp12SieveShift_aux
open Finset Filter
open scoped Classical
noncomputable section

lemma ss_square_point {X q : ℕ} (hx : 0 < X) (hq : 0 < q) (hz : ssZ X ≤ q) :
    ((2*X / q^2 : ℕ) : ℝ) ≤
      2 * (q:ℝ)^(-(3/2:ℝ)) * (X:ℝ)^(1-1/112:ℝ) := by
  have hp : (0:ℝ) < X := by exact_mod_cast hx
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hs : (X:ℝ)^(1/112:ℝ) ≤ (q:ℝ)^(1/2:ℝ) := by
    have h := Real.rpow_le_rpow (by unfold ssZ; positivity) hz (by norm_num : (0:ℝ) ≤ 1/2)
    rwa [ssZ, ← Real.rpow_mul hp.le, show (1/56:ℝ)*(1/2) = 1/112 by norm_num] at h
  rw [← mul_le_mul_iff_left₀ (sq_pos_of_pos hq')]
  calc
    _ ≤ 2 * (X:ℝ) := by exact_mod_cast Nat.div_mul_le_self (2*X) (q^2)
    _ = 2 * (X:ℝ)^(1/112:ℝ) * (X:ℝ)^(1-1/112:ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hp, show (1/112:ℝ)+(1-1/112) = 1 by norm_num, Real.rpow_one]
    _ ≤ 2 * (q:ℝ)^(1/2:ℝ) * (X:ℝ)^(1-1/112:ℝ) := by gcongr
    _ = _ := by
      have h : (q:ℝ)^(-(3/2:ℝ)) * (q:ℝ)^2 = (q:ℝ)^(1/2:ℝ) := by
        rw [← Real.rpow_natCast (q:ℝ) 2, ← Real.rpow_add hq']
        norm_num
      rw [← h]
      ring

theorem ss_nonsq (h : SsVolume) {c : ℤ} (hc : c ≠ 0) :
    ∀ᶠ X : ℕ in atTop, (((ssRough c X).filter (fun p => ¬ Squarefree (ssN c p))).card:ℝ)
      ≤ 0.00005 * ssScale c X := by
  let cost := fun q : ℕ => 2 * (q:ℝ)^(-(3/2:ℝ))
  have hs : Summable cost :=
    (Real.summable_nat_rpow.mpr (show -(3/2:ℝ) < -1 by norm_num)).mul_left 2
  filter_upwards [eventually_ge_atTop c.natAbs, eventually_ge_atTop 1,
    ssPowSmall h hc (b:=1-1/112) (by norm_num) (∑' q, cost q)
      (by norm_num : (0:ℝ) < 0.00005)] with X hcx hx hbudget
  let B := (ssRough c X).filter (fun p => ¬ Squarefree (ssN c p))
  let Q : Finset ℕ := (Icc 1 (2*X)).filter (fun q : ℕ => ssZ X ≤ (q:ℝ))
  let T := fun q : ℕ => (range (2*X).succ).filter (fun k => k ≠ 0 ∧ q^2 ∣ k)
  have ht : B.image (ssN c) ⊆ Q.biUnion T := by
    intro m hm
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
    obtain ⟨hp,hn⟩ := mem_filter.mp hp
    obtain ⟨ha,hrough⟩ := ssRough_mem.mp hp
    have hpos := ssN_pos ha
    have hle : ssN c p ≤ 2*X := by have := ssN_le ha; omega
    rw [Nat.squarefree_iff_prime_squarefree] at hn
    push Not at hn
    obtain ⟨q,hq,hd⟩ := hn
    have hd' : q ∣ ssN c p := (dvd_mul_right q q).trans hd
    have hq' : q ∈ (ssN c p).primeFactors := Nat.mem_primeFactors.mpr ⟨hq,hd',hpos.ne'⟩
    refine mem_biUnion.mpr ⟨q,mem_filter.mpr ⟨mem_Icc.mpr
      ⟨hq.pos,(Nat.le_of_dvd hpos hd').trans hle⟩, hrough q hq'⟩, ?_⟩
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hle), hpos.ne', by rwa [sq]⟩
  have hi : Set.InjOn (ssN c) ↑B := by
    intro p hp q hq he
    exact ssN_inj c X (ssRough_mem.mp (mem_filter.mp hp).1).1
      (ssRough_mem.mp (mem_filter.mp hq).1).1 he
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
end Conjectures.Goldbach.Ogp12SieveShift_aux
