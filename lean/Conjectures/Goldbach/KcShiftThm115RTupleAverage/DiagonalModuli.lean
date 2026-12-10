import Conjectures.Goldbach.KcShiftThm115RTupleAverage.SelbergResidues
import Conjectures.Goldbach.KcShiftThm115RTupleAverage.PairBV

open Finset KcShiftP71.TypeI

namespace KcShiftTuple

private theorem linear_count {a m : ℕ} (hm : m ≠ 0) (ha : a.Coprime m) (N : ℤ) (l X : ℕ) :
    (((Ico l (l+X)).filter (fun q : ℕ => (m : ℤ) ∣ (a : ℤ)*q+N)).card : ℝ) ≤ (X : ℝ)/m + 1 := by
  classical
  have : NeZero m := ⟨hm⟩
  let P := fun s : ZMod m => (a : ZMod m)*s+(N : ZMod m)=0
  have hc : (univ.filter P).card ≤ 1 := by
    apply card_le_one.mpr
    intro s hs t ht
    have hu := (ZMod.isUnit_iff_coprime a m).mpr ha
    exact hu.mul_right_injective (add_right_cancel ((mem_filter.mp hs).2.trans (mem_filter.mp ht).2.symm))
  have he (q : ℕ) : (m : ℤ) ∣ (a : ℤ)*q+N ↔ P (q : ZMod m) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [P]
  have hv := (abs_le.mp (OAI.Problem337.zmod_predicate_Ico_discrepancy m P l X)).2
  have hfilter : (Ico l (l+X)).filter (fun q : ℕ => (m:ℤ) ∣ (a:ℤ)*q+N) =
      (Ico l (l+X)).filter (fun q : ℕ => P (q:ZMod m)) := by
    apply filter_congr; intro q _; exact he q
  rw [hfilter]
  have hc' : ((univ.filter P).card : ℝ) ≤ 1 := by exact_mod_cast hc
  have hmul := mul_le_mul_of_nonneg_left hc' (by positivity : (0:ℝ) ≤ X)
  have hdiv := div_le_div_of_nonneg_right hmul (Nat.cast_nonneg m)
  simp only [mul_one] at hdiv
  exact (sub_le_iff_le_add.mp hv).trans ((add_le_add hc' hdiv).trans_eq (add_comm _ _))

/-- Average of the squared count of admissible Vaughan divisors in aq+N.
Grouping by the least common multiple avoids any loss in the coefficient a. -/
theorem vaughan_divisors_diagonal (U : ℝ) (a : ℕ) (N : ℤ) (l X : ℕ) (hX : 1 ≤ X)
    (I : Finset (ℕ ⊕ (ℕ × ℕ))) (hi : I ⊆ I12 U) (ha : ∀ i ∈ I, a.Coprime (hS i))
    (hm : ∀ i ∈ I, ∀ j ∈ I, Nat.lcm (hS i) (hS j) ≤ X) :
    ∑ q ∈ Ico l (l+X), (((I.filter (fun i => (hS i : ℤ) ∣ (a : ℤ)*q+N)).card : ℝ)^2) ≤
      16*X*(1+Real.log (X : ℝ))^17 := by
  classical
  let B := Ico l (l+X)
  let J := I ×ˢ I
  let m := fun t : (ℕ ⊕ (ℕ × ℕ)) × (ℕ ⊕ (ℕ × ℕ)) => Nat.lcm (hS t.1) (hS t.2)
  let cnt := fun d : ℕ => ((B.filter (fun q : ℕ => (d : ℤ) ∣ (a : ℤ)*q+N)).card : ℝ)
  have hmap (t) (ht : t ∈ J) : m t ∈ Icc 1 X := by
    obtain ⟨h₁,h₂⟩ := mem_product.mp ht
    exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero (Nat.lcm_ne_zero (hS_ne_zero _ _ (hi h₁))
      (hS_ne_zero _ _ (hi h₂))),hm _ h₁ _ h₂⟩
  have hEq (q : ℕ) :
      (((I.filter (fun i => (hS i : ℤ) ∣ (a : ℤ)*q+N)).card : ℝ)^2) =
      ∑ t ∈ J, if (m t : ℤ) ∣ (a : ℤ)*q+N then (1:ℝ) else 0 := by
    let A := I.filter (fun i => (hS i : ℤ) ∣ (a : ℤ)*q+N)
    rw [sum_boole]
    change (A.card : ℝ)^2 = _
    have he : J.filter (fun t => (m t : ℤ) ∣ (a : ℤ)*q+N) = A ×ˢ A := by
      ext t
      simp only [m,A,J,mem_filter,mem_product,Int.ofNat_dvd_left,Nat.lcm_dvd_iff]
      tauto
    simp [he,sq]
  simp_rw [hEq]
  rw [sum_comm]
  simp only [sum_boole]
  apply le_trans (b := ∑ t ∈ J, cnt (m t))
  · apply le_of_eq; apply sum_congr rfl; intro t _; congr 2
  rw [← sum_fiberwise_of_maps_to (g := m) hmap]
  let dset := Icc 1 X
  have hpoint (d : ℕ) (hd : d ∈ dset) :
      (∑ t ∈ J.filter (fun t => m t = d), cnt (m t)) ≤
        8*(X : ℝ)*((d.divisors.card : ℝ)^4 / d.totient) := by
    let T := J.filter (fun t => m t = d)
    let K := (I12 U).filter (fun i => hS i ∣ d)
    have hdpos := (mem_Icc.mp hd).1
    have hsub : T ⊆ K ×ˢ K := by
      intro t ht
      obtain ⟨ht,he⟩ := mem_filter.mp ht
      obtain ⟨h₁,h₂⟩ := mem_product.mp ht
      dsimp [K]; rw [←he]
      exact mem_product.mpr ⟨mem_filter.mpr ⟨hi h₁,Nat.dvd_lcm_left _ _⟩,
        mem_filter.mpr ⟨hi h₂,Nat.dvd_lcm_right _ _⟩⟩
    have hk := card_I12_dvd_le U d (Nat.ne_of_gt hdpos)
    have hT : T.card ≤ 4*d.divisors.card^4 := calc
      _ ≤ K.card*K.card := (card_le_card hsub).trans_eq (card_product _ _)
      _ ≤ _ := (Nat.mul_le_mul hk hk).trans_eq (by ring)
    have hd0 : (0:ℝ) < d := by exact_mod_cast hdpos
    have hmain : cnt d ≤ 2*(X:ℝ)/d.totient ∨ T = ∅ := by
      by_cases hne : T.Nonempty
      · obtain ⟨t,ht⟩ := hne
        obtain ⟨ht,he⟩ := mem_filter.mp ht
        obtain ⟨h₁,h₂⟩ := mem_product.mp ht
        have hdvd : d ∣ hS t.1 * hS t.2 := he ▸ Nat.lcm_dvd_mul _ _
        have hca := ((ha _ h₁).mul_right (ha _ h₂)).coprime_dvd_right hdvd
        have hcnt := linear_count (Nat.ne_of_gt hdpos) hca N l X
        have hxR : (d:ℝ) ≤ X := by exact_mod_cast (mem_Icc.mp hd).2
        have hle : 1 ≤ (X:ℝ)/d := (one_le_div hd0).mpr hxR
        have hΦ : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hdpos
        have hxφ := div_le_div_of_nonneg_left (Nat.cast_nonneg X) hΦ
          (by exact_mod_cast Nat.totient_le d : (d.totient : ℝ) ≤ d)
        left; change cnt d ≤ (X:ℝ)/d+1 at hcnt
        calc cnt d ≤ (X:ℝ)/d+1 := hcnt
             _ ≤ (X:ℝ)/d.totient + X/d.totient := add_le_add hxφ (hle.trans hxφ)
             _ = _ := by ring
      · exact Or.inr (not_nonempty_iff_eq_empty.mp hne)
    change (∑ t ∈ T, cnt (m t)) ≤ _
    rcases hmain with hcnt | hnil
    · calc _ = ∑ _t ∈ T, cnt d := sum_congr rfl fun t ht => congrArg cnt (mem_filter.mp ht).2
           _ ≤ (4*(d.divisors.card : ℝ)^4)*(2*X/d.totient) := by
                rw [sum_const,nsmul_eq_mul]; exact mul_le_mul (by exact_mod_cast hT) hcnt (by dsimp [cnt]; positivity) (by positivity)
           _ = _ := by ring
    · simp [hnil]; positivity
  refine (sum_le_sum hpoint).trans ?_
  rw [← mul_sum]
  have ht := ExceptionalModuli.sum_divisors_pow_div_totient_le 4 X hX
  norm_num only [Nat.reducePow,Nat.reduceAdd] at ht
  exact (mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ 8*X)).trans_eq (by ring)

end KcShiftTuple
