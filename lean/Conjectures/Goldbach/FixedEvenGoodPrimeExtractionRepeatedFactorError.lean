import Mathlib
open Finset

private theorem removes {p q v : ℕ} (hp : p.Prime) (hq : q.Prime) (hd : p ∣ v) (hne : q ≠ p) :
    q ∣ v / p ↔ q ∣ v := by
  constructor
  · exact fun h => dvd_trans h (Nat.div_dvd_of_dvd hd)
  · intro h
    have h' : q ∣ p * (v/p) := by rwa [Nat.mul_div_cancel' hd]
    exact (hq.dvd_mul.mp h').resolve_left (fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp h))

private theorem twice {p v : ℕ} (hp : p.Prime) (hd : p ∣ v) :
    p ∣ v/p ↔ p^2 ∣ v := by
  rw [sq]
  exact ⟨fun h => by
    have he := Nat.mul_dvd_mul_left p h
    rwa [Nat.mul_div_cancel' hd] at he,
    fun h => by
      have hh : p*p ∣ p*(v/p) := by rwa [Nat.mul_div_cancel' hd]
      exact Nat.dvd_of_mul_dvd_mul_left hp.pos hh⟩

theorem Conjectures.Goldbach.FixedEvenGoodPrimeExtractionRepeatedFactorError : (by
  classical
  exact ∀ (P G : Finset ℕ) (H : ℕ → ℝ), Disjoint P G →
    (∀ p ∈ P, p.Prime) → (∀ p ∈ G, p.Prime) →
    (∀ p ∈ G, ∀ v : ℕ, 0 < v → H (p*v) = H v) →
    let V := fun v : ℕ => if ∀ p ∈ P, ¬ p ∣ v then H v else 0
    let R := fun v : ℕ => G.filter (fun p => p ∣ v)
    let r := fun v : ℕ => ((R v).card : ℝ)
    let s := fun v : ℕ => ((G.filter (fun p => p^2 ∣ v)).card : ℝ)
    let β := fun b : ℕ => V b / (1+r b)
    (∀ v : ℕ, 0 < v →
      (∑ p ∈ R v, β (v/p)) =
        V v * ((if 0 < r v then 1 else 0) - s v / (r v * (r v+1)))) ∧
    (∀ (X : Finset ℕ) (w : ℕ → ℝ), (∀ v ∈ X, 0 < v) →
      |(∑ v ∈ X.filter (fun v => 0 < r v), w v * V v) -
        (∑ p ∈ G, ∑ v ∈ X.filter (fun v => p ∣ v), w v * β (v/p))| ≤
        (1/2 : ℝ) * ∑ v ∈ X.filter (fun v => 0 < s v), |w v * V v|)) := by
  classical
  intro P G H hdis hP hG hH V R r s β
  have hsub (v : ℕ) : G.filter (fun p => p^2 ∣ v) ⊆ R v := by
    intro p hp
    obtain ⟨hp,h⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hp,dvd_trans (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)) h⟩
  have hsr (v : ℕ) : s v ≤ r v := Nat.cast_le.mpr (card_le_card (hsub v))
  have hs0 (v : ℕ) : 0 ≤ s v := Nat.cast_nonneg _
  have hr0 (v : ℕ) : 0 ≤ r v := Nat.cast_nonneg _
  have main (v : ℕ) (hv : 0 < v) :
      (∑ p ∈ R v, β (v/p)) =
        V v * ((if 0 < r v then 1 else 0) - s v / (r v * (r v+1))) := by
    by_cases hr : 0 < r v
    · have h₁ : r v ≠ 0 := hr.ne'
      have h₂ : r v+1 ≠ 0 := by positivity
      have hpoint (p : ℕ) (hp : p ∈ R v) : β (v/p) = V v / r v -
          (if p^2 ∣ v then V v/(r v*(r v+1)) else 0) := by
        obtain ⟨hg,hd⟩ := mem_filter.mp hp
        have hpr := hG _ hg
        have he : H (v/p) = H v := by
          have hx := hH p hg (v/p) (Nat.div_pos (Nat.le_of_dvd hv hd) hpr.pos)
          rwa [Nat.mul_div_cancel' hd,eq_comm] at hx
        have hv' : V (v/p) = V v := by
          have hh : (∀ q ∈ P, ¬ q ∣ v/p) ↔ (∀ q ∈ P, ¬q ∣ v) := by
            apply forall_congr'
            intro q
            apply forall_congr'
            intro hq
            exact not_congr (removes hpr (hP q hq) hd
              (fun he => disjoint_left.mp hdis hq (he.symm ▸ hg)))
          simp only [V,he,hh]
        have hq (q : ℕ) (hq : q ∈ G) (hne : q ≠ p) :=
          removes hpr (hG q hq) hd hne
        unfold β
        rw [hv']
        by_cases hs : p^2 ∣ v
        · have he' : R (v/p) = R v := by
            ext q
            rw [show R (v/p) = G.filter (fun q => q ∣ v/p) by rfl,mem_filter]
            change _ ↔ q ∈ G.filter (fun q => q ∣ v)
            rw [mem_filter]
            apply and_congr_right
            intro h
            by_cases hne : q = p
            · subst q; exact iff_of_true ((twice hpr hd).mpr hs) hd
            exact hq _ h hne
          have hrr : r (v/p) = r v := by unfold r; rw [he']
          rw [ite_eq_left hs,hrr]
          field_simp
          ring
        · have he' : R (v/p) = (R v).erase p := by
            ext q
            simp only [R,mem_filter,mem_erase]
            by_cases heq : q = p
            · subst q; simp [twice hpr hd,hs]
            constructor
            · exact fun h => ⟨heq,h.1,(hq q h.1 heq).mp h.2⟩
            · exact fun h => ⟨h.2.1,(hq q h.2.1 heq).mpr h.2.2⟩
          have hrr : 1+r (v/p) = r v := by
            unfold r
            rw [he',add_comm]
            exact_mod_cast card_erase_add_one hp
          rw [ite_eq_right hs,hrr,sub_zero]
      have hf : (R v).filter (fun p => p^2 ∣ v) = G.filter (fun p => p^2 ∣ v) := by
        ext p
        rw [mem_filter]
        exact ⟨fun h => mem_filter.mpr ⟨(mem_filter.mp h.1).1,h.2⟩,
          fun h => ⟨hsub v h,(mem_filter.mp h).2⟩⟩
      rw [sum_congr rfl hpoint,sum_sub_distrib,← sum_filter,hf,sum_const,sum_const,
        nsmul_eq_mul,nsmul_eq_mul,ite_eq_left hr]
      change r v * (V v / r v) - s v * (V v / (r v * (r v + 1))) = _
      field_simp
    · have hz : r v = 0 := le_antisymm (le_of_not_gt hr) (hr0 v)
      have hR : R v = ∅ := card_eq_zero.mp (by unfold r at hz; exact_mod_cast hz)
      rw [hR,sum_empty,hz]
      simp
  refine ⟨main,?_⟩
  intro X w hX
  have hid : (∑ p ∈ G, ∑ v ∈ X.filter (fun v => p ∣ v), w v * β (v/p)) =
      ∑ v ∈ X, w v * (∑ p ∈ R v, β (v/p)) := by
    simp only [R,sum_filter,mul_sum,mul_ite,mul_zero]
    rw [sum_comm]
  rw [hid,sum_filter,← sum_sub_distrib,sum_filter]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  rw [mul_sum]
  apply sum_le_sum
  intro v hv
  rw [main v (hX v hv)]
  have he : (if 0 < r v then w v*V v else 0) -
      w v * (V v * ((if 0 < r v then 1 else 0) - s v / (r v * (r v+1)))) =
      w v * V v * (s v / (r v * (r v+1))) := by split <;> ring
  rw [he,abs_mul,abs_of_nonneg (div_nonneg (hs0 v)
    (mul_nonneg (hr0 v) (add_nonneg (hr0 v) zero_le_one)))]
  by_cases hs : 0 < s v
  · rw [ite_eq_left hs,mul_comm (1/2:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have hr : 0 < r v := hs.trans_le (hsr v)
    have hr1 : 1 ≤ r v := by
      have hn : 0 < (R v).card := by unfold r at hr; exact_mod_cast hr
      unfold r
      exact_mod_cast (show 1 ≤ (R v).card from hn)
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hsr v]
  · have hz := le_antisymm (le_of_not_gt hs) (hs0 v)
    rw [ite_eq_right hs,hz,zero_div,mul_zero,mul_zero]
