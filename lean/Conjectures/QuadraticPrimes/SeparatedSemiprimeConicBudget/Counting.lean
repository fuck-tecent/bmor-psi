import Conjectures.QuadraticPrimes.SeparatedSemiprimeConicBudget.MarkedSieve
import Conjectures.QuadraticPrimes.SeparatedSemiprimeConicBudget.RoughUpper

namespace Conjectures.QuadraticPrimes.SeparatedSemiprimeConicBudgetAux
open Finset Filter
open Conjectures.QuadraticPrimes.RedBHarmonicSemiprimeTotalMassAux
open scoped BigOperators Classical
noncomputable section

def separated (x z : ℕ) := (Ioc (x/2) x).filter fun k => ∃ p q : ℕ,
  p.Prime ∧ q.Prime ∧ 2*z < p ∧ p < q ∧ x/(Nat.log 2 (2+x))^2 < q-p ∧ 4*k^2+1 = p*q

private theorem small_cutoff : ∀ᶠ x : ℕ in atTop,
    Nat.nthRoot 5 (x^2) < ⌊(x:ℝ)^conicAlpha⌋₊ := by
  have hc := tendsto_natCast_atTop_atTop (R := ℝ)
  have ht := (tendsto_rpow_atTop (by norm_num [conicAlpha] : 0 < conicAlpha - 2/5)).comp hc
  filter_upwards [eventually_ge_atTop (1:ℕ),ht.eventually_ge_atTop 2] with x hx ht
  have hx1 : (1:ℝ) ≤ x := by exact_mod_cast hx
  have h0 : 0 < (x:ℝ) := zero_lt_one.trans_le hx1
  let a := Nat.nthRoot 5 (x^2)
  have ha : a^5 ≤ x^2 := (Nat.le_nthRoot_iff (by decide)).mp le_rfl
  have har : (a:ℝ) ≤ (x:ℝ)^(2/5:ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (by positivity)
    rw [← Real.rpow_mul_natCast h0.le,show (2/5:ℝ)*(5:ℕ) = (2:ℕ) by norm_num,Real.rpow_natCast]
    exact_mod_cast ha
  apply Nat.le_floor
  rw [Nat.cast_succ,← sub_add_cancel conicAlpha (2/5),Real.rpow_add h0]
  have h1 := Real.one_le_rpow hx1 (show (0:ℝ) ≤ 2/5 by norm_num)
  have h2 := mul_le_mul_of_nonneg_right ht (Real.rpow_pos_of_pos h0 (2/5)).le
  change 2*(x:ℝ)^(2/5:ℝ) ≤ (x:ℝ)^(conicAlpha-2/5)*(x:ℝ)^(2/5:ℝ) at h2
  linarith only [h1,har,h2]

private theorem count_markers {x k : ℕ} (hx : 6 ≤ x) (hk : k ≤ x) :
    ((conicMarkers x).filter (· ∣ Fq k)).card ≤ 8 := by
  set T := (conicMarkers x).filter (· ∣ Fq k)
  let a := Nat.nthRoot 3 x + 1
  have ha : x < a^3 := (Nat.nthRoot_lt_iff (by decide)).mp (Nat.lt_succ_self _)
  have Tsub : T ⊆ (Fq k).primeFactors := by
    intro p hp
    obtain ⟨hm,hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hm).2.1,hd,(Fq_pos k).ne'⟩
  have Hprod := Nat.le_of_dvd (Fq_pos k)
    ((Finset.prod_dvd_prod_of_subset T (Fq k).primeFactors id Tsub).trans (Nat.prod_primeFactors_dvd _))
  have Hmin : a^T.card ≤ T.prod id := by
    apply Finset.pow_card_le_prod
    intro p hp
    have h1 := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
    have h2 := (Nat.floor_lt (by positivity : 0 ≤ (x:ℝ)^conicBeta)).mp h1
    have hx1 : (1:ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
    have h3 := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [conicBeta] : (1/3:ℝ) ≤ conicBeta)
    have h4 := pow_lt_pow_left₀ (h3.trans_lt h2) (by positivity : 0 ≤ (x:ℝ)^(1/3:ℝ)) (by decide : 3 ≠ 0)
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _),show (1/3:ℝ)*(3:ℕ)=1 by norm_num,Real.rpow_one] at h4
    apply (Nat.nthRoot_lt_iff (by decide : 3 ≠ 0)).mpr
    exact_mod_cast h4
  by_contra! hh
  have H := (Nat.pow_le_pow_right (show 0 < a by dsimp [a]; omega) (show 9 ≤ T.card by omega)).trans (Hmin.trans Hprod)
  have hl : x^3 < a^9 := by
    have h := Nat.pow_lt_pow_left ha (by decide : 3 ≠ 0)
    simpa only [← pow_mul] using h
  have hF : Fq k ≤ 4*x^2+1 := by dsimp [Fq]; gcongr
  have hX : 4*x^2+1 ≤ x^3 := by
    have h := Nat.mul_le_mul_right (x^2) hx
    nlinarith only [h,show 1 ≤ x^2 by exact Nat.one_le_pow 2 x (by omega)]
  exact (not_lt_of_ge (H.trans (hF.trans hX))) hl

private theorem fifth_root_le_cube {x z : ℕ} (hz : 4*x^2+1 ≤ z^3) :
    Nat.nthRoot 5 (x^2) ≤ z := by
  set a := Nat.nthRoot 5 (x^2)
  by_cases ha : a=0
  · simp [ha]
  have h5 : a^5 ≤ x^2 := (Nat.le_nthRoot_iff (by decide)).mp le_rfl
  have h3 := Nat.pow_le_pow_right (Nat.pos_of_ne_zero ha) (by decide : 3 ≤ 5)
  exact le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (Nat.zero_le _) (h3.trans (h5.trans (by omega)))

/-- A marker divides neither prime in a separated product, so all marked values lie in the complement. -/
theorem marked_complement : ∀ᶠ x : ℕ in atTop, ∀ z : ℕ, 4*x^2+1 ≤ z^3 →
    markedTally x ≤ 8 * (((roughSet x).card:ℝ) - ((separated x z).card:ℝ)) := by
  filter_upwards [small_cutoff,eventually_ge_atTop (6:ℕ)] with x hsmall hx
  intro z hz
  have hz0 := fifth_root_le_cube hz
  have hsub : separated x z ⊆ roughSet x := by
    intro k h
    obtain ⟨hk,p,q,hp,hq,hzp,hpq,_,he⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨hk,?_⟩
    rw [he]
    have hpp := Nat.minFac_prime (show p*q ≠ 1 by have := hp.two_le; have := hq.two_le; nlinarith)
    rcases hpp.dvd_mul.mp (Nat.minFac_dvd (p*q)) with hd | hd
    · have heq := (hp.dvd_iff_eq hpp.ne_one).mp hd
      omega
    · have heq := (hq.dvd_iff_eq hpp.ne_one).mp hd
      omega
  let G := roughSet x \ separated x z
  have hG : G ⊆ Ioc (x/2) x := fun k hk => (mem_filter.mp (mem_sdiff.mp hk).1).1
  have hs : markedTally x ≤ ∑ k ∈ Ioc (x/2) x, if k ∈ G then (8:ℝ) else 0 := by
    apply sum_le_sum
    intro k hk
    by_cases hr : ∀ p : ℕ, p.Prime → p ∣ Fq k → ⌊(x:ℝ)^conicAlpha⌋₊ ≤ p
    · rw [ite_eq_left hr]
      by_cases ht : ((conicMarkers x).filter (· ∣ Fq k)).Nonempty
      · obtain ⟨r,hr'⟩ := ht
        obtain ⟨hm,hd⟩ := mem_filter.mp hr'
        have hpr := (mem_filter.mp hm).2.1
        have hlast := (mem_Ioc.mp (mem_filter.mp hm).1).2
        have hx1 : (1:ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
        have hpow := pow_le_pow_left₀ (Nat.cast_nonneg r) ((Nat.cast_le.mpr hlast).trans (Nat.floor_le (by positivity))) 3
        rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)] at hpow
        have h3 := hpow.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [conicGamma] : conicGamma * (3:ℕ) ≤ (2:ℕ)))
        rw [Real.rpow_natCast] at h3
        have hr3 : r^3 ≤ x^2 := by exact_mod_cast h3
        have hrz : r ≤ z := le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (Nat.zero_le _) (hr3.trans (by omega))
        have hg : k ∈ G := by
          refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hk,?_⟩,?_⟩
          · have hk1 := (mem_Ioc.mp hk).1
            have hne : Fq k ≠ 1 := by
              have hkpos : 0 < k := by omega
              dsimp [Fq]; nlinarith [Nat.one_le_pow 2 k hkpos]
            exact hsmall.trans_le (hr _ (Nat.minFac_prime hne) (Nat.minFac_dvd _))
          · rintro hb
            obtain ⟨_,p,q,hp,hq,hzp,hpq,_,he⟩ := mem_filter.mp hb
            change r ∣ 4*k^2+1 at hd
            rw [he] at hd
            rcases hpr.dvd_mul.mp hd with h | h
            · have hh := (hp.dvd_iff_eq hpr.ne_one).mp h; omega
            · have hh := (hq.dvd_iff_eq hpr.ne_one).mp h; omega
        rw [ite_eq_left hg]
        exact_mod_cast count_markers hx (mem_Ioc.mp hk).2
      · rw [Finset.not_nonempty_iff_eq_empty.mp ht]
        simp only [card_empty,Nat.cast_zero]
        split_ifs <;> norm_num
    · rw [ite_eq_right hr]; split_ifs <;> norm_num
  have hgcard : G.card = (roughSet x).card - (separated x z).card := card_sdiff_of_subset hsub
  rw [← Finset.sum_filter] at hs
  have hfilter : ((Ioc (x/2) x).filter fun k => k ∈ G) = G := by ext k; simp only [mem_filter]; exact and_iff_right_of_imp (fun h => hG h)
  rw [hfilter,Finset.sum_const,nsmul_eq_mul,hgcard,Nat.cast_sub (card_le_card hsub),mul_comm] at hs
  exact hs

end
end Conjectures.QuadraticPrimes.SeparatedSemiprimeConicBudgetAux
