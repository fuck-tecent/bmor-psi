import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispS1Sum

open Finset SwitchSqrt
open scoped Classical ComplexConjugate

namespace TwinSwitch.Disp

noncomputable section

def s1LocalDensity (q r s : ℕ) : ℝ :=
  let w := Nat.lcm (q*r) (q*s)
  (q.totient : ℝ) * w.totient / ((w : ℝ) * ((q*r).totient : ℝ) * ((q*s).totient : ℝ))

/-- The exact factor in the first dispersion mean, even on pairs with
a common factor, is bounded by the reciprocal product times a totient ratio. -/
theorem s1LocalDensity_le (q r s : ℕ) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s) :
    s1LocalDensity q r s ≤ (2 * Real.log (Nat.gcd r s : ℝ) + 1) / (q*r*s : ℕ) := by
  let a := q*r
  let b := q*s
  let w := Nat.lcm a b
  let g := Nat.gcd r s
  have ha : 0 < a := Nat.mul_pos hq hr
  have hb : 0 < b := Nat.mul_pos hq hs
  have hw : 0 < w := Nat.lcm_pos ha hb
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hr
  have hgd : a.gcd b ∣ w := (Nat.gcd_dvd_left a b).trans (Nat.dvd_lcm_left a b)
  have hprod : a.gcd b * w = a*b := Nat.gcd_mul_lcm a b
  have hφ0 := Nat.totient_gcd_mul_totient_mul a b
  rw [← hprod, Nat.totient_mul_of_dvd hgd] at hφ0
  have hG : a.gcd b = q*g := Nat.gcd_mul_left _ _ _
  have hφN : (q*g).totient * w.totient = a.totient*b.totient := by
    have hGpos : 0 < a.gcd b := Nat.gcd_pos_of_pos_left _ ha
    rw [← hG]
    apply Nat.eq_of_mul_eq_mul_left hGpos
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hφ0
  have hφ : ((q*g).totient : ℝ) * w.totient = (a.totient : ℝ) * b.totient := by exact_mod_cast hφN
  have hwg : w*g = q*r*s := by
    apply Nat.eq_of_mul_eq_mul_left hq
    rw [hG] at hprod
    exact (show q * (w*g) = q*g*w by ring).trans (hprod.trans (by unfold a b; ring))
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have hφq : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hφg : (0 : ℝ) < g.totient := by exact_mod_cast Nat.totient_pos.mpr hg
  have hφqg : (0 : ℝ) < (q*g).totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hq hg)
  have hφw : (0 : ℝ) < w.totient := by exact_mod_cast Nat.totient_pos.mpr hw
  have hφge : (q.totient : ℝ) * g.totient ≤ (q*g).totient := by
    exact_mod_cast Nat.totient_super_multiplicative q g
  calc
    _ = (q.totient : ℝ) / ((w : ℝ) * (q*g).totient) := by
      change ((q.totient : ℝ) * w.totient) / ((w : ℝ) * a.totient * b.totient) = _
      rw [mul_assoc (w : ℝ), ← hφ]
      field_simp
    _ ≤ (q.totient : ℝ) / ((w : ℝ) * ((q.totient : ℝ) * g.totient)) := by
      apply div_le_div_of_nonneg_left hφq.le (mul_pos hwR (mul_pos hφq hφg))
      gcongr
    _ = ((g : ℝ) / g.totient) / (q*r*s : ℕ) := by
      rw [← hwg]
      push_cast
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (div_totient_le_two_log_add_one g hg) (Nat.cast_nonneg _)

lemma card_multiples_Icc (B p : ℕ) (hp : 0 < p) :
    ((Icc 1 B).filter (fun n => p ∣ n)).card = B / p := by
  let j : ℕ ↪ ℕ := ⟨fun n => p*n, fun a b h => Nat.eq_of_mul_eq_mul_left hp h⟩
  have hEq : (Icc 1 B).filter (fun n => p ∣ n) = (Icc 1 (B/p)).map j := by
    ext n
    simp only [mem_filter, mem_Icc, mem_map]
    constructor
    · rintro ⟨⟨hn0, hnB⟩, ⟨t, rfl⟩⟩
      have ht : 1 ≤ t := by
        by_contra h
        have hz : t = 0 := by omega
        simp [hz] at hn0
      exact ⟨t, ⟨ht, (Nat.le_div_iff_mul_le hp).mpr (by simpa [mul_comm] using hnB)⟩, rfl⟩
    · rintro ⟨t, ⟨ht, htB⟩, rfl⟩
      change (1 ≤ p*t ∧ p*t ≤ B) ∧ p ∣ p*t
      exact ⟨⟨Nat.mul_pos hp ht, by simpa [mul_comm] using (Nat.le_div_iff_mul_le hp).mp htB⟩,
        dvd_mul_right p t⟩
  rw [hEq, card_map]
  simp [Nat.card_Icc]

/-- Pairs of rough integers below T with a common factor are sparse. -/
lemma card_rough_bad_pairs_le (S : Finset ℕ) (W T : ℕ) (hW : 2 ≤ W)
    (hS : S ⊆ Icc 1 T) (hRough : ∀ n ∈ S, ∀ p, p.Prime → p ∣ n → W ≤ p) :
    (((S ×ˢ S).filter fun z => ¬ Nat.Coprime z.1 z.2).card : ℝ) ≤
      (T : ℝ) ^ 2 / ((W - 1 : ℕ) : ℝ) := by
  let D := (S ×ˢ S).filter fun z => ¬ Nat.Coprime z.1 z.2
  let U (p : ℕ) := S.filter (fun n => p ∣ n)
  let P := Icc W T
  have hCover : D ⊆ P.biUnion (fun p => U p ×ˢ U p) := by
    intro z hz
    obtain ⟨hzS, hzC⟩ := mem_filter.mp hz
    obtain ⟨hz1, hz2⟩ := mem_product.mp hzS
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show z.1.gcd z.2 ≠ 1 from hzC)
    have hd1 := hpd.trans (Nat.gcd_dvd_left _ _)
    have hd2 := hpd.trans (Nat.gcd_dvd_right _ _)
    have hpW := hRough z.1 hz1 p hp hd1
    have hpT := (Nat.le_of_dvd (mem_Icc.mp (hS hz1)).1 hd1).trans (mem_Icc.mp (hS hz1)).2
    exact mem_biUnion.mpr ⟨p, mem_Icc.mpr ⟨hpW, hpT⟩,
      mem_product.mpr ⟨mem_filter.mpr ⟨hz1, hd1⟩, mem_filter.mpr ⟨hz2, hd2⟩⟩⟩
  have hcardM (p : ℕ) (hp : p ∈ P) : (U p).card ≤ T / p := by
    rw [← card_multiples_Icc T p (by have := (mem_Icc.mp hp).1; omega)]
    exact card_le_card (fun n hn => mem_filter.mpr ⟨hS (mem_filter.mp hn).1, (mem_filter.mp hn).2⟩)
  have hcoverN : D.card ≤ ∑ p ∈ P, (U p).card * (U p).card := by
    refine (card_le_card hCover).trans ?_
    simpa only [card_product] using (Finset.card_biUnion_le (s := P) (t := fun p => U p ×ˢ U p))
  have hcoverR : (D.card : ℝ) ≤ ∑ p ∈ P, ((U p).card : ℝ) * (U p).card := by
    exact_mod_cast hcoverN
  have hPQ : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / ((W - 1 : ℕ) : ℝ) := by
    by_cases hWT : W ≤ T
    · have hIt : P = Ico W (T+1) := by ext p; simp [P]
      rw [hIt]
      let F (p : ℕ) : ℝ := (1 : ℝ) / ((p - 1 : ℕ) : ℝ)
      calc
        _ ≤ ∑ p ∈ Ico W (T+1), (F p - F (p+1)) := by
          apply sum_le_sum
          intro p hp
          have hp2 : 2 ≤ p := hW.trans (mem_Ico.mp hp).1
          have hpR : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
          have hp0 : (0 : ℝ) < p := by linarith
          unfold F
          rw [Nat.add_sub_cancel, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
          calc
            _ = ((1 : ℝ) / p) / p := by rw [pow_two, div_div]
            _ ≤ ((1 : ℝ) / ((p : ℝ) - 1)) / p := by
              exact div_le_div_of_nonneg_right (one_div_le_one_div_of_le (sub_pos.mpr hpR) (by linarith)) hp0.le
            _ = _ := by
              field_simp [hp0.ne', (sub_pos.mpr hpR).ne']; ring
        _ = F W - F (T+1) := by
          simpa only [neg_sub_neg] using sum_Ico_sub (fun p => -F p) (show W ≤ T+1 by omega)
        _ ≤ _ := sub_le_self _ (by unfold F; positivity)
    · have hEmpty : P = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro p hp
        exact hWT ((mem_Icc.mp hp).1.trans (mem_Icc.mp hp).2)
      rw [hEmpty, sum_empty]
      positivity
  change (D.card : ℝ) ≤ _
  calc
    _ ≤ ∑ p ∈ P, ((U p).card : ℝ) * (U p).card := hcoverR
    _ ≤ ∑ p ∈ P, (T : ℝ) ^ 2 * ((1 : ℝ) / (p : ℝ) ^ 2) := by
      apply sum_le_sum
      intro p hp
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by have := (mem_Icc.mp hp).1; omega)
      have hc : ((U p).card : ℝ) ≤ (T : ℝ) / p := by
        rw [le_div_iff₀ hp0]
        exact_mod_cast (Nat.le_div_iff_mul_le (by exact_mod_cast hp0)).mp (hcardM p hp)
      calc
        _ ≤ ((T : ℝ) / p) * ((T : ℝ) / p) := mul_le_mul hc hc (Nat.cast_nonneg _) (by positivity)
        _ = _ := by rw [div_mul_div_comm, ← pow_two, pow_two]; ring
    _ ≤ _ := by
      rw [← mul_sum, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hPQ (sq_nonneg _)


lemma norm_s1PairMean_eq (I : Finset ℕ) (L q r s M : ℕ) :
    ‖s1PairMean I L q r s M‖ =
      (M : ℝ) * ‖bumpHat 0‖ * s1LocalDensity q r s * ‖s1Energy I L q‖ := by
  let w := Nat.lcm (q*r) (q*s)
  have hloc : ((q.totient : ℂ) * w.totient /
      ((w : ℂ) * ((q*r).totient : ℂ) * ((q*s).totient : ℂ))) =
      (s1LocalDensity q r s : ℂ) := by
    unfold s1LocalDensity
    push_cast
    rfl
  have hp : 0 ≤ s1LocalDensity q r s := by unfold s1LocalDensity; positivity
  have hlo : ‖((q.totient : ℂ) * w.totient /
      ((w : ℂ) * ((q*r).totient : ℂ) * ((q*s).totient : ℂ)))‖ =
      s1LocalDensity q r s := by rw [hloc, Complex.norm_real, Real.norm_of_nonneg hp]
  dsimp only [w] at hlo
  unfold s1PairMean
  dsimp only
  simp only [norm_mul, Complex.norm_natCast, hlo]

/-- The complete contribution from noncoprime secondary moduli is small
relative to their roughness cutoff. -/
theorem norm_zeroOneFull_sub_fixedZero1_le (I T : Finset ℕ) (β : ℕ → ℂ)
    (Q M L R W : ℕ) (E : ℕ → ℝ) (B : ℝ)
    (hR : 1 ≤ R) (hW : 2 ≤ W) (hB : 0 ≤ B)
    (hT : T ⊆ Icc R (4*R)) (hβ : ∀ t ∈ T, ‖β t‖ ≤ B)
    (hRough : ∀ n ∈ T, ∀ p, p.Prime → p ∣ n → W ≤ p)
    (hE : ∀ q ∈ ETwo.qWindow Q, ‖s1Energy I L q‖ ≤ E q) :
    ‖zeroOneFull I T β Q M L - fixedZero1 I T β Q M L‖ ≤
      (16 * (M : ℝ) * ‖bumpHat 0‖ * B^2 * (2*Real.log ((4*R : ℕ) : ℝ)+1) /
        ((W-1 : ℕ) : ℝ)) * ∑ q ∈ ETwo.qWindow Q, E q / (q : ℝ) := by
  have hT0 (t : ℕ) (ht : t ∈ T) : 0 < t := hR.trans (mem_Icc.mp (hT ht)).1
  have hT' : T ⊆ Icc 1 (4*R) := fun t ht =>
    mem_Icc.mpr ⟨hT0 t ht, (mem_Icc.mp (hT ht)).2⟩
  let Bad := (T ×ˢ T).filter fun p => ¬ Nat.Coprime p.1 p.2
  have hBad : (Bad.card : ℝ) ≤ ((4*R : ℕ) : ℝ)^2 / ((W-1 : ℕ) : ℝ) :=
    card_rough_bad_pairs_le T W (4*R) hW hT' hRough
  have hLogR : 0 ≤ Real.log ((4*R : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 4*R by omega))
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  rw [zeroOneFull_sub_fixedZero1 I T β Q M L hT0, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun q hq => ?_)
  have hq0 : 0 < q := (mem_Icc.mp (mem_filter.mp hq).1).1
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have hEnn := (norm_nonneg _).trans (hE q hq)
  have hbump : ‖bumpC ((q : ℝ)/Q)‖ ≤ 1 := by
    rw [bumpC, Complex.norm_real, Real.norm_of_nonneg (bumpFun_nonneg _)]
    exact bumpFun_le_one _
  let f (p : ℕ × ℕ) := β p.1 * conj (β p.2) * s1PairMean I L q p.1 p.2 M
  let A := (M : ℝ) * ‖bumpHat 0‖ * B^2 * (2*Real.log ((4*R : ℕ) : ℝ)+1) /
    ((q : ℝ) * (R : ℝ)^2) * E q
  have hAnn : 0 ≤ A := by unfold A; positivity
  have hfEq : (∑ r ∈ T, ∑ s ∈ T, if Nat.Coprime r s then 0 else f (r,s)) =
      ∑ p ∈ Bad, f p := by
    unfold Bad
    rw [sum_filter, sum_product]
    apply sum_congr rfl
    intro r _
    apply sum_congr rfl
    intro s _
    by_cases h : Nat.Coprime r s <;> simp [h]
  have hf (p : ℕ × ℕ) (hp : p ∈ Bad) : ‖f p‖ ≤ A := by
    obtain ⟨hpT, _⟩ := mem_filter.mp hp
    obtain ⟨hr, hs⟩ := mem_product.mp hpT
    have hr0 := hT0 p.1 hr
    have hs0 := hT0 p.2 hs
    have hg := Nat.gcd_pos_of_pos_left p.2 hr0
    have hgT := (Nat.le_of_dvd hr0 (Nat.gcd_dvd_left p.1 p.2)).trans (mem_Icc.mp (hT hr)).2
    have hlog := Real.log_le_log (by exact_mod_cast hg : (0 : ℝ) < p.1.gcd p.2)
      (by exact_mod_cast hgT : (p.1.gcd p.2 : ℝ) ≤ ((4*R : ℕ) : ℝ))
    have hrd : (R : ℝ) ≤ p.1 := by exact_mod_cast (mem_Icc.mp (hT hr)).1
    have hsd : (R : ℝ) ≤ p.2 := by exact_mod_cast (mem_Icc.mp (hT hs)).1
    have hD : (q : ℝ) * (R : ℝ)^2 ≤ ((q*p.1*p.2 : ℕ) : ℝ) := by
      push_cast
      rw [pow_two, mul_assoc]
      gcongr
    have hloc : s1LocalDensity q p.1 p.2 ≤
        (2*Real.log ((4*R : ℕ) : ℝ)+1)/((q : ℝ)*(R : ℝ)^2) := by
      apply (s1LocalDensity_le q p.1 p.2 hq0 hr0 hs0).trans
      have hlog' : 2*Real.log (p.1.gcd p.2 : ℝ)+1 ≤ 2*Real.log ((4*R : ℕ) : ℝ)+1 := by linarith
      apply (div_le_div_of_nonneg_right hlog' (Nat.cast_nonneg _)).trans
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hD
    have hloc0 : 0 ≤ s1LocalDensity q p.1 p.2 := by unfold s1LocalDensity; positivity
    have hf1 : ‖β p.1‖ * ‖β p.2‖ ≤ B^2 := by
      rw [pow_two]
      exact mul_le_mul (hβ _ hr) (hβ _ hs) (norm_nonneg _) hB
    unfold f
    rw [norm_mul, norm_mul, Complex.norm_conj, norm_s1PairMean_eq]
    calc
      _ ≤ B^2 * ((M : ℝ) * ‖bumpHat 0‖ *
          ((2*Real.log ((4*R : ℕ) : ℝ)+1)/((q : ℝ)*(R : ℝ)^2)) * E q) := by
        gcongr
        exact hE q hq
      _ = _ := by unfold A; ring
  change ‖bumpC ((q : ℝ) / Q) * (∑ r ∈ T, ∑ s ∈ T, if Nat.Coprime r s then 0 else f (r,s))‖ ≤ _
  rw [hfEq, norm_mul]
  apply (mul_le_mul_of_nonneg_right hbump (norm_nonneg _)).trans
  rw [one_mul]
  calc
    _ ≤ ∑ _p ∈ Bad, A := (norm_sum_le _ _).trans (sum_le_sum hf)
    _ = (Bad.card : ℝ) * A := by simp
    _ ≤ (((4*R : ℕ) : ℝ)^2 / ((W-1 : ℕ) : ℝ)) * A := mul_le_mul_of_nonneg_right hBad hAnn
    _ = _ := by
      unfold A
      push_cast
      have hrne : (R : ℝ) ≠ 0 := hR0.ne'
      field_simp [hrne]; ring

end

end TwinSwitch.Disp
