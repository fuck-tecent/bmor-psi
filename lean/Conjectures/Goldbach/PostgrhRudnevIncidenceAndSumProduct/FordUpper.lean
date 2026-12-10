import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.FordArithmetic
import Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.FordPrimeBlocks

namespace Conjectures.Goldbach.Ford

open Finset

/-- A squarefree factor with a divisor in the scaled half-open interval. -/
noncomputable def squarefreeWindow (X y f : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 X).filter (fun a => Squarefree a ∧ ∃ e : ℕ, e ∣ a ∧ y < f*e ∧ f*e ≤ 2*y)

private theorem square_tail {B : ℕ} (hB : 0 < B) (X : ℕ) :
    ((∑ b ∈ Ioc B (max B X), X / b^2 : ℕ) : ℝ) ≤ (X:ℝ)/B := by
  push_cast
  have hpt (b : ℕ) (hb : b ∈ Ioc B (max B X)) :
      ((X/b^2 : ℕ):ℝ) ≤ (X:ℝ) * ((b:ℝ)^2)⁻¹ := by
    have hb' : 0 < b := hB.trans (mem_Ioc.mp hb).1
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self X (b^2)
  calc
    _ ≤ ∑ b ∈ Ioc B (max B X), (X:ℝ) * ((b:ℝ)^2)⁻¹ := sum_le_sum hpt
    _ = _ := (mul_sum _ _ _).symm
    _ ≤ (X:ℝ) * ((B:ℝ)⁻¹ - ((max B X:ℕ):ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left (sum_Ioc_inv_sq_le_sub hB.ne' (le_max_left _ _)) (Nat.cast_nonneg _)
    _ ≤ _ := by rw [div_eq_mul_inv]; gcongr; exact sub_le_self _ (by positivity)

/-- Reduce the upper bound to squarefree counts. Squares with root above B cost at most X/B. -/
theorem divisorInterval_squarefree_upper (X y B : ℕ) (hB : 0 < B) :
    ((divisorInterval X y).card : ℝ) ≤
      (∑ b ∈ Icc 1 B, ∑ f ∈ (b^2).divisors, ((squarefreeWindow (X/b^2) y f).card : ℝ)) + (X:ℝ)/B := by
  classical
  let small (b f : ℕ) := (squarefreeWindow (X/b^2) y f).image (fun a => b^2*a)
  let large (b : ℕ) := (Ioc 0 X).filter (fun n => b^2 ∣ n)
  let S := (Icc 1 B).biUnion (fun b => (b^2).divisors.biUnion (small b))
  let L := (Ioc B (max B X)).biUnion large
  have cover : divisorInterval X y ⊆ S ∪ L := by
    intro n hn
    obtain ⟨hh, d, hd, hdn⟩ := mem_divisorInterval.mp hn
    obtain ⟨hn0, hnX⟩ := mem_Icc.mp hh
    obtain ⟨a, b, ha, hb, he, hsf⟩ := Nat.sq_mul_squarefree_of_pos hn0
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hd
    by_cases hbB : b ≤ B
    · apply mem_union_left
      apply mem_biUnion.mpr
      refine ⟨b, mem_Icc.mpr ⟨hb, hbB⟩, ?_⟩
      obtain ⟨f, e, hf, hed, hfe⟩ := exists_dvd_and_dvd_of_dvd_mul (he.symm ▸ hdn)
      apply mem_biUnion.mpr
      refine ⟨f, Nat.mem_divisors.mpr ⟨hf, pow_ne_zero _ hb.ne'⟩, ?_⟩
      apply mem_image.mpr
      refine ⟨a, mem_filter.mpr ⟨mem_Icc.mpr ⟨ha, ?_⟩, hsf, e, hed, ?_, ?_⟩, he⟩
      · apply (Nat.le_div_iff_mul_le (pow_pos hb 2)).mpr
        simpa only [Nat.mul_comm a, he] using hnX
      · simpa only [← hfe] using hlo
      · simpa only [← hfe] using hhi
    · apply mem_union_right
      have hbn : b^2 ∣ n := ⟨a, he.symm⟩
      have hbn' : b ∣ n := (dvd_pow_self b (by decide : 2 ≠ 0)).trans hbn
      exact mem_biUnion.mpr ⟨b, mem_Ioc.mpr
        ⟨Nat.lt_of_not_ge hbB, ((Nat.le_of_dvd hn0 hbn').trans hnX).trans (le_max_right _ _)⟩,
        mem_filter.mpr ⟨mem_Ioc.mpr ⟨hn0, hnX⟩, hbn⟩⟩
  have hsmall : S.card ≤ ∑ b ∈ Icc 1 B, ∑ f ∈ (b^2).divisors, (squarefreeWindow (X/b^2) y f).card := by
    apply (card_biUnion_le (s := Icc 1 B) (t := fun b => (b^2).divisors.biUnion (small b))).trans
    apply sum_le_sum
    intro b _
    exact (card_biUnion_le (s := (b^2).divisors) (t := small b)).trans
      (sum_le_sum (fun f _ => card_image_le))
  have hlarge : L.card ≤ ∑ b ∈ Ioc B (max B X), X/b^2 := by
    apply (card_biUnion_le (s := Ioc B (max B X)) (t := large)).trans
    exact sum_le_sum (fun b _ => (Nat.Ioc_filter_dvd_card_eq_div X (b^2)).le)
  have hnat := (card_le_card cover).trans ((card_union_le S L).trans (Nat.add_le_add hsmall hlarge))
  have hreal := (Nat.cast_le (α := ℝ)).mpr hnat
  push_cast at hreal
  apply hreal.trans
  apply add_le_add le_rfl
  simpa only [Nat.cast_sum] using square_tail hB X

private theorem square_divisor_triple {b f : ℕ} (hb : 0 < b) (hf : f ∈ (b^2).divisors) :
    ∃ u v w : ℕ, 0 < u ∧ 0 < v ∧ 0 < w ∧ u*v*w = b ∧ u*v^2 = f := by
  let g := f.gcd b
  let v := f/g
  let w := b/g
  have hf0 := Nat.pos_of_mem_divisors hf
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b hf0
  have hf' : g*v = f := Nat.mul_div_cancel' (Nat.gcd_dvd_left f b)
  have hb' : g*w = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right f b)
  have hvb : v ∣ b := by
    apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left (m := w)
    apply Nat.dvd_of_mul_dvd_mul_left hg
    rw [hf', ← Nat.mul_assoc, hb', ← pow_two]
    exact Nat.dvd_of_mem_divisors hf
  have hvg : v ∣ g := Nat.dvd_gcd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left f b)) hvb
  obtain ⟨u, hu⟩ := hvg
  have huv : u*v = g := by simpa only [Nat.mul_comm] using hu.symm
  have hpos : 0 < u*v := huv ▸ hg
  exact ⟨u, v, w, Nat.pos_of_ne_zero (fun h => by simp [h] at hpos),
    Nat.pos_of_ne_zero (fun h => by simp [h] at hpos),
    Nat.pos_of_ne_zero (fun h => by simp [h] at hb'; omega),
    by rw [huv, hb'], by rw [show u*v^2 = u*v*v by ring, huv, hf']⟩

private theorem inv_sq_sum_le_two (B : ℕ) : (∑ b ∈ Icc 1 B, ((b:ℝ)^2)⁻¹) ≤ 2 := by
  let n := max 1 B
  have h : Icc 1 B ⊆ insert 1 (Ioc 1 n) := by
    intro b hb
    obtain ⟨hl,hh⟩ := mem_Icc.mp hb
    by_cases he : b = 1
    · exact mem_insert.mpr (Or.inl he)
    · exact mem_insert_of_mem (mem_Ioc.mpr ⟨by omega, hh.trans (le_max_right _ _)⟩)
  have hu := sum_le_sum_of_subset_of_nonneg (f := fun b : ℕ => ((b:ℝ)^2)⁻¹) h (fun _ _ _ => by positivity)
  rw [sum_insert (by simp)] at hu
  have ht := sum_Ioc_inv_sq_le_sub (α := ℝ) (k := 1) (n := n) (by decide) (le_max_left _ _)
  simp only [Nat.cast_one, one_pow, inv_one] at hu ht
  linarith [show 0 ≤ (n:ℝ)⁻¹ by positivity]

/-- The squarefree reduction has a uniformly bounded total weight. -/
theorem sum_square_divisor_weights (B : ℕ) :
    ∑ b ∈ Icc 1 B, ((b^2).divisors.card : ℝ) / (b:ℝ)^2 ≤ 8 := by
  classical
  let S := Icc 1 B
  let triples := S ×ˢ (S ×ˢ S)
  let decode (z : ℕ × ℕ × ℕ) : Σ _b : ℕ, ℕ := ⟨z.1*z.2.1*z.2.2, z.1*z.2.1^2⟩
  let choices := S.sigma (fun b => (b^2).divisors)
  let wt (b : ℕ) : ℝ := ((b:ℝ)^2)⁻¹
  have hsub : choices ⊆ triples.image decode := by
    rintro ⟨b,f⟩ h
    obtain ⟨hb,hf⟩ := mem_sigma.mp h
    obtain ⟨hb0,hbB⟩ := mem_Icc.mp hb
    obtain ⟨u,v,w,hu,hv,hw,rfl,rfl⟩ := square_divisor_triple hb0 hf
    have h₁ : u ≤ u*v := by simpa using Nat.mul_le_mul_left u hv
    have h₂ : v ≤ u*v := by simpa using Nat.mul_le_mul_right v hu
    have h₃ : u*v ≤ u*v*w := by simpa using Nat.mul_le_mul_left (u*v) hw
    have h₄ : w ≤ u*v*w := by simpa using Nat.mul_le_mul_right w (Nat.mul_pos hu hv)
    exact mem_image.mpr ⟨(u,v,w), mem_product.mpr
      ⟨mem_Icc.mpr ⟨hu, (h₁.trans h₃).trans hbB⟩, mem_product.mpr
        ⟨mem_Icc.mpr ⟨hv, (h₂.trans h₃).trans hbB⟩, mem_Icc.mpr ⟨hw, h₄.trans hbB⟩⟩⟩, rfl⟩
  have hw (n : ℕ) : 0 ≤ wt n := by dsimp [wt]; positivity
  have hprod : ∑ z ∈ triples, wt (decode z).1 = (∑ i ∈ S, wt i)^3 := by
    have hmult (u v : ℕ) : wt (u*v) = wt u * wt v := by simp [wt, mul_pow, mul_comm]
    change (∑ z ∈ S ×ˢ (S ×ˢ S), wt (z.1*z.2.1*z.2.2)) = _
    rw [sum_product]
    simp only [sum_product, hmult, mul_assoc, ← mul_sum, ← sum_mul]
    ring
  calc
    _ = ∑ z ∈ choices, wt z.1 := by simp [choices, sum_sigma, S, wt, div_eq_mul_inv]
    _ ≤ ∑ z ∈ triples.image decode, wt z.1 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => hw z.1)
    _ ≤ ∑ z ∈ triples, wt (decode z).1 := sum_image_le_of_nonneg (fun z _ => hw z.1)
    _ = _ := hprod
    _ ≤ (2:ℝ)^3 := pow_le_pow_left₀ (sum_nonneg (fun i _ => hw i)) (inv_sq_sum_le_two B) 3
    _ = _ := by norm_num

/-- A common upper density for the scaled squarefree windows transfers with constant eight. -/
theorem divisorInterval_of_squarefree_density (X y B : ℕ) (hB : 0 < B) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ b ∈ Icc 1 B, ∀ f ∈ (b^2).divisors,
      ((squarefreeWindow (X/b^2) y f).card : ℝ) ≤ c * ((X/b^2 : ℕ) : ℝ)) :
    ((divisorInterval X y).card : ℝ) ≤ 8*c*X + (X:ℝ)/B := by
  apply (divisorInterval_squarefree_upper X y B hB).trans
  apply add_le_add _ le_rfl
  calc
    _ ≤ ∑ b ∈ Icc 1 B, (c*X) * (((b^2).divisors.card : ℝ)/(b:ℝ)^2) := by
      apply sum_le_sum
      intro b hb
      have hb' : 0 < b := (mem_Icc.mp hb).1
      have hdiv : ((X/b^2 : ℕ):ℝ) ≤ (X:ℝ)/(b:ℝ)^2 := by
        apply (le_div_iff₀ (by positivity)).mpr
        exact_mod_cast Nat.div_mul_le_self X (b^2)
      calc
        _ ≤ ∑ _f ∈ (b^2).divisors, c*((X:ℝ)/(b:ℝ)^2) :=
          sum_le_sum (fun f hf => (h b hb f hf).trans (mul_le_mul_of_nonneg_left hdiv hc))
        _ = _ := by simp; ring
    _ = _ := (mul_sum _ _ _).symm
    _ ≤ (c*X)*8 := mul_le_mul_of_nonneg_left (sum_square_divisor_weights B) (by positivity)
    _ = _ := by ring

open scoped Classical in
/-- Harmonic mass of primes selected by the divisor windows, as in Ford's upper-bound sieve. -/
theorem prime_mass_in_divisor_windows (a : ℕ) (P : Finset ℕ) {Y Z : ℝ}
    (hY : 0 < Y) (hZ : 1 < Z) (hp : ∀ p ∈ P, p.Prime ∧ Z ≤ p) :
    (∑ p ∈ P with Real.log (Y / (p:ℕ)) ∈ divisorWindows a, (p:ℝ)⁻¹) ≤
      16 * windowLength a / Real.log Z := by
  classical
  let l := Real.log 2
  have hl : 0 < l := Real.log_pos (by norm_num)
  have hz := Real.log_pos hZ
  let u := 4 * Real.log 4 / Real.log Z
  have hloc := (primeBlockBounds_of_support (m := ∑ p ∈ P, (p:ℝ)⁻¹) hZ hp le_rfl).2.2
  obtain ⟨D, _, _, hcover, hcard, _⟩ := divisor_window_packing a
  let center (d : ℕ) := Real.log Y - Real.log d
  let wt (t : ℝ) (p : ℕ) := if |Real.log p - t| ≤ l then (p:ℝ)⁻¹ else 0
  have hnon (t : ℝ) (p : ℕ) : 0 ≤ wt t p := by dsimp [wt]; split <;> positivity
  have hwt (t : ℝ) : ∑ p ∈ P, wt t p ≤ u := by simpa only [wt, l, sum_filter] using hloc t
  have pointwise (p : ℕ) (h : p ∈ P) :
      (if Real.log (Y / p) ∈ divisorWindows a then (p:ℝ)⁻¹ else 0) ≤
        ∑ d ∈ D, (wt (center d) p + wt (center d + l) p) := by
    split_ifs with hw
    · obtain ⟨d, hd, hmem⟩ := Set.mem_iUnion₂.mp (hcover hw)
      have hpp := (hp p h).1
      have hlow := hmem.1
      have hhi := hmem.2
      change Real.log d - 2*l ≤ Real.log (Y/p) at hlow
      change Real.log (Y/p) < Real.log d + l at hhi
      rw [Real.log_div hY.ne' (by exact_mod_cast hpp.ne_zero)] at hlow hhi
      apply le_trans _ (single_le_sum (fun d _ => add_nonneg (hnon (center d) p) (hnon (center d+l) p)) hd)
      by_cases hpd : Real.log p ≤ center d + l
      · have hm : |Real.log p - center d| ≤ l := by
          dsimp [center] at *
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have eq : wt (center d) p = (p:ℝ)⁻¹ := by simp [wt, hm]
        rw [eq]
        linarith [hnon (center d + l) p]
      · have hm : |Real.log p - (center d + l)| ≤ l := by
          dsimp [center] at *
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have eq : wt (center d + l) p = (p:ℝ)⁻¹ := by simp [wt, hm]
        rw [eq]
        linarith [hnon (center d) p]
    · exact sum_nonneg (fun d _ => add_nonneg (hnon _ _) (hnon _ _))
  have h4 : Real.log 4 = 2*l := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num [l]
  calc
    _ ≤ ∑ p ∈ P, ∑ d ∈ D, (wt (center d) p + wt (center d+l) p) := by
      rw [sum_filter]
      exact sum_le_sum pointwise
    _ = ∑ d ∈ D, ((∑ p ∈ P, wt (center d) p) + ∑ p ∈ P, wt (center d+l) p) := by
      rw [sum_comm]
      simp only [sum_add_distrib]
    _ ≤ ∑ _ ∈ D, (u+u) := sum_le_sum (fun d _ => add_le_add (hwt _) (hwt _))
    _ = (D.card*l)*16 / Real.log Z := by simp [u, h4]; ring
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [hcard]) hz.le

end Conjectures.Goldbach.Ford
