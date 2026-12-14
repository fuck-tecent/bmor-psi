import Mathlib
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibWTwoFactorCore
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.Dispersion.IncompleteKloosterman

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.EOneSmooth
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

section PartEOneAbel

open Finset

namespace TwinSwitch.Disp

/-- Summation by parts for complex weights, using a bound for each initial sum. -/
theorem norm_range_weighted_le (f w : ℕ → ℂ) (L : ℕ) (C : ℝ)
    (h : ∀ j ≤ L, ‖∑ i ∈ range j, f i‖ ≤ C) :
    ‖∑ i ∈ range L, w i * f i‖ ≤
      (‖w (L - 1)‖ + ∑ i ∈ range (L - 1), ‖w (i + 1) - w i‖) * C := by
  let S (j : ℕ) := ∑ i ∈ range j, f i
  have hw : (∑ i ∈ range L, w i * f i) =
      w (L - 1) * S L - ∑ i ∈ range (L - 1), (w (i + 1) - w i) * S (i + 1) := by
    simpa [S, smul_eq_mul] using (Finset.sum_range_by_parts w f (n := L))
  rw [hw]
  calc
    _ ≤ ‖w (L - 1) * S L‖ +
        ‖∑ i ∈ range (L - 1), (w (i + 1) - w i) * S (i + 1)‖ := norm_sub_le _ _
    _ ≤ ‖w (L - 1)‖ * C +
        ∑ i ∈ range (L - 1), ‖w (i + 1) - w i‖ * C := by
      refine add_le_add ?_ ((norm_sum_le _ _).trans (sum_le_sum ?_))
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (h L le_rfl) (norm_nonneg _)
      · intro i hi
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (h _ (by have := mem_range.mp hi; omega))
          (norm_nonneg _)
    _ = _ := by rw [add_mul, sum_mul]

/-- Reindex the positive odd multiples of an odd modulus by an arithmetic progression. -/
theorem sum_odd_multiples (B k : ℕ) (hk : 0 < k) (hko : Odd k) (F : ℕ → ℂ) :
    (∑ q ∈ (Icc 1 B).filter (fun q => Odd q ∧ k ∣ q), F q) =
      ∑ t ∈ range ((B / k + 1) / 2), F (k * (2 * t + 1)) := by
  classical
  symm
  refine sum_bij (fun t _ => k * (2 * t + 1)) ?_ ?_ ?_ ?_
  · intro t ht
    have ht' : 2 * t + 1 ≤ B / k := by have := mem_range.mp ht; omega
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hk (by omega), ?_⟩, ?_, dvd_mul_right k _⟩
    · simpa [mul_comm] using (Nat.le_div_iff_mul_le hk).mp ht'
    · exact hko.mul ⟨t, by omega⟩
  · intro t _ s _ hts
    have h : 2 * t + 1 = 2 * s + 1 := Nat.eq_of_mul_eq_mul_left hk hts
    omega
  · intro q hq
    obtain ⟨hq, hqo, ⟨m, rfl⟩⟩ := mem_filter.mp hq
    obtain ⟨t, ht⟩ := (Nat.odd_mul.mp hqo).2
    have hm : m ≤ B / k :=
      (Nat.le_div_iff_mul_le hk).mpr ((mul_comm m k).le.trans (mem_Icc.mp hq).2)
    refine ⟨t, mem_range.mpr (by omega), ?_⟩
    congr 1
    omega
  · intros
    rfl

/-- A Lipschitz bound controls the total discrete variation of a progression. -/
theorem progression_variation_le (W : ℕ → ℂ) (a d L B : ℕ) (U V : ℝ)
    (hV : 0 ≤ V) (hB : a + d * (L - 1) ≤ B)
    (hU : ∀ t ≤ B, ‖W t‖ ≤ U)
    (hW : ∀ j k, j ≤ k → k ≤ B → ‖W k - W j‖ ≤ V * ((k : ℝ) - j)) :
    ‖W (a + d * (L - 1))‖ +
      ∑ i ∈ range (L - 1), ‖W (a + d * (i + 1)) - W (a + d * i)‖ ≤ U + V * B := by
  apply add_le_add (hU _ hB)
  calc
    _ ≤ ∑ i ∈ range (L - 1), V * (d : ℝ) := by
      apply sum_le_sum
      intro i hi
      have hi' : i + 1 ≤ L - 1 := by have := mem_range.mp hi; omega
      have hs := hW (a + d * i) (a + d * (i + 1)) (by gcongr; omega)
        ((Nat.add_le_add_left (Nat.mul_le_mul_left d hi') a).trans hB)
      convert hs using 1
      push_cast
      ring
    _ = V * ((d * (L - 1) : ℕ) : ℝ) := by simp [mul_comm, mul_assoc]
    _ ≤ V * B := by
      gcongr
      exact (Nat.le_add_left _ _).trans hB

end TwinSwitch.Disp

end PartEOneAbel

section PartEOneKloost

open Finset

namespace TwinSwitch.Disp

noncomputable def inversePhase (p : ℕ) [NeZero p] (A : ℤ) (x : ℕ) : ℂ :=
  SwitchSqrt.eC ((A : ℝ) * (((x : ZMod p)⁻¹).val : ℝ) / (p : ℝ))

noncomputable def reciprocalBound (p : ℕ) : ℝ :=
  2 + 2 * Real.sqrt (p : ℝ) * (1 + 2 * (Real.log (p : ℝ) + 2))

/-- Weighted reciprocal sum on the positive odd multiples of one divisor.
The factor multiplying the reciprocal variable may be any unit. -/
theorem norm_odd_weighted_inverse_le
    {p B k r : ℕ} [NeZero p] (hp : p.Prime)
    (hp2 : 2 < p) (hBp : B < p) (hr : Nat.Coprime r p)
    (hk : 0 < k) (A : ℤ) (hA : Nat.Coprime A.natAbs p)
    (W : ℕ → ℂ) (U V : ℝ) (hV : 0 ≤ V)
    (hU : ∀ t ≤ B, ‖W t‖ ≤ U)
    (hW : ∀ j l, j ≤ l → l ≤ B → ‖W l - W j‖ ≤ V * ((l : ℝ) - j)) :
    ‖∑ q ∈ (Icc 1 B).filter (fun q => Odd q ∧ k ∣ q),
        W q * inversePhase p A (q * r)‖ ≤ (U + V * B) * reciprocalBound p := by
  classical
  have hU0 : 0 ≤ U := (norm_nonneg _).trans (hU 0 (Nat.zero_le _))
  have hC0 : 0 ≤ reciprocalBound p := by
    unfold reciprocalBound
    have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
    positivity
  by_cases hkb : k ≤ B
  swap
  · have hEmpty : (Icc 1 B).filter (fun q => Odd q ∧ k ∣ q) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      have hm := mem_filter.mp hq
      exact hkb ((Nat.le_of_dvd (mem_Icc.mp hm.1).1 hm.2.2).trans (mem_Icc.mp hm.1).2)
    rw [hEmpty, sum_empty, norm_zero]
    positivity
  by_cases hko : Odd k
  swap
  · have hEmpty : (Icc 1 B).filter (fun q => Odd q ∧ k ∣ q) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      obtain ⟨_, ho, ⟨u, rfl⟩⟩ := mem_filter.mp hq
      exact hko (Nat.odd_mul.mp ho).1
    rw [hEmpty, sum_empty, norm_zero]
    positivity
  rw [sum_odd_multiples B k hk hko]
  let L := (B / k + 1) / 2
  have hLpos : 0 < L := by
    dsimp [L]
    have : 1 ≤ B / k := (Nat.le_div_iff_mul_le hk).mpr (by simpa using hkb)
    omega
  have hqB : k + (2 * k) * (L - 1) ≤ B := by
    have h : 2 * (L - 1) + 1 ≤ B / k := by dsimp [L] at *; omega
    have hh := (Nat.le_div_iff_mul_le hk).mp h
    convert hh using 1
    ring
  have hfEq (t : ℕ) : k * (2 * t + 1) = k + 2 * k * t := by ring
  simp only [hfEq]
  let f (t : ℕ) := inversePhase p A ((k + 2 * k * t) * r)
  let w (t : ℕ) := W (k + 2 * k * t)
  change ‖∑ t ∈ range L, w t * f t‖ ≤ _
  have hc2 : Nat.Coprime 2 p := (hp.coprime_iff_not_dvd.mpr (by
    intro h; exact (not_le.mpr hp2) (Nat.le_of_dvd (by decide) h))).symm
  have hck : Nat.Coprime k p := (hp.coprime_iff_not_dvd.mpr (by
    intro h; exact (not_le.mpr (hkb.trans_lt hBp)) (Nat.le_of_dvd hk h))).symm
  have hstep : Nat.Coprime ((2 * k) * r) p := (hc2.mul_left hck).mul_left hr
  let c (t : ℕ) : ℤ := (((2 * k) * r : ℕ) : ℤ) * (t : ℤ) + ((k * r : ℕ) : ℤ)
  have hc (t : ℕ) : (c t : ZMod p) = (((k + 2 * k * t) * r : ℕ) : ZMod p) := by
    dsimp [c]
    push_cast
    ring
  have hprefix (j : ℕ) (hj : j ≤ L) : ‖∑ t ∈ range j, f t‖ ≤ reciprocalBound p := by
    have hjp : j ≤ p := by
      have hLB : L ≤ B := by
        dsimp [L]
        have := Nat.div_le_self B k
        omega
      omega
    have hfUnit : ∀ t ∈ range j, IsUnit (c t : ZMod p) := by
      intro t ht
      have htL : t ≤ L - 1 := by have := mem_range.mp ht; omega
      have htb : k + 2 * k * t ≤ B :=
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ htL) _).trans hqB
      have htp : Nat.Coprime (k + 2 * k * t) p := (hp.coprime_iff_not_dvd.mpr (by
        intro h
        have hpos : 0 < k + 2 * k * t := by omega
        exact (not_le.mpr (htb.trans_lt hBp)) (Nat.le_of_dvd hpos h))).symm
      rw [hc, ZMod.isUnit_iff_coprime]
      exact htp.mul_left hr
    have hs : (∑ t ∈ range j, f t) = ∑ t ∈ (range j).filter
        (fun t => IsUnit (c t : ZMod p)),
        SwitchSqrt.eC (0 * (t : ℝ)) *
          SwitchSqrt.eC ((A : ℝ) * ((((c t : ZMod p)⁻¹).val : ℕ) : ℝ) / (p : ℝ)) := by
      rw [filter_true_of_mem hfUnit]
      apply sum_congr rfl
      intro t _
      simp [f, inversePhase, hc, SwitchSqrt.eC_zero]
    rw [hs]
    have hInc := SwitchSqrt.incomplete_kloosterman_ap_bound p j ((2 * k) * r)
      ((k * r : ℕ) : ℤ) A 0 hstep
    change ‖∑ t ∈ (range j).filter (fun t => IsUnit (c t : ZMod p)),
        SwitchSqrt.eC (0 * (t : ℝ)) *
          SwitchSqrt.eC ((A : ℝ) * ((((c t : ZMod p)⁻¹).val : ℕ) : ℝ) / (p : ℝ))‖ ≤ _ at hInc
    rw [hA.gcd_eq_one, hp.divisors, card_pair hp.ne_one.symm] at hInc
    have hratio : (j : ℝ) / p ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hjp)
    have hs0 : 0 ≤ Real.sqrt (p : ℝ) := Real.sqrt_nonneg _
    apply hInc.trans
    simp only [Nat.cast_ofNat, Nat.cast_one, mul_one, one_mul]
    unfold reciprocalBound
    gcongr; linarith
  apply (norm_range_weighted_le f w L _ hprefix).trans
  exact mul_le_mul_of_nonneg_right
    (progression_variation_le W k (2 * k) L B U V hV hqB hU hW) hC0

end TwinSwitch.Disp

end PartEOneKloost

section PartEOneTotient

open Finset

namespace TwinSwitch.Disp

/-- Expand the totient correction into divisibility conditions on the first modulus
factor. The primes already dividing the other factor are omitted. -/
theorem totient_product_expand {q r : ℕ} (hq : q ≠ 0) (hr : r ≠ 0) :
    ((q : ℝ) * r.totient) / (q * r).totient =
      ∑ g ∈ q.divisors.filter (fun g => Squarefree g ∧ Nat.Coprime g r),
        (1 : ℝ) / g.totient := by
  classical
  let P := q.primeFactors \ r.primeFactors
  let c := ∏ p ∈ P, p
  have hP : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1
  have hc : c.primeFactors = P := Nat.primeFactors_prod hP
  have hcPos : 0 < c := prod_pos (fun p hp => (hP p hp).pos)
  have hc0 : c ≠ 0 := hcPos.ne'
  have hcDiv : c ∣ q :=
    (prod_dvd_prod_of_subset _ _ _ (sdiff_subset : P ⊆ q.primeFactors)).trans q.prod_primeFactors_dvd
  have hsplit : q.primeFactors ∪ r.primeFactors = P ∪ r.primeFactors := by
    ext p
    simp [P]
  have htotQ : ((q * r).totient : ℚ) * c = (q : ℚ) * r.totient * c.totient := by
    rw [Nat.totient_eq_mul_prod_factors (q * r), Nat.totient_eq_mul_prod_factors r,
      Nat.totient_eq_mul_prod_factors c, Nat.primeFactors_mul hq hr, hc, hsplit,
      prod_union disjoint_sdiff_self_left]
    push_cast
    ring
  have htot : ((q * r).totient : ℝ) * c = (q : ℝ) * r.totient * c.totient := by
    exact_mod_cast htotQ
  have hquotient : ((q : ℝ) * r.totient) / (q * r).totient = (c : ℝ) / c.totient := by
    have h1 : (0 : ℝ) < (q * r).totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos (Nat.pos_of_ne_zero hq) (Nat.pos_of_ne_zero hr))
    have h2 : (0 : ℝ) < c.totient := by exact_mod_cast Nat.totient_pos.mpr hcPos
    rw [div_eq_div_iff h1.ne' h2.ne', mul_comm (c : ℝ)]
    exact htot.symm
  rw [hquotient, WeakChen17693.div_totient_eq_sum_sqfree_inv_totient c hcPos]
  congr 1
  ext g
  simp only [mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hgdvd, _⟩, hsf⟩
    refine ⟨⟨hgdvd.trans hcDiv, hq⟩, hsf, ?_⟩
    apply (Nat.disjoint_primeFactors hsf.ne_zero hr).mp
    have hsub := Nat.primeFactors_mono hgdvd hc0
    rw [hc] at hsub
    exact disjoint_sdiff_self_left.mono_left hsub
  · rintro ⟨⟨hgdvd, _⟩, hsf, hcop⟩
    refine ⟨⟨?_, hc0⟩, hsf⟩
    rw [← Nat.prod_primeFactors_of_squarefree hsf]
    apply (Nat.prod_primeFactors_dvd_iff hc0).mpr
    rw [hc]
    intro p hp
    exact mem_sdiff.mpr
      ⟨Nat.primeFactors_mono hgdvd hq hp, fun hpr => (Finset.disjoint_left.mp hcop.disjoint_primeFactors) hp hpr⟩

theorem reciprocal_totient_product_expand {q r : ℕ} (hq : q ≠ 0) (hr : r ≠ 0) :
    (1 : ℝ) / ((q : ℝ) * (q * r).totient) =
      (((q : ℝ) ^ 2 * r.totient)⁻¹) *
        ∑ g ∈ q.divisors.filter (fun g => Squarefree g ∧ Nat.Coprime g r),
          (1 : ℝ) / g.totient := by
  rw [← totient_product_expand hq hr]
  have h1 : (0 : ℝ) < q := by exact_mod_cast (Nat.pos_of_ne_zero hq)
  have h2 : (0 : ℝ) < r.totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hr)
  have h3 : (0 : ℝ) < (q * r).totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos (Nat.pos_of_ne_zero hq) (Nat.pos_of_ne_zero hr))
  field_simp [h1.ne', h2.ne', h3.ne']

end TwinSwitch.Disp

end PartEOneTotient

section PartEOneMixed

open Finset

namespace TwinSwitch.Disp

noncomputable def firstFrequencyWeight (p r : ℕ) (A : ℤ) (W : ℕ → ℂ) (q : ℕ) : ℂ :=
  (W q / (q : ℂ) ^ 2) * SwitchSqrt.eC ((A : ℝ) / ((p : ℝ) * q * r))

noncomputable def firstFrequencyPhase (p r : ℕ) (A : ℤ) (q : ℕ) : ℂ :=
  if h : q * r = 0 then 0
  else
    letI : NeZero (q * r) := ⟨h⟩
    inversePhase (q * r) A p

noncomputable def totientHarmonicBound (B : ℕ) : ℝ :=
  (2 * Real.log (B : ℝ) + 1) * (Real.log (B : ℝ) + 1)

/-- The modulus sum in the first Poisson frequency term. The divisibility
condition includes a fixed character conductor, and the variation is taken after
the inverse-square weight and the reciprocity phase are absorbed. -/
theorem norm_firstFrequency_le
    {p B f r s : ℕ} [NeZero p] (hp : p.Prime) (hp2 : 2 < p)
    (hB : 1 ≤ B) (hBp : B < p) (hf : 0 < f)
    (hr : 0 < r) (hrp : Nat.Coprime r p) (hs : 0 < s)
    (A : ℤ) (hA : Nat.Coprime A.natAbs p)
    (W : ℕ → ℂ) (U V : ℝ) (hV : 0 ≤ V)
    (hU : ∀ t ≤ B, ‖firstFrequencyWeight p r A W t‖ ≤ U)
    (hW : ∀ j k, j ≤ k → k ≤ B →
      ‖firstFrequencyWeight p r A W k - firstFrequencyWeight p r A W j‖ ≤
        V * ((k : ℝ) - j)) :
    ‖∑ q ∈ (Icc 1 B).filter (fun q => Odd q ∧ f ∣ q),
        W q / ((q : ℂ) * ((q * s).totient : ℂ)) * firstFrequencyPhase p r A q‖ ≤
      ((s.totient : ℝ)⁻¹) * totientHarmonicBound B *
        ((U + V * B) * reciprocalBound p) := by
  classical
  let I := (Icc 1 B).filter (fun q => Odd q ∧ f ∣ q)
  let D := (Icc 1 B).filter (fun g => Squarefree g ∧ Nat.Coprime g s)
  let F (q : ℕ) := firstFrequencyWeight p r A W q * inversePhase p (-A) (q * r)
  let c (g : ℕ) := (1 : ℂ) / g.totient
  have hS : (s.totient : ℝ) > 0 := by exact_mod_cast Nat.totient_pos.mpr hs
  have hU0 : 0 ≤ U := (norm_nonneg _).trans (hU 0 (Nat.zero_le _))
  have hC0 : 0 ≤ reciprocalBound p := by
    have := Real.log_nonneg (by exact_mod_cast hp.one_le : (1 : ℝ) ≤ p)
    unfold reciprocalBound
    positivity
  have hBound0 : 0 ≤ ((U + V * B) * reciprocalBound p) := by positivity
  have hterm (q : ℕ) (hq : q ∈ I) :
      W q / ((q : ℂ) * ((q * s).totient : ℂ)) * firstFrequencyPhase p r A q =
        ((s.totient : ℂ)⁻¹) *
          ∑ g ∈ D, if g ∣ q then c g * F q else 0 := by
    obtain ⟨hq1, hqB⟩ := mem_Icc.mp (mem_filter.mp hq).1
    have hq0 : 0 < q := hq1
    have hqd : (D.filter (fun g => g ∣ q)) =
        q.divisors.filter (fun g => Squarefree g ∧ Nat.Coprime g s) := by
      ext g
      simp only [D, mem_filter, mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨_, hg⟩, hdiv⟩
        exact ⟨⟨hdiv, hq0.ne'⟩, hg⟩
      · rintro ⟨⟨hdiv, _⟩, hg⟩
        have hg0 : 1 ≤ g := Nat.pos_of_dvd_of_pos hdiv hq0
        exact ⟨⟨⟨hg0, (Nat.le_of_dvd hq0 hdiv).trans hqB⟩, hg⟩, hdiv⟩
    rw [← sum_filter, hqd, ← sum_mul]
    have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
    have hqsC : ((q * s).totient : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr (Nat.mul_pos hq0 hs)).ne'
    have hsC : (s.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hs).ne'
    have hfactor : (∑ g ∈ q.divisors.filter (fun g => Squarefree g ∧ Nat.Coprime g s), c g)
        = ((q : ℂ) * s.totient) / (q * s).totient := by
      have h := congrArg Complex.ofReal (totient_product_expand hq0.ne' hs.ne').symm
      simpa [c] using h
    rw [hfactor]
    have hcop : Nat.Coprime p (q * r) := by
      have hqp : Nat.Coprime p q := hp.coprime_iff_not_dvd.mpr (by
        intro h; exact (not_le.mpr (hqB.trans_lt hBp)) (Nat.le_of_dvd hq0 h))
      exact hqp.mul_right hrp.symm
    have hqr : 0 < q * r := Nat.mul_pos hq0 hr
    have hphase : firstFrequencyPhase p r A q =
        inversePhase p (-A) (q * r) * SwitchSqrt.eC ((A : ℝ) / ((p : ℝ) * q * r)) := by
      unfold firstFrequencyPhase
      rw [dite_eq_right hqr.ne']
      simpa [inversePhase, Nat.cast_mul, mul_assoc] using
        (SwitchSqrt.bezout_reciprocity_eC hp.one_le hqr hcop A)
    rw [hphase]
    dsimp [F, firstFrequencyWeight]
    field_simp [hqC, hqsC, hsC]
  change ‖∑ q ∈ I, _‖ ≤ _
  rw [sum_congr rfl hterm, ← mul_sum, sum_comm]
  have hnorm : ‖(s.totient : ℂ)⁻¹‖ = (s.totient : ℝ)⁻¹ := by
    rw [norm_inv, Complex.norm_natCast]
  rw [norm_mul, hnorm, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hS.le)
  calc
    ‖∑ g ∈ D, ∑ q ∈ I, if g ∣ q then c g * F q else 0‖
      ≤ ∑ g ∈ D, ‖∑ q ∈ I, if g ∣ q then c g * F q else 0‖ := norm_sum_le _ _
    _ ≤ ∑ g ∈ D, (1 : ℝ) / g.totient * ((U + V * B) * reciprocalBound p) := by
      apply sum_le_sum
      intro g hg
      rw [← sum_filter, ← mul_sum, norm_mul]
      have hcNorm : ‖c g‖ = (1 : ℝ) / g.totient := by
        simp [c]
      rw [hcNorm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hfilters : I.filter (fun q => g ∣ q) =
          (Icc 1 B).filter (fun q => Odd q ∧ Nat.lcm f g ∣ q) := by
        ext q
        simp [I, Nat.lcm_dvd_iff, and_assoc]
      rw [hfilters]
      exact norm_odd_weighted_inverse_le hp hp2 hBp hrp
        (Nat.lcm_pos hf (mem_Icc.mp (mem_filter.mp hg).1).1) (-A)
        (by simpa using hA) _ U V hV hU hW
    _ = (∑ g ∈ D, (1 : ℝ) / g.totient) * ((U + V * B) * reciprocalBound p) := by
      rw [sum_mul]
    _ ≤ (∑ g ∈ Icc 1 B, (1 : ℝ) / g.totient) * ((U + V * B) * reciprocalBound p) := by
      exact mul_le_mul_of_nonneg_right
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)) hBound0
    _ ≤ totientHarmonicBound B * ((U + V * B) * reciprocalBound p) := by
      exact mul_le_mul_of_nonneg_right (SwitchSqrt.sum_inv_totient_Icc_le B hB) hBound0

end TwinSwitch.Disp

end PartEOneMixed

section PartEOneEstimate

open Finset
open scoped ComplexConjugate

namespace TwinSwitch.Disp

noncomputable def primitiveCharacterMass (f n₁ n₂ : ℕ) : ℂ := by
  classical
  exact if hf : f = 0 then 0
    else
      letI : NeZero f := ⟨hf⟩
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive,
        conj (χ (n₁ : ZMod f)) * χ (n₂ : ZMod f)

noncomputable def firstFrequencyWeightRaw (Q M r : ℕ) (M₀ : ℝ) (h : ℤ) (q : ℕ) : ℂ :=
  (SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℂ) *
    SwitchSqrt.bumpHat ((h : ℝ) * M / ((q : ℝ) * r)) *
      SwitchSqrt.eC (-(h : ℝ) * M₀ / ((q : ℝ) * r))

def firstFrequencyIndices (H : ℕ) : Finset ℤ :=
  (Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0)

noncomputable def firstFrequency (I T : Finset ℕ) (β : ℕ → ℂ) (Q M H L : ℕ) (M₀ : ℝ) : ℂ :=
  ∑ f ∈ Icc 1 L, ∑ n₁ ∈ I, ∑ n₂ ∈ I, primitiveCharacterMass f n₁ n₂ *
    ∑ r ∈ T, ∑ s ∈ T, (β r * conj (β s) / (r : ℂ)) *
      ∑ h ∈ firstFrequencyIndices H,
        ∑ q ∈ (Icc 1 (3 * Q)).filter (fun q => Odd q ∧ f ∣ q),
          firstFrequencyWeightRaw Q M r M₀ h q / ((q : ℂ) * ((q * s).totient : ℂ)) *
            firstFrequencyPhase n₁ r (2 * h) q

theorem norm_primitiveCharacterMass_le (f n₁ n₂ : ℕ) :
    ‖primitiveCharacterMass f n₁ n₂‖ ≤ (f : ℝ) := by
  classical
  unfold primitiveCharacterMass
  split_ifs with hf
  · subst f; simp
  · let : NeZero f := ⟨hf⟩
    let S := (univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive
    change ‖∑ χ ∈ S, conj (χ (n₁ : ZMod f)) * χ (n₂ : ZMod f)‖ ≤ (f : ℝ)
    calc
      _ ≤ ∑ χ ∈ S, ‖conj (χ (n₁ : ZMod f)) * χ (n₂ : ZMod f)‖ := norm_sum_le _ _
      _ ≤ ∑ _χ ∈ S, (1 : ℝ) := by
        apply sum_le_sum
        intro χ _
        rw [norm_mul, Complex.norm_conj]
        calc
          _ ≤ 1 * ‖χ (n₂ : ZMod f)‖ := mul_le_mul_of_nonneg_right
            (χ.norm_le_one _) (norm_nonneg _)
          _ ≤ 1 := by simpa only [one_mul] using χ.norm_le_one (n₂ : ZMod f)
      _ = (S.card : ℝ) := by simp
      _ ≤ f := by
        have hc : S.card ≤ f.totient := by
          calc
            S.card ≤ (univ : Finset (DirichletCharacter ℂ f)).card := card_filter_le _ _
            _ = f.totient := by
              rw [card_univ, ← Nat.card_eq_fintype_card]
              exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ f
        exact_mod_cast hc.trans f.totient_le

/-- Sum the first frequency estimate with a fixed upper bound for the smooth weight
and its discrete variation. -/
theorem norm_firstFrequency_sum_le
    (I T : Finset ℕ) (β : ℕ → ℂ) (Q M H L : ℕ) (M₀ U V K : ℝ)
    (hQ : 0 < Q) (hV : 0 ≤ V) (hU : 0 ≤ U) (hK : 0 ≤ K)
    (hI : ∀ n ∈ I, n.Prime ∧ 3 * Q < n ∧ 2 < n ∧ 2 * H < n ∧ reciprocalBound n ≤ K)
    (hT : ∀ r ∈ T, 0 < r ∧ ∀ n ∈ I, r < n)
    (hW0 : ∀ n ∈ I, ∀ r ∈ T, ∀ h ∈ firstFrequencyIndices H, ∀ q ≤ 3 * Q,
      ‖firstFrequencyWeight n r (2 * h) (firstFrequencyWeightRaw Q M r M₀ h) q‖ ≤ U)
    (hW1 : ∀ n ∈ I, ∀ r ∈ T, ∀ h ∈ firstFrequencyIndices H,
      ∀ j k, j ≤ k → k ≤ 3 * Q →
      ‖firstFrequencyWeight n r (2 * h) (firstFrequencyWeightRaw Q M r M₀ h) k -
        firstFrequencyWeight n r (2 * h) (firstFrequencyWeightRaw Q M r M₀ h) j‖ ≤
        V * ((k : ℝ) - j)) :
    ‖firstFrequency I T β Q M H L M₀‖ ≤
      (∑ f ∈ Icc 1 L, (f : ℝ)) * (I.card : ℝ) ^ 2 *
        (∑ r ∈ T, ‖β r‖ / (r : ℝ)) * (∑ s ∈ T, ‖β s‖ / (s.totient : ℝ)) *
        ((firstFrequencyIndices H).card : ℝ) * totientHarmonicBound (3 * Q) *
        (U + V * (3 * Q : ℕ)) * K := by
  classical
  let C := totientHarmonicBound (3 * Q) * (U + V * (3 * Q : ℕ)) * K
  have hlog : 0 ≤ Real.log (3 * Q : ℕ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 3 * Q by omega))
  have hC : 0 ≤ C := by
    unfold C totientHarmonicBound
    positivity
  have hb (f n r s : ℕ) (hf : f ∈ Icc 1 L) (hn : n ∈ I) (hr : r ∈ T) (hs : s ∈ T)
      (h : ℤ) (hh : h ∈ firstFrequencyIndices H) :
      ‖∑ q ∈ (Icc 1 (3 * Q)).filter (fun q => Odd q ∧ f ∣ q),
        firstFrequencyWeightRaw Q M r M₀ h q / ((q : ℂ) * ((q * s).totient : ℂ)) *
          firstFrequencyPhase n r (2 * h) q‖ ≤ (s.totient : ℝ)⁻¹ * C := by
    obtain ⟨hnp, hnQ, hn2, hnH, hnK⟩ := hI n hn
    obtain ⟨hr0, hrn⟩ := hT r hr
    let : NeZero n := ⟨hnp.ne_zero⟩
    have hcop : Nat.Coprime r n := (hnp.coprime_iff_not_dvd.mpr (by
      intro hd; exact (not_le.mpr (hrn n hn)) (Nat.le_of_dvd hr0 hd))).symm
    have hA0 : 2 * h ≠ 0 := mul_ne_zero (by norm_num) (mem_filter.mp hh).2
    have hhH : h.natAbs ≤ H := by
      have ⟨hl, hu⟩ := mem_Icc.mp (mem_filter.mp hh).1
      omega
    have hA : Nat.Coprime (2 * h : ℤ).natAbs n := (hnp.coprime_iff_not_dvd.mpr (by
      rw [Int.natAbs_mul]
      intro hd
      have hpos : 0 < (2 : ℤ).natAbs * h.natAbs := by
        rw [← Int.natAbs_mul]
        exact Int.natAbs_pos.mpr hA0
      have hle := Nat.le_of_dvd hpos hd
      norm_num at hle
      omega)).symm
    apply (norm_firstFrequency_le hnp hn2 (by omega) hnQ (mem_Icc.mp hf).1 hr0 hcop
      (hT s hs).1 (2 * h) hA _ U V hV (hW0 n hn r hr h hh) (hW1 n hn r hr h hh)).trans
    change (↑s.totient : ℝ)⁻¹ * totientHarmonicBound (3 * Q) *
        ((U + V * ↑(3 * Q)) * reciprocalBound n) ≤ _ 
    unfold C
    have hrecip : 0 ≤ totientHarmonicBound (3 * Q) := by
      unfold totientHarmonicBound
      positivity
    have hprefix0 : 0 ≤ ((s.totient : ℝ)⁻¹ * totientHarmonicBound (3 * Q)) *
        (U + V * ↑(3 * Q)) := by positivity
    convert mul_le_mul_of_nonneg_left hnK hprefix0 using 1 <;> ring
  have hrs : (∑ r ∈ T, ∑ s ∈ T, (‖β r‖ * ‖β s‖ / (r : ℝ)) *
      ∑ _h ∈ firstFrequencyIndices H, (s.totient : ℝ)⁻¹ * C) =
      (∑ r ∈ T, ‖β r‖ / (r : ℝ)) * (∑ s ∈ T, ‖β s‖ / (s.totient : ℝ)) *
        (((firstFrequencyIndices H).card : ℝ) * C) := by
    simp only [sum_const, nsmul_eq_mul]
    rw [sum_mul, sum_mul]
    simp_rw [mul_sum, sum_mul]
    apply sum_congr rfl
    intro r _
    apply sum_congr rfl
    intro s _
    ring
  unfold firstFrequency
  calc
    _ ≤ ∑ f ∈ Icc 1 L, ∑ n₁ ∈ I, ∑ _n₂ ∈ I, (f : ℝ) *
        (∑ r ∈ T, ∑ s ∈ T, (‖β r‖ * ‖β s‖ / (r : ℝ)) *
          ∑ _h ∈ firstFrequencyIndices H, (s.totient : ℝ)⁻¹ * C) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun f hf => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun n₁ hn₁ => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun n₂ _ => ?_)
      rw [norm_mul]
      apply mul_le_mul (norm_primitiveCharacterMass_le f n₁ n₂) ?_ (norm_nonneg _) (Nat.cast_nonneg _)
      refine (norm_sum_le _ _).trans (sum_le_sum fun r hr => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun s hs => ?_)
      rw [norm_mul, norm_div, norm_mul, Complex.norm_conj, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left
        ((norm_sum_le _ _).trans (sum_le_sum fun h hh => hb f n₁ r s hf hn₁ hr hs h hh)) (by positivity)
    _ = _ := by
      rw [hrs]
      simp only [sum_const, nsmul_eq_mul]
      rw [← mul_sum, ← mul_sum, ← sum_mul]
      unfold C
      ring

end TwinSwitch.Disp

end PartEOneEstimate

section PartEOneSmooth

namespace TwinSwitch.Disp

noncomputable def safeReciprocal (u : ℝ) : ℝ := (max (1 / 2) u)⁻¹

theorem safeReciprocal_mem (u : ℝ) : 0 ≤ safeReciprocal u ∧ safeReciprocal u ≤ 2 := by
  have h : (1 / 2 : ℝ) ≤ max (1 / 2) u := le_max_left _ _
  have hpos : 0 < max (1 / 2 : ℝ) u := by linarith
  constructor
  · exact inv_nonneg.mpr hpos.le
  · unfold safeReciprocal
    rw [← one_div, div_le_iff₀ hpos]
    linarith

theorem safeReciprocal_variation (u v : ℝ) (huv : u ≤ v) :
    |safeReciprocal v - safeReciprocal u| ≤ 4 * (v - u) := by
  let a := max (1 / 2 : ℝ) u
  let b := max (1 / 2 : ℝ) v
  have ha : 1 / 2 ≤ a := le_max_left _ _
  have hb : 1 / 2 ≤ b := le_max_left _ _
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hab : a ≤ b := max_le_max le_rfl huv
  have hdiff : b - a ≤ v - u := by
    dsimp [a, b]
    by_cases hv : v ≤ 1 / 2
    · rw [max_eq_left hv, max_eq_left (huv.trans hv)]
      linarith
    · rw [max_eq_right (le_of_not_ge hv)]
      linarith [le_max_right (1 / 2 : ℝ) u]
  have hp : 1 / 4 ≤ a * b := by nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  have hEq : |safeReciprocal v - safeReciprocal u| = (b - a) / (a * b) := by
    change |b⁻¹ - a⁻¹| = _
    rw [abs_of_nonpos (sub_nonpos.mpr (inv_anti₀ ha0 hab))]
    field_simp; ring
  rw [hEq, div_le_iff₀ (mul_pos ha0 hb0)]
  nlinarith [mul_nonneg (sub_nonneg.mpr huv) (sub_nonneg.mpr hp)]

noncomputable def scaledFrequencyKernel (α γ u : ℝ) : ℂ :=
  (safeReciprocal u : ℂ) * SwitchSqrt.weightKernel α γ u

theorem scaledFrequencyKernel_bounds :
    ∃ C : ℝ, 0 < C ∧
      (∀ α γ u : ℝ, ‖scaledFrequencyKernel α γ u‖ ≤ C) ∧
      (∀ α γ u v : ℝ, u ≤ v →
        ‖scaledFrequencyKernel α γ v - scaledFrequencyKernel α γ u‖ ≤
          C * (1 + |α| + |γ|) * (v - u)) := by
  obtain ⟨C₀, _, _, hC₀, _, _, h0⟩ := SwitchSqrt.weightKernel_deriv_bounds
  obtain ⟨C₁, hC₁, h1⟩ := SwitchSqrt.weightKernel_lipschitz
  refine ⟨4 * C₀ + 2 * C₁, by positivity, ?_, ?_⟩
  · intro α γ u
    rw [scaledFrequencyKernel, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (safeReciprocal_mem u).1]
    exact (mul_le_mul (safeReciprocal_mem u).2 (h0 α γ u).1 (norm_nonneg _) (by norm_num)).trans
      (by linarith)
  · intro α γ u v huv
    let F := SwitchSqrt.weightKernel α γ
    let a := safeReciprocal u
    let b := safeReciprocal v
    have hRewrite : (b : ℂ) * F v - (a : ℂ) * F u =
        (b : ℂ) * (F v - F u) + ((b : ℂ) - (a : ℂ)) * F u := by ring
    have hV := h1 α γ u v
    rw [abs_of_nonneg (sub_nonneg.mpr huv)] at hV
    have habs : ‖((b : ℂ) - (a : ℂ))‖ = |b - a| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hB : ‖(b : ℂ)‖ ≤ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (safeReciprocal_mem v).1]
      exact (safeReciprocal_mem v).2
    change ‖(b : ℂ) * F v - (a : ℂ) * F u‖ ≤ _
    rw [hRewrite]
    calc
      _ ≤ ‖(b : ℂ)‖ * ‖F v - F u‖ + ‖((b : ℂ) - (a : ℂ))‖ * ‖F u‖ := by
        simpa only [norm_mul] using norm_add_le ((b : ℂ) * (F v - F u))
          (((b : ℂ) - (a : ℂ)) * F u)
      _ ≤ 2 * (C₁ * (1 + |α| + |γ|) * (v - u)) + (4 * (v - u)) * C₀ := by
        rw [habs]
        exact add_le_add (mul_le_mul hB hV (norm_nonneg _) (by norm_num))
          (mul_le_mul (safeReciprocal_variation u v huv) (h0 α γ u).1 (norm_nonneg _)
            (by positivity))
      _ ≤ _ := by
        nlinarith [mul_nonneg (mul_nonneg hC₀.le (add_nonneg (abs_nonneg α) (abs_nonneg γ)))
          (sub_nonneg.mpr huv)]

theorem firstFrequency_weight_eq_scaled (p r Q M q : ℕ) (M₀ : ℝ) (h : ℤ)
    (hp : 0 < p) (hr : 0 < r) (hQ : 0 < Q) :
    firstFrequencyWeight p r (2 * h) (firstFrequencyWeightRaw Q M r M₀ h) q =
      ((Q : ℂ) ^ 2)⁻¹ *
        scaledFrequencyKernel ((h : ℝ) * M / ((Q : ℝ) * r))
          (((h : ℝ) * M₀ - 2 * (h : ℝ) / p) / ((Q : ℝ) * r)) ((q : ℝ) / Q) := by
  unfold firstFrequencyWeight firstFrequencyWeightRaw scaledFrequencyKernel
  by_cases hu : (q : ℝ) / Q ≤ 1 / 2
  · rw [SwitchSqrt.bumpFun_eq_zero_of_le hu, SwitchSqrt.weightKernel_eq_zero_of_le hu]
    simp
  · have hu' : (1 / 2 : ℝ) < (q : ℝ) / Q := lt_of_not_ge hu
    have hq : (q : ℝ) ≠ 0 := by intro hz; rw [hz, zero_div] at hu'; linarith
    have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
    have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    have hQR : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
    have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq
    have hQC : (Q : ℂ) ≠ 0 := by exact_mod_cast hQR
    have hhat : (h : ℝ) * M / ((q : ℝ) * r) =
        ((h : ℝ) * M / ((Q : ℝ) * r)) / ((q : ℝ) / Q) := by field_simp
    have hphase : -(h : ℝ) * M₀ / ((q : ℝ) * r) + ((2 * h : ℤ) : ℝ) / ((p : ℝ) * q * r) =
        -(((h : ℝ) * M₀ - 2 * (h : ℝ) / p) / ((Q : ℝ) * r)) / ((q : ℝ) / Q) := by
      push_cast
      field_simp; ring
    unfold safeReciprocal SwitchSqrt.weightKernel
    rw [max_eq_right hu'.le, ← hhat, ← hphase, SwitchSqrt.eC_add]
    push_cast
    field_simp


noncomputable def firstFrequencyOscillation (Q R M H : ℕ) (M₀ : ℝ) : ℝ :=
  1 + (H : ℝ) * ((M : ℝ) + |M₀| + 1) / ((Q : ℝ) * R)

theorem firstFrequency_scaled_parameters_le (Q R M H p r : ℕ) (M₀ : ℝ) (h : ℤ)
    (hQ : 0 < Q) (hR : 0 < R) (hr : R ≤ r) (hp : 2 ≤ p) (hh : h.natAbs ≤ H) :
    1 + |(h : ℝ) * M / ((Q : ℝ) * r)| +
      |((h : ℝ) * M₀ - 2 * (h : ℝ) / p) / ((Q : ℝ) * r)| ≤
      firstFrequencyOscillation Q R M H M₀ := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hRM : (R : ℝ) ≤ r := by exact_mod_cast hr
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hhH : |(h : ℝ)| ≤ H := by
    have hl : -(H : ℤ) ≤ h := by omega
    have hu : h ≤ (H : ℤ) := by omega
    exact abs_le.mpr ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩
  have hp0 : (0 : ℝ) < p := by linarith
  have hr0 : (0 : ℝ) < r := hR0.trans_le hRM
  have hqR : (0 : ℝ) < (Q : ℝ) * R := mul_pos hQ0 hR0
  have hqr : (0 : ℝ) < (Q : ℝ) * r := mul_pos hQ0 hr0
  have hphase : |(h : ℝ) * M₀ - 2 * (h : ℝ) / p| ≤ |(h : ℝ)| * (|M₀| + 1) := by
    calc
      _ ≤ |(h : ℝ) * M₀| + |2 * (h : ℝ) / p| := abs_sub _ _
      _ = |(h : ℝ)| * |M₀| + (2 * |(h : ℝ)|) / p := by
        rw [abs_div, abs_mul, abs_mul, abs_of_pos hp0]
        norm_num
      _ ≤ |(h : ℝ)| * |M₀| + |(h : ℝ)| := by
        gcongr
        exact (div_le_iff₀ hp0).mpr (by nlinarith [abs_nonneg (h : ℝ)])
      _ = _ := by ring
  have habsM : |(M : ℝ)| = M := abs_of_nonneg (Nat.cast_nonneg _)
  rw [abs_div, abs_of_pos hqr, abs_mul, habsM,
    abs_div, abs_of_pos hqr]
  calc
    _ ≤ 1 + |(h : ℝ)| * M / ((Q : ℝ) * r) + |(h : ℝ)| * (|M₀| + 1) / ((Q : ℝ) * r) := by
      gcongr
    _ = 1 + |(h : ℝ)| * ((M : ℝ) + |M₀| + 1) / ((Q : ℝ) * r) := by ring
    _ ≤ _ := by
      unfold firstFrequencyOscillation
      gcongr

set_option maxHeartbeats 1200000 in
/-- Genuine smooth first-frequency estimate at the prime ranges used in dispersion. -/
theorem norm_firstFrequency_smooth_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ (I T : Finset ℕ) (β : ℕ → ℂ) (Q R M H L : ℕ) (M₀ K : ℝ),
        0 < Q → 0 < R → 0 ≤ K →
        (∀ n ∈ I, n.Prime ∧ 3 * Q < n ∧ 2 < n ∧ 2 * H < n ∧ reciprocalBound n ≤ K) →
        (∀ r ∈ T, R ≤ r ∧ ∀ n ∈ I, r < n) →
        ‖firstFrequency I T β Q M H L M₀‖ ≤
          (∑ f ∈ Finset.Icc 1 L, (f : ℝ)) * (I.card : ℝ) ^ 2 *
            (∑ r ∈ T, ‖β r‖ / (r : ℝ)) * (∑ s ∈ T, ‖β s‖ / (s.totient : ℝ)) *
            ((firstFrequencyIndices H).card : ℝ) * totientHarmonicBound (3 * Q) *
            (C * firstFrequencyOscillation Q R M H M₀ / (Q : ℝ) ^ 2) * K := by
  obtain ⟨C, hC, hU, hLip⟩ := scaledFrequencyKernel_bounds
  refine ⟨4 * C, by positivity, ?_⟩
  intro I T β Q R M H L M₀ K hQ hR hK hI hT
  let Λ := firstFrequencyOscillation Q R M H M₀
  let U := C / (Q : ℝ) ^ 2
  let V := C * Λ / (Q : ℝ) ^ 3
  have hΛ : 1 ≤ Λ := by
    unfold Λ firstFrequencyOscillation
    exact le_add_of_nonneg_right (by positivity)
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hQR : (Q : ℝ) ≠ 0 := hQ0.ne'
  have hQC : (Q : ℂ) ≠ 0 := by exact_mod_cast hQR
  have hQnorm : ‖((Q : ℂ) ^ 2)⁻¹‖ = ((Q : ℝ) ^ 2)⁻¹ := by
    rw [norm_inv, norm_pow, Complex.norm_natCast]
  have hU0 : 0 ≤ U := by unfold U; positivity
  have hV0 : 0 ≤ V := by unfold V; positivity
  have hT' : ∀ r ∈ T, 0 < r ∧ ∀ n ∈ I, r < n :=
    fun r hr => ⟨hR.trans_le (hT r hr).1, (hT r hr).2⟩
  have hW0 : ∀ n ∈ I, ∀ r ∈ T, ∀ h ∈ firstFrequencyIndices H, ∀ q ≤ 3 * Q,
      ‖firstFrequencyWeight n r (2 * h) (firstFrequencyWeightRaw Q M r M₀ h) q‖ ≤ U := by
    intro n hn r hr h _ q _
    rw [firstFrequency_weight_eq_scaled _ _ _ _ _ _ _ (hI n hn).1.pos (hT' r hr).1 hQ,
      norm_mul, hQnorm]
    have ht := hU ((h : ℝ) * M / ((Q : ℝ) * r))
      (((h : ℝ) * M₀ - 2 * (h : ℝ) / n) / ((Q : ℝ) * r)) ((q : ℝ) / Q)
    calc
      _ ≤ ((Q : ℝ) ^ 2)⁻¹ * C := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = U := (div_eq_inv_mul _ _).symm
  have hW1 : ∀ n ∈ I, ∀ r ∈ T, ∀ h ∈ firstFrequencyIndices H,
      ∀ j k, j ≤ k → k ≤ 3 * Q →
      ‖firstFrequencyWeight n r (2 * h) (firstFrequencyWeightRaw Q M r M₀ h) k -
        firstFrequencyWeight n r (2 * h) (firstFrequencyWeightRaw Q M r M₀ h) j‖ ≤
        V * ((k : ℝ) - j) := by
    intro n hn r hr h hh j k hjk _
    let α := (h : ℝ) * M / ((Q : ℝ) * r)
    let γ := (((h : ℝ) * M₀ - 2 * (h : ℝ) / n) / ((Q : ℝ) * r))
    have hhH : h.natAbs ≤ H := by
      have ⟨hl, hu⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1
      omega
    have hos : 1 + |α| + |γ| ≤ Λ :=
      firstFrequency_scaled_parameters_le _ _ _ _ _ _ _ _ hQ hR (hT r hr).1
        (Nat.le_of_lt (hI n hn).2.2.1) hhH
    rw [firstFrequency_weight_eq_scaled _ _ _ _ _ _ _ (hI n hn).1.pos (hT' r hr).1 hQ,
      firstFrequency_weight_eq_scaled _ _ _ _ _ _ _ (hI n hn).1.pos (hT' r hr).1 hQ,
      ← mul_sub, norm_mul, hQnorm]
    have hjkR : (j : ℝ) ≤ k := by exact_mod_cast hjk
    have hs : (j : ℝ) / Q ≤ (k : ℝ) / Q := by gcongr
    calc
      _ ≤ ((Q : ℝ) ^ 2)⁻¹ * (C * (1 + |α| + |γ|) * ((k : ℝ) / Q - (j : ℝ) / Q)) :=
        mul_le_mul_of_nonneg_left (hLip α γ _ _ hs) (by positivity)
      _ ≤ ((Q : ℝ) ^ 2)⁻¹ * (C * Λ * ((k : ℝ) / Q - (j : ℝ) / Q)) := by
        gcongr
      _ = V * ((k : ℝ) - j) := by
        unfold V
        field_simp
  apply (norm_firstFrequency_sum_le I T β Q M H L M₀ U V K hQ hV0 hU0 hK hI hT' hW0 hW1).trans
  have hlog : 0 ≤ Real.log ((3 * Q : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 3 * Q by omega))
  have hUV : U + V * ((3 * Q : ℕ) : ℝ) ≤ (4 * C) * Λ / (Q : ℝ) ^ 2 := by
    have heq : U + V * ((3 * Q : ℕ) : ℝ) = C / (Q : ℝ) ^ 2 + 3 * C * Λ / (Q : ℝ) ^ 2 := by
      unfold U V
      push_cast
      field_simp
    rw [heq, ← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [mul_nonneg hC.le (sub_nonneg.mpr hΛ)]
  have htot : 0 ≤ totientHarmonicBound (3 * Q) := by
    unfold totientHarmonicBound
    positivity
  gcongr

end TwinSwitch.Disp

end PartEOneSmooth
