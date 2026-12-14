import Conjectures.TwinPrimes.RefinedChenCount1715218.CrossPack073
import Conjectures.TwinPrimes.RefinedChenCount1715218.HighPack055
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispDyad
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPower

open TwinSwitch.Disp

section PartCrossDiscrepancy

open Finset TwinSwitch.RChenDisp SwitchSqrt

namespace Chen1715.Cross

noncomputable section

open scoped Classical

 
def positiveDiscrepancy (Q M p j r : ℕ) : ℂ :=
  ∑ q ∈ mixedModuli Q p j, bumpC ((q : ℝ) / Q) / (q.totient : ℂ) *
    ((∑ m ∈ (Icc 1 (3 * M)).filter (fun m => q * r ∣ m * p + 2),
      bumpC ((m : ℝ) / M)) - ((M : ℂ) / ((q : ℂ) * r)) * bumpHat 0)

private theorem bumpC_reflect (u : ℝ) : bumpC (3 - u) = bumpC u := by
  unfold bumpC bumpFun
  congr 1
  convert smoothBump.sub (u - 3 / 2) using 2 <;> ring

 
theorem positiveDiscrepancy_eq (Q M p j r : ℕ) (hM : 0 < M) :
    positiveDiscrepancy Q M p j r = mixedDiscrepancy Q M p j r := by
  unfold positiveDiscrepancy mixedDiscrepancy
  apply sum_congr rfl
  intro q _
  congr 2
  let d := q * r
  let P (m : ℕ) := d ∣ m * p + 2
  let S (m : ℕ) := ((m : ℤ) - 3 * M) * p ≡ 2 [ZMOD (d : ℤ)]
  let I := Icc 1 (3 * M)
  let J := Icc 1 (3 * M - 1)
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hsmall (P : ℕ → Prop) [DecidablePred P] :
      (∑ m ∈ I.filter P, bumpC ((m : ℝ) / M)) =
        ∑ m ∈ J.filter P, bumpC ((m : ℝ) / M) := by
    symm
    apply sum_subset
    · intro m hm
      obtain ⟨hm, hp⟩ := mem_filter.mp hm
      obtain ⟨hm1, hmu⟩ := mem_Icc.mp hm
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hm1, by omega⟩, hp⟩
    · intro m hm hnm
      obtain ⟨hm, hp⟩ := mem_filter.mp hm
      obtain ⟨hm1, hmu⟩ := mem_Icc.mp hm
      have heq : m = 3 * M := by
        by_contra hne
        exact hnm (mem_filter.mpr ⟨mem_Icc.mpr ⟨hm1, by omega⟩, hp⟩)
      subst m
      have h3 : (((3 * M : ℕ) : ℝ) / M) = 3 := by push_cast; field_simp
      rw [h3, bumpC, bumpFun_eq_zero_of_ge (by norm_num : (5 : ℝ) / 2 ≤ 3)]
      norm_num
  change (∑ m ∈ I.filter P, bumpC ((m : ℝ) / M)) =
    ∑ m ∈ I.filter S, bumpC ((m : ℝ) / M)
  rw [hsmall P, hsmall S]
  have hcond {m : ℕ} (hm : m ≤ 3 * M) : S (3 * M - m) ↔ P m := by
    unfold S P
    rw [Int.modEq_iff_dvd, ← Int.ofNat_dvd]
    have heq : 2 - (((3 * M - m : ℕ) : ℤ) - 3 * M) * p = ((m * p + 2 : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hm]
      ring
    rw [heq]
  refine sum_bij (fun m _ => 3 * M - m) ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨hm, hP⟩ := mem_filter.mp hm
    obtain ⟨hm1, hmu⟩ := mem_Icc.mp hm
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, (hcond (by omega)).mpr hP⟩
  · intro m hm n hn heq
    have hm' := (mem_Icc.mp (mem_filter.mp hm).1).2
    have hn' := (mem_Icc.mp (mem_filter.mp hn).1).2
    omega
  · intro m hm
    obtain ⟨hm, hS⟩ := mem_filter.mp hm
    obtain ⟨hm1, hmu⟩ := mem_Icc.mp hm
    have hnn : 3 * M - (3 * M - m) = m := by omega
    refine ⟨3 * M - m, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, hnn⟩
    apply (hcond (by omega)).mp
    rwa [hnn]
  · intro m hm
    have hmu := (mem_Icc.mp (mem_filter.mp hm).1).2
    have heq : (((3 * M - m : ℕ) : ℝ) / M) = 3 - (m : ℝ) / M := by
      push_cast [Nat.cast_sub (show m ≤ 3 * M by omega)]
      field_simp
    rw [heq, bumpC_reflect]

 
theorem norm_positiveDiscrepancy_le (P : ℕ) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ (Q M p j r : ℕ) (Y : ℝ),
      0 < Q → 0 < M → Q ≤ p → 2 ≤ p → Odd p → j ≠ 0 → 0 < r →
      Nat.Coprime r p → 1 ≤ Y →
      ‖positiveDiscrepancy Q M p j r‖ ≤
        C * Y ^ 2 * Real.sqrt p / Q * mixedFactor Q p j +
        K * (3 * (Q : ℝ) * r / M) * (3 / Y) ^ P * totientHarmonicBound (3 * Q) := by
  obtain ⟨C, hC, hfreq⟩ := norm_mixedFrequency_le
  obtain ⟨K, hK, htail⟩ := norm_mixedDiscrepancy_sub_frequency_le P
  refine ⟨6 * C, K, by positivity, hK, ?_⟩
  intro Q M p j r Y hQ hM hQp hp hpo hj hr hrp hY
  let A := Y * (Q : ℝ) * r / M
  let H := ⌊A⌋₊
  let M₀ := -(3 * (M : ℝ))
  let F := mixedFrequency Q M H p j r M₀
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hA0 : 0 ≤ A := by unfold A; positivity
  have hHA : (H : ℝ) ≤ A := Nat.floor_le hA0
  have hAH : A < ((H + 1 : ℕ) : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one A)
  have hosc : firstFrequencyOscillation Q r M H M₀ ≤ 6 * Y := by
    unfold firstFrequencyOscillation M₀
    rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ (3 * (M : ℝ)))]
    calc
      _ ≤ 1 + A * ((M : ℝ) + 3 * M + 1) / ((Q : ℝ) * r) := by gcongr
      _ = 1 + Y * (((M : ℝ) + 3 * M + 1) / M) := by unfold A; field_simp
      _ ≤ _ := by
        have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
        have hinner : ((M : ℝ) + 3 * M + 1) / M ≤ 5 := (div_le_iff₀ hM0).mpr (by linarith)
        linarith [mul_le_mul_of_nonneg_left hinner hY0.le]
  have hfre : ‖F‖ ≤ 6 * C * Y ^ 2 * Real.sqrt p / Q * mixedFactor Q p j := by
    apply (hfreq Q M H p j r M₀ hQ hQp hp hpo hj hr hrp).trans
    have hf0 := mixedFactor_nonneg hQ (show 0 < p by omega) (j := j)
    have hosc0 : 0 ≤ firstFrequencyOscillation Q r M H M₀ := by
      unfold firstFrequencyOscillation
      positivity
    calc
      _ ≤ C * (M : ℝ) * A / ((r : ℝ) * Q ^ 2) * (6 * Y) * Real.sqrt p * mixedFactor Q p j := by
        gcongr
      _ = _ := by unfold A; field_simp
  have ht : 3 * (Q : ℝ) * r / (((H + 1 : ℕ) : ℝ) * M) ≤ 3 / Y := by
    apply (div_le_div_iff₀ (by positivity) hY0).mpr
    have hlt := (div_lt_iff₀ hM0).mp (show A < ((H + 1 : ℕ) : ℝ) by exact hAH)
    nlinarith
  have hpTail : ‖mixedDiscrepancy Q M p j r - F‖ ≤
      K * (3 * (Q : ℝ) * r / M) * (3 / Y) ^ P * totientHarmonicBound (3 * Q) := by
    refine (htail Q M H p j r hQ hM hr hrp).trans ?_
    have hlog := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 3 * Q by omega) :
      (1 : ℝ) ≤ ((3 * Q : ℕ) : ℝ))
    unfold totientHarmonicBound
    gcongr
  rw [positiveDiscrepancy_eq Q M p j r hM]
  calc
    _ = ‖F + (mixedDiscrepancy Q M p j r - F)‖ := by rw [add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hfre hpTail)

end

end Chen1715.Cross

end PartCrossDiscrepancy

section PartCrossHighLocal

open Finset SwitchSqrt
open scoped Classical ComplexConjugate

namespace Chen1715.Cross

noncomputable section

private theorem coprime_of_odd_dvd_mul_add_two {a b d : ℕ} (ho : Odd d)
    (hd : d ∣ a * b + 2) : Nat.Coprime a d := by
  have hgd : a.gcd d ∣ d := Nat.gcd_dvd_right a d
  have hga : a.gcd d ∣ a := Nat.gcd_dvd_left a d
  have htwo : a.gcd d ∣ 2 :=
    (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hga b)).mpr (hgd.trans hd)
  exact Nat.eq_one_of_dvd_one (ho.coprime_two_left.gcd_eq_one ▸ Nat.dvd_gcd htwo hgd)

private theorem coprime_right_of_odd_dvd_mul_add_two {a b d : ℕ} (ho : Odd d)
    (hd : d ∣ a * b + 2) : Nat.Coprime b d :=
  coprime_of_odd_dvd_mul_add_two ho (by simpa only [mul_comm a b] using hd)

 
def progressionCount (M q t i : ℕ) : ℂ :=
  ∑ m ∈ (Icc 1 (3 * M)).filter (fun m => q * t ∣ m * i + 2), bumpC ((m : ℝ) / M)

private def coprimeRow (N e v q : ℕ) : Finset ℕ :=
  (High.row N e v).filter (fun i => Nat.Coprime i q)

def coprimeInner (T : Finset ℕ) (e i : ℕ) : Finset ℕ :=
  (High.inner T e).filter (fun t => Nat.Coprime i t)

private theorem count_sifted (N : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ)
    (e q v m : ℕ) (hq : Odd q) (hT : ∀ t ∈ T, Odd t) :
    High.count N T β F e q v m =
      ∑ i ∈ coprimeRow N e v q, ∑ t ∈ coprimeInner T e i,
        if q * t ∣ m * i + 2 then (F i : ℂ) * β t else 0 := by
  unfold High.count
  trans ∑ i ∈ coprimeRow N e v q, ∑ t ∈ High.inner T e,
      if q * t ∣ m * i + 2 then (F i : ℂ) * β t else 0
  · symm
    apply sum_subset (filter_subset _ _)
    intro i hi hiq
    apply sum_eq_zero
    intro t ht
    apply ite_eq_right
    intro hd
    have hqi := coprime_right_of_odd_dvd_mul_add_two hq
      ((dvd_mul_right q t).trans hd)
    exact hiq (mem_filter.mpr ⟨hi, hqi⟩)
  · apply sum_congr rfl
    intro i _
    symm
    apply sum_subset (filter_subset _ _)
    intro t ht hti
    apply ite_eq_right
    intro hd
    have hto := hT t (mem_filter.mp ht).1
    have hti' := coprime_right_of_odd_dvd_mul_add_two hto
      ((dvd_mul_left t q).trans hd)
    exact hti (mem_filter.mpr ⟨ht, hti'⟩)

private theorem count_mul_conj_center (N : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ)
    (e q v m : ℕ) (hq : Odd q) :
    High.count N T β F e q v m * conj (High.center N T β F e q v m) =
      High.count N T β F e q v m * conj (High.expected N T β F e q v) := by
  unfold High.center
  by_cases hm : Nat.Coprime m q
  · rw [ite_eq_left hm]
  · rw [ite_eq_right hm]
    have hc : High.count N T β F e q v m = 0 := by
      unfold High.count
      apply sum_eq_zero
      intro i _
      apply sum_eq_zero
      intro t _
      apply ite_eq_right
      exact fun h => hm (coprime_of_odd_dvd_mul_add_two hq ((dvd_mul_right q t).trans h))
    simp [hc]

private theorem link_sifted (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (e i : ℕ) :
    High.link T β F e i = ∑ t ∈ coprimeInner T e i, (F i : ℂ) * β t / (t : ℂ) := by
  unfold High.link coprimeInner
  rw [sum_filter]
  apply sum_congr rfl
  intro t _
  by_cases ht : Nat.Coprime i t
  · rw [ite_eq_left ht, ite_eq_left ht]; ring
  · rw [ite_eq_right ht, ite_eq_right ht, mul_zero]

set_option maxHeartbeats 600000 in
 
theorem local_mixed_eq (M N : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ)
    (e q v : ℕ) (hq0 : 0 < q) (hq : Odd q) (hT : ∀ t ∈ T, Odd t) :
    (∑ m ∈ Icc 1 (3 * M), bumpC ((m : ℝ) / M) *
      (High.count N T β F e q v m * conj (High.center N T β F e q v m))) -
      ((M : ℂ) / q * bumpHat 0) * (q.totient : ℂ) *
        (High.expected N T β F e q v * conj (High.expected N T β F e q v)) =
      ∑ i ∈ coprimeRow N e v q, ∑ j ∈ coprimeRow N e v q,
        ∑ t ∈ coprimeInner T e i, ((F i : ℂ) * β t * conj (High.link T β F e j)) *
          ((progressionCount M q t i - ((M : ℂ) / ((q : ℂ) * t)) * bumpHat 0) / (q.totient : ℂ)) := by
  let I := coprimeRow N e v q
  let S : ℂ := ∑ j ∈ I, High.link T β F e j
  let A (i t : ℕ) := (F i : ℂ) * β t
  let Z (t : ℕ) := ((M : ℂ) / ((q : ℂ) * t)) * bumpHat 0
  let Φ : ℂ := q.totient
  let D := conj S / Φ
  have hΦ : Φ ≠ 0 := by
    unfold Φ
    exact_mod_cast (Nat.totient_pos.mpr hq0).ne'
  have hE : High.expected N T β F e q v = S / Φ := rfl
  have hD : conj (High.expected N T β F e q v) = D := by
    rw [hE, map_div₀]
    simp [D, Φ]
  have hcount :
      (∑ m ∈ Icc 1 (3 * M), bumpC ((m : ℝ) / M) * High.count N T β F e q v m) =
        ∑ i ∈ I, ∑ t ∈ coprimeInner T e i, A i t * progressionCount M q t i := by
    simp_rw [count_sifted N T β F e q v _ hq hT, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro t _
    unfold progressionCount
    rw [sum_filter, mul_sum]
    apply sum_congr rfl
    intro m _
    by_cases h : q * t ∣ m * i + 2
    · rw [ite_eq_left h, ite_eq_left h]; exact mul_comm _ _
    · rw [ite_eq_right h, ite_eq_right h, mul_zero, mul_zero]
  have hS : S = ∑ i ∈ I, ∑ t ∈ coprimeInner T e i, A i t / (t : ℂ) := by
    unfold S A
    simp_rw [link_sifted]
  have hzero :
      ((M : ℂ) / q * bumpHat 0) * Φ * High.expected N T β F e q v * D =
        (∑ i ∈ I, ∑ t ∈ coprimeInner T e i, A i t * Z t) * D := by
    rw [hE]
    have hterm : ((M : ℂ) / q * bumpHat 0) * Φ * (S / Φ) * D =
        (((M : ℂ) / q * bumpHat 0) * S) * D := by field_simp
    rw [hterm, hS]
    simp_rw [mul_sum]
    apply congrArg (fun z : ℂ => z * D)
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro t _
    unfold Z
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  simp_rw [count_mul_conj_center N T β F e q v _ hq, hD, ← mul_assoc]
  rw [← sum_mul, hcount, hzero, ← sub_mul, ← sum_sub_distrib, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [← sum_sub_distrib, sum_mul, sum_comm]
  apply sum_congr rfl
  intro t _
  unfold D S
  rw [map_sum, sum_div, mul_sum]
  apply sum_congr rfl
  intro j _
  dsimp [A, Z, Φ]
  ring

set_option maxHeartbeats 600000 in

 
theorem high_mixed_eq (M N Q : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ)
    (e : ℕ) (hT : ∀ t ∈ T, Odd t) :
    High.smooth M Q e (High.count N T β F e) (High.center N T β F e) -
      High.mean M N Q T β F e =
    ∑ v ∈ range e, ∑ i ∈ High.row N e v, ∑ j ∈ High.row N e v,
      ∑ t ∈ coprimeInner T e i, ((F i : ℂ) * β t * conj (High.link T β F e j)) *
        positiveDiscrepancy Q M i (j * e) t := by
  let A := High.outer Q e
  let G (q i j t : ℕ) := ((F i : ℂ) * β t * conj (High.link T β F e j)) *
    (bumpC ((q : ℝ) / Q) / (q.totient : ℂ) *
      (progressionCount M q t i - ((M : ℂ) / ((q : ℂ) * t)) * bumpHat 0))
  have hlocal (q : ℕ) (hq : q ∈ A) (v : ℕ) :
      bumpC ((q : ℝ) / Q) *
        ((∑ m ∈ Icc 1 (3 * M), bumpC ((m : ℝ) / M) *
          (High.count N T β F e q v m * conj (High.center N T β F e q v m))) -
          ((M : ℂ) / q * bumpHat 0) * (q.totient : ℂ) *
            (High.expected N T β F e q v * conj (High.expected N T β F e q v))) =
      ∑ i ∈ coprimeRow N e v q, ∑ j ∈ coprimeRow N e v q, ∑ t ∈ coprimeInner T e i,
        G q i j t := by
    obtain ⟨hqWindow, _⟩ := mem_filter.mp hq
    obtain ⟨hqi, _, hqo⟩ := mem_filter.mp hqWindow
    have hq0 := (mem_Icc.mp hqi).1
    rw [local_mixed_eq M N T β F e q v hq0 hqo hT]
    simp_rw [mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro t _
    unfold G
    ring
  have hrows (q v : ℕ) :
      (∑ i ∈ coprimeRow N e v q, ∑ j ∈ coprimeRow N e v q,
        ∑ t ∈ coprimeInner T e i, G q i j t) =
      ∑ i ∈ High.row N e v, ∑ j ∈ High.row N e v, ∑ t ∈ coprimeInner T e i,
        if Nat.Coprime i q ∧ Nat.Coprime j q then G q i j t else 0 := by
    unfold coprimeRow
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hi : Nat.Coprime i q
    · rw [ite_eq_left hi, sum_filter]
      apply sum_congr rfl
      intro j _
      by_cases hj : Nat.Coprime j q
      · rw [ite_eq_left hj]
        apply sum_congr rfl
        intro t _
        exact (ite_eq_left (And.intro hi hj)).symm
      · rw [ite_eq_right hj]
        symm
        apply sum_eq_zero
        intro t _
        exact ite_eq_right (fun h => hj h.2)
    · rw [ite_eq_right hi]
      symm
      apply sum_eq_zero
      intro j _
      apply sum_eq_zero
      intro t _
      exact ite_eq_right (fun h => hi h.1)
  have hmod (i j : ℕ) :
      A.filter (fun q => Nat.Coprime i q ∧ Nat.Coprime j q) = mixedModuli Q i (j * e) := by
    ext q
    simp only [A, High.outer, mixedModuli, mem_filter, Nat.coprime_mul_iff_right]
    rw [show i.Coprime q ↔ q.Coprime i from Nat.coprime_comm,
      show j.Coprime q ↔ q.Coprime j from Nat.coprime_comm]
    tauto
  unfold High.smooth High.mean
  rw [← sum_sub_distrib]
  have hmain :
      (∑ q ∈ A,
        (bumpC ((q : ℝ) / Q) * (∑ v ∈ range e, ∑ m ∈ Icc 1 (3 * M),
          bumpC ((m : ℝ) / M) * (High.count N T β F e q v m * conj (High.center N T β F e q v m)))
        - bumpC ((q : ℝ) / Q) * (∑ v ∈ range e,
          ((M : ℂ) / q * bumpHat 0) * (q.totient : ℂ) *
           (High.expected N T β F e q v * conj (High.expected N T β F e q v))))) =
      ∑ q ∈ A, ∑ v ∈ range e, ∑ i ∈ High.row N e v, ∑ j ∈ High.row N e v,
        ∑ t ∈ coprimeInner T e i,
          if Nat.Coprime i q ∧ Nat.Coprime j q then G q i j t else 0 := by
    apply sum_congr rfl
    intro q hq
    rw [← mul_sub, ← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro v _
    exact (hlocal q hq v).trans (hrows q v)
  rw [hmain, sum_comm]
  apply sum_congr rfl
  intro v _
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [← sum_filter, hmod]
  unfold positiveDiscrepancy
  rw [mul_sum]
  rfl

end

end Chen1715.Cross

end PartCrossHighLocal

section PartCrossPower

open Finset TwinSwitch.RChenDisp SwitchSqrt

namespace Chen1715.Cross

noncomputable section

private theorem harmonicBound_rpow {η : ℝ} (hη : 0 < η) :
    ∃ B : ℝ, 0 < B ∧ ∀ (x : ℝ) (Q : ℕ),
      1 ≤ x → 0 < Q → (Q : ℝ) ≤ x →
      totientHarmonicBound (3 * Q) ≤ B * x ^ (2 * η) := by
  let L := Real.log 3 + η⁻¹
  have hL : 0 < L := add_pos (Real.log_pos (by norm_num)) (by positivity)
  refine ⟨(2 * L + 1) * (L + 1), by positivity, ?_⟩
  intro x Q hx hQ hQx
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hX : 1 ≤ x ^ η := Real.one_le_rpow hx hη.le
  have h3q : (0 : ℝ) < (3 * Q : ℕ) := by
    exact_mod_cast show 0 < 3 * Q by omega
  have hlog0 : 0 ≤ Real.log ((3 * Q : ℕ) : ℝ) := Real.log_nonneg
    (by exact_mod_cast show 1 ≤ 3 * Q by omega)
  have hlog : Real.log ((3 * Q : ℕ) : ℝ) ≤ L * x ^ η := by
    calc
      _ ≤ Real.log (3 * x) := Real.log_le_log h3q (by push_cast; gcongr)
      _ = Real.log 3 + Real.log x := Real.log_mul (by norm_num) hx0.ne'
      _ ≤ Real.log 3 + x ^ η / η := add_le_add le_rfl (Real.log_le_rpow_div hx0.le hη)
      _ ≤ _ := by
        unfold L
        rw [add_mul, div_eq_inv_mul]
        exact add_le_add (le_mul_of_one_le_right (Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)) hX) le_rfl
  unfold totientHarmonicBound
  calc
    _ ≤ (2 * (L * x^η) + 1) * (L * x^η + 1) := by gcongr
    _ ≤ ((2 * L + 1) * x^η) * ((L + 1) * x^η) := by
      gcongr <;> nlinarith
    _ = _ := by
      rw [mul_comm (2 : ℝ) η, Real.rpow_mul hx0.le, Real.rpow_two]
      ring

private theorem mixedFactor_rpow {η : ℝ} (hη : 0 < η)
    {B : ℝ} (hB : 0 < B)
    (hφ : ∀ (x : ℝ) (Q : ℕ), 1 ≤ x → 0 < Q → (Q : ℝ) ≤ x →
      totientHarmonicBound (3 * Q) ≤ B * x ^ (2 * η)) :
    ∃ K : ℝ, 0 < K ∧ ∀ (x : ℝ) (Q p j : ℕ),
      1 ≤ x → 0 < Q → 0 < p → 0 < j → (Q : ℝ) ≤ x → (p : ℝ) ≤ x →
      (j : ℝ) ≤ x^2 → mixedFactor Q p j ≤ K * x ^ (7 * η) := by
  obtain ⟨A, hA, hτ⟩ := tau_le_const_rpow η hη
  refine ⟨A^3 * (10 + 2 * η⁻¹) * B, by positivity, ?_⟩
  intro x Q p j hx hQ hp hj hQx hpx hjx
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hX : 1 ≤ x ^ η := Real.one_le_rpow hx hη.le
  have hτp : (p.divisors.card : ℝ) ≤ A * x ^ η := by
    apply (hτ p hp).trans
    gcongr
  have hτj : (j.divisors.card : ℝ) ≤ A * x ^ (2 * η) := by
    rw [Real.rpow_mul hx0.le, Real.rpow_two]
    apply (hτ j hj).trans
    gcongr
  have hpLog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp)
  have hL : 10 + 2 * Real.log (p : ℝ) ≤ (10 + 2 * η⁻¹) * x ^ η := by
    have hLog := (Real.log_le_log (by exact_mod_cast hp) hpx).trans (Real.log_le_rpow_div hx0.le hη)
    rw [div_eq_inv_mul] at hLog
    nlinarith
  have hQLog : 0 ≤ Real.log ((3 * Q : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 3 * Q by omega))
  have hQφ : 0 ≤ totientHarmonicBound (3 * Q) := by unfold totientHarmonicBound; positivity
  unfold mixedFactor
  calc
    _ ≤ (A * x ^ (2 * η)) * (A * x ^ η)^2 * ((10 + 2 * η⁻¹) * x^η) *
        (B * x ^ (2 * η)) := by gcongr; exact hφ x Q hx hQ hQx
    _ = _ := by
      rw [show (7 : ℝ) * η = (2 * η) + η + η + η + (2 * η) by ring]
      simp only [Real.rpow_add hx0]
      ring

 
theorem norm_positiveDiscrepancy_eps {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ) (Q M p j r : ℕ),
      1 ≤ x → 0 < Q → Q ≤ M → Q ≤ p → 2 ≤ p → Odd p → 0 < j → 0 < r →
      Nat.Coprime r p → (p : ℝ) ≤ x → (j : ℝ) ≤ x ^ 2 → (r : ℝ) ≤ x →
      ‖positiveDiscrepancy Q M p j r‖ ≤
        C * (x ^ ε * Real.sqrt p / Q + x ^ (-3 : ℝ)) := by
  let η := ε / 10
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨P, hP⟩ := exists_nat_ge (4 / η + 2)
  obtain ⟨B, hB, hφ⟩ := harmonicBound_rpow hη
  obtain ⟨K, hK, hmix⟩ := mixedFactor_rpow hη hB hφ
  obtain ⟨C₁, C₂, hC₁, hC₂, hdisc⟩ := norm_positiveDiscrepancy_le P
  refine ⟨C₁ * K + C₂ * B * (3 : ℝ) ^ (P + 1), by positivity, ?_⟩
  intro x Q M p j r hx hQ hQM hQp hp hpo hj hr hrp hpx hjx hrx
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hQx : (Q : ℝ) ≤ x := (by exact_mod_cast hQp : (Q : ℝ) ≤ p).trans hpx
  have hM : 0 < M := hQ.trans_le hQM
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  let Y := x ^ η
  have hY : 1 ≤ Y := Real.one_le_rpow hx hη.le
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hArith := hmix x Q p j hx hQ (by omega) hj hQx hpx hjx
  have hfac := mixedFactor_nonneg hQ (show 0 < p by omega) (j := j)
  have hfreq : C₁ * Y^2 * Real.sqrt p / Q * mixedFactor Q p j ≤
      (C₁ * K) * (x^ε * Real.sqrt p / Q) := by
    calc
      _ ≤ C₁ * Y^2 * Real.sqrt p / Q * (K * x ^ (7*η)) := by gcongr
      _ = (C₁ * K) * (x^(9*η) * Real.sqrt p / Q) := by
        unfold Y
        rw [show (9 : ℝ) * η = η + η + 7 * η by ring]
        simp only [Real.rpow_add hx0]
        ring
      _ ≤ _ := by gcongr; unfold η; linarith
  have hquot : 3 * (Q : ℝ) * r / M ≤ 3 * x := by
    have hqmR : (Q : ℝ) ≤ M := by exact_mod_cast hQM
    apply (div_le_iff₀ hM0).mpr
    calc
      _ ≤ 3 * (M : ℝ) * x := by gcongr
      _ = _ := by ring
  have hpow : (3 / Y)^P = (3 : ℝ)^P * x ^ (-(η * (P : ℝ))) := by
    rw [div_pow, div_eq_mul_inv]
    congr 1
    unfold Y
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, Real.rpow_neg hx0.le]
  have hQLog : 0 ≤ Real.log ((3 * Q : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 3 * Q by omega))
  have hQφ : 0 ≤ totientHarmonicBound (3 * Q) := by unfold totientHarmonicBound; positivity
  have hTail : C₂ * (3 * (Q : ℝ) * r / M) * (3 / Y)^P * totientHarmonicBound (3 * Q) ≤
      (C₂ * B * (3 : ℝ)^(P+1)) * x ^ (-3 : ℝ) := by
    calc
      _ ≤ C₂ * (3 * x) * (3 / Y)^P * (B * x^(2*η)) := by gcongr; exact hφ x Q hx hQ hQx
      _ = (C₂ * B * (3 : ℝ)^(P+1)) * x ^ (1 - η * (P : ℝ) + 2 * η) := by
        rw [hpow, pow_succ, sub_eq_add_neg, Real.rpow_add hx0, Real.rpow_add hx0, Real.rpow_one]
        ring
      _ ≤ _ := by
        gcongr
        have hP' := mul_le_mul_of_nonneg_left hP hη.le
        have heq : η * (4 / η + 2) = 4 + 2 * η := by field_simp
        rw [heq] at hP'
        linarith
  apply (hdisc Q M p j r Y hQ hM hQp hp hpo hj.ne' hr hrp hY).trans
  apply (add_le_add hfreq hTail).trans
  nlinarith [mul_nonneg (show 0 ≤ C₂ * B * (3 : ℝ) ^ (P + 1) by positivity)
      (show 0 ≤ x ^ ε * Real.sqrt p / Q by positivity),
    mul_nonneg (mul_nonneg hC₁.le hK.le) (show 0 ≤ x ^ (-3 : ℝ) by positivity)]

end

end Chen1715.Cross

end PartCrossPower

section PartCrossHighBound

open Finset SwitchSqrt
open scoped Classical ComplexConjugate

namespace Chen1715.Cross

noncomputable section

private theorem coprimeInner_subset (T : Finset ℕ) (e i : ℕ) : coprimeInner T e i ⊆ T :=
  (filter_subset _ _).trans (filter_subset _ _)

private theorem row_subset (N e v : ℕ) : High.row N e v ⊆ Ioc N (2 * N) :=
  filter_subset _ _

 
theorem norm_high_mixed_le (M N Q : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ)
    (e : ℕ) (D : ℝ) (hD : 0 ≤ D) (hT : ∀ t ∈ T, Odd t)
    (h : ∀ v ∈ range e, ∀ i ∈ High.row N e v, ∀ j ∈ High.row N e v,
      ∀ t ∈ coprimeInner T e i, F i ≠ 0 → ‖positiveDiscrepancy Q M i (j * e) t‖ ≤ D) :
    ‖High.smooth M Q e (High.count N T β F e) (High.center N T β F e) -
      High.mean M N Q T β F e‖ ≤
      D * (∑ t ∈ T, ‖β t‖) *
        ∑ v ∈ range e, (∑ i ∈ High.row N e v, |F i|) *
          (∑ j ∈ High.row N e v, ‖High.link T β F e j‖) := by
  rw [high_mixed_eq M N Q T β F e hT]
  let S := ∑ t ∈ T, ‖β t‖
  have hS : 0 ≤ S := sum_nonneg (fun t _ => norm_nonneg (β t))
  calc
    _ ≤ ∑ v ∈ range e, ∑ i ∈ High.row N e v, ∑ j ∈ High.row N e v,
        ∑ t ∈ coprimeInner T e i, (|F i| * ‖High.link T β F e j‖ * D) * ‖β t‖ := by
      refine (norm_sum_le _ _).trans (sum_le_sum ?_)
      intro v hv
      refine (norm_sum_le _ _).trans (sum_le_sum ?_)
      intro i hi
      refine (norm_sum_le _ _).trans (sum_le_sum ?_)
      intro j hj
      refine (norm_sum_le _ _).trans (sum_le_sum ?_)
      intro t ht
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj]
      by_cases hi0 : F i = 0
      · simp [hi0]
      have ht' := h v hv i hi j hj t ht hi0
      calc
        _ ≤ |F i| * ‖β t‖ * ‖High.link T β F e j‖ * D := by gcongr
        _ = _ := by ring
    _ ≤ ∑ v ∈ range e, ∑ i ∈ High.row N e v, ∑ j ∈ High.row N e v,
        (|F i| * ‖High.link T β F e j‖ * D) * S := by
      refine sum_le_sum (fun v _ => sum_le_sum (fun i _ => sum_le_sum (fun j _ => ?_)))
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum_of_subset_of_nonneg (coprimeInner_subset T e i) (fun t _ _ => norm_nonneg (β t))
    _ = _ := by
      change _ = D * S * ∑ v ∈ range e, (∑ i ∈ High.row N e v, |F i|) *
        (∑ j ∈ High.row N e v, ‖High.link T β F e j‖)
      rw [mul_sum]
      apply sum_congr rfl
      intro v _
      rw [sum_mul, mul_sum]
      apply sum_congr rfl
      intro i _
      calc
        _ = (∑ j ∈ High.row N e v, |F i| * ‖High.link T β F e j‖) * (D * S) := by
          rw [sum_mul]
          apply sum_congr rfl
          intro j _
          ring
        _ = _ := by rw [← mul_sum]; ring

private theorem norm_link_le (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ)
    (e i : ℕ) (T₀ : ℕ) (B W : ℝ) (hT₀ : 0 < T₀) (hT : T ⊆ Icc T₀ (4 * T₀))
    (hβ : ∀ t ∈ T, ‖β t‖ ≤ B) (hB : 0 ≤ B) (hFi : |F i| ≤ W) :
    ‖High.link T β F e i‖ ≤ 4 * B * W := by
  have hW : 0 ≤ W := (abs_nonneg _).trans hFi
  have hcard : (High.inner T e).card ≤ 4 * T₀ := by
    calc
      _ ≤ (Icc T₀ (4 * T₀)).card := card_le_card ((filter_subset _ _).trans hT)
      _ ≤ _ := by rw [Nat.card_Icc]; omega
  have hT0 : (0 : ℝ) < T₀ := by exact_mod_cast hT₀
  unfold High.link
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _t ∈ High.inner T e, B / (T₀ : ℝ) * W := by
      apply sum_le_sum
      intro t ht
      have ht' : t ∈ T := (mem_filter.mp ht).1
      have ht₀ : (T₀ : ℝ) ≤ t := by exact_mod_cast (mem_Icc.mp (hT ht')).1
      rw [norm_mul, norm_div, Complex.norm_natCast]
      by_cases hc : Nat.Coprime i t
      · rw [ite_eq_left hc, Complex.norm_real, Real.norm_eq_abs]
        have hb : ‖β t‖ / t ≤ B / (T₀ : ℝ) :=
          (div_le_div_of_nonneg_right (hβ t ht') (Nat.cast_nonneg _)).trans
            (div_le_div_of_nonneg_left hB hT0 ht₀)
        exact mul_le_mul hb hFi (abs_nonneg _) (by positivity)
      · rw [ite_eq_right hc, norm_zero, mul_zero]
        positivity
    _ = ((High.inner T e).card : ℝ) * (B / (T₀ : ℝ) * W) := by simp
    _ ≤ ((4 * T₀ : ℕ) : ℝ) * (B / (T₀ : ℝ) * W) := by gcongr
    _ = _ := by push_cast; field_simp

private theorem card_high_row_le (N e v : ℕ) :
    (High.row N e v).card ≤ N / e + 1 := by
  calc
    _ ≤ (range (N / e + 1)).card := by
      apply card_le_card_of_injOn (fun i : ℕ => (i - N) / e)
      · intro i hi
        change i ∈ High.row N e v at hi
        have hii := (mem_Ioc.mp (row_subset N e v hi)).2
        exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : i - N ≤ N)))
      · intro i hi j hj h
        change i ∈ High.row N e v at hi
        change j ∈ High.row N e v at hj
        change (i - N) / e = (j - N) / e at h
        have hiN := (mem_Ioc.mp (row_subset N e v hi)).1
        have hjN := (mem_Ioc.mp (row_subset N e v hj)).1
        have hmod : i ≡ j [MOD e] := (mem_filter.mp hi).2.2.trans (mem_filter.mp hj).2.2.symm
        have hrem := hmod.sub hiN.le hjN.le (Nat.ModEq.refl N)
        change (i - N) % e = (j - N) % e at hrem
        have hsum := Nat.mod_add_div (i - N) e
        have hsum' := Nat.mod_add_div (j - N) e
        rw [hrem, h, hsum'] at hsum
        omega
    _ = _ := card_range _

private theorem sum_card_high_row_le (N e : ℕ) :
    ∑ v ∈ range e, (High.row N e v).card ≤ N := by
  have hdisj : (range e : Set ℕ).PairwiseDisjoint (High.row N e) := by
    intro v _ w _ hvw
    apply disjoint_left.mpr
    intro i hi hj
    exact hvw ((mem_filter.mp hi).2.2.symm.trans (mem_filter.mp hj).2.2)
  rw [← card_biUnion hdisj]
  calc
    _ ≤ (Ioc N (2 * N)).card := by
      apply card_le_card
      intro i hi
      obtain ⟨v, _, hv⟩ := mem_biUnion.mp hi
      exact row_subset N e v hv
    _ = _ := by rw [Nat.card_Ioc]; omega

 
theorem norm_high_mixed_eps {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x B W : ℝ) (M N Q e T₀ : ℕ)
      (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ),
      1 ≤ x → 0 ≤ B → 0 ≤ W → 0 < Q → Q ≤ M → Q ≤ N → 0 < e → 0 < T₀ →
      (2 * N : ℝ) ≤ x → (2 * N : ℝ) * e ≤ x^2 → (4 * T₀ : ℝ) ≤ x →
      T ⊆ Icc T₀ (4 * T₀) → (∀ t ∈ T, Odd t) → (∀ t ∈ T, ‖β t‖ ≤ B) →
      (∀ i ∈ Ioc N (2 * N), |F i| ≤ W) →
      (∀ i ∈ Ioc N (2 * N), F i ≠ 0 → Odd i) →
      ‖High.smooth M Q e (High.count N T β F e) (High.center N T β F e) -
        High.mean M N Q T β F e‖ ≤
        C * B^2 * W^2 * T₀ * N * ((N / e + 1 : ℕ) : ℝ) *
          (x^ε * Real.sqrt N / Q + x ^ (-3 : ℝ)) := by
  obtain ⟨K, hK, hdisc⟩ := norm_positiveDiscrepancy_eps hε
  refine ⟨32 * K, by positivity, ?_⟩
  intro x B W M N Q e T₀ T β F hx hB hW hQ hQM hQN he hT₀ hNx hNex hT₀x hT hodd hβ hF hFo
  let D := 2 * K * (x^ε * Real.sqrt N / Q + x ^ (-3 : ℝ))
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hD : 0 ≤ D := by unfold D; positivity
  have hd (v : ℕ) (_ : v ∈ range e) (i : ℕ) (hi : i ∈ High.row N e v)
      (j : ℕ) (hj : j ∈ High.row N e v) (t : ℕ) (ht : t ∈ coprimeInner T e i)
      (hFi : F i ≠ 0) : ‖positiveDiscrepancy Q M i (j * e) t‖ ≤ D := by
    have hiN := mem_Ioc.mp (row_subset N e v hi)
    have hjN := mem_Ioc.mp (row_subset N e v hj)
    have htT := mem_Icc.mp (hT (coprimeInner_subset T e i ht))
    have hti : Nat.Coprime t i := (mem_filter.mp ht).2.symm
    have hip : (i : ℝ) ≤ 2 * N := by exact_mod_cast hiN.2
    have hjp : (j : ℝ) ≤ 2 * N := by exact_mod_cast hjN.2
    have hjx : ((j * e : ℕ) : ℝ) ≤ x^2 := by
      push_cast
      exact (mul_le_mul_of_nonneg_right hjp (Nat.cast_nonneg _)).trans hNex
    have htx : (t : ℝ) ≤ x := (by exact_mod_cast htT.2 : (t : ℝ) ≤ 4*T₀).trans hT₀x
    have hsqrt : Real.sqrt (i : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
      calc
        _ ≤ Real.sqrt (4 * (N : ℝ)) := Real.sqrt_le_sqrt (by linarith)
        _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
    apply (hdisc x Q M i (j * e) t hx hQ hQM (by omega) (by omega)
      (hFo i (row_subset N e v hi) hFi) (Nat.mul_pos (by omega) he) (hT₀.trans_le htT.1)
      hti (hip.trans hNx) hjx htx).trans
    unfold D
    calc
      _ ≤ K * (x^ε * (2 * Real.sqrt N) / Q + x ^ (-3 : ℝ)) := by gcongr
      _ ≤ K * (x^ε * (2 * Real.sqrt N) / Q + 2 * x ^ (-3 : ℝ)) := by
        exact mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (le_mul_of_one_le_left (by positivity) (by norm_num))) hK.le
      _ = _ := by ring
  have hβsum : ∑ t ∈ T, ‖β t‖ ≤ 4 * (T₀ : ℝ) * B := by
    have hcard : T.card ≤ 4 * T₀ := (card_le_card hT).trans (by rw [Nat.card_Icc]; omega)
    calc
      _ ≤ ∑ _t ∈ T, B := sum_le_sum hβ
      _ = (T.card : ℝ) * B := by simp
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hB
  have hRow :
      ∑ v ∈ range e, (∑ i ∈ High.row N e v, |F i|) *
          (∑ j ∈ High.row N e v, ‖High.link T β F e j‖) ≤
        (N : ℝ) * ((N / e + 1 : ℕ) : ℝ) * (4 * B * W) * W := by
    calc
      _ ≤ ∑ v ∈ range e, ((High.row N e v).card : ℝ) *
          ((((N / e + 1 : ℕ) : ℝ) * (4 * B * W)) * W) := by
        apply sum_le_sum
        intro v _
        have hFv : ∑ i ∈ High.row N e v, |F i| ≤ ((High.row N e v).card : ℝ) * W :=
          (sum_le_sum (fun i hi => hF i (row_subset N e v hi))).trans_eq (by simp)
        have hLv : (∑ j ∈ High.row N e v, ‖High.link T β F e j‖) ≤
            ((N / e + 1 : ℕ) : ℝ) * (4 * B * W) := by
          calc
            _ ≤ ∑ _j ∈ High.row N e v, 4 * B * W := by
              apply sum_le_sum
              intro j hj
              exact norm_link_le T β F e j T₀ B W hT₀ hT hβ hB (hF j (row_subset N e v hj))
            _ = ((High.row N e v).card : ℝ) * (4 * B * W) := by simp
            _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_high_row_le N e v)
              (by positivity)
        calc
          _ ≤ (((High.row N e v).card : ℝ) * W) *
              (((N / e + 1 : ℕ) : ℝ) * (4 * B * W)) :=
            mul_le_mul hFv hLv (sum_nonneg (fun _ _ => norm_nonneg _)) (by positivity)
          _ = _ := by ring
      _ = (∑ v ∈ range e, ((High.row N e v).card : ℝ)) *
          ((((N / e + 1 : ℕ) : ℝ) * (4 * B * W)) * W) := (sum_mul ..).symm
      _ ≤ (N : ℝ) * ((((N / e + 1 : ℕ) : ℝ) * (4 * B * W)) * W) := by
        have hc : (∑ v ∈ range e, ((High.row N e v).card : ℝ)) ≤ (N : ℝ) := by
          exact_mod_cast sum_card_high_row_le N e
        exact mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by ring
  apply (norm_high_mixed_le M N Q T β F e D hD hodd hd).trans
  calc
    _ ≤ D * (4 * (T₀ : ℝ) * B) * ((N : ℝ) * ((N / e + 1 : ℕ) : ℝ) * (4 * B * W) * W) := by
      gcongr
    _ = _ := by unfold D; ring

end

end Chen1715.Cross

end PartCrossHighBound
