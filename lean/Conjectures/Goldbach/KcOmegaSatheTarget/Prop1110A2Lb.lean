import Mathlib
import Conjectures.Goldbach.KcOmegaSatheTarget.Prop1110A2Ld
import Conjectures.Goldbach.KcOmegaWeightTail
import Conjectures.Goldbach.KcOmegaMertensSmooth

/-!
# Step 4 of Proposition 11.10: the sums `Σ1`, `Σ2` via Lemmas 11.5 and 11.6 (KOA)

`KOB2L.Ysum` is `S*(N)` times the sum `Y` of KcOmegaWeightTail (with `x = X1 = N`, `b = N`,
`l = 1`); its tail is bounded by the first estimate of that lemma, and the sum with the
divisibility condition by its second estimate together with KcOmegaMertensSmooth (c).
Both are applied with `R' = (R + p_R)/2`, which has the same primes below it as `R`.
-/

namespace KcSatheTarget

noncomputable section

open Finset Filter
open scoped BigOperators Classical

namespace KOA2L

/-! ## The weights -/

def wT (N x : ℕ) : ℝ :=
  if x.Coprime N ∧ Even ((N:ℤ) * (x:ℤ)) then
    ∏ p ∈ x.primeFactors.filter (fun p => 2 < p), ((p:ℝ) - 1) / ((p:ℝ) - 2) else 0

def wF (flat : Bool) (N x : ℕ) : ℝ :=
  if flat then (if Squarefree x then (1:ℝ) else 0) * wT N x else wT N x

lemma wT_nonneg (N x : ℕ) : 0 ≤ wT N x := by
  unfold wT
  split_ifs
  · apply Finset.prod_nonneg
    intro p hp
    have : (2:ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2
    apply div_nonneg <;> linarith
  · exact le_rfl

lemma wF_nonneg (flat : Bool) (N x : ℕ) : 0 ≤ wF flat N x := by
  unfold wF
  cases flat
  · simpa using wT_nonneg N x
  · simp only [if_true]
    apply mul_nonneg _ (wT_nonneg N x)
    split_ifs <;> norm_num

lemma rSel_eq' (flat : Bool) (N n : ℕ) : rSel flat N n = Sstar N * wF flat N n := by
  have he : Even (N * n) ↔ Even ((N:ℤ) * (n:ℤ)) := by
    rw [← Nat.cast_mul, Int.even_natCast]
  have key : SNe N n = Sstar N * wT N n := by
    unfold SNe wT rhoFn
    by_cases h : Nat.Coprime n N ∧ Even (N * n)
    · rw [if_pos h, if_pos ⟨h.1, he.mp h.2⟩]
    · rw [if_neg h, if_neg (fun h' => h ⟨h'.1, he.mpr h'.2⟩), mul_zero]
  unfold rSel wF
  cases flat
  · simp only [Bool.false_eq_true, if_false, key]
  · simp only [if_true, key]; ring

/-! ## The sums of KcOmegaWeightTail and KcOmegaMertensSmooth -/

def YlS (flat : Bool) (N r : ℕ) (S : ℕ → Prop) (u : ℝ) : ℝ :=
  ∑ x ∈ Finset.range (N + 1),
    if 1 ≤ x ∧ S x ∧ ArithmeticFunction.cardFactors x = r ∧
        (x:ℝ) * ((x.primeFactors.sup id : ℕ) : ℝ) ≤ (N:ℝ) ∧
        u ≤ Real.log (N:ℝ) / Real.log ((N:ℝ) / (x:ℝ)) then
      wF flat N x * (Real.log (N:ℝ) / Real.log ((N:ℝ) / (x:ℝ))) / (x:ℝ) else 0

def MxS (flat : Bool) (N r : ℕ) (S : ℕ → Prop) : ℝ :=
  ∑ x ∈ Finset.range (Nat.floor ((N:ℝ) ^ (r:ℝ)) + 1),
    if 1 ≤ x ∧ S x ∧ ArithmeticFunction.cardFactors x = r ∧ ∀ p ∈ x.primeFactors, (p:ℝ) ≤ (N:ℝ)
    then wF flat N x / (x:ℝ) else 0

def MrD3 (flat : Bool) (N r : ℕ) (V : Finset ℕ) : ℝ :=
  ∑ x ∈ (Finset.range (Nat.floor ((3 * (N:ℝ)) ^ (r:ℝ)) + 1)).filter
      (fun x : ℕ => (∀ p ∈ x.primeFactors, ((p:ℕ):ℝ) ≤ (N:ℝ)) ∧ ∀ p ∈ V, ¬ p ∣ x),
    if 1 ≤ x ∧ ArithmeticFunction.cardFactors x = r then wF flat N x / (x:ℝ) else 0

lemma sup_eq_Pplus {d : ℕ} (h : d.primeFactors.Nonempty) :
    (d.primeFactors.sup id : ℕ) = Pplus d := by
  unfold Pplus
  rw [dif_pos h, Finset.max'_eq_sup', Finset.sup'_eq_sup]

lemma Ysum_eq (flat : Bool) (N r : ℕ) (hr : 1 ≤ r) (S : ℕ → Prop) (u : ℝ) :
    KOB2L.Ysum flat N r S u = Sstar N * YlS flat N r S u := by
  unfold KOB2L.Ysum YlS
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hΩ : ArithmeticFunction.cardFactors d = r
  · have hd : 1 < d := by
      by_contra h
      push_neg at h
      interval_cases d <;> simp at hΩ <;> omega
    have hne : d.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hd
    rw [sup_eq_Pplus hne, rSel_eq']
    unfold KOB2L.vfun
    split_ifs <;> ring
  · have h1 : ¬ (1 ≤ d ∧ S d ∧ ArithmeticFunction.cardFactors d = r ∧
        (d:ℝ) * (Pplus d : ℝ) ≤ (N:ℝ) ∧ u ≤ KOB2L.vfun N d) := fun h => hΩ h.2.2.1
    have h2 : ¬ (1 ≤ d ∧ S d ∧ ArithmeticFunction.cardFactors d = r ∧
        (d:ℝ) * ((d.primeFactors.sup id : ℕ) : ℝ) ≤ (N:ℝ) ∧
        u ≤ Real.log (N:ℝ) / Real.log ((N:ℝ) / (d:ℝ))) := fun h => hΩ h.2.2.1
    rw [if_neg h1, if_neg h2, mul_zero]

lemma Mx_le (flat : Bool) (N r : ℕ) (hN : 1 ≤ N) (V : Finset ℕ) :
    MxS flat N r (fun d => ∀ p ∈ V, ¬ p ∣ d) ≤ MrD3 flat N r V := by
  unfold MxS MrD3
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hsub : Finset.range (Nat.floor ((N:ℝ) ^ (r:ℝ)) + 1) ⊆
      Finset.range (Nat.floor ((3 * (N:ℝ)) ^ (r:ℝ)) + 1) := by
    apply Finset.range_subset_range.mpr
    apply Nat.add_le_add_right
    apply Nat.floor_le_floor
    exact Real.rpow_le_rpow (by linarith) (by linarith) (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_).trans (le_of_eq ?_)
  · intro x _ _
    split_ifs
    · exact div_nonneg (wF_nonneg flat N x) (Nat.cast_nonneg x)
    · exact le_rfl
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h1 : (∀ p ∈ x.primeFactors, (p:ℝ) ≤ (N:ℝ)) ∧ ∀ p ∈ V, ¬ p ∣ x
  · rw [if_pos h1]
    by_cases h2 : 1 ≤ x ∧ ArithmeticFunction.cardFactors x = r
    · rw [if_pos ⟨h2.1, h1.2, h2.2, h1.1⟩, if_pos h2]
    · rw [if_neg (fun h => h2 ⟨h.1, h.2.2.1⟩), if_neg h2]
  · rw [if_neg h1, if_neg (fun h => h1 ⟨h.2.2.2, h.2.1⟩)]

/-! ## The two estimates -/

lemma ysum_bounds (R : ℝ) (hR : 0 < R) : ∃ K : ℝ, 1 ≤ K ∧ ∃ γR : ℝ, 0 < γR ∧ ∃ N₀ : ℕ,
    ∀ N : ℕ, N₀ ≤ N → ∀ (flat : Bool), DivCond flat R N → ∀ j : ℕ, 1 ≤ j - 1 - varpi N →
    ((j:ℝ) - 1 - (varpi N : ℝ)) ≤ R * Real.log (Real.log (N:ℝ)) →
  (∀ u0 : ℝ, 2 ≤ u0 → u0 ≤ Real.log (N:ℝ) ^ ((1:ℝ)/2) →
    KOB2L.Ysum flat N (j - 1) (fun _ => True) u0 ≤ K * u0 * Real.exp (-u0) *
      (Sstar N * (mN N ^ (j - 1 - varpi N) / (Nat.factorial (j - 1 - varpi N) : ℝ)))) ∧
  (∀ γ : ℝ, 0 < γ → γ ≤ γR → ∀ V : Finset ℕ,
    (∀ p ∈ V, p.Prime ∧ Odd p ∧ (p:ℝ) ≤ N ∧ ¬ p ∣ N) →
    γ * (mN N + 2) ≤ ∑ p ∈ V, ((p:ℝ) - 1) / ((p:ℝ) * ((p:ℝ) - 2)) →
    ∀ u0 : ℝ, 2 ≤ u0 → u0 ≤ Real.log (N:ℝ) ^ ((1:ℝ)/2) →
    KOB2L.Ysum flat N (j - 1) (fun d => ∀ p ∈ V, ¬ p ∣ d) 1 ≤
      K * u0 * (Real.exp (-γ * ((j - 1 - varpi N : ℕ) : ℝ)) + Real.exp (-u0)) *
        (Sstar N * (mN N ^ (j - 1 - varpi N) / (Nat.factorial (j - 1 - varpi N) : ℝ)))) := by
  have hpR := lt_pR R
  set R' : ℝ := (R + (pR R : ℝ)) / 2 with hR'def
  have hRR' : R < R' := by linarith
  have hR'0 : 0 < R' := by linarith
  have hR'p : R' < (pR R : ℝ) := by linarith
  obtain ⟨K4, hK4, x0, hW⟩ := Conjectures.Goldbach.KcOmegaWeightTail R' hR'0
  obtain ⟨K3, hK3, x3, hM⟩ := Conjectures.Goldbach.KcOmegaMertensSmooth R' hR'0
  have hpR' := lt_pR R'
  set Rp' : ℝ := (R' + (pR R' : ℝ)) / 2 with hRp'def
  have hRp' : R' < Rp' := by linarith
  set γR : ℝ := min (1/2) (1 - R' / Rp') with hγRdef
  have hγR : 0 < γR := lt_min (by norm_num) (by
    have : R' / Rp' < 1 := (div_lt_one (by linarith)).mpr hRp'
    linarith)
  set τ : ℝ := 1 - R / R' with hτdef
  have hτ0 : 0 < τ := by
    have : R / R' < 1 := (div_lt_one hR'0).mpr hRR'
    linarith
  obtain ⟨N1, hN1⟩ := sN_small τ hτ0
  have htN : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨N2, hN2⟩ := eventually_atTop.1 (htN.eventually (eventually_ge_atTop (max 1 (max x0 x3))))
  refine ⟨K3 + K4, by linarith, γR, hγR, max N1 N2, ?_⟩
  intro N hN flat hdiv j hj1 hjR
  obtain ⟨hL21, hsτ, _⟩ := hN1 N (le_trans (le_max_left _ _) hN)
  have hNx : max 1 (max x0 x3) ≤ (N:ℝ) := hN2 N (le_trans (le_max_right _ _) hN)
  have hN1r : (1:ℝ) ≤ N := le_trans (le_max_left _ _) hNx
  have hx0 : x0 ≤ (N:ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hNx
  have hx3 : x3 ≤ (N:ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hNx
  have hN1' : 1 ≤ N := by exact_mod_cast hN1r
  have hb0 : (N:ℤ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hN1')
  have hbx : ((Int.natAbs (N:ℤ) : ℕ) : ℝ) ≤ (N:ℝ) := by rw [Int.natAbs_natCast]
  set r' : ℕ := j - 1 - varpi N with hr'
  have hj : j - 1 = r' + varpi N := by omega
  have hr1 : 1 ≤ j - 1 := by omega
  -- r' ≤ R' m
  have hrR : (r':ℝ) ≤ R * Real.log (Real.log (N:ℝ)) := by
    have : ((r':ℕ):ℝ) = (j:ℝ) - 1 - (varpi N : ℝ) := by
      rw [hr']
      have h3 : varpi N + 1 ≤ j := by omega
      rw [Nat.sub_sub, Nat.cast_sub (by omega)]
      push_cast; ring
    rw [this]; exact hjR
  have hmN : mN N = Real.log (Real.log (N:ℝ)) - sN N := rfl
  have hrm : (r':ℝ) ≤ R' * mN N := by
    rw [hmN]
    have h1 : R' * (Real.log (Real.log (N:ℝ)) - sN N) ≥
        R' * ((1 - τ) * Real.log (Real.log (N:ℝ))) :=
      mul_le_mul_of_nonneg_left (by linarith) hR'0.le
    have h2 : R' * ((1 - τ) * Real.log (Real.log (N:ℝ))) = R * Real.log (Real.log (N:ℝ)) := by
      rw [hτdef]; field_simp; ring
    linarith
  have hm0 : 0 ≤ mN N := by
    have : 0 ≤ (r':ℝ) := Nat.cast_nonneg _
    have h := mul_pos hR'0 (by
      rw [hmN]
      have : τ * Real.log (Real.log (N:ℝ)) < Real.log (Real.log (N:ℝ)) := by
        have hτ1 : τ < 1 := by rw [hτdef]; have := div_pos hR hR'0; linarith
        nlinarith
      linarith : (0:ℝ) < mN N)
    have : 0 < mN N := by
      rw [hmN]
      have hτ1 : τ < 1 := by rw [hτdef]; have := div_pos hR hR'0; linarith
      nlinarith
    exact this.le
  have hdivR' : flat = false → ∀ p : ℕ, Nat.Prime p → (p:ℝ) ≤ R' → p ∣ N := by
    intro hf p hp hpR'
    rcases hdiv with h | h
    · rw [hf] at h; exact absurd h (by simp)
    · apply h p hp
      by_contra hc
      push_neg at hc
      have hle : pR R ≤ p := Nat.sInf_le ⟨hp, hc⟩
      have : (pR R : ℝ) ≤ p := by exact_mod_cast hle
      linarith
  have hsqrt : (N:ℝ) ^ (1/2:ℝ) ≤ (N:ℝ) := by
    calc (N:ℝ) ^ (1/2:ℝ) ≤ (N:ℝ) ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hN1r (by norm_num)
      _ = N := Real.rpow_one _
  have hT0 : 0 ≤ mN N ^ r' / (Nat.factorial r' : ℝ) := by positivity
  have hS0 := Sstar_nonneg N
  -- the three inputs, for the weight `wF flat`
  have hY1 : ∀ u0 : ℝ, 2 ≤ u0 → u0 ≤ Real.log (N:ℝ) ^ ((1:ℝ)/2) →
      YlS flat N (r' + varpi N) (fun _ => True) u0 ≤
        K4 * u0 * Real.exp (-u0) * (mN N ^ r' / (Nat.factorial r' : ℝ)) := by
    intro u0 hu2 hu
    obtain ⟨hW1, hW2⟩ := hW (N:ℝ) hx0 (N:ℤ) hb0 hbx r' hrm (N:ℝ) u0 hsqrt (by linarith) hu2 hu
      (fun _ => True) 1 (Or.inl rfl)
    simp only [Int.natAbs_natCast, Int.natCast_dvd_natCast, Int.even_natCast,
      Nat.floor_natCast, pow_one] at hW1 hW2
    cases flat
    · simpa only [YlS, wF, wT, mN, sN, varpi, Bool.false_eq_true, ite_false] using (hW2 (hdivR' rfl)).1
    · simpa only [YlS, wF, wT, mN, sN, varpi, ite_true] using hW1.1
  have hY2 : ∀ (S : ℕ → Prop) (u0 : ℝ), 2 ≤ u0 → u0 ≤ Real.log (N:ℝ) ^ ((1:ℝ)/2) →
      YlS flat N (r' + varpi N) S 1 ≤ u0 * MxS flat N (r' + varpi N) S +
        K4 * u0 * Real.exp (-u0) * (mN N ^ r' / (Nat.factorial r' : ℝ)) := by
    intro S u0 hu2 hu
    obtain ⟨hW1, hW2⟩ := hW (N:ℝ) hx0 (N:ℤ) hb0 hbx r' hrm (N:ℝ) u0 hsqrt (by linarith) hu2 hu
      S 1 (Or.inl rfl)
    simp only [Int.natAbs_natCast, Int.natCast_dvd_natCast, Int.even_natCast,
      Nat.floor_natCast, pow_one] at hW1 hW2
    cases flat
    · simpa only [YlS, MxS, wF, wT, mN, sN, varpi, Bool.false_eq_true, ite_false] using (hW2 (hdivR' rfl)).2
    · simpa only [YlS, MxS, wF, wT, mN, sN, varpi, ite_true] using hW1.2
  have hM3 : ∀ γ : ℝ, 0 < γ → γ ≤ γR → ∀ V : Finset ℕ,
      (∀ p ∈ V, p.Prime ∧ Odd p ∧ (p:ℝ) ≤ N ∧ ¬ p ∣ N) →
      γ * (mN N + 2) ≤ ∑ p ∈ V, ((p:ℝ) - 1) / ((p:ℝ) * ((p:ℝ) - 2)) →
      MrD3 flat N (r' + varpi N) V ≤ K3 * Real.exp (-γ * (r':ℝ)) *
        (mN N ^ r' / (Nat.factorial r' : ℝ)) := by
    intro γ hγ hγR' V hV hsum
    obtain ⟨_, _, hc, hd⟩ := hM (N:ℝ) hx3 (N:ℤ) hb0 hbx r' hrm
    simp only [Int.natAbs_natCast, Int.natCast_dvd_natCast, Int.even_natCast,
      Int.odd_coe_nat] at hc hd
    have hV' : ∀ p ∈ V, Nat.Prime p ∧ Odd p ∧ (p:ℝ) ≤ (N:ℝ) ∧ ¬ p ∣ N := hV
    have htp : (∑ x ∈ V, if x = 2 then (if Odd N then (1:ℝ)/2 else 0)
        else if 2 < x ∧ ¬ x ∣ N then ((x:ℝ) - 1) / ((x:ℝ) * ((x:ℝ) - 2)) else 0) =
        ∑ p ∈ V, ((p:ℝ) - 1) / ((p:ℝ) * ((p:ℝ) - 2)) := by
      apply Finset.sum_congr rfl
      intro p hp
      obtain ⟨hpP, hpo, _, hpN⟩ := hV p hp
      have hp2 : p ≠ 2 := by
        rintro rfl; exact (Nat.not_even_iff_odd.mpr hpo) even_two
      have hp3 : 2 < p := lt_of_le_of_ne hpP.two_le (Ne.symm hp2)
      rw [if_neg hp2, if_pos ⟨hp3, hpN⟩]
    have hsum' : γ * (mN N + 2) ≤ ∑ x ∈ V, if x = 2 then (if Odd N then (1:ℝ)/2 else 0)
        else if 2 < x ∧ ¬ x ∣ N then ((x:ℝ) - 1) / ((x:ℝ) * ((x:ℝ) - 2)) else 0 := by
      rw [htp]; exact hsum
    cases flat
    · simpa only [MrD3, wF, wT, mN, sN, varpi, Bool.false_eq_true, ite_false] using
        (hd (hdivR' rfl)).2.2 γ hγ (hγR'.trans (min_le_right _ _)) V hV' hsum'
    · simpa only [MrD3, wF, wT, mN, sN, varpi, ite_true] using
        hc γ hγ (hγR'.trans (min_le_left _ _)) V hV' hsum'
  refine ⟨?_, ?_⟩
  · intro u0 hu2 hu
    rw [hj, Ysum_eq flat N _ (by omega)]
    have h := hY1 u0 hu2 hu
    have h2 : Sstar N * YlS flat N (r' + varpi N) (fun _ => True) u0 ≤
        Sstar N * (K4 * u0 * Real.exp (-u0) * (mN N ^ r' / (Nat.factorial r' : ℝ))) :=
      mul_le_mul_of_nonneg_left h hS0
    have h3 : Sstar N * (K4 * u0 * Real.exp (-u0) * (mN N ^ r' / (Nat.factorial r' : ℝ))) ≤
        (K3 + K4) * u0 * Real.exp (-u0) * (Sstar N * (mN N ^ r' / (Nat.factorial r' : ℝ))) := by
      have e : Sstar N * (K4 * u0 * Real.exp (-u0) * (mN N ^ r' / (Nat.factorial r' : ℝ))) =
          K4 * (u0 * Real.exp (-u0) * (Sstar N * (mN N ^ r' / (Nat.factorial r' : ℝ)))) := by ring
      have e2 : (K3 + K4) * u0 * Real.exp (-u0) * (Sstar N * (mN N ^ r' / (Nat.factorial r' : ℝ))) =
          (K3 + K4) * (u0 * Real.exp (-u0) * (Sstar N * (mN N ^ r' / (Nat.factorial r' : ℝ)))) := by
        ring
      rw [e, e2]
      apply mul_le_mul_of_nonneg_right (by linarith)
      have : 0 ≤ u0 := by linarith
      positivity
    linarith
  · intro γ hγ hγR' V hV hsum u0 hu2 hu
    rw [hj, Ysum_eq flat N _ (by omega)]
    have h1 := hY2 (fun d => ∀ p ∈ V, ¬ p ∣ d) u0 hu2 hu
    have h2 := Mx_le flat N (r' + varpi N) hN1' V
    have h3 := hM3 γ hγ hγR' V hV hsum
    set T := mN N ^ r' / (Nat.factorial r' : ℝ) with hT
    have hu0 : 0 ≤ u0 := by linarith
    have h4 : YlS flat N (r' + varpi N) (fun d => ∀ p ∈ V, ¬ p ∣ d) 1 ≤
        u0 * (K3 * Real.exp (-γ * (r':ℝ)) * T) + K4 * u0 * Real.exp (-u0) * T := by
      have := mul_le_mul_of_nonneg_left (h2.trans h3) hu0
      linarith
    have h5 : Sstar N * YlS flat N (r' + varpi N) (fun d => ∀ p ∈ V, ¬ p ∣ d) 1 ≤
        Sstar N * (u0 * (K3 * Real.exp (-γ * (r':ℝ)) * T) + K4 * u0 * Real.exp (-u0) * T) :=
      mul_le_mul_of_nonneg_left h4 hS0
    have hX : 0 ≤ u0 * (Sstar N * T) := by positivity
    have he1 : 0 ≤ Real.exp (-γ * (r':ℝ)) := (Real.exp_pos _).le
    have he2 : 0 ≤ Real.exp (-u0) := (Real.exp_pos _).le
    have e : Sstar N * (u0 * (K3 * Real.exp (-γ * (r':ℝ)) * T) + K4 * u0 * Real.exp (-u0) * T) =
        K3 * Real.exp (-γ * (r':ℝ)) * (u0 * (Sstar N * T)) +
          K4 * Real.exp (-u0) * (u0 * (Sstar N * T)) := by ring
    have e2 : (K3 + K4) * u0 * (Real.exp (-γ * (r':ℝ)) + Real.exp (-u0)) * (Sstar N * T) =
        (K3 + K4) * Real.exp (-γ * (r':ℝ)) * (u0 * (Sstar N * T)) +
          (K3 + K4) * Real.exp (-u0) * (u0 * (Sstar N * T)) := by ring
    have h6 : K3 * Real.exp (-γ * (r':ℝ)) * (u0 * (Sstar N * T)) ≤
        (K3 + K4) * Real.exp (-γ * (r':ℝ)) * (u0 * (Sstar N * T)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) he1) hX
    have h7 : K4 * Real.exp (-u0) * (u0 * (Sstar N * T)) ≤
        (K3 + K4) * Real.exp (-u0) * (u0 * (Sstar N * T)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) he2) hX
    rw [e] at h5
    rw [e2]
    linarith

end KOA2L

end

end KcSatheTarget
