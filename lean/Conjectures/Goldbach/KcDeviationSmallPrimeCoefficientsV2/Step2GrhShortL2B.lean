import Mathlib
import Conjectures.Goldbach.KcDeviationSmallPrimeCoefficientsV2.Step2GrhShortL2A
import Conjectures.Goldbach.KcDeviationSmallPrimeCoefficientsV2.ShiftCorrCore

/-!
# Step 2 Helper Lemmas: `VMod = G * VAB` Factorization, AP Interval `Ico`, and CRT Block Count

Provides:
1. `VModG z A B := ∏ p ∈ z.primesLE.filter (fun p => p ∣ A ∧ ¬ p ∣ B), p`,
   `VMod_eq_G_mul_VAB`, `coprime_G_VAB`, `nat_div_totient_A_mul_VMod`.
2. `interval_ap_eq_Ico`: maps `p = B * j + p₀ ∈ Ioc x1 x2` to `j ∈ Ico j1 j2` with length error `≤ 4`.
3. `norm_kernel_ap_Ico_le`: `Ico` version of `norm_kernel_ap_coprime_le`.
4. `coprime_count_vs_SqVAB`: exact block counting mod `VMod z B` matching
   `((hi - lo) / B) * uAB A B * Sq (VAB z A B) n` with error `≤ 6 * uAB A B * (VMod z B)^3`.
-/

namespace KcDeviationSpcV2

open scoped BigOperators
open Finset Complex Real KcDev.SingularWheel

noncomputable section

/-- The factor of `VMod z B` coming from primes `p ≤ z` dividing `A` (and not `B`). -/
def VModG (z A B : ℕ) : ℕ :=
  ∏ p ∈ z.primesLE.filter (fun p => p ∣ A ∧ ¬ p ∣ B), p

lemma VModG_pos (z A B : ℕ) : 0 < VModG z A B :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1).pos

lemma VModG_dvd_VMod (z A B : ℕ) : VModG z A B ∣ VMod z B := by
  unfold VModG VMod
  refine Finset.prod_dvd_prod_of_subset _ _ _ fun p hp => ?_
  rw [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, hp.2.2⟩

lemma VMod_eq_G_mul_VAB (z A B : ℕ) : VMod z B = VModG z A B * VAB z A B := by
  unfold VMod VModG VAB
  have hdisj : Disjoint (z.primesLE.filter (fun p => p ∣ A ∧ ¬ p ∣ B))
      (z.primesLE.filter (fun p => ¬ p ∣ A * B)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp hp1).2.1
    have h2 := (Finset.mem_filter.mp hp2).2
    exact h2 (dvd_mul_of_dvd_left h1 B)
  have hunion : z.primesLE.filter (fun p => ¬ p ∣ B) =
      z.primesLE.filter (fun p => p ∣ A ∧ ¬ p ∣ B) ∪ z.primesLE.filter (fun p => ¬ p ∣ A * B) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hp, hnB⟩
      have hpr := Nat.prime_of_mem_primesLE hp
      by_cases hA : p ∣ A
      · left; exact ⟨hp, hA, hnB⟩
      · right; refine ⟨hp, fun hAB => ?_⟩
        rcases hpr.dvd_mul.mp hAB with h | h
        · exact hA h
        · exact hnB h
    · rintro (⟨hp, _, hnB⟩ | ⟨hp, hnAB⟩)
      · exact ⟨hp, hnB⟩
      · exact ⟨hp, fun hB => hnAB (dvd_mul_of_dvd_right hB A)⟩
  rw [hunion, Finset.prod_union hdisj]

lemma coprime_G_VAB (z A B : ℕ) : Nat.Coprime (VModG z A B) (VAB z A B) := by
  unfold VModG VAB
  refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
  have hprp := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1
  have hprq := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hq).1
  have hne : p ≠ q := by
    intro h; subst h
    exact (Finset.mem_filter.mp hq).2 (dvd_mul_of_dvd_left (Finset.mem_filter.mp hp).2.1 B)
  exact (Nat.coprime_primes hprp hprq).mpr hne

lemma coprime_B_VMod (z B : ℕ) : Nat.Coprime B (VMod z B) := by
  unfold VMod
  refine Nat.Coprime.prod_right fun p hp => ?_
  have hpr := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1
  exact (hpr.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hp).2).symm

lemma coprime_AB_VAB (z A B : ℕ) : Nat.Coprime (A * B) (VAB z A B) := by
  unfold VAB
  refine Nat.Coprime.prod_right fun p hp => ?_
  have hpr := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1
  exact (hpr.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hp).2).symm

/-- Exact totient ratio `(A * VMod z B) / φ(A * VMod z B) = (A / φ(A)) * (VAB z A B / φ(VAB z A B))`. -/
lemma nat_div_totient_A_mul_VMod {z A B : ℕ} (hA : 0 < A) :
    (((A * VMod z B : ℕ) : ℝ) / ((A * VMod z B).totient : ℝ)) =
      ((A : ℝ) / (A.totient : ℝ)) * ((VAB z A B : ℝ) / ((VAB z A B).totient : ℝ)) := by
  have hVpos : 0 < VMod z B := VMod_pos z B
  have hVABpos : 0 < VAB z A B := VAB_pos z A B
  rw [nat_div_totient_eq_prod (Nat.mul_pos hA hVpos), nat_div_totient_eq_prod hA,
    nat_div_totient_eq_prod hVABpos]
  have hVpf : (VMod z B).primeFactors = z.primesLE.filter (fun p => ¬ p ∣ B) :=
    Nat.primeFactors_prod fun _ hp => Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1
  have hVABpf : (VAB z A B).primeFactors = z.primesLE.filter (fun p => ¬ p ∣ A * B) :=
    Nat.primeFactors_prod fun _ hp => Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1
  have hdisj : Disjoint A.primeFactors (VAB z A B).primeFactors := by
    rw [Finset.disjoint_left, hVABpf]
    intro p hpA hpV
    exact (Finset.mem_filter.mp hpV).2 (dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors hpA) B)
  have hpf_eq : (A * VMod z B).primeFactors = A.primeFactors ∪ (VAB z A B).primeFactors := by
    rw [Nat.primeFactors_mul hA.ne' hVpos.ne', hVpf, hVABpf]
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Nat.mem_primeFactors]
    constructor
    · rintro (⟨hpr, hpA, hAne⟩ | ⟨hp, hnB⟩)
      · left; exact ⟨hpr, hpA, hAne⟩
      · have hpr := Nat.prime_of_mem_primesLE hp
        by_cases hpA : p ∣ A
        · left; exact ⟨hpr, hpA, hA.ne'⟩
        · right; refine ⟨hp, fun hAB => ?_⟩
          rcases hpr.dvd_mul.mp hAB with h | h
          · exact hpA h
          · exact hnB h
    · rintro (⟨hpr, hpA, hAne⟩ | ⟨hp, hnAB⟩)
      · left; exact ⟨hpr, hpA, hAne⟩
      · right; exact ⟨hp, fun hB => hnAB (dvd_mul_of_dvd_right hB A)⟩
  rw [hpf_eq, Finset.prod_union hdisj]

/-- Exact product of `wheelCoeff z B` and `(A * VMod z B) / φ(A * VMod z B)` times
`(φ(VModG z A B) * goldbachCoprimeCount n (VAB z A B)) / VMod z B` equals
`uAB A B * Sq (VAB z A B) n`. -/
lemma wheel_mul_Qratio_mul_density_eq {z A B n : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hcopAB : Nat.Coprime A B) :
    wheelCoeff z B * (((A * VMod z B : ℕ) : ℝ) / ((A * VMod z B).totient : ℝ)) *
      (((VModG z A B).totient : ℝ) * (goldbachCoprimeCount n (VAB z A B) : ℝ) / (VMod z B : ℝ)) =
    uAB A B * Sq (VAB z A B) n := by
  have hVpos : (0 : ℝ) < (VMod z B : ℝ) := by exact_mod_cast VMod_pos z B
  have hVtot : (0 : ℝ) < ((VMod z B).totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (VMod_pos z B)
  have hGtot : (0 : ℝ) < ((VModG z A B).totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (VModG_pos z A B)
  have hVABtot : (0 : ℝ) < ((VAB z A B).totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (VAB_pos z A B)
  have hAtot : (0 : ℝ) < (A.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hA
  have hBtot : (0 : ℝ) < (B.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hB
  have htot_split : ((VMod z B).totient : ℝ) = ((VModG z A B).totient : ℝ) * ((VAB z A B).totient : ℝ) := by
    have h1 : (VMod z B).totient = (VModG z A B).totient * (VAB z A B).totient := by
      rw [VMod_eq_G_mul_VAB z A B, Nat.totient_mul (coprime_G_VAB z A B)]
    exact_mod_cast h1
  have hu_eq : uAB A B = ((A : ℝ) / (A.totient : ℝ)) * ((B : ℝ) / (B.totient : ℝ)) := by
    unfold uAB; rw [Nat.cast_mul, Nat.totient_mul hcopAB, Nat.cast_mul]; ring
  rw [nat_div_totient_A_mul_VMod hA, hu_eq]
  unfold wheelCoeff Sq
  rw [htot_split]
  field_simp [hVpos.ne', hGtot.ne', hVABtot.ne', hAtot.ne', hBtot.ne']

/-- Represent `{j : B * j + p0 ∈ Ioc x1 x2}` as an exact `Finset.Ico j1 j2` with
`j2 ≤ x2 / B + 1` and `|((j2 - j1 : ℕ) : ℝ) - (hi - lo) / B| ≤ 4`. -/
lemma interval_ap_eq_Ico {B p0 x1 x2 : ℕ} {lo hi : ℝ} (hB : 0 < B) (hp0 : p0 < B)
    (hx12 : x1 ≤ x2) (hlen : |((x2 : ℝ) - (x1 : ℝ)) - (hi - lo)| ≤ 2) :
    ∃ j1 j2 : ℕ, j1 ≤ j2 ∧ j2 ≤ x2 / B + 1 ∧
      (∀ j : ℕ, B * j + p0 ∈ Finset.Ioc x1 x2 ↔ j ∈ Finset.Ico j1 j2) ∧
      |(((j2 - j1 : ℕ) : ℝ)) - (hi - lo) / (B : ℝ)| ≤ 4 := by
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  let S := (Finset.range (x2 / B + 1)).filter (fun j => B * j + p0 ∈ Finset.Ioc x1 x2)
  have hS_iff : ∀ j : ℕ, j ∈ S ↔ B * j + p0 ∈ Finset.Ioc x1 x2 := by
    intro j
    simp only [S, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      have h1 : B * j ≤ x2 := by omega
      have h2 : j ≤ x2 / B := (Nat.le_div_iff_mul_le hB).mpr (by rw [mul_comm]; exact h1)
      omega
  by_cases hne : S.Nonempty
  · let j1 := S.min' hne
    let j2 := S.max' hne + 1
    have hj1_mem : j1 ∈ S := Finset.min'_mem S hne
    have hjmax_mem : S.max' hne ∈ S := Finset.max'_mem S hne
    have hj1_le_max : j1 ≤ S.max' hne := Finset.min'_le S _ hjmax_mem
    have hj2_le : j2 ≤ x2 / B + 1 := by
      have h1 : S.max' hne < x2 / B + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hjmax_mem).1
      dsimp only [j2]; omega
    refine ⟨j1, j2, by dsimp only [j2]; omega, hj2_le, ?_, ?_⟩
    · intro j
      rw [← hS_iff j, Finset.mem_Ico]
      constructor
      · intro hj
        exact ⟨Finset.min'_le S j hj, Nat.lt_succ_of_le (Finset.le_max' S j hj)⟩
      · rintro ⟨h1, h2⟩
        rw [hS_iff j, Finset.mem_Ioc]
        have hlo := Finset.mem_Ioc.mp ((hS_iff j1).mp hj1_mem)
        have hhi := Finset.mem_Ioc.mp ((hS_iff (S.max' hne)).mp hjmax_mem)
        have hm1 : B * j1 ≤ B * j := Nat.mul_le_mul_left B h1
        have hm2 : B * j ≤ B * S.max' hne := Nat.mul_le_mul_left B (by dsimp only [j2] at h2; omega)
        omega
    · have hlo := Finset.mem_Ioc.mp ((hS_iff j1).mp hj1_mem)
      have hhi := Finset.mem_Ioc.mp ((hS_iff (S.max' hne)).mp hjmax_mem)
      have hlow_ub : B * j1 + p0 ≤ x1 + B := by
        by_cases hj10 : j1 = 0
        · rw [hj10, mul_zero, zero_add]; omega
        · have hnot : j1 - 1 ∉ S := fun h => by have := Finset.min'_le S (j1 - 1) h; omega
          rw [hS_iff, Finset.mem_Ioc] at hnot
          have hle_x2 : B * (j1 - 1) + p0 ≤ x2 := by
            have : B * (j1 - 1) ≤ B * j1 := Nat.mul_le_mul_left B (Nat.sub_le j1 1)
            omega
          have hle_x1 : B * (j1 - 1) + p0 ≤ x1 := by omega
          have hmul : B * (j1 - 1) + B = B * j1 := by
            have : j1 = (j1 - 1) + 1 := by omega
            conv_rhs => rw [this, mul_add, mul_one]
          omega
      have hhigh_lb : x2 < B * j2 + p0 := by
        have hnot : j2 ∉ S := fun h => by have := Finset.le_max' S j2 h; dsimp only [j2] at *; omega
        rw [hS_iff, Finset.mem_Ioc] at hnot
        have hgt_x1 : x1 < B * j2 + p0 := by
          have : B * j1 ≤ B * j2 := Nat.mul_le_mul_left B (by dsimp only [j2]; omega)
          omega
        omega
      have hBdiff : (B : ℝ) * ((j2 - j1 : ℕ) : ℝ) = (B : ℝ) * (j2 : ℝ) - (B : ℝ) * (j1 : ℝ) := by
        rw [Nat.cast_sub (by dsimp only [j2]; omega)]; ring
      have hBj2_eq : B * j2 = B * S.max' hne + B := by dsimp only [j2]; rw [mul_add, mul_one]
      have h1_le : ((x2 : ℝ) - (x1 : ℝ)) - 2 * (B : ℝ) ≤ (B : ℝ) * ((j2 - j1 : ℕ) : ℝ) := by
        have ha : (B : ℝ) * (j1 : ℝ) + (p0 : ℝ) ≤ (x1 : ℝ) + (B : ℝ) := by exact_mod_cast hlow_ub
        have hb : (x2 : ℝ) ≤ (B : ℝ) * (j2 : ℝ) + (p0 : ℝ) := by exact_mod_cast hhigh_lb.le
        linarith
      have h2_le : (B : ℝ) * ((j2 - j1 : ℕ) : ℝ) ≤ ((x2 : ℝ) - (x1 : ℝ)) + 2 * (B : ℝ) := by
        have ha : (x1 : ℝ) ≤ (B : ℝ) * (j1 : ℝ) + (p0 : ℝ) := by exact_mod_cast hlo.1.le
        have hb : (B : ℝ) * (S.max' hne : ℝ) + (p0 : ℝ) ≤ (x2 : ℝ) := by exact_mod_cast hhi.2
        have hc : (B : ℝ) * (j2 : ℝ) = (B : ℝ) * (S.max' hne : ℝ) + (B : ℝ) := by exact_mod_cast hBj2_eq
        linarith
      have hdiff_x : |((j2 - j1 : ℕ) : ℝ) - ((x2 : ℝ) - (x1 : ℝ)) / (B : ℝ)| ≤ 2 := by
        rw [abs_le]
        constructor
        · have : ((x2 : ℝ) - (x1 : ℝ)) / (B : ℝ) ≤ ((j2 - j1 : ℕ) : ℝ) + 2 := by
            rw [div_le_iff₀ hBR]; linarith
          linarith
        · have : ((j2 - j1 : ℕ) : ℝ) - 2 ≤ ((x2 : ℝ) - (x1 : ℝ)) / (B : ℝ) := by
            rw [le_div_iff₀ hBR]; linarith
          linarith
      have hdiff_lh : |(((x2 : ℝ) - (x1 : ℝ)) / (B : ℝ)) - (hi - lo) / (B : ℝ)| ≤ 2 := by
        rw [← sub_div, abs_div, abs_of_pos hBR]
        calc |((x2 : ℝ) - (x1 : ℝ)) - (hi - lo)| / (B : ℝ)
            ≤ 2 / (B : ℝ) := div_le_div_of_nonneg_right hlen hBR.le
          _ ≤ 2 / 1 := div_le_div_of_nonneg_left (by norm_num) zero_lt_one hB1
          _ = 2 := div_one 2
      calc |((j2 - j1 : ℕ) : ℝ) - (hi - lo) / (B : ℝ)|
          = |(((j2 - j1 : ℕ) : ℝ) - ((x2 : ℝ) - (x1 : ℝ)) / (B : ℝ)) +
              ((((x2 : ℝ) - (x1 : ℝ)) / (B : ℝ)) - (hi - lo) / (B : ℝ))| := by ring_nf
        _ ≤ |((j2 - j1 : ℕ) : ℝ) - ((x2 : ℝ) - (x1 : ℝ)) / (B : ℝ)| +
              |(((x2 : ℝ) - (x1 : ℝ)) / (B : ℝ)) - (hi - lo) / (B : ℝ)| := abs_add_le _ _
        _ ≤ 2 + 2 := add_le_add hdiff_x hdiff_lh
        _ = 4 := by norm_num
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨0, 0, le_rfl, Nat.zero_le _, ?_, ?_⟩
    · intro j
      simp only [Finset.Ico_self, Finset.notMem_empty, iff_false]
      intro h; have := (hS_iff j).mpr h; rw [hne] at this; exact Finset.notMem_empty j this
    · -- No multiple B*j + p0 lies in Ioc x1 x2 ⇒ x2 - x1 < B
      have hgap : x2 - x1 ≤ B := by
        by_contra hgt; push Not at hgt
        -- Pick j0 = (x1 + 1 + B - 1 - p0) / B, or simpler: take t in [x1+1, x1+B] with t ≡ p0 (mod B)
        let r1 := (p0 + B - (x1 + 1) % B) % B
        let t := x1 + 1 + r1
        have hr1_lt : r1 < B := Nat.mod_lt _ hB
        have ht_mod : t % B = p0 := by
          dsimp only [t, r1]
          have hle : (x1 + 1) % B < B := Nat.mod_lt _ hB
          have h1 : (x1 + 1 + (p0 + B - (x1 + 1) % B) % B) % B =
              ((x1 + 1) % B + (p0 + B - (x1 + 1) % B)) % B := by simp [Nat.add_mod]
          rw [h1]
          have h2 : (x1 + 1) % B + (p0 + B - (x1 + 1) % B) = p0 + B := by omega
          rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hp0]
        have ht_eq : B * (t / B) + p0 = t := by
          have := Nat.div_add_mod t B; rwa [ht_mod] at this
        have ht_Ioc : B * (t / B) + p0 ∈ Finset.Ioc x1 x2 := by
          rw [ht_eq, Finset.mem_Ioc]; dsimp only [t]; omega
        have hmem := (hS_iff (t / B)).mpr ht_Ioc
        rw [hne] at hmem; exact Finset.notMem_empty _ hmem
      have hx21_le : (x2 : ℝ) - (x1 : ℝ) ≤ (B : ℝ) := by
        have : (x2 : ℝ) - (x1 : ℝ) = ((x2 - x1 : ℕ) : ℝ) := (Nat.cast_sub hx12).symm
        rw [this]; exact_mod_cast hgap
      have hx21_nn : 0 ≤ (x2 : ℝ) - (x1 : ℝ) := by
        have : (x1 : ℝ) ≤ (x2 : ℝ) := by exact_mod_cast hx12
        linarith
      have hhl_le : |hi - lo| ≤ (B : ℝ) + 2 := by
        have h1 := abs_le.mp hlen
        rw [abs_le]; constructor <;> linarith
      simp only [Nat.sub_self, Nat.cast_zero, zero_sub, abs_neg, abs_div, abs_of_pos hBR]
      calc |hi - lo| / (B : ℝ) ≤ ((B : ℝ) + 2) / (B : ℝ) := div_le_div_of_nonneg_right hhl_le hBR.le
        _ = 1 + 2 / (B : ℝ) := by field_simp [hBR.ne']
        _ ≤ 1 + 2 / 1 := add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num) zero_lt_one hB1)
        _ ≤ 4 := by norm_num

/-- `Ico` corollary of `norm_kernel_ap_coprime_le` (handles `j1 = 0` cleanly by shifting `j ↦ j + 1`). -/
theorem norm_kernel_ap_Ico_le {A B p0 Vb j1 j2 b : ℕ} (hA : 1 ≤ A) (hVb : 1 ≤ Vb)
    {sgn u : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) (hu0 : u ≠ 0) (hu : |u| ≤ 1 / (2 * ((A * Vb : ℕ) : ℝ))) :
    let J' := (Finset.Ico j1 j2).filter (fun j => Nat.Coprime (B * j + p0) Vb)
    ‖∑ j ∈ J', eC (sgn * ((A * j : ℕ) : ℝ) * ((b : ℝ) / ((A * Vb : ℕ) : ℝ) + u))‖ ≤
      1 / (2 * (A : ℝ) * |u|) := by
  intro J'
  let p0' : ℕ := p0 + B * (Vb - 1)
  let J1 := (Finset.Ioc j1 j2).filter (fun t => Nat.Coprime (B * t + p0') Vb)
  have hshift :
      (∑ j ∈ J', eC (sgn * ((A * j : ℕ) : ℝ) * ((b : ℝ) / ((A * Vb : ℕ) : ℝ) + u))) =
      eC (-sgn * (A : ℝ) * ((b : ℝ) / ((A * Vb : ℕ) : ℝ) + u)) *
        ∑ t ∈ J1, eC (sgn * ((A * t : ℕ) : ℝ) * ((b : ℝ) / ((A * Vb : ℕ) : ℝ) + u)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij' (· + 1) (· - 1) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      obtain ⟨hjI, hcop⟩ := Finset.mem_filter.mp hj
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hjI
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩
      have heq : B * (j + 1) + p0' = (B * j + p0) + B * Vb := by
        dsimp only [p0']
        have hVb_eq : 1 + (Vb - 1) = Vb := by omega
        calc B * (j + 1) + (p0 + B * (Vb - 1)) = B * j + p0 + B * (1 + (Vb - 1)) := by ring
          _ = (B * j + p0) + B * Vb := by rw [hVb_eq]
      rw [heq]; exact (Nat.coprime_add_mul_right_left _ _ _).mpr hcop
    · intro t ht
      obtain ⟨htI, hcop⟩ := Finset.mem_filter.mp ht
      obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp htI
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
      have heq : B * t + p0' = (B * (t - 1) + p0) + B * Vb := by
        dsimp only [p0']
        have ht1 : t = (t - 1) + 1 := by omega
        have hVb_eq : 1 + (Vb - 1) = Vb := by omega
        conv_lhs => rw [ht1]
        calc B * ((t - 1) + 1) + (p0 + B * (Vb - 1)) = B * (t - 1) + p0 + B * (1 + (Vb - 1)) := by ring
          _ = (B * (t - 1) + p0) + B * Vb := by rw [hVb_eq]
      rw [heq] at hcop; exact (Nat.coprime_add_mul_right_left _ _ _).mp hcop
    · intro j _; omega
    · intro t ht; have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp ht).1).1; omega
    · intro j _
      rw [← eC_add]; congr 1; push_cast; ring
  rw [hshift, norm_mul, norm_eC, one_mul]
  exact norm_kernel_ap_coprime_le (B := B) (p0 := p0') (j1 := j1) (j2 := j2) (b := b) hA hVb hsgn hu0 hu

set_option maxHeartbeats 800000 in
/-- Exact CRT block counting on `Ico j1 j2`:
comparing `wheelCoeff z B * (A * V_B / φ(A * V_B)) * #{j ∈ J' : (m' ± A*j, A*V_B) = 1}`
against `((hi - lo) / B) * uAB A B * Sq (VAB z A B) n` gives error `≤ 8 * uAB A B * (VMod z B)^3`. -/
theorem coprime_count_vs_SqVAB {z A B n r p0 j1 j2 m' : ℕ} {lo hi : ℝ} {sgn : Bool}
    (hA : 0 < A) (hB : 0 < B) (hcopAB : Nat.Coprime A B) (hcopn : Nat.Coprime n (A * B))
    (hp0 : p0 < B) (hj12 : j1 ≤ j2)
    (hlen : |(((j2 - j1 : ℕ) : ℝ)) - (hi - lo) / (B : ℝ)| ≤ 4)
    (hq_rel : ∀ j : ℕ, j < j2 →
      (if sgn then True else A * j ≤ m' ∧ A * (B * j + p0) ≤ n) ∧
      B * (if sgn then m' + A * j else m' - A * j) =
        if sgn then n + A * (B * j + p0) else n - A * (B * j + p0)) :
    let Vb := VMod z B
    let Q := A * Vb
    let J' := (Finset.Ico j1 j2).filter (fun j => Nat.Coprime (B * j + p0) Vb)
    |wheelCoeff z B * ((Q : ℝ) / (Q.totient : ℝ)) *
        (∑ j ∈ J', if Nat.Coprime (if sgn then m' + A * j else m' - A * j) Q then (1 : ℝ) else 0) -
      (hi - lo) / (B : ℝ) * uAB A B * Sq (VAB z A B) n| ≤
      8 * uAB A B * (Vb : ℝ) ^ 3 := by
  intro Vb Q J'
  set G := VModG z A B
  set Vab := VAB z A B
  have hVb_pos : 0 < Vb := VMod_pos z B
  have hG_pos : 0 < G := VModG_pos z A B
  have hVab_pos : 0 < Vab := VAB_pos z A B
  have : NeZero Vb := ⟨hVb_pos.ne'⟩
  have : NeZero G := ⟨hG_pos.ne'⟩
  have : NeZero Vab := ⟨hVab_pos.ne'⟩
  have hVb_eq : Vb = G * Vab := VMod_eq_G_mul_VAB z A B
  have hcop_GV : Nat.Coprime G Vab := coprime_G_VAB z A B
  have hcop_BVb : Nat.Coprime B Vb := coprime_B_VMod z B
  have hcop_BG : Nat.Coprime B G := by
    rw [hVb_eq] at hcop_BVb; exact (Nat.coprime_mul_iff_right.mp hcop_BVb).1
  have hcop_BVab : Nat.Coprime B Vab := by
    rw [hVb_eq] at hcop_BVb; exact (Nat.coprime_mul_iff_right.mp hcop_BVb).2
  have hcop_AB_Vab : Nat.Coprime (A * B) Vab := coprime_AB_VAB z A B
  have hcop_AVab : Nat.Coprime A Vab := (Nat.coprime_mul_iff_left.mp hcop_AB_Vab).1
  have hcop_nA : Nat.Coprime n A := (Nat.coprime_mul_iff_right.mp hcopn).1
  -- Step 1: For every j < j2, Nat.Coprime q_j Q ↔ Nat.Coprime q_j Vab
  have hcop_q_iff (j : ℕ) (hj : j < j2) :
      Nat.Coprime (if sgn then m' + A * j else m' - A * j) Q ↔
      Nat.Coprime (if sgn then m' + A * j else m' - A * j) Vab := by
    set qj := if sgn then m' + A * j else m' - A * j
    have hrel := (hq_rel j hj).2
    have hbd := (hq_rel j hj).1
    have hcop_qjA : Nat.Coprime qj A := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hd1 : Nat.gcd qj A ∣ B * qj := dvd_mul_of_dvd_right (Nat.gcd_dvd_left qj A) B
      have hd2 : Nat.gcd qj A ∣ A := Nat.gcd_dvd_right qj A
      have hd_Ap : Nat.gcd qj A ∣ A * (B * j + p0) := dvd_mul_of_dvd_left hd2 _
      have hd_n : Nat.gcd qj A ∣ n := by
        cases sgn
        · simp only [Bool.false_eq_true, ↓reduceIte] at hrel hbd
          have hrel' : B * qj = n - A * (B * j + p0) := hrel
          have heq : B * qj + A * (B * j + p0) = n := by rw [hrel']; exact Nat.sub_add_cancel hbd.2
          rw [← heq]; exact dvd_add hd1 hd_Ap
        · simp only [↓reduceIte] at hrel
          have hrel' : B * qj = n + A * (B * j + p0) := hrel
          exact (Nat.dvd_add_left hd_Ap).mp (hrel' ▸ hd1)
      have hgd : Nat.gcd qj A ∣ Nat.gcd n A := Nat.dvd_gcd hd_n hd2
      rw [hcop_nA.gcd_eq_one] at hgd
      exact Nat.dvd_one.mp hgd
    have hcop_qjG : Nat.Coprime qj G := by
      unfold G VModG
      refine Nat.Coprime.prod_right fun p hp => ?_
      exact hcop_qjA.coprime_dvd_right (Finset.mem_filter.mp hp).2.1
    dsimp only [Q]
    rw [hVb_eq, ← mul_assoc, Nat.coprime_mul_iff_right]
    exact ⟨fun h => h.2, fun h => ⟨hcop_qjA.mul_right hcop_qjG, h⟩⟩
  -- Step 2: Define the CRT residue map f : ℕ → ZMod G × ZMod Vab
  let f : ℕ → ZMod G × ZMod Vab := fun j =>
    (((B * j + p0 : ℕ) : ZMod G),
      if sgn then -((A : ZMod Vab) * ((B * j + p0 : ℕ) : ZMod Vab))
      else ((A : ZMod Vab) * ((B * j + p0 : ℕ) : ZMod Vab)))
  let goodSet : Finset (ZMod G × ZMod Vab) :=
    (Finset.univ.filter (fun x : ZMod G => IsUnit x)) ×ˢ goldbachUnitSet Vab n
  have hunit_BG : IsUnit (B : ZMod G) := (ZMod.isUnit_iff_coprime B G).mpr hcop_BG
  have hunit_BVab : IsUnit (B : ZMod Vab) := (ZMod.isUnit_iff_coprime B Vab).mpr hcop_BVab
  have hunit_AVab : IsUnit (A : ZMod Vab) := (ZMod.isUnit_iff_coprime A Vab).mpr hcop_AVab
  have hpred_iff (j : ℕ) (hj : j < j2) :
      (Nat.Coprime (B * j + p0) Vb ∧ Nat.Coprime (if sgn then m' + A * j else m' - A * j) Q) ↔
      f j ∈ goodSet := by
    rw [hcop_q_iff j hj]
    set qj := if sgn then m' + A * j else m' - A * j
    have hrel := (hq_rel j hj).2
    have hbd := (hq_rel j hj).1
    have hcop_p_split : Nat.Coprime (B * j + p0) Vb ↔
        Nat.Coprime (B * j + p0) G ∧ Nat.Coprime (B * j + p0) Vab := by
      rw [hVb_eq, Nat.coprime_mul_iff_right]
    have h1 : Nat.Coprime (B * j + p0) G ↔ IsUnit (f j).1 := by
      dsimp only [f]
      exact (ZMod.isUnit_iff_coprime (B * j + p0) G).symm
    have h2 : Nat.Coprime (B * j + p0) Vab ↔ IsUnit (f j).2 := by
      dsimp only [f]
      rw [← ZMod.isUnit_iff_coprime (B * j + p0) Vab]
      cases sgn
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨fun h => hunit_AVab.mul h, fun h => isUnit_of_mul_isUnit_right h⟩
      · simp only [↓reduceIte, IsUnit.neg_iff]
        exact ⟨fun h => hunit_AVab.mul h, fun h => isUnit_of_mul_isUnit_right h⟩
    have hsub_eq : ((n : ZMod Vab) - (f j).2) = (B : ZMod Vab) * (qj : ZMod Vab) := by
      dsimp only [f]
      cases sgn
      · simp only [Bool.false_eq_true, ↓reduceIte] at hrel hbd ⊢
        have hrel' : B * qj = n - A * (B * j + p0) := hrel
        have heq : B * qj + A * (B * j + p0) = n := by rw [hrel']; exact Nat.sub_add_cancel hbd.2
        have hcast : ((B * qj + A * (B * j + p0) : ℕ) : ZMod Vab) = (n : ZMod Vab) :=
          congrArg (Nat.cast : ℕ → ZMod Vab) heq
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul] at hcast
        linear_combination -hcast
      · simp only [↓reduceIte] at hrel ⊢
        have hrel' : B * qj = n + A * (B * j + p0) := hrel
        have hcast : ((B * qj : ℕ) : ZMod Vab) = ((n + A * (B * j + p0) : ℕ) : ZMod Vab) :=
          congrArg (Nat.cast : ℕ → ZMod Vab) hrel'
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul] at hcast
        linear_combination -hcast
    have h3 : Nat.Coprime qj Vab ↔ IsUnit ((n : ZMod Vab) - (f j).2) := by
      rw [hsub_eq, ← ZMod.isUnit_iff_coprime qj Vab]
      exact ⟨fun h => hunit_BVab.mul h, fun h => isUnit_of_mul_isUnit_right h⟩
    simp only [goodSet, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_goldbachUnitSet, hcop_p_split, h1, h2, h3, and_assoc]
  -- Step 3: On any full block Ico a (a + Vb), f is bijective onto Finset.univ
  have hf_inj_block (a : ℕ) : Set.InjOn f (Finset.Ico a (a + Vb) : Set ℕ) := by
    intro j1' hj1' j2' hj2' hfeq
    simp only [Finset.mem_coe, Finset.mem_Ico] at hj1' hj2'
    have hfst : ((B * j1' + p0 : ℕ) : ZMod G) = ((B * j2' + p0 : ℕ) : ZMod G) :=
      congr_arg Prod.fst hfeq
    have hsnd : (f j1').2 = (f j2').2 := congr_arg Prod.snd hfeq
    have hG_eq : (j1' : ZMod G) = (j2' : ZMod G) := by
      push_cast at hfst
      have hmul : (B : ZMod G) * (j1' : ZMod G) = (B : ZMod G) * (j2' : ZMod G) :=
        (add_right_cancel) hfst
      exact hunit_BG.mul_left_cancel hmul
    have hVab_eq : (j1' : ZMod Vab) = (j2' : ZMod Vab) := by
      have hp_eq : ((B * j1' + p0 : ℕ) : ZMod Vab) = ((B * j2' + p0 : ℕ) : ZMod Vab) := by
        dsimp only [f] at hsnd
        cases sgn
        · simp only [Bool.false_eq_true, ↓reduceIte] at hsnd
          exact hunit_AVab.mul_left_cancel hsnd
        · simp only [↓reduceIte, neg_inj] at hsnd
          exact hunit_AVab.mul_left_cancel hsnd
      push_cast at hp_eq
      have hmul : (B : ZMod Vab) * (j1' : ZMod Vab) = (B : ZMod Vab) * (j2' : ZMod Vab) :=
        (add_right_cancel) hp_eq
      exact hunit_BVab.mul_left_cancel hmul
    have hmodG : j1' ≡ j2' [MOD G] := (ZMod.natCast_eq_natCast_iff j1' j2' G).mp hG_eq
    have hmodV : j1' ≡ j2' [MOD Vab] := (ZMod.natCast_eq_natCast_iff j1' j2' Vab).mp hVab_eq
    have hmodVb : j1' ≡ j2' [MOD Vb] := by
      rw [hVb_eq]
      exact (Nat.modEq_and_modEq_iff_modEq_mul hcop_GV).mp ⟨hmodG, hmodV⟩
    have hdiff_dvd : Vb ∣ (max j1' j2' - min j1' j2') := by
      rcases le_total j1' j2' with hle | hle
      · rw [max_eq_right hle, min_eq_left hle]
        exact (Nat.modEq_iff_dvd' hle).mp hmodVb
      · rw [max_eq_left hle, min_eq_right hle]
        exact (Nat.modEq_iff_dvd' hle).mp hmodVb.symm
    have hdiff_lt : max j1' j2' - min j1' j2' < Vb := by omega
    have hdiff_zero : max j1' j2' - min j1' j2' = 0 :=
      Nat.eq_zero_of_dvd_of_lt hdiff_dvd hdiff_lt
    omega
  have hgood_card : goodSet.card = G.totient * goldbachCoprimeCount n Vab := by
    dsimp only [goodSet]
    rw [Finset.card_product, goldbachCoprimeCount_eq_card]
    congr 1
    have htot : G.totient = Fintype.card (ZMod G)ˣ := (ZMod.card_units_eq_totient G).symm
    rw [htot, ← Fintype.card_subtype (fun x : ZMod G => IsUnit x)]
    have hcard_eq : Fintype.card {x : ZMod G // IsUnit x} = Fintype.card (ZMod G)ˣ :=
      Fintype.card_congr
        { toFun := fun ⟨x, hx⟩ => hx.unit
          invFun := fun u => ⟨(u : ZMod G), u.isUnit⟩
          left_inv := fun ⟨x, hx⟩ => Subtype.ext (IsUnit.unit_spec hx)
          right_inv := fun u => Units.ext (IsUnit.unit_spec u.isUnit) }
    rw [← hcard_eq, Fintype.card_subtype]
  have hblock_card (a : ℕ) :
      ((Finset.Ico a (a + Vb)).filter (fun j => f j ∈ goodSet)).card =
      G.totient * goldbachCoprimeCount n Vab := by
    have himg_univ : (Finset.Ico a (a + Vb)).image f = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_image_of_injOn (hf_inj_block a), Nat.card_Ico, Nat.add_sub_cancel_left,
        Fintype.card_prod, ZMod.card, ZMod.card, hVb_eq]
    have himg_filt : ((Finset.Ico a (a + Vb)).filter (fun j => f j ∈ goodSet)).image f = goodSet := by
      ext y
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨j, ⟨_, hfj⟩, rfl⟩; exact hfj
      · intro hy
        have hyu : y ∈ (Finset.Ico a (a + Vb)).image f := by rw [himg_univ]; exact Finset.mem_univ y
        rcases Finset.mem_image.mp hyu with ⟨j, hj, rfl⟩
        exact ⟨j, ⟨hj, hy⟩, rfl⟩
    rw [← hgood_card]
    conv_rhs => rw [← himg_filt]
    exact (Finset.card_image_of_injOn ((hf_inj_block a).mono fun x hx =>
      Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1)).symm
  -- Step 4: Rewrite our sum as card of ((Ico j1 j2).filter (fun j => f j ∈ goodSet))
  let Sgood := (Finset.Ico j1 j2).filter (fun j => f j ∈ goodSet)
  have hsum_eq_card :
      (∑ j ∈ J', if Nat.Coprime (if sgn then m' + A * j else m' - A * j) Q then (1 : ℝ) else 0) =
      (Sgood.card : ℝ) := by
    rw [Finset.sum_boole]
    congr 1
    dsimp only [J', Sgood]
    rw [Finset.filter_filter]
    congr 1
    refine Finset.filter_congr fun j hj => ?_
    exact hpred_iff j (Finset.mem_Ico.mp hj).2
  -- Step 5: Split Ico j1 j2 into k = (j2 - j1) / Vb full blocks + remainder < Vb
  set k := (j2 - j1) / Vb
  set rem := (j2 - j1) % Vb
  have hdiv_mod : j1 + k * Vb + rem = j2 := by
    have h1 : Vb * k + rem = j2 - j1 := Nat.div_add_mod (j2 - j1) Vb
    have h2 : k * Vb + rem = j2 - j1 := by rwa [mul_comm] at h1
    omega
  have hrem_lt : rem < Vb := Nat.mod_lt _ hVb_pos
  have hj1k_le : j1 + k * Vb ≤ j2 := by omega
  let Sfull := (Finset.Ico j1 (j1 + k * Vb)).filter (fun j => f j ∈ goodSet)
  let Srem := (Finset.Ico (j1 + k * Vb) j2).filter (fun j => f j ∈ goodSet)
  have hSgood_split : Sgood.card = Sfull.card + Srem.card := by
    have hunion : Finset.Ico j1 j2 = Finset.Ico j1 (j1 + k * Vb) ∪ Finset.Ico (j1 + k * Vb) j2 := by
      ext j; simp only [Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.Ico j1 (j1 + k * Vb)) (Finset.Ico (j1 + k * Vb) j2) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      rw [Finset.mem_Ico] at h1 h2; omega
    dsimp only [Sgood, Sfull, Srem]
    rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter hdisj)]
  have hSfull_card : Sfull.card = k * (G.totient * goldbachCoprimeCount n Vab) := by
    have hind : ∀ t : ℕ,
        ((Finset.Ico j1 (j1 + t * Vb)).filter (fun j => f j ∈ goodSet)).card =
        t * (G.totient * goldbachCoprimeCount n Vab) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        have hstep : Finset.Ico j1 (j1 + (t + 1) * Vb) =
            Finset.Ico j1 (j1 + t * Vb) ∪ Finset.Ico (j1 + t * Vb) (j1 + t * Vb + Vb) := by
          ext j; simp only [Finset.mem_union, Finset.mem_Ico]
          have : j1 + (t + 1) * Vb = j1 + t * Vb + Vb := by ring
          omega
        have hdisj : Disjoint (Finset.Ico j1 (j1 + t * Vb))
            (Finset.Ico (j1 + t * Vb) (j1 + t * Vb + Vb)) := by
          rw [Finset.disjoint_left]; intro j h1 h2
          rw [Finset.mem_Ico] at h1 h2; omega
        rw [hstep, Finset.filter_union,
          Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
          ih, hblock_card (j1 + t * Vb), add_mul, one_mul]
    exact hind k
  have hSrem_le : Srem.card ≤ Vb := by
    calc Srem.card ≤ (Finset.Ico (j1 + k * Vb) j2).card := Finset.card_filter_le _ _
      _ = j2 - (j1 + k * Vb) := Nat.card_Ico _ _
      _ = rem := by omega
      _ ≤ Vb := hrem_lt.le
  -- Step 6: Combine algebraic identities and error bounds
  set D : ℝ := (G.totient : ℝ) * (goldbachCoprimeCount n Vab : ℝ)
  set W : ℝ := wheelCoeff z B * ((Q : ℝ) / (Q.totient : ℝ))
  have hVbR : (0 : ℝ) < (Vb : ℝ) := by exact_mod_cast hVb_pos
  have hD_nn : 0 ≤ D := by dsimp only [D]; positivity
  have hD_le_Vb : D ≤ (Vb : ℝ) := by
    have hG_le : G.totient ≤ G := Nat.totient_le G
    have hgc_le : goldbachCoprimeCount n Vab ≤ Vab := by
      rw [goldbachCoprimeCount_eq_card]
      calc (goldbachUnitSet Vab n).card ≤ (Finset.univ : Finset (ZMod Vab)).card := Finset.card_le_univ _
        _ = Vab := by rw [Finset.card_univ, ZMod.card]
    have hprod : G.totient * goldbachCoprimeCount n Vab ≤ Vb := by
      rw [hVb_eq]; exact Nat.mul_le_mul hG_le hgc_le
    dsimp only [D]; exact_mod_cast hprod
  have hW_nn : 0 ≤ W := by
    dsimp only [W, wheelCoeff]; positivity
  have hW_le : W ≤ uAB A B * (Vb : ℝ) ^ 2 := by
    have hAtot_pos : (0 : ℝ) < (A.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hA
    have hBtot_pos : (0 : ℝ) < (B.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hB
    have hVb_tot_ge : (1 : ℝ) ≤ ((Vb.totient : ℕ) : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hVb_pos
    have hVab_tot_ge : (1 : ℝ) ≤ ((Vab.totient : ℕ) : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hVab_pos
    have hVab_le_Vb : (Vab : ℝ) ≤ (Vb : ℝ) := by
      have : Vab ≤ Vb := by rw [hVb_eq]; exact Nat.le_mul_of_pos_left Vab hG_pos
      exact_mod_cast this
    have hu_eq : uAB A B = ((A : ℝ) / (A.totient : ℝ)) * ((B : ℝ) / (B.totient : ℝ)) := by
      unfold uAB; rw [Nat.cast_mul, Nat.totient_mul hcopAB, Nat.cast_mul]; ring
    have hQ_ratio : ((Q : ℝ) / (Q.totient : ℝ)) =
        ((A : ℝ) / (A.totient : ℝ)) * ((Vab : ℝ) / (Vab.totient : ℝ)) :=
      nat_div_totient_A_mul_VMod hA
    have hW_eq : W = uAB A B * ((Vb : ℝ) / (Vb.totient : ℝ)) * ((Vab : ℝ) / (Vab.totient : ℝ)) := by
      dsimp only [W]; rw [hQ_ratio, hu_eq]; unfold wheelCoeff; ring
    rw [hW_eq]
    have hu_nn : 0 ≤ uAB A B := by rw [hu_eq]; positivity
    have h1 : (Vb : ℝ) / (Vb.totient : ℝ) ≤ (Vb : ℝ) := div_le_self hVbR.le hVb_tot_ge
    have h2 : (Vab : ℝ) / (Vab.totient : ℝ) ≤ (Vb : ℝ) :=
      (div_le_self (by positivity) hVab_tot_ge).trans hVab_le_Vb
    calc uAB A B * ((Vb : ℝ) / (Vb.totient : ℝ)) * ((Vab : ℝ) / (Vab.totient : ℝ))
        ≤ uAB A B * (Vb : ℝ) * (Vb : ℝ) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hu_nn) h2 (by positivity) (by positivity)
      _ = uAB A B * (Vb : ℝ) ^ 2 := by ring
  have hSq_le : Sq Vab n ≤ (Vb : ℝ) := by
    have hgc_le_tot : goldbachCoprimeCount n Vab ≤ Vab.totient := by
      rw [goldbachCoprimeCount_eq_card]
      have hsub : goldbachUnitSet Vab n ⊆ Finset.univ.filter (fun c : ZMod Vab => IsUnit c) := by
        intro c hc; exact Finset.mem_filter.mpr ⟨Finset.mem_univ c, (mem_goldbachUnitSet c).mp hc |>.1⟩
      have hcard_u : (Finset.univ.filter (fun c : ZMod Vab => IsUnit c)).card = Vab.totient := by
        have htot : Vab.totient = Fintype.card (ZMod Vab)ˣ := (ZMod.card_units_eq_totient Vab).symm
        rw [htot, ← Fintype.card_subtype (fun x : ZMod Vab => IsUnit x)]
        have hce : Fintype.card {x : ZMod Vab // IsUnit x} = Fintype.card (ZMod Vab)ˣ :=
          Fintype.card_congr
            { toFun := fun ⟨x, hx⟩ => hx.unit
              invFun := fun u => ⟨(u : ZMod Vab), u.isUnit⟩
              left_inv := fun ⟨x, hx⟩ => Subtype.ext (IsUnit.unit_spec hx)
              right_inv := fun u => Units.ext (IsUnit.unit_spec u.isUnit) }
        rw [← hce, Fintype.card_subtype]
      exact (Finset.card_le_card hsub).trans hcard_u.le
    have hVab_tot_pos : (0 : ℝ) < (Vab.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hVab_pos
    have hVab_tot_ge : (1 : ℝ) ≤ (Vab.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hVab_pos
    have hVab_le_Vb : (Vab : ℝ) ≤ (Vb : ℝ) := by
      have : Vab ≤ Vb := by rw [hVb_eq]; exact Nat.le_mul_of_pos_left Vab hG_pos
      exact_mod_cast this
    unfold Sq
    calc (Vab : ℝ) / (Vab.totient : ℝ) ^ 2 * (goldbachCoprimeCount n Vab : ℝ)
        ≤ (Vab : ℝ) / (Vab.totient : ℝ) ^ 2 * (Vab.totient : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hgc_le_tot) (by positivity)
      _ = (Vab : ℝ) / (Vab.totient : ℝ) := by field_simp [hVab_tot_pos.ne']
      _ ≤ (Vab : ℝ) := div_le_self (by positivity) hVab_tot_ge
      _ ≤ (Vb : ℝ) := hVab_le_Vb
  have hmain_id : W * (D / (Vb : ℝ)) = uAB A B * Sq Vab n :=
    wheel_mul_Qratio_mul_density_eq hA hB hcopAB
  have hcount_err : |(Sgood.card : ℝ) - ((j2 - j1 : ℕ) : ℝ) * (D / (Vb : ℝ))| ≤ (Vb : ℝ) := by
    have hj_eq : ((j2 - j1 : ℕ) : ℝ) = (k : ℝ) * (Vb : ℝ) + (rem : ℝ) := by
      have : j2 - j1 = k * Vb + rem := by omega
      exact_mod_cast this
    have hS_eq : (Sgood.card : ℝ) = (k : ℝ) * D + (Srem.card : ℝ) := by
      rw [hSgood_split, Nat.cast_add, hSfull_card, Nat.cast_mul, Nat.cast_mul]
    have hdiff : (Sgood.card : ℝ) - ((j2 - j1 : ℕ) : ℝ) * (D / (Vb : ℝ)) =
        (Srem.card : ℝ) - (rem : ℝ) / (Vb : ℝ) * D := by
      rw [hS_eq, hj_eq]
      field_simp [hVbR.ne']
      ring
    rw [hdiff]
    have h1_nn : (0 : ℝ) ≤ (Srem.card : ℝ) := Nat.cast_nonneg _
    have h1_le : (Srem.card : ℝ) ≤ (Vb : ℝ) := by exact_mod_cast hSrem_le
    have h2_nn : (0 : ℝ) ≤ (rem : ℝ) / (Vb : ℝ) * D := by positivity
    have h2_le : (rem : ℝ) / (Vb : ℝ) * D ≤ (Vb : ℝ) := by
      have hrem_div : (rem : ℝ) / (Vb : ℝ) ≤ 1 := (div_le_one hVbR).mpr (by exact_mod_cast hrem_lt.le)
      calc (rem : ℝ) / (Vb : ℝ) * D ≤ 1 * (Vb : ℝ) := mul_le_mul hrem_div hD_le_Vb hD_nn zero_le_one
        _ = (Vb : ℝ) := one_mul _
    rw [abs_le]; constructor <;> linarith
  have hSq_nn : 0 ≤ Sq Vab n := by unfold Sq; positivity
  have hu_nn : 0 ≤ uAB A B := by unfold uAB; positivity
  have hVb_ge1 : (1 : ℝ) ≤ (Vb : ℝ) := by exact_mod_cast hVb_pos
  have hVb_le_cube : (Vb : ℝ) ≤ (Vb : ℝ) ^ 3 := by nlinarith
  rw [hsum_eq_card]
  have hsplit : W * (Sgood.card : ℝ) - (hi - lo) / (B : ℝ) * uAB A B * Sq Vab n =
      W * ((Sgood.card : ℝ) - ((j2 - j1 : ℕ) : ℝ) * (D / (Vb : ℝ))) +
      (((j2 - j1 : ℕ) : ℝ) - (hi - lo) / (B : ℝ)) * (uAB A B * Sq Vab n) := by
    have h1 : W * (((j2 - j1 : ℕ) : ℝ) * (D / (Vb : ℝ))) =
        ((j2 - j1 : ℕ) : ℝ) * (uAB A B * Sq Vab n) := by
      rw [← hmain_id]; ring
    linarith
  rw [hsplit]
  calc |W * ((Sgood.card : ℝ) - ((j2 - j1 : ℕ) : ℝ) * (D / (Vb : ℝ))) +
        (((j2 - j1 : ℕ) : ℝ) - (hi - lo) / (B : ℝ)) * (uAB A B * Sq Vab n)|
      ≤ |W * ((Sgood.card : ℝ) - ((j2 - j1 : ℕ) : ℝ) * (D / (Vb : ℝ)))| +
        |(((j2 - j1 : ℕ) : ℝ) - (hi - lo) / (B : ℝ)) * (uAB A B * Sq Vab n)| := abs_add_le _ _
    _ = W * |(Sgood.card : ℝ) - ((j2 - j1 : ℕ) : ℝ) * (D / (Vb : ℝ))| +
        |(((j2 - j1 : ℕ) : ℝ) - (hi - lo) / (B : ℝ))| * (uAB A B * Sq Vab n) := by
          rw [abs_mul, abs_of_nonneg hW_nn, abs_mul, abs_of_nonneg (mul_nonneg hu_nn hSq_nn)]
    _ ≤ (uAB A B * (Vb : ℝ) ^ 2) * (Vb : ℝ) + 4 * (uAB A B * (Vb : ℝ)) := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul hW_le hcount_err (abs_nonneg _) (by positivity)
          · exact mul_le_mul hlen (mul_le_mul_of_nonneg_left hSq_le hu_nn) (mul_nonneg hu_nn hSq_nn) (by norm_num)
    _ ≤ uAB A B * (Vb : ℝ) ^ 3 + 4 * uAB A B * (Vb : ℝ) ^ 3 := by
          have h4 : 4 * (uAB A B * (Vb : ℝ)) ≤ 4 * uAB A B * (Vb : ℝ) ^ 3 := by
            have := mul_le_mul_of_nonneg_left hVb_le_cube (show 0 ≤ 4 * uAB A B by positivity)
            linarith
          nlinarith
    _ ≤ 8 * uAB A B * (Vb : ℝ) ^ 3 := by
          have : 0 ≤ uAB A B * (Vb : ℝ) ^ 3 := by positivity
          linarith

end
end KcDeviationSpcV2
