import Mathlib
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Interface
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.CorollariesPart1
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PrepLemmas
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PrepLemmas2
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.SiegelWalfiszGrh













namespace Conjectures.Goldbach.Maynard11over21

open Finset Filter
open scoped BigOperators Classical

noncomputable section





lemma abs_card_ap_Icc_sub_le (L₁ L₂ m : ℕ) (b : ℤ) (hm : 1 ≤ m) :
    |(((Finset.Icc L₁ L₂).filter (fun n : ℕ => (m : ℤ) ∣ ((n : ℤ) - b))).card : ℝ) -
      ((Finset.Icc L₁ L₂).card : ℝ) / (m : ℝ)| ≤ 1 := by
  by_cases hLU : L₁ ≤ L₂
  · have hCard : (Finset.Icc L₁ L₂).card = L₂ + 1 - L₁ := Nat.card_Icc L₁ L₂

    let len := L₂ + 1 - L₁
    let S := (Finset.range len).filter (fun k : ℕ => (m : ℤ) ∣ (((L₁ + k : ℕ) : ℤ) - b))
    have hBij : ((Finset.Icc L₁ L₂).filter (fun n : ℕ => (m : ℤ) ∣ ((n : ℤ) - b))).card = S.card := by
      refine Finset.card_bij (fun n _ => n - L₁) ?_ ?_ ?_
      · intro n hn
        obtain ⟨hnI, hdvd⟩ := Finset.mem_filter.mp hn
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hnI
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        rwa [Nat.add_sub_of_le h1]
      · intro n₁ h1 n₂ h2 heq
        have a1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).1
        have a2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).1
        omega
      · intro k hk
        obtain ⟨hkR, hdvd⟩ := Finset.mem_filter.mp hk
        have hlt := Finset.mem_range.mp hkR
        refine ⟨L₁ + k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hdvd⟩, by omega⟩
    rw [hBij, hCard]

    let q := len / m
    let r := len % m
    have hlenEq : len = q * m + r := (Nat.div_add_mod' len m).symm
    have hrLt : r < m := Nat.mod_lt len (by omega)

    have hBlockOne : ∀ a : ℕ, ((Finset.Ico a (a + m)).filter (fun k : ℕ => (m : ℤ) ∣ (((L₁ + k : ℕ) : ℤ) - b))).card = 1 := by
      intro a
      let rem : ℤ := (b - ((L₁ + a : ℕ) : ℤ)) % (m : ℤ)
      have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
      have hrem0 : 0 ≤ rem := Int.emod_nonneg _ hmZ.ne'
      have hremLt : rem < (m : ℤ) := Int.emod_lt_of_pos _ hmZ
      let k₀ : ℕ := a + rem.toNat
      have hk0Mem : k₀ ∈ (Finset.Ico a (a + m)).filter (fun k : ℕ => (m : ℤ) ∣ (((L₁ + k : ℕ) : ℤ) - b)) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
        have hEq : (((L₁ + k₀ : ℕ) : ℤ) - b) = rem - (b - ((L₁ + a : ℕ) : ℤ)) := by
          have : (rem.toNat : ℤ) = rem := Int.toNat_of_nonneg hrem0
          dsimp [k₀]; rw [this]; ring
        rw [hEq]
        refine ⟨-((b - ((L₁ + a : ℕ) : ℤ)) / (m : ℤ)), ?_⟩
        have hdm := Int.emod_add_mul_ediv (b - ((L₁ + a : ℕ) : ℤ)) (m : ℤ)
        dsimp [rem]; push_cast at hdm ⊢; linarith
      refine Finset.card_eq_one.mpr ⟨k₀, Finset.eq_singleton_iff_unique_mem.mpr ⟨hk0Mem, ?_⟩⟩
      intro k hk
      obtain ⟨hkI, hdvd1⟩ := Finset.mem_filter.mp hk
      obtain ⟨hk0I, hdvd2⟩ := Finset.mem_filter.mp hk0Mem
      have hdiff : (m : ℤ) ∣ ((k : ℤ) - (k₀ : ℤ)) := by
        have hsub := dvd_sub hdvd1 hdvd2
        convert hsub using 1; push_cast; ring
      obtain ⟨t, ht⟩ := hdiff
      obtain ⟨ha1, hb1⟩ := Finset.mem_Ico.mp hkI
      obtain ⟨ha2, hb2⟩ := Finset.mem_Ico.mp hk0I
      have ht0 : t = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hneg | hpos
        · have : (m : ℤ) * t ≤ -(m : ℤ) := by nlinarith
          omega
        · have : (m : ℤ) ≤ (m : ℤ) * t := by nlinarith
          omega
      rw [ht0, mul_zero] at ht
      omega

    have hFull : ∀ t : ℕ, ((Finset.range (t * m)).filter (fun k : ℕ => (m : ℤ) ∣ (((L₁ + k : ℕ) : ℤ) - b))).card = t := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        have hU : Finset.range ((t + 1) * m) = Finset.range (t * m) ∪ Finset.Ico (t * m) (t * m + m) := by
          ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; ring_nf; omega
        have hD : Disjoint (Finset.range (t * m)) (Finset.Ico (t * m) (t * m + m)) := by
          rw [Finset.disjoint_left]; intro j h1 h2
          have := Finset.mem_range.mp h1; have := (Finset.mem_Ico.mp h2).1; omega
        rw [hU, Finset.filter_union, Finset.card_union_of_disjoint (hD.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
          ih, hBlockOne]
    have hRemLe1 : ((Finset.Ico (q * m) (q * m + r)).filter (fun k : ℕ => (m : ℤ) ∣ (((L₁ + k : ℕ) : ℤ) - b))).card ≤ 1 := by
      have hSub : Finset.Ico (q * m) (q * m + r) ⊆ Finset.Ico (q * m) (q * m + m) :=
        Finset.Ico_subset_Ico_right (by omega)
      exact (Finset.card_le_card (Finset.filter_subset_filter _ hSub)).trans_eq (hBlockOne (q * m))
    have hSplitS : S.card = q + ((Finset.Ico (q * m) (q * m + r)).filter
        (fun k : ℕ => (m : ℤ) ∣ (((L₁ + k : ℕ) : ℤ) - b))).card := by
      have hU : Finset.range len = Finset.range (q * m) ∪ Finset.Ico (q * m) (q * m + r) := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hD : Disjoint (Finset.range (q * m)) (Finset.Ico (q * m) (q * m + r)) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        have := Finset.mem_range.mp h1; have := (Finset.mem_Ico.mp h2).1; omega
      dsimp only [S]
      rw [hU, Finset.filter_union, Finset.card_union_of_disjoint (hD.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
        hFull q]
    have hLo : (q : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast (by omega : q ≤ S.card)
    have hHi : (S.card : ℝ) ≤ (q : ℝ) + 1 := by exact_mod_cast (by omega : S.card ≤ q + 1)
    have hLenDiv : (q : ℝ) ≤ (len : ℝ) / (m : ℝ) ∧ (len : ℝ) / (m : ℝ) ≤ (q : ℝ) + 1 := by
      have hmPos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hlenR : (len : ℝ) = (q : ℝ) * (m : ℝ) + (r : ℝ) := by exact_mod_cast hlenEq
      have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      have hrM : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast hrLt.le
      rw [hlenR, add_div, mul_div_cancel_right₀ _ hmPos.ne']
      constructor
      · have : 0 ≤ (r : ℝ) / (m : ℝ) := div_nonneg hr0 hmPos.le; linarith
      · have : (r : ℝ) / (m : ℝ) ≤ 1 := div_le_one_of_le₀ hrM hmPos.le; linarith
    rw [abs_le]
    constructor <;> linarith
  · have hEmpty : Finset.Icc L₁ L₂ = ∅ := Finset.Icc_eq_empty hLU
    rw [hEmpty]; simp


lemma sum_divisors_moebius_div_eq_totient_div {q : ℕ} (hq : 1 ≤ q) :
    (∑ g ∈ q.divisors, ((ArithmeticFunction.moebius g : ℤ) : ℝ) / (g : ℝ)) =
      (q.totient : ℝ) / (q : ℝ) := by
  have hq0 : q ≠ 0 := by omega
  have hTot : (∑ g ∈ q.divisors, (ArithmeticFunction.moebius g : ℤ) * ((q / g : ℕ) : ℤ)) = (q.totient : ℤ) := by
    have hExpand : (∑ g ∈ q.divisors, (ArithmeticFunction.moebius g : ℤ) * ((q / g : ℕ) : ℤ)) =
        ∑ g ∈ q.divisors, ∑ d ∈ (q / g).divisors, (ArithmeticFunction.moebius g : ℤ) * (d.totient : ℤ) := by
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← Finset.mul_sum]; congr 1
      exact_mod_cast (Nat.sum_totient (q / g)).symm
    rw [hExpand]
    have hSwap : (∑ g ∈ q.divisors, ∑ d ∈ (q / g).divisors, (ArithmeticFunction.moebius g : ℤ) * (d.totient : ℤ)) =
        ∑ d ∈ q.divisors, (d.totient : ℤ) * ∑ g ∈ (q / d).divisors, (ArithmeticFunction.moebius g : ℤ) := by
      calc
        _ = ∑ g ∈ q.divisors, ∑ d ∈ q.divisors,
              if g * d ∣ q then (ArithmeticFunction.moebius g : ℤ) * (d.totient : ℤ) else 0 := by
          refine Finset.sum_congr rfl fun g hg => ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext d; simp only [Finset.mem_filter, Nat.mem_divisors]
          have hgDvd : g ∣ q := (Nat.mem_divisors.mp hg).1
          have hqg0 : q / g ≠ 0 := fun h0 => by
            have := Nat.mul_div_cancel' hgDvd; rw [h0, mul_zero] at this; omega
          constructor
          · rintro ⟨hd, _⟩
            have hgd : g * d ∣ q := by
              have := mul_dvd_mul_left g hd; rwa [Nat.mul_div_cancel' hgDvd] at this
            exact ⟨⟨(dvd_mul_left d g).trans hgd, hq0⟩, hgd⟩
          · rintro ⟨⟨_, _⟩, hgd⟩
            refine ⟨?_, hqg0⟩
            have hgPos : 0 < g := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_dvd_iff] at hgDvd; omega
            obtain ⟨t, ht⟩ := hgd
            refine ⟨t, ?_⟩
            have : g * (q / g) = g * (d * t) := by rw [Nat.mul_div_cancel' hgDvd, ht, mul_assoc]
            exact Nat.eq_of_mul_eq_mul_left hgPos this
        _ = ∑ d ∈ q.divisors, ∑ g ∈ q.divisors,
              if g * d ∣ q then (ArithmeticFunction.moebius g : ℤ) * (d.totient : ℤ) else 0 := Finset.sum_comm
        _ = ∑ d ∈ q.divisors, (d.totient : ℤ) * ∑ g ∈ (q / d).divisors, (ArithmeticFunction.moebius g : ℤ) := by
          refine Finset.sum_congr rfl fun d hd => ?_
          rw [Finset.mul_sum, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => mul_comm _ _
          ext g; simp only [Finset.mem_filter, Nat.mem_divisors]
          have hdDvd : d ∣ q := (Nat.mem_divisors.mp hd).1
          have hqd0 : q / d ≠ 0 := fun h0 => by
            have := Nat.mul_div_cancel' hdDvd; rw [h0, mul_zero] at this; omega
          constructor
          · rintro ⟨⟨_, _⟩, hgd⟩
            refine ⟨?_, hqd0⟩
            have hdPos : 0 < d := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_dvd_iff] at hdDvd; omega
            obtain ⟨t, ht⟩ := hgd
            refine ⟨t, ?_⟩
            have : d * (q / d) = d * (g * t) := by rw [Nat.mul_div_cancel' hdDvd, ht]; ring
            exact Nat.eq_of_mul_eq_mul_left hdPos this
          · rintro ⟨hg, _⟩
            have hgd : g * d ∣ q := by
              have := mul_dvd_mul_left d hg; rw [Nat.mul_div_cancel' hdDvd] at this; rwa [mul_comm]
            exact ⟨⟨(dvd_mul_right g d).trans hgd, hq0⟩, hgd⟩
    rw [hSwap]
    rw [Finset.sum_eq_single q]
    · rw [Nat.div_self (by omega : 0 < q)]; simp
    · intro d hd hne
      have hdDvd : d ∣ q := (Nat.mem_divisors.mp hd).1
      have hqdNe1 : q / d ≠ 1 := fun h1 => by
        have := Nat.mul_div_cancel' hdDvd; rw [h1, mul_one] at this; exact hne this
      have hMob0 : (∑ g ∈ (q / d).divisors, ArithmeticFunction.moebius g) = 0 := by
        have hAt : ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) *
            (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) (q / d) = (1 : ArithmeticFunction ℤ) (q / d) :=
          congrArg (fun f => f (q / d)) ArithmeticFunction.moebius_mul_coe_zeta
        rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply,
          Nat.sum_divisorsAntidiagonal (f := fun a b => ArithmeticFunction.moebius a * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) b)] at hAt
        simp only [hqdNe1, ↓reduceIte] at hAt
        have hEq : (∑ g ∈ (q / d).divisors, ArithmeticFunction.moebius g) =
            ∑ g ∈ (q / d).divisors, ArithmeticFunction.moebius g * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) ((q / d) / g) := by
          refine Finset.sum_congr rfl fun g hg => ?_
          have hqg : (q / d) / g ≠ 0 := fun h0 => by
            have hgd := (Nat.mem_divisors.mp hg).1
            have := Nat.mul_div_cancel' hgd; rw [h0, mul_zero] at this
            have hqd0 : q / d ≠ 0 := (Nat.mem_divisors.mp hg).2; omega
          simp [ArithmeticFunction.zeta_apply, hqg]
        rw [hEq]; exact hAt
      rw [hMob0, mul_zero]
    · intro hnot; exact absurd (Nat.mem_divisors.mpr ⟨dvd_rfl, hq0⟩) hnot
  have hCast : (∑ g ∈ q.divisors, ((ArithmeticFunction.moebius g : ℤ) : ℝ) * ((q / g : ℕ) : ℝ)) = (q.totient : ℝ) := by
    have h1 := congrArg (Int.cast : ℤ → ℝ) hTot
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] using h1
  have hqPos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rw [eq_div_iff hqPos.ne', Finset.sum_mul, ← hCast]
  refine Finset.sum_congr rfl fun g hg => ?_
  have hgDvd : g ∣ q := (Nat.mem_divisors.mp hg).1
  have hgPos : (0 : ℝ) < (g : ℝ) := by
    have : g ≠ 0 := fun h0 => by rw [h0, zero_dvd_iff] at hgDvd; omega
    exact_mod_cast Nat.pos_of_ne_zero this
  have hDivEq : ((q / g : ℕ) : ℝ) = (q : ℝ) / (g : ℝ) := by
    rw [eq_div_iff hgPos.ne']
    exact_mod_cast Nat.div_mul_cancel hgDvd
  rw [hDivEq]; ring



lemma abs_card_dvd_coprime_Icc_sub_le (L₁ L₂ d q : ℕ) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (hcop : Nat.Coprime d q) :
    |(((Finset.Icc L₁ L₂).filter (fun ℓ : ℕ => d ∣ ℓ ∧ Nat.Coprime ℓ q)).card : ℝ) -
      ((Finset.Icc L₁ L₂).card : ℝ) * (q.totient : ℝ) / ((q : ℝ) * (d : ℝ))| ≤
      (q.divisors.card : ℝ) := by
  have hMobInd : ∀ ℓ : ℕ, (if Nat.Coprime ℓ q then (1 : ℝ) else 0) =
      ∑ g ∈ q.divisors, if g ∣ ℓ then ((ArithmeticFunction.moebius g : ℤ) : ℝ) else 0 := by
    intro ℓ
    have h1 : (∑ g ∈ q.divisors, if g ∣ ℓ then ((ArithmeticFunction.moebius g : ℤ) : ℝ) else 0) =
        ∑ g ∈ (Nat.gcd ℓ q).divisors, ((ArithmeticFunction.moebius g : ℤ) : ℝ) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext g
      simp only [Finset.mem_filter, Nat.mem_divisors]
      have hgcd0 : Nat.gcd ℓ q ≠ 0 := Nat.ne_of_gt (Nat.gcd_pos_of_pos_right ℓ (by omega))
      exact ⟨fun ⟨⟨hgq, _⟩, hgℓ⟩ => ⟨Nat.dvd_gcd hgℓ hgq, hgcd0⟩,
        fun ⟨hgd, _⟩ => ⟨⟨hgd.trans (Nat.gcd_dvd_right ℓ q), by omega⟩, hgd.trans (Nat.gcd_dvd_left ℓ q)⟩⟩
    rw [h1]
    have hMobZ : (∑ g ∈ (Nat.gcd ℓ q).divisors, ArithmeticFunction.moebius g) =
        if Nat.gcd ℓ q = 1 then (1 : ℤ) else 0 := by
      have hAt : ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) *
          (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) (Nat.gcd ℓ q) = (1 : ArithmeticFunction ℤ) (Nat.gcd ℓ q) :=
        congrArg (fun f => f (Nat.gcd ℓ q)) ArithmeticFunction.moebius_mul_coe_zeta
      rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply,
        Nat.sum_divisorsAntidiagonal (f := fun a b => ArithmeticFunction.moebius a * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) b)] at hAt
      have hEq : (∑ g ∈ (Nat.gcd ℓ q).divisors, ArithmeticFunction.moebius g) =
          ∑ g ∈ (Nat.gcd ℓ q).divisors, ArithmeticFunction.moebius g *
            (ArithmeticFunction.zeta : ArithmeticFunction ℤ) ((Nat.gcd ℓ q) / g) := by
        refine Finset.sum_congr rfl fun g hg => ?_
        have hdiv0 : (Nat.gcd ℓ q) / g ≠ 0 := fun h0 => by
          have := Nat.mul_div_cancel' (Nat.mem_divisors.mp hg).1; rw [h0, mul_zero] at this
          have := (Nat.mem_divisors.mp hg).2; omega
        simp [ArithmeticFunction.zeta_apply, hdiv0]
      rw [hEq]; exact hAt
    have hCast : (∑ g ∈ (Nat.gcd ℓ q).divisors, ((ArithmeticFunction.moebius g : ℤ) : ℝ)) =
        if Nat.gcd ℓ q = 1 then (1 : ℝ) else 0 := by
      have := congrArg (Int.cast : ℤ → ℝ) hMobZ
      simpa using this
    rw [hCast]
  have hCardEq :
      (((Finset.Icc L₁ L₂).filter (fun ℓ : ℕ => d ∣ ℓ ∧ Nat.Coprime ℓ q)).card : ℝ) =
      ∑ g ∈ q.divisors, ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
        (((Finset.Icc L₁ L₂).filter (fun ℓ : ℕ => ((d * g : ℕ) : ℤ) ∣ ((ℓ : ℤ) - 0))).card : ℝ) := by
    have h1 : (((Finset.Icc L₁ L₂).filter (fun ℓ : ℕ => d ∣ ℓ ∧ Nat.Coprime ℓ q)).card : ℝ) =
        ∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (fun ℓ : ℕ => d ∣ ℓ), if Nat.Coprime ℓ q then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter, Finset.filter_filter]; simp
    rw [h1]
    simp_rw [hMobInd]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g hg => ?_
    have hgDvdQ : g ∣ q := (Nat.mem_divisors.mp hg).1
    have hcopDG : Nat.Coprime d g := hcop.coprime_dvd_right hgDvdQ
    rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 3
    ext ℓ
    simp only [Finset.mem_filter, sub_zero, Int.natCast_dvd_natCast]
    exact ⟨fun ⟨hI, hdℓ, hgℓ⟩ => ⟨hI, hcopDG.mul_dvd_of_dvd_of_dvd hdℓ hgℓ⟩,
      fun ⟨hI, hdg⟩ => ⟨hI, (dvd_mul_right d g).trans hdg, (dvd_mul_left g d).trans hdg⟩⟩
  have hMainEq :
      ((Finset.Icc L₁ L₂).card : ℝ) * (q.totient : ℝ) / ((q : ℝ) * (d : ℝ)) =
      ∑ g ∈ q.divisors, ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
        (((Finset.Icc L₁ L₂).card : ℝ) / ((d * g : ℕ) : ℝ)) := by
    have h1 := sum_divisors_moebius_div_eq_totient_div hq
    have h2 : ((Finset.Icc L₁ L₂).card : ℝ) * (q.totient : ℝ) / ((q : ℝ) * (d : ℝ)) =
        (((Finset.Icc L₁ L₂).card : ℝ) / (d : ℝ)) * ((q.totient : ℝ) / (q : ℝ)) := by ring
    rw [h2, ← h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => by push_cast; ring
  rw [hCardEq, hMainEq, ← Finset.sum_sub_distrib]
  calc
    |∑ g ∈ q.divisors, (((ArithmeticFunction.moebius g : ℤ) : ℝ) *
          (((Finset.Icc L₁ L₂).filter (fun ℓ : ℕ => ((d * g : ℕ) : ℤ) ∣ ((ℓ : ℤ) - 0))).card : ℝ) -
        ((ArithmeticFunction.moebius g : ℤ) : ℝ) * (((Finset.Icc L₁ L₂).card : ℝ) / ((d * g : ℕ) : ℝ)))|
        ≤ ∑ g ∈ q.divisors, |((ArithmeticFunction.moebius g : ℤ) : ℝ) *
            ((((Finset.Icc L₁ L₂).filter (fun ℓ : ℕ => ((d * g : ℕ) : ℤ) ∣ ((ℓ : ℤ) - 0))).card : ℝ) -
             ((Finset.Icc L₁ L₂).card : ℝ) / ((d * g : ℕ) : ℝ))| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g _ => ?_)
      rw [mul_sub]
    _ ≤ ∑ _g ∈ q.divisors, (1 : ℝ) := by
      refine Finset.sum_le_sum fun g hg => ?_
      have hg1 : 1 ≤ g := Nat.pos_of_ne_zero (fun h0 => by
        have := (Nat.mem_divisors.mp hg).1; rw [h0, zero_dvd_iff] at this; omega)
      have hmob : |((ArithmeticFunction.moebius g : ℤ) : ℝ)| ≤ 1 := by
        rcases eq_or_ne (ArithmeticFunction.moebius g) 0 with h0 | hne
        · simp [h0]
        · have hsq : Squarefree g := by
            by_contra hnsq; exact hne (ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq)
          rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; simp
      rw [abs_mul]
      calc _ ≤ 1 * 1 := mul_le_mul hmob (abs_card_ap_Icc_sub_le L₁ L₂ (d * g) 0 (by nlinarith))
              (abs_nonneg _) (by norm_num)
        _ = 1 := one_mul 1
    _ = (q.divisors.card : ℝ) := by simp





private lemma crt_ap_dvd_iff {d q : ℕ} (b : ℤ) (hcop : Nat.Coprime d q) :
    ∃ c : ℤ, ∀ ℓ : ℕ, ((q : ℤ) ∣ ((ℓ : ℤ) - b) ∧ d ∣ ℓ) ↔ (((q * d : ℕ) : ℤ) ∣ ((ℓ : ℤ) - c)) := by
  let u : ℤ := Nat.gcdA d q
  let v : ℤ := Nat.gcdB d q
  have hBez : (d : ℤ) * u + (q : ℤ) * v = 1 := by
    have h := Nat.gcd_eq_gcd_ab d q
    rw [hcop.gcd_eq_one] at h
    simpa [u, v] using h.symm
  refine ⟨b * (d : ℤ) * u, fun ℓ => ?_⟩
  constructor
  · rintro ⟨hq, hd⟩
    have hdZ : (d : ℤ) ∣ ((ℓ : ℤ) - b * (d : ℤ) * u) := by
      have hd' : (d : ℤ) ∣ (ℓ : ℤ) := Int.natCast_dvd_natCast.mpr hd
      have h2 : (d : ℤ) ∣ b * (d : ℤ) * u := ⟨b * u, by ring⟩
      exact dvd_sub hd' h2
    have hqZ : (q : ℤ) ∣ ((ℓ : ℤ) - b * (d : ℤ) * u) := by
      have hEq : (ℓ : ℤ) - b * (d : ℤ) * u = ((ℓ : ℤ) - b) + (q : ℤ) * (b * v) := by
        linear_combination -b * hBez
      rw [hEq]; exact dvd_add hq (dvd_mul_right _ _)
    have hcopZ : IsCoprime (q : ℤ) (d : ℤ) := hcop.symm.isCoprime
    push_cast
    exact hcopZ.mul_dvd hqZ hdZ
  · intro hqd
    push_cast at hqd
    have hq0 : (q : ℤ) ∣ ((ℓ : ℤ) - b * (d : ℤ) * u) := (dvd_mul_right (q : ℤ) (d : ℤ)).trans hqd
    have hd0 : (d : ℤ) ∣ ((ℓ : ℤ) - b * (d : ℤ) * u) := (dvd_mul_left (d : ℤ) (q : ℤ)).trans hqd
    constructor
    · have hEq : (ℓ : ℤ) - b = ((ℓ : ℤ) - b * (d : ℤ) * u) - (q : ℤ) * (b * v) := by
        linear_combination b * hBez
      rw [hEq]; exact dvd_sub hq0 (dvd_mul_right _ _)
    · have hdZ : (d : ℤ) ∣ (ℓ : ℤ) := by
        have hEq : (ℓ : ℤ) = ((ℓ : ℤ) - b * (d : ℤ) * u) + (d : ℤ) * (b * u) := by ring
        rw [hEq]; exact dvd_add hd0 (dvd_mul_right _ _)
      exact Int.natCast_dvd_natCast.mp hdZ




lemma brun_typeI_pointwise_apR
    {x z C_brun : ℝ} {a : ℤ} {q k L₁ L₂ : ℕ}
    (hx16 : 16 ≤ x) (hq1 : 1 ≤ q) (hcopQ : Nat.Coprime q a.natAbs) (hL1 : 1 ≤ L₁)
    (hCbrunPos : 0 ≤ C_brun) (hy0Nn : 0 ≤ y0Param x)
    (hBrunSpec :
      let m : ℕ := ⌊(Real.log (Real.log x)) ^ 2 / 4⌋₊
      ∀ r : ℕ, r = 2 * m ∨ r = 2 * m + 1 →
        (∀ d : ℕ, brunWeight z r d ≠ 0 → 1 ≤ d ∧ (d : ℝ) ≤ y0Param x) ∧
        ∀ (ω : ℕ → ℝ), (ω 1 = 1) →
          (∀ u v : ℕ, Nat.Coprime u v → ω (u * v) = ω u * ω v) →
          (∀ p : ℕ, p.Prime → 0 ≤ ω p ∧ ω p ≤ 1) →
          |(∑ d ∈ Finset.Icc 1 ⌊y0Param x⌋₊, brunWeight z r d * (ω d / (d : ℝ))) -
            ∏ p ∈ (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime, (1 - ω p / (p : ℝ))| ≤
            C_brun * (Real.log x) ^ (-Real.log (Real.log x))) :
    |∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (fun ℓ => IsRoughGt z ℓ), apWeightR a q (k * ℓ)| ≤
      2 * C_brun * (((Finset.Icc L₁ L₂).card : ℝ) / (q : ℝ)) * (Real.log x) ^ (-Real.log (Real.log x)) +
      (1 + (q.divisors.card : ℝ)) * y0Param x := by
  by_cases hcopKQ : Nat.Coprime k q
  · obtain ⟨b, hcopB, hApC⟩ := apWeightC_mul_coprime a hq1 hcopQ hcopKQ
    have hApR : ∀ ℓ : ℕ, apWeightR a q (k * ℓ) = apWeightR b q ℓ := fun ℓ => by
      have h := hApC ℓ
      rw [mul_comm] at h
      exact Complex.ofReal_injective h
    have hEqSum :
        (∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (fun ℓ => IsRoughGt z ℓ), apWeightR a q (k * ℓ)) =
        (((Finset.Icc L₁ L₂).filter (fun ℓ => IsRoughGt z ℓ ∧ (q : ℤ) ∣ ((ℓ : ℤ) - b))).card : ℝ) -
        ((1 : ℝ) / (q.totient : ℝ)) *
          (((Finset.Icc L₁ L₂).filter (fun ℓ => IsRoughGt z ℓ ∧ Nat.Coprime ℓ q)).card : ℝ) := by
      have h1 := Finset.sum_congr rfl fun ℓ (_ : ℓ ∈ (Finset.Icc L₁ L₂).filter (fun ℓ => IsRoughGt z ℓ)) => hApR ℓ
      have hUnf : ∀ ℓ : ℕ, apWeightR b q ℓ =
          (if (q : ℤ) ∣ ((ℓ : ℤ) - b) then (1 : ℝ) else 0) -
          (if Nat.Coprime ℓ q then (1 : ℝ) / (q.totient : ℝ) else 0) := fun _ => rfl
      rw [h1]
      simp_rw [hUnf]
      rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
        Finset.filter_filter, Finset.filter_filter]
      simp [mul_comm]
    rw [hEqSum]
    let m : ℕ := ⌊(Real.log (Real.log x)) ^ 2 / 4⌋₊
    let D := Finset.Icc 1 ⌊y0Param x⌋₊
    let ω : ℕ → ℝ := fun d => if Nat.Coprime d q then (1 : ℝ) else 0
    have hω1 : ω 1 = 1 := by simp [ω]
    have hωMul : ∀ u v : ℕ, Nat.Coprime u v → ω (u * v) = ω u * ω v := fun u v _ => by
      dsimp only [ω]
      by_cases hu : Nat.Coprime u q <;> by_cases hv : Nat.Coprime v q
      · have huv : Nat.Coprime (u * v) q := Nat.coprime_mul_iff_left.mpr ⟨hu, hv⟩
        simp only [eq_true huv, eq_true hu, eq_true hv, ↓reduceIte, mul_one]
      · have huv : ¬ Nat.Coprime (u * v) q := fun h => hv (Nat.coprime_mul_iff_left.mp h).2
        simp only [eq_false huv, eq_true hu, eq_false hv, ↓reduceIte, mul_zero]
      · have huv : ¬ Nat.Coprime (u * v) q := fun h => hu (Nat.coprime_mul_iff_left.mp h).1
        simp only [eq_false huv, eq_false hu, eq_true hv, ↓reduceIte, zero_mul]
      · have huv : ¬ Nat.Coprime (u * v) q := fun h => hu (Nat.coprime_mul_iff_left.mp h).1
        simp only [eq_false huv, eq_false hu, eq_false hv, ↓reduceIte, zero_mul]
    have hωBd : ∀ p : ℕ, p.Prime → 0 ≤ ω p ∧ ω p ≤ 1 := fun p _ => by
      dsimp [ω]; split_ifs <;> norm_num
    let W : ℝ := ∏ p ∈ (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime, (1 - ω p / (p : ℝ))
    let M : ℝ := ((Finset.Icc L₁ L₂).card : ℝ) / (q : ℝ) * W
    let E_main : ℝ := C_brun * (((Finset.Icc L₁ L₂).card : ℝ) / (q : ℝ)) * (Real.log x) ^ (-Real.log (Real.log x))
    have hDcard : (D.card : ℝ) ≤ y0Param x := by
      have h1 : D.card = ⌊y0Param x⌋₊ := by simp [D, Nat.card_Icc]
      rw [h1]; exact Nat.floor_le hy0Nn
    have hBrunAbs1 : ∀ r d : ℕ, |brunWeight z r d| ≤ 1 := fun r d => by
      dsimp [brunWeight]
      split_ifs with h
      · rw [ArithmeticFunction.moebius_apply_of_squarefree h.1]; simp
      · simp

    have hBrunSwap : ∀ (r : ℕ) (hrm : r = 2 * m ∨ r = 2 * m + 1) (P : ℕ → Prop),
        (∑ ℓ ∈ (Finset.Icc L₁ L₂).filter P, ∑ d ∈ ℓ.divisors, brunWeight z r d) =
        ∑ d ∈ D, brunWeight z r d * (((Finset.Icc L₁ L₂).filter (fun ℓ => P ℓ ∧ d ∣ ℓ)).card : ℝ) := by
      intro r hrm P
      have hSupp := (hBrunSpec r hrm).1
      have hIn' : ∀ ℓ ∈ (Finset.Icc L₁ L₂).filter P,
          (∑ d ∈ ℓ.divisors, brunWeight z r d) = ∑ d ∈ D, if d ∣ ℓ then brunWeight z r d else 0 := by
        intro ℓ hℓ
        have hℓ1 : 1 ≤ ℓ := hL1.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1).1
        rw [← Finset.sum_filter]
        symm
        refine Finset.sum_subset (fun d hd => Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2, by omega⟩) ?_
        intro d hd hnot
        by_contra hnz
        obtain ⟨hd1, hdY0⟩ := hSupp d hnz
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, Nat.le_floor hdY0⟩, (Nat.mem_divisors.mp hd).1⟩)
      rw [Finset.sum_congr rfl hIn', Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

    let S₁ : ℝ := (((Finset.Icc L₁ L₂).filter (fun ℓ => IsRoughGt z ℓ ∧ (q : ℤ) ∣ ((ℓ : ℤ) - b))).card : ℝ)
    have hS1Approx : ∀ r : ℕ, r = 2 * m ∨ r = 2 * m + 1 →
        |(∑ d ∈ D, brunWeight z r d *
            (((Finset.Icc L₁ L₂).filter (fun ℓ : ℕ => (q : ℤ) ∣ ((ℓ : ℤ) - b) ∧ d ∣ ℓ)).card : ℝ)) - M| ≤
        E_main + y0Param x := by
      intro r hrm
      have hMainErr := (hBrunSpec r hrm).2 ω hω1 hωMul hωBd
      have hTermErr :
          |(∑ d ∈ D, brunWeight z r d *
              (((Finset.Icc L₁ L₂).filter (fun ℓ : ℕ => (q : ℤ) ∣ ((ℓ : ℤ) - b) ∧ d ∣ ℓ)).card : ℝ)) -
            ((Finset.Icc L₁ L₂).card : ℝ) / (q : ℝ) *
              (∑ d ∈ D, brunWeight z r d * (ω d / (d : ℝ)))| ≤ y0Param x := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        calc
          _ ≤ ∑ d ∈ D, |brunWeight z r d *
                ((((Finset.Icc L₁ L₂).filter (fun ℓ : ℕ => (q : ℤ) ∣ ((ℓ : ℤ) - b) ∧ d ∣ ℓ)).card : ℝ) -
                  ((Finset.Icc L₁ L₂).card : ℝ) / (q : ℝ) * (ω d / (d : ℝ)))| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
            exact le_of_eq (congrArg abs (by ring))
          _ ≤ ∑ _d ∈ D, (1 : ℝ) := by
            refine Finset.sum_le_sum fun d hd => ?_
            have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
            rw [abs_mul]
            have hCardErr : |(((Finset.Icc L₁ L₂).filter (fun ℓ : ℕ => (q : ℤ) ∣ ((ℓ : ℤ) - b) ∧ d ∣ ℓ)).card : ℝ) -
                ((Finset.Icc L₁ L₂).card : ℝ) / (q : ℝ) * (ω d / (d : ℝ))| ≤ 1 := by
              by_cases hcopDQ : Nat.Coprime d q
              · obtain ⟨c, hc⟩ := crt_ap_dvd_iff b hcopDQ
                have hFiltEq : (Finset.Icc L₁ L₂).filter (fun ℓ : ℕ => (q : ℤ) ∣ ((ℓ : ℤ) - b) ∧ d ∣ ℓ) =
                    (Finset.Icc L₁ L₂).filter (fun ℓ : ℕ => (((q * d : ℕ) : ℤ) ∣ ((ℓ : ℤ) - c))) := by
                  ext ℓ; simp only [Finset.mem_filter, hc]
                rw [hFiltEq]
                have hRhs : ((Finset.Icc L₁ L₂).card : ℝ) / (q : ℝ) * (ω d / (d : ℝ)) =
                    ((Finset.Icc L₁ L₂).card : ℝ) / ((q * d : ℕ) : ℝ) := by
                  have hωd : ω d = 1 := by dsimp [ω]; simp only [eq_true hcopDQ, ↓reduceIte]
                  rw [hωd]; push_cast; ring
                rw [hRhs]
                exact abs_card_ap_Icc_sub_le L₁ L₂ (q * d) c (by nlinarith)
              · have hEmpty : (Finset.Icc L₁ L₂).filter (fun ℓ : ℕ => (q : ℤ) ∣ ((ℓ : ℤ) - b) ∧ d ∣ ℓ) = ∅ := by
                  rw [Finset.eq_empty_iff_forall_notMem]
                  intro ℓ hℓ
                  obtain ⟨_, hqDvd, hdDvd⟩ := Finset.mem_filter.mp hℓ
                  let g := Nat.gcd d q
                  have hgNe1 : g ≠ 1 := hcopDQ
                  have hgd : (g : ℤ) ∣ (ℓ : ℤ) := Int.natCast_dvd_natCast.mpr ((Nat.gcd_dvd_left d q).trans hdDvd)
                  have hgq : (g : ℤ) ∣ ((ℓ : ℤ) - b) := (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right d q)).trans hqDvd
                  have hgb : (g : ℤ) ∣ b := by
                    have hsub := dvd_sub hgd hgq
                    simpa using hsub
                  have hgbN : g ∣ b.natAbs := Int.natCast_dvd.mp hgb
                  have hg1 : g ∣ Nat.gcd q b.natAbs := Nat.dvd_gcd (Nat.gcd_dvd_right d q) hgbN
                  rw [hcopB.gcd_eq_one] at hg1
                  exact hgNe1 (Nat.eq_one_of_dvd_one hg1)
                rw [hEmpty]; dsimp [ω]; simp only [hcopDQ, ↓reduceIte]; simp
            calc |brunWeight z r d| * _ ≤ 1 * 1 := mul_le_mul (hBrunAbs1 r d) hCardErr (abs_nonneg _) (by norm_num)
              _ = 1 := one_mul 1
          _ = (D.card : ℝ) := by simp
          _ ≤ y0Param x := hDcard
      have hMulMain : |((Finset.Icc L₁ L₂).card : ℝ) / (q : ℝ) *
            (∑ d ∈ D, brunWeight z r d * (ω d / (d : ℝ))) - M| ≤ E_main := by
        dsimp [M, E_main]
        rw [← mul_sub, abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
        calc _ ≤ ((Finset.Icc L₁ L₂).card : ℝ) / (q : ℝ) * (C_brun * (Real.log x) ^ (-Real.log (Real.log x))) :=
              mul_le_mul_of_nonneg_left hMainErr (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          _ = _ := by ring
      calc
        _ = |((∑ d ∈ D, brunWeight z r d *
                (((Finset.Icc L₁ L₂).filter (fun ℓ : ℕ => (q : ℤ) ∣ ((ℓ : ℤ) - b) ∧ d ∣ ℓ)).card : ℝ)) -
              ((Finset.Icc L₁ L₂).card : ℝ) / (q : ℝ) * (∑ d ∈ D, brunWeight z r d * (ω d / (d : ℝ)))) +
            (((Finset.Icc L₁ L₂).card : ℝ) / (q : ℝ) * (∑ d ∈ D, brunWeight z r d * (ω d / (d : ℝ))) - M)| := by
          congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (by linarith only [hTermErr, hMulMain])
    have hS1Bounds : |S₁ - M| ≤ E_main + y0Param x := by
      have hUp : S₁ ≤ ∑ d ∈ D, brunWeight z (2 * m) d *
          (((Finset.Icc L₁ L₂).filter (fun ℓ : ℕ => (q : ℤ) ∣ ((ℓ : ℤ) - b) ∧ d ∣ ℓ)).card : ℝ) := by
        have hSwEq :
            (∑ d ∈ D, brunWeight z (2 * m) d *
              (((Finset.Icc L₁ L₂).filter (fun ℓ : ℕ => (q : ℤ) ∣ ((ℓ : ℤ) - b) ∧ d ∣ ℓ)).card : ℝ)) =
            ∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (fun ℓ : ℕ => (q : ℤ) ∣ ((ℓ : ℤ) - b)),
              ∑ d ∈ ℓ.divisors, brunWeight z (2 * m) d := by
          exact (Finset.sum_congr rfl fun d _ => by congr 3; ext ℓ; simp only [Finset.mem_filter]).trans
            ((hBrunSwap (2 * m) (Or.inl rfl) (fun ℓ : ℕ => (q : ℤ) ∣ ((ℓ : ℤ) - b))).symm.trans
              (Finset.sum_congr (by ext ℓ; simp only [Finset.mem_filter]) fun _ _ => rfl))
        rw [hSwEq]
        have hS1Eq : S₁ = ∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (fun ℓ : ℕ => (q : ℤ) ∣ ((ℓ : ℤ) - b)),
            if IsRoughGt z ℓ then (1 : ℝ) else 0 := by
          dsimp [S₁]; rw [← Finset.sum_filter, Finset.filter_filter]; simp [and_comm]
        rw [hS1Eq]
        refine Finset.sum_le_sum fun ℓ hℓ => ?_
        have hℓ1 : 1 ≤ ℓ := hL1.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1).1
        by_cases hr : IsRoughGt z ℓ
        · simp only [hr, ↓reduceIte, ((brunWeight_sieve_bounds z m hℓ1).1 hr).1, le_refl]
        · simp only [hr, ↓reduceIte]; exact ((brunWeight_sieve_bounds z m hℓ1).2 hr).2
      have hLo : (∑ d ∈ D, brunWeight z (2 * m + 1) d *
          (((Finset.Icc L₁ L₂).filter (fun ℓ : ℕ => (q : ℤ) ∣ ((ℓ : ℤ) - b) ∧ d ∣ ℓ)).card : ℝ)) ≤ S₁ := by
        have hSwEq :
            (∑ d ∈ D, brunWeight z (2 * m + 1) d *
              (((Finset.Icc L₁ L₂).filter (fun ℓ : ℕ => (q : ℤ) ∣ ((ℓ : ℤ) - b) ∧ d ∣ ℓ)).card : ℝ)) =
            ∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (fun ℓ : ℕ => (q : ℤ) ∣ ((ℓ : ℤ) - b)),
              ∑ d ∈ ℓ.divisors, brunWeight z (2 * m + 1) d := by
          exact (Finset.sum_congr rfl fun d _ => by congr 3; ext ℓ; simp only [Finset.mem_filter]).trans
            ((hBrunSwap (2 * m + 1) (Or.inr rfl) (fun ℓ : ℕ => (q : ℤ) ∣ ((ℓ : ℤ) - b))).symm.trans
              (Finset.sum_congr (by ext ℓ; simp only [Finset.mem_filter]) fun _ _ => rfl))
        rw [hSwEq]
        have hS1Eq : S₁ = ∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (fun ℓ : ℕ => (q : ℤ) ∣ ((ℓ : ℤ) - b)),
            if IsRoughGt z ℓ then (1 : ℝ) else 0 := by
          dsimp [S₁]; rw [← Finset.sum_filter, Finset.filter_filter]; simp [and_comm]
        rw [hS1Eq]
        refine Finset.sum_le_sum fun ℓ hℓ => ?_
        have hℓ1 : 1 ≤ ℓ := hL1.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1).1
        by_cases hr : IsRoughGt z ℓ
        · simp only [hr, ↓reduceIte, ((brunWeight_sieve_bounds z m hℓ1).1 hr).2, le_refl]
        · simp only [hr, ↓reduceIte]; exact ((brunWeight_sieve_bounds z m hℓ1).2 hr).1
      have hAup := (abs_sub_le_iff.mp (hS1Approx (2 * m) (Or.inl rfl))).1
      have hAlo := (abs_sub_le_iff.mp (hS1Approx (2 * m + 1) (Or.inr rfl))).2
      exact abs_sub_le_iff.mpr ⟨by linarith only [hUp, hAup], by linarith only [hLo, hAlo]⟩

    let S₂ : ℝ := (((Finset.Icc L₁ L₂).filter (fun ℓ => IsRoughGt z ℓ ∧ Nat.Coprime ℓ q)).card : ℝ)
    have hPhiPos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
    have hS2Approx : ∀ r : ℕ, r = 2 * m ∨ r = 2 * m + 1 →
        |((1 : ℝ) / (q.totient : ℝ)) *
            (∑ d ∈ D, brunWeight z r d *
              (((Finset.Icc L₁ L₂).filter (fun ℓ => Nat.Coprime ℓ q ∧ d ∣ ℓ)).card : ℝ)) - M| ≤
        E_main + (q.divisors.card : ℝ) * y0Param x := by
      intro r hrm
      have hMainErr := (hBrunSpec r hrm).2 ω hω1 hωMul hωBd
      have hTermErr :
          |((1 : ℝ) / (q.totient : ℝ)) *
              (∑ d ∈ D, brunWeight z r d *
                (((Finset.Icc L₁ L₂).filter (fun ℓ => Nat.Coprime ℓ q ∧ d ∣ ℓ)).card : ℝ)) -
            ((Finset.Icc L₁ L₂).card : ℝ) / (q : ℝ) *
              (∑ d ∈ D, brunWeight z r d * (ω d / (d : ℝ)))| ≤
          (q.divisors.card : ℝ) * y0Param x := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        calc
          _ ≤ ∑ d ∈ D, |((1 : ℝ) / (q.totient : ℝ)) * brunWeight z r d *
                ((((Finset.Icc L₁ L₂).filter (fun ℓ => Nat.Coprime ℓ q ∧ d ∣ ℓ)).card : ℝ) -
                  ((Finset.Icc L₁ L₂).card : ℝ) * (q.totient : ℝ) / ((q : ℝ) * (d : ℝ)) * ω d)| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
            refine le_of_eq (congrArg abs ?_)
            field_simp [hPhiPos.ne']
          _ ≤ ∑ _d ∈ D, (q.divisors.card : ℝ) := by
            refine Finset.sum_le_sum fun d hd => ?_
            have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
            rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (q.totient : ℝ))]
            have hCardErr : |(((Finset.Icc L₁ L₂).filter (fun ℓ => Nat.Coprime ℓ q ∧ d ∣ ℓ)).card : ℝ) -
                ((Finset.Icc L₁ L₂).card : ℝ) * (q.totient : ℝ) / ((q : ℝ) * (d : ℝ)) * ω d| ≤
                (q.divisors.card : ℝ) := by
              by_cases hcopDQ : Nat.Coprime d q
              · have hωd : ω d = 1 := by simp [ω, hcopDQ]
                rw [hωd, mul_one]
                have hFiltEq : (Finset.Icc L₁ L₂).filter (fun ℓ => Nat.Coprime ℓ q ∧ d ∣ ℓ) =
                    (Finset.Icc L₁ L₂).filter (fun ℓ => d ∣ ℓ ∧ Nat.Coprime ℓ q) := by
                  ext ℓ; simp only [Finset.mem_filter, and_comm]
                rw [hFiltEq]
                exact abs_card_dvd_coprime_Icc_sub_le L₁ L₂ d q hd1 hq1 hcopDQ
              · have hEmpty : (Finset.Icc L₁ L₂).filter (fun ℓ => Nat.Coprime ℓ q ∧ d ∣ ℓ) = ∅ := by
                  rw [Finset.eq_empty_iff_forall_notMem]
                  intro ℓ hℓ
                  obtain ⟨_, hcopLQ, hdDvd⟩ := Finset.mem_filter.mp hℓ
                  exact hcopDQ (hcopLQ.coprime_dvd_left hdDvd)
                rw [hEmpty]; dsimp [ω]; simp only [hcopDQ, ↓reduceIte]; simp
            have hInvPhiLe1 : (1 : ℝ) / (q.totient : ℝ) ≤ 1 := by
              have h1 : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
              exact div_le_one_of_le₀ h1 hPhiPos.le
            have hProd1 : ((1 : ℝ) / (q.totient : ℝ)) * |brunWeight z r d| ≤ 1 := by
              calc _ ≤ 1 * 1 := mul_le_mul hInvPhiLe1 (hBrunAbs1 r d) (abs_nonneg _) (by norm_num)
                _ = 1 := one_mul 1
            calc _ ≤ 1 * (q.divisors.card : ℝ) := mul_le_mul hProd1 hCardErr (abs_nonneg _) (by norm_num)
              _ = (q.divisors.card : ℝ) := one_mul _
          _ = (D.card : ℝ) * (q.divisors.card : ℝ) := by simp
          _ ≤ y0Param x * (q.divisors.card : ℝ) := mul_le_mul_of_nonneg_right hDcard (Nat.cast_nonneg _)
          _ = (q.divisors.card : ℝ) * y0Param x := mul_comm _ _
      have hMulMain : |((Finset.Icc L₁ L₂).card : ℝ) / (q : ℝ) *
            (∑ d ∈ D, brunWeight z r d * (ω d / (d : ℝ))) - M| ≤ E_main := by
        dsimp [M, E_main]
        rw [← mul_sub, abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
        calc _ ≤ ((Finset.Icc L₁ L₂).card : ℝ) / (q : ℝ) * (C_brun * (Real.log x) ^ (-Real.log (Real.log x))) :=
              mul_le_mul_of_nonneg_left hMainErr (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          _ = _ := by ring
      calc
        _ = |(((1 : ℝ) / (q.totient : ℝ)) *
                (∑ d ∈ D, brunWeight z r d *
                  (((Finset.Icc L₁ L₂).filter (fun ℓ => Nat.Coprime ℓ q ∧ d ∣ ℓ)).card : ℝ)) -
              ((Finset.Icc L₁ L₂).card : ℝ) / (q : ℝ) * (∑ d ∈ D, brunWeight z r d * (ω d / (d : ℝ)))) +
            (((Finset.Icc L₁ L₂).card : ℝ) / (q : ℝ) * (∑ d ∈ D, brunWeight z r d * (ω d / (d : ℝ))) - M)| := by
          congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (by linarith only [hTermErr, hMulMain])
    have hS2Bounds : |((1 : ℝ) / (q.totient : ℝ)) * S₂ - M| ≤ E_main + (q.divisors.card : ℝ) * y0Param x := by
      have hUp : S₂ ≤ ∑ d ∈ D, brunWeight z (2 * m) d *
          (((Finset.Icc L₁ L₂).filter (fun ℓ => Nat.Coprime ℓ q ∧ d ∣ ℓ)).card : ℝ) := by
        have hSwEq :
            (∑ d ∈ D, brunWeight z (2 * m) d *
              (((Finset.Icc L₁ L₂).filter (fun ℓ => Nat.Coprime ℓ q ∧ d ∣ ℓ)).card : ℝ)) =
            ∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (fun ℓ => Nat.Coprime ℓ q),
              ∑ d ∈ ℓ.divisors, brunWeight z (2 * m) d := by
          exact (Finset.sum_congr rfl fun d _ => by congr 3; ext ℓ; simp only [Finset.mem_filter]).trans
            ((hBrunSwap (2 * m) (Or.inl rfl) (fun ℓ => Nat.Coprime ℓ q)).symm.trans
              (Finset.sum_congr (by ext ℓ; simp only [Finset.mem_filter]) fun _ _ => rfl))
        rw [hSwEq]
        have hS2Eq : S₂ = ∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (fun ℓ => Nat.Coprime ℓ q),
            if IsRoughGt z ℓ then (1 : ℝ) else 0 := by
          dsimp [S₂]; rw [← Finset.sum_filter, Finset.filter_filter]; simp [and_comm]
        rw [hS2Eq]
        refine Finset.sum_le_sum fun ℓ hℓ => ?_
        have hℓ1 : 1 ≤ ℓ := hL1.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1).1
        by_cases hr : IsRoughGt z ℓ
        · simp only [hr, ↓reduceIte, ((brunWeight_sieve_bounds z m hℓ1).1 hr).1, le_refl]
        · simp only [hr, ↓reduceIte]; exact ((brunWeight_sieve_bounds z m hℓ1).2 hr).2
      have hLo : (∑ d ∈ D, brunWeight z (2 * m + 1) d *
          (((Finset.Icc L₁ L₂).filter (fun ℓ => Nat.Coprime ℓ q ∧ d ∣ ℓ)).card : ℝ)) ≤ S₂ := by
        have hSwEq :
            (∑ d ∈ D, brunWeight z (2 * m + 1) d *
              (((Finset.Icc L₁ L₂).filter (fun ℓ => Nat.Coprime ℓ q ∧ d ∣ ℓ)).card : ℝ)) =
            ∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (fun ℓ => Nat.Coprime ℓ q),
              ∑ d ∈ ℓ.divisors, brunWeight z (2 * m + 1) d := by
          exact (Finset.sum_congr rfl fun d _ => by congr 3; ext ℓ; simp only [Finset.mem_filter]).trans
            ((hBrunSwap (2 * m + 1) (Or.inr rfl) (fun ℓ => Nat.Coprime ℓ q)).symm.trans
              (Finset.sum_congr (by ext ℓ; simp only [Finset.mem_filter]) fun _ _ => rfl))
        rw [hSwEq]
        have hS2Eq : S₂ = ∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (fun ℓ => Nat.Coprime ℓ q),
            if IsRoughGt z ℓ then (1 : ℝ) else 0 := by
          dsimp [S₂]; rw [← Finset.sum_filter, Finset.filter_filter]; simp [and_comm]
        rw [hS2Eq]
        refine Finset.sum_le_sum fun ℓ hℓ => ?_
        have hℓ1 : 1 ≤ ℓ := hL1.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1).1
        by_cases hr : IsRoughGt z ℓ
        · simp only [hr, ↓reduceIte, ((brunWeight_sieve_bounds z m hℓ1).1 hr).2, le_refl]
        · simp only [hr, ↓reduceIte]; exact ((brunWeight_sieve_bounds z m hℓ1).2 hr).1
      have hUp' := mul_le_mul_of_nonneg_left hUp (by positivity : (0 : ℝ) ≤ 1 / (q.totient : ℝ))
      have hLo' := mul_le_mul_of_nonneg_left hLo (by positivity : (0 : ℝ) ≤ 1 / (q.totient : ℝ))
      have hAup := (abs_sub_le_iff.mp (hS2Approx (2 * m) (Or.inl rfl))).1
      have hAlo := (abs_sub_le_iff.mp (hS2Approx (2 * m + 1) (Or.inr rfl))).2
      exact abs_sub_le_iff.mpr ⟨by linarith only [hUp', hAup], by linarith only [hLo', hAlo]⟩

    calc
      |S₁ - (1 : ℝ) / (q.totient : ℝ) * S₂|
          = |(S₁ - M) - ((1 : ℝ) / (q.totient : ℝ) * S₂ - M)| := by congr 1; ring
      _ ≤ |S₁ - M| + |(1 : ℝ) / (q.totient : ℝ) * S₂ - M| := abs_sub _ _
      _ ≤ (E_main + y0Param x) + (E_main + (q.divisors.card : ℝ) * y0Param x) := add_le_add hS1Bounds hS2Bounds
      _ = 2 * C_brun * (((Finset.Icc L₁ L₂).card : ℝ) / (q : ℝ)) * (Real.log x) ^ (-Real.log (Real.log x)) +
            (1 + (q.divisors.card : ℝ)) * y0Param x := by dsimp [E_main]; ring
  ·
    have hZero : ∀ ℓ : ℕ, apWeightR a q (k * ℓ) = 0 := fun ℓ => by
      dsimp [apWeightR]
      have hNotCop : ¬ Nat.Coprime (k * ℓ) q := fun h => hcopKQ (Nat.coprime_mul_iff_left.mp h).1
      have hNotDvd : ¬ ((q : ℤ) ∣ (((k * ℓ : ℕ) : ℤ) - a)) := by
        intro hdvd
        let g := Nat.gcd k q
        have hgNe1 : g ≠ 1 := hcopKQ
        have hgk : (g : ℤ) ∣ ((k * ℓ : ℕ) : ℤ) :=
          Int.natCast_dvd_natCast.mpr ((Nat.gcd_dvd_left k q).trans (dvd_mul_right k ℓ))
        have hgq : (g : ℤ) ∣ (((k * ℓ : ℕ) : ℤ) - a) :=
          (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right k q)).trans hdvd
        have hga : (g : ℤ) ∣ a := by simpa using dvd_sub hgk hgq
        have hg1 : g ∣ Nat.gcd q a.natAbs := Nat.dvd_gcd (Nat.gcd_dvd_right k q) (Int.natCast_dvd.mp hga)
        rw [hcopQ.gcd_eq_one] at hg1
        exact hgNe1 (Nat.eq_one_of_dvd_one hg1)
      rw [Int.natCast_mul] at hNotDvd
      simp only [hNotDvd, hNotCop, ↓reduceIte, sub_self]
    rw [Finset.sum_eq_zero fun ℓ _ => hZero ℓ, abs_zero]
    have h1 : 0 ≤ 2 * C_brun * (((Finset.Icc L₁ L₂).card : ℝ) / (q : ℝ)) * (Real.log x) ^ (-Real.log (Real.log x)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCbrunPos) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
        (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
    linarith [h1, mul_nonneg (show (0 : ℝ) ≤ 1 + (q.divisors.card : ℝ) by positivity) hy0Nn]











theorem brun_typeI_smooth_apC
    (a : ℤ) {ε B₀ c_x A : ℝ} (hε : 0 < ε) (_hB0 : 0 ≤ B₀) (hcx : 0 < c_x) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x z Q K L : ℝ) (K₁ K₂ L₁ L₂ : ℕ) (η : ℕ → ℂ),
        16 ≤ x → 2 ≤ z → z ≤ z0Param x →
        1 ≤ Q → Q ≤ x → 1 ≤ K → K ≤ x → 1 ≤ L →
        K * L ≤ c_x * x → K * Q ≤ x ^ (1 - ε) →
        1 ≤ K₁ → K₂ ≤ ⌊2 * K⌋₊ → 1 ≤ L₁ → L₂ ≤ ⌊2 * L⌋₊ →
        DivisorBounded B₀ η →
        ∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
          ‖∑ k ∈ Finset.Icc K₁ K₂, η k *
            ∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (fun ℓ => IsRoughGt z ℓ), apWeightC a q (k * ℓ)‖ ≤
          C * x / (Real.log x) ^ A := by
  let k₀ : ℕ := ⌈B₀⌉₊
  obtain ⟨x_brun, hxBrun16, C_brun, hCbrunPos, hBrunAll⟩ := brun_fundamental_lemma_main_error 1 le_rfl

  have hLLTend : Tendsto (fun x : ℝ => Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hEvLL : ∀ᶠ x : ℝ in atTop, max (2 / ε) (A + (2 ^ k₀ : ℝ) + 4) ≤ Real.log (Real.log x) :=
    hLLTend.eventually_ge_atTop _
  have hEvLog : ∀ᶠ x : ℝ in atTop,
      (Real.log (2 * x) + 1) ^ (2 ^ k₀ + 4) * (Real.log x) ^ A ≤ x ^ (ε / 2) := by
    let E : ℝ := (2 ^ k₀ : ℝ) + 4 + A
    have hEpos : 0 < E := by dsimp [E]; positivity
    have ho := (isLittleO_log_rpow_rpow_atTop E (show 0 < ε / 2 by linarith)).bound
      (show (0 : ℝ) < (1 / 3) ^ E by positivity)
    filter_upwards [ho, eventually_ge_atTop (16 : ℝ)] with x hx hx16
    have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
    have hlogGe2 : 2 ≤ Real.log x := by
      have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
      have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
      linarith [Real.log_two_gt_d9]
    have hLog2x1 : Real.log (2 * x) + 1 ≤ 3 * Real.log x := by
      have hle : 2 * x ≤ x ^ 2 := by nlinarith only [hx16]
      have h1 : Real.log (2 * x) ≤ 2 * Real.log x :=
        (Real.log_le_log (by linarith) hle).trans_eq (by rw [Real.log_pow]; ring)
      linarith
    have h2' : (Real.log x) ^ E ≤ (1 / 3) ^ E * x ^ (ε / 2) := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlogPos.le E),
        abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) (ε / 2))] using hx
    have h1' : (Real.log (2 * x) + 1) ^ (2 ^ k₀ + 4) * (Real.log x) ^ A ≤ (3 * Real.log x) ^ E := by
      have hnn : 0 ≤ Real.log (2 * x) + 1 := by
        have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * x by linarith); linarith
      calc
        (Real.log (2 * x) + 1) ^ (2 ^ k₀ + 4) * (Real.log x) ^ A
            ≤ (3 * Real.log x) ^ (2 ^ k₀ + 4) * (3 * Real.log x) ^ A :=
          mul_le_mul (pow_le_pow_left₀ hnn hLog2x1 _)
            (Real.rpow_le_rpow hlogPos.le (by linarith) hA.le) (by positivity) (by positivity)
        _ = (3 * Real.log x) ^ ((2 ^ k₀ + 4 : ℕ) : ℝ) * (3 * Real.log x) ^ A := by rw [Real.rpow_natCast]
        _ = (3 * Real.log x) ^ E := by
          rw [← Real.rpow_add (by linarith)]; congr 1; dsimp [E]; push_cast; ring
    calc
      _ ≤ (3 * Real.log x) ^ E := h1'
      _ = (3 : ℝ) ^ E * (Real.log x) ^ E := Real.mul_rpow (by norm_num) hlogPos.le
      _ ≤ (3 : ℝ) ^ E * ((1 / 3) ^ E * x ^ (ε / 2)) := mul_le_mul_of_nonneg_left h2' (by positivity)
      _ = ((3 : ℝ) * (1 / 3)) ^ E * x ^ (ε / 2) := by rw [← mul_assoc, ← Real.mul_rpow (by norm_num) (by norm_num)]
      _ = x ^ (ε / 2) := by norm_num
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp (hEvLL.and (hEvLog.and (eventually_ge_atTop (max 16 x_brun))))
  let X₀ : ℝ := max 16 x₁
  let C_big : ℝ := 32 * C_brun * c_x * (3 : ℝ) ^ (2 ^ k₀) + 16
  let C_small : ℝ := 16 * c_x * X₀ * (Real.log (2 * X₀) + 1) ^ (2 ^ k₀) * (Real.log X₀) ^ A + 1
  refine ⟨max C_big C_small, lt_of_lt_of_le (by dsimp [C_big]; positivity) (le_max_left _ _), ?_⟩
  intro x z Q K L K₁ K₂ L₁ L₂ η hx16 hz2 hzz0 hQ1 hQleX hK1 hKleX hL1R hKL hKQ hK1_1 hK2le hL1_1 hL2le hDivη
  have hxPos : 0 < x := by linarith
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogGe2 : 2 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]

  have hSumη : (∑ k ∈ Finset.Icc K₁ K₂, ‖η k‖) ≤ 2 * K * (Real.log (2 * x) + 1) ^ (2 ^ k₀) := by
    have hFl1 : 1 ≤ ⌊2 * K⌋₊ := Nat.le_floor (by norm_num; linarith)
    have hFlLe : (⌊2 * K⌋₊ : ℝ) ≤ 2 * K := Nat.floor_le (by linarith)
    have hSubK : Finset.Icc K₁ K₂ ⊆ Finset.Icc 1 ⌊2 * K⌋₊ := Finset.Icc_subset_Icc hK1_1 hK2le
    have hEachK : ∀ k ∈ Finset.Icc 1 ⌊2 * K⌋₊, ‖η k‖ ≤ ((k.divisors.card : ℝ) ^ k₀) := fun k hk => by
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hd1 : (1 : ℝ) ≤ (k.divisors.card : ℝ) := by
        exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd k, by omega⟩⟩)
      calc ‖η k‖ ≤ (k.divisors.card : ℝ) ^ B₀ := hDivη k hk1
        _ ≤ (k.divisors.card : ℝ) ^ (k₀ : ℝ) := Real.rpow_le_rpow_of_exponent_le hd1 (Nat.le_ceil B₀)
        _ = (k.divisors.card : ℝ) ^ k₀ := Real.rpow_natCast _ k₀
    have hLogLe : Real.log (⌊2 * K⌋₊ : ℝ) + 1 ≤ Real.log (2 * x) + 1 := by
      have := Real.log_le_log (by exact_mod_cast hFl1) (hFlLe.trans (show 2 * K ≤ 2 * x by linarith))
      linarith
    have hLogNn : 0 ≤ Real.log (⌊2 * K⌋₊ : ℝ) + 1 := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ (⌊2 * K⌋₊ : ℝ) by exact_mod_cast hFl1); linarith
    calc
      (∑ k ∈ Finset.Icc K₁ K₂, ‖η k‖)
          ≤ ∑ k ∈ Finset.Icc 1 ⌊2 * K⌋₊, ((k.divisors.card : ℝ) ^ k₀) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hSubK (fun _ _ _ => norm_nonneg _)).trans
          (Finset.sum_le_sum hEachK)
      _ ≤ (⌊2 * K⌋₊ : ℝ) * (Real.log (⌊2 * K⌋₊ : ℝ) + 1) ^ (2 ^ k₀) := sum_divisors_pow_le_log k₀ hFl1
      _ ≤ (2 * K) * (Real.log (2 * x) + 1) ^ (2 ^ k₀) :=
        mul_le_mul hFlLe (pow_le_pow_left₀ hLogNn hLogLe _) (by positivity) (by linarith)
  have hLcard : ((Finset.Icc L₁ L₂).card : ℝ) ≤ 2 * L := by
    have h1 : (Finset.Icc L₁ L₂).card ≤ L₂ := by
      have hSub : Finset.Icc L₁ L₂ ⊆ Finset.Icc 1 L₂ := Finset.Icc_subset_Icc_left hL1_1
      exact (Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc])
    exact (Nat.cast_le.mpr (h1.trans hL2le)).trans (Nat.floor_le (by linarith))
  have hQcard : (((dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs)).card : ℝ) ≤ 2 * Q := by
    have hSub : (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs) ⊆ Finset.Icc 1 ⌊2 * Q⌋₊ := fun q hq => by
      obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1
      exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
    exact (Nat.cast_le.mpr ((Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc]))).trans
      (Nat.floor_le (by linarith))
  by_cases hxBig : X₀ ≤ x
  · obtain ⟨hLLbig, hLogBound, hxBase⟩ := hx₁ x ((le_max_right 16 x₁).trans hxBig)
    have hxBrun : x_brun ≤ x := (le_max_right 16 x_brun).trans hxBase
    have hBrunSpec := hBrunAll x z hxBrun hz2 hzz0
    have hy0Nn : 0 ≤ y0Param x := Real.rpow_nonneg hxPos.le _

    have hEachQ : ∀ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
        ‖∑ k ∈ Finset.Icc K₁ K₂, η k *
          ∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (fun ℓ => IsRoughGt z ℓ), apWeightC a q (k * ℓ)‖ ≤
        (∑ k ∈ Finset.Icc K₁ K₂, ‖η k‖) *
          (2 * C_brun * (((Finset.Icc L₁ L₂).card : ℝ) / (q : ℝ)) * (Real.log x) ^ (-Real.log (Real.log x)) +
            (1 + (q.divisors.card : ℝ)) * y0Param x) := by
      intro q hq
      obtain ⟨hqI, hcopQ⟩ := Finset.mem_filter.mp hq
      have hq1 : 1 ≤ q := by have := (Finset.mem_Ioc.mp hqI).1; omega
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [norm_mul]
      have hReal : ‖∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (fun ℓ => IsRoughGt z ℓ), apWeightC a q (k * ℓ)‖ =
          |∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (fun ℓ => IsRoughGt z ℓ), apWeightR a q (k * ℓ)| := by
        dsimp [apWeightC]; rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
      rw [hReal]
      exact mul_le_mul_of_nonneg_left
        (brun_typeI_pointwise_apR hx16 hq1 hcopQ hL1_1 hCbrunPos.le hy0Nn hBrunSpec) (norm_nonneg _)
    have hSum1 := Finset.sum_le_sum hEachQ
    rw [← Finset.mul_sum] at hSum1
    simp_rw [Finset.sum_add_distrib] at hSum1

    have hSumInvQ : (∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs), (1 : ℝ) / (q : ℝ)) ≤ 2 := by
      calc
        _ ≤ ∑ _q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs), (1 : ℝ) / Q := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hqGtQ : Q < (q : ℝ) := by
            have h1 : (⌊Q⌋₊ : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
            linarith [Nat.lt_floor_add_one Q]
          exact one_div_le_one_div_of_le (by linarith) hqGtQ.le
        _ = (((dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs)).card : ℝ) / Q := by
          simp [div_eq_mul_inv]
        _ ≤ (2 * Q) / Q := div_le_div_of_nonneg_right hQcard (by linarith)
        _ = 2 := by field_simp [(show (0 : ℝ) < Q by linarith).ne']

    have hSumTauQ : (∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
          (1 + (q.divisors.card : ℝ))) ≤ 4 * Q * (Real.log (2 * x) + 1) ^ 2 := by
      have hFl1 : 1 ≤ ⌊2 * Q⌋₊ := Nat.le_floor (by norm_num; linarith)
      have hFlLe : (⌊2 * Q⌋₊ : ℝ) ≤ 2 * Q := Nat.floor_le (by linarith)
      have hSubQ : (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs) ⊆ Finset.Icc 1 ⌊2 * Q⌋₊ := fun q hq => by
        obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1
        exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
      have hLogLe : Real.log (⌊2 * Q⌋₊ : ℝ) + 1 ≤ Real.log (2 * x) + 1 := by
        have := Real.log_le_log (by exact_mod_cast hFl1) (hFlLe.trans (show 2 * Q ≤ 2 * x by linarith)); linarith
      have hLogNn : 0 ≤ Real.log (⌊2 * Q⌋₊ : ℝ) + 1 := by
        have := Real.log_nonneg (show (1 : ℝ) ≤ (⌊2 * Q⌋₊ : ℝ) by exact_mod_cast hFl1); linarith
      have hLogGe1 : (1 : ℝ) ≤ Real.log (2 * x) + 1 := by
        have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * x by linarith); linarith
      have hTau1 : (∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs), (q.divisors.card : ℝ)) ≤
          2 * Q * (Real.log (2 * x) + 1) ^ 2 := by
        calc
          _ ≤ ∑ q ∈ Finset.Icc 1 ⌊2 * Q⌋₊, ((q.divisors.card : ℝ) ^ 1) := by
            simp only [pow_one]
            exact Finset.sum_le_sum_of_subset_of_nonneg hSubQ (fun _ _ _ => Nat.cast_nonneg _)
          _ ≤ (⌊2 * Q⌋₊ : ℝ) * (Real.log (⌊2 * Q⌋₊ : ℝ) + 1) ^ (2 ^ 1) := sum_divisors_pow_le_log 1 hFl1
          _ ≤ (2 * Q) * (Real.log (2 * x) + 1) ^ 2 := by
            simpa using mul_le_mul hFlLe (pow_le_pow_left₀ hLogNn hLogLe 2) (by positivity) (by linarith)
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      have h1 : 2 * Q ≤ 2 * Q * (Real.log (2 * x) + 1) ^ 2 := by
        have hsq : (1 : ℝ) ≤ (Real.log (2 * x) + 1) ^ 2 := one_le_pow₀ hLogGe1
        nlinarith only [hsq, hQ1]
      linarith only [hQcard, hTau1, h1]

    have hPiece1 :
        (∑ k ∈ Finset.Icc K₁ K₂, ‖η k‖) *
          (∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
            2 * C_brun * (((Finset.Icc L₁ L₂).card : ℝ) / (q : ℝ)) * (Real.log x) ^ (-Real.log (Real.log x))) ≤
        32 * C_brun * c_x * (3 : ℝ) ^ (2 ^ k₀) * x / (Real.log x) ^ A := by
      have hPull : (∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
            2 * C_brun * (((Finset.Icc L₁ L₂).card : ℝ) / (q : ℝ)) * (Real.log x) ^ (-Real.log (Real.log x))) =
          (2 * C_brun * ((Finset.Icc L₁ L₂).card : ℝ) * (Real.log x) ^ (-Real.log (Real.log x))) *
            (∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs), (1 : ℝ) / (q : ℝ)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hPull]
      have hLog2x1 : Real.log (2 * x) + 1 ≤ 3 * Real.log x := by
        have hle : 2 * x ≤ x ^ 2 := by nlinarith only [hx16]
        have h1 : Real.log (2 * x) ≤ 2 * Real.log x :=
          (Real.log_le_log (by linarith) hle).trans_eq (by rw [Real.log_pow]; ring)
        linarith
      have hLogPow : (Real.log (2 * x) + 1) ^ (2 ^ k₀) * (Real.log x) ^ (-Real.log (Real.log x)) ≤
          (3 : ℝ) ^ (2 ^ k₀) / (Real.log x) ^ A := by
        have hnn : 0 ≤ Real.log (2 * x) + 1 := by
          have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * x by linarith); linarith
        have h1 : (Real.log (2 * x) + 1) ^ (2 ^ k₀) ≤ (3 : ℝ) ^ (2 ^ k₀) * (Real.log x) ^ (2 ^ k₀) := by
          rw [← mul_pow]; exact pow_le_pow_left₀ hnn hLog2x1 _
        have hExp : (Real.log x) ^ (2 ^ k₀) * (Real.log x) ^ (-Real.log (Real.log x)) ≤ 1 / (Real.log x) ^ A := by
          rw [← Real.rpow_natCast (Real.log x) (2 ^ k₀), ← Real.rpow_add hlogPos,
            le_div_iff₀ (Real.rpow_pos_of_pos hlogPos A), ← Real.rpow_add hlogPos]
          have hNeg : ((2 ^ k₀ : ℕ) : ℝ) + -Real.log (Real.log x) + A ≤ 0 := by
            have := (le_max_right (2 / ε) (A + (2 ^ k₀ : ℝ) + 4)).trans hLLbig
            push_cast; linarith
          exact (Real.rpow_le_rpow_of_exponent_le (by linarith) hNeg).trans_eq (Real.rpow_zero _)
        calc
          _ ≤ ((3 : ℝ) ^ (2 ^ k₀) * (Real.log x) ^ (2 ^ k₀)) * (Real.log x) ^ (-Real.log (Real.log x)) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hlogPos.le _)
          _ = (3 : ℝ) ^ (2 ^ k₀) * ((Real.log x) ^ (2 ^ k₀) * (Real.log x) ^ (-Real.log (Real.log x))) := by ring
          _ ≤ (3 : ℝ) ^ (2 ^ k₀) * (1 / (Real.log x) ^ A) := mul_le_mul_of_nonneg_left hExp (by positivity)
          _ = (3 : ℝ) ^ (2 ^ k₀) / (Real.log x) ^ A := by ring
      have hStep1 :
          (∑ k ∈ Finset.Icc K₁ K₂, ‖η k‖) *
            ((2 * C_brun * ((Finset.Icc L₁ L₂).card : ℝ) * (Real.log x) ^ (-Real.log (Real.log x))) *
              (∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs), (1 : ℝ) / (q : ℝ))) ≤
          (2 * K * (Real.log (2 * x) + 1) ^ (2 ^ k₀)) *
            ((2 * C_brun * (2 * L) * (Real.log x) ^ (-Real.log (Real.log x))) * 2) := by
        have hPowNn : 0 ≤ (Real.log x) ^ (-Real.log (Real.log x)) := Real.rpow_nonneg hlogPos.le _
        have hL2Nn : 0 ≤ 2 * C_brun * ((Finset.Icc L₁ L₂).card : ℝ) * (Real.log x) ^ (-Real.log (Real.log x)) :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCbrunPos.le) (Nat.cast_nonneg _)) hPowNn
        have hR2Nn : 0 ≤ 2 * C_brun * (2 * L) * (Real.log x) ^ (-Real.log (Real.log x)) :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCbrunPos.le) (by linarith)) hPowNn
        have hSumηRnn : 0 ≤ 2 * K * (Real.log (2 * x) + 1) ^ (2 ^ k₀) :=
          mul_nonneg (by linarith) (pow_nonneg (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * x by linarith)]) _)
        refine mul_le_mul hSumη ?_ (mul_nonneg hL2Nn (Finset.sum_nonneg fun _ _ => by positivity)) hSumηRnn
        refine mul_le_mul ?_ hSumInvQ (Finset.sum_nonneg fun _ _ => by positivity) hR2Nn
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLcard (by positivity)) hPowNn
      have hPowNn' : 0 ≤ (Real.log (2 * x) + 1) ^ (2 ^ k₀) * (Real.log x) ^ (-Real.log (Real.log x)) :=
        mul_nonneg (pow_nonneg (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * x by linarith)]) _)
          (Real.rpow_nonneg hlogPos.le _)
      calc
        _ ≤ (2 * K * (Real.log (2 * x) + 1) ^ (2 ^ k₀)) *
              ((2 * C_brun * (2 * L) * (Real.log x) ^ (-Real.log (Real.log x))) * 2) := hStep1
        _ = 16 * C_brun * (K * L) * ((Real.log (2 * x) + 1) ^ (2 ^ k₀) * (Real.log x) ^ (-Real.log (Real.log x))) := by ring
        _ ≤ 16 * C_brun * (c_x * x) * ((3 : ℝ) ^ (2 ^ k₀) / (Real.log x) ^ A) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hKL (by positivity)) hLogPow hPowNn' (by positivity)
        _ ≤ 32 * C_brun * c_x * (3 : ℝ) ^ (2 ^ k₀) * x / (Real.log x) ^ A := by
          have hnn : 0 ≤ C_brun * c_x * (3 : ℝ) ^ (2 ^ k₀) * x / (Real.log x) ^ A := by positivity
          have hEq : 16 * C_brun * (c_x * x) * ((3 : ℝ) ^ (2 ^ k₀) / (Real.log x) ^ A) =
              16 * (C_brun * c_x * (3 : ℝ) ^ (2 ^ k₀) * x / (Real.log x) ^ A) := by ring
          have hEq2 : 32 * C_brun * c_x * (3 : ℝ) ^ (2 ^ k₀) * x / (Real.log x) ^ A =
              32 * (C_brun * c_x * (3 : ℝ) ^ (2 ^ k₀) * x / (Real.log x) ^ A) := by ring
          linarith only [hnn, hEq, hEq2]

    have hPiece2 :
        (∑ k ∈ Finset.Icc K₁ K₂, ‖η k‖) *
          (∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
            (1 + (q.divisors.card : ℝ)) * y0Param x) ≤
        16 * x / (Real.log x) ^ A := by
      rw [← Finset.sum_mul]
      have hy0Le : y0Param x ≤ x ^ (ε / 2) := by
        dsimp [y0Param]
        refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
        have hLL := (le_max_left (2 / ε) (A + (2 ^ k₀ : ℝ) + 4)).trans hLLbig
        have hLLpos : 0 < Real.log (Real.log x) := lt_of_lt_of_le (by positivity) hLL
        rw [div_le_iff₀ hLLpos]
        have h1 : 1 = (ε / 2) * (2 / ε) := by field_simp [hε.ne']
        have h2 := mul_le_mul_of_nonneg_left hLL (show 0 ≤ ε / 2 by linarith)
        linarith only [h1, h2]
      have hLog2xGe1 : (1 : ℝ) ≤ Real.log (2 * x) + 1 := by
        have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * x by linarith); linarith
      have hPow2Le4 : (Real.log (2 * x) + 1) ^ (2 ^ k₀ + 2) ≤ (Real.log (2 * x) + 1) ^ (2 ^ k₀ + 4) :=
        pow_le_pow_right₀ hLog2xGe1 (by omega)
      have hStep1 :
          (∑ k ∈ Finset.Icc K₁ K₂, ‖η k‖) *
            ((∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs), (1 + (q.divisors.card : ℝ))) * y0Param x) ≤
          (2 * K * (Real.log (2 * x) + 1) ^ (2 ^ k₀)) * ((4 * Q * (Real.log (2 * x) + 1) ^ 2) * x ^ (ε / 2)) :=
        mul_le_mul hSumη (mul_le_mul hSumTauQ hy0Le hy0Nn (by positivity))
          (mul_nonneg (Finset.sum_nonneg fun _ _ => by positivity) hy0Nn) (by positivity)
      have hLogDiv : (Real.log (2 * x) + 1) ^ (2 ^ k₀ + 4) ≤ x ^ (ε / 2) / (Real.log x) ^ A := by
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogPos A)]; exact hLogBound
      calc
        _ ≤ (2 * K * (Real.log (2 * x) + 1) ^ (2 ^ k₀)) * ((4 * Q * (Real.log (2 * x) + 1) ^ 2) * x ^ (ε / 2)) := hStep1
        _ = 8 * (K * Q) * x ^ (ε / 2) * (Real.log (2 * x) + 1) ^ (2 ^ k₀ + 2) := by rw [pow_add]; ring
        _ ≤ 8 * x ^ (1 - ε) * x ^ (ε / 2) * (Real.log (2 * x) + 1) ^ (2 ^ k₀ + 4) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKQ (by norm_num)) (by positivity))
            hPow2Le4 (by positivity) (by positivity)
        _ ≤ 8 * x ^ (1 - ε) * x ^ (ε / 2) * (x ^ (ε / 2) / (Real.log x) ^ A) :=
          mul_le_mul_of_nonneg_left hLogDiv (by positivity)
        _ = 8 * (x ^ (1 - ε) * x ^ (ε / 2) * x ^ (ε / 2)) / (Real.log x) ^ A := by ring
        _ = 8 * x / (Real.log x) ^ A := by
          have hXeq : x ^ (1 - ε) * x ^ (ε / 2) * x ^ (ε / 2) = x := by
            rw [← Real.rpow_add hxPos, ← Real.rpow_add hxPos]
            have : 1 - ε + ε / 2 + ε / 2 = 1 := by ring
            rw [this, Real.rpow_one]
          rw [hXeq]
        _ ≤ 16 * x / (Real.log x) ^ A := by
          have hnn : 0 ≤ x / (Real.log x) ^ A := by positivity
          linarith only [hnn, show 8 * x / (Real.log x) ^ A = 8 * (x / (Real.log x) ^ A) by ring,
            show 16 * x / (Real.log x) ^ A = 16 * (x / (Real.log x) ^ A) by ring]
    have hComb :
        32 * C_brun * c_x * (3 : ℝ) ^ (2 ^ k₀) * x / (Real.log x) ^ A + 16 * x / (Real.log x) ^ A =
        C_big * x / (Real.log x) ^ A := by dsimp [C_big]; ring
    rw [mul_add] at hSum1
    exact (by linarith only [hSum1, hPiece1, hPiece2, hComb] :
      _ ≤ C_big * x / (Real.log x) ^ A).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hxPos.le) (by positivity))
  ·
    have hxLt : x < X₀ := lt_of_not_ge hxBig
    have hEachQ : ∀ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
        ‖∑ k ∈ Finset.Icc K₁ K₂, η k *
          ∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (fun ℓ => IsRoughGt z ℓ), apWeightC a q (k * ℓ)‖ ≤
        (∑ k ∈ Finset.Icc K₁ K₂, ‖η k‖) * (4 * L) := by
      intro q hq
      have hq1 : 1 ≤ q := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1; omega
      have hAp2 : ∀ n, ‖apWeightC a q n‖ ≤ 2 := fun n => by
        have hphi1 : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
        have h1 := norm_apWeightC_le a q n
        have h2 : (1 : ℝ) / (q.totient : ℝ) ≤ 1 := div_le_one_of_le₀ hphi1 (by positivity)
        have h3 : (if (q : ℤ) ∣ ((n : ℤ) - a) then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
        linarith
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      calc
        _ ≤ ∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (fun ℓ => IsRoughGt z ℓ), ‖apWeightC a q (k * ℓ)‖ := norm_sum_le _ _
        _ ≤ ∑ _ℓ ∈ (Finset.Icc L₁ L₂).filter (fun ℓ => IsRoughGt z ℓ), (2 : ℝ) :=
          Finset.sum_le_sum fun ℓ _ => hAp2 (k * ℓ)
        _ = (((Finset.Icc L₁ L₂).filter (fun ℓ => IsRoughGt z ℓ)).card : ℝ) * 2 := by simp
        _ ≤ ((Finset.Icc L₁ L₂).card : ℝ) * 2 :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))) (by norm_num)
        _ ≤ (2 * L) * 2 := mul_le_mul_of_nonneg_right hLcard (by norm_num)
        _ = 4 * L := by ring
    have hLogLe1 : Real.log (2 * x) + 1 ≤ Real.log (2 * X₀) + 1 := by
      have := Real.log_le_log (by linarith) (by linarith : 2 * x ≤ 2 * X₀); linarith
    have hLogLe2 : (Real.log x) ^ A ≤ (Real.log X₀) ^ A :=
      Real.rpow_le_rpow hlogPos.le (Real.log_le_log hxPos hxLt.le) hA.le
    have hTriv :
        (∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
          ‖∑ k ∈ Finset.Icc K₁ K₂, η k *
            ∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (fun ℓ => IsRoughGt z ℓ), apWeightC a q (k * ℓ)‖) ≤
        16 * c_x * X₀ * (Real.log (2 * X₀) + 1) ^ (2 ^ k₀) * x := by
      calc
        _ ≤ ∑ _q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
              ((∑ k ∈ Finset.Icc K₁ K₂, ‖η k‖) * (4 * L)) := Finset.sum_le_sum hEachQ
        _ = (((dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs)).card : ℝ) *
              ((∑ k ∈ Finset.Icc K₁ K₂, ‖η k‖) * (4 * L)) := by simp
        _ ≤ (2 * Q) * ((2 * K * (Real.log (2 * x) + 1) ^ (2 ^ k₀)) * (4 * L)) :=
          mul_le_mul hQcard (mul_le_mul_of_nonneg_right hSumη (by linarith)) (by positivity) (by linarith)
        _ = 16 * (K * L) * Q * (Real.log (2 * x) + 1) ^ (2 ^ k₀) := by ring
        _ ≤ 16 * (c_x * x) * X₀ * (Real.log (2 * X₀) + 1) ^ (2 ^ k₀) := by
          have hnn : 0 ≤ Real.log (2 * x) + 1 := by
            have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * x by linarith); linarith
          exact mul_le_mul
            (mul_le_mul (mul_le_mul_of_nonneg_left hKL (by norm_num)) (hQleX.trans hxLt.le) (by linarith) (by positivity))
            (pow_le_pow_left₀ hnn hLogLe1 _) (by positivity) (by positivity)
        _ = 16 * c_x * X₀ * (Real.log (2 * X₀) + 1) ^ (2 ^ k₀) * x := by ring
    refine hTriv.trans ?_
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogPos A)]
    have hCsmLe : 16 * c_x * X₀ * (Real.log (2 * X₀) + 1) ^ (2 ^ k₀) * (Real.log X₀) ^ A ≤ max C_big C_small := by
      have : C_small ≤ max C_big C_small := le_max_right _ _
      dsimp [C_small] at this; linarith
    calc
      16 * c_x * X₀ * (Real.log (2 * X₀) + 1) ^ (2 ^ k₀) * x * (Real.log x) ^ A
          ≤ 16 * c_x * X₀ * (Real.log (2 * X₀) + 1) ^ (2 ^ k₀) * x * (Real.log X₀) ^ A :=
        mul_le_mul_of_nonneg_left hLogLe2 (by
          have : 0 ≤ Real.log (2 * X₀) + 1 := by
            have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * X₀ by dsimp [X₀]; linarith [le_max_left (16 : ℝ) x₁]); linarith
          have hX0pos : 0 ≤ X₀ := by dsimp [X₀]; linarith [le_max_left (16 : ℝ) x₁]
          positivity)
      _ = (16 * c_x * X₀ * (Real.log (2 * X₀) + 1) ^ (2 ^ k₀) * (Real.log X₀) ^ A) * x := by ring
      _ ≤ max C_big C_small * x := mul_le_mul_of_nonneg_right hCsmLe hxPos.le









lemma sum_q1q2_le_of_single_q_cutoff (a : ℤ) {Q₁ Q₂ T : ℝ}
    (hQ1 : 1 ≤ Q₁) (hQ2 : 1 ≤ Q₂) (hT : 0 < T) (g : ℕ → ℝ) (hg0 : ∀ q, 0 ≤ g q) :
    (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q : ℕ => Nat.Coprime q a.natAbs), g (q₁ * q₂)) ≤
    T * ((∑ q ∈ (dyadicIoc (Q₁ * Q₂)).filter (fun q : ℕ => Nat.Coprime q a.natAbs), g q) +
         (∑ q ∈ (dyadicIoc (2 * Q₁ * Q₂)).filter (fun q : ℕ => Nat.Coprime q a.natAbs), g q)) +
    (1 / T) * ((∑ q ∈ (dyadicIoc (Q₁ * Q₂)).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
                  ((q.divisors.card : ℝ) ^ 2) * g q) +
               (∑ q ∈ (dyadicIoc (2 * Q₁ * Q₂)).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
                  ((q.divisors.card : ℝ) ^ 2) * g q)) := by
  have hEach : ∀ Q : ℝ,
      (∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs), (q.divisors.card : ℝ) * g q) ≤
      T * (∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs), g q) +
      (1 / T) * (∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
        ((q.divisors.card : ℝ) ^ 2) * g q) := by
    intro Q
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun q _ => ?_
    have hAmGm : (q.divisors.card : ℝ) ≤ T + (1 / T) * ((q.divisors.card : ℝ) ^ 2) := by
      have hsq : 0 ≤ ((q.divisors.card : ℝ) - T) ^ 2 := sq_nonneg _
      have h1 : 2 * T * (q.divisors.card : ℝ) ≤ T ^ 2 + (q.divisors.card : ℝ) ^ 2 := by nlinarith only [hsq]
      have h2 : (q.divisors.card : ℝ) ≤ (T ^ 2 + (q.divisors.card : ℝ) ^ 2) / (2 * T) := by
        rw [le_div_iff₀ (by linarith)]; linarith only [h1]
      have h3 : (T ^ 2 + (q.divisors.card : ℝ) ^ 2) / (2 * T) =
          (1 / 2) * (T + (1 / T) * (q.divisors.card : ℝ) ^ 2) := by field_simp [hT.ne']
      have h4 : 0 ≤ T + (1 / T) * (q.divisors.card : ℝ) ^ 2 := by positivity
      linarith only [h2, h3, h4]
    have hMul := mul_le_mul_of_nonneg_right hAmGm (hg0 q)
    linarith only [hMul, show (T + (1 / T) * ((q.divisors.card : ℝ) ^ 2)) * g q =
      T * g q + (1 / T) * (((q.divisors.card : ℝ) ^ 2) * g q) by ring]
  have hMerge := q1q2_sum_le_two_dyadic_single_q a hQ1 hQ2 g hg0
  have h1 := hEach (Q₁ * Q₂)
  have h2 := hEach (2 * Q₁ * Q₂)
  linarith only [hMerge, h1, h2]


private lemma sum_tau_sq_apC_partA_le (a : ℤ) {c_x x Q : ℝ} {X k₀ : ℕ} {f : ℕ → ℂ}
    (hx16 : 16 ≤ x) (hQ1 : 1 ≤ Q) (hQleX : Q ≤ x) (hXleR : (X : ℝ) ≤ c_x * x)
    (hTauF : ∀ n ∈ Finset.Icc 1 X, ‖f n‖ ≤ ((n.divisors.card : ℝ) ^ k₀)) :
    let M_a : ℝ := max (c_x + (a.natAbs : ℝ) + 1) 1
    let logFactor : ℝ := Real.log (2 * M_a) + 3
    (∑ n ∈ Finset.Icc 1 X,
      if (n : ℤ) = a then ‖f n‖ * (∑ q ∈ dyadicIoc Q, ((q.divisors.card : ℝ) ^ 2))
      else ‖f n‖ * ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ (2 + 1))) ≤
    (2 * ((a.natAbs + 1 : ℝ) ^ k₀) * (3 : ℝ) ^ 4 + 2 * M_a * logFactor ^ (2 ^ (2 * k₀) + 32)) *
      x * (Real.log x) ^ (2 ^ (2 * k₀) + 40) := by
  intro M_a logFactor
  have hxPos : 0 < x := by linarith
  have hlogGe2 : 2 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  have hMa1 : 1 ≤ M_a := le_max_right _ _
  have hLogFacPos : 1 ≤ logFactor := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * M_a by linarith); dsimp [logFactor]; linarith
  have hTauQ2 : (∑ q ∈ dyadicIoc Q, ((q.divisors.card : ℝ) ^ 2)) ≤ 2 * Q * (3 * Real.log x) ^ 4 := by
    have hFl1 : 1 ≤ ⌊2 * Q⌋₊ := Nat.le_floor (by norm_num; linarith)
    have hFlLe : (⌊2 * Q⌋₊ : ℝ) ≤ 2 * Q := Nat.floor_le (by linarith)
    have hSub : dyadicIoc Q ⊆ Finset.Icc 1 ⌊2 * Q⌋₊ := fun q hq => by
      obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hq; exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
    have hLog : Real.log (⌊2 * Q⌋₊ : ℝ) + 1 ≤ 3 * Real.log x := by
      have h1 : (⌊2 * Q⌋₊ : ℝ) ≤ x ^ 2 := hFlLe.trans (by nlinarith only [hQleX, hx16])
      have h2 : Real.log (⌊2 * Q⌋₊ : ℝ) ≤ 2 * Real.log x := by
        have h := Real.log_le_log (by exact_mod_cast hFl1) h1
        rw [Real.log_pow] at h; push_cast at h; linarith only [h]
      linarith only [h2, hlogGe2]
    have hLogNn : 0 ≤ Real.log (⌊2 * Q⌋₊ : ℝ) + 1 := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ (⌊2 * Q⌋₊ : ℝ) by exact_mod_cast hFl1); linarith
    calc
      _ ≤ ∑ q ∈ Finset.Icc 1 ⌊2 * Q⌋₊, ((q.divisors.card : ℝ) ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => by positivity)
      _ ≤ (⌊2 * Q⌋₊ : ℝ) * (Real.log (⌊2 * Q⌋₊ : ℝ) + 1) ^ (2 ^ 2) := sum_divisors_pow_le_log 2 hFl1
      _ ≤ (2 * Q) * (3 * Real.log x) ^ 4 := by
        simpa using mul_le_mul hFlLe (pow_le_pow_left₀ hLogNn hLog 4) (by positivity) (by linarith)
  have hSplit :
      (∑ n ∈ Finset.Icc 1 X,
        if (n : ℤ) = a then ‖f n‖ * (∑ q ∈ dyadicIoc Q, ((q.divisors.card : ℝ) ^ 2))
        else ‖f n‖ * ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 3)) =
      (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) = a),
        ‖f n‖ * (∑ q ∈ dyadicIoc Q, ((q.divisors.card : ℝ) ^ 2))) +
      (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
        ‖f n‖ * ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 3)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 X) (fun n : ℕ => (n : ℤ) = a)]
    congr 1
    · refine Finset.sum_congr rfl fun n hn => by simp only [(Finset.mem_filter.mp hn).2, ↓reduceIte]
    · refine Finset.sum_congr rfl fun n hn => by simp only [(Finset.mem_filter.mp hn).2, ↓reduceIte]
  rw [show 2 + 1 = 3 by norm_num, hSplit]
  have hEqA :
      (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) = a),
        ‖f n‖ * (∑ q ∈ dyadicIoc Q, ((q.divisors.card : ℝ) ^ 2))) ≤
      2 * ((a.natAbs + 1 : ℝ) ^ k₀) * (3 : ℝ) ^ 4 * x * (Real.log x) ^ (2 ^ (2 * k₀) + 40) := by
    have hCard1 : ((Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) = a)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun n₁ h1 n₂ h2 => ?_
      have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2; omega
    have hEach : ∀ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) = a),
        ‖f n‖ * (∑ q ∈ dyadicIoc Q, ((q.divisors.card : ℝ) ^ 2)) ≤
        2 * ((a.natAbs + 1 : ℝ) ^ k₀) * (3 : ℝ) ^ 4 * x * (Real.log x) ^ (2 ^ (2 * k₀) + 40) := by
      intro n hn
      obtain ⟨hnI, hna⟩ := Finset.mem_filter.mp hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnI).1
      have hTauLe : (n.divisors.card : ℝ) ≤ (a.natAbs + 1 : ℝ) := by
        have h1 : n.divisors ⊆ Finset.Icc 1 n := fun d hd =>
          Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h0 => by
            have := (Nat.mem_divisors.mp hd).1; rw [h0, zero_dvd_iff] at this; omega,
            Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hd).1⟩
        have h2 : n.divisors.card ≤ n := (Finset.card_le_card h1).trans_eq (by simp [Nat.card_Icc])
        have h3 : n = a.natAbs := by omega
        exact_mod_cast (show n.divisors.card ≤ a.natAbs + 1 by omega)
      have hfLe : ‖f n‖ ≤ (a.natAbs + 1 : ℝ) ^ k₀ :=
        (hTauF n hnI).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hTauLe k₀)
      have hLogPow4 : (Real.log x) ^ 4 ≤ (Real.log x) ^ (2 ^ (2 * k₀) + 40) :=
        pow_le_pow_right₀ (by linarith) (by have : 1 ≤ 2 ^ (2 * k₀) := Nat.one_le_two_pow; omega)
      calc
        _ ≤ ((a.natAbs + 1 : ℝ) ^ k₀) * (2 * Q * (3 * Real.log x) ^ 4) :=
          mul_le_mul hfLe hTauQ2 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        _ = 2 * ((a.natAbs + 1 : ℝ) ^ k₀) * (3 : ℝ) ^ 4 * Q * (Real.log x) ^ 4 := by ring
        _ ≤ 2 * ((a.natAbs + 1 : ℝ) ^ k₀) * (3 : ℝ) ^ 4 * x * (Real.log x) ^ (2 ^ (2 * k₀) + 40) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hQleX (by positivity)) hLogPow4 (by positivity) (by positivity)
    calc
      _ ≤ ∑ _n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) = a),
            (2 * ((a.natAbs + 1 : ℝ) ^ k₀) * (3 : ℝ) ^ 4 * x * (Real.log x) ^ (2 ^ (2 * k₀) + 40)) :=
        Finset.sum_le_sum hEach
      _ = (((Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) = a)).card : ℝ) *
            (2 * ((a.natAbs + 1 : ℝ) ^ k₀) * (3 : ℝ) ^ 4 * x * (Real.log x) ^ (2 ^ (2 * k₀) + 40)) := by simp
      _ ≤ 1 * (2 * ((a.natAbs + 1 : ℝ) ^ k₀) * (3 : ℝ) ^ 4 * x * (Real.log x) ^ (2 ^ (2 * k₀) + 40)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hCard1) (by positivity)
      _ = _ := one_mul _
  have hNeA :
      (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
        ‖f n‖ * ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 3)) ≤
      2 * M_a * logFactor ^ (2 ^ (2 * k₀) + 32) * x * (Real.log x) ^ (2 ^ (2 * k₀) + 40) := by
    let S := (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a)
    let Y : ℕ := X + a.natAbs + 1
    have hY1 : 1 ≤ Y := by dsimp [Y]; omega
    have hYle : (Y : ℝ) ≤ M_a * x := by
      dsimp [Y, M_a]; push_cast
      have h1 : c_x + (a.natAbs : ℝ) + 1 ≤ max (c_x + (a.natAbs : ℝ) + 1) 1 := le_max_left _ _
      have h2 : c_x * x + (a.natAbs : ℝ) + 1 ≤ (c_x + (a.natAbs : ℝ) + 1) * x := by
        have : (a.natAbs : ℝ) + 1 ≤ ((a.natAbs : ℝ) + 1) * x := by
          have hnn : (0 : ℝ) ≤ (a.natAbs : ℝ) + 1 := by positivity
          nlinarith only [hnn, hx16]
        linarith
      nlinarith only [hXleR, h1, h2, hxPos]
    have hLogY : Real.log (Y : ℝ) + 1 ≤ logFactor * Real.log x := by
      have h1 : (Y : ℝ) ≤ (2 * M_a) * x := by nlinarith only [hYle, hMa1, hxPos]
      have h2 : Real.log (Y : ℝ) ≤ Real.log (2 * M_a) + Real.log x := by
        rw [← Real.log_mul (by positivity) hxPos.ne']
        exact Real.log_le_log (by exact_mod_cast (show 0 < Y by omega)) h1
      have h3 : (0 : ℝ) ≤ Real.log (2 * M_a) := Real.log_nonneg (by linarith)
      dsimp [logFactor]; nlinarith only [h2, h3, hlogGe2]
    have hLogYnn : 0 ≤ Real.log (Y : ℝ) + 1 := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ (Y : ℝ) by exact_mod_cast hY1); linarith
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq S (fun n => ‖f n‖)
      (fun n => (((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 3)
    have hSum1 : (∑ n ∈ S, ‖f n‖ ^ 2) ≤ M_a * x * (logFactor * Real.log x) ^ (2 ^ (2 * k₀)) := by
      have hSubY : S ⊆ Finset.Icc 1 Y := fun n hn => by
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
        exact Finset.mem_Icc.mpr ⟨h1, by dsimp [Y]; omega⟩
      calc
        (∑ n ∈ S, ‖f n‖ ^ 2)
            ≤ ∑ n ∈ S, ((n.divisors.card : ℝ) ^ (2 * k₀)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have h1 := pow_le_pow_left₀ (norm_nonneg _) (hTauF n (Finset.mem_filter.mp hn).1) 2
          rwa [← pow_mul, mul_comm k₀ 2] at h1
        _ ≤ ∑ n ∈ Finset.Icc 1 Y, ((n.divisors.card : ℝ) ^ (2 * k₀)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hSubY (fun _ _ _ => by positivity)
        _ ≤ (Y : ℝ) * (Real.log (Y : ℝ) + 1) ^ (2 ^ (2 * k₀)) := sum_divisors_pow_le_log (2 * k₀) hY1
        _ ≤ (M_a * x) * (logFactor * Real.log x) ^ (2 ^ (2 * k₀)) :=
          mul_le_mul hYle (pow_le_pow_left₀ hLogYnn hLogY _) (by positivity) (by positivity)
    have hSum2 : (∑ n ∈ S, ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 3) ^ 2) ≤
        2 * M_a * x * (logFactor * Real.log x) ^ 64 := by
      have hEq6 : (∑ n ∈ S, ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 3) ^ 2) =
          ∑ n ∈ S, ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 6) :=
        Finset.sum_congr rfl fun _ _ => by rw [← pow_mul]
      rw [hEq6]
      let Spos := S.filter (fun n : ℕ => a < (n : ℤ))
      let Sneg := S.filter (fun n : ℕ => ¬ a < (n : ℤ))
      have hSplitS := (Finset.sum_filter_add_sum_filter_not S (fun n : ℕ => a < (n : ℤ))
        (fun n => (((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 6)).symm
      have hSide : ∀ T : Finset ℕ, T ⊆ S →
          Set.InjOn (fun n : ℕ => ((n : ℤ) - a).natAbs) (T : Set ℕ) →
          (∑ n ∈ T, (((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 6) ≤
          ∑ m ∈ Finset.Icc 1 Y, ((m.divisors.card : ℝ) ^ 6) := by
        intro T hTsub hInj
        have hImg : T.image (fun n : ℕ => ((n : ℤ) - a).natAbs) ⊆ Finset.Icc 1 Y := by
          intro m hm
          obtain ⟨n, hnT, rfl⟩ := Finset.mem_image.mp hm
          obtain ⟨hnI, hne⟩ := Finset.mem_filter.mp (hTsub hnT)
          have hnX := (Finset.mem_Icc.mp hnI).2
          exact Finset.mem_Icc.mpr ⟨by omega, by dsimp [Y]; omega⟩
        rw [← Finset.sum_image (f := fun m : ℕ => ((m.divisors.card : ℝ) ^ 6))
          (fun u hu v hv h => hInj hu hv h)]
        exact Finset.sum_le_sum_of_subset_of_nonneg hImg (fun _ _ _ => by positivity)
      have hP := hSide Spos (Finset.filter_subset _ _) (fun n₁ h1 n₂ h2 heq => by
        dsimp only at heq
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega)
      have hN := hSide Sneg (Finset.filter_subset _ _) (fun n₁ h1 n₂ h2 heq => by
        dsimp only at heq
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2
        have := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
        have := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2; omega)
      have h2to1 : (∑ n ∈ S, (((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 6) ≤
          2 * ∑ m ∈ Finset.Icc 1 Y, ((m.divisors.card : ℝ) ^ 6) := by linarith only [hSplitS, hP, hN]
      calc
        _ ≤ 2 * ((Y : ℝ) * (Real.log (Y : ℝ) + 1) ^ (2 ^ 6)) :=
          h2to1.trans (mul_le_mul_of_nonneg_left (sum_divisors_pow_le_log 6 hY1) (by norm_num))
        _ = 2 * ((Y : ℝ) * (Real.log (Y : ℝ) + 1) ^ 64) := by rw [show (2 ^ 6 : ℕ) = 64 by norm_num]
        _ ≤ 2 * ((M_a * x) * (logFactor * Real.log x) ^ 64) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hYle (pow_le_pow_left₀ hLogYnn hLogY 64) (pow_nonneg hLogYnn 64) (by positivity)) (by norm_num)
        _ = 2 * M_a * x * (logFactor * Real.log x) ^ 64 := by ring
    have hSq := hCS.trans (mul_le_mul hSum1 hSum2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    have hRt := Real.le_sqrt_of_sq_le hSq
    have hProdLe :
        (M_a * x * (logFactor * Real.log x) ^ (2 ^ (2 * k₀))) *
          (2 * M_a * x * (logFactor * Real.log x) ^ 64) ≤
        (2 * M_a * logFactor ^ (2 ^ (2 * k₀) + 32) * x * (Real.log x) ^ (2 ^ (2 * k₀) + 40)) ^ 2 := by
      have hLogGe1 : (1 : ℝ) ≤ logFactor * Real.log x := by nlinarith only [hLogFacPos, hlogGe2]
      have h2pow : 1 ≤ 2 ^ (2 * k₀) := Nat.one_le_two_pow
      have hPow1 : (logFactor * Real.log x) ^ (2 ^ (2 * k₀) + 64) ≤
          (logFactor * Real.log x) ^ (2 * (2 ^ (2 * k₀) + 32)) :=
        pow_le_pow_right₀ hLogGe1 (by omega)
      have hPow2 : (Real.log x) ^ (2 * (2 ^ (2 * k₀) + 32)) ≤ (Real.log x) ^ (2 * (2 ^ (2 * k₀) + 40)) :=
        pow_le_pow_right₀ (by linarith) (by omega)
      have hEqL : (M_a * x * (logFactor * Real.log x) ^ (2 ^ (2 * k₀))) *
            (2 * M_a * x * (logFactor * Real.log x) ^ 64) =
          2 * (M_a * x) ^ 2 * (logFactor * Real.log x) ^ (2 ^ (2 * k₀) + 64) := by rw [pow_add]; ring
      have hEqR : (2 * M_a * logFactor ^ (2 ^ (2 * k₀) + 32) * x * (Real.log x) ^ (2 ^ (2 * k₀) + 40)) ^ 2 =
          4 * (M_a * x) ^ 2 * (logFactor ^ (2 * (2 ^ (2 * k₀) + 32)) * (Real.log x) ^ (2 * (2 ^ (2 * k₀) + 40))) := by
        rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm (2 ^ (2 * k₀) + 32) 2,
          mul_comm (2 ^ (2 * k₀) + 40) 2]; ring
      rw [hEqL, hEqR]
      have h24 : 2 * (M_a * x) ^ 2 ≤ 4 * (M_a * x) ^ 2 := by
        have : 0 ≤ (M_a * x) ^ 2 := sq_nonneg _; linarith
      have hLR : (logFactor * Real.log x) ^ (2 ^ (2 * k₀) + 64) ≤
          logFactor ^ (2 * (2 ^ (2 * k₀) + 32)) * (Real.log x) ^ (2 * (2 ^ (2 * k₀) + 40)) := by
        calc _ ≤ (logFactor * Real.log x) ^ (2 * (2 ^ (2 * k₀) + 32)) := hPow1
          _ = logFactor ^ (2 * (2 ^ (2 * k₀) + 32)) * (Real.log x) ^ (2 * (2 ^ (2 * k₀) + 32)) := mul_pow _ _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left hPow2 (by positivity)
      exact mul_le_mul h24 hLR (by positivity) (by positivity)
    exact hRt.trans ((Real.sqrt_le_sqrt hProdLe).trans_eq (Real.sqrt_sq (by positivity)))
  linarith only [hEqA, hNeA, show
    2 * ((a.natAbs + 1 : ℝ) ^ k₀) * (3 : ℝ) ^ 4 * x * (Real.log x) ^ (2 ^ (2 * k₀) + 40) +
    2 * M_a * logFactor ^ (2 ^ (2 * k₀) + 32) * x * (Real.log x) ^ (2 ^ (2 * k₀) + 40) =
    (2 * ((a.natAbs + 1 : ℝ) ^ k₀) * (3 : ℝ) ^ 4 + 2 * M_a * logFactor ^ (2 ^ (2 * k₀) + 32)) *
      x * (Real.log x) ^ (2 ^ (2 * k₀) + 40) by ring]



lemma sum_tau_sq_apC_le_div_log (a : ℤ) {B₀ c_x : ℝ} (_hB0 : 0 ≤ B₀) (hcx : 0 < c_x) :
    let k₀ : ℕ := ⌈B₀⌉₊
    ∃ C_div : ℝ, 0 < C_div ∧
      ∀ (x Q : ℝ) (X : ℕ) (f : ℕ → ℂ),
        16 ≤ x → 1 ≤ Q → Q ≤ x ^ ((3 : ℝ) / 4) → X ≤ ⌊c_x * x⌋₊ →
        DivisorBounded B₀ f →
        (∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
          ((q.divisors.card : ℝ) ^ 2) * ‖∑ n ∈ Finset.Icc 1 X, f n * apWeightC a q n‖) ≤
        C_div * x * (Real.log x) ^ (2 ^ (2 * k₀) + 40) := by
  intro k₀
  obtain ⟨C_phi, hCphiPos, hPhi⟩ := sum_dyadicIoc_tau_pow_div_totient_le 2
  let M_a : ℝ := max (c_x + (a.natAbs : ℝ) + 1) 1
  let logFactor : ℝ := Real.log (2 * M_a) + 3
  have hMa1 : 1 ≤ M_a := le_max_right _ _
  have hLogFacPos : 1 ≤ logFactor := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * M_a by linarith); dsimp [logFactor]; linarith
  let C_div : ℝ :=
    2 * ((a.natAbs + 1 : ℝ) ^ k₀) * (3 : ℝ) ^ 4 +
    2 * M_a * logFactor ^ (2 ^ (2 * k₀) + 32) +
    C_phi * 2 ^ 5 * c_x * logFactor ^ (2 ^ k₀) + 1
  refine ⟨C_div, by dsimp [C_div]; positivity, ?_⟩
  intro x Q X f hx16 hQ1 hQ34 hXle hDivF
  have hxPos : 0 < x := by linarith
  have hlogGe2 : 2 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  have hQleX : Q ≤ x := hQ34.trans (by simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) (show (3 : ℝ) / 4 ≤ 1 by norm_num))
  have hXleR : (X : ℝ) ≤ c_x * x := (Nat.cast_le.mpr hXle).trans (Nat.floor_le (by positivity))
  have hMaster := sum_tau_pow_apC_le 2 a X Q f
  have hTauF : ∀ n ∈ Finset.Icc 1 X, ‖f n‖ ≤ ((n.divisors.card : ℝ) ^ k₀) := fun n hn => by
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hd1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
      exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩⟩)
    calc ‖f n‖ ≤ (n.divisors.card : ℝ) ^ B₀ := hDivF n hn1
      _ ≤ (n.divisors.card : ℝ) ^ (k₀ : ℝ) := Real.rpow_le_rpow_of_exponent_le hd1 (Nat.le_ceil B₀)
      _ = (n.divisors.card : ℝ) ^ k₀ := Real.rpow_natCast _ k₀
  have hPartA := sum_tau_sq_apC_partA_le a hx16 hQ1 hQleX hXleR hTauF
  dsimp only at hPartA

  have hPartB :
      (∑ q ∈ dyadicIoc Q, ((q.divisors.card : ℝ) ^ 2) / (Nat.totient q : ℝ)) *
        (∑ n ∈ Finset.Icc 1 X, ‖f n‖) ≤
      (C_phi * 2 ^ 5 * c_x * logFactor ^ (2 ^ k₀)) * x * (Real.log x) ^ (2 ^ (2 * k₀) + 40) := by
    have h1 := hPhi Q hQ1
    have hLogMax : Real.log (max Q 3) ≤ 2 * Real.log x := by
      have hle : max Q 3 ≤ x := max_le hQleX (by linarith)
      have := Real.log_le_log (by positivity) hle
      linarith
    have hPhiBd : (∑ q ∈ dyadicIoc Q, ((q.divisors.card : ℝ) ^ 2) / (Nat.totient q : ℝ)) ≤
        C_phi * 2 ^ 5 * (Real.log x) ^ 5 := by
      have hPow := pow_le_pow_left₀ (Real.log_nonneg (by linarith [le_max_right Q (3 : ℝ)])) hLogMax 5
      rw [mul_pow] at hPow
      exact h1.trans (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left hPow hCphiPos.le)
    have hSumF : (∑ n ∈ Finset.Icc 1 X, ‖f n‖) ≤ c_x * x * (logFactor * Real.log x) ^ (2 ^ k₀) := by
      by_cases hX0 : X = 0
      · rw [hX0]; simp; positivity
      · have hX1 : 1 ≤ X := Nat.pos_of_ne_zero hX0
        have hLogX : Real.log (X : ℝ) + 1 ≤ logFactor * Real.log x := by
          have h1' : (X : ℝ) ≤ (2 * M_a) * x := by
            have hcxLe : c_x ≤ M_a := by dsimp [M_a]; linarith [le_max_left (c_x + (a.natAbs : ℝ) + 1) 1, Nat.cast_nonneg (α := ℝ) a.natAbs]
            nlinarith only [hXleR, hcxLe, hMa1, hxPos]
          have h2' : Real.log (X : ℝ) ≤ Real.log (2 * M_a) + Real.log x := by
            rw [← Real.log_mul (by positivity) hxPos.ne']
            exact Real.log_le_log (by exact_mod_cast hX1) h1'
          have h3' : (0 : ℝ) ≤ Real.log (2 * M_a) := Real.log_nonneg (by linarith)
          dsimp [logFactor]; nlinarith only [h2', h3', hlogGe2]
        have hLogXnn : 0 ≤ Real.log (X : ℝ) + 1 := by
          have := Real.log_nonneg (show (1 : ℝ) ≤ (X : ℝ) by exact_mod_cast hX1); linarith
        calc
          (∑ n ∈ Finset.Icc 1 X, ‖f n‖)
              ≤ ∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ k₀) := Finset.sum_le_sum hTauF
          _ ≤ (X : ℝ) * (Real.log (X : ℝ) + 1) ^ (2 ^ k₀) := sum_divisors_pow_le_log k₀ hX1
          _ ≤ (c_x * x) * (logFactor * Real.log x) ^ (2 ^ k₀) :=
            mul_le_mul hXleR (pow_le_pow_left₀ hLogXnn hLogX _) (by positivity) (by positivity)
    have hExpLe : (Real.log x) ^ (5 + 2 ^ k₀) ≤ (Real.log x) ^ (2 ^ (2 * k₀) + 40) := by
      refine pow_le_pow_right₀ (by linarith) ?_
      have : 2 ^ k₀ ≤ 2 ^ (2 * k₀) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    calc
      _ ≤ (C_phi * 2 ^ 5 * (Real.log x) ^ 5) * (c_x * x * (logFactor * Real.log x) ^ (2 ^ k₀)) :=
        mul_le_mul hPhiBd hSumF (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
      _ = (C_phi * 2 ^ 5 * c_x * logFactor ^ (2 ^ k₀)) * x * (Real.log x) ^ (5 + 2 ^ k₀) := by
        rw [mul_pow, pow_add]; ring
      _ ≤ (C_phi * 2 ^ 5 * c_x * logFactor ^ (2 ^ k₀)) * x * (Real.log x) ^ (2 ^ (2 * k₀) + 40) :=
        mul_le_mul_of_nonneg_left hExpLe (by positivity)
  have hComb :
      (2 * ((a.natAbs + 1 : ℝ) ^ k₀) * (3 : ℝ) ^ 4 + 2 * M_a * logFactor ^ (2 ^ (2 * k₀) + 32)) *
        x * (Real.log x) ^ (2 ^ (2 * k₀) + 40) +
      (C_phi * 2 ^ 5 * c_x * logFactor ^ (2 ^ k₀)) * x * (Real.log x) ^ (2 ^ (2 * k₀) + 40) ≤
      C_div * x * (Real.log x) ^ (2 ^ (2 * k₀) + 40) := by
    have hnn : 0 ≤ x * (Real.log x) ^ (2 ^ (2 * k₀) + 40) := by positivity
    have hEq :
        (2 * ((a.natAbs + 1 : ℝ) ^ k₀) * (3 : ℝ) ^ 4 + 2 * M_a * logFactor ^ (2 ^ (2 * k₀) + 32)) *
          x * (Real.log x) ^ (2 ^ (2 * k₀) + 40) +
        (C_phi * 2 ^ 5 * c_x * logFactor ^ (2 ^ k₀)) * x * (Real.log x) ^ (2 ^ (2 * k₀) + 40) =
        (2 * ((a.natAbs + 1 : ℝ) ^ k₀) * (3 : ℝ) ^ 4 + 2 * M_a * logFactor ^ (2 ^ (2 * k₀) + 32) +
          C_phi * 2 ^ 5 * c_x * logFactor ^ (2 ^ k₀)) * (x * (Real.log x) ^ (2 ^ (2 * k₀) + 40)) := by ring
    rw [hEq, mul_assoc C_div]
    refine mul_le_mul_of_nonneg_right ?_ hnn
    dsimp [C_div]; linarith
  linarith only [hMaster, hPartA, hPartB, hComb]




lemma sum_q1q2_le_of_single_q_log_saving
    {a : ℤ} {B₀ A C_single C_div x Q₁ Q₂ : ℝ} {X : ℕ} {f : ℕ → ℂ}
    (hx16 : 16 ≤ x) (hQ1 : 1 ≤ Q₁) (hQ2 : 1 ≤ Q₂)
    (hSingle1 : (∑ q ∈ (dyadicIoc (Q₁ * Q₂)).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
        ‖∑ n ∈ Finset.Icc 1 X, f n * apWeightC a q n‖) ≤
      C_single * x / (Real.log x) ^ (2 * A + (2 ^ (2 * ⌈B₀⌉₊) + 40 : ℕ)))
    (hSingle2 : (∑ q ∈ (dyadicIoc (2 * Q₁ * Q₂)).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
        ‖∑ n ∈ Finset.Icc 1 X, f n * apWeightC a q n‖) ≤
      C_single * x / (Real.log x) ^ (2 * A + (2 ^ (2 * ⌈B₀⌉₊) + 40 : ℕ)))
    (hDiv1 : (∑ q ∈ (dyadicIoc (Q₁ * Q₂)).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
        ((q.divisors.card : ℝ) ^ 2) * ‖∑ n ∈ Finset.Icc 1 X, f n * apWeightC a q n‖) ≤
      C_div * x * (Real.log x) ^ (2 ^ (2 * ⌈B₀⌉₊) + 40))
    (hDiv2 : (∑ q ∈ (dyadicIoc (2 * Q₁ * Q₂)).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
        ((q.divisors.card : ℝ) ^ 2) * ‖∑ n ∈ Finset.Icc 1 X, f n * apWeightC a q n‖) ≤
      C_div * x * (Real.log x) ^ (2 ^ (2 * ⌈B₀⌉₊) + 40)) :
    (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
        ‖∑ n ∈ Finset.Icc 1 X, f n * apWeightC a (q₁ * q₂) n‖) ≤
    2 * (C_single + C_div) * x / (Real.log x) ^ A := by
  let D : ℕ := 2 ^ (2 * ⌈B₀⌉₊) + 40
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
  let T : ℝ := (Real.log x) ^ (A + (D : ℝ))
  have hTpos : 0 < T := Real.rpow_pos_of_pos hlogPos _
  have hCut := sum_q1q2_le_of_single_q_cutoff a hQ1 hQ2 hTpos
    (fun q => ‖∑ n ∈ Finset.Icc 1 X, f n * apWeightC a q n‖) (fun _ => norm_nonneg _)
  have hTerm1 : T * ((∑ q ∈ (dyadicIoc (Q₁ * Q₂)).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
        ‖∑ n ∈ Finset.Icc 1 X, f n * apWeightC a q n‖) +
      (∑ q ∈ (dyadicIoc (2 * Q₁ * Q₂)).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
        ‖∑ n ∈ Finset.Icc 1 X, f n * apWeightC a q n‖)) ≤
      2 * C_single * x / (Real.log x) ^ A := by
    calc
      _ ≤ T * (C_single * x / (Real.log x) ^ (2 * A + (D : ℝ)) +
               C_single * x / (Real.log x) ^ (2 * A + (D : ℝ))) :=
        mul_le_mul_of_nonneg_left (add_le_add hSingle1 hSingle2) hTpos.le
      _ = 2 * C_single * x / (Real.log x) ^ A := by
        dsimp [T]
        rw [show 2 * A + (D : ℝ) = (A + (D : ℝ)) + A by ring, Real.rpow_add hlogPos (A + (D : ℝ)) A]
        field_simp [(Real.rpow_pos_of_pos hlogPos (A + (D : ℝ))).ne', (Real.rpow_pos_of_pos hlogPos A).ne']
        ring
  have hTerm2 : (1 / T) * ((∑ q ∈ (dyadicIoc (Q₁ * Q₂)).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
        ((q.divisors.card : ℝ) ^ 2) * ‖∑ n ∈ Finset.Icc 1 X, f n * apWeightC a q n‖) +
      (∑ q ∈ (dyadicIoc (2 * Q₁ * Q₂)).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
        ((q.divisors.card : ℝ) ^ 2) * ‖∑ n ∈ Finset.Icc 1 X, f n * apWeightC a q n‖)) ≤
      2 * C_div * x / (Real.log x) ^ A := by
    calc
      _ ≤ (1 / T) * (C_div * x * (Real.log x) ^ D + C_div * x * (Real.log x) ^ D) :=
        mul_le_mul_of_nonneg_left (add_le_add hDiv1 hDiv2) (by positivity)
      _ = 2 * C_div * x / (Real.log x) ^ A := by
        dsimp [T]
        rw [Real.rpow_add hlogPos A (D : ℝ), Real.rpow_natCast]
        field_simp [(Real.rpow_pos_of_pos hlogPos A).ne', (pow_pos hlogPos D).ne']
        ring
  linarith only [hCut, hTerm1, hTerm2, show
    2 * C_single * x / (Real.log x) ^ A + 2 * C_div * x / (Real.log x) ^ A =
    2 * (C_single + C_div) * x / (Real.log x) ^ A by ring]

end

end Conjectures.Goldbach.Maynard11over21
