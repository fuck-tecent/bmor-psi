import Conjectures.Goldbach.Maynard2019LargeBaseRestrictedDigits57over80.Brun

namespace LargeBaseDigits
noncomputable section
open Maynard2019PrimesMissingDecimalDigit Finset Filter
open scoped Classical

section MainTermAndEulerProduct

lemma sum_powersetCard_inv_prod_le (P : Finset ℕ) (r : ℕ) :
    ∑ T ∈ P.powersetCard r, (1 : ℝ) / (∏ p ∈ T, (p : ℝ)) ≤
      (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ r / (Nat.factorial r : ℝ) := by
  have hmain : ∀ (r : ℕ) (P : Finset ℕ),
      (∑ T ∈ P.powersetCard r, (1 : ℝ) / (∏ p ∈ T, (p : ℝ))) * (Nat.factorial r : ℝ) ≤
        (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ r := by
    intro r
    induction r with
    | zero => intro P; simp
    | succ r ih =>
      intro P
      have hstep :
          (∑ T ∈ P.powersetCard (r + 1), (1 : ℝ) / (∏ p ∈ T, (p : ℝ))) * ((r + 1 : ℕ) : ℝ) =
          ∑ p ∈ P, ((1 : ℝ) / (p : ℝ)) *
            ∑ S ∈ (P.erase p).powersetCard r, (1 : ℝ) / (∏ q ∈ S, (q : ℝ)) := by
        have hcard_mul : ∀ T ∈ P.powersetCard (r + 1),
            ((1 : ℝ) / (∏ p ∈ T, (p : ℝ))) * ((r + 1 : ℕ) : ℝ) =
            ∑ p ∈ T, ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (∏ q ∈ T.erase p, (q : ℝ))) := by
          intro T hT
          have hTc : T.card = r + 1 := (Finset.mem_powersetCard.mp hT).2
          calc ((1 : ℝ) / (∏ p ∈ T, (p : ℝ))) * ((r + 1 : ℕ) : ℝ)
              = ∑ _p ∈ T, (1 : ℝ) / (∏ q ∈ T, (q : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul, hTc, mul_comm]
            _ = ∑ p ∈ T, ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (∏ q ∈ T.erase p, (q : ℝ))) := by
                refine Finset.sum_congr rfl fun p hp => ?_
                rw [← Finset.mul_prod_erase T (fun q => (q : ℝ)) hp]; ring
        rw [Finset.sum_mul, Finset.sum_congr rfl hcard_mul]
        have hswap :
            ∑ T ∈ P.powersetCard (r + 1), ∑ p ∈ T, ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (∏ q ∈ T.erase p, (q : ℝ))) =
            ∑ p ∈ P, ∑ T ∈ (P.powersetCard (r + 1)).filter (fun T => p ∈ T),
              ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (∏ q ∈ T.erase p, (q : ℝ))) := by
          trans ∑ T ∈ P.powersetCard (r + 1), ∑ p ∈ P,
              if p ∈ T then ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (∏ q ∈ T.erase p, (q : ℝ))) else 0
          · refine Finset.sum_congr rfl fun T hT => ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext p; simp only [Finset.mem_filter]; exact ⟨fun hp => ⟨(Finset.mem_powersetCard.mp hT).1 hp, hp⟩, fun h => h.2⟩
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => by rw [← Finset.sum_filter]
        rw [hswap]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun T _ => T.erase p) ?_ ?_ ?_ ?_
        · intro T hT
          rcases Finset.mem_filter.mp hT with ⟨hTpc, hpT⟩
          rcases Finset.mem_powersetCard.mp hTpc with ⟨hTP, hTc⟩
          refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase p hTP, ?_⟩
          rw [Finset.card_erase_of_mem hpT, hTc]; omega
        · intro T₁ hT₁ T₂ hT₂ heq
          have hp1 : p ∈ T₁ := (Finset.mem_filter.mp hT₁).2
          have hp2 : p ∈ T₂ := (Finset.mem_filter.mp hT₂).2
          rw [← Finset.insert_erase hp1, ← Finset.insert_erase hp2, heq]
        · intro S hS
          rcases Finset.mem_powersetCard.mp hS with ⟨hSP, hSc⟩
          have hpS : p ∉ S := fun h => (Finset.mem_erase.mp (hSP h)).1 rfl
          refine ⟨insert p S, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.mem_insert_self p S⟩,
            Finset.erase_insert hpS⟩
          · exact Finset.insert_subset hp (hSP.trans (Finset.erase_subset p P))
          · rw [Finset.card_insert_of_notMem hpS, hSc]
        · intro _ _; rfl
      rw [Nat.factorial_succ, Nat.cast_mul, ← mul_assoc, hstep, Finset.sum_mul]
      calc ∑ p ∈ P, ((1 : ℝ) / (p : ℝ)) *
              (∑ S ∈ (P.erase p).powersetCard r, (1 : ℝ) / (∏ q ∈ S, (q : ℝ))) * (Nat.factorial r : ℝ)
          = ∑ p ∈ P, ((1 : ℝ) / (p : ℝ)) *
              ((∑ S ∈ (P.erase p).powersetCard r, (1 : ℝ) / (∏ q ∈ S, (q : ℝ))) * (Nat.factorial r : ℝ)) :=
            Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ ∑ p ∈ P, ((1 : ℝ) / (p : ℝ)) * (∑ q ∈ P.erase p, (1 : ℝ) / (q : ℝ)) ^ r :=
            Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (ih (P.erase p)) (by positivity)
        _ ≤ ∑ p ∈ P, ((1 : ℝ) / (p : ℝ)) * (∑ q ∈ P, (1 : ℝ) / (q : ℝ)) ^ r :=
            Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity)
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset p P) fun _ _ _ => by positivity) r)
              (by positivity)
        _ = (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ (r + 1) := by rw [← Finset.sum_mul, pow_succ']
  exact (le_div_iff₀ (by exact_mod_cast Nat.factorial_pos r)).mpr (hmain r P)

lemma two_pow_div_factorial_le_quarter_pow {m : ℕ} (hm : 8 ≤ m) :
    (2 : ℝ) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) ≤ ((1 : ℝ) / 4) ^ m := by
  rw [div_le_iff₀ (by exact_mod_cast Nat.factorial_pos (2 * m))]
  have hbase : ∀ n : ℕ, 8 ≤ n → (16 : ℝ) ^ n ≤ (Nat.factorial (2 * n) : ℝ) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      have hnat : 16 ^ 8 ≤ Nat.factorial 16 := by decide
      exact_mod_cast hnat
    | succ k hk ih =>
      have hstep : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [hstep, Nat.factorial_succ, Nat.factorial_succ, pow_succ]
      push_cast
      have hge16 : (16 : ℝ) ≤ (((2 * k + 1 : ℕ) : ℝ) + 1) * ((2 * k + 1 : ℕ) : ℝ) := by
        have hk8 : (8 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        push_cast; nlinarith
      calc (16 : ℝ) ^ k * 16 ≤ (Nat.factorial (2 * k) : ℝ) * ((((2 * k + 1 : ℕ) : ℝ) + 1) * ((2 * k + 1 : ℕ) : ℝ)) :=
            mul_le_mul ih hge16 (by norm_num) (Nat.cast_nonneg _)
        _ = (2 * (k : ℝ) + 1 + 1) * ((2 * (k : ℝ) + 1) * (Nat.factorial (2 * k) : ℝ)) := by push_cast; ring
  have h1 := hbase m hm
  have hrew : (2 : ℝ) ^ (2 * m) = ((1 : ℝ) / 4) ^ m * (16 : ℝ) ^ m := by
    rw [← mul_pow, show (1 : ℝ) / 4 * 16 = 4 by norm_num, pow_mul]; norm_num
  rw [hrew]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

lemma brun_block_main_upper {P : Finset ℕ} (hP : ∀ p ∈ P, 2 ≤ p)
    (hS : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ≤ 2) {m : ℕ} (hm : 8 ≤ m) :
    ∑ T ∈ P.powerset.filter (fun T => T.card ≤ 2 * m), (-1 : ℝ) ^ T.card / (∏ p ∈ T, (p : ℝ)) ≤
      (∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ))) * (1 + 200 * ((1 : ℝ) / 4) ^ m) := by

  have hfull : ∑ T ∈ P.powerset, (-1 : ℝ) ^ T.card / (∏ p ∈ T, (p : ℝ)) =
      ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ)) := by
    have h1 : ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ)) = ∏ p ∈ P, (1 + (-((1 : ℝ) / (p : ℝ)))) :=
      Finset.prod_congr rfl fun _ _ => by ring
    rw [h1, Finset.prod_one_add]
    refine Finset.sum_congr rfl fun T _ => ?_
    have hneg : ∏ p ∈ T, (-((1 : ℝ) / (p : ℝ))) = (-1 : ℝ) ^ T.card * ∏ p ∈ T, ((1 : ℝ) / (p : ℝ)) := by
      have : ∀ p ∈ T, -((1 : ℝ) / (p : ℝ)) = (-1 : ℝ) * ((1 : ℝ) / (p : ℝ)) := fun _ _ => by ring
      rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_const]
    rw [hneg, Finset.prod_div_distrib, Finset.prod_const_one]; ring

  have htail :
      |∑ T ∈ P.powerset.filter (fun T => ¬ T.card ≤ 2 * m), (-1 : ℝ) ^ T.card / (∏ p ∈ T, (p : ℝ))| ≤
        2 * ((1 : ℝ) / 4) ^ m := by
    have hmaps : ∀ T ∈ P.powerset.filter (fun T => ¬ T.card ≤ 2 * m),
        T.card ∈ Finset.Icc (2 * m + 1) P.card := fun T hT => by
      rcases Finset.mem_filter.mp hT with ⟨hTP, hgt⟩
      exact Finset.mem_Icc.mpr ⟨by omega, Finset.card_le_card (Finset.mem_powerset.mp hTP)⟩
    calc |∑ T ∈ P.powerset.filter (fun T => ¬ T.card ≤ 2 * m), (-1 : ℝ) ^ T.card / (∏ p ∈ T, (p : ℝ))|
        ≤ ∑ T ∈ P.powerset.filter (fun T => ¬ T.card ≤ 2 * m), |(-1 : ℝ) ^ T.card / (∏ p ∈ T, (p : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ T ∈ P.powerset.filter (fun T => ¬ T.card ≤ 2 * m), (1 : ℝ) / (∏ p ∈ T, (p : ℝ)) := by
          refine Finset.sum_congr rfl fun T _ => ?_
          rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)]
      _ = ∑ r ∈ Finset.Icc (2 * m + 1) P.card,
            ∑ T ∈ P.powersetCard r, (1 : ℝ) / (∏ p ∈ T, (p : ℝ)) := by
          rw [← Finset.sum_fiberwise_of_maps_to hmaps]
          refine Finset.sum_congr rfl fun r hr => Finset.sum_congr ?_ fun _ _ => rfl
          have hr1 := (Finset.mem_Icc.mp hr).1
          ext T; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
          exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, by omega⟩, h3⟩⟩
      _ ≤ ∑ r ∈ Finset.Icc (2 * m + 1) P.card, (2 : ℝ) ^ r / (Nat.factorial r : ℝ) := by
          refine Finset.sum_le_sum fun r _ => (sum_powersetCard_inv_prod_le P r).trans ?_
          exact div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hS r) (Nat.cast_nonneg _)
      _ ≤ 2 * ((1 : ℝ) / 4) ^ m := by
          have hstep : ∀ d : ℕ, (2 : ℝ) ^ (2 * m + 1 + d) / (Nat.factorial (2 * m + 1 + d) : ℝ) ≤
              ((2 : ℝ) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) * ((1 : ℝ) / 2) ^ (d + 1) := by
            intro d
            induction d with
            | zero =>
              rw [add_zero, pow_succ, Nat.factorial_succ, pow_one]
              have hge4 : (4 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ 2 * m + 1 by omega)
              have hfp : (0 : ℝ) < (Nat.factorial (2 * m) : ℝ) := by exact_mod_cast Nat.factorial_pos (2 * m)
              rw [Nat.cast_mul]
              calc (2 : ℝ) ^ (2 * m) * 2 / (((2 * m + 1 : ℕ) : ℝ) * (Nat.factorial (2 * m) : ℝ))
                  ≤ (2 : ℝ) ^ (2 * m) * 2 / (4 * (Nat.factorial (2 * m) : ℝ)) :=
                    div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_right hge4 hfp.le)
                _ = (2 : ℝ) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) * (1 / 2) := by ring
            | succ d ih =>
              rw [show 2 * m + 1 + (d + 1) = (2 * m + 1 + d) + 1 by omega, pow_succ, Nat.factorial_succ, Nat.cast_mul,
                pow_succ ((1 : ℝ) / 2)]
              have hge4 : (4 : ℝ) ≤ (((2 * m + 1 + d) + 1 : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ 2 * m + 1 + d + 1 by omega)
              have hfp : (0 : ℝ) < (Nat.factorial (2 * m + 1 + d) : ℝ) := by exact_mod_cast Nat.factorial_pos _
              calc (2 : ℝ) ^ (2 * m + 1 + d) * 2 / ((((2 * m + 1 + d) + 1 : ℕ) : ℝ) * (Nat.factorial (2 * m + 1 + d) : ℝ))
                  ≤ (2 : ℝ) ^ (2 * m + 1 + d) * 2 / (4 * (Nat.factorial (2 * m + 1 + d) : ℝ)) :=
                    div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_right hge4 hfp.le)
                _ = ((2 : ℝ) ^ (2 * m + 1 + d) / (Nat.factorial (2 * m + 1 + d) : ℝ)) * (1 / 2) := by ring
                _ ≤ (((2 : ℝ) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) * ((1 : ℝ) / 2) ^ (d + 1)) * (1 / 2) :=
                    mul_le_mul_of_nonneg_right ih (by norm_num)
                _ = (2 : ℝ) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) * (((1 : ℝ) / 2) ^ (d + 1) * (1 / 2)) := by ring
          by_cases hlt : P.card < 2 * m + 1
          · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
          · push Not at hlt
            set K := P.card - (2 * m + 1) + 1
            have hbij : ∑ r ∈ Finset.Icc (2 * m + 1) P.card, (2 : ℝ) ^ r / (Nat.factorial r : ℝ) =
                ∑ d ∈ Finset.range K, (2 : ℝ) ^ (2 * m + 1 + d) / (Nat.factorial (2 * m + 1 + d) : ℝ) := by
              refine Finset.sum_bij (fun r _ => r - (2 * m + 1)) ?_ ?_ ?_ ?_
              · intro r hr; rcases Finset.mem_Icc.mp hr with ⟨h1, h2⟩; exact Finset.mem_range.mpr (by omega)
              · intro r₁ hr₁ r₂ hr₂ heq
                have h1 := (Finset.mem_Icc.mp hr₁).1; have h2 := (Finset.mem_Icc.mp hr₂).1; omega
              · intro d hd
                have hd' := Finset.mem_range.mp hd
                exact ⟨2 * m + 1 + d, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro r hr
                have h1 := (Finset.mem_Icc.mp hr).1
                have heq : 2 * m + 1 + (r - (2 * m + 1)) = r := by omega
                rw [heq]
            rw [hbij]
            have hgeom : ∑ d ∈ Finset.range K, ((1 : ℝ) / 2) ^ (d + 1) ≤ 1 := by
              have h1 : ∑ d ∈ Finset.range K, ((1 : ℝ) / 2) ^ (d + 1) =
                  ((1 : ℝ) / 2) * ∑ d ∈ Finset.range K, ((1 : ℝ) / 2) ^ d := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by rw [pow_succ']
              rw [h1, geom_sum_eq (by norm_num : ((1 : ℝ) / 2) ≠ 1)]
              have hnn : 0 ≤ ((1 : ℝ) / 2) ^ K := by positivity
              have heq : (1 : ℝ) / 2 * (((1 / 2) ^ K - 1) / (1 / 2 - 1)) = 1 - (1 / 2) ^ K := by ring
              linarith
            calc ∑ d ∈ Finset.range K, (2 : ℝ) ^ (2 * m + 1 + d) / (Nat.factorial (2 * m + 1 + d) : ℝ)
                ≤ ∑ d ∈ Finset.range K, ((2 : ℝ) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) * ((1 : ℝ) / 2) ^ (d + 1) :=
                  Finset.sum_le_sum fun d _ => hstep d
              _ = ((2 : ℝ) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) * ∑ d ∈ Finset.range K, ((1 : ℝ) / 2) ^ (d + 1) :=
                  (Finset.mul_sum _ _ _).symm
              _ ≤ ((1 : ℝ) / 4) ^ m * 1 := mul_le_mul (two_pow_div_factorial_le_quarter_pow hm) hgeom
                  (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
              _ ≤ 2 * ((1 : ℝ) / 4) ^ m := by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) m]

  have hprod_lb : (1 : ℝ) / 100 ≤ ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ)) := by
    have hpt : ∀ p ∈ P, Real.exp (-(2 * ((1 : ℝ) / (p : ℝ)))) ≤ 1 - (1 : ℝ) / (p : ℝ) := by
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hP p hp
      have hx0 : 0 ≤ (1 : ℝ) / (p : ℝ) := by positivity
      have hx_half : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      have h3 : (1 : ℝ) ≤ (1 - (1 : ℝ) / (p : ℝ)) * Real.exp (2 * ((1 : ℝ) / (p : ℝ))) := by
        have hsq : (1 + (1 : ℝ) / (p : ℝ)) ^ 2 ≤ Real.exp (2 * ((1 : ℝ) / (p : ℝ))) := by
          have hsq' : (1 + (1 : ℝ) / (p : ℝ)) ^ 2 ≤ (Real.exp ((1 : ℝ) / (p : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp ((1 : ℝ) / (p : ℝ))]) 2
          rwa [sq (Real.exp _), ← Real.exp_add, show (1 : ℝ) / (p : ℝ) + 1 / (p : ℝ) = 2 * ((1 : ℝ) / (p : ℝ)) by ring] at hsq'
        have hpoly : (1 : ℝ) ≤ (1 - (1 : ℝ) / (p : ℝ)) * (1 + (1 : ℝ) / (p : ℝ)) ^ 2 := by
          have h1 : (1 - (1 : ℝ) / (p : ℝ)) * (1 + (1 : ℝ) / (p : ℝ)) ^ 2 - 1 =
              ((1 : ℝ) / (p : ℝ)) * (1 - (1 : ℝ) / (p : ℝ) - ((1 : ℝ) / (p : ℝ)) ^ 2) := by ring
          have h2 : 0 ≤ 1 - (1 : ℝ) / (p : ℝ) - ((1 : ℝ) / (p : ℝ)) ^ 2 := by nlinarith
          nlinarith [mul_nonneg hx0 h2]
        exact hpoly.trans (mul_le_mul_of_nonneg_left hsq (by linarith))
      rw [Real.exp_neg]
      have hmul := mul_le_mul_of_nonneg_right h3 (inv_nonneg.mpr (Real.exp_pos (2 * ((1 : ℝ) / (p : ℝ)))).le)
      rw [one_mul, mul_assoc, mul_inv_cancel₀ (Real.exp_pos (2 * ((1 : ℝ) / (p : ℝ)))).ne', mul_one] at hmul
      exact hmul
    have hprod_exp : Real.exp (-(4 : ℝ)) ≤ ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ)) := by
      calc Real.exp (-(4 : ℝ)) ≤ Real.exp (-(2 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ))) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (∑ p ∈ P, -(2 * ((1 : ℝ) / (p : ℝ)))) := by
            congr 1; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        _ = ∏ p ∈ P, Real.exp (-(2 * ((1 : ℝ) / (p : ℝ)))) := Real.exp_sum _ _
        _ ≤ ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ)) :=
            finset_prod_le_prod P _ _ (fun _ _ => (Real.exp_pos _).le) hpt
    have he4 : (1 : ℝ) / 100 ≤ Real.exp (-(4 : ℝ)) := by
      rw [Real.exp_neg, one_div, inv_le_inv₀ (by norm_num : (0 : ℝ) < 100) (Real.exp_pos 4)]
      have he1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
      calc Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ 3 ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 4
        _ ≤ 100 := by norm_num
    exact he4.trans hprod_exp
  have hsplit : ∑ T ∈ P.powerset.filter (fun T => T.card ≤ 2 * m), (-1 : ℝ) ^ T.card / (∏ p ∈ T, (p : ℝ)) =
      (∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ))) -
      ∑ T ∈ P.powerset.filter (fun T => ¬ T.card ≤ 2 * m), (-1 : ℝ) ^ T.card / (∏ p ∈ T, (p : ℝ)) := by
    rw [← hfull]; linarith [Finset.sum_filter_add_sum_filter_not P.powerset (fun T => T.card ≤ 2 * m)
      (fun T => (-1 : ℝ) ^ T.card / (∏ p ∈ T, (p : ℝ)))]
  rw [hsplit]
  have htail_hi := (abs_le.mp htail).1
  have h200 : 2 * ((1 : ℝ) / 4) ^ m ≤ (∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ))) * (200 * ((1 : ℝ) / 4) ^ m) := by
    have hnn : 0 ≤ ((1 : ℝ) / 4) ^ m := by positivity
    nlinarith [hprod_lb, hnn]
  linarith

lemma prod_one_sub_inv_le_inv_selbergG {y : ℕ} (hy : 2 ≤ y) :
    ∏ p ∈ brunPrimes y, (1 - (1 : ℝ) / (p : ℝ)) ≤ 1 / selbergG 10 (y - 1) := by
  have hG_pos : 0 < selbergG 10 (y - 1) := selbergG_pos (by omega)
  have hprod_pos : 0 < ∏ p ∈ brunPrimes y, (1 - (1 : ℝ) / (p : ℝ)) := by
    refine Finset.prod_pos fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_brunPrimes.mp hp).1
    have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  rw [le_div_iff₀ hG_pos]
  have hinv_eq : (∏ p ∈ brunPrimes y, (1 - (1 : ℝ) / (p : ℝ)))⁻¹ =
      ∑ T ∈ (brunPrimes y).powerset, (1 : ℝ) / (Nat.totient (∏ p ∈ T, p) : ℝ) := by
    rw [← Finset.prod_inv_distrib]
    have hpt : ∀ p ∈ brunPrimes y, (1 - (1 : ℝ) / (p : ℝ))⁻¹ = 1 + (1 : ℝ) / ((p - 1 : ℕ) : ℝ) := by
      intro p hp
      have hp2 : 2 ≤ p := (mem_brunPrimes.mp hp).1
      have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      field_simp [(by linarith : (p : ℝ) ≠ 0), (by linarith : (p : ℝ) - 1 ≠ 0)]
      ring
    rw [Finset.prod_congr rfl hpt, Finset.prod_one_add]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hTsub : T ⊆ brunPrimes y := Finset.mem_powerset.mp hT
    have htot : (Nat.totient (∏ p ∈ T, p) : ℝ) = ∏ p ∈ T, ((p - 1 : ℕ) : ℝ) := by
      induction T using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have hap : a.Prime := (mem_brunPrimes.mp (hTsub (Finset.mem_insert_self a s))).2.2
        have hs : s ⊆ brunPrimes y := fun x hx => hTsub (Finset.mem_insert_of_mem hx)
        have hcop : Nat.Coprime a (∏ p ∈ s, p) :=
          Nat.coprime_prod_right_iff.mpr fun p hp =>
            (Nat.coprime_primes hap (mem_brunPrimes.mp (hs hp)).2.2).mpr (fun heq => ha (heq ▸ hp))
        rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.totient_mul hcop, Nat.totient_prime hap,
          Nat.cast_mul, ih (Finset.mem_powerset.mpr hs) hs]
    rw [htot, Finset.prod_div_distrib, Finset.prod_const_one]
  have hsel_le : selbergG 10 (y - 1) ≤ (∏ p ∈ brunPrimes y, (1 - (1 : ℝ) / (p : ℝ)))⁻¹ := by
    rw [hinv_eq]; unfold selbergG
    have hsub : selbergSet 10 (y - 1) ⊆ (brunPrimes y).powerset.image (fun T => ∏ p ∈ T, p) := by
      intro r hr
      rcases mem_selbergSet.mp hr with ⟨hr1, hr_le, hsq, hcop⟩
      refine Finset.mem_image.mpr ⟨r.primeFactors, Finset.mem_powerset.mpr ?_, Nat.prod_primeFactors_of_squarefree hsq⟩
      intro p hp
      rcases Nat.mem_primeFactors.mp hp with ⟨hpp, hpr, _⟩
      have hp_lt : p < y := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hpr) (by omega)
      exact mem_brunPrimes.mpr ⟨hpp.two_le, hp_lt, hpp⟩
    calc ∑ r ∈ selbergSet 10 (y - 1), (1 : ℝ) / (Nat.totient r : ℝ)
        ≤ ∑ r ∈ (brunPrimes y).powerset.image (fun T => ∏ p ∈ T, p), (1 : ℝ) / (Nat.totient r : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = ∑ T ∈ (brunPrimes y).powerset, (1 : ℝ) / (Nat.totient (∏ p ∈ T, p) : ℝ) :=
          Finset.sum_image (prod_primes_injOn fun p hp => (mem_brunPrimes.mp hp).2.2)
  have hmul := mul_le_mul_of_nonneg_left hsel_le hprod_pos.le
  rwa [mul_inv_cancel₀ hprod_pos.ne'] at hmul

lemma prod_one_add_quarter_le_two {b : ℕ} (hb : 7 ≤ b) (S : Finset ℕ) :
    ∏ i ∈ S, (1 + 200 * ((1 : ℝ) / 4) ^ (b + i + 1)) ≤ 2 := by
  have hexp : ∏ i ∈ S, (1 + 200 * ((1 : ℝ) / 4) ^ (b + i + 1)) ≤
      Real.exp (∑ i ∈ S, 200 * ((1 : ℝ) / 4) ^ (b + i + 1)) := by
    rw [Real.exp_sum]
    exact finset_prod_le_prod S _ _ (fun _ _ => by positivity)
      (fun i _ => by linarith [Real.add_one_le_exp (200 * ((1 : ℝ) / 4) ^ (b + i + 1))])
  refine hexp.trans ?_
  have hsum_le : ∑ i ∈ S, 200 * ((1 : ℝ) / 4) ^ (b + i + 1) ≤ (1 : ℝ) / 2 := by
    set N := S.sup id + 1
    have hsub : S ⊆ Finset.range N := fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
    calc ∑ i ∈ S, 200 * ((1 : ℝ) / 4) ^ (b + i + 1)
        ≤ ∑ i ∈ Finset.range N, 200 * ((1 : ℝ) / 4) ^ (b + i + 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = 200 * ((1 : ℝ) / 4) ^ (b + 1) * ∑ i ∈ Finset.range N, ((1 : ℝ) / 4) ^ i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [show b + i + 1 = (b + 1) + i by omega, pow_add]; ring
      _ ≤ 200 * ((1 : ℝ) / 4) ^ 8 * (4 / 3) := by
          have hpow : ((1 : ℝ) / 4) ^ (b + 1) ≤ ((1 : ℝ) / 4) ^ 8 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          have hgeom : ∑ i ∈ Finset.range N, ((1 : ℝ) / 4) ^ i ≤ 4 / 3 := by
            rw [geom_sum_eq (by norm_num : ((1 : ℝ) / 4) ≠ 1)]
            have hnn : 0 ≤ ((1 : ℝ) / 4) ^ N := by positivity
            have heq : (((1 : ℝ) / 4) ^ N - 1) / (1 / 4 - 1) = (4 / 3) * (1 - (1 / 4) ^ N) := by ring
            linarith
          exact mul_le_mul (mul_le_mul_of_nonneg_left hpow (by norm_num)) hgeom
            (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ ≤ 1 / 2 := by norm_num
  have hehalf : Real.exp ((1 : ℝ) / 2) ≤ 2 := by
    have hsq : (Real.exp ((1 : ℝ) / 2)) ^ 2 ≤ 2 ^ 2 := by
      rw [sq, ← Real.exp_add, show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num]
      exact Real.exp_one_lt_d9.le.trans (by norm_num)
    nlinarith [Real.exp_pos ((1 : ℝ) / 2)]
  exact (Real.exp_le_exp.mpr hsum_le).trans hehalf

private lemma brun_block_main_nonneg {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (m : ℕ) :
    0 ≤ ∑ S ∈ P.powerset.filter (fun S => S.card ≤ 2 * m), (-1 : ℝ) ^ S.card / (∏ p ∈ S, (p : ℝ)) := by
  set M := ∏ p ∈ P, p
  have hM_pos : 0 < M := Finset.prod_pos fun p hp => (hP p hp).pos
  have hsum_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 M, brunBlockU (P.filter (· ∣ n)) m :=
    Finset.sum_nonneg fun n _ => brunBlockU_nonneg _ _
  have hsum_eq : ∑ n ∈ Finset.Icc 1 M, brunBlockU (P.filter (· ∣ n)) m =
      (M : ℝ) * ∑ S ∈ P.powerset.filter (fun S => S.card ≤ 2 * m), (-1 : ℝ) ^ S.card / (∏ p ∈ S, (p : ℝ)) := by
    have hpt : ∀ n ∈ Finset.Icc 1 M, brunBlockU (P.filter (· ∣ n)) m =
        ∑ S ∈ P.powerset.filter (fun S => S.card ≤ 2 * m),
          if (∏ p ∈ S, p) ∣ n then (-1 : ℝ) ^ S.card else 0 := fun n _ => by
      unfold brunBlockU; rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext S; simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨hSsub, hSc⟩
        have hSP : S ⊆ P := hSsub.trans (Finset.filter_subset _ _)
        exact ⟨⟨hSP, hSc⟩, (prod_primes_dvd_iff (fun p hp => hP p (hSP hp))).mpr
          fun p hp => (Finset.mem_filter.mp (hSsub hp)).2⟩
      · rintro ⟨⟨hSP, hSc⟩, hdvd⟩
        exact ⟨fun p hp => Finset.mem_filter.mpr ⟨hSP hp,
          (prod_primes_dvd_iff (fun p hp => hP p (hSP hp))).mp hdvd p hp⟩, hSc⟩
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hSP : S ⊆ P := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    set d := ∏ p ∈ S, p
    have hd_pos : 0 < d := Finset.prod_pos fun p hp => (hP p (hSP hp)).pos
    have hd_dvd : d ∣ M := Finset.prod_dvd_prod_of_subset _ _ _ hSP
    have hMd_pos : 1 ≤ M / d := (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [one_mul]; exact Nat.le_of_dvd hM_pos hd_dvd)
    have hcnt : ((Finset.Icc 1 M).filter (fun n => d ∣ n)).card = M / d := by
      have hbij : (Finset.Icc 1 M).filter (fun n => d ∣ n) = (Finset.Icc 1 (M / d)).image (fun q => d * q) := by
        ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
        constructor
        · rintro ⟨⟨hn1, hnM⟩, ⟨q, rfl⟩⟩
          exact ⟨q, ⟨by nlinarith, (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm]; exact hnM)⟩, rfl⟩
        · rintro ⟨q, ⟨hq1, hqM⟩, rfl⟩
          exact ⟨⟨by nlinarith, by have := (Nat.le_div_iff_mul_le hd_pos).mp hqM; linarith⟩, ⟨q, rfl⟩⟩
      rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hd_pos h), Nat.card_Icc]
      omega
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcnt]
    have hdivR : ((M / d : ℕ) : ℝ) = (M : ℝ) / (d : ℝ) := by
      rcases hd_dvd with ⟨q, hq⟩
      rw [hq, Nat.mul_div_cancel_left q hd_pos, Nat.cast_mul, mul_div_cancel_left₀ _ (by exact_mod_cast hd_pos.ne')]
    rw [hdivR, show (d : ℝ) = ∏ p ∈ S, (p : ℝ) by dsimp [d]; rw [Nat.cast_prod]]; ring
  rw [hsum_eq] at hsum_nn
  exact nonneg_of_mul_nonneg_right hsum_nn (by exact_mod_cast hM_pos)

theorem brun_upper_main_sum_le {C₀ z b : ℕ} (hC₀ : 2 ≤ C₀) (hz100 : 100 ≤ z) (hb : 7 ≤ b)
    (hblk_inv : ∀ j : Fin (brunNumBlocks z), ∑ p ∈ brunDyadicBlock C₀ z j.1, (1 : ℝ) / (p : ℝ) ≤ 2) :
    ∑ T ∈ brunUpperSets C₀ z b, (-1 : ℝ) ^ T.card / (∏ p ∈ T, (p : ℝ)) ≤
      20 / Real.log (((z - 1 : ℕ) : ℝ) / 10) := by
  classical
  set J := brunNumBlocks z
  have hz2 : 2 ≤ z := by omega
  have hz1 : 1 ≤ z := by omega
  let predU : Option (Fin J) → Finset ℕ → Prop
    | none, _ => True
    | some j, S => S.card ≤ 2 * (b + j.1 + 1)
  have hfact :
      ∑ T ∈ brunUpperSets C₀ z b, (-1 : ℝ) ^ T.card / (∏ p ∈ T, (p : ℝ)) =
      (∏ p ∈ brunBaseBlock C₀ z, (1 - (1 : ℝ) / (p : ℝ))) *
        ∏ j : Fin J, ∑ S ∈ (brunDyadicBlock C₀ z j.1).powerset.filter (fun S => S.card ≤ 2 * (b + j.1 + 1)),
          (-1 : ℝ) ^ S.card / (∏ p ∈ S, (p : ℝ)) := by
    have hlhs : ∑ T ∈ brunUpperSets C₀ z b, (-1 : ℝ) ^ T.card / (∏ p ∈ T, (p : ℝ)) =
        ∑ T ∈ (Finset.univ.biUnion (brunPartition C₀ z J)).powerset.filter
          (fun T => ∀ x ∈ Finset.univ, predU x (T ∩ brunPartition C₀ z J x)),
            ∏ p ∈ T, (-((1 : ℝ) / (p : ℝ))) := by
      rw [brunPartition_biUnion_eq hC₀ hz2]
      refine Finset.sum_congr ?_ fun T _ => ?_
      · ext T
        have h1 : T ∈ brunUpperSets C₀ z b ↔ T ∈ (brunPrimes z).powerset ∧ brunUpperPred C₀ z b T :=
          @Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _
        have h2 : T ∈ (brunPrimes z).powerset.filter (fun T => ∀ x ∈ Finset.univ, predU x (T ∩ brunPartition C₀ z J x)) ↔
            T ∈ (brunPrimes z).powerset ∧ ∀ x : Option (Fin J), predU x (T ∩ brunPartition C₀ z J x) := by
          simp [Finset.mem_filter]
        rw [h1, h2]
        refine and_congr_right fun _ => ⟨fun h x => by cases x with | none => trivial | some j => exact h j,
          fun h j => h (some j)⟩
      · have hneg : ∏ p ∈ T, (-((1 : ℝ) / (p : ℝ))) = (-1 : ℝ) ^ T.card * ∏ p ∈ T, ((1 : ℝ) / (p : ℝ)) := by
          have : ∀ p ∈ T, -((1 : ℝ) / (p : ℝ)) = (-1 : ℝ) * ((1 : ℝ) / (p : ℝ)) := fun _ _ => by ring
          rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_const]
        rw [hneg, Finset.prod_div_distrib, Finset.prod_const_one]; ring
    have h1 := prod_sum_powerset_disjUnion Finset.univ (brunPartition C₀ z J)
      (brunPartition_pairwiseDisjoint C₀ z J hz1) predU (fun p => -((1 : ℝ) / (p : ℝ)))
    rw [brunPartition_biUnion_eq hC₀ hz2] at h1
    rw [hlhs]
    have hcongr_top : ∑ T ∈ (brunPrimes z).powerset.filter (fun T => ∀ x ∈ Finset.univ, predU x (T ∩ brunPartition C₀ z J x)),
          ∏ p ∈ T, (-((1 : ℝ) / (p : ℝ))) =
        ∏ x : Option (Fin J), ∑ S ∈ (brunPartition C₀ z J x).powerset.filter (predU x), ∏ p ∈ S, (-((1 : ℝ) / (p : ℝ))) :=
      (Finset.sum_congr (by ext T; simp [Finset.mem_filter]) fun _ _ => rfl).trans h1.symm
    rw [brunPartition_biUnion_eq hC₀ hz2, hcongr_top, Fintype.prod_option]
    congr 1
    · refine (Finset.sum_congr (s₂ := (brunBaseBlock C₀ z).powerset) (by ext S; simp [brunPartition, predU]) fun _ _ => rfl).trans ?_
      rw [← Finset.prod_one_add]
      exact Finset.prod_congr rfl fun _ _ => by ring
    · refine Finset.prod_congr rfl fun j _ =>
        Finset.sum_congr (by ext S; simp [brunPartition, predU]) fun S _ => ?_
      have hneg : ∏ p ∈ S, (-((1 : ℝ) / (p : ℝ))) = (-1 : ℝ) ^ S.card * ∏ p ∈ S, ((1 : ℝ) / (p : ℝ)) := by
        have : ∀ p ∈ S, -((1 : ℝ) / (p : ℝ)) = (-1 : ℝ) * ((1 : ℝ) / (p : ℝ)) := fun _ _ => by ring
        rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_const]
      rw [hneg, Finset.prod_div_distrib, Finset.prod_const_one]; ring
  rw [hfact]
  have hblk_bd : ∀ j : Fin J,
      ∑ S ∈ (brunDyadicBlock C₀ z j.1).powerset.filter (fun S => S.card ≤ 2 * (b + j.1 + 1)),
        (-1 : ℝ) ^ S.card / (∏ p ∈ S, (p : ℝ)) ≤
      (∏ p ∈ brunDyadicBlock C₀ z j.1, (1 - (1 : ℝ) / (p : ℝ))) * (1 + 200 * ((1 : ℝ) / 4) ^ (b + j.1 + 1)) :=
    fun j => brun_block_main_upper (fun p hp => (mem_brunPrimes.mp (Finset.mem_filter.mp hp).1).1)
      (hblk_inv j) (by omega)
  have hblk_nn : ∀ j : Fin J,
      0 ≤ ∑ S ∈ (brunDyadicBlock C₀ z j.1).powerset.filter (fun S => S.card ≤ 2 * (b + j.1 + 1)),
        (-1 : ℝ) ^ S.card / (∏ p ∈ S, (p : ℝ)) := fun j =>
    brun_block_main_nonneg (fun p hp => (mem_brunPrimes.mp (Finset.mem_filter.mp hp).1).2.2) _
  have hbase_nn : 0 ≤ ∏ p ∈ brunBaseBlock C₀ z, (1 - (1 : ℝ) / (p : ℝ)) :=
    Finset.prod_nonneg fun p hp => by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_brunPrimes.mp (Finset.mem_filter.mp hp).1).1
      have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      linarith
  have hprod_comb : (∏ p ∈ brunBaseBlock C₀ z, (1 - (1 : ℝ) / (p : ℝ))) *
        (∏ j : Fin J, ∏ p ∈ brunDyadicBlock C₀ z j.1, (1 - (1 : ℝ) / (p : ℝ))) =
      ∏ p ∈ brunPrimes z, (1 - (1 : ℝ) / (p : ℝ)) := by
    rw [← brunPartition_biUnion_eq hC₀ hz2, Finset.prod_biUnion (brunPartition_pairwiseDisjoint C₀ z J hz1),
      Fintype.prod_option]
    rfl
  have hprod_two : ∏ j : Fin J, (1 + 200 * ((1 : ℝ) / 4) ^ (b + j.1 + 1)) ≤ 2 := by
    rw [Fin.prod_univ_eq_prod_range (fun i => 1 + 200 * ((1 : ℝ) / 4) ^ (b + i + 1))]
    exact prod_one_add_quarter_le_two hb (Finset.range J)
  have hsel := prod_one_sub_inv_le_inv_selbergG hz2
  have hlogG := selbergG_ge_log (q := 10) (D := z - 1) (by norm_num) (by omega)
  have hlog_pos : 0 < Real.log (((z - 1 : ℕ) : ℝ) / 10) := by
    refine Real.log_pos ?_
    have : (10 : ℝ) < ((z - 1 : ℕ) : ℝ) := by exact_mod_cast (show 10 < z - 1 by omega)
    rw [one_lt_div (by norm_num)]; exact this
  have hinv_sel : 1 / selbergG 10 (z - 1) ≤ 10 / Real.log (((z - 1 : ℕ) : ℝ) / 10) := by
    have h1 : Real.log (((z - 1 : ℕ) : ℝ) / ((10 : ℕ) : ℝ)) / 10 ≤ selbergG 10 (z - 1) := hlogG
    have hcast10 : ((10 : ℕ) : ℝ) = 10 := by norm_num
    rw [hcast10] at h1
    calc 1 / selbergG 10 (z - 1) ≤ 1 / (Real.log (((z - 1 : ℕ) : ℝ) / 10) / 10) :=
          one_div_le_one_div_of_le (by positivity) h1
      _ = 10 / Real.log (((z - 1 : ℕ) : ℝ) / 10) := by ring
  calc (∏ p ∈ brunBaseBlock C₀ z, (1 - (1 : ℝ) / (p : ℝ))) *
          ∏ j : Fin J, ∑ S ∈ (brunDyadicBlock C₀ z j.1).powerset.filter (fun S => S.card ≤ 2 * (b + j.1 + 1)),
            (-1 : ℝ) ^ S.card / (∏ p ∈ S, (p : ℝ))
      ≤ (∏ p ∈ brunBaseBlock C₀ z, (1 - (1 : ℝ) / (p : ℝ))) *
          ∏ j : Fin J, ((∏ p ∈ brunDyadicBlock C₀ z j.1, (1 - (1 : ℝ) / (p : ℝ))) *
            (1 + 200 * ((1 : ℝ) / 4) ^ (b + j.1 + 1))) :=
        mul_le_mul_of_nonneg_left (finset_prod_le_prod Finset.univ _ _ (fun j _ => hblk_nn j) (fun j _ => hblk_bd j)) hbase_nn
    _ = (∏ p ∈ brunPrimes z, (1 - (1 : ℝ) / (p : ℝ))) *
          (∏ j : Fin J, (1 + 200 * ((1 : ℝ) / 4) ^ (b + j.1 + 1))) := by
        rw [Finset.prod_mul_distrib, ← mul_assoc, hprod_comb]
    _ ≤ (10 / Real.log (((z - 1 : ℕ) : ℝ) / 10)) * 2 :=
        mul_le_mul (hsel.trans hinv_sel) hprod_two (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
    _ = 20 / Real.log (((z - 1 : ℕ) : ℝ) / 10) := by ring

private lemma brun_err_level_fact {C₀ z b : ℕ} (hC₀ : 20 ≤ C₀) (hz : 10000 ≤ z)
    (j₀ : Fin (brunNumBlocks z)) :
    ∑ T ∈ brunErrSets C₀ z b j₀,
      (-1 : ℝ) ^ ((T \ brunDyadicBlock C₀ z j₀.1).card) / (∏ p ∈ T, (p : ℝ)) =
    (∏ p ∈ brunBaseBlock C₀ z, (1 - (1 : ℝ) / (p : ℝ))) *
    (∑ S ∈ (brunDyadicBlock C₀ z j₀.1).powersetCard (2 * (b + j₀.1 + 1)), (1 : ℝ) / (∏ p ∈ S, (p : ℝ))) *
    (∏ i ∈ Finset.univ.filter (fun i : Fin (brunNumBlocks z) => j₀ < i),
      ∑ S ∈ (brunDyadicBlock C₀ z i.1).powerset.filter (fun S => S.card ≤ 2 * (b + i.1 + 1)),
        (-1 : ℝ) ^ S.card / (∏ p ∈ S, (p : ℝ))) := by
  classical
  let J := brunNumBlocks z
  have hz2 : 2 ≤ z := by omega
  have hz1 : 1 ≤ z := by omega
  let predE : Option (Fin J) → Finset ℕ → Prop
    | none, _ => True
    | some i, S => if i < j₀ then S = ∅ else if i = j₀ then S.card = 2 * (b + j₀.1 + 1) else S.card ≤ 2 * (b + i.1 + 1)
  let fE : ℕ → ℝ := fun p =>
    if p ∈ brunDyadicBlock C₀ z j₀.1 then (1 : ℝ) / (p : ℝ) else -((1 : ℝ) / (p : ℝ))
  have hlhs : ∑ T ∈ brunErrSets C₀ z b j₀,
        (-1 : ℝ) ^ ((T \ brunDyadicBlock C₀ z j₀.1).card) / (∏ p ∈ T, (p : ℝ)) =
      ∑ T ∈ (Finset.univ.biUnion (brunPartition C₀ z J)).powerset.filter
        (fun T => ∀ x ∈ Finset.univ, predE x (T ∩ brunPartition C₀ z J x)), ∏ p ∈ T, fE p := by
    rw [brunPartition_biUnion_eq (by omega) hz2]
    refine Finset.sum_congr ?_ fun T _ => ?_
    · ext T
      have h1 : T ∈ brunErrSets C₀ z b j₀ ↔ T ∈ (brunPrimes z).powerset ∧ brunErrPred C₀ z b j₀ T :=
        @Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _
      have h2 : T ∈ (brunPrimes z).powerset.filter (fun T => ∀ x ∈ Finset.univ, predE x (T ∩ brunPartition C₀ z J x)) ↔
          T ∈ (brunPrimes z).powerset ∧ ∀ x : Option (Fin J), predE x (T ∩ brunPartition C₀ z J x) := by
        simp [Finset.mem_filter]
      rw [h1, h2]
      refine and_congr_right fun _ => ⟨fun ⟨h1', h2', h3'⟩ x => by
        cases x with
        | none => trivial
        | some i =>
          dsimp only [predE, brunPartition]
          split_ifs with hlt heq
          · exact h1' i hlt
          · subst heq; exact h2'
          · exact h3' i (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)),
        fun h => ⟨fun i hi => by have := h (some i); simpa [predE, brunPartition, hi] using this,
          by have := h (some j₀); simpa [predE, brunPartition] using this,
          fun i hi => by have := h (some i); simpa [predE, brunPartition, not_lt.mpr hi.le, ne_of_gt hi] using this⟩⟩
    · have hpart : T = (T ∩ brunDyadicBlock C₀ z j₀.1) ∪ (T \ brunDyadicBlock C₀ z j₀.1) := by
        ext p; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      have hdj : Disjoint (T ∩ brunDyadicBlock C₀ z j₀.1) (T \ brunDyadicBlock C₀ z j₀.1) :=
        Finset.disjoint_left.mpr fun p hp1 hp2 => (Finset.mem_sdiff.mp hp2).2 (Finset.mem_inter.mp hp1).2
      have hp1 : ∏ p ∈ T ∩ brunDyadicBlock C₀ z j₀.1, fE p =
          (1 : ℝ) / (∏ p ∈ T ∩ brunDyadicBlock C₀ z j₀.1, (p : ℝ)) := by
        calc ∏ p ∈ T ∩ brunDyadicBlock C₀ z j₀.1, fE p
            = ∏ p ∈ T ∩ brunDyadicBlock C₀ z j₀.1, ((1 : ℝ) / (p : ℝ)) :=
              Finset.prod_congr rfl fun p hp => by simp [fE, (Finset.mem_inter.mp hp).2]
          _ = (1 : ℝ) / (∏ p ∈ T ∩ brunDyadicBlock C₀ z j₀.1, (p : ℝ)) := by
              rw [Finset.prod_div_distrib, Finset.prod_const_one]
      have hp2 : ∏ p ∈ T \ brunDyadicBlock C₀ z j₀.1, fE p =
          (-1 : ℝ) ^ (T \ brunDyadicBlock C₀ z j₀.1).card / (∏ p ∈ T \ brunDyadicBlock C₀ z j₀.1, (p : ℝ)) := by
        have h1 : ∀ p ∈ T \ brunDyadicBlock C₀ z j₀.1, fE p = (-1 : ℝ) * ((1 : ℝ) / (p : ℝ)) := fun p hp => by
          simp [fE, (Finset.mem_sdiff.mp hp).2]
        rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.prod_div_distrib, Finset.prod_const_one]; ring
      have hprodT : ∏ p ∈ T, (p : ℝ) =
          (∏ p ∈ T ∩ brunDyadicBlock C₀ z j₀.1, (p : ℝ)) * (∏ p ∈ T \ brunDyadicBlock C₀ z j₀.1, (p : ℝ)) := by
        conv_lhs => rw [hpart]
        exact Finset.prod_union hdj
      have hprodF : ∏ p ∈ T, fE p =
          (∏ p ∈ T ∩ brunDyadicBlock C₀ z j₀.1, fE p) * (∏ p ∈ T \ brunDyadicBlock C₀ z j₀.1, fE p) := by
        conv_lhs => rw [hpart]
        exact Finset.prod_union hdj
      rw [hprodT, hprodF, hp1, hp2]; ring
  have h1 := prod_sum_powerset_disjUnion Finset.univ (brunPartition C₀ z J)
    (brunPartition_pairwiseDisjoint C₀ z J hz1) predE fE
  rw [brunPartition_biUnion_eq (by omega) hz2] at h1
  have hcongr_top : ∑ T ∈ (brunPrimes z).powerset.filter (fun T => ∀ x ∈ Finset.univ, predE x (T ∩ brunPartition C₀ z J x)),
        ∏ p ∈ T, fE p =
      ∏ x : Option (Fin J), ∑ S ∈ (brunPartition C₀ z J x).powerset.filter (predE x), ∏ p ∈ S, fE p :=
    (Finset.sum_congr (by ext T; simp [Finset.mem_filter]) fun _ _ => rfl).trans h1.symm
  rw [hlhs, brunPartition_biUnion_eq (by omega) hz2, hcongr_top, Fintype.prod_option, mul_assoc]
  congr 1
  · refine (Finset.sum_congr (s₂ := (brunBaseBlock C₀ z).powerset)
      (g := fun S => ∏ p ∈ S, (-((1 : ℝ) / (p : ℝ))))
      (by ext S; simp [brunPartition, predE]) fun S hS =>
      Finset.prod_congr rfl fun p hp => ?_).trans ?_
    · have hSsub : S ⊆ brunBaseBlock C₀ z := Finset.mem_powerset.mp hS
      have hdisj := brunPartition_pairwiseDisjoint C₀ z J hz1 (Finset.mem_univ none) (Finset.mem_univ (some j₀)) (by simp)
      have hnot : p ∉ brunDyadicBlock C₀ z j₀.1 := Finset.disjoint_left.mp hdisj (hSsub hp)
      simp [fE, hnot]
    · rw [← Finset.prod_one_add]
      exact Finset.prod_congr rfl fun _ _ => by ring
  · have hsplit_fin : (Finset.univ : Finset (Fin J)) =
        insert j₀ ((Finset.univ.filter (fun i : Fin J => i < j₀)) ∪
          (Finset.univ.filter (fun i : Fin J => j₀ < i))) := by
      ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      rcases lt_trichotomy i j₀ with h | rfl | h
      · right; left; exact h
      · left; rfl
      · right; right; exact h
    have hnotmem : j₀ ∉ (Finset.univ.filter (fun i : Fin J => i < j₀)) ∪
        (Finset.univ.filter (fun i : Fin J => j₀ < i)) := by simp
    have hdisj_lg : Disjoint (Finset.univ.filter (fun i : Fin J => i < j₀))
        (Finset.univ.filter (fun i : Fin J => j₀ < i)) :=
      Finset.disjoint_filter.mpr fun i _ h1 h2 => lt_asymm h1 h2
    conv_lhs => rw [hsplit_fin, Finset.prod_insert hnotmem, Finset.prod_union hdisj_lg]
    rw [Finset.prod_eq_one (fun i hi => by
      have hlt : i < j₀ := (Finset.mem_filter.mp hi).2
      exact (Finset.sum_congr (s₂ := {∅}) (by
        ext S; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton, predE, hlt, ↓reduceIte]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ Finset.empty_subset _, h⟩⟩) fun _ _ => rfl).trans (by simp)), one_mul]
    congr 1
    · refine Finset.sum_congr (by ext S; simp [brunPartition, predE, Finset.mem_powersetCard]) fun S hS => ?_
      have hSsub : S ⊆ brunDyadicBlock C₀ z j₀.1 := (Finset.mem_powersetCard.mp hS).1
      calc ∏ p ∈ S, fE p = ∏ p ∈ S, ((1 : ℝ) / (p : ℝ)) :=
            Finset.prod_congr rfl fun p hp => by simp [fE, hSsub hp]
        _ = (1 : ℝ) / (∏ p ∈ S, (p : ℝ)) := by rw [Finset.prod_div_distrib, Finset.prod_const_one]
    · refine Finset.prod_congr rfl fun i hi => ?_
      have hgt : j₀ < i := (Finset.mem_filter.mp hi).2
      have hnot1 : ¬ i < j₀ := not_lt.mpr hgt.le
      have hnot2 : i ≠ j₀ := ne_of_gt hgt
      refine Finset.sum_congr (by ext S; simp [brunPartition, predE, hnot1, hnot2]) fun S hS => ?_
      have hSsub : S ⊆ brunDyadicBlock C₀ z i.1 := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
      have hdisj := brunPartition_pairwiseDisjoint C₀ z J hz1 (Finset.mem_univ (some i)) (Finset.mem_univ (some j₀))
        (fun h => hnot2 (Option.some.inj h))
      have hcongr : ∀ p ∈ S, fE p = (-1 : ℝ) * ((1 : ℝ) / (p : ℝ)) := fun p hp => by
        have hnot : p ∉ brunDyadicBlock C₀ z j₀.1 := Finset.disjoint_left.mp hdisj (hSsub hp)
        simp [fE, hnot]
      rw [Finset.prod_congr rfl hcongr, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.prod_div_distrib, Finset.prod_const_one]; ring

theorem brun_err_main_sum_le {C₀ z b : ℕ} (hC₀ : 20 ≤ C₀) (hz : 10000 ≤ z) (hC₀z : C₀ ≤ z) (hb : 7 ≤ b)
    (hblk_inv : ∀ j : Fin (brunNumBlocks z), ∑ p ∈ brunDyadicBlock C₀ z j.1, (1 : ℝ) / (p : ℝ) ≤ 2) :
    ∑ j₀ : Fin (brunNumBlocks z),
      ∑ T ∈ brunErrSets C₀ z b j₀,
        (-1 : ℝ) ^ ((T \ brunDyadicBlock C₀ z j₀.1).card) / (∏ p ∈ T, (p : ℝ)) ≤
      (10 : ℝ) ^ 4 * ((1 : ℝ) / 4) ^ b / Real.log (z : ℝ) := by
  classical
  set J := brunNumBlocks z
  have hz2 : 2 ≤ z := by omega
  have hz1 : 1 ≤ z := by omega
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have hterm : ∀ j₀ : Fin J,
      ∑ T ∈ brunErrSets C₀ z b j₀,
        (-1 : ℝ) ^ ((T \ brunDyadicBlock C₀ z j₀.1).card) / (∏ p ∈ T, (p : ℝ)) ≤
      5000 * ((1 : ℝ) / 4) ^ b * ((1 : ℝ) / 2) ^ (j₀.1 + 1) / Real.log (z : ℝ) := by
    intro j₀
    rw [brun_err_level_fact hC₀ hz j₀]

    by_cases hemp : brunDyadicBlock C₀ z j₀.1 = ∅
    · have hemp_pc : (brunDyadicBlock C₀ z j₀.1).powersetCard (2 * (b + j₀.1 + 1)) = ∅ := by
        rw [hemp]; ext S; simp only [Finset.mem_powersetCard, Finset.subset_empty, Finset.notMem_empty, iff_false]
        rintro ⟨rfl, hc⟩; simp at hc
      rw [hemp_pc, Finset.sum_empty, mul_zero, zero_mul]
      positivity
    ·
      have hcut_gt_C₀ : C₀ < brunCut z j₀.1 := by
        obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        have hblk := (Finset.mem_filter.mp hp).2
        have h1 : C₀ ≤ p := (le_max_left C₀ _).trans hblk.1
        have h2 : p < max C₀ (brunCut z j₀.1) := hblk.2
        by_contra hle; push Not at hle; rw [max_eq_left hle] at h2; omega
      set y := max C₀ (brunCut z (j₀.1 + 1))
      have hy_ge20 : 20 ≤ y := le_trans hC₀ (le_max_left C₀ _)
      have hy_le_z : y ≤ z := max_le hC₀z (brunCut_anti hz1 (Nat.zero_le _) |>.trans (by rw [brunCut_zero]))

      have hunion_y : brunPrimes y =
          brunBaseBlock C₀ z ∪ (Finset.univ.filter (fun i : Fin J => j₀ < i)).biUnion (fun i => brunDyadicBlock C₀ z i.1) := by
        ext p
        simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hp
          have hp_z : p ∈ brunPrimes z := by
            rcases mem_brunPrimes.mp hp with ⟨h1, h2, h3⟩
            exact mem_brunPrimes.mpr ⟨h1, lt_of_lt_of_le h2 hy_le_z, h3⟩
          have hp_lt_y : p < y := (mem_brunPrimes.mp hp).2.1
          rw [← brunPartition_biUnion_eq (C₀ := C₀) (by omega) hz2, Finset.mem_biUnion] at hp_z
          rcases hp_z with ⟨x, _, hpx⟩
          cases x with
          | none => left; exact hpx
          | some i =>
            right; refine ⟨i, ?_, hpx⟩
            have hi_lo : max C₀ (brunCut z (i.1 + 1)) ≤ p := (Finset.mem_filter.mp hpx).2.1
            by_contra hle; push Not at hle
            have hanti : brunCut z (j₀.1 + 1) ≤ brunCut z (i.1 + 1) := brunCut_anti hz1 (by omega)
            have : y ≤ max C₀ (brunCut z (i.1 + 1)) := max_le_max le_rfl hanti
            omega
        · rintro (hpb | ⟨i, hgt, hpi⟩)
          · rcases Finset.mem_filter.mp hpb with ⟨hpz, hpC⟩
            rcases mem_brunPrimes.mp hpz with ⟨h1, _, h3⟩
            exact mem_brunPrimes.mpr ⟨h1, lt_of_lt_of_le hpC (le_max_left C₀ _), h3⟩
          · rcases Finset.mem_filter.mp hpi with ⟨hpz, _, hphi⟩
            rcases mem_brunPrimes.mp hpz with ⟨h1, _, h3⟩
            have hanti : brunCut z i.1 ≤ brunCut z (j₀.1 + 1) := brunCut_anti hz1 (by omega)
            have : max C₀ (brunCut z i.1) ≤ y := max_le_max le_rfl hanti
            exact mem_brunPrimes.mpr ⟨h1, lt_of_lt_of_le hphi this, h3⟩

      have hbase_nn : 0 ≤ ∏ p ∈ brunBaseBlock C₀ z, (1 - (1 : ℝ) / (p : ℝ)) :=
        Finset.prod_nonneg fun p hp => by
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_brunPrimes.mp (Finset.mem_filter.mp hp).1).1
          linarith [one_div_le_one_div_of_le (by norm_num) hp2]
      have hE_le : ∑ S ∈ (brunDyadicBlock C₀ z j₀.1).powersetCard (2 * (b + j₀.1 + 1)),
            (1 : ℝ) / (∏ p ∈ S, (p : ℝ)) ≤ ((1 : ℝ) / 4) ^ (b + j₀.1 + 1) :=
        (sum_powersetCard_inv_prod_le _ _).trans
          ((div_le_div_of_nonneg_right (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity)
            (hblk_inv j₀) _) (Nat.cast_nonneg _)).trans (two_pow_div_factorial_le_quarter_pow (by omega)))
      have hE_nn : 0 ≤ ∑ S ∈ (brunDyadicBlock C₀ z j₀.1).powersetCard (2 * (b + j₀.1 + 1)),
          (1 : ℝ) / (∏ p ∈ S, (p : ℝ)) := Finset.sum_nonneg fun _ _ => by positivity
      have hblk_nn : ∀ i : Fin J,
          0 ≤ ∑ S ∈ (brunDyadicBlock C₀ z i.1).powerset.filter (fun S => S.card ≤ 2 * (b + i.1 + 1)),
            (-1 : ℝ) ^ S.card / (∏ p ∈ S, (p : ℝ)) := fun i =>
        brun_block_main_nonneg (fun p hp => (mem_brunPrimes.mp (Finset.mem_filter.mp hp).1).2.2) _
      have htail_bd :
          (∏ p ∈ brunBaseBlock C₀ z, (1 - (1 : ℝ) / (p : ℝ))) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin J => j₀ < i),
            ∑ S ∈ (brunDyadicBlock C₀ z i.1).powerset.filter (fun S => S.card ≤ 2 * (b + i.1 + 1)),
              (-1 : ℝ) ^ S.card / (∏ p ∈ S, (p : ℝ))) ≤
          2 / selbergG 10 (y - 1) := by
        have hdisj_y : Disjoint (brunBaseBlock C₀ z)
            ((Finset.univ.filter (fun i : Fin J => j₀ < i)).biUnion (fun i => brunDyadicBlock C₀ z i.1)) := by
          rw [Finset.disjoint_biUnion_right]
          intro i _
          exact brunPartition_pairwiseDisjoint C₀ z J hz1 (Finset.mem_univ none) (Finset.mem_univ (some i)) (by simp)
        have hdisj_bi : ((Finset.univ.filter (fun i : Fin J => j₀ < i)) : Set (Fin J)).PairwiseDisjoint
            (fun i => brunDyadicBlock C₀ z i.1) := fun i₁ _ i₂ _ hne =>
          brunPartition_pairwiseDisjoint C₀ z J hz1 (Finset.mem_univ (some i₁)) (Finset.mem_univ (some i₂))
            (fun h => hne (Option.some.inj h))
        have hprod_y : (∏ p ∈ brunBaseBlock C₀ z, (1 - (1 : ℝ) / (p : ℝ))) *
            (∏ i ∈ Finset.univ.filter (fun i : Fin J => j₀ < i),
              ∏ p ∈ brunDyadicBlock C₀ z i.1, (1 - (1 : ℝ) / (p : ℝ))) =
            ∏ p ∈ brunPrimes y, (1 - (1 : ℝ) / (p : ℝ)) := by
          rw [hunion_y, Finset.prod_union hdisj_y, Finset.prod_biUnion hdisj_bi]
        have hprod_2 : ∏ i ∈ Finset.univ.filter (fun i : Fin J => j₀ < i),
            (1 + 200 * ((1 : ℝ) / 4) ^ (b + i.1 + 1)) ≤ 2 := by
          have hinj : Set.InjOn Fin.val (Finset.univ.filter (fun i : Fin J => j₀ < i) : Set (Fin J)) :=
            fun _ _ _ _ h => Fin.ext h
          have heq : ∏ i ∈ Finset.univ.filter (fun i : Fin J => j₀ < i),
                (1 + 200 * ((1 : ℝ) / 4) ^ (b + i.1 + 1)) =
              ∏ n ∈ (Finset.univ.filter (fun i : Fin J => j₀ < i)).image Fin.val,
                (1 + 200 * ((1 : ℝ) / 4) ^ (b + n + 1)) :=
            (Finset.prod_image (f := fun n : ℕ => 1 + 200 * ((1 : ℝ) / 4) ^ (b + n + 1)) hinj).symm
          rw [heq]; exact prod_one_add_quarter_le_two hb _
        have hprod_y_nn : 0 ≤ ∏ p ∈ brunPrimes y, (1 - (1 : ℝ) / (p : ℝ)) :=
          Finset.prod_nonneg fun p hp => by
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_brunPrimes.mp hp).1
            linarith [one_div_le_one_div_of_le (by norm_num) hp2]
        calc _ ≤ (∏ p ∈ brunBaseBlock C₀ z, (1 - (1 : ℝ) / (p : ℝ))) *
              ∏ i ∈ Finset.univ.filter (fun i : Fin J => j₀ < i),
                ((∏ p ∈ brunDyadicBlock C₀ z i.1, (1 - (1 : ℝ) / (p : ℝ))) *
                  (1 + 200 * ((1 : ℝ) / 4) ^ (b + i.1 + 1))) :=
              mul_le_mul_of_nonneg_left (finset_prod_le_prod _ _ _ (fun i _ => hblk_nn i) (fun i _ =>
                brun_block_main_upper (fun p hp => (mem_brunPrimes.mp (Finset.mem_filter.mp hp).1).1)
                  (hblk_inv i) (by omega))) hbase_nn
          _ = (∏ p ∈ brunPrimes y, (1 - (1 : ℝ) / (p : ℝ))) *
              (∏ i ∈ Finset.univ.filter (fun i : Fin J => j₀ < i),
                (1 + 200 * ((1 : ℝ) / 4) ^ (b + i.1 + 1))) := by
              rw [Finset.prod_mul_distrib, ← mul_assoc, hprod_y]
          _ ≤ (1 / selbergG 10 (y - 1)) * 2 :=
              mul_le_mul (prod_one_sub_inv_le_inv_selbergG (by omega)) hprod_2
                (Finset.prod_nonneg fun _ _ => by positivity) (div_nonneg zero_le_one (selbergG_pos (by omega)).le)
          _ = 2 / selbergG 10 (y - 1) := by ring
      have hsel_inv_bd : 2 / selbergG 10 (y - 1) ≤ 5000 * ((2 ^ (j₀.1 + 1) : ℕ) : ℝ) / Real.log (z : ℝ) := by
        have hG1 : 1 ≤ selbergG 10 (y - 1) := by
          unfold selbergG
          have h1mem : 1 ∈ selbergSet 10 (y - 1) := mem_selbergSet.mpr ⟨le_refl 1, by omega, squarefree_one, Nat.coprime_one_left 10⟩
          calc (1 : ℝ) = (1 : ℝ) / (Nat.totient 1 : ℝ) := by simp
            _ ≤ ∑ r ∈ selbergSet 10 (y - 1), (1 : ℝ) / (Nat.totient r : ℝ) :=
                Finset.single_le_sum (f := fun r => (1 : ℝ) / (Nat.totient r : ℝ)) (fun _ _ => by positivity) h1mem
        by_cases hcut_sm : brunCut z (j₀.1 + 1) ≤ 400
        · have hz_rpow : (z : ℝ) ^ ((1 : ℝ) / ((2 ^ (j₀.1 + 1) : ℕ) : ℝ)) < 401 := by
            have hlt := Nat.lt_floor_add_one ((z : ℝ) ^ ((1 : ℝ) / ((2 ^ (j₀.1 + 1) : ℕ) : ℝ)))
            have hcut_eq : brunCut z (j₀.1 + 1) = ⌊(z : ℝ) ^ ((1 : ℝ) / ((2 ^ (j₀.1 + 1) : ℕ) : ℝ))⌋₊ := by
              unfold brunCut; simp
            rw [← hcut_eq] at hlt
            have h400 : (brunCut z (j₀.1 + 1) : ℝ) ≤ 400 := by exact_mod_cast hcut_sm
            linarith
          have hlog_le : Real.log (z : ℝ) / ((2 ^ (j₀.1 + 1) : ℕ) : ℝ) ≤ 7 := by
            have h1 := Real.log_le_log (by positivity) hz_rpow.le
            rw [Real.log_rpow (by positivity), one_div_mul_eq_div] at h1
            have h401 : Real.log 401 ≤ 7 := by
              have hle : (401 : ℝ) ≤ Real.exp 7 := by
                have he1 : (5 : ℝ) / 2 ≤ Real.exp 1 := by
                  have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 4
                  simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
                calc (401 : ℝ) ≤ ((5 : ℝ) / 2) ^ 7 := by norm_num
                  _ ≤ (Real.exp 1) ^ 7 := pow_le_pow_left₀ (by norm_num) he1 7
                  _ = Real.exp 7 := by rw [← Real.exp_nat_mul]; norm_num
              have := Real.log_le_log (by norm_num) hle; rwa [Real.log_exp] at this
            linarith
          have h2le : 2 / selbergG 10 (y - 1) ≤ 2 := by
            calc 2 / selbergG 10 (y - 1) ≤ 2 / 1 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hG1
              _ = 2 := by norm_num
          refine h2le.trans ?_
          rw [le_div_iff₀ hlogz_pos]
          have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < ((2 ^ (j₀.1 + 1) : ℕ) : ℝ))).mp hlog_le
          nlinarith
        · push Not at hcut_sm
          have hGlog := selbergG_ge_log (q := 10) (D := y - 1) (by norm_num) (by omega)
          have hcast10 : ((10 : ℕ) : ℝ) = 10 := by norm_num
          rw [hcast10] at hGlog
          have hy_ge : (z : ℝ) ^ ((1 : ℝ) / ((2 ^ (j₀.1 + 1) : ℕ) : ℝ)) / 20 ≤ ((y - 1 : ℕ) : ℝ) / 10 := by
            have hcut_eq : brunCut z (j₀.1 + 1) = ⌊(z : ℝ) ^ ((1 : ℝ) / ((2 ^ (j₀.1 + 1) : ℕ) : ℝ))⌋₊ := by
              unfold brunCut; simp
            have hlt := Nat.lt_floor_add_one ((z : ℝ) ^ ((1 : ℝ) / ((2 ^ (j₀.1 + 1) : ℕ) : ℝ)))
            rw [← hcut_eq] at hlt
            have hcut_le_y : brunCut z (j₀.1 + 1) ≤ y := le_max_right C₀ _
            have hy400 : (400 : ℝ) ≤ (brunCut z (j₀.1 + 1) : ℝ) := by exact_mod_cast hcut_sm.le
            have hyR : (brunCut z (j₀.1 + 1) : ℝ) - 1 ≤ ((y - 1 : ℕ) : ℝ) := by
              rw [Nat.cast_sub (by omega : 1 ≤ y), Nat.cast_one]; exact sub_le_sub_right (by exact_mod_cast hcut_le_y) 1
            linarith
          have hlog_ge : Real.log (z : ℝ) / (2 * ((2 ^ (j₀.1 + 1) : ℕ) : ℝ)) ≤ Real.log (((y - 1 : ℕ) : ℝ) / 10) := by
            have h1 := Real.log_le_log (by positivity) hy_ge
            rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow (by positivity), one_div_mul_eq_div] at h1
            have hlog20 : Real.log 20 ≤ Real.log (z : ℝ) / (2 * ((2 ^ (j₀.1 + 1) : ℕ) : ℝ)) := by

              have hge400 : (400 : ℝ) ≤ (z : ℝ) ^ ((1 : ℝ) / ((2 ^ (j₀.1 + 1) : ℕ) : ℝ)) := by
                have hcut_eq : brunCut z (j₀.1 + 1) = ⌊(z : ℝ) ^ ((1 : ℝ) / ((2 ^ (j₀.1 + 1) : ℕ) : ℝ))⌋₊ := by
                  unfold brunCut; simp
                have hfl := Nat.floor_le (by positivity : (0 : ℝ) ≤ (z : ℝ) ^ ((1 : ℝ) / ((2 ^ (j₀.1 + 1) : ℕ) : ℝ)))
                rw [← hcut_eq] at hfl
                exact (by exact_mod_cast hcut_sm.le : (400 : ℝ) ≤ (brunCut z (j₀.1 + 1) : ℝ)).trans hfl
              have h2 := Real.log_le_log (by norm_num) hge400
              rw [show (400 : ℝ) = (20 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow, Real.log_rpow (by positivity),
                one_div_mul_eq_div] at h2
              push_cast at h2
              have hdiv2 : Real.log (z : ℝ) / (2 * ((2 ^ (j₀.1 + 1) : ℕ) : ℝ)) =
                  (Real.log (z : ℝ) / ((2 ^ (j₀.1 + 1) : ℕ) : ℝ)) / 2 := by ring
              rw [Nat.cast_pow, Nat.cast_ofNat] at hdiv2 ⊢; linarith
            have hdiv2 : Real.log (z : ℝ) / ((2 ^ (j₀.1 + 1) : ℕ) : ℝ) - Real.log (z : ℝ) / (2 * ((2 ^ (j₀.1 + 1) : ℕ) : ℝ)) =
                Real.log (z : ℝ) / (2 * ((2 ^ (j₀.1 + 1) : ℕ) : ℝ)) := by ring
            linarith
          have hG_lb : Real.log (z : ℝ) / (20 * ((2 ^ (j₀.1 + 1) : ℕ) : ℝ)) ≤ selbergG 10 (y - 1) := by
            have := div_le_div_of_nonneg_right hlog_ge (by norm_num : (0 : ℝ) ≤ 10)
            have hrew : Real.log (z : ℝ) / (2 * ((2 ^ (j₀.1 + 1) : ℕ) : ℝ)) / 10 =
                Real.log (z : ℝ) / (20 * ((2 ^ (j₀.1 + 1) : ℕ) : ℝ)) := by ring
            linarith
          calc 2 / selbergG 10 (y - 1)
              ≤ 2 / (Real.log (z : ℝ) / (20 * ((2 ^ (j₀.1 + 1) : ℕ) : ℝ))) :=
                div_le_div_of_nonneg_left (by norm_num) (by positivity) hG_lb
            _ = 40 * ((2 ^ (j₀.1 + 1) : ℕ) : ℝ) / Real.log (z : ℝ) := by
                field_simp [(by positivity : ((2 ^ (j₀.1 + 1) : ℕ) : ℝ) ≠ 0), hlogz_pos.ne']; ring
            _ ≤ 5000 * ((2 ^ (j₀.1 + 1) : ℕ) : ℝ) / Real.log (z : ℝ) :=
                div_le_div_of_nonneg_right (by nlinarith [show (0 : ℝ) ≤ ((2 ^ (j₀.1 + 1) : ℕ) : ℝ) by positivity]) hlogz_pos.le
      calc (∏ p ∈ brunBaseBlock C₀ z, (1 - (1 : ℝ) / (p : ℝ))) *
            (∑ S ∈ (brunDyadicBlock C₀ z j₀.1).powersetCard (2 * (b + j₀.1 + 1)), (1 : ℝ) / (∏ p ∈ S, (p : ℝ))) *
            (∏ i ∈ Finset.univ.filter (fun i : Fin J => j₀ < i),
              ∑ S ∈ (brunDyadicBlock C₀ z i.1).powerset.filter (fun S => S.card ≤ 2 * (b + i.1 + 1)),
                (-1 : ℝ) ^ S.card / (∏ p ∈ S, (p : ℝ)))
          = (∑ S ∈ (brunDyadicBlock C₀ z j₀.1).powersetCard (2 * (b + j₀.1 + 1)), (1 : ℝ) / (∏ p ∈ S, (p : ℝ))) *
            ((∏ p ∈ brunBaseBlock C₀ z, (1 - (1 : ℝ) / (p : ℝ))) *
              (∏ i ∈ Finset.univ.filter (fun i : Fin J => j₀ < i),
                ∑ S ∈ (brunDyadicBlock C₀ z i.1).powerset.filter (fun S => S.card ≤ 2 * (b + i.1 + 1)),
                  (-1 : ℝ) ^ S.card / (∏ p ∈ S, (p : ℝ)))) := by ring
        _ ≤ ((1 : ℝ) / 4) ^ (b + j₀.1 + 1) * (2 / selbergG 10 (y - 1)) :=
            mul_le_mul hE_le htail_bd (mul_nonneg hbase_nn (Finset.prod_nonneg fun i _ => hblk_nn i)) (by positivity)
        _ ≤ ((1 : ℝ) / 4) ^ (b + j₀.1 + 1) * (5000 * ((2 ^ (j₀.1 + 1) : ℕ) : ℝ) / Real.log (z : ℝ)) :=
            mul_le_mul_of_nonneg_left hsel_inv_bd (by positivity)
        _ = 5000 * ((1 : ℝ) / 4) ^ b * ((1 : ℝ) / 2) ^ (j₀.1 + 1) / Real.log (z : ℝ) := by
            rw [show b + j₀.1 + 1 = b + (j₀.1 + 1) by omega, pow_add, Nat.cast_pow, Nat.cast_ofNat]
            have hpow : ((1 : ℝ) / 4) ^ (j₀.1 + 1) * (2 : ℝ) ^ (j₀.1 + 1) = ((1 : ℝ) / 2) ^ (j₀.1 + 1) := by
              rw [← mul_pow]; norm_num
            calc ((1 : ℝ) / 4) ^ b * ((1 : ℝ) / 4) ^ (j₀.1 + 1) * (5000 * (2 : ℝ) ^ (j₀.1 + 1) / Real.log (z : ℝ))
                = 5000 * ((1 : ℝ) / 4) ^ b * (((1 : ℝ) / 4) ^ (j₀.1 + 1) * (2 : ℝ) ^ (j₀.1 + 1)) / Real.log (z : ℝ) := by ring
              _ = 5000 * ((1 : ℝ) / 4) ^ b * ((1 : ℝ) / 2) ^ (j₀.1 + 1) / Real.log (z : ℝ) := by rw [hpow]
  have hgeom : ∑ j₀ : Fin J, ((1 : ℝ) / 2) ^ (j₀.1 + 1) ≤ 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => ((1 : ℝ) / 2) ^ (j + 1))]
    have h1 : ∑ j ∈ Finset.range J, ((1 : ℝ) / 2) ^ (j + 1) =
        ((1 : ℝ) / 2) * ∑ j ∈ Finset.range J, ((1 : ℝ) / 2) ^ j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [pow_succ']
    rw [h1, geom_sum_eq (by norm_num : ((1 : ℝ) / 2) ≠ 1)]
    have hnn : 0 ≤ ((1 : ℝ) / 2) ^ J := by positivity
    have heq : (1 : ℝ) / 2 * (((1 / 2) ^ J - 1) / (1 / 2 - 1)) = 1 - (1 / 2) ^ J := by ring
    linarith
  calc ∑ j₀ : Fin J, ∑ T ∈ brunErrSets C₀ z b j₀,
          (-1 : ℝ) ^ ((T \ brunDyadicBlock C₀ z j₀.1).card) / (∏ p ∈ T, (p : ℝ))
      ≤ ∑ j₀ : Fin J, 5000 * ((1 : ℝ) / 4) ^ b * ((1 : ℝ) / 2) ^ (j₀.1 + 1) / Real.log (z : ℝ) :=
        Finset.sum_le_sum fun j₀ _ => hterm j₀
    _ = (5000 * ((1 : ℝ) / 4) ^ b / Real.log (z : ℝ)) * ∑ j₀ : Fin J, ((1 : ℝ) / 2) ^ (j₀.1 + 1) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ (5000 * ((1 : ℝ) / 4) ^ b / Real.log (z : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ ≤ (10 : ℝ) ^ 4 * ((1 : ℝ) / 4) ^ b / Real.log (z : ℝ) := by
        rw [mul_one]
        refine div_le_div_of_nonneg_right ?_ hlogz_pos.le
        have hnn : 0 ≤ ((1 : ℝ) / 4) ^ b := by positivity
        nlinarith only [hnn]

lemma card_Icc_prime_eq_primeCounting (M : ℕ) :
    ((Finset.Icc 1 M).filter Nat.Prime).card = Nat.primeCounting M := by
  rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_range]
  congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, hpy⟩, hp⟩; exact ⟨by omega, hp⟩
  · rintro ⟨hpy, hp⟩; exact ⟨⟨hp.one_le, by omega⟩, hp⟩

lemma eventually_prime_Icc_upper :
    ∃ Y₀ : ℕ, 4 ≤ Y₀ ∧ ∀ y : ℕ, Y₀ ≤ y →
      (((Finset.Icc 1 y).filter Nat.Prime).card : ℝ) ≤ 2 * (y : ℝ) / Real.log (y : ℝ) := by
  have hev := ((Asymptotics.isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_ne_zero (by linarith) (Real.log_pos hx).ne')).mp Nat.isEquivalent_primeCounting).comp
      tendsto_natCast_atTop_atTop
  rcases Metric.tendsto_atTop.mp hev 1 (by norm_num) with ⟨Y₀, hY₀⟩
  refine ⟨max Y₀ 4, le_max_right _ _, fun y hy => ?_⟩
  have hy4 : 4 ≤ y := le_trans (le_max_right _ _) hy
  have hd := (hY₀ y (le_trans (le_max_left _ _) hy)).le
  rw [Real.dist_eq] at hd
  have hle2 : (Nat.primeCounting y : ℝ) / ((y : ℝ) / Real.log (y : ℝ)) ≤ 2 := by
    have h1 := (abs_le.mp hd).2
    simp only [Function.comp_apply, Pi.div_apply, Nat.floor_natCast] at h1
    linarith
  have hpos : 0 < (y : ℝ) / Real.log (y : ℝ) :=
    div_pos (by exact_mod_cast (show 0 < y by omega)) (Real.log_pos (by exact_mod_cast (show 1 < y by omega)))
  have hpi := (div_le_iff₀ hpos).mp hle2
  rw [card_Icc_prime_eq_primeCounting]
  have : 2 * ((y : ℝ) / Real.log (y : ℝ)) = 2 * (y : ℝ) / Real.log (y : ℝ) := by ring
  linarith only [hpi, this]
theorem exists_brun_base_cutoff :
    ∃ C₀ : ℕ, 20 ≤ C₀ ∧ ∀ z : ℕ, C₀ ≤ z → ∀ j : Fin (brunNumBlocks z),
      ∑ p ∈ brunDyadicBlock C₀ z j.1, (1 : ℝ) / (p : ℝ) ≤ 2 := by
  obtain ⟨Y_pi, hY_pi4, hY_pi⟩ := eventually_prime_Icc_upper

  refine ⟨max Y_pi 10000, le_trans (by norm_num) (le_max_right _ _), fun z hz j => ?_⟩
  set C₀ := max Y_pi 10000
  set A := max C₀ (brunCut z (j.1 + 1))
  set B := max C₀ (brunCut z j.1)
  by_cases hAB : B ≤ A
  · have hemp : brunDyadicBlock C₀ z j.1 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
      have h := (Finset.mem_filter.mp hp).2; omega
    rw [hemp, Finset.sum_empty]; norm_num
  · push Not at hAB
    have hsub : brunDyadicBlock C₀ z j.1 ⊆ primeIco A B := fun p hp => by
      rcases Finset.mem_filter.mp hp with ⟨hpz, hlo, hhi⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hlo, hhi⟩, (mem_brunPrimes.mp hpz).2.2⟩
    have hA_ge : 10000 ≤ A := le_trans (le_max_right Y_pi 10000) (le_max_left C₀ _)
    have hA_Y : Y_pi ≤ A := le_trans (le_max_left Y_pi 10000) (le_max_left C₀ _)
    have hpi_nat : ∀ n : ℕ, A ≤ n → n < B → (Nat.primeCounting n : ℝ) ≤ 2 * (n : ℝ) / Real.log (n : ℝ) := by
      intro n hnA _
      rw [← card_Icc_prime_eq_primeCounting]; exact hY_pi n (le_trans hA_Y hnA)
    have habel := sum_primeIco_inv_le (by omega : 3 ≤ A) hAB (by norm_num) hpi_nat
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans (habel.trans ?_)

    have hB_eq : B = brunCut z j.1 := by
      by_contra hne
      have hle : brunCut z j.1 ≤ C₀ := by
        have := max_eq_left_iff (a := C₀) (b := brunCut z j.1)
        by_contra hgt; push Not at hgt; exact hne (max_eq_right hgt.le)
      have hA_ge_C : C₀ ≤ A := le_max_left C₀ _
      have hB_eq_C : B = C₀ := max_eq_left hle
      omega
    have hB_le_sq : ((B - 1 : ℕ) : ℝ) ≤ ((A : ℝ) + 1) ^ 2 := by
      have hz1 : 1 ≤ z := by omega
      have hB_rpow : (B : ℝ) ≤ (z : ℝ) ^ ((1 : ℝ) / ((2 ^ j.1 : ℕ) : ℝ)) := by
        rw [hB_eq]; exact brunCut_le_rpow hz1 j.1
      have hA_rpow : (z : ℝ) ^ ((1 : ℝ) / ((2 ^ (j.1 + 1) : ℕ) : ℝ)) ≤ (A : ℝ) + 1 := by
        have hfl := Nat.lt_floor_add_one ((z : ℝ) ^ ((1 : ℝ) / ((2 ^ (j.1 + 1) : ℕ) : ℝ)))
        have hcut_eq : brunCut z (j.1 + 1) = ⌊(z : ℝ) ^ ((1 : ℝ) / ((2 ^ (j.1 + 1) : ℕ) : ℝ))⌋₊ := by
          unfold brunCut; simp
        rw [← hcut_eq] at hfl
        have hleA : (brunCut z (j.1 + 1) : ℝ) ≤ (A : ℝ) := by exact_mod_cast le_max_right C₀ _
        linarith
      have hsq_rpow : (z : ℝ) ^ ((1 : ℝ) / ((2 ^ j.1 : ℕ) : ℝ)) =
          ((z : ℝ) ^ ((1 : ℝ) / ((2 ^ (j.1 + 1) : ℕ) : ℝ))) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg z)]; congr 1
        rw [pow_succ]; push_cast; field_simp [(by positivity : (2 : ℝ) ^ j.1 ≠ 0)]
      have hB1_le : ((B - 1 : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast Nat.sub_le B 1
      calc ((B - 1 : ℕ) : ℝ) ≤ (z : ℝ) ^ ((1 : ℝ) / ((2 ^ j.1 : ℕ) : ℝ)) := hB1_le.trans hB_rpow
        _ = ((z : ℝ) ^ ((1 : ℝ) / ((2 ^ (j.1 + 1) : ℕ) : ℝ))) ^ (2 : ℕ) := hsq_rpow
        _ ≤ ((A : ℝ) + 1) ^ 2 := pow_le_pow_left₀ (by positivity) hA_rpow 2
    have hlogA_ge8 : (8 : ℝ) ≤ Real.log (A : ℝ) := by
      have h1 : Real.exp 8 ≤ 10000 := by
        have he1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
        calc Real.exp 8 = (Real.exp 1) ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ 3 ^ 8 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 8
          _ ≤ 10000 := by norm_num
      have h2 := Real.log_le_log (Real.exp_pos 8) (h1.trans (by exact_mod_cast hA_ge : (10000 : ℝ) ≤ (A : ℝ)))
      rwa [Real.log_exp] at h2
    have hlogB1_ge8 : (8 : ℝ) ≤ Real.log ((B - 1 : ℕ) : ℝ) :=
      hlogA_ge8.trans (Real.log_le_log (by exact_mod_cast (show 0 < A by omega)) (by exact_mod_cast (show A ≤ B - 1 by omega)))
    have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (show 0 < A by omega)
    have hlogA1_le : Real.log ((A : ℝ) + 1) ≤ Real.log (A : ℝ) + 1 / 10000 := by
      have h1 : Real.log (((A : ℝ) + 1) / (A : ℝ)) ≤ ((A : ℝ) + 1) / (A : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div (by positivity) hA_pos.ne'] at h1
      have h2 : ((A : ℝ) + 1) / (A : ℝ) - 1 = 1 / (A : ℝ) := by field_simp [hA_pos.ne']; ring
      have h3 : 1 / (A : ℝ) ≤ 1 / 10000 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hA_ge)
      linarith
    have hratio : Real.log ((A : ℝ) + 1) / Real.log (A : ℝ) ≤ 101 / 100 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hlog_ratio : Real.log ((B - 1 : ℕ) : ℝ) / Real.log (A : ℝ) ≤ 202 / 100 := by
      have h1 := Real.log_le_log (by exact_mod_cast (show 0 < B - 1 by omega)) hB_le_sq
      rw [Real.log_pow] at h1; push_cast at h1
      rw [div_le_iff₀ (by linarith)]; linarith
    have hloglog : Real.log (Real.log ((B - 1 : ℕ) : ℝ)) - Real.log (Real.log (A : ℝ)) ≤ 72 / 100 := by
      rw [← Real.log_div (by linarith) (by linarith)]
      have h1 := Real.log_le_log (by positivity) hlog_ratio
      have h202 : Real.log ((202 : ℝ) / 100) ≤ 72 / 100 := by
        have hle : (202 : ℝ) / 100 ≤ Real.exp (72 / 100) := by
          have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 72 / 100) 4
          simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
        have := Real.log_le_log (by norm_num) hle; rwa [Real.log_exp] at this
      exact h1.trans h202
    have hinv_logB : 1 / Real.log ((B - 1 : ℕ) : ℝ) ≤ 1 / 8 :=
      one_div_le_one_div_of_le (by norm_num) hlogB1_ge8
    have hll_nn : 0 ≤ Real.log (Real.log ((B - 1 : ℕ) : ℝ)) - Real.log (Real.log (A : ℝ)) := by
      have hle : Real.log (A : ℝ) ≤ Real.log ((B - 1 : ℕ) : ℝ) :=
        Real.log_le_log hA_pos (by exact_mod_cast (show A ≤ B - 1 by omega))
      linarith [Real.log_le_log (by linarith) hle]
    have hmul := mul_le_mul hratio hloglog hll_nn (by norm_num)
    linarith

end MainTermAndEulerProduct

end
end LargeBaseDigits
