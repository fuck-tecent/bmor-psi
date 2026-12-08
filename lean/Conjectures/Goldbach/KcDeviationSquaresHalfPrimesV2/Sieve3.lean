import Mathlib
import Main
import Conjectures.Goldbach.KcDeviationSquaresHalfPrimesV2.Sieve2

namespace PrimeSquareEnergy

open Real Finset BigOperators
open scoped Classical

noncomputable def fSing (n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors.filter (fun p => 5 ≤ p), (1 + 11 / (p : ℝ))

lemma one_add_hFun_le_fSing_factor {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    1 + hFun p ≤ 1 + 11 / (p : ℝ) := by
  dsimp [hFun]
  rw [hp.primeFactors, Finset.prod_singleton]
  have hpR : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
  have hden : 0 < ((p : ℝ) - 1) * ((p : ℝ) - 3) := by nlinarith
  have hle : (4 * (p : ℝ) - 3) / (((p : ℝ) - 1) * ((p : ℝ) - 3)) ≤ 11 / (p : ℝ) := by
    rw [div_le_div_iff₀ hden (by linarith)]
    nlinarith
  linarith

lemma hFun_ge_four_div {m : ℕ} (hm : Squarefree m) (hcop6 : Nat.Coprime m 6) :
    (4 : ℝ) ^ m.primeFactors.card / (m : ℝ) ≤ hFun m := by
  have hm_prod : (∏ p ∈ m.primeFactors, (p : ℝ)) = (m : ℝ) := by
    rw [← Nat.cast_prod, prod_primeFactors_of_squarefree hm]
  rw [← hm_prod, ← Finset.prod_const, ← Finset.prod_div_distrib]
  dsimp [hFun]
  refine real_prod_le_prod m.primeFactors (fun p _ => by positivity) (fun p hp => ?_)
  have hqp : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
  have hp5 : 5 ≤ p := prime_ge_five_of_coprime_six hqp (hcop6.coprime_dvd_left (Nat.mem_primeFactors.mp hp).2.1)
  have hpR : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
  rw [div_le_div_iff₀ (by linarith) (by nlinarith)]
  nlinarith

lemma sqfree_coprime_six_harmonic_lower (B : ℕ) (hB : 6 ≤ B) :
    (1 / 12 : ℝ) * Real.log ((B : ℝ) / 6) ≤
      ∑ a ∈ (Finset.Icc 1 B).filter (fun a => Squarefree a ∧ Nat.Coprime a 6), (1 : ℝ) / (a : ℝ) := by
  let MB := (Finset.Icc 1 B).filter (fun a => Squarefree a ∧ Nat.Coprime a 6)
  let KB := (Finset.Icc 1 B).filter (fun k => Nat.Coprime k 6)
  -- Step 1: ∑_{k ∈ KB} 1/k ≤ 2 * ∑_{a ∈ MB} 1/a via k = s^2 * a
  have h1 : (∑ k ∈ KB, (1 : ℝ) / (k : ℝ)) ≤ 2 * ∑ a ∈ MB, (1 : ℝ) / (a : ℝ) := by
    let decomp : ℕ → ℕ × ℕ := fun k =>
      (∏ p ∈ k.primeFactors, p ^ (k.factorization p / 2),
       ∏ p ∈ k.primeFactors.filter (fun p => Odd (k.factorization p)), p)
    have hdecomp_eq : ∀ k ∈ KB, (decomp k).1 ^ 2 * (decomp k).2 = k := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
      have hk0 : k ≠ 0 := by omega
      dsimp [decomp]
      rw [← Finset.prod_pow]
      have hfilter :
          (∏ p ∈ k.primeFactors.filter (fun p => Odd (k.factorization p)), p) =
            ∏ p ∈ k.primeFactors, p ^ (if Odd (k.factorization p) then 1 else 0) := by
        have h1 : (∏ p ∈ k.primeFactors, p ^ (if Odd (k.factorization p) then 1 else 0)) =
            ∏ p ∈ k.primeFactors, if Odd (k.factorization p) then p else 1 :=
          Finset.prod_congr rfl fun p _ => by split_ifs <;> simp
        rw [h1, Finset.prod_ite, Finset.prod_const_one, mul_one]
      rw [hfilter, ← Finset.prod_mul_distrib]
      have hfac := Nat.prod_factorization_pow_eq_self hk0
      rw [Finsupp.prod, Nat.support_factorization] at hfac
      conv_rhs => rw [← hfac]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [← pow_mul, ← pow_add]
      congr 1
      by_cases hodd : Odd (k.factorization p)
      · simp only [hodd, ↓reduceIte]
        rcases hodd with ⟨r, hr⟩; omega
      · simp only [hodd, ↓reduceIte]
        have heven : Even (k.factorization p) := Nat.not_odd_iff_even.mp hodd
        rcases heven with ⟨r, hr⟩; omega
    have hdecomp_mem : ∀ k ∈ KB, decomp k ∈ Finset.Icc 1 B ×ˢ MB := by
      intro k hk
      have hk1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
      have hkB := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
      have hk6 := (Finset.mem_filter.mp hk).2
      have heq := hdecomp_eq k hk
      have hs_pos : 1 ≤ (decomp k).1 := Finset.one_le_prod fun p hp =>
        Nat.one_le_pow _ _ (Nat.mem_primeFactors.mp hp).1.pos
      have ha_pos : 1 ≤ (decomp k).2 := Finset.one_le_prod fun p hp =>
        (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.pos
      have hs_le : (decomp k).1 ≤ B := by
        have h1 : (decomp k).1 ≤ (decomp k).1 ^ 2 * (decomp k).2 := by nlinarith
        omega
      have ha_le : (decomp k).2 ≤ B := by
        have h1 : (decomp k).2 ≤ (decomp k).1 ^ 2 * (decomp k).2 :=
          Nat.le_mul_of_pos_left _ (by positivity)
        omega
      have ha_sq : Squarefree (decomp k).2 :=
        squarefree_of_prod_prime_finset _ (fun p hp => (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1)
      have ha_cop6 : Nat.Coprime (decomp k).2 6 :=
        hk6.coprime_dvd_left ⟨(decomp k).1 ^ 2, by rw [mul_comm]; exact heq.symm⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hs_pos, hs_le⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha_pos, ha_le⟩, ha_sq, ha_cop6⟩⟩
    have hinj : Set.InjOn decomp (KB : Set ℕ) := by
      intro k1 hk1 k2 hk2 heq
      rw [← hdecomp_eq k1 hk1, ← hdecomp_eq k2 hk2, heq]
    calc
      (∑ k ∈ KB, (1 : ℝ) / (k : ℝ))
          = ∑ k ∈ KB, ((1 : ℝ) / (((decomp k).1 : ℝ) ^ 2)) * ((1 : ℝ) / ((decomp k).2 : ℝ)) := by
              refine Finset.sum_congr rfl fun k hk => ?_
              have heqR : ((k : ℕ) : ℝ) = ((decomp k).1 : ℝ) ^ 2 * ((decomp k).2 : ℝ) := by
                exact_mod_cast (hdecomp_eq k hk).symm
              rw [heqR]; ring
      _ = ∑ p ∈ KB.image decomp, ((1 : ℝ) / ((p.1 : ℝ) ^ 2)) * ((1 : ℝ) / (p.2 : ℝ)) :=
            (Finset.sum_image (f := fun p : ℕ × ℕ => ((1 : ℝ) / ((p.1 : ℝ) ^ 2)) * ((1 : ℝ) / (p.2 : ℝ))) hinj).symm
      _ ≤ ∑ p ∈ Finset.Icc 1 B ×ˢ MB, ((1 : ℝ) / ((p.1 : ℝ) ^ 2)) * ((1 : ℝ) / (p.2 : ℝ)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro p hp; rcases Finset.mem_image.mp hp with ⟨k, hk, rfl⟩; exact hdecomp_mem k hk
      _ = (∑ s ∈ Finset.Icc 1 B, (1 : ℝ) / ((s : ℝ) ^ 2)) * ∑ a ∈ MB, (1 : ℝ) / (a : ℝ) := by
            rw [Finset.sum_product]; dsimp only; rw [← Finset.sum_mul_sum]
      _ ≤ 2 * ∑ a ∈ MB, (1 : ℝ) / (a : ℝ) :=
            mul_le_mul_of_nonneg_right (sum_inv_sq_le_two B) (Finset.sum_nonneg fun _ _ => by positivity)
  -- Step 2: ∑_{k ∈ KB} 1/k ≥ (1/6) * ∑_{j ∈ Icc 1 (B/6)} 1/j via j ↦ 6*j - 5
  have h2 : (1 / 6 : ℝ) * ∑ j ∈ Finset.Icc 1 (B / 6), (1 : ℝ) / (j : ℝ) ≤
      ∑ k ∈ KB, (1 : ℝ) / (k : ℝ) := by
    let phi : ℕ → ℕ := fun j => 6 * j - 5
    have hphi_mem : ∀ j ∈ Finset.Icc 1 (B / 6), phi j ∈ KB := by
      intro j hj
      have hj1 := (Finset.mem_Icc.mp hj).1
      have hjB := (Finset.mem_Icc.mp hj).2
      have h6j : 6 * j ≤ B := by
        calc 6 * j ≤ 6 * (B / 6) := Nat.mul_le_mul_left 6 hjB
        _ ≤ B := Nat.mul_div_le B 6
      have hcop : Nat.Coprime (6 * j - 5) 6 := by
        have hrel : 6 * j - 5 = 6 * (j - 1) + 1 := by omega
        rw [hrel, Nat.coprime_comm]
        simp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp [phi]; omega, by dsimp [phi]; omega⟩, hcop⟩
    have hinj : Set.InjOn phi (Finset.Icc 1 (B / 6) : Set ℕ) := by
      intro j1 hj1 j2 hj2 heq
      have h1 := (Finset.mem_Icc.mp hj1).1
      have h2 := (Finset.mem_Icc.mp hj2).1
      dsimp [phi] at heq; omega
    calc
      (1 / 6 : ℝ) * ∑ j ∈ Finset.Icc 1 (B / 6), (1 : ℝ) / (j : ℝ)
          = ∑ j ∈ Finset.Icc 1 (B / 6), (1 : ℝ) / (6 * (j : ℝ)) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ j ∈ Finset.Icc 1 (B / 6), (1 : ℝ) / ((phi j : ℕ) : ℝ) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hj1 := (Finset.mem_Icc.mp hj).1
            have hpos : (0 : ℝ) < ((phi j : ℕ) : ℝ) := by dsimp [phi]; exact_mod_cast (by omega : 0 < 6 * j - 5)
            refine one_div_le_one_div_of_le hpos ?_
            dsimp [phi]; exact_mod_cast (by omega : 6 * j - 5 ≤ 6 * j)
      _ = ∑ k ∈ (Finset.Icc 1 (B / 6)).image phi, (1 : ℝ) / (k : ℝ) :=
            (Finset.sum_image (f := fun k : ℕ => (1 : ℝ) / (k : ℝ)) hinj).symm
      _ ≤ ∑ k ∈ KB, (1 : ℝ) / (k : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro k hk; rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩; exact hphi_mem j hj
  have hlog : Real.log ((B : ℝ) / 6) ≤ Real.log ((B / 6 + 1 : ℕ) : ℝ) := by
    refine Real.log_le_log (by positivity) ?_
    have hlt : B < 6 * (B / 6 + 1) := by
      have := Nat.lt_mul_div_succ B (by norm_num : 0 < 6); omega
    have hltR : (B : ℝ) ≤ 6 * ((B / 6 + 1 : ℕ) : ℝ) := by exact_mod_cast hlt.le
    linarith
  have hharm := log_succ_le_harmonic (B / 6)
  linarith

lemma sqfree_two_step_squaring (D : ℕ) :
    let D1 := Nat.floor ((D : ℝ) ^ (1 / 4 : ℝ))
    let M1 := (Finset.Icc 1 D1).filter (fun a => Squarefree a ∧ Nat.Coprime a 6)
    let M4 := (Finset.Icc 1 D).filter (fun n => Squarefree n ∧ Nat.Coprime n 6)
    (∑ a ∈ M1, (1 : ℝ) / (a : ℝ)) ^ 4 ≤
      4 * Real.exp 8 * ∑ n ∈ M4, (4 : ℝ) ^ n.primeFactors.card / (n : ℝ) := by
  intro D1 M1 M4
  let D2 := Nat.floor ((D : ℝ) ^ (1 / 2 : ℝ))
  let M2 := (Finset.Icc 1 D2).filter (fun m => Squarefree m ∧ Nat.Coprime m 6)
  have hD12 : D1 * D1 ≤ D2 := by
    have h1 : ((D1 * D1 : ℕ) : ℝ) ≤ (D : ℝ) ^ (1 / 2 : ℝ) := by
      push_cast
      have hf : (D1 : ℝ) ≤ (D : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
      calc (D1 : ℝ) * (D1 : ℝ) ≤ (D : ℝ) ^ (1 / 4 : ℝ) * (D : ℝ) ^ (1 / 4 : ℝ) :=
            mul_le_mul hf hf (Nat.cast_nonneg _) (by positivity)
      _ = (D : ℝ) ^ (1 / 2 : ℝ) := by
            by_cases hD0 : D = 0
            · subst hD0; simp
            · rw [← Real.rpow_add (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD0))]; norm_num
    exact Nat.le_floor h1
  have hD2D : D2 * D2 ≤ D := by
    have h1 : ((D2 * D2 : ℕ) : ℝ) ≤ (D : ℝ) := by
      push_cast
      have hf : (D2 : ℝ) ≤ (D : ℝ) ^ (1 / 2 : ℝ) := Nat.floor_le (by positivity)
      calc (D2 : ℝ) * (D2 : ℝ) ≤ (D : ℝ) ^ (1 / 2 : ℝ) * (D : ℝ) ^ (1 / 2 : ℝ) :=
            mul_le_mul hf hf (Nat.cast_nonneg _) (by positivity)
      _ = (D : ℝ) := by
            by_cases hD0 : D = 0
            · subst hD0; simp
            · rw [← Real.rpow_add (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD0))]; norm_num
    exact_mod_cast h1
  -- Step 1: (∑_{a ∈ M1} 1/a)^2 ≤ 2 * ∑_{m ∈ M2} 2^ω(m)/m
  have hstep1 : (∑ a ∈ M1, (1 : ℝ) / (a : ℝ)) ^ 2 ≤
      2 * ∑ m ∈ M2, (2 : ℝ) ^ m.primeFactors.card / (m : ℝ) := by
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
    let T1 := (Finset.Icc 1 D1).biUnion fun g =>
      M2.biUnion fun m => m.divisors.image fun a' => (g, m, a')
    let phi1 : ℕ × ℕ → ℕ × ℕ × ℕ := fun p =>
      let g := Nat.gcd p.1 p.2
      (g, (p.1 / g) * (p.2 / g), p.1 / g)
    have hphi1_mem : ∀ p ∈ M1 ×ˢ M1, phi1 p ∈ T1 := by
      intro p hp
      have hp1 := Finset.mem_filter.mp (Finset.mem_product.mp hp).1
      have hp2 := Finset.mem_filter.mp (Finset.mem_product.mp hp).2
      let g := Nat.gcd p.1 p.2
      have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left p.2 (Finset.mem_Icc.mp hp1.1).1
      have hg_le : g ≤ D1 := (Nat.le_of_dvd (Finset.mem_Icc.mp hp1.1).1 (Nat.gcd_dvd_left p.1 p.2)).trans
        (Finset.mem_Icc.mp hp1.1).2
      have ha1_eq : p.1 = g * (p.1 / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left p.1 p.2)).symm
      have ha2_eq : p.2 = g * (p.2 / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right p.1 p.2)).symm
      have ha1_sq : Squarefree (p.1 / g) := (Nat.squarefree_mul_iff.mp (ha1_eq ▸ hp1.2.1)).2.2
      have ha2_sq : Squarefree (p.2 / g) := (Nat.squarefree_mul_iff.mp (ha2_eq ▸ hp2.2.1)).2.2
      have hcop12 : Nat.Coprime (p.1 / g) (p.2 / g) := Nat.coprime_div_gcd_div_gcd hg_pos
      have hm_sq : Squarefree ((p.1 / g) * (p.2 / g)) := (Nat.squarefree_mul hcop12).mpr ⟨ha1_sq, ha2_sq⟩
      have hm_cop6 : Nat.Coprime ((p.1 / g) * (p.2 / g)) 6 :=
        (hp1.2.2.coprime_dvd_left ⟨g, by rw [mul_comm]; exact ha1_eq⟩).mul_left
          (hp2.2.2.coprime_dvd_left ⟨g, by rw [mul_comm]; exact ha2_eq⟩)
      have hm_pos : 1 ≤ (p.1 / g) * (p.2 / g) := Nat.pos_of_ne_zero hm_sq.ne_zero
      have hm_le : (p.1 / g) * (p.2 / g) ≤ D2 := by
        calc (p.1 / g) * (p.2 / g) ≤ p.1 * p.2 := Nat.mul_le_mul (Nat.div_le_self _ _) (Nat.div_le_self _ _)
        _ ≤ D1 * D1 := Nat.mul_le_mul (Finset.mem_Icc.mp hp1.1).2 (Finset.mem_Icc.mp hp2.1).2
        _ ≤ D2 := hD12
      dsimp [T1, phi1]
      refine Finset.mem_biUnion.mpr ⟨g, Finset.mem_Icc.mpr ⟨hg_pos, hg_le⟩,
        Finset.mem_biUnion.mpr ⟨(p.1 / g) * (p.2 / g),
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩, hm_sq, hm_cop6⟩,
          Finset.mem_image.mpr ⟨p.1 / g, Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, hm_sq.ne_zero⟩, rfl⟩⟩⟩
    have hphi1_inj : Set.InjOn phi1 ((M1 ×ˢ M1 : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      intro p1 hp1 p2 hp2 heq
      have h1 := Finset.mem_filter.mp (Finset.mem_product.mp hp1).1
      have h2 := Finset.mem_filter.mp (Finset.mem_product.mp hp2).1
      dsimp [phi1] at heq
      have hg : Nat.gcd p1.1 p1.2 = Nat.gcd p2.1 p2.2 := congr_arg Prod.fst heq
      have hm : (p1.1 / Nat.gcd p1.1 p1.2) * (p1.2 / Nat.gcd p1.1 p1.2) =
          (p2.1 / Nat.gcd p2.1 p2.2) * (p2.2 / Nat.gcd p2.1 p2.2) := congr_arg (fun t => t.2.1) heq
      have ha : p1.1 / Nat.gcd p1.1 p1.2 = p2.1 / Nat.gcd p2.1 p2.2 := congr_arg (fun t => t.2.2) heq
      have hf : p1.1 = p2.1 := by
        have e1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left p1.1 p1.2)
        have e2 := Nat.mul_div_cancel' (Nat.gcd_dvd_left p2.1 p2.2)
        rw [← e1, ← e2, ha, hg]
      have ha_pos : 0 < p1.1 / Nat.gcd p1.1 p1.2 :=
        Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp h1.1).1 (Nat.gcd_dvd_left p1.1 p1.2))
          (Nat.gcd_pos_of_pos_left p1.2 (Finset.mem_Icc.mp h1.1).1)
      have hb : p1.2 / Nat.gcd p1.1 p1.2 = p2.2 / Nat.gcd p2.1 p2.2 :=
        Nat.eq_of_mul_eq_mul_left ha_pos (ha ▸ hm)
      have hs : p1.2 = p2.2 := by
        have e1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right p1.1 p1.2)
        have e2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right p2.1 p2.2)
        rw [← e1, ← e2, hb, hg]
      exact Prod.ext hf hs
    have hval1 : ∀ p ∈ M1 ×ˢ M1,
        (1 : ℝ) / (p.1 : ℝ) * ((1 : ℝ) / (p.2 : ℝ)) =
          (1 : ℝ) / (((phi1 p).1 : ℝ) ^ 2) * ((1 : ℝ) / ((phi1 p).2.1 : ℝ)) := by
      intro p _
      let g := Nat.gcd p.1 p.2
      have e1 : p.1 = g * (p.1 / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left p.1 p.2)).symm
      have e2 : p.2 = g * (p.2 / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right p.1 p.2)).symm
      have hprod : p.1 * p.2 = g ^ 2 * ((p.1 / g) * (p.2 / g)) := by
        conv_lhs => rw [e1, e2]
        ring
      have hprodR : (p.1 : ℝ) * (p.2 : ℝ) = ((g : ℝ) ^ 2) * (((p.1 / g) * (p.2 / g) : ℕ) : ℝ) := by
        exact_mod_cast hprod
      dsimp [phi1]
      rw [one_div_mul_one_div, hprodR]; ring
    have hsum_T1 :
        (∑ t ∈ T1, (1 : ℝ) / ((t.1 : ℝ) ^ 2) * ((1 : ℝ) / (t.2.1 : ℝ))) ≤
          (∑ g ∈ Finset.Icc 1 D1, (1 : ℝ) / ((g : ℝ) ^ 2)) *
            ∑ m ∈ M2, (2 : ℝ) ^ m.primeFactors.card / (m : ℝ) := by
      dsimp [T1]
      refine (real_sum_biUnion_le _ _ _ (fun _ => by positivity)).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun g _ => ?_
      refine (real_sum_biUnion_le _ _ _ (fun _ => by positivity)).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m hm => ?_
      refine (real_sum_image_le _ _ _ (fun _ => by positivity)).trans ?_
      dsimp only
      rw [Finset.sum_const, nsmul_eq_mul, card_divisors_of_squarefree (Finset.mem_filter.mp hm).2.1]
      push_cast; ring_nf; exact le_rfl
    calc
      (∑ p ∈ M1 ×ˢ M1, (1 : ℝ) / (p.1 : ℝ) * ((1 : ℝ) / (p.2 : ℝ)))
          = ∑ p ∈ M1 ×ˢ M1, (1 : ℝ) / (((phi1 p).1 : ℝ) ^ 2) * ((1 : ℝ) / ((phi1 p).2.1 : ℝ)) :=
              Finset.sum_congr rfl hval1
      _ = ∑ t ∈ (M1 ×ˢ M1).image phi1, (1 : ℝ) / ((t.1 : ℝ) ^ 2) * ((1 : ℝ) / (t.2.1 : ℝ)) :=
            (Finset.sum_image (f := fun t : ℕ × ℕ × ℕ => (1 : ℝ) / ((t.1 : ℝ) ^ 2) * ((1 : ℝ) / (t.2.1 : ℝ))) hphi1_inj).symm
      _ ≤ ∑ t ∈ T1, (1 : ℝ) / ((t.1 : ℝ) ^ 2) * ((1 : ℝ) / (t.2.1 : ℝ)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro t ht; rcases Finset.mem_image.mp ht with ⟨p, hp, rfl⟩; exact hphi1_mem p hp
      _ ≤ (∑ g ∈ Finset.Icc 1 D1, (1 : ℝ) / ((g : ℝ) ^ 2)) *
            ∑ m ∈ M2, (2 : ℝ) ^ m.primeFactors.card / (m : ℝ) := hsum_T1
      _ ≤ 2 * ∑ m ∈ M2, (2 : ℝ) ^ m.primeFactors.card / (m : ℝ) :=
            mul_le_mul_of_nonneg_right (sum_inv_sq_le_two D1) (Finset.sum_nonneg fun _ _ => by positivity)
  -- Step 2: (∑_{m ∈ M2} 2^ω(m)/m)^2 ≤ exp 8 * ∑_{n ∈ M4} 4^ω(n)/n
  have hstep2 : (∑ m ∈ M2, (2 : ℝ) ^ m.primeFactors.card / (m : ℝ)) ^ 2 ≤
      Real.exp 8 * ∑ n ∈ M4, (4 : ℝ) ^ n.primeFactors.card / (n : ℝ) := by
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
    let G2 := (Finset.Icc 1 D2).filter Squarefree
    let T2 := G2.biUnion fun g =>
      M4.biUnion fun n => n.divisors.image fun m1' => (g, n, m1')
    let phi2 : ℕ × ℕ → ℕ × ℕ × ℕ := fun p =>
      let g := Nat.gcd p.1 p.2
      (g, (p.1 / g) * (p.2 / g), p.1 / g)
    have hphi2_mem : ∀ p ∈ M2 ×ˢ M2, phi2 p ∈ T2 := by
      intro p hp
      have hp1 := Finset.mem_filter.mp (Finset.mem_product.mp hp).1
      have hp2 := Finset.mem_filter.mp (Finset.mem_product.mp hp).2
      let g := Nat.gcd p.1 p.2
      have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left p.2 (Finset.mem_Icc.mp hp1.1).1
      have hg_le : g ≤ D2 := (Nat.le_of_dvd (Finset.mem_Icc.mp hp1.1).1 (Nat.gcd_dvd_left p.1 p.2)).trans
        (Finset.mem_Icc.mp hp1.1).2
      have hg_sq : Squarefree g := hp1.2.1.squarefree_of_dvd (Nat.gcd_dvd_left p.1 p.2)
      have hm1_eq : p.1 = g * (p.1 / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left p.1 p.2)).symm
      have hm2_eq : p.2 = g * (p.2 / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right p.1 p.2)).symm
      have hm1_sq : Squarefree (p.1 / g) := (Nat.squarefree_mul_iff.mp (hm1_eq ▸ hp1.2.1)).2.2
      have hm2_sq : Squarefree (p.2 / g) := (Nat.squarefree_mul_iff.mp (hm2_eq ▸ hp2.2.1)).2.2
      have hcop12 : Nat.Coprime (p.1 / g) (p.2 / g) := Nat.coprime_div_gcd_div_gcd hg_pos
      have hn_sq : Squarefree ((p.1 / g) * (p.2 / g)) := (Nat.squarefree_mul hcop12).mpr ⟨hm1_sq, hm2_sq⟩
      have hn_cop6 : Nat.Coprime ((p.1 / g) * (p.2 / g)) 6 :=
        (hp1.2.2.coprime_dvd_left ⟨g, by rw [mul_comm]; exact hm1_eq⟩).mul_left
          (hp2.2.2.coprime_dvd_left ⟨g, by rw [mul_comm]; exact hm2_eq⟩)
      have hn_pos : 1 ≤ (p.1 / g) * (p.2 / g) := Nat.pos_of_ne_zero hn_sq.ne_zero
      have hn_le : (p.1 / g) * (p.2 / g) ≤ D := by
        calc (p.1 / g) * (p.2 / g) ≤ p.1 * p.2 := Nat.mul_le_mul (Nat.div_le_self _ _) (Nat.div_le_self _ _)
        _ ≤ D2 * D2 := Nat.mul_le_mul (Finset.mem_Icc.mp hp1.1).2 (Finset.mem_Icc.mp hp2.1).2
        _ ≤ D := hD2D
      dsimp [T2, phi2, G2]
      refine Finset.mem_biUnion.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hg_pos, hg_le⟩, hg_sq⟩,
        Finset.mem_biUnion.mpr ⟨(p.1 / g) * (p.2 / g),
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn_pos, hn_le⟩, hn_sq, hn_cop6⟩,
          Finset.mem_image.mpr ⟨p.1 / g, Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, hn_sq.ne_zero⟩, rfl⟩⟩⟩
    have hphi2_inj : Set.InjOn phi2 ((M2 ×ˢ M2 : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      intro p1 hp1 p2 hp2 heq
      have h1 := Finset.mem_filter.mp (Finset.mem_product.mp hp1).1
      dsimp [phi2] at heq
      have hg : Nat.gcd p1.1 p1.2 = Nat.gcd p2.1 p2.2 := congr_arg Prod.fst heq
      have hn : (p1.1 / Nat.gcd p1.1 p1.2) * (p1.2 / Nat.gcd p1.1 p1.2) =
          (p2.1 / Nat.gcd p2.1 p2.2) * (p2.2 / Nat.gcd p2.1 p2.2) := congr_arg (fun t => t.2.1) heq
      have ha : p1.1 / Nat.gcd p1.1 p1.2 = p2.1 / Nat.gcd p2.1 p2.2 := congr_arg (fun t => t.2.2) heq
      have hf : p1.1 = p2.1 := by
        have e1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left p1.1 p1.2)
        have e2 := Nat.mul_div_cancel' (Nat.gcd_dvd_left p2.1 p2.2)
        rw [← e1, ← e2, ha, hg]
      have ha_pos : 0 < p1.1 / Nat.gcd p1.1 p1.2 :=
        Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp h1.1).1 (Nat.gcd_dvd_left p1.1 p1.2))
          (Nat.gcd_pos_of_pos_left p1.2 (Finset.mem_Icc.mp h1.1).1)
      have hb : p1.2 / Nat.gcd p1.1 p1.2 = p2.2 / Nat.gcd p2.1 p2.2 :=
        Nat.eq_of_mul_eq_mul_left ha_pos (ha ▸ hn)
      have hs : p1.2 = p2.2 := by
        have e1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right p1.1 p1.2)
        have e2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right p2.1 p2.2)
        rw [← e1, ← e2, hb, hg]
      exact Prod.ext hf hs
    have hval2 : ∀ p ∈ M2 ×ˢ M2,
        ((2 : ℝ) ^ p.1.primeFactors.card / (p.1 : ℝ)) * ((2 : ℝ) ^ p.2.primeFactors.card / (p.2 : ℝ)) =
          ((4 : ℝ) ^ (phi2 p).1.primeFactors.card / (((phi2 p).1 : ℝ) ^ 2)) *
            ((2 : ℝ) ^ (phi2 p).2.1.primeFactors.card / ((phi2 p).2.1 : ℝ)) := by
      intro p hp
      have hp1 := Finset.mem_filter.mp (Finset.mem_product.mp hp).1
      have hp2 := Finset.mem_filter.mp (Finset.mem_product.mp hp).2
      let g := Nat.gcd p.1 p.2
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left p.2 (Finset.mem_Icc.mp hp1.1).1
      have e1 : p.1 = g * (p.1 / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left p.1 p.2)).symm
      have e2 : p.2 = g * (p.2 / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right p.1 p.2)).symm
      have hc1 := Nat.squarefree_mul_iff.mp (e1 ▸ hp1.2.1)
      have hc2 := Nat.squarefree_mul_iff.mp (e2 ▸ hp2.2.1)
      have hcop12 : Nat.Coprime (p.1 / g) (p.2 / g) := Nat.coprime_div_gcd_div_gcd hg_pos
      have homega_mul : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → Nat.Coprime x y →
          (x * y).primeFactors.card = x.primeFactors.card + y.primeFactors.card := by
        intro x y hx hy hxy
        rw [Nat.primeFactors_mul hx hy, Finset.card_union_of_disjoint]
        rw [Finset.disjoint_left]
        intro q hqx hqy
        have hqp := (Nat.mem_primeFactors.mp hqx).1
        have hdvd := Nat.dvd_gcd (Nat.mem_primeFactors.mp hqx).2.1 (Nat.mem_primeFactors.mp hqy).2.1
        rw [hxy.gcd_eq_one] at hdvd; exact hqp.ne_one (Nat.eq_one_of_dvd_one hdvd)
      have ho1 : p.1.primeFactors.card = g.primeFactors.card + (p.1 / g).primeFactors.card := by
        conv_lhs => rw [e1]
        exact homega_mul g (p.1 / g) hc1.2.1.ne_zero hc1.2.2.ne_zero hc1.1
      have ho2 : p.2.primeFactors.card = g.primeFactors.card + (p.2 / g).primeFactors.card := by
        conv_lhs => rw [e2]
        exact homega_mul g (p.2 / g) hc2.2.1.ne_zero hc2.2.2.ne_zero hc2.1
      have hon : ((p.1 / g) * (p.2 / g)).primeFactors.card =
          (p.1 / g).primeFactors.card + (p.2 / g).primeFactors.card :=
        homega_mul (p.1 / g) (p.2 / g) hc1.2.2.ne_zero hc2.2.2.ne_zero hcop12
      have hprodR : (p.1 : ℝ) * (p.2 : ℝ) = ((g : ℝ) ^ 2) * (((p.1 / g) * (p.2 / g) : ℕ) : ℝ) := by
        have hnat : p.1 * p.2 = g ^ 2 * ((p.1 / g) * (p.2 / g)) := by
          conv_lhs => rw [e1, e2]
          ring
        exact_mod_cast hnat
      dsimp [phi2]
      rw [ho1, ho2, hon, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_mul]
      rw [div_mul_div_comm, div_mul_div_comm, hprodR, ← pow_add, ← pow_add]
      congr 2; ring
    have hsum_T2 :
        (∑ t ∈ T2, ((4 : ℝ) ^ t.1.primeFactors.card / ((t.1 : ℝ) ^ 2)) *
          ((2 : ℝ) ^ t.2.1.primeFactors.card / (t.2.1 : ℝ))) ≤
          (∑ g ∈ G2, (4 : ℝ) ^ g.primeFactors.card / ((g : ℝ) ^ 2)) *
            ∑ n ∈ M4, (4 : ℝ) ^ n.primeFactors.card / (n : ℝ) := by
      dsimp [T2]
      refine (real_sum_biUnion_le _ _ _ (fun _ => by positivity)).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun g _ => ?_
      refine (real_sum_biUnion_le _ _ _ (fun _ => by positivity)).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn => ?_
      refine (real_sum_image_le _ _ _ (fun _ => by positivity)).trans ?_
      dsimp only
      rw [Finset.sum_const, nsmul_eq_mul, card_divisors_of_squarefree (Finset.mem_filter.mp hn).2.1]
      push_cast
      have h4 : (2 : ℝ) ^ n.primeFactors.card * (2 : ℝ) ^ n.primeFactors.card =
          (4 : ℝ) ^ n.primeFactors.card := by
        rw [← mul_pow]; norm_num
      calc
        (2 : ℝ) ^ n.primeFactors.card *
            ((4 : ℝ) ^ g.primeFactors.card / (g : ℝ) ^ 2 * ((2 : ℝ) ^ n.primeFactors.card / (n : ℝ)))
            = (4 : ℝ) ^ g.primeFactors.card / (g : ℝ) ^ 2 *
                (((2 : ℝ) ^ n.primeFactors.card * (2 : ℝ) ^ n.primeFactors.card) / (n : ℝ)) := by ring
        _ = (4 : ℝ) ^ g.primeFactors.card / (g : ℝ) ^ 2 * ((4 : ℝ) ^ n.primeFactors.card / (n : ℝ)) := by
              rw [h4]
        _ ≤ (4 : ℝ) ^ g.primeFactors.card / (g : ℝ) ^ 2 * ((4 : ℝ) ^ n.primeFactors.card / (n : ℝ)) := le_rfl
    calc
      (∑ p ∈ M2 ×ˢ M2, ((2 : ℝ) ^ p.1.primeFactors.card / (p.1 : ℝ)) *
          ((2 : ℝ) ^ p.2.primeFactors.card / (p.2 : ℝ)))
          = ∑ p ∈ M2 ×ˢ M2, ((4 : ℝ) ^ (phi2 p).1.primeFactors.card / (((phi2 p).1 : ℝ) ^ 2)) *
              ((2 : ℝ) ^ (phi2 p).2.1.primeFactors.card / ((phi2 p).2.1 : ℝ)) :=
              Finset.sum_congr rfl hval2
      _ = ∑ t ∈ (M2 ×ˢ M2).image phi2,
            ((4 : ℝ) ^ t.1.primeFactors.card / ((t.1 : ℝ) ^ 2)) *
            ((2 : ℝ) ^ t.2.1.primeFactors.card / (t.2.1 : ℝ)) :=
            (Finset.sum_image (f := fun t : ℕ × ℕ × ℕ =>
              ((4 : ℝ) ^ t.1.primeFactors.card / ((t.1 : ℝ) ^ 2)) *
              ((2 : ℝ) ^ t.2.1.primeFactors.card / (t.2.1 : ℝ))) hphi2_inj).symm
      _ ≤ ∑ t ∈ T2, ((4 : ℝ) ^ t.1.primeFactors.card / ((t.1 : ℝ) ^ 2)) *
            ((2 : ℝ) ^ t.2.1.primeFactors.card / (t.2.1 : ℝ)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro t ht; rcases Finset.mem_image.mp ht with ⟨p, hp, rfl⟩; exact hphi2_mem p hp
      _ ≤ (∑ g ∈ G2, (4 : ℝ) ^ g.primeFactors.card / ((g : ℝ) ^ 2)) *
            ∑ n ∈ M4, (4 : ℝ) ^ n.primeFactors.card / (n : ℝ) := hsum_T2
      _ ≤ Real.exp 8 * ∑ n ∈ M4, (4 : ℝ) ^ n.primeFactors.card / (n : ℝ) := by
            have h8 := sum_sqfree_pow_omega_div_sq_le 4 (by norm_num) D2
            norm_num at h8
            exact mul_le_mul_of_nonneg_right h8 (Finset.sum_nonneg fun _ _ => by positivity)
  have hS1_nn : 0 ≤ ∑ a ∈ M1, (1 : ℝ) / (a : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  calc
    (∑ a ∈ M1, (1 : ℝ) / (a : ℝ)) ^ 4
        = ((∑ a ∈ M1, (1 : ℝ) / (a : ℝ)) ^ 2) ^ 2 := by ring
    _ ≤ (2 * ∑ m ∈ M2, (2 : ℝ) ^ m.primeFactors.card / (m : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg _) hstep1 2
    _ = 4 * (∑ m ∈ M2, (2 : ℝ) ^ m.primeFactors.card / (m : ℝ)) ^ 2 := by ring
    _ ≤ 4 * (Real.exp 8 * ∑ n ∈ M4, (4 : ℝ) ^ n.primeFactors.card / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hstep2 (by norm_num)
    _ = 4 * Real.exp 8 * ∑ n ∈ M4, (4 : ℝ) ^ n.primeFactors.card / (n : ℝ) := by ring

lemma inv_G_upper_bound {P D : ℕ} (hPpos : 0 < P) (h6P : 6 ∣ P) (hD : Real.exp 24 ≤ (D : ℝ)) :
    let SD := (Finset.Icc 1 D).filter (fun d => Squarefree d ∧ Nat.Coprime d P)
    let G := ∑ d ∈ SD, hFun d
    1 / G ≤ (4 * Real.exp 8 * (96 : ℝ) ^ 4) * fSing P / (Real.log (D : ℝ)) ^ 4 := by
  intro SD G
  have hD_pos : (0 : ℝ) < (D : ℝ) := by linarith [Real.exp_pos 24]
  have hlogD_ge : 24 ≤ Real.log (D : ℝ) := by
    calc (24 : ℝ) = Real.log (Real.exp 24) := (Real.log_exp 24).symm
    _ ≤ Real.log (D : ℝ) := Real.log_le_log (Real.exp_pos 24) hD
  have hSD_cop6 : ∀ d ∈ SD, Nat.Coprime d 6 := fun d hd =>
    (Finset.mem_filter.mp hd).2.2.coprime_dvd_right h6P
  have hD1 : 1 ≤ D := by
    have : (1 : ℝ) ≤ (D : ℝ) := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 24)).trans hD
    exact_mod_cast this
  have hG_pos : 0 < G := by
    have h1_mem : 1 ∈ SD := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨le_rfl, hD1⟩, squarefree_one, Nat.coprime_one_left P⟩
    have h1_le := Finset.single_le_sum (fun d hd => (hFun_pos_of_coprime_six (hSD_cop6 d hd)).le) h1_mem
    have : hFun 1 = 1 := by simp [hFun]
    linarith
  -- Step 1: fSing P * G ≥ ∑_{m ∈ M4} 4^ω(m)/m
  let SP := P.primeFactors.filter (fun p => 5 ≤ p)
  let M4 := (Finset.Icc 1 D).filter (fun n => Squarefree n ∧ Nat.Coprime n 6)
  have hfG_ge : (∑ n ∈ M4, (4 : ℝ) ^ n.primeFactors.card / (n : ℝ)) ≤ fSing P * G := by
    have hf_ge : (∏ p ∈ SP, (1 + hFun p)) ≤ fSing P := by
      dsimp [fSing, SP]
      refine real_prod_le_prod (P.primeFactors.filter (fun p => 5 ≤ p)) (fun p hp => ?_) (fun p hp => ?_)
      · have hqp := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1
        have hp5 := (Finset.mem_filter.mp hp).2
        have hpos : 0 < hFun p := by
          dsimp [hFun]; rw [hqp.primeFactors, Finset.prod_singleton]
          have hpR : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
          exact div_pos (by linarith) (by nlinarith)
        linarith
      · exact one_add_hFun_le_fSing_factor
          (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1 (Finset.mem_filter.mp hp).2
    have hprod_mul :
        (∑ n ∈ M4, (4 : ℝ) ^ n.primeFactors.card / (n : ℝ)) ≤ (∏ p ∈ SP, (1 + hFun p)) * G := by
      rw [Finset.prod_one_add, Finset.sum_mul_sum, ← Finset.sum_product']
      let split : ℕ → Finset ℕ × ℕ := fun n =>
        (n.primeFactors.filter (fun p => p ∣ P),
         ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ∣ P), p)
      have hsplit_prod : ∀ n ∈ M4, (∏ p ∈ (split n).1, p) * (split n).2 = n := by
        intro n hn
        dsimp [split]
        rw [Finset.prod_filter_mul_prod_filter_not]
        exact prod_primeFactors_of_squarefree (Finset.mem_filter.mp hn).2.1
      have hsplit_mem : ∀ n ∈ M4, split n ∈ SP.powerset ×ˢ SD := by
        intro n hn
        have hn1 := Finset.mem_filter.mp hn
        have hnsq := hn1.2.1
        have hnc6 := hn1.2.2
        have hnD := (Finset.mem_Icc.mp hn1.1).2
        dsimp [split]
        refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · rw [Finset.mem_powerset]
          intro p hp
          have hp1 := Finset.mem_filter.mp hp
          have hqp := (Nat.mem_primeFactors.mp hp1.1).1
          have hp5 := prime_ge_five_of_coprime_six hqp (hnc6.coprime_dvd_left (Nat.mem_primeFactors.mp hp1.1).2.1)
          have hPne : P ≠ 0 := hPpos.ne'
          exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hqp, hp1.2, hPne⟩, hp5⟩
        · have hT1p : ∀ p ∈ n.primeFactors.filter (fun p => ¬ p ∣ P), Nat.Prime p :=
            fun p hp => (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1
          have hd1_sq : Squarefree (∏ p ∈ n.primeFactors.filter (fun p => ¬ p ∣ P), p) :=
            squarefree_of_prod_prime_finset _ hT1p
          have hd1_pos : 1 ≤ ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ∣ P), p :=
            Nat.pos_of_ne_zero hd1_sq.ne_zero
          have hd1_le : (∏ p ∈ n.primeFactors.filter (fun p => ¬ p ∣ P), p) ≤ D := by
            have hdvd : (∏ p ∈ n.primeFactors.filter (fun p => ¬ p ∣ P), p) ∣ n :=
              ⟨∏ p ∈ n.primeFactors.filter (fun p => p ∣ P), p, by rw [mul_comm]; exact (hsplit_prod n hn).symm⟩
            exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hnsq.ne_zero) hdvd).trans hnD
          have hd1_copP : Nat.Coprime (∏ p ∈ n.primeFactors.filter (fun p => ¬ p ∣ P), p) P := by
            refine Nat.Coprime.prod_left fun p hp => ?_
            have hp1 := Finset.mem_filter.mp hp
            exact (Nat.mem_primeFactors.mp hp1.1).1.coprime_iff_not_dvd.mpr hp1.2
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1_pos, hd1_le⟩, hd1_sq, hd1_copP⟩
      have hsplit_inj : Set.InjOn split (M4 : Set ℕ) := by
        intro n1 hn1 n2 hn2 heq
        rw [← hsplit_prod n1 hn1, ← hsplit_prod n2 hn2, heq]
      calc
        (∑ n ∈ M4, (4 : ℝ) ^ n.primeFactors.card / (n : ℝ))
            ≤ ∑ n ∈ M4, hFun n :=
                Finset.sum_le_sum fun n hn =>
                  hFun_ge_four_div (Finset.mem_filter.mp hn).2.1 (Finset.mem_filter.mp hn).2.2
        _ = ∑ n ∈ M4, (∏ p ∈ (split n).1, hFun p) * hFun (split n).2 := by
              refine Finset.sum_congr rfl fun n hn => ?_
              have hT0p : ∀ p ∈ (split n).1, Nat.Prime p :=
                fun p hp => (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1
              have hT1p : ∀ p ∈ n.primeFactors.filter (fun p => ¬ p ∣ P), Nat.Prime p :=
                fun p hp => (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1
              dsimp [hFun]
              rw [primeFactors_prod_prime_finset _ hT1p]
              have hcongr : (∏ p ∈ (split n).1, ∏ q ∈ p.primeFactors,
                  (4 * (q : ℝ) - 3) / (((q : ℝ) - 1) * ((q : ℝ) - 3))) =
                  ∏ p ∈ (split n).1, (4 * (p : ℝ) - 3) / (((p : ℝ) - 1) * ((p : ℝ) - 3)) := by
                refine Finset.prod_congr rfl fun p hp => ?_
                rw [(hT0p p hp).primeFactors, Finset.prod_singleton]
              rw [hcongr]
              dsimp [split]
              exact (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
        _ = ∑ q ∈ M4.image split, (∏ p ∈ q.1, hFun p) * hFun q.2 :=
              (Finset.sum_image (f := fun q : Finset ℕ × ℕ => (∏ p ∈ q.1, hFun p) * hFun q.2) hsplit_inj).symm
        _ ≤ ∑ q ∈ SP.powerset ×ˢ SD, (∏ p ∈ q.1, hFun p) * hFun q.2 := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun q hq _ => ?_)
              · intro q hq; rcases Finset.mem_image.mp hq with ⟨n, hn, rfl⟩; exact hsplit_mem n hn
              · have hq1 := Finset.mem_product.mp hq
                have h1 : 0 ≤ ∏ p ∈ q.1, hFun p := Finset.prod_nonneg fun p hp => by
                  have hpSP := Finset.mem_powerset.mp hq1.1 hp
                  have hqp := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hpSP).1).1
                  have hp5 := (Finset.mem_filter.mp hpSP).2
                  dsimp [hFun]; rw [hqp.primeFactors, Finset.prod_singleton]
                  have hpR : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
                  exact (div_pos (by linarith) (by nlinarith)).le
                exact mul_nonneg h1 (hFun_pos_of_coprime_six (hSD_cop6 q.2 hq1.2)).le
    exact hprod_mul.trans (mul_le_mul_of_nonneg_right hf_ge hG_pos.le)
  -- Step 2: Combine with two-step squaring and harmonic lower bound
  let D1 := Nat.floor ((D : ℝ) ^ (1 / 4 : ℝ))
  have hD14_ge : Real.exp 6 ≤ (D : ℝ) ^ (1 / 4 : ℝ) := by
    have h := Real.rpow_le_rpow (Real.exp_pos 24).le hD (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    rw [← Real.exp_mul] at h
    norm_num at h; exact h
  have hD1_ge : (D : ℝ) ^ (1 / 4 : ℝ) / 2 ≤ (D1 : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((D : ℝ) ^ (1 / 4 : ℝ))
    have he6 : (2 : ℝ) ≤ (D : ℝ) ^ (1 / 4 : ℝ) := by
      have : (2 : ℝ) ≤ Real.exp 6 := by
        have := Real.add_one_le_exp (6 : ℝ); linarith
      linarith
    linarith
  have hD1_ge6 : 6 ≤ D1 := by
    have he6 : (12 : ℝ) ≤ (D : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : (2.7 : ℝ) ^ 6 ≤ Real.exp 6 := by
        calc (2.7 : ℝ) ^ 6 ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 6
        _ = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
      linarith [show (12 : ℝ) ≤ (2.7 : ℝ) ^ 6 by norm_num]
    have : (6 : ℝ) ≤ (D1 : ℝ) := by linarith
    exact_mod_cast this
  have hlog_D1 : (1 / 8 : ℝ) * Real.log (D : ℝ) ≤ Real.log ((D1 : ℝ) / 6) := by
    have h1 : (D : ℝ) ^ (1 / 8 : ℝ) ≤ (D1 : ℝ) / 6 := by
      have hpow : (D : ℝ) ^ (1 / 4 : ℝ) = (D : ℝ) ^ (1 / 8 : ℝ) * (D : ℝ) ^ (1 / 8 : ℝ) := by
        rw [← Real.rpow_add hD_pos]; norm_num
      have hge12 : (12 : ℝ) ≤ (D : ℝ) ^ (1 / 8 : ℝ) := by
        have h := Real.rpow_le_rpow (Real.exp_pos 24).le hD (show (0 : ℝ) ≤ 1 / 8 by norm_num)
        rw [← Real.exp_mul] at h; norm_num at h
        have h3 : (2.7 : ℝ) ^ 3 ≤ Real.exp 3 := by
          calc (2.7 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 3
          _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
        linarith [show (12 : ℝ) ≤ (2.7 : ℝ) ^ 3 by norm_num]
      nlinarith [Real.rpow_pos_of_pos hD_pos (1 / 8 : ℝ)]
    have h2 := Real.log_le_log (Real.rpow_pos_of_pos hD_pos (1 / 8 : ℝ)) h1
    rw [Real.log_rpow hD_pos] at h2
    linarith
  have hS1_ge : (Real.log (D : ℝ) / 96) ≤
      ∑ a ∈ (Finset.Icc 1 D1).filter (fun a => Squarefree a ∧ Nat.Coprime a 6), (1 : ℝ) / (a : ℝ) := by
    have hh := sqfree_coprime_six_harmonic_lower D1 hD1_ge6
    linarith
  have hS4_ge : (Real.log (D : ℝ)) ^ 4 / (4 * Real.exp 8 * (96 : ℝ) ^ 4) ≤
      ∑ n ∈ M4, (4 : ℝ) ^ n.primeFactors.card / (n : ℝ) := by
    have hsq4 := sqfree_two_step_squaring D
    have hp4 : (Real.log (D : ℝ) / 96) ^ 4 ≤
        (∑ a ∈ (Finset.Icc 1 D1).filter (fun a => Squarefree a ∧ Nat.Coprime a 6), (1 : ℝ) / (a : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (by linarith) hS1_ge 4
    rw [div_pow] at hp4
    rw [div_le_iff₀ (by positivity)]
    have : (Real.log (D : ℝ)) ^ 4 / (96 : ℝ) ^ 4 ≤
        4 * Real.exp 8 * ∑ n ∈ M4, (4 : ℝ) ^ n.primeFactors.card / (n : ℝ) := hp4.trans hsq4
    have hmul := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ (96 : ℝ) ^ 4 by positivity)
    field_simp at hmul
    linarith
  have hcomb : (Real.log (D : ℝ)) ^ 4 / (4 * Real.exp 8 * (96 : ℝ) ^ 4) ≤ fSing P * G :=
    hS4_ge.trans hfG_ge
  rw [div_le_div_iff₀ hG_pos (by positivity)]
  have hmul := mul_le_mul_of_nonneg_right hcomb (show (0 : ℝ) ≤ 4 * Real.exp 8 * (96 : ℝ) ^ 4 by positivity)
  rw [div_mul_cancel₀ _ (by positivity)] at hmul
  linarith

/-! ### Part 5: Averaging the singular series over 1 ≤ a < b ≤ √Z -/

lemma fSing_mul_le (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) :
    fSing (m * n) ≤ fSing m * fSing n := by
  dsimp [fSing]
  rw [Nat.primeFactors_mul hm hn, Finset.filter_union]
  have hsub : (m.primeFactors.filter (fun p => 5 ≤ p)) ∪ (n.primeFactors.filter (fun p => 5 ≤ p)) =
      (m.primeFactors.filter (fun p => 5 ≤ p)) ∪
      ((n.primeFactors.filter (fun p => 5 ≤ p)) \ (m.primeFactors.filter (fun p => 5 ≤ p))) :=
    (Finset.union_sdiff_self_eq_union).symm
  rw [hsub, Finset.prod_union disjoint_sdiff_self_right]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun p _ => by positivity)
  refine real_prod_le_prod_of_subset_of_one_le Finset.sdiff_subset (fun p _ _ => ?_)
    (fun _ _ => by positivity)
  have : (0 : ℝ) ≤ 11 / (p : ℝ) := by positivity
  linarith

lemma fSing_six_eq_one : fSing 6 = 1 := by
  dsimp [fSing]
  have hemp : (6 : ℕ).primeFactors.filter (fun p => 5 ≤ p) = ∅ := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.notMem_empty, iff_false]
    rintro ⟨⟨hp, hdvd, _⟩, hp5⟩
    have hle : p ≤ 6 := Nat.le_of_dvd (by norm_num) hdvd
    interval_cases p
    · exact absurd hdvd (by decide)
    · exact absurd hp (by decide)
  rw [hemp]; simp

lemma fSing_le_self (n : ℕ) (hn : 1 ≤ n) : fSing n ≤ (n : ℝ) := by
  dsimp [fSing]
  have h1 : (∏ p ∈ n.primeFactors.filter (fun p => 5 ≤ p), (1 + 11 / (p : ℝ))) ≤
      ∏ p ∈ n.primeFactors.filter (fun p => 5 ≤ p), (p : ℝ) := by
    refine real_prod_le_prod (n.primeFactors.filter (fun p => 5 ≤ p)) (fun _ _ => by positivity) (fun p hp => ?_)
    have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
    have hdiv : 11 / (p : ℝ) ≤ 11 / 5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp5
    linarith
  have h2 : (∏ p ∈ n.primeFactors.filter (fun p => 5 ≤ p), (p : ℝ)) ≤ (n : ℝ) := by
    have hdvd : (∏ p ∈ n.primeFactors.filter (fun p => 5 ≤ p), p) ∣ n := by
      have hfac := Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0)
      rw [Finsupp.prod, Nat.support_factorization] at hfac
      conv_rhs => rw [← hfac]
      refine (Finset.prod_dvd_prod_of_subset (n.primeFactors.filter (fun p => 5 ≤ p))
        n.primeFactors (fun p => p) (Finset.filter_subset _ _)).trans ?_
      refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
      have hge1 : 1 ≤ n.factorization p :=
        Nat.Prime.factorization_pos_of_dvd (Nat.mem_primeFactors.mp hp).1 (by omega) (Nat.mem_primeFactors.mp hp).2.1
      simpa using pow_dvd_pow p hge1
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd (by omega) hdvd
  exact h1.trans h2

lemma sum_fSing_div_le (X : ℕ) :
    (∑ b ∈ Finset.Icc 1 X, fSing b / (b : ℝ)) ≤ Real.exp 22 * (Real.log ((X + 1 : ℕ) : ℝ) + 1) := by
  -- Expand fSing b = ∑_{d | b, sqfree, (d,6)=1} 11^ω(d) / d
  let SX := (Finset.Icc 1 X).filter Squarefree
  have hf_exp : ∀ b ∈ Finset.Icc 1 X,
      fSing b ≤ ∑ d ∈ SX.filter (fun d => d ∣ b), (11 : ℝ) ^ d.primeFactors.card / (d : ℝ) := by
    intro b hb
    have hb1 := (Finset.mem_Icc.mp hb).1
    have hbX := (Finset.mem_Icc.mp hb).2
    dsimp [fSing]
    rw [Finset.prod_one_add]
    let Sb := b.primeFactors.filter (fun p => 5 ≤ p)
    have hSb_p : ∀ p ∈ Sb, Nat.Prime p := fun p hp => (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1
    have hinj : Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p) (Sb.powerset : Set (Finset ℕ)) := by
      intro T1 hT1 T2 hT2 heq
      have h1 := primeFactors_prod_prime_finset T1 (fun p hp => hSb_p p (Finset.mem_powerset.mp hT1 hp))
      have h2 := primeFactors_prod_prime_finset T2 (fun p hp => hSb_p p (Finset.mem_powerset.mp hT2 hp))
      dsimp only at heq
      rw [← h1, ← h2, heq]
    have hval : ∀ T ∈ Sb.powerset,
        (∏ p ∈ T, (11 / (p : ℝ))) = (11 : ℝ) ^ (∏ p ∈ T, p).primeFactors.card / ((∏ p ∈ T, p : ℕ) : ℝ) := by
      intro T hT
      have hTp : ∀ p ∈ T, Nat.Prime p := fun p hp => hSb_p p (Finset.mem_powerset.mp hT hp)
      rw [Finset.prod_div_distrib, Finset.prod_const, primeFactors_prod_prime_finset T hTp, Nat.cast_prod]
    rw [Finset.sum_congr rfl hval,
      ← Finset.sum_image (f := fun d : ℕ => (11 : ℝ) ^ d.primeFactors.card / (d : ℝ)) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨T, hT, rfl⟩
    have hTp : ∀ p ∈ T, Nat.Prime p := fun p hp => hSb_p p (Finset.mem_powerset.mp hT hp)
    have hd_sq : Squarefree (∏ p ∈ T, p) := squarefree_of_prod_prime_finset T hTp
    have hd_dvd : (∏ p ∈ T, p) ∣ b := by
      have hfac := Nat.prod_factorization_pow_eq_self (by omega : b ≠ 0)
      rw [Finsupp.prod, Nat.support_factorization] at hfac
      rw [← hfac]
      have hsub : T ⊆ b.primeFactors := (Finset.mem_powerset.mp hT).trans (Finset.filter_subset _ _)
      refine (Finset.prod_dvd_prod_of_subset T b.primeFactors (fun p => p) hsub).trans ?_
      refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
      have hge1 : 1 ≤ b.factorization p :=
        Nat.Prime.factorization_pos_of_dvd (Nat.mem_primeFactors.mp hp).1 (by omega) (Nat.mem_primeFactors.mp hp).2.1
      simpa using pow_dvd_pow p hge1
    have hd_pos : 1 ≤ ∏ p ∈ T, p := Nat.pos_of_ne_zero hd_sq.ne_zero
    have hd_le : (∏ p ∈ T, p) ≤ X := (Nat.le_of_dvd (by omega) hd_dvd).trans hbX
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩, hd_sq⟩, hd_dvd⟩
  have hharm_clean : (∑ k ∈ Finset.Icc 1 X, (1 : ℝ) / (k : ℝ)) ≤ Real.log ((X + 1 : ℕ) : ℝ) + 1 := by
    have haux : ∀ n : ℕ, 1 ≤ n → (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ)) ≤ Real.log (n : ℝ) + 1 := by
      intro n hn
      induction n with
      | zero => omega
      | succ m ihm =>
        by_cases hm : m = 0
        · subst hm; simp
        · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
          have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit, Finset.sum_insert (by simp)]
          have h1 : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log ((m : ℕ) : ℝ) := by
            have hlt := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (m : ℝ) / ((m + 1 : ℕ) : ℝ) by positivity)
            rw [Real.log_div (by positivity) (by positivity)] at hlt
            have h2 : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) := by
              push_cast; field_simp; ring
            linarith
          linarith [ihm hm1]
    by_cases hX0 : X = 0
    · subst hX0; simp
    · have h := haux X (Nat.one_le_iff_ne_zero.mpr hX0)
      have hmono : Real.log (X : ℝ) ≤ Real.log ((X + 1 : ℕ) : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr (Nat.one_le_iff_ne_zero.mpr hX0))
          (by exact_mod_cast (by omega : X ≤ X + 1))
      linarith
  calc
    (∑ b ∈ Finset.Icc 1 X, fSing b / (b : ℝ))
        ≤ ∑ b ∈ Finset.Icc 1 X,
            (∑ d ∈ SX.filter (fun d => d ∣ b), (11 : ℝ) ^ d.primeFactors.card / (d : ℝ)) / (b : ℝ) :=
            Finset.sum_le_sum fun b hb => div_le_div_of_nonneg_right (hf_exp b hb) (Nat.cast_nonneg b)
    _ = ∑ d ∈ SX, ((11 : ℝ) ^ d.primeFactors.card / (d : ℝ)) *
          ∑ b ∈ (Finset.Icc 1 X).filter (fun b => d ∣ b), (1 : ℝ) / (b : ℝ) := by
            have h1 : ∀ b ∈ Finset.Icc 1 X,
                (∑ d ∈ SX.filter (fun d => d ∣ b), (11 : ℝ) ^ d.primeFactors.card / (d : ℝ)) / (b : ℝ) =
                  ∑ d ∈ SX, if d ∣ b then ((11 : ℝ) ^ d.primeFactors.card / (d : ℝ)) * ((1 : ℝ) / (b : ℝ)) else 0 := by
              intro b _
              rw [Finset.sum_div, Finset.sum_filter]
              refine Finset.sum_congr rfl fun d _ => by split_ifs <;> ring
            rw [Finset.sum_congr rfl h1, Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.mul_sum, Finset.sum_filter]
    _ ≤ ∑ d ∈ SX, ((11 : ℝ) ^ d.primeFactors.card / ((d : ℝ) ^ 2)) *
          ∑ k ∈ Finset.Icc 1 X, (1 : ℝ) / (k : ℝ) := by
            refine Finset.sum_le_sum fun d hd => ?_
            have hd_pos : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
            have hmul_sum : (∑ b ∈ (Finset.Icc 1 X).filter (fun b => d ∣ b), (1 : ℝ) / (b : ℝ)) ≤
                (1 / (d : ℝ)) * ∑ k ∈ Finset.Icc 1 X, (1 : ℝ) / (k : ℝ) := by
              rw [Finset.mul_sum]
              have hinj : Set.InjOn (fun b : ℕ => b / d) (((Finset.Icc 1 X).filter (fun b => d ∣ b)) : Set ℕ) := by
                intro b1 hb1 b2 hb2 heq
                have e1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hb1).2
                have e2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hb2).2
                dsimp only at heq
                rw [← e1, ← e2, heq]
              calc
                (∑ b ∈ (Finset.Icc 1 X).filter (fun b => d ∣ b), (1 : ℝ) / (b : ℝ))
                    = ∑ b ∈ (Finset.Icc 1 X).filter (fun b => d ∣ b), (1 / (d : ℝ)) * ((1 : ℝ) / ((b / d : ℕ) : ℝ)) := by
                        refine Finset.sum_congr rfl fun b hb => ?_
                        have heq : ((b : ℕ) : ℝ) = (d : ℝ) * ((b / d : ℕ) : ℝ) := by
                          exact_mod_cast (Nat.mul_div_cancel' (Finset.mem_filter.mp hb).2).symm
                        rw [heq]; ring
                _ = ∑ k ∈ ((Finset.Icc 1 X).filter (fun b => d ∣ b)).image (fun b => b / d),
                      (1 / (d : ℝ)) * ((1 : ℝ) / (k : ℝ)) :=
                      (Finset.sum_image (f := fun k : ℕ => (1 / (d : ℝ)) * ((1 : ℝ) / (k : ℝ))) hinj).symm
                _ ≤ ∑ k ∈ Finset.Icc 1 X, (1 / (d : ℝ)) * ((1 : ℝ) / (k : ℝ)) := by
                      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
                      intro k hk
                      rcases Finset.mem_image.mp hk with ⟨b, hb, rfl⟩
                      have hb1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
                      have hbd := (Finset.mem_filter.mp hb).2
                      exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hbd) (by omega),
                        (Nat.div_le_self b d).trans hb1.2⟩
            have hstep := mul_le_mul_of_nonneg_left hmul_sum (show (0 : ℝ) ≤ (11 : ℝ) ^ d.primeFactors.card / (d : ℝ) by positivity)
            linarith [show ((11 : ℝ) ^ d.primeFactors.card / (d : ℝ)) *
                ((1 / (d : ℝ)) * ∑ k ∈ Finset.Icc 1 X, (1 : ℝ) / (k : ℝ)) =
                ((11 : ℝ) ^ d.primeFactors.card / ((d : ℝ) ^ 2)) *
                ∑ k ∈ Finset.Icc 1 X, (1 : ℝ) / (k : ℝ) by ring]
    _ = (∑ d ∈ SX, (11 : ℝ) ^ d.primeFactors.card / ((d : ℝ) ^ 2)) *
          ∑ k ∈ Finset.Icc 1 X, (1 : ℝ) / (k : ℝ) := (Finset.sum_mul _ _ _).symm
    _ ≤ Real.exp 22 * (Real.log ((X + 1 : ℕ) : ℝ) + 1) := by
          have h11 := sum_sqfree_pow_omega_div_sq_le 11 (by norm_num) X
          norm_num at h11
          exact mul_le_mul h11 hharm_clean (Finset.sum_nonneg fun _ _ => by positivity) (Real.exp_pos 22).le

lemma card_quad_roots_zmod_sqfree {b d : ℕ} [NeZero d] (hd : Squarefree d) (_hcop : Nat.Coprime d b) :
    (Finset.univ.filter (fun u : ZMod d => u ^ 2 + (b : ZMod d) ^ 2 = 0)).card ≤
      2 ^ d.primeFactors.card := by
  have haux : ∀ T : Finset ℕ, (∀ q ∈ T, Nat.Prime q) →
      ∀ (M : ℕ) [NeZero M], (∏ q ∈ T, q) = M →
        (Finset.univ.filter (fun u : ZMod M => u ^ 2 + (b : ZMod M) ^ 2 = 0)).card ≤ 2 ^ T.card := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _ M _ hprod
      have hM1 : M = 1 := by simpa using hprod.symm
      subst hM1
      calc (Finset.univ.filter (fun u : ZMod 1 => u ^ 2 + (b : ZMod 1) ^ 2 = 0)).card
          ≤ (Finset.univ : Finset (ZMod 1)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = 1 := by simp
      _ = 2 ^ (∅ : Finset ℕ).card := by simp
    | insert q s hqs ih =>
      intro hT_p M _ hprod
      rw [Finset.prod_insert hqs] at hprod
      have hqp : Nat.Prime q := hT_p q (Finset.mem_insert_self q s)
      have hsp : ∀ p ∈ s, Nat.Prime p := fun p hp => hT_p p (Finset.mem_insert_of_mem hp)
      let K := ∏ p ∈ s, p
      have hK_pos : 0 < K := Finset.prod_pos fun p hp => (hsp p hp).pos
      have hqK : Nat.Coprime q K :=
        Nat.Coprime.prod_right fun p hp => (Nat.coprime_primes hqp (hsp p hp)).mpr (fun h => hqs (h ▸ hp))
      have hM_eq : M = q * K := hprod.symm
      subst hM_eq
      have : NeZero q := ⟨hqp.ne_zero⟩
      have : NeZero K := ⟨hK_pos.ne'⟩
      have : NeZero (q * K) := ⟨(Nat.mul_pos hqp.pos hK_pos).ne'⟩
      let e := ZMod.chineseRemainder hqK
      have hmul : (Finset.univ.filter (fun u : ZMod (q * K) => u ^ 2 + (b : ZMod (q * K)) ^ 2 = 0)).card =
          (Finset.univ.filter (fun u : ZMod q => u ^ 2 + (b : ZMod q) ^ 2 = 0)).card *
          (Finset.univ.filter (fun u : ZMod K => u ^ 2 + (b : ZMod K) ^ 2 = 0)).card := by
        rw [← Finset.card_product]
        refine Finset.card_bij (fun u _ => e u) ?_ ?_ ?_
        · intro u hu
          have h0 := (Finset.mem_filter.mp hu).2
          have he0 : e (u ^ 2 + (b : ZMod (q * K)) ^ 2) = 0 := by rw [h0, map_zero]
          have h1 : (e u).1 ^ 2 + (b : ZMod q) ^ 2 = 0 := by
            have := congr_arg Prod.fst he0
            simpa [map_add, map_pow, map_natCast] using this
          have h2 : (e u).2 ^ 2 + (b : ZMod K) ^ 2 = 0 := by
            have := congr_arg Prod.snd he0
            simpa [map_add, map_pow, map_natCast] using this
          exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
        · intro u1 _ u2 _ h; exact e.injective h
        · intro p hp
          refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
          have hm := Finset.mem_product.mp hp
          have h1 := (Finset.mem_filter.mp hm.1).2
          have h2 := (Finset.mem_filter.mp hm.2).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.injective ?_⟩
          rw [map_zero]
          apply Prod.ext
          · simpa [map_add, map_pow, map_natCast] using h1
          · simpa [map_add, map_pow, map_natCast] using h2
      have hq_le2 : (Finset.univ.filter (fun u : ZMod q => u ^ 2 + (b : ZMod q) ^ 2 = 0)).card ≤ 2 := by
        have : Fact q.Prime := ⟨hqp⟩
        by_cases hne : (Finset.univ.filter (fun u : ZMod q => u ^ 2 + (b : ZMod q) ^ 2 = 0)).Nonempty
        · rcases hne with ⟨u0, hu0⟩
          have h0 := (Finset.mem_filter.mp hu0).2
          have hsub : Finset.univ.filter (fun u : ZMod q => u ^ 2 + (b : ZMod q) ^ 2 = 0) ⊆ {u0, -u0} := by
            intro u hu
            have h1 := (Finset.mem_filter.mp hu).2
            have hdiff : (u - u0) * (u + u0) = 0 := by linear_combination h1 - h0
            rcases mul_eq_zero.mp hdiff with hL | hR
            · exact Finset.mem_insert.mpr (Or.inl (sub_eq_zero.mp hL))
            · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (eq_neg_of_add_eq_zero_left hR)))
          exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
      rw [hmul, Finset.card_insert_of_notMem hqs]
      calc
        _ ≤ 2 * 2 ^ s.card := Nat.mul_le_mul hq_le2 (ih hsp K rfl)
        _ = 2 ^ (s.card + 1) := by rw [pow_succ, Nat.mul_comm]
  exact haux d.primeFactors (fun q hq => (Nat.mem_primeFactors.mp hq).1) d (prod_primeFactors_of_squarefree hd)

lemma avg_singular_over_a {b : ℕ} (hb : Real.exp 20 ≤ (b : ℝ)) :
    (∑ a ∈ (Finset.Ico 1 b).filter (fun a => Nat.Coprime a b),
      fSing a * fSing (b - a) * fSing (b + a) * fSing (b ^ 2 + a ^ 2)) ≤
      (4 * Real.exp 660 * (2 * Real.exp 2080 + 3 * Real.exp 1040)) * (b : ℝ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith [Real.exp_pos 20]
  have hlogb_ge : 20 ≤ Real.log (b : ℝ) := by
    calc (20 : ℝ) = Real.log (Real.exp 20) := (Real.log_exp 20).symm
    _ ≤ Real.log (b : ℝ) := Real.log_le_log (Real.exp_pos 20) hb
  let T : ℕ := Nat.floor ((1 / 4 : ℝ) * Real.log (b : ℝ))
  have hT_ge5 : 5 ≤ T := by
    have : (5 : ℝ) ≤ (1 / 4 : ℝ) * Real.log (b : ℝ) := by linarith
    exact Nat.le_floor this
  have hT_ge_log : (1 / 5 : ℝ) * Real.log (b : ℝ) ≤ (T : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((1 / 4 : ℝ) * Real.log (b : ℝ))
    linarith
  have hprim_le : (primorial T : ℝ) ≤ (b : ℝ) := by
    have h1 : (primorial T : ℝ) ≤ (4 : ℝ) ^ T := by exact_mod_cast primorial_le_four_pow T
    have hT_le : (T : ℝ) ≤ (1 / 4 : ℝ) * Real.log (b : ℝ) := Nat.floor_le (by linarith)
    have h4 : (4 : ℝ) ^ T ≤ (b : ℝ) := by
      have hlog4 : Real.log 4 ≤ 4 := by
        have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num); linarith
      have hprod : (T : ℝ) * Real.log 4 ≤ Real.log (b : ℝ) := by
        nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)]
      calc (4 : ℝ) ^ T = Real.exp ((T : ℝ) * Real.log 4) := by
            rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 4), Real.rpow_natCast]
      _ ≤ Real.exp (Real.log (b : ℝ)) := Real.exp_le_exp.mpr hprod
      _ = (b : ℝ) := Real.exp_log hb_pos
    exact h1.trans h4
  -- Define truncated fSing_T
  let fT : ℕ → ℝ := fun n => ∏ p ∈ n.primeFactors.filter (fun p => 5 ≤ p ∧ p ≤ T), (1 + 11 / (p : ℝ))
  have hf_le_fT : ∀ n : ℕ, 1 ≤ n → n ≤ 2 * b ^ 2 → fSing n ≤ Real.exp 165 * fT n := by
    intro n hn1 hnle
    dsimp [fSing, fT]
    have hsplit : n.primeFactors.filter (fun p => 5 ≤ p) =
        (n.primeFactors.filter (fun p => 5 ≤ p ∧ p ≤ T)) ∪
        (n.primeFactors.filter (fun p => 5 ≤ p ∧ T < p)) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_union]
      have : p ≤ T ∨ T < p := le_or_gt p T; tauto
    have hdisj : Disjoint (n.primeFactors.filter (fun p => 5 ≤ p ∧ p ≤ T))
        (n.primeFactors.filter (fun p => 5 ≤ p ∧ T < p)) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2.2; omega
    rw [hsplit, Finset.prod_union hdisj, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => by positivity)
    let Shi := n.primeFactors.filter (fun p => 5 ≤ p ∧ T < p)
    have hcard_hi : (Shi.card : ℝ) ≤ 15 * (T : ℝ) := by
      have hpow : (T : ℝ) ^ Shi.card ≤ (n : ℝ) := by
        have h1 : (∏ _p ∈ Shi, (T : ℝ)) ≤ ∏ p ∈ Shi, (p : ℝ) :=
          real_prod_le_prod Shi (fun _ _ => by positivity) (fun p hp => by
            exact_mod_cast (Finset.mem_filter.mp hp).2.2.le)
        rw [Finset.prod_const] at h1
        have h2 : (∏ p ∈ Shi, (p : ℝ)) ≤ (n : ℝ) := by
          have hdvd : (∏ p ∈ Shi, p) ∣ n := by
            have hfac := Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0)
            rw [Finsupp.prod, Nat.support_factorization] at hfac
            rw [← hfac]
            refine (Finset.prod_dvd_prod_of_subset Shi n.primeFactors (fun p => p) (Finset.filter_subset _ _)).trans ?_
            refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
            have hge1 := Nat.Prime.factorization_pos_of_dvd (Nat.mem_primeFactors.mp hp).1 (by omega) (Nat.mem_primeFactors.mp hp).2.1
            simpa using pow_dvd_pow p hge1
          rw [← Nat.cast_prod]
          exact_mod_cast Nat.le_of_dvd (by omega) hdvd
        exact h1.trans h2
      have hlogT : 1 ≤ Real.log (T : ℝ) := by
        have h5 : Real.exp 1 ≤ (T : ℝ) := by
          have := Real.exp_one_lt_d9
          have hT5R : (5 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_ge5
          linarith
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (T : ℝ) := Real.log_le_log (Real.exp_pos 1) h5
      have hn_le_b3 : (n : ℝ) ≤ (b : ℝ) ^ 3 := by
        have h2b : (2 : ℝ) ≤ (b : ℝ) := by
          have : (2 : ℝ) ≤ Real.exp 20 := by linarith [Real.add_one_le_exp (20 : ℝ)]
          linarith
        have hleR : (n : ℝ) ≤ 2 * (b : ℝ) ^ 2 := by exact_mod_cast hnle
        nlinarith [sq_nonneg (b : ℝ)]
      have hlog_pow := Real.log_le_log (pow_pos (by exact_mod_cast (by omega : 0 < T)) Shi.card) (hpow.trans hn_le_b3)
      rw [Real.log_pow, Real.log_pow] at hlog_pow
      norm_num at hlog_pow
      have h1 : (Shi.card : ℝ) * 1 ≤ (Shi.card : ℝ) * Real.log (T : ℝ) :=
        mul_le_mul_of_nonneg_left hlogT (Nat.cast_nonneg _)
      linarith
    have hprod_exp : (∏ p ∈ Shi, (1 + 11 / (p : ℝ))) ≤ Real.exp (11 * (Shi.card : ℝ) / (T : ℝ)) := by
      have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
      calc
        (∏ p ∈ Shi, (1 + 11 / (p : ℝ)))
            ≤ ∏ _p ∈ Shi, Real.exp (11 / (T : ℝ)) := by
                refine real_prod_le_prod Shi (fun _ _ => by positivity) (fun p hp => ?_)
                have hpT : (T : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.2.le
                have hdiv : 11 / (p : ℝ) ≤ 11 / (T : ℝ) := div_le_div_of_nonneg_left (by norm_num) hTpos hpT
                linarith [Real.add_one_le_exp (11 / (T : ℝ))]
        _ = Real.exp (∑ _p ∈ Shi, 11 / (T : ℝ)) := (Real.exp_sum _ _).symm
        _ = Real.exp (11 * (Shi.card : ℝ) / (T : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]; congr 1; ring
    have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
    have hrat : 11 * (Shi.card : ℝ) / (T : ℝ) ≤ 165 := by
      rw [div_le_iff₀ hTpos]; linarith
    exact hprod_exp.trans (Real.exp_le_exp.mpr hrat)
  -- Expand fT n ^ 4 ≤ ∑_{d | n, d ∈ DT} 520^ω(d) / d where DT = sqfree d ≤ b with (d, 6) = 1
  let DT := (Finset.Icc 1 b).filter (fun d => Squarefree d ∧ Nat.Coprime d 6)
  have hfT4_le : ∀ n : ℕ, 1 ≤ n →
      (fT n) ^ 4 ≤ ∑ d ∈ DT.filter (fun d => d ∣ n), (520 : ℝ) ^ d.primeFactors.card / (d : ℝ) := by
    intro n hn1
    dsimp [fT]
    rw [← Finset.prod_pow]
    let Sn := n.primeFactors.filter (fun p => 5 ≤ p ∧ p ≤ T)
    have hSn_p : ∀ p ∈ Sn, Nat.Prime p := fun p hp => (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1
    have h4_le : (∏ p ∈ Sn, (1 + 11 / (p : ℝ)) ^ 4) ≤ ∏ p ∈ Sn, (1 + 520 / (p : ℝ)) := by
      refine real_prod_le_prod Sn (fun _ _ => by positivity) (fun p hp => ?_)
      have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.1
      have hpinv : (1 : ℝ) / (p : ℝ) ≤ 1 / 5 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hp5
      set x := (1 : ℝ) / (p : ℝ)
      have hx0 : 0 ≤ x := by positivity
      have hexp : (1 + 11 * x) ^ 4 = 1 + x * (44 + 726 * x + 5324 * x ^ 2 + 14641 * x ^ 3) := by ring
      have h1 : (1 + 11 / (p : ℝ)) ^ 4 = (1 + 11 * x) ^ 4 := by dsimp [x]; ring
      have h2 : 1 + 520 / (p : ℝ) = 1 + 520 * x := by dsimp [x]; ring
      rw [h1, h2, hexp]
      have hx2 : x ^ 2 ≤ (1 / 5) ^ 2 := by nlinarith
      have hx3 : x ^ 3 ≤ (1 / 5) ^ 3 := by nlinarith
      nlinarith
    refine h4_le.trans ?_
    rw [Finset.prod_one_add]
    have hinj : Set.InjOn (fun U : Finset ℕ => ∏ p ∈ U, p) (Sn.powerset : Set (Finset ℕ)) := by
      intro U1 hU1 U2 hU2 heq
      have h1 := primeFactors_prod_prime_finset U1 (fun p hp => hSn_p p (Finset.mem_powerset.mp hU1 hp))
      have h2 := primeFactors_prod_prime_finset U2 (fun p hp => hSn_p p (Finset.mem_powerset.mp hU2 hp))
      dsimp only at heq
      rw [← h1, ← h2, heq]
    have hval : ∀ U ∈ Sn.powerset,
        (∏ p ∈ U, (520 / (p : ℝ))) = (520 : ℝ) ^ (∏ p ∈ U, p).primeFactors.card / ((∏ p ∈ U, p : ℕ) : ℝ) := by
      intro U hU
      have hUp : ∀ p ∈ U, Nat.Prime p := fun p hp => hSn_p p (Finset.mem_powerset.mp hU hp)
      rw [Finset.prod_div_distrib, Finset.prod_const, primeFactors_prod_prime_finset U hUp, Nat.cast_prod]
    rw [Finset.sum_congr rfl hval,
      ← Finset.sum_image (f := fun d : ℕ => (520 : ℝ) ^ d.primeFactors.card / (d : ℝ)) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨U, hU, rfl⟩
    have hUp : ∀ p ∈ U, Nat.Prime p := fun p hp => hSn_p p (Finset.mem_powerset.mp hU hp)
    have hd_sq : Squarefree (∏ p ∈ U, p) := squarefree_of_prod_prime_finset U hUp
    have hd_pos : 1 ≤ ∏ p ∈ U, p := Nat.pos_of_ne_zero hd_sq.ne_zero
    have hd_le_prim : (∏ p ∈ U, p) ≤ primorial T := by
      have hdvd : (∏ p ∈ U, p) ∣ primorial T := by
        rw [primorial]
        refine Finset.prod_dvd_prod_of_subset U _ (fun p => p) ?_
        intro p hp
        have hpSn := Finset.mem_powerset.mp hU hp
        have hpT := (Finset.mem_filter.mp hpSn).2.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hUp p hp⟩
      exact Nat.le_of_dvd (primorial_pos T) hdvd
    have hd_le_b : (∏ p ∈ U, p) ≤ b := by
      have h1 : ((∏ p ∈ U, p : ℕ) : ℝ) ≤ (primorial T : ℝ) := by exact_mod_cast hd_le_prim
      have hR : ((∏ p ∈ U, p : ℕ) : ℝ) ≤ (b : ℝ) := h1.trans hprim_le
      exact_mod_cast hR
    have hd_cop6 : Nat.Coprime (∏ p ∈ U, p) 6 := by
      refine Nat.Coprime.prod_left fun p hp => ?_
      have hp5 := (Finset.mem_filter.mp (Finset.mem_powerset.mp hU hp)).2.1
      have hqp := hUp p hp
      refine (hqp.coprime_iff_not_dvd).mpr ?_
      intro hdvd
      have hle : p ≤ 6 := Nat.le_of_dvd (by norm_num) hdvd
      interval_cases p
      · exact absurd hdvd (by decide)
      · exact absurd hqp (by decide)
    have hd_dvd_n : (∏ p ∈ U, p) ∣ n := by
      have hfac := Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0)
      rw [Finsupp.prod, Nat.support_factorization] at hfac
      rw [← hfac]
      have hsub : U ⊆ n.primeFactors := (Finset.mem_powerset.mp hU).trans (Finset.filter_subset _ _)
      refine (Finset.prod_dvd_prod_of_subset U n.primeFactors (fun p => p) hsub).trans ?_
      refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
      have hge1 := Nat.Prime.factorization_pos_of_dvd (Nat.mem_primeFactors.mp hp).1 (by omega) (Nat.mem_primeFactors.mp hp).2.1
      simpa using pow_dvd_pow p hge1
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hd_le_b⟩, hd_sq, hd_cop6⟩, hd_dvd_n⟩
  -- Bound the 4 sums over A := (Ico 1 b).filter (Coprime · b)
  let A := (Finset.Ico 1 b).filter (fun a => Nat.Coprime a b)
  -- Clean exact hlin_cnt using qmin
  have hlin_cnt' : ∀ (u0 d : ℕ), 1 ≤ d → d ≤ b →
      (((Finset.Ico u0 (u0 + b)).filter (fun u => d ∣ u)).card : ℝ) ≤ 2 * (b : ℝ) / (d : ℝ) := by
    intro u0 d hd1 hdb
    have hd_pos : 0 < d := by omega
    let qmin := (u0 + d - 1) / d
    have hqmin_ge : u0 ≤ qmin * d := by
      dsimp [qmin]
      have h := Nat.lt_mul_div_succ (u0 + d - 1) hd_pos
      rw [mul_comm] at h
      have hmul : ((u0 + d - 1) / d + 1) * d = (u0 + d - 1) / d * d + d := by ring
      omega
    have hnat : ((Finset.Ico u0 (u0 + b)).filter (fun u => d ∣ u)).card ≤ b / d + 1 := by
      let S := (Finset.Ico u0 (u0 + b)).filter (fun u => d ∣ u)
      have hinj : Set.InjOn (fun u => u / d - qmin) (S : Set ℕ) := by
        intro u1 hu1 u2 hu2 heq
        have h1 := Finset.mem_filter.mp hu1
        have h2 := Finset.mem_filter.mp hu2
        have hu1_lo := (Finset.mem_Ico.mp h1.1).1
        have hu2_lo := (Finset.mem_Ico.mp h2.1).1
        have hq1 : qmin ≤ u1 / d := by
          have hmul : qmin * d < (u1 / d + 1) * d := by
            have e1 := Nat.mul_div_cancel' h1.2
            have hle := Nat.div_mul_le_self (u0 + d - 1) d
            have hadd : (u1 / d + 1) * d = d * (u1 / d) + d := by ring
            dsimp [qmin]; omega
          have := Nat.lt_of_mul_lt_mul_right hmul; omega
        have hq2 : qmin ≤ u2 / d := by
          have hmul : qmin * d < (u2 / d + 1) * d := by
            have e2 := Nat.mul_div_cancel' h2.2
            have hle := Nat.div_mul_le_self (u0 + d - 1) d
            have hadd : (u2 / d + 1) * d = d * (u2 / d) + d := by ring
            dsimp [qmin]; omega
          have := Nat.lt_of_mul_lt_mul_right hmul; omega
        dsimp only at heq
        have hdiv : u1 / d = u2 / d := by omega
        have e1 := Nat.mul_div_cancel' h1.2
        have e2 := Nat.mul_div_cancel' h2.2
        rw [← e1, ← e2, hdiv]
      have hsub : S.image (fun u => u / d - qmin) ⊆ Finset.range (b / d + 1) := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨u, hu, rfl⟩
        have h1 := Finset.mem_filter.mp hu
        have hu_hi := (Finset.mem_Ico.mp h1.1).2
        rw [Finset.mem_range]
        have hmul : (u / d - qmin) * d < b := by
          have e1 : (u / d) * d = u := by rw [mul_comm]; exact Nat.mul_div_cancel' h1.2
          by_cases hle : qmin ≤ u / d
          · rw [Nat.sub_mul]; omega
          · rw [Nat.sub_eq_zero_of_le (by omega), zero_mul]; omega
        have hlt : u / d - qmin ≤ b / d := by
          have h1 := Nat.lt_mul_div_succ b hd_pos
          have h2 : (u / d - qmin) * d < (b / d + 1) * d := by rw [mul_comm] at h1; omega
          have := Nat.lt_of_mul_lt_mul_right h2; omega
        omega
      calc S.card = (S.image (fun u => u / d - qmin)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (b / d + 1)).card := Finset.card_le_card hsub
      _ = b / d + 1 := Finset.card_range _
    have hnatR : (((Finset.Ico u0 (u0 + b)).filter (fun u => d ∣ u)).card : ℝ) ≤ (b / d : ℕ) + 1 := by
      exact_mod_cast hnat
    have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
    have hdiv : ((b / d : ℕ) : ℝ) ≤ (b : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ hdR]; exact_mod_cast Nat.div_mul_le_self b d
    have h1le : (1 : ℝ) ≤ (b : ℝ) / (d : ℝ) := (one_le_div hdR).mpr (by exact_mod_cast hdb)
    linarith [show (b : ℝ) / (d : ℝ) + (b : ℝ) / (d : ℝ) = 2 * (b : ℝ) / (d : ℝ) by ring]
  -- Count solutions to d | b^2 + a^2 in A when d ∈ DT and Nat.Coprime d b
  have hquad_cnt : ∀ d ∈ DT,
      ((A.filter (fun a => d ∣ b ^ 2 + a ^ 2)).card : ℝ) ≤
        2 * (b : ℝ) / (d : ℝ) * (2 : ℝ) ^ d.primeFactors.card := by
    intro d hd
    have hd1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have hdb := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
    have hdsq := (Finset.mem_filter.mp hd).2.1
    by_cases hcop : Nat.Coprime d b
    · have hd_pos : 0 < d := by omega
      have : NeZero d := ⟨hd_pos.ne'⟩
      let qB := b / d + 1
      have hsub_block : A.filter (fun a => d ∣ b ^ 2 + a ^ 2) ⊆
          (Finset.range qB).biUnion fun i =>
            (Finset.Ico (1 + i * d) (1 + (i + 1) * d)).filter (fun a => d ∣ b ^ 2 + a ^ 2) := by
        intro a ha
        have haA := (Finset.mem_filter.mp ha).1
        have ha_dvd := (Finset.mem_filter.mp ha).2
        have ha_lo := (Finset.mem_Ico.mp (Finset.mem_filter.mp haA).1).1
        have ha_hi := (Finset.mem_Ico.mp (Finset.mem_filter.mp haA).1).2
        refine Finset.mem_biUnion.mpr ⟨(a - 1) / d, ?_, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, ha_dvd⟩⟩
        · rw [Finset.mem_range]; dsimp [qB]
          have : (a - 1) / d ≤ b / d := Nat.div_le_div_right (by omega)
          omega
        · have := Nat.div_mul_le_self (a - 1) d; omega
        · have h := Nat.lt_mul_div_succ (a - 1) hd_pos; rw [mul_comm] at h; omega
      have hblock_le : ∀ i : ℕ,
          (((Finset.Ico (1 + i * d) (1 + (i + 1) * d)).filter (fun a => d ∣ b ^ 2 + a ^ 2)).card) ≤
            2 ^ d.primeFactors.card := by
        intro i
        have hlen : 1 + (i + 1) * d = (1 + i * d) + d := by ring
        rw [hlen]
        have hinj : Set.InjOn (fun a : ℕ => (a : ZMod d))
            ((Finset.Ico (1 + i * d) ((1 + i * d) + d)).filter (fun a => d ∣ b ^ 2 + a ^ 2) : Set ℕ) := by
          intro a1 ha1 a2 ha2 heq
          have hm1 := Finset.mem_Ico.mp (Finset.mem_filter.mp ha1).1
          have hm2 := Finset.mem_Ico.mp (Finset.mem_filter.mp ha2).1
          have hmod := (ZMod.natCast_eq_natCast_iff a1 a2 d).mp heq
          rcases le_total a1 a2 with hle | hle
          · have h0 := Nat.eq_zero_of_dvd_of_lt ((Nat.modEq_iff_dvd' hle).mp hmod) (by omega)
            omega
          · have h0 := Nat.eq_zero_of_dvd_of_lt ((Nat.modEq_iff_dvd' hle).mp hmod.symm) (by omega)
            omega
        have himg : ((Finset.Ico (1 + i * d) ((1 + i * d) + d)).filter (fun a => d ∣ b ^ 2 + a ^ 2)).image
            (fun a : ℕ => (a : ZMod d)) ⊆
            Finset.univ.filter (fun u : ZMod d => u ^ 2 + (b : ZMod d) ^ 2 = 0) := by
          intro u hu
          rcases Finset.mem_image.mp hu with ⟨a, ha, rfl⟩
          have hdvd := (Finset.mem_filter.mp ha).2
          have h0 : ((b ^ 2 + a ^ 2 : ℕ) : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ d).mpr hdvd
          push_cast at h0
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linear_combination h0⟩
        calc
          _ = (((Finset.Ico (1 + i * d) ((1 + i * d) + d)).filter (fun a => d ∣ b ^ 2 + a ^ 2)).image
                (fun a : ℕ => (a : ZMod d))).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.univ.filter (fun u : ZMod d => u ^ 2 + (b : ZMod d) ^ 2 = 0)).card := Finset.card_le_card himg
          _ ≤ 2 ^ d.primeFactors.card := card_quad_roots_zmod_sqfree hdsq hcop
      have hcard_le : (A.filter (fun a => d ∣ b ^ 2 + a ^ 2)).card ≤ qB * 2 ^ d.primeFactors.card := by
        calc
          _ ≤ ((Finset.range qB).biUnion fun i =>
                (Finset.Ico (1 + i * d) (1 + (i + 1) * d)).filter (fun a => d ∣ b ^ 2 + a ^ 2)).card :=
                Finset.card_le_card hsub_block
          _ ≤ ∑ i ∈ Finset.range qB,
                ((Finset.Ico (1 + i * d) (1 + (i + 1) * d)).filter (fun a => d ∣ b ^ 2 + a ^ 2)).card :=
                Finset.card_biUnion_le
          _ ≤ ∑ _i ∈ Finset.range qB, 2 ^ d.primeFactors.card := Finset.sum_le_sum fun i _ => hblock_le i
          _ = qB * 2 ^ d.primeFactors.card := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      have hqB_le : (qB : ℝ) ≤ 2 * (b : ℝ) / (d : ℝ) := by
        dsimp [qB]; push_cast
        have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
        have hdiv : ((b / d : ℕ) : ℝ) ≤ (b : ℝ) / (d : ℝ) := by
          rw [le_div_iff₀ hdR]; exact_mod_cast Nat.div_mul_le_self b d
        have h1le : (1 : ℝ) ≤ (b : ℝ) / (d : ℝ) := (one_le_div hdR).mpr (by exact_mod_cast hdb)
        linarith [show (b : ℝ) / (d : ℝ) + (b : ℝ) / (d : ℝ) = 2 * (b : ℝ) / (d : ℝ) by ring]
      have hR : ((A.filter (fun a => d ∣ b ^ 2 + a ^ 2)).card : ℝ) ≤ (qB : ℝ) * (2 : ℝ) ^ d.primeFactors.card := by
        exact_mod_cast hcard_le
      exact hR.trans (mul_le_mul_of_nonneg_right hqB_le (by positivity))
    · -- If ¬ Coprime d b, then A.filter (d | b^2 + a^2) is EMPTY!
      have hemp : A.filter (fun a => d ∣ b ^ 2 + a ^ 2) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro a ha
        have ha_cop := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
        have ha_dvd := (Finset.mem_filter.mp ha).2
        have hg_ne1 : Nat.gcd d b ≠ 1 := hcop
        have hg_pos : 0 < Nat.gcd d b := Nat.gcd_pos_of_pos_left b (by omega)
        have hg_ge2 : 2 ≤ Nat.gcd d b := by omega
        have hmin_p := Nat.minFac_prime (by omega : Nat.gcd d b ≠ 1)
        have hp_dvd_g : (Nat.gcd d b).minFac ∣ Nat.gcd d b := Nat.minFac_dvd _
        have hp_d : (Nat.gcd d b).minFac ∣ d := hp_dvd_g.trans (Nat.gcd_dvd_left d b)
        have hp_b : (Nat.gcd d b).minFac ∣ b := hp_dvd_g.trans (Nat.gcd_dvd_right d b)
        have hp_sum : (Nat.gcd d b).minFac ∣ b ^ 2 + a ^ 2 := hp_d.trans ha_dvd
        have hp_b2 : (Nat.gcd d b).minFac ∣ b ^ 2 := hp_b.trans (dvd_pow_self b (by norm_num))
        have hp_a2 : (Nat.gcd d b).minFac ∣ a ^ 2 := (Nat.dvd_add_right hp_b2).mp hp_sum
        have hp_a : (Nat.gcd d b).minFac ∣ a := hmin_p.dvd_of_dvd_pow hp_a2
        have hp_ab : (Nat.gcd d b).minFac ∣ Nat.gcd a b := Nat.dvd_gcd hp_a hp_b
        rw [ha_cop.gcd_eq_one] at hp_ab
        exact hmin_p.ne_one (Nat.eq_one_of_dvd_one hp_ab)
      rw [hemp]; simp; positivity
  -- Bound the 4 fourth-power sums of fT over A
  have hsum_fT4_quad : (∑ a ∈ A, (fT (b ^ 2 + a ^ 2)) ^ 4) ≤ 2 * Real.exp 2080 * (b : ℝ) := by
    calc
      (∑ a ∈ A, (fT (b ^ 2 + a ^ 2)) ^ 4)
          ≤ ∑ a ∈ A, ∑ d ∈ DT.filter (fun d => d ∣ b ^ 2 + a ^ 2), (520 : ℝ) ^ d.primeFactors.card / (d : ℝ) :=
              Finset.sum_le_sum fun a ha => hfT4_le (b ^ 2 + a ^ 2) (by
                have := (Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1).1; nlinarith)
      _ = ∑ d ∈ DT, ((520 : ℝ) ^ d.primeFactors.card / (d : ℝ)) * ((A.filter (fun a => d ∣ b ^ 2 + a ^ 2)).card : ℝ) := by
            have h1 : ∀ a ∈ A,
                (∑ d ∈ DT.filter (fun d => d ∣ b ^ 2 + a ^ 2), (520 : ℝ) ^ d.primeFactors.card / (d : ℝ)) =
                  ∑ d ∈ DT, if d ∣ b ^ 2 + a ^ 2 then (520 : ℝ) ^ d.primeFactors.card / (d : ℝ) else 0 :=
              fun a _ => Finset.sum_filter _ _
            rw [Finset.sum_congr rfl h1, Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ d ∈ DT, ((520 : ℝ) ^ d.primeFactors.card / (d : ℝ)) *
            (2 * (b : ℝ) / (d : ℝ) * (2 : ℝ) ^ d.primeFactors.card) :=
            Finset.sum_le_sum fun d hd =>
              mul_le_mul_of_nonneg_left (hquad_cnt d hd) (by positivity)
      _ = 2 * (b : ℝ) * ∑ d ∈ DT, (1040 : ℝ) ^ d.primeFactors.card / ((d : ℝ) ^ 2) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ => ?_
            have h1040 : (520 : ℝ) ^ d.primeFactors.card * (2 : ℝ) ^ d.primeFactors.card =
                (1040 : ℝ) ^ d.primeFactors.card := by rw [← mul_pow]; norm_num
            calc
              (520 : ℝ) ^ d.primeFactors.card / (d : ℝ) * (2 * (b : ℝ) / (d : ℝ) * (2 : ℝ) ^ d.primeFactors.card)
                  = 2 * (b : ℝ) * (((520 : ℝ) ^ d.primeFactors.card * (2 : ℝ) ^ d.primeFactors.card) / ((d : ℝ) ^ 2)) := by ring
              _ = 2 * (b : ℝ) * ((1040 : ℝ) ^ d.primeFactors.card / ((d : ℝ) ^ 2)) := by rw [h1040]
      _ ≤ 2 * (b : ℝ) * ∑ d ∈ (Finset.Icc 1 b).filter Squarefree, (1040 : ℝ) ^ d.primeFactors.card / ((d : ℝ) ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro d hd
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd).1, (Finset.mem_filter.mp hd).2.1⟩
      _ ≤ 2 * (b : ℝ) * Real.exp 2080 := by
            have h2080 := sum_sqfree_pow_omega_div_sq_le 1040 (by norm_num) b
            norm_num at h2080
            exact mul_le_mul_of_nonneg_left h2080 (by positivity)
      _ = 2 * Real.exp 2080 * (b : ℝ) := by ring
  -- Helper for the 3 linear forms (a, b - a, b + a)
  have hsum_fT4_lin : ∀ (g : ℕ → ℕ) (u0 : ℕ),
      (∀ a ∈ A, 1 ≤ g a ∧ g a ∈ Finset.Ico u0 (u0 + b)) → Set.InjOn g (A : Set ℕ) →
      (∑ a ∈ A, (fT (g a)) ^ 4) ≤ 2 * Real.exp 1040 * (b : ℝ) := by
    intro g u0 hg_mem hg_inj
    calc
      (∑ a ∈ A, (fT (g a)) ^ 4)
          ≤ ∑ a ∈ A, ∑ d ∈ DT.filter (fun d => d ∣ g a), (520 : ℝ) ^ d.primeFactors.card / (d : ℝ) :=
              Finset.sum_le_sum fun a ha => hfT4_le (g a) (hg_mem a ha).1
      _ = ∑ d ∈ DT, ((520 : ℝ) ^ d.primeFactors.card / (d : ℝ)) * ((A.filter (fun a => d ∣ g a)).card : ℝ) := by
            have h1 : ∀ a ∈ A,
                (∑ d ∈ DT.filter (fun d => d ∣ g a), (520 : ℝ) ^ d.primeFactors.card / (d : ℝ)) =
                  ∑ d ∈ DT, if d ∣ g a then (520 : ℝ) ^ d.primeFactors.card / (d : ℝ) else 0 :=
              fun a _ => Finset.sum_filter _ _
            rw [Finset.sum_congr rfl h1, Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ d ∈ DT, ((520 : ℝ) ^ d.primeFactors.card / (d : ℝ)) * (2 * (b : ℝ) / (d : ℝ)) := by
            refine Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hcard_le : (A.filter (fun a => d ∣ g a)).card ≤
                ((Finset.Ico u0 (u0 + b)).filter (fun u => d ∣ u)).card := by
              rw [← Finset.card_image_of_injOn (hg_inj.mono (Finset.filter_subset _ _))]
              refine Finset.card_le_card ?_
              intro u hu
              rcases Finset.mem_image.mp hu with ⟨a, ha, rfl⟩
              exact Finset.mem_filter.mpr ⟨(hg_mem a (Finset.mem_filter.mp ha).1).2, (Finset.mem_filter.mp ha).2⟩
            exact (Nat.cast_le.mpr hcard_le).trans
              (hlin_cnt' u0 d (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
                (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2)
      _ = 2 * (b : ℝ) * ∑ d ∈ DT, (520 : ℝ) ^ d.primeFactors.card / ((d : ℝ) ^ 2) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
      _ ≤ 2 * (b : ℝ) * ∑ d ∈ (Finset.Icc 1 b).filter Squarefree, (520 : ℝ) ^ d.primeFactors.card / ((d : ℝ) ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro d hd
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd).1, (Finset.mem_filter.mp hd).2.1⟩
      _ ≤ 2 * (b : ℝ) * Real.exp 1040 := by
            have h1040 := sum_sqfree_pow_omega_div_sq_le 520 (by norm_num) b
            norm_num at h1040
            exact mul_le_mul_of_nonneg_left h1040 (by positivity)
      _ = 2 * Real.exp 1040 * (b : ℝ) := by ring
  have hs1 : (∑ a ∈ A, (fT a) ^ 4) ≤ 2 * Real.exp 1040 * (b : ℝ) :=
    hsum_fT4_lin id 1 (fun a ha => by
      have hm := Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1
      exact ⟨hm.1, Finset.mem_Ico.mpr ⟨hm.1, by dsimp [id]; omega⟩⟩) (fun _ _ _ _ h => h)
  have hs2 : (∑ a ∈ A, (fT (b - a)) ^ 4) ≤ 2 * Real.exp 1040 * (b : ℝ) :=
    hsum_fT4_lin (fun a => b - a) 1 (fun a ha => by
      have hm := Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1
      exact ⟨by omega, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩) (fun a1 ha1 a2 ha2 h => by
      have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp ha1).1
      have h2 := Finset.mem_Ico.mp (Finset.mem_filter.mp ha2).1
      dsimp only at h; omega)
  have hs3 : (∑ a ∈ A, (fT (b + a)) ^ 4) ≤ 2 * Real.exp 1040 * (b : ℝ) :=
    hsum_fT4_lin (fun a => b + a) (b + 1) (fun a ha => by
      have hm := Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1
      exact ⟨by omega, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩) (fun a1 _ a2 _ h => by dsimp only at h; omega)
  -- Combine via 4-term AM-GM: x1*x2*x3*x4 ≤ x1^4 + x2^4 + x3^4 + x4^4
  have hamgm4 : ∀ x1 x2 x3 x4 : ℝ, 0 ≤ x1 → 0 ≤ x2 → 0 ≤ x3 → 0 ≤ x4 →
      x1 * x2 * x3 * x4 ≤ x1 ^ 4 + x2 ^ 4 + x3 ^ 4 + x4 ^ 4 := by
    intro x1 x2 x3 x4 hx1 hx2 hx3 hx4
    have h1 : 2 * (x1 * x2) ≤ x1 ^ 2 + x2 ^ 2 := by nlinarith [sq_nonneg (x1 - x2)]
    have h2 : 2 * (x3 * x4) ≤ x3 ^ 2 + x4 ^ 2 := by nlinarith [sq_nonneg (x3 - x4)]
    have h3 : 2 * ((x1 ^ 2 + x2 ^ 2) * (x3 ^ 2 + x4 ^ 2)) ≤ (x1 ^ 2 + x2 ^ 2) ^ 2 + (x3 ^ 2 + x4 ^ 2) ^ 2 := by
      nlinarith [sq_nonneg ((x1 ^ 2 + x2 ^ 2) - (x3 ^ 2 + x4 ^ 2))]
    have h4 : (x1 ^ 2 + x2 ^ 2) ^ 2 ≤ 2 * (x1 ^ 4 + x2 ^ 4) := by nlinarith [sq_nonneg (x1 ^ 2 - x2 ^ 2)]
    have h5 : (x3 ^ 2 + x4 ^ 2) ^ 2 ≤ 2 * (x3 ^ 4 + x4 ^ 4) := by nlinarith [sq_nonneg (x3 ^ 2 - x4 ^ 2)]
    have h12 : 4 * (x1 * x2 * x3 * x4) ≤ (x1 ^ 2 + x2 ^ 2) * (x3 ^ 2 + x4 ^ 2) := by
      have hm := mul_le_mul h1 h2 (by positivity) (by positivity)
      linarith
    have hnn : 0 ≤ x1 * x2 * x3 * x4 := by positivity
    linarith
  have hpoint : ∀ a ∈ A,
      fSing a * fSing (b - a) * fSing (b + a) * fSing (b ^ 2 + a ^ 2) ≤
        Real.exp 660 * ((fT a) ^ 4 + (fT (b - a)) ^ 4 + (fT (b + a)) ^ 4 + (fT (b ^ 2 + a ^ 2)) ^ 4) := by
    intro a ha
    have hm := Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1
    have hb2 : 2 ≤ b := by
      have : (2 : ℝ) ≤ (b : ℝ) := (by linarith [Real.add_one_le_exp (20 : ℝ)] : (2 : ℝ) ≤ Real.exp 20).trans hb
      exact_mod_cast this
    have hb_le_2b2 : b ≤ 2 * b ^ 2 := by nlinarith
    have h1 := hf_le_fT a hm.1 (by nlinarith)
    have h2 := hf_le_fT (b - a) (by omega) ((Nat.sub_le b a).trans hb_le_2b2)
    have h3 := hf_le_fT (b + a) (by omega) (by nlinarith)
    have h4 := hf_le_fT (b ^ 2 + a ^ 2) (by nlinarith) (by nlinarith)
    have hfnn : ∀ n, 0 ≤ fSing n := fun n => Finset.prod_nonneg fun _ _ => by positivity
    have hfTnn : ∀ n, 0 ≤ fT n := fun n => Finset.prod_nonneg fun _ _ => by positivity
    have henn : 0 ≤ Real.exp 165 := (Real.exp_pos 165).le
    have hp12 : fSing a * fSing (b - a) ≤ (Real.exp 165 * fT a) * (Real.exp 165 * fT (b - a)) :=
      mul_le_mul h1 h2 (hfnn _) (mul_nonneg henn (hfTnn _))
    have hp123 : fSing a * fSing (b - a) * fSing (b + a) ≤
        (Real.exp 165 * fT a) * (Real.exp 165 * fT (b - a)) * (Real.exp 165 * fT (b + a)) :=
      mul_le_mul hp12 h3 (hfnn _) (mul_nonneg (mul_nonneg henn (hfTnn _)) (mul_nonneg henn (hfTnn _)))
    have hprod : fSing a * fSing (b - a) * fSing (b + a) * fSing (b ^ 2 + a ^ 2) ≤
        (Real.exp 165 * fT a) * (Real.exp 165 * fT (b - a)) *
        (Real.exp 165 * fT (b + a)) * (Real.exp 165 * fT (b ^ 2 + a ^ 2)) :=
      mul_le_mul hp123 h4 (hfnn _)
        (mul_nonneg (mul_nonneg (mul_nonneg henn (hfTnn _)) (mul_nonneg henn (hfTnn _)))
          (mul_nonneg henn (hfTnn _)))
    have hexp4 : Real.exp 165 * Real.exp 165 * Real.exp 165 * Real.exp 165 = Real.exp 660 := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; norm_num
    have hrew : (Real.exp 165 * fT a) * (Real.exp 165 * fT (b - a)) *
        (Real.exp 165 * fT (b + a)) * (Real.exp 165 * fT (b ^ 2 + a ^ 2)) =
        Real.exp 660 * (fT a * fT (b - a) * fT (b + a) * fT (b ^ 2 + a ^ 2)) := by
      rw [← hexp4]; ring
    rw [hrew] at hprod
    exact hprod.trans (mul_le_mul_of_nonneg_left
      (hamgm4 _ _ _ _ (hfTnn _) (hfTnn _) (hfTnn _) (hfTnn _)) (Real.exp_pos 660).le)
  calc
    (∑ a ∈ A, fSing a * fSing (b - a) * fSing (b + a) * fSing (b ^ 2 + a ^ 2))
        ≤ ∑ a ∈ A, Real.exp 660 * ((fT a) ^ 4 + (fT (b - a)) ^ 4 + (fT (b + a)) ^ 4 + (fT (b ^ 2 + a ^ 2)) ^ 4) :=
            Finset.sum_le_sum hpoint
    _ = Real.exp 660 * ((∑ a ∈ A, (fT a) ^ 4) + (∑ a ∈ A, (fT (b - a)) ^ 4) +
          (∑ a ∈ A, (fT (b + a)) ^ 4) + (∑ a ∈ A, (fT (b ^ 2 + a ^ 2)) ^ 4)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ Real.exp 660 * (2 * Real.exp 1040 * (b : ℝ) + 2 * Real.exp 1040 * (b : ℝ) +
          2 * Real.exp 1040 * (b : ℝ) + 2 * Real.exp 2080 * (b : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos 660).le
            linarith
    _ ≤ (4 * Real.exp 660 * (2 * Real.exp 2080 + 3 * Real.exp 1040)) * (b : ℝ) := by
            have h1 : 0 ≤ Real.exp 660 * Real.exp 2080 * (b : ℝ) := by positivity
            have h2 : 0 ≤ Real.exp 660 * Real.exp 1040 * (b : ℝ) := by positivity
            linarith

/-! ### Part 6: Full prime-square 4th additive energy bound -/


end PrimeSquareEnergy
