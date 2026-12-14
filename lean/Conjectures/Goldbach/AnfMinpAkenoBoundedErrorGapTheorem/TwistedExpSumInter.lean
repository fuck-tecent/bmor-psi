import Conjectures.Goldbach.AnfMinpAkenoBoundedErrorGapTheorem.TwistedExpSumInterBase
import Conjectures.Goldbach.AnfMinpAkenoBoundedErrorGapTheorem.TwistedQuadBounds

open Finset BigOperators TZPS MaynardExpCluster

namespace AkenoGap

/-!
Coefficient norm bounds `norm_Q1Twisted_le` and `norm_Q2Twisted_le` (via `abs_Q1Div_le` and
`abs_Q2Div_le`), plus the intermediate squarefree major-arc approximation `F_major_inter_approx`.
-/

private lemma primeFactors_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).primeFactors = S := by
  ext r
  simp only [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hrp, hrdvd, _⟩
    obtain ⟨p, hpS, hrp_dvd⟩ := (TZPS.prime_dvd_finset_prod_iff hrp S (fun x => x)).mp hrdvd
    have heq : r = p := (Nat.prime_dvd_prime_iff_eq hrp (hS p hpS)).mp hrp_dvd
    exact heq ▸ hpS
  · intro hr
    exact ⟨hS r hr, Finset.dvd_prod_of_mem (fun x => x) hr, (Finset.prod_pos fun p hp => (hS p hp).pos).ne'⟩

lemma norm_Q1Twisted_le {K R D q : ℕ} {B τ : ℝ} {h : Fin K → ℕ} {b : ℕ → ℕ}
    (hK : 1 ≤ K) (hR2 : 2 ≤ R) (hD10 : 10 ≤ D) (hDK : 100 * (K * K + 1) ≤ D) (hB : 0 ≤ B)
    (hq_sqf : Squarefree q) (hq_copW : Nat.Coprime q (TZPS.primorial D)) :
    let W := TZPS.primorial D
    ‖Q1Twisted K R W h b q (lambdaOfY K R W (yMaynard W B τ R))‖ ≤
      2 * (∏ p ∈ q.primeFactors, 19 * (K : ℝ) / ((p : ℝ) - 2)) * (mI1 W B τ R) ^ K := by
  classical
  intro W
  set lam := lambdaOfY K R W (yMaynard W B τ R)
  set Pq := q.primeFactors
  have hPq_prime : ∀ p ∈ Pq, p.Prime := fun _ hp => Nat.prime_of_mem_primeFactors hp
  have hPq_gtD : ∀ p ∈ Pq, D < p := fun p hp => by
    have hpp := hPq_prime p hp
    by_contra hle
    exact hpp.not_dvd_one (hq_copW.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp)
      ((prime_dvd_primorial_iff hpp).mpr (by omega)))
  let coeff1 : ℕ → Fin K × Fin 3 → ℂ := fun p c =>
    (if c.2 = 2 then (-1 : ℂ) else 1) * ee (-((b p : ℝ) * (h c.1 : ℝ)) / (p : ℝ))
  let cond1 : ℕ → (Fin K → ℕ) → (Fin K → ℕ) → Fin K × Fin 3 → Prop := fun p d e c =>
    if c.2 = 0 then p ∣ d c.1 else if c.2 = 1 then p ∣ e c.1 else p ∣ d c.1 ∧ p ∣ e c.1
  have hcoeff1_norm : ∀ p c, ‖coeff1 p c‖ = 1 := fun p c => by
    dsimp only [coeff1]
    rw [norm_mul, norm_ee, mul_one]
    split_ifs <;> simp
  have hf1_eq : ∀ p ∈ Pq, ∀ d e : Fin K → ℕ,
      f1Loc h b p d e = ∑ c : Fin K × Fin 3, if cond1 p d e c then coeff1 p c else 0 := by
    intro p hp d e
    have hpp := hPq_prime p hp
    unfold f1Loc
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_three]
    dsimp only [cond1, coeff1]
    have h01 : (0 : Fin 3) ≠ 2 := by decide
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    simp only [h01, h10, h12, h20, h21, ↓reduceIte, one_mul, neg_mul]
    by_cases hdi : p ∣ d i <;> by_cases hei : p ∣ e i
    · have hl : p ∣ Nat.lcm (d i) (e i) := (prime_dvd_lcm_two_iff_tw hpp).mpr (Or.inl hdi)
      simp [hdi, hei, hl]
    · have hl : p ∣ Nat.lcm (d i) (e i) := (prime_dvd_lcm_two_iff_tw hpp).mpr (Or.inl hdi)
      simp [hdi, hei, hl]
    · have hl : p ∣ Nat.lcm (d i) (e i) := (prime_dvd_lcm_two_iff_tw hpp).mpr (Or.inr hei)
      simp [hdi, hei, hl]
    · have hl : ¬ p ∣ Nat.lcm (d i) (e i) := fun h1 => by
        rcases (prime_dvd_lcm_two_iff_tw hpp).mp h1 with h2 | h2
        · exact hdi h2
        · exact hei h2
      simp [hdi, hei, hl]
  let aOf : (Pq → Fin K × Fin 3) → Fin K → ℕ := fun σ i =>
    ∏ p ∈ (Pq.attach.filter (fun p => (σ p).1 = i ∧ ((σ p).2 = 0 ∨ (σ p).2 = 2))).image Subtype.val, p
  let bOf : (Pq → Fin K × Fin 3) → Fin K → ℕ := fun σ i =>
    ∏ p ∈ (Pq.attach.filter (fun p => (σ p).1 = i ∧ ((σ p).2 = 1 ∨ (σ p).2 = 2))).image Subtype.val, p
  have hQ1_exp : Q1Twisted K R W h b q lam =
      ∑ σ : Pq → Fin K × Fin 3,
        (∏ p : Pq, coeff1 p.1 (σ p)) * (Q1Div K R W lam (aOf σ) (bOf σ) : ℂ) := by
    have hprod_f1 : ∀ d e : Fin K → ℕ,
        (∏ p ∈ Pq, f1Loc h b p d e) =
          ∑ σ : Pq → Fin K × Fin 3,
            (∏ p : Pq, coeff1 p.1 (σ p)) *
              (if ∀ i : Fin K, aOf σ i ∣ d i ∧ bOf σ i ∣ e i then (1 : ℂ) else 0) := by
      intro d e
      calc (∏ p ∈ Pq, f1Loc h b p d e)
          = ∏ p : Pq, f1Loc h b p.1 d e := (Finset.prod_coe_sort Pq _).symm
        _ = ∏ p : Pq, ∑ c : Fin K × Fin 3, if cond1 p.1 d e c then coeff1 p.1 c else 0 :=
            Finset.prod_congr rfl fun p _ => hf1_eq p.1 p.2 d e
        _ = ∑ σ : Pq → Fin K × Fin 3, ∏ p : Pq, if cond1 p.1 d e (σ p) then coeff1 p.1 (σ p) else 0 :=
            Fintype.prod_sum _
        _ = _ := by
            refine Finset.sum_congr rfl fun σ _ => ?_
            have hiff : (∀ p : Pq, cond1 p.1 d e (σ p)) ↔ (∀ i : Fin K, aOf σ i ∣ d i ∧ bOf σ i ∣ e i) := by
              constructor
              · intro hall i
                constructor
                · dsimp only [aOf]
                  rw [prod_primes_dvd_iff (fun p hp => by obtain ⟨x, _, rfl⟩ := mem_image.mp hp; exact hPq_prime x.1 x.2)]
                  intro p hp
                  obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
                  have hx' := (mem_filter.mp hx).2
                  have hc := hall x; dsimp only [cond1] at hc; rw [← hx'.1]
                  rcases hx'.2 with h0 | h2
                  · simp [h0] at hc; exact hc
                  · have h20 : (2 : Fin 3) ≠ 0 := by decide
                    have h21 : (2 : Fin 3) ≠ 1 := by decide
                    simp [h2, h20, h21] at hc; exact hc.1
                · dsimp only [bOf]
                  rw [prod_primes_dvd_iff (fun p hp => by obtain ⟨x, _, rfl⟩ := mem_image.mp hp; exact hPq_prime x.1 x.2)]
                  intro p hp
                  obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
                  have hx' := (mem_filter.mp hx).2
                  have hc := hall x; dsimp only [cond1] at hc; rw [← hx'.1]
                  rcases hx'.2 with h1 | h2
                  · have h10 : (1 : Fin 3) ≠ 0 := by decide
                    simp [h1, h10] at hc; exact hc
                  · have h20 : (2 : Fin 3) ≠ 0 := by decide
                    have h21 : (2 : Fin 3) ≠ 1 := by decide
                    simp [h2, h20, h21] at hc; exact hc.2
              · intro hab x
                have hA := (hab (σ x).1).1; have hB := (hab (σ x).1).2
                dsimp only [aOf] at hA; dsimp only [bOf] at hB
                rw [prod_primes_dvd_iff (fun p hp => by obtain ⟨y, _, rfl⟩ := mem_image.mp hp; exact hPq_prime y.1 y.2)] at hA
                rw [prod_primes_dvd_iff (fun p hp => by obtain ⟨y, _, rfl⟩ := mem_image.mp hp; exact hPq_prime y.1 y.2)] at hB
                dsimp only [cond1]
                rcases (show (σ x).2 = 0 ∨ (σ x).2 = 1 ∨ (σ x).2 = 2 by
                  generalize (σ x).2 = t; fin_cases t <;> simp) with htag | htag | htag
                · rw [htag]; simp only [↓reduceIte]
                  exact hA x.1 (mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_attach _ x, rfl, Or.inl htag⟩, rfl⟩)
                · rw [htag]; simp only [Fin.reduceEq, ↓reduceIte]
                  exact hB x.1 (mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_attach _ x, rfl, Or.inl htag⟩, rfl⟩)
                · rw [htag]; simp only [Fin.reduceEq, ↓reduceIte]
                  exact ⟨hA x.1 (mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_attach _ x, rfl, Or.inr htag⟩, rfl⟩),
                         hB x.1 (mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_attach _ x, rfl, Or.inr htag⟩, rfl⟩)⟩
            by_cases hc : ∀ p : Pq, cond1 p.1 d e (σ p)
            · rw [if_pos (hiff.mp hc), mul_one]
              exact Finset.prod_congr rfl fun p _ => if_pos (hc p)
            · rw [if_neg (fun h => hc (hiff.mpr h)), mul_zero]
              obtain ⟨p0, hp0⟩ := not_forall.mp hc
              exact Finset.prod_eq_zero (mem_univ p0) (if_neg hp0)
    unfold Q1Twisted Q1Div
    have hstep1 : (∑ d ∈ TupleBox K R W, ∑ e ∈ TupleBox K R W,
          if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then
            ((lam d * lam e / (∏ i : Fin K, (Nat.lcm (d i) (e i) : ℝ)) : ℝ) : ℂ) * ∏ p ∈ Pq, f1Loc h b p d e
          else 0) =
        ∑ d ∈ TupleBox K R W, ∑ e ∈ TupleBox K R W, ∑ σ : Pq → Fin K × Fin 3,
          (∏ p : Pq, coeff1 p.1 (σ p)) *
            (if (∀ i : Fin K, aOf σ i ∣ d i ∧ bOf σ i ∣ e i) ∧ (∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v)) then
              ((lam d * lam e / (∏ i : Fin K, (Nat.lcm (d i) (e i) : ℝ)) : ℝ) : ℂ)
            else 0) := by
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
      by_cases hcr : ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v)
      · rw [if_pos hcr, hprod_f1 d e, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        by_cases hab : ∀ i : Fin K, aOf σ i ∣ d i ∧ bOf σ i ∣ e i
        · rw [if_pos hab, if_pos ⟨hab, hcr⟩, mul_one]; ring
        · simp [hab]
      · rw [if_neg hcr]; symm
        exact Finset.sum_eq_zero fun σ _ => by simp [hcr]
    rw [hstep1]
    have hswap1 : (∑ d ∈ TupleBox K R W, ∑ e ∈ TupleBox K R W, ∑ σ : Pq → Fin K × Fin 3,
          (∏ p : Pq, coeff1 p.1 (σ p)) *
            (if (∀ i : Fin K, aOf σ i ∣ d i ∧ bOf σ i ∣ e i) ∧ (∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v)) then
              ((lam d * lam e / (∏ i : Fin K, (Nat.lcm (d i) (e i) : ℝ)) : ℝ) : ℂ)
            else 0)) =
        ∑ d ∈ TupleBox K R W, ∑ σ : Pq → Fin K × Fin 3, ∑ e ∈ TupleBox K R W,
          (∏ p : Pq, coeff1 p.1 (σ p)) *
            (if (∀ i : Fin K, aOf σ i ∣ d i ∧ bOf σ i ∣ e i) ∧ (∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v)) then
              ((lam d * lam e / (∏ i : Fin K, (Nat.lcm (d i) (e i) : ℝ)) : ℝ) : ℂ)
            else 0) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hswap1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp_rw [← Finset.mul_sum]
    congr 1
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> simp
  rw [hQ1_exp]
  refine (norm_sum_le _ _).trans ?_
  have hper_σ : ∀ σ : Pq → Fin K × Fin 3,
      ‖(∏ p : Pq, coeff1 p.1 (σ p)) * (Q1Div K R W lam (aOf σ) (bOf σ) : ℂ)‖ ≤
        2 * (∏ p ∈ Pq, (3 : ℝ) / ((p : ℝ) - 1)) * (mI1 W B τ R) ^ K := by
    intro σ
    rw [norm_mul, norm_prod, Finset.prod_eq_one (fun p _ => hcoeff1_norm p.1 (σ p)), one_mul,
        Complex.norm_real, Real.norm_eq_abs]
    -- Show `∏ i, Nat.lcm (aOf σ i) (bOf σ i) = q`
    have hlcm_prod : (∏ i : Fin K, Nat.lcm (aOf σ i) (bOf σ i)) = q := by
      let C : Fin K → Finset ℕ := fun i => (Pq.attach.filter (fun p => (σ p).1 = i)).image Subtype.val
      have hlcm_i : ∀ i : Fin K, Nat.lcm (aOf σ i) (bOf σ i) = ∏ p ∈ C i, p := fun i => by
        dsimp only [aOf, bOf]
        have hsubA : (Pq.attach.filter (fun p => (σ p).1 = i ∧ ((σ p).2 = 0 ∨ (σ p).2 = 2))).image Subtype.val ⊆ Pq := by
          intro p hp; obtain ⟨x, _, rfl⟩ := mem_image.mp hp; exact x.2
        have hsubB : (Pq.attach.filter (fun p => (σ p).1 = i ∧ ((σ p).2 = 1 ∨ (σ p).2 = 2))).image Subtype.val ⊆ Pq := by
          intro p hp; obtain ⟨x, _, rfl⟩ := mem_image.mp hp; exact x.2
        rw [lcm_prod_subset_primes hPq_prime hsubA hsubB]
        congr 1; ext p
        simp only [mem_union, mem_image, mem_filter, mem_attach, true_and, C]
        constructor
        · rintro (⟨x, ⟨hx, _⟩, rfl⟩ | ⟨x, ⟨hx, _⟩, rfl⟩) <;> exact ⟨x, hx, rfl⟩
        · rintro ⟨x, hx, rfl⟩
          rcases (show (σ x).2 = 0 ∨ (σ x).2 = 1 ∨ (σ x).2 = 2 by
            generalize (σ x).2 = t; fin_cases t <;> simp) with ht | ht | ht
          · exact Or.inl ⟨x, ⟨hx, Or.inl ht⟩, rfl⟩
          · exact Or.inr ⟨x, ⟨hx, Or.inl ht⟩, rfl⟩
          · exact Or.inl ⟨x, ⟨hx, Or.inr ht⟩, rfl⟩
      have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin K)) : Set (Fin K)) C := fun i _ j _ hij => by
        change Disjoint (C i) (C j)
        rw [Finset.disjoint_left]; intro p hi hj
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
        obtain ⟨y, hy, hxy⟩ := mem_image.mp hj
        have hsub : x = y := Subtype.ext hxy.symm
        subst hsub
        exact hij ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
      have hunion : Finset.univ.biUnion C = Pq := by
        ext p; simp only [mem_biUnion, mem_univ, true_and, C, mem_image, mem_filter, mem_attach]
        constructor
        · rintro ⟨_, x, _, rfl⟩; exact x.2
        · intro hp; exact ⟨(σ ⟨p, hp⟩).1, ⟨p, hp⟩, rfl, rfl⟩
      calc (∏ i : Fin K, Nat.lcm (aOf σ i) (bOf σ i))
          = ∏ i : Fin K, ∏ p ∈ C i, p := Finset.prod_congr rfl fun i _ => hlcm_i i
        _ = ∏ p ∈ Finset.univ.biUnion C, p := (Finset.prod_biUnion hdisj).symm
        _ = ∏ p ∈ Pq, p := by rw [hunion]
        _ = q := Nat.prod_primeFactors_of_squarefree hq_sqf
    have hab_sq : Squarefree (∏ i : Fin K, Nat.lcm (aOf σ i) (bOf σ i)) := hlcm_prod.symm ▸ hq_sqf
    have hab_cop : ∀ i : Fin K, Nat.Coprime (Nat.lcm (aOf σ i) (bOf σ i)) W := fun i =>
      hq_copW.coprime_dvd_left (hlcm_prod ▸ Finset.dvd_prod_of_mem (fun j => Nat.lcm (aOf σ j) (bOf σ j)) (mem_univ i))
    have hbd := abs_Q1Div_le (τ := τ) hK hR2 hD10 hDK hB (aOf σ) (bOf σ) hab_sq hab_cop
    simpa only [hlcm_prod] using hbd
  refine (Finset.sum_le_sum fun σ _ => hper_σ σ).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_coe, nsmul_eq_mul]
  have hpow_prod : ((K * 3 : ℕ) ^ Pq.card : ℝ) * (∏ p ∈ Pq, (3 : ℝ) / ((p : ℝ) - 1)) ≤
      ∏ p ∈ Pq, 19 * (K : ℝ) / ((p : ℝ) - 2) := by
    have h1 : ((K * 3 : ℕ) ^ Pq.card : ℝ) = ∏ _p ∈ Pq, (3 * (K : ℝ)) := by
      rw [Finset.prod_const]; push_cast; ring
    rw [h1, ← Finset.prod_mul_distrib]
    refine prod_le_prod_nonneg (fun p hp => ?_) (fun p hp => ?_)
    · have hp10 : (10 : ℝ) < (p : ℝ) := by exact_mod_cast (show 10 < p by have := hPq_gtD p hp; omega)
      have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      positivity
    · have hp10 : (10 : ℝ) < (p : ℝ) := by exact_mod_cast (show 10 < p by have := hPq_gtD p hp; omega)
      have h1pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have h2pos : (0 : ℝ) < (p : ℝ) - 2 := by linarith
      have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      rw [mul_div_assoc', div_le_div_iff₀ h1pos h2pos]
      nlinarith
  have hI_nn : 0 ≤ (mI1 W B τ R) ^ K := pow_nonneg (Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) K
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_prod (by norm_num : (0 : ℝ) ≤ 2)) hI_nn
  push_cast
  linarith [show ((K : ℝ) * 3) ^ Pq.card * (2 * (∏ p ∈ Pq, (3 : ℝ) / ((p : ℝ) - 1)) * (mI1 W B τ R) ^ K) =
    2 * (((K * 3 : ℕ) : ℝ) ^ Pq.card * (∏ p ∈ Pq, (3 : ℝ) / ((p : ℝ) - 1))) * (mI1 W B τ R) ^ K by push_cast; ring]

set_option maxHeartbeats 800000 in
lemma norm_Q2Twisted_le {K R D q : ℕ} {B τ : ℝ} {h : Fin K → ℕ} {b : ℕ → ℕ}
    (hK : 1 ≤ K) (hR2 : 2 ≤ R) (hD10 : 10 ≤ D) (hDK : 100 * (K * K + 1) ≤ D) (hB : 0 ≤ B)
    (hq_sqf : Squarefree q) (hq_copW : Nat.Coprime q (TZPS.primorial D)) (j : Fin K) :
    let W := TZPS.primorial D
    ‖Q2Twisted K R W h b q j (lambdaOfY K R W (yMaynard W B τ R))‖ ≤
      16 * (∏ p ∈ q.primeFactors, 19 * (K : ℝ) / ((p : ℝ) - 2)) *
        (mJ1 W B τ R) ^ 2 * (mI1 W B τ R) ^ (K - 1) := by
  classical
  intro W
  set lam := lambdaOfY K R W (yMaynard W B τ R)
  set Pq := q.primeFactors
  have hPq_prime : ∀ p ∈ Pq, p.Prime := fun _ hp => Nat.prime_of_mem_primeFactors hp
  have hPq_gtD : ∀ p ∈ Pq, D < p := fun p hp => by
    have hpp := hPq_prime p hp
    by_contra hle
    exact hpp.not_dvd_one (hq_copW.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp)
      ((prime_dvd_primorial_iff hpp).mpr (by omega)))
  let coeff2 : ℕ → Option (Fin K × Fin 3) → ℂ := fun p c =>
    match c with
    | none => alphaLoc h b j p
    | some (i, tag) =>
        if i = j then 0
        else (if tag = 2 then (-1 : ℂ) else 1) * (ee (-((b p : ℝ) * (h i : ℝ)) / (p : ℝ)) - alphaLoc h b j p)
  let cond2 : ℕ → (Fin K → ℕ) → (Fin K → ℕ) → Option (Fin K × Fin 3) → Prop := fun p d e c =>
    match c with
    | none => True
    | some (i, tag) =>
        if i = j then True
        else if tag = 0 then p ∣ d i else if tag = 1 then p ∣ e i else p ∣ d i ∧ p ∣ e i
  have halpha_norm : ∀ p ∈ Pq, ‖alphaLoc h b j p‖ = 1 / ((p : ℝ) - 1) := fun p hp => by
    have hp10 : (10 : ℝ) < (p : ℝ) := by exact_mod_cast (show 10 < p by have := hPq_gtD p hp; omega)
    unfold alphaLoc
    rw [norm_div, norm_neg, norm_ee, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hcoeff2_norm_some : ∀ p ∈ Pq, ∀ i : Fin K, ∀ tag : Fin 3, i ≠ j →
      ‖coeff2 p (some (i, tag))‖ ≤ 2 := fun p hp i tag hij => by
    have hp10 : (10 : ℝ) < (p : ℝ) := by exact_mod_cast (show 10 < p by have := hPq_gtD p hp; omega)
    dsimp only [coeff2]
    rw [if_neg hij, norm_mul]
    have hsgn : ‖if tag = 2 then (-1 : ℂ) else 1‖ = 1 := by split_ifs <;> simp
    rw [hsgn, one_mul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_ee, halpha_norm p hp]
    have hinv : 1 / ((p : ℝ) - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hf2_eq : ∀ p ∈ Pq, ∀ d e : Fin K → ℕ,
      f2Loc h b j p d e = ∑ c : Option (Fin K × Fin 3), if cond2 p d e c then coeff2 p c else 0 := by
    intro p hp d e
    have hpp := hPq_prime p hp
    rw [Fintype.sum_option]
    dsimp only [cond2, coeff2]
    rw [if_pos trivial]
    unfold f2Loc
    congr 1
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin K)) _ (mem_univ j)]
    conv_rhs => arg 1; simp
    rw [zero_add]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hij : i ≠ j := (mem_erase.mp hi).1
    rw [Fin.sum_univ_three]
    have h01 : (0 : Fin 3) ≠ 2 := by decide
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    simp only [hij, ↓reduceIte, h01, h10, h12, h20, h21, one_mul, neg_mul]
    by_cases hdi : p ∣ d i <;> by_cases hei : p ∣ e i
    · have hl : p ∣ Nat.lcm (d i) (e i) := (prime_dvd_lcm_two_iff_tw hpp).mpr (Or.inl hdi)
      simp [hdi, hei, hl]; ring
    · have hl : p ∣ Nat.lcm (d i) (e i) := (prime_dvd_lcm_two_iff_tw hpp).mpr (Or.inl hdi)
      simp [hdi, hei, hl]
    · have hl : p ∣ Nat.lcm (d i) (e i) := (prime_dvd_lcm_two_iff_tw hpp).mpr (Or.inr hei)
      simp [hdi, hei, hl]
    · have hl : ¬ p ∣ Nat.lcm (d i) (e i) := fun h1 => by
        rcases (prime_dvd_lcm_two_iff_tw hpp).mp h1 with h2 | h2
        · exact hdi h2
        · exact hei h2
      simp [hdi, hei, hl]
  let aOf : (Pq → Option (Fin K × Fin 3)) → Fin K → ℕ := fun σ i =>
    ∏ p ∈ (Pq.attach.filter (fun p => ∃ tag : Fin 3, σ p = some (i, tag) ∧ i ≠ j ∧ (tag = 0 ∨ tag = 2))).image Subtype.val, p
  let bOf : (Pq → Option (Fin K × Fin 3)) → Fin K → ℕ := fun σ i =>
    ∏ p ∈ (Pq.attach.filter (fun p => ∃ tag : Fin 3, σ p = some (i, tag) ∧ i ≠ j ∧ (tag = 1 ∨ tag = 2))).image Subtype.val, p
  have hQ2_exp : Q2Twisted K R W h b q j lam =
      ∑ σ : Pq → Option (Fin K × Fin 3),
        (∏ p : Pq, coeff2 p.1 (σ p)) * (Q2Div K R W j lam (aOf σ) (bOf σ) : ℂ) := by
    have hprod_f2 : ∀ d e : Fin K → ℕ,
        (∏ p ∈ Pq, f2Loc h b j p d e) =
          ∑ σ : Pq → Option (Fin K × Fin 3),
            (∏ p : Pq, coeff2 p.1 (σ p)) *
              (if ∀ i : Fin K, aOf σ i ∣ d i ∧ bOf σ i ∣ e i then (1 : ℂ) else 0) := by
      intro d e
      calc (∏ p ∈ Pq, f2Loc h b j p d e)
          = ∏ p : Pq, f2Loc h b j p.1 d e := (Finset.prod_coe_sort Pq _).symm
        _ = ∏ p : Pq, ∑ c : Option (Fin K × Fin 3), if cond2 p.1 d e c then coeff2 p.1 c else 0 :=
            Finset.prod_congr rfl fun p _ => hf2_eq p.1 p.2 d e
        _ = ∑ σ : Pq → Option (Fin K × Fin 3), ∏ p : Pq, if cond2 p.1 d e (σ p) then coeff2 p.1 (σ p) else 0 :=
            Fintype.prod_sum _
        _ = _ := by
            refine Finset.sum_congr rfl fun σ _ => ?_
            have hiff : (∀ p : Pq, cond2 p.1 d e (σ p)) ↔ (∀ i : Fin K, aOf σ i ∣ d i ∧ bOf σ i ∣ e i) := by
              constructor
              · intro hall i
                constructor
                · dsimp only [aOf]
                  rw [prod_primes_dvd_iff (fun p hp => by obtain ⟨x, _, rfl⟩ := mem_image.mp hp; exact hPq_prime x.1 x.2)]
                  intro p hp
                  obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
                  obtain ⟨tag, hσx, hij, htag⟩ := (mem_filter.mp hx).2
                  have hc := hall x; simp only [cond2, hσx, hij, ↓reduceIte] at hc
                  rcases htag with h0 | h2
                  · simp [h0] at hc; exact hc
                  · have h20 : (2 : Fin 3) ≠ 0 := by decide
                    have h21 : (2 : Fin 3) ≠ 1 := by decide
                    simp [h2, h20, h21] at hc; exact hc.1
                · dsimp only [bOf]
                  rw [prod_primes_dvd_iff (fun p hp => by obtain ⟨x, _, rfl⟩ := mem_image.mp hp; exact hPq_prime x.1 x.2)]
                  intro p hp
                  obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
                  obtain ⟨tag, hσx, hij, htag⟩ := (mem_filter.mp hx).2
                  have hc := hall x; simp only [cond2, hσx, hij, ↓reduceIte] at hc
                  rcases htag with h1 | h2
                  · have h10 : (1 : Fin 3) ≠ 0 := by decide
                    simp [h1, h10] at hc; exact hc
                  · have h20 : (2 : Fin 3) ≠ 0 := by decide
                    have h21 : (2 : Fin 3) ≠ 1 := by decide
                    simp [h2, h20, h21] at hc; exact hc.2
              · intro hab x
                dsimp only [cond2]
                cases hσx : σ x with
                | none => trivial
                | some it =>
                  rcases it with ⟨i, tag⟩
                  dsimp only
                  by_cases hij : i = j
                  · simp [hij]
                  · simp only [hij, ↓reduceIte]
                    have hA := (hab i).1; have hB := (hab i).2
                    dsimp only [aOf] at hA; dsimp only [bOf] at hB
                    rw [prod_primes_dvd_iff (fun p hp => by obtain ⟨y, _, rfl⟩ := mem_image.mp hp; exact hPq_prime y.1 y.2)] at hA
                    rw [prod_primes_dvd_iff (fun p hp => by obtain ⟨y, _, rfl⟩ := mem_image.mp hp; exact hPq_prime y.1 y.2)] at hB
                    fin_cases tag
                    · simp only [↓reduceIte]
                      exact hA x.1 (mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_attach _ x, ⟨0, hσx, hij, Or.inl rfl⟩⟩, rfl⟩)
                    · simp only [Fin.reduceEq, ↓reduceIte]
                      exact hB x.1 (mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_attach _ x, ⟨1, hσx, hij, Or.inl rfl⟩⟩, rfl⟩)
                    · simp only [Fin.reduceEq, ↓reduceIte]
                      exact ⟨hA x.1 (mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_attach _ x, ⟨2, hσx, hij, Or.inr rfl⟩⟩, rfl⟩),
                             hB x.1 (mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_attach _ x, ⟨2, hσx, hij, Or.inr rfl⟩⟩, rfl⟩)⟩
            by_cases hc : ∀ p : Pq, cond2 p.1 d e (σ p)
            · rw [if_pos (hiff.mp hc), mul_one]
              exact Finset.prod_congr rfl fun p _ => if_pos (hc p)
            · rw [if_neg (fun h => hc (hiff.mpr h)), mul_zero]
              obtain ⟨p0, hp0⟩ := not_forall.mp hc
              exact Finset.prod_eq_zero (mem_univ p0) (if_neg hp0)
    unfold Q2Twisted Q2Div
    have hstep1 : (∑ d ∈ (TupleBox K R W).filter (fun d => d j = 1),
          ∑ e ∈ (TupleBox K R W).filter (fun e => e j = 1),
            if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then
              ((lam d * lam e / (∏ i : Fin K, ((Nat.lcm (d i) (e i)).totient : ℝ)) : ℝ) : ℂ) * ∏ p ∈ Pq, f2Loc h b j p d e
            else 0) =
        ∑ d ∈ (TupleBox K R W).filter (fun d => d j = 1),
          ∑ e ∈ (TupleBox K R W).filter (fun e => e j = 1),
            ∑ σ : Pq → Option (Fin K × Fin 3),
              (∏ p : Pq, coeff2 p.1 (σ p)) *
                (if (∀ i : Fin K, aOf σ i ∣ d i ∧ bOf σ i ∣ e i) ∧ (∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v)) then
                  ((lam d * lam e / (∏ i : Fin K, ((Nat.lcm (d i) (e i)).totient : ℝ)) : ℝ) : ℂ)
                else 0) := by
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
      by_cases hcr : ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v)
      · rw [if_pos hcr, hprod_f2 d e, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        by_cases hab : ∀ i : Fin K, aOf σ i ∣ d i ∧ bOf σ i ∣ e i
        · rw [if_pos hab, if_pos ⟨hab, hcr⟩, mul_one]; ring
        · simp [hab]
      · rw [if_neg hcr]; symm
        exact Finset.sum_eq_zero fun σ _ => by simp [hcr]
    rw [hstep1]
    have hswap1 : (∑ d ∈ (TupleBox K R W).filter (fun d => d j = 1),
          ∑ e ∈ (TupleBox K R W).filter (fun e => e j = 1),
            ∑ σ : Pq → Option (Fin K × Fin 3),
              (∏ p : Pq, coeff2 p.1 (σ p)) *
                (if (∀ i : Fin K, aOf σ i ∣ d i ∧ bOf σ i ∣ e i) ∧ (∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v)) then
                  ((lam d * lam e / (∏ i : Fin K, ((Nat.lcm (d i) (e i)).totient : ℝ)) : ℝ) : ℂ)
                else 0)) =
        ∑ d ∈ (TupleBox K R W).filter (fun d => d j = 1),
          ∑ σ : Pq → Option (Fin K × Fin 3),
            ∑ e ∈ (TupleBox K R W).filter (fun e => e j = 1),
              (∏ p : Pq, coeff2 p.1 (σ p)) *
                (if (∀ i : Fin K, aOf σ i ∣ d i ∧ bOf σ i ∣ e i) ∧ (∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v)) then
                  ((lam d * lam e / (∏ i : Fin K, ((Nat.lcm (d i) (e i)).totient : ℝ)) : ℝ) : ℂ)
                else 0) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hswap1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp_rw [← Finset.mul_sum]
    congr 1
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> simp
  rw [hQ2_exp]
  refine (norm_sum_le _ _).trans ?_
  let gLoc : ℕ → Option (Fin K × Fin 3) → ℝ := fun p c =>
    match c with
    | none => 1 / ((p : ℝ) - 2)
    | some (i, _) => if i = j then 0 else 6 / ((p : ℝ) - 2)
  have hper_σ : ∀ σ : Pq → Option (Fin K × Fin 3),
      ‖(∏ p : Pq, coeff2 p.1 (σ p)) * (Q2Div K R W j lam (aOf σ) (bOf σ) : ℂ)‖ ≤
        16 * (∏ p : Pq, gLoc p.1 (σ p)) * (mJ1 W B τ R) ^ 2 * (mI1 W B τ R) ^ (K - 1) := by
    intro σ
    rw [norm_mul, norm_prod, Complex.norm_real, Real.norm_eq_abs]
    have hI_nn : 0 ≤ (mI1 W B τ R) ^ (K - 1) :=
      pow_nonneg (Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) _
    have haj : aOf σ j = 1 := by
      dsimp only [aOf]
      have hemp : (Pq.attach.filter (fun p => ∃ tag : Fin 3, σ p = some (j, tag) ∧ j ≠ j ∧ (tag = 0 ∨ tag = 2))).image Subtype.val = ∅ := by
        ext p; simp
      rw [hemp, Finset.prod_empty]
    have hbj : bOf σ j = 1 := by
      dsimp only [bOf]
      have hemp : (Pq.attach.filter (fun p => ∃ tag : Fin 3, σ p = some (j, tag) ∧ j ≠ j ∧ (tag = 1 ∨ tag = 2))).image Subtype.val = ∅ := by
        ext p; simp
      rw [hemp, Finset.prod_empty]
    -- Compute `∏ i, Nat.lcm (aOf σ i) (bOf σ i) = ∏ p ∈ S_σ, p`
    set S_σ : Finset ℕ := (Pq.attach.filter (fun p => ∃ i : Fin K, ∃ tag : Fin 3, σ p = some (i, tag) ∧ i ≠ j)).image Subtype.val
    have hS_sub : S_σ ⊆ Pq := fun p hp => by obtain ⟨x, _, rfl⟩ := mem_image.mp hp; exact x.2
    have hlcm_prod : (∏ i : Fin K, Nat.lcm (aOf σ i) (bOf σ i)) = ∏ p ∈ S_σ, p := by
      let C : Fin K → Finset ℕ := fun i =>
        (Pq.attach.filter (fun p => ∃ tag : Fin 3, σ p = some (i, tag) ∧ i ≠ j)).image Subtype.val
      have hlcm_i : ∀ i : Fin K, Nat.lcm (aOf σ i) (bOf σ i) = ∏ p ∈ C i, p := fun i => by
        dsimp only [aOf, bOf]
        have hsubA : (Pq.attach.filter (fun p => ∃ tag : Fin 3, σ p = some (i, tag) ∧ i ≠ j ∧ (tag = 0 ∨ tag = 2))).image Subtype.val ⊆ Pq :=
          fun p hp => by obtain ⟨x, _, rfl⟩ := mem_image.mp hp; exact x.2
        have hsubB : (Pq.attach.filter (fun p => ∃ tag : Fin 3, σ p = some (i, tag) ∧ i ≠ j ∧ (tag = 1 ∨ tag = 2))).image Subtype.val ⊆ Pq :=
          fun p hp => by obtain ⟨x, _, rfl⟩ := mem_image.mp hp; exact x.2
        rw [lcm_prod_subset_primes hPq_prime hsubA hsubB]
        congr 1; ext p
        simp only [mem_union, mem_image, mem_filter, mem_attach, true_and, C]
        constructor
        · rintro (⟨x, ⟨tag, hσx, hij, _⟩, rfl⟩ | ⟨x, ⟨tag, hσx, hij, _⟩, rfl⟩) <;> exact ⟨x, ⟨tag, hσx, hij⟩, rfl⟩
        · rintro ⟨x, ⟨tag, hσx, hij⟩, rfl⟩
          fin_cases tag
          · exact Or.inl ⟨x, ⟨0, hσx, hij, Or.inl rfl⟩, rfl⟩
          · exact Or.inr ⟨x, ⟨1, hσx, hij, Or.inl rfl⟩, rfl⟩
          · exact Or.inl ⟨x, ⟨2, hσx, hij, Or.inr rfl⟩, rfl⟩
      have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin K)) : Set (Fin K)) C := fun i _ k _ hik => by
        change Disjoint (C i) (C k)
        rw [Finset.disjoint_left]; intro p hi hk
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
        obtain ⟨y, hy, hxy⟩ := mem_image.mp hk
        have hsub : x = y := Subtype.ext hxy.symm
        subst hsub
        obtain ⟨t1, h1, _⟩ := (mem_filter.mp hx).2
        obtain ⟨t2, h2, _⟩ := (mem_filter.mp hy).2
        have hpair : (i, t1) = (k, t2) := Option.some.inj (h1.symm.trans h2)
        exact hik (congrArg Prod.fst hpair)
      have hunion : Finset.univ.biUnion C = S_σ := by
        ext p; simp only [mem_biUnion, mem_univ, true_and, C, S_σ, mem_image, mem_filter, mem_attach]
        constructor
        · rintro ⟨i, x, ⟨tag, hσx, hij⟩, rfl⟩; exact ⟨x, ⟨i, tag, hσx, hij⟩, rfl⟩
        · rintro ⟨x, ⟨i, tag, hσx, hij⟩, rfl⟩; exact ⟨i, x, ⟨tag, hσx, hij⟩, rfl⟩
      calc (∏ i : Fin K, Nat.lcm (aOf σ i) (bOf σ i))
          = ∏ i : Fin K, ∏ p ∈ C i, p := Finset.prod_congr rfl fun i _ => hlcm_i i
        _ = ∏ p ∈ Finset.univ.biUnion C, p := (Finset.prod_biUnion hdisj).symm
        _ = ∏ p ∈ S_σ, p := by rw [hunion]
    have hS_dvd_q : (∏ p ∈ S_σ, p) ∣ q := by
      rw [← Nat.prod_primeFactors_of_squarefree hq_sqf]
      exact Finset.prod_dvd_prod_of_subset S_σ Pq (fun p => p) hS_sub
    have hab_sq : Squarefree (∏ i : Fin K, Nat.lcm (aOf σ i) (bOf σ i)) :=
      hlcm_prod.symm ▸ squarefree_of_dvd hq_sqf hS_dvd_q
    have hab_cop : ∀ i : Fin K, Nat.Coprime (Nat.lcm (aOf σ i) (bOf σ i)) W := fun i =>
      hq_copW.coprime_dvd_left ((Finset.dvd_prod_of_mem (fun l => Nat.lcm (aOf σ l) (bOf σ l)) (mem_univ i)).trans (hlcm_prod.symm ▸ hS_dvd_q))
    have hpf_S : (∏ i : Fin K, Nat.lcm (aOf σ i) (bOf σ i)).primeFactors = S_σ := by
      rw [hlcm_prod]; exact primeFactors_prod_primes fun p hp => hPq_prime p (hS_sub hp)
    have hbd := abs_Q2Div_le (τ := τ) hK hR2 hD10 hDK hB j (aOf σ) (bOf σ) haj hbj hab_sq hab_cop
    rw [hpf_S] at hbd
    have hprod_bound : (∏ p : Pq, ‖coeff2 p.1 (σ p)‖) * (∏ p ∈ S_σ, (3 : ℝ) / ((p : ℝ) - 2)) ≤
        ∏ p : Pq, gLoc p.1 (σ p) := by
      have hS_eq : (∏ p ∈ S_σ, (3 : ℝ) / ((p : ℝ) - 2)) =
          ∏ p : Pq, if p.1 ∈ S_σ then (3 : ℝ) / ((p.1 : ℝ) - 2) else 1 := by
        rw [Finset.prod_coe_sort Pq (fun x => if x ∈ S_σ then (3 : ℝ) / ((x : ℝ) - 2) else 1),
            ← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS_sub]
      rw [hS_eq, ← Finset.prod_mul_distrib]
      refine prod_le_prod_nonneg (fun p _ => mul_nonneg (norm_nonneg _) (by
        split_ifs with hpS
        · have hp10 : (10 : ℝ) < (p.1 : ℝ) := by exact_mod_cast (show 10 < p.1 by have := hPq_gtD p.1 p.2; omega)
          have : (0 : ℝ) < (p.1 : ℝ) - 2 := by linarith
          positivity
        · exact zero_le_one)) (fun p _ => ?_)
      have hp10 : (10 : ℝ) < (p.1 : ℝ) := by exact_mod_cast (show 10 < p.1 by have := hPq_gtD p.1 p.2; omega)
      have h1pos : (0 : ℝ) < (p.1 : ℝ) - 1 := by linarith
      have h2pos : (0 : ℝ) < (p.1 : ℝ) - 2 := by linarith
      cases hσp : σ p with
      | none =>
        have hnotS : p.1 ∉ S_σ := by
          intro hmem; obtain ⟨x, hx, hxp⟩ := mem_image.mp hmem
          have hxe : x = p := Subtype.ext hxp
          subst hxe
          obtain ⟨i, tag, h1, _⟩ := (mem_filter.mp hx).2
          rw [hσp] at h1; cases h1
        rw [if_neg hnotS, mul_one]
        dsimp only [coeff2, gLoc]
        rw [halpha_norm p.1 p.2]
        exact one_div_le_one_div_of_le h2pos (by linarith)
      | some it =>
        rcases it with ⟨i, tag⟩
        by_cases hij : i = j
        · subst hij
          dsimp only [coeff2, gLoc]
          simp
        · have hinS : p.1 ∈ S_σ :=
            mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_attach _ p, ⟨i, tag, hσp, hij⟩⟩, rfl⟩
          rw [if_pos hinS]
          dsimp only [gLoc]
          rw [if_neg hij]
          have hc := hcoeff2_norm_some p.1 p.2 i tag hij
          have hm := mul_le_mul_of_nonneg_right hc (div_nonneg (by norm_num : (0 : ℝ) ≤ 3) h2pos.le)
          linarith [show (2 : ℝ) * (3 / ((p.1 : ℝ) - 2)) = 6 / ((p.1 : ℝ) - 2) by ring]
    have hmul := mul_le_mul_of_nonneg_left hbd
      (Finset.prod_nonneg (s := (Finset.univ : Finset Pq)) fun p _ => norm_nonneg (coeff2 p.1 (σ p)))
    refine hmul.trans ?_
    have hre : (∏ p : Pq, ‖coeff2 p.1 (σ p)‖) *
          (16 * (∏ p ∈ S_σ, (3 : ℝ) / ((p : ℝ) - 2)) * (mJ1 W B τ R) ^ 2 * (mI1 W B τ R) ^ (K - 1)) =
        16 * ((∏ p : Pq, ‖coeff2 p.1 (σ p)‖) * (∏ p ∈ S_σ, (3 : ℝ) / ((p : ℝ) - 2))) *
          (mJ1 W B τ R) ^ 2 * (mI1 W B τ R) ^ (K - 1) := by ring
    rw [hre]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_bound (by norm_num : (0 : ℝ) ≤ 16)) (sq_nonneg _)) hI_nn
  refine (Finset.sum_le_sum fun σ _ => hper_σ σ).trans ?_
  have hfact : (∑ σ : Pq → Option (Fin K × Fin 3),
        16 * (∏ p : Pq, gLoc p.1 (σ p)) * (mJ1 W B τ R) ^ 2 * (mI1 W B τ R) ^ (K - 1)) =
      16 * (∏ p ∈ Pq, ∑ c : Option (Fin K × Fin 3), gLoc p c) *
        (mJ1 W B τ R) ^ 2 * (mI1 W B τ R) ^ (K - 1) := by
    have h1 : ∀ σ : Pq → Option (Fin K × Fin 3),
        16 * (∏ p : Pq, gLoc p.1 (σ p)) * (mJ1 W B τ R) ^ 2 * (mI1 W B τ R) ^ (K - 1) =
        (16 * (mJ1 W B τ R) ^ 2 * (mI1 W B τ R) ^ (K - 1)) * ∏ p : Pq, gLoc p.1 (σ p) := fun _ => by ring
    simp_rw [h1]
    rw [← Finset.mul_sum, ← Fintype.prod_sum,
        Finset.prod_coe_sort Pq (fun p => ∑ c : Option (Fin K × Fin 3), gLoc p c)]
    ring
  rw [hfact]
  have hprod_le : (∏ p ∈ Pq, ∑ c : Option (Fin K × Fin 3), gLoc p c) ≤
      ∏ p ∈ Pq, 19 * (K : ℝ) / ((p : ℝ) - 2) := by
    refine prod_le_prod_nonneg (fun p hp => Finset.sum_nonneg fun c _ => ?_) (fun p hp => ?_)
    · have hp10 : (10 : ℝ) < (p : ℝ) := by exact_mod_cast (show 10 < p by have := hPq_gtD p hp; omega)
      have h2pos : (0 : ℝ) < (p : ℝ) - 2 := by linarith
      cases c with
      | none => dsimp only [gLoc]; positivity
      | some it => dsimp only [gLoc]; split_ifs; exact le_rfl; positivity
    · have hp10 : (10 : ℝ) < (p : ℝ) := by exact_mod_cast (show 10 < p by have := hPq_gtD p hp; omega)
      have h2pos : (0 : ℝ) < (p : ℝ) - 2 := by linarith
      rw [Fintype.sum_option, Fintype.sum_prod_type]
      dsimp only [gLoc]
      have hinner : (∑ i : Fin K, ∑ _tag : Fin 3, if i = j then (0 : ℝ) else 6 / ((p : ℝ) - 2)) ≤
          18 * (K : ℝ) / ((p : ℝ) - 2) := by
        calc _ ≤ ∑ _i : Fin K, ∑ _tag : Fin 3, (6 / ((p : ℝ) - 2)) :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun _ _ => by split_ifs; positivity; exact le_rfl
          _ = ((K : ℝ) * (3 * (6 / ((p : ℝ) - 2)))) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
          _ = 18 * (K : ℝ) / ((p : ℝ) - 2) := by ring
      have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      have hsum : 1 / ((p : ℝ) - 2) + 18 * (K : ℝ) / ((p : ℝ) - 2) ≤ 19 * (K : ℝ) / ((p : ℝ) - 2) := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by linarith) h2pos.le
      linarith
  have hI_nn : 0 ≤ (mI1 W B τ R) ^ (K - 1) :=
    pow_nonneg (Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_le (by norm_num)) (sq_nonneg _)) hI_nn

/-! ### Part 4: Master intermediate squarefree major-arc approximation `F_major_inter_approx` -/

set_option maxHeartbeats 800000 in
private lemma F_major_inter_approx_aux (K : ℕ) (hK_eq : K = 3000) (h : Fin K → ℕ)
    (hinj : Function.Injective h) (hbdH : ∀ i : Fin K, h i ≤ akenoHConst)
    {D R M : ℕ} {C_grh C0 : ℝ}
    (hD_H : akenoHConst ≤ D) (hDK : 100 * (K * K + 1) ≤ D)
    (hR2 : 2 ≤ R) (hRM : R < M) (hM_H : akenoHConst ≤ M)
    (hC_grh : 0 < C_grh)
    (hgrh : ∀ q r X : ℕ, 0 < q → Nat.Coprime r q → 2 ≤ X →
      |(Finset.sum ((Finset.range (X + 1)).filter (fun k => k % q = r % q))
        (fun k => ArithmeticFunction.vonMangoldt k)) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C_grh * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    (hC0 : 1 ≤ C0)
    (hsqf1 : ∀ u : ℕ, 1 ≤ u → sqfHarmonic 1 u ≤ Real.log (u : ℝ) + C0)
    (hdiv_tot : ∀ d : ℕ, 1 ≤ d → Squarefree d → (d : ℝ) / (d.totient : ℝ) ≤ Real.log (d : ℝ) + C0)
    (hI_lo : ((TZPS.primorial D).totient : ℝ) / ((TZPS.primorial D) : ℝ) * Real.log (R : ℝ) / (2 * akenoB) ≤
      mI1 (TZPS.primorial D) akenoB akenoTau R)
    (hJ_hi : mJ1 (TZPS.primorial D) akenoB akenoTau R ≤
      6 * (((TZPS.primorial D).totient : ℝ) / ((TZPS.primorial D) : ℝ)) * Real.log (R : ℝ) / akenoB)
    (V : Finset ℕ) (hV_lt : ∀ v ∈ V, v < TZPS.primorial D)
    (hV_cop : ∀ v ∈ V, ∀ j : Fin K, Nat.Coprime (v + h j) (TZPS.primorial D))
    (hV_eq : V = VSet D)
    {r_W r_perp a : ℕ} (hrW_dvd : r_W ∣ TZPS.primorial D) (hrW_pos : 1 ≤ r_W)
    (hrp_cop : Nat.Coprime r_perp (TZPS.primorial D)) (hrp_sqf : Squarefree r_perp)
    (hrp_pos : 1 ≤ r_perp) (hrp_ltM : r_perp < M)
    (ha_cop : Nat.Coprime a (r_W * r_perp)) :
    let W := TZPS.primorial D
    let E_inter := (W : ℝ) * (R : ℝ) ^ 2 * (Real.log (R : ℝ) + C0 + 1) ^ (6 * K) *
      ((K : ℝ) * (2 * C_grh * Real.sqrt (3 * (M : ℝ)) *
          (Real.log (6 * (W : ℝ) * (R : ℝ) ^ 2 * (r_perp : ℝ) * (M : ℝ))) ^ 2 +
        4 * Real.sqrt (3 * (M : ℝ)) * (Real.log (3 * (M : ℝ))) ^ 2) + 2 * Real.log (3 * (M : ℝ)))
    ∃ c_F : ℂ,
      ‖c_F‖ ≤ 300 * (V.card : ℝ) * (Real.log (3 * (M : ℝ)) / (W : ℝ)) *
        (∏ p ∈ r_perp.primeFactors, 19 * (K : ℝ) / ((p : ℝ) - 2)) *
        (mI1 W akenoB akenoTau R) ^ K ∧
      ∀ β : ℝ,
        ‖F_wSignedOf K h D R M ((a : ℝ) / ((r_W * r_perp : ℕ) : ℝ) + β) - c_F * V_F M β‖ ≤
          (1 + 2 * Real.pi * (M : ℝ) * |β|) * (r_perp : ℝ) * E_inter := by
  classical
  intro W E_inter
  have hK1 : 1 ≤ K := by omega
  have hD10 : 10 ≤ D := by unfold akenoHConst at hD_H; omega
  have hM3 : 3 ≤ M := by unfold akenoHConst at hM_H; omega
  have hW_pos : 1 ≤ W := TZPS.primorial_pos D
  have hW_tot_pos : (0 : ℝ) < (W.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hW_pos
  have hW_posR : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW_pos
  have hbdD : ∀ i : Fin K, h i ≤ D := fun i => (hbdH i).trans hD_H
  have hhM : ∀ i : Fin K, h i ≤ M := fun i => (hbdH i).trans hM_H
  have hcop_Wrp : Nat.Coprime r_W r_perp := hrp_cop.symm.coprime_dvd_left hrW_dvd
  -- Decompose `ee(a * m / (r_W * r_perp)) = ee(aW * m / r_W) * ee(a_perp * m / r_perp)`
  obtain ⟨aW, a_perp, _, _, hcop_Wa, hee_Wa⟩ := ee_div_mul_coprime hrW_pos hrp_pos hcop_Wrp (a := a)
  obtain ⟨_, hap_cop⟩ := hcop_Wa ha_cop
  obtain ⟨b, hb_cop, hb_eq⟩ := ee_div_squarefree_eq_prod hrp_sqf hap_cop
  set y : (Fin K → ℕ) → ℝ := yMaynard W akenoB akenoTau R
  set lam := lambdaOfY K R W y
  have hy_supp : ∀ r, r ∉ TupleBox K R W → y r = 0 := fun _ hr => yMaynard_supp hr
  set c_perp : ℂ :=
    (((1 / (W.totient : ℝ) : ℝ) : ℂ) * ∑ j : Fin K, Q2Twisted K R W h b r_perp j lam) -
    (((Real.log (3 * (M : ℝ)) / (W : ℝ) : ℝ) : ℂ) * Q1Twisted K R W h b r_perp lam)
  set c_F : ℂ := (∑ v ∈ V, ee (((aW : ℝ) * (v : ℝ)) / (r_W : ℝ))) * c_perp
  refine ⟨c_F, ?_, ?_⟩
  · -- Part A: bound `‖c_F‖`
    dsimp only [c_F]
    rw [norm_mul]
    have hV_sum : ‖∑ v ∈ V, ee (((aW : ℝ) * (v : ℝ)) / (r_W : ℝ))‖ ≤ (V.card : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_ee, Finset.sum_const, nsmul_eq_mul, mul_one, le_refl]
    set I := mI1 W akenoB akenoTau R
    set J := mJ1 W akenoB akenoTau R
    set P_prod : ℝ := ∏ p ∈ r_perp.primeFactors, 19 * (K : ℝ) / ((p : ℝ) - 2)
    have hP_nn : 0 ≤ P_prod := Finset.prod_nonneg fun p hp => by
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hp_gt : D < p := by
        by_contra hle
        exact hpp.not_dvd_one (hrp_cop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp)
          ((prime_dvd_primorial_iff hpp).mpr (by omega)))
      have hp10 : (10 : ℝ) < (p : ℝ) := by exact_mod_cast (show 10 < p by omega)
      have : (0 : ℝ) < (p : ℝ) - 2 := by linarith
      positivity
    have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
    have hlogR_le : Real.log (R : ℝ) ≤ Real.log (3 * (M : ℝ)) :=
      Real.log_le_log (by exact_mod_cast (show 0 < R by omega)) (by exact_mod_cast (show R ≤ 3 * M by omega))
    have hlog3M_pos : 0 < Real.log (3 * (M : ℝ)) := lt_of_lt_of_le hlogR_pos hlogR_le
    have hI_pos : 0 < I := lt_of_lt_of_le (by have := akenoB_pos; positivity) hI_lo
    have hJ_nn : 0 ≤ J := Finset.sum_nonneg fun _ _ => div_nonneg (mwt_nonneg akenoB_pos.le hR2) (Nat.cast_nonneg _)
    have hJ_le_12I : J ≤ 12 * I := by
      have h1 : 6 * (((W.totient : ℝ) / (W : ℝ)) * Real.log (R : ℝ) / akenoB) =
          12 * (((W.totient : ℝ) / (W : ℝ)) * Real.log (R : ℝ) / (2 * akenoB)) := by ring
      linarith [hI_lo, hJ_hi, show 6 * ((W.totient : ℝ) / (W : ℝ)) * Real.log (R : ℝ) / akenoB =
        6 * (((W.totient : ℝ) / (W : ℝ)) * Real.log (R : ℝ) / akenoB) by ring]
    have hQ1_bd := norm_Q1Twisted_le (τ := akenoTau) (h := h) (b := b) hK1 hR2 hD10 hDK akenoB_pos.le hrp_sqf hrp_cop
    have hQ2_sum_bd : ‖∑ j : Fin K, Q2Twisted K R W h b r_perp j lam‖ ≤
        (K : ℝ) * (16 * P_prod * J ^ 2 * I ^ (K - 1)) := by
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ _j : Fin K, (16 * P_prod * J ^ 2 * I ^ (K - 1)) :=
            Finset.sum_le_sum fun j _ => norm_Q2Twisted_le (τ := akenoTau) (h := h) (b := b) hK1 hR2 hD10 hDK akenoB_pos.le hrp_sqf hrp_cop j
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hS2_term : ‖(((1 / (W.totient : ℝ) : ℝ) : ℂ) * ∑ j : Fin K, Q2Twisted K R W h b r_perp j lam)‖ ≤
        298 * (Real.log (3 * (M : ℝ)) / (W : ℝ)) * P_prod * I ^ K := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos zero_lt_one hW_tot_pos)]
      have h1 := mul_le_mul_of_nonneg_left hQ2_sum_bd (div_nonneg zero_le_one hW_tot_pos.le)
      refine h1.trans ?_
      have hJ2 : J ^ 2 * I ^ (K - 1) ≤ (72 * ((W.totient : ℝ) / (W : ℝ)) * Real.log (R : ℝ) / akenoB) * I ^ K := by
        have hsq : J ^ 2 ≤ (6 * ((W.totient : ℝ) / (W : ℝ)) * Real.log (R : ℝ) / akenoB) * (12 * I) := by
          rw [sq]; exact mul_le_mul hJ_hi hJ_le_12I hJ_nn (by have := akenoB_pos; positivity)
        have hm := mul_le_mul_of_nonneg_right hsq (pow_nonneg hI_pos.le (K - 1))
        refine hm.trans_eq ?_
        have hIpow : I * I ^ (K - 1) = I ^ K := by
          rw [← pow_succ', Nat.sub_add_cancel hK1]
        calc 6 * ((W.totient : ℝ) / (W : ℝ)) * Real.log (R : ℝ) / akenoB * (12 * I) * I ^ (K - 1)
            = (72 * ((W.totient : ℝ) / (W : ℝ)) * Real.log (R : ℝ) / akenoB) * (I * I ^ (K - 1)) := by ring
          _ = _ := by rw [hIpow]
      have h2 : 1 / (W.totient : ℝ) * ((K : ℝ) * (16 * P_prod * J ^ 2 * I ^ (K - 1))) ≤
          1 / (W.totient : ℝ) * ((K : ℝ) * (16 * P_prod * ((72 * ((W.totient : ℝ) / (W : ℝ)) * Real.log (R : ℝ) / akenoB) * I ^ K))) := by
        have hfac : 0 ≤ 1 / (W.totient : ℝ) * ((K : ℝ) * (16 * P_prod)) := by positivity
        have hle := mul_le_mul_of_nonneg_left hJ2 hfac
        linarith [show 1 / (W.totient : ℝ) * ((K : ℝ) * (16 * P_prod * J ^ 2 * I ^ (K - 1))) =
            1 / (W.totient : ℝ) * ((K : ℝ) * (16 * P_prod)) * (J ^ 2 * I ^ (K - 1)) by ring,
          show 1 / (W.totient : ℝ) * ((K : ℝ) * (16 * P_prod * (72 * ((W.totient : ℝ) / (W : ℝ)) * Real.log (R : ℝ) / akenoB * I ^ K))) =
            1 / (W.totient : ℝ) * ((K : ℝ) * (16 * P_prod)) * (72 * ((W.totient : ℝ) / (W : ℝ)) * Real.log (R : ℝ) / akenoB * I ^ K) by ring]
      refine h2.trans ?_
      have hcancel : 1 / (W.totient : ℝ) * ((K : ℝ) * (16 * P_prod * ((72 * ((W.totient : ℝ) / (W : ℝ)) * Real.log (R : ℝ) / akenoB) * I ^ K))) =
          (1152 * (K : ℝ) / akenoB) * (Real.log (R : ℝ) / (W : ℝ)) * P_prod * I ^ K := by
        field_simp [hW_tot_pos.ne', hW_posR.ne', akenoB_pos.ne']; ring
      rw [hcancel]
      have hconst : 1152 * (K : ℝ) / akenoB ≤ 298 := by
        rw [hK_eq]; unfold akenoB; norm_num
      have hlogW : Real.log (R : ℝ) / (W : ℝ) ≤ Real.log (3 * (M : ℝ)) / (W : ℝ) :=
        div_le_div_of_nonneg_right hlogR_le hW_posR.le
      have hprod1 := mul_le_mul hconst hlogW (div_nonneg hlogR_pos.le hW_posR.le) (by norm_num)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hprod1 hP_nn) (pow_nonneg hI_pos.le K)
    have hS1_term : ‖(((Real.log (3 * (M : ℝ)) / (W : ℝ) : ℝ) : ℂ) * Q1Twisted K R W h b r_perp lam)‖ ≤
        2 * (Real.log (3 * (M : ℝ)) / (W : ℝ)) * P_prod * I ^ K := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hlog3M_pos hW_posR)]
      have hm := mul_le_mul_of_nonneg_left hQ1_bd (div_nonneg hlog3M_pos.le hW_posR.le)
      linarith [show Real.log (3 * (M : ℝ)) / (W : ℝ) * (2 * P_prod * I ^ K) =
        2 * (Real.log (3 * (M : ℝ)) / (W : ℝ)) * P_prod * I ^ K by ring]
    have hc_perp_bd : ‖c_perp‖ ≤ 300 * (Real.log (3 * (M : ℝ)) / (W : ℝ)) * P_prod * I ^ K := by
      dsimp only [c_perp]
      have htri := (norm_sub_le _ _).trans (add_le_add hS2_term hS1_term)
      linarith [show 298 * (Real.log (3 * (M : ℝ)) / (W : ℝ)) * P_prod * I ^ K +
          2 * (Real.log (3 * (M : ℝ)) / (W : ℝ)) * P_prod * I ^ K =
        300 * (Real.log (3 * (M : ℝ)) / (W : ℝ)) * P_prod * I ^ K by ring]
    have hcomb := mul_le_mul hV_sum hc_perp_bd (norm_nonneg _) (Nat.cast_nonneg _)
    linarith [show (V.card : ℝ) * (300 * (Real.log (3 * (M : ℝ)) / (W : ℝ)) * P_prod * I ^ K) =
      300 * (V.card : ℝ) * (Real.log (3 * (M : ℝ)) / (W : ℝ)) * P_prod * I ^ K by ring]
  · -- Part B: exponential-sum approximation via Abel summation on each `v ∈ V`
    intro β
    set B_lam : ℝ := (Real.log (R : ℝ) + C0) ^ (2 * K)
    have hlogR_nn : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ R by omega))
    have hBlam_nn : 0 ≤ B_lam := pow_nonneg (by linarith) _
    have hlam_bd : ∀ d ∈ TupleBox K R W, |lam d| ≤ B_lam := fun d _ =>
      abs_lambdaOfY_le (by omega) y hC0 hsqf1 hdiv_tot (fun r => yMaynard_abs_le_one akenoB_pos.le hR2 r) d
    have hlog3M_nn : 0 ≤ Real.log (3 * (M : ℝ)) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 3 * M by omega))
    set E_per_v : ℝ := (r_perp : ℝ) * (((TupleBox K R W).card : ℝ) ^ 2 * B_lam ^ 2 *
      ((K : ℝ) * (2 * C_grh * Real.sqrt (3 * (M : ℝ)) *
          (Real.log (6 * (W : ℝ) * (R : ℝ) ^ 2 * (r_perp : ℝ) * (M : ℝ))) ^ 2 +
        4 * Real.sqrt (3 * (M : ℝ)) * (Real.log (3 * (M : ℝ))) ^ 2) + 2 * Real.log (3 * (M : ℝ))))
    have hEv_nn : 0 ≤ E_per_v := by dsimp only [E_per_v]; positivity
    -- Split `F_wSignedOf` over `v ∈ V`
    have hF_split : F_wSignedOf K h D R M ((a : ℝ) / ((r_W * r_perp : ℕ) : ℝ) + β) =
        ∑ v ∈ V, ee (((aW : ℝ) * (v : ℝ)) / (r_W : ℝ)) *
          ∑ m ∈ Finset.Icc M (2 * M),
            (((if m % W = v then wSignedOf K h D R M m else 0 : ℝ) : ℂ) *
              ee (((a_perp : ℝ) * (m : ℝ)) / (r_perp : ℝ))) * ee ((m : ℝ) * β) := by
      unfold F_wSignedOf
      have hpoint : ∀ m ∈ Finset.Icc M (2 * M),
          (wSignedOf K h D R M m : ℂ) * ee ((m : ℝ) * ((a : ℝ) / ((r_W * r_perp : ℕ) : ℝ) + β)) =
          ∑ v ∈ V, ee (((aW : ℝ) * (v : ℝ)) / (r_W : ℝ)) *
            ((((if m % W = v then wSignedOf K h D R M m else 0 : ℝ) : ℂ) *
              ee (((a_perp : ℝ) * (m : ℝ)) / (r_perp : ℝ))) * ee ((m : ℝ) * β)) := fun m _ => by
        by_cases hmv : m % W ∈ V
        · rw [Finset.sum_eq_single (m % W)]
          · simp only [↓reduceIte]
            have hphase_split : ee ((m : ℝ) * ((a : ℝ) / ((r_W * r_perp : ℕ) : ℝ) + β)) =
                ee (((aW : ℝ) * ((m % W : ℕ) : ℝ)) / (r_W : ℝ)) *
                  ee (((a_perp : ℝ) * (m : ℝ)) / (r_perp : ℝ)) * ee ((m : ℝ) * β) := by
              have harg : (m : ℝ) * ((a : ℝ) / ((r_W * r_perp : ℕ) : ℝ) + β) =
                  ((a : ℝ) * (m : ℝ)) / ((r_W * r_perp : ℕ) : ℝ) + (m : ℝ) * β := by ring
              rw [harg, ee_add, hee_Wa m]
              congr 2
              exact ee_mod_eq hrW_pos (Nat.mod_mod_of_dvd m hrW_dvd).symm
            rw [hphase_split]; ring
          · intro v _ hne; simp [Ne.symm hne]
          · intro h; exact absurd hmv h
        · have hw0 : wSignedOf K h D R M m = 0 := by
            unfold wSignedOf wRawOf; rw [if_neg (hV_eq ▸ hmv), zero_mul]
          rw [hw0, Complex.ofReal_zero, zero_mul]
          symm; refine Finset.sum_eq_zero fun v hv => ?_
          have hne : m % W ≠ v := fun heq => hmv (heq ▸ hv)
          simp [hne]
      rw [Finset.sum_congr rfl hpoint, Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    have hcF_split : c_F * V_F M β =
        ∑ v ∈ V, ee (((aW : ℝ) * (v : ℝ)) / (r_W : ℝ)) * (c_perp * V_F M β) := by
      dsimp only [c_F]; rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
    rw [hF_split, hcF_split, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hv_bd : ∀ v ∈ V,
        ‖ee (((aW : ℝ) * (v : ℝ)) / (r_W : ℝ)) *
            (∑ m ∈ Finset.Icc M (2 * M),
              (((if m % W = v then wSignedOf K h D R M m else 0 : ℝ) : ℂ) *
                ee (((a_perp : ℝ) * (m : ℝ)) / (r_perp : ℝ))) * ee ((m : ℝ) * β)) -
          ee (((aW : ℝ) * (v : ℝ)) / (r_W : ℝ)) * (c_perp * V_F M β)‖ ≤
        (1 + 2 * Real.pi * (M : ℝ) * |β|) * E_per_v := by
      intro v hv
      have hrew : ee (((aW : ℝ) * (v : ℝ)) / (r_W : ℝ)) *
            (∑ m ∈ Finset.Icc M (2 * M),
              (((if m % W = v then wSignedOf K h D R M m else 0 : ℝ) : ℂ) *
                ee (((a_perp : ℝ) * (m : ℝ)) / (r_perp : ℝ))) * ee ((m : ℝ) * β)) -
          ee (((aW : ℝ) * (v : ℝ)) / (r_W : ℝ)) * (c_perp * V_F M β) =
          ee (((aW : ℝ) * (v : ℝ)) / (r_W : ℝ)) *
            ∑ m ∈ Finset.Icc M (2 * M),
              (((if m % W = v then wSignedOf K h D R M m else 0 : ℝ) : ℂ) *
                ee (((a_perp : ℝ) * (m : ℝ)) / (r_perp : ℝ)) - c_perp) * ee ((m : ℝ) * β) := by
        unfold V_F; rw [← mul_sub]; congr 1
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => (sub_mul _ _ _).symm
      rw [hrew, norm_mul, norm_ee, one_mul]
      have habel := norm_sum_mul_ee_le (a := M) (b := 2 * M) (by omega)
        (c := fun m => ((if m % W = v then wSignedOf K h D R M m else 0 : ℝ) : ℂ) *
          ee (((a_perp : ℝ) * (m : ℝ)) / (r_perp : ℝ)) - c_perp)
        (β := β) (E := E_per_v) hEv_nn (fun t ht => ?_)
      · refine habel.trans_eq ?_
        have hsub : ((2 * M - M : ℕ) : ℝ) = (M : ℝ) := by exact_mod_cast (show 2 * M - M = M by omega)
        rw [hsub]
      · have htI := mem_Icc.mp ht
        rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
            show t + 1 - M = t - M + 1 by omega]
        have hv_in_VSet : v ∈ VSet D := hV_eq ▸ hv
        have hsum_wS : (∑ m ∈ Finset.Icc M t,
              ((if m % W = v then wSignedOf K h D R M m else 0 : ℝ) : ℂ) *
                ee (((a_perp : ℝ) * (m : ℝ)) / (r_perp : ℝ))) =
            (∑ j : Fin K, ∑ m ∈ (Finset.Icc M t).filter (fun m => m % W = v),
              (((∑ d ∈ SqfTupleBox K R W, if ∀ i : Fin K, d i ∣ m + h i then lam d else 0) ^ 2 * thetaPrime (m + h j) : ℝ) : ℂ) *
                ee (((a_perp : ℝ) * (m : ℝ)) / (r_perp : ℝ))) -
            (Real.log (3 * (M : ℝ)) : ℂ) * ∑ m ∈ (Finset.Icc M t).filter (fun m => m % W = v),
              (((∑ d ∈ SqfTupleBox K R W, if ∀ i : Fin K, d i ∣ m + h i then lam d else 0) ^ 2 : ℝ) : ℂ) *
                ee (((a_perp : ℝ) * (m : ℝ)) / (r_perp : ℝ)) := by
          have hfilt : (∑ m ∈ Finset.Icc M t,
                ((if m % W = v then wSignedOf K h D R M m else 0 : ℝ) : ℂ) *
                  ee (((a_perp : ℝ) * (m : ℝ)) / (r_perp : ℝ))) =
              ∑ m ∈ (Finset.Icc M t).filter (fun m => m % W = v),
                (wSignedOf K h D R M m : ℂ) * ee (((a_perp : ℝ) * (m : ℝ)) / (r_perp : ℝ)) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun m _ => by split_ifs <;> simp
          rw [hfilt, Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hmv : m % W = v := (mem_filter.mp hm).2
          unfold wSignedOf wRawOf
          rw [if_pos (hmv.symm ▸ hv_in_VSet)]
          push_cast
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
          dsimp only [lam, y, W]
          ring
        rw [hsum_wS]
        have hcp_mul : (((t - M + 1 : ℕ) : ℂ) * c_perp) =
            (∑ j : Fin K, ((((t - M + 1 : ℕ) : ℝ) / (W.totient : ℝ) : ℝ) : ℂ) * Q2Twisted K R W h b r_perp j lam) -
            (Real.log (3 * (M : ℝ)) : ℂ) * (((((t - M + 1 : ℕ) : ℝ) / (W : ℝ) : ℝ) : ℂ) * Q1Twisted K R W h b r_perp lam) := by
          dsimp only [c_perp]; rw [mul_sub, Finset.mul_sum]
          congr 1
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ => ?_
            rw [← mul_assoc]; congr 1; push_cast; ring
          · push_cast; ring
        rw [hcp_mul]
        have hre_sub : ((∑ j : Fin K, ∑ m ∈ (Finset.Icc M t).filter (fun m => m % W = v),
                (((∑ d ∈ SqfTupleBox K R W, if ∀ i : Fin K, d i ∣ m + h i then lam d else 0) ^ 2 * thetaPrime (m + h j) : ℝ) : ℂ) *
                  ee (((a_perp : ℝ) * (m : ℝ)) / (r_perp : ℝ))) -
              (Real.log (3 * (M : ℝ)) : ℂ) * ∑ m ∈ (Finset.Icc M t).filter (fun m => m % W = v),
                (((∑ d ∈ SqfTupleBox K R W, if ∀ i : Fin K, d i ∣ m + h i then lam d else 0) ^ 2 : ℝ) : ℂ) *
                  ee (((a_perp : ℝ) * (m : ℝ)) / (r_perp : ℝ))) -
            ((∑ j : Fin K, ((((t - M + 1 : ℕ) : ℝ) / (W.totient : ℝ) : ℝ) : ℂ) * Q2Twisted K R W h b r_perp j lam) -
              (Real.log (3 * (M : ℝ)) : ℂ) * (((((t - M + 1 : ℕ) : ℝ) / (W : ℝ) : ℝ) : ℂ) * Q1Twisted K R W h b r_perp lam)) =
            (∑ j : Fin K, ((∑ m ∈ (Finset.Icc M t).filter (fun m => m % W = v),
                (((∑ d ∈ SqfTupleBox K R W, if ∀ i : Fin K, d i ∣ m + h i then lam d else 0) ^ 2 * thetaPrime (m + h j) : ℝ) : ℂ) *
                  ee (((a_perp : ℝ) * (m : ℝ)) / (r_perp : ℝ))) -
              ((((t - M + 1 : ℕ) : ℝ) / (W.totient : ℝ) : ℝ) : ℂ) * Q2Twisted K R W h b r_perp j lam)) -
            (Real.log (3 * (M : ℝ)) : ℂ) * ((∑ m ∈ (Finset.Icc M t).filter (fun m => m % W = v),
                (((∑ d ∈ SqfTupleBox K R W, if ∀ i : Fin K, d i ∣ m + h i then lam d else 0) ^ 2 : ℝ) : ℂ) *
                  ee (((a_perp : ℝ) * (m : ℝ)) / (r_perp : ℝ))) -
              ((((t - M + 1 : ℕ) : ℝ) / (W : ℝ) : ℝ) : ℂ) * Q1Twisted K R W h b r_perp lam) := by
          rw [Finset.sum_sub_distrib]; ring
        rw [hre_sub]
        refine (norm_sub_le _ _).trans ?_
        have hS1_err := S1_twisted_Icc_t_approx hinj hbdD (by omega) htI.1 (hV_lt v hv)
          hrp_sqf hrp_cop hb_cop hb_eq y hy_supp hBlam_nn hlam_bd
        have hS2_err : ‖∑ j : Fin K, ((∑ m ∈ (Finset.Icc M t).filter (fun m => m % W = v),
              (((∑ d ∈ SqfTupleBox K R W, if ∀ i : Fin K, d i ∣ m + h i then lam d else 0) ^ 2 * thetaPrime (m + h j) : ℝ) : ℂ) *
                ee (((a_perp : ℝ) * (m : ℝ)) / (r_perp : ℝ))) -
            ((((t - M + 1 : ℕ) : ℝ) / (W.totient : ℝ) : ℝ) : ℂ) * Q2Twisted K R W h b r_perp j lam)‖ ≤
            (K : ℝ) * ((r_perp : ℝ) * ((TupleBox K R W).card : ℝ) ^ 2 * B_lam ^ 2 *
              (2 * C_grh * Real.sqrt (3 * (M : ℝ)) *
                  (Real.log (6 * (W : ℝ) * (R : ℝ) ^ 2 * (r_perp : ℝ) * (M : ℝ))) ^ 2 +
                4 * Real.sqrt (3 * (M : ℝ)) * (Real.log (3 * (M : ℝ))) ^ 2)) := by
          refine (norm_sum_le _ _).trans ?_
          calc _ ≤ ∑ _j : Fin K, ((r_perp : ℝ) * ((TupleBox K R W).card : ℝ) ^ 2 * B_lam ^ 2 *
                (2 * C_grh * Real.sqrt (3 * (M : ℝ)) *
                    (Real.log (6 * (W : ℝ) * (R : ℝ) ^ 2 * (r_perp : ℝ) * (M : ℝ))) ^ 2 +
                  4 * Real.sqrt (3 * (M : ℝ)) * (Real.log (3 * (M : ℝ))) ^ 2)) :=
              Finset.sum_le_sum fun j _ => S2_twisted_Icc_t_approx hinj hbdD hRM hM3 htI.1 htI.2 hhM (hV_lt v hv) j
                (hV_cop v hv j) hrp_sqf hrp_cop hrp_ltM hb_cop hb_eq hC_grh hgrh y hy_supp hBlam_nn hlam_bd
            _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog3M_nn]
        have hS1_mul := mul_le_mul_of_nonneg_left hS1_err hlog3M_nn
        dsimp only [E_per_v]
        linarith
    have hsum_V : (∑ v ∈ V,
          ‖ee (((aW : ℝ) * (v : ℝ)) / (r_W : ℝ)) *
              (∑ m ∈ Finset.Icc M (2 * M),
                (((if m % W = v then wSignedOf K h D R M m else 0 : ℝ) : ℂ) *
                  ee (((a_perp : ℝ) * (m : ℝ)) / (r_perp : ℝ))) * ee ((m : ℝ) * β)) -
            ee (((aW : ℝ) * (v : ℝ)) / (r_W : ℝ)) * (c_perp * V_F M β)‖) ≤
        (V.card : ℝ) * ((1 + 2 * Real.pi * (M : ℝ) * |β|) * E_per_v) := by
      calc _ ≤ ∑ _v ∈ V, ((1 + 2 * Real.pi * (M : ℝ) * |β|) * E_per_v) := Finset.sum_le_sum hv_bd
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    refine hsum_V.trans ?_
    have hV_le_W : (V.card : ℝ) ≤ (W : ℝ) := by rw [hV_eq]; exact_mod_cast VSet_card_le D
    have hTB_B : ((TupleBox K R W).card : ℝ) ^ 2 * B_lam ^ 2 ≤
        (R : ℝ) ^ 2 * (Real.log (R : ℝ) + C0 + 1) ^ (6 * K) := by
      have hTB := card_TupleBox_le (K := K) (W := W) (by omega : 1 ≤ R)
      have h2 : ((TupleBox K R W).card : ℝ) ≤ (R : ℝ) * (Real.log (R : ℝ) + C0 + 1) ^ K :=
        hTB.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) K) (Nat.cast_nonneg R))
      have h3 : ((TupleBox K R W).card : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 * (Real.log (R : ℝ) + C0 + 1) ^ (2 * K) := by
        have hs := pow_le_pow_left₀ (Nat.cast_nonneg _) h2 2
        rw [mul_pow, ← pow_mul, mul_comm K 2] at hs; exact hs
      have h4 : B_lam ^ 2 ≤ (Real.log (R : ℝ) + C0 + 1) ^ (4 * K) := by
        dsimp only [B_lam]; rw [← pow_mul, show 2 * K * 2 = 4 * K by ring]
        exact pow_le_pow_left₀ (by linarith) (by linarith) (4 * K)
      refine (mul_le_mul h3 h4 (sq_nonneg B_lam) (by positivity)).trans_eq ?_
      rw [mul_assoc, ← pow_add]; congr 2; ring
    have hfac_nn : 0 ≤ (K : ℝ) * (2 * C_grh * Real.sqrt (3 * (M : ℝ)) *
        (Real.log (6 * (W : ℝ) * (R : ℝ) ^ 2 * (r_perp : ℝ) * (M : ℝ))) ^ 2 +
      4 * Real.sqrt (3 * (M : ℝ)) * (Real.log (3 * (M : ℝ))) ^ 2) + 2 * Real.log (3 * (M : ℝ)) := by positivity
    have hE_le : (V.card : ℝ) * E_per_v ≤ (r_perp : ℝ) * E_inter := by
      dsimp only [E_per_v, E_inter]
      have h1 := mul_le_mul hV_le_W (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hTB_B hfac_nn) (Nat.cast_nonneg r_perp))
        (by positivity) (Nat.cast_nonneg W)
      exact h1.trans_eq (by ring)
    have hpi_nn : 0 ≤ 1 + 2 * Real.pi * (M : ℝ) * |β| := by positivity
    have hm := mul_le_mul_of_nonneg_left hE_le hpi_nn
    linarith only [hm, show (V.card : ℝ) * ((1 + 2 * Real.pi * (M : ℝ) * |β|) * E_per_v) =
      (1 + 2 * Real.pi * (M : ℝ) * |β|) * ((V.card : ℝ) * E_per_v) by ring,
      show (1 + 2 * Real.pi * (M : ℝ) * |β|) * ((r_perp : ℝ) * E_inter) =
      (1 + 2 * Real.pi * (M : ℝ) * |β|) * (r_perp : ℝ) * E_inter by ring]

/-- Master intermediate squarefree major-arc (`r = r_W * r_perp`, `r_W ∣ W`, `Coprime r_perp W`,
`Squarefree r_perp`) exponential-sum approximation for `F_wSigned`. -/
lemma F_major_inter_approx {D R M : ℕ} {C_grh C0 : ℝ}
    (hD_H : akenoHConst ≤ D) (hDK : 100 * (akenoK * akenoK + 1) ≤ D)
    (hR2 : 2 ≤ R) (hRM : R < M) (hM_H : akenoHConst ≤ M)
    (hC_grh : 0 < C_grh)
    (hgrh : ∀ q r X : ℕ, 0 < q → Nat.Coprime r q → 2 ≤ X →
      |(Finset.sum ((Finset.range (X + 1)).filter (fun k => k % q = r % q))
        (fun k => ArithmeticFunction.vonMangoldt k)) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C_grh * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    (hC0 : 1 ≤ C0)
    (hsqf1 : ∀ u : ℕ, 1 ≤ u → sqfHarmonic 1 u ≤ Real.log (u : ℝ) + C0)
    (hdiv_tot : ∀ d : ℕ, 1 ≤ d → Squarefree d → (d : ℝ) / (d.totient : ℝ) ≤ Real.log (d : ℝ) + C0)
    (hI_lo : ((TZPS.primorial D).totient : ℝ) / ((TZPS.primorial D) : ℝ) * Real.log (R : ℝ) / (2 * akenoB) ≤
      mI1 (TZPS.primorial D) akenoB akenoTau R)
    (hJ_hi : mJ1 (TZPS.primorial D) akenoB akenoTau R ≤
      6 * (((TZPS.primorial D).totient : ℝ) / ((TZPS.primorial D) : ℝ)) * Real.log (R : ℝ) / akenoB)
    {r_W r_perp a : ℕ} (hrW_dvd : r_W ∣ TZPS.primorial D) (hrW_pos : 1 ≤ r_W)
    (hrp_cop : Nat.Coprime r_perp (TZPS.primorial D)) (hrp_sqf : Squarefree r_perp)
    (hrp_pos : 1 ≤ r_perp) (hrp_ltM : r_perp < M)
    (ha_cop : Nat.Coprime a (r_W * r_perp)) :
    let W := TZPS.primorial D
    let E_inter := (W : ℝ) * (R : ℝ) ^ 2 * (Real.log (R : ℝ) + C0 + 1) ^ (6 * akenoK) *
      ((akenoK : ℝ) * (2 * C_grh * Real.sqrt (3 * (M : ℝ)) *
          (Real.log (6 * (W : ℝ) * (R : ℝ) ^ 2 * (r_perp : ℝ) * (M : ℝ))) ^ 2 +
        4 * Real.sqrt (3 * (M : ℝ)) * (Real.log (3 * (M : ℝ))) ^ 2) + 2 * Real.log (3 * (M : ℝ)))
    ∃ c_F : ℂ,
      ‖c_F‖ ≤ 300 * ((VSet D).card : ℝ) * (Real.log (3 * (M : ℝ)) / (W : ℝ)) *
        (∏ p ∈ r_perp.primeFactors, 19 * (akenoK : ℝ) / ((p : ℝ) - 2)) *
        (mI1 W akenoB akenoTau R) ^ akenoK ∧
      ∀ β : ℝ,
        ‖F_wSigned D R M ((a : ℝ) / ((r_W * r_perp : ℕ) : ℝ) + β) - c_F * V_F M β‖ ≤
          (1 + 2 * Real.pi * (M : ℝ) * |β|) * (r_perp : ℝ) * E_inter :=
  F_major_inter_approx_aux akenoK rfl akenoH akenoH_injective akenoH_le
    hD_H hDK hR2 hRM hM_H hC_grh hgrh hC0 hsqf1 hdiv_tot hI_lo hJ_hi
    (VSet D) (fun _ hv => mem_range.mp (mem_filter.mp hv).1)
    (fun _ hv j => (mem_filter.mp hv).2 j) rfl
    hrW_dvd hrW_pos hrp_cop hrp_sqf hrp_pos hrp_ltM ha_cop

end AkenoGap
