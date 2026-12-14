import Mathlib
import Conjectures.Goldbach.FixedEvenDownwardClosedOptimalSelbergSquare
import Conjectures.Goldbach.Mertens1874ThreePrimeTheorems








namespace Conjectures.Goldbach.Maynard11over21

open Finset Filter
open scoped BigOperators Classical

noncomputable section


lemma log_succ_le_harmonic (n : ℕ) :
    Real.log ((n : ℝ) + 1) ≤ ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hstep : Real.log ((m : ℝ) + 2) - Real.log ((m : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
      rw [← Real.log_div (by positivity) hm1.ne']
      have hdiv : ((m : ℝ) + 2) / ((m : ℝ) + 1) = 1 + 1 / ((m : ℝ) + 1) := by
        field_simp [hm1.ne']; ring
      rw [hdiv]
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / ((m : ℝ) + 1) by positivity)]
    push_cast
    have h2 : (m : ℝ) + 1 + 1 = (m : ℝ) + 2 := by ring
    rw [h2]
    linarith


lemma harmonic_le_log_add_one {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ)) ≤ Real.log (n : ℝ) + 1 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hstep : 1 / ((m : ℝ) + 1) ≤ Real.log ((m : ℝ) + 1) - Real.log (m : ℝ) := by
      have hratio : (0 : ℝ) < (m : ℝ) / ((m : ℝ) + 1) := by positivity
      have hlog := Real.log_le_sub_one_of_pos hratio
      rw [Real.log_div hmpos.ne' (by positivity)] at hlog
      have halg : 1 - (m : ℝ) / ((m : ℝ) + 1) = 1 / ((m : ℝ) + 1) := by
        field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]; ring
      linarith
    push_cast
    linarith


private lemma geom_sum_inv_prime_le {p : ℕ} (hp : 2 ≤ p) (K : ℕ) :
    (∑ k ∈ Finset.Icc 1 K, ((p : ℝ)⁻¹) ^ k) ≤ (1 : ℝ) / ((p : ℝ) - 1) := by
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have h1 : (p : ℝ)⁻¹ ≠ 1 := by
    intro he
    have := congrArg (fun x => (p : ℝ) * x) he
    simp [mul_inv_cancel₀ hp0.ne'] at this
    linarith
  have hshift : (∑ k ∈ Finset.Icc 1 K, ((p : ℝ)⁻¹) ^ k) =
      (p : ℝ)⁻¹ * (∑ j ∈ Finset.range K, ((p : ℝ)⁻¹) ^ j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc] at hk; exact Finset.mem_range.mpr (by omega)
    · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
    · intro j hj
      have hj' := Finset.mem_range.mp hj
      refine ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk1, pow_succ']
  rw [hshift, geom_sum_eq h1]
  have hpow0 : (0 : ℝ) ≤ ((p : ℝ)⁻¹) ^ K := by positivity
  have hneg : (p : ℝ)⁻¹ - 1 = -(((p : ℝ) - 1) / (p : ℝ)) := by
    field_simp [hp0.ne']; ring
  have hval : (p : ℝ)⁻¹ * ((((p : ℝ)⁻¹) ^ K - 1) / ((p : ℝ)⁻¹ - 1)) =
      (1 - ((p : ℝ)⁻¹) ^ K) / ((p : ℝ) - 1) := by
    rw [hneg]
    field_simp [hp0.ne', hpm1.ne']
    ring
  rw [hval]
  exact div_le_div_of_nonneg_right (by linarith) hpm1.le



private lemma sum_inv_fixed_primeFactors_le (R : ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) :
    (∑ n ∈ (Finset.Icc 1 R).filter (fun n => n.primeFactors = S), (1 : ℝ) / (n : ℝ)) ≤
      ∏ p ∈ S, (1 : ℝ) / ((p : ℝ) - 1) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    have hSub : (Finset.Icc 1 R).filter (fun n => n.primeFactors = ∅) ⊆ {1} := by
      intro n hn
      obtain ⟨hI, hpf⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn1, _⟩ := Finset.mem_Icc.mp hI
      rw [Finset.mem_singleton]
      by_contra hne
      have hge2 : 2 ≤ n := by omega
      obtain ⟨p, hpPr, hpDvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
      have hpMem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hpPr, hpDvd, by omega⟩
      rw [hpf] at hpMem
      exact Finset.notMem_empty p hpMem
    calc
      (∑ n ∈ (Finset.Icc 1 R).filter (fun n => n.primeFactors = ∅), (1 : ℝ) / (n : ℝ))
          ≤ ∑ n ∈ ({1} : Finset ℕ), (1 : ℝ) / (n : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => by positivity)
      _ = 1 := by simp
  | insert p T hpT ih =>
    have hpPr : p.Prime := hS p (Finset.mem_insert_self p T)
    have hT : ∀ q ∈ T, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hpT]
    let A := (Finset.Icc 1 R).filter (fun n => n.primeFactors = insert p T)
    let B := (Finset.Icc 1 R).filter (fun m => m.primeFactors = T)
    let f : ℕ × ℕ → ℕ := fun km => p ^ km.1 * km.2
    have hCover : A ⊆ ((Finset.Icc 1 R) ×ˢ B).image f := by
      intro n hn
      obtain ⟨hI, hpf⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn1, hnR⟩ := Finset.mem_Icc.mp hI
      let k := n.factorization p
      let m := n / p ^ k
      have hpMem : p ∈ n.primeFactors := hpf.symm ▸ Finset.mem_insert_self p T
      have hk1 : 1 ≤ k := Nat.succ_le_of_lt (hpPr.factorization_pos_of_dvd (by omega)
        (Nat.dvd_of_mem_primeFactors hpMem))
      have hpkDvd : p ^ k ∣ n := Nat.ordProj_dvd n p
      have hpkLe : p ^ k ≤ n := Nat.le_of_dvd (by omega) hpkDvd
      have hkR : k ≤ R := (Nat.lt_pow_self hpPr.one_lt).le.trans (hpkLe.trans hnR)
      have hmul : p ^ k * m = n := Nat.mul_div_cancel' hpkDvd
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 => by
        rw [hm0, mul_zero] at hmul; omega
      have hmR : m ≤ R := (Nat.div_le_self n (p ^ k)).trans hnR
      have hpNotDvdM : ¬ p ∣ m := by
        intro hdvd
        have hsucc : p ^ (k + 1) ∣ n := by
          rw [← hmul, pow_succ]
          exact mul_dvd_mul_left (p ^ k) hdvd
        have hle := (hpPr.pow_dvd_iff_le_factorization (by omega)).mp hsucc
        omega
      have hmpf : m.primeFactors = T := by
        ext q
        constructor
        · intro hq
          have hqPr := Nat.prime_of_mem_primeFactors hq
          have hqDvd := Nat.dvd_of_mem_primeFactors hq
          have hqInN : q ∈ n.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hqPr, hqDvd.trans ⟨p ^ k, by rw [mul_comm]; exact hmul.symm⟩, by omega⟩
          rw [hpf, Finset.mem_insert] at hqInN
          rcases hqInN with rfl | hqT
          · exact absurd hqDvd hpNotDvdM
          · exact hqT
        · intro hqT
          have hqPr := hT q hqT
          have hqInN : q ∈ n.primeFactors := hpf.symm ▸ Finset.mem_insert_of_mem hqT
          have hqDvdN : q ∣ p ^ k * m := hmul.symm ▸ Nat.dvd_of_mem_primeFactors hqInN
          have hqNeP : q ≠ p := fun h => hpT (h ▸ hqT)
          have hcop : Nat.Coprime q (p ^ k) :=
            ((Nat.coprime_primes hqPr hpPr).mpr hqNeP).pow_right k
          have hqDvdM : q ∣ m := hcop.dvd_of_dvd_mul_left hqDvdN
          exact Nat.mem_primeFactors.mpr ⟨hqPr, hqDvdM, by omega⟩
      exact Finset.mem_image.mpr ⟨(k, m),
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hkR⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hmR⟩, hmpf⟩⟩, hmul⟩
    have hInj : ∀ x ∈ (Finset.Icc 1 R) ×ˢ B, ∀ y ∈ (Finset.Icc 1 R) ×ˢ B, f x = f y → x = y := by
      rintro ⟨k₁, m₁⟩ h1 ⟨k₂, m₂⟩ h2 heq
      obtain ⟨hk1, hm1⟩ := Finset.mem_product.mp h1
      obtain ⟨hk2, hm2⟩ := Finset.mem_product.mp h2
      obtain ⟨hm1I, hm1pf⟩ := Finset.mem_filter.mp hm1
      obtain ⟨hm2I, hm2pf⟩ := Finset.mem_filter.mp hm2
      have hm1Pos : m₁ ≠ 0 := by have := (Finset.mem_Icc.mp hm1I).1; omega
      have hm2Pos : m₂ ≠ 0 := by have := (Finset.mem_Icc.mp hm2I).1; omega
      have hnd1 : ¬ p ∣ m₁ := fun h => hpT (hm1pf ▸ Nat.mem_primeFactors.mpr ⟨hpPr, h, hm1Pos⟩)
      have hnd2 : ¬ p ∣ m₂ := fun h => hpT (hm2pf ▸ Nat.mem_primeFactors.mpr ⟨hpPr, h, hm2Pos⟩)
      dsimp only [f] at heq
      have hfk : (p ^ k₁ * m₁).factorization p = (p ^ k₂ * m₂).factorization p :=
        congrArg (fun t => t.factorization p) heq
      rw [Nat.factorization_mul (pow_ne_zero _ hpPr.ne_zero) hm1Pos,
        Nat.factorization_mul (pow_ne_zero _ hpPr.ne_zero) hm2Pos,
        Finsupp.add_apply, Finsupp.add_apply,
        hpPr.factorization_pow, hpPr.factorization_pow,
        Finsupp.single_eq_same, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd hnd1,
        Nat.factorization_eq_zero_of_not_dvd hnd2, add_zero, add_zero] at hfk
      subst hfk
      have hmEq : m₁ = m₂ := Nat.mul_left_cancel (pow_pos hpPr.pos k₁) heq
      subst hmEq
      rfl
    calc
      (∑ n ∈ A, (1 : ℝ) / (n : ℝ))
          ≤ ∑ n ∈ ((Finset.Icc 1 R) ×ˢ B).image f, (1 : ℝ) / (n : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hCover (fun _ _ _ => by positivity)
      _ = ∑ km ∈ (Finset.Icc 1 R) ×ˢ B, (1 : ℝ) / (f km : ℝ) :=
        Finset.sum_image (f := fun n : ℕ => (1 : ℝ) / (n : ℝ)) hInj
      _ = (∑ k ∈ Finset.Icc 1 R, ((p : ℝ)⁻¹) ^ k) * (∑ m ∈ B, (1 : ℝ) / (m : ℝ)) := by
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        dsimp [f]; push_cast; rw [inv_pow]; ring
      _ ≤ ((1 : ℝ) / ((p : ℝ) - 1)) * (∏ q ∈ T, (1 : ℝ) / ((q : ℝ) - 1)) := by
        refine mul_le_mul (geom_sum_inv_prime_le hpPr.two_le R) (ih hT)
          (Finset.sum_nonneg fun _ _ => by positivity) ?_
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpPr.two_le
        have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        positivity


def smoothPrimeSets (z R : ℕ) : Finset (Finset ℕ) :=
  (((Finset.Icc 2 z).filter Nat.Prime).powerset).filter (fun d => (∏ p ∈ d, p) ≤ R)



lemma selberg_denom_ge_smooth_reciprocal (z R : ℕ) :
    (∑ n ∈ (Finset.Icc 1 R).filter (fun n => ∀ p, p.Prime → p ∣ n → p ≤ z), (1 : ℝ) / (n : ℝ)) ≤
      ∑ d ∈ smoothPrimeSets z R, ∏ p ∈ d, (1 : ℝ) / ((p : ℝ) - 1) := by
  let A := (Finset.Icc 1 R).filter (fun n => ∀ p, p.Prime → p ∣ n → p ≤ z)
  let D := smoothPrimeSets z R
  have hMap : ∀ n ∈ A, n.primeFactors ∈ D := by
    intro n hn
    obtain ⟨hI, hsm⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn1, hnR⟩ := Finset.mem_Icc.mp hI
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
    · intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hdvd := Nat.dvd_of_mem_primeFactors hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, hsm p hpr hdvd⟩, hpr⟩
    · exact (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)).trans hnR
  have hFiber : (∑ n ∈ A, (1 : ℝ) / (n : ℝ)) =
      ∑ d ∈ D, ∑ n ∈ A.filter (fun n => n.primeFactors = d), (1 : ℝ) / (n : ℝ) :=
    (Finset.sum_fiberwise_of_maps_to hMap (fun n => (1 : ℝ) / (n : ℝ))).symm
  rw [hFiber]
  refine Finset.sum_le_sum fun d hd => ?_
  have hdP : ∀ p ∈ d, p.Prime := fun p hp =>
    (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hd).1 hp)).2
  have hSub : A.filter (fun n => n.primeFactors = d) ⊆
      (Finset.Icc 1 R).filter (fun n => n.primeFactors = d) := by
    intro n hn
    obtain ⟨hnA, hpf⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hnA).1, hpf⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => by positivity)).trans
    (sum_inv_fixed_primeFactors_le R d hdP)



lemma smooth_reciprocal_sq_ge (z : ℕ) :
    (∑ n ∈ Finset.Icc 1 (z ^ 2), (1 : ℝ) / (n : ℝ)) -
      (∑ p ∈ (Finset.Ioc z (z ^ 2)).filter Nat.Prime,
        ((1 : ℝ) / (p : ℝ)) * (∑ k ∈ Finset.Icc 1 (z ^ 2 / p), (1 : ℝ) / (k : ℝ))) ≤
    ∑ n ∈ (Finset.Icc 1 (z ^ 2)).filter (fun n => ∀ p, p.Prime → p ∣ n → p ≤ z), (1 : ℝ) / (n : ℝ) := by
  let U := Finset.Icc 1 (z ^ 2)
  let Sm := U.filter (fun n => ∀ p, p.Prime → p ∣ n → p ≤ z)
  let Big := U.filter (fun n => ∃ p, p.Prime ∧ p ∣ n ∧ z < p)
  have hSplit : (∑ n ∈ U, (1 : ℝ) / (n : ℝ)) =
      (∑ n ∈ Sm, (1 : ℝ) / (n : ℝ)) + (∑ n ∈ Big, (1 : ℝ) / (n : ℝ)) := by
    have hBigEq : Big = U.filter (fun n => ¬ ∀ p, p.Prime → p ∣ n → p ≤ z) := by
      ext n; simp only [Big, Finset.mem_filter, not_forall, not_le]
      exact and_congr_right fun _ => ⟨fun ⟨p, h1, h2, h3⟩ => ⟨p, h1, h2, h3⟩,
        fun ⟨p, h1, h2, h3⟩ => ⟨p, h1, h2, h3⟩⟩
    rw [hBigEq]
    exact (Finset.sum_filter_add_sum_filter_not U _ _).symm
  have hCover : Big ⊆ ((Finset.Ioc z (z ^ 2)).filter Nat.Prime).biUnion
      (fun p => (Finset.Icc 1 (z ^ 2 / p)).image (fun k => p * k)) := by
    intro n hn
    obtain ⟨hnI, p, hpr, hdvd, hgt⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn1, hnz2⟩ := Finset.mem_Icc.mp hnI
    obtain ⟨k, rfl⟩ := hdvd
    have hpLe : p ≤ z ^ 2 := (Nat.le_of_dvd (by omega) (dvd_mul_right p k)).trans hnz2
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (by rintro rfl; simp at hn1)
    have hkLe : k ≤ z ^ 2 / p := (Nat.le_div_iff_mul_le hpr.pos).mpr (by rw [mul_comm]; exact hnz2)
    refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hgt, hpLe⟩, hpr⟩,
      Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkLe⟩, rfl⟩⟩
  have hBigLe : (∑ n ∈ Big, (1 : ℝ) / (n : ℝ)) ≤
      ∑ p ∈ (Finset.Ioc z (z ^ 2)).filter Nat.Prime,
        ((1 : ℝ) / (p : ℝ)) * (∑ k ∈ Finset.Icc 1 (z ^ 2 / p), (1 : ℝ) / (k : ℝ)) := by
    calc
      (∑ n ∈ Big, (1 : ℝ) / (n : ℝ))
          ≤ ∑ n ∈ ((Finset.Ioc z (z ^ 2)).filter Nat.Prime).biUnion
              (fun p => (Finset.Icc 1 (z ^ 2 / p)).image (fun k => p * k)), (1 : ℝ) / (n : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hCover (fun _ _ _ => by positivity)
      _ ≤ ∑ p ∈ (Finset.Ioc z (z ^ 2)).filter Nat.Prime,
            ∑ n ∈ (Finset.Icc 1 (z ^ 2 / p)).image (fun k => p * k), (1 : ℝ) / (n : ℝ) := by
        have hBiUnion : ∀ (s : Finset ℕ) (t : ℕ → Finset ℕ),
            (∑ n ∈ s.biUnion t, (1 : ℝ) / (n : ℝ)) ≤ ∑ x ∈ s, ∑ n ∈ t x, (1 : ℝ) / (n : ℝ) := by
          intro s t
          induction s using Finset.induction_on with
          | empty => simp
          | insert a u hau ih =>
            rw [Finset.biUnion_insert, Finset.sum_insert hau]
            have hU : (∑ n ∈ t a ∪ u.biUnion t, (1 : ℝ) / (n : ℝ)) ≤
                (∑ n ∈ t a, (1 : ℝ) / (n : ℝ)) + ∑ n ∈ u.biUnion t, (1 : ℝ) / (n : ℝ) := by
              have hEq := Finset.sum_union_inter (s₁ := t a) (s₂ := u.biUnion t)
                (f := fun n : ℕ => (1 : ℝ) / (n : ℝ))
              have hNonneg : (0 : ℝ) ≤ ∑ n ∈ t a ∩ u.biUnion t, (1 : ℝ) / (n : ℝ) :=
                Finset.sum_nonneg fun _ _ => by positivity
              linarith
            linarith
        exact hBiUnion _ _
      _ = ∑ p ∈ (Finset.Ioc z (z ^ 2)).filter Nat.Prime,
            ((1 : ℝ) / (p : ℝ)) * (∑ k ∈ Finset.Icc 1 (z ^ 2 / p), (1 : ℝ) / (k : ℝ)) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hpr := (Finset.mem_filter.mp hp).2
        rw [Finset.sum_image (fun a _ b _ h => Nat.mul_left_cancel hpr.pos h), Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        push_cast; ring
  linarith



theorem selberg_denom_sq_eventually_ge {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z : ℕ in atTop,
      (3 - 2 * Real.log 2 - ε) * Real.log (z : ℝ) ≤
        ∑ d ∈ smoothPrimeSets z (z ^ 2), ∏ p ∈ d, (1 : ℝ) / ((p : ℝ) - 1) := by
  obtain ⟨M, γ, C, hCpos, _, hMert⟩ := Conjectures.Goldbach.Mertens1874ThreePrimeTheorems
  have hLogTend : Tendsto (fun z : ℕ => Real.log (z : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hThresh : (0 : ℝ) < (7 * C + 5) / ε := by positivity
  filter_upwards [eventually_ge_atTop (3 : ℕ),
    hLogTend.eventually_ge_atTop (max 2 ((7 * C + 5) / ε))] with z hz hLogBig
  have hz2 : 2 ≤ z := by omega
  have hzsq3 : 3 ≤ z ^ 2 := by nlinarith
  have hzPos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
  have hLogZ : 2 ≤ Real.log (z : ℝ) := (le_max_left _ _).trans hLogBig
  have hLogZPos : 0 < Real.log (z : ℝ) := by linarith
  have hLogZSq : Real.log ((z ^ 2 : ℕ) : ℝ) = 2 * Real.log (z : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]; ring
  have hHarmLow : 2 * Real.log (z : ℝ) ≤ ∑ n ∈ Finset.Icc 1 (z ^ 2), (1 : ℝ) / (n : ℝ) := by
    have h1 := log_succ_le_harmonic (z ^ 2)
    have h2 : Real.log ((z ^ 2 : ℕ) : ℝ) ≤ Real.log (((z ^ 2 : ℕ) : ℝ) + 1) :=
      Real.log_le_log (by positivity) (by linarith)
    linarith [hLogZSq]
  have hM1z : |∑ p ∈ (Finset.Icc 2 z).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) - Real.log (z : ℝ)| ≤ C := by
    convert (hMert z hz).1 using 2
    congr 1; exact Finset.sum_congr (by ext p; simp) (fun _ _ => rfl)
  have hM2z : |∑ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (1 : ℝ) / (p : ℝ) - (Real.log (Real.log (z : ℝ)) + M)| ≤ C / Real.log (z : ℝ) := by
    convert (hMert z hz).2.1 using 2
    congr 1; exact Finset.sum_congr (by ext p; simp) (fun _ _ => rfl)
  have hM1z2 : |∑ p ∈ (Finset.Icc 2 (z ^ 2)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) - Real.log ((z ^ 2 : ℕ) : ℝ)| ≤ C := by
    convert (hMert (z ^ 2) hzsq3).1 using 2
    congr 1; exact Finset.sum_congr (by ext p; simp) (fun _ _ => rfl)
  have hM2z2 : |∑ p ∈ (Finset.Icc 2 (z ^ 2)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) - (Real.log (Real.log ((z ^ 2 : ℕ) : ℝ)) + M)| ≤ C / Real.log ((z ^ 2 : ℕ) : ℝ) := by
    convert (hMert (z ^ 2) hzsq3).2.1 using 2
    congr 1; exact Finset.sum_congr (by ext p; simp) (fun _ _ => rfl)
  have hSplitSet : ∀ f : ℕ → ℝ,
      (∑ p ∈ (Finset.Ioc z (z ^ 2)).filter Nat.Prime, f p) =
        (∑ p ∈ (Finset.Icc 2 (z ^ 2)).filter Nat.Prime, f p) -
        (∑ p ∈ (Finset.Icc 2 z).filter Nat.Prime, f p) := by
    intro f
    have hSub : (Finset.Icc 2 z).filter Nat.Prime ⊆ (Finset.Icc 2 (z ^ 2)).filter Nat.Prime := by
      intro p hp
      obtain ⟨hI, hpr⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1,
        (Finset.mem_Icc.mp hI).2.trans (by nlinarith)⟩, hpr⟩
    have hSdiff : ((Finset.Icc 2 (z ^ 2)).filter Nat.Prime) \ ((Finset.Icc 2 z).filter Nat.Prime) =
        (Finset.Ioc z (z ^ 2)).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨⟨_, h2⟩, hpr⟩, hnot⟩
        refine ⟨⟨?_, h2⟩, hpr⟩
        by_contra! hle
        exact hnot ⟨⟨hpr.two_le, hle⟩, hpr⟩
      · rintro ⟨⟨hgt, h2⟩, hpr⟩
        exact ⟨⟨⟨hpr.two_le, h2⟩, hpr⟩, fun h => by omega⟩
    rw [← hSdiff, Finset.sum_sdiff_eq_sub hSub]
  have hSumInvP :
      (∑ p ∈ (Finset.Ioc z (z ^ 2)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
        Real.log 2 + 2 * C / Real.log (z : ℝ) := by
    rw [hSplitSet]
    have hloglog : Real.log (Real.log ((z ^ 2 : ℕ) : ℝ)) - Real.log (Real.log (z : ℝ)) = Real.log 2 := by
      rw [hLogZSq, Real.log_mul (by norm_num) hLogZPos.ne']; ring
    have hUpper := (abs_sub_le_iff.mp hM2z2).1
    have hLower := (abs_sub_le_iff.mp hM2z).2
    have hC2 : C / Real.log ((z ^ 2 : ℕ) : ℝ) ≤ C / Real.log (z : ℝ) := by
      rw [hLogZSq]
      exact div_le_div_of_nonneg_left hCpos.le hLogZPos (by linarith)
    have h2C : 2 * C / Real.log (z : ℝ) = C / Real.log (z : ℝ) + C / Real.log (z : ℝ) := by ring
    linarith
  have hSumLogP :
      Real.log (z : ℝ) - 2 * C ≤
        ∑ p ∈ (Finset.Ioc z (z ^ 2)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
    rw [hSplitSet]
    have hLower := (abs_sub_le_iff.mp hM1z2).2
    have hUpper := (abs_sub_le_iff.mp hM1z).1
    linarith [hLogZSq]
  have hTermBound :
      (∑ p ∈ (Finset.Ioc z (z ^ 2)).filter Nat.Prime,
        ((1 : ℝ) / (p : ℝ)) * (∑ k ∈ Finset.Icc 1 (z ^ 2 / p), (1 : ℝ) / (k : ℝ))) ≤
      (2 * Real.log (z : ℝ) + 1) * (∑ p ∈ (Finset.Ioc z (z ^ 2)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
        (∑ p ∈ (Finset.Ioc z (z ^ 2)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨hpI, hpr⟩ := Finset.mem_filter.mp hp
    obtain ⟨hgt, hpLe⟩ := Finset.mem_Ioc.mp hpI
    have hpPos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
    have hqGe1 : 1 ≤ z ^ 2 / p := (Nat.le_div_iff_mul_le hpr.pos).mpr (by simpa using hpLe)
    have hHarm := harmonic_le_log_add_one hqGe1
    have hDivLe : ((z ^ 2 / p : ℕ) : ℝ) ≤ ((z ^ 2 : ℕ) : ℝ) / (p : ℝ) := by
      rw [le_div_iff₀ hpPos]
      have hmul : (z ^ 2 / p) * p ≤ z ^ 2 := Nat.div_mul_le_self (z ^ 2) p
      exact_mod_cast hmul
    have hLogDiv : Real.log ((z ^ 2 / p : ℕ) : ℝ) ≤ 2 * Real.log (z : ℝ) - Real.log (p : ℝ) := by
      have h1 := Real.log_le_log (by exact_mod_cast (show 0 < z ^ 2 / p by omega)) hDivLe
      rw [Real.log_div (by positivity) hpPos.ne', hLogZSq] at h1
      exact h1
    have hInner : (∑ k ∈ Finset.Icc 1 (z ^ 2 / p), (1 : ℝ) / (k : ℝ)) ≤
        2 * Real.log (z : ℝ) + 1 - Real.log (p : ℝ) := by linarith
    calc
      ((1 : ℝ) / (p : ℝ)) * (∑ k ∈ Finset.Icc 1 (z ^ 2 / p), (1 : ℝ) / (k : ℝ))
          ≤ ((1 : ℝ) / (p : ℝ)) * (2 * Real.log (z : ℝ) + 1 - Real.log (p : ℝ)) :=
        mul_le_mul_of_nonneg_left hInner (by positivity)
      _ = (2 * Real.log (z : ℝ) + 1) * (1 / (p : ℝ)) - Real.log (p : ℝ) / (p : ℝ) := by ring
  have hLog2Le1 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hProdBound :
      (2 * Real.log (z : ℝ) + 1) * (Real.log 2 + 2 * C / Real.log (z : ℝ)) ≤
        2 * Real.log 2 * Real.log (z : ℝ) + 4 * C + 1 + 2 * C / Real.log (z : ℝ) := by
    have hEq : (2 * Real.log (z : ℝ) + 1) * (Real.log 2 + 2 * C / Real.log (z : ℝ)) =
        2 * Real.log 2 * Real.log (z : ℝ) + Real.log 2 + 4 * C + 2 * C / Real.log (z : ℝ) := by
      field_simp [hLogZPos.ne']; ring
    linarith
  have hCdiv : 2 * C / Real.log (z : ℝ) ≤ C := by
    rw [div_le_iff₀ hLogZPos]; nlinarith
  have hErrEps : 7 * C + 5 ≤ ε * Real.log (z : ℝ) := by
    have hge : (7 * C + 5) / ε ≤ Real.log (z : ℝ) := (le_max_right _ _).trans hLogBig
    have := (div_le_iff₀ hε).mp hge
    linarith
  have hSubBound :
      (∑ p ∈ (Finset.Ioc z (z ^ 2)).filter Nat.Prime,
        ((1 : ℝ) / (p : ℝ)) * (∑ k ∈ Finset.Icc 1 (z ^ 2 / p), (1 : ℝ) / (k : ℝ))) ≤
      (2 * Real.log 2 - 1) * Real.log (z : ℝ) + 7 * C + 5 := by
    have h1 := mul_le_mul_of_nonneg_left hSumInvP (show 0 ≤ 2 * Real.log (z : ℝ) + 1 by linarith)
    have h2 : (2 * Real.log 2 - 1) * Real.log (z : ℝ) =
        2 * Real.log 2 * Real.log (z : ℝ) - Real.log (z : ℝ) := by ring
    linarith
  have hMain := (smooth_reciprocal_sq_ge z).trans
    (selberg_denom_ge_smooth_reciprocal z (z ^ 2))
  linarith



private lemma card_multiples_Icc_abs_sub_le {L U k : ℕ} (hL : 1 ≤ L) (hLU : L ≤ U) (hk : 1 ≤ k) :
    |(((Finset.Icc L U).filter (fun m => k ∣ m)).card : ℝ) -
      (((U + 1 - L : ℕ) : ℝ) / (k : ℝ))| ≤ 1 := by
  have hkPos : 0 < k := hk
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkPos
  let qLo : ℕ := (L - 1) / k
  let qHi : ℕ := U / k
  have hqLe : qLo ≤ qHi := Nat.div_le_div_right (by omega)
  have hBij : ((Finset.Icc L U).filter (fun m => k ∣ m)) =
      (Finset.Icc (qLo + 1) qHi).image (fun q => k * q) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hmL, hmU⟩, ⟨q, rfl⟩⟩
      refine ⟨q, ⟨?_, (Nat.le_div_iff_mul_le hkPos).mpr (by rw [mul_comm]; exact hmU)⟩, rfl⟩
      by_contra! hle
      have h1 : k * q ≤ k * qLo := Nat.mul_le_mul_left k (by omega)
      have h2 : k * qLo ≤ L - 1 := Nat.mul_div_le (L - 1) k
      omega
    · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
      have h1 : L - 1 < k * q := by
        have hlt : L - 1 < k * (qLo + 1) := by
          simpa [qLo, mul_comm] using Nat.lt_mul_div_succ (L - 1) hkPos
        exact hlt.trans_le (Nat.mul_le_mul_left k hq1)
      have h2 : k * q ≤ U := (Nat.mul_le_mul_left k hq2).trans (Nat.mul_div_le U k)
      exact ⟨⟨by omega, h2⟩, dvd_mul_right k q⟩
  have hCard : ((Finset.Icc L U).filter (fun m => k ∣ m)).card = qHi - qLo := by
    rw [hBij, Finset.card_image_of_injective _ (fun a b h => Nat.mul_left_cancel hkPos h),
      Nat.card_Icc]
    omega
  rw [hCard]
  have hHi1 : (qHi : ℝ) * (k : ℝ) ≤ (U : ℝ) := by
    exact_mod_cast (by simpa [mul_comm] using Nat.mul_div_le U k : qHi * k ≤ U)
  have hHi2 : (U : ℝ) < ((qHi : ℝ) + 1) * (k : ℝ) := by
    have : U < (qHi + 1) * k := by simpa [qHi, mul_comm] using Nat.lt_mul_div_succ U hkPos
    exact_mod_cast this
  have hLo1 : (qLo : ℝ) * (k : ℝ) ≤ (L : ℝ) - 1 := by
    have : qLo * k ≤ L - 1 := by simpa [qLo, mul_comm] using Nat.mul_div_le (L - 1) k
    have hcast : ((qLo * k : ℕ) : ℝ) ≤ ((L - 1 : ℕ) : ℝ) := by exact_mod_cast this
    rw [Nat.cast_mul, Nat.cast_sub hL, Nat.cast_one] at hcast
    exact hcast
  have hLo2 : (L : ℝ) - 1 < ((qLo : ℝ) + 1) * (k : ℝ) := by
    have : L - 1 < (qLo + 1) * k := by simpa [qLo, mul_comm] using Nat.lt_mul_div_succ (L - 1) hkPos
    have hcast : ((L - 1 : ℕ) : ℝ) < (((qLo + 1) * k : ℕ) : ℝ) := by exact_mod_cast this
    rw [Nat.cast_sub hL, Nat.cast_one, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast
    exact hcast
  have hDiffCast : ((qHi - qLo : ℕ) : ℝ) = (qHi : ℝ) - (qLo : ℝ) := Nat.cast_sub hqLe
  have hLenCast : ((U + 1 - L : ℕ) : ℝ) = (U : ℝ) - ((L : ℝ) - 1) := by
    rw [Nat.cast_sub (by omega : L ≤ U + 1), Nat.cast_add, Nat.cast_one]; ring
  rw [hDiffCast, hLenCast, abs_le]
  constructor
  · have h1 : ((U : ℝ) - ((L : ℝ) - 1)) / (k : ℝ) ≤ (qHi : ℝ) - (qLo : ℝ) + 1 := by
      rw [div_le_iff₀ hkR]; nlinarith
    linarith
  · have h2 : (qHi : ℝ) - (qLo : ℝ) - 1 ≤ ((U : ℝ) - ((L : ℝ) - 1)) / (k : ℝ) := by
      rw [le_div_iff₀ hkR]; nlinarith
    linarith


private lemma prod_primes_injOn (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Set.InjOn (fun d : Finset ℕ => ∏ p ∈ d, p) P.powerset := by
  intro d₁ hd₁ d₂ hd₂ hprod
  have h1 : (∏ p ∈ d₁, p).primeFactors = d₁ :=
    Nat.primeFactors_prod fun p hp => hP p (Finset.mem_powerset.mp hd₁ hp)
  have h2 : (∏ p ∈ d₂, p).primeFactors = d₂ :=
    Nat.primeFactors_prod fun p hp => hP p (Finset.mem_powerset.mp hd₂ hp)
  dsimp only at hprod
  rw [← h1, ← h2, hprod]


private lemma prod_primes_dvd_iff {d : Finset ℕ} (hd : ∀ p ∈ d, p.Prime) (m : ℕ) :
    (∏ p ∈ d, p) ∣ m ↔ ∀ p ∈ d, p ∣ m := by
  induction d using Finset.induction_on with
  | empty => simp
  | insert q s hqs ih =>
    have hqPr : q.Prime := hd q (Finset.mem_insert_self _ _)
    have hsPr : ∀ p ∈ s, p.Prime := fun p hp => hd p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert hqs]
    have hcop : Nat.Coprime q (∏ p ∈ s, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hpPr := hsPr p hp
      have hne : q ≠ p := fun h => hqs (h ▸ hp)
      exact (Nat.coprime_primes hqPr hpPr).mpr hne
    have hmulIff : (q * ∏ p ∈ s, p) ∣ m ↔ q ∣ m ∧ (∏ p ∈ s, p) ∣ m :=
      ⟨fun h => ⟨(dvd_mul_right q _).trans h, (dvd_mul_left _ q).trans h⟩,
        fun ⟨h1, h2⟩ => hcop.mul_dvd_of_dvd_of_dvd h1 h2⟩
    rw [hmulIff, ih hsPr]
    simp only [Finset.mem_insert, forall_eq_or_imp]



theorem selberg_rough_Icc_card_le {L U z R : ℕ} (hL : 1 ≤ L) (hLU : L ≤ U) (hR : 1 ≤ R) :
    (((Finset.Icc L U).filter (fun m => ∀ p, p.Prime → p ∣ m → z < p)).card : ℝ) ≤
      (((U + 1 - L : ℕ) : ℝ) /
        (∑ d ∈ smoothPrimeSets z R, ∏ p ∈ d, (1 : ℝ) / ((p : ℝ) - 1))) + (R : ℝ) ^ 2 := by
  let P : Finset ℕ := (Finset.Icc 2 z).filter Nat.Prime
  let D : Finset (Finset ℕ) := smoothPrimeSets z R
  let h : ℕ → ℝ := fun p => (1 : ℝ) / (p : ℝ)
  have hPpr : ∀ p ∈ P, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have h0D : ∅ ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simpa using hR⟩
  have hDP : D ⊆ P.powerset := Finset.filter_subset _ _
  have hdown : ∀ d ∈ D, ∀ e : Finset ℕ, e ⊆ d → e ∈ D := by
    intro d hd e hed
    obtain ⟨hdP, hdR⟩ := Finset.mem_filter.mp hd
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hed.trans (Finset.mem_powerset.mp hdP)), ?_⟩
    have hpos : ∀ p ∈ d, 1 ≤ p := fun p hp => (hPpr p (Finset.mem_powerset.mp hdP hp)).one_le
    exact (Finset.prod_le_prod_of_subset_of_one_le hed (fun p hp _ => hpos p hp)).trans hdR
  have hh : ∀ p ∈ P, 0 < h p ∧ h p < 1 := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hPpr p hp).two_le
    dsimp [h]
    exact ⟨by positivity, (div_lt_one (by linarith)).mpr (by linarith)⟩
  have hSel := Conjectures.Goldbach.FixedEvenDownwardClosedOptimalSelbergSquare P D h h0D hDP hdown hh
  obtain ⟨_, ha0, hFa, haAbs, _⟩ := hSel
  let g : ℕ → ℝ := fun p => h p / (1 - h p)
  let w : Finset ℕ → ℝ := fun d => ∏ p ∈ d, g p
  let G : ℝ := ∑ d ∈ D, w d
  let a : Finset ℕ → ℝ := fun d =>
    (-1 : ℝ) ^ d.card / G * (∏ p ∈ d, (1 + g p)) *
      (∑ b ∈ D.filter (fun b => Disjoint b d ∧ b ∪ d ∈ D), w b)
  change a ∅ = 1 at ha0
  change (∑ d ∈ D, ∑ e ∈ D, a d * a e * ∏ p ∈ d ∪ e, h p) = 1 / G at hFa
  change ∀ d ∈ D, |a d| ≤ 1 at haAbs
  have hgEq : ∀ p ∈ P, g p = (1 : ℝ) / ((p : ℝ) - 1) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hPpr p hp).two_le
    dsimp [g, h]
    field_simp [(by linarith : (p : ℝ) ≠ 0), (by linarith : (p : ℝ) - 1 ≠ 0)]
  have hGeq : G = ∑ d ∈ D, ∏ p ∈ d, (1 : ℝ) / ((p : ℝ) - 1) := by
    refine Finset.sum_congr rfl fun d hd => Finset.prod_congr rfl fun p hp => ?_
    exact hgEq p (Finset.mem_powerset.mp (hDP hd) hp)
  have hRoughLeSq :
      (((Finset.Icc L U).filter (fun m => ∀ p, p.Prime → p ∣ m → z < p)).card : ℝ) ≤
        ∑ m ∈ Finset.Icc L U,
          (∑ d ∈ D.filter (fun d => (∏ p ∈ d, p) ∣ m), a d) ^ 2 := by
    have hLhs : (((Finset.Icc L U).filter (fun m => ∀ p, p.Prime → p ∣ m → z < p)).card : ℝ) =
        ∑ m ∈ Finset.Icc L U, if (∀ p, p.Prime → p ∣ m → z < p) then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter]; simp
    rw [hLhs]
    refine Finset.sum_le_sum fun m _ => ?_
    by_cases hr : ∀ p, p.Prime → p ∣ m → z < p
    · rw [ite_eq_left_iff.mpr fun h => absurd hr h]
      have hFiltEq : D.filter (fun d => (∏ p ∈ d, p) ∣ m) = {∅} := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hdD, hdvd⟩
          by_contra hne
          obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hne
          have hpP : p ∈ P := Finset.mem_powerset.mp (hDP hdD) hp
          have hpPr := hPpr p hpP
          have hpLeZ : p ≤ z := (Finset.mem_Icc.mp (Finset.mem_filter.mp hpP).1).2
          have hpDvdM : p ∣ m := (Finset.dvd_prod_of_mem _ hp).trans hdvd
          exact absurd (hr p hpPr hpDvdM) (not_lt.mpr hpLeZ)
        · rintro rfl
          exact ⟨h0D, by simp⟩
      rw [hFiltEq, Finset.sum_singleton, ha0, one_pow]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hr]; positivity
  have hExpand :
      (∑ m ∈ Finset.Icc L U, (∑ d ∈ D.filter (fun d => (∏ p ∈ d, p) ∣ m), a d) ^ 2) =
        ∑ d ∈ D, ∑ e ∈ D, a d * a e *
          (((Finset.Icc L U).filter (fun m => (∏ p ∈ d ∪ e, p) ∣ m)).card : ℝ) := by
    have hSq : ∀ m ∈ Finset.Icc L U,
        (∑ d ∈ D.filter (fun d => (∏ p ∈ d, p) ∣ m), a d) ^ 2 =
          ∑ d ∈ D, ∑ e ∈ D, if (∏ p ∈ d ∪ e, p) ∣ m then a d * a e else 0 := by
      intro m _
      rw [sq, Finset.sum_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdPr : ∀ p ∈ d, p.Prime := fun p hp => hPpr p (Finset.mem_powerset.mp (hDP hd) hp)
      have hIff : ∀ e ∈ D, ((∏ p ∈ d, p) ∣ m ∧ (∏ p ∈ e, p) ∣ m) ↔ (∏ p ∈ d ∪ e, p) ∣ m := by
        intro e he
        have hePr : ∀ p ∈ e, p.Prime := fun p hp => hPpr p (Finset.mem_powerset.mp (hDP he) hp)
        have hdePr : ∀ p ∈ d ∪ e, p.Prime := fun p hp => by
          rcases Finset.mem_union.mp hp with h1 | h2
          · exact hdPr p h1
          · exact hePr p h2
        rw [prod_primes_dvd_iff hdPr, prod_primes_dvd_iff hePr, prod_primes_dvd_iff hdePr]
        constructor
        · rintro ⟨h1, h2⟩ p hp
          rcases Finset.mem_union.mp hp with hp1 | hp2
          · exact h1 p hp1
          · exact h2 p hp2
        · intro h1
          exact ⟨fun p hp => h1 p (Finset.mem_union_left _ hp),
            fun p hp => h1 p (Finset.mem_union_right _ hp)⟩
      by_cases h1 : (∏ p ∈ d, p) ∣ m
      · simp only [h1, ite_true, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e he => ?_
        by_cases h2 : (∏ p ∈ e, p) ∣ m
        · have h3 : (∏ p ∈ d ∪ e, p) ∣ m := (hIff e he).mp ⟨h1, h2⟩
          simp [h2, h3]
        · have h3 : ¬ (∏ p ∈ d ∪ e, p) ∣ m := fun h => h2 ((hIff e he).mpr h).2
          simp [h2, h3]
      · simp only [h1, ite_false, zero_mul]
        symm
        refine Finset.sum_eq_zero fun e he => ?_
        have h3 : ¬ (∏ p ∈ d ∪ e, p) ∣ m := fun h => h1 ((hIff e he).mpr h).1
        simp [h3]
    rw [Finset.sum_congr rfl hSq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hMainErr :
      (∑ d ∈ D, ∑ e ∈ D, a d * a e *
        (((Finset.Icc L U).filter (fun m => (∏ p ∈ d ∪ e, p) ∣ m)).card : ℝ)) ≤
        (((U + 1 - L : ℕ) : ℝ) / G) + (D.card : ℝ) ^ 2 := by
    let Y : ℝ := ((U + 1 - L : ℕ) : ℝ)
    let err (d e : Finset ℕ) : ℝ :=
      (((Finset.Icc L U).filter (fun m => (∏ p ∈ d ∪ e, p) ∣ m)).card : ℝ) -
        Y * (∏ p ∈ d ∪ e, h p)
    have hSplit :
        (∑ d ∈ D, ∑ e ∈ D, a d * a e *
          (((Finset.Icc L U).filter (fun m => (∏ p ∈ d ∪ e, p) ∣ m)).card : ℝ)) =
        Y * (∑ d ∈ D, ∑ e ∈ D, a d * a e * (∏ p ∈ d ∪ e, h p)) +
          ∑ d ∈ D, ∑ e ∈ D, a d * a e * err d e := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      dsimp [err]; ring
    rw [hSplit, hFa, mul_one_div]
    have hErrLe : (∑ d ∈ D, ∑ e ∈ D, a d * a e * err d e) ≤ (D.card : ℝ) ^ 2 := by
      calc
        (∑ d ∈ D, ∑ e ∈ D, a d * a e * err d e)
            ≤ ∑ d ∈ D, ∑ e ∈ D, |a d * a e * err d e| :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => le_abs_self _
        _ ≤ ∑ _d ∈ D, ∑ _e ∈ D, (1 : ℝ) := by
          refine Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun e he => ?_
          rw [abs_mul, abs_mul]
          have hdePr : ∀ p ∈ d ∪ e, p.Prime := fun p hp => by
            rcases Finset.mem_union.mp hp with h1 | h2
            · exact hPpr p (Finset.mem_powerset.mp (hDP hd) h1)
            · exact hPpr p (Finset.mem_powerset.mp (hDP he) h2)
          have hkPos : 1 ≤ ∏ p ∈ d ∪ e, p := Finset.one_le_prod fun p hp => (hdePr p hp).one_le
          have hProdH : Y * (∏ p ∈ d ∪ e, h p) = Y / ((∏ p ∈ d ∪ e, p : ℕ) : ℝ) := by
            dsimp [h]
            rw [Finset.prod_div_distrib, Finset.prod_const_one, Nat.cast_prod, mul_one_div]
          have herr1 : |err d e| ≤ 1 := by
            dsimp [err]; rw [hProdH]
            exact card_multiples_Icc_abs_sub_le hL hLU hkPos
          have h1 : |a d| * |a e| ≤ 1 := by
            have := mul_le_mul (haAbs d hd) (haAbs e he) (abs_nonneg _) zero_le_one
            linarith
          have h2 := mul_le_mul h1 herr1 (abs_nonneg _) zero_le_one
          linarith
        _ = (D.card : ℝ) ^ 2 := by simp [sq]
    linarith
  have hDcard : (D.card : ℝ) ≤ (R : ℝ) := by
    have hImg : D.image (fun d => ∏ p ∈ d, p) ⊆ Finset.Icc 1 R := by
      intro n hn
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨hdP, hdR⟩ := Finset.mem_filter.mp hd
      have h1 : 1 ≤ ∏ p ∈ d, p :=
        Finset.one_le_prod fun p hp => (hPpr p (Finset.mem_powerset.mp hdP hp)).one_le
      exact Finset.mem_Icc.mpr ⟨h1, hdR⟩
    have hInj : Set.InjOn (fun d : Finset ℕ => ∏ p ∈ d, p) D :=
      (prod_primes_injOn P hPpr).mono hDP
    have hc := Finset.card_le_card hImg
    rw [Finset.card_image_of_injOn hInj, Nat.card_Icc] at hc
    exact_mod_cast (show D.card ≤ R by omega)
  have hDsq : (D.card : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hDcard 2
  rw [← hGeq]
  exact hRoughLeSq.trans ((hExpand ▸ hMainErr).trans (by linarith))


private lemma prime_dvd_finset_prod {p : ℕ} (hp : p.Prime) {s : Finset ℕ} {f : ℕ → ℕ}
    (hdvd : p ∣ ∏ x ∈ s, f x) : ∃ x ∈ s, p ∣ f x := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact absurd (Nat.le_of_dvd Nat.zero_lt_one hdvd) (not_le.mpr hp.one_lt)
  | insert a t hat ih =>
    rw [Finset.prod_insert hat] at hdvd
    rcases hp.dvd_mul.mp hdvd with ha | ht
    · exact ⟨a, Finset.mem_insert_self a t, ha⟩
    · obtain ⟨x, hx, hxd⟩ := ih ht
      exact ⟨x, Finset.mem_insert_of_mem hx, hxd⟩



lemma split_no_convenient_divisor {q : ℕ} {D₁ D₂ : ℝ} (hq : 1 ≤ q)
    (hD1 : 1 ≤ D₁) (hsq : D₁ ^ 2 ≤ D₂)
    (hno : ¬ ∃ d ∈ q.divisors, D₁ ≤ (d : ℝ) ∧ (d : ℝ) ≤ D₂) :
    ∃ m₁ m₂ : ℕ, 1 ≤ m₁ ∧ (m₁ : ℝ) < D₁ ∧ q = m₁ * m₂ ∧
      ∀ p : ℕ, p.Prime → p ∣ m₂ → D₂ < (p : ℝ) := by
  let S : Finset ℕ := q.primeFactors.filter (fun p : ℕ => (p : ℝ) < D₁)
  let m₁ : ℕ := ∏ p ∈ S, p ^ (q.factorization p)
  let m₂ : ℕ := ∏ p ∈ q.primeFactors.filter (fun p : ℕ => ¬ (p : ℝ) < D₁), p ^ (q.factorization p)
  have hq0 : q ≠ 0 := by omega
  have hProd : q = m₁ * m₂ := by
    have h1 : q = ∏ p ∈ q.primeFactors, p ^ (q.factorization p) := by
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hq0]
      rw [Finsupp.prod, Nat.support_factorization]
    rw [h1]
    exact (Finset.prod_filter_mul_prod_filter_not q.primeFactors (fun p : ℕ => (p : ℝ) < D₁)
      (fun p : ℕ => p ^ (q.factorization p))).symm
  have hm1Pos : 1 ≤ m₁ := Finset.one_le_prod fun p hp =>
    Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
  have hm1Smooth : ∀ p : ℕ, p.Prime → p ∣ m₁ → (p : ℝ) < D₁ := by
    intro p hpr hdvd
    have hpMem : p ∈ m₁.primeFactors := Nat.mem_primeFactors.mpr ⟨hpr, hdvd, by omega⟩
    have hSub : m₁.primeFactors ⊆ S := by
      intro r hr
      have hrPr := Nat.prime_of_mem_primeFactors hr
      have hrDvd := Nat.dvd_of_mem_primeFactors hr
      obtain ⟨u, huS, hrDvdPow⟩ := prime_dvd_finset_prod hrPr hrDvd
      have huPr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp huS).1
      have hrEq : r = u := (Nat.prime_dvd_prime_iff_eq hrPr huPr).mp (hrPr.dvd_of_dvd_pow hrDvdPow)
      exact hrEq ▸ huS
    exact (Finset.mem_filter.mp (hSub hpMem)).2
  have hm1Lt : (m₁ : ℝ) < D₁ := by
    by_contra! hge

    have hExists : ∀ L : List ℕ, (∀ p ∈ L, p.Prime ∧ (p : ℝ) < D₁) →
        D₁ ≤ (L.prod : ℝ) → ∃ d : ℕ, d ∣ L.prod ∧ D₁ ≤ (d : ℝ) ∧ (d : ℝ) ≤ D₁ ^ 2 := by
      intro L
      induction L with
      | nil =>
        intro _ hge0
        simp only [List.prod_nil, Nat.cast_one] at hge0
        refine ⟨1, dvd_rfl, hge0, ?_⟩
        rw [Nat.cast_one]
        nlinarith
      | cons p t ih =>
        intro hL hprod
        have hp := hL p (by simp)
        have ht : ∀ r ∈ t, r.Prime ∧ (r : ℝ) < D₁ := fun r hr => hL r (by simp [hr])
        by_cases htGe : D₁ ≤ (t.prod : ℝ)
        · obtain ⟨d, hd, h1, h2⟩ := ih ht htGe
          exact ⟨d, hd.trans (dvd_mul_left t.prod p), h1, h2⟩
        · have htLt : (t.prod : ℝ) < D₁ := lt_of_not_ge htGe
          refine ⟨p * t.prod, dvd_rfl, by simpa [List.prod_cons, Nat.cast_mul] using hprod, ?_⟩
          rw [Nat.cast_mul]
          have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg _
          have ht0 : (0 : ℝ) ≤ (t.prod : ℝ) := Nat.cast_nonneg _
          nlinarith
    have hLcond : ∀ p ∈ m₁.primeFactorsList, p.Prime ∧ (p : ℝ) < D₁ := fun p hp =>
      ⟨Nat.prime_of_mem_primeFactorsList hp,
        hm1Smooth p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp)⟩
    have hProdEq : m₁.primeFactorsList.prod = m₁ := Nat.prod_primeFactorsList (by omega)
    obtain ⟨d, hdvd, h1, h2⟩ := hExists m₁.primeFactorsList hLcond (by rw [hProdEq]; exact hge)
    rw [hProdEq] at hdvd
    have hdDivQ : d ∈ q.divisors := Nat.mem_divisors.mpr ⟨hdvd.trans ⟨m₂, hProd⟩, hq0⟩
    exact hno ⟨d, hdDivQ, h1, h2.trans hsq⟩
  have hm2Rough : ∀ p : ℕ, p.Prime → p ∣ m₂ → D₂ < (p : ℝ) := by
    intro p hpr hdvd
    have hm2Pos : 1 ≤ m₂ := Finset.one_le_prod fun r hr =>
      Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).pos
    have hpMem : p ∈ m₂.primeFactors := Nat.mem_primeFactors.mpr ⟨hpr, hdvd, by omega⟩
    have hpInFilt : p ∈ q.primeFactors.filter (fun r : ℕ => ¬ (r : ℝ) < D₁) := by
      obtain ⟨u, hu, hpDvdPow⟩ := prime_dvd_finset_prod hpr hdvd
      have huPr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hu).1
      have hpEq : p = u := (Nat.prime_dvd_prime_iff_eq hpr huPr).mp (hpr.dvd_of_dvd_pow hpDvdPow)
      exact hpEq ▸ hu
    have hpGeD1 : D₁ ≤ (p : ℝ) := not_lt.mp (Finset.mem_filter.mp hpInFilt).2
    by_contra! hpLeD2
    exact hno ⟨p, Nat.mem_divisors.mpr ⟨hdvd.trans ⟨m₁, by rw [mul_comm]; exact hProd⟩, hq0⟩,
      hpGeD1, hpLeD2⟩
  exact ⟨m₁, m₂, hm1Pos, hm1Lt, hProd, hm2Rough⟩

set_option maxHeartbeats 600000 in



theorem non_convenient_moduli_card_le {δ A : ℝ} (hδ0 : 0 < δ) (hδ55 : δ < (1 : ℝ) / 55)
    (_hA0 : 0 < A) :
    let η : ℝ := min (δ / 500) (((1 : ℝ) / 10 - 27 * δ / 5) / 4)
    0 < η ∧
    2 * δ + η / 2 < min ((1 : ℝ) / 10 - 7 * δ / 5 - η) ((1 : ℝ) / 2 - 19 * δ - η) ∧
    ∃ x₀ : ℝ, 3 ≤ x₀ ∧
      ∀ (x Q : ℝ), x₀ ≤ x →
        x ^ ((1 : ℝ) / 2) / (Real.log x) ^ (A + 5) ≤ Q →
        Q ≤ x ^ ((1 : ℝ) / 2 + δ) →
        let D₁ : ℝ := x ^ (2 * δ + η / 2)
        let D₂ : ℝ := min (x ^ ((1 : ℝ) / 10 - 7 * δ / 5 - η))
                          (x ^ ((1 : ℝ) / 2 - 19 * δ - η))
        (((Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter
          (fun q : ℕ => ¬ ∃ d ∈ q.divisors, D₁ ≤ (d : ℝ) ∧ (d : ℝ) ≤ D₂)).card : ℝ) ≤
        17 * δ * Q := by
  let η : ℝ := min (δ / 500) (((1 : ℝ) / 10 - 27 * δ / 5) / 4)
  have hηPos : 0 < η := by
    dsimp [η]; exact lt_min (by positivity) (by linarith)
  have hη1 : η ≤ δ / 500 := min_le_left _ _
  have hη2 : η ≤ ((1 : ℝ) / 10 - 27 * δ / 5) / 4 := min_le_right _ _
  have hMinExp : (1 : ℝ) / 10 - 7 * δ / 5 - η ≤ (1 : ℝ) / 2 - 19 * δ - η := by linarith
  have hExpGap : 2 * (2 * δ + η / 2) ≤ (1 : ℝ) / 10 - 7 * δ / 5 - η := by linarith
  have hExpLt : 2 * δ + η / 2 < min ((1 : ℝ) / 10 - 7 * δ / 5 - η) ((1 : ℝ) / 2 - 19 * δ - η) := by
    rw [min_eq_left hMinExp]; linarith
  refine ⟨hηPos, hExpLt, ?_⟩
  let e1 : ℝ := 2 * δ + η / 2
  let e2 : ℝ := (1 : ℝ) / 10 - 7 * δ / 5 - η
  have he1Pos : 0 < e1 := by dsimp [e1]; positivity
  have he2Pos : (74 : ℝ) / 1000 < e2 := by
    dsimp [e2]
    have : η < (1 : ℝ) / 27500 := by linarith
    linarith
  have he2Lt : e2 < (1 : ℝ) / 10 := by dsimp [e2]; linarith
  have he1Lt : e1 < (1 : ℝ) / 25 := by dsimp [e1]; linarith
  have hConstNum : (e1 / (161 / 100 * e2)) < (169 : ℝ) / 10 * δ := by
    have h1 : e1 ≤ (2001 : ℝ) / 1000 * δ := by dsimp [e1]; linarith
    have h2 : (161 : ℝ) / 100 * e2 > (161 : ℝ) / 100 * ((74 : ℝ) / 1000) := by linarith
    rw [div_lt_iff₀ (by positivity)]
    nlinarith


  obtain ⟨z₀, hz₀⟩ := eventually_atTop.mp (selberg_denom_sq_eventually_ge (ε := (1 : ℝ) / 1000) (by norm_num))
  have hLog2Upper : Real.log 2 < (6932 : ℝ) / 10000 := by
    linarith [Real.log_two_lt_d9]
  have hSelConst : (161 : ℝ) / 100 ≤ 3 - 2 * Real.log 2 - (1 : ℝ) / 1000 := by linarith

  have hPowE1 := (tendsto_rpow_atTop he1Pos).eventually_ge_atTop (max 10 (1000 / e1))
  have hPowE2 := (tendsto_rpow_atTop (by linarith : (0 : ℝ) < e2)).eventually_ge_atTop (max ((z₀ : ℝ) + 2) 100)
  have hLogX := Real.tendsto_log_atTop.eventually_ge_atTop (max 20000 (1000 / e1))
  have hTail1 : ∀ᶠ x : ℝ in atTop,
      (Real.log x) ^ (A + 5) ≤ (δ / 100) * x ^ ((1 : ℝ) / 20) := by
    have ho := (isLittleO_log_rpow_rpow_atTop (A + 5) (show (0 : ℝ) < 1 / 20 by norm_num)).bound
      (show (0 : ℝ) < δ / 100 by positivity)
    filter_upwards [ho, eventually_gt_atTop (1 : ℝ)] with x hx hx1
    have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1.le
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlog0 _),
      abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) _)] using hx
  have hTail2 : ∀ᶠ x : ℝ in atTop,
      (1 : ℝ) ≤ (δ / 100) * (x ^ ((1 : ℝ) / 2) / (Real.log x) ^ (A + 5)) := by
    filter_upwards [hTail1, (tendsto_rpow_atTop (show (0 : ℝ) < 9 / 20 by norm_num)).eventually_ge_atTop
      (1 : ℝ), eventually_gt_atTop (1 : ℝ)] with x h1 h2 hx1
    have hlogPos : 0 < Real.log x := Real.log_pos hx1
    have hpowPos : 0 < (Real.log x) ^ (A + 5) := Real.rpow_pos_of_pos hlogPos _
    rw [mul_div_assoc', le_div_iff₀ hpowPos, one_mul]
    have hxPos : 0 < x := by linarith
    have hmul : x ^ ((1 : ℝ) / 2) = x ^ ((9 : ℝ) / 20) * x ^ ((1 : ℝ) / 20) := by
      rw [← Real.rpow_add hxPos]; norm_num
    rw [hmul]
    have hStep : (δ / 100) * x ^ ((1 : ℝ) / 20) ≤ (δ / 100) * (x ^ ((9 : ℝ) / 20) * x ^ ((1 : ℝ) / 20)) := by
      have hnn : 0 ≤ (δ / 100) * x ^ ((1 : ℝ) / 20) := by positivity
      nlinarith
    exact h1.trans hStep
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp
    (hPowE1.and (hPowE2.and (hLogX.and (hTail1.and (hTail2.and (eventually_ge_atTop (100 : ℝ)))))))
  refine ⟨max 3 x₀, le_max_left _ _, ?_⟩
  intro x Q hxQ hQlo hQhi
  obtain ⟨hE1, hE2, hLX, hT1, hT2, hx100⟩ := hx₀ x ((le_max_right 3 x₀).trans hxQ)
  have hxPos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hlogXpos : 0 < Real.log x := by linarith [le_max_left (20000 : ℝ) (1000 / e1)]
  let D₁ : ℝ := x ^ e1
  let D₂ : ℝ := min (x ^ e2) (x ^ ((1 : ℝ) / 2 - 19 * δ - η))
  have hD2Eq : D₂ = x ^ e2 := by
    dsimp [D₂, e2]
    exact min_eq_left (Real.rpow_le_rpow_of_exponent_le hx1 hMinExp)
  have hD1ge10 : 10 ≤ D₁ := (le_max_left _ _).trans hE1
  have hD1sq : D₁ ^ 2 ≤ D₂ := by
    rw [hD2Eq]
    dsimp [D₁]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hxPos.le]
    have hmul : e1 * (2 : ℕ) = 2 * (2 * δ + η / 2) := by dsimp [e1]; ring
    rw [hmul]
    exact Real.rpow_le_rpow_of_exponent_le hx1 hExpGap
  have hQge1 : 1 ≤ Q := by
    have hδlt1 : δ / 100 < 1 := by linarith
    have hpos : 0 < x ^ ((1 : ℝ) / 2) / (Real.log x) ^ (A + 5) := by positivity
    nlinarith
  have hQfloor1 : 1 ≤ ⌊Q⌋₊ := Nat.le_floor hQge1
  let z : ℕ := ⌊D₂⌋₊
  have hzGe : z₀ ≤ z := by
    have h1 : (z₀ : ℝ) + 2 ≤ D₂ := by rw [hD2Eq]; exact (le_max_left _ _).trans hE2
    exact Nat.le_floor (by linarith)
  have hz100 : 100 ≤ z := by
    have h1 : (100 : ℝ) ≤ D₂ := by rw [hD2Eq]; exact (le_max_right _ _).trans hE2
    exact Nat.le_floor h1
  have hzPos : 1 ≤ z := by omega
  have hD2lt : D₂ < (z : ℝ) + 1 := Nat.lt_floor_add_one D₂
  have hzLeD2 : (z : ℝ) ≤ D₂ := Nat.floor_le (by rw [hD2Eq]; positivity)
  have hzHalf : D₂ / 2 ≤ (z : ℝ) := by
    have h1 : (100 : ℝ) ≤ D₂ := by rw [hD2Eq]; exact (le_max_right _ _).trans hE2
    linarith
  have hLogZge : (1 - (1 : ℝ) / 1000) * (e2 * Real.log x) ≤ Real.log (z : ℝ) := by
    have h1 : Real.log (D₂ / 2) ≤ Real.log (z : ℝ) := Real.log_le_log (by rw [hD2Eq]; positivity) hzHalf
    have h2 : Real.log (D₂ / 2) = e2 * Real.log x - Real.log 2 := by
      rw [hD2Eq, Real.log_div (Real.rpow_pos_of_pos hxPos _).ne' (by norm_num), Real.log_rpow hxPos]
    have h3 : Real.log 2 ≤ (1 : ℝ) / 1000 * (e2 * Real.log x) := by
      have hL20k : 20000 ≤ Real.log x := (le_max_left _ _).trans hLX
      have hL2 : Real.log 2 < 1 := by linarith [hLog2Upper]
      nlinarith [hL20k, hL2, he2Pos]
    linarith [h1, h2, h3]


  let Bad := (Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter
    (fun q : ℕ => ¬ ∃ d ∈ q.divisors, D₁ ≤ (d : ℝ) ∧ (d : ℝ) ≤ D₂)
  let M1 : ℕ := ⌊D₁⌋₊
  let Fiber (m₁ : ℕ) : Finset ℕ :=
    (Finset.Icc ((⌊Q⌋₊ + m₁ - 1) / m₁) (⌊2 * Q⌋₊ / m₁)).filter
      (fun m₂ => ∀ p : ℕ, p.Prime → p ∣ m₂ → z < p)
  have hCover : Bad ⊆ (Finset.Icc 1 M1).biUnion (fun m₁ => (Fiber m₁).image (fun m₂ => m₁ * m₂)) := by
    intro q hq
    obtain ⟨hqI, hno⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqLo, hqHi⟩ := Finset.mem_Icc.mp hqI
    obtain ⟨m₁, m₂, hm1Pos, hm1Lt, rfl, hm2Rough⟩ :=
      split_no_convenient_divisor (by omega : 1 ≤ q) (by linarith) hD1sq hno
    refine Finset.mem_biUnion.mpr ⟨m₁, Finset.mem_Icc.mpr ⟨hm1Pos, Nat.le_floor hm1Lt.le⟩, ?_⟩
    refine Finset.mem_image.mpr ⟨m₂, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩, rfl⟩
    · exact (Nat.div_le_iff_le_mul_add_pred hm1Pos).mpr (by omega)
    · exact (Nat.le_div_iff_mul_le hm1Pos).mpr (by rw [mul_comm]; exact hqHi)
    · intro p hpr hdvd
      have hgt : D₂ < (p : ℝ) := hm2Rough p hpr hdvd
      have : (z : ℝ) < (p : ℝ) := hzLeD2.trans_lt hgt
      exact_mod_cast this
  have hBadCard : (Bad.card : ℝ) ≤ ∑ m₁ ∈ Finset.Icc 1 M1, ((Fiber m₁).card : ℝ) := by
    have h1 := (Finset.card_le_card hCover).trans Finset.card_biUnion_le
    have h2 : ∑ m₁ ∈ Finset.Icc 1 M1, ((Fiber m₁).image (fun m₂ => m₁ * m₂)).card ≤
        ∑ m₁ ∈ Finset.Icc 1 M1, (Fiber m₁).card :=
      Finset.sum_le_sum fun _ _ => Finset.card_image_le
    exact_mod_cast h1.trans h2

  have hGge : (1608 : ℝ) / 1000 * (e2 * Real.log x) ≤
      ∑ d ∈ smoothPrimeSets z (z ^ 2), ∏ p ∈ d, (1 : ℝ) / ((p : ℝ) - 1) := by
    have h1 := hz₀ z hzGe
    have h2 : (161 : ℝ) / 100 * Real.log (z : ℝ) ≤
        ∑ d ∈ smoothPrimeSets z (z ^ 2), ∏ p ∈ d, (1 : ℝ) / ((p : ℝ) - 1) :=
      (mul_le_mul_of_nonneg_right hSelConst (Real.log_nonneg (by exact_mod_cast hzPos))).trans h1
    have h3 : (1608 : ℝ) / 1000 ≤ (161 : ℝ) / 100 * (1 - (1 : ℝ) / 1000) := by norm_num
    have h4 : (1608 : ℝ) / 1000 * (e2 * Real.log x) ≤ (161 : ℝ) / 100 * Real.log (z : ℝ) := by
      have hnn : 0 ≤ e2 * Real.log x := by positivity
      calc
        (1608 : ℝ) / 1000 * (e2 * Real.log x)
            ≤ ((161 : ℝ) / 100 * (1 - (1 : ℝ) / 1000)) * (e2 * Real.log x) :=
          mul_le_mul_of_nonneg_right h3 hnn
        _ = (161 : ℝ) / 100 * ((1 - (1 : ℝ) / 1000) * (e2 * Real.log x)) := by ring
        _ ≤ (161 : ℝ) / 100 * Real.log (z : ℝ) :=
          mul_le_mul_of_nonneg_left hLogZge (by norm_num)
    exact h4.trans h2
  have hGpos : 0 < ∑ d ∈ smoothPrimeSets z (z ^ 2), ∏ p ∈ d, (1 : ℝ) / ((p : ℝ) - 1) := by
    have hpos : 0 < (1608 : ℝ) / 1000 * (e2 * Real.log x) := by positivity
    linarith [hpos, hGge]
  have hEachFiber : ∀ m₁ ∈ Finset.Icc 1 M1,
      ((Fiber m₁).card : ℝ) ≤
        (Q / (m₁ : ℝ) + 2) / ((1608 : ℝ) / 1000 * (e2 * Real.log x)) + ((z ^ 2 : ℕ) : ℝ) ^ 2 := by
    intro m₁ hm1
    obtain ⟨hm1Pos, hm1Le⟩ := Finset.mem_Icc.mp hm1
    let L₁ : ℕ := (⌊Q⌋₊ + m₁ - 1) / m₁
    let U₁ : ℕ := ⌊2 * Q⌋₊ / m₁
    by_cases hLU : L₁ ≤ U₁
    · have hL1Pos : 1 ≤ L₁ := by
        dsimp [L₁]
        exact (Nat.le_div_iff_mul_le hm1Pos).mpr (by omega)
      have hSel := selberg_rough_Icc_card_le (L := L₁) (U := U₁) (z := z) (R := z ^ 2)
        hL1Pos hLU (by nlinarith [hzPos])
      have hLenLe : ((U₁ + 1 - L₁ : ℕ) : ℝ) ≤ Q / (m₁ : ℝ) + 2 := by
        have hm1R : (0 : ℝ) < (m₁ : ℝ) := by exact_mod_cast hm1Pos
        have hU : (U₁ : ℝ) ≤ 2 * Q / (m₁ : ℝ) := by
          rw [le_div_iff₀ hm1R]
          have h1 : U₁ * m₁ ≤ ⌊2 * Q⌋₊ := Nat.div_mul_le_self ⌊2 * Q⌋₊ m₁
          have h2 : (⌊2 * Q⌋₊ : ℝ) ≤ 2 * Q := Nat.floor_le (by positivity)
          have h1' : (U₁ : ℝ) * (m₁ : ℝ) ≤ (⌊2 * Q⌋₊ : ℝ) := by exact_mod_cast h1
          linarith
        have hL : (Q - 1) / (m₁ : ℝ) ≤ (L₁ : ℝ) := by
          rw [div_le_iff₀ hm1R]
          have h1 : ⌊Q⌋₊ ≤ L₁ * m₁ := by
            have hlt : ⌊Q⌋₊ + m₁ - 1 < (L₁ + 1) * m₁ := by
              simpa [L₁, mul_comm] using Nat.lt_mul_div_succ (⌊Q⌋₊ + m₁ - 1) hm1Pos
            have : ⌊Q⌋₊ ≤ L₁ * m₁ := by
              by_contra! hbad
              have : L₁ * m₁ + m₁ ≤ ⌊Q⌋₊ + m₁ - 1 := by omega
              linarith
            exact this
          have h2 : Q - 1 < (⌊Q⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one Q]
          have h1' : (⌊Q⌋₊ : ℝ) ≤ (L₁ : ℝ) * (m₁ : ℝ) := by exact_mod_cast h1
          linarith
        have hcast : ((U₁ + 1 - L₁ : ℕ) : ℝ) = (U₁ : ℝ) + 1 - (L₁ : ℝ) := by
          rw [Nat.cast_sub (by omega : L₁ ≤ U₁ + 1), Nat.cast_add, Nat.cast_one]
        have h1m : 1 / (m₁ : ℝ) ≤ 1 := by rw [div_le_one hm1R]; exact_mod_cast hm1Pos
        have hdiff : 2 * Q / (m₁ : ℝ) - (Q - 1) / (m₁ : ℝ) = Q / (m₁ : ℝ) + 1 / (m₁ : ℝ) := by ring
        linarith
      have hDiv1 : ((U₁ + 1 - L₁ : ℕ) : ℝ) /
          (∑ d ∈ smoothPrimeSets z (z ^ 2), ∏ p ∈ d, (1 : ℝ) / ((p : ℝ) - 1)) ≤
          (Q / (m₁ : ℝ) + 2) / ((1608 : ℝ) / 1000 * (e2 * Real.log x)) := by
        calc
          _ ≤ (Q / (m₁ : ℝ) + 2) /
              (∑ d ∈ smoothPrimeSets z (z ^ 2), ∏ p ∈ d, (1 : ℝ) / ((p : ℝ) - 1)) :=
            div_le_div_of_nonneg_right hLenLe hGpos.le
          _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hGge
      exact hSel.trans (by linarith)
    · have hEmpty : Fiber m₁ = ∅ := by
        dsimp [Fiber]
        rw [Finset.Icc_eq_empty_of_lt (Nat.lt_of_not_ge hLU), Finset.filter_empty]
      rw [hEmpty, Finset.card_empty, Nat.cast_zero]
      positivity

  have hM1ge1 : 1 ≤ M1 := Nat.le_floor (by rw [Nat.cast_one]; linarith [hD1ge10])
  have hM1leD1 : (M1 : ℝ) ≤ D₁ := Nat.floor_le (by positivity)
  have hHarmM1 : (∑ m₁ ∈ Finset.Icc 1 M1, (1 : ℝ) / (m₁ : ℝ)) ≤ e1 * Real.log x + 1 := by
    have h1 := harmonic_le_log_add_one hM1ge1
    have h2 : Real.log (M1 : ℝ) ≤ Real.log D₁ :=
      Real.log_le_log (by exact_mod_cast hM1ge1) hM1leD1
    have h3 : Real.log D₁ = e1 * Real.log x := Real.log_rpow hxPos e1
    linarith
  have hSumFibers :
      (∑ m₁ ∈ Finset.Icc 1 M1, ((Fiber m₁).card : ℝ)) ≤
        Q * (e1 * Real.log x + 1) / ((1608 : ℝ) / 1000 * (e2 * Real.log x)) +
        2 * D₁ / ((1608 : ℝ) / 1000 * (e2 * Real.log x)) +
        D₁ * D₂ ^ 4 := by
    have h1 := Finset.sum_le_sum hEachFiber
    have hSplit :
        (∑ m₁ ∈ Finset.Icc 1 M1,
          ((Q / (m₁ : ℝ) + 2) / ((1608 : ℝ) / 1000 * (e2 * Real.log x)) + ((z ^ 2 : ℕ) : ℝ) ^ 2)) =
        (Q / ((1608 : ℝ) / 1000 * (e2 * Real.log x))) * (∑ m₁ ∈ Finset.Icc 1 M1, (1 : ℝ) / (m₁ : ℝ)) +
        2 * (M1 : ℝ) / ((1608 : ℝ) / 1000 * (e2 * Real.log x)) +
        (M1 : ℝ) * ((z ^ 2 : ℕ) : ℝ) ^ 2 := by
      rw [Finset.sum_add_distrib]
      have hA : (∑ m₁ ∈ Finset.Icc 1 M1, (Q / (m₁ : ℝ) + 2) / ((1608 : ℝ) / 1000 * (e2 * Real.log x))) =
          (Q / ((1608 : ℝ) / 1000 * (e2 * Real.log x))) * (∑ m₁ ∈ Finset.Icc 1 M1, (1 : ℝ) / (m₁ : ℝ)) +
          2 * (M1 : ℝ) / ((1608 : ℝ) / 1000 * (e2 * Real.log x)) := by
        rw [Finset.mul_sum]
        have h2 : (∑ _m₁ ∈ Finset.Icc 1 M1, 2 / ((1608 : ℝ) / 1000 * (e2 * Real.log x))) =
            2 * (M1 : ℝ) / ((1608 : ℝ) / 1000 * (e2 * Real.log x)) := by
          simp [Nat.card_Icc]; ring
        rw [← h2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m₁ _ => by ring
      have hB : (∑ _m₁ ∈ Finset.Icc 1 M1, ((z ^ 2 : ℕ) : ℝ) ^ 2) = (M1 : ℝ) * ((z ^ 2 : ℕ) : ℝ) ^ 2 := by
        simp [Nat.card_Icc]
      rw [hA, hB]
    have hz4 : ((z ^ 2 : ℕ) : ℝ) ^ 2 ≤ D₂ ^ 4 := by
      rw [Nat.cast_pow, ← pow_mul]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hzLeD2 4
    have hP1 : (Q / ((1608 : ℝ) / 1000 * (e2 * Real.log x))) *
          (∑ m₁ ∈ Finset.Icc 1 M1, (1 : ℝ) / (m₁ : ℝ)) ≤
        Q * (e1 * Real.log x + 1) / ((1608 : ℝ) / 1000 * (e2 * Real.log x)) := by
      have := mul_le_mul_of_nonneg_left hHarmM1 (show 0 ≤ Q / ((1608 : ℝ) / 1000 * (e2 * Real.log x)) by positivity)
      linarith [show (Q / ((1608 : ℝ) / 1000 * (e2 * Real.log x))) * (e1 * Real.log x + 1) =
        Q * (e1 * Real.log x + 1) / ((1608 : ℝ) / 1000 * (e2 * Real.log x)) by ring]
    have hP2 : 2 * (M1 : ℝ) / ((1608 : ℝ) / 1000 * (e2 * Real.log x)) ≤
        2 * D₁ / ((1608 : ℝ) / 1000 * (e2 * Real.log x)) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hP3 : (M1 : ℝ) * ((z ^ 2 : ℕ) : ℝ) ^ 2 ≤ D₁ * D₂ ^ 4 :=
      mul_le_mul hM1leD1 hz4 (by positivity) (by positivity)
    linarith

  have hMainTerm :
      Q * (e1 * Real.log x + 1) / ((1608 : ℝ) / 1000 * (e2 * Real.log x)) ≤
        (1695 : ℝ) / 100 * δ * Q := by
    have h1le : (1 : ℝ) ≤ (1 : ℝ) / 1000 * (e1 * Real.log x) := by
      have hge : 1000 / e1 ≤ Real.log x := (le_max_right _ _).trans hLX
      have := (div_le_iff₀ he1Pos).mp hge
      linarith
    have hnum : e1 * Real.log x + 1 ≤ (1001 : ℝ) / 1000 * (e1 * Real.log x) := by linarith
    have hRatio : (1001 : ℝ) / 1000 * e1 / ((1608 : ℝ) / 1000 * e2) ≤ (1695 : ℝ) / 100 * δ := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : e1 ≤ (2001 : ℝ) / 1000 * δ := by dsimp [e1]; linarith
      nlinarith [h1, he2Pos, hδ0]
    calc
      Q * (e1 * Real.log x + 1) / ((1608 : ℝ) / 1000 * (e2 * Real.log x))
          ≤ Q * ((1001 : ℝ) / 1000 * (e1 * Real.log x)) / ((1608 : ℝ) / 1000 * (e2 * Real.log x)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum (by positivity)) (by positivity)
      _ = ((1001 : ℝ) / 1000 * e1 / ((1608 : ℝ) / 1000 * e2)) * Q := by
        field_simp [hlogXpos.ne', he2Pos.ne']
      _ ≤ (1695 : ℝ) / 100 * δ * Q := mul_le_mul_of_nonneg_right hRatio (by positivity)
  have hD1D24 : D₁ * D₂ ^ 4 ≤ (δ / 100) * Q := by
    have hpow : D₁ * D₂ ^ 4 ≤ x ^ ((9 : ℝ) / 20) := by
      rw [hD2Eq]
      dsimp [D₁]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hxPos.le, ← Real.rpow_add hxPos]
      refine Real.rpow_le_rpow_of_exponent_le hx1 ?_
      push_cast; linarith
    have hQdiv : x ^ ((9 : ℝ) / 20) ≤ (δ / 100) * Q := by
      have h1 : x ^ ((9 : ℝ) / 20) * (Real.log x) ^ (A + 5) ≤ (δ / 100) * x ^ ((1 : ℝ) / 2) := by
        calc
          x ^ ((9 : ℝ) / 20) * (Real.log x) ^ (A + 5)
              ≤ x ^ ((9 : ℝ) / 20) * ((δ / 100) * x ^ ((1 : ℝ) / 20)) :=
            mul_le_mul_of_nonneg_left hT1 (Real.rpow_nonneg hxPos.le _)
          _ = (δ / 100) * (x ^ ((9 : ℝ) / 20) * x ^ ((1 : ℝ) / 20)) := by ring
          _ = (δ / 100) * x ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_add hxPos]; norm_num
      have h2 : x ^ ((9 : ℝ) / 20) ≤ (δ / 100) * (x ^ ((1 : ℝ) / 2) / (Real.log x) ^ (A + 5)) := by
        rw [mul_div_assoc', le_div_iff₀ (Real.rpow_pos_of_pos hlogXpos _)]
        exact h1
      exact h2.trans (mul_le_mul_of_nonneg_left hQlo (by positivity))
    exact hpow.trans hQdiv
  have hTailD1 : 2 * D₁ / ((1608 : ℝ) / 1000 * (e2 * Real.log x)) ≤ (δ / 100) * Q := by
    have hden1 : (2 : ℝ) ≤ (1608 : ℝ) / 1000 * (e2 * Real.log x) := by
      have hL20k : 20000 ≤ Real.log x := (le_max_left _ _).trans hLX
      have h1 : (74 : ℝ) / 1000 * 20000 ≤ e2 * Real.log x :=
        mul_le_mul he2Pos.le hL20k (by norm_num) (by linarith [he2Pos])
      linarith [h1]
    have hD2ge1 : (1 : ℝ) ≤ D₂ ^ 4 := by
      have h1 : (1 : ℝ) ≤ D₂ := by rw [hD2Eq]; exact Real.one_le_rpow hx1 (by linarith [he2Pos])
      exact one_le_pow₀ h1
    have h1 : 2 * D₁ / ((1608 : ℝ) / 1000 * (e2 * Real.log x)) ≤ D₁ := by
      rw [div_le_iff₀ (by positivity)]
      rw [mul_comm 2 D₁]
      exact mul_le_mul_of_nonneg_left hden1 (by linarith [hD1ge10])
    have h2 : D₁ ≤ D₁ * D₂ ^ 4 := le_mul_of_one_le_right (by linarith [hD1ge10]) hD2ge1
    exact h1.trans (h2.trans hD1D24)
  calc
    (Bad.card : ℝ) ≤ ∑ m₁ ∈ Finset.Icc 1 M1, ((Fiber m₁).card : ℝ) := hBadCard
    _ ≤ Q * (e1 * Real.log x + 1) / ((1608 : ℝ) / 1000 * (e2 * Real.log x)) +
        2 * D₁ / ((1608 : ℝ) / 1000 * (e2 * Real.log x)) + D₁ * D₂ ^ 4 := hSumFibers
    _ ≤ (1695 : ℝ) / 100 * δ * Q + (δ / 100) * Q + (δ / 100) * Q := by
      linarith [hMainTerm, hTailD1, hD1D24]
    _ = ((1695 : ℝ) / 100 + 1 / 100 + 1 / 100) * (δ * Q) := by ring
    _ ≤ 17 * (δ * Q) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = 17 * δ * Q := by ring

end
end Conjectures.Goldbach.Maynard11over21

