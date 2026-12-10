import Mathlib
import Main
import Conjectures.Goldbach.KcOmegaSelbergDelangeCoeff
import Conjectures.Goldbach.KcOmegaShift2SatheLimit.Common
import Conjectures.Goldbach.KcOmegaShift2SatheLimit.TypeIShift2
import Conjectures.Goldbach.KcOmegaShift2SatheLimit.TypeIIShift2
import Conjectures.Goldbach.KcOmegaShift2SatheLimit.TailsAndRankin

namespace KcOmegaShift2SatheLimitTop

open Complex Real Filter Finset Topology ArithmeticFunction
open KcOmegaShift2SatheLimit
open scoped BigOperators Classical

noncomputable section

/-! ### 1. Elementary bounds on `H2`, `rho`, and prime powers -/

private lemma one_le_pow_div_factorial {L : ℝ} (hL : 0 < L) :
    ∀ m : ℕ, (m : ℝ) ≤ L → 1 ≤ L ^ m / (Nat.factorial m : ℝ) := by
  intro m hm
  induction m with
  | zero => simp
  | succ k ih =>
    have hk_le : (k : ℝ) ≤ L := by
      have : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
      linarith
    have hih := ih hk_le
    have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by positivity
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hstep : 1 ≤ L / ((k + 1 : ℕ) : ℝ) := (one_le_div hk1_pos).mpr hm
    have heq : L ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) =
        (L / ((k + 1 : ℕ) : ℝ)) * (L ^ k / (Nat.factorial k : ℝ)) := by
      rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
      field_simp [hk1_pos.ne', hfac_pos.ne']
    rw [heq]
    exact (one_mul (1 : ℝ)).symm.trans_le (mul_le_mul hstep hih zero_le_one (by positivity))

private lemma H2_ge_base {j x : ℕ} (hx : 16 ≤ x)
    (hjL : ((j - 1 : ℕ) : ℝ) ≤ Real.log (Real.log (x : ℝ))) :
    2 * C2 * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ H2 j x := by
  have hL_gt1 : 1 < Real.log (x : ℝ) := by
    have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have h3 : (3 : ℝ) < (x : ℝ) := by exact_mod_cast (show 3 < x by omega)
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (he1.trans h3)
  have hL2_pos : 0 < Real.log (Real.log (x : ℝ)) := Real.log_pos hL_gt1
  have hratio : 1 ≤ (Real.log (Real.log (x : ℝ))) ^ (j - 1) / (Nat.factorial (j - 1) : ℝ) :=
    one_le_pow_div_factorial hL2_pos (j - 1) hjL
  unfold H2
  have heq : 2 * C2 * (x : ℝ) * (Real.log (Real.log (x : ℝ))) ^ (j - 1) /
      ((Nat.factorial (j - 1) : ℝ) * (Real.log (x : ℝ)) ^ 2) =
      (2 * C2 * (x : ℝ) / (Real.log (x : ℝ)) ^ 2) *
        ((Real.log (Real.log (x : ℝ))) ^ (j - 1) / (Nat.factorial (j - 1) : ℝ)) := by ring
  rw [heq]
  have hbase_nn : 0 ≤ 2 * C2 * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 := by
    have hC2 := C2_pos.le
    positivity
  exact (mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left hratio hbase_nn)

private lemma prod_le_prod_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    refine mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a t)).trans (hfg a (Finset.mem_insert_self a t)))

private lemma rho_le_two_mul_sqrt {m : ℕ} (hm : 1 ≤ m) : rho m ≤ 2 * Real.sqrt (m : ℝ) := by
  have hm0 : m ≠ 0 := by omega
  unfold rho
  have hprod_le :
      (∏ p ∈ m.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤
      ∏ p ∈ m.primeFactors.filter (fun p => 2 < p),
        (if p = 3 then (2 : ℝ) else 1) * Real.sqrt (p : ℝ) := by
    refine prod_le_prod_nonneg (fun p hp => ?_) (fun p hp => ?_)
    · have hgt : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
      exact div_nonneg (by linarith) (by linarith)
    · have hp_mem := Finset.mem_filter.mp hp
      have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp_mem.1
      have hgt : 2 < p := hp_mem.2
      have hpR : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hgt
      by_cases hp3 : p = 3
      · subst hp3
        rw [ite_eq_left rfl]
        norm_num
      · rw [ite_eq_right hp3, one_mul]
        have hp5 : 5 ≤ p := by
          have hne4 : p ≠ 4 := fun h => by subst h; norm_num at hpr
          omega
        have hp5R : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
        have hle2 : ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ 2 := by
          rw [div_le_iff₀ (by linarith)]; linarith
        have h2le : (2 : ℝ) ≤ Real.sqrt (p : ℝ) := by
          calc (2 : ℝ) = Real.sqrt 4 := by norm_num
            _ ≤ Real.sqrt (p : ℝ) := Real.sqrt_le_sqrt (by linarith)
        exact hle2.trans h2le
  have hsplit :
      (∏ p ∈ m.primeFactors.filter (fun p => 2 < p),
        (if p = 3 then (2 : ℝ) else 1) * Real.sqrt (p : ℝ)) =
      (∏ p ∈ m.primeFactors.filter (fun p => 2 < p), if p = 3 then (2 : ℝ) else 1) *
      (∏ p ∈ m.primeFactors.filter (fun p => 2 < p), Real.sqrt (p : ℝ)) :=
    Finset.prod_mul_distrib
  have h3le : (∏ p ∈ m.primeFactors.filter (fun p => 2 < p), if p = 3 then (2 : ℝ) else 1) ≤ 2 := by
    by_cases h3 : 3 ∈ m.primeFactors.filter (fun p => 2 < p)
    · rw [Finset.prod_eq_single 3]
      · simp
      · intro p _ hp3; simp [hp3]
      · intro hnot; exact False.elim (hnot h3)
    · have h1 : (∏ p ∈ m.primeFactors.filter (fun p => 2 < p), if p = 3 then (2 : ℝ) else 1) = 1 :=
        Finset.prod_eq_one fun p hp => by
          have hne : p ≠ 3 := fun heq => h3 (heq ▸ hp)
          simp [hne]
      linarith
  have hsq_le : (∏ p ∈ m.primeFactors.filter (fun p => 2 < p), Real.sqrt (p : ℝ)) ≤ Real.sqrt (m : ℝ) := by
    have hdvd : (∏ p ∈ m.primeFactors.filter (fun p => 2 < p), p) ∣ m :=
      dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
        (Nat.prod_primeFactors_dvd m)
    have hle_nat : (∏ p ∈ m.primeFactors.filter (fun p => 2 < p), p) ≤ m :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd
    have hprod_sq : (∏ p ∈ m.primeFactors.filter (fun p => 2 < p), Real.sqrt (p : ℝ)) =
        Real.sqrt ((∏ p ∈ m.primeFactors.filter (fun p => 2 < p), p : ℕ) : ℝ) := by
      rw [Nat.cast_prod]
      induction (m.primeFactors.filter (fun p => 2 < p)) using Finset.induction_on with
      | empty => simp
      | insert p s hp ih =>
        rw [Finset.prod_insert hp, Finset.prod_insert hp, Real.sqrt_mul (Nat.cast_nonneg p), ih]
    rw [hprod_sq]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hle_nat)
  calc ∏ p ∈ m.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
      ≤ (∏ p ∈ m.primeFactors.filter (fun p => 2 < p), if p = 3 then (2 : ℝ) else 1) *
          (∏ p ∈ m.primeFactors.filter (fun p => 2 < p), Real.sqrt (p : ℝ)) :=
        hprod_le.trans_eq hsplit
    _ ≤ 2 * Real.sqrt (m : ℝ) :=
        mul_le_mul h3le hsq_le (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _) (by norm_num)

private lemma sum_rho_Icc_le (y : ℕ) : (∑ m ∈ Finset.Icc 1 y, rho m) ≤ 16 * (y : ℝ) := by
  let w : ℕ → ℝ := fun d => ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), (1 / ((p : ℝ) - 2))
  have hrho_le_div : ∀ m ∈ Finset.Icc 1 y,
      rho m ≤ ∑ d ∈ m.divisors.filter (fun d => Squarefree d ∧ Odd d), w d := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hrho_eq : rho m = ∑ s ∈ (m.primeFactors.filter (fun p => 2 < p)).powerset,
        ∏ p ∈ s, (1 / ((p : ℝ) - 2)) := by
      unfold rho
      have hstep : ∀ p ∈ m.primeFactors.filter (fun p => 2 < p),
          ((p : ℝ) - 1) / ((p : ℝ) - 2) = 1 / ((p : ℝ) - 2) + 1 := by
        intro p hp
        have hgt : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
        have hne : (p : ℝ) - 2 ≠ 0 := by linarith
        field_simp [hne]; ring
      rw [Finset.prod_congr rfl hstep]
      have hpa := Finset.prod_add (fun p : ℕ => (1 : ℝ) / ((p : ℝ) - 2)) (fun _ : ℕ => (1 : ℝ))
        (m.primeFactors.filter (fun p => 2 < p))
      simpa only [Finset.prod_const_one, mul_one] using hpa
    rw [hrho_eq]
    have hsq_gen : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 2 < p) → Squarefree (∏ p ∈ s, p) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert p t hpt ih =>
        intro hpr_t
        rw [Finset.prod_insert hpt]
        have hp_pr := (hpr_t p (Finset.mem_insert_self p t)).1
        have hcop : Nat.Coprime p (∏ q ∈ t, q) :=
          Nat.Coprime.prod_right fun q hq =>
            (Nat.coprime_primes hp_pr (hpr_t q (Finset.mem_insert_of_mem hq)).1).mpr
              (fun heq => hpt (heq ▸ hq))
        exact (Nat.squarefree_mul hcop).mpr
          ⟨hp_pr.squarefree, ih (fun q hq => hpr_t q (Finset.mem_insert_of_mem hq))⟩
    have hodd_gen : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 2 < p) → Odd (∏ p ∈ s, p) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; exact odd_one
      | insert p t hpt ih =>
        intro hpr_t
        rw [Finset.prod_insert hpt]
        have hp_info := hpr_t p (Finset.mem_insert_self p t)
        exact (hp_info.1.odd_of_ne_two (by omega)).mul
          (ih (fun q hq => hpr_t q (Finset.mem_insert_of_mem hq)))
    have hpf_eq : ∀ s ∈ (m.primeFactors.filter (fun p => 2 < p)).powerset,
        (∏ p ∈ s, p).primeFactors.filter (fun p => 2 < p) = s := by
      intro s hs
      have hs_sub := Finset.mem_powerset.mp hs
      have hpr_s : ∀ p ∈ s, p.Prime ∧ 2 < p := fun p hp =>
        ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hs_sub hp)).1,
         (Finset.mem_filter.mp (hs_sub hp)).2⟩
      ext p
      simp only [Finset.mem_filter, Nat.mem_primeFactors, ne_eq]
      constructor
      · rintro ⟨⟨hp, hdvd, _⟩, _⟩
        obtain ⟨q, hqs, hpq⟩ := hp.prime.exists_mem_finset_dvd hdvd
        have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp (hpr_s q hqs).1).mp hpq
        exact heq ▸ hqs
      · intro hps
        have hp_info := hpr_s p hps
        have hne : (∏ q ∈ s, q) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun q hq => (hpr_s q hq).1.ne_zero
        exact ⟨⟨hp_info.1, Finset.dvd_prod_of_mem _ hps, hne⟩, hp_info.2⟩
    have hinj : Set.InjOn (fun s : Finset ℕ => ∏ p ∈ s, p)
        ((m.primeFactors.filter (fun p => 2 < p)).powerset : Set (Finset ℕ)) := by
      intro s1 hs1 s2 hs2 heq
      dsimp only at heq
      rw [← hpf_eq s1 hs1, heq, hpf_eq s2 hs2]
    have himg_eq : (∑ s ∈ (m.primeFactors.filter (fun p => 2 < p)).powerset,
        ∏ p ∈ s, (1 / ((p : ℝ) - 2))) =
        ∑ d ∈ (m.primeFactors.filter (fun p => 2 < p)).powerset.image (fun s => ∏ p ∈ s, p), w d := by
      rw [Finset.sum_image (fun s1 hs1 s2 hs2 heq => hinj hs1 hs2 heq)]
      refine Finset.sum_congr rfl fun s hs => ?_
      dsimp only [w]
      rw [hpf_eq s hs]
    rw [himg_eq]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => ?_) (fun d _ _ => ?_)
    · rcases Finset.mem_image.mp hd with ⟨s, hs, rfl⟩
      have hs_sub := Finset.mem_powerset.mp hs
      have hpr_s : ∀ p ∈ s, p.Prime ∧ 2 < p := fun p hp =>
        ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hs_sub hp)).1,
         (Finset.mem_filter.mp (hs_sub hp)).2⟩
      have hdvd : (∏ p ∈ s, p) ∣ m :=
        dvd_trans (Finset.prod_dvd_prod_of_subset s m.primeFactors id
          (hs_sub.trans (Finset.filter_subset _ _))) (Nat.prod_primeFactors_dvd m)
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, by omega⟩, hsq_gen s hpr_s, hodd_gen s hpr_s⟩
    · dsimp only [w]
      refine Finset.prod_nonneg fun p hp => ?_
      have hgt : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
      exact div_nonneg zero_le_one (by linarith)
  have hswap : (∑ m ∈ Finset.Icc 1 y, ∑ d ∈ m.divisors.filter (fun d => Squarefree d ∧ Odd d), w d) ≤
      (y : ℝ) * ∑ d ∈ (Finset.Icc 1 y).filter (fun d => Squarefree d ∧ Odd d), w d / (d : ℝ) := by
    have hstep1 :
        (∑ m ∈ Finset.Icc 1 y, ∑ d ∈ m.divisors.filter (fun d => Squarefree d ∧ Odd d), w d) =
        ∑ d ∈ (Finset.Icc 1 y).filter (fun d => Squarefree d ∧ Odd d),
          (((Finset.Icc 1 y).filter (fun m => d ∣ m)).card : ℝ) * w d := by
      have hl : (∑ m ∈ Finset.Icc 1 y, ∑ d ∈ m.divisors.filter (fun d => Squarefree d ∧ Odd d), w d) =
          ∑ m ∈ Finset.Icc 1 y, ∑ d ∈ (Finset.Icc 1 y).filter (fun d => Squarefree d ∧ Odd d),
            if d ∣ m then w d else 0 := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hmy : m ≤ y := (Finset.mem_Icc.mp hm).2
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hd, _⟩, hsq, hodd⟩
          exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), (Nat.le_of_dvd (by omega) hd).trans hmy⟩, hsq, hodd⟩, hd⟩
        · rintro ⟨⟨_, hsq, hodd⟩, hd⟩
          exact ⟨⟨hd, by omega⟩, hsq, hodd⟩
      rw [hl, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hstep1, Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have hcard_le : ((Finset.Icc 1 y).filter (fun m => d ∣ m)).card ≤ y / d := by
      have hinj : Set.InjOn (fun m => m / d) (((Finset.Icc 1 y).filter (fun m => d ∣ m)) : Set ℕ) := by
        intro m1 hm1 m2 hm2 heq
        dsimp only at heq
        have h1 := (Finset.mem_filter.mp hm1).2
        have h2 := (Finset.mem_filter.mp hm2).2
        calc m1 = d * (m1 / d) := (Nat.mul_div_cancel' h1).symm
          _ = d * (m2 / d) := by rw [heq]
          _ = m2 := Nat.mul_div_cancel' h2
      have hmaps : Set.MapsTo (fun m => m / d)
          (((Finset.Icc 1 y).filter (fun m => d ∣ m)) : Set ℕ) ((Finset.Icc 1 (y / d)) : Set ℕ) := by
        intro m hm
        have hm' := Finset.mem_filter.mp hm
        have hmI := Finset.mem_Icc.mp hm'.1
        exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr
          ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hm'.2) hd1, Nat.div_le_div_right hmI.2⟩)
      exact (Finset.card_le_card_of_injOn (fun m => m / d) hmaps hinj).trans (by simp)
    have hcard_real : (((Finset.Icc 1 y).filter (fun m => d ∣ m)).card : ℝ) ≤ (y : ℝ) / (d : ℝ) :=
      (by exact_mod_cast hcard_le : (((Finset.Icc 1 y).filter (fun m => d ∣ m)).card : ℝ) ≤ ((y / d : ℕ) : ℝ)).trans
        Nat.cast_div_le
    have hw_nn : 0 ≤ w d := Finset.prod_nonneg fun p hp => by
      have hgt : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
      exact div_nonneg zero_le_one (by linarith)
    calc (((Finset.Icc 1 y).filter (fun m => d ∣ m)).card : ℝ) * w d
        ≤ ((y : ℝ) / (d : ℝ)) * w d := mul_le_mul_of_nonneg_right hcard_real hw_nn
      _ = (y : ℝ) * (w d / (d : ℝ)) := by ring
  have hprod_bd :
      (∑ d ∈ (Finset.Icc 1 y).filter (fun d => Squarefree d ∧ Odd d), w d / (d : ℝ)) ≤ 16 := by
    let P : Finset ℕ := (Finset.Icc 3 y).filter Nat.Prime
    let gP : Finset ℕ → ℝ := fun s => ∏ p ∈ s, (1 / ((p : ℝ) * ((p : ℝ) - 2)))
    have hsub :
        (∑ d ∈ (Finset.Icc 1 y).filter (fun d => Squarefree d ∧ Odd d), w d / (d : ℝ)) ≤
        ∑ s ∈ P.powerset, gP s := by
      have hpf_odd : ∀ d : ℕ, Odd d → d.primeFactors.filter (fun p => 2 < p) = d.primeFactors := by
        intro d hodd
        refine Finset.filter_true_of_mem fun p hp => ?_
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hne2 : p ≠ 2 := by
          intro h; subst h
          have h2d := Nat.dvd_of_mem_primeFactors hp
          rw [Nat.odd_iff] at hodd; omega
        have := hpr.two_le; omega
      have hterm : ∀ d ∈ (Finset.Icc 1 y).filter (fun d => Squarefree d ∧ Odd d),
          w d / (d : ℝ) = gP (d.primeFactors.filter (fun p => 2 < p)) := by
        intro d hd
        have hd' := Finset.mem_filter.mp hd
        have hd_eq : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
          rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd'.2.1]
        dsimp only [w, gP]
        rw [hpf_odd d hd'.2.2, hd_eq, ← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun p _ => ?_
        rw [div_div, mul_comm]
      rw [Finset.sum_congr rfl hterm]
      have hinj : Set.InjOn (fun d : ℕ => d.primeFactors.filter (fun p => 2 < p))
          (((Finset.Icc 1 y).filter (fun d => Squarefree d ∧ Odd d)) : Set ℕ) := by
        intro d1 hd1 d2 hd2 heq
        dsimp only at heq
        have h1 := Finset.mem_filter.mp hd1
        have h2 := Finset.mem_filter.mp hd2
        rw [hpf_odd d1 h1.2.2, hpf_odd d2 h2.2.2] at heq
        rw [← Nat.prod_primeFactors_of_squarefree h1.2.1, heq, Nat.prod_primeFactors_of_squarefree h2.2.1]
      rw [← Finset.sum_image (f := gP) (fun d1 hd1 d2 hd2 h => hinj hd1 hd2 h)]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun s hs => ?_) (fun s hs _ => ?_)
      · rcases Finset.mem_image.mp hs with ⟨d, hd, rfl⟩
        have hd' := Finset.mem_filter.mp hd
        have hdI := Finset.mem_Icc.mp hd'.1
        refine Finset.mem_powerset.mpr fun p hp => ?_
        have hp' := Finset.mem_filter.mp hp
        have hpr := Nat.prime_of_mem_primeFactors hp'.1
        have hdvd := Nat.dvd_of_mem_primeFactors hp'.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, (Nat.le_of_dvd (by omega) hdvd).trans hdI.2⟩, hpr⟩
      · dsimp only [gP]
        refine Finset.prod_nonneg fun p hp => ?_
        have hpP := Finset.mem_powerset.mp hs hp
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hpP).1).1
        exact div_nonneg zero_le_one (by nlinarith)
    have hpow_eq : (∑ s ∈ P.powerset, gP s) = ∏ p ∈ P, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) := by
      have hpa := Finset.prod_add (fun p : ℕ => (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 2))) (fun _ : ℕ => (1 : ℝ)) P
      simp only [Finset.prod_const_one, mul_one] at hpa
      dsimp only [gP]
      rw [← hpa]
      refine Finset.prod_congr rfl fun p _ => by ring
    have hexp_le : (∏ p ∈ P, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2)))) ≤
        Real.exp (∑ p ∈ P, (1 / ((p : ℝ) * ((p : ℝ) - 2)))) := by
      rw [Real.exp_sum]
      refine prod_le_prod_nonneg (fun p hp => ?_) (fun p _ => ?_)
      · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
        have hnn : 0 ≤ 1 / ((p : ℝ) * ((p : ℝ) - 2)) := div_nonneg zero_le_one (by nlinarith)
        linarith
      · have h := Real.add_one_le_exp (1 / ((p : ℝ) * ((p : ℝ) - 2)))
        linarith
    have hsum_le2 : (∑ p ∈ P, (1 / ((p : ℝ) * ((p : ℝ) - 2)))) ≤ 2 := by
      have hsub_Icc : (∑ p ∈ P, (1 / ((p : ℝ) * ((p : ℝ) - 2)))) ≤
          ∑ n ∈ Finset.Icc 3 (max y 3), (1 / ((n : ℝ) * ((n : ℝ) - 2))) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun n hn _ => ?_)
        · have hp' := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
          exact Finset.mem_Icc.mpr ⟨hp'.1, hp'.2.trans (le_max_left y 3)⟩
        · have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
          exact div_nonneg zero_le_one (by nlinarith)
      have htele : ∀ N : ℕ, 3 ≤ N → (∑ n ∈ Finset.Icc 3 N, (1 / ((n : ℝ) * ((n : ℝ) - 2)))) ≤ 2 := by
        intro N hN
        have hstep : ∀ n ∈ Finset.Icc 3 N,
            (1 / ((n : ℝ) * ((n : ℝ) - 2))) ≤ 2 * (1 / ((n : ℝ) - 2) - 1 / ((n : ℝ) - 1)) := by
          intro n hn
          have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
          have h1 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
          have h2 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
          have heq : 2 * (1 / ((n : ℝ) - 2) - 1 / ((n : ℝ) - 1)) =
              2 / (((n : ℝ) - 2) * ((n : ℝ) - 1)) := by
            field_simp [h1.ne', h2.ne']; ring
          rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        have hsum1 := Finset.sum_le_sum hstep
        rw [← Finset.mul_sum] at hsum1
        have hIco : Finset.Icc 3 N = Finset.Ico 3 (N + 1) := by ext n; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
        have hts : (∑ n ∈ Finset.Icc 3 N, (1 / ((n : ℝ) - 2) - 1 / ((n : ℝ) - 1))) =
            1 - 1 / ((N : ℝ) - 1) := by
          rw [hIco]
          have hsub_eq : ∀ n : ℕ, 1 / ((n : ℝ) - 2) - 1 / ((n : ℝ) - 1) =
              -(1 / (((n + 1 : ℕ) : ℝ) - 2)) - -(1 / ((n : ℝ) - 2)) := by
            intro n; push_cast; ring
          simp_rw [hsub_eq]
          rw [Finset.sum_Ico_sub (f := fun n : ℕ => -(1 / ((n : ℝ) - 2))) (by omega : 3 ≤ N + 1)]
          push_cast; ring
        rw [hts] at hsum1
        have hN_pos : (0 : ℝ) < (N : ℝ) - 1 := by
          have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          linarith
        have hinv_nn : 0 ≤ 1 / ((N : ℝ) - 1) := by positivity
        linarith
      exact hsub_Icc.trans (htele (max y 3) (le_max_right y 3))
    have hexp2 : Real.exp 2 ≤ 16 := by
      have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      calc Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        _ ≤ 3 * 3 := mul_le_mul he1 he1 (Real.exp_pos 1).le (by norm_num)
        _ ≤ 16 := by norm_num
    exact hsub.trans (hpow_eq.le.trans (hexp_le.trans ((Real.exp_le_exp.mpr hsum_le2).trans hexp2)))
  calc (∑ m ∈ Finset.Icc 1 y, rho m)
      ≤ ∑ m ∈ Finset.Icc 1 y, ∑ d ∈ m.divisors.filter (fun d => Squarefree d ∧ Odd d), w d :=
        Finset.sum_le_sum hrho_le_div
    _ ≤ (y : ℝ) * ∑ d ∈ (Finset.Icc 1 y).filter (fun d => Squarefree d ∧ Odd d), w d / (d : ℝ) := hswap
    _ ≤ (y : ℝ) * 16 := mul_le_mul_of_nonneg_left hprod_bd (Nat.cast_nonneg y)
    _ = 16 * (y : ℝ) := by ring

/-! ### 2. Selberg-Delange integer main term for `b = -2` -/

private lemma integer_main_term_asymp
    (j : ℕ → ℕ)
    (hj_top : ∀ M : ℕ, ∃ X₀ : ℕ, ∀ x : ℕ, X₀ ≤ x → M ≤ j x)
    (hj_o : ∀ δ : ℝ, 0 < δ → ∃ X₁ : ℕ, ∀ x : ℕ, X₁ ≤ x → (j x : ℝ) ≤ δ * Real.log (Real.log (x : ℝ)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ X_sd : ℕ, 16 ≤ X_sd ∧ ∀ x : ℕ, X_sd ≤ x →
      |2 * C2 * (∑ m ∈ Finset.Icc 1 x, if ArithmeticFunction.cardFactors m = j x then rfun2 m else 0) -
        H2 (j x) x * Real.log (x : ℝ)| ≤
        ε * (H2 (j x) x * Real.log (x : ℝ)) := by
  obtain ⟨C_sd, hC_sd_pos, X0_sd, hSD⟩ :=
    Conjectures.Goldbach.KcOmegaSelbergDelangeCoeff (1 : ℝ) (by norm_num)
  obtain ⟨δ_G, hδG_pos, _, hG_lim⟩ := G_div_Gamma_tendsto_one (ε := ε / 2) (by linarith)
  let δ : ℝ := min (min δ_G (1 / 2)) (ε / (4 * C_sd))
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨X_j2, hX_j2⟩ := hj_top 2
  obtain ⟨X_jo, hX_jo⟩ := hj_o δ hδ_pos
  let L2_min : ℝ := max 4 (4 * C_sd / ε)
  let X_big : ℕ := max (max 16 (Nat.ceil (max X0_sd 0) + 1)) (Nat.ceil (Real.exp (Real.exp L2_min)) + 1)
  let X_sd : ℕ := max (max X_j2 X_jo) X_big
  refine ⟨X_sd, ?_, fun x hx => ?_⟩
  · have h16 : 16 ≤ X_big := (le_max_left 16 _).trans (le_max_left _ _)
    exact h16.trans (le_max_right _ _)
  · have hx_j2 : X_j2 ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
    have hx_jo : X_jo ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
    have hx_big : X_big ≤ x := (le_max_right _ _).trans hx
    have hx16 : 16 ≤ x := ((le_max_left 16 _).trans (le_max_left _ _)).trans hx_big
    have hx_ge_X0 : X0_sd ≤ (x : ℝ) := by
      have h1 : Nat.ceil (max X0_sd 0) + 1 ≤ x := ((le_max_right 16 _).trans (le_max_left _ _)).trans hx_big
      exact (le_max_left X0_sd 0).trans ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le h1))
    have hL2_ge : L2_min ≤ Real.log (Real.log (x : ℝ)) := by
      have h1 : Nat.ceil (Real.exp (Real.exp L2_min)) + 1 ≤ x := (le_max_right _ _).trans hx_big
      have h2 : Real.exp (Real.exp L2_min) ≤ (x : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le h1)
      have h3 := Real.log_le_log (Real.exp_pos _) h2
      rw [Real.log_exp] at h3
      have h4 := Real.log_le_log (Real.exp_pos _) h3
      rwa [Real.log_exp] at h4
    have hL2_4 : 4 ≤ Real.log (Real.log (x : ℝ)) := (le_max_left _ _).trans hL2_ge
    have hL2_pos : 0 < Real.log (Real.log (x : ℝ)) := by linarith
    have hL_gt1 : 1 < Real.log (x : ℝ) := by
      have h := Real.exp_le_exp.mpr hL2_4
      have hLpos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
      rw [Real.exp_log hLpos] at h
      have he4 : 1 < Real.exp 4 :=
        (by linarith [Real.exp_one_gt_d9] : (1 : ℝ) < Real.exp 1).trans_le (Real.exp_le_exp.mpr (by norm_num))
      linarith
    have hL_pos : 0 < Real.log (x : ℝ) := by linarith
    have hj_ge2 : 2 ≤ j x := hX_j2 x hx_j2
    have hj_le : (j x : ℝ) ≤ δ * Real.log (Real.log (x : ℝ)) := hX_jo x hx_jo
    have h2_le_x2 : (Int.natAbs (-2 : ℤ) : ℝ) ≤ (x : ℝ) ^ 2 := by
      have : (16 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx16
      norm_num; nlinarith
    have hSDx := (hSD (x : ℝ) hx_ge_X0 (-2 : ℤ) (by norm_num) h2_le_x2).1
    dsimp only at hSDx
    have hev2 : Even (-2 : ℤ) := ⟨-1, by norm_num⟩
    have hsb0 : (∑ p ∈ (Int.natAbs (-2 : ℤ)).primeFactors.filter (fun p => 2 < p), 1 / (p : ℝ)) = 0 :=
      kc_sb_neg_two
    have hdiv : ∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ 1 → (p : ℤ) ∣ (-2 : ℤ) := by
      intro p hp hle
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      linarith
    let r' : ℕ := j x - 1
    have hr'_le : (r' : ℝ) ≤ ((1 + (1 + (sInf {p : ℕ | Nat.Prime p ∧ (1 : ℝ) < (p : ℝ)} : ℕ) : ℝ) / 2) / 2) *
        (Real.log (Real.log (x : ℝ)) - ∑ p ∈ (Int.natAbs (-2 : ℤ)).primeFactors.filter (fun p => 2 < p), 1 / (p : ℝ)) := by
      rw [hsb0, sub_zero]
      have h1 : (1 : ℝ) < (sInf {p : ℕ | Nat.Prime p ∧ (1 : ℝ) < (p : ℝ)} : ℕ) :=
        KcOmegaSDCoeff.kc_pR_spec (R := (1 : ℝ)) |>.2
      have hδ_le_half : δ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
      have hr'_cast : (r' : ℝ) ≤ (j x : ℝ) := by exact_mod_cast Nat.sub_le (j x) 1
      nlinarith
    obtain ⟨G, hG_tend, hSD_bd⟩ := hSDx r' hr'_le hdiv
    rw [hsb0, sub_zero] at hG_tend
    rw [hsb0, sub_zero, ite_eq_left hev2, zero_mul, Real.exp_zero, one_mul, Nat.floor_natCast] at hSD_bd
    have hr'_succ : r' + 1 + 0 = j x := by dsimp only [r']; omega
    rw [hr'_succ] at hSD_bd
    let α : ℝ := (r' : ℝ) / Real.log (Real.log (x : ℝ))
    have hα0 : 0 ≤ α := by dsimp only [α]; positivity
    have hα_le_δG : α ≤ δ_G := by
      dsimp only [α]
      rw [div_le_iff₀ hL2_pos]
      have hr'_cast : (r' : ℝ) ≤ (j x : ℝ) := by exact_mod_cast Nat.sub_le (j x) 1
      have hδ_le : δ ≤ δ_G := (min_le_left _ _).trans (min_le_left _ _)
      nlinarith
    have hG_close : |G / Real.Gamma (1 + α) - 1| ≤ ε / 2 := hG_lim α G hα0 hα_le_δG hG_tend
    let S : ℝ := ∑ m ∈ Finset.Icc 1 x, if ArithmeticFunction.cardFactors m = j x then rfun2 m else 0
    let main : ℝ := (x : ℝ) / Real.log (x : ℝ) * (Real.log (Real.log (x : ℝ))) ^ r' / (Nat.factorial r' : ℝ)
    have hS_eq : (∑ n ∈ Finset.Icc 1 x, if ArithmeticFunction.cardFactors n = j x then
        (if Nat.Coprime n (Int.natAbs (-2 : ℤ)) ∧ Even ((-2 : ℤ) * (n : ℤ)) then
          ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
        else 0) else 0) = S := by
      dsimp only [S]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [rfun2_eq_sd_rfun n]
      rfl
    rw [hS_eq] at hSD_bd
    have hmain_nn : 0 ≤ main := by dsimp only [main]; positivity
    have hmain_eq : 2 * C2 * main = H2 (j x) x * Real.log (x : ℝ) := by
      unfold H2
      dsimp only [main, r']
      field_simp [hL_pos.ne']
    have herr_le : C_sd * main * ((r' : ℝ) + 1) / (Real.log (Real.log (x : ℝ))) ^ 2 ≤ (ε / 2) * main := by
      have hr1_eq : (r' : ℝ) + 1 = (j x : ℝ) := by
        dsimp only [r']; rw [Nat.cast_sub (by omega : 1 ≤ j x)]; push_cast; ring
      rw [hr1_eq]
      have hδ_le_e : δ ≤ ε / (4 * C_sd) := min_le_right _ _
      have hC_j : C_sd * (j x : ℝ) ≤ (ε / 4) * Real.log (Real.log (x : ℝ)) := by
        have h1 : C_sd * (j x : ℝ) ≤ C_sd * (δ * Real.log (Real.log (x : ℝ))) :=
          mul_le_mul_of_nonneg_left hj_le hC_sd_pos.le
        have h2 : C_sd * δ ≤ ε / 4 := by
          have := (le_div_iff₀ (by positivity : 0 < 4 * C_sd)).mp hδ_le_e
          linarith
        nlinarith
      have hL2_sq : Real.log (Real.log (x : ℝ)) ≤ (Real.log (Real.log (x : ℝ))) ^ 2 := by nlinarith
      have hfrac : C_sd * (j x : ℝ) / (Real.log (Real.log (x : ℝ))) ^ 2 ≤ ε / 2 := by
        rw [div_le_iff₀ (sq_pos_of_pos hL2_pos)]
        nlinarith
      calc C_sd * main * (j x : ℝ) / (Real.log (Real.log (x : ℝ))) ^ 2
          = (C_sd * (j x : ℝ) / (Real.log (Real.log (x : ℝ))) ^ 2) * main := by ring
        _ ≤ (ε / 2) * main := mul_le_mul_of_nonneg_right hfrac hmain_nn
    have hS_close : |S - main| ≤ ε * main := by
      have h1 : |S - main * (G / Real.Gamma (1 + α))| ≤ (ε / 2) * main := hSD_bd.trans herr_le
      have h2 : |main * (G / Real.Gamma (1 + α)) - main| ≤ (ε / 2) * main := by
        have hfac : main * (G / Real.Gamma (1 + α)) - main = main * (G / Real.Gamma (1 + α) - 1) := by ring
        rw [hfac, abs_mul, abs_of_nonneg hmain_nn]
        linarith [mul_le_mul_of_nonneg_left hG_close hmain_nn]
      have htri : |S - main| ≤ |S - main * (G / Real.Gamma (1 + α))| + |main * (G / Real.Gamma (1 + α)) - main| := by
        have := abs_add_le (S - main * (G / Real.Gamma (1 + α))) (main * (G / Real.Gamma (1 + α)) - main)
        simpa [sub_add_sub_cancel] using this
      linarith
    have h2C2_pos : 0 < 2 * C2 := by linarith [C2_pos]
    rw [← hmain_eq]
    have hfac : 2 * C2 * S - 2 * C2 * main = 2 * C2 * (S - main) := by ring
    rw [hfac, abs_mul, abs_of_pos h2C2_pos]
    have hmul := mul_le_mul_of_nonneg_left hS_close h2C2_pos.le
    linarith

/-! ### 3. Typical dyadic block Prime vs Integer identity via Type I + Type II + Fourier -/

private lemma sum_vonMangoldt_sub_primes_Ioc_le {u : ℕ} (hu : 16 ≤ u) :
    (∑ n ∈ Finset.Ioc u (2 * u), if Nat.Prime n then 0 else ArithmeticFunction.vonMangoldt n) ≤
      ((Nat.sqrt (2 * u) + 1 : ℕ) : ℝ) * ((Nat.log 2 (2 * u) + 1 : ℕ) : ℝ) * Real.log ((2 * u : ℕ) : ℝ) := by
  let S := (Finset.Ioc u (2 * u)).filter (fun n => ¬ Nat.Prime n ∧ IsPrimePow n)
  have hsum_eq : (∑ n ∈ Finset.Ioc u (2 * u), if Nat.Prime n then 0 else ArithmeticFunction.vonMangoldt n) =
      ∑ n ∈ S, ArithmeticFunction.vonMangoldt n := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hp : Nat.Prime n
    · simp [hp]
    · by_cases hpp : IsPrimePow n
      · simp [hp, hpp]
      · simp [hp, hpp, ArithmeticFunction.vonMangoldt_eq_zero_iff]
  rw [hsum_eq]
  have hcard : S.card ≤ (Nat.sqrt (2 * u) + 1) * (Nat.log 2 (2 * u) + 1) := by
    let B := (Finset.range (Nat.sqrt (2 * u) + 1)) ×ˢ (Finset.range (Nat.log 2 (2 * u) + 1))
    have hsub : S ⊆ B.image (fun pe => pe.1 ^ pe.2) := by
      intro n hn
      have hn' := Finset.mem_filter.mp hn
      have hnI := Finset.mem_Ioc.mp hn'.1
      obtain ⟨p, e, hp_nat, he0, rfl⟩ := (isPrimePow_nat_iff n).mp hn'.2.2
      have he2 : 2 ≤ e := by
        by_contra hlt
        have he1 : e = 1 := by omega
        subst he1
        simp at hn'
        exact hn'.2.1 hp_nat
      have hp_sq : p * p ≤ 2 * u := by
        have h1 : p ^ 2 ≤ p ^ e := Nat.pow_le_pow_right hp_nat.pos he2
        rw [sq] at h1
        exact h1.trans hnI.2
      have hp_le : p ≤ Nat.sqrt (2 * u) := Nat.le_sqrt.mpr hp_sq
      have he_le : e ≤ Nat.log 2 (2 * u) := by
        have h1 : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp_nat.two_le e
        exact Nat.le_log_of_pow_le (by norm_num) (h1.trans hnI.2)
      exact Finset.mem_image.mpr ⟨(p, e),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, rfl⟩
    calc S.card ≤ (B.image (fun pe => pe.1 ^ pe.2)).card := Finset.card_le_card hsub
      _ ≤ B.card := Finset.card_image_le
      _ = (Nat.sqrt (2 * u) + 1) * (Nat.log 2 (2 * u) + 1) := by
          dsimp only [B]; rw [Finset.card_product, Finset.card_range, Finset.card_range]
  calc ∑ n ∈ S, ArithmeticFunction.vonMangoldt n
      ≤ ∑ _n ∈ S, Real.log ((2 * u : ℕ) : ℝ) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hnI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
        exact ArithmeticFunction.vonMangoldt_le_log.trans
          (Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) (by exact_mod_cast hnI.2))
    _ = (S.card : ℝ) * Real.log ((2 * u : ℕ) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((Nat.sqrt (2 * u) + 1) * (Nat.log 2 (2 * u) + 1) : ℕ) : ℝ) * Real.log ((2 * u : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
          (Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * u by omega)))
    _ = ((Nat.sqrt (2 * u) + 1 : ℕ) : ℝ) * ((Nat.log 2 (2 * u) + 1 : ℕ) : ℝ) * Real.log ((2 * u : ℕ) : ℝ) := by
        push_cast; ring

private lemma typical_dyadic_prime_vs_int :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ u0 : ℕ, 16 ≤ u0 ∧
      ∀ (u j' : ℕ), u0 ≤ u → (j' : ℝ) ≤ Real.log (u : ℝ) →
        |(∑ p ∈ (Finset.Ioc u (2 * u)).filter
            (fun p => Nat.Prime p ∧ GoldbachTypeI.qhl u 2 k (p + 2) ∧ ArithmeticFunction.cardFactors (p + 2) = j'),
            Real.log (p : ℝ)) -
          (∑ m ∈ (Finset.Ioc (u + 2) (2 * u + 2)).filter
            (fun m => Odd m ∧ GoldbachTypeI.qhl u 2 k m ∧ ArithmeticFunction.cardFactors m = j'),
            2 * C2 * rho m)| ≤
          6 * (u : ℝ) / (Real.log (u : ℝ)) ^ (8 : ℝ) := by
  obtain ⟨k, hk, x_II, _, hII⟩ := typeII_shift2_bound 10 (by norm_num)
  obtain ⟨x_T1, _, hT1⟩ := typeI_T1_shift2_asymp k hk (A_tot := 10) (by norm_num)
  obtain ⟨x_T2, _, hT2⟩ := typeI_T2_shift2_bound k hk (A_tot := 10) (by norm_num)
  have hlim_choose : Filter.Tendsto
      (fun t : ℝ => (Real.log (Real.log t)) ^ (3 * k) / (Real.log t) ^ (2 : ℝ)) Filter.atTop (nhds 0) := by
    have h1 := (isLittleO_log_rpow_rpow_atTop ((3 * k : ℕ) : ℝ) (by norm_num : (0 : ℝ) < 2)).tendsto_div_nhds_zero
    have h2 := h1.comp Real.tendsto_log_atTop
    refine h2.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (Real.exp 1)] with t _
    dsimp only [Function.comp_apply]
    rw [Real.rpow_natCast]
  obtain ⟨X_ch, hX_ch⟩ := Filter.eventually_atTop.mp (hlim_choose.eventually (gt_mem_nhds zero_lt_one))
  have hlim_rough : Filter.Tendsto
      (fun t : ℝ => 2 * ((Real.exp ((Real.log t) ^ (3 / 10 : ℝ)) + 4 * Real.log t) * Real.log (2 * t)) *
        (Real.log t) ^ (10 : ℝ) / t) Filter.atTop (nhds 0) := by
    have hlo1 : Filter.Tendsto (fun t : ℝ => Real.exp ((Real.log t) ^ (3 / 10 : ℝ)) / t ^ (1 / 2 : ℝ))
        Filter.atTop (nhds 0) := by
      have hsub : Filter.Tendsto (fun y : ℝ => y ^ (3 / 10 : ℝ) - (1 / 2 : ℝ) * y) Filter.atTop Filter.atBot := by
        have hl : Filter.Tendsto (fun y : ℝ => y ^ (-(7 / 10 : ℝ))) Filter.atTop (nhds 0) :=
          tendsto_rpow_neg_atTop (by norm_num)
        have hev := hl.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
        rw [Filter.tendsto_atBot]
        intro b
        filter_upwards [hev, Filter.eventually_gt_atTop (max 1 (-4 * b))] with y hy hy1
        have hypos : 0 < y := lt_of_lt_of_le (by norm_num) ((le_max_left 1 _).trans hy1.le)
        have hmul : y ^ (3 / 10 : ℝ) = y ^ (-(7 / 10 : ℝ)) * y := by
          calc y ^ (3 / 10 : ℝ) = y ^ (-(7 / 10 : ℝ) + 1) := by norm_num
            _ = y ^ (-(7 / 10 : ℝ)) * y ^ (1 : ℝ) := Real.rpow_add hypos _ _
            _ = y ^ (-(7 / 10 : ℝ)) * y := by rw [Real.rpow_one]
        have hlt : y ^ (3 / 10 : ℝ) < (1 / 4 : ℝ) * y := by rw [hmul]; exact mul_lt_mul_of_pos_right hy hypos
        have hgtb : -4 * b < y := lt_of_le_of_lt (le_max_right 1 _) hy1
        linarith
      have hexp := Real.tendsto_exp_atBot.comp (hsub.comp Real.tendsto_log_atTop)
      refine hexp.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with t ht
      dsimp only [Function.comp_apply]
      rw [Real.exp_sub]
      congr 1
      rw [Real.rpow_def_of_pos (by linarith : 0 < t), mul_comm]
    have hlo2 : Filter.Tendsto (fun t : ℝ => (Real.log (2 * t) * (Real.log t) ^ (10 : ℝ)) / t ^ (1 / 2 : ℝ))
        Filter.atTop (nhds 0) := by
      have h1 := (isLittleO_log_rpow_rpow_atTop (11 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
      refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using h1.const_mul 2)
      filter_upwards [Filter.eventually_gt_atTop (4 : ℝ)] with t ht
      have hLpos : 0 < Real.log t := Real.log_pos (by linarith)
      have hL2t_nn : 0 ≤ Real.log (2 * t) := Real.log_nonneg (by linarith)
      have hL2 : Real.log (2 * t) ≤ 2 * Real.log t := by
        rw [Real.log_mul (by norm_num) (by linarith)]
        linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ t)]
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hpow11 : Real.log t * (Real.log t) ^ (10 : ℝ) = (Real.log t) ^ (11 : ℝ) := by
        calc Real.log t * (Real.log t) ^ (10 : ℝ)
            = (Real.log t) ^ (1 : ℝ) * (Real.log t) ^ (10 : ℝ) := by rw [Real.rpow_one]
          _ = (Real.log t) ^ (1 + 10 : ℝ) := (Real.rpow_add hLpos _ _).symm
          _ = (Real.log t) ^ (11 : ℝ) := by norm_num
      have hnum : Real.log (2 * t) * (Real.log t) ^ (10 : ℝ) ≤ 2 * (Real.log t) ^ (11 : ℝ) := by
        calc Real.log (2 * t) * (Real.log t) ^ (10 : ℝ)
            ≤ (2 * Real.log t) * (Real.log t) ^ (10 : ℝ) :=
              mul_le_mul_of_nonneg_right hL2 (Real.rpow_nonneg hLpos.le _)
          _ = 2 * (Real.log t * (Real.log t) ^ (10 : ℝ)) := by ring
          _ = 2 * (Real.log t) ^ (11 : ℝ) := by rw [hpow11]
      calc Real.log (2 * t) * (Real.log t) ^ (10 : ℝ) / t ^ (1 / 2 : ℝ)
          ≤ (2 * (Real.log t) ^ (11 : ℝ)) / t ^ (1 / 2 : ℝ) := div_le_div_of_nonneg_right hnum (by positivity)
        _ = 2 * ((Real.log t) ^ (11 : ℝ) / t ^ (1 / 2 : ℝ)) := by ring
    have hlo3 : Filter.Tendsto (fun t : ℝ => (4 * Real.log t * Real.log (2 * t) * (Real.log t) ^ (10 : ℝ)) / t)
        Filter.atTop (nhds 0) := by
      have h1 := (isLittleO_log_rpow_rpow_atTop (12 : ℝ) (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
      refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using h1.const_mul 8)
      filter_upwards [Filter.eventually_gt_atTop (4 : ℝ)] with t ht
      have hLpos : 0 < Real.log t := Real.log_pos (by linarith)
      have hL2t_nn : 0 ≤ Real.log (2 * t) := Real.log_nonneg (by linarith)
      have hL2 : Real.log (2 * t) ≤ 2 * Real.log t := by
        rw [Real.log_mul (by norm_num) (by linarith)]
        linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ t)]
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_one]
      have hpow12 : Real.log t * Real.log t * (Real.log t) ^ (10 : ℝ) = (Real.log t) ^ (12 : ℝ) := by
        calc Real.log t * Real.log t * (Real.log t) ^ (10 : ℝ)
            = (Real.log t) ^ (1 : ℝ) * (Real.log t) ^ (1 : ℝ) * (Real.log t) ^ (10 : ℝ) := by rw [Real.rpow_one]
          _ = (Real.log t) ^ (1 + 1 + 10 : ℝ) := by rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
          _ = (Real.log t) ^ (12 : ℝ) := by norm_num
      have hnum : 4 * Real.log t * Real.log (2 * t) * (Real.log t) ^ (10 : ℝ) ≤ 8 * (Real.log t) ^ (12 : ℝ) := by
        calc 4 * Real.log t * Real.log (2 * t) * (Real.log t) ^ (10 : ℝ)
            ≤ 4 * Real.log t * (2 * Real.log t) * (Real.log t) ^ (10 : ℝ) := by
              have h1 := mul_le_mul_of_nonneg_left hL2 (by positivity : 0 ≤ 4 * Real.log t)
              exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hLpos.le _)
          _ = 8 * (Real.log t * Real.log t * (Real.log t) ^ (10 : ℝ)) := by ring
          _ = 8 * (Real.log t) ^ (12 : ℝ) := by rw [hpow12]
      calc 4 * Real.log t * Real.log (2 * t) * (Real.log t) ^ (10 : ℝ) / t
          ≤ 8 * (Real.log t) ^ (12 : ℝ) / t := div_le_div_of_nonneg_right hnum (by linarith)
        _ = 8 * ((Real.log t) ^ (12 : ℝ) / t) := by ring
    have hcomb := ((hlo1.mul hlo2).add hlo3).const_mul 2
    simp only [mul_zero, add_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with t ht
    have htpos : 0 < t := by linarith
    have hsq : t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) = t := by rw [← Real.rpow_add htpos]; norm_num
    field_simp [htpos.ne', (Real.rpow_pos_of_pos htpos (1 / 2 : ℝ)).ne']
    rw [show (t ^ (1 / 2 : ℝ)) ^ 2 = t by rw [sq, hsq]]
    ring
  obtain ⟨X_r, hX_r⟩ := Filter.eventually_atTop.mp (hlim_rough.eventually (gt_mem_nhds zero_lt_one))
  have hlim_pp : Filter.Tendsto
      (fun t : ℝ => (Real.sqrt (2 * t) + 1) * (3 * Real.log (2 * t) + 1) * Real.log (2 * t) *
        (Real.log t) ^ (8 : ℝ) / t) Filter.atTop (nhds 0) := by
    have h1 := (isLittleO_log_rpow_rpow_atTop (10 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using h1.const_mul 200)
    filter_upwards [Filter.eventually_gt_atTop (16 : ℝ)] with t ht
    have htpos : 0 < t := by linarith
    have hLpos : 0 < Real.log t := Real.log_pos (by linarith)
    have hL2t_nn : 0 ≤ Real.log (2 * t) := Real.log_nonneg (by linarith)
    have hL1 : 1 ≤ Real.log t := by
      have : Real.exp 1 < 16 := by linarith [Real.exp_one_lt_d9]
      rw [← Real.log_exp 1]
      exact (Real.log_lt_log (Real.exp_pos 1) (this.trans ht)).le
    have hL2 : Real.log (2 * t) ≤ 2 * Real.log t := by
      rw [Real.log_mul (by norm_num) htpos.ne']
      linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ t)]
    have hsq2 : Real.sqrt (2 * t) + 1 ≤ 3 * t ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.mul_rpow (by norm_num) htpos.le]
      have h1 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
        have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
        rwa [Real.rpow_one] at this
      have h2 : (1 : ℝ) ≤ t ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      nlinarith
    have h3L : 3 * Real.log (2 * t) + 1 ≤ 7 * Real.log t := by linarith
    have hpow10 : Real.log t * Real.log t * (Real.log t) ^ (8 : ℝ) = (Real.log t) ^ (10 : ℝ) := by
      calc Real.log t * Real.log t * (Real.log t) ^ (8 : ℝ)
          = (Real.log t) ^ (1 : ℝ) * (Real.log t) ^ (1 : ℝ) * (Real.log t) ^ (8 : ℝ) := by rw [Real.rpow_one]
        _ = (Real.log t) ^ (1 + 1 + 8 : ℝ) := by rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
        _ = (Real.log t) ^ (10 : ℝ) := by norm_num
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hsq_t : t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) = t := by rw [← Real.rpow_add htpos]; norm_num
    have hnum : (Real.sqrt (2 * t) + 1) * (3 * Real.log (2 * t) + 1) * Real.log (2 * t) * (Real.log t) ^ (8 : ℝ) ≤
        200 * t ^ (1 / 2 : ℝ) * (Real.log t) ^ (10 : ℝ) := by
      have hm1 : (Real.sqrt (2 * t) + 1) * (3 * Real.log (2 * t) + 1) ≤ (3 * t ^ (1 / 2 : ℝ)) * (7 * Real.log t) :=
        mul_le_mul hsq2 h3L (by positivity) (by positivity)
      have hm2 : (Real.sqrt (2 * t) + 1) * (3 * Real.log (2 * t) + 1) * Real.log (2 * t) ≤
          (3 * t ^ (1 / 2 : ℝ)) * (7 * Real.log t) * (2 * Real.log t) :=
        mul_le_mul hm1 hL2 hL2t_nn (by positivity)
      calc _ ≤ (3 * t ^ (1 / 2 : ℝ)) * (7 * Real.log t) * (2 * Real.log t) * (Real.log t) ^ (8 : ℝ) :=
            mul_le_mul_of_nonneg_right hm2 (Real.rpow_nonneg hLpos.le _)
        _ = 42 * t ^ (1 / 2 : ℝ) * (Real.log t * Real.log t * (Real.log t) ^ (8 : ℝ)) := by ring
        _ = 42 * t ^ (1 / 2 : ℝ) * (Real.log t) ^ (10 : ℝ) := by rw [hpow10]
        _ ≤ 200 * t ^ (1 / 2 : ℝ) * (Real.log t) ^ (10 : ℝ) := by
            have : 0 ≤ t ^ (1 / 2 : ℝ) * (Real.log t) ^ (10 : ℝ) := by positivity
            linarith
    calc _ ≤ (200 * t ^ (1 / 2 : ℝ) * (Real.log t) ^ (10 : ℝ)) / t :=
          div_le_div_of_nonneg_right hnum htpos.le
      _ = 200 * ((Real.log t) ^ (10 : ℝ) / t ^ (1 / 2 : ℝ)) := by
          have hne : t ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos htpos (1 / 2 : ℝ)).ne'
          rw [div_eq_iff htpos.ne']
          calc 200 * t ^ (1 / 2 : ℝ) * (Real.log t) ^ (10 : ℝ)
              = 200 * ((Real.log t) ^ (10 : ℝ) / t ^ (1 / 2 : ℝ)) * (t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) := by
                  field_simp [hne]
            _ = 200 * ((Real.log t) ^ (10 : ℝ) / t ^ (1 / 2 : ℝ)) * t := by rw [hsq_t]
  obtain ⟨X_pp, hX_pp⟩ := Filter.eventually_atTop.mp (hlim_pp.eventually (gt_mem_nhds zero_lt_one))
  let u0 : ℕ := max (max (max x_II x_T1) (max x_T2 100))
    (max (Nat.ceil (max X_ch (max X_r X_pp)) + 1) (Nat.ceil (Real.exp (Real.exp 2)) + 1))
  refine ⟨k, hk, u0, by dsimp only [u0]; omega, fun u j' hu hj' => ?_⟩
  have hu_II : x_II ≤ u := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hu)
  have hu_T1 : x_T1 ≤ u := ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hu)
  have hu_T2 : x_T2 ≤ u := ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hu)
  have hu100 : 100 ≤ u := ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hu)
  have hu_thr : Nat.ceil (max X_ch (max X_r X_pp)) + 1 ≤ u := (le_max_left _ _).trans ((le_max_right _ _).trans hu)
  have hu_ee2 : Nat.ceil (Real.exp (Real.exp 2)) + 1 ≤ u := (le_max_right _ _).trans ((le_max_right _ _).trans hu)
  have hu_ge_ch : X_ch ≤ (u : ℝ) :=
    (le_max_left _ _).trans ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le hu_thr))
  have hu_ge_r : X_r ≤ (u : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le hu_thr))
  have hu_ge_pp : X_pp ≤ (u : ℝ) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le hu_thr))
  have hupos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
  have hL2_ge2 : 2 ≤ Real.log (Real.log (u : ℝ)) := by
    have h1 : Real.exp (Real.exp 2) ≤ (u : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le hu_ee2)
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp] at h2
    have h3 := Real.log_le_log (Real.exp_pos _) h2
    rwa [Real.log_exp] at h3
  have hL_gt1 : 1 < Real.log (u : ℝ) := by
    have h := Real.exp_le_exp.mpr hL2_ge2
    have hLp : 0 < Real.log (u : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < u by omega))
    rw [Real.exp_log hLp] at h
    have : (1 : ℝ) < Real.exp 2 :=
      (by linarith [Real.exp_one_gt_d9] : (1 : ℝ) < Real.exp 1).trans_le (Real.exp_le_exp.mpr (by norm_num))
    linarith
  have hLpos : 0 < Real.log (u : ℝ) := by linarith
  have hper_z : ∀ z_c : ℂ, ‖z_c‖ ≤ 1 →
      ‖(∑ n ∈ Finset.Ioc u (2 * u),
          if GoldbachTypeI.qhl u 2 k (n + 2) then
            (ArithmeticFunction.vonMangoldt n : ℂ) * z_c ^ ArithmeticFunction.cardFactors (n + 2)
          else 0) -
        (∑ m ∈ (Finset.Ioc (u + 2) (2 * u + 2)).filter Odd,
          if GoldbachTypeI.qhl u 2 k m then
            (S0 (2 * m) : ℂ) * z_c ^ ArithmeticFunction.cardFactors m
          else 0)‖ ≤
      4 * (u : ℝ) / (Real.log (u : ℝ)) ^ (8 : ℝ) := by
    intro z_c hz
    have hper_J : ∀ J ∈ (Finset.range (GoldbachTypeI.q6j u)).powersetCard (3 * k),
        ‖(∑ n ∈ Finset.Ioc u (2 * u), (ArithmeticFunction.vonMangoldt n : ℂ) * F_J u k J z_c (n + 2)) -
          (∑ m ∈ (Finset.Ioc (u + 2) (2 * u + 2)).filter Odd, (S0 (2 * m) : ℂ) * F_J u k J z_c m)‖ ≤
        4 * (u : ℝ) / (Real.log (u : ℝ)) ^ (10 : ℝ) := by
      intro J hJ
      have h1 := hT1 u hu_T1 z_c hz J hJ
      have h2 := hT2 u hu_T2 z_c hz J hJ
      have h3 := hII u hu_II z_c hz J hJ
      have hrough := norm_sum_vonMangoldt_sub_rough_le (x := u) (by omega : 16 ≤ u)
        (fun n => F_J u k J z_c (n + 2)) (fun n => norm_F_J_le_one hz (n + 2))
      have hdecomp := vaughan_rough_decomp_complex (x := u) (by omega : 16 ≤ u) (fun n => F_J u k J z_c (n + 2))
      have hrough_le : 2 * (((GoldbachTypeI.q1n u : ℝ) + 4 * Real.log (u : ℝ)) * Real.log ((2 * u : ℕ) : ℝ)) ≤
          (u : ℝ) / (Real.log (u : ℝ)) ^ (10 : ℝ) := by
        have hq1n_le : (GoldbachTypeI.q1n u : ℝ) ≤ Real.exp ((Real.log (u : ℝ)) ^ (3 / 10 : ℝ)) :=
          Nat.floor_le (Real.exp_pos _).le
        have h2u : ((2 * u : ℕ) : ℝ) = 2 * (u : ℝ) := by push_cast; ring
        have hlt := (hX_r (u : ℝ) hu_ge_r).le
        have hmul := (div_le_iff₀ hupos).mp hlt
        rw [one_mul] at hmul
        rw [h2u, le_div_iff₀ (Real.rpow_pos_of_pos hLpos _)]
        have hL2u_nn : 0 ≤ Real.log (2 * (u : ℝ)) :=
          Real.log_nonneg (by linarith [show (100 : ℝ) ≤ (u : ℝ) by exact_mod_cast hu100])
        have hstep : 2 * (((GoldbachTypeI.q1n u : ℝ) + 4 * Real.log (u : ℝ)) * Real.log (2 * (u : ℝ))) ≤
            2 * ((Real.exp ((Real.log (u : ℝ)) ^ (3 / 10 : ℝ)) + 4 * Real.log (u : ℝ)) * Real.log (2 * (u : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hL2u_nn) (by norm_num)
        exact (mul_le_mul_of_nonneg_right hstep (Real.rpow_nonneg hLpos.le _)).trans hmul
      set Lsum : ℂ := ∑ n ∈ Finset.Ioc u (2 * u), (ArithmeticFunction.vonMangoldt n : ℂ) * F_J u k J z_c (n + 2)
      set Rsum : ℂ := ∑ n ∈ Finset.Ioc u (2 * u),
        ((ArithmeticFunction.vonMangoldt n * GoldbachVaughan.q07 (GoldbachTypeI.q1n u) 2 n : ℝ) : ℂ) * F_J u k J z_c (n + 2)
      set Msum : ℂ := ∑ m ∈ (Finset.Ioc (u + 2) (2 * u + 2)).filter Odd, (S0 (2 * m) : ℂ) * F_J u k J z_c m
      have hid : Lsum - Msum = (Lsum - Rsum) +
          (vaughanT1 u (fun n => F_J u k J z_c (n + 2)) - Msum) -
          vaughanT2 u (fun n => F_J u k J z_c (n + 2)) +
          vaughanTypeII u (fun n => F_J u k J z_c (n + 2)) := by
        have hR : Rsum = vaughanT1 u (fun n => F_J u k J z_c (n + 2)) -
            vaughanT2 u (fun n => F_J u k J z_c (n + 2)) +
            vaughanTypeII u (fun n => F_J u k J z_c (n + 2)) := hdecomp
        rw [hR]; ring
      rw [hid]
      have htri1 := norm_add_le ((Lsum - Rsum) + (vaughanT1 u (fun n => F_J u k J z_c (n + 2)) - Msum) -
        vaughanT2 u (fun n => F_J u k J z_c (n + 2))) (vaughanTypeII u (fun n => F_J u k J z_c (n + 2)))
      have htri2 := norm_sub_le ((Lsum - Rsum) + (vaughanT1 u (fun n => F_J u k J z_c (n + 2)) - Msum))
        (vaughanT2 u (fun n => F_J u k J z_c (n + 2)))
      have htri3 := norm_add_le (Lsum - Rsum) (vaughanT1 u (fun n => F_J u k J z_c (n + 2)) - Msum)
      have h4eq : (u : ℝ) / (Real.log (u : ℝ)) ^ (10 : ℝ) + (u : ℝ) / (Real.log (u : ℝ)) ^ (10 : ℝ) +
          (u : ℝ) / (Real.log (u : ℝ)) ^ (10 : ℝ) + (u : ℝ) / (Real.log (u : ℝ)) ^ (10 : ℝ) =
          4 * (u : ℝ) / (Real.log (u : ℝ)) ^ (10 : ℝ) := by ring
      linarith
    have hlhs_eq :
        (∑ n ∈ Finset.Ioc u (2 * u),
          if GoldbachTypeI.qhl u 2 k (n + 2) then
            (ArithmeticFunction.vonMangoldt n : ℂ) * z_c ^ ArithmeticFunction.cardFactors (n + 2)
          else 0) =
        ∑ J ∈ (Finset.range (GoldbachTypeI.q6j u)).powersetCard (3 * k),
          ∑ n ∈ Finset.Ioc u (2 * u), (ArithmeticFunction.vonMangoldt n : ℂ) * F_J u k J z_c (n + 2) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← Finset.mul_sum, sum_F_J_eq_typical]
      split_ifs <;> simp
    have hrhs_eq :
        (∑ m ∈ (Finset.Ioc (u + 2) (2 * u + 2)).filter Odd,
          if GoldbachTypeI.qhl u 2 k m then
            (S0 (2 * m) : ℂ) * z_c ^ ArithmeticFunction.cardFactors m
          else 0) =
        ∑ J ∈ (Finset.range (GoldbachTypeI.q6j u)).powersetCard (3 * k),
          ∑ m ∈ (Finset.Ioc (u + 2) (2 * u + 2)).filter Odd, (S0 (2 * m) : ℂ) * F_J u k J z_c m := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.mul_sum, sum_F_J_eq_typical]
      split_ifs <;> simp
    rw [hlhs_eq, hrhs_eq, ← Finset.sum_sub_distrib]
    have hcard_le : (((Finset.range (GoldbachTypeI.q6j u)).powersetCard (3 * k)).card : ℝ) ≤
        (Real.log (u : ℝ)) ^ (2 : ℝ) := by
      rw [Finset.card_powersetCard, Finset.card_range]
      have h1 : ((GoldbachTypeI.q6j u).choose (3 * k) : ℝ) ≤ (GoldbachTypeI.q6j u : ℝ) ^ (3 * k) := by
        exact_mod_cast Nat.choose_le_pow (GoldbachTypeI.q6j u) (3 * k)
      have h2 : (GoldbachTypeI.q6j u : ℝ) ≤ Real.log (Real.log (u : ℝ)) := by
        unfold GoldbachTypeI.q6j
        have hfl := Nat.floor_le (by
          have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
          positivity : 0 ≤ (1 / 10 : ℝ) * Real.log (Real.log (u : ℝ)) / Real.log 2)
        have hdiv : (1 / 10 : ℝ) * Real.log (Real.log (u : ℝ)) / Real.log 2 ≤ Real.log (Real.log (u : ℝ)) := by
          have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
          rw [div_le_iff₀ (by linarith)]
          nlinarith
        exact hfl.trans hdiv
      have h3 := (hX_ch (u : ℝ) hu_ge_ch).le
      have h4 := (div_le_one (Real.rpow_pos_of_pos hLpos (2 : ℝ))).mp h3
      exact h1.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) h2 (3 * k)).trans h4)
    calc ‖∑ J ∈ (Finset.range (GoldbachTypeI.q6j u)).powersetCard (3 * k), _‖
        ≤ ∑ J ∈ (Finset.range (GoldbachTypeI.q6j u)).powersetCard (3 * k),
            (4 * (u : ℝ) / (Real.log (u : ℝ)) ^ (10 : ℝ)) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hper_J)
      _ = (((Finset.range (GoldbachTypeI.q6j u)).powersetCard (3 * k)).card : ℝ) *
            (4 * (u : ℝ) / (Real.log (u : ℝ)) ^ (10 : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Real.log (u : ℝ)) ^ (2 : ℝ) * (4 * (u : ℝ) / (Real.log (u : ℝ)) ^ (10 : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = 4 * (u : ℝ) / (Real.log (u : ℝ)) ^ (8 : ℝ) := by
          have hpow : (Real.log (u : ℝ)) ^ (10 : ℝ) =
              (Real.log (u : ℝ)) ^ (2 : ℝ) * (Real.log (u : ℝ)) ^ (8 : ℝ) := by
            rw [← Real.rpow_add hLpos]; norm_num
          rw [hpow]
          field_simp [(Real.rpow_pos_of_pos hLpos (2 : ℝ)).ne', (Real.rpow_pos_of_pos hLpos (8 : ℝ)).ne']
  let M : ℕ := Nat.ceil (2 * Real.log ((2 * u + 2 : ℕ) : ℝ)) + 2
  have hM_pos : 0 < M := by dsimp only [M]; omega
  have hj'_lt : j' < M := by
    have hlog_le : Real.log (u : ℝ) ≤ Real.log ((2 * u + 2 : ℕ) : ℝ) :=
      Real.log_le_log hupos (by exact_mod_cast (show u ≤ 2 * u + 2 by omega))
    have hlt : (j' : ℝ) < (M : ℝ) := by
      dsimp only [M]
      rw [Nat.cast_add, Nat.cast_ofNat]
      have hceil := Nat.le_ceil (2 * Real.log ((2 * u + 2 : ℕ) : ℝ))
      linarith
    exact_mod_cast hlt
  have hcf_lt : ∀ m : ℕ, 1 ≤ m → m ≤ 2 * u + 2 → ArithmeticFunction.cardFactors m < M := by
    intro m hm1 hm2
    have h1 := cardFactors_le_log_div_log_two hm1
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlogm : Real.log (m : ℝ) ≤ Real.log ((2 * u + 2 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast hm1) (by exact_mod_cast hm2)
    have h2 : Real.log (m : ℝ) / Real.log 2 ≤ 2 * Real.log ((2 * u + 2 : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [Real.log_nonneg (by exact_mod_cast hm1 : (1 : ℝ) ≤ (m : ℝ))]
    have hlt : (ArithmeticFunction.cardFactors m : ℝ) < (M : ℝ) := by
      dsimp only [M]
      rw [Nat.cast_add, Nat.cast_ofNat]
      have hceil := Nat.le_ceil (2 * Real.log ((2 * u + 2 : ℕ) : ℝ))
      linarith
    exact_mod_cast hlt
  have hfourier_diff :
      |(∑ n ∈ Finset.Ioc u (2 * u),
          if GoldbachTypeI.qhl u 2 k (n + 2) ∧ ArithmeticFunction.cardFactors (n + 2) = j' then
            ArithmeticFunction.vonMangoldt n else 0) -
        (∑ m ∈ (Finset.Ioc (u + 2) (2 * u + 2)).filter Odd,
          if GoldbachTypeI.qhl u 2 k m ∧ ArithmeticFunction.cardFactors m = j' then
            S0 (2 * m) else 0)| ≤
      4 * (u : ℝ) / (Real.log (u : ℝ)) ^ (8 : ℝ) := by
    let diff_r : ℕ → ℂ := fun r =>
      (∑ n ∈ Finset.Ioc u (2 * u),
          if GoldbachTypeI.qhl u 2 k (n + 2) then
            (ArithmeticFunction.vonMangoldt n : ℂ) * (fourierRoot M r) ^ ArithmeticFunction.cardFactors (n + 2)
          else 0) -
        (∑ m ∈ (Finset.Ioc (u + 2) (2 * u + 2)).filter Odd,
          if GoldbachTypeI.qhl u 2 k m then
            (S0 (2 * m) : ℂ) * (fourierRoot M r) ^ ArithmeticFunction.cardFactors m
          else 0)
    let D : ℂ := (M : ℂ)⁻¹ * ∑ r ∈ Finset.range M, (fourierRoot M r)⁻¹ ^ j' * diff_r r
    have hD_eq : D =
        (((∑ n ∈ Finset.Ioc u (2 * u),
            if GoldbachTypeI.qhl u 2 k (n + 2) ∧ ArithmeticFunction.cardFactors (n + 2) = j' then
              ArithmeticFunction.vonMangoldt n else 0) -
          (∑ m ∈ (Finset.Ioc (u + 2) (2 * u + 2)).filter Odd,
            if GoldbachTypeI.qhl u 2 k m ∧ ArithmeticFunction.cardFactors m = j' then
              S0 (2 * m) else 0) : ℝ) : ℂ) := by
      dsimp only [D, diff_r]
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, mul_sub, Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_sum]
      congr 1
      · simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn2 : n + 2 ≤ 2 * u + 2 := by have := (Finset.mem_Ioc.mp hn).2; omega
        rw [← Finset.mul_sum]
        by_cases htyp : GoldbachTypeI.qhl u 2 k (n + 2)
        · simp_rw [ite_eq_left htyp]
          have hpull : (∑ r ∈ Finset.range M,
              (fourierRoot M r)⁻¹ ^ j' * ((ArithmeticFunction.vonMangoldt n : ℂ) *
                (fourierRoot M r) ^ ArithmeticFunction.cardFactors (n + 2))) =
              (ArithmeticFunction.vonMangoldt n : ℂ) *
                ∑ r ∈ Finset.range M, (fourierRoot M r)⁻¹ ^ j' *
                  (fourierRoot M r) ^ ArithmeticFunction.cardFactors (n + 2) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
          rw [hpull, ← mul_assoc, mul_comm ((M : ℂ)⁻¹), mul_assoc,
            fourier_cardFactors_indicator hM_pos hj'_lt (hcf_lt (n + 2) (by omega) hn2)]
          by_cases hj : ArithmeticFunction.cardFactors (n + 2) = j'
          · simp [htyp, hj]
          · simp [htyp, hj]
        · simp [htyp]
      · simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hmI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1
        rw [← Finset.mul_sum]
        by_cases htyp : GoldbachTypeI.qhl u 2 k m
        · simp_rw [ite_eq_left htyp]
          have hpull : (∑ r ∈ Finset.range M,
              (fourierRoot M r)⁻¹ ^ j' * ((S0 (2 * m) : ℂ) *
                (fourierRoot M r) ^ ArithmeticFunction.cardFactors m)) =
              (S0 (2 * m) : ℂ) *
                ∑ r ∈ Finset.range M, (fourierRoot M r)⁻¹ ^ j' *
                  (fourierRoot M r) ^ ArithmeticFunction.cardFactors m := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
          rw [hpull, ← mul_assoc, mul_comm ((M : ℂ)⁻¹), mul_assoc,
            fourier_cardFactors_indicator hM_pos hj'_lt (hcf_lt m (by omega) hmI.2)]
          by_cases hj : ArithmeticFunction.cardFactors m = j'
          · simp [htyp, hj]
          · simp [htyp, hj]
        · simp [htyp]
    have hD_bd : ‖D‖ ≤ 4 * (u : ℝ) / (Real.log (u : ℝ)) ^ (8 : ℝ) := by
      dsimp only [D]
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have hsum_le : ‖∑ r ∈ Finset.range M, (fourierRoot M r)⁻¹ ^ j' * diff_r r‖ ≤
          (M : ℝ) * (4 * (u : ℝ) / (Real.log (u : ℝ)) ^ (8 : ℝ)) := by
        calc ‖∑ r ∈ Finset.range M, (fourierRoot M r)⁻¹ ^ j' * diff_r r‖
            ≤ ∑ r ∈ Finset.range M, ‖(fourierRoot M r)⁻¹ ^ j' * diff_r r‖ := norm_sum_le _ _
          _ ≤ ∑ _r ∈ Finset.range M, (4 * (u : ℝ) / (Real.log (u : ℝ)) ^ (8 : ℝ)) := by
              refine Finset.sum_le_sum fun r _ => ?_
              rw [norm_mul, norm_pow, norm_inv, norm_fourierRoot, inv_one, one_pow, one_mul]
              exact hper_z (fourierRoot M r) (norm_fourierRoot M r).le
          _ = (M : ℝ) * (4 * (u : ℝ) / (Real.log (u : ℝ)) ^ (8 : ℝ)) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      calc (M : ℝ)⁻¹ * ‖∑ r ∈ Finset.range M, (fourierRoot M r)⁻¹ ^ j' * diff_r r‖
          ≤ (M : ℝ)⁻¹ * ((M : ℝ) * (4 * (u : ℝ) / (Real.log (u : ℝ)) ^ (8 : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = 4 * (u : ℝ) / (Real.log (u : ℝ)) ^ (8 : ℝ) := by
            have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
            field_simp [hMposR.ne']
    rw [hD_eq, Complex.norm_real, Real.norm_eq_abs] at hD_bd
    exact hD_bd
  have hpp_diff :
      |(∑ p ∈ (Finset.Ioc u (2 * u)).filter
          (fun p => Nat.Prime p ∧ GoldbachTypeI.qhl u 2 k (p + 2) ∧ ArithmeticFunction.cardFactors (p + 2) = j'),
          Real.log (p : ℝ)) -
        (∑ n ∈ Finset.Ioc u (2 * u),
          if GoldbachTypeI.qhl u 2 k (n + 2) ∧ ArithmeticFunction.cardFactors (n + 2) = j' then
            ArithmeticFunction.vonMangoldt n else 0)| ≤
      (u : ℝ) / (Real.log (u : ℝ)) ^ (8 : ℝ) := by
    have hp_eq :
        (∑ p ∈ (Finset.Ioc u (2 * u)).filter
          (fun p => Nat.Prime p ∧ GoldbachTypeI.qhl u 2 k (p + 2) ∧ ArithmeticFunction.cardFactors (p + 2) = j'),
          Real.log (p : ℝ)) =
        ∑ n ∈ Finset.Ioc u (2 * u),
          if Nat.Prime n ∧ GoldbachTypeI.qhl u 2 k (n + 2) ∧ ArithmeticFunction.cardFactors (n + 2) = j' then
            ArithmeticFunction.vonMangoldt n else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases h : Nat.Prime n ∧ GoldbachTypeI.qhl u 2 k (n + 2) ∧ ArithmeticFunction.cardFactors (n + 2) = j'
      · rw [ite_eq_left h, ite_eq_left h, ArithmeticFunction.vonMangoldt_apply_prime h.1]
      · rw [ite_eq_right h, ite_eq_right h]
    rw [hp_eq, ← Finset.sum_sub_distrib]
    have hle_pp :
        |∑ n ∈ Finset.Ioc u (2 * u),
          ((if Nat.Prime n ∧ GoldbachTypeI.qhl u 2 k (n + 2) ∧ ArithmeticFunction.cardFactors (n + 2) = j' then
              ArithmeticFunction.vonMangoldt n else 0) -
           (if GoldbachTypeI.qhl u 2 k (n + 2) ∧ ArithmeticFunction.cardFactors (n + 2) = j' then
              ArithmeticFunction.vonMangoldt n else 0))| ≤
        ∑ n ∈ Finset.Ioc u (2 * u), if Nat.Prime n then 0 else ArithmeticFunction.vonMangoldt n := by
      calc _ ≤ ∑ n ∈ Finset.Ioc u (2 * u),
              |(if Nat.Prime n ∧ GoldbachTypeI.qhl u 2 k (n + 2) ∧ ArithmeticFunction.cardFactors (n + 2) = j' then
                  ArithmeticFunction.vonMangoldt n else 0) -
               (if GoldbachTypeI.qhl u 2 k (n + 2) ∧ ArithmeticFunction.cardFactors (n + 2) = j' then
                  ArithmeticFunction.vonMangoldt n else 0)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.Ioc u (2 * u), if Nat.Prime n then 0 else ArithmeticFunction.vonMangoldt n := by
            refine Finset.sum_le_sum fun n _ => ?_
            by_cases hp : Nat.Prime n
            · simp [hp]
            · rw [ite_eq_right hp]
              by_cases hc : GoldbachTypeI.qhl u 2 k (n + 2) ∧ ArithmeticFunction.cardFactors (n + 2) = j'
              · simp [hp, hc, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
              · simp [hp, hc, ArithmeticFunction.vonMangoldt_nonneg]
    have hstep := sum_vonMangoldt_sub_primes_Ioc_le (by omega : 16 ≤ u)
    have hsqrt_le : ((Nat.sqrt (2 * u) + 1 : ℕ) : ℝ) ≤ Real.sqrt (2 * (u : ℝ)) + 1 := by
      push_cast
      have h1 : (Nat.sqrt (2 * u) : ℝ) ≤ Real.sqrt ((2 * u : ℕ) : ℝ) := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
        exact_mod_cast Nat.sqrt_le (2 * u)
      have h2 : ((2 * u : ℕ) : ℝ) = 2 * (u : ℝ) := by push_cast; ring
      rw [h2] at h1; linarith
    have hlog2_le : ((Nat.log 2 (2 * u) + 1 : ℕ) : ℝ) ≤ 3 * Real.log (2 * (u : ℝ)) + 1 := by
      push_cast
      have h1 : (2 : ℝ) ^ (Nat.log 2 (2 * u)) ≤ 2 * (u : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : 2 * u ≠ 0)
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_pow] at h2
      have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 (2 * u))]
    have h2u_eq : ((2 * u : ℕ) : ℝ) = 2 * (u : ℝ) := by push_cast; ring
    have hpp_u' := (div_le_iff₀ hupos).mp (hX_pp (u : ℝ) hu_ge_pp).le
    rw [one_mul] at hpp_u'
    have hpp_final : ((Nat.sqrt (2 * u) + 1 : ℕ) : ℝ) * ((Nat.log 2 (2 * u) + 1 : ℕ) : ℝ) *
        Real.log ((2 * u : ℕ) : ℝ) ≤ (u : ℝ) / (Real.log (u : ℝ)) ^ (8 : ℝ) := by
      rw [h2u_eq, le_div_iff₀ (Real.rpow_pos_of_pos hLpos _)]
      have hL2u_nn : 0 ≤ Real.log (2 * (u : ℝ)) :=
        Real.log_nonneg (by linarith [show (100 : ℝ) ≤ (u : ℝ) by exact_mod_cast hu100])
      have hmul : ((Nat.sqrt (2 * u) + 1 : ℕ) : ℝ) * ((Nat.log 2 (2 * u) + 1 : ℕ) : ℝ) *
          Real.log (2 * (u : ℝ)) ≤
          (Real.sqrt (2 * (u : ℝ)) + 1) * (3 * Real.log (2 * (u : ℝ)) + 1) * Real.log (2 * (u : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hsqrt_le hlog2_le (by positivity) (by positivity)) hL2u_nn
      exact (mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hLpos.le _)).trans hpp_u'
    exact hle_pp.trans (hstep.trans hpp_final)
  have hint_eq :
      (∑ m ∈ (Finset.Ioc (u + 2) (2 * u + 2)).filter Odd,
        if GoldbachTypeI.qhl u 2 k m ∧ ArithmeticFunction.cardFactors m = j' then S0 (2 * m) else 0) =
      ∑ m ∈ (Finset.Ioc (u + 2) (2 * u + 2)).filter
        (fun m => Odd m ∧ GoldbachTypeI.qhl u 2 k m ∧ ArithmeticFunction.cardFactors m = j'),
        2 * C2 * rho m := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases ho : Odd m
    · by_cases hc : GoldbachTypeI.qhl u 2 k m ∧ ArithmeticFunction.cardFactors m = j'
      · simp [ho, hc, S0_two_mul_eq]
      · simp [ho, hc]
    · simp [ho]
  rw [hint_eq] at hfourier_diff
  have htri :
      |(∑ p ∈ (Finset.Ioc u (2 * u)).filter
          (fun p => Nat.Prime p ∧ GoldbachTypeI.qhl u 2 k (p + 2) ∧ ArithmeticFunction.cardFactors (p + 2) = j'),
          Real.log (p : ℝ)) -
        (∑ m ∈ (Finset.Ioc (u + 2) (2 * u + 2)).filter
          (fun m => Odd m ∧ GoldbachTypeI.qhl u 2 k m ∧ ArithmeticFunction.cardFactors m = j'),
          2 * C2 * rho m)| ≤
      |(∑ p ∈ (Finset.Ioc u (2 * u)).filter
          (fun p => Nat.Prime p ∧ GoldbachTypeI.qhl u 2 k (p + 2) ∧ ArithmeticFunction.cardFactors (p + 2) = j'),
          Real.log (p : ℝ)) -
        (∑ n ∈ Finset.Ioc u (2 * u),
          if GoldbachTypeI.qhl u 2 k (n + 2) ∧ ArithmeticFunction.cardFactors (n + 2) = j' then
            ArithmeticFunction.vonMangoldt n else 0)| +
      |(∑ n ∈ Finset.Ioc u (2 * u),
          if GoldbachTypeI.qhl u 2 k (n + 2) ∧ ArithmeticFunction.cardFactors (n + 2) = j' then
            ArithmeticFunction.vonMangoldt n else 0) -
        (∑ m ∈ (Finset.Ioc (u + 2) (2 * u + 2)).filter
          (fun m => Odd m ∧ GoldbachTypeI.qhl u 2 k m ∧ ArithmeticFunction.cardFactors m = j'),
          2 * C2 * rho m)| := by
    have := abs_add_le
      ((∑ p ∈ (Finset.Ioc u (2 * u)).filter
          (fun p => Nat.Prime p ∧ GoldbachTypeI.qhl u 2 k (p + 2) ∧ ArithmeticFunction.cardFactors (p + 2) = j'),
          Real.log (p : ℝ)) -
        (∑ n ∈ Finset.Ioc u (2 * u),
          if GoldbachTypeI.qhl u 2 k (n + 2) ∧ ArithmeticFunction.cardFactors (n + 2) = j' then
            ArithmeticFunction.vonMangoldt n else 0))
      ((∑ n ∈ Finset.Ioc u (2 * u),
          if GoldbachTypeI.qhl u 2 k (n + 2) ∧ ArithmeticFunction.cardFactors (n + 2) = j' then
            ArithmeticFunction.vonMangoldt n else 0) -
        (∑ m ∈ (Finset.Ioc (u + 2) (2 * u + 2)).filter
          (fun m => Odd m ∧ GoldbachTypeI.qhl u 2 k m ∧ ArithmeticFunction.cardFactors m = j'),
          2 * C2 * rho m))
    simpa [sub_add_sub_cancel] using this
  have h5 : (u : ℝ) / (Real.log (u : ℝ)) ^ (8 : ℝ) + 4 * (u : ℝ) / (Real.log (u : ℝ)) ^ (8 : ℝ) ≤
      6 * (u : ℝ) / (Real.log (u : ℝ)) ^ (8 : ℝ) := by
    have hnn : 0 ≤ (u : ℝ) / (Real.log (u : ℝ)) ^ (8 : ℝ) := by positivity
    have heq5 : (u : ℝ) / (Real.log (u : ℝ)) ^ (8 : ℝ) + 4 * (u : ℝ) / (Real.log (u : ℝ)) ^ (8 : ℝ) =
        5 * ((u : ℝ) / (Real.log (u : ℝ)) ^ (8 : ℝ)) := by ring
    have heq6 : 6 * (u : ℝ) / (Real.log (u : ℝ)) ^ (8 : ℝ) =
        6 * ((u : ℝ) / (Real.log (u : ℝ)) ^ (8 : ℝ)) := by ring
    rw [heq5, heq6]; linarith
  linarith

/-! ### 4. Strong-induction dyadic assembly and prime-log conversion -/

private lemma dyadic_full_block_diff {x x_lo j' : ℕ} {A_rate E_end : ℝ}
    (hx_lo : 16 ≤ x_lo) (hA_nn : 0 ≤ A_rate) (hE_nn : 0 ≤ E_end)
    (hE_end : Real.log (x : ℝ) + 4 * C2 * Real.sqrt ((x + 2 : ℕ) : ℝ) ≤ E_end)
    (hblock : ∀ u : ℕ, x_lo ≤ u → u ≤ x →
      |(∑ p ∈ (Finset.Ioc u (2 * u)).filter
          (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (p + 2) = j'), Real.log (p : ℝ)) -
        (∑ m ∈ (Finset.Ioc (u + 2) (2 * u + 2)).filter
          (fun m => Odd m ∧ ArithmeticFunction.cardFactors m = j'), 2 * C2 * rho m)| ≤
        (u : ℝ) * A_rate) :
    ∀ B : ℕ, 1 ≤ B → B ≤ x →
      |(∑ p ∈ (Finset.Icc 1 B).filter
          (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (p + 2) = j'), Real.log (p : ℝ)) -
        (∑ m ∈ (Finset.Icc 1 (B + 2)).filter
          (fun m => Odd m ∧ ArithmeticFunction.cardFactors m = j'), 2 * C2 * rho m)| ≤
        (2 * (x_lo : ℝ) * Real.log (x : ℝ) + 32 * C2 * ((2 * x_lo + 2 : ℕ) : ℝ)) +
          (B : ℝ) * A_rate + (Nat.log 2 B : ℝ) * E_end := by
  set pP : ℕ → Prop := fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (p + 2) = j'
  set pI : ℕ → Prop := fun m => Odd m ∧ ArithmeticFunction.cardFactors m = j'
  let E_base : ℝ := 2 * (x_lo : ℝ) * Real.log (x : ℝ) + 32 * C2 * ((2 * x_lo + 2 : ℕ) : ℝ)
  intro B
  induction B using Nat.strong_induction_on with
  | ind B ih =>
    intro hB1 hBx
    have hLx_nn : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ x by omega))
    have h2C2_nn : 0 ≤ 2 * C2 := by linarith [C2_pos]
    by_cases hsmall : B < 2 * x_lo
    · have hP_nn : 0 ≤ ∑ p ∈ (Finset.Icc 1 B).filter pP, Real.log (p : ℝ) :=
        Finset.sum_nonneg fun p hp =>
          Real.log_nonneg (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1)
      have hP_le : (∑ p ∈ (Finset.Icc 1 B).filter pP, Real.log (p : ℝ)) ≤
          2 * (x_lo : ℝ) * Real.log (x : ℝ) := by
        calc _ ≤ ∑ _p ∈ (Finset.Icc 1 B).filter pP, Real.log (x : ℝ) := by
                refine Finset.sum_le_sum fun p hp => ?_
                have hpI := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
                exact Real.log_le_log (by exact_mod_cast hpI.1) (by exact_mod_cast hpI.2.trans hBx)
          _ = (((Finset.Icc 1 B).filter pP).card : ℝ) * Real.log (x : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (B : ℝ) * Real.log (x : ℝ) := by
                refine mul_le_mul_of_nonneg_right ?_ hLx_nn
                exact_mod_cast (Finset.card_filter_le _ _).trans (by simp : (Finset.Icc 1 B).card ≤ B)
          _ ≤ 2 * (x_lo : ℝ) * Real.log (x : ℝ) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast (show B ≤ 2 * x_lo by omega)) hLx_nn
      have hI_nn : 0 ≤ ∑ m ∈ (Finset.Icc 1 (B + 2)).filter pI, 2 * C2 * rho m :=
        Finset.sum_nonneg fun m _ => mul_nonneg h2C2_nn (rho_nonneg m)
      have hI_le : (∑ m ∈ (Finset.Icc 1 (B + 2)).filter pI, 2 * C2 * rho m) ≤
          32 * C2 * ((2 * x_lo + 2 : ℕ) : ℝ) := by
        calc _ ≤ ∑ m ∈ Finset.Icc 1 (B + 2), 2 * C2 * rho m :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun m _ _ => mul_nonneg h2C2_nn (rho_nonneg m))
          _ = 2 * C2 * ∑ m ∈ Finset.Icc 1 (B + 2), rho m := (Finset.mul_sum _ _ _).symm
          _ ≤ 2 * C2 * (16 * ((B + 2 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left (sum_rho_Icc_le (B + 2)) h2C2_nn
          _ ≤ 32 * C2 * ((2 * x_lo + 2 : ℕ) : ℝ) := by
                have hle : ((B + 2 : ℕ) : ℝ) ≤ ((2 * x_lo + 2 : ℕ) : ℝ) := by
                  exact_mod_cast (show B + 2 ≤ 2 * x_lo + 2 by omega)
                nlinarith [C2_pos]
      have habs : |(∑ p ∈ (Finset.Icc 1 B).filter pP, Real.log (p : ℝ)) -
          (∑ m ∈ (Finset.Icc 1 (B + 2)).filter pI, 2 * C2 * rho m)| ≤ E_base := by
        rw [abs_le]; dsimp only [E_base]; constructor <;> linarith
      have hnn1 : 0 ≤ (B : ℝ) * A_rate := mul_nonneg (Nat.cast_nonneg B) hA_nn
      have hnn2 : 0 ≤ (Nat.log 2 B : ℝ) * E_end := mul_nonneg (Nat.cast_nonneg _) hE_nn
      dsimp only [E_base] at habs
      linarith
    · have hB_ge : 2 * x_lo ≤ B := by omega
      let u : ℕ := B / 2
      have hu_lo : x_lo ≤ u := by dsimp only [u]; omega
      have hu_lt : u < B := by dsimp only [u]; omega
      have hu_le_x : u ≤ x := by omega
      have h2u_le : 2 * u ≤ B := by dsimp only [u]; omega
      have hB_le_2u1 : B ≤ 2 * u + 1 := by dsimp only [u]; omega
      have hih := ih u hu_lt (by omega : 1 ≤ u) hu_le_x
      have hblk := hblock u hu_lo hu_le_x
      have hlog_step : Nat.log 2 u + 1 ≤ Nat.log 2 B := by
        refine Nat.le_log_of_pow_le (by norm_num) ?_
        rw [pow_succ']
        have h1 : 2 ^ Nat.log 2 u ≤ u := Nat.pow_log_le_self 2 (by omega)
        omega
      have hlog_real : (Nat.log 2 u : ℝ) + 1 ≤ (Nat.log 2 B : ℝ) := by exact_mod_cast hlog_step
      have h2u_real : (u : ℝ) + (u : ℝ) ≤ (B : ℝ) := by exact_mod_cast (show u + u ≤ B by omega)
      have hP_split :
          (∑ p ∈ (Finset.Icc 1 B).filter pP, Real.log (p : ℝ)) =
          (∑ p ∈ (Finset.Icc 1 u).filter pP, Real.log (p : ℝ)) +
          (∑ p ∈ (Finset.Ioc u (2 * u)).filter pP, Real.log (p : ℝ)) +
          (∑ p ∈ (Finset.Ioc (2 * u) B).filter pP, Real.log (p : ℝ)) := by
        have hu1 : Finset.Icc 1 (2 * u) = Finset.Icc 1 u ∪ Finset.Ioc u (2 * u) := by
          ext p; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
        have hd1 : Disjoint (Finset.Icc 1 u) (Finset.Ioc u (2 * u)) := by
          rw [Finset.disjoint_left]; intro p h1 h2
          simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
        have hu2 : Finset.Icc 1 B = Finset.Icc 1 (2 * u) ∪ Finset.Ioc (2 * u) B := by
          ext p; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
        have hd2 : Disjoint (Finset.Icc 1 (2 * u)) (Finset.Ioc (2 * u) B) := by
          rw [Finset.disjoint_left]; intro p h1 h2
          simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
        rw [hu2, Finset.filter_union, Finset.sum_union (hd2.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
          hu1, Finset.filter_union, Finset.sum_union (hd1.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
      have hI_split :
          (∑ m ∈ (Finset.Icc 1 (B + 2)).filter pI, 2 * C2 * rho m) =
          (∑ m ∈ (Finset.Icc 1 (u + 2)).filter pI, 2 * C2 * rho m) +
          (∑ m ∈ (Finset.Ioc (u + 2) (2 * u + 2)).filter pI, 2 * C2 * rho m) +
          (∑ m ∈ (Finset.Ioc (2 * u + 2) (B + 2)).filter pI, 2 * C2 * rho m) := by
        have hu1 : Finset.Icc 1 (2 * u + 2) = Finset.Icc 1 (u + 2) ∪ Finset.Ioc (u + 2) (2 * u + 2) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
        have hd1 : Disjoint (Finset.Icc 1 (u + 2)) (Finset.Ioc (u + 2) (2 * u + 2)) := by
          rw [Finset.disjoint_left]; intro m h1 h2
          simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
        have hu2 : Finset.Icc 1 (B + 2) = Finset.Icc 1 (2 * u + 2) ∪ Finset.Ioc (2 * u + 2) (B + 2) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
        have hd2 : Disjoint (Finset.Icc 1 (2 * u + 2)) (Finset.Ioc (2 * u + 2) (B + 2)) := by
          rw [Finset.disjoint_left]; intro m h1 h2
          simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
        rw [hu2, Finset.filter_union, Finset.sum_union (hd2.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
          hu1, Finset.filter_union, Finset.sum_union (hd1.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
      have hend_bd :
          |(∑ p ∈ (Finset.Ioc (2 * u) B).filter pP, Real.log (p : ℝ)) -
            (∑ m ∈ (Finset.Ioc (2 * u + 2) (B + 2)).filter pI, 2 * C2 * rho m)| ≤ E_end := by
        by_cases heq : B = 2 * u
        · rw [heq, Finset.Ioc_self, Finset.Ioc_self]; simp [hE_nn]
        · have hB_eq : B = 2 * u + 1 := by omega
          have hI1 : Finset.Ioc (2 * u) B = {B} := by
            ext p; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
          have hI2 : Finset.Ioc (2 * u + 2) (B + 2) = {B + 2} := by
            ext m; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
          rw [hI1, hI2]
          have hP1_nn : 0 ≤ ∑ p ∈ ({B} : Finset ℕ).filter pP, Real.log (p : ℝ) :=
            Finset.sum_nonneg fun p hp => by
              have hpB : p = B := Finset.mem_singleton.mp (Finset.mem_filter.mp hp).1
              subst hpB; exact Real.log_nonneg (by exact_mod_cast hB1)
          have hP1_le : (∑ p ∈ ({B} : Finset ℕ).filter pP, Real.log (p : ℝ)) ≤ Real.log (x : ℝ) := by
            rw [Finset.sum_filter, Finset.sum_singleton]
            split_ifs
            · exact Real.log_le_log (by exact_mod_cast hB1) (by exact_mod_cast hBx)
            · exact hLx_nn
          have hI1_nn : 0 ≤ ∑ m ∈ ({B + 2} : Finset ℕ).filter pI, 2 * C2 * rho m :=
            Finset.sum_nonneg fun m _ => mul_nonneg h2C2_nn (rho_nonneg m)
          have hI1_le : (∑ m ∈ ({B + 2} : Finset ℕ).filter pI, 2 * C2 * rho m) ≤
              4 * C2 * Real.sqrt ((x + 2 : ℕ) : ℝ) := by
            rw [Finset.sum_filter, Finset.sum_singleton]
            split_ifs
            · have hr := rho_le_two_mul_sqrt (by omega : 1 ≤ B + 2)
              have hsq : Real.sqrt ((B + 2 : ℕ) : ℝ) ≤ Real.sqrt ((x + 2 : ℕ) : ℝ) :=
                Real.sqrt_le_sqrt (by exact_mod_cast (show B + 2 ≤ x + 2 by omega))
              nlinarith [C2_pos]
            · have := C2_pos; positivity
          rw [abs_le]; constructor <;> linarith
      rw [hP_split, hI_split]
      set P1 := ∑ p ∈ (Finset.Icc 1 u).filter pP, Real.log (p : ℝ)
      set P2 := ∑ p ∈ (Finset.Ioc u (2 * u)).filter pP, Real.log (p : ℝ)
      set P3 := ∑ p ∈ (Finset.Ioc (2 * u) B).filter pP, Real.log (p : ℝ)
      set I1 := ∑ m ∈ (Finset.Icc 1 (u + 2)).filter pI, 2 * C2 * rho m
      set I2 := ∑ m ∈ (Finset.Ioc (u + 2) (2 * u + 2)).filter pI, 2 * C2 * rho m
      set I3 := ∑ m ∈ (Finset.Ioc (2 * u + 2) (B + 2)).filter pI, 2 * C2 * rho m
      have hre : (P1 + P2 + P3) - (I1 + I2 + I3) = (P1 - I1) + (P2 - I2) + (P3 - I3) := by ring
      rw [hre]
      have htri1 := abs_add_le ((P1 - I1) + (P2 - I2)) (P3 - I3)
      have htri2 := abs_add_le (P1 - I1) (P2 - I2)
      have hA_step : (u : ℝ) * A_rate + (u : ℝ) * A_rate ≤ (B : ℝ) * A_rate := by
        rw [← add_mul]; exact mul_le_mul_of_nonneg_right h2u_real hA_nn
      have hE_step : (Nat.log 2 u : ℝ) * E_end + E_end ≤ (Nat.log 2 B : ℝ) * E_end := by
        have heq : (Nat.log 2 u : ℝ) * E_end + E_end = ((Nat.log 2 u : ℝ) + 1) * E_end := by ring
        rw [heq]; exact mul_le_mul_of_nonneg_right hlog_real hE_nn
      linarith

set_option maxHeartbeats 800000 in
private lemma pi2_weighted_log_asymp
    (j : ℕ → ℕ)
    (hj_top : ∀ M : ℕ, ∃ X₀ : ℕ, ∀ x : ℕ, X₀ ≤ x → M ≤ j x)
    (hj_o : ∀ δ : ℝ, 0 < δ → ∃ X₁ : ℕ, ∀ x : ℕ, X₁ ≤ x → (j x : ℝ) ≤ δ * Real.log (Real.log (x : ℝ)))
    {ε₁ : ℝ} (hε₁_pos : 0 < ε₁) (hε₁_le1 : ε₁ ≤ 1 / 2) :
    ∃ X_base : ℕ, ∀ x : ℕ, X_base ≤ x →
      ∃ x_lo : ℕ,
        16 ≤ x ∧ 100 ≤ Real.log (x : ℝ) ∧ 4 ≤ Real.log (Real.log (x : ℝ)) ∧
        100 ≤ x_lo ∧ x_lo ≤ x ∧
        (1 / 2 : ℝ) * Real.log (x : ℝ) ≤ Real.log (x_lo : ℝ) ∧
        Real.log (x : ℝ) - Real.log (x_lo : ℝ) ≤ 7 * Real.log (Real.log (x : ℝ)) ∧
        0 < H2 (j x) x ∧
        (x_lo : ℝ) * Real.log (x : ℝ) ≤ (ε₁ / 10) * (H2 (j x) x * Real.log (x : ℝ)) ∧
        |(∑ p ∈ (Finset.Icc 1 x).filter
            (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (p + 2) = j x), Real.log (p : ℝ)) -
          H2 (j x) x * Real.log (x : ℝ)| ≤ (ε₁ / 2) * (H2 (j x) x * Real.log (x : ℝ)) := by
  obtain ⟨k, hk, u0_typ, _, hTyp⟩ := typical_dyadic_prime_vs_int
  let η : ℝ := ε₁ * C2 / (10 * (1 + 2 * C2))
  have hη_pos : 0 < η := by dsimp only [η]; have := C2_pos; positivity
  obtain ⟨J0, U0, _, _, hAtyp⟩ := atypical_primes_and_ints_dyadic_bound k η hη_pos
  obtain ⟨X_sd, _, hSD⟩ := integer_main_term_asymp j hj_top hj_o (ε := ε₁ / 10) (by linarith)
  obtain ⟨X_jlo, hX_jlo⟩ := hj_top (max J0 2)
  obtain ⟨X_jhi, hX_jhi⟩ := hj_o (1 / 48 : ℝ) (by norm_num)
  have hlim_log6 : Filter.Tendsto (fun t : ℝ => (Real.log t) ^ 6 / t ^ (1 / 2 : ℝ)) Filter.atTop (nhds 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop (6 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    refine h.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with t _
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  obtain ⟨X_l6, hX_l6⟩ := Filter.eventually_atTop.mp (hlim_log6.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  have hlim_sq : Filter.Tendsto
      (fun t : ℝ => (Real.log t) ^ 3 * Real.sqrt (t + 2) / t) Filter.atTop (nhds 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop (3 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using h.const_mul 2)
    filter_upwards [Filter.eventually_gt_atTop (4 : ℝ)] with t ht
    have htpos : 0 < t := by linarith
    have hLpos : 0 < Real.log t := Real.log_pos (by linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hsq_le : Real.sqrt (t + 2) ≤ 2 * t ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      calc (t + 2) ^ (1 / 2 : ℝ) ≤ (4 * t) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
        _ = (4 : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) := Real.mul_rpow (by norm_num) htpos.le
        _ = 2 * t ^ (1 / 2 : ℝ) := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
              ← Real.rpow_mul (by norm_num)]; norm_num
    have hsq_t : t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) = t := by rw [← Real.rpow_add htpos]; norm_num
    have hnum : (Real.log t) ^ 3 * Real.sqrt (t + 2) ≤ 2 * (Real.log t) ^ (3 : ℝ) * t ^ (1 / 2 : ℝ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have := mul_le_mul_of_nonneg_left hsq_le (pow_nonneg hLpos.le 3)
      linarith
    calc (Real.log t) ^ 3 * Real.sqrt (t + 2) / t
        ≤ (2 * (Real.log t) ^ (3 : ℝ) * t ^ (1 / 2 : ℝ)) / t := div_le_div_of_nonneg_right hnum htpos.le
      _ = 2 * ((Real.log t) ^ (3 : ℝ) / t ^ (1 / 2 : ℝ)) := by
          have hne : t ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos htpos (1 / 2 : ℝ)).ne'
          rw [div_eq_iff htpos.ne']
          calc 2 * (Real.log t) ^ (3 : ℝ) * t ^ (1 / 2 : ℝ)
              = 2 * ((Real.log t) ^ (3 : ℝ) / t ^ (1 / 2 : ℝ)) * (t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) := by
                  field_simp [hne]
            _ = 2 * ((Real.log t) ^ (3 : ℝ) / t ^ (1 / 2 : ℝ)) * t := by rw [hsq_t]
  let C_end : ℝ := (20 * (1 + 4 * C2)) / (ε₁ * C2)
  have hCend_pos : 0 < C_end := by dsimp only [C_end]; have := C2_pos; positivity
  obtain ⟨X_sq, hX_sq⟩ := Filter.eventually_atTop.mp
    (hlim_sq.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (C_end + 1))))
  let L_big : ℝ := max (max 100 (Real.exp 4)) (max ((15360 / (ε₁ * C2)) ^ (1 / 7 : ℝ))
    ((40 * (10 + 200 * C2) / (ε₁ * C2)) ^ (1 / 4 : ℝ)))
  let U_req : ℕ := max (max u0_typ U0) 100
  let X_base : ℕ := max (max (max X_sd X_jlo) (max X_jhi (4 * U_req ^ 2 + 100)))
    (max (Nat.ceil (max X_l6 X_sq) + 1) (Nat.ceil (Real.exp L_big) + 1))
  refine ⟨X_base, fun x hx => ?_⟩
  have h1 : max (max X_sd X_jlo) (max X_jhi (4 * U_req ^ 2 + 100)) ≤ x := (le_max_left _ _).trans hx
  have h2 : max (Nat.ceil (max X_l6 X_sq) + 1) (Nat.ceil (Real.exp L_big) + 1) ≤ x := (le_max_right _ _).trans hx
  have hx_sd : X_sd ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans h1)
  have hx_jlo : X_jlo ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans h1)
  have hx_jhi : X_jhi ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans h1)
  have hx_U2 : 4 * U_req ^ 2 + 100 ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans h1)
  have hx_thr : Nat.ceil (max X_l6 X_sq) + 1 ≤ x := (le_max_left _ _).trans h2
  have hx_exp : Nat.ceil (Real.exp L_big) + 1 ≤ x := (le_max_right _ _).trans h2
  have hx16 : 16 ≤ x := by omega
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hL_ge : L_big ≤ Real.log (x : ℝ) := by
    have hle : Real.exp L_big ≤ (x : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le hx_exp)
    have hl := Real.log_le_log (Real.exp_pos _) hle
    rwa [Real.log_exp] at hl
  have hL100 : 100 ≤ Real.log (x : ℝ) := ((le_max_left _ _).trans (le_max_left _ _)).trans hL_ge
  have hLpos : 0 < Real.log (x : ℝ) := by linarith
  have hL2_ge4 : 4 ≤ Real.log (Real.log (x : ℝ)) := by
    have hle : Real.exp 4 ≤ Real.log (x : ℝ) := ((le_max_right _ _).trans (le_max_left _ _)).trans hL_ge
    have hl := Real.log_le_log (Real.exp_pos 4) hle
    rwa [Real.log_exp] at hl
  have hL2_pos : 0 < Real.log (Real.log (x : ℝ)) := by linarith
  have hj_ge : max J0 2 ≤ j x := hX_jlo x hx_jlo
  have hj_J0 : J0 ≤ j x := (le_max_left J0 2).trans hj_ge
  have hj_le48 : (j x : ℝ) ≤ (1 / 48 : ℝ) * Real.log (Real.log (x : ℝ)) := hX_jhi x hx_jhi
  have hx_l6 : X_l6 ≤ (x : ℝ) :=
    (le_max_left _ _).trans ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le hx_thr))
  have hx_sq : X_sq ≤ (x : ℝ) :=
    (le_max_right _ _).trans ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le hx_thr))
  have hl6_bd : (Real.log (x : ℝ)) ^ 6 ≤ (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 2 : ℝ) :=
    (div_le_iff₀ (Real.rpow_pos_of_pos hxpos _)).mp (hX_l6 (x : ℝ) hx_l6).le
  let x_lo : ℕ := Nat.floor ((x : ℝ) / (Real.log (x : ℝ)) ^ 6)
  have hx_lo_le_real : (x_lo : ℝ) ≤ (x : ℝ) / (Real.log (x : ℝ)) ^ 6 := Nat.floor_le (by positivity)
  have hx_lo_ge_sq : (x : ℝ) ^ (1 / 2 : ℝ) ≤ (x_lo : ℝ) := by
    have hsq_t : (x : ℝ) = (x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hxpos]; norm_num
    have hdiv_ge : 2 * (x : ℝ) ^ (1 / 2 : ℝ) ≤ (x : ℝ) / (Real.log (x : ℝ)) ^ 6 := by
      rw [le_div_iff₀ (by positivity)]
      conv_rhs => rw [hsq_t]
      nlinarith [Real.rpow_nonneg hxpos.le (1 / 2 : ℝ)]
    have hfl := Nat.lt_floor_add_one ((x : ℝ) / (Real.log (x : ℝ)) ^ 6)
    have h1 : (1 : ℝ) ≤ (x : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ x by omega)) (by norm_num)
    dsimp only [x_lo]; linarith
  have hx_lo_ge_U : U_req ≤ x_lo := by
    have h1 : (U_req : ℝ) ^ (2 : ℕ) ≤ (x : ℝ) := by exact_mod_cast (show U_req ^ 2 ≤ x by nlinarith)
    have h2 : (U_req : ℝ) ≤ (x : ℝ) ^ (1 / 2 : ℝ) := by
      have hr := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg U_req)] at hr
      norm_num at hr; exact hr
    exact_mod_cast h2.trans hx_lo_ge_sq
  have hx_lo_u0 : u0_typ ≤ x_lo := ((le_max_left _ _).trans (le_max_left _ _)).trans hx_lo_ge_U
  have hx_lo_U0 : U0 ≤ x_lo := ((le_max_right _ _).trans (le_max_left _ _)).trans hx_lo_ge_U
  have hx_lo_100 : 100 ≤ x_lo := (le_max_right _ _).trans hx_lo_ge_U
  have hx_lo_le_x : x_lo ≤ x := by
    have h1 : (x : ℝ) / (Real.log (x : ℝ)) ^ 6 ≤ (x : ℝ) :=
      div_le_self hxpos.le (one_le_pow₀ (by linarith))
    exact_mod_cast hx_lo_le_real.trans h1
  have hlog_xlo_ge : (1 / 2 : ℝ) * Real.log (x : ℝ) ≤ Real.log (x_lo : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hxpos _) hx_lo_ge_sq
    rwa [Real.log_rpow hxpos] at h
  have hlog_xlo_pos : 0 < Real.log (x_lo : ℝ) := by linarith
  have hL2_xlo_ge : (1 / 2 : ℝ) * Real.log (Real.log (x : ℝ)) ≤ Real.log (Real.log (x_lo : ℝ)) := by
    have h1 := Real.log_le_log (by positivity) hlog_xlo_ge
    rw [Real.log_mul (by norm_num) hLpos.ne', one_div, Real.log_inv] at h1
    have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    linarith
  have hlog_diff_le : Real.log (x : ℝ) - Real.log (x_lo : ℝ) ≤ 7 * Real.log (Real.log (x : ℝ)) := by
    have hhalf_xlo : (x : ℝ) / (2 * (Real.log (x : ℝ)) ^ 6) ≤ (x_lo : ℝ) := by
      have h1 : (1 : ℝ) ≤ (x : ℝ) / (2 * (Real.log (x : ℝ)) ^ 6) := by
        rw [one_le_div (by positivity)]
        have hx1 : (x : ℝ) ^ (1 / 2 : ℝ) ≤ (x : ℝ) := by
          have := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ x by omega) : (1 : ℝ) ≤ (x : ℝ))
            (by norm_num : (1 / 2 : ℝ) ≤ 1)
          rwa [Real.rpow_one] at this
        linarith
      have hfl := Nat.lt_floor_add_one ((x : ℝ) / (Real.log (x : ℝ)) ^ 6)
      have heq : (x : ℝ) / (Real.log (x : ℝ)) ^ 6 = 2 * ((x : ℝ) / (2 * (Real.log (x : ℝ)) ^ 6)) := by ring
      dsimp only [x_lo]; linarith
    have hl := Real.log_le_log (by positivity) hhalf_xlo
    rw [Real.log_div hxpos.ne' (by positivity), Real.log_mul (by norm_num) (pow_ne_zero 6 hLpos.ne'),
      Real.log_pow] at hl
    have hl2 : Real.log 2 ≤ Real.log (Real.log (x : ℝ)) := by linarith [Real.log_two_lt_d9]
    push_cast at hl; linarith
  have hH_base : 2 * C2 * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ H2 (j x) x :=
    H2_ge_base hx16 (by
      have hsub : ((j x - 1 : ℕ) : ℝ) ≤ (j x : ℝ) := by exact_mod_cast Nat.sub_le (j x) 1
      linarith)
  have hH_pos : 0 < H2 (j x) x := lt_of_lt_of_le (by have := C2_pos; positivity) hH_base
  have hHlog_ge : 2 * C2 * (x : ℝ) / Real.log (x : ℝ) ≤ H2 (j x) x * Real.log (x : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hH_base hLpos.le
    have heq : 2 * C2 * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 * Real.log (x : ℝ) =
        2 * C2 * (x : ℝ) / Real.log (x : ℝ) := by field_simp [hLpos.ne']
    linarith only [h, heq]
  let Tx : ℝ := (Real.log (Real.log (x : ℝ))) ^ (j x - 1) / (Nat.factorial (j x - 1) : ℝ)
  have hTx_eq : H2 (j x) x * Real.log (x : ℝ) = 2 * C2 * ((x : ℝ) / Real.log (x : ℝ)) * Tx := by
    unfold H2; dsimp only [Tx]; field_simp [hLpos.ne']
  let A_rate : ℝ := 1536 / (Real.log (x : ℝ)) ^ (8 : ℝ) +
    (1 + 2 * C2) * η * (2 / Real.log (x : ℝ)) * Tx
  let E_end : ℝ := Real.log (x : ℝ) + 4 * C2 * Real.sqrt ((x + 2 : ℕ) : ℝ)
  have hA_nn : 0 ≤ A_rate := by dsimp only [A_rate, Tx]; have := C2_pos.le; positivity
  have hE_nn : 0 ≤ E_end := by dsimp only [E_end]; have := C2_pos.le; positivity
  have hblock : ∀ u : ℕ, x_lo ≤ u → u ≤ x →
      |(∑ p ∈ (Finset.Ioc u (2 * u)).filter
          (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (p + 2) = j x), Real.log (p : ℝ)) -
        (∑ m ∈ (Finset.Ioc (u + 2) (2 * u + 2)).filter
          (fun m => Odd m ∧ ArithmeticFunction.cardFactors m = j x), 2 * C2 * rho m)| ≤
        (u : ℝ) * A_rate := by
    intro u hu_lo hu_hi
    have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
    have hLu_ge : (1 / 2 : ℝ) * Real.log (x : ℝ) ≤ Real.log (u : ℝ) :=
      hlog_xlo_ge.trans (Real.log_le_log (by exact_mod_cast (show 0 < x_lo by omega)) (by exact_mod_cast hu_lo))
    have hLu_pos : 0 < Real.log (u : ℝ) := by linarith only [hLu_ge, hLpos]
    have hLu_le : Real.log (u : ℝ) ≤ Real.log (x : ℝ) :=
      Real.log_le_log hu_pos (by exact_mod_cast hu_hi)
    have hL2u_ge : (1 / 2 : ℝ) * Real.log (Real.log (x : ℝ)) ≤ Real.log (Real.log (u : ℝ)) :=
      hL2_xlo_ge.trans (Real.log_le_log hlog_xlo_pos (Real.log_le_log (by exact_mod_cast (show 0 < x_lo by omega)) (by exact_mod_cast hu_lo)))
    have hL2u_nn : 0 ≤ Real.log (Real.log (u : ℝ)) := by linarith only [hL2u_ge, hL2_pos]
    have hL2u_le : Real.log (Real.log (u : ℝ)) ≤ Real.log (Real.log (x : ℝ)) :=
      Real.log_le_log hLu_pos hLu_le
    have hj_le_Lu : (j x : ℝ) ≤ Real.log (u : ℝ) := by
      have h1 : Real.log (Real.log (x : ℝ)) ≤ Real.log (x : ℝ) :=
        (Real.log_le_sub_one_of_pos hLpos).trans (by linarith only [hLpos])
      linarith only [hj_le48, h1, hLu_ge, hLpos]
    have hj_le24 : ((j x - 1 : ℕ) : ℝ) ≤ (1 / 24 : ℝ) * Real.log (Real.log (u : ℝ)) := by
      have hsub : ((j x - 1 : ℕ) : ℝ) ≤ (j x : ℝ) := by exact_mod_cast Nat.sub_le (j x) 1
      linarith only [hsub, hj_le48, hL2u_ge]
    have htyp := hTyp u (j x) (hx_lo_u0.trans hu_lo) hj_le_Lu
    have hatyp := hAtyp u (j x) (hx_lo_U0.trans hu_lo) hj_J0 hj_le24
    have hTu_le : (Real.log (Real.log (u : ℝ))) ^ (j x - 1) / (Nat.factorial (j x - 1) : ℝ) ≤ Tx := by
      dsimp only [Tx]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hL2u_nn hL2u_le (j x - 1)) (by positivity)
    set Pt := ∑ p ∈ (Finset.Ioc u (2 * u)).filter
      (fun p => Nat.Prime p ∧ GoldbachTypeI.qhl u 2 k (p + 2) ∧ ArithmeticFunction.cardFactors (p + 2) = j x), Real.log (p : ℝ)
    set Pa := ∑ p ∈ (Finset.Ioc u (2 * u)).filter
      (fun p => Nat.Prime p ∧ ¬ GoldbachTypeI.qhl u 2 k (p + 2) ∧ ArithmeticFunction.cardFactors (p + 2) = j x), Real.log (p : ℝ)
    set It := ∑ m ∈ (Finset.Ioc (u + 2) (2 * u + 2)).filter
      (fun m => Odd m ∧ GoldbachTypeI.qhl u 2 k m ∧ ArithmeticFunction.cardFactors m = j x), 2 * C2 * rho m
    set Ia := ∑ m ∈ (Finset.Ioc (u + 2) (2 * u + 2)).filter
      (fun m => Odd m ∧ ¬ GoldbachTypeI.qhl u 2 k m ∧ ArithmeticFunction.cardFactors m = j x), 2 * C2 * rho m
    have hP_split :
        (∑ p ∈ (Finset.Ioc u (2 * u)).filter
          (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (p + 2) = j x), Real.log (p : ℝ)) = Pt + Pa := by
      dsimp only [Pt, Pa]
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hq : GoldbachTypeI.qhl u 2 k (p + 2) <;> simp [hq]
    have hI_split :
        (∑ m ∈ (Finset.Ioc (u + 2) (2 * u + 2)).filter
          (fun m => Odd m ∧ ArithmeticFunction.cardFactors m = j x), 2 * C2 * rho m) = It + Ia := by
      dsimp only [It, Ia]
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hq : GoldbachTypeI.qhl u 2 k m <;> simp [hq]
    have hPatyp_nn : 0 ≤ Pa :=
      Finset.sum_nonneg fun p hp => Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.1.one_le)
    have hinv_u : 1 / Real.log (u : ℝ) ≤ 2 / Real.log (x : ℝ) := by
      rw [div_le_div_iff₀ hLu_pos hLpos]; linarith only [hLu_ge]
    have hTu_nn : 0 ≤ (Real.log (Real.log (u : ℝ))) ^ (j x - 1) / (Nat.factorial (j x - 1) : ℝ) := by positivity
    have hPatyp_le : Pa ≤ η * (u : ℝ) * (2 / Real.log (x : ℝ)) * Tx := by
      have h1 : Pa ≤ ∑ n ∈ Finset.Ioc u (2 * u),
            if ArithmeticFunction.cardFactors (n + 2) = j x ∧ ¬ GoldbachTypeI.qhl u 2 k (n + 2) then
              ArithmeticFunction.vonMangoldt n else 0 := by
        dsimp only [Pa]; rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun n _ => ?_
        by_cases h : Nat.Prime n ∧ ¬ GoldbachTypeI.qhl u 2 k (n + 2) ∧ ArithmeticFunction.cardFactors (n + 2) = j x
        · rw [ite_eq_left h, ite_eq_left ⟨h.2.2, h.2.1⟩, ArithmeticFunction.vonMangoldt_apply_prime h.1]
        · rw [ite_eq_right h]; split_ifs; exact ArithmeticFunction.vonMangoldt_nonneg; exact le_rfl
      calc Pa ≤ η * (u : ℝ) / Real.log (u : ℝ) *
            ((Real.log (Real.log (u : ℝ))) ^ (j x - 1) / (Nat.factorial (j x - 1) : ℝ)) := h1.trans hatyp.2.1
        _ = η * (u : ℝ) * (1 / Real.log (u : ℝ)) *
            ((Real.log (Real.log (u : ℝ))) ^ (j x - 1) / (Nat.factorial (j x - 1) : ℝ)) := by ring
        _ ≤ η * (u : ℝ) * (2 / Real.log (x : ℝ)) * Tx :=
            mul_le_mul (mul_le_mul_of_nonneg_left hinv_u (by positivity)) hTu_le hTu_nn (by positivity)
    have hIatyp_nn : 0 ≤ Ia :=
      Finset.sum_nonneg fun m _ => mul_nonneg (by linarith only [C2_pos]) (rho_nonneg m)
    have hIatyp_le : Ia ≤ 2 * C2 * η * (u : ℝ) * (2 / Real.log (x : ℝ)) * Tx := by
      have h1 : Ia = 2 * C2 * ∑ m ∈ Finset.Ioc (u + 2) (2 * u + 2),
            if ArithmeticFunction.cardFactors m = j x ∧ ¬ GoldbachTypeI.qhl u 2 k m then rfun2 m else 0 := by
        dsimp only [Ia]; rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        unfold rfun2
        by_cases ho : Odd m <;> by_cases hq : GoldbachTypeI.qhl u 2 k m <;>
          by_cases hj : ArithmeticFunction.cardFactors m = j x <;> simp [ho, hq, hj]
      rw [h1]
      calc 2 * C2 * _ ≤ 2 * C2 * (η * (u : ℝ) / Real.log (u : ℝ) *
            ((Real.log (Real.log (u : ℝ))) ^ (j x - 1) / (Nat.factorial (j x - 1) : ℝ))) :=
            mul_le_mul_of_nonneg_left hatyp.2.2 (by linarith only [C2_pos])
        _ = 2 * C2 * (η * (u : ℝ) * (1 / Real.log (u : ℝ)) *
            ((Real.log (Real.log (u : ℝ))) ^ (j x - 1) / (Nat.factorial (j x - 1) : ℝ))) := by ring
        _ ≤ 2 * C2 * (η * (u : ℝ) * (2 / Real.log (x : ℝ)) * Tx) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (mul_le_mul_of_nonneg_left hinv_u (by positivity)) hTu_le hTu_nn (by positivity))
              (by linarith only [C2_pos])
        _ = 2 * C2 * η * (u : ℝ) * (2 / Real.log (x : ℝ)) * Tx := by ring
    have htyp_x : 6 * (u : ℝ) / (Real.log (u : ℝ)) ^ (8 : ℝ) ≤
        (u : ℝ) * (1536 / (Real.log (x : ℝ)) ^ (8 : ℝ)) := by
      have hpow : ((1 / 2 : ℝ) * Real.log (x : ℝ)) ^ (8 : ℝ) ≤ (Real.log (u : ℝ)) ^ (8 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hLu_ge (by norm_num)
      have h256 : ((1 / 2 : ℝ) * Real.log (x : ℝ)) ^ (8 : ℝ) = (Real.log (x : ℝ)) ^ (8 : ℝ) / 256 := by
        rw [Real.mul_rpow (by norm_num) hLpos.le, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num; ring
      rw [h256] at hpow
      have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ 6 * (u : ℝ)) (by positivity) hpow
      have heq : 6 * (u : ℝ) / ((Real.log (x : ℝ)) ^ (8 : ℝ) / 256) =
          (u : ℝ) * (1536 / (Real.log (x : ℝ)) ^ (8 : ℝ)) := by ring
      exact hdiv.trans_eq heq
    rw [hP_split, hI_split]
    have hre : (Pt + Pa) - (It + Ia) = (Pt - It) + (Pa - Ia) := by ring
    rw [hre]
    have htri := abs_add_le (Pt - It) (Pa - Ia)
    have hPaIa : |Pa - Ia| ≤ Pa + Ia := by rw [abs_le]; constructor <;> linarith only [hPatyp_nn, hIatyp_nn]
    have hArate_eq : (u : ℝ) * A_rate =
        (u : ℝ) * (1536 / (Real.log (x : ℝ)) ^ (8 : ℝ)) +
        η * (u : ℝ) * (2 / Real.log (x : ℝ)) * Tx +
        2 * C2 * η * (u : ℝ) * (2 / Real.log (x : ℝ)) * Tx := by
      dsimp only [A_rate]; ring
    linarith only [htri, htyp, htyp_x, hPaIa, hPatyp_le, hIatyp_le, hArate_eq]
  have hfull := dyadic_full_block_diff (by omega : 16 ≤ x_lo) hA_nn hE_nn le_rfl hblock x (by omega) le_rfl
  have hE_base_bd :
      (2 * (x_lo : ℝ) * Real.log (x : ℝ) + 32 * C2 * ((2 * x_lo + 2 : ℕ) : ℝ)) ≤
        (ε₁ / 10) * (H2 (j x) x * Real.log (x : ℝ)) := by
    have h1 : 2 * (x_lo : ℝ) * Real.log (x : ℝ) + 32 * C2 * ((2 * x_lo + 2 : ℕ) : ℝ) ≤
        (2 + 128 * C2) * ((x : ℝ) / (Real.log (x : ℝ)) ^ 5) := by
      have hxlo2 : ((2 * x_lo + 2 : ℕ) : ℝ) ≤ 4 * (x_lo : ℝ) := by
        exact_mod_cast (show 2 * x_lo + 2 ≤ 4 * x_lo by omega)
      have hxlo5 : (x_lo : ℝ) * Real.log (x : ℝ) ≤ (x : ℝ) / (Real.log (x : ℝ)) ^ 5 := by
        have h := mul_le_mul_of_nonneg_right hx_lo_le_real hLpos.le
        have heq : (x : ℝ) / (Real.log (x : ℝ)) ^ 6 * Real.log (x : ℝ) = (x : ℝ) / (Real.log (x : ℝ)) ^ 5 := by
          field_simp [hLpos.ne']
        exact h.trans_eq heq
      have hxlo_le5 : (x_lo : ℝ) ≤ (x : ℝ) / (Real.log (x : ℝ)) ^ 5 :=
        hx_lo_le_real.trans (div_le_div_of_nonneg_left hxpos.le (pow_pos hLpos 5)
          (pow_le_pow_right₀ (by linarith only [hL100]) (by norm_num : 5 ≤ 6)))
      nlinarith only [hxlo2, hxlo5, hxlo_le5, C2_pos]
    have hL4_ge : 40 * (10 + 200 * C2) / (ε₁ * C2) ≤ (Real.log (x : ℝ)) ^ 4 := by
      have hlb : (40 * (10 + 200 * C2) / (ε₁ * C2)) ^ (1 / 4 : ℝ) ≤ Real.log (x : ℝ) :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans hL_ge
      have hpos : 0 < 40 * (10 + 200 * C2) / (ε₁ * C2) := by have := C2_pos; positivity
      have hr := Real.rpow_le_rpow (Real.rpow_nonneg hpos.le _) hlb (by norm_num : (0 : ℝ) ≤ 4)
      rw [← Real.rpow_mul hpos.le, show (1 / 4 : ℝ) * 4 = 1 by norm_num, Real.rpow_one,
        show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hr
      exact hr
    have h2 : (2 + 128 * C2) * ((x : ℝ) / (Real.log (x : ℝ)) ^ 5) ≤
        (ε₁ / 10) * (2 * C2 * (x : ℝ) / Real.log (x : ℝ)) := by
      have heq : (x : ℝ) / (Real.log (x : ℝ)) ^ 5 = ((x : ℝ) / Real.log (x : ℝ)) / (Real.log (x : ℝ)) ^ 4 := by
        field_simp [hLpos.ne']
      rw [heq]
      have hcoef : (2 + 128 * C2) / (Real.log (x : ℝ)) ^ 4 ≤ (ε₁ / 10) * (2 * C2) := by
        rw [div_le_iff₀ (pow_pos hLpos 4)]
        have h3 := (div_le_iff₀ (by have := C2_pos; positivity : 0 < ε₁ * C2)).mp hL4_ge
        nlinarith only [h3, C2_pos, hε₁_pos]
      have hmul := mul_le_mul_of_nonneg_right hcoef (by positivity : 0 ≤ (x : ℝ) / Real.log (x : ℝ))
      have heq1 : (2 + 128 * C2) / (Real.log (x : ℝ)) ^ 4 * ((x : ℝ) / Real.log (x : ℝ)) =
          (2 + 128 * C2) * ((x : ℝ) / Real.log (x : ℝ) / (Real.log (x : ℝ)) ^ 4) := by ring
      have heq2 : (ε₁ / 10) * (2 * C2) * ((x : ℝ) / Real.log (x : ℝ)) =
          (ε₁ / 10) * (2 * C2 * (x : ℝ) / Real.log (x : ℝ)) := by ring
      linarith only [hmul, heq1, heq2]
    have h3 := mul_le_mul_of_nonneg_left hHlog_ge (by linarith only [hε₁_pos] : 0 ≤ ε₁ / 10)
    linarith only [h1, h2, h3]
  have hArate_bd : (x : ℝ) * A_rate ≤ (2 * ε₁ / 10) * (H2 (j x) x * Real.log (x : ℝ)) := by
    have h1 : (x : ℝ) * (1536 / (Real.log (x : ℝ)) ^ (8 : ℝ)) ≤
        (ε₁ / 10) * (H2 (j x) x * Real.log (x : ℝ)) := by
      have hL7_ge : 15360 / (ε₁ * C2) ≤ (Real.log (x : ℝ)) ^ 7 := by
        have hlb : (15360 / (ε₁ * C2)) ^ (1 / 7 : ℝ) ≤ Real.log (x : ℝ) :=
          ((le_max_left _ _).trans (le_max_right _ _)).trans hL_ge
        have hpos : 0 < 15360 / (ε₁ * C2) := by have := C2_pos; positivity
        have hr := Real.rpow_le_rpow (Real.rpow_nonneg hpos.le _) hlb (by norm_num : (0 : ℝ) ≤ 7)
        rw [← Real.rpow_mul hpos.le, show (1 / 7 : ℝ) * 7 = 1 by norm_num, Real.rpow_one,
          show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hr
        exact hr
      have h8 : (Real.log (x : ℝ)) ^ (8 : ℝ) = Real.log (x : ℝ) * (Real.log (x : ℝ)) ^ 7 := by
        rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      rw [h8]
      have hcoef : 1536 / (Real.log (x : ℝ)) ^ 7 ≤ (ε₁ / 10) * (2 * C2) := by
        rw [div_le_iff₀ (pow_pos hLpos 7)]
        have h3 := (div_le_iff₀ (by have := C2_pos; positivity : 0 < ε₁ * C2)).mp hL7_ge
        nlinarith only [h3, C2_pos, hε₁_pos]
      have hstep : (x : ℝ) * (1536 / (Real.log (x : ℝ) * (Real.log (x : ℝ)) ^ 7)) ≤
          (ε₁ / 10) * (2 * C2 * (x : ℝ) / Real.log (x : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_right hcoef (by positivity : 0 ≤ (x : ℝ) / Real.log (x : ℝ))
        have heq1 : 1536 / (Real.log (x : ℝ)) ^ 7 * ((x : ℝ) / Real.log (x : ℝ)) =
            (x : ℝ) * (1536 / (Real.log (x : ℝ) * (Real.log (x : ℝ)) ^ 7)) := by ring
        have heq2 : (ε₁ / 10) * (2 * C2) * ((x : ℝ) / Real.log (x : ℝ)) =
            (ε₁ / 10) * (2 * C2 * (x : ℝ) / Real.log (x : ℝ)) := by ring
        linarith only [hmul, heq1, heq2]
      have h3 := mul_le_mul_of_nonneg_left hHlog_ge (by linarith only [hε₁_pos] : 0 ≤ ε₁ / 10)
      linarith only [hstep, h3]
    have h2 : (x : ℝ) * ((1 + 2 * C2) * η * (2 / Real.log (x : ℝ)) * Tx) =
        (ε₁ / 10) * (H2 (j x) x * Real.log (x : ℝ)) := by
      rw [hTx_eq]; dsimp only [η]
      have hne1 : 1 + 2 * C2 ≠ 0 := by linarith only [C2_pos]
      have hne2 : C2 ≠ 0 := C2_pos.ne'
      field_simp [hne1, hne2, hLpos.ne']
    have hdist : (x : ℝ) * A_rate = (x : ℝ) * (1536 / (Real.log (x : ℝ)) ^ (8 : ℝ)) +
        (x : ℝ) * ((1 + 2 * C2) * η * (2 / Real.log (x : ℝ)) * Tx) := by dsimp only [A_rate]; ring
    linarith only [h1, h2, hdist]
  have hEend_bd : (Nat.log 2 x : ℝ) * E_end + 8 * C2 * Real.sqrt ((x + 2 : ℕ) : ℝ) ≤
      (ε₁ / 10) * (H2 (j x) x * Real.log (x : ℝ)) := by
    have hlog2x : (Nat.log 2 x : ℝ) ≤ 2 * Real.log (x : ℝ) := by
      have h1 : (2 : ℝ) ^ (Nat.log 2 x) ≤ (x : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_pow] at h2
      have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith only [h2, hl2, Nat.cast_nonneg (α := ℝ) (Nat.log 2 x)]
    have hsq_eq : ((x + 2 : ℕ) : ℝ) = (x : ℝ) + 2 := by push_cast; ring
    have hLx_le_sq : Real.log (x : ℝ) ≤ Real.sqrt ((x : ℝ) + 2) := by
      have h1 : (Real.log (x : ℝ)) ^ 2 ≤ (Real.log (x : ℝ)) ^ 6 :=
        pow_le_pow_right₀ (by linarith only [hL100]) (by norm_num)
      have h2 : (x : ℝ) ^ (1 / 2 : ℝ) ≤ (x : ℝ) + 2 := by
        have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
        have := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
        rw [Real.rpow_one] at this; linarith only [this]
      rw [Real.le_sqrt hLpos.le (by linarith only [hxpos])]
      linarith only [h1, hl6_bd, h2]
    have hcomb : (Nat.log 2 x : ℝ) * E_end + 8 * C2 * Real.sqrt ((x + 2 : ℕ) : ℝ) ≤
        4 * (1 + 4 * C2) * (Real.log (x : ℝ)) ^ 2 * Real.sqrt ((x : ℝ) + 2) := by
      dsimp only [E_end]; rw [hsq_eq]
      have h2 : (Nat.log 2 x : ℝ) * (Real.log (x : ℝ) + 4 * C2 * Real.sqrt ((x : ℝ) + 2)) ≤
          2 * Real.log (x : ℝ) * ((1 + 4 * C2) * Real.sqrt ((x : ℝ) + 2)) :=
        mul_le_mul hlog2x (by linarith only [hLx_le_sq]) (by have := C2_pos; positivity) (by positivity)
      have h3 : Real.log (x : ℝ) ≤ (Real.log (x : ℝ)) ^ 2 := by nlinarith only [hL100]
      have h4 : (1 : ℝ) ≤ (Real.log (x : ℝ)) ^ 2 := by nlinarith only [hL100]
      have hnn1 : 0 ≤ (1 + 4 * C2) * Real.sqrt ((x : ℝ) + 2) := by have := C2_pos; positivity
      have h2a : 2 * Real.log (x : ℝ) * ((1 + 4 * C2) * Real.sqrt ((x : ℝ) + 2)) ≤
          2 * (1 + 4 * C2) * (Real.log (x : ℝ)) ^ 2 * Real.sqrt ((x : ℝ) + 2) := by
        have := mul_le_mul_of_nonneg_right h3 hnn1
        linarith only [this]
      have h2b : 8 * C2 * Real.sqrt ((x : ℝ) + 2) ≤
          2 * (1 + 4 * C2) * (Real.log (x : ℝ)) ^ 2 * Real.sqrt ((x : ℝ) + 2) := by
        have hsq_nn : 0 ≤ Real.sqrt ((x : ℝ) + 2) := Real.sqrt_nonneg _
        have h2c : 8 * C2 * Real.sqrt ((x : ℝ) + 2) ≤ 2 * (1 + 4 * C2) * Real.sqrt ((x : ℝ) + 2) := by
          nlinarith only [hsq_nn]
        have h2d := mul_le_mul_of_nonneg_right h4
          (by linarith only [hnn1] : 0 ≤ 2 * (1 + 4 * C2) * Real.sqrt ((x : ℝ) + 2))
        linarith only [h2c, h2d]
      linarith only [h2, h2a, h2b]
    have hsq_bd' : (Real.log (x : ℝ)) ^ 3 * Real.sqrt ((x : ℝ) + 2) ≤ (x : ℝ) / (C_end + 1) := by
      have h1 := (div_le_iff₀ hxpos).mp (hX_sq (x : ℝ) hx_sq).le
      have heq : 1 / (C_end + 1) * (x : ℝ) = (x : ℝ) / (C_end + 1) := by ring
      linarith only [h1, heq]
    have h4C : 4 * (1 + 4 * C2) * (Real.log (x : ℝ)) ^ 2 * Real.sqrt ((x : ℝ) + 2) ≤
        (ε₁ / 10) * (2 * C2 * (x : ℝ) / Real.log (x : ℝ)) := by
      rw [show (ε₁ / 10) * (2 * C2 * (x : ℝ) / Real.log (x : ℝ)) =
        ((ε₁ / 10) * (2 * C2 * (x : ℝ))) / Real.log (x : ℝ) by ring, le_div_iff₀ hLpos]
      have heq : 4 * (1 + 4 * C2) * (Real.log (x : ℝ)) ^ 2 * Real.sqrt ((x : ℝ) + 2) * Real.log (x : ℝ) =
          4 * (1 + 4 * C2) * ((Real.log (x : ℝ)) ^ 3 * Real.sqrt ((x : ℝ) + 2)) := by ring
      have hstep : 4 * (1 + 4 * C2) * ((Real.log (x : ℝ)) ^ 3 * Real.sqrt ((x : ℝ) + 2)) ≤
          4 * (1 + 4 * C2) * ((x : ℝ) / (C_end + 1)) :=
        mul_le_mul_of_nonneg_left hsq_bd' (by have := C2_pos; positivity)
      have hcoef : 4 * (1 + 4 * C2) / (C_end + 1) ≤ (ε₁ / 10) * (2 * C2) := by
        rw [div_le_iff₀ (by positivity)]
        have hCend_eq : (ε₁ / 10) * (2 * C2) * C_end = 4 * (1 + 4 * C2) := by
          dsimp only [C_end]
          field_simp [C2_pos.ne', hε₁_pos.ne']
          ring
        nlinarith only [hCend_eq, C2_pos, hε₁_pos]
      have hmul := mul_le_mul_of_nonneg_right hcoef hxpos.le
      have heq2 : 4 * (1 + 4 * C2) / (C_end + 1) * (x : ℝ) = 4 * (1 + 4 * C2) * ((x : ℝ) / (C_end + 1)) := by ring
      have heq3 : (ε₁ / 10) * (2 * C2) * (x : ℝ) = (ε₁ / 10) * (2 * C2 * (x : ℝ)) := by ring
      linarith only [heq, hstep, hmul, heq2, heq3]
    have h3 := mul_le_mul_of_nonneg_left hHlog_ge (by linarith only [hε₁_pos] : 0 ≤ ε₁ / 10)
    linarith only [hcomb, h4C, h3]
  have hI_tail :
      |(∑ m ∈ (Finset.Icc 1 (x + 2)).filter
          (fun m => Odd m ∧ ArithmeticFunction.cardFactors m = j x), 2 * C2 * rho m) -
        2 * C2 * (∑ m ∈ Finset.Icc 1 x, if ArithmeticFunction.cardFactors m = j x then rfun2 m else 0)| ≤
      8 * C2 * Real.sqrt ((x + 2 : ℕ) : ℝ) := by
    have hI_x : 2 * C2 * (∑ m ∈ Finset.Icc 1 x, if ArithmeticFunction.cardFactors m = j x then rfun2 m else 0) =
        ∑ m ∈ (Finset.Icc 1 x).filter (fun m => Odd m ∧ ArithmeticFunction.cardFactors m = j x), 2 * C2 * rho m := by
      rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      unfold rfun2
      by_cases ho : Odd m <;> by_cases hj : ArithmeticFunction.cardFactors m = j x <;> simp [ho, hj]
    rw [hI_x]
    have hu : Finset.Icc 1 (x + 2) = Finset.Icc 1 x ∪ {x + 1, x + 2} := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; omega
    have hdisj : Disjoint (Finset.Icc 1 x) ({x + 1, x + 2} : Finset ℕ) := by
      rw [Finset.disjoint_left]; intro m h1 h2
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at h1 h2; omega
    rw [hu, Finset.filter_union,
      Finset.sum_union (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), add_sub_cancel_left]
    have hnn : 0 ≤ ∑ m ∈ ({x + 1, x + 2} : Finset ℕ).filter
        (fun m => Odd m ∧ ArithmeticFunction.cardFactors m = j x), 2 * C2 * rho m :=
      Finset.sum_nonneg fun m _ => mul_nonneg (by linarith only [C2_pos]) (rho_nonneg m)
    rw [abs_of_nonneg hnn]
    calc _ ≤ ∑ m ∈ ({x + 1, x + 2} : Finset ℕ), 2 * C2 * rho m :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun m _ _ => mul_nonneg (by linarith only [C2_pos]) (rho_nonneg m))
      _ = 2 * C2 * rho (x + 1) + 2 * C2 * rho (x + 2) := by
          rw [Finset.sum_pair (by omega : x + 1 ≠ x + 2)]
      _ ≤ 8 * C2 * Real.sqrt ((x + 2 : ℕ) : ℝ) := by
          have hr1 := rho_le_two_mul_sqrt (by omega : 1 ≤ x + 1)
          have hr2 := rho_le_two_mul_sqrt (by omega : 1 ≤ x + 2)
          have hsq : Real.sqrt ((x + 1 : ℕ) : ℝ) ≤ Real.sqrt ((x + 2 : ℕ) : ℝ) :=
            Real.sqrt_le_sqrt (by exact_mod_cast (show x + 1 ≤ x + 2 by omega))
          nlinarith only [hr1, hr2, hsq, C2_pos]
  have hxlo_L_bd : (x_lo : ℝ) * Real.log (x : ℝ) ≤ (ε₁ / 10) * (H2 (j x) x * Real.log (x : ℝ)) := by
    have hnn1 : 0 ≤ (x_lo : ℝ) * Real.log (x : ℝ) := by positivity
    have hnn2 : 0 ≤ 32 * C2 * ((2 * x_lo + 2 : ℕ) : ℝ) := by have := C2_pos; positivity
    linarith only [hE_base_bd, hnn1, hnn2]
  have hPfull_close :
      |(∑ p ∈ (Finset.Icc 1 x).filter
          (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (p + 2) = j x), Real.log (p : ℝ)) -
        H2 (j x) x * Real.log (x : ℝ)| ≤ (ε₁ / 2) * (H2 (j x) x * Real.log (x : ℝ)) := by
    set P_full : ℝ := ∑ p ∈ (Finset.Icc 1 x).filter
      (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (p + 2) = j x), Real.log (p : ℝ)
    set I_full : ℝ := ∑ m ∈ (Finset.Icc 1 (x + 2)).filter
      (fun m => Odd m ∧ ArithmeticFunction.cardFactors m = j x), 2 * C2 * rho m
    set I_sd : ℝ := 2 * C2 * (∑ m ∈ Finset.Icc 1 x, if ArithmeticFunction.cardFactors m = j x then rfun2 m else 0)
    have hSDx := hSD x hx_sd
    have hre : P_full - H2 (j x) x * Real.log (x : ℝ) =
        (P_full - I_full) + (I_full - I_sd) + (I_sd - H2 (j x) x * Real.log (x : ℝ)) := by ring
    rw [hre]
    have ht1 := abs_add_le ((P_full - I_full) + (I_full - I_sd)) (I_sd - H2 (j x) x * Real.log (x : ℝ))
    have ht2 := abs_add_le (P_full - I_full) (I_full - I_sd)
    linarith only [ht1, ht2, hfull, hI_tail, hSDx, hE_base_bd, hArate_bd, hEend_bd]
  exact ⟨x_lo, hx16, hL100, hL2_ge4, hx_lo_100, hx_lo_le_x, hlog_xlo_ge, hlog_diff_le,
    hH_pos, hxlo_L_bd, hPfull_close⟩

private lemma pi2_sathe_asymp
    (j : ℕ → ℕ)
    (hj_top : ∀ M : ℕ, ∃ X₀ : ℕ, ∀ x : ℕ, X₀ ≤ x → M ≤ j x)
    (hj_o : ∀ δ : ℝ, 0 < δ → ∃ X₁ : ℕ, ∀ x : ℕ, X₁ ≤ x → (j x : ℝ) ≤ δ * Real.log (Real.log (x : ℝ)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ X₂ : ℕ, ∀ x : ℕ, X₂ ≤ x → |(pi2 (j x) x : ℝ) - H2 (j x) x| ≤ (ε / 2) * H2 (j x) x := by
  let ε₁ : ℝ := min ε 1 / 2
  have hε₁_pos : 0 < ε₁ := by dsimp only [ε₁]; positivity
  have hε₁_le1 : ε₁ ≤ 1 / 2 := by dsimp only [ε₁]; linarith [min_le_right ε 1]
  have hε₁_le_half : ε₁ ≤ ε / 2 := by dsimp only [ε₁]; linarith [min_le_left ε 1]
  obtain ⟨X_base, hW⟩ := pi2_weighted_log_asymp j hj_top hj_o hε₁_pos hε₁_le1
  have hlim_ll : Filter.Tendsto (fun t : ℝ => Real.log (Real.log t) / Real.log t) Filter.atTop (nhds 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop (1 : ℝ) (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
    have hc := h.comp Real.tendsto_log_atTop
    refine hc.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (Real.exp 1)] with t _
    dsimp only [Function.comp_apply]; rw [Real.rpow_one, Real.rpow_one]
  obtain ⟨X_ll, hX_ll⟩ := Filter.eventually_atTop.mp
    (hlim_ll.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε₁ / 160)))
  refine ⟨max X_base (Nat.ceil (max X_ll 0) + 1), fun x hx => ?_⟩
  obtain ⟨x_lo, hx16, hL100, hL2_ge4, hx_lo_100, hx_lo_le_x, hlog_xlo_ge, hlog_diff_le,
    hH_pos, hxlo_L_bd, hPfull_close⟩ := hW x ((le_max_left _ _).trans hx)
  have hx_ll : X_ll ≤ (x : ℝ) :=
    (le_max_left X_ll 0).trans ((Nat.le_ceil _).trans
      (by exact_mod_cast Nat.le_of_succ_le ((le_max_right _ _).trans hx)))
  have hLpos : 0 < Real.log (x : ℝ) := by linarith
  have hL2_pos : 0 < Real.log (Real.log (x : ℝ)) := by linarith
  set pP : ℕ → Prop := fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (p + 2) = j x
  set P_full : ℝ := ∑ p ∈ (Finset.Icc 1 x).filter pP, Real.log (p : ℝ)
  have hPfull_le : P_full ≤ 2 * (H2 (j x) x * Real.log (x : ℝ)) := by
    have h1 := (abs_le.mp hPfull_close).2
    have hnn : 0 ≤ H2 (j x) x * Real.log (x : ℝ) := mul_nonneg hH_pos.le hLpos.le
    nlinarith
  have hpi2_eq : (pi2 (j x) x : ℝ) = (((Finset.Icc 1 x).filter pP).card : ℝ) := by
    unfold pi2; congr 2; ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, pP]
    constructor
    · rintro ⟨hp_lt, hpr, hcf⟩; exact ⟨⟨hpr.one_le, by omega⟩, hpr, hcf⟩
    · rintro ⟨⟨_, hpx⟩, hpr, hcf⟩; exact ⟨by omega, hpr, hcf⟩
  have hP_le_pi2L : P_full ≤ (pi2 (j x) x : ℝ) * Real.log (x : ℝ) := by
    rw [hpi2_eq]
    calc P_full ≤ ∑ _p ∈ (Finset.Icc 1 x).filter pP, Real.log (x : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpI := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
          exact Real.log_le_log (by exact_mod_cast hpI.1) (by exact_mod_cast hpI.2)
      _ = (((Finset.Icc 1 x).filter pP).card : ℝ) * Real.log (x : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hlog_xlo_le : Real.log (x_lo : ℝ) ≤ Real.log (x : ℝ) :=
    Real.log_le_log (by exact_mod_cast (show 0 < x_lo by omega)) (by exact_mod_cast hx_lo_le_x)
  have hpi2L_sub_P : (pi2 (j x) x : ℝ) * Real.log (x : ℝ) - P_full ≤
      (x_lo : ℝ) * Real.log (x : ℝ) + (Real.log (x : ℝ) - Real.log (x_lo : ℝ)) * (pi2 (j x) x : ℝ) := by
    rw [hpi2_eq, ← nsmul_eq_mul, ← Finset.sum_const]
    dsimp only [P_full]
    rw [← Finset.sum_sub_distrib]
    have hu : Finset.Icc 1 x = Finset.Icc 1 x_lo ∪ Finset.Ioc x_lo x := by
      ext p; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 x_lo) (Finset.Ioc x_lo x) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    rw [hu, Finset.filter_union,
      Finset.sum_union (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    have hpart1 : (∑ p ∈ (Finset.Icc 1 x_lo).filter pP, (Real.log (x : ℝ) - Real.log (p : ℝ))) ≤
        (x_lo : ℝ) * Real.log (x : ℝ) := by
      calc _ ≤ ∑ _p ∈ (Finset.Icc 1 x_lo).filter pP, Real.log (x : ℝ) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hp1 : 0 ≤ Real.log (p : ℝ) :=
              Real.log_nonneg (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1)
            linarith
        _ = (((Finset.Icc 1 x_lo).filter pP).card : ℝ) * Real.log (x : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (x_lo : ℝ) * Real.log (x : ℝ) :=
            mul_le_mul_of_nonneg_right
              (by exact_mod_cast (Finset.card_filter_le _ _).trans (by simp : (Finset.Icc 1 x_lo).card ≤ x_lo))
              hLpos.le
    have hpart2 : (∑ p ∈ (Finset.Ioc x_lo x).filter pP, (Real.log (x : ℝ) - Real.log (p : ℝ))) ≤
        (Real.log (x : ℝ) - Real.log (x_lo : ℝ)) * (((Finset.Icc 1 x).filter pP).card : ℝ) := by
      calc _ ≤ ∑ _p ∈ (Finset.Ioc x_lo x).filter pP, (Real.log (x : ℝ) - Real.log (x_lo : ℝ)) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hpI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
            have hl := Real.log_le_log (by exact_mod_cast (show 0 < x_lo by omega))
              (by exact_mod_cast hpI.1.le : (x_lo : ℝ) ≤ (p : ℝ))
            linarith
        _ = (((Finset.Ioc x_lo x).filter pP).card : ℝ) * (Real.log (x : ℝ) - Real.log (x_lo : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (((Finset.Icc 1 x).filter pP).card : ℝ) * (Real.log (x : ℝ) - Real.log (x_lo : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by linarith)
            have hsub : (Finset.Ioc x_lo x).filter pP ⊆ (Finset.Icc 1 x).filter pP := fun p hp => by
              have hp' := Finset.mem_filter.mp hp
              have hpI := Finset.mem_Ioc.mp hp'.1
              exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hpI.2⟩, hp'.2⟩
            exact_mod_cast Finset.card_le_card hsub
        _ = (Real.log (x : ℝ) - Real.log (x_lo : ℝ)) * _ := by ring
    rw [← Finset.filter_union, ← hu]
    linarith only [hpart1, hpart2]
  have hpi2_upper : (pi2 (j x) x : ℝ) ≤ (2 / Real.log (x : ℝ)) * (P_full + (x_lo : ℝ) * Real.log (x : ℝ)) := by
    have hlow : (pi2 (j x) x : ℝ) * Real.log (x_lo : ℝ) ≤ P_full + (x_lo : ℝ) * Real.log (x : ℝ) := by
      linarith
    have h2 : (pi2 (j x) x : ℝ) * ((1 / 2 : ℝ) * Real.log (x : ℝ)) ≤ (pi2 (j x) x : ℝ) * Real.log (x_lo : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_xlo_ge (Nat.cast_nonneg _)
    have h3 : (pi2 (j x) x : ℝ) * Real.log (x : ℝ) ≤ 2 * (P_full + (x_lo : ℝ) * Real.log (x : ℝ)) := by linarith
    rw [show (2 / Real.log (x : ℝ)) * (P_full + (x_lo : ℝ) * Real.log (x : ℝ)) =
      2 * (P_full + (x_lo : ℝ) * Real.log (x : ℝ)) / Real.log (x : ℝ) by ring, le_div_iff₀ hLpos]
    exact h3
  have hlog_conv : |(pi2 (j x) x : ℝ) * Real.log (x : ℝ) - P_full| ≤
      (ε₁ / 2) * (H2 (j x) x * Real.log (x : ℝ)) := by
    rw [abs_of_nonneg (by linarith)]
    have hP_add_bd : P_full + (x_lo : ℝ) * Real.log (x : ℝ) ≤ 3 * (H2 (j x) x * Real.log (x : ℝ)) := by
      have hnn : 0 ≤ H2 (j x) x * Real.log (x : ℝ) := mul_nonneg hH_pos.le hLpos.le
      nlinarith
    have hll_bd : Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ) ≤ ε₁ / 160 := (hX_ll (x : ℝ) hx_ll).le
    have hprod2 : (Real.log (x : ℝ) - Real.log (x_lo : ℝ)) * (pi2 (j x) x : ℝ) ≤
        (14 * (Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ))) * (P_full + (x_lo : ℝ) * Real.log (x : ℝ)) := by
      have h1 : (Real.log (x : ℝ) - Real.log (x_lo : ℝ)) * (pi2 (j x) x : ℝ) ≤
          (7 * Real.log (Real.log (x : ℝ))) * ((2 / Real.log (x : ℝ)) * (P_full + (x_lo : ℝ) * Real.log (x : ℝ))) :=
        mul_le_mul hlog_diff_le hpi2_upper (Nat.cast_nonneg _) (by linarith)
      linarith [show (7 * Real.log (Real.log (x : ℝ))) * ((2 / Real.log (x : ℝ)) * (P_full + (x_lo : ℝ) * Real.log (x : ℝ))) =
        (14 * (Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ))) * (P_full + (x_lo : ℝ) * Real.log (x : ℝ)) by ring]
    have hprod3 : (14 * (Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ))) * (P_full + (x_lo : ℝ) * Real.log (x : ℝ)) ≤
        (14 * (ε₁ / 160)) * (3 * (H2 (j x) x * Real.log (x : ℝ))) := by
      refine mul_le_mul (by linarith) hP_add_bd ?_ (by positivity)
      have hPnn : 0 ≤ P_full := Finset.sum_nonneg fun p hp =>
        Real.log_nonneg (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1)
      positivity
    have hnn : 0 ≤ H2 (j x) x * Real.log (x : ℝ) := mul_nonneg hH_pos.le hLpos.le
    linarith
  have hfinal_L : |(pi2 (j x) x : ℝ) * Real.log (x : ℝ) - H2 (j x) x * Real.log (x : ℝ)| ≤
      ε₁ * (H2 (j x) x * Real.log (x : ℝ)) := by
    have hre : (pi2 (j x) x : ℝ) * Real.log (x : ℝ) - H2 (j x) x * Real.log (x : ℝ) =
        ((pi2 (j x) x : ℝ) * Real.log (x : ℝ) - P_full) + (P_full - H2 (j x) x * Real.log (x : ℝ)) := by ring
    rw [hre]
    have ht := abs_add_le ((pi2 (j x) x : ℝ) * Real.log (x : ℝ) - P_full) (P_full - H2 (j x) x * Real.log (x : ℝ))
    linarith
  have hfac : |(pi2 (j x) x : ℝ) * Real.log (x : ℝ) - H2 (j x) x * Real.log (x : ℝ)| =
      |(pi2 (j x) x : ℝ) - H2 (j x) x| * Real.log (x : ℝ) := by
    rw [← sub_mul, abs_mul, abs_of_pos hLpos]
  rw [hfac] at hfinal_L
  have hdiv : |(pi2 (j x) x : ℝ) - H2 (j x) x| ≤ ε₁ * H2 (j x) x :=
    le_of_mul_le_mul_right (by linarith) hLpos
  exact hdiv.trans (mul_le_mul_of_nonneg_right hε₁_le_half hH_pos.le)

end

end KcOmegaShift2SatheLimitTop

theorem Conjectures.Goldbach.KcOmegaShift2SatheLimit : (by
  classical
  exact
    let C₂ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1
    let H2 : ℕ → ℕ → ℝ := fun j x => 2 * C₂ * (x:ℝ) * (Real.log (Real.log (x:ℝ)))^(j-1) / (((Nat.factorial (j-1)):ℝ) * (Real.log (x:ℝ))^2)
    let pi2 : ℕ → ℕ → ℕ := fun j x => ((Finset.range (x+1)).filter (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (p+2) = j)).card
    let pi2b : ℕ → ℕ → ℕ := fun j x => ((Finset.range (x+1)).filter (fun p => Nat.Prime p ∧ Squarefree (p+2) ∧ (p+2).primeFactors.card = j)).card
    ∀ j : ℕ → ℕ, (∀ M : ℕ, ∃ X₀ : ℕ, ∀ x : ℕ, X₀ ≤ x → M ≤ j x) →
      (∀ δ : ℝ, 0 < δ → ∃ X₁ : ℕ, ∀ x : ℕ, X₁ ≤ x → (j x : ℝ) ≤ δ * Real.log (Real.log (x:ℝ))) →
      ∀ ε : ℝ, 0 < ε → ∃ X₂ : ℕ, ∀ x : ℕ, X₂ ≤ x →
        let Hx : ℝ := 2 * C₂ * (x:ℝ) * (Real.log (Real.log (x:ℝ)))^(j x - 1) / (((Nat.factorial (j x - 1)):ℝ) * (Real.log (x:ℝ))^2)
        |(pi2 (j x) x : ℝ) - Hx| ≤ ε * Hx ∧ |(pi2b (j x) x : ℝ) - Hx| ≤ ε * Hx) := by
  classical
  dsimp only
  intro j hj_top hj_o ε hε
  obtain ⟨X_pi2, hpi2⟩ := KcOmegaShift2SatheLimitTop.pi2_sathe_asymp j hj_top hj_o hε
  obtain ⟨X_diff, hdiff⟩ := KcOmegaShift2SatheLimit.pi2_sub_pi2b_bound j hj_top hj_o ε hε
  refine ⟨max X_pi2 X_diff, fun x hx => ?_⟩
  have h1 := hpi2 x ((le_max_left _ _).trans hx)
  have h2 := hdiff x ((le_max_right _ _).trans hx)
  have hpi2_eq : (((Finset.range (x + 1)).filter
      (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (p + 2) = j x)).card : ℝ) =
      (KcOmegaShift2SatheLimit.pi2 (j x) x : ℝ) := by
    unfold KcOmegaShift2SatheLimit.pi2
    congr 2
  have hpi2b_eq : (((Finset.range (x + 1)).filter
      (fun p => Nat.Prime p ∧ Squarefree (p + 2) ∧ (p + 2).primeFactors.card = j x)).card : ℝ) =
      (KcOmegaShift2SatheLimit.pi2b (j x) x : ℝ) := by
    unfold KcOmegaShift2SatheLimit.pi2b
    congr 2
  have hH_eq :
      (2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (x : ℝ) *
        (Real.log (Real.log (x : ℝ))) ^ (j x - 1) /
        (((Nat.factorial (j x - 1)) : ℝ) * (Real.log (x : ℝ)) ^ 2)) =
      KcOmegaShift2SatheLimit.H2 (j x) x := by
    unfold KcOmegaShift2SatheLimit.H2 KcOmegaShift2SatheLimit.C2
      KcOmegaTargetModmV2.PrincipalMuPhi.C2
    congr 4
  rw [hpi2_eq, hpi2b_eq, hH_eq]
  have hH_nn : 0 ≤ KcOmegaShift2SatheLimit.H2 (j x) x := by
    have h0 : 0 ≤ (ε / 2) * KcOmegaShift2SatheLimit.H2 (j x) x := (abs_nonneg _).trans h1
    nlinarith
  constructor
  · linarith
  · have hsub_abs : |(KcOmegaShift2SatheLimit.pi2b (j x) x : ℝ) -
        (KcOmegaShift2SatheLimit.pi2 (j x) x : ℝ)| ≤ (ε / 2) * KcOmegaShift2SatheLimit.H2 (j x) x := by
      rw [abs_le]
      constructor <;> linarith [h2.1, h2.2]
    have htri := abs_add_le
      ((KcOmegaShift2SatheLimit.pi2b (j x) x : ℝ) - (KcOmegaShift2SatheLimit.pi2 (j x) x : ℝ))
      ((KcOmegaShift2SatheLimit.pi2 (j x) x : ℝ) - KcOmegaShift2SatheLimit.H2 (j x) x)
    have hsimp : ((KcOmegaShift2SatheLimit.pi2b (j x) x : ℝ) - (KcOmegaShift2SatheLimit.pi2 (j x) x : ℝ)) +
        ((KcOmegaShift2SatheLimit.pi2 (j x) x : ℝ) - KcOmegaShift2SatheLimit.H2 (j x) x) =
        (KcOmegaShift2SatheLimit.pi2b (j x) x : ℝ) - KcOmegaShift2SatheLimit.H2 (j x) x := by ring
    rw [hsimp] at htri
    linarith
