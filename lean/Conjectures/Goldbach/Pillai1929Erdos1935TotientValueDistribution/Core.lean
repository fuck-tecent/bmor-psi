import Mathlib
import Conjectures.Cuts.Refute381823bab84c203ff962aeb2
import Conjectures.Goldbach.ExplicitPsiSubTheta

noncomputable section

namespace PillaiErdosTotient

open Finset Filter Real Topology

/-! ### Prime-factor multiplicity and totient inequalities -/

def bigOmega (n : ℕ) : ℕ := n.primeFactorsList.length

lemma bigOmega_one : bigOmega 1 = 0 := by
  simp [bigOmega]

lemma bigOmega_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    bigOmega (a * b) = bigOmega a + bigOmega b := by
  unfold bigOmega
  have hp := Nat.perm_primeFactorsList_mul ha hb
  rw [hp.length_eq, List.length_append]

lemma bigOmega_prime {p : ℕ} (hp : Nat.Prime p) : bigOmega p = 1 := by
  simp [bigOmega, Nat.primeFactorsList_prime hp]

lemma bigOmega_pow {p : ℕ} (hp : Nat.Prime p) (k : ℕ) : bigOmega (p ^ k) = k := by
  induction k with
  | zero => simp [bigOmega]
  | succ k ih =>
    rw [pow_succ, bigOmega_mul (pow_ne_zero k hp.ne_zero) hp.ne_zero, ih, bigOmega_prime hp]

lemma bigOmega_prod {α : Type*} (s : Finset α) (f : α → ℕ) (hf : ∀ x ∈ s, f x ≠ 0) :
    bigOmega (∏ x ∈ s, f x) = ∑ x ∈ s, bigOmega (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bigOmega]
  | insert a s ha ih =>
    have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ x ∈ s, f x ≠ 0 := fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have hprod : (∏ x ∈ s, f x) ≠ 0 := Finset.prod_ne_zero_iff.mpr hfs
    rw [Finset.prod_insert ha, Finset.sum_insert ha, bigOmega_mul hfa hprod, ih hfs]

lemma bigOmega_eq_card_primeFactors_of_squarefree {q : ℕ} (hq0 : q ≠ 0) (hsq : Squarefree q) :
    bigOmega q = q.primeFactors.card := by
  have hnodup : q.primeFactorsList.Nodup := (Nat.squarefree_iff_nodup_primeFactorsList hq0).mp hsq
  unfold bigOmega
  rw [← List.toFinset_card_of_nodup hnodup]
  rfl

lemma card_primeFactors_le_bigOmega {n : ℕ} (hn : n ≠ 0) :
    n.primeFactors.card ≤ bigOmega n := by
  unfold bigOmega
  have hsub : n.primeFactors = n.primeFactorsList.toFinset := by
    ext p; simp [Nat.mem_primeFactors, hn]
  rw [hsub]
  exact List.toFinset_card_le _

lemma totient_eq_prod_primeFactors {n : ℕ} (hn : n ≠ 0) :
    Nat.totient n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1) * (p - 1) := by
  have h1 : n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p) :=
    Nat.prod_primeFactors_pow_factorization hn
  have hcop : ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) →
      Nat.totient (∏ p ∈ S, p ^ (n.factorization p)) =
        ∏ p ∈ S, Nat.totient (p ^ (n.factorization p)) := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hS
      have hap : Nat.Prime a := hS a (Finset.mem_insert_self a s)
      have hsp : ∀ p ∈ s, Nat.Prime p := fun p hp => hS p (Finset.mem_insert_of_mem hp)
      have hc : Nat.Coprime (a ^ (n.factorization a)) (∏ p ∈ s, p ^ (n.factorization p)) :=
        Nat.Coprime.prod_right fun p hp =>
          ((Nat.coprime_primes hap (hsp p hp)).mpr (fun heq => ha (heq ▸ hp))).pow _ _
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.totient_mul hc, ih hsp]
  conv_lhs => rw [h1]
  rw [hcop n.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hv : 1 ≤ n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
    (by simpa [Nat.support_factorization] using hp))
  exact Nat.totient_prime_pow hpp hv

lemma sum_bigOmega_pred_le_bigOmega_totient {n : ℕ} (hn : n ≠ 0) :
    (∑ p ∈ n.primeFactors, bigOmega (p - 1)) ≤ bigOmega (Nat.totient n) := by
  rw [totient_eq_prod_primeFactors hn, bigOmega_prod]
  · refine Finset.sum_le_sum fun p hp => ?_
    have hpp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hpm1 : p - 1 ≠ 0 := by have := hpp.two_le; omega
    rw [bigOmega_mul (pow_ne_zero _ hpp.ne_zero) hpm1]
    omega
  · intro p hp
    have hpp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    exact mul_ne_zero (pow_ne_zero _ hpp.ne_zero) (by have := hpp.two_le; omega)

lemma card_primeFactors_le_bigOmega_totient_succ {n : ℕ} (hn : n ≠ 0) :
    n.primeFactors.card ≤ bigOmega (Nat.totient n) + 1 := by
  have hsum := sum_bigOmega_pred_le_bigOmega_totient hn
  have hodd : (n.primeFactors.erase 2).card ≤ ∑ p ∈ n.primeFactors, bigOmega (p - 1) := by
    calc (n.primeFactors.erase 2).card
        = ∑ _p ∈ n.primeFactors.erase 2, 1 := by simp
      _ ≤ ∑ p ∈ n.primeFactors.erase 2, bigOmega (p - 1) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hne2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
          have hpp : Nat.Prime p := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
          have hge2 : 2 ≤ p - 1 := by have := hpp.two_le; omega
          have hmin : (p - 1).minFac.Prime := Nat.minFac_prime (by omega)
          have hmem : (p - 1).minFac ∈ (p - 1).primeFactorsList :=
            (Nat.mem_primeFactorsList (by omega)).mpr ⟨hmin, Nat.minFac_dvd _⟩
          exact List.length_pos_of_mem hmem
      _ ≤ ∑ p ∈ n.primeFactors, bigOmega (p - 1) :=
          Finset.sum_le_sum_of_subset (Finset.erase_subset 2 _)
  have her : n.primeFactors.card ≤ (n.primeFactors.erase 2).card + 1 := by
    by_cases h2 : 2 ∈ n.primeFactors
    · rw [Finset.card_erase_of_mem h2]; omega
    · rw [Finset.erase_eq_of_notMem h2]; omega
  omega

private lemma orderEmb_ge_add_two {S : Finset ℕ} (hS : ∀ p ∈ S, 2 ≤ p) (i : Fin S.card) :
    i.1 + 2 ≤ S.orderEmbOfFin rfl i := by
  suffices h : ∀ (m : ℕ) (hm : m < S.card), m + 2 ≤ S.orderEmbOfFin rfl ⟨m, hm⟩ from h i.1 i.2
  intro m
  induction m with
  | zero =>
    intro hm
    exact hS _ (S.orderEmbOfFin_mem rfl ⟨0, hm⟩)
  | succ m ih =>
    intro hm
    have hm' : m < S.card := by omega
    have hprev := ih hm'
    have hlt : S.orderEmbOfFin rfl ⟨m, hm'⟩ < S.orderEmbOfFin rfl ⟨m + 1, hm⟩ :=
      (S.orderEmbOfFin rfl).strictMono (by simp [Fin.lt_def])
    omega

lemma prod_le_prod_real {α : Type*} [DecidableEq α] (s : Finset α) (f g : α → ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) (hfg : ∀ x ∈ s, f x ≤ g x) :
    (∏ x ∈ s, f x) ≤ ∏ x ∈ s, g x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hga := hfg a (Finset.mem_insert_self a s)
    have hfs : ∀ x ∈ s, 0 ≤ f x := fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have hgs : ∀ x ∈ s, f x ≤ g x := fun x hx => hfg x (Finset.mem_insert_of_mem hx)
    exact mul_le_mul hga (ih hfs hgs) (Finset.prod_nonneg hfs) (hfa.trans hga)

private lemma prod_telescoping (r : ℕ) :
    (∏ i ∈ Finset.range r, (((i + 2 : ℕ) : ℝ) / ((i + 1 : ℕ) : ℝ))) = ((r + 1 : ℕ) : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ, ih]
    have hne : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hne]

lemma le_card_succ_mul_totient {n : ℕ} (hn : 0 < n) :
    n ≤ (n.primeFactors.card + 1) * Nat.totient n := by
  have hφ : (Nat.totient n : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have he := congrArg (fun r : ℚ => (r : ℝ)) (Nat.totient_eq_mul_prod_factors n)
    push_cast at he
    exact he
  have hφpos : (0 : ℝ) < (Nat.totient n : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hn)
  have hinv_prod : (n : ℝ) / (Nat.totient n : ℝ) =
      ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
    rw [hφ]
    have hne : (∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have : (p : ℝ)⁻¹ ≤ 1 / 2 := (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
      linarith
    have hinv : (∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹))⁻¹ =
        ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      field_simp [(show (p : ℝ) ≠ 0 by linarith), (show (p : ℝ) - 1 ≠ 0 by linarith)]
    rw [div_mul_eq_div_div, div_self (by exact_mod_cast hn.ne'), one_div, hinv]
  have hrearr : (∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1)) ≤
      ((n.primeFactors.card + 1 : ℕ) : ℝ) := by
    set r := n.primeFactors.card
    have h1 : (∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1)) =
        ∏ i : Fin r, ((n.primeFactors.orderEmbOfFin rfl i : ℕ) : ℝ) /
          (((n.primeFactors.orderEmbOfFin rfl i : ℕ) : ℝ) - 1) := by
      rw [← Finset.prod_coe_sort n.primeFactors]
      refine Fintype.prod_equiv (n.primeFactors.orderIsoOfFin rfl).symm.toEquiv _ _ fun x => ?_
      have hx : n.primeFactors.orderEmbOfFin rfl ((n.primeFactors.orderIsoOfFin rfl).symm.toEquiv x) = x.1 := by
        change ((n.primeFactors.orderIsoOfFin rfl) ((n.primeFactors.orderIsoOfFin rfl).symm x)).1 = x.1
        rw [OrderIso.apply_symm_apply]
      rw [hx]
    have h2 : (∏ i : Fin r, ((n.primeFactors.orderEmbOfFin rfl i : ℕ) : ℝ) /
          (((n.primeFactors.orderEmbOfFin rfl i : ℕ) : ℝ) - 1)) ≤
        ∏ i : Fin r, (((i.1 + 2 : ℕ) : ℝ) / ((i.1 + 1 : ℕ) : ℝ)) := by
      refine prod_le_prod_real Finset.univ _ _ (fun i _ => ?_) (fun i _ => ?_)
      · have hp2 : (2 : ℝ) ≤ ((n.primeFactors.orderEmbOfFin rfl i : ℕ) : ℝ) := by
          exact_mod_cast (Nat.prime_of_mem_primeFactors (n.primeFactors.orderEmbOfFin_mem rfl i)).two_le
        exact div_nonneg (by linarith) (by linarith)
      · have hge := orderEmb_ge_add_two (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le) i
        have hgeR : ((i.1 + 2 : ℕ) : ℝ) ≤ ((n.primeFactors.orderEmbOfFin rfl i : ℕ) : ℝ) := by
          exact_mod_cast hge
        have hi2 : (2 : ℝ) ≤ ((i.1 + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ i.1 + 2)
        have hi1 : ((i.1 + 1 : ℕ) : ℝ) = ((i.1 + 2 : ℕ) : ℝ) - 1 := by push_cast; ring
        rw [hi1, div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
    have h3 : (∏ i : Fin r, (((i.1 + 2 : ℕ) : ℝ) / ((i.1 + 1 : ℕ) : ℝ))) = ((r + 1 : ℕ) : ℝ) := by
      rw [← Finset.prod_range (fun i => ((i + 2 : ℕ) : ℝ) / ((i + 1 : ℕ) : ℝ))]
      exact prod_telescoping r
    linarith [h1, h2, h3]
  have hreal : (n : ℝ) ≤ ((n.primeFactors.card + 1 : ℕ) : ℝ) * (Nat.totient n : ℝ) := by
    rw [← div_le_iff₀ hφpos, hinv_prod]
    exact hrearr
  exact_mod_cast hreal

/-! ### Mertens reciprocal-prime sum upper bound from verified Refute381823 -/

lemma exists_mertens_recip_upper :
    ∃ C_M : ℝ, 0 ≤ C_M ∧ ∀ N : ℕ, 3 ≤ N →
      (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
        Real.log (Real.log (N : ℝ)) + C_M := by
  have hlim : Tendsto Mertens.E₂p atTop (𝓝 0) :=
    (Asymptotics.isLittleO_one_iff ℝ).mp Mertens.E₂p.bound'
  have hev := (hlim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X0, hX0⟩ := hev
  let N0 : ℕ := max 3 ⌈X0⌉₊
  let C_M : ℝ := max (|Mertens.M| + 2) ((N0 : ℝ) + |Real.log (Real.log 3)| + 2)
  refine ⟨C_M, by dsimp [C_M]; positivity, fun N hN => ?_⟩
  by_cases hbig : N0 ≤ N
  · have hNX0 : X0 ≤ (N : ℝ) := (Nat.le_ceil X0).trans (by exact_mod_cast (le_trans (le_max_right 3 _) hbig))
    have hE := hX0 (N : ℝ) hNX0
    change (∑ p ∈ (Finset.Ioc 0 ⌊(N : ℝ)⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
      Real.log (Real.log (N : ℝ)) - Mertens.M ≤ 1 at hE
    rw [Nat.floor_natCast] at hE
    have hsub : (Finset.Icc 2 N).filter Nat.Prime ⊆ (Finset.Ioc 0 N).filter Nat.Prime := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp ⊢
      exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
    have hsum_le : (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
        ∑ p ∈ (Finset.Ioc 0 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have hCM : Mertens.M + 1 ≤ C_M := by
      dsimp [C_M]
      exact (by linarith [le_abs_self Mertens.M] : Mertens.M + 1 ≤ |Mertens.M| + 2).trans (le_max_left _ _)
    linarith
  · have hNlt : N ≤ N0 := by omega
    have hsum_le : (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤ (N0 : ℝ) := by
      calc (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
          ≤ ∑ _p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 : ℝ) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
            rw [div_le_one (by linarith)]; linarith
        _ = (((Finset.Icc 2 N).filter Nat.Prime).card : ℝ) := by simp
        _ ≤ (N : ℝ) := by
            have hc : ((Finset.Icc 2 N).filter Nat.Prime).card ≤ (Finset.Icc 2 N).card :=
              Finset.card_filter_le _ _
            have hcc : (Finset.Icc 2 N).card ≤ N := by rw [Nat.card_Icc]; omega
            exact_mod_cast (hc.trans hcc)
        _ ≤ (N0 : ℝ) := by exact_mod_cast hNlt
    have hll3 : Real.log (Real.log 3) ≤ Real.log (Real.log (N : ℝ)) :=
      Real.log_le_log (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) (by exact_mod_cast hN))
    have hCM : (N0 : ℝ) + |Real.log (Real.log 3)| + 2 ≤ C_M := le_max_right _ _
    linarith [neg_abs_le (Real.log (Real.log 3))]

lemma sum_recip_prime_sub_one_le (N : ℕ) :
    (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1)) ≤
      (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) + 2 := by
  have hdiff : (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1)) -
      (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) =
      ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    field_simp [(show (p : ℝ) ≠ 0 by linarith), (show (p : ℝ) - 1 ≠ 0 by linarith)]
    ring
  have htel : (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) ≤ 2 := by
    have hsub : (Finset.Icc 2 N).filter Nat.Prime ⊆ Finset.Icc 2 N := Finset.filter_subset _ _
    have h1 : (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) ≤
        ∑ p ∈ Finset.Icc 2 N, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hp).1
        exact div_nonneg zero_le_one (by nlinarith)
    have h2 : ∀ M : ℕ, (∑ p ∈ Finset.Icc 2 M, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) ≤ 1 := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        by_cases hM : M < 1
        · have : Finset.Icc 2 (M + 1) = ∅ := Finset.Icc_eq_empty (by omega)
          rw [this]; simp
        · by_cases hM1 : M = 1
          · subst hM1; norm_num
          · have hM2 : 2 ≤ M := by omega
            have hIcc : Finset.Icc 2 (M + 1) = insert (M + 1) (Finset.Icc 2 M) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hnot : M + 1 ∉ Finset.Icc 2 M := by simp only [Finset.mem_Icc]; omega
            rw [hIcc, Finset.sum_insert hnot]
            -- exact telescoping formula: ∑_{p=2}^M 1/(p(p-1)) = 1 - 1/M
            have hexact : ∀ K : ℕ, 1 ≤ K →
                (∑ p ∈ Finset.Icc 2 K, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) = 1 - 1 / (K : ℝ) := by
              intro K hK
              induction K, hK using Nat.le_induction with
              | base => simp
              | succ K hK ihK =>
                have hI : Finset.Icc 2 (K + 1) = insert (K + 1) (Finset.Icc 2 K) := by
                  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                have hn : K + 1 ∉ Finset.Icc 2 K := by simp only [Finset.mem_Icc]; omega
                rw [hI, Finset.sum_insert hn, ihK]
                have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
                have hK1 : ((K + 1 : ℕ) : ℝ) ≠ 0 := by positivity
                push_cast
                field_simp [hK0, hK1]
                ring
            rw [hexact M (by omega)]
            have hM0 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
            have hM1p : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
            have hstep : 1 / (((M + 1 : ℕ) : ℝ) * (((M + 1 : ℕ) : ℝ) - 1)) =
                1 / (M : ℝ) - 1 / ((M + 1 : ℕ) : ℝ) := by
              push_cast; field_simp [hM0.ne', hM1p.ne']; ring
            rw [hstep]
            linarith [div_pos one_pos hM1p]
    linarith [h1, h2 N]
  linarith

/-! ### Squarefull decomposition and count of large squarefull parts -/

def sqFreePart (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => n.factorization p = 1), p

def sqFullPart (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => 2 ≤ n.factorization p), p ^ (n.factorization p)

lemma sqFreePart_mul_sqFullPart {n : ℕ} (hn : n ≠ 0) :
    sqFreePart n * sqFullPart n = n := by
  unfold sqFreePart sqFullPart
  have h1 : (∏ p ∈ n.primeFactors.filter (fun p => n.factorization p = 1), p) =
      ∏ p ∈ n.primeFactors.filter (fun p => n.factorization p = 1), p ^ (n.factorization p) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2, pow_one]
  rw [h1]
  have hdisj : Disjoint (n.primeFactors.filter (fun p => n.factorization p = 1))
      (n.primeFactors.filter (fun p => 2 ≤ n.factorization p)) :=
    Finset.disjoint_left.mpr fun p h1 h2 => by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hunion : n.primeFactors.filter (fun p => n.factorization p = 1) ∪
      n.primeFactors.filter (fun p => 2 ≤ n.factorization p) = n.primeFactors := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hp
      have hv : 1 ≤ n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
        (by simpa [Nat.support_factorization] using hp))
      by_cases h1 : n.factorization p = 1
      · exact Or.inl ⟨hp, h1⟩
      · exact Or.inr ⟨hp, by omega⟩
  rw [← Finset.prod_union hdisj, hunion]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

lemma sqFreePart_squarefree {n : ℕ} : Squarefree (sqFreePart n) := by
  unfold sqFreePart
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hdvd
  have hdvd_prod : ∀ S : Finset ℕ, p ∣ ∏ q ∈ S, q → ∃ q ∈ S, p ∣ q := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty =>
      intro h; simp at h; exact absurd h hp.ne_one
    | insert a s ha ih =>
      intro h
      rw [Finset.prod_insert ha] at h
      rcases hp.dvd_mul.mp h with h1 | h2
      · exact ⟨a, Finset.mem_insert_self a s, h1⟩
      · obtain ⟨q, hq, hpq⟩ := ih h2
        exact ⟨q, Finset.mem_insert_of_mem hq, hpq⟩
  set S := n.primeFactors.filter (fun q => n.factorization q = 1)
  have hS : ∀ q ∈ S, Nat.Prime q := fun q hq => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  have hp_dvd : p ∣ ∏ q ∈ S, q := dvd_trans (dvd_mul_left p p) hdvd
  obtain ⟨q, hqS, hpq⟩ := hdvd_prod S hp_dvd
  have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp (hS q hqS)).mp hpq
  subst heq
  rw [← Finset.mul_prod_erase S _ hqS] at hdvd
  have hp_dvd_rest : p ∣ ∏ x ∈ S.erase p, x :=
    (mul_dvd_mul_iff_left hp.ne_zero).mp hdvd
  obtain ⟨r, hr, hpr⟩ := hdvd_prod (S.erase p) hp_dvd_rest
  have hrp : r ≠ p := (Finset.mem_erase.mp hr).1
  have heq2 : p = r := (Nat.prime_dvd_prime_iff_eq hp (hS r (Finset.mem_erase.mp hr).2)).mp hpr
  exact hrp heq2.symm

lemma sqFreePart_primeFactors_sub (n : ℕ) : (sqFreePart n).primeFactors ⊆ n.primeFactors := by
  unfold sqFreePart
  have hpf : ∀ S : Finset ℕ, (∀ q ∈ S, Nat.Prime q) → (∏ q ∈ S, q).primeFactors = S := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hS
      have hap := hS a (Finset.mem_insert_self a s)
      have hsp : ∀ q ∈ s, Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
      rw [Finset.prod_insert ha, Nat.primeFactors_mul hap.ne_zero (Finset.prod_pos fun q hq => (hsp q hq).pos).ne',
        hap.primeFactors, ih hsp]
      ext x; simp
  rw [hpf _ (fun q hq => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1)]
  exact Finset.filter_subset _ _

lemma sqFullPart_exists_sq_cube (n : ℕ) :
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ sqFullPart n = a ^ 2 * b ^ 3 := by
  unfold sqFullPart
  set S := n.primeFactors.filter (fun p => 2 ≤ n.factorization p)
  have hS : ∀ p ∈ S, 1 ≤ p ∧ 2 ≤ n.factorization p := fun p hp =>
    ⟨(Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos, (Finset.mem_filter.mp hp).2⟩
  let b : ℕ := ∏ p ∈ S.filter (fun p => Odd (n.factorization p)), p
  let a : ℕ := ∏ p ∈ S, p ^ (if Odd (n.factorization p) then (n.factorization p - 3) / 2 else n.factorization p / 2)
  refine ⟨a, b, Nat.succ_le_of_lt (Finset.prod_pos fun p hp => pow_pos (hS p hp).1 _),
    Nat.succ_le_of_lt (Finset.prod_pos fun p hp => (hS p (Finset.mem_filter.mp hp).1).1), ?_⟩
  have hb3 : b ^ 3 = ∏ p ∈ S, p ^ (if Odd (n.factorization p) then 3 else 0) := by
    dsimp [b]
    rw [← Finset.prod_pow, Finset.prod_filter]
    refine Finset.prod_congr rfl fun p _ => by split_ifs <;> simp
  have ha2 : a ^ 2 = ∏ p ∈ S, p ^ (2 * if Odd (n.factorization p) then (n.factorization p - 3) / 2 else n.factorization p / 2) := by
    dsimp [a]
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p _ => by rw [← pow_mul, mul_comm]
  rw [ha2, hb3, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [← pow_add]
  congr 1
  have hv2 := (hS p hp).2
  by_cases hodd : Odd (n.factorization p)
  · rw [ite_eq_left hodd, ite_eq_left hodd]
    obtain ⟨t, ht⟩ := hodd
    omega
  · rw [ite_eq_right hodd, ite_eq_right hodd]
    rw [Nat.not_odd_iff_even] at hodd
    obtain ⟨t, ht⟩ := hodd
    omega

private lemma sum_inv_sq_tail (M N : ℕ) (hM : 1 ≤ M) :
    (∑ a ∈ Finset.Ioc M N, (1 : ℝ) / ((a : ℝ) ^ 2)) ≤ 1 / (M : ℝ) := by
  have h1 : (∑ a ∈ Finset.Ioc M N, (1 : ℝ) / ((a : ℝ) ^ 2)) ≤
      ∑ a ∈ Finset.Ioc M N, (1 : ℝ) / ((a : ℝ) * ((a : ℝ) - 1)) := by
    refine Finset.sum_le_sum fun a ha => ?_
    have haM : M < a := (Finset.mem_Ioc.mp ha).1
    have ha2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 2 ≤ a)
    apply div_le_div_of_nonneg_left (by norm_num) (by nlinarith) (by nlinarith)
  have h2 : ∀ K : ℕ, M ≤ K →
      (∑ a ∈ Finset.Ioc M K, (1 : ℝ) / ((a : ℝ) * ((a : ℝ) - 1))) = 1 / (M : ℝ) - 1 / (K : ℝ) := by
    intro K hMK
    induction K, hMK using Nat.le_induction with
    | base => simp
    | succ K hMK ih =>
      have hI : Finset.Ioc M (K + 1) = insert (K + 1) (Finset.Ioc M K) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hn : K + 1 ∉ Finset.Ioc M K := by simp only [Finset.mem_Ioc]; omega
      rw [hI, Finset.sum_insert hn, ih]
      have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
      have hK1 : ((K + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [hK0, hK1]; ring
  by_cases hMN : M ≤ N
  · rw [h2 N hMN] at h1
    linarith [div_nonneg zero_le_one (Nat.cast_nonneg (α := ℝ) N)]
  · have : Finset.Ioc M N = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [this]; simp

private lemma sum_inv_sq_all (N : ℕ) :
    (∑ a ∈ Finset.Icc 1 N, (1 : ℝ) / ((a : ℝ) ^ 2)) ≤ 2 := by
  by_cases hN : N = 0
  · subst hN; simp
  · have hsplit : Finset.Icc 1 N = insert 1 (Finset.Ioc 1 N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
    have hn : 1 ∉ Finset.Ioc 1 N := by simp only [Finset.mem_Ioc]; omega
    rw [hsplit, Finset.sum_insert hn]
    have htail := sum_inv_sq_tail 1 N le_rfl
    norm_num at htail ⊢
    linarith

private lemma sum_inv_cube_tail (M N : ℕ) (hM : 1 ≤ M) :
    (∑ b ∈ Finset.Ioc M N, (1 : ℝ) / ((b : ℝ) ^ 3)) ≤ 1 / (M : ℝ) ^ 2 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  calc (∑ b ∈ Finset.Ioc M N, (1 : ℝ) / ((b : ℝ) ^ 3))
      ≤ ∑ b ∈ Finset.Ioc M N, (1 / (M : ℝ)) * ((1 : ℝ) / ((b : ℝ) ^ 2)) := by
        refine Finset.sum_le_sum fun b hb => ?_
        have hbM : M < b := (Finset.mem_Ioc.mp hb).1
        have hbM' : (M : ℝ) ≤ (b : ℝ) := by exact_mod_cast hbM.le
        have hb0 : (0 : ℝ) < (b : ℝ) := by linarith
        rw [one_div_mul_one_div, pow_succ]
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    _ = (1 / (M : ℝ)) * ∑ b ∈ Finset.Ioc M N, (1 : ℝ) / ((b : ℝ) ^ 2) := by
        rw [← Finset.mul_sum]
    _ ≤ (1 / (M : ℝ)) * (1 / (M : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_sq_tail M N hM) (by positivity)
    _ = 1 / (M : ℝ) ^ 2 := by ring

private lemma sum_inv_cube_all (N : ℕ) :
    (∑ b ∈ Finset.Icc 1 N, (1 : ℝ) / ((b : ℝ) ^ 3)) ≤ 2 := by
  have h1 : (∑ b ∈ Finset.Icc 1 N, (1 : ℝ) / ((b : ℝ) ^ 3)) ≤
      ∑ b ∈ Finset.Icc 1 N, (1 : ℝ) / ((b : ℝ) ^ 2) := by
    refine Finset.sum_le_sum fun b hb => ?_
    have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hb).1
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
  exact h1.trans (sum_inv_sq_all N)

lemma card_large_sqFullPart_le (N T : ℕ) (hT : 1 ≤ T) :
    (((Finset.Icc 1 N).filter (fun n => T ^ 7 < sqFullPart n)).card : ℝ) ≤
      4 * (N : ℝ) / (T : ℝ) ^ 2 := by
  set Bad := (Finset.Icc 1 N).filter (fun n => T ^ 7 < sqFullPart n)
  let Aset := (Finset.Ioc (T ^ 2) N).product (Finset.Icc 1 N)
  let Bset := (Finset.Icc 1 N).product (Finset.Ioc T N)
  have hcover : Bad ⊆ (Aset ∪ Bset).biUnion (fun ab =>
      (Finset.Icc 1 (N / (ab.1 ^ 2 * ab.2 ^ 3))).image (fun m => m * (ab.1 ^ 2 * ab.2 ^ 3))) := by
    intro n hn
    have hnf := Finset.mem_filter.mp hn
    have hnIcc := Finset.mem_Icc.mp hnf.1
    have hn0 : n ≠ 0 := by omega
    obtain ⟨a, b, ha1, hb1, hs⟩ := sqFullPart_exists_sq_cube n
    have hmul := sqFreePart_mul_sqFullPart hn0
    rw [hs] at hmul hnf
    have haN : a ≤ N := by
      have h1 : a ≤ a ^ 2 * b ^ 3 := by
        have : a ≤ a * a := Nat.le_mul_self a
        have : 1 ≤ b ^ 3 := Nat.one_le_pow 3 b hb1
        nlinarith [show a ^ 2 = a * a by ring]
      have h2 : a ^ 2 * b ^ 3 ≤ n := by
        have hsf : 1 ≤ sqFreePart n := by
          by_contra h0; have : sqFreePart n = 0 := by omega
          rw [this, zero_mul] at hmul; omega
        nlinarith
      omega
    have hbN : b ≤ N := by
      have h1 : b ≤ a ^ 2 * b ^ 3 := by
        have h2 : 1 ≤ a ^ 2 := Nat.one_le_pow 2 a ha1
        have h3 : b ≤ b ^ 3 := by
          calc b = b ^ 1 := (pow_one b).symm
            _ ≤ b ^ 3 := Nat.pow_le_pow_right hb1 (by decide)
        nlinarith
      have h2 : a ^ 2 * b ^ 3 ≤ n := by
        have hsf : 1 ≤ sqFreePart n := by
          by_contra h0; have : sqFreePart n = 0 := by omega
          rw [this, zero_mul] at hmul; omega
        nlinarith
      omega
    have hmem_union : (a, b) ∈ Aset ∪ Bset := by
      rw [Finset.mem_union]
      by_cases haT : T ^ 2 < a
      · exact Or.inl (Finset.mem_product.mpr ⟨Finset.mem_Ioc.mpr ⟨haT, haN⟩, Finset.mem_Icc.mpr ⟨hb1, hbN⟩⟩)
      · right
        have hbT : T < b := by
          by_contra hble
          have ha_le : a ≤ T ^ 2 := by omega
          have hb_le : b ≤ T := by omega
          have h1 : a ^ 2 ≤ (T ^ 2) ^ 2 := Nat.pow_le_pow_left ha_le 2
          have h2 : b ^ 3 ≤ T ^ 3 := Nat.pow_le_pow_left hb_le 3
          have h3 : a ^ 2 * b ^ 3 ≤ T ^ 7 := by
            calc a ^ 2 * b ^ 3 ≤ (T ^ 2) ^ 2 * T ^ 3 := Nat.mul_le_mul h1 h2
              _ = T ^ 7 := by ring
          omega
        exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, haN⟩, Finset.mem_Ioc.mpr ⟨hbT, hbN⟩⟩
    exact Finset.mem_biUnion.mpr ⟨(a, b), hmem_union, Finset.mem_image.mpr ⟨sqFreePart n, by
      refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · by_contra h0; have : sqFreePart n = 0 := by omega
        rw [this, zero_mul] at hmul; omega
      · exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by dsimp only; omega), hmul⟩⟩
  have hcard_le : (Bad.card : ℝ) ≤
      ∑ ab ∈ Aset, (N : ℝ) / ((ab.1 : ℝ) ^ 2 * (ab.2 : ℝ) ^ 3) +
      ∑ ab ∈ Bset, (N : ℝ) / ((ab.1 : ℝ) ^ 2 * (ab.2 : ℝ) ^ 3) := by
    have h1 : Bad.card ≤ ∑ ab ∈ Aset ∪ Bset, N / (ab.1 ^ 2 * ab.2 ^ 3) := by
      calc Bad.card
          ≤ ((Aset ∪ Bset).biUnion _).card := Finset.card_le_card hcover
        _ ≤ ∑ ab ∈ Aset ∪ Bset,
              ((Finset.Icc 1 (N / (ab.1 ^ 2 * ab.2 ^ 3))).image (fun m => m * (ab.1 ^ 2 * ab.2 ^ 3))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ ab ∈ Aset ∪ Bset, N / (ab.1 ^ 2 * ab.2 ^ 3) := by
            refine Finset.sum_le_sum fun ab _ => ?_
            exact (Finset.card_image_le).trans (by simp [Nat.card_Icc])
    have h2 : ∑ ab ∈ Aset ∪ Bset, N / (ab.1 ^ 2 * ab.2 ^ 3) ≤
        ∑ ab ∈ Aset, N / (ab.1 ^ 2 * ab.2 ^ 3) + ∑ ab ∈ Bset, N / (ab.1 ^ 2 * ab.2 ^ 3) := by
      have hu := Finset.sum_union_inter (s₁ := Aset) (s₂ := Bset)
        (f := fun ab : ℕ × ℕ => N / (ab.1 ^ 2 * ab.2 ^ 3))
      omega
    have h3 : (Bad.card : ℝ) ≤
        (∑ ab ∈ Aset, ((N / (ab.1 ^ 2 * ab.2 ^ 3) : ℕ) : ℝ)) +
        (∑ ab ∈ Bset, ((N / (ab.1 ^ 2 * ab.2 ^ 3) : ℕ) : ℝ)) := by
      have := h1.trans h2
      exact_mod_cast this
    have hdiv_le (ab : ℕ × ℕ) (ha : 0 < ab.1) (hb : 0 < ab.2) :
        ((N / (ab.1 ^ 2 * ab.2 ^ 3) : ℕ) : ℝ) ≤ (N : ℝ) / ((ab.1 : ℝ) ^ 2 * (ab.2 : ℝ) ^ 3) := by
      rw [le_div_iff₀ (by positivity)]
      have h := Nat.div_mul_le_self N (ab.1 ^ 2 * ab.2 ^ 3)
      exact_mod_cast h
    have hA : (∑ ab ∈ Aset, ((N / (ab.1 ^ 2 * ab.2 ^ 3) : ℕ) : ℝ)) ≤
        ∑ ab ∈ Aset, (N : ℝ) / ((ab.1 : ℝ) ^ 2 * (ab.2 : ℝ) ^ 3) :=
      Finset.sum_le_sum fun ab hab => by
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hab
        exact hdiv_le ab (by have := (Finset.mem_Ioc.mp h1).1; omega)
          (by have := (Finset.mem_Icc.mp h2).1; omega)
    have hB : (∑ ab ∈ Bset, ((N / (ab.1 ^ 2 * ab.2 ^ 3) : ℕ) : ℝ)) ≤
        ∑ ab ∈ Bset, (N : ℝ) / ((ab.1 : ℝ) ^ 2 * (ab.2 : ℝ) ^ 3) :=
      Finset.sum_le_sum fun ab hab => by
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hab
        exact hdiv_le ab (by have := (Finset.mem_Icc.mp h1).1; omega)
          (by have := (Finset.mem_Ioc.mp h2).1; omega)
    linarith
  have hsumA : ∑ ab ∈ Aset, (N : ℝ) / ((ab.1 : ℝ) ^ 2 * (ab.2 : ℝ) ^ 3) ≤ 2 * (N : ℝ) / (T : ℝ) ^ 2 := by
    have hfact : ∑ ab ∈ Aset, (N : ℝ) / ((ab.1 : ℝ) ^ 2 * (ab.2 : ℝ) ^ 3) =
        (N : ℝ) * (∑ a ∈ Finset.Ioc (T ^ 2) N, (1 : ℝ) / ((a : ℝ) ^ 2)) *
          (∑ b ∈ Finset.Icc 1 N, (1 : ℝ) / ((b : ℝ) ^ 3)) := by
      dsimp [Aset]
      rw [Finset.sum_product, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hfact]
    have ht1 : ∑ a ∈ Finset.Ioc (T ^ 2) N, (1 : ℝ) / ((a : ℝ) ^ 2) ≤ 1 / (T : ℝ) ^ 2 := by
      have h := sum_inv_sq_tail (T ^ 2) N (Nat.one_le_pow 2 T hT)
      simpa using h
    have ht2 := sum_inv_cube_all N
    have h1 : (N : ℝ) * (∑ a ∈ Finset.Ioc (T ^ 2) N, (1 : ℝ) / ((a : ℝ) ^ 2)) ≤ (N : ℝ) * (1 / (T : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left ht1 (Nat.cast_nonneg N)
    have h2 := mul_le_mul h1 ht2 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    have heq : (N : ℝ) * (1 / (T : ℝ) ^ 2) * 2 = 2 * (N : ℝ) / (T : ℝ) ^ 2 := by ring
    linarith
  have hsumB : ∑ ab ∈ Bset, (N : ℝ) / ((ab.1 : ℝ) ^ 2 * (ab.2 : ℝ) ^ 3) ≤ 2 * (N : ℝ) / (T : ℝ) ^ 2 := by
    have hfact : ∑ ab ∈ Bset, (N : ℝ) / ((ab.1 : ℝ) ^ 2 * (ab.2 : ℝ) ^ 3) =
        (N : ℝ) * (∑ a ∈ Finset.Icc 1 N, (1 : ℝ) / ((a : ℝ) ^ 2)) *
          (∑ b ∈ Finset.Ioc T N, (1 : ℝ) / ((b : ℝ) ^ 3)) := by
      dsimp [Bset]
      rw [Finset.sum_product, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hfact]
    have ht1 := sum_inv_sq_all N
    have ht2 := sum_inv_cube_tail T N hT
    have h1 : (N : ℝ) * (∑ a ∈ Finset.Icc 1 N, (1 : ℝ) / ((a : ℝ) ^ 2)) ≤ (N : ℝ) * 2 :=
      mul_le_mul_of_nonneg_left ht1 (Nat.cast_nonneg N)
    have h2 := mul_le_mul h1 ht2 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    have heq : (N : ℝ) * 2 * (1 / (T : ℝ) ^ 2) = 2 * (N : ℝ) / (T : ℝ) ^ 2 := by ring
    linarith
  have h4 : 2 * (N : ℝ) / (T : ℝ) ^ 2 + 2 * (N : ℝ) / (T : ℝ) ^ 2 = 4 * (N : ℝ) / (T : ℝ) ^ 2 := by ring
  linarith

/-! ### Euler-product and Wirsing-style multiplicative sum upper bounds -/

private lemma euler_sum_le_prod_comp_mult {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n) (hf1 : f 1 = 1)
    (hfmul : ∀ a b : ℕ, a ≠ 0 → b ≠ 0 → f (a * b) ≤ f a * f b)
    (N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, f n / (n : ℝ)) ≤
      ∏ p ∈ (Finset.Icc 2 N).filter Nat.Prime,
        ∑ j ∈ Finset.range (Nat.log 2 N + 1), f (p ^ j) / ((p : ℝ) ^ j) := by
  classical
  set P := (Finset.Icc 2 N).filter Nat.Prime
  set K := Nat.log 2 N + 1
  have hprod_expand :
      (∏ p ∈ P, ∑ j ∈ Finset.range K, f (p ^ j) / ((p : ℝ) ^ j)) =
      ∑ e ∈ Fintype.piFinset (fun _ : P => Finset.range K),
        ∏ p : P, f (p.1 ^ (e p)) / ((p.1 : ℝ) ^ (e p)) := by
    rw [← Finset.prod_coe_sort P]
    exact Finset.prod_univ_sum (t := fun _ : P => Finset.range K)
      (f := fun (p : P) (j : ℕ) => f (p.1 ^ j) / ((p.1 : ℝ) ^ j))
  rw [hprod_expand]
  let emb : ℕ → (P → ℕ) := fun n p => n.factorization p.1
  have hemb_mem : ∀ n ∈ Finset.Icc 1 N, emb n ∈ Fintype.piFinset (fun _ : P => Finset.range K) := by
    intro n hn
    rw [Fintype.mem_piFinset]
    intro p
    rw [Finset.mem_range]
    have hn1 := (Finset.mem_Icc.mp hn).1
    have hnN := (Finset.mem_Icc.mp hn).2
    have hpp : Nat.Prime p.1 := (Finset.mem_filter.mp p.2).2
    have hpow_le : 2 ^ (n.factorization p.1) ≤ N :=
      (Nat.pow_le_pow_left hpp.two_le _).trans ((Nat.le_of_dvd hn1 (Nat.ordProj_dvd n p.1)).trans hnN)
    have hlog : n.factorization p.1 ≤ Nat.log 2 N :=
      (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr hpow_le
    dsimp [emb, K]
    omega
  have hemb_inj : Set.InjOn emb (Finset.Icc 1 N : Set ℕ) := by
    intro a ha b hb hab
    have ha1 := (Finset.mem_Icc.mp ha).1
    have haN := (Finset.mem_Icc.mp ha).2
    have hb1 := (Finset.mem_Icc.mp hb).1
    have hbN := (Finset.mem_Icc.mp hb).2
    have hfac : ∀ n : ℕ, 1 ≤ n → n ≤ N → n = ∏ p ∈ P, p ^ (n.factorization p) := by
      intro n hn1 hnN
      conv_lhs => rw [Nat.prod_primeFactors_pow_factorization (by omega : n ≠ 0)]
      refine Finset.prod_subset (fun p hp => ?_) (fun p _ hnp => ?_)
      · simp only [P, Finset.mem_filter, Finset.mem_Icc]
        have hpp := Nat.prime_of_mem_primeFactors hp
        exact ⟨⟨hpp.two_le, (Nat.le_of_dvd hn1 (Nat.dvd_of_mem_primeFactors hp)).trans hnN⟩, hpp⟩
      · have hz : n.factorization p = 0 := by
          by_contra hne
          exact hnp (by simpa [Nat.support_factorization] using Finsupp.mem_support_iff.mpr hne)
        rw [hz, pow_zero]
    rw [hfac a ha1 haN, hfac b hb1 hbN]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpeq := congrFun hab ⟨p, hp⟩
    dsimp [emb] at hpeq
    rw [hpeq]
  have hterm_le : ∀ n ∈ Finset.Icc 1 N,
      f n / (n : ℝ) ≤ ∏ p : P, f (p.1 ^ (emb n p)) / ((p.1 : ℝ) ^ (emb n p)) := by
    intro n hn
    have hn1 := (Finset.mem_Icc.mp hn).1
    have hnN := (Finset.mem_Icc.mp hn).2
    have hn_eq : n = ∏ p : P, p.1 ^ (emb n p) := by
      dsimp [emb]
      rw [Finset.prod_attach P (fun p => p ^ (n.factorization p))]
      conv_lhs => rw [Nat.prod_primeFactors_pow_factorization (by omega : n ≠ 0)]
      refine Finset.prod_subset (fun p hp => ?_) (fun p _ hnp => ?_)
      · simp only [P, Finset.mem_filter, Finset.mem_Icc]
        have hpp := Nat.prime_of_mem_primeFactors hp
        exact ⟨⟨hpp.two_le, (Nat.le_of_dvd hn1 (Nat.dvd_of_mem_primeFactors hp)).trans hnN⟩, hpp⟩
      · have hz : n.factorization p = 0 := by
          by_contra hne
          exact hnp (by simpa [Nat.support_factorization] using Finsupp.mem_support_iff.mpr hne)
        rw [hz, pow_zero]
    have hf_le : ∀ S : Finset P, f (∏ p ∈ S, p.1 ^ (emb n p)) ≤ ∏ p ∈ S, f (p.1 ^ (emb n p)) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp [hf1]
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have ha0 : a.1 ^ (emb n a) ≠ 0 := pow_ne_zero _ (Finset.mem_filter.mp a.2).2.ne_zero
        have hs0 : (∏ p ∈ s, p.1 ^ (emb n p)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun p _ => pow_ne_zero _ (Finset.mem_filter.mp p.2).2.ne_zero
        exact (hfmul _ _ ha0 hs0).trans (mul_le_mul_of_nonneg_left ih (hf0 _))
    rw [Finset.prod_div_distrib]
    have hden : (n : ℝ) = ∏ p : P, ((p.1 : ℝ) ^ (emb n p)) := by
      conv_lhs => rw [hn_eq]
      rw [Nat.cast_prod]
      refine Finset.prod_congr rfl fun p _ => by rw [Nat.cast_pow]
    rw [hden]
    apply div_le_div_of_nonneg_right _ (Finset.prod_nonneg fun p _ => by positivity)
    conv_lhs => rw [hn_eq]
    exact hf_le Finset.univ
  calc (∑ n ∈ Finset.Icc 1 N, f n / (n : ℝ))
      ≤ ∑ n ∈ Finset.Icc 1 N, ∏ p : P, f (p.1 ^ (emb n p)) / ((p.1 : ℝ) ^ (emb n p)) :=
        Finset.sum_le_sum hterm_le
    _ = ∑ e ∈ (Finset.Icc 1 N).image emb, ∏ p : P, f (p.1 ^ (e p)) / ((p.1 : ℝ) ^ (e p)) := by
        rw [Finset.sum_image hemb_inj]
    _ ≤ ∑ e ∈ Fintype.piFinset (fun _ : P => Finset.range K),
          ∏ p : P, f (p.1 ^ (e p)) / ((p.1 : ℝ) ^ (e p)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_
          (fun _ _ _ => Finset.prod_nonneg fun _ _ => div_nonneg (hf0 _) (by positivity))
        intro e he
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp he
        exact hemb_mem n hn

lemma sum_log_mul_le_of_submult {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n)
    (hfmul : ∀ a b : ℕ, a ≠ 0 → b ≠ 0 → f (a * b) ≤ f a * f b)
    {N : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (hLambda : ∀ y : ℕ, 1 ≤ y → y ≤ N →
      (∑ d ∈ Finset.Icc 1 y, f d * ArithmeticFunction.vonMangoldt d) ≤ M * (y : ℝ)) :
    (∑ n ∈ Finset.Icc 1 N, f n * Real.log (n : ℝ)) ≤
      M * (N : ℝ) * ∑ a ∈ Finset.Icc 1 N, f a / (a : ℝ) := by
  have hstep1 : (∑ n ∈ Finset.Icc 1 N, f n * Real.log (n : ℝ)) =
      ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, f n * ArithmeticFunction.vonMangoldt d := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Finset.mul_sum, ArithmeticFunction.vonMangoldt_sum]
  have hstep2 : (∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, f n * ArithmeticFunction.vonMangoldt d) ≤
      ∑ a ∈ Finset.Icc 1 N, f a * ∑ d ∈ Finset.Icc 1 (N / a), f d * ArithmeticFunction.vonMangoldt d := by
    have hreidx : (∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, f n * ArithmeticFunction.vonMangoldt d) =
        ∑ a ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 (N / a), f (a * d) * ArithmeticFunction.vonMangoldt d := by
      rw [← Finset.sum_sigma (Finset.Icc 1 N) (fun n => n.divisors) (fun x => f x.1 * ArithmeticFunction.vonMangoldt x.2),
        ← Finset.sum_sigma (Finset.Icc 1 N) (fun a => Finset.Icc 1 (N / a)) (fun x => f (x.1 * x.2) * ArithmeticFunction.vonMangoldt x.2)]
      refine Finset.sum_bij (fun x _ => ⟨x.1 / x.2, x.2⟩) ?_ ?_ ?_ ?_
      · intro x hx
        obtain ⟨hx1, hx2⟩ := Finset.mem_sigma.mp hx
        have hn1 := (Finset.mem_Icc.mp hx1).1
        have hnN := (Finset.mem_Icc.mp hx1).2
        have hdvd := Nat.dvd_of_mem_divisors hx2
        have hd0 : 0 < x.2 := Nat.pos_of_mem_divisors hx2
        have hq0 : 0 < x.1 / x.2 := Nat.div_pos (Nat.le_of_dvd hn1 hdvd) hd0
        have hqN : x.1 / x.2 ≤ N := (Nat.div_le_self x.1 x.2).trans hnN
        have hmul : (x.1 / x.2) * x.2 = x.1 := Nat.div_mul_cancel hdvd
        have hd_le : x.2 ≤ N / (x.1 / x.2) := (Nat.le_div_iff_mul_le hq0).mpr (by rw [mul_comm, hmul]; exact hnN)
        exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hq0, hqN⟩, Finset.mem_Icc.mpr ⟨hd0, hd_le⟩⟩
      · intro x hx y hy hxy
        have hx2 := (Finset.mem_sigma.mp hx).2
        have hy2 := (Finset.mem_sigma.mp hy).2
        have h1 : x.1 / x.2 = y.1 / y.2 := congrArg Sigma.fst hxy
        have h2 : x.2 = y.2 := by
          have := congrArg Sigma.snd hxy
          simpa using this
        have hxm := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hx2)
        have hym := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hy2)
        exact Sigma.ext (by rw [← hxm, ← hym, h1, h2]) (by simp [h2])
      · intro y hy
        obtain ⟨hy1, hy2⟩ := Finset.mem_sigma.mp hy
        have ha1 := (Finset.mem_Icc.mp hy1).1
        have hd1 := (Finset.mem_Icc.mp hy2).1
        have hdle := (Finset.mem_Icc.mp hy2).2
        have hprodN : y.1 * y.2 ≤ N := by
          rw [mul_comm]; exact (Nat.le_div_iff_mul_le ha1).mp hdle
        refine ⟨⟨y.1 * y.2, y.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt (mul_pos ha1 hd1), hprodN⟩,
          Nat.mem_divisors.mpr ⟨dvd_mul_left y.2 y.1, (mul_pos ha1 hd1).ne'⟩⟩, ?_⟩
        exact Sigma.ext (Nat.mul_div_cancel y.1 hd1) (by simp)
      · intro x hx
        have hx2 := (Finset.mem_sigma.mp hx).2
        rw [Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hx2)]
    rw [hreidx]
    refine Finset.sum_le_sum fun a ha => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    have ha0 : a ≠ 0 := by have := (Finset.mem_Icc.mp ha).1; omega
    have hd0 : d ≠ 0 := by have := (Finset.mem_Icc.mp hd).1; omega
    have hmul_le := hfmul a d ha0 hd0
    have hΛ0 : 0 ≤ ArithmeticFunction.vonMangoldt d := ArithmeticFunction.vonMangoldt_nonneg
    calc f (a * d) * ArithmeticFunction.vonMangoldt d
        ≤ (f a * f d) * ArithmeticFunction.vonMangoldt d := mul_le_mul_of_nonneg_right hmul_le hΛ0
      _ = f a * (f d * ArithmeticFunction.vonMangoldt d) := by ring
  have hstep3 : (∑ a ∈ Finset.Icc 1 N, f a * ∑ d ∈ Finset.Icc 1 (N / a), f d * ArithmeticFunction.vonMangoldt d) ≤
      M * (N : ℝ) * ∑ a ∈ Finset.Icc 1 N, f a / (a : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha => ?_
    have ha1 := (Finset.mem_Icc.mp ha).1
    have haN := (Finset.mem_Icc.mp ha).2
    have hq1 : 1 ≤ N / a := Nat.div_pos haN ha1
    have hqN : N / a ≤ N := Nat.div_le_self N a
    have hL := hLambda (N / a) hq1 hqN
    have hdiv : ((N / a : ℕ) : ℝ) ≤ (N : ℝ) / (a : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast ha1 : (0 : ℝ) < (a : ℝ))]
      exact_mod_cast Nat.div_mul_le_self N a
    calc f a * (∑ d ∈ Finset.Icc 1 (N / a), f d * ArithmeticFunction.vonMangoldt d)
        ≤ f a * (M * ((N / a : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hL (hf0 a)
      _ ≤ f a * (M * ((N : ℝ) / (a : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiv hM) (hf0 a)
      _ = M * (N : ℝ) * (f a / (a : ℝ)) := by ring
  linarith [hstep1, hstep2, hstep3]

/-! ### Case 2: Bound on #{√X < m ≤ X : bigOmega m ≥ K} using (3/2)^{bigOmega m} -/

private lemma lambda_weighted_three_halves (y : ℕ) (hy : 1 ≤ y) :
    (∑ d ∈ Finset.Icc 1 y, ((3 / 2 : ℝ) ^ (bigOmega d)) * ArithmeticFunction.vonMangoldt d) ≤
      (6 + 4 * Real.log (y : ℝ)) * (y : ℝ) := by
  have hypos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
  have hlog_nn : 0 ≤ Real.log (y : ℝ) := Real.log_nonneg (by exact_mod_cast hy)
  -- Split by prime powers p^j, j = 1 vs j >= 2
  let P1 := (Finset.Icc 1 y).filter Nat.Prime
  let P2 := (Finset.Icc 1 y).filter (fun d => IsPrimePow d ∧ ¬Nat.Prime d)
  have hdisj : Disjoint P1 P2 := Finset.disjoint_left.mpr fun d h1 h2 =>
    (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2
  have hsupp : (∑ d ∈ Finset.Icc 1 y, ((3 / 2 : ℝ) ^ (bigOmega d)) * ArithmeticFunction.vonMangoldt d) =
      (∑ d ∈ P1, ((3 / 2 : ℝ) ^ (bigOmega d)) * ArithmeticFunction.vonMangoldt d) +
      (∑ d ∈ P2, ((3 / 2 : ℝ) ^ (bigOmega d)) * ArithmeticFunction.vonMangoldt d) := by
    rw [← Finset.sum_union hdisj]
    symm
    refine Finset.sum_subset (fun d hd => ?_) (fun d hd hnd => ?_)
    · rcases Finset.mem_union.mp hd with h1 | h2
      · exact (Finset.mem_filter.mp h1).1
      · exact (Finset.mem_filter.mp h2).1
    · have hnpow : ¬IsPrimePow d := by
        intro hpp
        apply hnd
        rw [Finset.mem_union]
        by_cases hp : Nat.Prime d
        · exact Or.inl (Finset.mem_filter.mpr ⟨hd, hp⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨hd, hpp, hp⟩)
      rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnpow, mul_zero]
  have hP1 : (∑ d ∈ P1, ((3 / 2 : ℝ) ^ (bigOmega d)) * ArithmeticFunction.vonMangoldt d) ≤ 3 * (y : ℝ) := by
    have heq : (∑ d ∈ P1, ((3 / 2 : ℝ) ^ (bigOmega d)) * ArithmeticFunction.vonMangoldt d) =
        (3 / 2 : ℝ) * Chebyshev.theta (y : ℝ) := by
      rw [Chebyshev.theta, Nat.floor_natCast, Finset.mul_sum]
      have hfilt : P1 = (Finset.Ioc 0 y).filter Nat.Prime := by
        ext d; simp only [P1, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨by omega, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨by omega, h2⟩, h3⟩⟩
      rw [hfilt]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpp := (Finset.mem_filter.mp hp).2
      rw [bigOmega_prime hpp, pow_one, ArithmeticFunction.vonMangoldt_apply_prime hpp]
    rw [heq]
    have hth := Chebyshev.theta_le_log4_mul_x hypos.le
    have hlog4 : Real.log 4 ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h2 : Real.exp (2 : ℝ) = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h2]; nlinarith [Real.exp_one_gt_d9]
    nlinarith
  -- Bound P2 by splitting p = 2 and p >= 3
  let P2_even := P2.filter (fun d => d.minFac = 2)
  let P2_odd := P2.filter (fun d => d.minFac ≠ 2)
  have hP2_split : (∑ d ∈ P2, ((3 / 2 : ℝ) ^ (bigOmega d)) * ArithmeticFunction.vonMangoldt d) =
      (∑ d ∈ P2_even, ((3 / 2 : ℝ) ^ (bigOmega d)) * ArithmeticFunction.vonMangoldt d) +
      (∑ d ∈ P2_odd, ((3 / 2 : ℝ) ^ (bigOmega d)) * ArithmeticFunction.vonMangoldt d) :=
    (Finset.sum_filter_add_sum_filter_not P2 (fun d => d.minFac = 2) _).symm
  have hP2_even : (∑ d ∈ P2_even, ((3 / 2 : ℝ) ^ (bigOmega d)) * ArithmeticFunction.vonMangoldt d) ≤
      3 * (y : ℝ) := by
    let S2 := (Finset.Icc 2 (Nat.log 2 y)).image (fun j => 2 ^ j)
    have hsub : P2_even ⊆ S2 := by
      intro d hd
      have hdf := Finset.mem_filter.mp hd
      have hd2 := Finset.mem_filter.mp hdf.1
      have hdIcc := Finset.mem_Icc.mp hd2.1
      obtain ⟨p, j, hp, hj, rfl⟩ := (isPrimePow_nat_iff d).mp hd2.2.1
      have hp2 : p = 2 := by
        have hmin := hp.pow_minFac hj.ne'
        rw [hdf.2] at hmin; exact hmin.symm
      subst hp2
      have hj2 : 2 ≤ j := by
        by_contra hlt
        have hj1 : j = 1 := by omega
        subst hj1; exact hd2.2.2 (by simpa using Nat.prime_two)
      have hjlog : j ≤ Nat.log 2 y := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hdIcc.2
      exact Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj2, hjlog⟩, rfl⟩
    have h1 : (∑ d ∈ P2_even, ((3 / 2 : ℝ) ^ (bigOmega d)) * ArithmeticFunction.vonMangoldt d) ≤
        ∑ j ∈ Finset.Icc 2 (Nat.log 2 y), ((3 / 2 : ℝ) ^ j) * Real.log 2 := by
      calc (∑ d ∈ P2_even, ((3 / 2 : ℝ) ^ (bigOmega d)) * ArithmeticFunction.vonMangoldt d)
          ≤ ∑ d ∈ S2, ((3 / 2 : ℝ) ^ (bigOmega d)) * ArithmeticFunction.vonMangoldt d :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
              mul_nonneg (by positivity) ArithmeticFunction.vonMangoldt_nonneg
        _ = ∑ j ∈ Finset.Icc 2 (Nat.log 2 y),
              ((3 / 2 : ℝ) ^ (bigOmega (2 ^ j))) * ArithmeticFunction.vonMangoldt (2 ^ j) := by
            rw [Finset.sum_image]
            intro a _ b _ hab
            exact Nat.pow_right_injective (by decide : 1 < 2) hab
        _ = ∑ j ∈ Finset.Icc 2 (Nat.log 2 y), ((3 / 2 : ℝ) ^ j) * Real.log 2 := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hjpos : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
            rw [bigOmega_pow Nat.prime_two j, ArithmeticFunction.vonMangoldt_apply_pow hjpos,
              ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two, Nat.cast_ofNat]
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hgeom : (∑ j ∈ Finset.Icc 2 (Nat.log 2 y), ((3 / 2 : ℝ) ^ j) * Real.log 2) ≤ 3 * (y : ℝ) := by
      have h2 : (∑ j ∈ Finset.Icc 2 (Nat.log 2 y), ((3 / 2 : ℝ) ^ j) * Real.log 2) ≤
          ∑ j ∈ Finset.range (Nat.log 2 y + 1), (3 / 2 : ℝ) ^ j := by
        calc (∑ j ∈ Finset.Icc 2 (Nat.log 2 y), ((3 / 2 : ℝ) ^ j) * Real.log 2)
            ≤ ∑ j ∈ Finset.Icc 2 (Nat.log 2 y), (3 / 2 : ℝ) ^ j :=
              Finset.sum_le_sum fun j _ => by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) j]
          _ ≤ ∑ j ∈ Finset.range (Nat.log 2 y + 1), (3 / 2 : ℝ) ^ j :=
              Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => Finset.mem_range.mpr (by
                have := (Finset.mem_Icc.mp hj).2; omega)) (fun _ _ _ => by positivity)
      have hgs := geom_sum_mul (3 / 2 : ℝ) (Nat.log 2 y + 1)
      have hpow_le : (3 / 2 : ℝ) ^ (Nat.log 2 y) ≤ (y : ℝ) := by
        calc (3 / 2 : ℝ) ^ (Nat.log 2 y) ≤ (2 : ℝ) ^ (Nat.log 2 y) :=
              pow_le_pow_left₀ (by norm_num) (by norm_num) _
          _ ≤ (y : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hpow_succ : (3 / 2 : ℝ) ^ (Nat.log 2 y + 1) = (3 / 2 : ℝ) * (3 / 2 : ℝ) ^ (Nat.log 2 y) :=
        pow_succ' _ _
      linarith
    exact h1.trans hgeom
  have hP2_odd : (∑ d ∈ P2_odd, ((3 / 2 : ℝ) ^ (bigOmega d)) * ArithmeticFunction.vonMangoldt d) ≤
      4 * Real.log (y : ℝ) * (y : ℝ) := by
    let J := Finset.Icc 2 (Nat.log 2 y)
    have hsub : P2_odd ⊆ J.biUnion (fun j =>
        ((Finset.Icc 3 (⌊(y : ℝ) ^ ((1 : ℝ) / (j : ℝ))⌋₊)).filter Nat.Prime).image (fun p => p ^ j)) := by
      intro d hd
      have hdf := Finset.mem_filter.mp hd
      have hd2 := Finset.mem_filter.mp hdf.1
      have hdIcc := Finset.mem_Icc.mp hd2.1
      obtain ⟨p, j, hp, hj, rfl⟩ := (isPrimePow_nat_iff d).mp hd2.2.1
      have hmin := hp.pow_minFac hj.ne'
      have hp3 : 3 ≤ p := by
        have hne2 : p ≠ 2 := fun h => hdf.2 (by rw [hmin, h])
        have := hp.two_le; omega
      have hj2 : 2 ≤ j := by
        by_contra hlt; have hj1 : j = 1 := by omega
        subst hj1; exact hd2.2.2 (by simpa using hp)
      have hjlog : j ≤ Nat.log 2 y := by
        have h2j : 2 ^ j ≤ y := (Nat.pow_le_pow_left hp.two_le j).trans hdIcc.2
        exact (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr h2j
      have hp_le : p ≤ ⌊(y : ℝ) ^ ((1 : ℝ) / (j : ℝ))⌋₊ := by
        apply Nat.le_floor
        have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
        have h1 : ((p : ℝ) ^ j) ^ ((1 : ℝ) / (j : ℝ)) ≤ (y : ℝ) ^ ((1 : ℝ) / (j : ℝ)) :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast hdIcc.2) (by positivity)
        rw [← Real.rpow_natCast (p : ℝ) j, ← Real.rpow_mul (Nat.cast_nonneg p)] at h1
        have hmul : (j : ℝ) * ((1 : ℝ) / (j : ℝ)) = 1 := by field_simp [hjpos.ne']
        rw [hmul, Real.rpow_one] at h1
        exact h1
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj2, hjlog⟩,
        Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp3, hp_le⟩, hp⟩, rfl⟩⟩
    have hpow_bound : ∀ (p j : ℕ), 3 ≤ p → 2 ≤ j → ((3 / 2 : ℝ) ^ j) ≤ (p : ℝ) ^ (j - 1) := by
      intro p j hp3 hj2
      induction j, hj2 using Nat.le_induction with
      | base =>
        have hp3R : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
        norm_num; linarith
      | succ m hm ih =>
        have hp3R : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
        rw [pow_succ, show m + 1 - 1 = (m - 1) + 1 by omega, pow_succ]
        exact mul_le_mul ih (by linarith) (by positivity) (by positivity)
    have hlayer : ∀ j ∈ J,
        (∑ d ∈ ((Finset.Icc 3 (⌊(y : ℝ) ^ ((1 : ℝ) / (j : ℝ))⌋₊)).filter Nat.Prime).image (fun p => p ^ j),
          ((3 / 2 : ℝ) ^ (bigOmega d)) * ArithmeticFunction.vonMangoldt d) ≤ 2 * (y : ℝ) := by
      intro j hj
      have hj2 := (Finset.mem_Icc.mp hj).1
      have hjpos : 0 < j := by omega
      rw [Finset.sum_image (fun a _ b _ hab => Nat.pow_left_injective hjpos.ne' hab)]
      set u : ℝ := (y : ℝ) ^ ((1 : ℝ) / (j : ℝ))
      have hu_nn : 0 ≤ u := by positivity
      have h1 : (∑ p ∈ (Finset.Icc 3 ⌊u⌋₊).filter Nat.Prime,
            ((3 / 2 : ℝ) ^ (bigOmega (p ^ j))) * ArithmeticFunction.vonMangoldt (p ^ j)) ≤
          u ^ (j - 1) * Chebyshev.theta u := by
        have hth_ge : (∑ p ∈ (Finset.Icc 3 ⌊u⌋₊).filter Nat.Prime, Real.log (p : ℝ)) ≤ Chebyshev.theta u := by
          rw [Chebyshev.theta]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun p hp _ =>
            Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le))
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp ⊢
          exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
        calc (∑ p ∈ (Finset.Icc 3 ⌊u⌋₊).filter Nat.Prime,
              ((3 / 2 : ℝ) ^ (bigOmega (p ^ j))) * ArithmeticFunction.vonMangoldt (p ^ j))
            ≤ ∑ p ∈ (Finset.Icc 3 ⌊u⌋₊).filter Nat.Prime, u ^ (j - 1) * Real.log (p : ℝ) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hpf := Finset.mem_filter.mp hp
              have hpIcc := Finset.mem_Icc.mp hpf.1
              have hpp := hpf.2
              rw [bigOmega_pow hpp j, ArithmeticFunction.vonMangoldt_apply_pow hjpos.ne',
                ArithmeticFunction.vonMangoldt_apply_prime hpp]
              have hp_le_u : (p : ℝ) ≤ u :=
                (by exact_mod_cast hpIcc.2 : (p : ℝ) ≤ (⌊u⌋₊ : ℝ)).trans (Nat.floor_le hu_nn)
              have hpb := (hpow_bound p j hpIcc.1 hj2).trans (pow_le_pow_left₀ (Nat.cast_nonneg p) hp_le_u (j - 1))
              exact mul_le_mul_of_nonneg_right hpb (Real.log_nonneg (by exact_mod_cast hpp.one_lt.le))
          _ = u ^ (j - 1) * ∑ p ∈ (Finset.Icc 3 ⌊u⌋₊).filter Nat.Prime, Real.log (p : ℝ) := by
              rw [← Finset.mul_sum]
          _ ≤ u ^ (j - 1) * Chebyshev.theta u := mul_le_mul_of_nonneg_left hth_ge (by positivity)
      have hth_u := Chebyshev.theta_le_log4_mul_x hu_nn
      have hlog4 : Real.log 4 ≤ 2 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have h2 : Real.exp (2 : ℝ) = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h2]; nlinarith [Real.exp_one_gt_d9]
      have hu_pow : u ^ (j - 1) * u = (y : ℝ) := by
        rw [← pow_succ, show j - 1 + 1 = j by omega]
        dsimp [u]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hypos.le]
        have hmul : (1 : ℝ) / (j : ℝ) * (j : ℝ) = 1 := by
          field_simp [(show (j : ℝ) ≠ 0 by exact_mod_cast hjpos.ne')]
        rw [hmul, Real.rpow_one]
      calc _ ≤ u ^ (j - 1) * Chebyshev.theta u := h1
        _ ≤ u ^ (j - 1) * (2 * u) := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
        _ = 2 * (u ^ (j - 1) * u) := by ring
        _ = 2 * (y : ℝ) := by rw [hu_pow]
    have hcardJ : (J.card : ℝ) ≤ 2 * Real.log (y : ℝ) := by
      have hc : J.card ≤ Nat.log 2 y := by dsimp [J]; rw [Nat.card_Icc]; omega
      have h2pow : (2 : ℝ) ^ (Nat.log 2 y) ≤ (y : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hlog_le : (Nat.log 2 y : ℝ) * Real.log 2 ≤ Real.log (y : ℝ) := by
        have h := Real.log_le_log (by positivity) h2pow
        rwa [Real.log_pow] at h
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hcR : (J.card : ℝ) ≤ (Nat.log 2 y : ℝ) := by exact_mod_cast hc
      nlinarith
    have hbiUnion_le : ∀ (S : Finset ℕ) (t : ℕ → Finset ℕ) (g : ℕ → ℝ),
        (∀ x, 0 ≤ g x) → (∑ d ∈ S.biUnion t, g d) ≤ ∑ j ∈ S, ∑ d ∈ t j, g d := by
      intro S t g hg
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have hu := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := g)
        have hi : 0 ≤ ∑ d ∈ t a ∩ s.biUnion t, g d := Finset.sum_nonneg fun x _ => hg x
        linarith
    calc (∑ d ∈ P2_odd, ((3 / 2 : ℝ) ^ (bigOmega d)) * ArithmeticFunction.vonMangoldt d)
        ≤ ∑ d ∈ J.biUnion _, ((3 / 2 : ℝ) ^ (bigOmega d)) * ArithmeticFunction.vonMangoldt d :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
            mul_nonneg (by positivity) ArithmeticFunction.vonMangoldt_nonneg
      _ ≤ ∑ j ∈ J, ∑ d ∈ ((Finset.Icc 3 ⌊(y : ℝ) ^ ((1 : ℝ) / (j : ℝ))⌋₊).filter Nat.Prime).image (fun p => p ^ j),
            ((3 / 2 : ℝ) ^ (bigOmega d)) * ArithmeticFunction.vonMangoldt d :=
          hbiUnion_le J _ _ (fun _ => mul_nonneg (by positivity) ArithmeticFunction.vonMangoldt_nonneg)
      _ ≤ ∑ _j ∈ J, (2 * (y : ℝ)) := Finset.sum_le_sum hlayer
      _ = (J.card : ℝ) * (2 * (y : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * Real.log (y : ℝ)) * (2 * (y : ℝ)) := mul_le_mul_of_nonneg_right hcardJ (by positivity)
      _ = 4 * Real.log (y : ℝ) * (y : ℝ) := by ring
  linarith [hsupp, hP1, hP2_split, hP2_even, hP2_odd]

lemma exists_sum_three_halves_bigOmega :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 16 ≤ X →
      (∑ m ∈ Finset.Ioc (Nat.sqrt X) X, (3 / 2 : ℝ) ^ (bigOmega m)) ≤
        C * (X : ℝ) * (Real.log (X : ℝ)) ^ 3 := by
  obtain ⟨C_M, hCM0, hM⟩ := exists_mertens_recip_upper
  let C : ℝ := 80 * Real.exp (3 * C_M)
  refine ⟨C, by dsimp [C]; positivity, fun X hX => ?_⟩
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by
    rw [Real.le_log_iff_exp_le hXpos]
    have : (16 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    linarith [Real.exp_one_lt_d9]
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  let f : ℕ → ℝ := fun m => (3 / 2 : ℝ) ^ (bigOmega m)
  have hf0 : ∀ m, 0 ≤ f m := fun m => by dsimp [f]; positivity
  have hfmul : ∀ a b : ℕ, a ≠ 0 → b ≠ 0 → f (a * b) ≤ f a * f b := fun a b ha hb => by
    dsimp [f]; rw [bigOmega_mul ha hb, pow_add]
  have hsum_log := sum_log_mul_le_of_submult hf0 hfmul (N := X) (M := 6 + 4 * Real.log (X : ℝ))
    (by positivity) (fun y hy1 hyX => by
      have h := lambda_weighted_three_halves y hy1
      have hly : Real.log (y : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log (by exact_mod_cast hy1) (by exact_mod_cast hyX)
      nlinarith [show (0 : ℝ) ≤ (y : ℝ) from Nat.cast_nonneg y])
  have heuler := euler_sum_le_prod_comp_mult hf0 (by dsimp [f]; rw [bigOmega_one, pow_zero]) hfmul X (by omega)
  have hprod_le : (∏ p ∈ (Finset.Icc 2 X).filter Nat.Prime,
        ∑ j ∈ Finset.range (Nat.log 2 X + 1), f (p ^ j) / ((p : ℝ) ^ j)) ≤
      4 * Real.exp (3 * C_M) * (Real.log (X : ℝ)) ^ 3 := by
    have hterm : ∀ p ∈ (Finset.Icc 2 X).filter Nat.Prime,
        (∑ j ∈ Finset.range (Nat.log 2 X + 1), f (p ^ j) / ((p : ℝ) ^ j)) ≤
          if p = 2 then 4 else Real.exp (3 / (p : ℝ)) := by
      intro p hp
      have hpp := (Finset.mem_filter.mp hp).2
      have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
      have hrew : (∑ j ∈ Finset.range (Nat.log 2 X + 1), f (p ^ j) / ((p : ℝ) ^ j)) =
          ∑ j ∈ Finset.range (Nat.log 2 X + 1), ((3 / 2 : ℝ) / (p : ℝ)) ^ j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp [f]; rw [bigOmega_pow hpp j, ← div_pow]
      rw [hrew]
      have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
      have hr_lt : (3 / 2 : ℝ) / (p : ℝ) < 1 := by
        rw [div_lt_one hp0]; linarith
      have hr_nn : 0 ≤ (3 / 2 : ℝ) / (p : ℝ) := by positivity
      have hgs : (∑ j ∈ Finset.range (Nat.log 2 X + 1), ((3 / 2 : ℝ) / (p : ℝ)) ^ j) ≤
          (1 - (3 / 2 : ℝ) / (p : ℝ))⁻¹ := by
        have h1 := geom_sum_mul ((3 / 2 : ℝ) / (p : ℝ)) (Nat.log 2 X + 1)
        have hden : 0 < 1 - (3 / 2 : ℝ) / (p : ℝ) := by linarith
        rw [← one_div, le_div_iff₀ hden]
        have hpow_nn : 0 ≤ ((3 / 2 : ℝ) / (p : ℝ)) ^ (Nat.log 2 X + 1) := pow_nonneg hr_nn _
        linarith
      by_cases hp2 : p = 2
      · rw [ite_eq_left hp2]
        subst hp2
        norm_num at hgs ⊢
        exact hgs
      · rw [ite_eq_right hp2]
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by have := hpp.two_le; omega : 3 ≤ p)
        have h1 : (1 - (3 / 2 : ℝ) / (p : ℝ))⁻¹ ≤ 1 + 3 / (p : ℝ) := by
          have hden : 0 < 1 - (3 / 2 : ℝ) / (p : ℝ) := by linarith
          rw [inv_le_iff_one_le_mul₀ hden, mul_comm]
          have hident : (1 - (3 / 2 : ℝ) / (p : ℝ)) * (1 + 3 / (p : ℝ)) =
              1 + (3 * (p : ℝ) - 9) / (2 * (p : ℝ) ^ 2) := by
            field_simp [hp0.ne']; ring
          rw [hident]
          have : 0 ≤ (3 * (p : ℝ) - 9) / (2 * (p : ℝ) ^ 2) := div_nonneg (by linarith) (by positivity)
          linarith
        exact hgs.trans (h1.trans (by linarith [Real.add_one_le_exp (3 / (p : ℝ))]))
    have h2mem : 2 ∈ (Finset.Icc 2 X).filter Nat.Prime := by
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨le_rfl, by omega⟩, Nat.prime_two⟩
    have hprod1 := prod_le_prod_real ((Finset.Icc 2 X).filter Nat.Prime) _ _
      (fun p _ => Finset.sum_nonneg fun _ _ => by positivity) hterm
    have hprod2 : (∏ p ∈ (Finset.Icc 2 X).filter Nat.Prime, if p = 2 then (4 : ℝ) else Real.exp (3 / (p : ℝ))) =
        4 * Real.exp (∑ p ∈ ((Finset.Icc 2 X).filter Nat.Prime).erase 2, 3 / (p : ℝ)) := by
      rw [← Finset.mul_prod_erase _ _ h2mem, ite_eq_left rfl, Real.exp_sum]
      congr 1
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [ite_eq_right (Finset.mem_erase.mp hp).1]
    have hsum_er : (∑ p ∈ ((Finset.Icc 2 X).filter Nat.Prime).erase 2, 3 / (p : ℝ)) ≤
        3 * (Real.log (Real.log (X : ℝ)) + C_M) := by
      have h1 : (∑ p ∈ ((Finset.Icc 2 X).filter Nat.Prime).erase 2, 3 / (p : ℝ)) ≤
          ∑ p ∈ (Finset.Icc 2 X).filter Nat.Prime, 3 / (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset 2 _) (fun _ _ _ => by positivity)
      have h2 : (∑ p ∈ (Finset.Icc 2 X).filter Nat.Prime, 3 / (p : ℝ)) =
          3 * ∑ p ∈ (Finset.Icc 2 X).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
      linarith [h1, h2, hM X (by omega)]
    have hexp_b : Real.exp (∑ p ∈ ((Finset.Icc 2 X).filter Nat.Prime).erase 2, 3 / (p : ℝ)) ≤
        Real.exp (3 * C_M) * (Real.log (X : ℝ)) ^ 3 := by
      have h1 := Real.exp_le_exp.mpr hsum_er
      have h2 : Real.exp (3 * (Real.log (Real.log (X : ℝ)) + C_M)) =
          Real.exp (3 * C_M) * (Real.log (X : ℝ)) ^ 3 := by
        rw [mul_add, Real.exp_add, mul_comm (3 : ℝ) (Real.log (Real.log (X : ℝ))),
          Real.exp_mul, Real.exp_log hlogX_pos, mul_comm]
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      linarith
    calc _ ≤ 4 * Real.exp (∑ p ∈ ((Finset.Icc 2 X).filter Nat.Prime).erase 2, 3 / (p : ℝ)) := by
          rw [← hprod2]; exact hprod1
      _ ≤ 4 * (Real.exp (3 * C_M) * (Real.log (X : ℝ)) ^ 3) := by linarith
      _ = 4 * Real.exp (3 * C_M) * (Real.log (X : ℝ)) ^ 3 := by ring
  -- Lower bound log m >= (1/2) log X for m > sqrt X
  have hhalf_log : (1 / 2 : ℝ) * Real.log (X : ℝ) * (∑ m ∈ Finset.Ioc (Nat.sqrt X) X, f m) ≤
      ∑ m ∈ Finset.Icc 1 X, f m * Real.log (m : ℝ) := by
    rw [Finset.mul_sum]
    have hsub : Finset.Ioc (Nat.sqrt X) X ⊆ Finset.Icc 1 X := by
      intro m hm; simp only [Finset.mem_Ioc, Finset.mem_Icc] at hm ⊢; omega
    calc (∑ m ∈ Finset.Ioc (Nat.sqrt X) X, (1 / 2 : ℝ) * Real.log (X : ℝ) * f m)
        ≤ ∑ m ∈ Finset.Ioc (Nat.sqrt X) X, f m * Real.log (m : ℝ) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hmgt : Nat.sqrt X < m := (Finset.mem_Ioc.mp hm).1
          have hsqrt_lt : Real.sqrt (X : ℝ) < (m : ℝ) := by
            have h1 : X < m ^ 2 := by
              have : Nat.sqrt X + 1 ≤ m := hmgt
              have h2 := Nat.lt_succ_sqrt X
              nlinarith
            have h1R : (X : ℝ) < (m : ℝ) ^ 2 := by exact_mod_cast h1
            have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
            rw [Real.sqrt_lt' hmpos]
            exact h1R
          have hlogm : (1 / 2 : ℝ) * Real.log (X : ℝ) ≤ Real.log (m : ℝ) := by
            have h1 := Real.log_le_log (Real.sqrt_pos.mpr hXpos) hsqrt_lt.le
            rw [Real.log_sqrt hXpos.le] at h1
            linarith
          nlinarith [hf0 m]
      _ ≤ ∑ m ∈ Finset.Icc 1 X, f m * Real.log (m : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun m hm _ =>
            mul_nonneg (hf0 m) (Real.log_nonneg (by exact_mod_cast (Finset.mem_Icc.mp hm).1))
  have hsum_final : ∑ m ∈ Finset.Icc 1 X, f m * Real.log (m : ℝ) ≤
      (10 * Real.log (X : ℝ)) * (X : ℝ) * (4 * Real.exp (3 * C_M) * (Real.log (X : ℝ)) ^ 3) := by
    have hM10 : 6 + 4 * Real.log (X : ℝ) ≤ 10 * Real.log (X : ℝ) := by linarith
    have h1 := heuler.trans hprod_le
    calc ∑ m ∈ Finset.Icc 1 X, f m * Real.log (m : ℝ)
        ≤ (6 + 4 * Real.log (X : ℝ)) * (X : ℝ) * ∑ a ∈ Finset.Icc 1 X, f a / (a : ℝ) := hsum_log
      _ ≤ (10 * Real.log (X : ℝ)) * (X : ℝ) * (4 * Real.exp (3 * C_M) * (Real.log (X : ℝ)) ^ 3) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_right hM10 hXpos.le
          · exact h1
          · exact Finset.sum_nonneg fun a _ => div_nonneg (hf0 a) (Nat.cast_nonneg a)
          · positivity
  have hdiv : (1 / 2 : ℝ) * Real.log (X : ℝ) * (∑ m ∈ Finset.Ioc (Nat.sqrt X) X, f m) ≤
      (1 / 2 : ℝ) * Real.log (X : ℝ) * (C * (X : ℝ) * (Real.log (X : ℝ)) ^ 3) := by
    have heq : (10 * Real.log (X : ℝ)) * (X : ℝ) * (4 * Real.exp (3 * C_M) * (Real.log (X : ℝ)) ^ 3) =
        (1 / 2 : ℝ) * Real.log (X : ℝ) * (C * (X : ℝ) * (Real.log (X : ℝ)) ^ 3) := by
      dsimp [C]; ring
    linarith [hhalf_log, hsum_final, heq]
  exact le_of_mul_le_mul_left hdiv (by positivity)

lemma chebyshev_psi_le_eight_mul (y : ℕ) (hy : 1 ≤ y) :
    (∑ d ∈ Finset.Icc 1 y, ArithmeticFunction.vonMangoldt d) ≤ 8 * (y : ℝ) := by
  by_cases hy1 : y = 1
  · subst hy1
    simp [ArithmeticFunction.vonMangoldt_apply_one]
  · have hy2 : 2 ≤ y := by omega
    have hypos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
    have hdiff := (Conjectures.Goldbach.ExplicitPsiSubTheta (y : ℝ) (by exact_mod_cast hy2)).2
    dsimp only at hdiff
    rw [Nat.floor_natCast] at hdiff
    have hth_eq : (∑ p ∈ (Finset.Icc 1 y).filter Nat.Prime, Real.log (p : ℝ)) = Chebyshev.theta (y : ℝ) := by
      rw [Chebyshev.theta, Nat.floor_natCast]
      have hset : (Finset.Icc 1 y).filter Nat.Prime = (Finset.Ioc 0 y).filter Nat.Prime := by
        ext d; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨by omega, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨by omega, h2⟩, h3⟩⟩
      rw [hset]
    have hth_le := Chebyshev.theta_le_log4_mul_x hypos.le
    have hlog4 : Real.log 4 ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h2 : Real.exp (2 : ℝ) = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h2]; nlinarith [Real.exp_one_gt_d9]
    have hsqrt_le : Real.sqrt (y : ℝ) ≤ (y : ℝ) := by
      rw [Real.sqrt_le_left hypos.le]
      have : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
      nlinarith
    have hcbrt_log : (y : ℝ) ^ (1 / 3 : ℝ) * Real.log (y : ℝ) ≤ (3 / 2 : ℝ) * (y : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hypos (2 / 3 : ℝ))
      rw [Real.log_rpow hypos] at h1
      have hlog_le : Real.log (y : ℝ) ≤ (3 / 2 : ℝ) * (y : ℝ) ^ (2 / 3 : ℝ) := by linarith
      have hpow : (y : ℝ) ^ (1 / 3 : ℝ) * (y : ℝ) ^ (2 / 3 : ℝ) = (y : ℝ) := by
        rw [← Real.rpow_add hypos]; norm_num
      calc (y : ℝ) ^ (1 / 3 : ℝ) * Real.log (y : ℝ)
          ≤ (y : ℝ) ^ (1 / 3 : ℝ) * ((3 / 2 : ℝ) * (y : ℝ) ^ (2 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ = (3 / 2 : ℝ) * ((y : ℝ) ^ (1 / 3 : ℝ) * (y : ℝ) ^ (2 / 3 : ℝ)) := by ring
        _ = (3 / 2 : ℝ) * (y : ℝ) := by rw [hpow]
    nlinarith [hth_eq, hth_le, hlog4, hsqrt_le, hcbrt_log, Real.sqrt_nonneg (y : ℝ)]

/-! ### Case 1/3c: Bound on ∑_{q ∈ Ioc M N} α^{bigOmega q} for 0 < α ≤ 1/2 -/

lemma sum_alpha_bigOmega_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N M : ℕ), 16 ≤ N → 2 ≤ M → M ≤ N →
      (∑ q ∈ Finset.Ioc M N, α ^ (bigOmega q)) ≤
        C * ((N : ℝ) / Real.log (M : ℝ)) * (Real.log (N : ℝ)) ^ α := by
  obtain ⟨C_M, hCM0, hM⟩ := exists_mertens_recip_upper
  let C : ℝ := 16 * Real.exp (α * (C_M + 2))
  refine ⟨C, by dsimp [C]; positivity, fun N M hN hM2 hMN => ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  let f : ℕ → ℝ := fun q => α ^ (bigOmega q)
  have hf0 : ∀ q, 0 ≤ f q := fun q => by dsimp [f]; positivity
  have hfmul : ∀ a b : ℕ, a ≠ 0 → b ≠ 0 → f (a * b) ≤ f a * f b := fun a b ha hb => by
    dsimp [f]; rw [bigOmega_mul ha hb, pow_add]
  have hLambda : ∀ y : ℕ, 1 ≤ y → y ≤ N →
      (∑ d ∈ Finset.Icc 1 y, f d * ArithmeticFunction.vonMangoldt d) ≤ 8 * (y : ℝ) := by
    intro y hy1 _
    have h1 : (∑ d ∈ Finset.Icc 1 y, f d * ArithmeticFunction.vonMangoldt d) ≤
        ∑ d ∈ Finset.Icc 1 y, ArithmeticFunction.vonMangoldt d := by
      refine Finset.sum_le_sum fun d _ => ?_
      have hf_le1 : f d ≤ 1 := pow_le_one₀ hα0.le (by linarith)
      nlinarith [ArithmeticFunction.vonMangoldt_nonneg (n := d)]
    exact h1.trans (chebyshev_psi_le_eight_mul y hy1)
  have hsum_log := sum_log_mul_le_of_submult hf0 hfmul (N := N) (M := 8) (by norm_num) hLambda
  have heuler := euler_sum_le_prod_comp_mult hf0 (by dsimp [f]; rw [bigOmega_one, pow_zero]) hfmul N (by omega)
  have hprod_le : (∏ p ∈ (Finset.Icc 2 N).filter Nat.Prime,
        ∑ j ∈ Finset.range (Nat.log 2 N + 1), f (p ^ j) / ((p : ℝ) ^ j)) ≤
      2 * Real.exp (α * (C_M + 2)) * (Real.log (N : ℝ)) ^ α := by
    have hterm : ∀ p ∈ (Finset.Icc 2 N).filter Nat.Prime,
        (∑ j ∈ Finset.range (Nat.log 2 N + 1), f (p ^ j) / ((p : ℝ) ^ j)) ≤
          Real.exp (α / ((p : ℝ) - 1)) := by
      intro p hp
      have hpp := (Finset.mem_filter.mp hp).2
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
      have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
      have hrew : (∑ j ∈ Finset.range (Nat.log 2 N + 1), f (p ^ j) / ((p : ℝ) ^ j)) =
          ∑ j ∈ Finset.range (Nat.log 2 N + 1), (α / (p : ℝ)) ^ j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp [f]; rw [bigOmega_pow hpp j, div_pow]
      rw [hrew]
      have hr_lt : α / (p : ℝ) < 1 := by rw [div_lt_one hp0]; linarith
      have hden : 0 < 1 - α / (p : ℝ) := by linarith
      have hgs : (∑ j ∈ Finset.range (Nat.log 2 N + 1), (α / (p : ℝ)) ^ j) ≤ (1 - α / (p : ℝ))⁻¹ := by
        have h1 := geom_sum_mul (α / (p : ℝ)) (Nat.log 2 N + 1)
        rw [← one_div, le_div_iff₀ hden]
        have hpow_nn : 0 ≤ (α / (p : ℝ)) ^ (Nat.log 2 N + 1) := by positivity
        linarith
      have h1 : (1 - α / (p : ℝ))⁻¹ ≤ 1 + α / ((p : ℝ) - 1) := by
        rw [inv_le_iff_one_le_mul₀ hden, mul_comm]
        have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
        have hident : (1 - α / (p : ℝ)) * (1 + α / ((p : ℝ) - 1)) =
            1 + α * (1 - α) / ((p : ℝ) * ((p : ℝ) - 1)) := by
          field_simp [hp0.ne', hpm1]; ring
        rw [hident]
        have : 0 ≤ α * (1 - α) / ((p : ℝ) * ((p : ℝ) - 1)) := div_nonneg (by nlinarith) (by nlinarith)
        linarith
      exact hgs.trans (h1.trans (by linarith [Real.add_one_le_exp (α / ((p : ℝ) - 1))]))
    have hprod1 := prod_le_prod_real ((Finset.Icc 2 N).filter Nat.Prime) _ _
      (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) hterm
    rw [← Real.exp_sum] at hprod1
    have hsum_exp : (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, α / ((p : ℝ) - 1)) ≤
        α * (Real.log (Real.log (N : ℝ)) + (C_M + 2)) := by
      have heq : (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, α / ((p : ℝ) - 1)) =
          α * ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
      rw [heq]
      have h1 : (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1)) ≤
          Real.log (Real.log (N : ℝ)) + (C_M + 2) := by
        linarith [sum_recip_prime_sub_one_le N, hM N (by omega)]
      exact mul_le_mul_of_nonneg_left h1 hα0.le
    have hexp_eq : Real.exp (α * (Real.log (Real.log (N : ℝ)) + (C_M + 2))) =
        Real.exp (α * (C_M + 2)) * (Real.log (N : ℝ)) ^ α := by
      rw [mul_add, Real.exp_add, mul_comm α (Real.log (Real.log (N : ℝ))),
        Real.exp_mul, Real.exp_log hlogN_pos, mul_comm]
    have h2 : Real.exp (α * (C_M + 2)) * (Real.log (N : ℝ)) ^ α ≤
        2 * Real.exp (α * (C_M + 2)) * (Real.log (N : ℝ)) ^ α := by
      have : 0 ≤ Real.exp (α * (C_M + 2)) * (Real.log (N : ℝ)) ^ α := by positivity
      linarith
    exact hprod1.trans ((Real.exp_le_exp.mpr hsum_exp).trans (by rw [hexp_eq]; exact h2))
  have hlogM_mul : Real.log (M : ℝ) * (∑ q ∈ Finset.Ioc M N, f q) ≤
      ∑ q ∈ Finset.Icc 1 N, f q * Real.log (q : ℝ) := by
    rw [Finset.mul_sum]
    have hsub : Finset.Ioc M N ⊆ Finset.Icc 1 N := by
      intro q hq; simp only [Finset.mem_Ioc, Finset.mem_Icc] at hq ⊢; omega
    calc (∑ q ∈ Finset.Ioc M N, Real.log (M : ℝ) * f q)
        ≤ ∑ q ∈ Finset.Ioc M N, f q * Real.log (q : ℝ) := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hqM : M < q := (Finset.mem_Ioc.mp hq).1
          have hlogq : Real.log (M : ℝ) ≤ Real.log (q : ℝ) :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < M)) (by exact_mod_cast hqM.le)
          nlinarith [hf0 q]
      _ ≤ ∑ q ∈ Finset.Icc 1 N, f q * Real.log (q : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ =>
            mul_nonneg (hf0 q) (Real.log_nonneg (by exact_mod_cast (Finset.mem_Icc.mp hq).1))
  have hcomb : Real.log (M : ℝ) * (∑ q ∈ Finset.Ioc M N, f q) ≤
      C * (N : ℝ) * (Real.log (N : ℝ)) ^ α := by
    have h1 := hlogM_mul.trans (hsum_log.trans (mul_le_mul_of_nonneg_left (heuler.trans hprod_le) (by positivity)))
    have heq : 8 * (N : ℝ) * (2 * Real.exp (α * (C_M + 2)) * (Real.log (N : ℝ)) ^ α) =
        C * (N : ℝ) * (Real.log (N : ℝ)) ^ α := by dsimp [C]; ring
    linarith
  have hfinal : ∑ q ∈ Finset.Ioc M N, f q ≤ C * ((N : ℝ) / Real.log (M : ℝ)) * (Real.log (N : ℝ)) ^ α := by
    rw [show C * ((N : ℝ) / Real.log (M : ℝ)) * (Real.log (N : ℝ)) ^ α =
      (C * (N : ℝ) * (Real.log (N : ℝ)) ^ α) / Real.log (M : ℝ) by ring]
    rw [le_div_iff₀ hlogM_pos]
    linarith
  exact hfinal

/-! ### Case 3d: Strongly multiplicative upper bound for w p ∈ [1, B0] -/

lemma sum_strongly_mult_le {w : ℕ → ℝ} {B0 : ℝ} (hB0 : 1 ≤ B0)
    (hw1 : ∀ p, 1 ≤ w p) (hwB : ∀ p, w p ≤ B0) (N : ℕ) (hN : 16 ≤ N) :
    (∑ n ∈ Finset.Ioc (Nat.sqrt N) N, ∏ p ∈ n.primeFactors, w p) ≤
      (16 * B0 * (N : ℝ) / Real.log (N : ℝ)) *
        Real.exp (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, w p / ((p : ℝ) - 1)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  let f : ℕ → ℝ := fun n => ∏ p ∈ n.primeFactors, w p
  have hf0 : ∀ n, 0 ≤ f n := fun n => Finset.prod_nonneg fun p _ => le_trans zero_le_one (hw1 p)
  have hf1 : f 1 = 1 := by simp [f]
  have hfmul : ∀ a b : ℕ, a ≠ 0 → b ≠ 0 → f (a * b) ≤ f a * f b := by
    intro a b ha hb
    dsimp [f]
    rw [Nat.primeFactors_mul ha hb]
    have h1 : (∏ p ∈ a.primeFactors ∪ b.primeFactors, w p) *
        (∏ p ∈ a.primeFactors ∩ b.primeFactors, w p) =
        (∏ p ∈ a.primeFactors, w p) * (∏ p ∈ b.primeFactors, w p) :=
      Finset.prod_union_inter
    have hinter_ge1 : 1 ≤ ∏ p ∈ a.primeFactors ∩ b.primeFactors, w p := by
      clear h1
      induction (a.primeFactors ∩ b.primeFactors) using Finset.induction_on with
      | empty => simp
      | insert p s hp ih =>
        rw [Finset.prod_insert hp]
        nlinarith [hw1 p]
    have hu_nn : 0 ≤ ∏ p ∈ a.primeFactors ∪ b.primeFactors, w p :=
      Finset.prod_nonneg fun p _ => le_trans zero_le_one (hw1 p)
    nlinarith
  have hf_prime_pow : ∀ (p j : ℕ), Nat.Prime p → 1 ≤ j → f (p ^ j) = w p := by
    intro p j hp hj
    dsimp [f]
    rw [Nat.primeFactors_pow p (by omega), hp.primeFactors, Finset.prod_singleton]
  have hLambda : ∀ y : ℕ, 1 ≤ y → y ≤ N →
      (∑ d ∈ Finset.Icc 1 y, f d * ArithmeticFunction.vonMangoldt d) ≤ 8 * B0 * (y : ℝ) := by
    intro y hy1 _
    have h1 : (∑ d ∈ Finset.Icc 1 y, f d * ArithmeticFunction.vonMangoldt d) ≤
        B0 * ∑ d ∈ Finset.Icc 1 y, ArithmeticFunction.vonMangoldt d := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun d _ => ?_
      by_cases hpp : IsPrimePow d
      · obtain ⟨p, j, hp, hj, rfl⟩ := (isPrimePow_nat_iff d).mp hpp
        rw [hf_prime_pow p j hp hj]
        exact mul_le_mul_of_nonneg_right (hwB p) ArithmeticFunction.vonMangoldt_nonneg
      · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp, mul_zero, mul_zero]
    have h2 := chebyshev_psi_le_eight_mul y hy1
    nlinarith
  have hsum_log := sum_log_mul_le_of_submult hf0 hfmul (N := N) (M := 8 * B0) (by positivity) hLambda
  have heuler := euler_sum_le_prod_comp_mult hf0 hf1 hfmul N (by omega)
  have hprod_le : (∏ p ∈ (Finset.Icc 2 N).filter Nat.Prime,
        ∑ j ∈ Finset.range (Nat.log 2 N + 1), f (p ^ j) / ((p : ℝ) ^ j)) ≤
      Real.exp (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, w p / ((p : ℝ) - 1)) := by
    rw [Real.exp_sum]
    refine prod_le_prod_real ((Finset.Icc 2 N).filter Nat.Prime) _ _
      (fun _ _ => Finset.sum_nonneg fun _ _ => div_nonneg (hf0 _) (by positivity)) fun p hp => ?_
    have hpp := (Finset.mem_filter.mp hp).2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
    have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
    have hsplit : (∑ j ∈ Finset.range (Nat.log 2 N + 1), f (p ^ j) / ((p : ℝ) ^ j)) =
        1 + w p * ∑ j ∈ Finset.range (Nat.log 2 N), (1 / (p : ℝ)) ^ (j + 1) := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, div_one, hf1, add_comm (1 : ℝ)]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hf_prime_pow p (j + 1) hpp (Nat.succ_pos j), one_div_pow]
      ring
    rw [hsplit]
    have hgeom : (∑ j ∈ Finset.range (Nat.log 2 N), (1 / (p : ℝ)) ^ (j + 1)) ≤ 1 / ((p : ℝ) - 1) := by
      have h1 : (∑ j ∈ Finset.range (Nat.log 2 N), (1 / (p : ℝ)) ^ (j + 1)) =
          (1 / (p : ℝ)) * ∑ j ∈ Finset.range (Nat.log 2 N), (1 / (p : ℝ)) ^ j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [pow_succ']
      rw [h1]
      have hgs := geom_sum_mul (1 / (p : ℝ)) (Nat.log 2 N)
      have hden : 0 < 1 - 1 / (p : ℝ) := by
        have : 1 / (p : ℝ) ≤ 1 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp2
        linarith
      have hbound : (∑ j ∈ Finset.range (Nat.log 2 N), (1 / (p : ℝ)) ^ j) ≤ (1 - 1 / (p : ℝ))⁻¹ := by
        rw [← one_div, le_div_iff₀ hden]
        have hpow_nn : 0 ≤ (1 / (p : ℝ)) ^ (Nat.log 2 N) := by positivity
        linarith
      have heq : (1 / (p : ℝ)) * (1 - 1 / (p : ℝ))⁻¹ = 1 / ((p : ℝ) - 1) := by
        field_simp [hp0.ne', (show (p : ℝ) - 1 ≠ 0 by linarith), hden.ne']
      calc (1 / (p : ℝ)) * ∑ j ∈ Finset.range (Nat.log 2 N), (1 / (p : ℝ)) ^ j
          ≤ (1 / (p : ℝ)) * (1 - 1 / (p : ℝ))⁻¹ := mul_le_mul_of_nonneg_left hbound (by positivity)
        _ = 1 / ((p : ℝ) - 1) := heq
    have hlin : 1 + w p * (∑ j ∈ Finset.range (Nat.log 2 N), (1 / (p : ℝ)) ^ (j + 1)) ≤
        1 + w p / ((p : ℝ) - 1) := by
      have hmul := mul_le_mul_of_nonneg_left hgeom (le_trans zero_le_one (hw1 p))
      rw [mul_one_div] at hmul
      linarith
    exact hlin.trans (by linarith [Real.add_one_le_exp (w p / ((p : ℝ) - 1))])
  have hhalf_log : (1 / 2 : ℝ) * Real.log (N : ℝ) * (∑ n ∈ Finset.Ioc (Nat.sqrt N) N, f n) ≤
      ∑ n ∈ Finset.Icc 1 N, f n * Real.log (n : ℝ) := by
    rw [Finset.mul_sum]
    have hsub : Finset.Ioc (Nat.sqrt N) N ⊆ Finset.Icc 1 N := by
      intro m hm; simp only [Finset.mem_Ioc, Finset.mem_Icc] at hm ⊢; omega
    calc (∑ m ∈ Finset.Ioc (Nat.sqrt N) N, (1 / 2 : ℝ) * Real.log (N : ℝ) * f m)
        ≤ ∑ m ∈ Finset.Ioc (Nat.sqrt N) N, f m * Real.log (m : ℝ) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hmgt : Nat.sqrt N < m := (Finset.mem_Ioc.mp hm).1
          have hsqrt_lt : Real.sqrt (N : ℝ) < (m : ℝ) := by
            have h1 : N < m ^ 2 := by
              have : Nat.sqrt N + 1 ≤ m := hmgt
              have h2 := Nat.lt_succ_sqrt N
              nlinarith
            have h1R : (N : ℝ) < (m : ℝ) ^ 2 := by exact_mod_cast h1
            have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
            rw [Real.sqrt_lt' hmpos]
            exact h1R
          have hlogm : (1 / 2 : ℝ) * Real.log (N : ℝ) ≤ Real.log (m : ℝ) := by
            have h1 := Real.log_le_log (Real.sqrt_pos.mpr hNpos) hsqrt_lt.le
            rw [Real.log_sqrt hNpos.le] at h1
            linarith
          nlinarith [hf0 m]
      _ ≤ ∑ m ∈ Finset.Icc 1 N, f m * Real.log (m : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun m hm _ =>
            mul_nonneg (hf0 m) (Real.log_nonneg (by exact_mod_cast (Finset.mem_Icc.mp hm).1))
  have h1 := hhalf_log.trans (hsum_log.trans (mul_le_mul_of_nonneg_left (heuler.trans hprod_le) (by positivity)))
  have hdiv : (∑ n ∈ Finset.Ioc (Nat.sqrt N) N, f n) ≤
      (16 * B0 * (N : ℝ) / Real.log (N : ℝ)) *
        Real.exp (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, w p / ((p : ℝ) - 1)) := by
    rw [show (16 * B0 * (N : ℝ) / Real.log (N : ℝ)) *
        Real.exp (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, w p / ((p : ℝ) - 1)) =
      (8 * B0 * (N : ℝ) * Real.exp (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, w p / ((p : ℝ) - 1))) /
        ((1 / 2 : ℝ) * Real.log (N : ℝ)) by field_simp [hlogN_pos.ne']; ring]
    rw [le_div_iff₀ (by positivity)]
    linarith
  exact hdiv

/-! ### Mertens reciprocal-prime sum lower bound -/

lemma exists_mertens_recip_lower :
    ∃ C_L : ℝ, 0 ≤ C_L ∧ ∀ N : ℕ, 3 ≤ N →
      Real.log (Real.log (N : ℝ)) - C_L ≤
        ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
  have hlim : Tendsto Mertens.E₂p atTop (𝓝 0) :=
    (Asymptotics.isLittleO_one_iff ℝ).mp Mertens.E₂p.bound'
  have hev := (hlim.eventually (Ici_mem_nhds (by norm_num : (-1 : ℝ) < 0)))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X0, hX0⟩ := hev
  let N0 : ℕ := max 3 ⌈X0⌉₊
  let C_L : ℝ := max (|Mertens.M| + 2) (|Real.log (Real.log (N0 : ℝ))| + 2)
  refine ⟨C_L, by dsimp [C_L]; positivity, fun N hN => ?_⟩
  by_cases hbig : N0 ≤ N
  · have hNX0 : X0 ≤ (N : ℝ) :=
      (Nat.le_ceil X0).trans (by exact_mod_cast (le_trans (le_max_right 3 _) hbig))
    have hE := hX0 (N : ℝ) hNX0
    change -1 ≤ (∑ p ∈ (Finset.Ioc 0 ⌊(N : ℝ)⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
      Real.log (Real.log (N : ℝ)) - Mertens.M at hE
    rw [Nat.floor_natCast] at hE
    have hset : (Finset.Ioc 0 N).filter Nat.Prime = (Finset.Icc 2 N).filter Nat.Prime := by
      ext p; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨_, h2⟩, hp⟩; exact ⟨⟨hp.two_le, h2⟩, hp⟩
      · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨by omega, h2⟩, hp⟩
    rw [hset] at hE
    have hCL : 1 - Mertens.M ≤ C_L := by
      dsimp [C_L]
      exact (by linarith [neg_abs_le Mertens.M] : 1 - Mertens.M ≤ |Mertens.M| + 2).trans (le_max_left _ _)
    linarith
  · have hNle : N ≤ N0 := by omega
    have hN03 : 3 ≤ N0 := le_max_left 3 _
    have hll : Real.log (Real.log (N : ℝ)) ≤ Real.log (Real.log (N0 : ℝ)) :=
      Real.log_le_log (Real.log_pos (by exact_mod_cast (by omega : 1 < N)))
        (Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) (by exact_mod_cast hNle))
    have hCL : Real.log (Real.log (N0 : ℝ)) ≤ C_L := by
      dsimp [C_L]
      exact (by linarith [le_abs_self (Real.log (Real.log (N0 : ℝ)))] :
        Real.log (Real.log (N0 : ℝ)) ≤ |Real.log (Real.log (N0 : ℝ))| + 2).trans (le_max_right _ _)
    have hnn : 0 ≤ ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    linarith

/-! ### Completely multiplicative upper bound for weights w(p) ∈ [0, 1] -/

def compMultOfPrimeWeight (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  (n.primeFactorsList.map w).prod

lemma compMultOfPrimeWeight_one (w : ℕ → ℝ) : compMultOfPrimeWeight w 1 = 1 := by
  simp [compMultOfPrimeWeight]

lemma compMultOfPrimeWeight_nonneg {w : ℕ → ℝ} (hw0 : ∀ p, 0 ≤ w p) (n : ℕ) :
    0 ≤ compMultOfPrimeWeight w n := by
  unfold compMultOfPrimeWeight
  exact List.prod_nonneg (by intro x hx; rcases List.mem_map.mp hx with ⟨p, _, rfl⟩; exact hw0 p)

lemma compMultOfPrimeWeight_le_one {w : ℕ → ℝ} (hw0 : ∀ p, 0 ≤ w p) (hw1 : ∀ p, w p ≤ 1) (n : ℕ) :
    compMultOfPrimeWeight w n ≤ 1 := by
  unfold compMultOfPrimeWeight
  induction n.primeFactorsList with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    have hl0 : 0 ≤ (l.map w).prod :=
      List.prod_nonneg (by intro x hx; rcases List.mem_map.mp hx with ⟨p, _, rfl⟩; exact hw0 p)
    nlinarith [hw0 a, hw1 a]

lemma compMultOfPrimeWeight_mul (w : ℕ → ℝ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    compMultOfPrimeWeight w (a * b) = compMultOfPrimeWeight w a * compMultOfPrimeWeight w b := by
  unfold compMultOfPrimeWeight
  have hp := (Nat.perm_primeFactorsList_mul ha hb).map w
  rw [hp.prod_eq, List.map_append, List.prod_append]

lemma compMultOfPrimeWeight_pow (w : ℕ → ℝ) {p : ℕ} (hp : Nat.Prime p) (j : ℕ) :
    compMultOfPrimeWeight w (p ^ j) = (w p) ^ j := by
  induction j with
  | zero => simp [compMultOfPrimeWeight]
  | succ j ih =>
    rw [pow_succ, pow_succ, compMultOfPrimeWeight_mul w (pow_ne_zero j hp.ne_zero) hp.ne_zero, ih]
    simp [compMultOfPrimeWeight, Nat.primeFactorsList_prime hp]

lemma compMultOfPrimeWeight_eq_prod_primeFactors_of_squarefree (w : ℕ → ℝ) {q : ℕ}
    (hq0 : q ≠ 0) (hsq : Squarefree q) :
    compMultOfPrimeWeight w q = ∏ p ∈ q.primeFactors, w p := by
  have hnodup : q.primeFactorsList.Nodup := (Nat.squarefree_iff_nodup_primeFactorsList hq0).mp hsq
  unfold compMultOfPrimeWeight
  have h1 : (∏ p ∈ q.primeFactorsList.toFinset, w p) = (q.primeFactorsList.map w).prod :=
    List.prod_toFinset w hnodup
  rw [← h1]
  rfl

lemma sum_compMult_unit_le {w : ℕ → ℝ} (hw0 : ∀ p, 0 ≤ w p) (hw1 : ∀ p, w p ≤ 1)
    (N : ℕ) (hN : 16 ≤ N) :
    (∑ n ∈ Finset.Ioc (Nat.sqrt N) N, compMultOfPrimeWeight w n) ≤
      (16 * (N : ℝ) / Real.log (N : ℝ)) *
        Real.exp (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, w p / ((p : ℝ) - 1)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  let f : ℕ → ℝ := compMultOfPrimeWeight w
  have hf0 : ∀ n, 0 ≤ f n := compMultOfPrimeWeight_nonneg hw0
  have hf1 : f 1 = 1 := compMultOfPrimeWeight_one w
  have hfmul : ∀ a b : ℕ, a ≠ 0 → b ≠ 0 → f (a * b) ≤ f a * f b := fun a b ha hb =>
    (compMultOfPrimeWeight_mul w ha hb).le
  have hLambda : ∀ y : ℕ, 1 ≤ y → y ≤ N →
      (∑ d ∈ Finset.Icc 1 y, f d * ArithmeticFunction.vonMangoldt d) ≤ 8 * (y : ℝ) := by
    intro y hy1 _
    have h1 : (∑ d ∈ Finset.Icc 1 y, f d * ArithmeticFunction.vonMangoldt d) ≤
        ∑ d ∈ Finset.Icc 1 y, ArithmeticFunction.vonMangoldt d := by
      refine Finset.sum_le_sum fun d _ => ?_
      nlinarith [compMultOfPrimeWeight_le_one hw0 hw1 d, ArithmeticFunction.vonMangoldt_nonneg (n := d)]
    exact h1.trans (chebyshev_psi_le_eight_mul y hy1)
  have hsum_log := sum_log_mul_le_of_submult hf0 hfmul (N := N) (M := 8) (by norm_num) hLambda
  have heuler := euler_sum_le_prod_comp_mult hf0 hf1 hfmul N (by omega)
  have hprod_le : (∏ p ∈ (Finset.Icc 2 N).filter Nat.Prime,
        ∑ j ∈ Finset.range (Nat.log 2 N + 1), f (p ^ j) / ((p : ℝ) ^ j)) ≤
      Real.exp (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, w p / ((p : ℝ) - 1)) := by
    rw [Real.exp_sum]
    refine prod_le_prod_real ((Finset.Icc 2 N).filter Nat.Prime) _ _
      (fun _ _ => Finset.sum_nonneg fun _ _ => div_nonneg (hf0 _) (by positivity)) fun p hp => ?_
    have hpp := (Finset.mem_filter.mp hp).2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
    have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
    have hrew : (∑ j ∈ Finset.range (Nat.log 2 N + 1), f (p ^ j) / ((p : ℝ) ^ j)) =
        ∑ j ∈ Finset.range (Nat.log 2 N + 1), (w p / (p : ℝ)) ^ j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [f]; rw [compMultOfPrimeWeight_pow w hpp j, div_pow]
    rw [hrew]
    have hw_lt : w p / (p : ℝ) < 1 := by rw [div_lt_one hp0]; linarith [hw1 p]
    have hden : 0 < 1 - w p / (p : ℝ) := by linarith
    have hgs : (∑ j ∈ Finset.range (Nat.log 2 N + 1), (w p / (p : ℝ)) ^ j) ≤ (1 - w p / (p : ℝ))⁻¹ := by
      have h1 := geom_sum_mul (w p / (p : ℝ)) (Nat.log 2 N + 1)
      rw [← one_div, le_div_iff₀ hden]
      have hpow_nn : 0 ≤ (w p / (p : ℝ)) ^ (Nat.log 2 N + 1) := pow_nonneg (div_nonneg (hw0 p) hp0.le) _
      linarith
    have h1 : (1 - w p / (p : ℝ))⁻¹ ≤ 1 + w p / ((p : ℝ) - 1) := by
      rw [inv_le_iff_one_le_mul₀ hden, mul_comm]
      have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
      have hident : (1 - w p / (p : ℝ)) * (1 + w p / ((p : ℝ) - 1)) =
          1 + w p * (1 - w p) / ((p : ℝ) * ((p : ℝ) - 1)) := by
        field_simp [hp0.ne', hpm1]; ring
      rw [hident]
      have : 0 ≤ w p * (1 - w p) / ((p : ℝ) * ((p : ℝ) - 1)) :=
        div_nonneg (mul_nonneg (hw0 p) (by linarith [hw1 p])) (by nlinarith)
      linarith
    exact hgs.trans (h1.trans (by linarith [Real.add_one_le_exp (w p / ((p : ℝ) - 1))]))
  have hhalf_log : (1 / 2 : ℝ) * Real.log (N : ℝ) * (∑ n ∈ Finset.Ioc (Nat.sqrt N) N, f n) ≤
      ∑ n ∈ Finset.Icc 1 N, f n * Real.log (n : ℝ) := by
    rw [Finset.mul_sum]
    have hsub : Finset.Ioc (Nat.sqrt N) N ⊆ Finset.Icc 1 N := by
      intro m hm; simp only [Finset.mem_Ioc, Finset.mem_Icc] at hm ⊢; omega
    calc (∑ m ∈ Finset.Ioc (Nat.sqrt N) N, (1 / 2 : ℝ) * Real.log (N : ℝ) * f m)
        ≤ ∑ m ∈ Finset.Ioc (Nat.sqrt N) N, f m * Real.log (m : ℝ) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hmgt : Nat.sqrt N < m := (Finset.mem_Ioc.mp hm).1
          have hsqrt_lt : Real.sqrt (N : ℝ) < (m : ℝ) := by
            have h1 : N < m ^ 2 := by
              have : Nat.sqrt N + 1 ≤ m := hmgt
              have h2 := Nat.lt_succ_sqrt N
              nlinarith
            have h1R : (N : ℝ) < (m : ℝ) ^ 2 := by exact_mod_cast h1
            have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
            rw [Real.sqrt_lt' hmpos]
            exact h1R
          have hlogm : (1 / 2 : ℝ) * Real.log (N : ℝ) ≤ Real.log (m : ℝ) := by
            have h1 := Real.log_le_log (Real.sqrt_pos.mpr hNpos) hsqrt_lt.le
            rw [Real.log_sqrt hNpos.le] at h1
            linarith
          nlinarith [hf0 m]
      _ ≤ ∑ m ∈ Finset.Icc 1 N, f m * Real.log (m : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun m hm _ =>
            mul_nonneg (hf0 m) (Real.log_nonneg (by exact_mod_cast (Finset.mem_Icc.mp hm).1))
  have h1 := hhalf_log.trans (hsum_log.trans (mul_le_mul_of_nonneg_left (heuler.trans hprod_le) (by positivity)))
  have hdiv : (∑ n ∈ Finset.Ioc (Nat.sqrt N) N, f n) ≤
      (16 * (N : ℝ) / Real.log (N : ℝ)) *
        Real.exp (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, w p / ((p : ℝ) - 1)) := by
    rw [show (16 * (N : ℝ) / Real.log (N : ℝ)) *
        Real.exp (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, w p / ((p : ℝ) - 1)) =
      (8 * (N : ℝ) * Real.exp (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, w p / ((p : ℝ) - 1))) /
        ((1 / 2 : ℝ) * Real.log (N : ℝ)) by field_simp [hlogN_pos.ne']; ring]
    rw [le_div_iff₀ (by positivity)]
    linarith
  exact hdiv

/-! ### Sum of reciprocals of squarefull numbers ≤ 4 -/

lemma sum_sqFull_recip_le_four (M : ℕ) (S : Finset ℕ)
    (hS : ∀ s ∈ S, s ∈ Finset.Icc 1 M ∧ ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ s = a ^ 2 * b ^ 3) :
    (∑ s ∈ S, (1 : ℝ) / (s : ℝ)) ≤ 4 := by
  classical
  let P := (Finset.Icc 1 M).product (Finset.Icc 1 M)
  have hsub : S ⊆ P.image (fun ab : ℕ × ℕ => ab.1 ^ 2 * ab.2 ^ 3) := by
    intro s hs
    obtain ⟨hsIcc, a, b, ha1, hb1, rfl⟩ := hS s hs
    have hsM := (Finset.mem_Icc.mp hsIcc).2
    have haM : a ≤ M := by
      have : a ≤ a ^ 2 := by nlinarith
      have : 1 ≤ b ^ 3 := Nat.one_le_pow 3 b hb1
      nlinarith
    have hbM : b ≤ M := by
      have : 1 ≤ a ^ 2 := Nat.one_le_pow 2 a ha1
      have : b ≤ b ^ 3 := by
        calc b = b ^ 1 := (pow_one b).symm
          _ ≤ b ^ 3 := Nat.pow_le_pow_right hb1 (by decide)
      nlinarith
    exact Finset.mem_image.mpr ⟨(a, b),
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, haM⟩, Finset.mem_Icc.mpr ⟨hb1, hbM⟩⟩, rfl⟩
  have h1 : (∑ s ∈ S, (1 : ℝ) / (s : ℝ)) ≤
      ∑ ab ∈ P, (1 : ℝ) / ((ab.1 : ℝ) ^ 2 * (ab.2 : ℝ) ^ 3) := by
    calc (∑ s ∈ S, (1 : ℝ) / (s : ℝ))
        ≤ ∑ s ∈ P.image (fun ab : ℕ × ℕ => ab.1 ^ 2 * ab.2 ^ 3), (1 : ℝ) / (s : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ ∑ ab ∈ P, (1 : ℝ) / (((ab.1 ^ 2 * ab.2 ^ 3 : ℕ) : ℝ)) :=
          Finset.sum_image_le_of_nonneg fun _ _ => by positivity
      _ = ∑ ab ∈ P, (1 : ℝ) / ((ab.1 : ℝ) ^ 2 * (ab.2 : ℝ) ^ 3) := by
          refine Finset.sum_congr rfl fun ab _ => by push_cast; rfl
  have h2 : (∑ ab ∈ P, (1 : ℝ) / ((ab.1 : ℝ) ^ 2 * (ab.2 : ℝ) ^ 3)) =
      (∑ a ∈ Finset.Icc 1 M, (1 : ℝ) / ((a : ℝ) ^ 2)) *
        (∑ b ∈ Finset.Icc 1 M, (1 : ℝ) / ((b : ℝ) ^ 3)) := by
    dsimp [P]
    rw [Finset.sum_product, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [h2] at h1
  have hsq := sum_inv_sq_all M
  have hcu := sum_inv_cube_all M
  have h3 := mul_le_mul hsq hcu (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
  linarith

end PillaiErdosTotient

