import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError

open scoped Classical

namespace AnfCesaroIkeda

private lemma cesaro_lambda (m : ℕ) :
    (if ∃ k ∈ Finset.Icc 1 m, m.minFac ^ k = m ∧ m.minFac.Prime
     then Real.log (m.minFac : ℝ) else 0) = ArithmeticFunction.vonMangoldt m := by
  have h : (∃ k ∈ Finset.Icc 1 m, m.minFac ^ k = m ∧ m.minFac.Prime) ↔ IsPrimePow m := by
    constructor
    · rintro ⟨k, hk, he, hp⟩
      exact (isPrimePow_nat_iff m).mpr ⟨m.minFac, k, hp, (Finset.mem_Icc.mp hk).1, he⟩
    · intro hm
      obtain ⟨k, hlog, hk, he⟩ := (isPrimePow_nat_iff_bounded_log_minFac m).mp hm
      exact ⟨k, Finset.mem_Icc.mpr ⟨hk, hlog.trans (Nat.log_le_self 2 m)⟩,
        he.symm, Nat.minFac_prime hm.ne_one⟩
  simp only [ArithmeticFunction.vonMangoldt_apply, h]

private noncomputable def psiAP (q r N : ℕ) : ℝ :=
  ∑ m ∈ (Finset.Icc 1 N).filter (fun m => HMod.hMod m q = HMod.hMod r q),
    ArithmeticFunction.vonMangoldt m

private lemma psiAP_eq_range (q r N : ℕ) :
    psiAP q r N =
      ∑ k ∈ (Finset.range (N + 1)).filter (fun k => HMod.hMod k q = HMod.hMod r q),
        ArithmeticFunction.vonMangoldt k := by
  unfold psiAP
  have hr : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext m
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hr, Finset.filter_insert]
  split_ifs
  · rw [Finset.sum_insert (by simp)]
    simp
  · rfl

private lemma growth_sq_log (q : ℕ) (hq : 1 ≤ q) (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 1 ≤ x →
      Real.sqrt x * (Real.log (2 * (q : ℝ) * x)) ^ 2 ≤ K * x ^ ((1 : ℝ) / 2 + δ) := by
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  refine ⟨(2 * (q : ℝ)) ^ δ / (δ / 2) ^ 2, by positivity, ?_⟩
  intro x hx
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have h2qx : 1 ≤ 2 * (q : ℝ) * x := by nlinarith
  have hlog := Real.log_le_rpow_div (by positivity : 0 ≤ 2 * (q : ℝ) * x) (by positivity : 0 < δ / 2)
  have hp : ((2 * (q : ℝ) * x) ^ (δ / 2)) ^ 2 = (2 * (q : ℝ) * x) ^ δ := by
    rw [sq, ← Real.rpow_add (by positivity : 0 < 2 * (q : ℝ) * x), add_halves]
  calc
    Real.sqrt x * (Real.log (2 * (q : ℝ) * x)) ^ 2
        ≤ Real.sqrt x * ((2 * (q : ℝ) * x) ^ (δ / 2) / (δ / 2)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg h2qx) hlog 2)
            (Real.sqrt_nonneg x)
    _ = (2 * (q : ℝ)) ^ δ / (δ / 2) ^ 2 * x ^ ((1 : ℝ) / 2 + δ) := by
          rw [div_pow, hp, Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2 * (q : ℝ)) hx0.le,
            Real.sqrt_eq_rpow, Real.rpow_add hx0]
          ring

private lemma psiAP_grh_bound (q : ℕ) (hq : 1 ≤ q) (δ : ℝ) (hδ : 0 < δ) :
    ∃ A : ℝ, 0 < A ∧ ∀ r N : ℕ, Nat.Coprime r q →
      |psiAP q r N - (N : ℝ) / (Nat.totient q : ℝ)| ≤
        A * (max 1 (N : ℝ)) ^ ((1 : ℝ) / 2 + δ) := by
  obtain ⟨C, hC, hAP⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  obtain ⟨K, hK, hgr⟩ := growth_sq_log q hq δ hδ
  refine ⟨C * K + 1, by positivity, ?_⟩
  intro r N hcop
  by_cases hN0 : N = 0
  · subst hN0
    simp [psiAP]
    positivity
  · by_cases hN1 : N = 1
    · subst hN1
      have hpsi : psiAP q r 1 = 0 := by
        unfold psiAP
        have hsub : (Finset.Icc 1 1).filter (fun m => HMod.hMod m q = HMod.hMod r q) ⊆ {1} := by
          intro m hm
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton] at hm ⊢
          omega
        exact Finset.sum_eq_zero (fun m hm => by
          have hm1 : m = 1 := Finset.mem_singleton.mp (hsub hm)
          subst hm1
          simp)
      rw [hpsi, zero_sub, abs_neg]
      have hphi : (1 : ℝ) ≤ (Nat.totient q : ℝ) := by
        exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < q))
      have hdiv : |(1 : ℝ) / (Nat.totient q : ℝ)| ≤ 1 := by
        rw [abs_of_nonneg (by positivity)]
        exact div_le_one_of_le₀ hphi (by positivity)
      simp only [Nat.cast_one, max_self, Real.one_rpow, mul_one]
      linarith [mul_pos hC hK]
    · have hN2 : 2 ≤ N := by omega
      have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
      have hmax : max (1 : ℝ) (N : ℝ) = (N : ℝ) := max_eq_right hN1R
      rw [hmax, psiAP_eq_range]
      have h1 := hAP q r N (by omega) hcop hN2
      have h2 := hgr (N : ℝ) hN1R
      have h3 : C * Real.sqrt (N : ℝ) * (Real.log (2 * (q : ℝ) * (N : ℝ))) ^ 2 ≤
          C * K * (N : ℝ) ^ ((1 : ℝ) / 2 + δ) := by
        rw [mul_assoc, mul_assoc C K]
        exact mul_le_mul_of_nonneg_left h2 hC.le
      have hpow_pos : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 2 + δ) := by positivity
      calc
        _ ≤ C * Real.sqrt (N : ℝ) * (Real.log (2 * (q : ℝ) * (N : ℝ))) ^ 2 := h1
        _ ≤ C * K * (N : ℝ) ^ ((1 : ℝ) / 2 + δ) := h3
        _ ≤ (C * K + 1) * (N : ℝ) ^ ((1 : ℝ) / 2 + δ) := by nlinarith

private lemma psi_total_linear_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ,
      ∑ m ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt m ≤ B * (N : ℝ) := by
  obtain ⟨A, hA, hbound⟩ := psiAP_grh_bound 1 (by decide) (1 / 4) (by norm_num)
  refine ⟨A + 1, by positivity, ?_⟩
  intro N
  by_cases hN0 : N = 0
  · subst hN0
    simp
  · have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have hpsi : psiAP 1 0 N = ∑ m ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt m := by
      unfold psiAP
      congr 1
      ext m
      simp [Nat.mod_one]
    have hb := hbound 0 N (by simp)
    rw [hpsi, Nat.totient_one, Nat.cast_one, div_one, max_eq_right hN1] at hb
    have hpow : (N : ℝ) ^ ((1 : ℝ) / 2 + (1 : ℝ) / 4) ≤ (N : ℝ) := by
      have h1 : (N : ℝ) ^ ((1 : ℝ) / 2 + (1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      simpa using h1
    have hle := (abs_le.mp hb).2
    nlinarith

private lemma noncoprime_vonMangoldt_sum_bound (q X : ℕ) (hq : 1 ≤ q) (hX : 2 ≤ X) :
    ∑ a ∈ (Finset.Icc 1 X).filter (fun a => ¬ Nat.Coprime a q),
      ArithmeticFunction.vonMangoldt a ≤
      (q : ℝ) * (Nat.log 2 X : ℝ) * Real.log (X : ℝ) := by
  let S := (Finset.Icc 1 X).filter (fun a => ¬ Nat.Coprime a q ∧ IsPrimePow a)
  have hS_eq : ∑ a ∈ (Finset.Icc 1 X).filter (fun a => ¬ Nat.Coprime a q),
      ArithmeticFunction.vonMangoldt a = ∑ a ∈ S, ArithmeticFunction.vonMangoldt a := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h1 : ¬ Nat.Coprime a q
    · by_cases h2 : IsPrimePow a
      · simp [h1, h2]
      · simp [h1, h2, ArithmeticFunction.vonMangoldt_apply]
    · simp [h1]
  rw [hS_eq]
  have hterm : ∀ a ∈ S, ArithmeticFunction.vonMangoldt a ≤ Real.log (X : ℝ) := by
    intro a ha
    have haX : a ≤ X := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
    have h1 := ArithmeticFunction.vonMangoldt_le_log (n := a)
    exact h1.trans (Real.log_le_log (by exact_mod_cast (show 0 < a by omega)) (by exact_mod_cast haX))
  have hsum_le : ∑ a ∈ S, ArithmeticFunction.vonMangoldt a ≤ (S.card : ℝ) * Real.log (X : ℝ) := by
    calc
      ∑ a ∈ S, ArithmeticFunction.vonMangoldt a ≤ ∑ _a ∈ S, Real.log (X : ℝ) :=
        Finset.sum_le_sum hterm
      _ = (S.card : ℝ) * Real.log (X : ℝ) := by simp
  have hsub : S ⊆ (q.primeFactors ×ˢ Finset.Icc 1 (Nat.log 2 X)).image (fun pk => pk.1 ^ pk.2) := by
    intro a ha
    rcases Finset.mem_filter.mp ha with ⟨haIcc, hncop, hpp⟩
    rcases Finset.mem_Icc.mp haIcc with ⟨ha1, haX⟩
    rcases (isPrimePow_nat_iff a).mp hpp with ⟨p, k, hp, hk1, rfl⟩
    have hpq : p ∣ q := by
      by_contra hndvd
      have hcop_p : Nat.Coprime p q := (hp.coprime_iff_not_dvd).mpr hndvd
      exact hncop (hcop_p.pow_left k)
    have hpmem : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpq, by omega⟩
    have hklog : k ≤ Nat.log 2 X := by
      apply Nat.le_log_of_pow_le (by decide : 1 < 2)
      have h2p : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
      exact h2p.trans haX
    exact Finset.mem_image.mpr ⟨(p, k), Finset.mem_product.mpr ⟨hpmem, Finset.mem_Icc.mpr ⟨hk1, hklog⟩⟩, rfl⟩
  have hcard : S.card ≤ q * Nat.log 2 X := by
    calc
      S.card ≤ ((q.primeFactors ×ˢ Finset.Icc 1 (Nat.log 2 X)).image (fun pk => pk.1 ^ pk.2)).card :=
        Finset.card_le_card hsub
      _ ≤ (q.primeFactors ×ˢ Finset.Icc 1 (Nat.log 2 X)).card := Finset.card_image_le
      _ = q.primeFactors.card * (Finset.Icc 1 (Nat.log 2 X)).card := Finset.card_product _ _
      _ ≤ q * Nat.log 2 X := by
        have h1 : q.primeFactors.card ≤ q := by
          calc
            q.primeFactors.card ≤ (Finset.Icc 1 q).card :=
              Finset.card_le_card (fun p hp => by
                have hmp := Nat.mem_primeFactors.mp hp
                exact Finset.mem_Icc.mpr ⟨hmp.1.pos, Nat.le_of_dvd (by omega) hmp.2.1⟩)
            _ = q := by simp
        have h2 : (Finset.Icc 1 (Nat.log 2 X)).card = Nat.log 2 X := by simp
        rw [h2]
        exact Nat.mul_le_mul_right _ h1
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  have hcardR : (S.card : ℝ) ≤ (q : ℝ) * (Nat.log 2 X : ℝ) := by exact_mod_cast hcard
  exact hsum_le.trans (mul_le_mul_of_nonneg_right hcardR hlogX_nn)

private lemma double_sum_rewrite (q X : ℕ) :
    ∑ n ∈ (Finset.Icc 1 X).filter (fun n => q ∣ n),
      ∑ a ∈ Finset.Icc 1 n,
        ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt (n - a) =
    ∑ a ∈ Finset.Icc 1 X,
      ArithmeticFunction.vonMangoldt a *
        ∑ b ∈ (Finset.Icc 1 (X - a)).filter (fun b => q ∣ (a + b)),
          ArithmeticFunction.vonMangoldt b := by
  have hL : ∀ n ∈ (Finset.Icc 1 X).filter (fun n => q ∣ n),
      ∑ a ∈ Finset.Icc 1 n,
        ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt (n - a) =
      ∑ a ∈ Finset.Icc 1 X,
        if a < n then ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt (n - a) else 0 := by
    intro n hn
    have hnX : n ≤ X := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_subset (fun a ha => ?_) (fun a ha hna => ?_)
    · simp only [Finset.mem_filter, Finset.mem_Icc] at ha ⊢
      omega
    · simp only [Finset.mem_filter, Finset.mem_Icc] at ha hna
      have han : a = n := by omega
      subst han
      simp
  rw [Finset.sum_congr rfl hL, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mul_sum]
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
  have haX : a ≤ X := (Finset.mem_Icc.mp ha).2
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun n _ => n - a) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have hadd : a + (n - a) = n := by omega
    rw [hadd]
    exact hn.1.2
  · intro n₁ hn₁ n₂ hn₂ heq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn₁ hn₂
    omega
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_Icc] at hb
    refine ⟨a + b, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨⟨by omega, by omega⟩, hb.2⟩, by omega⟩
  · intro n _
    rfl

private lemma abel_sum_weighted (q r X : ℕ) :
    ∑ a ∈ (Finset.Icc 1 X).filter (fun a => HMod.hMod a q = HMod.hMod r q),
      ArithmeticFunction.vonMangoldt a * ((X - a : ℕ) : ℝ) =
    ∑ m ∈ Finset.Icc 1 (X - 1), psiAP q r m := by
  have h1 : ∀ a ∈ (Finset.Icc 1 X).filter (fun a => HMod.hMod a q = HMod.hMod r q),
      ArithmeticFunction.vonMangoldt a * ((X - a : ℕ) : ℝ) =
      ∑ m ∈ Finset.Icc 1 (X - 1),
        if a ≤ m then ArithmeticFunction.vonMangoldt a else 0 := by
    intro a ha
    have haIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    have hset : (Finset.Icc 1 (X - 1)).filter (fun m => a ≤ m) = Finset.Icc a (X - 1) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hset]
    have hcard : (Finset.Icc a (X - 1)).card = X - a := by
      simp only [Nat.card_Icc]
      omega
    exact_mod_cast hcard.symm
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmIcc := Finset.mem_Icc.mp hm
  unfold psiAP
  rw [← Finset.sum_filter]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_Icc]
  omega

private lemma dvd_add_iff_mod_eq (q r a b : ℕ) (hq : 1 ≤ q) (hr : r < q) (ha : HMod.hMod a q = r) :
    q ∣ (a + b) ↔ HMod.hMod b q = HMod.hMod (q - r) q := by
  constructor
  · intro hdvd
    have h0 : HMod.hMod (a + b) q = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have h1 : HMod.hMod (r + HMod.hMod b q) q = 0 := by
      rw [← ha, Nat.mod_add_mod, Nat.add_mod_mod]
      exact h0
    have hb : HMod.hMod b q < q := Nat.mod_lt b (by omega)
    by_cases hr0 : r = 0
    · subst hr0
      simp only [Nat.sub_zero, Nat.mod_self, zero_add] at h1 ⊢
      rw [Nat.mod_eq_of_lt hb] at h1
      exact h1
    · have hqr : q - r < q := by omega
      rw [Nat.mod_eq_of_lt hqr]
      have hge : q ≤ r + HMod.hMod b q := by
        by_contra hltq
        have := Nat.mod_eq_of_lt (show r + HMod.hMod b q < q by omega)
        omega
      have hmod : HMod.hMod (r + HMod.hMod b q) q = r + HMod.hMod b q - q := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      omega
  · intro hmod
    have h1 : HMod.hMod (a + b) q = HMod.hMod (r + (q - r)) q := by
      calc
        HMod.hMod (a + b) q = HMod.hMod (HMod.hMod a q + HMod.hMod b q) q := Nat.add_mod a b q
        _ = HMod.hMod (r + HMod.hMod (q - r) q) q := by rw [ha, hmod]
        _ = HMod.hMod (r + (q - r)) q := Nat.add_mod_mod r (q - r) q
    have hadd : r + (q - r) = q := by omega
    rw [hadd, Nat.mod_self] at h1
    exact Nat.dvd_of_mod_eq_zero h1

private lemma coprime_mod_iff (a q : ℕ) : Nat.Coprime (HMod.hMod a q) q ↔ Nat.Coprime a q := by
  rw [Nat.Coprime, Nat.Coprime, ← Nat.gcd_rec q a, Nat.gcd_comm]

private lemma coprime_sub_of_coprime (q r : ℕ) (hr : r < q) (hcop : Nat.Coprime r q) :
    Nat.Coprime (q - r) q := by
  have h1 : (Nat.gcd (q - r) q) ∣ (q - r) := Nat.gcd_dvd_left _ _
  have h2 : (Nat.gcd (q - r) q) ∣ q := Nat.gcd_dvd_right _ _
  have h3 : (Nat.gcd (q - r) q) ∣ r := by
    rcases h1 with ⟨c1, hc1⟩
    rcases h2 with ⟨c2, hc2⟩
    refine ⟨c2 - c1, ?_⟩
    rw [Nat.mul_sub_left_distrib, ← hc1, ← hc2]
    omega
  have h4 : Nat.gcd (q - r) q ∣ Nat.gcd r q := Nat.dvd_gcd h3 h2
  rw [hcop.gcd_eq_one] at h4
  exact Nat.eq_one_of_dvd_one h4

private lemma sum_Icc_nat_real (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, (m : ℝ) = (N : ℝ) * ((N : ℝ) + 1) / 2 := by
  induction N with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp), ih]
    push_cast
    ring

end AnfCesaroIkeda

theorem Conjectures.Goldbach.AnfCesaroIkedaSuriajayaMultiplesOpen : (by
  classical
  let Λ : ℕ → ℝ := fun m =>
    if ∃ k ∈ Finset.Icc 1 m, m.minFac ^ k = m ∧ m.minFac.Prime then
      Real.log (m.minFac : ℝ)
    else 0
  let R : ℕ → ℝ := fun n =>
    (Finset.Icc 1 n).sum (fun a => Λ a * Λ (n - a))
  exact
    ∀ q : ℕ, 1 ≤ q →
      ∀ ε : ℝ, 0 < ε →
        ∃ C : ℝ, 0 < C ∧
          ∀ X : ℕ, 2 ≤ X →
            |(((Finset.Icc 1 X).filter (fun n => q ∣ n)).sum R) -
              (X : ℝ) ^ 2 / (2 * (Nat.totient q : ℝ))| ≤
                C * (X : ℝ) ^ ((3 : ℝ) / 2 + ε)) := by
  classical
  intro Λ R q hq ε hε
  let δ := min ε (1 / 4)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hδε : δ ≤ ε := min_le_left _ _
  obtain ⟨A, hA, hpsi⟩ := AnfCesaroIkeda.psiAP_grh_bound q hq δ hδ
  obtain ⟨B, hB, htot⟩ := AnfCesaroIkeda.psi_total_linear_bound
  obtain ⟨Knc, hKnc, hgrnc⟩ := AnfCesaroIkeda.growth_sq_log 1 (by decide) δ hδ
  have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by
    exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < q))
  let C_total : ℝ :=
    (q : ℝ) * 2 * B * Knc +
    (Nat.totient q : ℝ) * (A * B + A / (Nat.totient q : ℝ) + 1 / (2 * (Nat.totient q : ℝ) ^ 2)) + 1
  refine ⟨C_total, by positivity, ?_⟩
  intro X hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hrpow_split : (X : ℝ) ^ ((3 : ℝ) / 2 + δ) = (X : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2 + δ) := by
    rw [show ((3 : ℝ) / 2 + δ) = 1 + ((1 : ℝ) / 2 + δ) by ring, Real.rpow_add hXpos, Real.rpow_one]
  have hrewrite : ((Finset.Icc 1 X).filter (fun n => q ∣ n)).sum R =
      ∑ a ∈ Finset.Icc 1 X,
        ArithmeticFunction.vonMangoldt a *
          ∑ b ∈ (Finset.Icc 1 (X - a)).filter (fun b => q ∣ (a + b)),
            ArithmeticFunction.vonMangoldt b := by
    have hR : ∀ n, R n = ∑ a ∈ Finset.Icc 1 n,
        ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt (n - a) := by
      intro n
      dsimp only [R, Λ]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [AnfCesaroIkeda.cesaro_lambda, AnfCesaroIkeda.cesaro_lambda]
    simp_rw [hR]
    exact AnfCesaroIkeda.double_sum_rewrite q X
  rw [hrewrite]
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 X)
    (fun a => Nat.Coprime a q)
    (fun a => ArithmeticFunction.vonMangoldt a *
      ∑ b ∈ (Finset.Icc 1 (X - a)).filter (fun b => q ∣ (a + b)),
        ArithmeticFunction.vonMangoldt b)).symm
  rw [hsplit]
  have hnc_nn : 0 ≤ ∑ a ∈ (Finset.Icc 1 X).filter (fun a => ¬ Nat.Coprime a q),
      ArithmeticFunction.vonMangoldt a *
        ∑ b ∈ (Finset.Icc 1 (X - a)).filter (fun b => q ∣ (a + b)),
          ArithmeticFunction.vonMangoldt b := by
    refine Finset.sum_nonneg fun a _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ?_
    exact Finset.sum_nonneg fun b _ => ArithmeticFunction.vonMangoldt_nonneg
  have hnc_ub : ∑ a ∈ (Finset.Icc 1 X).filter (fun a => ¬ Nat.Coprime a q),
      ArithmeticFunction.vonMangoldt a *
        ∑ b ∈ (Finset.Icc 1 (X - a)).filter (fun b => q ∣ (a + b)),
          ArithmeticFunction.vonMangoldt b ≤
      (q : ℝ) * 2 * B * Knc * (X : ℝ) ^ ((3 : ℝ) / 2 + δ) := by
    have hinner : ∀ a ∈ (Finset.Icc 1 X).filter (fun a => ¬ Nat.Coprime a q),
        ArithmeticFunction.vonMangoldt a *
          ∑ b ∈ (Finset.Icc 1 (X - a)).filter (fun b => q ∣ (a + b)),
            ArithmeticFunction.vonMangoldt b ≤
        ArithmeticFunction.vonMangoldt a * (B * (X : ℝ)) := by
      intro a _
      refine mul_le_mul_of_nonneg_left ?_ ArithmeticFunction.vonMangoldt_nonneg
      have hsub : (Finset.Icc 1 (X - a)).filter (fun b => q ∣ (a + b)) ⊆ Finset.Icc 1 X := by
        intro b hb
        simp only [Finset.mem_filter, Finset.mem_Icc] at hb ⊢
        omega
      calc
        ∑ b ∈ (Finset.Icc 1 (X - a)).filter (fun b => q ∣ (a + b)),
            ArithmeticFunction.vonMangoldt b
            ≤ ∑ b ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt b :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
        _ ≤ B * (X : ℝ) := htot X
    have h1 := Finset.sum_le_sum hinner
    rw [← Finset.sum_mul] at h1
    have h2 := AnfCesaroIkeda.noncoprime_vonMangoldt_sum_bound q X hq hX
    have hlog2 : (Nat.log 2 X : ℝ) ≤ 2 * Real.log (2 * (X : ℝ)) := by
      have hpow2 : (2 : ℝ) ^ (Nat.log 2 X) ≤ (X : ℝ) := by
        exact_mod_cast (Nat.pow_log_le_self 2 (by omega : X ≠ 0))
      have hlog_pow : (Nat.log 2 X : ℝ) * Real.log 2 ≤ Real.log (X : ℝ) := by
        have := Real.log_le_log (by positivity) hpow2
        rwa [Real.log_pow] at this
      have hlog2_gt : (1 : ℝ) / 2 < Real.log 2 := by
        have := Real.log_two_gt_d9
        linarith
      have hlogX_le : Real.log (X : ℝ) ≤ Real.log (2 * (X : ℝ)) :=
        Real.log_le_log hXpos (by linarith)
      nlinarith
    have hlogX_le2 : Real.log (X : ℝ) ≤ Real.log (2 * (X : ℝ)) :=
      Real.log_le_log hXpos (by linarith)
    have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
    have hgr := hgrnc (X : ℝ) hX1
    have hsqrt_ge : 1 ≤ Real.sqrt (X : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hX1
    have hlogsq : (Real.log (2 * (X : ℝ))) ^ 2 ≤ Knc * (X : ℝ) ^ ((1 : ℝ) / 2 + δ) := by
      have h2x : 2 * ((1 : ℕ) : ℝ) * (X : ℝ) = 2 * (X : ℝ) := by ring
      rw [h2x] at hgr
      have hsq_nn : 0 ≤ (Real.log (2 * (X : ℝ))) ^ 2 := sq_nonneg _
      nlinarith
    have hnc_sum : ∑ a ∈ (Finset.Icc 1 X).filter (fun a => ¬ Nat.Coprime a q),
        ArithmeticFunction.vonMangoldt a ≤ (q : ℝ) * 2 * Knc * (X : ℝ) ^ ((1 : ℝ) / 2 + δ) := by
      have hqnn : (0 : ℝ) ≤ (q : ℝ) := by positivity
      calc
        _ ≤ (q : ℝ) * (Nat.log 2 X : ℝ) * Real.log (X : ℝ) := h2
        _ ≤ (q : ℝ) * (2 * Real.log (2 * (X : ℝ))) * Real.log (2 * (X : ℝ)) := by
          have ha : (q : ℝ) * (Nat.log 2 X : ℝ) ≤ (q : ℝ) * (2 * Real.log (2 * (X : ℝ))) :=
            mul_le_mul_of_nonneg_left hlog2 hqnn
          have hb : 0 ≤ (q : ℝ) * (2 * Real.log (2 * (X : ℝ))) := by
            have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * (X : ℝ) by linarith)
            positivity
          exact mul_le_mul ha hlogX_le2 hlogX_nn hb
        _ = (q : ℝ) * 2 * (Real.log (2 * (X : ℝ))) ^ 2 := by ring
        _ ≤ (q : ℝ) * 2 * (Knc * (X : ℝ) ^ ((1 : ℝ) / 2 + δ)) :=
          mul_le_mul_of_nonneg_left hlogsq (by positivity)
        _ = (q : ℝ) * 2 * Knc * (X : ℝ) ^ ((1 : ℝ) / 2 + δ) := by ring
    calc
      _ ≤ (∑ a ∈ (Finset.Icc 1 X).filter (fun a => ¬ Nat.Coprime a q),
            ArithmeticFunction.vonMangoldt a) * (B * (X : ℝ)) := h1
      _ ≤ ((q : ℝ) * 2 * Knc * (X : ℝ) ^ ((1 : ℝ) / 2 + δ)) * (B * (X : ℝ)) :=
            mul_le_mul_of_nonneg_right hnc_sum (by positivity)
      _ = (q : ℝ) * 2 * B * Knc * ((X : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2 + δ)) := by ring
      _ = (q : ℝ) * 2 * B * Knc * (X : ℝ) ^ ((3 : ℝ) / 2 + δ) := by rw [hrpow_split]
  let Rset := (Finset.range q).filter (fun r => Nat.Coprime r q)
  have hRset_card : Rset.card = Nat.totient q := by
    dsimp only [Rset]
    rw [Nat.totient_eq_card_coprime]
    congr 1
    ext r
    simp only [Finset.mem_filter, Nat.coprime_comm]
  have hcop_group : ∑ a ∈ (Finset.Icc 1 X).filter (fun a => Nat.Coprime a q),
      ArithmeticFunction.vonMangoldt a *
        ∑ b ∈ (Finset.Icc 1 (X - a)).filter (fun b => q ∣ (a + b)),
          ArithmeticFunction.vonMangoldt b =
      ∑ r ∈ Rset,
        ∑ a ∈ (Finset.Icc 1 X).filter (fun a => HMod.hMod a q = r),
          ArithmeticFunction.vonMangoldt a *
            AnfCesaroIkeda.psiAP q (q - r) (X - a) := by
    have hpart : (Finset.Icc 1 X).filter (fun a => Nat.Coprime a q) =
        Rset.biUnion (fun r => (Finset.Icc 1 X).filter (fun a => HMod.hMod a q = r)) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, Rset]
      constructor
      · rintro ⟨haIcc, hcop⟩
        exact ⟨HMod.hMod a q, ⟨Nat.mod_lt a (by omega), (AnfCesaroIkeda.coprime_mod_iff a q).mpr hcop⟩, haIcc, rfl⟩
      · rintro ⟨r, ⟨_, hrcop⟩, haIcc, har⟩
        exact ⟨haIcc, (AnfCesaroIkeda.coprime_mod_iff a q).mp (har.symm ▸ hrcop)⟩
    rw [hpart, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun r hr => ?_
      have hrlt : r < q := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
      refine Finset.sum_congr rfl fun a ha => ?_
      have har : HMod.hMod a q = r := (Finset.mem_filter.mp ha).2
      congr 1
      unfold AnfCesaroIkeda.psiAP
      congr 1
      ext b
      simp only [Finset.mem_filter]
      exact and_congr_right (fun _ => AnfCesaroIkeda.dvd_add_iff_mod_eq q r a b hq hrlt har)
    · intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro a ha₁ ha₂
      simp only [Finset.mem_filter] at ha₁ ha₂
      exact hne (ha₁.2.symm.trans ha₂.2)
  have hper_r : ∀ r ∈ Rset,
      |(∑ a ∈ (Finset.Icc 1 X).filter (fun a => HMod.hMod a q = r),
          ArithmeticFunction.vonMangoldt a * AnfCesaroIkeda.psiAP q (q - r) (X - a)) -
        (X : ℝ) ^ 2 / (2 * (Nat.totient q : ℝ) ^ 2)| ≤
      (A * B + A / (Nat.totient q : ℝ) + 1 / (2 * (Nat.totient q : ℝ) ^ 2)) *
        (X : ℝ) ^ ((3 : ℝ) / 2 + δ) := by
    intro r hr
    have hrlt : r < q := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    have hrcop : Nat.Coprime r q := (Finset.mem_filter.mp hr).2
    have hqrcop : Nat.Coprime (q - r) q := AnfCesaroIkeda.coprime_sub_of_coprime q r hrlt hrcop
    let S1 := ∑ a ∈ (Finset.Icc 1 X).filter (fun a => HMod.hMod a q = r),
      ArithmeticFunction.vonMangoldt a * AnfCesaroIkeda.psiAP q (q - r) (X - a)
    let S2 := (1 / (Nat.totient q : ℝ)) *
      ∑ a ∈ (Finset.Icc 1 X).filter (fun a => HMod.hMod a q = r),
        ArithmeticFunction.vonMangoldt a * ((X - a : ℕ) : ℝ)
    let S3 := (1 / (Nat.totient q : ℝ) ^ 2) *
      ∑ m ∈ Finset.Icc 1 (X - 1), (m : ℝ)
    have hS12 : |S1 - S2| ≤ A * B * (X : ℝ) ^ ((3 : ℝ) / 2 + δ) := by
      have hdiff : S1 - S2 = ∑ a ∈ (Finset.Icc 1 X).filter (fun a => HMod.hMod a q = r),
          ArithmeticFunction.vonMangoldt a *
            (AnfCesaroIkeda.psiAP q (q - r) (X - a) - ((X - a : ℕ) : ℝ) / (Nat.totient q : ℝ)) := by
        dsimp only [S1, S2]
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        ring
      rw [hdiff]
      calc
        |∑ a ∈ (Finset.Icc 1 X).filter (fun a => HMod.hMod a q = r),
            ArithmeticFunction.vonMangoldt a *
              (AnfCesaroIkeda.psiAP q (q - r) (X - a) - ((X - a : ℕ) : ℝ) / (Nat.totient q : ℝ))|
            ≤ ∑ a ∈ (Finset.Icc 1 X).filter (fun a => HMod.hMod a q = r),
                |ArithmeticFunction.vonMangoldt a *
                  (AnfCesaroIkeda.psiAP q (q - r) (X - a) - ((X - a : ℕ) : ℝ) / (Nat.totient q : ℝ))| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a ∈ (Finset.Icc 1 X).filter (fun a => HMod.hMod a q = r),
              ArithmeticFunction.vonMangoldt a * (A * (X : ℝ) ^ ((1 : ℝ) / 2 + δ)) := by
              refine Finset.sum_le_sum fun a ha => ?_
              rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
              refine mul_le_mul_of_nonneg_left ?_ ArithmeticFunction.vonMangoldt_nonneg
              have h1 := hpsi (q - r) (X - a) hqrcop
              have hmax_le : max (1 : ℝ) ((X - a : ℕ) : ℝ) ≤ (X : ℝ) := by
                refine max_le hX1 ?_
                exact_mod_cast (Nat.sub_le X a)
              have hpow_le : (max (1 : ℝ) ((X - a : ℕ) : ℝ)) ^ ((1 : ℝ) / 2 + δ) ≤
                  (X : ℝ) ^ ((1 : ℝ) / 2 + δ) :=
                Real.rpow_le_rpow (by positivity) hmax_le (by positivity)
              exact h1.trans (mul_le_mul_of_nonneg_left hpow_le hA.le)
        _ = (∑ a ∈ (Finset.Icc 1 X).filter (fun a => HMod.hMod a q = r),
              ArithmeticFunction.vonMangoldt a) * (A * (X : ℝ) ^ ((1 : ℝ) / 2 + δ)) := by
              rw [← Finset.sum_mul]
        _ ≤ (∑ a ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt a) * (A * (X : ℝ) ^ ((1 : ℝ) / 2 + δ)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
        _ ≤ (B * (X : ℝ)) * (A * (X : ℝ) ^ ((1 : ℝ) / 2 + δ)) :=
              mul_le_mul_of_nonneg_right (htot X) (by positivity)
        _ = A * B * (X : ℝ) ^ ((3 : ℝ) / 2 + δ) := by rw [hrpow_split]; ring
    have hS2_eq : S2 = (1 / (Nat.totient q : ℝ)) *
        ∑ m ∈ Finset.Icc 1 (X - 1), AnfCesaroIkeda.psiAP q r m := by
      dsimp only [S2]
      congr 1
      have hmodr : HMod.hMod r q = r := Nat.mod_eq_of_lt hrlt
      have habel := AnfCesaroIkeda.abel_sum_weighted q r X
      simpa only [hmodr] using habel
    have hS23 : |S2 - S3| ≤ (A / (Nat.totient q : ℝ)) * (X : ℝ) ^ ((3 : ℝ) / 2 + δ) := by
      rw [hS2_eq]
      have hdiff : (1 / (Nat.totient q : ℝ)) * (∑ m ∈ Finset.Icc 1 (X - 1), AnfCesaroIkeda.psiAP q r m) - S3 =
          (1 / (Nat.totient q : ℝ)) *
            ∑ m ∈ Finset.Icc 1 (X - 1),
              (AnfCesaroIkeda.psiAP q r m - (m : ℝ) / (Nat.totient q : ℝ)) := by
        dsimp only [S3]
        rw [Finset.sum_sub_distrib, ← Finset.sum_div]
        ring
      rw [hdiff, abs_mul, abs_of_nonneg (by positivity)]
      calc
        (1 / (Nat.totient q : ℝ)) *
            |∑ m ∈ Finset.Icc 1 (X - 1), (AnfCesaroIkeda.psiAP q r m - (m : ℝ) / (Nat.totient q : ℝ))|
            ≤ (1 / (Nat.totient q : ℝ)) *
                ∑ m ∈ Finset.Icc 1 (X - 1), |AnfCesaroIkeda.psiAP q r m - (m : ℝ) / (Nat.totient q : ℝ)| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (1 / (Nat.totient q : ℝ)) *
              ∑ _m ∈ Finset.Icc 1 (X - 1), (A * (X : ℝ) ^ ((1 : ℝ) / 2 + δ)) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m hm => ?_) (by positivity)
              have hmX : m ≤ X := by
                have := (Finset.mem_Icc.mp hm).2
                omega
              have h1 := hpsi r m hrcop
              have hmax_le : max (1 : ℝ) (m : ℝ) ≤ (X : ℝ) := max_le hX1 (by exact_mod_cast hmX)
              have hpow_le : (max (1 : ℝ) (m : ℝ)) ^ ((1 : ℝ) / 2 + δ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2 + δ) :=
                Real.rpow_le_rpow (by positivity) hmax_le (by positivity)
              exact h1.trans (mul_le_mul_of_nonneg_left hpow_le hA.le)
        _ = (1 / (Nat.totient q : ℝ)) * (((Finset.Icc 1 (X - 1)).card : ℝ) * (A * (X : ℝ) ^ ((1 : ℝ) / 2 + δ))) := by
              simp
        _ ≤ (1 / (Nat.totient q : ℝ)) * ((X : ℝ) * (A * (X : ℝ) ^ ((1 : ℝ) / 2 + δ))) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
              have hcard : (Finset.Icc 1 (X - 1)).card ≤ X := by simp
              exact_mod_cast hcard
        _ = (A / (Nat.totient q : ℝ)) * (X : ℝ) ^ ((3 : ℝ) / 2 + δ) := by rw [hrpow_split]; ring
    have hS3_err : |S3 - (X : ℝ) ^ 2 / (2 * (Nat.totient q : ℝ) ^ 2)| ≤
        (1 / (2 * (Nat.totient q : ℝ) ^ 2)) * (X : ℝ) ^ ((3 : ℝ) / 2 + δ) := by
      dsimp only [S3]
      rw [AnfCesaroIkeda.sum_Icc_nat_real]
      have hcast : ((X - 1 : ℕ) : ℝ) = (X : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ X), Nat.cast_one]
      rw [hcast]
      have hsimp : 1 / (Nat.totient q : ℝ) ^ 2 * (((X : ℝ) - 1) * ((X : ℝ) - 1 + 1) / 2) -
          (X : ℝ) ^ 2 / (2 * (Nat.totient q : ℝ) ^ 2) =
          -((X : ℝ) / (2 * (Nat.totient q : ℝ) ^ 2)) := by
        field_simp [hphi_pos.ne']
        ring
      rw [hsimp, abs_neg, abs_of_nonneg (by positivity)]
      have hXle : (X : ℝ) ≤ (X : ℝ) ^ ((3 : ℝ) / 2 + δ) := by
        have h1 : (X : ℝ) ^ (1 : ℝ) ≤ (X : ℝ) ^ ((3 : ℝ) / 2 + δ) :=
          Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
        simpa using h1
      calc
        (X : ℝ) / (2 * (Nat.totient q : ℝ) ^ 2) = (1 / (2 * (Nat.totient q : ℝ) ^ 2)) * (X : ℝ) := by ring
        _ ≤ (1 / (2 * (Nat.totient q : ℝ) ^ 2)) * (X : ℝ) ^ ((3 : ℝ) / 2 + δ) :=
              mul_le_mul_of_nonneg_left hXle (by positivity)
    have htri : |S1 - (X : ℝ) ^ 2 / (2 * (Nat.totient q : ℝ) ^ 2)| ≤
        |S1 - S2| + |S2 - S3| + |S3 - (X : ℝ) ^ 2 / (2 * (Nat.totient q : ℝ) ^ 2)| := by
      have h1 := abs_sub_le S1 S2 ((X : ℝ) ^ 2 / (2 * (Nat.totient q : ℝ) ^ 2))
      have h2 := abs_sub_le S2 S3 ((X : ℝ) ^ 2 / (2 * (Nat.totient q : ℝ) ^ 2))
      linarith
    have hcomb : |S1 - (X : ℝ) ^ 2 / (2 * (Nat.totient q : ℝ) ^ 2)| ≤
        (A * B + A / (Nat.totient q : ℝ) + 1 / (2 * (Nat.totient q : ℝ) ^ 2)) *
          (X : ℝ) ^ ((3 : ℝ) / 2 + δ) := by
      linarith [htri, hS12, hS23, hS3_err]
    exact hcomb
  have hmain_sum : ∑ _r ∈ Rset, (X : ℝ) ^ 2 / (2 * (Nat.totient q : ℝ) ^ 2) =
      (X : ℝ) ^ 2 / (2 * (Nat.totient q : ℝ)) := by
    rw [Finset.sum_const, nsmul_eq_mul, hRset_card]
    field_simp [hphi_pos.ne']
  have hcop_err : |(∑ a ∈ (Finset.Icc 1 X).filter (fun a => Nat.Coprime a q),
      ArithmeticFunction.vonMangoldt a *
        ∑ b ∈ (Finset.Icc 1 (X - a)).filter (fun b => q ∣ (a + b)),
          ArithmeticFunction.vonMangoldt b) -
      (X : ℝ) ^ 2 / (2 * (Nat.totient q : ℝ))| ≤
      (Nat.totient q : ℝ) *
        (A * B + A / (Nat.totient q : ℝ) + 1 / (2 * (Nat.totient q : ℝ) ^ 2)) *
        (X : ℝ) ^ ((3 : ℝ) / 2 + δ) := by
    rw [hcop_group, ← hmain_sum, ← Finset.sum_sub_distrib]
    calc
      |∑ r ∈ Rset,
          ((∑ a ∈ (Finset.Icc 1 X).filter (fun a => HMod.hMod a q = r),
              ArithmeticFunction.vonMangoldt a * AnfCesaroIkeda.psiAP q (q - r) (X - a)) -
            (X : ℝ) ^ 2 / (2 * (Nat.totient q : ℝ) ^ 2))|
          ≤ ∑ r ∈ Rset,
              |(∑ a ∈ (Finset.Icc 1 X).filter (fun a => HMod.hMod a q = r),
                  ArithmeticFunction.vonMangoldt a * AnfCesaroIkeda.psiAP q (q - r) (X - a)) -
                (X : ℝ) ^ 2 / (2 * (Nat.totient q : ℝ) ^ 2)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ Rset,
            (A * B + A / (Nat.totient q : ℝ) + 1 / (2 * (Nat.totient q : ℝ) ^ 2)) *
              (X : ℝ) ^ ((3 : ℝ) / 2 + δ) :=
            Finset.sum_le_sum hper_r
      _ = (Nat.totient q : ℝ) *
            (A * B + A / (Nat.totient q : ℝ) + 1 / (2 * (Nat.totient q : ℝ) ^ 2)) *
              (X : ℝ) ^ ((3 : ℝ) / 2 + δ) := by
            rw [Finset.sum_const, nsmul_eq_mul, hRset_card]
            ring
  have hfinal_δ : |((∑ a ∈ (Finset.Icc 1 X).filter (fun a => Nat.Coprime a q),
        ArithmeticFunction.vonMangoldt a *
          ∑ b ∈ (Finset.Icc 1 (X - a)).filter (fun b => q ∣ (a + b)),
            ArithmeticFunction.vonMangoldt b) +
      (∑ a ∈ (Finset.Icc 1 X).filter (fun a => ¬ Nat.Coprime a q),
        ArithmeticFunction.vonMangoldt a *
          ∑ b ∈ (Finset.Icc 1 (X - a)).filter (fun b => q ∣ (a + b)),
            ArithmeticFunction.vonMangoldt b)) -
      (X : ℝ) ^ 2 / (2 * (Nat.totient q : ℝ))| ≤
      C_total * (X : ℝ) ^ ((3 : ℝ) / 2 + δ) := by
    have hrearr :
        ((∑ a ∈ (Finset.Icc 1 X).filter (fun a => Nat.Coprime a q),
            ArithmeticFunction.vonMangoldt a *
              ∑ b ∈ (Finset.Icc 1 (X - a)).filter (fun b => q ∣ (a + b)),
                ArithmeticFunction.vonMangoldt b) +
          (∑ a ∈ (Finset.Icc 1 X).filter (fun a => ¬ Nat.Coprime a q),
            ArithmeticFunction.vonMangoldt a *
              ∑ b ∈ (Finset.Icc 1 (X - a)).filter (fun b => q ∣ (a + b)),
                ArithmeticFunction.vonMangoldt b)) -
          (X : ℝ) ^ 2 / (2 * (Nat.totient q : ℝ)) =
        ((∑ a ∈ (Finset.Icc 1 X).filter (fun a => Nat.Coprime a q),
            ArithmeticFunction.vonMangoldt a *
              ∑ b ∈ (Finset.Icc 1 (X - a)).filter (fun b => q ∣ (a + b)),
                ArithmeticFunction.vonMangoldt b) -
          (X : ℝ) ^ 2 / (2 * (Nat.totient q : ℝ))) +
        (∑ a ∈ (Finset.Icc 1 X).filter (fun a => ¬ Nat.Coprime a q),
          ArithmeticFunction.vonMangoldt a *
            ∑ b ∈ (Finset.Icc 1 (X - a)).filter (fun b => q ∣ (a + b)),
              ArithmeticFunction.vonMangoldt b) := by ring
    rw [hrearr]
    have htri := abs_add_le
      ((∑ a ∈ (Finset.Icc 1 X).filter (fun a => Nat.Coprime a q),
          ArithmeticFunction.vonMangoldt a *
            ∑ b ∈ (Finset.Icc 1 (X - a)).filter (fun b => q ∣ (a + b)),
              ArithmeticFunction.vonMangoldt b) -
        (X : ℝ) ^ 2 / (2 * (Nat.totient q : ℝ)))
      (∑ a ∈ (Finset.Icc 1 X).filter (fun a => ¬ Nat.Coprime a q),
        ArithmeticFunction.vonMangoldt a *
          ∑ b ∈ (Finset.Icc 1 (X - a)).filter (fun b => q ∣ (a + b)),
            ArithmeticFunction.vonMangoldt b)
    rw [abs_of_nonneg hnc_nn] at htri
    have hpow_nn : 0 ≤ (X : ℝ) ^ ((3 : ℝ) / 2 + δ) := by positivity
    dsimp only [C_total]
    linarith [htri, hcop_err, hnc_ub]
  have hupgrade : (X : ℝ) ^ ((3 : ℝ) / 2 + δ) ≤ (X : ℝ) ^ ((3 : ℝ) / 2 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  exact hfinal_δ.trans (mul_le_mul_of_nonneg_left hupgrade (by positivity))
