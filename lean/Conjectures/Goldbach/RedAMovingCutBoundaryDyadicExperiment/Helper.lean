import Mathlib
import Conjectures.Goldbach.MoebiusShiftedPrimesLargeShift
import Conjectures.Goldbach.GrhProgressionError

namespace RedAMovingCut

open Finset ArithmeticFunction

noncomputable section

def qSet (N j : ℕ) : Finset ℕ :=
  (Finset.Ico 1 N).filter (fun q => Nat.Coprime q N ∧ 2 ^ j ≤ q ∧ q < 2 ^ (j + 1))

def nSet (N q : ℕ) : Finset ℕ :=
  (Finset.Ico 1 N).filter (fun n =>
    N ^ (98 : ℕ) * q ^ (200 : ℕ) < (N - n) ^ (200 : ℕ) ∧
    (N - n) ^ (200 : ℕ) ≤ N ^ (99 : ℕ) * q ^ (200 : ℕ))

def term1 (N j : ℕ) : ℝ :=
  ∑ q ∈ qSet N j, ∑ n ∈ nSet N q,
    ((ArithmeticFunction.moebius q : ℤ) : ℝ) *
      ArithmeticFunction.vonMangoldt n *
      ((ArithmeticFunction.moebius (N - n) : ℤ) : ℝ) *
      Real.log ((q : ℝ) / ((N - n : ℕ) : ℝ)) *
      (if Nat.mod n q = Nat.mod N q then (1 : ℝ) else 0)

def term2 (N j : ℕ) : ℝ :=
  ∑ q ∈ qSet N j, ∑ n ∈ nSet N q,
    ((ArithmeticFunction.moebius q : ℤ) : ℝ) *
      ArithmeticFunction.vonMangoldt n *
      ((ArithmeticFunction.moebius (N - n) : ℤ) : ℝ) *
      Real.log ((q : ℝ) / ((N - n : ℕ) : ℝ)) *
      (1 / (Nat.totient q : ℝ))

def discrepancyMod (N j : ℕ) : ℝ :=
  ∑ q ∈ qSet N j, ∑ n ∈ nSet N q,
    ((ArithmeticFunction.moebius q : ℤ) : ℝ) *
      ArithmeticFunction.vonMangoldt n *
      ((ArithmeticFunction.moebius (N - n) : ℤ) : ℝ) *
      Real.log ((q : ℝ) / ((N - n : ℕ) : ℝ)) *
      ((if Nat.mod n q = Nat.mod N q then (1 : ℝ) else 0) - 1 / (Nat.totient q : ℝ))

lemma discrepancyMod_eq_sub (N j : ℕ) :
    discrepancyMod N j = term1 N j - term2 N j := by
  unfold discrepancyMod term1 term2
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => by ring

lemma mod_eq_iff_dvd_sub {n N q : ℕ} (hn : n ≤ N) :
    Nat.mod n q = Nat.mod N q ↔ q ∣ (N - n) := by
  change n ≡ N [MOD q] ↔ q ∣ (N - n)
  exact Nat.modEq_iff_dvd' hn

lemma abs_moebius_real_le_one (n : ℕ) :
    |((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ 1 := by
  rw [← Int.cast_abs]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)

lemma vonMangoldt_le_log_of_lt {n N : ℕ} (hn : n < N) (hN : 1 ≤ N) :
    ArithmeticFunction.vonMangoldt n ≤ Real.log (N : ℝ) := by
  have h1 : ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) :=
    ArithmeticFunction.vonMangoldt_le_log
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · rw [ArithmeticFunction.map_zero]
    exact Real.log_nonneg (by exact_mod_cast hN)
  · exact h1.trans (Real.log_le_log (by exact_mod_cast hn0) (by exact_mod_cast hn.le))

lemma abs_log_div_le_log {q m N : ℕ} (hq1 : 1 ≤ q) (hqN : q ≤ N) (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    |Real.log ((q : ℝ) / (m : ℝ))| ≤ Real.log (N : ℝ) := by
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hq1r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hm1r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hqNr : (q : ℝ) ≤ (N : ℝ) := by exact_mod_cast hqN
  have hmNr : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmN
  rw [Real.log_div hq0.ne' hm0.ne']
  have hlq0 : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq1r
  have hlm0 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm1r
  have hlqN : Real.log (q : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log hq0 hqNr
  have hlmN : Real.log (m : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log hm0 hmNr
  rw [abs_le]
  constructor <;> linarith

/-- Elementary harmonic bound on `Finset.Icc 1 X`. -/
lemma sum_inv_Icc_le (X : ℕ) (hX : 1 ≤ X) :
    ∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ) ≤ Real.log (X : ℝ) + 1 := by
  induction X with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
      rw [hIcc, Finset.sum_insert hnot]
      have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have hpos : (0 : ℝ) < (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by positivity
        have hlog := Real.log_le_sub_one_of_pos hpos
        rw [Real.log_div hmR.ne' (by positivity : ((m + 1 : ℕ) : ℝ) ≠ 0)] at hlog
        have heq : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp; ring
        linarith
      linarith [ih hm]

/-- Telescoping tail bound for `∑ 1 / d^2` on `Ioc D B`. -/
lemma sum_inv_sq_Ioc_le (D B : ℕ) (hD : 1 ≤ D) :
    ∑ d ∈ Finset.Ioc D B, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 1 / (D : ℝ) := by
  have htele : ∀ n : ℕ, D ≤ n →
      ∑ d ∈ Finset.Ioc D n, ((1 : ℝ) / ((d : ℝ) - 1) - (1 : ℝ) / (d : ℝ)) =
        1 / (D : ℝ) - 1 / (n : ℝ) := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hDm : D = m + 1
      · subst hDm; simp
      · have hIoc : Finset.Ioc D (m + 1) = insert (m + 1) (Finset.Ioc D m) := by
          ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        have hnot : m + 1 ∉ Finset.Ioc D m := by simp
        rw [hIoc, Finset.sum_insert hnot, ih (by omega)]
        push_cast; ring
  rcases le_or_gt B D with hBD | hBD
  · have hemp : Finset.Ioc D B = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity
  · calc
      ∑ d ∈ Finset.Ioc D B, (1 : ℝ) / (d : ℝ) ^ 2
        ≤ ∑ d ∈ Finset.Ioc D B, ((1 : ℝ) / ((d : ℝ) - 1) - (1 : ℝ) / (d : ℝ)) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd2 : 2 ≤ d := by
            have := (Finset.mem_Ioc.mp hd).1; omega
          have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
          have h1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
          have h2 : (0 : ℝ) < (d : ℝ) := by linarith
          rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
      _ = 1 / (D : ℝ) - 1 / (B : ℝ) := htele B hBD.le
      _ ≤ 1 / (D : ℝ) := by
          have : (0 : ℝ) ≤ 1 / (B : ℝ) := by positivity
          linarith

lemma sum_inv_sq_Icc_le (B : ℕ) :
    ∑ d ∈ Finset.Icc 1 B, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 2 := by
  rcases Nat.eq_zero_or_pos B with rfl | hB
  · simp
  · have hsplit : Finset.Icc 1 B = insert 1 (Finset.Ioc 1 B) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
    have hnot : 1 ∉ Finset.Ioc 1 B := by simp
    rw [hsplit, Finset.sum_insert hnot]
    have ht := sum_inv_sq_Ioc_le 1 B le_rfl
    norm_num at ht ⊢
    linarith

/-- For every odd natural number `n`, `n ≤ φ(n)^2`. -/
lemma odd_le_totient_sq (a : ℕ) (ha : Odd a) : a ≤ (Nat.totient a) ^ 2 := by
  induction a using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1; norm_num
    · have hn0 : 0 < n := by
        rcases ha with ⟨t, rfl⟩; omega
      let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      have hpdvd : p ∣ n := Nat.minFac_dvd n
      have hp3 : 3 ≤ p := by
        have hp2 := hp.two_le
        by_contra hlt
        have hp_eq : p = 2 := by omega
        rw [hp_eq] at hpdvd
        rcases ha with ⟨t, rfl⟩
        omega
      let k := n.factorization p
      have hk : 1 ≤ k := by
        have hpos : 0 < k := hp.factorization_pos_of_dvd hn0.ne' hpdvd
        omega
      let pk := p ^ k
      let m := n / pk
      have hpk_dvd : pk ∣ n := Nat.ordProj_dvd n p
      have hm_eq : pk * m = n := Nat.mul_div_cancel' hpk_dvd
      have hcop : Nat.Coprime pk m := (Nat.coprime_ordCompl hp (by omega)).pow_left k
      have hm_odd : Odd m := by
        rcases Nat.even_or_odd m with hm_ev | hm_od
        · exfalso
          rcases hm_ev with ⟨t, ht⟩
          have h2n : 2 ∣ n := by
            rw [← hm_eq, ht]; exact ⟨pk * t, by ring⟩
          rcases ha with ⟨u, hu⟩
          omega
        · exact hm_od
      have hpk_ge3 : 3 ≤ pk := by
        have h1 : p ^ 1 ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
        rw [pow_one] at h1
        exact hp3.trans h1
      have hm_pos : 0 < m := by
        rcases hm_odd with ⟨t, ht⟩; omega
      have hm_lt : m < n := by nlinarith
      have ihm := ih m hm_lt hm_odd
      have hphi_mul : Nat.totient n = Nat.totient pk * Nat.totient m := by
        rw [← hm_eq, Nat.totient_mul hcop]
      have hphi_pk : Nat.totient pk = p ^ (k - 1) * (p - 1) := by
        dsimp [pk]
        rw [Nat.totient_prime_pow hp (by omega)]
      have hpk_le : pk ≤ (Nat.totient pk) ^ 2 := by
        rw [hphi_pk]
        have h1 : pk = p ^ (k - 1) * p := by
          dsimp [pk]
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
        have h2 : p ≤ (p - 1) ^ 2 := by
          zify [show 1 ≤ p by omega]
          nlinarith
        have h3 : p ^ (k - 1) ≤ (p ^ (k - 1)) ^ 2 := by
          have hpos : 1 ≤ p ^ (k - 1) := Nat.one_le_pow _ _ hp.pos
          nlinarith
        calc
          pk = p ^ (k - 1) * p := h1
          _ ≤ (p ^ (k - 1)) ^ 2 * (p - 1) ^ 2 := Nat.mul_le_mul h3 h2
          _ = (p ^ (k - 1) * (p - 1)) ^ 2 := by ring
      calc
        n = pk * m := hm_eq.symm
        _ ≤ (Nat.totient pk) ^ 2 * (Nat.totient m) ^ 2 := Nat.mul_le_mul hpk_le ihm
        _ = (Nat.totient pk * Nat.totient m) ^ 2 := by ring
        _ = (Nat.totient n) ^ 2 := by rw [hphi_mul]

/-- Elementary lower bound `a ≤ 2 * φ(a)^2` for every `a ≥ 1`. -/
lemma nat_le_two_mul_totient_sq (a : ℕ) (ha : 1 ≤ a) :
    a ≤ 2 * (Nat.totient a) ^ 2 := by
  let k := a.factorization 2
  let m := a / 2 ^ k
  have h2dvd : 2 ^ k ∣ a := Nat.ordProj_dvd a 2
  have hm_eq : 2 ^ k * m = a := Nat.mul_div_cancel' h2dvd
  have hcop : Nat.Coprime (2 ^ k) m := (Nat.coprime_ordCompl Nat.prime_two (by omega : a ≠ 0)).pow_left k
  have hm_odd : Odd m := by
    have hnot2 : ¬ (2 ∣ m) := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
    rcases Nat.even_or_odd m with hm_ev | hm_od
    · exfalso; exact hnot2 (even_iff_two_dvd.mp hm_ev)
    · exact hm_od
  have hphi_mul : Nat.totient a = Nat.totient (2 ^ k) * Nat.totient m := by
    rw [← hm_eq, Nat.totient_mul hcop]
  have hm_le : m ≤ (Nat.totient m) ^ 2 := odd_le_totient_sq m hm_odd
  have h2k_le : 2 ^ k ≤ 2 * (Nat.totient (2 ^ k)) ^ 2 := by
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · rw [hk0]; norm_num
    · rw [Nat.totient_prime_pow Nat.prime_two hkpos]
      have h1 : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
        ring
      have h2 : 2 ^ (k - 1) ≤ (2 ^ (k - 1)) ^ 2 := by
        have hpos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ _ (by norm_num)
        nlinarith
      simp only [show (2 : ℕ) - 1 = 1 by rfl, mul_one]
      nlinarith
  calc
    a = 2 ^ k * m := hm_eq.symm
    _ ≤ (2 * (Nat.totient (2 ^ k)) ^ 2) * (Nat.totient m) ^ 2 := Nat.mul_le_mul h2k_le hm_le
    _ = 2 * (Nat.totient (2 ^ k) * Nat.totient m) ^ 2 := by ring
    _ = 2 * (Nat.totient a) ^ 2 := by rw [hphi_mul]

/-- Tail bound `∑_{a ∈ Ioc A B} 1 / (a * φ(a)) ≤ 2 * √2 / √A` for `1 ≤ A`. -/
lemma sum_inv_mul_totient_Ioc_le (A B : ℕ) (hA : 1 ≤ A) :
    ∑ a ∈ Finset.Ioc A B, (1 : ℝ) / ((a : ℝ) * (Nat.totient a : ℝ)) ≤
      2 * Real.sqrt 2 / Real.sqrt (A : ℝ) := by
  have htele : ∀ n : ℕ, A ≤ n →
      ∑ a ∈ Finset.Ioc A n,
        (2 * Real.sqrt 2 * (1 / Real.sqrt ((a : ℝ) - 1) - 1 / Real.sqrt (a : ℝ))) =
        2 * Real.sqrt 2 * (1 / Real.sqrt (A : ℝ) - 1 / Real.sqrt (n : ℝ)) := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hAm : A = m + 1
      · subst hAm; simp
      · have hIoc : Finset.Ioc A (m + 1) = insert (m + 1) (Finset.Ioc A m) := by
          ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        have hnot : m + 1 ∉ Finset.Ioc A m := by simp
        rw [hIoc, Finset.sum_insert hnot, ih (by omega)]
        push_cast; ring
  rcases le_or_gt B A with hBA | hBA
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
    positivity
  · calc
      ∑ a ∈ Finset.Ioc A B, (1 : ℝ) / ((a : ℝ) * (Nat.totient a : ℝ))
        ≤ ∑ a ∈ Finset.Ioc A B,
            (2 * Real.sqrt 2 * (1 / Real.sqrt ((a : ℝ) - 1) - 1 / Real.sqrt (a : ℝ))) := by
          refine Finset.sum_le_sum fun a ha => ?_
          have ha2 : 2 ≤ a := by
            have := (Finset.mem_Ioc.mp ha).1; omega
          have ha1 : 1 ≤ a := by omega
          have haR : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha2
          have ha0 : (0 : ℝ) < (a : ℝ) := by linarith
          have ha10 : (0 : ℝ) < (a : ℝ) - 1 := by linarith
          have hphi_pos : (0 : ℝ) < (Nat.totient a : ℝ) := by
            exact_mod_cast Nat.totient_pos.mpr (by omega)
          have hsq_nat : (a : ℝ) ≤ 2 * (Nat.totient a : ℝ) ^ 2 := by
            exact_mod_cast nat_le_two_mul_totient_sq a ha1
          have hsqrt_le : Real.sqrt (a : ℝ) ≤ Real.sqrt 2 * (Nat.totient a : ℝ) := by
            have h1 : Real.sqrt (a : ℝ) ≤ Real.sqrt (2 * (Nat.totient a : ℝ) ^ 2) :=
              Real.sqrt_le_sqrt hsq_nat
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hphi_pos.le] at h1
            exact h1
          have hstep1 : (1 : ℝ) / ((a : ℝ) * (Nat.totient a : ℝ)) ≤
              Real.sqrt 2 / ((a : ℝ) * Real.sqrt (a : ℝ)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have : (1 : ℝ) * ((a : ℝ) * Real.sqrt (a : ℝ)) ≤
                Real.sqrt 2 * ((a : ℝ) * (Nat.totient a : ℝ)) := by
              nlinarith [hsqrt_le, ha0]
            exact this
          have hdiff : 1 / Real.sqrt ((a : ℝ) - 1) - 1 / Real.sqrt (a : ℝ) =
              1 / (Real.sqrt ((a : ℝ) - 1) * Real.sqrt (a : ℝ) *
                (Real.sqrt (a : ℝ) + Real.sqrt ((a : ℝ) - 1))) := by
            have hs1 : 0 < Real.sqrt ((a : ℝ) - 1) := Real.sqrt_pos.mpr ha10
            have hs2 : 0 < Real.sqrt (a : ℝ) := Real.sqrt_pos.mpr ha0
            have hdiff_sq : (Real.sqrt (a : ℝ) - Real.sqrt ((a : ℝ) - 1)) *
                (Real.sqrt (a : ℝ) + Real.sqrt ((a : ℝ) - 1)) = 1 := by
              have h1 : (Real.sqrt (a : ℝ)) ^ 2 = (a : ℝ) := Real.sq_sqrt ha0.le
              have h2 : (Real.sqrt ((a : ℝ) - 1)) ^ 2 = (a : ℝ) - 1 := Real.sq_sqrt ha10.le
              nlinarith
            field_simp [hs1.ne', hs2.ne']
            linarith
          have hstep2 : Real.sqrt 2 / ((a : ℝ) * Real.sqrt (a : ℝ)) ≤
              2 * Real.sqrt 2 * (1 / Real.sqrt ((a : ℝ) - 1) - 1 / Real.sqrt (a : ℝ)) := by
            rw [hdiff]
            have hs1 : 0 < Real.sqrt ((a : ℝ) - 1) := Real.sqrt_pos.mpr ha10
            have hs2 : 0 < Real.sqrt (a : ℝ) := Real.sqrt_pos.mpr ha0
            have hs_le : Real.sqrt ((a : ℝ) - 1) ≤ Real.sqrt (a : ℝ) :=
              Real.sqrt_le_sqrt (by linarith)
            have hden : Real.sqrt ((a : ℝ) - 1) * Real.sqrt (a : ℝ) *
                (Real.sqrt (a : ℝ) + Real.sqrt ((a : ℝ) - 1)) ≤ 2 * ((a : ℝ) * Real.sqrt (a : ℝ)) := by
              have hprod : Real.sqrt ((a : ℝ) - 1) * Real.sqrt (a : ℝ) ≤ (a : ℝ) := by
                have hmul : Real.sqrt ((a : ℝ) - 1) * Real.sqrt (a : ℝ) ≤
                    Real.sqrt (a : ℝ) * Real.sqrt (a : ℝ) :=
                  mul_le_mul_of_nonneg_right hs_le hs2.le
                rwa [Real.mul_self_sqrt ha0.le] at hmul
              have hsum : Real.sqrt (a : ℝ) + Real.sqrt ((a : ℝ) - 1) ≤ 2 * Real.sqrt (a : ℝ) := by
                linarith
              nlinarith [mul_nonneg hs1.le hs2.le, hs2]
            have hpos_den : 0 < Real.sqrt ((a : ℝ) - 1) * Real.sqrt (a : ℝ) *
                (Real.sqrt (a : ℝ) + Real.sqrt ((a : ℝ) - 1)) := by positivity
            rw [mul_one_div, div_le_div_iff₀ (by positivity) hpos_den]
            have hs2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
            nlinarith
          exact hstep1.trans hstep2
      _ = 2 * Real.sqrt 2 * (1 / Real.sqrt (A : ℝ) - 1 / Real.sqrt (B : ℝ)) := htele B hBA.le
      _ ≤ 2 * Real.sqrt 2 / Real.sqrt (A : ℝ) := by
          have hnn : 0 ≤ 2 * Real.sqrt 2 * (1 / Real.sqrt (B : ℝ)) := by positivity
          have : 2 * Real.sqrt 2 * (1 / Real.sqrt (A : ℝ)) = 2 * Real.sqrt 2 / Real.sqrt (A : ℝ) := by
            ring
          linarith

lemma sum_inv_mul_totient_Icc_le (B : ℕ) :
    ∑ a ∈ Finset.Icc 1 B, (1 : ℝ) / ((a : ℝ) * (Nat.totient a : ℝ)) ≤ 4 := by
  rcases Nat.eq_zero_or_pos B with rfl | hB
  · simp
  · have hsplit : Finset.Icc 1 B = insert 1 (Finset.Ioc 1 B) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
    have hnot : 1 ∉ Finset.Ioc 1 B := by simp
    rw [hsplit, Finset.sum_insert hnot]
    have ht := sum_inv_mul_totient_Ioc_le 1 B le_rfl
    have hs2 : Real.sqrt 2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    simp only [Nat.cast_one, Nat.totient_one, mul_one, div_one, Real.sqrt_one] at ht ⊢
    linarith

/-- Squarefree identity: if `Squarefree q`, then `q / φ(q) = ∑_{a ∣ q} 1 / φ(a)`. -/
lemma squarefree_div_totient_eq_sum (q : ℕ) (hq : Squarefree q) :
    (q : ℝ) / (Nat.totient q : ℝ) = ∑ a ∈ q.divisors, (1 : ℝ) / (Nat.totient a : ℝ) := by
  induction q using Nat.strong_induction_on with
  | ind n ih =>
    have hn0 : n ≠ 0 := hq.ne_zero
    by_cases hn1 : n = 1
    · subst hn1; simp
    · let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      have hpdvd : p ∣ n := Nat.minFac_dvd n
      let m := n / p
      have hm_eq : p * m = n := Nat.mul_div_cancel' hpdvd
      have hnotp : ¬ (p ∣ m) := by
        intro hpm
        have hpp : p * p ∣ n := by
          rw [← hm_eq]; exact mul_dvd_mul_left p hpm
        exact hp.not_isUnit (hq p hpp)
      have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hnotp
      have hsq_m : Squarefree m := Squarefree.of_mul_right (hm_eq.symm ▸ hq)
      have hm_pos : 0 < m := Nat.pos_of_ne_zero hsq_m.ne_zero
      have hm_lt : m < n := by
        have hp2 := hp.two_le
        nlinarith
      have ihm := ih m hm_lt hsq_m
      have hdiv_eq : n.divisors = (m.divisors).disjUnion
          (m.divisors.image (fun d => p * d)) (by
            rw [Finset.disjoint_left]
            intro x hxm hxim
            rcases Finset.mem_image.mp hxim with ⟨d, _, rfl⟩
            have hxdvd : p * d ∣ m := (Nat.mem_divisors.mp hxm).1
            exact hnotp (dvd_trans (dvd_mul_right p d) hxdvd)) := by
        ext x
        simp only [Finset.mem_disjUnion, Finset.mem_image, Nat.mem_divisors]
        constructor
        · rintro ⟨hxn, _⟩
          by_cases hpx : p ∣ x
          · right
            rcases hpx with ⟨d, rfl⟩
            refine ⟨d, ⟨?_, hm_pos.ne'⟩, rfl⟩
            rw [← hm_eq] at hxn
            exact (mul_dvd_mul_iff_left hp.ne_zero).mp hxn
          · left
            rw [← hm_eq] at hxn
            exact ⟨(hp.coprime_iff_not_dvd.mpr hpx).symm.dvd_of_dvd_mul_left hxn, hm_pos.ne'⟩
        · rintro (⟨hxm, _⟩ | ⟨d, ⟨hdm, _⟩, rfl⟩)
          · exact ⟨hxm.trans (hm_eq.symm ▸ dvd_mul_left m p), hn0⟩
          · exact ⟨hm_eq.symm ▸ mul_dvd_mul_left p hdm, hn0⟩
      rw [hdiv_eq, Finset.sum_disjUnion, Finset.sum_image (fun a _ b _ hab =>
        mul_left_cancel₀ hp.ne_zero hab)]
      have himg_sum : ∑ d ∈ m.divisors, (1 : ℝ) / (Nat.totient (p * d) : ℝ) =
          (1 / (Nat.totient p : ℝ)) * ∑ d ∈ m.divisors, (1 : ℝ) / (Nat.totient d : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hdm : d ∣ m := (Nat.mem_divisors.mp hd).1
        have hcop_pd : Nat.Coprime p d := Nat.Coprime.coprime_dvd_right hdm hcop
        rw [Nat.totient_mul hcop_pd]
        push_cast; ring
      rw [himg_sum, ← ihm, ← hm_eq, Nat.totient_mul hcop, Nat.totient_prime hp]
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
      have hphim : (0 : ℝ) < (Nat.totient m : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr hm_pos
      push_cast
      have hpsub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub hp.one_lt.le]; simp
      rw [hpsub]
      field_simp [hphim.ne', (show (p : ℝ) - 1 ≠ 0 by linarith)]
      ring

/-- Squarefree identity in `1 / φ(q)` form: if `Squarefree q` and `1 ≤ q`,
    `1 / φ(q) = ∑_{a ∣ q} 1 / (q * φ(a))`. -/
lemma squarefree_inv_totient_eq_sum (q : ℕ) (hq : Squarefree q) :
    (1 : ℝ) / (Nat.totient q : ℝ) =
      ∑ a ∈ q.divisors, (1 : ℝ) / ((q : ℝ) * (Nat.totient a : ℝ)) := by
  have hq0 : (0 : ℝ) < (q : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hq.ne_zero
  have h := squarefree_div_totient_eq_sum q hq
  have h1 : (1 : ℝ) / (Nat.totient q : ℝ) = ((q : ℝ) / (Nat.totient q : ℝ)) / (q : ℝ) := by
    field_simp [hq0.ne']
  rw [h1, h, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => by ring

/-- Real-valued Abel summation on `Finset.Icc a b`. -/
lemma abel_sum_Icc_bound {f g : ℕ → ℝ} {a b : ℕ} {M : ℝ}
    (hab : a ≤ b) (hM : 0 ≤ M)
    (hF : ∀ k ∈ Finset.Icc a b, |∑ n ∈ Finset.Icc a k, f n| ≤ M) :
    |∑ n ∈ Finset.Icc a b, f n * g n| ≤
      M * (|g b| + ∑ k ∈ Finset.Ico a b, |g (k + 1) - g k|) := by
  let S : ℕ → ℝ := fun k => ∑ n ∈ Finset.Icc a k, f n
  have hident : ∀ m : ℕ, a ≤ m →
      ∑ n ∈ Finset.Icc a m, f n * g n =
        S m * g m - ∑ k ∈ Finset.Ico a m, S k * (g (k + 1) - g k) := by
    intro m hm
    induction m with
    | zero =>
      have ha0 : a = 0 := by omega
      subst ha0; simp [S]
    | succ r ih =>
      by_cases har : a = r + 1
      · subst har; simp [S]
      · have har' : a ≤ r := by omega
        have hIcc : Finset.Icc a (r + 1) = insert (r + 1) (Finset.Icc a r) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hIco : Finset.Ico a (r + 1) = insert r (Finset.Ico a r) := by
          ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hnot1 : r + 1 ∉ Finset.Icc a r := by simp
        have hnot2 : r ∉ Finset.Ico a r := by simp
        have hSsucc : S (r + 1) = S r + f (r + 1) := by
          dsimp [S]
          rw [hIcc, Finset.sum_insert hnot1]
          ring
        rw [hIcc, Finset.sum_insert hnot1, ih har', hIco, Finset.sum_insert hnot2, hSsucc]
        ring
  rw [hident b hab]
  calc
    |S b * g b - ∑ k ∈ Finset.Ico a b, S k * (g (k + 1) - g k)|
      ≤ |S b * g b| + |∑ k ∈ Finset.Ico a b, S k * (g (k + 1) - g k)| := abs_sub _ _
    _ ≤ |S b| * |g b| + ∑ k ∈ Finset.Ico a b, |S k * (g (k + 1) - g k)| := by
        rw [abs_mul]
        exact add_le_add (le_refl (|S b| * |g b|)) (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ M * |g b| + ∑ k ∈ Finset.Ico a b, M * |g (k + 1) - g k| := by
        refine add_le_add ?_ (Finset.sum_le_sum fun k hk => ?_)
        · exact mul_le_mul_of_nonneg_right (hF b (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩)) (abs_nonneg _)
        · rw [abs_mul]
          have hkIcc : k ∈ Finset.Icc a b := by
            have := Finset.mem_Ico.mp hk
            exact Finset.mem_Icc.mpr ⟨this.1, this.2.le⟩
          exact mul_le_mul_of_nonneg_right (hF k hkIcc) (abs_nonneg _)
    _ = M * (|g b| + ∑ k ∈ Finset.Ico a b, |g (k + 1) - g k|) := by
        rw [← Finset.mul_sum]; ring

lemma abel_sum_Icc_antitone_nonneg {f g : ℕ → ℝ} {a b : ℕ} {M : ℝ}
    (hab : a ≤ b) (hM : 0 ≤ M)
    (hg0 : ∀ k ∈ Finset.Icc a b, 0 ≤ g k)
    (hg_anti : ∀ k ∈ Finset.Ico a b, g (k + 1) ≤ g k)
    (hF : ∀ k ∈ Finset.Icc a b, |∑ n ∈ Finset.Icc a k, f n| ≤ M) :
    |∑ n ∈ Finset.Icc a b, f n * g n| ≤ M * g a := by
  have h1 := abel_sum_Icc_bound (g := g) hab hM hF
  have htele : ∑ k ∈ Finset.Ico a b, |g (k + 1) - g k| = g a - g b := by
    have hcongr : ∑ k ∈ Finset.Ico a b, |g (k + 1) - g k| =
        ∑ k ∈ Finset.Ico a b, (g k - g (k + 1)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hle := hg_anti k hk
      rw [abs_of_nonpos (by linarith)]; ring
    rw [hcongr]
    clear hcongr h1
    induction b with
    | zero =>
      have : a = 0 := by omega
      subst this; simp
    | succ r ih =>
      by_cases har : a = r + 1
      · subst har; simp
      · have hIco : Finset.Ico a (r + 1) = insert r (Finset.Ico a r) := by
          ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hnot : r ∉ Finset.Ico a r := by simp
        rw [hIco, Finset.sum_insert hnot]
        have ihr := ih (by omega) (fun k hk => hg0 k (by
          have := Finset.mem_Icc.mp hk; exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩))
          (fun k hk => hg_anti k (by
            have := Finset.mem_Ico.mp hk; exact Finset.mem_Ico.mpr ⟨this.1, by omega⟩))
          (fun k hk => hF k (by
            have := Finset.mem_Icc.mp hk; exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩))
        linarith
  have hgb : |g b| = g b := abs_of_nonneg (hg0 b (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩))
  rw [htele, hgb] at h1
  simpa only [add_sub_cancel] using h1

lemma abel_sum_Icc_monotone_nonneg {f g : ℕ → ℝ} {a b : ℕ} {M : ℝ}
    (hab : a ≤ b) (hM : 0 ≤ M)
    (hg0 : ∀ k ∈ Finset.Icc a b, 0 ≤ g k)
    (hg_mono : ∀ k ∈ Finset.Ico a b, g k ≤ g (k + 1))
    (hF : ∀ k ∈ Finset.Icc a b, |∑ n ∈ Finset.Icc a k, f n| ≤ M) :
    |∑ n ∈ Finset.Icc a b, f n * g n| ≤ M * (2 * g b) := by
  have h1 := abel_sum_Icc_bound (g := g) hab hM hF
  have htele : ∑ k ∈ Finset.Ico a b, |g (k + 1) - g k| = g b - g a := by
    have hcongr : ∑ k ∈ Finset.Ico a b, |g (k + 1) - g k| =
        ∑ k ∈ Finset.Ico a b, (g (k + 1) - g k) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      exact abs_of_nonneg (sub_nonneg.mpr (hg_mono k hk))
    rw [hcongr]
    clear hcongr h1
    induction b with
    | zero =>
      have : a = 0 := by omega
      subst this; simp
    | succ r ih =>
      by_cases har : a = r + 1
      · subst har; simp
      · have hIco : Finset.Ico a (r + 1) = insert r (Finset.Ico a r) := by
          ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hnot : r ∉ Finset.Ico a r := by simp
        rw [hIco, Finset.sum_insert hnot]
        have ihr := ih (by omega) (fun k hk => hg0 k (by
          have := Finset.mem_Icc.mp hk; exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩))
          (fun k hk => hg_mono k (by
            have := Finset.mem_Ico.mp hk; exact Finset.mem_Ico.mpr ⟨this.1, by omega⟩))
          (fun k hk => hF k (by
            have := Finset.mem_Icc.mp hk; exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩))
        linarith
  have hgb : |g b| = g b := abs_of_nonneg (hg0 b (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩))
  have hga : 0 ≤ g a := hg0 a (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩)
  rw [htele, hgb] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left (by linarith) hM)

/-- Real-valued coprime Möbius sum bound from `GoldbachQuasiRh.q9r` at `Θ = 1/2`, `eps = 1/100`. -/
lemma moebius_coprime_prefix_bound (hGRH : GoldbachQuasiRh.q7f (1 / 2 : ℝ)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (H X : ℕ), 1 ≤ H → 1 ≤ X →
      |∑ n ∈ Finset.Icc 1 X,
          if Nat.Coprime n H then ((ArithmeticFunction.moebius n : ℤ) : ℝ) else 0| ≤
        C * (H : ℝ) ^ (1 / 100 : ℝ) * (X : ℝ) ^ (76 / 100 : ℝ) := by
  obtain ⟨C0, hC0, hq9r⟩ := GoldbachQuasiRh.q9r (Θ := (1 / 2 : ℝ)) (eps := (1 / 100 : ℝ))
    (by norm_num) (by norm_num) hGRH (by norm_num)
  refine ⟨2 * C0, by linarith, fun H X hH hX => ?_⟩
  haveI : NeZero (1 : ℕ) := ⟨one_ne_zero⟩
  haveI : NeZero H := ⟨by omega⟩
  have h := hq9r 1 H X hX (1 : DirichletCharacter ℂ 1) 0
  have hq0a : GoldbachQuasiRh.q0a (1 / 2 : ℝ) + (1 / 100 : ℝ) = (76 / 100 : ℝ) := by
    unfold GoldbachQuasiRh.q0a; norm_num
  rw [hq0a] at h
  have hsum_eq :
      ∑ n ∈ Finset.Icc 1 X,
        (1 : DirichletCharacter ℂ 1) (n : ZMod 1) *
          (if Nat.Coprime n H then (1 : ℂ) else 0) *
          ((ArithmeticFunction.moebius n : ℤ) : ℂ) *
          (n : ℂ) ^ (((0 : ℝ) : ℂ) * Complex.I) =
      (((∑ n ∈ Finset.Icc 1 X,
          if Nat.Coprime n H then ((ArithmeticFunction.moebius n : ℤ) : ℝ) else 0 : ℝ) : ℂ)) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hchi : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 := by
      have hu : IsUnit (n : ZMod 1) := by
        rw [Subsingleton.elim (n : ZMod 1) (1 : ZMod 1)]; exact isUnit_one
      exact MulChar.one_apply hu
    have hpow : (n : ℂ) ^ (((0 : ℝ) : ℂ) * Complex.I) = 1 := by
      simp
    rw [hchi, hpow, one_mul, mul_one]
    split_ifs <;> simp
  have hnorm :
      |∑ n ∈ Finset.Icc 1 X,
        if Nat.Coprime n H then ((ArithmeticFunction.moebius n : ℤ) : ℝ) else 0| =
      ‖∑ n ∈ Finset.Icc 1 X,
        (1 : DirichletCharacter ℂ 1) (n : ZMod 1) *
          (if Nat.Coprime n H then (1 : ℂ) else 0) *
          ((ArithmeticFunction.moebius n : ℤ) : ℂ) *
          (n : ℂ) ^ (((0 : ℝ) : ℂ) * Complex.I)‖ := by
    rw [hsum_eq, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm]
  refine h.trans ?_
  have h2pow : (2 : ℝ) ^ (1 / 100 : ℝ) ≤ 2 := by
    calc (2 : ℝ) ^ (1 / 100 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have hH0 : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
  have hX0 : (0 : ℝ) ≤ (X : ℝ) ^ (76 / 100 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg X) _
  have hrhs : (((1 : ℕ) : ℝ) * (H : ℝ) * (2 + |(0 : ℝ)|)) ^ (1 / 100 : ℝ) =
      (2 : ℝ) ^ (1 / 100 : ℝ) * (H : ℝ) ^ (1 / 100 : ℝ) := by
    simp only [Nat.cast_one, one_mul, abs_zero, add_zero]
    rw [mul_comm, Real.mul_rpow (by norm_num) hH0]
  rw [hrhs]
  have hHp : 0 ≤ (H : ℝ) ^ (1 / 100 : ℝ) := Real.rpow_nonneg hH0 _
  nlinarith [mul_le_mul_of_nonneg_right h2pow (mul_nonneg hHp hX0)]

lemma moebius_coprime_Icc_bound (hGRH : GoldbachQuasiRh.q7f (1 / 2 : ℝ)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (H a b : ℕ), 1 ≤ H → 1 ≤ a → a ≤ b →
      |∑ n ∈ Finset.Icc a b,
          if Nat.Coprime n H then ((ArithmeticFunction.moebius n : ℤ) : ℝ) else 0| ≤
        C * (H : ℝ) ^ (1 / 100 : ℝ) * (b : ℝ) ^ (76 / 100 : ℝ) := by
  obtain ⟨C, hC, hpre⟩ := moebius_coprime_prefix_bound hGRH
  refine ⟨2 * C, by linarith, fun H a b hH ha hab => ?_⟩
  let f : ℕ → ℝ := fun n => if Nat.Coprime n H then ((ArithmeticFunction.moebius n : ℤ) : ℝ) else 0
  by_cases ha1 : a = 1
  · subst ha1
    have h1 := hpre H b hH (by omega)
    have hnn : 0 ≤ C * (H : ℝ) ^ (1 / 100 : ℝ) * (b : ℝ) ^ (76 / 100 : ℝ) := by positivity
    linarith
  · have hsplit : ∑ n ∈ Finset.Icc 1 b, f n =
        (∑ n ∈ Finset.Icc 1 (a - 1), f n) + ∑ n ∈ Finset.Icc a b, f n := by
      have hunion : Finset.Icc 1 b = Finset.Icc 1 (a - 1) ∪ Finset.Icc a b := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 (a - 1)) (Finset.Icc a b) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_Icc] at hk1 hk2; omega
      rw [hunion, Finset.sum_union hdisj]
    have hsub : ∑ n ∈ Finset.Icc a b, f n =
        (∑ n ∈ Finset.Icc 1 b, f n) - ∑ n ∈ Finset.Icc 1 (a - 1), f n := by linarith
    rw [hsub]
    have h1 := hpre H b hH (by omega)
    have h2 := hpre H (a - 1) hH (by omega)
    have hab_r : ((a - 1 : ℕ) : ℝ) ^ (76 / 100 : ℝ) ≤ (b : ℝ) ^ (76 / 100 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (show a - 1 ≤ b by omega)) (by norm_num)
    have hCH : 0 ≤ C * (H : ℝ) ^ (1 / 100 : ℝ) := by positivity
    have h2' : |∑ n ∈ Finset.Icc 1 (a - 1), f n| ≤
        C * (H : ℝ) ^ (1 / 100 : ℝ) * (b : ℝ) ^ (76 / 100 : ℝ) :=
      h2.trans (mul_le_mul_of_nonneg_left hab_r hCH)
    calc
      |(∑ n ∈ Finset.Icc 1 b, f n) - ∑ n ∈ Finset.Icc 1 (a - 1), f n|
        ≤ |∑ n ∈ Finset.Icc 1 b, f n| + |∑ n ∈ Finset.Icc 1 (a - 1), f n| := abs_sub _ _
      _ ≤ _ := by linarith

/-- `log k / k` is nonincreasing for `k ≥ 3`. -/
lemma log_div_antitone {k : ℕ} (hk : 3 ≤ k) :
    Real.log ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log (k : ℝ) / (k : ℝ) := by
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < (k : ℝ) := by linarith
  have hk10 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  rw [div_le_div_iff₀ hk10 hk0]
  have hlog3 : (1 : ℝ) ≤ Real.log (k : ℝ) := by
    have he : Real.exp 1 ≤ (k : ℝ) := (Real.exp_one_lt_three.le).trans hkR
    have := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have hdiff : Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ 1 / (k : ℝ) := by
    rw [← Real.log_div hk10.ne' hk0.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos hk10 hk0)
    have h2 : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = 1 / (k : ℝ) := by
      push_cast; field_simp; ring
    linarith
  have hmul : (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hdiff hk0.le
    rwa [mul_one_div_cancel hk0.ne'] at this
  push_cast at hmul ⊢
  nlinarith

/-- Trivial upper-cutoff case: when `N ^ 98 * (2 ^ j) ^ 200 ≥ N ^ 200`, `discrepancyMod N j = 0`. -/
lemma discrepancyMod_eq_zero_of_large_j {N j : ℕ}
    (hbig : N ^ (200 : ℕ) ≤ N ^ (98 : ℕ) * (2 ^ j) ^ (200 : ℕ)) :
    discrepancyMod N j = 0 := by
  unfold discrepancyMod
  refine Finset.sum_eq_zero fun q hq => ?_
  have hqj : 2 ^ j ≤ q := (Finset.mem_filter.mp hq).2.2.1
  have hemp : nSet N q = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro n hn
    obtain ⟨hnI, hlt, _⟩ := Finset.mem_filter.mp hn
    have hsub_le : N - n ≤ N := Nat.sub_le N n
    have hpow1 : (N - n) ^ (200 : ℕ) ≤ N ^ (200 : ℕ) := Nat.pow_le_pow_left hsub_le 200
    have hpow2 : (2 ^ j) ^ (200 : ℕ) ≤ q ^ (200 : ℕ) := Nat.pow_le_pow_left hqj 200
    have hpow3 : N ^ (98 : ℕ) * (2 ^ j) ^ (200 : ℕ) ≤ N ^ (98 : ℕ) * q ^ (200 : ℕ) :=
      Nat.mul_le_mul_left _ hpow2
    omega
  rw [hemp, Finset.sum_empty]

/-- Trivial lower-cutoff case: when `(2 ^ j) ^ 200 ≤ N ^ 96`, both `term1` and `term2` are `O(N^{0.975} (log N)^3)`. -/
lemma abs_discrepancyMod_of_small_j {N j : ℕ} (hN : 16 ≤ N)
    (hsmall : (2 ^ j) ^ (200 : ℕ) ≤ N ^ (96 : ℕ)) :
    |discrepancyMod N j| ≤ 20 * (N : ℝ) ^ (975 / 1000 : ℝ) * (Real.log (N : ℝ)) ^ 3 := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hlogN1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have he : Real.exp 1 ≤ (N : ℝ) := (Real.exp_one_lt_three.le).trans (by exact_mod_cast (show 3 ≤ N by omega))
    have := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have h2j_le : ((2 ^ j : ℕ) : ℝ) ≤ (N : ℝ) ^ (48 / 100 : ℝ) := by
    have h1 : (((2 ^ j : ℕ) : ℝ) ^ ((200 : ℕ) : ℝ)) ≤ (N : ℝ) ^ ((96 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast, Real.rpow_natCast]
      exact_mod_cast hsmall
    have h2 : (((2 ^ j : ℕ) : ℝ)) = (((2 ^ j : ℕ) : ℝ) ^ ((200 : ℕ) : ℝ)) ^ (1 / 200 : ℝ) := by
      rw [← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
    rw [h2]
    calc
      (((2 ^ j : ℕ) : ℝ) ^ ((200 : ℕ) : ℝ)) ^ (1 / 200 : ℝ)
        ≤ ((N : ℝ) ^ ((96 : ℕ) : ℝ)) ^ (1 / 200 : ℝ) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) h1 (by norm_num)
      _ = (N : ℝ) ^ (48 / 100 : ℝ) := by
          rw [← Real.rpow_mul hN0.le]; norm_num
  have hm_bound : ∀ q ∈ qSet N j, ∀ n ∈ nSet N q,
      ((N - n : ℕ) : ℝ) ≤ (q : ℝ) * (N : ℝ) ^ (495 / 1000 : ℝ) := by
    intro q _ n hn
    have hle := (Finset.mem_filter.mp hn).2.2
    have h1 : (((N - n : ℕ) : ℝ) ^ ((200 : ℕ) : ℝ)) ≤ (N : ℝ) ^ ((99 : ℕ) : ℝ) * (q : ℝ) ^ ((200 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast]
      exact_mod_cast hle
    have h2 : ((N - n : ℕ) : ℝ) = (((N - n : ℕ) : ℝ) ^ ((200 : ℕ) : ℝ)) ^ (1 / 200 : ℝ) := by
      rw [← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
    rw [h2]
    calc
      (((N - n : ℕ) : ℝ) ^ ((200 : ℕ) : ℝ)) ^ (1 / 200 : ℝ)
        ≤ ((N : ℝ) ^ ((99 : ℕ) : ℝ) * (q : ℝ) ^ ((200 : ℕ) : ℝ)) ^ (1 / 200 : ℝ) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) h1 (by norm_num)
      _ = ((N : ℝ) ^ ((99 : ℕ) : ℝ)) ^ (1 / 200 : ℝ) * ((q : ℝ) ^ ((200 : ℕ) : ℝ)) ^ (1 / 200 : ℝ) :=
          Real.mul_rpow (Real.rpow_nonneg hN0.le _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = (q : ℝ) * (N : ℝ) ^ (495 / 1000 : ℝ) := by
          rw [← Real.rpow_mul hN0.le, ← Real.rpow_mul (Nat.cast_nonneg _)]
          norm_num; ring
  -- Bound |term1| and |term2| directly
  have hT1 : |term1 N j| ≤ 2 * (N : ℝ) ^ (975 / 1000 : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
    unfold term1
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hinner : ∀ q ∈ qSet N j,
        |∑ n ∈ nSet N q,
          ((ArithmeticFunction.moebius q : ℤ) : ℝ) *
            ArithmeticFunction.vonMangoldt n *
            ((ArithmeticFunction.moebius (N - n) : ℤ) : ℝ) *
            Real.log ((q : ℝ) / ((N - n : ℕ) : ℝ)) *
            (if Nat.mod n q = Nat.mod N q then (1 : ℝ) else 0)| ≤
          (N : ℝ) ^ (495 / 1000 : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
      intro q hq
      have hqI := Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hsub : (nSet N q).filter (fun n => Nat.mod n q = Nat.mod N q) ⊆
          (Finset.Icc 1 (Nat.floor ((N : ℝ) ^ (495 / 1000 : ℝ)))).image (fun r => N - q * r) := by
        intro n hn
        obtain ⟨hnS, hmod⟩ := Finset.mem_filter.mp hn
        have hnI := Finset.mem_Ico.mp (Finset.mem_filter.mp hnS).1
        have hdvd : q ∣ (N - n) := (mod_eq_iff_dvd_sub hnI.2.le).mp hmod
        rcases hdvd with ⟨r, hr⟩
        refine Finset.mem_image.mpr ⟨r, ?_, by omega⟩
        rw [Finset.mem_Icc]
        have hr_pos : 1 ≤ r := by
          by_contra h0
          have hr0 : r = 0 := by omega
          rw [hr0, mul_zero] at hr
          omega
        have hqr_le := hm_bound q hq n hnS
        rw [hr, Nat.cast_mul] at hqr_le
        have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqI.1
        have hr_le : (r : ℝ) ≤ (N : ℝ) ^ (495 / 1000 : ℝ) := by
          nlinarith
        exact ⟨hr_pos, Nat.le_floor hr_le⟩
      have hterm_le : ∀ n ∈ nSet N q,
          |((ArithmeticFunction.moebius q : ℤ) : ℝ) *
            ArithmeticFunction.vonMangoldt n *
            ((ArithmeticFunction.moebius (N - n) : ℤ) : ℝ) *
            Real.log ((q : ℝ) / ((N - n : ℕ) : ℝ)) *
            (if Nat.mod n q = Nat.mod N q then (1 : ℝ) else 0)| ≤
          if Nat.mod n q = Nat.mod N q then (Real.log (N : ℝ)) ^ 2 else 0 := by
        intro n hn
        have hnI := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
        split_ifs with hmod
        · rw [mul_one, abs_mul, abs_mul, abs_mul]
          have h1 := abs_moebius_real_le_one q
          have h2 : |ArithmeticFunction.vonMangoldt n| ≤ Real.log (N : ℝ) := by
            rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            exact vonMangoldt_le_log_of_lt hnI.2 (by omega)
          have h3 := abs_moebius_real_le_one (N - n)
          have h4 := abs_log_div_le_log hqI.1 hqI.2.le (show 1 ≤ N - n by omega) (Nat.sub_le N n)
          have hlog0 : 0 ≤ Real.log (N : ℝ) := by linarith
          calc
            |((ArithmeticFunction.moebius q : ℤ) : ℝ)| * |ArithmeticFunction.vonMangoldt n| *
                |((ArithmeticFunction.moebius (N - n) : ℤ) : ℝ)| *
                |Real.log ((q : ℝ) / ((N - n : ℕ) : ℝ))|
              ≤ 1 * Real.log (N : ℝ) * 1 * Real.log (N : ℝ) := by gcongr
            _ = (Real.log (N : ℝ)) ^ 2 := by ring
        · simp
      calc
        ∑ n ∈ nSet N q, _ ≤ ∑ n ∈ nSet N q, (if Nat.mod n q = Nat.mod N q then (Real.log (N : ℝ)) ^ 2 else 0) :=
          Finset.sum_le_sum hterm_le
        _ = (((nSet N q).filter (fun n => Nat.mod n q = Nat.mod N q)).card : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ ≤ (((Finset.Icc 1 (Nat.floor ((N : ℝ) ^ (495 / 1000 : ℝ)))).card : ℕ) : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          have hc : ((nSet N q).filter (fun n => Nat.mod n q = Nat.mod N q)).card ≤
              (Finset.Icc 1 (Nat.floor ((N : ℝ) ^ (495 / 1000 : ℝ)))).card :=
            (Finset.card_le_card hsub).trans Finset.card_image_le
          exact_mod_cast hc
        _ ≤ (N : ℝ) ^ (495 / 1000 : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          rw [Nat.card_Icc, Nat.add_sub_cancel]
          exact Nat.floor_le (by positivity)
    calc
      ∑ q ∈ qSet N j, _ ≤ ∑ _q ∈ qSet N j, ((N : ℝ) ^ (495 / 1000 : ℝ) * (Real.log (N : ℝ)) ^ 2) :=
        Finset.sum_le_sum hinner
      _ = ((qSet N j).card : ℝ) * ((N : ℝ) ^ (495 / 1000 : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (N : ℝ) ^ (48 / 100 : ℝ)) * ((N : ℝ) ^ (495 / 1000 : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hqcard : (qSet N j).card ≤ 2 ^ j := by
          have hsub : qSet N j ⊆ Finset.Ico (2 ^ j) (2 ^ (j + 1)) := by
            intro q hq
            have := (Finset.mem_filter.mp hq).2.2
            exact Finset.mem_Ico.mpr this
          have hc := Finset.card_le_card hsub
          rw [Nat.card_Ico] at hc
          have : 2 ^ (j + 1) - 2 ^ j = 2 ^ j := by rw [pow_succ]; omega
          omega
        have h1 : ((qSet N j).card : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast hqcard
        linarith [h2j_le, Real.rpow_nonneg hN0.le (48 / 100 : ℝ)]
      _ = 2 * (N : ℝ) ^ (975 / 1000 : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
        have hpow : (N : ℝ) ^ (48 / 100 : ℝ) * (N : ℝ) ^ (495 / 1000 : ℝ) = (N : ℝ) ^ (975 / 1000 : ℝ) := by
          rw [← Real.rpow_add hN0]; norm_num
        calc
          2 * (N : ℝ) ^ (48 / 100 : ℝ) * ((N : ℝ) ^ (495 / 1000 : ℝ) * (Real.log (N : ℝ)) ^ 2)
            = 2 * ((N : ℝ) ^ (48 / 100 : ℝ) * (N : ℝ) ^ (495 / 1000 : ℝ)) * (Real.log (N : ℝ)) ^ 2 := by ring
          _ = 2 * (N : ℝ) ^ (975 / 1000 : ℝ) * (Real.log (N : ℝ)) ^ 2 := by rw [hpow]
  have hT2 : |term2 N j| ≤ 16 * (N : ℝ) ^ (975 / 1000 : ℝ) * (Real.log (N : ℝ)) ^ 3 := by
    unfold term2
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hinner : ∀ q ∈ qSet N j,
        |∑ n ∈ nSet N q,
          ((ArithmeticFunction.moebius q : ℤ) : ℝ) *
            ArithmeticFunction.vonMangoldt n *
            ((ArithmeticFunction.moebius (N - n) : ℤ) : ℝ) *
            Real.log ((q : ℝ) / ((N - n : ℕ) : ℝ)) *
            (1 / (Nat.totient q : ℝ))| ≤
          (if Squarefree q then ((q : ℝ) / (Nat.totient q : ℝ)) else 0) *
            ((N : ℝ) ^ (495 / 1000 : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
      intro q hq
      have hqI := Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1
      by_cases hsq : Squarefree q
      · rw [if_pos hsq]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hcard : ((nSet N q).card : ℝ) ≤ (q : ℝ) * (N : ℝ) ^ (495 / 1000 : ℝ) := by
          have hsub : (nSet N q) ⊆
              (Finset.Icc 1 (Nat.floor ((q : ℝ) * (N : ℝ) ^ (495 / 1000 : ℝ)))).image (fun m => N - m) := by
            intro n hn
            have hnI := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
            refine Finset.mem_image.mpr ⟨N - n, ?_, by omega⟩
            rw [Finset.mem_Icc]
            exact ⟨by omega, Nat.le_floor (hm_bound q hq n hn)⟩
          have hc : (nSet N q).card ≤ (Finset.Icc 1 (Nat.floor ((q : ℝ) * (N : ℝ) ^ (495 / 1000 : ℝ)))).card :=
            (Finset.card_le_card hsub).trans Finset.card_image_le
          rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
          exact (show ((nSet N q).card : ℝ) ≤ (Nat.floor ((q : ℝ) * (N : ℝ) ^ (495 / 1000 : ℝ)) : ℝ) by
            exact_mod_cast hc).trans (Nat.floor_le (by positivity))
        have hterm : ∀ n ∈ nSet N q,
            |((ArithmeticFunction.moebius q : ℤ) : ℝ) *
              ArithmeticFunction.vonMangoldt n *
              ((ArithmeticFunction.moebius (N - n) : ℤ) : ℝ) *
              Real.log ((q : ℝ) / ((N - n : ℕ) : ℝ)) *
              (1 / (Nat.totient q : ℝ))| ≤
            (Real.log (N : ℝ)) ^ 2 / (Nat.totient q : ℝ) := by
          intro n hn
          have hnI := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
          rw [abs_mul, abs_mul, abs_mul, abs_mul,
            abs_of_nonneg (show (0 : ℝ) ≤ 1 / (Nat.totient q : ℝ) by positivity)]
          have h1 := abs_moebius_real_le_one q
          have h2 : |ArithmeticFunction.vonMangoldt n| ≤ Real.log (N : ℝ) := by
            rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            exact vonMangoldt_le_log_of_lt hnI.2 (by omega)
          have h3 := abs_moebius_real_le_one (N - n)
          have h4 := abs_log_div_le_log hqI.1 hqI.2.le (show 1 ≤ N - n by omega) (Nat.sub_le N n)
          have hlog0 : 0 ≤ Real.log (N : ℝ) := by linarith
          have hphi0 : (0 : ℝ) ≤ 1 / (Nat.totient q : ℝ) := by positivity
          calc
            |((ArithmeticFunction.moebius q : ℤ) : ℝ)| * |ArithmeticFunction.vonMangoldt n| *
                |((ArithmeticFunction.moebius (N - n) : ℤ) : ℝ)| *
                |Real.log ((q : ℝ) / ((N - n : ℕ) : ℝ))| * (1 / (Nat.totient q : ℝ))
              ≤ 1 * Real.log (N : ℝ) * 1 * Real.log (N : ℝ) * (1 / (Nat.totient q : ℝ)) := by gcongr
            _ = (Real.log (N : ℝ)) ^ 2 / (Nat.totient q : ℝ) := by ring
        calc
          ∑ n ∈ nSet N q, _ ≤ ∑ _n ∈ nSet N q, ((Real.log (N : ℝ)) ^ 2 / (Nat.totient q : ℝ)) :=
            Finset.sum_le_sum hterm
          _ = ((nSet N q).card : ℝ) * ((Real.log (N : ℝ)) ^ 2 / (Nat.totient q : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((q : ℝ) * (N : ℝ) ^ (495 / 1000 : ℝ)) * ((Real.log (N : ℝ)) ^ 2 / (Nat.totient q : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = ((q : ℝ) / (Nat.totient q : ℝ)) * ((N : ℝ) ^ (495 / 1000 : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
            ring
      · rw [if_neg hsq, zero_mul]
        have hmu0 : ArithmeticFunction.moebius q = 0 := by
          rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
        simp [hmu0]
    -- Bound ∑_{q ∈ qSet N j, Squarefree q} q / φ(q) ≤ 8 * 2^j
    let Q := 2 ^ (j + 1)
    have hqphi : ∑ q ∈ qSet N j, (if Squarefree q then (q : ℝ) / (Nat.totient q : ℝ) else 0) ≤
        8 * ((2 ^ j : ℕ) : ℝ) := by
      have hsub : (qSet N j).filter Squarefree ⊆ (Finset.Icc 1 Q).filter Squarefree := by
        intro q hq
        obtain ⟨hqS, hsq⟩ := Finset.mem_filter.mp hq
        have hq1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hqS).1).1
        have hq2 := (Finset.mem_filter.mp hqS).2.2.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq1, hq2.le⟩, hsq⟩
      rw [← Finset.sum_filter]
      calc
        ∑ q ∈ (qSet N j).filter Squarefree, (q : ℝ) / (Nat.totient q : ℝ)
          ≤ ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree, (q : ℝ) / (Nat.totient q : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ = ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree, ∑ a ∈ q.divisors, (1 : ℝ) / (Nat.totient a : ℝ) :=
            Finset.sum_congr rfl fun q hq => squarefree_div_totient_eq_sum q (Finset.mem_filter.mp hq).2
        _ ≤ ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ q.divisors, (1 : ℝ) / (Nat.totient a : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
              Finset.sum_nonneg fun _ _ => by positivity
        _ = ∑ a ∈ Finset.Icc 1 Q, (((Finset.Icc 1 Q).filter (fun q => a ∣ q)).card : ℝ) *
              ((1 : ℝ) / (Nat.totient a : ℝ)) := by
            have hswap : ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ q.divisors, (1 : ℝ) / (Nat.totient a : ℝ) =
                ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ Finset.Icc 1 Q,
                  if a ∣ q then (1 : ℝ) / (Nat.totient a : ℝ) else 0 := by
              refine Finset.sum_congr rfl fun q hq => ?_
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ (fun _ _ => rfl)
              ext a
              have hqI := Finset.mem_Icc.mp hq
              simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
              constructor
              · rintro ⟨haq, hq0⟩
                have ha1 : 1 ≤ a := Nat.pos_of_dvd_of_pos haq (by omega)
                exact ⟨⟨ha1, (Nat.le_of_dvd (by omega) haq).trans hqI.2⟩, haq⟩
              · rintro ⟨_, haq⟩
                exact ⟨haq, by omega⟩
            rw [hswap, Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ a ∈ Finset.Icc 1 Q, ((Q : ℝ) / (a : ℝ)) * ((1 : ℝ) / (Nat.totient a : ℝ)) := by
            refine Finset.sum_le_sum fun a ha => ?_
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
            have hsub_m : (Finset.Icc 1 Q).filter (fun q => a ∣ q) ⊆
                (Finset.Icc 1 (Q / a)).image (fun k => a * k) := by
              intro q hq
              obtain ⟨hqI, haq⟩ := Finset.mem_filter.mp hq
              rcases haq with ⟨k, rfl⟩
              have hq1 := (Finset.mem_Icc.mp hqI).1
              have hq2 := (Finset.mem_Icc.mp hqI).2
              refine Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
              · by_contra h0
                have hk0 : k = 0 := by omega
                rw [hk0, mul_zero] at hq1
                omega
              · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hq2)
            have hc : ((Finset.Icc 1 Q).filter (fun q => a ∣ q)).card ≤ Q / a := by
              calc
                ((Finset.Icc 1 Q).filter (fun q => a ∣ q)).card
                  ≤ ((Finset.Icc 1 (Q / a)).image (fun k => a * k)).card := Finset.card_le_card hsub_m
                _ ≤ (Finset.Icc 1 (Q / a)).card := Finset.card_image_le
                _ = Q / a := by rw [Nat.card_Icc, Nat.add_sub_cancel]
            have h1 : (((Finset.Icc 1 Q).filter (fun q => a ∣ q)).card : ℝ) ≤ ((Q / a : ℕ) : ℝ) := by
              exact_mod_cast hc
            exact h1.trans (Nat.cast_div_le)
        _ = (Q : ℝ) * ∑ a ∈ Finset.Icc 1 Q, (1 : ℝ) / ((a : ℝ) * (Nat.totient a : ℝ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => by ring
        _ ≤ (Q : ℝ) * 4 := mul_le_mul_of_nonneg_left (sum_inv_mul_totient_Icc_le Q) (Nat.cast_nonneg _)
        _ = 8 * ((2 ^ j : ℕ) : ℝ) := by
            dsimp [Q]; rw [pow_succ]; push_cast; ring
    calc
      ∑ q ∈ qSet N j, _
        ≤ ∑ q ∈ qSet N j, ((if Squarefree q then ((q : ℝ) / (Nat.totient q : ℝ)) else 0) *
            ((N : ℝ) ^ (495 / 1000 : ℝ) * (Real.log (N : ℝ)) ^ 2)) :=
          Finset.sum_le_sum hinner
      _ = (∑ q ∈ qSet N j, if Squarefree q then (q : ℝ) / (Nat.totient q : ℝ) else 0) *
            ((N : ℝ) ^ (495 / 1000 : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
          rw [Finset.sum_mul]
      _ ≤ (8 * (N : ℝ) ^ (48 / 100 : ℝ)) * ((N : ℝ) ^ (495 / 1000 : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact hqphi.trans (mul_le_mul_of_nonneg_left h2j_le (by norm_num))
      _ = 8 * (N : ℝ) ^ (975 / 1000 : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
          have hpow : (N : ℝ) ^ (48 / 100 : ℝ) * (N : ℝ) ^ (495 / 1000 : ℝ) = (N : ℝ) ^ (975 / 1000 : ℝ) := by
            rw [← Real.rpow_add hN0]; norm_num
          calc
            8 * (N : ℝ) ^ (48 / 100 : ℝ) * ((N : ℝ) ^ (495 / 1000 : ℝ) * (Real.log (N : ℝ)) ^ 2)
              = 8 * ((N : ℝ) ^ (48 / 100 : ℝ) * (N : ℝ) ^ (495 / 1000 : ℝ)) * (Real.log (N : ℝ)) ^ 2 := by ring
            _ = 8 * (N : ℝ) ^ (975 / 1000 : ℝ) * (Real.log (N : ℝ)) ^ 2 := by rw [hpow]
      _ ≤ 16 * (N : ℝ) ^ (975 / 1000 : ℝ) * (Real.log (N : ℝ)) ^ 3 := by
          have hnn : 0 ≤ (N : ℝ) ^ (975 / 1000 : ℝ) * (Real.log (N : ℝ)) ^ 2 := by positivity
          have h3 : (Real.log (N : ℝ)) ^ 2 ≤ (Real.log (N : ℝ)) ^ 3 := by nlinarith
          nlinarith [Real.rpow_nonneg hN0.le (975 / 1000 : ℝ)]
  rw [discrepancyMod_eq_sub]
  have h1 : |term1 N j - term2 N j| ≤ |term1 N j| + |term2 N j| := abs_sub _ _
  have h3 : (Real.log (N : ℝ)) ^ 2 ≤ (Real.log (N : ℝ)) ^ 3 := by nlinarith
  have hnn : 0 ≤ (N : ℝ) ^ (975 / 1000 : ℝ) := Real.rpow_nonneg hN0.le _
  nlinarith

end
end RedAMovingCut
