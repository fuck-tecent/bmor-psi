import Mathlib
import Conjectures.Goldbach.KcOmegaChainPattern
import Conjectures.Goldbach.KcOmegaSatheTarget.Prop1110
import Conjectures.Goldbach.KcOmegaSatheTarget.Convert

/-!
# Lemma 11.9 at a target: the weight `W` of (11.12) has values in `[0,1]`, it counts only
integers `N - p` with `Ω(N - p) = j` (squarefree case: up to integers divisible by the square of
a prime exceeding `e^{λ0}`), and `H⋆ ≥ 0`.  Block `Blk1110W` of Prop1110.lean.
-/

namespace KcSatheTarget

noncomputable section

open Finset Filter
open scoped Classical

/-! ## The twin prime constant is positive -/

lemma twin_factor_pos (p : ℕ) :
    0 < (if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) := by
  split_ifs with h
  · have hp : (3 : ℝ) ≤ p := by exact_mod_cast h.2
    have h1 : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have h2 : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h1
    linarith
  · norm_num

lemma twin_log_bound (p : ℕ) :
    ‖Real.log (if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1)‖ ≤
      5 * (1 / (p : ℝ) ^ 2) := by
  split_ifs with h
  · have hp : (3 : ℝ) ≤ p := by exact_mod_cast h.2
    set x : ℝ := 1 / ((p : ℝ) - 1) ^ 2 with hx
    have hx0 : 0 ≤ x := by positivity
    have h4 : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have hx4 : x ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
    have hpos : 0 < 1 - x := by linarith
    have hle0 : Real.log (1 - x) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
    have hge : 1 - (1 - x)⁻¹ ≤ Real.log (1 - x) := by
      have := Real.one_sub_inv_le_log_of_pos hpos
      exact this
    have hinv : (1 - x)⁻¹ ≤ 1 + 2 * x := by
      rw [inv_le_iff_one_le_mul₀ hpos]
      nlinarith
    rw [Real.norm_eq_abs, abs_of_nonpos hle0]
    have hxp : x ≤ 9 / 4 * (1 / (p : ℝ) ^ 2) := by
      rw [hx, div_le_iff₀ (by positivity)]
      have : (4 : ℝ) * (p : ℝ) ^ 2 ≤ 9 * ((p : ℝ) - 1) ^ 2 := by nlinarith
      field_simp
      nlinarith
    nlinarith
  · simp

lemma C2_pos : 0 < C2 := by
  have hs : Summable (fun p : ℕ =>
      Real.log (if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1)) := by
    refine Summable.of_norm_bounded ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left 5) ?_
    intro p
    exact twin_log_bound p
  rw [C2, ← Real.rexp_tsum_eq_tprod twin_factor_pos hs]
  exact Real.exp_pos _

lemma Sstar_ge (N : ℕ) : 2 * C2 ≤ Sstar N := by
  rw [Sstar]
  have h1 : 1 ≤ ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    refine Finset.prod_induction _ (fun x => 1 ≤ x)
      (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl ?_
    intro p hp
    have h2 : (2 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2
    rw [le_div_iff₀ (by linarith)]
    linarith
  have := C2_pos
  nlinarith


/-! ## A lower bound for `H⋆` -/

lemma mpow_fact_lower (R : ℝ) (hR : 0 < R) (m L2 : ℝ) (r : ℕ) (hL2 : 1 ≤ L2) (hm : L2 / 2 ≤ m)
    (hr1 : 1 ≤ r) (hr : (r : ℝ) ≤ R * L2) :
    Real.exp (-(R * Real.log (2 * R + 1)) * L2) ≤ m ^ r / (Nat.factorial r : ℝ) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr1
  have hm0 : 0 < m := by linarith
  have hfac : (Nat.factorial r : ℝ) ≤ (r : ℝ) ^ r := by exact_mod_cast Nat.factorial_le_pow r
  have hs0 : (0 : ℝ) < 1 / (2 * R + 1) := by positivity
  have hs1 : 1 / (2 * R + 1) ≤ (1 : ℝ) := by
    rw [div_le_one (by positivity)]
    linarith
  have ht : 1 / (2 * R + 1) ≤ m / r := by
    rw [div_le_div_iff₀ (by positivity) hr0]
    nlinarith
  calc Real.exp (-(R * Real.log (2 * R + 1)) * L2)
      = (1 / (2 * R + 1)) ^ (R * L2) := by
        rw [Real.rpow_def_of_pos hs0, one_div, Real.log_inv]
        ring_nf
    _ ≤ (1 / (2 * R + 1)) ^ (r : ℝ) := Real.rpow_le_rpow_of_exponent_ge hs0 hs1 hr
    _ = (1 / (2 * R + 1)) ^ r := Real.rpow_natCast _ _
    _ ≤ (m / r) ^ r := pow_le_pow_left₀ hs0.le ht r
    _ = m ^ r / (r : ℝ) ^ r := div_pow _ _ _
    _ ≤ m ^ r / (Nat.factorial r : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hfac

/-- `H⋆ ≥ 2 C₂ N L^{-κ-2}` with `κ = R log(2R+1)`, for `1 ≤ r' ≤ R L₂`. -/
lemma Hstar_lower (R : ℝ) (hR : 0 < R) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    1 ≤ Real.log (Real.log (N : ℝ)) ∧
    ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ R * Real.log (Real.log (N : ℝ)) →
      2 * C2 * (N : ℝ) * Real.log (N : ℝ) ^ (-(R * Real.log (2 * R + 1)) - 2) ≤ Hstar N r := by
  obtain ⟨N₀, hN₀⟩ := sN_small (1 / 2) (by norm_num)
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨hL2, hs, _⟩ := hN₀ N hN
  refine ⟨hL2, fun r hr1 hr => ?_⟩
  set L := Real.log (N : ℝ) with hLdef
  set L2 := Real.log L with hL2def
  have hL0 : 0 ≤ L := Real.log_natCast_nonneg N
  have hLpos : 0 < L := by
    rcases hL0.lt_or_eq with h | h
    · exact h
    · have : L2 = 0 := by rw [hL2def, ← h, Real.log_zero]
      linarith
  have hm : L2 / 2 ≤ mN N := by
    rw [mN]
    linarith
  have hk := mpow_fact_lower R hR (mN N) L2 r hL2 hm hr1 hr
  have hexp : Real.exp (-(R * Real.log (2 * R + 1)) * L2) = L ^ (-(R * Real.log (2 * R + 1))) := by
    rw [Real.rpow_def_of_pos hLpos, hL2def]
    ring_nf
  rw [hexp] at hk
  have hpow : L ^ (-(R * Real.log (2 * R + 1)) - 2) = L ^ (-(R * Real.log (2 * R + 1))) / L ^ 2 := by
    rw [Real.rpow_sub hLpos, Real.rpow_two]
  have hS := Sstar_ge N
  have hC := C2_pos
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hfac : (0 : ℝ) < (Nat.factorial r : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have hLsq : 0 < L ^ 2 := by positivity
  have hq0 : 0 ≤ L ^ (-(R * Real.log (2 * R + 1))) := Real.rpow_nonneg hL0 _
  rw [Hstar, hpow]
  have e1 : Sstar N * (N : ℝ) * mN N ^ r / ((Nat.factorial r : ℝ) * L ^ 2) =
      Sstar N * (N : ℝ) * (mN N ^ r / (Nat.factorial r : ℝ)) / L ^ 2 := by
    field_simp
  have e2 : 2 * C2 * (N : ℝ) * (L ^ (-(R * Real.log (2 * R + 1))) / L ^ 2) =
      2 * C2 * (N : ℝ) * L ^ (-(R * Real.log (2 * R + 1))) / L ^ 2 := by ring
  rw [e1, e2]
  apply div_le_div_of_nonneg_right _ hLsq.le
  have := Sstar_nonneg N
  exact mul_le_mul (mul_le_mul_of_nonneg_right hS hN0) hk hq0 (by positivity)

/-! ## Counting integers divisible by the square of a large prime -/

lemma tele_sum (Y : ℕ) (hY : 1 ≤ Y) : ∀ M : ℕ,
    ∑ l ∈ Finset.Ioc Y M, (1 : ℝ) / (l : ℝ) ^ 2 ≤ 1 / (Y : ℝ) - 1 / (max M Y : ℝ) := by
  intro M
  induction M with
  | zero =>
    have : Finset.Ioc Y 0 = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [this, Finset.sum_empty]
    simp
  | succ M ih =>
    by_cases hMY : M + 1 ≤ Y
    · have : Finset.Ioc Y (M + 1) = ∅ := Finset.Ioc_eq_empty (by omega)
      rw [this, Finset.sum_empty, max_eq_right (by exact_mod_cast hMY)]
      simp
    · have hYM : Y ≤ M := by omega
      rw [Finset.sum_Ioc_succ_top hYM]
      rw [max_eq_left (by exact_mod_cast hYM)] at ih
      have hM1 : (Y : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : Y ≤ M + 1)
      rw [max_eq_left hM1]
      have hM0 : (1 : ℝ) ≤ M := by exact_mod_cast (le_trans hY hYM)
      have key : (1 : ℝ) / ((M + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (M : ℝ) - 1 / ((M + 1 : ℕ) : ℝ) := by
        push_cast
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
          (by positivity)]
        nlinarith
      linarith

lemma bad_count (N Y : ℕ) (hY : 1 ≤ Y) :
    ((((Finset.range (N + 1)).filter (fun n => n ≠ 0 ∧
      ∃ l : ℕ, Nat.Prime l ∧ Y < l ∧ l ^ 2 ∣ n)).card : ℕ) : ℝ) ≤ (N : ℝ) / (Y : ℝ) := by
  have hsub : (Finset.range (N + 1)).filter (fun n => n ≠ 0 ∧
      ∃ l : ℕ, Nat.Prime l ∧ Y < l ∧ l ^ 2 ∣ n) ⊆
      (Finset.Ioc Y N).biUnion (fun l => (Finset.range (N + 1)).filter
        (fun n => n ≠ 0 ∧ l ^ 2 ∣ n)) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_range] at hn
    obtain ⟨hnN, hn0, l, hl, hYl, hdvd⟩ := hn
    rw [Finset.mem_biUnion]
    have hl2 : l ≤ l ^ 2 := by nlinarith [hl.two_le]
    have hln : l ^ 2 ≤ n := Nat.le_of_dvd (by omega) hdvd
    refine ⟨l, Finset.mem_Ioc.mpr ⟨hYl, by omega⟩, ?_⟩
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨hnN, hn0, hdvd⟩
  have hc := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hc' : (((Finset.range (N + 1)).filter (fun n => n ≠ 0 ∧
      ∃ l : ℕ, Nat.Prime l ∧ Y < l ∧ l ^ 2 ∣ n)).card : ℝ) ≤
      ∑ l ∈ Finset.Ioc Y N, ((N / l ^ 2 : ℕ) : ℝ) := by
    have h2 : ∀ l, ((Finset.range (N + 1)).filter (fun n => n ≠ 0 ∧ l ^ 2 ∣ n)).card = N / l ^ 2 :=
      fun l => Nat.card_multiples' N (l ^ 2)
    simp only [h2] at hc
    exact_mod_cast hc
  refine hc'.trans ?_
  calc ∑ l ∈ Finset.Ioc Y N, ((N / l ^ 2 : ℕ) : ℝ)
      ≤ ∑ l ∈ Finset.Ioc Y N, (N : ℝ) * (1 / (l : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun l _ => ?_
        have := Nat.cast_div_le (α := ℝ) (m := N) (n := l ^ 2)
        push_cast at this
        rw [mul_one_div]
        exact this
    _ = (N : ℝ) * ∑ l ∈ Finset.Ioc Y N, 1 / (l : ℝ) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ (N : ℝ) * (1 / (Y : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        have := tele_sum Y hY N
        have h3 : 0 ≤ 1 / (max (N : ℝ) (Y : ℝ)) := by positivity
        linarith
    _ = (N : ℝ) / (Y : ℝ) := by ring


/-! ## The weight `W` -/

lemma gJ_nonneg (lam0 : ℝ) (N B : ℕ) (J : Finset ℕ) (h : ℕ) : 0 ≤ gJ lam0 N B J h := by
  unfold gJ
  apply mul_nonneg
  · exact Finset.prod_nonneg fun i _ => by split_ifs <;> norm_num
  · exact Finset.prod_nonneg fun i _ => by positivity

lemma cStar_nonneg (flat : Bool) (lam0 : ℝ) (N B k r : ℕ) (J : Finset ℕ) (d : ℕ) :
    0 ≤ cStar flat lam0 N B k r J d := by
  unfold cStar
  have h0 := gJ_nonneg lam0 N B J d
  split_ifs <;> simp [h0]

lemma cStar_le (flat : Bool) (lam0 : ℝ) (N B k r : ℕ) (J : Finset ℕ) (d : ℕ) :
    cStar flat lam0 N B k r J d ≤ gJ lam0 N B J d := by
  unfold cStar
  have h0 := gJ_nonneg lam0 N B J d
  split_ifs <;> simp [h0]

lemma cLam_nonneg (lam : ℝ) (N : ℕ) (cs : ℕ → ℝ) (hcs : ∀ d, 0 ≤ cs d) (n : ℕ) :
    0 ≤ cLam lam N cs n := by
  unfold cLam
  split_ifs
  · exact hcs _
  · exact le_rfl

lemma Pplus_mem (m : ℕ) (x : ℝ) (hx : 1 ≤ x) (h : x < (Pplus m : ℝ)) :
    Pplus m ∈ m.primeFactors := by
  unfold Pplus at h ⊢
  split_ifs with hne
  · exact Finset.max'_mem _ _
  · rw [dif_neg hne] at h
    push_cast at h
    linarith

lemma omegaI_mul (lam0 : ℝ) (N i d q : ℕ) (hq : q.Prime)
    (hqi : Real.exp (((2:ℕ)^i : ℝ) * lam0) < (q : ℝ)) (hd : d ≠ 0) :
    omegaI lam0 N i (d * q) = omegaI lam0 N i d := by
  unfold omegaI
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, hpr, hlo, hhi, hN, hdvd⟩
    have hpd : p ∣ d := by
      rcases (Nat.Prime.dvd_mul hpr).mp hdvd with h | h
      · exact h
      · have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hpr hq).mp h
        subst hpq
        linarith
    exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hpd), hpr, hlo, hhi, hN, hpd⟩
  · rintro ⟨_, hpr, hlo, hhi, hN, hpd⟩
    have hdq : d ≤ d * q := Nat.le_mul_of_pos_right d hq.pos
    have hpd' : p ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hpd
    exact ⟨by omega, hpr, hlo, hhi, hN, Dvd.dvd.mul_right hpd q⟩

lemma chains_sub {k B : ℕ} {J : Finset ℕ} (hJ : J ∈ chains k B) : J ⊆ Finset.Icc 1 B ∧ J.card = k := by
  unfold chains at hJ
  rw [Finset.mem_filter, Finset.mem_powersetCard] at hJ
  exact hJ.1

lemma gJ_mul (lam0 : ℝ) (N B k : ℕ) (J : Finset ℕ) (hJ : J ∈ chains k B) (d q : ℕ) (hq : q.Prime)
    (hqB : ∀ i, 1 ≤ i → i ≤ B → Real.exp (((2:ℕ)^i : ℝ) * lam0) < (q : ℝ)) (hd : d ≠ 0) :
    gJ lam0 N B J (d * q) = gJ lam0 N B J d := by
  have hJB := (chains_sub hJ).1
  unfold gJ
  congr 1
  · refine Finset.prod_congr rfl fun i hi => ?_
    have hi' : i ∈ Finset.Icc 1 B := (Finset.mem_filter.mp hi).1
    rw [Finset.mem_Icc] at hi'
    rw [omegaI_mul lam0 N i d q hq (hqB i hi'.1 hi'.2) hd]
  · refine Finset.prod_congr rfl fun i hi => ?_
    have hi' := Finset.mem_Icc.mp (hJB hi)
    rw [omegaI_mul lam0 N i d q hq (hqB i hi'.1 hi'.2) hd]

/-- the marks lie below `N^λ` -/
def MarksBelow (lam lam0 : ℝ) (N B : ℕ) : Prop :=
  ∀ i, 1 ≤ i → i ≤ B → Real.exp (((2:ℕ)^i : ℝ) * lam0) < (N : ℝ) ^ lam

lemma cLam_le_gJ (flat : Bool) (lam lam0 : ℝ) (N B k r : ℕ) (J : Finset ℕ) (hJ : J ∈ chains k B)
    (hN1 : 1 ≤ (N : ℝ) ^ lam) (hM : MarksBelow lam lam0 N B) (m : ℕ) :
    cLam lam N (cStar flat lam0 N B k r J) m ≤ gJ lam0 N B J m := by
  unfold cLam
  split_ifs with h
  · have hq := Pplus_mem m _ hN1 h
    have hqp : (Pplus m).Prime := Nat.prime_of_mem_primeFactors hq
    have hqd : Pplus m ∣ m := Nat.dvd_of_mem_primeFactors hq
    have hm0 : m ≠ 0 := (Nat.mem_primeFactors.mp hq).2.2
    have hd0 : m / Pplus m ≠ 0 := by
      intro h0
      rw [Nat.div_eq_zero_iff] at h0
      rcases h0 with h0 | h0
      · exact hqp.ne_zero h0
      · exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hqd) (by omega)
    have hqB : ∀ i, 1 ≤ i → i ≤ B → Real.exp (((2:ℕ)^i : ℝ) * lam0) < ((Pplus m : ℕ) : ℝ) :=
      fun i h1 h2 => lt_trans (hM i h1 h2) h
    have heq := gJ_mul lam0 N B k J hJ (m / Pplus m) (Pplus m) hqp hqB hd0
    rw [Nat.div_mul_cancel hqd] at heq
    rw [heq]
    exact cStar_le _ _ _ _ _ _ _ _
  · exact gJ_nonneg _ _ _ _ _

lemma chains_empty {k B : ℕ} (h : B < k) : chains k B = ∅ := by
  unfold chains
  rw [Finset.powersetCard_eq_empty.mpr (by simpa using h), Finset.filter_empty]

lemma Wfun_nonneg (flat : Bool) (lam lam0 : ℝ) (N B k r n : ℕ) :
    0 ≤ Wfun flat lam lam0 N B k r n := by
  unfold Wfun
  exact Finset.sum_nonneg fun J _ => Finset.sum_nonneg fun a _ =>
    cLam_nonneg _ _ _ (cStar_nonneg _ _ _ _ _ _ _) _

lemma Wfun_le_one (flat : Bool) (lam lam0 : ℝ) (N B k r n : ℕ) (hk : 1 ≤ k) (hN : N ≠ 0)
    (hlam0 : 1 ≤ lam0) (hN1 : 1 ≤ (N : ℝ) ^ lam) (hM : MarksBelow lam lam0 N B) :
    Wfun flat lam lam0 N B k r n ≤ 1 := by
  by_cases hkB : k ≤ B
  · by_cases hn : n = 0
    · subst hn
      unfold Wfun
      have h0 : ∀ J a, cLam lam N (cStar flat lam0 N B k r J) (0 / a) = 0 := by
        intro J a
        unfold cLam
        rw [Nat.zero_div]
        have hP : Pplus 0 = 1 := by
          unfold Pplus
          simp
        rw [hP, if_neg (by push_cast; linarith)]
      simp only [h0, Finset.sum_const_zero]
      norm_num
    · have hcp := (Conjectures.Goldbach.KcOmegaChainPattern (N : ℤ) lam0 B k
        (by exact_mod_cast hN) hlam0 hk hkB) n (Nat.one_le_iff_ne_zero.mpr hn)
      refine le_trans ?_ hcp.2.2.2
      unfold Wfun
      refine Finset.sum_le_sum fun J hJ => Finset.sum_le_sum fun a _ => ?_
      exact cLam_le_gJ flat lam lam0 N B k r J hJ hN1 hM _
  · unfold Wfun
    rw [chains_empty (by omega), Finset.sum_empty]
    norm_num


lemma cardFactors_prod_primes {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ)
    (h : ∀ i ∈ s, (f i).Prime) : ArithmeticFunction.cardFactors (∏ i ∈ s, f i) = s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hpa := h a (Finset.mem_insert_self a t)
    have hne : (∏ i ∈ t, f i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi => (h i (Finset.mem_insert_of_mem hi)).ne_zero
    rw [Finset.prod_insert ha, ArithmeticFunction.cardFactors_mul hpa.ne_zero hne,
      ArithmeticFunction.cardFactors_apply_prime hpa,
      ih (fun i hi => h i (Finset.mem_insert_of_mem hi)), Finset.card_insert_of_notMem ha]
    ring

lemma exp_le_mark (lam0 : ℝ) (hlam0 : 0 ≤ lam0) (i : ℕ) :
    Real.exp lam0 ≤ Real.exp (((2:ℕ)^i : ℝ) * lam0) := by
  apply Real.exp_le_exp.mpr
  have : (1 : ℝ) ≤ ((2:ℕ)^i : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  nlinarith

/-- Lemma 11.9: a nonzero weight forces `Ω(n) = r + 1`; in the squarefree case `n` is
squarefree unless it is divisible by `l^2` for a prime `l > e^{λ0}`. -/
lemma Wfun_spec (flat : Bool) (lam lam0 : ℝ) (N B k r n : ℕ) (hn : n ≠ 0) (hk : 1 ≤ k)
    (hlam0 : 0 ≤ lam0) (hN1 : 1 ≤ (N : ℝ) ^ lam) (hM : MarksBelow lam lam0 N B)
    (hW : Wfun flat lam lam0 N B k r n ≠ 0) :
    ArithmeticFunction.cardFactors n = r + 1 ∧
      (flat = true → Squarefree n ∨ ∃ l : ℕ, l.Prime ∧ Real.exp lam0 < (l : ℝ) ∧ l ^ 2 ∣ n) := by
  unfold Wfun at hW
  obtain ⟨J, hJ, hJ'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hW
  obtain ⟨a, ha, ha'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hJ'
  rw [Finset.mem_filter] at ha
  obtain ⟨haJ, han⟩ := ha
  have hP : (N : ℝ) ^ lam < (Pplus (n / a) : ℝ) := by
    by_contra hP
    apply ha'
    unfold cLam
    rw [if_neg hP]
  have hc' : cStar flat lam0 N B k r J (n / a / Pplus (n / a)) ≠ 0 := by
    unfold cLam at ha'
    rwa [if_pos hP] at ha'
  set m := n / a with hm
  set q := Pplus m with hqdef
  set d := m / q with hd
  have hq := Pplus_mem m _ hN1 hP
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqd : q ∣ m := Nat.dvd_of_mem_primeFactors hq
  have hm0 : m ≠ 0 := (Nat.mem_primeFactors.mp hq).2.2
  have hmd : d * q = m := Nat.div_mul_cancel hqd
  have hd0 : d ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hmd
    exact hm0 hmd.symm
  have hna : a * m = n := Nat.mul_div_cancel' han
  have hc : ArithmeticFunction.cardFactors d + k = r ∧ Nat.Coprime d N := by
    by_contra hc
    apply hc'
    unfold cStar
    rw [if_neg hc]
  have hsq : flat = true → Squarefree d := by
    intro hf
    by_contra hs
    apply hc'
    unfold cStar
    rw [if_pos hc]
    simp [hf, hs]
  -- the structure of `a`
  have hJs := chains_sub hJ
  unfold AJ at haJ
  rw [Finset.mem_image] at haJ
  obtain ⟨f, hf, hfa⟩ := haJ
  rw [Fintype.mem_piFinset] at hf
  have hfp : ∀ x : J, (f x).Prime := fun x => (Finset.mem_filter.mp (hf x)).2.1
  have ha0 : a ≠ 0 := by
    rw [← hfa]
    exact Finset.prod_ne_zero_iff.mpr fun x _ => (hfp x).ne_zero
  have hΩa : ArithmeticFunction.cardFactors a = k := by
    rw [← hfa, cardFactors_prod_primes Finset.univ f (fun x _ => hfp x), Finset.card_univ,
      Fintype.card_coe, hJs.2]
  refine ⟨?_, ?_⟩
  · rw [← hna, ArithmeticFunction.cardFactors_mul ha0 hm0, ← hmd,
      ArithmeticFunction.cardFactors_mul hd0 hqp.ne_zero,
      ArithmeticFunction.cardFactors_apply_prime hqp, hΩa]
    omega
  · intro hflat
    by_cases hsn : Squarefree n
    · exact Or.inl hsn
    · right
      rw [Nat.squarefree_iff_prime_squarefree] at hsn
      push_neg at hsn
      obtain ⟨l, hl, hll⟩ := hsn
      refine ⟨l, hl, ?_, by rw [sq]; exact hll⟩
      by_contra hle
      push_neg at hle
      -- `J` is nonempty, so the marks lie below `N^λ` and above `e^{λ0}`
      obtain ⟨j0, hj0⟩ : J.Nonempty := by
        rw [← Finset.card_pos, hJs.2]
        omega
      have hj0' := Finset.mem_Icc.mp (hJs.1 hj0)
      have hqbig : Real.exp lam0 < (q : ℝ) :=
        lt_of_le_of_lt (exp_le_mark lam0 hlam0 j0) (lt_trans (hM j0 hj0'.1 hj0'.2) hP)
      have hlq : ¬ l ∣ q := by
        intro h
        have := (Nat.prime_dvd_prime_iff_eq hl hqp).mp h
        subst this
        linarith
      have hla : ¬ l ∣ a := by
        intro h
        rw [← hfa] at h
        obtain ⟨x, _, hx⟩ := hl.prime.exists_mem_finset_dvd h
        have hlx := (Nat.prime_dvd_prime_iff_eq hl (hfp x)).mp hx
        have hlo := (Finset.mem_filter.mp (hf x)).2.2.1
        rw [← hlx] at hlo
        have := exp_le_mark lam0 hlam0 ((x : ℕ) - 1)
        linarith
      have hcop : Nat.Coprime l (a * q) := by
        rw [Nat.Prime.coprime_iff_not_dvd hl]
        intro h
        rcases (Nat.Prime.dvd_mul hl).mp h with h | h
        · exact hla h
        · exact hlq h
      have hcop2 : Nat.Coprime (l * l) (a * q) := Nat.Coprime.mul_left hcop hcop
      have hn' : n = d * (a * q) := by
        rw [← hna, ← hmd]
        ring
      rw [hn'] at hll
      have hld : l * l ∣ d := Nat.Coprime.dvd_of_dvd_mul_right hcop2 hll
      exact (Nat.squarefree_iff_prime_squarefree.mp (hsq hflat)) l hl hld


/-! ## The dyadic system of Section 11.9 -/

lemma BOf_bound (Bs : ℝ) (N : ℕ) (hl : 0 < lam0Of Bs N) (hL : 0 < Real.log (N : ℝ))
    (hB : 1 ≤ BOf Bs N) :
    (2 : ℝ) ^ (BOf Bs N) * lam0Of Bs N ≤ Real.log (N : ℝ) ^ ((1 : ℝ) / 100) := by
  set X := Real.log (N : ℝ) ^ ((1 : ℝ) / 100) / lam0Of Bs N with hX
  have hX0 : 0 < X := div_pos (Real.rpow_pos_of_pos hL _) hl
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hfl : 0 < ⌊Real.log X / Real.log 2⌋₊ := by
    have : BOf Bs N = ⌊Real.log X / Real.log 2⌋₊ := rfl
    omega
  have h1 : 1 ≤ Real.log X / Real.log 2 := Nat.floor_pos.mp hfl
  have h2 : ((BOf Bs N : ℕ) : ℝ) ≤ Real.log X / Real.log 2 := Nat.floor_le (by linarith)
  have h3 : ((BOf Bs N : ℕ) : ℝ) * Real.log 2 ≤ Real.log X := (le_div_iff₀ hlog2).mp h2
  have h4 : (2 : ℝ) ^ (BOf Bs N) ≤ X := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
    calc Real.exp (Real.log 2 * ((BOf Bs N : ℕ) : ℝ)) ≤ Real.exp (Real.log X) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = X := Real.exp_log hX0
  calc (2 : ℝ) ^ (BOf Bs N) * lam0Of Bs N ≤ X * lam0Of Bs N :=
        mul_le_mul_of_nonneg_right h4 hl.le
    _ = Real.log (N : ℝ) ^ ((1 : ℝ) / 100) := by
        rw [hX]
        field_simp

lemma small_pow (lam L : ℝ) (hlam : 0 < lam) (hL1 : 1 ≤ L) (hL : (1 / lam + 1) ^ 2 ≤ L) :
    L ^ ((1 : ℝ) / 100) < lam * L := by
  have hs : 1 / lam + 1 ≤ Real.sqrt L := by
    have := Real.sqrt_le_sqrt hL
    rwa [Real.sqrt_sq (by positivity)] at this
  have hp : L ^ ((1 : ℝ) / 100) ≤ Real.sqrt L := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hLL : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt (by linarith)
  have hs0 : 0 < Real.sqrt L := by linarith [show 0 < 1 / lam + 1 by positivity]
  have h1 : lam * (1 / lam + 1) = 1 + lam := by field_simp
  have h3 := mul_le_mul_of_nonneg_left hs (mul_nonneg hlam.le hs0.le)
  have h2 : (1 + lam) * Real.sqrt L ≤ lam * L := by
    calc (1 + lam) * Real.sqrt L = lam * Real.sqrt L * (1 / lam + 1) := by rw [← h1]; ring
      _ ≤ lam * Real.sqrt L * Real.sqrt L := h3
      _ = lam * L := by rw [mul_assoc, hLL]
  have h4 : 0 < lam * Real.sqrt L := mul_pos hlam hs0
  linarith

lemma marks_below (lam Bs : ℝ) (N : ℕ) (hl : 0 < lam0Of Bs N) (hL : 0 < Real.log (N : ℝ))
    (hN : 0 < (N : ℝ)) (hsmall : Real.log (N : ℝ) ^ ((1 : ℝ) / 100) < lam * Real.log (N : ℝ)) :
    MarksBelow lam (lam0Of Bs N) N (BOf Bs N) := by
  intro i h1 h2
  have hB := BOf_bound Bs N hl hL (le_trans h1 h2)
  have hi : ((2:ℕ)^i : ℝ) ≤ (2 : ℝ) ^ (BOf Bs N) := by
    push_cast
    exact pow_le_pow_right₀ (by norm_num) h2
  rw [Real.rpow_def_of_pos hN]
  calc Real.exp (((2:ℕ)^i : ℝ) * lam0Of Bs N)
      ≤ Real.exp (Real.log (N : ℝ) ^ ((1 : ℝ) / 100)) :=
        Real.exp_le_exp.mpr (le_trans (mul_le_mul_of_nonneg_right hi hl.le) hB)
    _ < Real.exp (Real.log (N : ℝ) * lam) := by
        apply Real.exp_lt_exp.mpr
        linarith

lemma sum_le_count (I : Finset ℕ) (w : ℕ → ℝ) (G Bd : ℕ → Prop) [DecidablePred G]
    [DecidablePred Bd] (h01 : ∀ p ∈ I, 0 ≤ w p ∧ w p ≤ 1)
    (hspec : ∀ p ∈ I, w p ≠ 0 → G p ∨ Bd p) :
    ∑ p ∈ I, w p ≤ ((I.filter G).card : ℝ) + ((I.filter Bd).card : ℝ) := by
  have hpt : ∀ p ∈ I, w p ≤ (if G p then (1 : ℝ) else 0) + (if Bd p then (1 : ℝ) else 0) := by
    intro p hp
    by_cases hw : w p = 0
    · rw [hw]
      have h1 : (0 : ℝ) ≤ if G p then 1 else 0 := by split_ifs <;> norm_num
      have h2 : (0 : ℝ) ≤ if Bd p then 1 else 0 := by split_ifs <;> norm_num
      linarith
    · have hw1 := (h01 p hp).2
      rcases hspec p hp hw with h | h
      · rw [if_pos h]
        have h2 : (0 : ℝ) ≤ if Bd p then 1 else 0 := by split_ifs <;> norm_num
        linarith
      · rw [if_pos h]
        have h1 : (0 : ℝ) ≤ if G p then 1 else 0 := by split_ifs <;> norm_num
        linarith
  calc ∑ p ∈ I, w p ≤ ∑ p ∈ I, ((if G p then (1 : ℝ) else 0) + (if Bd p then (1 : ℝ) else 0)) :=
        Finset.sum_le_sum hpt
    _ = ((I.filter G).card : ℝ) + ((I.filter Bd).card : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole]


/-! ## Block (W)+(L) -/

theorem blk1110W_proof : Blk1110W := by
  intro R hR k hk η hη0 hη1 lam hl0 hl1
  set κ := R * Real.log (2 * R + 1) with hκdef
  have hκ : 0 ≤ κ := mul_nonneg hR.le (Real.log_nonneg (by linarith))
  refine ⟨max 4 (κ + 3), le_max_left _ _, ?_⟩
  intro Bs hBs ε hε
  have hBs4 : 4 ≤ Bs := le_trans (le_max_left _ _) hBs
  have hBsκ : κ + 3 ≤ Bs := le_trans (le_max_right _ _) hBs
  have hC := C2_pos
  obtain ⟨N₁, hN₁⟩ := Hstar_lower R hR
  have hLtend : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (hLtend.eventually_ge_atTop (max ((1 / lam + 1) ^ 2) (1 / (ε * C2))))
  refine ⟨max N₁ N₂, ?_⟩
  intro N hN flat _ j hj hjR
  dsimp only
  obtain ⟨hL2, hH⟩ := hN₁ N (le_trans (le_max_left _ _) hN)
  have hLb := hN₂ N (le_trans (le_max_right _ _) hN)
  set L := Real.log (N : ℝ) with hLdef
  have hL0 : 0 ≤ L := Real.log_natCast_nonneg N
  have hL1 : 1 ≤ L := by
    by_contra h
    push_neg at h
    have := Real.log_nonpos hL0 h.le
    linarith
  have hLpos : 0 < L := by linarith
  have hNpos : 0 < (N : ℝ) := by
    rcases (Nat.cast_nonneg N : (0 : ℝ) ≤ N).lt_or_eq with h | h
    · exact h
    · rw [hLdef, ← h, Real.log_zero] at hL1
      linarith
  have hN0 : N ≠ 0 := by
    intro h
    rw [h] at hNpos
    simp at hNpos
  have hLlam : (1 / lam + 1) ^ 2 ≤ L := le_trans (le_max_left _ _) hLb
  have hLε : 1 / (ε * C2) ≤ L := le_trans (le_max_right _ _) hLb
  -- `r'`
  have hv : varpi N ≤ j - 1 := by omega
  have hcast : ((j - 1 - varpi N : ℕ) : ℝ) = (j : ℝ) - 1 - (varpi N : ℝ) := by
    rw [Nat.cast_sub hv, Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
  have hr'R : ((j - 1 - varpi N : ℕ) : ℝ) ≤ R * Real.log L := by rw [hcast]; exact hjR
  have hHlow := hH (j - 1 - varpi N) hj hr'R
  have hlow0 : 0 ≤ 2 * C2 * (N : ℝ) * L ^ (-κ - 2) := by
    have := Real.rpow_nonneg hL0 (-κ - 2)
    positivity
  -- the system
  set lam0 := lam0Of Bs N with hlam0def
  have hlam0 : 4 ≤ lam0 := by
    rw [hlam0def, lam0Of]
    nlinarith
  have hM : MarksBelow lam lam0 N (BOf Bs N) :=
    marks_below lam Bs N (by linarith) hLpos hNpos (small_pow lam L hl0 hL1 hLlam)
  have hN1 : 1 ≤ (N : ℝ) ^ lam :=
    Real.one_le_rpow (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN0) hl0.le
  refine ⟨le_trans hlow0 hHlow, fun n => ⟨Wfun_nonneg _ _ _ _ _ _ _ _,
    Wfun_le_one _ _ _ _ _ _ _ _ hk hN0 (by linarith) hN1 hM⟩, ?_⟩
  -- (L)
  set Y : ℕ := ⌊Real.exp lam0⌋₊ with hYdef
  have hexp2 : 2 ≤ Real.exp lam0 := by
    have := Real.add_one_le_exp lam0
    linarith
  have hYge : Real.exp lam0 / 2 ≤ (Y : ℝ) := by
    have := Nat.lt_floor_add_one (Real.exp lam0)
    linarith
  have hY1 : 1 ≤ Y := by
    have : (1 : ℝ) ≤ (Y : ℝ) := by linarith
    exact_mod_cast this
  set Bd : ℕ → Prop := fun p => ∃ l : ℕ, l.Prime ∧ Real.exp lam0 < (l : ℝ) ∧ l ^ 2 ∣ N - p
    with hBd
  have hI : ∀ p ∈ primesI η N, p < N ∧ Nat.Prime p := by
    intro p hp
    rw [primesI, Finset.mem_filter, Finset.mem_range] at hp
    exact ⟨hp.1, hp.2.1⟩
  have hbad : (((primesI η N).filter Bd).card : ℝ) ≤ (N : ℝ) / (Y : ℝ) := by
    refine le_trans ?_ (bad_count N Y hY1)
    have := Finset.card_le_card_of_injOn (s := (primesI η N).filter Bd)
      (t := (Finset.range (N + 1)).filter (fun n => n ≠ 0 ∧
        ∃ l : ℕ, Nat.Prime l ∧ Y < l ∧ l ^ 2 ∣ n)) (fun p => N - p) ?_ ?_
    · exact_mod_cast this
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      obtain ⟨hpN, _⟩ := hI p hp'.1
      obtain ⟨l, hl, hlY, hld⟩ := hp'.2
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_range]
      exact ⟨by omega, by omega, l, hl, (Nat.floor_lt (Real.exp_pos _).le).mpr hlY, hld⟩
    · intro p hp q hq hpq
      have h1 := (hI p (Finset.mem_filter.mp hp).1).1
      have h2 := (hI q (Finset.mem_filter.mp hq).1).1
      have hpq' : N - p = N - q := hpq
      omega
  have hNY : (N : ℝ) / (Y : ℝ) ≤ ε * Hstar N (j - 1 - varpi N) := by
    have hexpL : Real.exp lam0 = L ^ Bs := by
      rw [Real.rpow_def_of_pos hLpos, hlam0def, lam0Of, ← hLdef, mul_comm]
    have hP : 0 < L ^ (κ + 2) := Real.rpow_pos_of_pos hLpos _
    have hA : L ^ (κ + 2) * L ≤ L ^ Bs := by
      rw [← Real.rpow_add_one hLpos.ne']
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have hneg : L ^ (-κ - 2) = 1 / L ^ (κ + 2) := by
      rw [show -κ - 2 = -(κ + 2) by ring, Real.rpow_neg hL0, one_div]
    have hinvL : 1 / L ≤ ε * C2 := by
      rw [div_le_iff₀ hLpos]
      rw [div_le_iff₀ (by positivity)] at hLε
      linarith
    have hY0 : 0 < (Y : ℝ) := by linarith
    calc (N : ℝ) / (Y : ℝ) ≤ (N : ℝ) / (L ^ Bs / 2) := by
          rw [← hexpL]
          exact div_le_div_of_nonneg_left hNpos.le (by positivity) hYge
      _ ≤ (N : ℝ) / (L ^ (κ + 2) * L / 2) :=
          div_le_div_of_nonneg_left hNpos.le (by positivity) (by linarith)
      _ = 2 * (N : ℝ) / L ^ (κ + 2) * (1 / L) := by
          field_simp
      _ ≤ 2 * (N : ℝ) / L ^ (κ + 2) * (ε * C2) :=
          mul_le_mul_of_nonneg_left hinvL (by positivity)
      _ = ε * (2 * C2 * (N : ℝ) * L ^ (-κ - 2)) := by
          rw [hneg]
          field_simp
      _ ≤ ε * Hstar N (j - 1 - varpi N) := mul_le_mul_of_nonneg_left hHlow hε.le
  -- the pointwise analysis
  have hspec : ∀ p ∈ primesI η N,
      Wfun flat lam lam0 N (BOf Bs N) k (j - 1) (N - p) ≠ 0 →
      ArithmeticFunction.cardFactors (N - p) = j ∧
        (flat = true → Squarefree (N - p) ∨ Bd p) := by
    intro p hp hW
    obtain ⟨hpN, _⟩ := hI p hp
    have h := Wfun_spec flat lam lam0 N (BOf Bs N) k (j - 1) (N - p) (by omega) hk
      (by linarith) hN1 hM hW
    refine ⟨by rw [h.1]; omega, h.2⟩
  have h01 : ∀ p ∈ primesI η N, 0 ≤ Wfun flat lam lam0 N (BOf Bs N) k (j - 1) (N - p) ∧
      Wfun flat lam lam0 N (BOf Bs N) k (j - 1) (N - p) ≤ 1 :=
    fun p _ => ⟨Wfun_nonneg _ _ _ _ _ _ _ _,
      Wfun_le_one _ _ _ _ _ _ _ _ hk hN0 (by linarith) hN1 hM⟩
  have hIsub : primesI η N ⊆ Finset.range N := by
    intro p hp
    exact Finset.mem_range.mpr (hI p hp).1
  cases flat with
  | false =>
    have hs := sum_le_count (primesI η N) (fun p => Wfun false lam lam0 N (BOf Bs N) k (j - 1) (N - p))
      (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (N - p) = j) Bd h01
      (fun p hp hW => Or.inl ⟨(hI p hp).2, (hspec p hp hW).1⟩)
    have hG : (((primesI η N).filter
        (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (N - p) = j)).card : ℝ) ≤
        (piSel false j N : ℝ) := by
      have : ((primesI η N).filter
          (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (N - p) = j)).card ≤
          piJ j N := Finset.card_le_card (Finset.filter_subset_filter _ hIsub)
      unfold piSel
      exact_mod_cast this
    linarith
  | true =>
    have hs := sum_le_count (primesI η N) (fun p => Wfun true lam lam0 N (BOf Bs N) k (j - 1) (N - p))
      (fun p => Nat.Prime p ∧ Squarefree (N - p) ∧ (N - p).primeFactors.card = j) Bd h01
      (by
        intro p hp hW
        obtain ⟨hΩ, hsq⟩ := hspec p hp hW
        rcases hsq rfl with h | h
        · left
          refine ⟨(hI p hp).2, h, ?_⟩
          have hpN := (hI p hp).1
          rw [← ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
            (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree
              (by omega)).mpr h, hΩ]
        · exact Or.inr h)
    have hG : (((primesI η N).filter
        (fun p => Nat.Prime p ∧ Squarefree (N - p) ∧ (N - p).primeFactors.card = j)).card : ℝ) ≤
        (piSel true j N : ℝ) := by
      have : ((primesI η N).filter
          (fun p => Nat.Prime p ∧ Squarefree (N - p) ∧ (N - p).primeFactors.card = j)).card ≤
          piJb j N := Finset.card_le_card (Finset.filter_subset_filter _ hIsub)
      unfold piSel
      exact_mod_cast this
    linarith

end

end KcSatheTarget
