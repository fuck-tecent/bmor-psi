import Mathlib
import Conjectures.Goldbach.KcOmegaSatheTarget.Prop1110A2La
import Conjectures.Goldbach.KcOmegaSatheTarget.Prop1110A2Lb
import Conjectures.Goldbach.KcOmegaSatheTarget.Prop1110A2Lc
import Conjectures.Goldbach.KcOmegaSatheTarget.Prop1110A2Ld
import Conjectures.Goldbach.KcOmegaMertensSmooth.MertensB

/-!
# Step 4 of Proposition 11.10 (`BlkA2L`): lower bound for `M`

Combines `Prop1110A2La`–`d` with Chebyshev's upper bound and Mertens' second theorem
to prove `blkA2L_proof : BlkA2L`.
-/

namespace KcSatheTarget

noncomputable section

open Finset Filter
open scoped BigOperators Classical

namespace KOA2LFull

/-! ## Elementary analytic helpers -/

/-- Chebyshev upper bound for `π(y)` on `y ≥ 2`, from `Chebyshev.psi_le_const_mul_self`. -/
lemma chebyshev_pi_le (y : ℝ) (hy : 2 ≤ y) :
    (((Finset.range (Nat.floor y + 1)).filter Nat.Prime).card : ℝ) ≤
      (2 * Real.log 4 + 10) * y / Real.log y := by
  have hy0 : 0 < y := by linarith
  have hlog0 : 0 < Real.log y := Real.log_pos (by linarith)
  set S := (Finset.range (Nat.floor y + 1)).filter Nat.Prime with hS
  set S1 := S.filter (fun p : ℕ => (p : ℝ) ≤ Real.sqrt y) with hS1
  set S2 := S.filter (fun p : ℕ => ¬ (p : ℝ) ≤ Real.sqrt y) with hS2
  have hcard : S.card = S1.card + S2.card := by
    have h := Finset.sum_filter_add_sum_filter_not S (fun p : ℕ => (p : ℝ) ≤ Real.sqrt y)
      (fun _ => (1 : ℕ))
    simpa [hS1, hS2] using h.symm
  have hS1_le : (S1.card : ℝ) ≤ 2 * y / Real.log y := by
    have hsub : S1 ⊆ Finset.Icc 1 (Nat.floor (Real.sqrt y)) := by
      intro p hp
      rw [hS1, Finset.mem_filter, hS, Finset.mem_filter] at hp
      rw [Finset.mem_Icc]
      exact ⟨hp.1.2.one_lt.le, Nat.le_floor hp.2⟩
    have hc1 : (S1.card : ℝ) ≤ Real.sqrt y := by
      have h1 : S1.card ≤ Nat.floor (Real.sqrt y) := by
        calc S1.card ≤ (Finset.Icc 1 (Nat.floor (Real.sqrt y))).card := Finset.card_le_card hsub
          _ = Nat.floor (Real.sqrt y) := by simp
      exact le_trans (by exact_mod_cast h1) (Nat.floor_le (Real.sqrt_nonneg y))
    have hsq0 : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy0
    have hlog_sq : Real.log y = 2 * Real.log (Real.sqrt y) := by
      conv_lhs => rw [← Real.sq_sqrt hy0.le]
      rw [Real.log_pow]; ring
    have hlog_le : Real.log (Real.sqrt y) ≤ Real.sqrt y := by
      linarith [Real.log_le_sub_one_of_pos hsq0]
    have hmul : Real.sqrt y * Real.log y ≤ 2 * y := by
      calc Real.sqrt y * Real.log y = 2 * (Real.sqrt y * Real.log (Real.sqrt y)) := by
            rw [hlog_sq]; ring
        _ ≤ 2 * (Real.sqrt y * Real.sqrt y) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact mul_le_mul_of_nonneg_left hlog_le hsq0.le
        _ = 2 * y := by rw [Real.mul_self_sqrt hy0.le]
    rw [le_div_iff₀ hlog0]
    exact le_trans (mul_le_mul_of_nonneg_right hc1 hlog0.le) hmul
  have hS2_le : (S2.card : ℝ) ≤ 2 * (Real.log 4 + 4) * y / Real.log y := by
    have hsum1 : (1 / 2 * Real.log y) * (S2.card : ℝ) ≤
        ∑ p ∈ S2, ArithmeticFunction.vonMangoldt p := by
      rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro p hp
      rw [hS2, Finset.mem_filter, hS, Finset.mem_filter] at hp
      rw [ArithmeticFunction.vonMangoldt_apply_prime hp.1.2]
      have hgt : Real.sqrt y < (p : ℝ) := not_le.mp hp.2
      have hsq0 : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy0
      have hlog_sq : 1 / 2 * Real.log y = Real.log (Real.sqrt y) := by
        conv_lhs => rw [← Real.sq_sqrt hy0.le]
        rw [Real.log_pow]; ring
      rw [hlog_sq]
      exact Real.log_le_log hsq0 hgt.le
    have hsub2 : S2 ⊆ Finset.Ioc 0 (Nat.floor y) := by
      intro p hp
      rw [hS2, Finset.mem_filter, hS, Finset.mem_filter, Finset.mem_range] at hp
      rw [Finset.mem_Ioc]
      exact ⟨hp.1.2.pos, by omega⟩
    have hsum2 : ∑ p ∈ S2, ArithmeticFunction.vonMangoldt p ≤
        ∑ n ∈ Finset.Ioc 0 (Nat.floor y), ArithmeticFunction.vonMangoldt n :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    have hpsi : ∑ n ∈ Finset.Ioc 0 (Nat.floor y), ArithmeticFunction.vonMangoldt n ≤
        (Real.log 4 + 4) * y := Chebyshev.psi_le_const_mul_self (by linarith)
    rw [le_div_iff₀ hlog0]
    linarith
  have hcardR : (S.card : ℝ) = (S1.card : ℝ) + (S2.card : ℝ) := by exact_mod_cast hcard
  rw [hcardR]
  have hcomb : 2 * y / Real.log y + 2 * (Real.log 4 + 4) * y / Real.log y =
      (2 * Real.log 4 + 10) * y / Real.log y := by ring
  linarith

/-- `(x + 2) * (exp(-x) + exp(-(x + 2))) ≤ 4 * exp(-x / 3)` for `x ≥ 0`. -/
lemma exp_third_bound {x : ℝ} (hx : 0 ≤ x) :
    (x + 2) * (Real.exp (-x) + Real.exp (-(x + 2))) ≤ 4 * Real.exp (-x / 3) := by
  have h1 : Real.exp (-(x + 2)) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
  have h2 : x + 2 ≤ 2 * Real.exp (2 * x / 3) := by
    have := Real.add_one_le_exp (2 * x / 3)
    linarith
  have h3 : (x + 2) * Real.exp (-x) ≤ 2 * Real.exp (-x / 3) := by
    have hmul : Real.exp (2 * x / 3) * Real.exp (-x) = Real.exp (-x / 3) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (x + 2) * Real.exp (-x) ≤ (2 * Real.exp (2 * x / 3)) * Real.exp (-x) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = 2 * (Real.exp (2 * x / 3) * Real.exp (-x)) := by ring
      _ = 2 * Real.exp (-x / 3) := by rw [hmul]
  have hx2 : 0 ≤ x + 2 := by linarith
  have h4 : (x + 2) * (Real.exp (-x) + Real.exp (-(x + 2))) ≤ 2 * ((x + 2) * Real.exp (-x)) := by
    nlinarith
  linarith

/-! ## Properties of the sets `V_i` -/

lemma sum_inv_primes_Ioc (x1 x2 : ℝ) (hx1 : 0 ≤ x1) (hx2 : x1 ≤ x2) :
    (∑ p ∈ (Finset.Ioc 0 (Nat.floor x2)).filter Nat.Prime, (1 : ℝ) / p) -
      (∑ p ∈ (Finset.Ioc 0 (Nat.floor x1)).filter Nat.Prime, (1 : ℝ) / p) =
    ∑ p ∈ (Finset.range (Nat.floor x2 + 1)).filter
        (fun p : ℕ => p.Prime ∧ x1 < (p : ℝ) ∧ (p : ℝ) ≤ x2), (1 : ℝ) / p := by
  set A := (Finset.Ioc 0 (Nat.floor x2)).filter Nat.Prime with hA
  set B := (Finset.Ioc 0 (Nat.floor x1)).filter Nat.Prime with hB
  have hBA : B ⊆ A := by
    intro p hp
    rw [hB, Finset.mem_filter, Finset.mem_Ioc] at hp
    rw [hA, Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨hp.1.1, le_trans hp.1.2 (Nat.floor_le_floor hx2)⟩, hp.2⟩
  rw [← Finset.sum_sdiff_eq_sub hBA]
  congr 1
  ext p
  simp only [hA, hB, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range]
  constructor
  · rintro ⟨⟨⟨hp0, hp2⟩, hpP⟩, hnot⟩
    have hgt : Nat.floor x1 < p := by
      by_contra hle
      push Not at hle
      exact hnot ⟨⟨hp0, hle⟩, hpP⟩
    exact ⟨by omega, hpP, (Nat.floor_lt hx1).mp hgt, (Nat.le_floor_iff (le_trans hx1 hx2)).mp hp2⟩
  · rintro ⟨_, hpP, h1, h2⟩
    refine ⟨⟨⟨hpP.pos, Nat.le_floor h2⟩, hpP⟩, ?_⟩
    rintro ⟨⟨_, hle⟩, _⟩
    have : (p : ℝ) ≤ x1 := (Nat.le_floor_iff hx1).mp hle
    linarith

lemma Vset_spec (k : ℕ) (hk : 1 ≤ k) (Bs : ℝ) (hBs : 4 ≤ Bs) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      k ≤ BOf Bs N ∧ 1 ≤ lam0Of Bs N ∧
      (∀ i, 1 ≤ i → i ≤ k → ∀ p ∈ KOP2L.Vset k N i,
        ∃ h : ℕ, 1 ≤ h ∧ h ≤ BOf Bs N ∧ p ∈ markP (lam0Of Bs N) N h) ∧
      (∀ i, 1 ≤ i → i < k → ∀ p ∈ KOP2L.Vset k N i, ∀ p' ∈ KOP2L.Vset k N (i + 1),
        ∀ h h' : ℕ, 1 ≤ h → p ∈ markP (lam0Of Bs N) N h → p' ∈ markP (lam0Of Bs N) N h' →
          h + 3 ≤ h') ∧
      (∀ i, 1 ≤ i → i ≤ k → ∀ p ∈ KOP2L.Vset k N i,
        p.Prime ∧ Odd p ∧ (p : ℝ) ≤ (N : ℝ) ∧ ¬ p ∣ N) ∧
      (∀ i, 1 ≤ i → i ≤ k →
        (1 / (100 * (2 * (k : ℝ) + 2))) * (mN N + 2) ≤
          ∑ p ∈ KOP2L.Vset k N i, ((p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 2))) := by
  obtain ⟨Cm, hCm⟩ := Mertens.sum_prime_div_eq_log_log
  set C : ℝ := max Cm 0 with hCdef
  have hC0 : 0 ≤ C := le_max_right _ _
  have hCm' : ∀ x : ℝ, 2 ≤ x →
      |∑ p ∈ (Finset.Ioc 0 (Nat.floor x)).filter Nat.Prime, (1 : ℝ) / p -
        Real.log (Real.log x)| ≤ C :=
    fun x hx => le_trans (hCm x hx) (le_max_left _ _)
  obtain ⟨N1, hN1⟩ := KOP2L.ev_V k Bs C
  obtain ⟨N2, hN2⟩ := KOP.ev_log_ge 3
  refine ⟨max (max N1 N2) 3, ?_⟩
  intro N hN
  have hN1' : N1 ≤ N := by omega
  have hN2' : N2 ≤ N := by omega
  have hN3 : 3 ≤ N := by omega
  obtain ⟨hL1, h16, hBsl, hlog2, hgapC⟩ := hN1 N hN1'
  have hL3 : 3 ≤ Real.log (N : ℝ) := hN2 N hN2'
  set L : ℝ := Real.log (N : ℝ) with hLdef
  set c : ℝ := KOP2L.cK k with hcdef
  have hc0 : 0 < c := KOP2L.cK_pos k
  have hL0 : 0 < L := by linarith
  have hL2ge1 : 1 ≤ Real.log L := by
    have : Real.exp 1 ≤ L := by
      have := Real.exp_one_lt_d9; linarith
    exact (Real.le_log_iff_exp_le hL0).mpr this
  have hlam01 : 1 ≤ lam0Of Bs N := by
    change 1 ≤ Bs * Real.log L
    nlinarith
  obtain ⟨hkB, hBpow⟩ := KOP2L.B_facts k hk Bs N hL1 h16 hlam01 hBsl
  -- Helper inequalities for the endpoints of `Vset k N i`
  have hbound_i : ∀ i : ℕ, 1 ≤ i → i ≤ k →
      L ^ c ≤ L ^ ((2 * (i : ℝ) - 1) * c) ∧
      L ^ ((2 * (i : ℝ) - 1) * c) ≤ L ^ (2 * (i : ℝ) * c) ∧
      L ^ (2 * (i : ℝ) * c) ≤ L ^ (((2 * k : ℕ) : ℝ) * c) ∧
      L ^ (((2 * k : ℕ) : ℝ) * c) ≤ L := by
    intro i hi1 hik
    have hiR : (1 : ℝ) ≤ i := by exact_mod_cast hi1
    have hikR : (i : ℝ) ≤ k := by exact_mod_cast hik
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact Real.rpow_le_rpow_of_exponent_le hL1 (by nlinarith)
    · exact Real.rpow_le_rpow_of_exponent_le hL1 (by nlinarith)
    · apply Real.rpow_le_rpow_of_exponent_le hL1
      push_cast; nlinarith
    · conv_rhs => rw [← Real.rpow_one L]
      apply Real.rpow_le_rpow_of_exponent_le hL1
      rw [hcdef]; unfold KOP2L.cK
      push_cast
      have hden : (0 : ℝ) < 100 * (2 * (k : ℝ) + 1) := by positivity
      rw [mul_one_div, div_le_one hden]
      linarith
  have hexpL : Real.exp L = (N : ℝ) := Real.exp_log (by positivity)
  refine ⟨hkB, hlam01, ?_, ?_, ?_, ?_⟩
  · -- hVmark
    intro i hi1 hik p hp
    obtain ⟨hpP, hp1, hp2, hpN⟩ := (KOP2L.mem_Vset k N i p).mp hp
    obtain ⟨hb1, _, hb3, _⟩ := hbound_i i hi1 hik
    have hlow : Real.exp (lam0Of Bs N) < (p : ℝ) :=
      lt_of_le_of_lt (Real.exp_le_exp.mpr (le_trans hBsl hb1)) hp1
    have hhigh : (p : ℝ) ≤ Real.exp (2 ^ BOf Bs N * lam0Of Bs N) := by
      refine le_trans hp2 (Real.exp_le_exp.mpr (le_trans hb3 ?_))
      exact_mod_cast hBpow
    exact KOP2L.exists_mark (lam0Of Bs N) (by linarith) (BOf Bs N) N p hpP hpN hlow hhigh
  · -- hVgap
    intro i hi1 hik p hp p' hp' h h' hh1 hpm hpm'
    obtain ⟨hpP, _, hp2, _⟩ := (KOP2L.mem_Vset k N i p).mp hp
    obtain ⟨hp'P, hp'1, _, _⟩ := (KOP2L.mem_Vset k N (i + 1) p').mp hp'
    have hlogp : 2 ^ (h - 1) * lam0Of Bs N < Real.log (p : ℝ) :=
      (KOP2L.log_of_mark _ _ _ _ hpm).1
    have hlogp' : Real.log (p' : ℝ) ≤ 2 ^ h' * lam0Of Bs N :=
      (KOP2L.log_of_mark _ _ _ _ hpm').2
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpP.pos
    have hp'0 : (0 : ℝ) < p' := by exact_mod_cast hp'P.pos
    have hlogp_le : Real.log (p : ℝ) ≤ L ^ (2 * (i : ℝ) * c) :=
      (Real.log_le_iff_le_exp hp0).mpr hp2
    have hlogp'_gt : L ^ ((2 * ((i + 1 : ℕ) : ℝ) - 1) * c) < Real.log (p' : ℝ) :=
      (Real.lt_log_iff_exp_lt hp'0).mpr hp'1
    have hmul : L ^ ((2 * ((i + 1 : ℕ) : ℝ) - 1) * c) = L ^ (2 * (i : ℝ) * c) * L ^ c := by
      rw [← Real.rpow_add hL0]
      congr 1; push_cast; ring
    have h16_lt : 2 ^ (h + 3) * lam0Of Bs N < 2 ^ h' * lam0Of Bs N := by
      have hpow16 : (16 : ℝ) * 2 ^ (h - 1) = 2 ^ (h + 3) := by
        have : h + 3 = (h - 1) + 4 := by omega
        rw [this, pow_add]; norm_num; ring
      have hpos1 : 0 < L ^ (2 * (i : ℝ) * c) := Real.rpow_pos_of_pos hL0 _
      have hstep : 16 * (2 ^ (h - 1) * lam0Of Bs N) < L ^ (2 * (i : ℝ) * c) * L ^ c := by
        have ha : 16 * (2 ^ (h - 1) * lam0Of Bs N) < 16 * L ^ (2 * (i : ℝ) * c) := by linarith
        have hb : 16 * L ^ (2 * (i : ℝ) * c) ≤ L ^ c * L ^ (2 * (i : ℝ) * c) :=
          mul_le_mul_of_nonneg_right h16 hpos1.le
        linarith
      rw [← hmul] at hstep
      have hstep2 : 2 ^ (h + 3) * lam0Of Bs N = 16 * (2 ^ (h - 1) * lam0Of Bs N) := by
        rw [← hpow16]; ring
      linarith
    have h2lt : (2 : ℝ) ^ (h + 3) < (2 : ℝ) ^ h' := by
      nlinarith
    have h2ltN : 2 ^ (h + 3) < 2 ^ h' := by exact_mod_cast h2lt
    have hlt : h + 3 < h' := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2ltN
    omega
  · -- hV_elem
    intro i hi1 hik p hp
    obtain ⟨hpP, hp1, hp2, hpN⟩ := (KOP2L.mem_Vset k N i p).mp hp
    obtain ⟨hb1, _, hb3, hb4⟩ := hbound_i i hi1 hik
    have hp_gt2 : (2 : ℝ) < (p : ℝ) := by
      have h2le : (2 : ℝ) ≤ Real.exp (L ^ ((2 * (i : ℝ) - 1) * c)) := by
        have := Real.add_one_le_exp (L ^ ((2 * (i : ℝ) - 1) * c))
        linarith
      linarith
    have hp_ne2 : p ≠ 2 := by
      rintro rfl; norm_num at hp_gt2
    have hp_leN : (p : ℝ) ≤ (N : ℝ) := by
      rw [← hexpL]
      exact le_trans hp2 (Real.exp_le_exp.mpr (le_trans hb3 hb4))
    exact ⟨hpP, hpP.odd_of_ne_two hp_ne2, hp_leN, hpN⟩
  · -- hV_sum
    intro i hi1 hik
    obtain ⟨hb1, hb2, _, _⟩ := hbound_i i hi1 hik
    set x1 : ℝ := Real.exp (L ^ ((2 * (i : ℝ) - 1) * c)) with hx1def
    set x2 : ℝ := Real.exp (L ^ (2 * (i : ℝ) * c)) with hx2def
    have hx1_ge2 : 2 ≤ x1 := by
      have := Real.add_one_le_exp (L ^ ((2 * (i : ℝ) - 1) * c))
      linarith
    have hx1_le_x2 : x1 ≤ x2 := Real.exp_le_exp.mpr hb2
    have hx2_ge2 : 2 ≤ x2 := le_trans hx1_ge2 hx1_le_x2
    -- Step 1: `(p-1)/(p*(p-2)) ≥ 1/p`
    have hterm : ∑ p ∈ KOP2L.Vset k N i, (1 : ℝ) / p ≤
        ∑ p ∈ KOP2L.Vset k N i, ((p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 2)) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hpP, hp1, _, _⟩ := (KOP2L.mem_Vset k N i p).mp hp
      have hp_gt2 : (2 : ℝ) < (p : ℝ) := lt_of_le_of_lt hx1_ge2 hp1
      have hp0 : (0 : ℝ) < p := by linarith
      have hp2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
      rw [div_le_div_iff₀ hp0 (mul_pos hp0 hp2)]
      nlinarith
    -- Step 2: Compare `Vset` with all primes in `(x1, x2]`
    set Vall := (Finset.range (Nat.floor x2 + 1)).filter
        (fun p : ℕ => p.Prime ∧ x1 < (p : ℝ) ∧ (p : ℝ) ≤ x2) with hVall
    set Vbad := Vall.filter (fun p : ℕ => p ∣ N) with hVbad
    have hVsplit : (∑ p ∈ Vall, (1 : ℝ) / p) =
        (∑ p ∈ KOP2L.Vset k N i, (1 : ℝ) / p) + (∑ p ∈ Vbad, (1 : ℝ) / p) := by
      have hgood : Vall.filter (fun p : ℕ => ¬ p ∣ N) = KOP2L.Vset k N i := by
        ext p
        simp only [hVall, Finset.mem_filter, Finset.mem_range, KOP2L.mem_Vset, hx1def, hx2def]
        constructor
        · rintro ⟨⟨_, h1, h2, h3⟩, h4⟩; exact ⟨h1, h2, h3, h4⟩
        · rintro ⟨h1, h2, h3, h4⟩
          rw [← hLdef, ← hcdef] at h2 h3
          exact ⟨⟨by have := Nat.le_floor h3; omega, h1, h2, h3⟩, h4⟩
      rw [← hgood, hVbad, add_comm]
      exact (Finset.sum_filter_add_sum_filter_not Vall (fun p : ℕ => p ∣ N) (fun p => (1 : ℝ) / p)).symm
    -- Step 3: Bound `∑_{p ∈ Vbad} 1/p ≤ 1`
    have hbad_le : ∑ p ∈ Vbad, (1 : ℝ) / p ≤ 1 := by
      have h2L : 2 * L ≤ x1 := by
        have h1 : Real.exp (Real.log 2 + Real.log L) ≤ x1 :=
          Real.exp_le_exp.mpr (le_trans hlog2 hb1)
        rw [Real.exp_add, Real.exp_log (by norm_num), Real.exp_log hL0] at h1
        exact h1
      have hsub : Vbad ⊆ N.primeFactors := by
        intro p hp
        rw [hVbad, Finset.mem_filter, hVall, Finset.mem_filter] at hp
        exact Nat.mem_primeFactors.mpr ⟨hp.1.2.1, hp.2, by omega⟩
      have hle1 : ∑ p ∈ Vbad, (1 : ℝ) / p ≤ (Vbad.card : ℝ) * (1 / x1) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        apply Finset.sum_le_sum
        intro p hp
        rw [hVbad, Finset.mem_filter, hVall, Finset.mem_filter] at hp
        exact one_div_le_one_div_of_le (by linarith) hp.1.2.2.1.le
      have hcard : (Vbad.card : ℝ) ≤ 2 * L :=
        le_trans (by exact_mod_cast Finset.card_le_card hsub) (KOP2U.card_primeFactors_le N (by omega))
      calc ∑ p ∈ Vbad, (1 : ℝ) / p ≤ (Vbad.card : ℝ) * (1 / x1) := hle1
        _ ≤ (2 * L) * (1 / x1) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ ≤ x1 * (1 / x1) := mul_le_mul_of_nonneg_right h2L (by positivity)
        _ = 1 := by field_simp
    -- Step 4: Mertens lower bound on `Vall`
    have hm1 := abs_le.mp (hCm' x1 hx1_ge2)
    have hm2 := abs_le.mp (hCm' x2 hx2_ge2)
    have hdiff := sum_inv_primes_Ioc x1 x2 (by linarith) hx1_le_x2
    have hlogx1 : Real.log (Real.log x1) = (2 * (i : ℝ) - 1) * c * Real.log L := by
      rw [hx1def, Real.log_exp, Real.log_rpow hL0]
    have hlogx2 : Real.log (Real.log x2) = 2 * (i : ℝ) * c * Real.log L := by
      rw [hx2def, Real.log_exp, Real.log_rpow hL0]
    have hVall_ge : c * Real.log L - 2 * C ≤ ∑ p ∈ Vall, (1 : ℝ) / p := by
      rw [hVall, ← hdiff]
      linarith
    -- Step 5: Compare with `γ0 * (mN N + 2)`
    have hsN0 : 0 ≤ sN N := by
      unfold sN
      apply Finset.sum_nonneg
      intro p _; positivity
    have hmN_le : mN N ≤ Real.log L := by
      change Real.log L - sN N ≤ Real.log L
      linarith
    set γ0 : ℝ := 1 / (100 * (2 * (k : ℝ) + 2)) with hγ0def
    have hγ0_pos : 0 < γ0 := by positivity
    have hfinal : γ0 * (mN N + 2) ≤ c * Real.log L - 2 * C - 1 := by
      have h1 : γ0 * (mN N + 2) ≤ γ0 * (Real.log L + 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hγ0_pos.le
      have h2 : γ0 * (Real.log L + 2) = γ0 * Real.log L + 2 / (100 * (2 * (k : ℝ) + 2)) := by
        rw [hγ0def]; ring
      linarith
    linarith

/-! ## Eventual decay helper for `log(N)^(κ+2) / N^lam` -/

lemma ev_log_pow_le_rpow (κ lam ε : ℝ) (hlam : 0 < lam) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      4 * Real.log (N : ℝ) ^ (κ + 2) ≤ (ε / 2) * (N : ℝ) ^ lam := by
  have hlo := isLittleO_log_rpow_rpow_atTop (κ + 2) hlam
  have hb := hlo.bound (show (0 : ℝ) < ε / 8 by positivity)
  have hev : ∀ᶠ x : ℝ in atTop, 4 * Real.log x ^ (κ + 2) ≤ (ε / 2) * x ^ lam := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hb] with x hx1 hbx
    have hx0 : 0 < x := by linarith
    have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hr1 : 0 ≤ Real.log x ^ (κ + 2) := Real.rpow_nonneg hlog0 _
    have hr2 : 0 ≤ x ^ lam := Real.rpow_nonneg hx0.le _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hr1, abs_of_nonneg hr2] at hbx
    linarith
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually hev)
  exact ⟨N0, fun N hN => hN0 N hN⟩

lemma ev_log_log_le_sqrt_log (C : ℝ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      C * Real.log (Real.log (N : ℝ)) + 2 ≤ Real.log (N : ℝ) ^ ((1 : ℝ) / 2) := by
  have hlo := isLittleO_log_rpow_atTop (show (0 : ℝ) < (1 : ℝ) / 2 by norm_num)
  have hb := hlo.bound (show (0 : ℝ) < 1 / (2 * (|C| + 1)) by positivity)
  have h4 := (tendsto_rpow_atTop (show (0 : ℝ) < (1 : ℝ) / 2 by norm_num)).eventually
    (eventually_ge_atTop (4 : ℝ))
  have hev : ∀ᶠ L : ℝ in atTop, C * Real.log L + 2 ≤ L ^ ((1 : ℝ) / 2) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hb, h4] with L hL1 hbL h4L
    have hlog0 : 0 ≤ Real.log L := Real.log_nonneg hL1
    have hsq0 : 0 ≤ L ^ ((1 : ℝ) / 2) := Real.rpow_nonneg (by linarith) _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog0, abs_of_nonneg hsq0] at hbL
    have hC1 : C * Real.log L ≤ (|C| + 1) * Real.log L :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) hlog0
    have hC2 : (|C| + 1) * Real.log L ≤ (|C| + 1) * (1 / (2 * (|C| + 1)) * L ^ ((1 : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_left hbL (by positivity)
    have hC3 : (|C| + 1) * (1 / (2 * (|C| + 1)) * L ^ ((1 : ℝ) / 2)) = L ^ ((1 : ℝ) / 2) / 2 := by
      field_simp
    linarith
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (hlog.eventually hev)
  exact ⟨N0, fun N hN => hN0 N hN⟩

lemma ev_rpow_ge (c lam : ℝ) (hlam : 0 < lam) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → c ≤ (N : ℝ) ^ lam := by
  have ht := (tendsto_rpow_atTop hlam).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop c))
  exact ⟨N0, fun N hN => hN0 N hN⟩

lemma ev_sqrt_log_ge (c : ℝ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → c ≤ Real.log (N : ℝ) ^ ((1 : ℝ) / 2) := by
  have ht := ((tendsto_rpow_atTop (show (0 : ℝ) < (1 : ℝ) / 2 by norm_num)).comp
    Real.tendsto_log_atTop).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop c))
  exact ⟨N0, fun N hN => hN0 N hN⟩

end KOA2LFull

open KOA2LFull

/-! ## Main theorem: `BlkA2L` -/

set_option maxHeartbeats 800000 in
theorem blkA2L_proof : BlkA2L := by
  intro R hR k hk
  obtain ⟨Ky, hKy, γR, hγR, Ny, hY⟩ := KOA2L.ysum_bounds R hR
  set γ0 : ℝ := 1 / (100 * (2 * (k : ℝ) + 2)) with hγ0def
  have hγ0_pos : 0 < γ0 := by positivity
  set γ : ℝ := min γR γ0 with hγdef
  have hγ_pos : 0 < γ := lt_min hγR hγ0_pos
  have hγ_le_R : γ ≤ γR := min_le_left _ _
  have hγ_le_0 : γ ≤ γ0 := min_le_right _ _
  set Cπ : ℝ := 2 * Real.log 4 + 10 with hCπdef
  have hCπ1 : 1 ≤ Cπ := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  set K : ℝ := max 1 (8 * Cπ * Ky * (k : ℝ)) with hKdef
  have hK1 : 1 ≤ K := le_max_left _ _
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨γ, hγ_pos, K, hK1, ?_⟩
  intro η hη hη4 lam hlam hlam8
  obtain ⟨Bs0, hBs0, hFlawed⟩ := KOP2L.flawed_bound R hR η hη
  refine ⟨Bs0, hBs0, ?_⟩
  intro Bs hBs ε hε
  have hBs4 : 4 ≤ Bs := le_trans hBs0 hBs
  obtain ⟨N_fl, hN_fl⟩ := hFlawed Bs hBs (ε / 2) (by positivity)
  obtain ⟨N_V, hN_V⟩ := Vset_spec k hk Bs hBs4
  obtain ⟨N_rho, hN_rho⟩ := KOP2U.rho_le_log
  obtain ⟨N_sN, hN_sN⟩ := sN_small (1 / 2) (by norm_num)
  obtain ⟨N_lam, hN_lam⟩ := ev_rpow_ge 4 lam hlam
  obtain ⟨N_eta, hN_eta⟩ := KOP.ev_log_ge (max 2 (Real.log (1 / η) / (2 * lam)))
  obtain ⟨N_u1, hN_u1⟩ := ev_sqrt_log_ge (1 / (3 * lam))
  obtain ⟨N_u2, hN_u2⟩ := ev_log_log_le_sqrt_log (γ * R)
  set κ : ℝ := R * Real.log (2 * R + 2) with hκdef
  obtain ⟨N_err, hN_err⟩ := ev_log_pow_le_rpow κ lam ε hlam hε
  set NA : ℕ := max (max Ny N_fl) (max N_V N_rho) with hNAdef
  set NB : ℕ := max (max N_sN N_lam) (max N_eta N_u1) with hNBdef
  set NC : ℕ := max (max N_u2 N_err) 2 with hNCdef
  set N0 : ℕ := max NA (max NB NC) with hN0def
  refine ⟨N0, ?_⟩
  intro N hN flat hdiv j hj1 hjR
  have hNA : NA ≤ N := le_trans (le_max_left _ _) hN
  have hNB : NB ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNC : NC ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hNy' : Ny ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hNA
  have hNfl' : N_fl ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hNA
  have hNV' : N_V ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hNA
  have hNrho' : N_rho ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hNA
  have hNsN' : N_sN ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hNB
  have hNlam' : N_lam ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hNB
  have hNeta' : N_eta ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hNB
  have hNu1' : N_u1 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hNB
  have hNu2' : N_u2 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hNC
  have hNerr' : N_err ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hNC
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hNC
  have hN1 : 1 ≤ N := by omega
  set r' : ℕ := j - 1 - varpi N with hr'def
  have hj2 : 2 ≤ j := by omega
  have hr'R : (r' : ℝ) ≤ R * Real.log (Real.log (N : ℝ)) := by
    rw [hr'def, KOP.rp_cast j (varpi N) hj1]; exact hjR
  set L : ℝ := Real.log (N : ℝ) with hLdef
  have hLbig := hN_eta N hNeta'
  have hL2 : 2 ≤ L := le_trans (le_max_left _ _) hLbig
  have hL0 : 0 < L := by linarith
  have hLeta : Real.log (1 / η) ≤ 2 * lam * L := by
    have h1 : Real.log (1 / η) / (2 * lam) ≤ L := le_trans (le_max_right _ _) hLbig
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  obtain ⟨hkB, hlam01, hVmark, hVgap, hVelem, hVsum⟩ := hN_V N hNV'
  obtain ⟨hY1, hY2⟩ := hY N hNy' flat hdiv j hj1 hjR
  obtain ⟨hL2one, hsN, _⟩ := hN_sN N hNsN'
  have hm : Real.log L / 2 ≤ mN N := by unfold mN; linarith
  have hHL_id : ((N : ℝ) / L) * (Sstar N * (mN N ^ r' / (Nat.factorial r' : ℝ))) = HL N r' := by
    unfold HL Hstar
    rw [← hLdef]
    have hLne : L ≠ 0 := hL0.ne'
    field_simp
  have hHL0 : 0 ≤ HL N r' := by
    rw [← hHL_id]
    have hS0 := Sstar_nonneg N
    have hm0 : 0 ≤ mN N := by
      have : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
      linarith
    positivity
  -- 1. Pointwise decomposition of `Sset η N j`
  set S := KOB2L.Sset η N j with hSdef
  set V := KOP2L.Vset k N with hVdef
  set lam0 := lam0Of Bs N with hlam0def
  set B := BOf Bs N with hBdef
  have hpt : ∀ n ∈ S, rSel flat N n ≤
      (if KOB2L.Good lam lam0 N B k V n then rSel flat N n else 0) +
      (if ¬ ((N : ℝ) ^ lam < (Pplus n : ℝ)) then rSel flat N n else 0) +
      (∑ i ∈ Finset.Icc 1 k, if ∀ p ∈ V i, ¬ p ∣ n / Pplus n then rSel flat N n else 0) +
      (if ∃ h : ℕ, 1 ≤ h ∧ h ≤ B ∧ ∃ p ∈ markP lam0 N h, p ^ 2 ∣ n / Pplus n
        then rSel flat N n else 0) := by
    intro n _
    have hr0 := KOB2L.rSel_nonneg flat N n
    have ht1 : 0 ≤ if KOB2L.Good lam lam0 N B k V n then rSel flat N n else 0 := by
      split_ifs <;> linarith
    have ht2 : 0 ≤ if ¬ ((N : ℝ) ^ lam < (Pplus n : ℝ)) then rSel flat N n else 0 := by
      split_ifs <;> linarith
    have ht3 : 0 ≤ ∑ i ∈ Finset.Icc 1 k,
        if ∀ p ∈ V i, ¬ p ∣ n / Pplus n then rSel flat N n else 0 := by
      apply Finset.sum_nonneg; intro i _; split_ifs <;> linarith
    have ht4 : 0 ≤ if ∃ h : ℕ, 1 ≤ h ∧ h ≤ B ∧ ∃ p ∈ markP lam0 N h, p ^ 2 ∣ n / Pplus n
        then rSel flat N n else 0 := by
      split_ifs <;> linarith
    by_cases hG : KOB2L.Good lam lam0 N B k V n
    · rw [ite_eq_left_iff.mpr (fun h => absurd hG h)]; linarith
    · unfold KOB2L.Good at hG
      by_cases hq : (N : ℝ) ^ lam < (Pplus n : ℝ)
      · by_cases hVall : ∀ i, 1 ≤ i → i ≤ k → ∃ p ∈ V i, p ∣ n / Pplus n
        · have hfl : ∃ h : ℕ, 1 ≤ h ∧ h ≤ B ∧ ∃ p ∈ markP lam0 N h, p ^ 2 ∣ n / Pplus n := by
            by_contra hc; exact hG ⟨hq, hVall, hc⟩
          rw [ite_eq_left_iff.mpr (fun h => absurd hfl h)]; linarith
        · push Not at hVall
          obtain ⟨i0, hi01, hi0k, hno⟩ := hVall
          have hmem : i0 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hi01, hi0k⟩
          have hle3 : rSel flat N n ≤ ∑ i ∈ Finset.Icc 1 k,
              if ∀ p ∈ V i, ¬ p ∣ n / Pplus n then rSel flat N n else 0 := by
            have h1 := Finset.single_le_sum
              (f := fun i => if ∀ p ∈ V i, ¬ p ∣ n / Pplus n then rSel flat N n else 0)
              (fun i _ => by split_ifs <;> linarith) hmem
            rw [ite_eq_left_iff.mpr (fun h => absurd hno h)] at h1
            exact h1
          linarith
      · rw [ite_eq_left_iff.mpr (fun h => absurd hq h)]; linarith
  have hsum_split : Sj flat η N j ≤
      (∑ n ∈ S, if KOB2L.Good lam lam0 N B k V n then rSel flat N n else 0) +
      (∑ n ∈ S, if ¬ ((N : ℝ) ^ lam < (Pplus n : ℝ)) then rSel flat N n else 0) +
      (∑ i ∈ Finset.Icc 1 k,
        ∑ n ∈ S, if ∀ p ∈ V i, ¬ p ∣ n / Pplus n then rSel flat N n else 0) +
      (∑ n ∈ S, if ∃ h : ℕ, 1 ≤ h ∧ h ≤ B ∧ ∃ p ∈ markP lam0 N h, p ^ 2 ∣ n / Pplus n
        then rSel flat N n else 0) := by
    rw [KOB2L.Sj_eq]
    calc ∑ n ∈ S, rSel flat N n
        ≤ ∑ n ∈ S, ((if KOB2L.Good lam lam0 N B k V n then rSel flat N n else 0) +
          (if ¬ ((N : ℝ) ^ lam < (Pplus n : ℝ)) then rSel flat N n else 0) +
          (∑ i ∈ Finset.Icc 1 k, if ∀ p ∈ V i, ¬ p ∣ n / Pplus n then rSel flat N n else 0) +
          (if ∃ h : ℕ, 1 ≤ h ∧ h ≤ B ∧ ∃ p ∈ markP lam0 N h, p ^ 2 ∣ n / Pplus n
            then rSel flat N n else 0)) := Finset.sum_le_sum hpt
      _ = _ := by
          simp only [Finset.sum_add_distrib]
          rw [Finset.sum_comm]
  -- Helper: `S` satisfies `hT` for `sigma_generic`
  have hST : ∀ n ∈ S, 1 ≤ n ∧ n ≤ N ∧ ArithmeticFunction.cardFactors n = j := by
    intro n hn
    rw [hSdef, KOB2L.Sset, Finset.mem_filter, Finset.mem_range] at hn
    have hn0 : n ≠ 0 := by rintro rfl; simp at hn; omega
    exact ⟨Nat.one_le_iff_ne_zero.mpr hn0, by omega, hn.2.2.2⟩
  -- 2. Bound Term 1 (good part)
  have hT1 : (∑ n ∈ S, if KOB2L.Good lam lam0 N B k V n then rSel flat N n else 0) ≤
      Mfun flat lam η Bs N k j + (ε / 2) * HL N r' := by
    have hg := KOB2L.good_part flat lam η Bs hη N k j hj2 hk V hN1 hkB hlam01
      (hN_lam N hNlam') hVmark hVgap
    have hsne := KOB2L.sum_SNe_le η N j hj2 (hN_rho N hNrho')
    have hHLlow := KOP2U.HL_lower R hR N r' hL0 hj1 hr'R hm
    have hNpow_pos : 0 < (N : ℝ) ^ lam := Real.rpow_pos_of_pos (by positivity) lam
    have hS0 := Sstar_nonneg N
    have herr_step : 2 * ((N : ℝ) ^ lam)⁻¹ * (((N : ℝ) + 1) * (Sstar N * L)) ≤
        (ε / 2) * (Sstar N * (N : ℝ) * L ^ (-κ) / L) := by
      have hN1le : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by
        have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
        linarith
      have hpow_eq : L ^ (κ + 2) * L ^ (-κ) / L = L := by
        rw [← Real.rpow_add hL0, show κ + 2 + -κ = ((2 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast, sq, mul_div_cancel_right₀ _ hL0.ne']
      have hdec := hN_err N hNerr'
      have h1 : 4 * L ≤ (ε / 2) * (N : ℝ) ^ lam * (L ^ (-κ) / L) := by
        have hpos : 0 < L ^ (-κ) / L := div_pos (Real.rpow_pos_of_pos hL0 _) hL0
        have hm1 := mul_le_mul_of_nonneg_right hdec hpos.le
        have hlhs : 4 * L ^ (κ + 2) * (L ^ (-κ) / L) = 4 * L := by
          rw [mul_assoc, mul_div_assoc', hpow_eq]
        rw [hlhs] at hm1
        linarith
      have h2 : 4 * ((N : ℝ) ^ lam)⁻¹ * L ≤ (ε / 2) * (L ^ (-κ) / L) := by
        rw [show 4 * ((N : ℝ) ^ lam)⁻¹ * L = (4 * L) / (N : ℝ) ^ lam by ring,
          div_le_iff₀ hNpow_pos]
        linarith
      calc 2 * ((N : ℝ) ^ lam)⁻¹ * (((N : ℝ) + 1) * (Sstar N * L))
          ≤ 2 * ((N : ℝ) ^ lam)⁻¹ * ((2 * (N : ℝ)) * (Sstar N * L)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_right hN1le (by positivity)
        _ = (4 * ((N : ℝ) ^ lam)⁻¹ * L) * (Sstar N * (N : ℝ)) := by ring
        _ ≤ ((ε / 2) * (L ^ (-κ) / L)) * (Sstar N * (N : ℝ)) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = (ε / 2) * (Sstar N * (N : ℝ) * L ^ (-κ) / L) := by ring
    have hmul_sne : 2 * ((N : ℝ) ^ lam)⁻¹ * ∑ n ∈ S, SNe N (n / Pplus n) ≤
        2 * ((N : ℝ) ^ lam)⁻¹ * (((N : ℝ) + 1) * (Sstar N * L)) :=
      mul_le_mul_of_nonneg_left hsne (by positivity)
    have hmul_HL : (ε / 2) * (Sstar N * (N : ℝ) * L ^ (-κ) / L) ≤ (ε / 2) * HL N r' :=
      mul_le_mul_of_nonneg_left hHLlow (by positivity)
    linarith
  -- 3. Bound Term 2 (small `Pplus n ≤ N^lam`)
  have hT2 : (∑ n ∈ S, if ¬ ((N : ℝ) ^ lam < (Pplus n : ℝ)) then rSel flat N n else 0) ≤
      K * lam⁻¹ * Real.exp (-1 / (3 * lam)) * HL N r' := by
    set u1 : ℝ := 1 / (3 * lam) with hu1def
    have hu1_2 : 2 ≤ u1 := by
      rw [hu1def, le_div_iff₀ (by positivity)]; linarith
    have hu1_sq : u1 ≤ L ^ ((1 : ℝ) / 2) := hN_u1 N hNu1'
    have hsig := KOB2L.sigma_generic flat N j hj2 hN2 Cπ hCπ1 chebyshev_pi_le S hST
      (fun n => ¬ ((N : ℝ) ^ lam < (Pplus n : ℝ))) (fun _ => True) u1 (by linarith)
      (fun n hn hq => ⟨trivial, KOB2L.vfun_ge_small lam η hlam hη N j n hj2 hn hLeta hq⟩)
    have hy := hY1 u1 hu1_2 hu1_sq
    have hmul : 2 * Cπ * ((N : ℝ) / L) * KOB2L.Ysum flat N (j - 1) (fun _ => True) u1 ≤
        (2 * Cπ * Ky / 3) * lam⁻¹ * Real.exp (-1 / (3 * lam)) * HL N r' := by
      have h1 := mul_le_mul_of_nonneg_left hy (show 0 ≤ 2 * Cπ * ((N : ℝ) / L) by positivity)
      have h2 : 2 * Cπ * ((N : ℝ) / L) *
          (Ky * u1 * Real.exp (-u1) * (Sstar N * (mN N ^ r' / (Nat.factorial r' : ℝ)))) =
          (2 * Cπ * Ky / 3) * lam⁻¹ * Real.exp (-1 / (3 * lam)) *
            (((N : ℝ) / L) * (Sstar N * (mN N ^ r' / (Nat.factorial r' : ℝ)))) := by
        rw [hu1def, neg_div]; ring
      rw [h2, hHL_id] at h1
      exact h1
    have hK_ge : 2 * Cπ * Ky / 3 ≤ K := by
      have h1 : 2 * Cπ * Ky / 3 ≤ 8 * Cπ * Ky * (k : ℝ) := by
        have : 0 ≤ Cπ * Ky := by positivity
        nlinarith
      exact le_trans h1 (le_max_right _ _)
    have h3 : (2 * Cπ * Ky / 3) * lam⁻¹ * Real.exp (-1 / (3 * lam)) * HL N r' ≤
        K * lam⁻¹ * Real.exp (-1 / (3 * lam)) * HL N r' := by
      apply mul_le_mul_of_nonneg_right _ hHL0
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact mul_le_mul_of_nonneg_right hK_ge (by positivity)
    have hsig' : (∑ n ∈ S, if ¬ ((N : ℝ) ^ lam < (Pplus n : ℝ)) then rSel flat N n else 0) ≤
        2 * Cπ * ((N : ℝ) / L) * KOB2L.Ysum flat N (j - 1) (fun _ => True) u1 := by
      convert hsig using 2
      split_ifs <;> rfl
    exact le_trans hsig' (le_trans hmul h3)
  -- 4. Bound Term 3 (missing some `V_i`)
  have hT3 : (∑ i ∈ Finset.Icc 1 k,
        ∑ n ∈ S, if ∀ p ∈ V i, ¬ p ∣ n / Pplus n then rSel flat N n else 0) ≤
      K * Real.exp (-γ * (r' : ℝ) / 3) * HL N r' := by
    set u2 : ℝ := γ * (r' : ℝ) + 2 with hu2def
    have hu2_2 : 2 ≤ u2 := by
      have : 0 ≤ γ * (r' : ℝ) := by positivity
      linarith
    have hu2_sq : u2 ≤ L ^ ((1 : ℝ) / 2) := by
      have h1 : γ * (r' : ℝ) ≤ γ * R * Real.log L := by
        have := mul_le_mul_of_nonneg_left hr'R hγ_pos.le
        linarith
      linarith [hN_u2 N hNu2']
    have hper_i : ∀ i ∈ Finset.Icc 1 k,
        (∑ n ∈ S, if ∀ p ∈ V i, ¬ p ∣ n / Pplus n then rSel flat N n else 0) ≤
          8 * Cπ * Ky * Real.exp (-γ * (r' : ℝ) / 3) * HL N r' := by
      intro i hi
      obtain ⟨hi1, hik⟩ := Finset.mem_Icc.mp hi
      have hsig := KOB2L.sigma_generic flat N j hj2 hN2 Cπ hCπ1 chebyshev_pi_le S hST
        (fun n => ∀ p ∈ V i, ¬ p ∣ n / Pplus n) (fun d => ∀ p ∈ V i, ¬ p ∣ d) 1 (by norm_num)
        (fun n hn hcl => ⟨hcl, KOB2L.vfun_ge_one η N j n hj2 hn⟩)
      have hsum_i : γ * (mN N + 2) ≤
          ∑ p ∈ V i, ((p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 2)) := by
        have hm2 : 0 ≤ mN N + 2 := by
          have : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
          linarith
        exact le_trans (mul_le_mul_of_nonneg_right hγ_le_0 hm2) (hVsum i hi1 hik)
      have hy := hY2 γ hγ_pos hγ_le_R (V i) (hVelem i hi1 hik) hsum_i u2 hu2_2 hu2_sq
      have hexp := exp_third_bound (show 0 ≤ γ * (r' : ℝ) by positivity)
      have h1 := mul_le_mul_of_nonneg_left hy (show 0 ≤ 2 * Cπ * ((N : ℝ) / L) by positivity)
      have h2 : 2 * Cπ * ((N : ℝ) / L) *
          (Ky * u2 * (Real.exp (-γ * (r' : ℝ)) + Real.exp (-u2)) *
            (Sstar N * (mN N ^ r' / (Nat.factorial r' : ℝ)))) =
          2 * Cπ * Ky * (u2 * (Real.exp (-(γ * (r' : ℝ))) + Real.exp (-(γ * (r' : ℝ) + 2)))) *
            (((N : ℝ) / L) * (Sstar N * (mN N ^ r' / (Nat.factorial r' : ℝ)))) := by
        rw [hu2def, show -γ * (r' : ℝ) = -(γ * (r' : ℝ)) by ring]; ring
      rw [h2, hHL_id] at h1
      have h3 : 2 * Cπ * Ky *
            (u2 * (Real.exp (-(γ * (r' : ℝ))) + Real.exp (-(γ * (r' : ℝ) + 2)))) * HL N r' ≤
          8 * Cπ * Ky * Real.exp (-γ * (r' : ℝ) / 3) * HL N r' := by
        rw [show -γ * (r' : ℝ) / 3 = -(γ * (r' : ℝ)) / 3 by ring]
        have ha : 2 * Cπ * Ky *
              (u2 * (Real.exp (-(γ * (r' : ℝ))) + Real.exp (-(γ * (r' : ℝ) + 2)))) ≤
            2 * Cπ * Ky * (4 * Real.exp (-(γ * (r' : ℝ)) / 3)) :=
          mul_le_mul_of_nonneg_left (by rw [hu2def]; exact hexp) (by positivity)
        have hb : 2 * Cπ * Ky * (4 * Real.exp (-(γ * (r' : ℝ)) / 3)) =
            8 * Cπ * Ky * Real.exp (-(γ * (r' : ℝ)) / 3) := by ring
        rw [hb] at ha
        exact mul_le_mul_of_nonneg_right ha hHL0
      have hsig' : (∑ n ∈ S, if ∀ p ∈ V i, ¬ p ∣ n / Pplus n then rSel flat N n else 0) ≤
          2 * Cπ * ((N : ℝ) / L) * KOB2L.Ysum flat N (j - 1) (fun d => ∀ p ∈ V i, ¬ p ∣ d) 1 := by
        convert hsig using 2
        split_ifs <;> rfl
      exact le_trans hsig' (le_trans h1 h3)
    have hsum_i_le : (∑ i ∈ Finset.Icc 1 k,
          ∑ n ∈ S, if ∀ p ∈ V i, ¬ p ∣ n / Pplus n then rSel flat N n else 0) ≤
        ∑ _i ∈ Finset.Icc 1 k, (8 * Cπ * Ky * Real.exp (-γ * (r' : ℝ) / 3) * HL N r') :=
      Finset.sum_le_sum hper_i
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel] at hsum_i_le
    have hmul_k : (k : ℝ) * (8 * Cπ * Ky * Real.exp (-γ * (r' : ℝ) / 3) * HL N r') =
        (8 * Cπ * Ky * (k : ℝ)) * Real.exp (-γ * (r' : ℝ) / 3) * HL N r' := by ring
    rw [hmul_k] at hsum_i_le
    refine le_trans hsum_i_le ?_
    apply mul_le_mul_of_nonneg_right _ hHL0
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  -- 5. Bound Term 4 (flawed `e_n`)
  have hT4 : (∑ n ∈ S, if ∃ h : ℕ, 1 ≤ h ∧ h ≤ B ∧ ∃ p ∈ markP lam0 N h, p ^ 2 ∣ n / Pplus n
        then rSel flat N n else 0) ≤ (ε / 2) * HL N r' :=
    hN_fl N hNfl' flat j hj1 hjR
  -- Combine all four bounds
  have h1234 := add_le_add (add_le_add (add_le_add hT1 hT2) hT3) hT4
  have hcomb : Mfun flat lam η Bs N k j + (ε / 2) * HL N r' +
      K * lam⁻¹ * Real.exp (-1 / (3 * lam)) * HL N r' +
      K * Real.exp (-γ * (r' : ℝ) / 3) * HL N r' + (ε / 2) * HL N r' =
      Mfun flat lam η Bs N k j +
        (K * Real.exp (-γ * (r' : ℝ) / 3) + K * lam⁻¹ * Real.exp (-1 / (3 * lam)) + ε) *
          HL N r' := by ring
  exact le_trans (le_trans hsum_split h1234) (le_of_eq hcomb)

end

end KcSatheTarget
