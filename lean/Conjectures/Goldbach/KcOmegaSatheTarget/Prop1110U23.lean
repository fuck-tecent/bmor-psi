import Mathlib
import Conjectures.Goldbach.KcOmegaSatheTarget.Prop1110W
import Conjectures.Goldbach.KcOmegaSatheTarget.SieveUnif
import Conjectures.Goldbach.KcOmegaSatheTarget.Prop1110UDefs
import Conjectures.Goldbach.KcOmegaSatheTarget.Prop1110U2Aux
import Conjectures.Goldbach.KcOmegaMertensSmooth

/-!
# Section 11.9, case (3) at a target (KOC)

Primes `p < N` with `Ω(N - p) = j` (squarefree case: `N - p` squarefree) whose cofactor has
largest prime factor `q = P⁺(N - p) ≤ N^λ`. Either `e = (N - p)/q ≤ N^{1-2λ}`, so `N - p ≤ N^{1-λ}`,
or `e > N^{1-3λ}` and the second assertion of Lemma 11.11 (`sieve_unif`, `u0 = 1/(3λ)`) applies.
-/

namespace KcSatheTarget

namespace U1110

noncomputable section

open Finset Filter
open scoped Classical

lemma primes_le_R' (R : ℝ) (p : ℕ) (hp : p.Prime) (hpR : (p : ℝ) ≤ (R + (pR R : ℝ)) / 2) :
    (p : ℝ) ≤ R := by
  by_contra h
  push_neg at h
  have hmem : p ∈ {p : ℕ | Nat.Prime p ∧ R < (p : ℝ)} := ⟨hp, h⟩
  have hle : pR R ≤ p := Nat.sInf_le hmem
  have hleR : (pR R : ℝ) ≤ p := by exact_mod_cast hle
  linarith

/-- `exp(-a L) ≤ L^{-b}`-type bounds, in the form used below. -/
lemma exp_neg_le_of (a b L2 : ℝ) (h : b * L2 ≤ a) : Real.exp (-a) ≤ Real.exp (-(b * L2)) :=
  Real.exp_le_exp.mpr (by linarith)


lemma small_est (L L2 lam κ R C ε j : ℝ) (hL2 : 1 ≤ L2) (hLe : L = Real.exp L2) (hκ : 0 ≤ κ)
    (hR : 0 < R) (hC : 0 < C) (hε : 0 < ε)
    (hlam : (κ + 3) * L2 ≤ lam * L) (hj0 : 0 < j) (hjL : j ≤ (R + 2) * L2)
    (hjL2 : j * ((κ + 4) * L2) ≤ L) (hLb : (2 * R + 5) / (2 * ε * C) ≤ L) :
    Real.exp (-(lam * L)) + 2 * j * Real.exp (-(L / j)) ≤
      2 * ε * C * Real.exp (-((κ + 2) * L2)) := by
  have hLpos : 0 < L := by rw [hLe]; exact Real.exp_pos _
  have e1 : Real.exp (-(lam * L)) ≤ Real.exp (-((κ + 3) * L2)) := Real.exp_le_exp.mpr (by linarith)
  have hLj : (κ + 4) * L2 ≤ L / j := by
    rw [le_div_iff₀ hj0]
    linarith
  have e2 : Real.exp (-(L / j)) ≤ Real.exp (-((κ + 4) * L2)) := Real.exp_le_exp.mpr (by linarith)
  have hL2e : L2 ≤ Real.exp L2 := by
    have := Real.add_one_le_exp L2
    linarith
  have e3 : Real.exp (-((κ + 4) * L2)) = Real.exp (-((κ + 3) * L2)) * Real.exp (-L2) := by
    rw [← Real.exp_add]
    ring_nf
  have e4 : L2 * Real.exp (-L2) ≤ 1 := by
    rw [Real.exp_neg]
    rw [mul_inv_le_iff₀ (Real.exp_pos _)]
    linarith
  have hE3 : 0 < Real.exp (-((κ + 3) * L2)) := Real.exp_pos _
  have e5 : 2 * j * Real.exp (-(L / j)) ≤ 2 * (R + 2) * Real.exp (-((κ + 3) * L2)) := by
    calc 2 * j * Real.exp (-(L / j)) ≤ 2 * ((R + 2) * L2) * Real.exp (-((κ + 4) * L2)) := by
          apply mul_le_mul (by linarith) e2 (Real.exp_pos _).le (by positivity)
      _ = 2 * (R + 2) * Real.exp (-((κ + 3) * L2)) * (L2 * Real.exp (-L2)) := by
          rw [e3]; ring
      _ ≤ 2 * (R + 2) * Real.exp (-((κ + 3) * L2)) * 1 :=
          mul_le_mul_of_nonneg_left e4 (by positivity)
      _ = 2 * (R + 2) * Real.exp (-((κ + 3) * L2)) := mul_one _
  have e6 : Real.exp (-((κ + 3) * L2)) = Real.exp (-((κ + 2) * L2)) / L := by
    rw [hLe, ← Real.exp_sub]
    ring_nf
  have hb : (2 * R + 5) / L ≤ 2 * ε * C := by
    rw [div_le_iff₀ hLpos]
    rw [div_le_iff₀ (by positivity)] at hLb
    linarith
  have hE2 : 0 < Real.exp (-((κ + 2) * L2)) := Real.exp_pos _
  calc Real.exp (-(lam * L)) + 2 * j * Real.exp (-(L / j))
      ≤ (2 * R + 5) * Real.exp (-((κ + 3) * L2)) := by linarith
    _ = (2 * R + 5) / L * Real.exp (-((κ + 2) * L2)) := by rw [e6]; ring
    _ ≤ 2 * ε * C * Real.exp (-((κ + 2) * L2)) := mul_le_mul_of_nonneg_right hb hE2.le

set_option maxHeartbeats 1000000 in
theorem u3_proof : U3Stmt := by
  intro R hR k _
  set R' : ℝ := (R + (pR R : ℝ)) / 2 with hR'def
  have hRpR := lt_pR R
  have hRR' : R < R' := by rw [hR'def]; linarith
  have hR'0 : 0 < R' := by linarith
  obtain ⟨K4, hK4, x0, hsu⟩ := sieve_unif R' hR'0
  refine ⟨1, one_pos, 3 * K4, by linarith, ?_⟩
  intro η _ _ lam hl0 hl1
  refine ⟨4, le_rfl, ?_⟩
  intro Bs _ ε hε
  set κ := R * Real.log (2 * R + 1) with hκdef
  have hκ : 0 ≤ κ := mul_nonneg hR.le (Real.log_nonneg (by linarith))
  have hC := C2_pos
  obtain ⟨N₁, hN₁⟩ := Hstar_lower R hR
  have hτ : 0 < 1 - R / R' := by
    rw [sub_pos, div_lt_one hR'0]
    exact hRR'
  obtain ⟨N₂, hN₂⟩ := sN_small (1 - R / R') hτ
  set c : ℝ := max ((R + 2) * (κ + 4)) ((κ + 3) / lam) with hcdef
  have hev : ∀ᶠ L : ℝ in atTop, c * Real.log L ^ 2 ≤ L := by
    have ho := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < 1)).bound
      (show (0 : ℝ) < 1 / (c + 1) by positivity)
    filter_upwards [ho, eventually_ge_atTop (1 : ℝ)] with L hL hL1
    have hlog0 : 0 ≤ Real.log L := Real.log_nonneg hL1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog0 _), Real.norm_of_nonneg (by positivity),
      Real.rpow_one] at hL
    have h2 : Real.log L ^ (2 : ℝ) = Real.log L ^ 2 := by
      rw [← Real.rpow_natCast]
      norm_num
    rw [h2] at hL
    have hc0 : 0 ≤ c := le_trans (by positivity) (le_max_left _ _)
    have : c * Real.log L ^ 2 ≤ c * (1 / (c + 1) * L) :=
      mul_le_mul_of_nonneg_left hL hc0
    have h3 : c * (1 / (c + 1) * L) ≤ L := by
      rw [← mul_assoc, mul_one_div]
      have : c / (c + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      nlinarith
    linarith
  have hLtend : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev2 := hLtend.eventually hev
  have hev3 := hLtend.eventually_ge_atTop
    (max ((1 / (3 * lam)) ^ 2) ((2 * R + 5) / (2 * ε * C2) + 1))
  have hev4 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (max x0 3)
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp (hev2.and (hev3.and hev4))
  refine ⟨max (max N₁ N₂) N₃, ?_⟩
  intro N hN flat hflat j hj hjR
  have hNN₁ : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNN₂ : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  obtain ⟨hcL, hbig, hNx⟩ := hN₃ N (le_trans (le_max_right _ _) hN)
  obtain ⟨hL2, hH⟩ := hN₁ N hNN₁
  obtain ⟨_, hsN, _⟩ := hN₂ N hNN₂
  set L := Real.log (N : ℝ) with hLdef
  set L2 := Real.log L with hL2def
  have hN3 : (3 : ℝ) ≤ N := le_trans (le_max_right _ _) hNx
  have hNx0 : x0 ≤ (N : ℝ) := le_trans (le_max_left _ _) hNx
  have hNpos : (0 : ℝ) < N := by linarith
  have hL1 : 1 ≤ L := by
    by_contra h
    push_neg at h
    have := Real.log_nonpos (Real.log_natCast_nonneg N) h.le
    linarith
  have hLpos : 0 < L := by linarith
  have hu0L : (1 / (3 * lam)) ^ 2 ≤ L := le_trans (le_max_left _ _) hbig
  have hLε : (2 * R + 5) / (2 * ε * C2) + 1 ≤ L := le_trans (le_max_right _ _) hbig
  -- r'
  have hv : varpi N ≤ j - 1 := by omega
  have hcast : ((j - 1 - varpi N : ℕ) : ℝ) = (j : ℝ) - 1 - (varpi N : ℝ) := by
    rw [Nat.cast_sub hv, Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
  set r' := j - 1 - varpi N with hr'def
  have hr'R : (r' : ℝ) ≤ R * L2 := by rw [hcast]; exact hjR
  have hHlow := hH r' hj hr'R
  -- `m ≥ (R/R') L₂`, so `r' ≤ R' m`
  have hm : (R / R') * L2 ≤ mN N := by
    rw [mN]
    have : (1 - R / R') * L2 = L2 - (R / R') * L2 := by ring
    linarith
  have hr'm : (r' : ℝ) ≤ R' * mN N := by
    have e1 : R * L2 = R' * ((R / R') * L2) := by field_simp
    calc (r' : ℝ) ≤ R * L2 := hr'R
      _ = R' * ((R / R') * L2) := e1
      _ ≤ R' * mN N := mul_le_mul_of_nonneg_left hm hR'0.le
  have hNne : (N : ℤ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by
    intro h; rw [h] at hNpos; simp at hNpos)
  have h0 := hsu (N : ℝ) hNx0 (N : ℤ) hNne (by simp) (-1) (Or.inr rfl)
  dsimp only at h0
  simp only [Int.natAbs_natCast] at h0
  set u0 : ℝ := 1 / (3 * lam) with hu0def
  have hu02 : 2 ≤ u0 := by
    rw [hu0def, le_div_iff₀ (by positivity)]
    linarith
  have hu0L : u0 ≤ L ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    have := Real.sqrt_le_sqrt hu0L
    rwa [Real.sqrt_sq (by positivity)] at this
  have hsq : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ N by linarith)
      (show (1 / 2 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have hflat' : flat = true ∨ ∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ R' → (p : ℤ) ∣ (N : ℤ) := by
    rcases hflat with h | h
    · exact Or.inl h
    · exact Or.inr fun p hp hpR' => Int.natCast_dvd_natCast.mpr (h p hp (primes_le_R' R p hp hpR'))
  have h1 := (h0 r' (by exact hr'm) (N : ℝ) u0 hsq (by linarith) hu02 hu0L flat hflat'
    (fun _ => True)).2
  clear h0
  have hv' : (if Even (N : ℤ) then 0 else 1) = varpi N := by
    simp only [varpi, Int.even_coe_nat]
  have hrj : (r' + if Even (N : ℤ) then 0 else 1) + 1 = j := by
    rw [hv']
    omega
  have hrj' : (r' + if Even (N : ℤ) then 0 else 1) = j - 1 := by omega
  rw [hrj] at h1
  -- the main term of `h1` is `20 K4 u0^2 e^{-u0} H⋆`
  have hmainEq : 20 * K4 * ((2 * ∏' (p : ℕ), if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
      ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) * (N : ℝ) /
      Real.log (N : ℝ) ^ 2 * u0 ^ 2 * Real.exp (-u0) *
      ((Real.log (Real.log (N : ℝ)) - ∑ p ∈ N.primeFactors.filter (fun p => 2 < p), 1 / (p : ℝ)) ^ r' /
        (Nat.factorial r' : ℝ)) = 20 * K4 * u0 ^ 2 * Real.exp (-u0) * Hstar N r' := by
    rw [Hstar, Sstar, mN, sN, C2]
    field_simp
  -- splitting the count
  set S0 := (Pset flat j N).filter (fun p => bad3 flat η lam (lam0Of Bs N) (BOf Bs N) k N j p)
    with hS0
  have hmem : ∀ p ∈ S0, p < N ∧ Nat.Prime p ∧ ArithmeticFunction.cardFactors (N - p) = j ∧
      (flat = true → Squarefree (N - p)) ∧ (Pplus (N - p) : ℝ) ≤ (N : ℝ) ^ lam := by
    intro p hp
    rw [hS0, Finset.mem_filter, Pset, Finset.mem_filter, Finset.mem_range] at hp
    exact ⟨hp.1.1, hp.1.2.1, hp.1.2.2.1, hp.1.2.2.2, hp.2⟩
  have hj3 : 2 ≤ j := by omega
  have hn2 : ∀ p ∈ S0, 2 ≤ N - p := by
    intro p hp
    obtain ⟨hpN, _, hΩ, _⟩ := hmem p hp
    by_contra h
    have h1' : N - p = 1 := by omega
    rw [h1', ArithmeticFunction.cardFactors_one] at hΩ
    omega
  set A := S0.filter (fun p => ((N - p : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 - lam)) with hA
  set Bst := S0.filter (fun p => (N : ℝ) ^ (1 - 2 * lam) < (cofE N p : ℝ)) with hBst
  have hsplit : S0 ⊆ A ∪ Bst := by
    intro p hp
    by_cases he : (N : ℝ) ^ (1 - 2 * lam) < (cofE N p : ℝ)
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hp, he⟩))
    · refine Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hp, ?_⟩))
      rw [not_lt] at he
      obtain ⟨hqp, heq, _, _, _⟩ := cofactor_facts (N - p) (hn2 p hp)
      have hq := (hmem p hp).2.2.2.2
      have hcast : ((N - p : ℕ) : ℝ) = (cofE N p : ℝ) * (Pplus (N - p) : ℝ) := by
        rw [cofE]
        exact_mod_cast heq.symm
      rw [hcast]
      calc (cofE N p : ℝ) * (Pplus (N - p) : ℝ) ≤ (N : ℝ) ^ (1 - 2 * lam) * (N : ℝ) ^ lam :=
            mul_le_mul he hq (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        _ = (N : ℝ) ^ (1 - lam) := by
            rw [← Real.rpow_add hNpos]
            ring_nf
  have hcardA : (A.card : ℝ) ≤ (N : ℝ) ^ (1 - lam) := by
    have h := Finset.card_le_card_of_injOn (s := A)
      (t := Finset.Icc 1 (Nat.floor ((N : ℝ) ^ (1 - lam)))) (fun p => N - p) ?_ ?_
    · rw [Nat.card_Icc, Nat.add_sub_cancel] at h
      calc (A.card : ℝ) ≤ (Nat.floor ((N : ℝ) ^ (1 - lam)) : ℝ) := by exact_mod_cast h
        _ ≤ (N : ℝ) ^ (1 - lam) := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      have h2 := hn2 p hp'.1
      simp only [Finset.coe_Icc, Set.mem_Icc]
      exact ⟨by omega, Nat.le_floor hp'.2⟩
    · intro p hp q hq hpq
      have h1 := (hmem p (Finset.mem_filter.mp hp).1).1
      have h2 := (hmem q (Finset.mem_filter.mp hq).1).1
      have : N - p = N - q := hpq
      omega
  have hcardB : (Bst.card : ℝ) ≤ 20 * K4 * u0 ^ 2 * Real.exp (-u0) * Hstar N r' +
      2 * (j : ℝ) * (N : ℝ) ^ (1 - 1 / (j : ℝ)) := by
    rw [← hmainEq]
    refine le_trans (Nat.cast_le.mpr (Finset.card_le_card_of_injOn
      (fun p => (cofE N p, Pplus (N - p))) ?_ ?_)) h1
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      obtain ⟨hpN, hpp, hΩ, hsqf, _⟩ := hmem p hp'.1
      obtain ⟨hqp, heq, he1, hsup, hΩe⟩ := cofactor_facts (N - p) (hn2 p hp'.1)
      have hle : cofE N p * Pplus (N - p) ≤ N := by
        rw [cofE]
        omega
      have he_le : cofE N p ≤ N := le_trans (Nat.le_mul_of_pos_right _ hqp.pos) hle
      have hq_le : Pplus (N - p) ≤ N :=
        le_trans (Nat.le_mul_of_pos_left _ (by rw [cofE]; omega)) hle
      have hz : ((N : ℤ) + -1 * (cofE N p : ℤ) * (Pplus (N - p) : ℤ)) = (p : ℤ) := by
        have h3 : ((cofE N p * Pplus (N - p) : ℕ) : ℤ) = ((N - p : ℕ) : ℤ) := by
          rw [cofE]; exact_mod_cast heq
        push_cast [Nat.cast_sub hpN.le] at h3
        linarith
      have hexp : (N : ℝ) ^ (1 - 1 / u0) ≤ (N : ℝ) ^ (1 - 2 * lam) := by
        apply Real.rpow_le_rpow_of_exponent_le (by linarith)
        rw [hu0def, one_div_one_div]
        linarith
      simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_setOf_eq,
        Nat.floor_natCast]
      refine ⟨⟨by omega, by omega⟩, he1, hqp, hsup, ?_, ?_, trivial, lt_of_le_of_lt hexp hp'.2, ?_, ?_⟩
      · exact_mod_cast hle
      · rw [hrj']
        rw [cofE]
        omega
      · intro hf
        rw [cofE, heq]
        exact hsqf hf
      · rw [hz]
        simpa using hpp
    · intro p hp q hq hpq
      have hp1 := Finset.mem_filter.mp hp
      have hq1 := Finset.mem_filter.mp hq
      obtain ⟨_, heqp, _, _, _⟩ := cofactor_facts (N - p) (hn2 p hp1.1)
      obtain ⟨_, heqq, _, _, _⟩ := cofactor_facts (N - q) (hn2 q hq1.1)
      have h1 := (hmem p hp1.1).1
      have h2 := (hmem q hq1.1).1
      simp only [Prod.mk.injEq] at hpq
      have : N - p = N - q := by
        rw [← heqp, ← heqq]
        change cofE N p * Pplus (N - p) = cofE N q * Pplus (N - q)
        rw [hpq.1, hpq.2]
      omega
  have hcard : (S0.card : ℝ) ≤ (A.card : ℝ) + (Bst.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
  -- the small terms
  have hLe : L = Real.exp L2 := (Real.exp_log hLpos).symm
  have hjpos : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hjR2 : (j : ℝ) ≤ (R + 2) * L2 := by
    have : (j : ℝ) = (r' : ℝ) + (varpi N : ℝ) + 1 := by
      have : j = r' + varpi N + 1 := by omega
      rw [this]; push_cast; ring
    have hvp : (varpi N : ℝ) ≤ 1 := by unfold varpi; split_ifs <;> norm_num
    rw [this]
    nlinarith
  have hc1 : (R + 2) * (κ + 4) ≤ c := le_max_left _ _
  have hc2 : (κ + 3) / lam ≤ c := le_max_right _ _
  have hlamL : (κ + 3) * L2 ≤ lam * L := by
    have hx : (κ + 3) / lam * L2 ^ 2 ≤ L :=
      le_trans (mul_le_mul_of_nonneg_right hc2 (sq_nonneg _)) hcL
    have h1 : (κ + 3) * L2 ^ 2 ≤ lam * L := by
      have e : (κ + 3) * L2 ^ 2 = lam * ((κ + 3) / lam * L2 ^ 2) := by field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left hx hl0.le
    have hsq2 : L2 ≤ L2 ^ 2 := by nlinarith
    have h3 : (κ + 3) * L2 ≤ (κ + 3) * L2 ^ 2 := mul_le_mul_of_nonneg_left hsq2 (by linarith)
    linarith only [h1, h3]
  have hjL2 : (j : ℝ) * ((κ + 4) * L2) ≤ L := by
    have h1 : (R + 2) * (κ + 4) * L2 ^ 2 ≤ L :=
      le_trans (mul_le_mul_of_nonneg_right hc1 (sq_nonneg L2)) hcL
    have h2 : (j : ℝ) * ((κ + 4) * L2) ≤ (R + 2) * L2 * ((κ + 4) * L2) :=
      mul_le_mul_of_nonneg_right hjR2 (by positivity)
    have e : (R + 2) * L2 * ((κ + 4) * L2) = (R + 2) * (κ + 4) * L2 ^ 2 := by ring
    linarith only [h1, h2, e]
  have hsmall := small_est L L2 lam κ R C2 ε j hL2 hLe hκ hR hC hε hlamL hjpos hjR2 hjL2
    (by linarith)
  have hN1 : (N : ℝ) ^ (1 - lam) = (N : ℝ) * Real.exp (-(lam * L)) := by
    rw [Real.rpow_def_of_pos hNpos, ← hLdef, show L * (1 - lam) = L + -(lam * L) by ring,
      Real.exp_add, Real.exp_log hNpos]
  have hN2 : (N : ℝ) ^ (1 - 1 / (j : ℝ)) = (N : ℝ) * Real.exp (-(L / j)) := by
    rw [Real.rpow_def_of_pos hNpos, ← hLdef, show L * (1 - 1 / (j : ℝ)) = L + -(L / j) by ring,
      Real.exp_add, Real.exp_log hNpos]
  have hLk : L ^ (-κ - 2) = Real.exp (-((κ + 2) * L2)) := by
    rw [Real.rpow_def_of_pos hLpos, ← hL2def]
    ring_nf
  have hHge : 2 * C2 * (N : ℝ) * Real.exp (-((κ + 2) * L2)) ≤ Hstar N r' := by
    rw [← hLk]; exact hHlow
  have hH0 : 0 ≤ Hstar N r' := le_trans (by positivity) hHge
  have hsmall' : (N : ℝ) ^ (1 - lam) + 2 * (j : ℝ) * (N : ℝ) ^ (1 - 1 / (j : ℝ)) ≤ ε * Hstar N r' := by
    rw [hN1, hN2]
    calc (N : ℝ) * Real.exp (-(lam * L)) + 2 * (j : ℝ) * ((N : ℝ) * Real.exp (-(L / j)))
        = (N : ℝ) * (Real.exp (-(lam * L)) + 2 * j * Real.exp (-(L / j))) := by ring
      _ ≤ (N : ℝ) * (2 * ε * C2 * Real.exp (-((κ + 2) * L2))) :=
          mul_le_mul_of_nonneg_left hsmall hNpos.le
      _ = ε * (2 * C2 * (N : ℝ) * Real.exp (-((κ + 2) * L2))) := by ring
      _ ≤ ε * Hstar N r' := mul_le_mul_of_nonneg_left hHge hε.le
  have hmainle : 20 * K4 * u0 ^ 2 * Real.exp (-u0) * Hstar N r' ≤
      3 * K4 * lam⁻¹ ^ 2 * Real.exp (-1 / (3 * lam)) * Hstar N r' := by
    have hu : u0 ^ 2 = lam⁻¹ ^ 2 / 9 := by rw [hu0def]; field_simp; ring
    have he : Real.exp (-u0) = Real.exp (-1 / (3 * lam)) := by rw [hu0def, neg_div]
    rw [hu, he]
    have hX : 0 ≤ K4 * lam⁻¹ ^ 2 * Real.exp (-1 / (3 * lam)) * Hstar N r' := by positivity
    have e1 : 20 * K4 * (lam⁻¹ ^ 2 / 9) * Real.exp (-1 / (3 * lam)) * Hstar N r' =
        20 / 9 * (K4 * lam⁻¹ ^ 2 * Real.exp (-1 / (3 * lam)) * Hstar N r') := by ring
    have e2 : 3 * K4 * lam⁻¹ ^ 2 * Real.exp (-1 / (3 * lam)) * Hstar N r' =
        3 * (K4 * lam⁻¹ ^ 2 * Real.exp (-1 / (3 * lam)) * Hstar N r') := by ring
    rw [e1, e2]
    linarith only [hX]
  show (S0.card : ℝ) ≤ (3 * K4 * lam⁻¹ ^ 2 * Real.exp (-1 / (3 * lam)) + ε) * Hstar N r'
  rw [add_mul]
  linarith only [hcard, hcardA, hcardB, hsmall', hmainle]

/-! ## Case (2) -/

/-- the weight of Lemma 11.11 (squarefree case: `r♭`, general case: `r`) at `b = N` -/
def wN (flat : Bool) (N : ℕ) : ℕ → ℝ :=
  if flat = true then (fun d => (if Squarefree d then 1 else 0) *
    (if Nat.Coprime d N ∧ Even ((N : ℤ) * (d : ℤ)) then
      ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) else 0))
  else (fun d => if Nat.Coprime d N ∧ Even ((N : ℤ) * (d : ℤ)) then
      ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) else 0)

lemma wN_nonneg (flat : Bool) (N d : ℕ) : 0 ≤ wN flat N d := by
  have hρ : 0 ≤ ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    apply Finset.prod_nonneg
    intro p hp
    have : (2 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2
    apply div_nonneg <;> linarith
  unfold wN
  cases flat <;> simp only [Bool.false_eq_true, if_false, if_true] <;> split_ifs <;> linarith [hρ]

lemma u2_arith {c NP SS N L u0 MX K3 K4 TT γ r' H OT : ℝ}
    (h1 : c ≤ NP)
    (h2 : NP ≤ 20 * SS * N / L ^ 2 * (u0 ^ 2 * MX + K4 * u0 ^ 2 * Real.exp (-u0) * TT) + OT)
    (h3 : MX ≤ K3 * Real.exp (-γ * r') * TT)
    (h5 : SS * N / L ^ 2 * TT = H)
    (hu0 : u0 = 2 + γ * r' / 2)
    (hγr : 0 ≤ γ * r') (hSS : 0 ≤ SS) (hN : 0 ≤ N) (hTT : 0 ≤ TT) (hK3 : 0 ≤ K3) (hK4 : 0 ≤ K4) :
    c ≤ 1440 * (K3 + K4) * Real.exp (-γ * r' / 3) * H + OT := by
  have hpe := poly_exp (γ * r') hγr
  have hexp1 : Real.exp (-γ * r') ≤ Real.exp (-(γ * r' / 2)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hexp2 : Real.exp (-u0) ≤ Real.exp (-(γ * r' / 2)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hu0_pe : u0 ^ 2 * Real.exp (-(γ * r' / 2)) ≤ 72 * Real.exp (-γ * r' / 3) := by
    rw [hu0, show -γ * r' / 3 = -(γ * r' / 3) by ring]
    exact hpe
  have hK34 : u0 ^ 2 * (K3 * Real.exp (-γ * r')) + K4 * u0 ^ 2 * Real.exp (-u0) ≤
      72 * (K3 + K4) * Real.exp (-γ * r' / 3) := by
    have h1' := mul_le_mul_of_nonneg_left hexp1 (show 0 ≤ K3 * u0 ^ 2 by positivity)
    have h2' := mul_le_mul_of_nonneg_left hexp2 (show 0 ≤ K4 * u0 ^ 2 by positivity)
    have h3' := mul_le_mul_of_nonneg_left hu0_pe (by linarith : 0 ≤ K3 + K4)
    nlinarith
  have hinner : u0 ^ 2 * MX + K4 * u0 ^ 2 * Real.exp (-u0) * TT ≤
      72 * (K3 + K4) * Real.exp (-γ * r' / 3) * TT := by
    have h1' := mul_le_mul_of_nonneg_left h3 (sq_nonneg u0)
    have h2' := mul_le_mul_of_nonneg_right hK34 hTT
    nlinarith
  set AA : ℝ := SS * N / L ^ 2 with hAA
  have hAA0 : 0 ≤ AA := by positivity
  have hfac : 20 * SS * N / L ^ 2 = 20 * AA := by rw [hAA]; ring
  have hstep := mul_le_mul_of_nonneg_left hinner (show 0 ≤ 20 * AA by positivity)
  have hrew : 20 * AA * (72 * (K3 + K4) * Real.exp (-γ * r' / 3) * TT) =
      1440 * (K3 + K4) * Real.exp (-γ * r' / 3) * H := by rw [← h5, hAA]; ring
  rw [hfac] at h2
  linarith

lemma u2_small_est {A1 A2 A3 N L L2 lam κ R C2 ε k j H : ℝ}
    (hR : 0 < R) (hNpos : 0 < N) (hLpos : 0 < L) (hL2 : 1 ≤ L2) (hLe : L = Real.exp L2)
    (hNeq : N = Real.exp L) (hL20 : 20 ≤ L) (hl1 : lam ≤ 1 / 8)
    (hlamL : (κ + 3) * L2 ≤ lam * L) (hjpos : 0 < j) (hjR2 : j ≤ (R + 2) * L2)
    (hjL2 : j * ((κ + 4) * L2) ≤ L) (hk0 : 0 ≤ k) (hC2 : 0 < C2) (hε : 0 < ε)
    (hLε : (3 + 2 * k * (R + 2)) / (2 * ε * C2) + 1 ≤ L)
    (hHge : 2 * C2 * N * Real.exp (-((κ + 2) * L2)) ≤ H)
    (hA1 : A1 ≤ 2 * L) (hA2 : A2 ≤ 1) (hA3 : A3 ≤ 2 * N * Real.exp (-((κ + 3) * L2))) :
    A1 + A2 + A3 + k * (2 * j * N ^ (1 - 1 / j)) ≤ ε * H := by
  have hA12 : A1 + A2 ≤ N * Real.exp (-((κ + 3) * L2)) := by
    have hprod : N * Real.exp (-((κ + 3) * L2)) = Real.exp (L - (κ + 3) * L2) := by
      rw [hNeq, ← Real.exp_add]; ring_nf
    rw [hprod]
    have h78 : (7 / 8 : ℝ) * L ≤ L - (κ + 3) * L2 := by
      have := mul_le_mul_of_nonneg_right hl1 hLpos.le
      linarith
    have hq := Real.quadratic_le_exp_of_nonneg (show 0 ≤ (7 / 8 : ℝ) * L by positivity)
    have hpoly : 2 * L + 1 ≤ 1 + (7 / 8 : ℝ) * L + ((7 / 8 : ℝ) * L) ^ 2 / 2 := by nlinarith
    have hexp_le := Real.exp_le_exp.mpr h78
    linarith
  have hNj : 2 * j * N ^ (1 - 1 / j) ≤ 2 * (R + 2) * N * Real.exp (-((κ + 3) * L2)) := by
    have hLlog : Real.log N = L := by rw [hNeq, Real.log_exp]
    have hNpow : N ^ (1 - 1 / j) = N * Real.exp (-(L / j)) := by
      rw [Real.rpow_def_of_pos hNpos, hLlog, show L * (1 - 1 / j) = L + -(L / j) by ring,
        Real.exp_add, ← hNeq]
    have hLj : (κ + 4) * L2 ≤ L / j := by rw [le_div_iff₀ hjpos]; linarith
    have e2 : Real.exp (-(L / j)) ≤ Real.exp (-((κ + 4) * L2)) := Real.exp_le_exp.mpr (by linarith)
    have e3 : Real.exp (-((κ + 4) * L2)) = Real.exp (-((κ + 3) * L2)) * Real.exp (-L2) := by
      rw [← Real.exp_add]; ring_nf
    have e4 : L2 * Real.exp (-L2) ≤ 1 := by
      rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
      linarith [Real.add_one_le_exp L2]
    have e5 : 2 * j * Real.exp (-(L / j)) ≤ 2 * (R + 2) * Real.exp (-((κ + 3) * L2)) := by
      calc 2 * j * Real.exp (-(L / j))
          ≤ 2 * ((R + 2) * L2) * Real.exp (-((κ + 4) * L2)) :=
            mul_le_mul (by linarith) e2 (Real.exp_pos _).le (by positivity)
        _ = 2 * (R + 2) * Real.exp (-((κ + 3) * L2)) * (L2 * Real.exp (-L2)) := by rw [e3]; ring
        _ ≤ 2 * (R + 2) * Real.exp (-((κ + 3) * L2)) * 1 :=
            mul_le_mul_of_nonneg_left e4 (by positivity)
        _ = 2 * (R + 2) * Real.exp (-((κ + 3) * L2)) := mul_one _
    rw [hNpow]
    calc 2 * j * (N * Real.exp (-(L / j)))
        = (2 * j * Real.exp (-(L / j))) * N := by ring
      _ ≤ (2 * (R + 2) * Real.exp (-((κ + 3) * L2))) * N := mul_le_mul_of_nonneg_right e5 hNpos.le
      _ = 2 * (R + 2) * N * Real.exp (-((κ + 3) * L2)) := by ring
  have hkNj : k * (2 * j * N ^ (1 - 1 / j)) ≤ 2 * k * (R + 2) * N * Real.exp (-((κ + 3) * L2)) := by
    have := mul_le_mul_of_nonneg_left hNj hk0
    linarith
  have he6 : Real.exp (-((κ + 3) * L2)) = Real.exp (-((κ + 2) * L2)) / L := by
    rw [hLe, ← Real.exp_sub]; ring_nf
  have hdiv_le : (3 + 2 * k * (R + 2)) / L ≤ 2 * ε * C2 := by
    rw [div_le_iff₀ hLpos]
    have h1 : (3 + 2 * k * (R + 2)) / (2 * ε * C2) ≤ L := by linarith
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  calc A1 + A2 + A3 + k * (2 * j * N ^ (1 - 1 / j))
      ≤ (3 + 2 * k * (R + 2)) * N * Real.exp (-((κ + 3) * L2)) := by linarith
    _ = ((3 + 2 * k * (R + 2)) / L) * (N * Real.exp (-((κ + 2) * L2))) := by rw [he6]; ring
    _ ≤ (2 * ε * C2) * (N * Real.exp (-((κ + 2) * L2))) :=
        mul_le_mul_of_nonneg_right hdiv_le (by positivity)
    _ = ε * (2 * C2 * N * Real.exp (-((κ + 2) * L2))) := by ring
    _ ≤ ε * H := mul_le_mul_of_nonneg_left hHge hε.le

set_option maxHeartbeats 1000000 in
theorem u2_proof : U2Stmt := by
  intro R hR k hk
  set R' : ℝ := (R + (pR R : ℝ)) / 2 with hR'def
  have hRpR := lt_pR R
  have hRR' : R < R' := by rw [hR'def]; linarith
  have hR'0 : 0 < R' := by linarith
  have hR'p := lt_pR R'
  set Rp' : ℝ := (R' + (pR R' : ℝ)) / 2 with hRp'def
  have hγR : 0 < 1 - R' / Rp' := by
    rw [sub_pos, div_lt_one (by rw [hRp'def]; linarith)]
    rw [hRp'def]; linarith
  obtain ⟨K4, hK4, x0, hsu⟩ := sieve_unif R' hR'0
  obtain ⟨K3, hK3, x1, hms⟩ := Conjectures.Goldbach.KcOmegaMertensSmooth R' hR'0
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set γ : ℝ := min (1 / (9000 * (k : ℝ))) (1 - R' / Rp') with hγdef
  have hγ0 : 0 < γ := lt_min (by positivity) hγR
  have hγ1 : γ ≤ 1 / (9000 * (k : ℝ)) := min_le_left _ _
  have hγ2 : γ ≤ 1 - R' / Rp' := min_le_right _ _
  have hγh : γ ≤ 1 / 2 := by
    refine le_trans hγ1 ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hk0]
  refine ⟨γ, hγ0, 1440 * (k : ℝ) * (K3 + K4) + 1, by nlinarith only [hk0, hK3, hK4], ?_⟩
  intro η _ _ lam hl0 hl1
  set κ := R * Real.log (2 * R + 1) with hκdef
  have hκ : 0 ≤ κ := mul_nonneg hR.le (Real.log_nonneg (by linarith only [hR]))
  refine ⟨max 4 (κ + 3), le_max_left _ _, ?_⟩
  intro Bs hBs ε hε
  have hBs4 : 4 ≤ Bs := le_trans (le_max_left _ _) hBs
  have hBsκ : κ + 3 ≤ Bs := le_trans (le_max_right _ _) hBs
  have hC := C2_pos
  obtain ⟨Y₀, hY₀3, hYm⟩ := mertens_mark_lower
  obtain ⟨TB, hTB1, hTB⟩ := B_lower Bs (by linarith only [hBs4]) k hk
  obtain ⟨N₁, hN₁⟩ := Hstar_lower R hR
  have hτ : 0 < 1 - R / R' := by
    rw [sub_pos, div_lt_one hR'0]
    exact hRR'
  obtain ⟨N₂, hN₂⟩ := sN_small (1 - R / R') hτ
  set c : ℝ := max (max ((R + 2) * (κ + 4)) ((κ + 3) / lam)) ((R + 2) ^ 2) with hcdef
  have hc0 : 0 ≤ c := le_trans (by positivity) (le_max_right _ _)
  have hev : ∀ᶠ L : ℝ in atTop, c * Real.log L ^ 2 ≤ L := by
    have ho := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < 1)).bound
      (show (0 : ℝ) < 1 / (c + 1) by positivity)
    filter_upwards [ho, eventually_ge_atTop (1 : ℝ)] with L hL hL1
    have hlog0 : 0 ≤ Real.log L := Real.log_nonneg hL1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog0 _), Real.norm_of_nonneg (by positivity),
      Real.rpow_one] at hL
    have h2 : Real.log L ^ (2 : ℝ) = Real.log L ^ 2 := by
      rw [← Real.rpow_natCast]
      norm_num
    rw [h2] at hL
    have h1 : c * Real.log L ^ 2 ≤ c * (1 / (c + 1) * L) :=
      mul_le_mul_of_nonneg_left hL hc0
    have h3 : c * (1 / (c + 1) * L) ≤ L := by
      rw [← mul_assoc, mul_one_div]
      have hdiv : c / (c + 1) ≤ 1 := by rw [div_le_one (by linarith only [hc0])]; linarith only [hc0]
      nlinarith only [hdiv, hL1]
    linarith only [h1, h3]
  have hLtend : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev2 := hLtend.eventually hev
  have hev3 := hLtend.eventually_ge_atTop
    (max (max ((1 / lam + 1) ^ 2) ((3 + 2 * k * (R + 2)) / (2 * ε * C2) + 1)) (max 20 Y₀))
  have hev5 := (Real.tendsto_log_atTop.comp hLtend).eventually_ge_atTop TB
  have hev4 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (max (max x0 x1) 3)
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp (hev2.and (hev3.and (hev5.and hev4)))
  refine ⟨max (max N₁ N₂) N₃, ?_⟩
  intro N hN flat hflat j hj hjR
  have hNN₁ : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNN₂ : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  obtain ⟨hcL, hbig, hL2T, hNx⟩ := hN₃ N (le_trans (le_max_right _ _) hN)
  obtain ⟨hL2, hH⟩ := hN₁ N hNN₁
  obtain ⟨_, hsN, _⟩ := hN₂ N hNN₂
  set L := Real.log (N : ℝ) with hLdef
  set L2 := Real.log L with hL2def
  have hN3 : (3 : ℝ) ≤ N := le_trans (le_max_right _ _) hNx
  have hNx0 : x0 ≤ (N : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hNx
  have hNx1 : x1 ≤ (N : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hNx
  have hNpos : (0 : ℝ) < N := by linarith only [hN3]
  have hN1 : 1 ≤ N := by exact_mod_cast (show (1 : ℝ) ≤ N by linarith only [hN3])
  have hL1 : 1 ≤ L := by
    by_contra h
    push Not at h
    have hnp := Real.log_nonpos (Real.log_natCast_nonneg N) h.le
    rw [← hLdef, ← hL2def] at hnp
    linarith only [hnp, hL2]
  have hLpos : 0 < L := by linarith only [hL1]
  have hLlam : (1 / lam + 1) ^ 2 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hbig
  have hLε : (3 + 2 * k * (R + 2)) / (2 * ε * C2) + 1 ≤ L :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hbig
  have hL20 : 20 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hbig
  have hLY : Y₀ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hbig
  -- r'
  have hv : varpi N ≤ j - 1 := by omega
  have hcast : ((j - 1 - varpi N : ℕ) : ℝ) = (j : ℝ) - 1 - (varpi N : ℝ) := by
    rw [Nat.cast_sub hv, Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
  set r' := j - 1 - varpi N with hr'def
  have hr'R : (r' : ℝ) ≤ R * L2 := by rw [hcast]; exact hjR
  have hHlow := hH r' hj hr'R
  have hm : (R / R') * L2 ≤ mN N := by
    rw [mN, ← hLdef, ← hL2def]
    have hring : (1 - R / R') * L2 = L2 - (R / R') * L2 := by ring
    linarith only [hsN, hring]
  have hr'm : (r' : ℝ) ≤ R' * mN N := by
    have e1 : R * L2 = R' * ((R / R') * L2) := by field_simp
    calc (r' : ℝ) ≤ R * L2 := hr'R
      _ = R' * ((R / R') * L2) := e1
      _ ≤ R' * mN N := mul_le_mul_of_nonneg_left hm hR'0.le
  -- the dyadic system
  set lam0 := lam0Of Bs N with hlam0def
  set B := BOf Bs N with hBdef
  have hlam0 : 4 ≤ lam0 := by
    rw [hlam0def, lam0Of, ← hLdef, ← hL2def]
    nlinarith only [hBs4, hL2]
  have hexpL : Real.exp lam0 = L ^ Bs := by
    rw [Real.rpow_def_of_pos hLpos, hlam0def, lam0Of, ← hLdef, mul_comm]
  have hL4 : L ^ (4 : ℝ) ≤ Real.exp lam0 := by
    rw [hexpL]; exact Real.rpow_le_rpow_of_exponent_le hL1 hBs4
  have hL4' : L ^ (4 : ℝ) = L ^ 4 := by rw [← Real.rpow_natCast]; norm_num
  rw [hL4'] at hL4
  have hLexp : L ≤ Real.exp lam0 := by
    have h14 : L ^ 1 ≤ L ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
    rw [pow_one] at h14
    linarith only [h14, hL4]
  -- c L2^2 ≤ L consequences
  have hc1 : (R + 2) * (κ + 4) ≤ c := le_trans (le_max_left _ _) (le_max_left _ _)
  have hc2 : (κ + 3) / lam ≤ c := le_trans (le_max_right _ _) (le_max_left _ _)
  have hc3 : (R + 2) ^ 2 ≤ c := le_max_right _ _
  have hsq2 : L2 ≤ L2 ^ 2 := by nlinarith only [hL2]
  have hlamL : (κ + 3) * L2 ≤ lam * L := by
    have hx : (κ + 3) / lam * L2 ^ 2 ≤ L :=
      le_trans (mul_le_mul_of_nonneg_right hc2 (sq_nonneg _)) hcL
    have h1 : (κ + 3) * L2 ^ 2 ≤ lam * L := by
      have e : (κ + 3) * L2 ^ 2 = lam * ((κ + 3) / lam * L2 ^ 2) := by field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left hx hl0.le
    have h3 : (κ + 3) * L2 ≤ (κ + 3) * L2 ^ 2 := mul_le_mul_of_nonneg_left hsq2 (by linarith only [hκ])
    linarith only [h1, h3]
  have hM : MarksBelow lam lam0 N B :=
    marks_below lam Bs N (by linarith only [hlam0, hlam0def]) hLpos hNpos (small_pow lam L hl0 hL1 hLlam)
  have hNlam : (N : ℝ) ^ lam ≤ N := by
    have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ N by linarith only [hN3]) (show lam ≤ 1 by linarith only [hl1])
    rwa [Real.rpow_one] at this
  -- u0
  set u0 : ℝ := 2 + γ * (r' : ℝ) / 2 with hu0def
  have hu02 : 2 ≤ u0 := by
    rw [hu0def]
    have hgr : 0 ≤ γ * (r' : ℝ) := by positivity
    linarith only [hgr]
  have hu0L : u0 ≤ L ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    have hb : u0 ≤ (R + 2) * L2 := by
      have h1 : γ * (r' : ℝ) ≤ (1 / 2) * (R * L2) :=
        mul_le_mul hγh hr'R (Nat.cast_nonneg _) (by norm_num)
      rw [hu0def]; nlinarith only [h1, hL2, hR]
    have hb2 : ((R + 2) * L2) ^ 2 ≤ L := by
      have h1 := mul_le_mul_of_nonneg_right hc3 (sq_nonneg L2)
      nlinarith only [h1, hcL]
    calc u0 ≤ (R + 2) * L2 := hb
      _ = Real.sqrt (((R + 2) * L2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt L := Real.sqrt_le_sqrt hb2
  have hsq : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ N by linarith only [hN3])
      (show (1 / 2 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have hflat' : flat = true ∨ ∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ R' → (p : ℤ) ∣ (N : ℤ) := by
    rcases hflat with h | h
    · exact Or.inl h
    · exact Or.inr fun p hp hpR' => Int.natCast_dvd_natCast.mpr (h p hp (primes_le_R' R p hp hpR'))
  have hNne : (N : ℤ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hv' : (if Even (N : ℤ) then 0 else 1) = varpi N := by
    simp only [varpi, Int.even_coe_nat]
  have hrj : (r' + if Even (N : ℤ) then 0 else 1) + 1 = j := by rw [hv']; omega
  have hrj' : (r' + if Even (N : ℤ) then 0 else 1) = j - 1 := by omega
  -- Mertens (Lemma 11.5(c)) for `V_i`
  have hMr : ∀ V : Finset ℕ, (∀ p ∈ V, Nat.Prime p ∧ Odd p ∧ (p : ℝ) ≤ N ∧ ¬ ((p : ℤ) ∣ (N : ℤ))) →
      γ * (mN N + 2) ≤ ∑ p ∈ V, tpN N p →
      (∑ d ∈ (Finset.range (Nat.floor ((3 * (N : ℝ)) ^ ((r' + if Even (N : ℤ) then 0 else 1 : ℕ) : ℝ)) + 1)).filter
          (fun e : ℕ => (∀ p ∈ e.primeFactors, ((p : ℕ) : ℝ) ≤ (N : ℝ)) ∧ ∀ p ∈ V, ¬ (p ∣ e)),
        if 1 ≤ d ∧ ArithmeticFunction.cardFactors d = (r' + if Even (N : ℤ) then 0 else 1)
        then wN flat N d / (d : ℝ) else 0) ≤
        K3 * Real.exp (-γ * (r' : ℝ)) * (mN N ^ r' / (Nat.factorial r' : ℝ)) := by
    intro V hV hsum
    have h := hms (N : ℝ) hNx1 (N : ℤ) hNne (by simp)
    dsimp only at h
    simp only [Int.natAbs_natCast] at h
    have h' := h r' (by exact hr'm)
    cases flat with
    | true => exact h'.2.2.1 γ hγ0 hγh V hV (by exact hsum)
    | false =>
      have hdiv : ∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ R' → (p : ℤ) ∣ (N : ℤ) := by
        rcases hflat' with h | h
        · exact absurd h (by simp)
        · exact h
      have hγ2' : γ ≤ 1 - R' / ((R' + (sInf {p : ℕ | Nat.Prime p ∧ R' < (p : ℝ)} : ℕ)) / 2) := hγ2
      exact (h'.2.2.2 hdiv).2.2 γ hγ0 hγ2' V hV (by exact hsum)
  clear hms
  have hsu0 := hsu (N : ℝ) hNx0 (N : ℤ) hNne (by simp) (-1) (Or.inr rfl)
  dsimp only at hsu0
  simp only [Int.natAbs_natCast] at hsu0
  have hsu1 := fun S : ℕ → Prop =>
    (hsu0 r' (by exact hr'm) (N : ℝ) u0 hsq (by linarith only [hNpos]) hu02 hu0L flat hflat' S).1
  clear hsu0 hsu
  -- Decompose case (2) into (2a), (2a'), (2b), (2c)
  set S0 := (Pset flat j N).filter (fun p => bad2 flat η lam lam0 B k N j p) with hS0
  have hmem : ∀ p ∈ S0, p < N ∧ Nat.Prime p ∧ ArithmeticFunction.cardFactors (N - p) = j ∧
      (flat = true → Squarefree (N - p)) ∧ ¬ Good lam0 N B k p := by
    intro p hp
    rw [hS0, Finset.mem_filter, Pset, Finset.mem_filter, Finset.mem_range] at hp
    exact ⟨hp.1.1, hp.1.2.1, hp.1.2.2.1, hp.1.2.2.2, hp.2⟩
  have hj2 : 2 ≤ j := by omega
  have hn2 : ∀ p ∈ S0, 2 ≤ N - p := by
    intro p hp
    obtain ⟨_, _, hΩ, _, _⟩ := hmem p hp
    by_contra h
    have h1' : N - p = 0 ∨ N - p = 1 := by omega
    rcases h1' with h0 | h1'
    · rw [h0, ArithmeticFunction.cardFactors_zero] at hΩ; omega
    · rw [h1', ArithmeticFunction.cardFactors_one] at hΩ; omega
  set A1 := S0.filter (fun p => ¬ Nat.Coprime (cofE N p) N)
  set A2 := S0.filter (fun p => ¬ Even (N * cofE N p))
  set A3 := S0.filter (fun p => ∃ l : ℕ, l.Prime ∧ Real.exp lam0 < (l : ℝ) ∧ l ^ 2 ∣ N - p)
  let Mi : ℕ → Finset ℕ := fun i =>
    S0.filter (fun p => ∀ h, blkA B k i ≤ h → h ≤ blkB B k i → omegaI lam0 N h (cofE N p) = 0)
  set A4 := (Finset.range k).biUnion Mi
  have hcover : S0 ⊆ A1 ∪ (A2 ∪ (A3 ∪ A4)) := by
    intro p hp
    have hng : ¬ Good lam0 N B k p := (hmem p hp).2.2.2.2
    by_cases h1 : Nat.Coprime (cofE N p) N
    · by_cases h2 : Even (N * cofE N p)
      · by_cases h3 : ∃ l : ℕ, l.Prime ∧ Real.exp lam0 < (l : ℝ) ∧ l ^ 2 ∣ N - p
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h3⟩)))
        · refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ ?_))
          have h4 : ¬ (∀ i, i < k → ∃ h, blkA B k i ≤ h ∧ h ≤ blkB B k i ∧
              1 ≤ omegaI lam0 N h (cofE N p)) := fun h => hng ⟨h1, h2, h3, h⟩
          push Not at h4
          obtain ⟨i, hik, hi⟩ := h4
          rw [Finset.mem_biUnion]
          exact ⟨i, Finset.mem_range.mpr hik, Finset.mem_filter.mpr
            ⟨hp, fun h ha hb => by have := hi h ha hb; omega⟩⟩
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h2⟩))
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h1⟩)
  have hcard_split : (S0.card : ℝ) ≤ (A1.card : ℝ) + (A2.card : ℝ) + (A3.card : ℝ) +
      ∑ i ∈ Finset.range k, ((Mi i).card : ℝ) := by
    have h1 := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_union_le A2 (A3 ∪ A4)
    have h3 := Finset.card_union_le A3 A4
    have h4 : A4.card ≤ ∑ i ∈ Finset.range k, (Mi i).card := Finset.card_biUnion_le
    have htot : S0.card ≤ A1.card + A2.card + A3.card + ∑ i ∈ Finset.range k, (Mi i).card := by omega
    exact_mod_cast htot
  have hA1 : (A1.card : ℝ) ≤ 2 * L := by
    rw [hLdef]
    exact count_ncop S0 N hN1 (fun p hp => ⟨(hmem p hp).1, (hmem p hp).2.1⟩)
  have hA2 : (A2.card : ℝ) ≤ 1 := by
    refine count_odd S0 N j ?_ (fun p hp => ⟨(hmem p hp).1, (hmem p hp).2.1, (hmem p hp).2.2.1⟩) hj2
    by_cases he : Even N
    · exact Or.inr he
    · left
      have hv1 : varpi N = 1 := by unfold varpi; rw [if_neg he]
      omega
  have hexp2 : 2 ≤ Real.exp lam0 := by
    have h20 : (20 : ℝ) ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ (by norm_num) hL20 4
    linarith only [hL4, h20]
  have hA3 : (A3.card : ℝ) ≤ 2 * (N : ℝ) * Real.exp (-((κ + 3) * L2)) := by
    have hY1 : 1 ≤ Nat.floor (Real.exp lam0) := Nat.le_floor (by push_cast; linarith only [hexp2])
    have hc3' : (A3.card : ℝ) ≤ (N : ℝ) / (Nat.floor (Real.exp lam0) : ℝ) :=
      count_flawed S0 N lam0 hY1 (fun p hp => (hmem p hp).1)
    have hfl_ge : Real.exp lam0 / 2 ≤ (Nat.floor (Real.exp lam0) : ℝ) := by
      have := Nat.sub_one_lt_floor (Real.exp lam0)
      linarith only [this, hexp2]
    have hLκ : L ^ (κ + 3) ≤ Real.exp lam0 := by
      rw [hexpL]
      exact Real.rpow_le_rpow_of_exponent_le hL1 hBsκ
    have hLκ_eq : Real.exp (-((κ + 3) * L2)) = (L ^ (κ + 3))⁻¹ := by
      rw [← Real.rpow_neg hLpos.le, Real.rpow_def_of_pos hLpos, ← hL2def]
      ring_nf
    calc (A3.card : ℝ) ≤ (N : ℝ) / (Nat.floor (Real.exp lam0) : ℝ) := hc3'
      _ ≤ (N : ℝ) / (Real.exp lam0 / 2) :=
          div_le_div_of_nonneg_left hNpos.le (by positivity) hfl_ge
      _ = 2 * (N : ℝ) / Real.exp lam0 := by ring
      _ ≤ 2 * (N : ℝ) / L ^ (κ + 3) :=
          div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hLpos _) hLκ
      _ = 2 * (N : ℝ) * Real.exp (-((κ + 3) * L2)) := by rw [hLκ_eq, div_eq_mul_inv]
  -- Bounds on Mi i for each i < k
  have hm0 : 0 ≤ mN N := le_trans (by positivity) hm
  have hTT0 : 0 ≤ (Real.log (Real.log (N : ℝ)) -
      ∑ p ∈ N.primeFactors.filter (fun p => 2 < p), 1 / (p : ℝ)) ^ r' /
        (Nat.factorial r' : ℝ) := by
    have : 0 ≤ Real.log (Real.log (N : ℝ)) -
        ∑ p ∈ N.primeFactors.filter (fun p => 2 < p), 1 / (p : ℝ) := by
      simpa only [mN, sN] using hm0
    exact div_nonneg (pow_nonneg this _) (by positivity)
  have hSS0 : 0 ≤ (2 * ∏' (p : ℕ), if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
      ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    have := Sstar_nonneg N
    simpa only [Sstar, C2] using this
  have hH_eq : ((2 * ∏' (p : ℕ), if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
      ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) * (N : ℝ) /
      Real.log (N : ℝ) ^ 2 *
      ((Real.log (Real.log (N : ℝ)) - ∑ p ∈ N.primeFactors.filter (fun p => 2 < p), 1 / (p : ℝ)) ^ r' /
        (Nat.factorial r' : ℝ)) = Hstar N r' := by
    rw [Hstar, Sstar, mN, sN, C2]
    field_simp
  have hMi : ∀ i ∈ Finset.range k, ((Mi i).card : ℝ) ≤
      1440 * (K3 + K4) * Real.exp (-γ * (r' : ℝ) / 3) * Hstar N r' +
        2 * (j : ℝ) * (N : ℝ) ^ (1 - 1 / (j : ℝ)) := by
    intro i hi
    have hik : i < k := Finset.mem_range.mp hi
    set V := Vset lam0 N B k i with hVdef
    have hV1 : ∀ p ∈ V, Nat.Prime p ∧ Odd p ∧ (p : ℝ) ≤ N ∧ ¬ ((p : ℤ) ∣ (N : ℤ)) := by
      intro p hp
      obtain ⟨h, h1, h2, hph⟩ := mem_Vset lam0 N B k i p hp
      obtain ⟨_, hp2, hpp, hpN⟩ := mark_gt lam0 (by linarith only [hlam0]) N h p hph
      have hh1 : 1 ≤ h := le_trans (by unfold blkA; omega) h1
      have hhB : h ≤ B := le_trans h2 (blk_le B k i hk hik)
      have hple : (p : ℝ) ≤ Real.exp (((2 : ℕ) ^ h : ℝ) * lam0) := (Finset.mem_filter.mp hph).2.2.2.1
      have hmark : Real.exp (((2 : ℕ) ^ h : ℝ) * lam0) < (N : ℝ) ^ lam := hM h hh1 hhB
      exact ⟨hpp, hpp.odd_of_ne_two (by omega), le_trans (le_trans hple hmark.le) hNlam, hpN⟩
    have hV2 : γ * (mN N + 2) ≤ ∑ p ∈ V, tpN N p := by
      have h1 := Vset_tp lam0 (by linarith only [hlam0]) N B k i hN1 Y₀ hYm (le_trans hLY hLexp)
      have h2 := hTB N hL2T
      have hL20' : 2 * L / Real.exp lam0 ≤ 1 / 100 := by
        have hstep1 : 2 * L / Real.exp lam0 ≤ 2 * L / L ^ 4 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hL4
        have hstep2 : 2 * L / L ^ 4 ≤ 1 / 100 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have hL3 : (20 : ℝ) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) hL20 3
          have hL4e : L ^ 4 = L * L ^ 3 := by ring
          nlinarith only [hL20, hL3, hL4e]
        linarith only [hstep1, hstep2]
      have hlog2 : (2 / 15 : ℝ) ≤ Real.log 2 - 1 / 2 - 2 * L / Real.exp lam0 := by
        have := Real.log_two_gt_d9
        linarith only [this, hL20']
      have hsN0 : 0 ≤ sN N := Finset.sum_nonneg fun p _ => by positivity
      have hm_le : mN N + 2 ≤ 3 * L2 := by
        rw [mN, ← hLdef, ← hL2def]
        linarith only [hsN0, hL2]
      have h3 : γ * (mN N + 2) ≤ (1 / (9000 * (k : ℝ))) * (3 * L2) :=
        mul_le_mul hγ1 hm_le (by linarith only [hm0]) (by positivity)
      have h4 : (1 / (9000 * (k : ℝ))) * (3 * L2) = (L2 / (400 * (k : ℝ))) * (2 / 15) := by
        field_simp; ring
      have h5 : (L2 / (400 * (k : ℝ))) * (2 / 15) ≤
          ((B / k - 3 : ℕ) : ℝ) * (Real.log 2 - 1 / 2 - 2 * L / Real.exp lam0) :=
        mul_le_mul h2 hlog2 (by norm_num) (Nat.cast_nonneg _)
      rw [← hLdef] at h1
      linarith only [h1, h3, h4, h5]
    set Si : ℕ → Prop := fun e => ∀ p ∈ V, ¬ (p ∣ e)
    have hMrV := hMr V hV1 hV2
    have hsuV := hsu1 Si
    rw [hrj] at hsuV
    refine u2_arith ?_ hsuV ?_ hH_eq hu0def (by positivity) hSS0 hNpos.le hTT0
      (by linarith only [hK3]) (by linarith only [hK4])
    · refine Nat.cast_le.mpr (Finset.card_le_card_of_injOn
        (fun p => (cofE N p, Pplus (N - p))) ?_ ?_)
      · intro p hp
        have hp' := Finset.mem_filter.mp hp
        obtain ⟨hpN, hpp, hΩ, hsqf, _⟩ := hmem p hp'.1
        obtain ⟨hqp, heq, he1, hsup, hΩe⟩ := cofactor_facts (N - p) (hn2 p hp'.1)
        have hle : cofE N p * Pplus (N - p) ≤ N := by rw [cofE]; omega
        have he_le : cofE N p ≤ N := le_trans (Nat.le_mul_of_pos_right _ hqp.pos) hle
        have hq_le : Pplus (N - p) ≤ N :=
          le_trans (Nat.le_mul_of_pos_left _ (by rw [cofE]; omega)) hle
        have hz : ((N : ℤ) + -1 * (cofE N p : ℤ) * (Pplus (N - p) : ℤ)) = (p : ℤ) := by
          have h3 : ((cofE N p * Pplus (N - p) : ℕ) : ℤ) = ((N - p : ℕ) : ℤ) := by
            rw [cofE]; exact_mod_cast heq
          push_cast [Nat.cast_sub hpN.le] at h3
          linarith only [h3]
        simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_setOf_eq,
          Nat.floor_natCast]
        refine ⟨⟨by omega, by omega⟩, he1, hqp, hsup, ?_, ?_, ?_, trivial, ?_, ?_⟩
        · exact_mod_cast hle
        · rw [hrj', cofE]; omega
        · exact not_dvd_of_miss lam0 N B k i (cofE N p) he1 hp'.2
        · intro hf; rw [cofE, heq]; exact hsqf hf
        · rw [hz]; simpa using hpp
      · intro p hp q hq hpq
        have hp1 := Finset.mem_filter.mp hp
        have hq1 := Finset.mem_filter.mp hq
        obtain ⟨_, heqp, _, _, _⟩ := cofactor_facts (N - p) (hn2 p hp1.1)
        obtain ⟨_, heqq, _, _, _⟩ := cofactor_facts (N - q) (hn2 q hq1.1)
        have h1 := (hmem p hp1.1).1
        have h2 := (hmem q hq1.1).1
        simp only [Prod.mk.injEq] at hpq
        have : N - p = N - q := by
          rw [← heqp, ← heqq]
          change cofE N p * Pplus (N - p) = cofE N q * Pplus (N - q)
          rw [hpq.1, hpq.2]
        omega
    · have hMx_le := le_trans (Mx_le_Mr (N : ℝ) (by linarith only [hN3]) _ (wN flat N)
        (wN_nonneg flat N) Si V (fun d _ hd => hd)) hMrV
      simpa only [mN, sN, wN] using hMx_le
  -- Sum over i < k
  have hsumMi : ∑ i ∈ Finset.range k, ((Mi i).card : ℝ) ≤
      1440 * (k : ℝ) * (K3 + K4) * Real.exp (-γ * (r' : ℝ) / 3) * Hstar N r' +
        (k : ℝ) * (2 * (j : ℝ) * (N : ℝ) ^ (1 - 1 / (j : ℝ))) := by
    calc ∑ i ∈ Finset.range k, ((Mi i).card : ℝ)
        ≤ ∑ _i ∈ Finset.range k, (1440 * (K3 + K4) * Real.exp (-γ * (r' : ℝ) / 3) * Hstar N r' +
            2 * (j : ℝ) * (N : ℝ) ^ (1 - 1 / (j : ℝ))) := Finset.sum_le_sum hMi
      _ = (k : ℝ) * (1440 * (K3 + K4) * Real.exp (-γ * (r' : ℝ) / 3) * Hstar N r' +
            2 * (j : ℝ) * (N : ℝ) ^ (1 - 1 / (j : ℝ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = _ := by ring
  -- Bound the small terms
  have hLe : L = Real.exp L2 := (Real.exp_log hLpos).symm
  have hNeq : (N : ℝ) = Real.exp L := (Real.exp_log hNpos).symm
  have hjpos : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hjR2 : (j : ℝ) ≤ (R + 2) * L2 := by
    have hjeq : (j : ℝ) = (r' : ℝ) + (varpi N : ℝ) + 1 := by
      have : j = r' + varpi N + 1 := by omega
      rw [this]; push_cast; ring
    have hvp : (varpi N : ℝ) ≤ 1 := by unfold varpi; split_ifs <;> norm_num
    rw [hjeq]; nlinarith only [hr'R, hL2, hvp]
  have hjL2 : (j : ℝ) * ((κ + 4) * L2) ≤ L := by
    have h1 : (R + 2) * (κ + 4) * L2 ^ 2 ≤ L :=
      le_trans (mul_le_mul_of_nonneg_right hc1 (sq_nonneg L2)) hcL
    have h2 : (j : ℝ) * ((κ + 4) * L2) ≤ (R + 2) * L2 * ((κ + 4) * L2) :=
      mul_le_mul_of_nonneg_right hjR2 (by positivity)
    have e : (R + 2) * L2 * ((κ + 4) * L2) = (R + 2) * (κ + 4) * L2 ^ 2 := by ring
    linarith only [h1, h2, e]
  have hLk : L ^ (-κ - 2) = Real.exp (-((κ + 2) * L2)) := by
    rw [Real.rpow_def_of_pos hLpos, ← hL2def]; ring_nf
  have hHge : 2 * C2 * (N : ℝ) * Real.exp (-((κ + 2) * L2)) ≤ Hstar N r' := by
    rw [← hLk]; exact hHlow
  have hH0 : 0 ≤ Hstar N r' := le_trans (by positivity) hHge
  have hsmall_tot := u2_small_est hR hNpos hLpos hL2 hLe hNeq hL20 hl1 hlamL hjpos hjR2 hjL2
    (Nat.cast_nonneg k) hC hε hLε hHge hA1 hA2 hA3
  have hmain_pos : 0 ≤ Real.exp (-γ * (r' : ℝ) / 3) * Hstar N r' :=
    mul_nonneg (Real.exp_pos _).le hH0
  show (S0.card : ℝ) ≤ ((1440 * (k : ℝ) * (K3 + K4) + 1) * Real.exp (-γ * (r' : ℝ) / 3) + ε) * Hstar N r'
  have hrew : ((1440 * (k : ℝ) * (K3 + K4) + 1) * Real.exp (-γ * (r' : ℝ) / 3) + ε) * Hstar N r' =
      1440 * (k : ℝ) * (K3 + K4) * Real.exp (-γ * (r' : ℝ) / 3) * Hstar N r' +
        Real.exp (-γ * (r' : ℝ) / 3) * Hstar N r' + ε * Hstar N r' := by ring
  rw [hrew]
  linarith only [hcard_split, hsumMi, hsmall_tot, hmain_pos]

end

end U1110

end KcSatheTarget
