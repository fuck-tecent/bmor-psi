import Mathlib
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Red.Facts
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Defs
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Elem.Basic
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Elem.Sieve.MertensUp
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Elem.Sieve.Classes
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Elem.Sieve.Count
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Elem.Sieve.Reduce

/-! Block (d), KTd: the upper-bound sieve of Proposition 8.5 in the form `SieveUpperStmt`
(no hypothesis on zeros).  The multipliers are controlled by `AY_mem_facts` of
Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Red.Facts (on main). -/

namespace KcSec10.SievePair

open Finset KcSec10.SieveMertens

/-- The facts on a multiplier of `A♭_N` used by the sieve. -/
lemma aset_facts (N k : ℕ) (B : ℝ) (hB : 2 ≤ B) (hN3 : 3 ≤ N)
    (hL2 : 2 ≤ Real.log (N : ℝ))
    (hfam : (7 : ℝ) ^ ((k : ℝ) - 1) * B * Real.log (Real.log (N : ℝ)) ≤
      Real.log (N : ℝ) ^ ((1 : ℝ) / 2))
    (a : ℕ) (ha : a ∈ KcThm114.Aset N k (KcThm114.stdLam N B)) :
    Adm N a ∧ 1 ≤ a ∧
      (a : ℝ) ≤ Real.exp (2 * (k : ℝ) * Real.log (N : ℝ) ^ ((1 : ℝ) / 2)) := by
  classical
  set lam := KcThm114.stdLam N B with hlam
  have hBpos : 0 < B := by linarith
  have hF : KcThm26.Family N k lam B ((1 : ℝ) / 2) := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [hlam, KcThm114.stdLam, Nat.cast_one, sub_self, Real.rpow_zero, one_mul]
      exact le_rfl
    · exact hfam
    · intro i _ _
      simp only [hlam, KcThm114.stdLam]
      have e : (((i + 1 : ℕ) : ℝ) - 1) = ((i : ℝ) - 1) + 1 := by push_cast; ring
      rw [e, Real.rpow_add_one (by norm_num : (7 : ℝ) ≠ 0)]
      apply le_of_eq
      ring
  have hdisj : ∀ i j : Fin k, i ≠ j →
      Disjoint (KcThm26.markSet N k lam i) (KcThm26.markSet N k lam j) :=
    fun i j hij => KcThm26.MinRed.markSet_disjoint hF hBpos hN3 hij
  have hmemA := Finset.mem_filter.mp ha
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp hmemA.1).1
  have haY : a ∈ KcThm26.AY N k lam a := by
    unfold KcThm26.AY
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hmemA.2⟩
  obtain ⟨_, hcop, _, hmem, hbd⟩ := KcThm26.MinRed.AY_mem_facts hF hBpos hN3 hdisj haY
  refine ⟨⟨by omega, ?_⟩, ha1, hbd⟩
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpa := Nat.dvd_of_mem_primeFactors hp
  obtain ⟨i, hi⟩ := hmem p hpp hpa
  have hb := (KcThm26.MinRed.mark_bounds hF hBpos hN3 hi).1
  have hlam1 : lam 1 = B * Real.log (Real.log (N : ℝ)) := by
    simp only [hlam, KcThm114.stdLam, Nat.cast_one, sub_self, Real.rpow_zero, one_mul]
  have hll : Real.log 2 ≤ Real.log (Real.log (N : ℝ)) := Real.log_le_log (by norm_num) hL2
  have hl2 := Real.log_two_gt_d9
  have hexp : 2 < Real.exp (lam 1) := by
    have := Real.add_one_le_exp (lam 1)
    rw [hlam1] at this ⊢
    nlinarith
  refine ⟨?_, ?_⟩
  · have : (2 : ℝ) < p := lt_trans hexp hb
    exact_mod_cast this
  · intro hpN
    have hc : Nat.Coprime p N := Nat.Coprime.coprime_dvd_left hpa hcop
    exact hpp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hc hpN)

/-- `S_a(N) ≥ 2 C₂` for admissible `a`. -/
lemma Sa_ge (N a : ℕ) (hA : Adm N a) : 2 * KcThm114.twinConst ≤ KcThm114.Sa N a := by
  have h1 := KcThm114.two_twinConst_le_Sing N
  have h2 := KcThm114.prod_a_one_le a (fun p hp => (hA.2 p hp).1)
  have htc := KcThm114.twinConst_pos
  unfold KcThm114.Sa
  nlinarith

/-- `M ≤ (y - x)/a + 1`. -/
lemma shiftM_le (N a : ℕ) (ha : 1 ≤ a) (x y : ℝ) (hxy : x ≤ y) (hy : y ≤ (N : ℝ)) :
    (shiftM N a x y : ℝ) ≤ (y - x) / (a : ℝ) + 1 := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hnn : 0 ≤ ((N : ℝ) - x) / (a : ℝ) := div_nonneg (by linarith) ha0.le
  have hfl : (Nat.floor (((N : ℝ) - x) / (a : ℝ)) : ℝ) ≤ ((N : ℝ) - x) / (a : ℝ) :=
    Nat.floor_le hnn
  have hce : ((N : ℝ) - y) / (a : ℝ) ≤ (shiftU N a y : ℝ) := Nat.le_ceil _
  have hdiff : ((N : ℝ) - x) / (a : ℝ) - ((N : ℝ) - y) / (a : ℝ) = (y - x) / (a : ℝ) := by
    field_simp; ring
  have hyx : 0 ≤ (y - x) / (a : ℝ) := div_nonneg (by linarith) ha0.le
  unfold shiftM
  rcases le_or_gt (shiftU N a y) (Nat.floor (((N : ℝ) - x) / (a : ℝ)) + 1) with h | h
  · rw [Nat.cast_sub h]
    push_cast
    linarith
  · rw [Nat.sub_eq_zero_of_le h.le, Nat.cast_zero]
    linarith

/-- Eventually-true conditions on `N`. -/
lemma eventually_nat_of_real (P : ℝ → Prop) (h : ∀ᶠ x : ℝ in Filter.atTop, P x) :
    ∀ᶠ N : ℕ in Filter.atTop, P (N : ℝ) :=
  tendsto_natCast_atTop_atTop.eventually h

lemma eventually_nat_of_log (P : ℝ → Prop) (h : ∀ᶠ x : ℝ in Filter.atTop, P x) :
    ∀ᶠ N : ℕ in Filter.atTop, P (Real.log (N : ℝ)) :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually h

lemma ev_log_le (c : ℝ) (hc : 0 < c) :
    ∀ᶠ x : ℝ in Filter.atTop, Real.log x ≤ c * x ^ ((1 : ℝ) / 2) := by
  have ho := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound hc
  filter_upwards [ho, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (show (0 : ℝ) ≤ x by linarith) _)] at hx
  exact le_trans (le_abs_self _) hx

lemma ev_sqrt_small (k : ℝ) (hk : 0 ≤ k) :
    ∀ᶠ x : ℝ in Filter.atTop, 2 * k * x ^ ((1 : ℝ) / 2) ≤ x / 20 := by
  filter_upwards [Filter.eventually_ge_atTop ((40 * k) ^ 2 + 1)] with x hx
  have hx0 : 0 ≤ x := by nlinarith
  have hsq : x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2) = x := by
    rw [← Real.rpow_add' hx0 (by norm_num)]; norm_num
  have hs0 : 0 ≤ x ^ ((1 : ℝ) / 2) := Real.rpow_nonneg hx0 _
  have hge : 40 * k ≤ x ^ ((1 : ℝ) / 2) := by
    by_contra hlt
    push_neg at hlt
    have : x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2) < (40 * k) * (40 * k) :=
      mul_self_lt_mul_self hs0 hlt
    nlinarith
  nlinarith

lemma ev_log_cube (c : ℝ) (hc : 0 < c) :
    ∀ᶠ x : ℝ in Filter.atTop, Real.log x ^ (3 : ℝ) ≤ c * x ^ ((1 : ℝ) / 2) := by
  have ho := (isLittleO_log_rpow_rpow_atTop (3 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).bound hc
  filter_upwards [ho, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (show (0 : ℝ) ≤ x by linarith) _)] at hx
  exact le_trans (le_abs_self _) hx

lemma ev_rpow_ge (e : ℝ) (he : 0 < e) : ∀ᶠ x : ℝ in Filter.atTop, 2 ≤ x ^ e :=
  (tendsto_rpow_atTop he).eventually (Filter.eventually_ge_atTop 2)

/-- The arithmetic of the final bound, with `n = N^(1/16)`. -/
lemma final_arith (L n X Sa tc CF CG Z cnt M G : ℝ) (hL1 : 1 ≤ L) (hn2 : 2 ≤ n)
    (htc : 0 < tc) (hCF : 0 < CF) (hCG : 0 < CG) (hSa : 2 * tc ≤ Sa)
    (hX : n ^ 12 ≤ X) (hZ : Z ≤ n ^ 2) (hZ0 : 0 ≤ Z)
    (hM : M ≤ 2 * X) (hM0 : 0 ≤ M) (hG : G ≤ 256 * CG / L ^ 2) (hG0 : 0 ≤ G)
    (hcnt : cnt ≤ (1 + CF) * M * (G * (Sa / (2 * tc))) + CF * (n ^ 4 * (L / 4)))
    (hcube : (4 + CF) * L ^ 3 ≤ 2 * tc * n ^ 8) :
    L ^ 2 * (2 * (Z + 1) + cnt) ≤ ((1 + CF) * 256 * CG / tc + 1) * Sa * X := by
  have hL0 : 0 < L := by linarith
  have hSa0 : 0 < Sa := by linarith
  have hX0 : 0 ≤ X := le_trans (by positivity) hX
  have hn0 : 0 < n := by linarith
  -- the main term
  have hmain : L ^ 2 * ((1 + CF) * M * (G * (Sa / (2 * tc)))) ≤
      (1 + CF) * 256 * CG / tc * Sa * X := by
    have hLG : L ^ 2 * G ≤ 256 * CG := by
      have := mul_le_mul_of_nonneg_left hG (sq_nonneg L)
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    have hq : 0 ≤ Sa / (2 * tc) := by positivity
    calc L ^ 2 * ((1 + CF) * M * (G * (Sa / (2 * tc))))
        = (1 + CF) * M * (L ^ 2 * G) * (Sa / (2 * tc)) := by ring
      _ ≤ (1 + CF) * (2 * X) * (256 * CG) * (Sa / (2 * tc)) := by
          apply mul_le_mul_of_nonneg_right _ hq
          apply mul_le_mul (mul_le_mul_of_nonneg_left hM (by linarith)) hLG
            (by positivity) (by positivity)
      _ = (1 + CF) * 256 * CG / tc * Sa * X := by field_simp
  -- the error terms
  have hn4 : 1 ≤ n ^ 4 := one_le_pow₀ (by linarith)
  have hZ1 : 2 * (Z + 1) ≤ 4 * n ^ 4 := by
    have : n ^ 2 ≤ n ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  have hL23 : L ^ 2 ≤ L ^ 3 := pow_le_pow_right₀ hL1 (by norm_num)
  have herr : L ^ 2 * (2 * (Z + 1) + CF * (n ^ 4 * (L / 4))) ≤ Sa * X := by
    have h1 : L ^ 2 * (2 * (Z + 1) + CF * (n ^ 4 * (L / 4))) ≤ (4 + CF) * L ^ 3 * n ^ 4 := by
      have e : L ^ 2 * (CF * (n ^ 4 * (L / 4))) = CF / 4 * L ^ 3 * n ^ 4 := by ring
      have a1 : L ^ 2 * (2 * (Z + 1)) ≤ L ^ 3 * (4 * n ^ 4) :=
        mul_le_mul hL23 hZ1 (by linarith) (by positivity)
      have a2 : CF / 4 * L ^ 3 * n ^ 4 ≤ CF * L ^ 3 * n ^ 4 := by
        have : 0 ≤ L ^ 3 * n ^ 4 := by positivity
        nlinarith
      nlinarith
    have h2 : (4 + CF) * L ^ 3 * n ^ 4 ≤ 2 * tc * n ^ 8 * n ^ 4 :=
      mul_le_mul_of_nonneg_right hcube (by positivity)
    have h3 : 2 * tc * n ^ 8 * n ^ 4 = 2 * tc * n ^ 12 := by ring
    have h4 : 2 * tc * n ^ 12 ≤ Sa * X := mul_le_mul hSa hX (by positivity) hSa0.le
    linarith
  have hsplit : L ^ 2 * (2 * (Z + 1) + cnt) ≤
      L ^ 2 * (2 * (Z + 1) + CF * (n ^ 4 * (L / 4))) +
        L ^ 2 * ((1 + CF) * M * (G * (Sa / (2 * tc)))) := by
    have := mul_le_mul_of_nonneg_left hcnt (sq_nonneg L)
    nlinarith
  calc L ^ 2 * (2 * (Z + 1) + cnt) ≤ Sa * X + (1 + CF) * 256 * CG / tc * Sa * X := by linarith
    _ = ((1 + CF) * 256 * CG / tc + 1) * Sa * X := by ring

/-- **Proposition 8.5 (upper-bound sieve)**, in the form `SieveUpperStmt`. -/
theorem sieveUpper : KcThm114.SieveUpperStmt := by
  intro k _ B hB
  obtain ⟨CF, hCF, hPS⟩ := pair_sieve
  obtain ⟨CG, hCG, hMG⟩ := mertens_two_upper
  have htc := KcThm114.twinConst_pos
  refine ⟨(1 + CF) * 256 * CG / KcThm114.twinConst + 1, by positivity, ?_⟩
  have h7 : 0 < (7 : ℝ) ^ ((k : ℝ) - 1) * B := by
    have : 0 < B := by linarith
    positivity
  have E1 : ∀ᶠ N : ℕ in Filter.atTop, 3 ≤ N := Filter.eventually_ge_atTop 3
  have E2 := eventually_nat_of_log (fun L => 2 ≤ L) (Filter.eventually_ge_atTop 2)
  have E3 := eventually_nat_of_log
    (fun L => (7 : ℝ) ^ ((k : ℝ) - 1) * B * Real.log L ≤ L ^ ((1 : ℝ) / 2)) (by
      filter_upwards [ev_log_le (1 / ((7 : ℝ) ^ ((k : ℝ) - 1) * B)) (by positivity)] with x hx
      calc (7 : ℝ) ^ ((k : ℝ) - 1) * B * Real.log x
          ≤ (7 : ℝ) ^ ((k : ℝ) - 1) * B * (1 / ((7 : ℝ) ^ ((k : ℝ) - 1) * B) *
              x ^ ((1 : ℝ) / 2)) := mul_le_mul_of_nonneg_left hx h7.le
        _ = x ^ ((1 : ℝ) / 2) := by field_simp)
  have E4 := eventually_nat_of_log (fun L => 2 * (k : ℝ) * L ^ ((1 : ℝ) / 2) ≤ L / 20)
    (ev_sqrt_small (k : ℝ) (Nat.cast_nonneg k))
  have E5 := eventually_nat_of_real (fun x => 2 ≤ x ^ ((1 : ℝ) / 16))
    (ev_rpow_ge _ (by norm_num))
  have E6 := eventually_nat_of_real
    (fun x => (4 + CF) * Real.log x ^ (3 : ℝ) ≤ 2 * KcThm114.twinConst * x ^ ((1 : ℝ) / 2)) (by
      filter_upwards [ev_log_cube (2 * KcThm114.twinConst / (4 + CF)) (by positivity)] with x hx
      have h4 : 0 < 4 + CF := by linarith
      calc (4 + CF) * Real.log x ^ (3 : ℝ)
          ≤ (4 + CF) * (2 * KcThm114.twinConst / (4 + CF) * x ^ ((1 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hx h4.le
        _ = 2 * KcThm114.twinConst * x ^ ((1 : ℝ) / 2) := by field_simp)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (E1.and (E2.and (E3.and (E4.and (E5.and E6)))))
  refine ⟨N₀, ?_⟩
  intro N hN hEven a ha x y hx hxy hy hlen
  obtain ⟨h3, hL2, hfam, hsm, h16, hcube⟩ := hN₀ N hN
  obtain ⟨hA, ha1, habd⟩ := aset_facts N k B hB h3 hL2 hfam a ha
  have hN0 : N ≠ 0 := by omega
  have hNr : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h3
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  set L := Real.log (N : ℝ) with hLdef
  have hL1 : 1 ≤ L := by linarith
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha1
  set n := (N : ℝ) ^ ((1 : ℝ) / 16) with hndef
  have hpow : ∀ m : ℕ, n ^ m = (N : ℝ) ^ ((m : ℝ) / 16) := by
    intro m
    rw [hndef, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    congr 1; ring
  -- `a ≤ N^(1/20)` and `|J|/a ≥ N^(3/4)`
  have hasmall : (a : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 20) := by
    rw [Real.rpow_def_of_pos hNpos]
    calc (a : ℝ) ≤ Real.exp (2 * (k : ℝ) * L ^ ((1 : ℝ) / 2)) := habd
      _ ≤ Real.exp (L * (1 / 20)) := Real.exp_le_exp.mpr (by linarith)
  have hX : n ^ 12 ≤ (y - x) / (a : ℝ) := by
    rw [hpow]
    have e : ((12 : ℕ) : ℝ) / 16 = (4 : ℝ) / 5 - 1 / 20 := by norm_num
    rw [e, Real.rpow_sub hNpos]
    calc (N : ℝ) ^ ((4 : ℝ) / 5) / (N : ℝ) ^ ((1 : ℝ) / 20)
        ≤ (N : ℝ) ^ ((4 : ℝ) / 5) / (a : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) ha0 hasmall
      _ ≤ (y - x) / (a : ℝ) := div_le_div_of_nonneg_right hlen ha0.le
  have hn2 : 2 ≤ n := h16
  have hX1 : 1 ≤ (y - x) / (a : ℝ) := le_trans (one_le_pow₀ (by linarith)) hX
  -- the sieve parameters
  set Z : ℕ := Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 8)) with hZdef
  have hn8 : (N : ℝ) ^ ((1 : ℝ) / 8) = n ^ 2 := by rw [hpow]; norm_num
  have hn4 : (N : ℝ) ^ ((1 : ℝ) / 4) = n ^ 4 := by rw [hpow]; norm_num
  have hZup : (Z : ℝ) ≤ n ^ 2 := by
    rw [← hn8]; exact Nat.floor_le (by positivity)
  have hZlow : n ≤ (Z : ℝ) := by
    have := Nat.lt_floor_add_one ((N : ℝ) ^ ((1 : ℝ) / 8))
    rw [← hZdef, hn8] at this
    nlinarith
  have hZ2 : 2 ≤ Z := by
    have : (2 : ℝ) ≤ (Z : ℝ) := le_trans hn2 hZlow
    exact_mod_cast this
  have hZy : (Z : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [hn4]
    have : n ^ 2 < n ^ 4 := pow_lt_pow_right₀ (by linarith) (by norm_num)
    linarith
  have hlogZ : L / 16 ≤ Real.log (Z : ℝ) := by
    have : Real.log n ≤ Real.log (Z : ℝ) := Real.log_le_log (by linarith) hZlow
    rw [hndef, Real.log_rpow hNpos] at this
    linarith
  have hG : ∏ l ∈ primesUpTo (Z : ℝ), gTwo l ≤ 256 * CG / L ^ 2 := by
    have hZr : (2 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hZ2
    refine le_trans (hMG (Z : ℝ) hZr) ?_
    have hL16 : 0 < L / 16 := by linarith
    have hsq : (L / 16) ^ 2 ≤ Real.log (Z : ℝ) ^ 2 := pow_le_pow_left₀ hL16.le hlogZ 2
    calc CG / Real.log (Z : ℝ) ^ 2 ≤ CG / (L / 16) ^ 2 :=
          div_le_div_of_nonneg_left hCG.le (by positivity) hsq
      _ = 256 * CG / L ^ 2 := by field_simp; ring
  have hG0 : 0 ≤ ∏ l ∈ primesUpTo (Z : ℝ), gTwo l :=
    Finset.prod_nonneg (fun l hl => gTwo_nonneg l (Finset.mem_filter.mp hl).2)
  have hcnt := hPS N a (shiftU N a y) (shiftM N a x y) Z ((N : ℝ) ^ ((1 : ℝ) / 4)) hA hEven
    hN0 hZ2 hZy
  have hlogys : Real.log ((N : ℝ) ^ ((1 : ℝ) / 4)) = L / 4 := by
    rw [Real.log_rpow hNpos]; ring
  rw [hlogys, hn4] at hcnt
  have hM := shiftM_le N a ha1 x y hxy hy
  have hcube' : (4 + CF) * L ^ 3 ≤ 2 * KcThm114.twinConst * n ^ 8 := by
    have e1 : L ^ (3 : ℝ) = L ^ 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have e2 : (N : ℝ) ^ ((1 : ℝ) / 2) = n ^ 8 := by rw [hpow]; norm_num
    have := hcube
    rw [e1, e2] at this
    exact this
  have hR := rsum_le_count N a ha1 x y Z
  have hfin := final_arith L n ((y - x) / (a : ℝ)) (KcThm114.Sa N a) KcThm114.twinConst CF CG
    (Z : ℝ) ((good N a (shiftU N a y) (shiftM N a x y) Z).card : ℝ) (shiftM N a x y : ℝ)
    (∏ l ∈ primesUpTo (Z : ℝ), gTwo l) hL1 hn2 htc hCF hCG (Sa_ge N a hA) hX hZup
    (Nat.cast_nonneg _) (by linarith) (Nat.cast_nonneg _) hG hG0 hcnt hcube'
  calc KcThm114.Rsum N a x y ≤ _ := hR
    _ ≤ _ := hfin
    _ = ((1 + CF) * 256 * CG / KcThm114.twinConst + 1) * KcThm114.Sa N a * (y - x) / (a : ℝ) := by
        ring

end KcSec10.SievePair
