import Mathlib
import Conjectures.Goldbach.KcOmegaFundamentalSieve
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Elem.Sieve.Crt
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Elem.Sieve.MertensUp
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.TypeI.TypeIIb
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.TypeI.AsmD

/-! Block (c) (owner KTc): an upper-bound sieve for primes in an interval (from the
fundamental lemma `Conjectures.Goldbach.KcOmegaFundamentalSieve` and block (d)'s
`ico_sieve_level`, `mertens_upper`), and `ς*(c) ≪ L^(-1/2)` for `c = cPr N`. -/

namespace KcSec10.TypeI

open Finset Filter KcSec10.SieveMertens

/-- The shifts `t < M` with `t + u` prime. -/
noncomputable def primeShifts (u M : ℕ) : Finset ℕ :=
  (Finset.range M).filter (fun t => (t + u).Prime)

theorem prime_shifts_sieve : ∃ C : ℝ, 0 < C ∧ ∀ (u M Z : ℕ) (ys : ℝ), 2 ≤ Z → (Z : ℝ) < ys →
    ((primeShifts u M).card : ℝ) ≤ (Z + 1 : ℝ) + (1 + C) * (M : ℝ) *
      (∏ l ∈ primesUpTo (Z : ℝ), (1 - (1 : ℝ) / l)) + C * (ys * Real.log ys) := by
  classical
  obtain ⟨CF, hCF, hFS⟩ := Conjectures.Goldbach.KcOmegaFundamentalSieve
  refine ⟨CF, hCF, ?_⟩
  intro u M Z ys hZ hZy
  have hZ2 : (2 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hZ
  have hys1 : 1 ≤ ys := by linarith
  have hylog : 0 ≤ ys * Real.log ys := mul_nonneg (by linarith) (Real.log_nonneg hys1)
  have hflo : Nat.floor (Z : ℝ) = Z := Nat.floor_natCast Z
  set V : ℝ := ∏ l ∈ primesUpTo (Z : ℝ), (1 - (1 : ℝ) / l) with hV
  have hprimes : ∀ l ∈ primesUpTo (Z : ℝ), l.Prime := fun l hl => (Finset.mem_filter.mp hl).2
  have hV0 : 0 ≤ V := Finset.prod_nonneg fun l hl => by
    have := (hprimes l hl).two_le
    have : (1 : ℝ) / l ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast (hprimes l hl).one_lt.le
    linarith
  -- the classes `-u mod l`
  set Cls : ℕ → Finset ℕ := fun l => {(l - u % l) % l} with hCls
  set ρ : ℕ → ℕ := fun _ => 1 with hρ
  -- split the shifts: small primes and sifted ones
  set S := (Finset.Ico (0 : ℤ) (M : ℤ)).filter (fun m => ∀ l ∈ (Finset.range
    (Nat.floor (Z : ℝ) + 1)).filter Nat.Prime, Int.toNat (m % (l : ℤ)) ∉ Cls l) with hS
  have hsplit : (primeShifts u M).card ≤ (Finset.range (Z + 1)).card + S.card := by
    have hsub : primeShifts u M ⊆ (Finset.range (Z + 1)) ∪
        ((primeShifts u M).filter (fun t => Z < t + u)) := by
      intro t ht
      by_cases h : Z < t + u
      · exact mem_union_right _ (mem_filter.mpr ⟨ht, h⟩)
      · exact mem_union_left _ (mem_range.mpr (by omega))
    have hinj : ((primeShifts u M).filter (fun t => Z < t + u)).card ≤ S.card := by
      apply Finset.card_le_card_of_injOn (fun t : ℕ => (t : ℤ))
      · intro t ht
        try simp only [Finset.mem_coe] at ht ⊢
        obtain ⟨ht1, hZt⟩ := mem_filter.mp ht
        obtain ⟨htM, hp⟩ := mem_filter.mp ht1
        rw [mem_range] at htM
        simp only [hS, Finset.mem_filter, Finset.mem_Ico]
        refine ⟨⟨by positivity, by exact_mod_cast htM⟩, ?_⟩
        intro l hl
        obtain ⟨hl1, hlp⟩ := hl
        have hlZ : l ≤ Z := by
          have := Finset.mem_range.mp hl1
          rw [hflo] at this; omega
        have hmod : Int.toNat ((t : ℤ) % (l : ℤ)) = t % l := by norm_cast
        rw [hmod]
        simp only [hCls, Finset.mem_singleton]
        intro heq
        -- then `l ∣ t + u`
        have hl0 : 0 < l := hlp.pos
        have hdvd : l ∣ t + u := by
          have h1 : (t % l + u % l) % l = 0 := by
            rw [heq]
            rcases Nat.eq_zero_or_pos (u % l) with h0 | h0
            · rw [h0, Nat.sub_zero, Nat.mod_self, Nat.zero_add, Nat.zero_mod]
            · have hlt : u % l < l := Nat.mod_lt _ hl0
              rw [Nat.mod_eq_of_lt (by omega : l - u % l < l)]
              rw [show l - u % l + u % l = l by omega, Nat.mod_self]
          rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, h1]
        have := (Nat.prime_dvd_prime_iff_eq hlp hp).mp hdvd
        omega
      · intro t₁ _ t₂ _ h
        simpa using h
    calc (primeShifts u M).card ≤ ((Finset.range (Z + 1)) ∪
          ((primeShifts u M).filter (fun t => Z < t + u))).card := card_le_card hsub
      _ ≤ (Finset.range (Z + 1)).card + ((primeShifts u M).filter (fun t => Z < t + u)).card :=
          card_union_le _ _
      _ ≤ _ := Nat.add_le_add_left hinj _
  -- the sieve bound for `S`
  have hSle : (S.card : ℝ) ≤ (M : ℝ) * V + CF * ((M : ℝ) * V + ys * Real.log ys) := by
    rcases Nat.eq_zero_or_pos M with hM | hM
    · have : S = ∅ := by
        subst hM; simp [hS]
      rw [this, Finset.card_empty, Nat.cast_zero]; positivity
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hres := hFS (Z : ℝ) ys ρ Cls (Finset.Ico (0 : ℤ) (M : ℤ)) (M : ℝ)
      hZ2 hZy hMpos
      (fun l hl _ => ⟨by simp [hCls, hρ], by
          simp only [hρ]; have := hl.two_le; omega,
        fun c hc => by
          simp only [hCls, Finset.mem_singleton] at hc; rw [hc]; exact Nat.mod_lt _ hl.pos⟩)
      (fun d hd _ _ => KcSec10.SieveCrt.ico_sieve_level M d hd Cls ρ
        (fun p hp => ⟨by simp [hCls, hρ], fun c hc => by
          simp only [hCls, Finset.mem_singleton] at hc; rw [hc]
          exact Nat.mod_lt _ (Nat.prime_of_mem_primeFactors hp).pos⟩))
    simp only at hres
    have hVeq : (∏ l ∈ (Finset.range (Nat.floor (Z : ℝ) + 1)).filter Nat.Prime,
        (1 - (ρ l : ℝ) / (l : ℝ))) = V := by
      simp only [hρ, hV, primesUpTo, Nat.cast_one]
    rw [hVeq] at hres
    have hs0 : 0 ≤ Real.log ys / Real.log (Z : ℝ) :=
      div_nonneg (Real.log_nonneg hys1) (Real.log_nonneg (by linarith))
    have hexp : Real.exp (-(Real.log ys / Real.log (Z : ℝ))) ≤ 1 := by
      rw [Real.exp_le_one_iff]; linarith
    have h1 := (abs_le.mp hres).2
    have hMV0 : 0 ≤ (M : ℝ) * V := mul_nonneg hMpos.le hV0
    have h2 : (M : ℝ) * V * Real.exp (-(Real.log ys / Real.log (Z : ℝ))) ≤ (M : ℝ) * V :=
      mul_le_of_le_one_right hMV0 hexp
    have h3 := mul_le_mul_of_nonneg_left (add_le_add h2 (le_refl (ys * Real.log ys))) hCF.le
    linarith
  have hcast : ((primeShifts u M).card : ℝ) ≤ (Z + 1 : ℝ) + S.card := by
    have := hsplit
    rw [card_range] at this
    exact_mod_cast this
  nlinarith

theorem prime_shifts_le : ∃ C : ℝ, 0 < C ∧ ∃ M₀ : ℕ, ∀ u M : ℕ, M₀ ≤ M →
    ((primeShifts u M).card : ℝ) ≤ C * (M : ℝ) / Real.log (M : ℝ) := by
  obtain ⟨C, hC, hsv⟩ := prime_shifts_sieve
  obtain ⟨C', hC', hmert⟩ := mertens_upper
  have e1 := tendsto_natCast_atTop_atTop.eventually (ev_real 2 1 (3 / 4) (by norm_num))
  have e2 := tendsto_natCast_atTop_atTop.eventually (ev_real (1 / 2) 2 (1 / 2) (by norm_num))
  have e3 := tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (256 : ℝ))
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (e1.and (e2.and e3))
  refine ⟨1 + (1 + C) * (8 * C') + C, by positivity, M₀, fun u M hM => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hM₀ M hM
  set x : ℝ := (M : ℝ)
  have hx0 : 0 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hl8 : 8 * Real.log 2 ≤ Real.log x := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by positivity) (by norm_num; linarith)
  set q4 := x ^ ((1 : ℝ) / 4) with hq4
  have hq4pow : q4 ^ 4 = x := by
    rw [hq4, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have hq4ge : 4 ≤ q4 := by
    by_contra h; push Not at h
    have : q4 ^ 4 < 4 ^ 4 := pow_lt_pow_left₀ h (by positivity) (by norm_num)
    rw [hq4pow] at this; norm_num at this; linarith
  set Z := ⌊q4⌋₊ with hZ
  have hZle : (Z : ℝ) ≤ q4 := Nat.floor_le (by positivity)
  have hZgt : q4 - 1 < (Z : ℝ) := by have := Nat.lt_floor_add_one q4; linarith
  have hZ2 : 2 ≤ Z := by
    have : (2 : ℝ) < (Z : ℝ) := by linarith
    exact_mod_cast this.le
  set ys := x ^ ((1 : ℝ) / 2) with hys
  have hys_sq : ys = q4 ^ 2 := by
    rw [hys, hq4, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have hZys : (Z : ℝ) < ys := by rw [hys_sq]; nlinarith
  have hsv' := hsv u M Z ys hZ2 hZys
  have hlogZ : Real.log x / 8 ≤ Real.log (Z : ℝ) := by
    have hZq : q4 / 2 ≤ (Z : ℝ) := by linarith
    have : Real.log (q4 / 2) ≤ Real.log (Z : ℝ) := Real.log_le_log (by positivity) hZq
    have hq : Real.log (q4 / 2) = Real.log x / 4 - Real.log 2 := by
      rw [Real.log_div (by positivity) (by norm_num), hq4, Real.log_rpow hx0]; ring
    linarith
  have hV := hmert (Z : ℝ) (by exact_mod_cast hZ2)
  have hlZ0 : 0 < Real.log (Z : ℝ) := by linarith
  have hV' : ∏ l ∈ primesUpTo (Z : ℝ), (1 - (1 : ℝ) / l) ≤ 8 * C' / Real.log x := by
    refine hV.trans ?_
    rw [div_le_div_iff₀ hlZ0 hlx]; nlinarith
  -- the small terms
  have hZsmall : (Z + 1 : ℝ) ≤ x / Real.log x := by
    rw [le_div_iff₀ hlx]
    have : 2 * Real.log x ^ (1 : ℝ) ≤ x ^ ((3 : ℝ) / 4) := h1
    rw [Real.rpow_one] at this
    have hx34 : q4 * x ^ ((3 : ℝ) / 4) = x := by
      rw [hq4, ← Real.rpow_add hx0]; norm_num
    have hZq : (Z + 1 : ℝ) ≤ 2 * q4 := by linarith
    calc (Z + 1 : ℝ) * Real.log x ≤ 2 * q4 * Real.log x := by gcongr
      _ = q4 * (2 * Real.log x) := by ring
      _ ≤ q4 * x ^ ((3 : ℝ) / 4) := by gcongr
      _ = x := hx34
  have hyssmall : ys * Real.log ys ≤ x / Real.log x := by
    rw [le_div_iff₀ hlx]
    have h2' : 1 / 2 * Real.log x ^ (2 : ℝ) ≤ x ^ ((1 : ℝ) / 2) := h2
    have h2'' : 1 / 2 * Real.log x ^ 2 ≤ ys := by rw [Real.rpow_two] at h2'; exact h2'
    have hlys : Real.log ys = Real.log x / 2 := by rw [hys, Real.log_rpow hx0]; ring
    have hyy : ys * ys = x := by rw [hys, ← Real.rpow_add hx0]; norm_num
    rw [hlys]
    have hys0 : 0 ≤ ys := Real.rpow_nonneg hx0.le _
    calc ys * (Real.log x / 2) * Real.log x = ys * (1 / 2 * Real.log x ^ 2) := by ring
      _ ≤ ys * ys := by gcongr
      _ = x := hyy
  have hP0 : 0 ≤ ∏ l ∈ primesUpTo (Z : ℝ), (1 - (1 : ℝ) / l) := Finset.prod_nonneg fun l hl => by
    have hp := (Finset.mem_filter.mp hl).2
    have : (1 : ℝ) / l ≤ 1 := by rw [div_le_one (by exact_mod_cast hp.pos)]; exact_mod_cast hp.one_lt.le
    linarith
  calc ((primeShifts u M).card : ℝ) ≤ (Z + 1 : ℝ) + (1 + C) * x *
        (∏ l ∈ primesUpTo (Z : ℝ), (1 - (1 : ℝ) / l)) + C * (ys * Real.log ys) := hsv'
    _ ≤ x / Real.log x + (1 + C) * x * (8 * C' / Real.log x) + C * (x / Real.log x) := by
        gcongr
    _ = (1 + (1 + C) * (8 * C') + C) * x / Real.log x := by field_simp

/-- `ς*(c) ≪ L^(-1/2)` for `c = cPr N`. -/
theorem sigmaStar_cPr : ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    SigmaStarBd N (cPr N) (Real.sqrt (C / Real.log (N : ℝ))) := by
  obtain ⟨C, hC, M₀, hM⟩ := prime_shifts_le
  have e1 := tendsto_natCast_atTop_atTop.eventually
    ((Real.tendsto_sqrt_atTop).eventually (eventually_ge_atTop ((M₀ : ℝ) + 4)))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp e1
  refine ⟨4 * C, by positivity, N₀, fun N hN => ⟨Real.sqrt_nonneg _, fun x y hxy => ?_⟩⟩
  have hsN := hN₀ N hN
  have hN1 : (1 : ℝ) < N := by
    by_contra h; push Not at h
    have : Real.sqrt N ≤ 1 := Real.sqrt_le_one.mpr h
    have : (0 : ℝ) ≤ M₀ := Nat.cast_nonneg _
    linarith
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  set h := y - x
  have hh1 : (M₀ : ℝ) + 4 ≤ h := le_trans hsN hxy
  set u := ⌈x⌉₊
  set M := ⌊h⌋₊ + 1
  have hMge : M₀ ≤ M := by
    have : (M₀ : ℝ) ≤ ⌊h⌋₊ := by
      have := Nat.lt_floor_add_one h; push_cast at this ⊢; linarith
    exact_mod_cast (show (M₀ : ℝ) ≤ (M : ℝ) by push_cast [M]; linarith)
  -- the sum is at most the number of primes in `[x, y]`
  have hsum : ∑ q ∈ (Finset.Icc 1 N).filter (fun q : ℕ => x ≤ (q : ℝ) ∧ (q : ℝ) ≤ y),
      ‖cPr N q‖ ^ 2 ≤ ((primeShifts u M).card : ℝ) := by
    calc ∑ q ∈ (Finset.Icc 1 N).filter (fun q : ℕ => x ≤ (q : ℝ) ∧ (q : ℝ) ≤ y), ‖cPr N q‖ ^ 2
        ≤ ∑ q ∈ (Finset.Icc 1 N).filter (fun q : ℕ => x ≤ (q : ℝ) ∧ (q : ℝ) ≤ y),
            (if q.Prime then (1 : ℝ) else 0) := by
          refine sum_le_sum fun q hq => ?_
          unfold cPr
          by_cases hp : q.Prime
          · have hqN := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
            rw [if_pos ⟨hp, hqN⟩, if_pos hp, Complex.norm_real, Real.norm_eq_abs, sq_abs]
            have h0 : 0 ≤ Real.log (q : ℝ) / Real.log (N : ℝ) :=
              div_nonneg (Real.log_natCast_nonneg q) hL.le
            have h1 : Real.log (q : ℝ) / Real.log (N : ℝ) ≤ 1 := by
              rw [div_le_one hL]
              exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hqN)
            nlinarith
          · have : ¬ (q.Prime ∧ q ≤ N) := fun h' => hp h'.1
            rw [if_neg this, if_neg hp]; simp
      _ = (((Finset.Icc 1 N).filter (fun q : ℕ => x ≤ (q : ℝ) ∧ (q : ℝ) ≤ y)).filter
            Nat.Prime).card := by
          rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ((primeShifts u M).card : ℝ) := by
          norm_cast
          apply Finset.card_le_card_of_injOn (fun q : ℕ => q - u)
          · intro q hq
            try simp only [Finset.mem_coe] at hq ⊢
            obtain ⟨hq1, hp⟩ := Finset.mem_filter.mp hq
            obtain ⟨_, hxq, hqy⟩ := Finset.mem_filter.mp hq1
            have hu : u ≤ q := Nat.ceil_le.mpr hxq
            unfold primeShifts
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, by rwa [Nat.sub_add_cancel hu]⟩
            have hux : x ≤ (u : ℝ) ∨ x < 0 := by
              rcases le_or_gt 0 x with h0 | h0
              · exact Or.inl (Nat.le_ceil x)
              · exact Or.inr h0
            have hqu : ((q - u : ℕ) : ℝ) ≤ h := by
              rw [Nat.cast_sub hu]
              rcases hux with h' | h'
              · linarith
              · have : u = 0 := Nat.ceil_eq_zero.mpr h'.le
                rw [this]; simp; linarith
            have := Nat.le_floor hqu
            omega
          · intro q₁ h₁ q₂ h₂ heq
            simp only [Finset.mem_coe] at h₁ h₂
            have hu1 : u ≤ q₁ := Nat.ceil_le.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2.1
            have hu2 : u ≤ q₂ := Nat.ceil_le.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).2.1
            simp only at heq
            omega
  refine hsum.trans ((hM u M hMge).trans ?_)
  have hh0 : 0 < h := by have := Nat.cast_nonneg (α := ℝ) M₀; linarith
  have hMle : (M : ℝ) ≤ 2 * h := by
    have := Nat.floor_le hh0.le; push_cast [M]; linarith
  have hMge' : h ≤ (M : ℝ) := by
    have := Nat.lt_floor_add_one h; push_cast [M]; linarith
  have hlogM : Real.log (N : ℝ) / 2 ≤ Real.log (M : ℝ) := by
    have : Real.sqrt N ≤ (M : ℝ) := by linarith
    have h2 := Real.log_le_log (Real.sqrt_pos.mpr (by linarith)) this
    rw [Real.log_sqrt (by linarith)] at h2; exact h2
  have hlM0 : 0 < Real.log (M : ℝ) := by linarith
  rw [Real.sq_sqrt (by positivity), div_le_iff₀ hlM0]
  have hkey : 2 * C * h ≤ 4 * C / Real.log (N : ℝ) * h * Real.log (M : ℝ) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hL]
    nlinarith [mul_le_mul_of_nonneg_left hlogM (by positivity : (0 : ℝ) ≤ 4 * C * h)]
  nlinarith

end KcSec10.TypeI
