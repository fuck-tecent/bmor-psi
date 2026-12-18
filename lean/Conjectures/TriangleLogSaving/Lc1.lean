import Mathlib
import Conjectures.TriangleLogSaving.Lc1.BuchstabNumeric
import Conjectures.TriangleLogSaving.Lc1.TagChebyshev
import Conjectures.TriangleLogSaving.Lc1.RoughDensity
import Conjectures.TriangleLogSaving.Lc1.RoughInduction

open Conjectures.TriangleLogSaving.Lc1Aux

private lemma variance_bound_for_large_M {ε : ℝ} (hε : 0 < ε) :
    ∃ M₁ : ℕ, 64 ≤ M₁ ∧ ∀ M : ℕ, M₁ ≤ M →
      let H : ℕ := 2 ^ M
      let N := 4 * H
      let B := 2 * ((⌊(Real.log (N : ℝ)) ^ ((1 : ℝ) / 10)⌋₊ - 1) / 2) + 1
      let m := M / B
      let Pcard : ℝ := ((primeBand ((N : ℝ) / 2) (N : ℝ)).card : ℝ)
      0 < Pcard ∧ 4 * (2 : ℝ) ^ M * (2 : ℝ) ^ (M - m) < ε ^ 3 * Pcard ^ 2 := by
  let X : ℕ → ℝ := fun M => ((4 * 2 ^ M : ℕ) : ℝ)
  have hX_top : Filter.Tendsto X Filter.atTop Filter.atTop := by
    have h2 : Filter.Tendsto (fun M : ℕ => (2 : ℝ) ^ M) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt one_lt_two
    have h4 := h2.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
    refine h4.congr fun M => by dsimp only [X]; push_cast; ring
  have hP_ev := (primeBand_half_tendsto.comp hX_top).eventually
    (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  rw [Filter.eventually_atTop] at hP_ev
  obtain ⟨M_pnt, hM_pnt⟩ := hP_ev
  let K : ℝ := 16 * 120 * 32768 / ε ^ 3 + 1
  let M₁ : ℕ := max 64 (max M_pnt (⌈K ^ 2⌉₊ + 1))
  refine ⟨M₁, le_max_left _ _, fun M hM => ?_⟩
  intro H N B m Pcard
  have hM64 : 64 ≤ M := (le_max_left _ _).trans hM
  have hM_pnt' : M_pnt ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans hM
  have hM_K : ⌈K ^ 2⌉₊ + 1 ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans hM
  have hMR : (64 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM64
  have hN_cast : (N : ℝ) = (2 : ℝ) ^ (M + 2) := by
    dsimp only [N, H]; push_cast; ring
  have hlog2_le : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h1
    exact h1
  have hlogN_eq : Real.log (N : ℝ) = ((M : ℝ) + 2) * Real.log 2 := by
    rw [hN_cast, Real.log_pow]; push_cast; ring
  have hlogN_pos : 0 < Real.log (N : ℝ) := by
    rw [hlogN_eq]; nlinarith
  have hlogN_le : Real.log (N : ℝ) ≤ 2 * (M : ℝ) := by
    rw [hlogN_eq]; nlinarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    rw [hN_cast]; positivity
  -- Lower bound on Pcard from PNT
  have hP_ratio : (1 / 2 : ℝ) < Pcard / ((N : ℝ) / (2 * Real.log (N : ℝ))) := hM_pnt M hM_pnt'
  have hP_ge : (2 : ℝ) ^ M / (2 * (M : ℝ)) ≤ Pcard := by
    have hden_pos : 0 < (N : ℝ) / (2 * Real.log (N : ℝ)) := by positivity
    have h1 : (1 / 2 : ℝ) * ((N : ℝ) / (2 * Real.log (N : ℝ))) < Pcard :=
      (lt_div_iff₀ hden_pos).mp hP_ratio
    have h2 : (1 / 2 : ℝ) * ((N : ℝ) / (2 * Real.log (N : ℝ))) = (2 : ℝ) ^ M / Real.log (N : ℝ) := by
      have hN4 : (N : ℝ) = 4 * (2 : ℝ) ^ M := by dsimp only [N, H]; push_cast; ring
      rw [hN4]
      field_simp [hlogN_pos.ne']
      ring
    have h3 : (2 : ℝ) ^ M / (2 * (M : ℝ)) ≤ (2 : ℝ) ^ M / Real.log (N : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hlogN_pos hlogN_le
    linarith
  have hP_pos : 0 < Pcard := lt_of_lt_of_le (by positivity) hP_ge
  refine ⟨hP_pos, ?_⟩
  -- Upper bound on B and lower bound on m
  have hsqrtM_ge8 : (8 : ℝ) ≤ (M : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by norm_num) hMR (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h2 : (64 : ℝ) ^ (1 / 2 : ℝ) = 8 := by
      rw [show (64 : ℝ) = 8 ^ 2 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  have hsqrtM_sq : ((M : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (M : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hlogN_rpow : (Real.log (N : ℝ)) ^ ((1 : ℝ) / 10) ≤ (M : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : Real.log (N : ℝ) ≤ (M : ℝ) ^ 5 := by
      have hM2 : (64 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
      have hM4 : (64 : ℝ) ≤ (M : ℝ) ^ 4 := by
        have : (M : ℝ) ^ 4 = ((M : ℝ) ^ 2) ^ 2 := by ring
        nlinarith
      have hM5 : (M : ℝ) ^ 5 = (M : ℝ) * (M : ℝ) ^ 4 := by ring
      nlinarith
    have h2 := Real.rpow_le_rpow hlogN_pos.le h1 (by norm_num : (0 : ℝ) ≤ 1 / 10)
    have h3 : ((M : ℝ) ^ 5) ^ ((1 : ℝ) / 10) = (M : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    linarith
  have hB_le_nat : B ≤ ⌊(Real.log (N : ℝ)) ^ ((1 : ℝ) / 10)⌋₊ + 1 := by
    dsimp only [B]; omega
  have hB_le : (B : ℝ) ≤ 2 * (M : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : (B : ℝ) ≤ (⌊(Real.log (N : ℝ)) ^ ((1 : ℝ) / 10)⌋₊ : ℝ) + 1 := by exact_mod_cast hB_le_nat
    have h2 : (⌊(Real.log (N : ℝ)) ^ ((1 : ℝ) / 10)⌋₊ : ℝ) ≤ (Real.log (N : ℝ)) ^ ((1 : ℝ) / 10) :=
      Nat.floor_le (by positivity)
    linarith
  have hB_pos : 0 < B := by dsimp only [B]; omega
  have hm_ge : (M : ℝ) ^ (1 / 2 : ℝ) / 4 ≤ (m : ℝ) := by
    have hdiv_lt : M < (m + 1) * B := by
      dsimp only [m]
      have h1 := Nat.div_add_mod M B
      have h2 := Nat.mod_lt M hB_pos
      nlinarith
    have hdiv_ltR : (M : ℝ) < ((m : ℝ) + 1) * (B : ℝ) := by exact_mod_cast hdiv_lt
    have h1 : (M : ℝ) / (2 * (M : ℝ) ^ (1 / 2 : ℝ)) < (m : ℝ) + 1 := by
      have hB_posR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos
      have h2 : (M : ℝ) / (B : ℝ) < (m : ℝ) + 1 := (div_lt_iff₀ hB_posR).mpr hdiv_ltR
      have h3 : (M : ℝ) / (2 * (M : ℝ) ^ (1 / 2 : ℝ)) ≤ (M : ℝ) / (B : ℝ) :=
        div_le_div_of_nonneg_left (by linarith) hB_posR hB_le
      linarith
    have h2 : (M : ℝ) / (2 * (M : ℝ) ^ (1 / 2 : ℝ)) = (M : ℝ) ^ (1 / 2 : ℝ) / 2 := by
      rw [div_eq_div_iff (by linarith) two_ne_zero]
      have hprod : (M : ℝ) ^ (1 / 2 : ℝ) * (2 * (M : ℝ) ^ (1 / 2 : ℝ)) =
          2 * ((M : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by ring
      linarith
    linarith
  -- Exponential lower bound: 2^m ≥ M^2 * √M / (120 * 32768)
  have h2m_lb : (M : ℝ) ^ 2 * (M : ℝ) ^ (1 / 2 : ℝ) / (120 * 32768) ≤ (2 : ℝ) ^ m := by
    have hx_ge : (M : ℝ) ^ (1 / 2 : ℝ) / 8 ≤ (m : ℝ) * Real.log 2 := by nlinarith
    have hpow_le : ((M : ℝ) ^ (1 / 2 : ℝ) / 8) ^ 5 ≤ ((m : ℝ) * Real.log 2) ^ 5 :=
      pow_le_pow_left₀ (by positivity) hx_ge 5
    have hexp_ge := Real.pow_div_factorial_le_exp ((m : ℝ) * Real.log 2) (by positivity) 5
    have hexp_eq : Real.exp ((m : ℝ) * Real.log 2) = (2 : ℝ) ^ m := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [hexp_eq] at hexp_ge
    have hfac : ((Nat.factorial 5 : ℕ) : ℝ) = 120 := by norm_num
    rw [hfac] at hexp_ge
    have h5 : ((M : ℝ) ^ (1 / 2 : ℝ) / 8) ^ 5 = (M : ℝ) ^ 2 * (M : ℝ) ^ (1 / 2 : ℝ) / 32768 := by
      have hpow5 : ((M : ℝ) ^ (1 / 2 : ℝ)) ^ 5 = (M : ℝ) ^ 2 * (M : ℝ) ^ (1 / 2 : ℝ) := by
        calc
          ((M : ℝ) ^ (1 / 2 : ℝ)) ^ 5
            = (((M : ℝ) ^ (1 / 2 : ℝ)) ^ 2) ^ 2 * (M : ℝ) ^ (1 / 2 : ℝ) := by ring
          _ = (M : ℝ) ^ 2 * (M : ℝ) ^ (1 / 2 : ℝ) := by rw [hsqrtM_sq]
      rw [div_pow, hpow5]
      norm_num
    have hdiv_le : ((M : ℝ) ^ (1 / 2 : ℝ) / 8) ^ 5 / 120 ≤ ((m : ℝ) * Real.log 2) ^ 5 / 120 :=
      div_le_div_of_nonneg_right hpow_le (by norm_num)
    rw [h5, div_div] at hdiv_le
    linarith
  have hsqrtM_gtK : K < (M : ℝ) ^ (1 / 2 : ℝ) := by
    have hK_pos : 0 < K := by dsimp only [K]; positivity
    have h1 : K ^ 2 < (M : ℝ) := by
      have hceil : K ^ 2 ≤ (⌈K ^ 2⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈K ^ 2⌉₊ : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hM_K
      linarith
    have h2 := Real.rpow_lt_rpow (by positivity) h1 (by norm_num : (0 : ℝ) < 1 / 2)
    have h3 : (K ^ 2) ^ (1 / 2 : ℝ) = K := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hK_pos.le]; norm_num
    linarith
  have h16_lt : 16 * (M : ℝ) ^ 2 < ε ^ 3 * (2 : ℝ) ^ m := by
    have hK1 : 16 * 120 * 32768 / ε ^ 3 < (M : ℝ) ^ (1 / 2 : ℝ) := by dsimp only [K] at hsqrtM_gtK; linarith
    have hK2 : 16 * 120 * 32768 < ε ^ 3 * (M : ℝ) ^ (1 / 2 : ℝ) := by
      have := (div_lt_iff₀ (by positivity : 0 < ε ^ 3)).mp hK1
      linarith
    have hK3 : 16 * (M : ℝ) ^ 2 < ε ^ 3 * ((M : ℝ) ^ 2 * (M : ℝ) ^ (1 / 2 : ℝ) / (120 * 32768)) := by
      have hmul := mul_lt_mul_of_pos_right hK2 (by positivity : (0 : ℝ) < (M : ℝ) ^ 2 / (120 * 32768))
      have hl : 16 * 120 * 32768 * ((M : ℝ) ^ 2 / (120 * 32768)) = 16 * (M : ℝ) ^ 2 := by ring
      have hr : ε ^ 3 * (M : ℝ) ^ (1 / 2 : ℝ) * ((M : ℝ) ^ 2 / (120 * 32768)) =
          ε ^ 3 * ((M : ℝ) ^ 2 * (M : ℝ) ^ (1 / 2 : ℝ) / (120 * 32768)) := by ring
      linarith
    have hK4 : ε ^ 3 * ((M : ℝ) ^ 2 * (M : ℝ) ^ (1 / 2 : ℝ) / (120 * 32768)) ≤ ε ^ 3 * (2 : ℝ) ^ m :=
      mul_le_mul_of_nonneg_left h2m_lb (by positivity)
    linarith
  -- Combine with Pcard^2 ≥ 2^(2M) / (4 M^2) and 2^(M - m) * 2^m = 2^M
  have hm_le_M : m ≤ M := Nat.div_le_self M B
  have hpow_split : (2 : ℝ) ^ (M - m) * (2 : ℝ) ^ m = (2 : ℝ) ^ M := by
    rw [← pow_add, Nat.sub_add_cancel hm_le_M]
  have hPsq : ((2 : ℝ) ^ M) ^ 2 / (4 * (M : ℝ) ^ 2) ≤ Pcard ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hP_ge 2
    rw [div_pow, show (2 * (M : ℝ)) ^ 2 = 4 * (M : ℝ) ^ 2 by ring] at h1
    exact h1
  have hstrict : (4 * (2 : ℝ) ^ M * (2 : ℝ) ^ (M - m)) * (4 * (M : ℝ) ^ 2 * (2 : ℝ) ^ m) <
      (ε ^ 3 * Pcard ^ 2) * (4 * (M : ℝ) ^ 2 * (2 : ℝ) ^ m) := by
    have hL : (4 * (2 : ℝ) ^ M * (2 : ℝ) ^ (M - m)) * (4 * (M : ℝ) ^ 2 * (2 : ℝ) ^ m) =
        (16 * (M : ℝ) ^ 2) * ((2 : ℝ) ^ M) ^ 2 := by
      calc
        (4 * (2 : ℝ) ^ M * (2 : ℝ) ^ (M - m)) * (4 * (M : ℝ) ^ 2 * (2 : ℝ) ^ m)
          = (16 * (M : ℝ) ^ 2) * (2 : ℝ) ^ M * ((2 : ℝ) ^ (M - m) * (2 : ℝ) ^ m) := by ring
        _ = (16 * (M : ℝ) ^ 2) * (2 : ℝ) ^ M * (2 : ℝ) ^ M := by rw [hpow_split]
        _ = (16 * (M : ℝ) ^ 2) * ((2 : ℝ) ^ M) ^ 2 := by ring
    have hR1 : (16 * (M : ℝ) ^ 2) * ((2 : ℝ) ^ M) ^ 2 < (ε ^ 3 * (2 : ℝ) ^ m) * ((2 : ℝ) ^ M) ^ 2 :=
      mul_lt_mul_of_pos_right h16_lt (by positivity)
    have hR2 : (ε ^ 3 * (2 : ℝ) ^ m) * ((2 : ℝ) ^ M) ^ 2 ≤
        (ε ^ 3 * Pcard ^ 2) * (4 * (M : ℝ) ^ 2 * (2 : ℝ) ^ m) := by
      have h1 := mul_le_mul_of_nonneg_left hPsq (by positivity : (0 : ℝ) ≤ ε ^ 3 * (4 * (M : ℝ) ^ 2 * (2 : ℝ) ^ m))
      have h2 : ε ^ 3 * (4 * (M : ℝ) ^ 2 * (2 : ℝ) ^ m) * (((2 : ℝ) ^ M) ^ 2 / (4 * (M : ℝ) ^ 2)) =
          (ε ^ 3 * (2 : ℝ) ^ m) * ((2 : ℝ) ^ M) ^ 2 := by
        field_simp [(by linarith : (M : ℝ) ≠ 0)]
      have h3 : ε ^ 3 * (4 * (M : ℝ) ^ 2 * (2 : ℝ) ^ m) * Pcard ^ 2 =
          (ε ^ 3 * Pcard ^ 2) * (4 * (M : ℝ) ^ 2 * (2 : ℝ) ^ m) := by ring
      linarith
    linarith
  exact lt_of_mul_lt_mul_right hstrict (by positivity)

theorem Conjectures.TriangleLogSaving.Lc1 : (open scoped Classical in
let f : ℕ → ℝ → ℝ := Nat.rec (fun _ : ℝ => (1:ℝ)) (fun _ g u =>
 if u ≤ 2 then 1 else 1 + ∫ t in (1:ℝ)..(u-1), g t/t)
let F := fun u : ℝ => f ⌈u⌉₊ u
let v := fun a : ℝ => 3*(F (1/a)-F 4+1)/73
v (23/1000) < 1 ∧ 1 < v (1/50) ∧
∀ a : ℝ, 0 < a → a < 1/4 → ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ M : ℕ, m₀ ≤ M →
let H : ℕ := 2^M
let N := 4*H
let G := Finset.range H
let n := fun x : ℕ => N/2+2*x+1
let P := G.filter fun x => (n x).Prime
let R := G.filter fun x => N < (n x).minFac^4
let C := (G.filter fun x => (N:ℝ)^a < ((n x).minFac:ℝ)) \ (R \ P)
let B := 2*((⌊(Real.log N)^((1:ℝ)/10)⌋₊ - 1)/2)+1
let m := M/B
let tag := fun (x : ℕ) (j : Fin m) =>
 decide (B < 2*((Finset.range B).filter fun i => x.testBit (j.val*B+i) = true).card)
let Ω := (Finset.univ : Finset ((Fin m → Bool) → Fin 73))
let S := fun τ : (Fin m → Bool) → Fin 73 => G.filter fun x =>
 (n x + 73 - (τ (tag x)).val) % 73 ∈ ({1,3,5} : Finset ℕ)
let bad := Ω.filter fun τ => ε ≤ |((S τ ∩ C).card:ℝ)/P.card - v a|
0 < P.card ∧ (bad.card:ℝ) < ε*Ω.card) := by
  intro f F v
  have hf_eq : ∀ k u, f k u = fIter k u := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro u
      change (if u ≤ 2 then 1 else 1 + ∫ t in (1 : ℝ)..(u - 1), f k t / t) =
        (if u ≤ 2 then 1 else 1 + ∫ t in (1 : ℝ)..(u - 1), fIter k t / t)
      by_cases hu : u ≤ 2
      · simp only [hu, ↓reduceIte]
      · simp only [hu, ↓reduceIte, ih]
  have hF_eq : ∀ u, F u = Fbuch u := fun u => hf_eq ⌈u⌉₊ u
  have hv_eq : ∀ a, v a = vFunc a := fun a => by
    dsimp only [v, vFunc]; rw [hF_eq (1 / a), hF_eq 4]
  refine ⟨by rw [hv_eq]; exact vFunc_numeric_bounds.1,
    by rw [hv_eq]; exact vFunc_numeric_bounds.2, ?_⟩
  intro a ha0 ha4 ε hε
  obtain ⟨M₁, hM₁_64, hVar⟩ := variance_bound_for_large_M hε
  have hDens_ev := (Metric.tendsto_atTop.mp (lc1_density_tendsto ha0 ha4)) (ε / 2) (by positivity)
  obtain ⟨M₂, hM₂⟩ := hDens_ev
  refine ⟨max M₁ M₂, le_trans (by omega : 1 ≤ 64) (hM₁_64.trans (le_max_left _ _)), fun M hM => ?_⟩
  intro H N G n P R C B m tag Ω S bad
  have hM1 : M₁ ≤ M := (le_max_left _ _).trans hM
  have hM2 : M₂ ≤ M := (le_max_right _ _).trans hM
  have hM_ge1 : 1 ≤ M := le_trans (by omega : 1 ≤ 64) (hM₁_64.trans hM1)
  obtain ⟨hP_posR, hsmall⟩ := hVar M hM1
  obtain ⟨hP_card_eq, _⟩ := lc1_set_cards ha0 ha4 hM_ge1
  have hP_eq : P.card = (primeBand ((N : ℝ) / 2) (N : ℝ)).card := by
    convert hP_card_eq using 2
  have hP_pos : 0 < P.card := by
    rw [hP_eq]
    exact_mod_cast hP_posR
  have hmean : |(3 / 73 : ℝ) * (C.card : ℝ) / (P.card : ℝ) - v a| ≤ ε / 2 := by
    have h1 := hM₂ M hM2
    rw [Real.dist_eq] at h1
    rw [hv_eq]
    have hC_card_eq : C.card =
        ((G.filter (fun x => (N : ℝ) ^ a < ((n x).minFac : ℝ))) \
          ((G.filter (fun x => N < (n x).minFac ^ 4)) \ (G.filter (fun x => (n x).Prime)))).card := by
      congr 1
    have hP_card_eq' : P.card = (G.filter (fun x => (n x).Prime)).card := by
      congr 1
    rw [hC_card_eq, hP_card_eq']
    exact h1.le
  have hOdd : Odd B := ⟨(⌊(Real.log (N : ℝ)) ^ ((1 : ℝ) / 10)⌋₊ - 1) / 2, rfl⟩
  have hmB : m * B ≤ M := Nat.div_mul_le_self M B
  have hCG : C ⊆ Finset.range (2 ^ M) := Finset.sdiff_subset.trans (Finset.filter_subset _ _)
  have hcheb := chebyshev_bad_card hOdd hmB n hCG (by exact_mod_cast hP_pos : (0 : ℝ) < (P.card : ℝ))
    hε hmean (by rwa [hP_eq])
  have htag_eq : tag = fun x j => blockMaj B x j.val := by
    funext x j
    dsimp only [tag, blockMaj]
  have hS_eq : ∀ τ, S τ = (Finset.range (2 ^ M)).filter fun x =>
      (n x + 73 - (τ (fun j => blockMaj B x j.val)).val) % 73 ∈ ({1, 3, 5} : Finset ℕ) := by
    intro τ
    ext x
    simp only [S, G, H, Finset.mem_filter, htag_eq]
  have hbad_eq : bad = Ω.filter fun τ =>
      ε ≤ |((((Finset.range (2 ^ M)).filter fun x =>
          (n x + 73 - (τ (fun j => blockMaj B x j.val)).val) % 73 ∈ ({1, 3, 5} : Finset ℕ)) ∩ C).card : ℝ) /
        (P.card : ℝ) - v a| := by
    ext τ
    simp only [bad, Finset.mem_filter, hS_eq]
  refine ⟨hP_pos, ?_⟩
  rw [hbad_eq]
  exact hcheb
