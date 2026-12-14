import Mathlib
import Main
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.AnfCesaroAverageGoldbachRhScaleOpen

open private cesaro_lambda from Conjectures.Goldbach.AnfCesaroAverageGoldbachRhScaleOpen

private theorem order_trivial : ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 1 ≤ x →
    ‖∑' k : ℕ, SchoenfeldRH.Explicit.pairE x 1 (SchoenfeldRH.Explicit.trivZero k)‖ ≤ C := by
  let b := fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2
  have hb : Summable b := SchoenfeldRH.P4.summable_base
  have hsum : 0 ≤ ∑' k, b k := tsum_nonneg fun k => by unfold b; positivity
  refine ⟨(∑' k, b k) + 1, by linarith, ?_⟩
  intro x hx
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith
  let f := fun k : ℕ => SchoenfeldRH.Explicit.pairE x 1 (SchoenfeldRH.Explicit.trivZero k)
  have bound (k : ℕ) : ‖f k‖ ≤ b k := by
    unfold f b
    rw [SchoenfeldRH.Explicit.trivZero_eq_ofReal, SchoenfeldRH.Explicit.pairE_ofReal hx0,
      Complex.norm_real, Real.norm_eq_abs, one_mul, abs_div]
    let r := -(2 * ((k : ℝ) + 1))
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
    have hr : r ≤ 0 := by unfold r; linarith
    have num : |(x : ℝ) ^ r - (x : ℝ) ^ (-(1 : ℝ))| ≤ 1 := by
      have h₁ := Real.rpow_le_one_of_one_le_of_nonpos hx1 hr
      have h₂ := Real.rpow_le_one_of_one_le_of_nonpos hx1 (show -(1 : ℝ) ≤ 0 by norm_num)
      have h₃ := Real.rpow_nonneg hx0.le r
      have h₄ := Real.rpow_nonneg hx0.le (-(1 : ℝ))
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have den : ((k : ℝ) + 1) ^ 2 ≤ |r * (r + 1)| := by
      apply le_trans _ (le_abs_self _)
      unfold r
      nlinarith
    exact (div_le_div_of_nonneg_right num (abs_nonneg (r * (r + 1)))).trans
      (one_div_le_one_div_of_le (by positivity) den)
  have hs : Summable (fun k => ‖f k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) bound hb
  exact (norm_tsum_le_tsum_norm hs).trans
    ((hs.tsum_le_tsum bound hb).trans (le_add_of_nonneg_right zero_le_one))

open private schoenfeldRH_of_halfPlane from Conjectures.Goldbach.RhSchoenfeldPsi

section
open Complex ArithmeticFunction SchoenfeldRH SchoenfeldRH.Explicit

-- Specialize the explicit formula at the linear weight. The nontrivial-zero
-- estimate follows SchoenfeldRH.Explicit.sub_psi_le_of_RH in RhSchoenfeldPsi.
private theorem order_smooth : ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 1 ≤ x →
    |(∑ n ∈ Finset.Ioc 0 x, ArithmeticFunction.vonMangoldt n * (1 - (n:ℝ) / x)) -
      (x:ℝ)/2| ≤ C * Real.sqrt x := by
  have hRH : RiemannHypothesis := schoenfeldRH_of_halfPlane (fun s hs hs1 => by
    simpa only [DirichletCharacter.LFunction_modOne_eq] using
      (LFunction_ne_zero_of_half_lt_re 1 (1 : DirichletCharacter ℂ 1) s hs (Or.inr hs1)))
  obtain ⟨B, hB, hT⟩ := order_trivial
  let lam : ℝ := 1
  have hl0 : 0 ≤ lam := by norm_num [lam]
  have hw := zeroSumW_nonneg (lam + 1/2)
  refine ⟨B + 2 * zeroSumW (lam + 1/2) + 3, by positivity, ?_⟩
  intro x hx
  have hX : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hX0 : (0 : ℝ) < x := by linarith
  have hne' : ∀ k : ℕ, trivZero k + (lam : ℂ) ≠ 0 := by
    intro k hk
    have ht := congrArg re hk
    rw [add_re, trivZero_re, ofReal_re, zero_re] at ht
    unfold lam at ht
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  obtain ⟨_, _, hE⟩ := explicit_formula_mu x hx lam (Or.inl (by norm_num [lam])) hne'
  set S : ℝ := ∑ n ∈ Finset.Ioo 0 x, (Λ n : ℝ) * (1 - ((n : ℝ) / x) ^ lam) with hS
  set Z : ℂ := ∑' ρ : {ρ : ℂ // riemannXi ρ = 0}, (analyticOrderNatAt riemannXi ρ : ℂ) * pairE x lam ρ
    with hZdef
  set T : ℂ := ∑' k : ℕ, pairE x lam (trivZero k) with hTdef

  have h1 : pairE x lam 1 = ((lam * ((x : ℝ) - (x : ℝ) ^ (-lam)) / (1 + lam) : ℝ) : ℂ) := by
    have := pairE_ofReal hX0 lam 1
    rw [ofReal_one] at this
    simp only [this, Real.rpow_one, one_mul]
  have hre : S = lam * ((x : ℝ) - (x : ℝ) ^ (-lam)) / (1 + lam)
      - Real.log (2 * Real.pi) * (1 - (x : ℝ) ^ (-lam)) - Z.re - T.re := by
    rw [h1, ← ofReal_mul, ← ofReal_sub] at hE
    have := congrArg re hE
    simpa only [sub_re, ofReal_re] using this
  have hZ : ‖Z‖ ≤ lam * (Real.sqrt x + 1) * zeroSumW (lam + 1 / 2) := by
    refine norm_tsum_zero_le hRH (by norm_num [lam]) _ _ fun ρ => ?_
    have hρ := riemannXi_zero_re_of_RH hRH ρ.2
    have hnum : ‖((x : ℝ) : ℂ) ^ (ρ : ℂ) - ((x : ℝ) : ℂ) ^ (-(lam : ℂ))‖ ≤ Real.sqrt x + 1 := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_cpow_eq_rpow_re_of_pos hX0, hρ, Real.sqrt_eq_rpow]
      · rw [norm_cpow_eq_rpow_re_of_pos hX0, neg_re, ofReal_re]
        exact Real.rpow_le_one_of_one_le_of_nonpos hX (by linarith)
    have hden : ‖(ρ : ℂ) + lam‖ = ‖(((lam + 1 / 2 : ℝ) : ℂ) + 1 / 2) - (ρ : ℂ)‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
        normSq_apply, normSq_apply]
      simp [hρ]
      ring
    unfold pairE
    rw [norm_mul, Complex.norm_natCast, norm_div, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hl0, hden]
    calc _ ≤ (analyticOrderNatAt riemannXi ρ : ℝ) * (lam * (Real.sqrt x + 1) /
          (‖(ρ : ℂ)‖ * ‖(((lam + 1 / 2 : ℝ) : ℂ) + 1 / 2) - (ρ : ℂ)‖)) := by gcongr
      _ = _ := by ring
  have hS' : (∑ n ∈ Finset.Ioc 0 x, ArithmeticFunction.vonMangoldt n * (1 - (n:ℝ)/x)) = S := by
    rw [hS, sum_Ioo_eq_sum_Ioc x hx]
    simp only [lam, Real.rpow_one]
  rw [hS', hre]
  have hzero : |Z.re| ≤ (Real.sqrt x + 1) * zeroSumW (lam + 1/2) := by
    exact (abs_re_le_norm Z).trans (by simpa only [show lam = 1 from rfl, one_mul] using hZ)
  have htriv : |T.re| ≤ B := (abs_re_le_norm T).trans (hT x hx)
  have hpow : (x : ℝ)^(-lam) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hX (neg_nonpos.mpr hl0)
  have hpow0 : 0 ≤ (x : ℝ)^(-lam) := by positivity
  have hlog : 0 ≤ Real.log (2 * Real.pi) * (1 - (x : ℝ)^(-lam)) :=
    mul_nonneg log_two_pi_nonneg (by linarith)
  have hlog' : Real.log (2 * Real.pi) * (1 - (x : ℝ)^(-lam)) ≤ 2 :=
    (mul_le_of_le_one_right log_two_pi_nonneg (by linarith)).trans log_two_pi_le_two
  have hs : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr hX
  have hbw := mul_le_mul_of_nonneg_right hs hw
  have hbb := mul_le_mul_of_nonneg_right hs hB.le
  obtain ⟨hz₁,hz₂⟩ := abs_le.mp hzero
  obtain ⟨ht₁,ht₂⟩ := abs_le.mp htriv
  simp only [show lam = 1 from rfl, one_mul, one_add_one_eq_two] at *
  apply abs_le.mpr
  constructor <;> linarith only [hz₁,hz₂,ht₁,ht₂,hpow,hpow0,hlog,hlog',hs,hbw,hbb]

end

open Finset

private theorem order_first (C : ℝ) (hC : 0 < C)
    (h : ∀ x : ℕ, 1 ≤ x →
      |(∑ n ∈ Finset.Ioc 0 x, ArithmeticFunction.vonMangoldt n * (1 - (n:ℝ) / x)) -
        (x:ℝ)/2| ≤ C * Real.sqrt x) :
    ∃ A : ℝ, 0 < A ∧ ∀ X : ℕ, 1 ≤ X →
      |∑ b ∈ Finset.Icc 1 X, (ArithmeticFunction.vonMangoldt b - 1) * ((X:ℝ)-b)| ≤
        A * (X:ℝ)^((3:ℝ)/2) := by
  have triangular (n : ℕ) :
      (∑ b ∈ Icc 1 n, ((n:ℝ)-b)) = (n:ℝ) * (n-1) / 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_Icc_succ_top (Nat.succ_pos n), sub_self, add_zero, Nat.cast_succ]
      have shift (b : ℕ) : (n:ℝ) + 1 - b = (n:ℝ) - b + 1 := by ring
      simp only [shift, sum_add_distrib, ih, sum_const, nsmul_eq_mul, Nat.card_Icc,
        Nat.add_sub_cancel, mul_one]
      ring
  refine ⟨C + 1/2, by positivity, ?_⟩
  intro X hX
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hx0 : (0:ℝ) < X := lt_of_lt_of_le zero_lt_one hx
  have hI : Ioc 0 X = Icc 1 X := by
    ext b
    simp only [mem_Ioc, mem_Icc]
    omega
  let S := ∑ b ∈ Icc 1 X, ArithmeticFunction.vonMangoldt b * (1 - (b:ℝ) / X)
  have hS : |S - (X:ℝ)/2| ≤ C * Real.sqrt X := by
    simpa only [hI, S] using h X hX
  have scaled : (∑ b ∈ Icc 1 X, ArithmeticFunction.vonMangoldt b * ((X:ℝ)-b)) =
      (X:ℝ) * S := by
    unfold S
    rw [mul_sum]
    apply sum_congr rfl
    intro b _
    field_simp
  simp only [sub_mul, one_mul]
  rw [sum_sub_distrib, scaled, triangular]
  calc
    _ = |(X:ℝ) * (S - X/2) + X/2| := by congr 1; ring
    _ ≤ |(X:ℝ) * (S - X/2)| + |(X:ℝ)/2| := abs_add_le _ _
    _ = (X:ℝ) * |S - X/2| + X/2 := by
      rw [abs_mul, abs_of_pos hx0, abs_of_pos (by positivity : (0:ℝ) < X/2)]
    _ ≤ (X:ℝ) * (C * Real.sqrt X) + X/2 * Real.sqrt X := by
      exact add_le_add (mul_le_mul_of_nonneg_left hS hx0.le)
        (le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr hx))
    _ = _ := by
      rw [show (3:ℝ)/2 = (1:ℝ)/2 + 1 by norm_num, Real.rpow_add_one hx0.ne',
        ← Real.sqrt_eq_rpow]
      ring

private theorem order_conv (X : ℕ) (f g : ℕ → ℝ) (hf : f 0 = 0) (hg : g 0 = 0) :
    (∑ n ∈ Finset.Icc 1 X, (∑ a ∈ Finset.Icc 1 n, f a * g (n-a)) * ((X:ℝ)-n)^2) =
    ∑ a ∈ Finset.Icc 1 X, f a *
      (∑ b ∈ Finset.Icc 1 (X-a), g b * (((X-a:ℕ):ℝ)-b)^2) := by
  have vanish (a n : ℕ) (h : n ≤ a) : f a * g (n-a) * ((X:ℝ)-n)^2 = 0 := by
    rw [Nat.sub_eq_zero_of_le h, hg, mul_zero, zero_mul]
  calc
    _ = ∑ n ∈ Icc 1 X, ∑ a ∈ Icc 0 X, f a * g (n-a) * ((X:ℝ)-n)^2 := by
      apply sum_congr rfl
      intro n hn
      rw [sum_mul]
      apply sum_subset (Icc_subset_Icc (Nat.zero_le 1) (mem_Icc.mp hn).2)
      intro a _ ha
      by_cases az : a = 0
      · simp [az, hf]
      · simp only [mem_Icc] at ha
        exact vanish a n (by omega)
    _ = ∑ a ∈ Icc 0 X, ∑ n ∈ Icc 1 X, f a * g (n-a) * ((X:ℝ)-n)^2 := sum_comm
    _ = ∑ a ∈ Icc 1 X, ∑ n ∈ Icc 1 X, f a * g (n-a) * ((X:ℝ)-n)^2 := by
      symm
      apply sum_subset (Icc_subset_Icc_left (Nat.zero_le 1))
      intro a ha h
      simp only [mem_Icc] at ha h
      simp [show a = 0 by omega, hf]
    _ = _ := by
      apply sum_congr rfl
      intro a ha
      have haX := (mem_Icc.mp ha).2
      rw [mul_sum]
      calc
        _ = ∑ n ∈ Icc (a+1) X, f a * g (n-a) * ((X:ℝ)-n)^2 := by
          symm
          apply sum_subset (Icc_subset_Icc_left (Nat.succ_pos a))
          intro n hn h
          simp only [mem_Icc] at hn h
          exact vanish a n (by omega)
        _ = _ := by
          refine sum_bij (fun n _ => n-a) ?_ ?_ ?_ ?_
          · intro n hn
            simp only [mem_Icc] at hn ⊢
            omega
          · intro n hn m hm he
            simp only [mem_Icc] at hn hm
            omega
          · intro b hb
            simp only [mem_Icc] at hb
            exact ⟨a+b, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro n hn
            have han : a ≤ n := le_trans (Nat.le_succ a) (mem_Icc.mp hn).1
            rw [Nat.cast_sub haX, Nat.cast_sub han, sub_sub_sub_cancel_right, mul_assoc]

private theorem order_swap (X : ℕ) (f g : ℕ → ℝ) :
    (∑ a ∈ Finset.Icc 1 X, f a *
      (∑ b ∈ Finset.Icc 1 (X-a), g b * (((X-a:ℕ):ℝ)-b)^2)) =
    ∑ a ∈ Finset.Icc 1 X, g a *
      (∑ b ∈ Finset.Icc 1 (X-a), f b * (((X-a:ℕ):ℝ)-b)^2) := by
  have expand (u v : ℕ → ℝ) :
      (∑ a ∈ Icc 1 X, u a * (∑ b ∈ Icc 1 (X-a), v b * (((X-a:ℕ):ℝ)-b)^2)) =
      ∑ a ∈ Icc 1 X, ∑ b ∈ Icc 1 X,
        if a+b ≤ X then u a * v b * ((X:ℝ)-↑(a+b))^2 else 0 := by
    apply sum_congr rfl
    intro a ha
    have haX := (mem_Icc.mp ha).2
    have h : (Icc 1 X).filter (fun b => a+b ≤ X) = Icc 1 (X-a) := by
      ext b
      simp only [mem_filter, mem_Icc]
      omega
    rw [← sum_filter, h, mul_sum]
    apply sum_congr rfl
    intro b _
    rw [Nat.cast_sub haX, Nat.cast_add, sub_sub, mul_assoc]
  rw [expand f g, expand g f, sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  rw [Nat.add_comm b a, mul_comm (f b) (g a)]

private theorem order_lift (f : ℕ → ℝ) (A : ℝ) (hA : 0 < A)
    (h : ∀ X : ℕ, 1 ≤ X →
      |∑ b ∈ Finset.Icc 1 X, f b * ((X:ℝ)-b)| ≤ A * (X:ℝ) ^ ((3:ℝ)/2)) :
    ∀ X : ℕ, |∑ b ∈ Finset.Icc 1 X, f b * ((X:ℝ)-b)^2| ≤
      (3*A) * (X:ℝ)^((5:ℝ)/2) := by
  let S (n : ℕ) := ∑ b ∈ Icc 1 n, f b * ((n:ℝ)-b)
  let W (n : ℕ) := ∑ b ∈ Icc 1 n, f b * ((n:ℝ)-b)^2
  have step (n : ℕ) : W (n+1) = W n + S n + S (n+1) := by
    simp only [W, S, sum_Icc_succ_top (Nat.succ_pos n), sub_self, mul_zero,
      zero_pow (by decide : 2 ≠ 0), add_zero, ← sum_add_distrib]
    apply sum_congr rfl
    intro b _
    rw [Nat.cast_succ]
    ring
  intro X
  by_cases hX : X = 0
  · subst X
    simp [Real.zero_rpow (by norm_num : (5:ℝ)/2 ≠ 0)]
  let E := A * (X:ℝ)^((3:ℝ)/2)
  have hE : 0 ≤ E := by unfold E; positivity
  have bound (n : ℕ) (hn : n ≤ X) : |S n| ≤ E := by
    by_cases hn0 : n = 0
    · simpa [S, hn0] using hE
    exact (h n (by omega)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn) (by norm_num)) hA.le)
  have partial_bound (n : ℕ) (hn : n ≤ X) : |W n| ≤ 2 * (n:ℝ) * E := by
    induction n with
    | zero => simp [W]
    | succ n ih =>
      have hn' : n ≤ X := by omega
      rw [step]
      calc
        _ ≤ |W n| + |S n| + |S (n+1)| :=
          (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
        _ ≤ 2 * (n:ℝ) * E + E + E := add_le_add (add_le_add (ih hn') (bound n hn')) (bound _ hn)
        _ = _ := by rw [Nat.cast_succ]; ring
  have hpow : (X:ℝ)^((5:ℝ)/2) = (X:ℝ)^((3:ℝ)/2) * X := by
    rw [show (5:ℝ)/2 = (3:ℝ)/2 + 1 by norm_num, Real.rpow_add_one (by exact_mod_cast hX)]
  apply (partial_bound X le_rfl).trans
  rw [hpow]
  calc
    _ ≤ 3 * (X:ℝ) * E := by gcongr; norm_num
    _ = _ := by unfold E; ring

private theorem order_reflect (X : ℕ) (f : ℕ → ℝ) :
    (∑ a ∈ Finset.Icc 1 X, f (X-a)) = ∑ t ∈ Finset.range X, f t := by
  refine Finset.sum_bij' (fun a _ => X-a) (fun t _ => X-t) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  all_goals
    intro i hi
    simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢
    omega

private theorem order_square_exact (Y : ℕ) :
    (∑ b ∈ Finset.Icc 1 Y, ((Y : ℝ)-b)^2) =
      (Y : ℝ)^3/3 - (Y : ℝ)^2/2 + (Y : ℝ)/6 := by
  calc
    _ = ∑ b ∈ Finset.Icc 1 Y, ((Y-b : ℕ) : ℝ)^2 := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [Nat.cast_sub (Finset.mem_Icc.mp hb).2]
    _ = ∑ t ∈ Finset.range Y, (t : ℝ)^2 := order_reflect Y (fun t => (t : ℝ)^2)
    _ = _ := by
      induction Y with
      | zero => simp
      | succ Y ih =>
        rw [Finset.sum_range_succ, ih, Nat.cast_succ]
        ring

private theorem order_square (Y : ℕ) :
    |(∑ b ∈ Finset.Icc 1 Y, ((Y : ℝ)-b)^2) - (Y : ℝ)^3/3| ≤ (Y : ℝ)^2 := by
  rw [order_square_exact]
  have hy : (Y : ℝ) ≤ (Y : ℝ)^2 := by exact_mod_cast Nat.le_self_pow two_ne_zero Y
  have hy₀ : 0 ≤ (Y : ℝ) := Nat.cast_nonneg Y
  apply abs_le.mpr
  constructor <;> linarith

private theorem order_poly (X : ℕ) (hX : 2 ≤ X) :
    |(∑ a ∈ Finset.Icc 1 X, (∑ b ∈ Finset.Icc 1 (X-a), (((X-a : ℕ) : ℝ)-b)^2)) -
      (X : ℝ)^4/12| ≤ 2*(X : ℝ)^3 := by
  have formula (N : ℕ) :
      (∑ t ∈ Finset.range N, ((t : ℝ)^3/3 - (t : ℝ)^2/2 + (t : ℝ)/6)) =
        (N : ℝ) * (N-1 : ℝ)^2 * (N-2 : ℝ) / 12 := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_succ]
      ring
  simp_rw [order_square_exact]
  rw [order_reflect X (fun t => (t : ℝ)^3/3 - (t : ℝ)^2/2 + (t : ℝ)/6), formula]
  have hx : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hx₂ : (X : ℝ) ≤ (X : ℝ)^2 := by exact_mod_cast Nat.le_self_pow two_ne_zero X
  have hx₃ : (X : ℝ)^2 ≤ (X : ℝ)^3 :=
    pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ X) (by decide)
  apply abs_le.mpr
  constructor <;> linarith

private theorem order_transfer (f : ℕ → ℝ) (hf : f 0 = 0) (hp : ∀ n, 0 ≤ f n)
    (hm : ∀ X : ℕ, (∑ n ∈ Finset.Icc 1 X, f n) ≤ 8*(X : ℝ))
    (A : ℝ) (hA : 0 < A)
    (ha : ∀ X : ℕ, 1 ≤ X →
      |∑ b ∈ Finset.Icc 1 X, (f b - 1) * ((X : ℝ)-b)| ≤ A * (X : ℝ)^((3 : ℝ)/2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      |(∑ n ∈ Finset.Icc 1 X, (∑ a ∈ Finset.Icc 1 n, f a * f (n-a)) * ((X : ℝ)-n)^2) -
        (X : ℝ)^4/12| ≤ C * (X : ℝ)^((7 : ℝ)/2) := by
  refine ⟨27 * A + 2, by positivity, ?_⟩
  intro X hX
  have lift := order_lift (fun b => f b - 1) A hA ha
  let W (u v : ℕ → ℝ) := ∑ a ∈ Finset.Icc 1 X, u a *
    (∑ b ∈ Finset.Icc 1 (X-a), v b * (((X-a : ℕ) : ℝ)-b)^2)
  let ones : ℕ → ℝ := fun _ => 1
  let E := 3 * A * (X : ℝ)^((5 : ℝ)/2)
  have hE : 0 ≤ E := by unfold E; positivity
  have replace_inner (u : ℕ → ℝ) (hu : ∀ a, 0 ≤ u a) :
      |W u f - W u ones| ≤ (∑ a ∈ Finset.Icc 1 X, u a) * E := by
    unfold W ones
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro a _
    rw [← mul_sub, abs_mul, abs_of_nonneg (hu a)]
    apply mul_le_mul_of_nonneg_left _ (hu a)
    rw [← Finset.sum_sub_distrib]
    simp_rw [← sub_mul]
    exact (lift (X-a)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.sub_le X a) (by norm_num))
      (by positivity))
  have h₁ : |W f f - W f ones| ≤ 8 * (X : ℝ) * E :=
    (replace_inner f hp).trans (mul_le_mul_of_nonneg_right (hm X) hE)
  have h₂ : |W f ones - W ones ones| ≤ (X : ℝ) * E := by
    have swap : W f ones = W ones f := order_swap X f ones
    rw [swap]
    have mass : (∑ a ∈ Finset.Icc 1 X, ones a) = (X : ℝ) := by simp [ones, Nat.card_Icc]
    rw [← mass]
    exact replace_inner ones (fun _ => zero_le_one)
  have h₃ : |W ones ones - (X : ℝ)^4/12| ≤ 2 * (X : ℝ)^3 := by
    simpa only [W, ones, one_mul] using order_poly X hX
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hpow : (X : ℝ)^3 ≤ (X : ℝ)^((7 : ℝ)/2) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hscale : (X : ℝ) * E = 3 * A * (X : ℝ)^((7 : ℝ)/2) := by
    unfold E
    rw [show (7 : ℝ)/2 = (5 : ℝ)/2 + 1 by norm_num, Real.rpow_add_one (by linarith : (X : ℝ) ≠ 0)]
    ring
  rw [order_conv X f f hf hf]
  have hsum := (abs_sub_le (W f f) (W f ones) (W ones ones)).trans (add_le_add h₁ h₂)
  apply (abs_sub_le (W f f) (W ones ones) ((X : ℝ)^4/12)).trans
  apply (add_le_add hsum h₃).trans
  linarith only [hscale, hpow]

theorem Conjectures.Goldbach.AnfCesaroOrder2CleanRhOpen : (by
  classical
  let Λ : ℕ → ℝ := fun m =>
    if ∃ k ∈ Finset.Icc 1 m, m.minFac ^ k = m ∧ m.minFac.Prime then
      Real.log (m.minFac : ℝ)
    else 0
  let R : ℕ → ℝ := fun n =>
    (Finset.Icc 1 n).sum (fun a => Λ a * Λ (n - a))
  exact
    ∃ C : ℝ, 0 < C ∧
      ∀ X : ℕ, 2 ≤ X →
        |((Finset.Icc 1 X).sum (fun n => R n * ((X : ℝ) - (n : ℝ)) ^ 2)) -
          (X : ℝ) ^ 4 / 12| ≤ C * (X : ℝ) ^ ((7 : ℝ) / 2)) := by
  classical
  intro Λ R
  obtain ⟨C, hC, hc⟩ := order_smooth
  obtain ⟨A, hA, ha⟩ := order_first C hC hc
  have hm : ∀ X : ℕ, (∑ n ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt n) ≤
      8 * (X : ℝ) := by
    intro X
    have h := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg X)
    rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast] at h
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc (by decide : 0 ≤ 1)
      le_rfl) (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)).trans (h.trans ?_)
    exact mul_le_mul_of_nonneg_right
      (by linarith [Real.log_le_self (show (0:ℝ) ≤ 4 by norm_num)]) (Nat.cast_nonneg X)
  simp only [R, Λ, cesaro_lambda]
  exact order_transfer (fun n => ArithmeticFunction.vonMangoldt n) (by simp)
    (fun _ => ArithmeticFunction.vonMangoldt_nonneg) hm A hA ha
