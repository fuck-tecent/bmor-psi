import Mathlib
import Conjectures.Goldbach.KcShiftCor147BilinearPrefixSupremum.Defs
import Conjectures.Goldbach.KcShiftProp148WeightedCountSizeX.TypeII.SquarePerronX

/-!
# Generalized-δ Cauchy–Schwarz & Perron Transfer (`Thm144SigmaXdStmt`, `Cor147SigmaXdStmt`)

Adapts `KcShift148.TypeII.{thm144SigmaX_of_major_minor, cor147SigmaX_of_thm144}` from
fixed `δ = 1 / 20` to arbitrary `0 < δ ≤ 39 / 100`, splitting the proof into compact
helper lemmas that compile cleanly under the default 200,000 heartbeat limit.
-/

noncomputable section

open scoped BigOperators
open Finset Complex

namespace KcShiftCor147

open KcShiftTII KcShiftTII.HA KcShiftTII.F KcShift148 KcShift148.TypeII

/-! ## Part 1: `thm144SigmaXd_of_major_minor` -/

private lemma thm144_scale_bd_d
    {x θ₂ B₀ K ς : ℝ} {N : ℤ} {k M₁ M₂ a₁ b₁ c₂ d₂ j : ℕ}
    {lam : ℕ → ℝ} {h c α β : ℕ → ℂ}
    (hxpos : 0 < x) (hL1 : 1 < Real.log x) (hB₀ : 0 < B₀)
    (hLk : 32 * (k : ℝ) * Real.log x ^ θ₂ ≤ Real.log x)
    (hF : Family x k lam B₀ θ₂) (hX1 : x ^ (3 / 4 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ))
    (hXN : N.natAbs ≤ M₁ * M₂)
    (hbM : b₁ ≤ 2 * M₁) (hdM : d₂ ≤ 2 * M₂) (hK0 : 0 ≤ K) (hς : 0 ≤ ς)
    (hcς : ∀ Q : ℝ, x ^ (1 / 2 : ℝ) ≤ Q →
      Real.sqrt ((1 / Q) * ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖c q‖ ^ 2) ≤ ς)
    (hQ : (AYX x N k lam (2 ^ j)).Nonempty →
      QYX x N k lam bump0 h (Finset.Ioc a₁ b₁) (Finset.Ioc c₂ d₂) α β (2 ^ j) ≤
        K * VmassX x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * ((2 ^ j : ℕ) : ℝ)) :
    let I₁ := Finset.Ioc a₁ b₁
    let I₂ := Finset.Ioc c₂ d₂
    let Qm := 4 * (I₁.sup id) * (I₂.sup id) + N.natAbs
    ‖∑ q ∈ Finset.Icc 1 Qm, c q * SYX x N k lam bump0 h I₁ I₂ α β (2 ^ j) q‖ ≤
      if (AYX x N k lam (2 ^ j)).Nonempty then
        Real.sqrt 5 * Real.sqrt K * VmassX x N k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * ς
      else 0 := by
  classical
  intro I₁ I₂ Qm
  set V := VmassX x N k lam
  have hV0 : 0 ≤ V := VmassX_nonneg x N k lam
  set X : ℝ := (M₁ : ℝ) * (M₂ : ℝ) with hX
  set Bd : ℝ := Real.sqrt 5 * Real.sqrt K * V * X * ς with hBd
  have hBd0 : 0 ≤ Bd := mul_nonneg (by positivity) hς
  split_ifs with hne
  · have hY1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have hYle : ((2 ^ j : ℕ) : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
      obtain ⟨a', ha'⟩ := hne
      have h1 := AYX_le_exp hF hB₀ hL1 ha'
      have h2 : ((2 ^ j : ℕ) : ℝ) ≤ (a' : ℝ) := by
        exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp ha').1).1
      have hθ0 : 0 ≤ Real.log x ^ θ₂ := by positivity
      have h3' : 2 * (k : ℝ) * Real.log x ^ θ₂ ≤ Real.log x * (1 / 4) := by nlinarith
      have h4' : Real.exp (2 * (k : ℝ) * Real.log x ^ θ₂) ≤ x ^ (1 / 4 : ℝ) := by
        rw [Real.rpow_def_of_pos hxpos]; exact Real.exp_le_exp.mpr h3'
      linarith
    have hQge : x ^ (1 / 2 : ℝ) ≤ ((5 * M₁ * M₂ : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ) := by
      have hYpos' : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
      rw [le_div_iff₀ hYpos']
      have e : x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) = x ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_add hxpos]; norm_num
      have h0 : 0 ≤ x ^ (1 / 2 : ℝ) := by positivity
      have : x ^ (1 / 2 : ℝ) * ((2 ^ j : ℕ) : ℝ) ≤ x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left hYle h0
      push_cast at this ⊢
      have hX0 : 0 ≤ X := by rw [hX]; positivity
      have : 5 * (M₁ : ℝ) * (M₂ : ℝ) = 5 * ((M₁ : ℝ) * (M₂ : ℝ)) := by ring
      linarith
    have hQpos : 0 < ((5 * M₁ * M₂ : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hQge
    have hcQ := sqrt_mean_sq_to_sum hQpos hς (hcς _ hQge)
    rw [Nat.floor_div_eq_div] at hcQ
    have hCs := cauchy_scale_sigmaX x N k lam h c α β a₁ b₁ c₂ d₂ M₁ M₂ ς hbM hdM
      hXN (2 ^ j) hY1 hcQ
    have hQj := hQ hne
    have hYpos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
    have hsq : ‖∑ q ∈ Finset.Icc 1 Qm,
        c q * SYX x N k lam bump0 h I₁ I₂ α β (2 ^ j) q‖ ^ 2 ≤ Bd ^ 2 := by
      refine le_trans hCs ?_
      calc ς ^ 2 * (((5 * M₁ * M₂ : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ)) *
            QYX x N k lam bump0 h I₁ I₂ α β (2 ^ j)
          ≤ ς ^ 2 * (((5 * M₁ * M₂ : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ)) *
            (K * V ^ 2 * X * ((2 ^ j : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hQj (by positivity)
        _ = 5 * K * V ^ 2 * X ^ 2 * ς ^ 2 := by
            rw [hX]; push_cast; field_simp
        _ = Bd ^ 2 := by
            rw [hBd]
            simp only [mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sq_sqrt hK0]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hBd0 two_ne_zero).mp hsq
  · have : ∀ q, SYX x N k lam bump0 h I₁ I₂ α β (2 ^ j) q = 0 :=
      fun q => SYX_empty _ _ _ _ _ _ _ _ _ _ _ _ hne
    simp [this]

private lemma mn_range_d {N : ℤ} {M₁ M₂ a₁ b₁ c₂ d₂ : ℕ}
    (hXN : N.natAbs + 1 ≤ M₁ * M₂) (haM : M₁ ≤ a₁) (hcM : M₂ ≤ c₂) :
    let I₁ := Finset.Ioc a₁ b₁
    let I₂ := Finset.Ioc c₂ d₂
    let Qm := 4 * (I₁.sup id) * (I₂.sup id) + N.natAbs
    ∀ m ∈ I₁, ∀ n ∈ I₂, 1 ≤ ((m * n : ℕ) : ℤ) - N ∧ ((m * n : ℕ) : ℤ) - N ≤ (Qm : ℤ) := by
  intro I₁ I₂ Qm m hm n hn
  obtain ⟨hm1, _⟩ := Finset.mem_Ioc.mp hm
  obtain ⟨hn1, _⟩ := Finset.mem_Ioc.mp hn
  have hlow : M₁ * M₂ + 1 ≤ m * n := by
    have h1 : (M₁ + 1) * (M₂ + 1) ≤ m * n := Nat.mul_le_mul (by omega) (by omega)
    have h2 : M₁ * M₂ + 1 ≤ (M₁ + 1) * (M₂ + 1) := by
      rw [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]; omega
    exact h2.trans h1
  have hup : m * n ≤ 4 * (I₁.sup id) * (I₂.sup id) := by
    have h1 : m * n ≤ (I₁.sup id) * (I₂.sup id) :=
      Nat.mul_le_mul (Finset.le_sup (f := id) hm) (Finset.le_sup (f := id) hn)
    calc m * n ≤ 1 * ((I₁.sup id) * (I₂.sup id)) := by omega
      _ ≤ 4 * ((I₁.sup id) * (I₂.sup id)) := Nat.mul_le_mul_right _ (by norm_num)
      _ = 4 * (I₁.sup id) * (I₂.sup id) := by ring
  have hlowz : ((M₁ * M₂ + 1 : ℕ) : ℤ) ≤ ((m * n : ℕ) : ℤ) := by exact_mod_cast hlow
  have hupz : ((m * n : ℕ) : ℤ) ≤ ((4 * (I₁.sup id) * (I₂.sup id) : ℕ) : ℤ) := by
    exact_mod_cast hup
  have hXz : ((N.natAbs + 1 : ℕ) : ℤ) ≤ ((M₁ * M₂ : ℕ) : ℤ) := by exact_mod_cast hXN
  have hQmz : ((4 * (I₁.sup id) * (I₂.sup id) + N.natAbs : ℕ) : ℤ) = (Qm : ℤ) := rfl
  have hNabs1 : -N ≤ |N| := neg_le_abs N
  have hNabs2 : N ≤ |N| := le_abs_self N
  push_cast at hlowz hupz hXz hQmz ⊢
  constructor <;> linarith only [hlowz, hupz, hXz, hQmz, hNabs1, hNabs2]

theorem thm144SigmaXd_of_major_minor (hmaj : Prop33XdStmt) (hmin : Prop34XdStmt) :
    Thm144SigmaXdStmt := by
  intro θ₂ ζ ι ϱ δ C E ζβ k hδ0 hδ39 hP
  have hP' := hP
  obtain ⟨hθ, hθ2, hθζ, hζ1, _, _, _, _, hC, hE, _, _, hk, _⟩ := hP'
  have hpf := paramHypX_facts hP
  have hB₀ : 0 < B0parX C E ζ ζβ ι ϱ k := by linarith only [hpf.2.2.2.2.2.2.2.2.2]
  obtain ⟨x₁, hx₁, hx₁'⟩ := x_large_unif (ζ := ζ) (k := k) hθ (by linarith only [hθ2]) hθζ hk
  obtain ⟨C₃, hC₃, x₃, _, h3⟩ := hmaj θ₂ ζ ι ϱ δ C E ζβ k hδ0 hδ39 hP bump0 cutoff0
    isBump_bump0 isCutoff_cutoff0
  obtain ⟨C₄, hC₄, x₄, _, h4⟩ := hmin θ₂ ζ ι ϱ δ C E ζβ k hδ0 hδ39 hP bump0 cutoff0
    isBump_bump0 isCutoff_cutoff0
  refine ⟨Real.sqrt 5 * Real.sqrt (C₃ + C₄), by positivity, max x₁ (max x₃ x₄),
    le_trans hx₁ (le_max_left _ _), fun x hx => ?_⟩
  have hx1 : x₁ ≤ x := le_trans (le_max_left _ _) hx
  have hx3 : x₃ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx4 : x₄ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  obtain ⟨hxpos, hL20, _, hLk⟩ := hx₁' x hx1
  have hL1 : 1 < Real.log x := lt_of_lt_of_le (by
    have := Real.add_one_le_exp (20 : ℝ); linarith only [this]) hL20
  have hLpos : 0 < Real.log x := by linarith only [hL1]
  intro N hN lam M₁ M₂ a₁ b₁ c₂ d₂ α β hD hM h hh c _hc ς hς hcς
  have ⟨hF, hR, _⟩ := hD
  obtain ⟨_, _, hX1, _, hNX, haM, hbM, hcM, hdM⟩ := hR
  set L := Real.log x with hLdef
  set K : ℝ := (C₃ + C₄) * L ^ (-E) with hK
  have hK0 : 0 ≤ K := by positivity
  have hXge2 : (2 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) := by
    have h34 := rpow_three_quarters_ge hxpos
    have hLge20 : (20 : ℝ) ≤ Real.log x := by
      have := Real.add_one_le_exp (20 : ℝ); linarith only [this, hL20]
    linarith only [h34, hLge20, hX1]
  have hXN : N.natAbs + 1 ≤ M₁ * M₂ := by
    have h1 : (N.natAbs : ℝ) + 1 ≤ (M₁ : ℝ) * (M₂ : ℝ) := by linarith only [hNX, hXge2]
    exact_mod_cast h1
  set I₁ := Finset.Ioc a₁ b₁ with hI₁
  set I₂ := Finset.Ioc c₂ d₂ with hI₂
  set Qm := 4 * (I₁.sup id) * (I₂.sup id) + N.natAbs with hQm
  set J := Qm with hJ
  have hmn := mn_range_d (b₁ := b₁) (d₂ := d₂) hXN haM hcM
  have hA : ∀ a, InAX x N k lam a → a ≤ Qm → 2 ≤ a ∧ a ≤ 2 ^ J := by
    intro a hA' haQ
    refine ⟨?_, le_trans haQ (Nat.lt_two_pow_self).le⟩
    by_contra h2
    have hcard := hA'.2.1
    interval_cases a <;> simp at hcard <;> omega
  have hQ : ∀ j : ℕ, (AYX x N k lam (2 ^ j)).Nonempty →
      QYX x N k lam bump0 h I₁ I₂ α β (2 ^ j) ≤
        K * VmassX x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * ((2 ^ j : ℕ) : ℝ) := by
    intro j hne
    have hY1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have e3 := h3 x hx3 N hN lam M₁ M₂ a₁ b₁ c₂ d₂ α β hD hM h hh (2 ^ j) hY1 hne
    have e4 := h4 x hx4 N hN lam M₁ M₂ a₁ b₁ c₂ d₂ α β hD h hh (2 ^ j) hY1 hne
    set Q := QYX x N k lam bump0 h I₁ I₂ α β (2 ^ j)
    set Qm' := QmajYX x N k lam bump0 cutoff0 (A0par C E ζ ζβ ι ϱ k) h I₁ I₂ α β (2 ^ j)
    have h1 : Q ≤ ‖((Q : ℝ) : ℂ)‖ := by rw [Complex.norm_real]; exact le_abs_self Q
    have h2 : ‖((Q : ℝ) : ℂ)‖ ≤ ‖((Q : ℝ) : ℂ) - Qm'‖ + ‖Qm'‖ := by
      have := norm_add_le (((Q : ℝ) : ℂ) - Qm') Qm'
      simpa [sub_add_cancel] using this
    have heq : C₄ * VmassX x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * ((2 ^ j : ℕ) : ℝ) * L ^ (-E) +
        C₃ * VmassX x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * ((2 ^ j : ℕ) : ℝ) * L ^ (-E) =
        K * VmassX x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * ((2 ^ j : ℕ) : ℝ) := by
      rw [hK]; ring
    linarith only [h1, h2, e3, e4, heq]
  have hsqd := sq_decompX x N k lam (B0parX C E ζ ζβ ι ϱ k) θ₂ hF hB₀ hL1 h c α β I₁ I₂ Qm J
    hmn hA
  rw [hsqd]
  set V := VmassX x N k lam with hV
  have hV0 : 0 ≤ V := VmassX_nonneg x N k lam
  set X : ℝ := (M₁ : ℝ) * (M₂ : ℝ) with hX
  set Bd : ℝ := Real.sqrt 5 * Real.sqrt K * V * X * ς with hBd
  have hT : ∀ j ∈ Finset.range J, ‖∑ q ∈ Finset.Icc 1 Qm,
      c q * SYX x N k lam bump0 h I₁ I₂ α β (2 ^ j) q‖ ≤
      if (AYX x N k lam (2 ^ j)).Nonempty then Bd else 0 := fun j _ =>
    thm144_scale_bd_d hxpos hL1 hB₀ hLk hF hX1 (by omega) hbM hdM hK0 hς hcς (hQ j)
  have hsum : ‖∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 Qm,
      c q * SYX x N k lam bump0 h I₁ I₂ α β (2 ^ j) q‖ ≤
      (((Finset.range J).filter (fun j => (AYX x N k lam (2 ^ j)).Nonempty)).card : ℝ) * Bd := by
    refine le_trans (norm_sum_le _ _) (le_trans (Finset.sum_le_sum hT) ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcount := card_scalesX (N := N) hF hB₀ hL1 hk J
  have hinvV : ‖(1 / (V : ℂ))‖ * V ≤ 1 := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hV0]
    rcases hV0.lt_or_eq with hVp | hVz
    · rw [one_div_mul_cancel hVp.ne']
    · rw [← hVz]; simp
  rw [norm_mul]
  have hW : 0 ≤ Real.sqrt 5 * Real.sqrt K * X * ς := mul_nonneg (by positivity) hς
  have hsK : Real.sqrt K = Real.sqrt (C₃ + C₄) * L ^ (-(E / 2)) := by
    rw [hK, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (L ^ (-E)),
      ← Real.rpow_mul hLpos.le]
    congr 2; ring
  calc ‖(1 / (V : ℂ))‖ * ‖∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 Qm,
        c q * SYX x N k lam bump0 h I₁ I₂ α β (2 ^ j) q‖
      ≤ ‖(1 / (V : ℂ))‖ *
        ((((Finset.range J).filter (fun j => (AYX x N k lam (2 ^ j)).Nonempty)).card : ℝ) * Bd) :=
        mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
    _ = (‖(1 / (V : ℂ))‖ * V) *
        ((((Finset.range J).filter (fun j => (AYX x N k lam (2 ^ j)).Nonempty)).card : ℝ) *
          (Real.sqrt 5 * Real.sqrt K * X * ς)) := by rw [hBd]; ring
    _ ≤ 1 * ((((Finset.range J).filter (fun j => (AYX x N k lam (2 ^ j)).Nonempty)).card : ℝ) *
          (Real.sqrt 5 * Real.sqrt K * X * ς)) :=
        mul_le_mul_of_nonneg_right hinvV (by positivity)
    _ ≤ Sbound k lam * (Real.sqrt 5 * Real.sqrt K * X * ς) := by
        rw [one_mul]; exact mul_le_mul_of_nonneg_right hcount hW
    _ = Real.sqrt 5 * Real.sqrt (C₃ + C₄) * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) *
        L ^ (-(E / 2)) * ς := by rw [hX, hsK]; ring

/-! ## Part 2: `cor147SigmaXd_of_thm144` -/

private lemma cor147_t_bound_d
    {θ₂ ζ ι ϱ δ C E ζβ C₀ x T ς : ℝ} {k M₁ M₂ a b : ℕ} {N : ℤ}
    {lam : ℕ → ℝ} {β c : ℕ → ℂ}
    (hL1 : 1 < Real.log x) (hC : 0 < C) (hTx3 : T ≤ x ^ 3)
    (hfam : Family x k lam (B0parX C E ζ ζβ ι ϱ k) θ₂)
    (hM₁lo : x ^ δ ≤ (M₁ : ℝ)) (hM₂lo : x ^ (39 / 100 : ℝ) ≤ (M₂ : ℝ))
    (hX1 : x ^ (3 / 4 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ)) (hX2 : (M₁ : ℝ) * (M₂ : ℝ) ≤ x)
    (hNX : (N.natAbs : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) / 250)
    (ha : M₁ ≤ a) (hb : b ≤ 2 * M₁) (hM₁x : (M₁ : ℝ) ≤ x)
    (hβ : ∀ n, ‖β n‖ ≤ Real.log x ^ C)
    (hβs : ∀ n, ¬ (M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N.natAbs ∧
      (ζβ = 0 ∨ n = 1 ∨ Real.exp (Real.log x ^ ζ) < (n.minFac : ℝ))) → β n = 0)
    (hmainx : ∀ (α' β' : ℕ → ℂ),
      TIIDataXd δ x N k lam (B0parX C E ζ ζβ ι ϱ k) θ₂ C ζ ζβ M₁ M₂ a b M₂ (2 * M₂) α' β' →
      CondMSharpX x N (A0par C E ζ ζβ ι ϱ k)
        ((EsParX E (A0par C E ζ ζβ ι ϱ k) + 2 * C + 2) / 2) M₁ α' →
      ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
      ‖∑ m ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc M₂ (2 * M₂),
          α' m * β' n * GhX x N k lam h c (((m * n : ℕ) : ℤ) - N)‖ ≤
        C₀ * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * Real.log x ^ (-(E / 2)) * ς)
    (h146x : ∀ u' v' : ℕ, M₁ ≤ u' → v' ≤ 2 * M₁ → ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 →
      ∀ w : ℝ, |w| ≤ x ^ 3 → ∀ (q : ℕ) [NeZero q] (ξ : DirichletCharacter ℂ q),
      (∃ κ : ℕ, 1 ≤ κ ∧ (κ : ℝ) ≤ Real.log x ^ A0par C E ζ ζβ ι ϱ k ∧ q = N.natAbs * κ) →
      ∀ t' : ℝ, |t'| ≤ x ^ 3 →
      ‖∑ m ∈ Finset.Ioc u' v',
          (if m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)
            then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
          (if Nat.Coprime m N.natAbs then (1 : ℂ) else 0) * ξ (m : ZMod q) *
          ((m : ℂ) ^ (-(σ : ℂ) + I * ((w + t' : ℝ) : ℂ))) * (((M₁ : ℝ) ^ σ : ℝ) : ℂ)‖ ≤
        (M₁ : ℝ) * Real.log x ^ (-((EsParX E (A0par C E ζ ζβ ι ϱ k) + 2 * C + 2) / 2))) :
    let L := Real.log x
    let ν : ℕ → ℂ := fun m =>
      (if m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ) then
        ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
      (if Nat.Coprime m N.natAbs then (1 : ℂ) else 0)
    let Vc : ℂ := 1 / (VmassX x N k lam : ℂ)
    let F : (ℕ × ℕ) × ℕ → ℂ := fun i => ν i.1.1 * (β i.1.2 * Vc *
      (if 0 < ((i.1.1 * i.1.2 : ℕ) : ℤ) - N ∧ i.2 ∣ (((i.1.1 * i.1.2 : ℕ) : ℤ) - N).toNat
        then c ((((i.1.1 * i.1.2 : ℕ) : ℤ) - N).toNat / i.2) else 0))
    let s := (Finset.Ioc a b ×ˢ (Finset.Ioc M₂ (2 * M₂)).filter
      (fun n => Nat.Coprime n N.natAbs)) ×ˢ AsetX x N k lam
    ∀ t : ℝ, |t| ≤ T → ∀ h : ℕ → ℂ, (∀ y, ‖h y‖ ≤ 1) →
      ‖∑ i ∈ s, h i.2 * F i * ((i.1.1 * i.1.2 : ℕ) : ℂ) ^ (I * (t : ℂ))‖ ≤
        C₀ * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) * ς := by
  intro L ν Vc F s t ht h hh
  have _ := hM₁x
  have htx : |t| ≤ x ^ 3 := le_trans ht hTx3
  have hLC : 1 ≤ L ^ C := Real.one_le_rpow hL1.le hC.le
  have hν_le : ∀ m, ‖ν m‖ ≤ 1 := by
    intro m
    simp only [ν, norm_mul]
    have h1 : ‖if m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ) then
        ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0‖ ≤ 1 := norm_nu_le _ m
    have h2 : ‖if Nat.Coprime m N.natAbs then (1 : ℂ) else 0‖ ≤ 1 := by split_ifs <;> simp
    exact (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans_eq (mul_one _)
  have hBe := hB_eq a b M₂ (fun n => Nat.Coprime n N.natAbs) (AsetX x N k lam) ν β c h Vc N t
  have hBe' :
      ∑ i ∈ s, h i.2 * F i * ((i.1.1 * i.1.2 : ℕ) : ℂ) ^ (I * (t : ℂ)) =
      ∑ m ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc M₂ (2 * M₂),
        (if a < m ∧ m ≤ b then ν m * (m : ℂ) ^ (I * (t : ℂ)) else 0) *
        (if Nat.Coprime n N.natAbs then β n * (n : ℂ) ^ (I * (t : ℂ)) else 0) *
        GhX x N k lam h c (((m * n : ℕ) : ℤ) - N) := by
    rw [hBe]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    unfold GhX; push_cast; rfl
  refine le_trans (le_of_eq (congrArg norm hBe')) ?_
  have hcoef : CoeffsX x N C ζ ζβ a b M₂ (2 * M₂)
      (fun m => if a < m ∧ m ≤ b then ν m * (m : ℂ) ^ (I * (t : ℂ)) else 0)
      (fun n => if Nat.Coprime n N.natAbs then β n * (n : ℂ) ^ (I * (t : ℂ)) else 0) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro m; dsimp only
      split_ifs with hm
      · rw [norm_mul, norm_natCpow_le m (by omega) t, mul_one]; linarith [hν_le m]
      · rw [norm_zero]; linarith
    · intro n; dsimp only
      split_ifs with hn
      · by_cases hn0 : n = 0
        · rw [hβs n (fun h' => absurd h'.1 (by omega)), zero_mul, norm_zero]; linarith
        · rw [norm_mul, norm_natCpow_le n (by omega) t, mul_one]; exact hβ n
      · rw [norm_zero]; linarith
    · intro m hm; dsimp only
      split_ifs with h1
      · have : ν m = 0 := by
          simp only [ν]
          by_cases hr : m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ)
          · have hnc : ¬ Nat.Coprime m N.natAbs := fun hc' => hm ⟨h1.1, h1.2, hr, hc'⟩
            simp only [hnc, ↓reduceIte, mul_zero]
          · simp only [hr, ↓reduceIte, zero_mul]
        rw [this, zero_mul]
      · rfl
    · intro n hn; dsimp only
      split_ifs with h1
      · rw [hβs n hn, zero_mul]
      · rfl
  have hcond : CondMSharpX x N (A0par C E ζ ζβ ι ϱ k)
      ((EsParX E (A0par C E ζ ζβ ι ϱ k) + 2 * C + 2) / 2) M₁
      (fun m => if a < m ∧ m ≤ b then ν m * (m : ℂ) ^ (I * (t : ℂ)) else 0) := by
    intro Q _ ξ hQex t' ht' u' v' hu' hv'
    have key := h146x (max u' a) (min v' b) (le_max_of_le_left hu') (min_le_of_left_le hv')
      0 le_rfl zero_le_one t htx Q ξ hQex t' ht'
    refine le_trans (le_of_eq (congrArg norm ?_)) key
    have hset : Finset.Ioc (max u' a) (min v' b) =
        (Finset.Ioc u' v').filter (fun m => a < m ∧ m ≤ b) := by
      ext m; simp only [Finset.mem_Ioc, Finset.mem_filter, max_lt_iff, le_min_iff]; omega
    rw [hset, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_Ioc] at hm
    dsimp only
    by_cases hab : a < m ∧ m ≤ b
    · rw [ite_eq_left_iff.mpr (fun h => absurd hab h), ite_eq_left_iff.mpr (fun h => absurd hab h)]
      have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      rw [Real.rpow_zero, Complex.ofReal_one, mul_one]
      have hexp : (-((0 : ℝ) : ℂ) + I * ((t + t' : ℝ) : ℂ)) =
          I * (t : ℂ) + I * (t' : ℂ) := by push_cast; ring
      rw [hexp, Complex.cpow_add _ _ hm0]
      dsimp only [ν, L]; ring
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hab), ite_eq_right_iff.mpr (fun h => absurd h hab)]
      ring
  exact hmainx _ _ ⟨hfam, ⟨hM₁lo, hM₂lo, hX1, hX2, hNX, ha, hb, le_rfl, le_rfl⟩, hcoef⟩ hcond h hh

private lemma cor147_err_combine_d
    {θ₂ C E C₀ x T ℓ Λ₀ ς : ℝ} {k M₁ M₂ : ℕ} {N : ℤ} {lam : ℕ → ℝ}
    (hxpos : 0 < x) (hC₀ : 0 < C₀) (hL1 : 1 < Real.log x) (hlogL : 1 ≤ Real.log (Real.log x))
    (e98 : 98 ≤ Real.log x)
    (eexp : 6 * Real.log x ^ (C + E / 2 + 1 + 1) * Real.exp (4 * (k : ℝ) * Real.log x ^ θ₂) ≤
      Real.exp ((39 / 100 : ℝ) * Real.log x))
    (hM₂lo : x ^ (39 / 100 : ℝ) ≤ (M₂ : ℝ))
    (hlamk : lam k ≤ Real.log x ^ θ₂)
    (hS1 : 1 ≤ Sbound k lam) (hς : 0 ≤ ς)
    (hZ : 2 * C + E + 6 ≥ 4) (hΛ₀le : Λ₀ ≤ ((2 * C + E + 6) + 4) * Real.log (Real.log x))
    (hΛ₀L : Λ₀ ≤ Real.log x) (hΛ₀0 : 0 ≤ Λ₀)
    (hsqrtT : Real.sqrt T = Real.log x ^ ((2 * C + E + 6) / 2))
    (hΛ₀eq : Λ₀ = 2 + Real.log (max 1 (T * ℓ)))
    (hW1 : ‖(1 / (VmassX x N k lam : ℂ))‖ * ∑ a' ∈ AsetX x N k lam, (1 : ℝ) / (a' : ℝ) ≤ 1)
    (hW2 : ‖(1 / (VmassX x N k lam : ℂ))‖ * ((AsetX x N k lam).card : ℝ) ≤
      Real.exp (4 * (k : ℝ) * lam k)) :
    let L := Real.log x
    let Z := 2 * C + E + 6
    let Vc : ℂ := 1 / (VmassX x N k lam : ℂ)
    let B : ℝ := C₀ * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) * ς
    (1 + Real.log (max 1 (T * ℓ))) * B + L ^ C * ‖Vc‖ *
      ∑ a' ∈ AsetX x N k lam, (((M₁ : ℝ) * M₂) *
        (1 / Real.sqrt T + 48 * Λ₀ * (1 / Real.sqrt T)) / a' +
        M₁ * (1 / Real.sqrt T + 2 * Λ₀)) ≤
    ((Z + 4) * C₀ + 1) * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) *
      (ς + 1 / L) * Real.log L := by
  intro L Z Vc B
  have hL0 : 0 < L := by linarith
  have hB0 : 0 ≤ B := by
    dsimp only [B]
    have : 0 ≤ Sbound k lam := by linarith
    have : 0 ≤ L ^ (-(E / 2)) := Real.rpow_nonneg hL0.le _
    exact mul_nonneg (by positivity) hς
  have hsum : ∑ a' ∈ AsetX x N k lam, (((M₁ : ℝ) * M₂) *
      (1 / Real.sqrt T + 48 * Λ₀ * (1 / Real.sqrt T)) / a' + M₁ * (1 / Real.sqrt T + 2 * Λ₀)) =
      ((M₁ : ℝ) * M₂) * (1 / Real.sqrt T + 48 * Λ₀ * (1 / Real.sqrt T)) *
        ∑ a' ∈ AsetX x N k lam, (1 : ℝ) / a' +
      ((AsetX x N k lam).card : ℝ) * (M₁ * (1 / Real.sqrt T + 2 * Λ₀)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    congr 1; apply Finset.sum_congr rfl; intro a' _; ring
  rw [hsum]
  have hsTpos : 0 < L ^ (Z / 2) := Real.rpow_pos_of_pos hL0 _
  have hsT1 : 1 ≤ L ^ (Z / 2) := Real.one_le_rpow hL1.le (by positivity)
  set K1 : ℝ := 1 / Real.sqrt T + 48 * Λ₀ * (1 / Real.sqrt T) with hK1
  set K2 : ℝ := 1 / Real.sqrt T + 2 * Λ₀ with hK2
  have hK1le : K1 ≤ 49 * L / L ^ (Z / 2) := by
    rw [hK1, hsqrtT]
    have : 1 + 48 * Λ₀ ≤ 49 * L := by linarith
    calc 1 / L ^ (Z / 2) + 48 * Λ₀ * (1 / L ^ (Z / 2)) = (1 + 48 * Λ₀) / L ^ (Z / 2) := by ring
      _ ≤ 49 * L / L ^ (Z / 2) := by gcongr
  have hK2le : K2 ≤ 3 * L := by
    rw [hK2, hsqrtT]
    have : 1 / L ^ (Z / 2) ≤ 1 := by rw [div_le_one hsTpos]; exact hsT1
    linarith
  have hK1pos : 0 ≤ K1 := by rw [hK1]; positivity
  have hK2pos : 0 ≤ K2 := by rw [hK2]; positivity
  set X : ℝ := (M₁ : ℝ) * M₂ with hX
  have hX0 : 0 ≤ X := by positivity
  have hM₁0 : (0 : ℝ) ≤ M₁ := by positivity
  set R : ℝ := L ^ (-(E / 2)) with hRdef
  have hR0 : 0 < R := Real.rpow_pos_of_pos hL0 _
  have hLC0 : 0 ≤ L ^ C := by positivity
  have hE1 : L ^ C * ‖Vc‖ * (X * K1 * ∑ a' ∈ AsetX x N k lam, (1 : ℝ) / a' +
      ((AsetX x N k lam).card : ℝ) * (M₁ * K2)) ≤
      L ^ C * (X * K1 * 1) + L ^ C * (Real.exp (4 * (k : ℝ) * lam k) * (M₁ * K2)) := by
    have e : L ^ C * ‖Vc‖ * (X * K1 * ∑ a' ∈ AsetX x N k lam, (1 : ℝ) / a' +
        ((AsetX x N k lam).card : ℝ) * (M₁ * K2)) =
        L ^ C * (X * K1 * (‖Vc‖ * ∑ a' ∈ AsetX x N k lam, (1 : ℝ) / a')) +
        L ^ C * ((‖Vc‖ * ((AsetX x N k lam).card : ℝ)) * (M₁ * K2)) := by ring
    rw [e]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW1 (mul_nonneg hX0 hK1pos)) hLC0)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hW2 (mul_nonneg hM₁0 hK2pos)) hLC0)
  have hpow1 : L ^ C * L * L * L = R * L ^ (Z / 2) := by
    rw [hRdef, ← Real.rpow_add hL0]
    have e1 : L ^ C * L * L * L = L ^ (C + 1 + 1 + 1) := by
      rw [Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_one]
    rw [e1]; congr 1; dsimp only [Z]; ring
  have hq : L ^ C * L / L ^ (Z / 2) = R / (L * L) := by
    rw [div_eq_div_iff hsTpos.ne' (by positivity), ← hpow1]; ring
  have hT1 : L ^ C * (X * K1 * 1) ≤ X * R / (2 * L) := by
    calc L ^ C * (X * K1 * 1) ≤ L ^ C * (X * (49 * L / L ^ (Z / 2))) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK1le hX0) hLC0
      _ = 49 * X * (L ^ C * L / L ^ (Z / 2)) := by ring
      _ = 49 * X * (R / (L * L)) := by rw [hq]
      _ = X * R / L * (49 / L) := by field_simp
      _ ≤ X * R / L * (1 / 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [div_le_iff₀ hL0]; linarith
      _ = X * R / (2 * L) := by field_simp
  have hexpk : Real.exp (4 * (k : ℝ) * lam k) ≤ Real.exp (4 * (k : ℝ) * L ^ θ₂) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlamk (by positivity))
  have hM₁exp : (M₁ : ℝ) * Real.exp ((39 / 100 : ℝ) * L) ≤ X := by
    have h1 : x ^ (39 / 100 : ℝ) = Real.exp ((39 / 100 : ℝ) * L) := by
      rw [Real.rpow_def_of_pos hxpos, mul_comm]
    rw [hX, ← h1]
    exact mul_le_mul_of_nonneg_left hM₂lo hM₁0
  have hq2 : 6 * (L ^ C * L * L) * Real.exp (4 * (k : ℝ) * L ^ θ₂) ≤
      Real.exp ((39 / 100 : ℝ) * L) * R := by
    have e1 : L ^ (C + E / 2 + 1 + 1) = (L ^ C * L * L) * L ^ (E / 2) := by
      rw [show C + E / 2 + 1 + 1 = (C + 1 + 1) + E / 2 by ring, Real.rpow_add hL0,
        Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_one]
    have e2 : L ^ (E / 2) * R = 1 := by
      rw [hRdef, ← Real.rpow_add hL0, add_neg_cancel, Real.rpow_zero]
    have h3 := mul_le_mul_of_nonneg_right eexp hR0.le
    rw [e1] at h3
    calc 6 * (L ^ C * L * L) * Real.exp (4 * (k : ℝ) * L ^ θ₂) =
        6 * (L ^ C * L * L * L ^ (E / 2)) * Real.exp (4 * (k : ℝ) * L ^ θ₂) * R := by
          rw [show 6 * (L ^ C * L * L * L ^ (E / 2)) * Real.exp (4 * (k : ℝ) * L ^ θ₂) * R =
            6 * (L ^ C * L * L) * Real.exp (4 * (k : ℝ) * L ^ θ₂) * (L ^ (E / 2) * R) by ring, e2,
            mul_one]
      _ ≤ Real.exp ((39 / 100 : ℝ) * L) * R := h3
  have hT2 : L ^ C * (Real.exp (4 * (k : ℝ) * lam k) * (M₁ * K2)) ≤ X * R / (2 * L) := by
    calc L ^ C * (Real.exp (4 * (k : ℝ) * lam k) * (M₁ * K2)) ≤
        L ^ C * (Real.exp (4 * (k : ℝ) * L ^ θ₂) * (M₁ * (3 * L))) := by
          apply mul_le_mul_of_nonneg_left _ hLC0
          exact mul_le_mul hexpk (mul_le_mul_of_nonneg_left hK2le hM₁0) (by positivity)
            (by positivity)
      _ = (6 * (L ^ C * L * L) * Real.exp (4 * (k : ℝ) * L ^ θ₂)) * M₁ / (2 * L) := by
          field_simp; ring
      _ ≤ (Real.exp ((39 / 100 : ℝ) * L) * R) * M₁ / (2 * L) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right hq2 hM₁0
      _ = ((M₁ : ℝ) * Real.exp ((39 / 100 : ℝ) * L)) * R / (2 * L) := by ring
      _ ≤ X * R / (2 * L) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right hM₁exp hR0.le
  have hΛ1 : 1 + Real.log (max 1 (T * ℓ)) ≤ (Z + 4) * Real.log L := by linarith only [hΛ₀eq, hΛ₀le]
  have hSL : 1 ≤ Sbound k lam * Real.log L := by nlinarith only [hS1, hlogL]
  have hXR : X * R ≤ Sbound k lam * X * R * Real.log L := by
    have h0 : 0 ≤ X * R := mul_nonneg hX0 hR0.le
    nlinarith only [hSL, h0]
  calc (1 + Real.log (max 1 (T * ℓ))) * B + L ^ C * ‖Vc‖ * (X * K1 * ∑ a' ∈ AsetX x N k lam,
        (1 : ℝ) / a' + ((AsetX x N k lam).card : ℝ) * (M₁ * K2)) ≤
      (Z + 4) * Real.log L * B + (X * R / (2 * L) + X * R / (2 * L)) := by
        exact add_le_add (mul_le_mul_of_nonneg_right hΛ1 hB0) (le_trans hE1 (add_le_add hT1 hT2))
    _ ≤ ((Z + 4) * C₀ + 1) * Sbound k lam * X * R * (ς + 1 / L) * Real.log L := by
        have hS0 : 0 ≤ Sbound k lam := by linarith only [hS1]
        have hl0 : (0 : ℝ) ≤ Real.log L := by linarith only [hlogL]
        have hiL : (0 : ℝ) ≤ 1 / L := by positivity
        have n1 : 0 ≤ (Z + 4) * C₀ * Sbound k lam * X * R * (1 / L) * Real.log L :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
            (by linarith only [hZ]) hC₀.le) hS0) hX0) hR0.le) hiL) hl0
        have n2 : 0 ≤ Sbound k lam * X * R * ς * Real.log L :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hS0 hX0) hR0.le) hς) hl0
        have h2 : X * R / (2 * L) + X * R / (2 * L) = X * R * (1 / L) := by field_simp; ring
        have hXR' := mul_le_mul_of_nonneg_right hXR hiL
        have expand : ((Z + 4) * C₀ + 1) * Sbound k lam * X * R * (ς + 1 / L) * Real.log L =
            (Z + 4) * Real.log L * (C₀ * Sbound k lam * X * R * ς) +
            (Z + 4) * C₀ * Sbound k lam * X * R * (1 / L) * Real.log L +
            Sbound k lam * X * R * ς * Real.log L +
            Sbound k lam * X * R * Real.log L * (1 / L) := by ring
        dsimp only [B]; rw [expand, h2]; linarith only [n1, n2, hXR']

open Classical in
theorem cor147SigmaXd_of_thm144 (hT144 : Thm144SigmaXdStmt) : Cor147SigmaXdStmt := by
  intro θ₂ ζ ι ϱ δ C E ζβ k hδ0 hδ39 hP
  have hP' := hP
  obtain ⟨C₀, hC₀, x₀, hx₀, hmain⟩ := hT144 θ₂ ζ ι ϱ δ C E ζβ k hδ0 hδ39 hP
  obtain ⟨hθ0, hθ1, hθζ, hζ1, hζ56, hι, hϱ1, hϱ2, hC, hE, hζβ, hF, hk, hιk⟩ := hP'
  have hpf := paramHypX_facts hP
  have hA₀ : 0 < A0par C E ζ ζβ ι ϱ k := by linarith [hpf.2.2.1]
  have hA₁ : 0 < (EsParX E (A0par C E ζ ζβ ι ϱ k) + 2 * C + 2) / 2 := by
    have := hpf.2.2.2.1; linarith
  have hB₀ : 0 < B0parX C E ζ ζβ ι ϱ k := by linarith [hpf.2.2.2.2.2.2.2.2.2]
  obtain ⟨x₁, hx₁, h146⟩ := Conjectures.Goldbach.KcShiftLem146FirstCoefficientSizeXV2
    ζ (A0par C E ζ ζβ ι ϱ k) δ ((EsParX E (A0par C E ζ ζβ ι ϱ k) + 2 * C + 2) / 2)
    hζ56 hζ1 hA₀ hδ0 hA₁
  obtain ⟨L₀, hL₀⟩ := ev_bounds (2 * C + E + 6) (C + E / 2 + 1) (39 / 100 : ℝ) θ₂ ζ 1 (4 * (k : ℝ))
    (by positivity) (by norm_num) hθ0 hθζ (by linarith) (by positivity)
  refine ⟨(2 * C + E + 6 + 4) * C₀ + 1, by positivity, max (max x₀ x₁) (Real.exp L₀),
    le_trans hx₀ (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro x hx N hN hNx hnb lam hfam M₁ M₂ hM₁lo hM₂lo hX1 hX2 hNX a b ha hb ua va huav
    β hβ hβs c hc ς hς hςc
  have hxx₀ : x₀ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxx₁ : x₁ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxe : Real.exp L₀ ≤ x := le_trans (le_max_right _ _) hx
  have hx3 : 3 ≤ x := le_trans hx₀ hxx₀
  have hxpos : 0 < x := by linarith
  have hLL₀ : L₀ ≤ Real.log x := by
    rw [← Real.log_exp L₀]; exact Real.log_le_log (Real.exp_pos _) hxe
  obtain ⟨e98, _, eZ, eθ, eexp⟩ := hL₀ (Real.log x) hLL₀
  set L := Real.log x with hLdef
  have hL0 : 0 < L := by linarith
  have hL1 : 1 < L := by linarith
  have hlogL : 1 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hL0]; have := Real.exp_one_lt_d9; linarith
  have hexpL : Real.exp L = x := Real.exp_log hxpos
  have hxd : 1 ≤ x ^ δ := Real.one_le_rpow (by linarith) hδ0.le
  have hx39 : 1 ≤ x ^ (39 / 100 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hM₁r : (1 : ℝ) ≤ M₁ := le_trans hxd hM₁lo
  have hM₂r : (1 : ℝ) ≤ M₂ := le_trans hx39 hM₂lo
  have hM₁1 : 1 ≤ M₁ := by exact_mod_cast hM₁r
  have hM₁x : (M₁ : ℝ) ≤ x := by nlinarith only [hM₁r, hM₂r, hX2]
  have hcop : ∀ a' ∈ AsetX x N k lam, ∀ m : ℕ, (m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ)) →
      Nat.Coprime m a' := by
    intro a' ha' m hm
    apply coprime_of_roughX hfam hB₀ hL1 ha'
    rcases hm with rfl | hgt
    · exact Or.inl rfl
    · right
      have : Real.exp (2 * lam k) ≤ Real.exp (L ^ ζ) := Real.exp_le_exp.mpr (by linarith [hfam.2.1])
      linarith
  set u : ℕ → ℝ := fun a' => if a' ∈ AsetX x N k lam then ua a' else 1 with hudef
  set v : ℕ → ℝ := fun a' => if a' ∈ AsetX x N k lam then va a' else 1 with hvdef
  have huv : ∀ a', 0 < u a' ∧ u a' ≤ v a' ∧ v a' ≤ 5 * x := by
    intro a'; simp only [hudef, hvdef]
    split_ifs with ha'
    · exact huav a' ha'
    · exact ⟨one_pos, le_rfl, by linarith⟩
  have hrew_uv :
      (∑ m ∈ Finset.Ioc a b,
        (if m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ) then
          ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
        (if Nat.Coprime m N.natAbs then (1 : ℂ) else 0) *
        ∑ n ∈ (Finset.Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n N.natAbs),
          β n * (1 / (VmassX x N k lam : ℂ)) *
            ∑ a' ∈ (AsetX x N k lam).filter (fun a' =>
              0 < ((m * n : ℕ) : ℤ) - N ∧ a' ∣ (((m * n : ℕ) : ℤ) - N).toNat ∧
              ua a' ≤ ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ va a'),
              c ((((m * n : ℕ) : ℤ) - N).toNat / a')) =
      (∑ m ∈ Finset.Ioc a b,
        ((if m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ) then
          ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
        (if Nat.Coprime m N.natAbs then (1 : ℂ) else 0)) *
        ∑ n ∈ (Finset.Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n N.natAbs),
          β n * (1 / (VmassX x N k lam : ℂ)) *
            ∑ a' ∈ (AsetX x N k lam).filter (fun a' =>
              0 < ((m * n : ℕ) : ℤ) - N ∧ a' ∣ (((m * n : ℕ) : ℤ) - N).toNat ∧
              u a' ≤ ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ v a'),
              c ((((m * n : ℕ) : ℤ) - N).toNat / a')) := by
    refine Finset.sum_congr rfl fun m _ => congrArg _ (Finset.sum_congr rfl fun n _ =>
      congrArg _ (Finset.sum_congr ?_ fun _ _ => rfl))
    ext a'; simp only [Finset.mem_filter, hudef, hvdef]
    constructor <;> rintro ⟨ha', h1, h2, h3, h4⟩
    · exact ⟨ha', h1, h2, by simp only [ha', ↓reduceIte]; exact h3, by simp only [ha', ↓reduceIte]; exact h4⟩
    · simp only [ha', ↓reduceIte] at h3 h4; exact ⟨ha', h1, h2, h3, h4⟩
  rw [hrew_uv]
  set Z : ℝ := 2 * C + E + 6 with hZ
  have hZ4 : 4 ≤ Z := by rw [hZ]; linarith
  set T : ℝ := L ^ Z with hT
  set ℓ : ℝ := L + 10 with hℓ
  set Λ₀ : ℝ := 2 + Real.log (max 1 (T * ℓ)) with hΛ₀
  have hTL : L ≤ T := by
    rw [hT]; calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
      _ ≤ L ^ Z := Real.rpow_le_rpow_of_exponent_le hL1.le (by linarith)
  have hT4 : 4 ≤ T := by linarith only [hTL, e98]
  have hT0 : 0 < T := by linarith only [hT4]
  have hℓ0 : 0 < ℓ := by rw [hℓ]; linarith only [hL1]
  have hTℓ1 : 1 ≤ T * ℓ := by
    have hℓ1 : 1 ≤ ℓ := by rw [hℓ]; linarith only [hL1]
    nlinarith only [hT4, hℓ1]
  have hlogℓ : Real.log ℓ ≤ 1 + Real.log L := by
    have h2L : ℓ ≤ 2 * L := by rw [hℓ]; linarith
    have := Real.log_le_log hℓ0 h2L
    rw [Real.log_mul (by norm_num) hL0.ne'] at this
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    linarith
  have hΛ₀le : Λ₀ ≤ (Z + 4) * Real.log L := by
    rw [hΛ₀, max_eq_right hTℓ1, Real.log_mul hT0.ne' hℓ0.ne', hT, Real.log_rpow hL0 Z]
    linarith only [hlogℓ, hlogL]
  have hΛ₀L : Λ₀ ≤ L := le_trans hΛ₀le eZ
  have hΛ₀0 : 0 ≤ Λ₀ := by rw [hΛ₀]; linarith [Real.log_nonneg (le_max_left 1 (T * ℓ))]
  have hTx3 : T ≤ x ^ 3 := by
    rw [hT, Real.rpow_def_of_pos hL0, ← hexpL, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hZL : Z * Real.log L ≤ L := le_trans (by linarith only [hlogL]) eZ
    push_cast; linarith only [hZL, hL0]
  have hsqrtT : Real.sqrt T = L ^ (Z / 2) := by
    rw [Real.sqrt_eq_rpow, hT, ← Real.rpow_mul hL0.le]; ring_nf
  have hv0 : ∀ y, 0 ≤ v y := fun y => le_trans (huv y).1.le (huv y).2.1
  have hα : ∀ y, 0 < (⌈u y⌉₊ : ℝ) - 1 / 2 := fun y => by
    have : (1 : ℝ) ≤ ⌈u y⌉₊ := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (huv y).1).ne'
    linarith
  have hβ0 : ∀ y, 0 < (⌊v y⌋₊ : ℝ) + 1 / 2 := fun _ => by positivity
  have hαβ : ∀ y, (⌈u y⌉₊ : ℝ) - 1 / 2 ≤ (⌊v y⌋₊ : ℝ) + 1 / 2 := fun y => by
    have h3 : (⌈u y⌉₊ : ℝ) ≤ (⌊v y⌋₊ : ℝ) + 1 := by
      exact_mod_cast le_trans (Nat.ceil_mono (huv y).2.1) (Nat.ceil_le_floor_add_one (v y))
    linarith
  have hℓαβ : ∀ y, Real.log ((⌊v y⌋₊ : ℝ) + 1 / 2) - Real.log ((⌈u y⌉₊ : ℝ) - 1 / 2) ≤ ℓ := fun y => by
    have hfl : (⌊v y⌋₊ : ℝ) ≤ 5 * x := le_trans (Nat.floor_le (hv0 y)) (huv y).2.2
    have h1 : Real.log ((⌊v y⌋₊ : ℝ) + 1 / 2) ≤ Real.log (6 * x) :=
      Real.log_le_log (hβ0 y) (by linarith)
    rw [Real.log_mul (by norm_num) hxpos.ne'] at h1
    have h6 : Real.log 6 ≤ 5 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num); linarith
    have hc1 : (1 : ℝ) ≤ ⌈u y⌉₊ := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (huv y).1).ne'
    have h2 : Real.log (1 / 2) ≤ Real.log ((⌈u y⌉₊ : ℝ) - 1 / 2) :=
      Real.log_le_log (by norm_num) (by linarith)
    have h3 : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    rw [hℓ]; linarith
  set ν : ℕ → ℂ := fun m =>
    (if m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ) then
      ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
    (if Nat.Coprime m N.natAbs then (1 : ℂ) else 0) with hν
  have hν_le : ∀ m, ‖ν m‖ ≤ 1 := fun m => by
    simp only [hν, norm_mul]
    have h2 : ‖if Nat.Coprime m N.natAbs then (1 : ℂ) else 0‖ ≤ 1 := by split_ifs <;> simp
    exact (mul_le_mul (norm_nu_le _ m) h2 (norm_nonneg _) zero_le_one).trans_eq (mul_one _)
  set Vc : ℂ := 1 / (VmassX x N k lam : ℂ) with hVc
  set F : (ℕ × ℕ) × ℕ → ℂ := fun i => ν i.1.1 * (β i.1.2 * Vc *
    (if 0 < ((i.1.1 * i.1.2 : ℕ) : ℤ) - N ∧ i.2 ∣ (((i.1.1 * i.1.2 : ℕ) : ℤ) - N).toNat
      then c ((((i.1.1 * i.1.2 : ℕ) : ℤ) - N).toNat / i.2) else 0)) with hFdef
  set s := (Finset.Ioc a b ×ˢ (Finset.Ioc M₂ (2 * M₂)).filter
    (fun n => Nat.Coprime n N.natAbs)) ×ˢ AsetX x N k lam with hs
  have hS1 : 1 ≤ Sbound k lam := by
    unfold Sbound
    have h1 : 0 ≤ ∑ i ∈ Finset.Icc 1 k, lam i := Finset.sum_nonneg fun i hi => by
      rw [Finset.mem_Icc] at hi
      exact le_trans (lam_one_pos hfam hB₀ hL1).le (lam_one_le hfam hB₀ hL1 i hi.1 hi.2)
    have h3 : 0 ≤ (∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 :=
      div_nonneg h1 (Real.log_pos (by norm_num)).le
    linarith
  have hLHS := lhs_eq a b M₂ (fun n => Nat.Coprime n N.natAbs) (AsetX x N k lam) ν β c Vc N u v hv0
  refine le_trans (le_of_eq (congrArg norm hLHS)) ?_
  have hB := cor147_t_bound_d (θ₂ := θ₂) (ζ := ζ) (ι := ι) (ϱ := ϱ) (δ := δ) (C := C) (E := E)
    (ζβ := ζβ) (C₀ := C₀) (T := T) (ς := ς) hL1 hC hTx3 hfam hM₁lo hM₂lo hX1 hX2 hNX ha hb hM₁x
    hβ hβs
    (fun α' β' hD hcond h hh => hmain x hxx₀ N hN lam M₁ M₂ a b M₂ (2 * M₂) α' β' hD hcond h hh c hc ς hς hςc)
    (fun u' v' hu' hv' σ hσ0 hσ1 w hw q _ ξ hQex t' ht' =>
      h146 x hxx₁ N hN hNx hnb M₁ hM₁lo hM₁x u' v' hu' hv' σ hσ0 hσ1 w hw q ξ hQex t' ht')
  have hvpos : ∀ i ∈ s, 0 < (fun i : (ℕ × ℕ) × ℕ => i.1.1 * i.1.2) i := by
    rintro ⟨⟨m, n⟩, a'⟩ hi
    simp only [hs, Finset.mem_product, Finset.mem_Ioc, Finset.mem_filter] at hi
    obtain ⟨⟨⟨hm1, _⟩, ⟨⟨hn1, _⟩, _⟩⟩, _⟩ := hi
    dsimp only
    exact Nat.mul_pos (by omega) (by omega)
  have hPW := perron_weighted s (fun i => i.1.1 * i.1.2) (fun i => i.2) F
    (fun y => (⌈u y⌉₊ : ℝ) - 1 / 2) (fun y => (⌊v y⌋₊ : ℝ) + 1 / 2) hα hαβ ℓ hℓ0 hℓαβ
    hvpos (fun i _ => half_ne_sub _ _) (fun i _ => half_ne_add _ _) T
    (C₀ * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) * ς) hT0 hB
  refine le_trans hPW ?_
  have hFbd : ∀ i ∈ s, ‖F i‖ ≤ if Nat.Coprime i.1.1 i.2 ∧
      (i.2 : ℤ) ∣ ((i.1.1 * i.1.2 : ℕ) : ℤ) - N then L ^ C * ‖Vc‖ else 0 := by
    rintro ⟨⟨m, n⟩, a'⟩ hi
    simp only [hs, Finset.mem_product, Finset.mem_Ioc, Finset.mem_filter] at hi
    obtain ⟨⟨⟨_, _⟩, ⟨_, _⟩, _⟩, ha'⟩ := hi
    simp only [hFdef]
    have hW0 : 0 ≤ L ^ C * ‖Vc‖ := by positivity
    by_cases hνm : m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ)
    · by_cases hQ : 0 < ((m * n : ℕ) : ℤ) - N ∧ a' ∣ (((m * n : ℕ) : ℤ) - N).toNat
      · have hdv : (a' : ℤ) ∣ ((m * n : ℕ) : ℤ) - N := by
          have e := Int.toNat_of_nonneg hQ.1.le
          rw [← e]; exact Int.natCast_dvd_natCast.mpr hQ.2
        have hcp : Nat.Coprime m a' ∧ (a' : ℤ) ∣ ((m * n : ℕ) : ℤ) - N := ⟨hcop a' ha' m hνm, hdv⟩
        rw [ite_eq_left_iff.mpr (fun h => absurd hQ h), ite_eq_left_iff.mpr (fun h => absurd hcp h),
          norm_mul (ν m), norm_mul (β n * Vc), norm_mul (β n)]
        calc ‖ν m‖ * (‖β n‖ * ‖Vc‖ * ‖c ((((m * n : ℕ) : ℤ) - N).toNat / a')‖) ≤
            1 * (L ^ C * ‖Vc‖ * 1) := by
              apply mul_le_mul (hν_le m) _ (by positivity) zero_le_one
              apply mul_le_mul (mul_le_mul_of_nonneg_right (hβ n) (norm_nonneg _)) (hc _)
                (norm_nonneg _) (by positivity)
          _ = L ^ C * ‖Vc‖ := by ring
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hQ), mul_zero, mul_zero, norm_zero]
        split_ifs <;> [exact hW0; exact le_rfl]
    · have : ν m = 0 := by simp only [hν, hνm, ↓reduceIte, zero_mul]
      rw [this, zero_mul, norm_zero]; split_ifs <;> [exact hW0; exact le_rfl]
  have hApos : ∀ a' ∈ AsetX x N k lam, 0 < a' := fun a' ha' => by
    have := Finset.mem_Icc.mp (Finset.mem_filter.mp ha').1; omega
  have hErr := err_total M₁ M₂ a b hM₁1 ha hb N
    ((Finset.Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n N.natAbs)) (AsetX x N k lam)
    (Finset.filter_subset _ _) hApos F (L ^ C * ‖Vc‖) (by positivity) hFbd T Λ₀ hT4 hΛ₀0
    (fun y => (⌈u y⌉₊ : ℝ) - 1 / 2) (fun y => (⌊v y⌋₊ : ℝ) + 1 / 2) hα hβ0
  refine le_trans (add_le_add le_rfl hErr) ?_
  exact cor147_err_combine_d hxpos hC₀ hL1 hlogL e98 eexp hM₂lo hfam.2.1 hS1 hς hZ4 hΛ₀le
    hΛ₀L hΛ₀0 hsqrtT rfl (inv_VX_sum_le (N := N) hfam hB₀ hL1)
    (inv_VX_card_le (N := N) hfam hB₀ hL1)

end KcShiftCor147
