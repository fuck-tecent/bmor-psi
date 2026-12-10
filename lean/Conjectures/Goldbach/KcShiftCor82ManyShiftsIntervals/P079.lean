import Mathlib
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P060
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P062
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P040

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.A.Assemble.
Source SHA256 b8d41b9056a6ae14117d0a6a9d5ab63403bff6dadc076246322990e33df55401; Git blob 04ad65505c42d6d69a7ae36f6ab1d32f411567d5.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

/-! Block H-A: the assembly of Theorem 2.3 with weights from the square and the two
propositions on the arcs (owner KSA). Lemmas 3.2, 3.5, 3.6 enter through Prop34h. -/

noncomputable section

open scoped BigOperators
open Finset

namespace KcShiftTII.HA

open KcShiftTII

/-- The cutoff `ψ₁(u) = smoothTransition ((25 - u²)/9)`. -/
noncomputable def cutoff0 (u : ℝ) : ℝ := Real.smoothTransition ((25 - u ^ 2) / 9)

theorem isCutoff_cutoff0 : IsCutoff cutoff0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Real.smoothTransition.contDiff.comp
      (((contDiff_const.sub (contDiff_id.pow 2))).div_const 9)
  · intro u hu
    have h2 : u ^ 2 ≤ 16 := by
      have := sq_abs u
      nlinarith [abs_nonneg u]
    exact Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith)
  · intro u hu
    have h2 : 25 ≤ u ^ 2 := by
      have := sq_abs u
      nlinarith [abs_nonneg u]
    exact Real.smoothTransition.zero_of_nonpos (by
      apply div_nonpos_of_nonpos_of_nonneg <;> linarith)
  · intro u
    simp only [cutoff0, neg_sq]
  · intro u
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma B0par_ge_two {θ₂ ζ ι ϱ δ C E ζβ : ℝ} {k : ℕ} (hP : ParamHyp θ₂ ζ ι ϱ δ C E ζβ k) :
    2 ≤ B0par δ C E ζ ζβ ι ϱ k := by
  obtain ⟨_, _, _, _, _, hι, _, _, _, _, hC, hE, _, hF, hk, hιk⟩ := hP
  have hmin : 0 < min 1 ((1 / 2) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - Fpar C E ζ ζβ)) :=
    lt_min one_pos (by linarith)
  have hA0 : 0 < A0par C E ζ ζβ ι ϱ k := by
    unfold A0par tpar; linarith
  have hkι : 0 ≤ 2 * (k : ℝ) * ι := by positivity
  have h1 : 2 ≤ 12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A0par C E ζ ζβ ι ϱ k + 3) := by
    nlinarith
  unfold B0par
  exact le_trans h1 (le_trans (le_max_left _ _) (le_max_left _ _))

theorem thm23h_assemble (hsq : SquareStmt) (hmaj : Prop33hStmt) (hmin : Prop34hStmt) :
    Thm23hStmt := by
  intro θ₂ ζ ι ϱ δ C E ζβ k hP N hN
  have hP' := hP
  obtain ⟨hθ, hθ2, hθζ, hζ1, _, _, _, _, hδ, hδ2, hC, hE, _, _, hk, _⟩ := hP'
  have hB₀ := B0par_ge_two hP
  obtain ⟨x₁, hx₁, hS⟩ := hsq θ₂ ζ δ C ζβ (B0par δ C E ζ ζβ ι ϱ k) k hθ hθ2 hθζ hζ1 hδ hδ2 hC
    hB₀ hk N hN
  obtain ⟨C3, hC3, x₃, _, h3⟩ := hmaj θ₂ ζ ι ϱ δ C E ζβ k hP bump0 cutoff0 isBump_bump0
    isCutoff_cutoff0 N hN
  obtain ⟨C4, hC4, x₄, _, h4⟩ := hmin θ₂ ζ ι ϱ δ C E ζβ k hP bump0 cutoff0 isBump_bump0
    isCutoff_cutoff0 N hN
  refine ⟨Real.sqrt 5 * Real.sqrt (C3 + C4), by positivity, max x₁ (max x₃ x₄),
    le_trans hx₁ (le_max_left _ _), fun x hx => ?_⟩
  have hx1 : x₁ ≤ x := le_trans (le_max_left _ _) hx
  have hx3 : x₃ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx4 : x₄ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  intro lam M₁ M₂ a b c₂ d₂ α β hD hM h hh c hc
  have hLpos : 0 < Real.log x := Real.log_pos (by linarith)
  set L := Real.log x with hLdef
  set K : ℝ := (C3 + C4) * L ^ (-E) with hK
  have hK0 : 0 ≤ K := by positivity
  have hQ : ∀ j : ℕ, (AY x N k lam (2 ^ j)).Nonempty →
      QY x N k lam bump0 h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j) ≤
        K * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (2 : ℝ) ^ j := by
    intro j hne
    have hY1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have e3 := h3 x hx3 lam M₁ M₂ a b c₂ d₂ α β hD hM h hh (2 ^ j) hY1 hne
    have e4 := h4 x hx4 lam M₁ M₂ a b c₂ d₂ α β hD h hh (2 ^ j) hY1 hne
    set Q := QY x N k lam bump0 h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j)
    set Qm := QmajY x N k lam bump0 cutoff0 (A0par C E ζ ζβ ι ϱ k) h (Finset.Ioc a b)
      (Finset.Ioc c₂ d₂) α β (2 ^ j)
    have h1 : Q ≤ ‖((Q : ℝ) : ℂ)‖ := by rw [Complex.norm_real]; exact le_abs_self Q
    have h2 : ‖((Q : ℝ) : ℂ)‖ ≤ ‖((Q : ℝ) : ℂ) - Qm‖ + ‖Qm‖ := by
      have := norm_add_le (((Q : ℝ) : ℂ) - Qm) Qm
      simpa using this
    push_cast at e3 e4
    have : K * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (2 : ℝ) ^ j =
        C4 * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (2 : ℝ) ^ j * L ^ (-E) +
        C3 * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (2 : ℝ) ^ j * L ^ (-E) := by
      rw [hK]; ring
    rw [this]; linarith
  have hmain := hS x hx1 lam M₁ M₂ a b c₂ d₂ α β hD h hh c hc K hK0 hQ
  refine le_trans hmain (le_of_eq ?_)
  have hsK : Real.sqrt K = Real.sqrt (C3 + C4) * L ^ (-(E / 2)) := by
    rw [hK, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (L ^ (-E)),
      ← Real.rpow_mul hLpos.le]
    congr 2; ring
  rw [hsK]; ring

end KcShiftTII.HA

end
end SourcePart001

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.A.SquareSigma.
Source SHA256 b2c8db4b676bd3e0b4362b73be1d25316cb32d030494f54e202f8bb56c71aef3; Git blob 1646d47b10c9ea4e2da2e47d6438e53753b81788.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart002

/-! Block H-A (v4): the square with the factor `ς(c)` (owner KSA). Same as Square.lean, the
Cauchy step uses the initial-segment means of `|c|²` instead of `|c| ≤ 1`. -/

noncomputable section

open scoped BigOperators
open Finset

namespace KcShiftTII.HA

open KcShiftTII

/-- Cauchy's inequality (3.1) with the factor `ς`. -/
theorem cauchy_scale_sigma (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (h c α β : ℕ → ℂ)
    (a₁ b₁ c₂ d₂ M₁ M₂ : ℕ) (ς : ℝ) (hb : b₁ ≤ 2 * M₁) (hd : d₂ ≤ 2 * M₂)
    (hN : N.natAbs ≤ M₁ * M₂) (Y : ℕ) (hY : 1 ≤ Y)
    (hcQ : ∑ q ∈ Finset.Icc 1 ((5 * M₁ * M₂) / Y), ‖c q‖ ^ 2 ≤
      ς ^ 2 * (((5 * M₁ * M₂ : ℕ) : ℝ) / (Y : ℝ))) :
    ‖∑ q ∈ Finset.Icc 1 (Nat.floor (5 * x)),
        c q * SY x N k lam bump0 h (Finset.Ioc a₁ b₁) (Finset.Ioc c₂ d₂) α β Y q‖ ^ 2 ≤
      ς ^ 2 * ((5 * M₁ * M₂ : ℕ) / (Y : ℝ)) *
        QY x N k lam bump0 h (Finset.Ioc a₁ b₁) (Finset.Ioc c₂ d₂) α β Y := by
  classical
  set Qm := Nat.floor (5 * x)
  set S := fun q => SY x N k lam bump0 h (Finset.Ioc a₁ b₁) (Finset.Ioc c₂ d₂) α β Y q with hSdef
  set T := (Finset.Icc 1 Qm).filter (fun q => q * Y ≤ 5 * M₁ * M₂) with hTdef
  have hvan : ∀ q, ¬ (q * Y ≤ 5 * M₁ * M₂) → S q = 0 := by
    intro q hq
    simp only [hSdef, SY]
    refine Finset.sum_eq_zero (fun a ha => Finset.sum_eq_zero (fun m hm => Finset.sum_eq_zero ?_))
    intro n hn
    exfalso
    rw [Finset.mem_filter] at hn
    have haY : Y ≤ a := by
      simp only [AY, Finset.mem_filter, Finset.mem_Icc] at ha
      exact ha.1.1
    have hm2 : m ≤ 2 * M₁ := le_trans (Finset.mem_Ioc.mp hm).2 hb
    have hn2 : n ≤ 2 * M₂ := le_trans (Finset.mem_Ioc.mp hn.1).2 hd
    have hmn : m * n ≤ 4 * (M₁ * M₂) := by
      calc m * n ≤ (2 * M₁) * (2 * M₂) := Nat.mul_le_mul hm2 hn2
        _ = 4 * (M₁ * M₂) := by ring
    have hNabs : -N ≤ (N.natAbs : ℤ) := by
      rw [Int.natCast_natAbs]; exact neg_le_abs N
    have h1 : ((a * q : ℕ) : ℤ) ≤ ((5 * M₁ * M₂ : ℕ) : ℤ) := by
      have he := hn.2
      push_cast at he ⊢
      have : ((m * n : ℕ) : ℤ) ≤ 4 * ((M₁ : ℤ) * (M₂ : ℤ)) := by exact_mod_cast hmn
      have hN' : ((N.natAbs : ℕ) : ℤ) ≤ (M₁ : ℤ) * (M₂ : ℤ) := by exact_mod_cast hN
      push_cast at this
      nlinarith
    have h2 : q * Y ≤ a * q := by rw [mul_comm q Y]; exact Nat.mul_le_mul_right q haY
    exact hq (le_trans h2 (by exact_mod_cast h1))
  have hsplit : ∑ q ∈ Finset.Icc 1 Qm, c q * S q = ∑ q ∈ T, c q * S q := by
    rw [hTdef, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    split_ifs with h
    · rfl
    · rw [hvan q h, mul_zero]
  have hQ : QY x N k lam bump0 h (Finset.Ioc a₁ b₁) (Finset.Ioc c₂ d₂) α β Y =
      ∑ q ∈ Finset.Icc 1 Qm, ‖S q‖ ^ 2 := rfl
  have hTsub : T ⊆ Finset.Icc 1 Qm := Finset.filter_subset _ _
  have hTsub2 : T ⊆ Finset.Icc 1 ((5 * M₁ * M₂) / Y) := by
    intro q hq
    rw [hTdef, Finset.mem_filter, Finset.mem_Icc] at hq
    rw [Finset.mem_Icc]
    exact ⟨hq.1.1, (Nat.le_div_iff_mul_le (by omega)).mpr hq.2⟩
  have hcT : ∑ q ∈ T, ‖c q‖ ^ 2 ≤ ς ^ 2 * (((5 * M₁ * M₂ : ℕ) : ℝ) / (Y : ℝ)) :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg hTsub2 (fun _ _ _ => by positivity)) hcQ
  have hnorm : ‖∑ q ∈ T, c q * S q‖ ≤ ∑ q ∈ T, ‖c q‖ * ‖S q‖ := by
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun q _ => ?_))
    rw [norm_mul]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq T (fun q => ‖c q‖) (fun q => ‖S q‖)
  have hsub : ∑ q ∈ T, ‖S q‖ ^ 2 ≤ ∑ q ∈ Finset.Icc 1 Qm, ‖S q‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hTsub (fun _ _ _ => by positivity)
  rw [hsplit, hQ]
  have hsum0 : 0 ≤ ∑ q ∈ T, ‖S q‖ ^ 2 := Finset.sum_nonneg (fun _ _ => by positivity)
  calc ‖∑ q ∈ T, c q * S q‖ ^ 2 ≤ (∑ q ∈ T, ‖c q‖ * ‖S q‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ ≤ (∑ q ∈ T, ‖c q‖ ^ 2) * ∑ q ∈ T, ‖S q‖ ^ 2 := hcs
    _ ≤ (ς ^ 2 * (((5 * M₁ * M₂ : ℕ) : ℝ) / (Y : ℝ))) * ∑ q ∈ Finset.Icc 1 Qm, ‖S q‖ ^ 2 :=
        mul_le_mul hcT hsub hsum0 (by positivity)

theorem squareSigma : SquareSigmaStmt := by
  intro θ₂ ζ δ C ζβ B₀ k hθ hθ2 hθζ hζ1 hδ hδ2 hC hB₀ hk N hN
  obtain ⟨x₀, hx₀3, hx₀⟩ := x_large (ζ := ζ) N hθ (by linarith) hθζ hk
  refine ⟨x₀, hx₀3, fun x hx => ?_⟩
  obtain ⟨hxpos, hL20, hLN, _, hLk⟩ := hx₀ x hx
  intro lam M₁ M₂ a₁ b₁ c₂ d₂ α β hdata h hh c hc ς hς hcς K hK hQ
  obtain ⟨hF, hR, _⟩ := hdata
  obtain ⟨_, _, hX1, hX2, haM, hbM, hcM, hdM⟩ := hR
  have hB : 0 < B₀ := by linarith
  have hL1 : 1 < Real.log x := lt_of_lt_of_le (by
    have := Real.add_one_le_exp (20 : ℝ); linarith) hL20
  -- X ≥ |N| + 1
  have hXNr : (N.natAbs : ℝ) + 1 ≤ (M₁ : ℝ) * (M₂ : ℝ) := by
    have := rpow_three_quarters_ge hxpos
    linarith
  have hXN : N.natAbs + 1 ≤ M₁ * M₂ := by exact_mod_cast hXNr
  have h5x : ((5 * M₁ * M₂ : ℕ) : ℝ) ≤ 5 * x := by push_cast; linarith
  have h5xn : 5 * M₁ * M₂ ≤ Nat.floor (5 * x) := Nat.le_floor h5x
  set J := Nat.floor (5 * x) with hJ
  have hmn : ∀ m ∈ Finset.Ioc a₁ b₁, ∀ n ∈ Finset.Ioc c₂ d₂, 1 ≤ ((m * n : ℕ) : ℤ) - N ∧
      ((m * n : ℕ) : ℤ) - N ≤ ((Nat.floor (5 * x) : ℕ) : ℤ) := by
    intro m hm n hn
    obtain ⟨hm1, hm2⟩ := Finset.mem_Ioc.mp hm
    obtain ⟨hn1, hn2⟩ := Finset.mem_Ioc.mp hn
    have hlow : M₁ * M₂ + 1 ≤ m * n := by
      have : (M₁ + 1) * (M₂ + 1) ≤ m * n := Nat.mul_le_mul (by omega) (by omega)
      nlinarith
    have hup : m * n ≤ 4 * (M₁ * M₂) := by
      calc m * n ≤ (2 * M₁) * (2 * M₂) := Nat.mul_le_mul (by omega) (by omega)
        _ = 4 * (M₁ * M₂) := by ring
    have hNabs : -N ≤ (N.natAbs : ℤ) := by rw [Int.natCast_natAbs]; exact neg_le_abs N
    have hNabs' : N ≤ (N.natAbs : ℤ) := by rw [Int.natCast_natAbs]; exact le_abs_self N
    have hlowz : ((M₁ * M₂ + 1 : ℕ) : ℤ) ≤ ((m * n : ℕ) : ℤ) := by exact_mod_cast hlow
    have hupz : ((m * n : ℕ) : ℤ) ≤ ((4 * (M₁ * M₂) : ℕ) : ℤ) := by exact_mod_cast hup
    have hXz : ((N.natAbs + 1 : ℕ) : ℤ) ≤ ((M₁ * M₂ : ℕ) : ℤ) := by exact_mod_cast hXN
    have h5z : ((5 * M₁ * M₂ : ℕ) : ℤ) ≤ ((Nat.floor (5 * x) : ℕ) : ℤ) := by exact_mod_cast h5xn
    push_cast at hlowz hupz hXz h5z ⊢
    constructor <;> linarith [neg_abs_le N, le_abs_self N]
  have hA : ∀ a, InA x N k lam a → a ≤ Nat.floor (5 * x) → 2 ≤ a ∧ a ≤ 2 ^ J := by
    intro a hA' haJ
    refine ⟨?_, le_trans haJ (Nat.lt_two_pow_self).le⟩
    by_contra h2
    have hcard := hA'.2.1
    interval_cases a <;> simp at hcard <;> omega
  rw [sq_decomp x N k lam h c α β _ _ J hmn hA]
  set V := Vmass x N k lam with hV
  have hV0 : 0 ≤ V := Vmass_nonneg x N k lam
  set X : ℝ := (M₁ : ℝ) * (M₂ : ℝ) with hX
  have hX0 : 0 ≤ X := by positivity
  set Bd : ℝ := Real.sqrt 5 * Real.sqrt K * V * X * ς with hBd
  have hBd0 : 0 ≤ Bd := mul_nonneg (by positivity) hς
  have hT : ∀ j ∈ Finset.range J, ‖∑ q ∈ Finset.Icc 1 (Nat.floor (5 * x)),
      c q * SY x N k lam bump0 h (Finset.Ioc a₁ b₁) (Finset.Ioc c₂ d₂) α β (2 ^ j) q‖ ≤
      if (AY x N k lam (2 ^ j)).Nonempty then Bd else 0 := by
    intro j _
    split_ifs with hne
    · have hY1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      have hYle : ((2 ^ j : ℕ) : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
        obtain ⟨a', ha'⟩ := hne
        have h1 := AY_le_exp hF hB hL1 ha'
        have h2 : ((2 ^ j : ℕ) : ℝ) ≤ (a' : ℝ) := by
          exact_mod_cast (AY_facts hF hB hL1 ha').1.1
        have hθ0 : 0 ≤ Real.log x ^ θ₂ := by positivity
        have h3 : 2 * (k : ℝ) * Real.log x ^ θ₂ ≤ Real.log x * (1 / 4) := by nlinarith
        have h4 : Real.exp (2 * (k : ℝ) * Real.log x ^ θ₂) ≤ x ^ (1 / 4 : ℝ) := by
          rw [Real.rpow_def_of_pos hxpos]; exact Real.exp_le_exp.mpr h3
        linarith
      have hQge : x ^ (1 / 2 : ℝ) ≤ ((5 * M₁ * M₂ : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ) := by
        have hYpos' : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
        rw [le_div_iff₀ hYpos']
        have e : x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) = x ^ (3 / 4 : ℝ) := by
          rw [← Real.rpow_add hxpos]; norm_num
        have h0 : 0 ≤ x ^ (1 / 2 : ℝ) := by positivity
        have : x ^ (1 / 2 : ℝ) * ((2 ^ j : ℕ) : ℝ) ≤ x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left hYle h0
        have hMM : (0 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) := by positivity
        push_cast at this ⊢
        have : 5 * (M₁ : ℝ) * (M₂ : ℝ) = 5 * ((M₁ : ℝ) * (M₂ : ℝ)) := by ring
        linarith
      have hcQ := hcς _ hQge
      rw [Nat.floor_div_eq_div] at hcQ
      have hCs := cauchy_scale_sigma x N k lam h c α β a₁ b₁ c₂ d₂ M₁ M₂ ς hbM hdM
        (by omega) (2 ^ j) hY1 hcQ
      have hQj := hQ j hne
      have hYpos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
      have hsq : ‖∑ q ∈ Finset.Icc 1 (Nat.floor (5 * x)),
          c q * SY x N k lam bump0 h (Finset.Ioc a₁ b₁) (Finset.Ioc c₂ d₂) α β (2 ^ j) q‖ ^ 2 ≤
          Bd ^ 2 := by
        refine le_trans hCs ?_
        have hQj' : QY x N k lam bump0 h (Finset.Ioc a₁ b₁) (Finset.Ioc c₂ d₂) α β (2 ^ j) ≤
            K * V ^ 2 * X * ((2 ^ j : ℕ) : ℝ) := by
          push_cast; exact hQj
        calc ς ^ 2 * (((5 * M₁ * M₂ : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ)) *
              QY x N k lam bump0 h (Finset.Ioc a₁ b₁) (Finset.Ioc c₂ d₂) α β (2 ^ j)
            ≤ ς ^ 2 * (((5 * M₁ * M₂ : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ)) *
              (K * V ^ 2 * X * ((2 ^ j : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hQj' (by positivity)
          _ = 5 * K * V ^ 2 * X ^ 2 * ς ^ 2 := by
              rw [hX]; push_cast; field_simp
          _ = Bd ^ 2 := by
              rw [hBd]
              simp only [mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sq_sqrt hK]
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) hBd0 two_ne_zero).mp hsq
    · have : ∀ q, SY x N k lam bump0 h (Finset.Ioc a₁ b₁) (Finset.Ioc c₂ d₂) α β (2 ^ j) q = 0 :=
        fun q => SY_empty' _ _ _ _ _ _ _ _ _ _ _ _ hne
      simp [this]
  have hsum : ‖∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 (Nat.floor (5 * x)),
      c q * SY x N k lam bump0 h (Finset.Ioc a₁ b₁) (Finset.Ioc c₂ d₂) α β (2 ^ j) q‖ ≤
      (((Finset.range J).filter (fun j => (AY x N k lam (2 ^ j)).Nonempty)).card : ℝ) * Bd := by
    refine le_trans (norm_sum_le _ _) (le_trans (Finset.sum_le_sum hT) ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcount := card_scales (N := N) hF hB hL1 hk J
  have hinvV : ‖(1 / (V : ℂ))‖ * V ≤ 1 := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hV0]
    rcases hV0.lt_or_eq with hVp | hVz
    · rw [one_div_mul_cancel hVp.ne']
    · rw [← hVz]; simp
  rw [norm_mul]
  have hcard0 : (0 : ℝ) ≤
      (((Finset.range J).filter (fun j => (AY x N k lam (2 ^ j)).Nonempty)).card : ℝ) :=
    Nat.cast_nonneg _
  have hW : 0 ≤ Real.sqrt 5 * Real.sqrt K * X * ς := mul_nonneg (by positivity) hς
  calc ‖(1 / (V : ℂ))‖ * ‖∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 (Nat.floor (5 * x)),
        c q * SY x N k lam bump0 h (Finset.Ioc a₁ b₁) (Finset.Ioc c₂ d₂) α β (2 ^ j) q‖
      ≤ ‖(1 / (V : ℂ))‖ *
        ((((Finset.range J).filter (fun j => (AY x N k lam (2 ^ j)).Nonempty)).card : ℝ) * Bd) :=
        mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
    _ = (‖(1 / (V : ℂ))‖ * V) *
        ((((Finset.range J).filter (fun j => (AY x N k lam (2 ^ j)).Nonempty)).card : ℝ) *
          (Real.sqrt 5 * Real.sqrt K * X * ς)) := by rw [hBd]; ring
    _ ≤ 1 * ((((Finset.range J).filter (fun j => (AY x N k lam (2 ^ j)).Nonempty)).card : ℝ) *
          (Real.sqrt 5 * Real.sqrt K * X * ς)) :=
        mul_le_mul_of_nonneg_right hinvV (by positivity)
    _ ≤ Sbound k lam * (Real.sqrt 5 * Real.sqrt K * X * ς) := by
        rw [one_mul]; exact mul_le_mul_of_nonneg_right hcount hW
    _ = Real.sqrt 5 * Real.sqrt K * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * ς := by rw [hX]; ring

/- The square reduction uses only the true size of the shifted interval. -/
theorem squareSigma_uniform_geometric : (∀ (θ₂ ζ δ C ζβ B₀ : ℝ) (k : ℕ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 →
    0 < δ → δ ≤ 1 / 2 → 0 < C → 2 ≤ B₀ → 1 ≤ k →
  ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) + 1 ≤ x ^ (3 / 4 : ℝ) →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIData x N k lam B₀ θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
  ∀ h : ℕ → ℂ, (∀ a, ‖h a‖ ≤ 1) → ∀ c : ℕ → ℂ, (∀ u, ‖c u‖ ≤ 1) →
  ∀ ς : ℝ, 0 ≤ ς → (∀ Q : ℝ, x ^ (1 / 2 : ℝ) ≤ Q → ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖c q‖ ^ 2 ≤ ς ^ 2 * Q) →
  ∀ K : ℝ, 0 ≤ K →
    (∀ j : ℕ, (AY x N k lam (2 ^ j)).Nonempty →
      QY x N k lam bump0 h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j) ≤
        K * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (2 : ℝ) ^ j) →
    ‖∑ m ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂,
        α m * β n * Gh x N k lam h c (((m * n : ℕ) : ℤ) - N)‖ ≤
      Real.sqrt 5 * Real.sqrt K * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * ς) := by
  intro θ₂ ζ δ C ζβ B₀ k hθ hθ2 hθζ hζ1 hδ hδ2 hC hB₀ hk
  obtain ⟨x₀, hx₀3, hx₀⟩ := x_large (ζ := ζ) (0 : ℤ) hθ (by linarith) hθζ hk
  refine ⟨x₀, hx₀3, fun x hx N hN hNsize => ?_⟩
  obtain ⟨hxpos, hL20, _hzeroN, _, hLk⟩ := hx₀ x hx
  intro lam M₁ M₂ a₁ b₁ c₂ d₂ α β hdata h hh c hc ς hς hcς K hK hQ
  obtain ⟨hF, hR, _⟩ := hdata
  obtain ⟨_, _, hX1, hX2, haM, hbM, hcM, hdM⟩ := hR
  have hB : 0 < B₀ := by linarith
  have hL1 : 1 < Real.log x := lt_of_lt_of_le (by
    have := Real.add_one_le_exp (20 : ℝ); linarith) hL20
  -- X ≥ |N| + 1
  have hXNr : (N.natAbs : ℝ) + 1 ≤ (M₁ : ℝ) * (M₂ : ℝ) := hNsize.trans hX1
  have hXN : N.natAbs + 1 ≤ M₁ * M₂ := by exact_mod_cast hXNr
  have h5x : ((5 * M₁ * M₂ : ℕ) : ℝ) ≤ 5 * x := by push_cast; linarith
  have h5xn : 5 * M₁ * M₂ ≤ Nat.floor (5 * x) := Nat.le_floor h5x
  set J := Nat.floor (5 * x) with hJ
  have hmn : ∀ m ∈ Finset.Ioc a₁ b₁, ∀ n ∈ Finset.Ioc c₂ d₂, 1 ≤ ((m * n : ℕ) : ℤ) - N ∧
      ((m * n : ℕ) : ℤ) - N ≤ ((Nat.floor (5 * x) : ℕ) : ℤ) := by
    intro m hm n hn
    obtain ⟨hm1, hm2⟩ := Finset.mem_Ioc.mp hm
    obtain ⟨hn1, hn2⟩ := Finset.mem_Ioc.mp hn
    have hlow : M₁ * M₂ + 1 ≤ m * n := by
      have : (M₁ + 1) * (M₂ + 1) ≤ m * n := Nat.mul_le_mul (by omega) (by omega)
      nlinarith
    have hup : m * n ≤ 4 * (M₁ * M₂) := by
      calc m * n ≤ (2 * M₁) * (2 * M₂) := Nat.mul_le_mul (by omega) (by omega)
        _ = 4 * (M₁ * M₂) := by ring
    have hNabs : -N ≤ (N.natAbs : ℤ) := by rw [Int.natCast_natAbs]; exact neg_le_abs N
    have hNabs' : N ≤ (N.natAbs : ℤ) := by rw [Int.natCast_natAbs]; exact le_abs_self N
    have hlowz : ((M₁ * M₂ + 1 : ℕ) : ℤ) ≤ ((m * n : ℕ) : ℤ) := by exact_mod_cast hlow
    have hupz : ((m * n : ℕ) : ℤ) ≤ ((4 * (M₁ * M₂) : ℕ) : ℤ) := by exact_mod_cast hup
    have hXz : ((N.natAbs + 1 : ℕ) : ℤ) ≤ ((M₁ * M₂ : ℕ) : ℤ) := by exact_mod_cast hXN
    have h5z : ((5 * M₁ * M₂ : ℕ) : ℤ) ≤ ((Nat.floor (5 * x) : ℕ) : ℤ) := by exact_mod_cast h5xn
    push_cast at hlowz hupz hXz h5z ⊢
    constructor <;> linarith [neg_abs_le N, le_abs_self N]
  have hA : ∀ a, InA x N k lam a → a ≤ Nat.floor (5 * x) → 2 ≤ a ∧ a ≤ 2 ^ J := by
    intro a hA' haJ
    refine ⟨?_, le_trans haJ (Nat.lt_two_pow_self).le⟩
    by_contra h2
    have hcard := hA'.2.1
    interval_cases a <;> simp at hcard <;> omega
  rw [sq_decomp x N k lam h c α β _ _ J hmn hA]
  set V := Vmass x N k lam with hV
  have hV0 : 0 ≤ V := Vmass_nonneg x N k lam
  set X : ℝ := (M₁ : ℝ) * (M₂ : ℝ) with hX
  have hX0 : 0 ≤ X := by positivity
  set Bd : ℝ := Real.sqrt 5 * Real.sqrt K * V * X * ς with hBd
  have hBd0 : 0 ≤ Bd := mul_nonneg (by positivity) hς
  have hT : ∀ j ∈ Finset.range J, ‖∑ q ∈ Finset.Icc 1 (Nat.floor (5 * x)),
      c q * SY x N k lam bump0 h (Finset.Ioc a₁ b₁) (Finset.Ioc c₂ d₂) α β (2 ^ j) q‖ ≤
      if (AY x N k lam (2 ^ j)).Nonempty then Bd else 0 := by
    intro j _
    split_ifs with hne
    · have hY1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      have hYle : ((2 ^ j : ℕ) : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
        obtain ⟨a', ha'⟩ := hne
        have h1 := AY_le_exp hF hB hL1 ha'
        have h2 : ((2 ^ j : ℕ) : ℝ) ≤ (a' : ℝ) := by
          exact_mod_cast (AY_facts hF hB hL1 ha').1.1
        have hθ0 : 0 ≤ Real.log x ^ θ₂ := by positivity
        have h3 : 2 * (k : ℝ) * Real.log x ^ θ₂ ≤ Real.log x * (1 / 4) := by nlinarith
        have h4 : Real.exp (2 * (k : ℝ) * Real.log x ^ θ₂) ≤ x ^ (1 / 4 : ℝ) := by
          rw [Real.rpow_def_of_pos hxpos]; exact Real.exp_le_exp.mpr h3
        linarith
      have hQge : x ^ (1 / 2 : ℝ) ≤ ((5 * M₁ * M₂ : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ) := by
        have hYpos' : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
        rw [le_div_iff₀ hYpos']
        have e : x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) = x ^ (3 / 4 : ℝ) := by
          rw [← Real.rpow_add hxpos]; norm_num
        have h0 : 0 ≤ x ^ (1 / 2 : ℝ) := by positivity
        have : x ^ (1 / 2 : ℝ) * ((2 ^ j : ℕ) : ℝ) ≤ x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left hYle h0
        have hMM : (0 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) := by positivity
        push_cast at this ⊢
        have : 5 * (M₁ : ℝ) * (M₂ : ℝ) = 5 * ((M₁ : ℝ) * (M₂ : ℝ)) := by ring
        linarith
      have hcQ := hcς _ hQge
      rw [Nat.floor_div_eq_div] at hcQ
      have hCs := cauchy_scale_sigma x N k lam h c α β a₁ b₁ c₂ d₂ M₁ M₂ ς hbM hdM
        (by omega) (2 ^ j) hY1 hcQ
      have hQj := hQ j hne
      have hYpos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
      have hsq : ‖∑ q ∈ Finset.Icc 1 (Nat.floor (5 * x)),
          c q * SY x N k lam bump0 h (Finset.Ioc a₁ b₁) (Finset.Ioc c₂ d₂) α β (2 ^ j) q‖ ^ 2 ≤
          Bd ^ 2 := by
        refine le_trans hCs ?_
        have hQj' : QY x N k lam bump0 h (Finset.Ioc a₁ b₁) (Finset.Ioc c₂ d₂) α β (2 ^ j) ≤
            K * V ^ 2 * X * ((2 ^ j : ℕ) : ℝ) := by
          push_cast; exact hQj
        calc ς ^ 2 * (((5 * M₁ * M₂ : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ)) *
              QY x N k lam bump0 h (Finset.Ioc a₁ b₁) (Finset.Ioc c₂ d₂) α β (2 ^ j)
            ≤ ς ^ 2 * (((5 * M₁ * M₂ : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ)) *
              (K * V ^ 2 * X * ((2 ^ j : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hQj' (by positivity)
          _ = 5 * K * V ^ 2 * X ^ 2 * ς ^ 2 := by
              rw [hX]; push_cast; field_simp
          _ = Bd ^ 2 := by
              rw [hBd]
              simp only [mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sq_sqrt hK]
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) hBd0 two_ne_zero).mp hsq
    · have : ∀ q, SY x N k lam bump0 h (Finset.Ioc a₁ b₁) (Finset.Ioc c₂ d₂) α β (2 ^ j) q = 0 :=
        fun q => SY_empty' _ _ _ _ _ _ _ _ _ _ _ _ hne
      simp [this]
  have hsum : ‖∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 (Nat.floor (5 * x)),
      c q * SY x N k lam bump0 h (Finset.Ioc a₁ b₁) (Finset.Ioc c₂ d₂) α β (2 ^ j) q‖ ≤
      (((Finset.range J).filter (fun j => (AY x N k lam (2 ^ j)).Nonempty)).card : ℝ) * Bd := by
    refine le_trans (norm_sum_le _ _) (le_trans (Finset.sum_le_sum hT) ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcount := card_scales (N := N) hF hB hL1 hk J
  have hinvV : ‖(1 / (V : ℂ))‖ * V ≤ 1 := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hV0]
    rcases hV0.lt_or_eq with hVp | hVz
    · rw [one_div_mul_cancel hVp.ne']
    · rw [← hVz]; simp
  rw [norm_mul]
  have hcard0 : (0 : ℝ) ≤
      (((Finset.range J).filter (fun j => (AY x N k lam (2 ^ j)).Nonempty)).card : ℝ) :=
    Nat.cast_nonneg _
  have hW : 0 ≤ Real.sqrt 5 * Real.sqrt K * X * ς := mul_nonneg (by positivity) hς
  calc ‖(1 / (V : ℂ))‖ * ‖∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 (Nat.floor (5 * x)),
        c q * SY x N k lam bump0 h (Finset.Ioc a₁ b₁) (Finset.Ioc c₂ d₂) α β (2 ^ j) q‖
      ≤ ‖(1 / (V : ℂ))‖ *
        ((((Finset.range J).filter (fun j => (AY x N k lam (2 ^ j)).Nonempty)).card : ℝ) * Bd) :=
        mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
    _ = (‖(1 / (V : ℂ))‖ * V) *
        ((((Finset.range J).filter (fun j => (AY x N k lam (2 ^ j)).Nonempty)).card : ℝ) *
          (Real.sqrt 5 * Real.sqrt K * X * ς)) := by rw [hBd]; ring
    _ ≤ 1 * ((((Finset.range J).filter (fun j => (AY x N k lam (2 ^ j)).Nonempty)).card : ℝ) *
          (Real.sqrt 5 * Real.sqrt K * X * ς)) :=
        mul_le_mul_of_nonneg_right hinvV (by positivity)
    _ ≤ Sbound k lam * (Real.sqrt 5 * Real.sqrt K * X * ς) := by
        rw [one_mul]; exact mul_le_mul_of_nonneg_right hcount hW
    _ = Real.sqrt 5 * Real.sqrt K * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * ς := by rw [hX]; ring

end KcShiftTII.HA

end
end SourcePart002

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.A.Pair.
Source SHA256 5c2349af3468e23f7abd5d51ed0a53b1e18bf76bc639707cb23458e4e8434388; Git blob 30a6464bd98847347250a07fbfa4d07f820c735c.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart003

/-! Block H-A: the pair bounds behind Lemmas 3.2 and 3.5 (owner KSA).
`tau_sq_prog` is Lemma 3.1 (KcShiftLem31DivisorProgression) for divisors of elements of `A`;
`pair_tau_bound` is the counting step of Lemma 3.5(ii) (one residue class modulo `a/g`);
`pair_tau_bound32` is the counting step of Lemma 3.2 (one residue class modulo `a`). -/

noncomputable section

open scoped BigOperators
open Finset

namespace KcShiftTII.HA

open KcShiftTII

/-- Lemma 3.1 for divisors `ℓ` of squarefree `a` with `k` prime factors. -/
lemma tau_sq_prog : ∃ C₃₁ : ℝ, 0 < C₃₁ ∧ ∀ T : ℕ, 3 ≤ T → ∀ a k ℓ : ℕ, Squarefree a →
    a.primeFactors.card = k → ℓ ∣ a → 1 ≤ ℓ → (ℓ : ℝ) ≤ (T : ℝ) ^ (1 / 8 : ℝ) → ∀ u₀ : ℤ,
    ∑ u ∈ (Finset.Icc 1 T).filter (fun u : ℕ => (u : ℤ) % (ℓ : ℤ) = u₀ % (ℓ : ℤ)),
        ((u.divisors.card : ℝ) ^ 2) ≤
      C₃₁ * (8 : ℝ) ^ k * ((T : ℝ) / (ℓ : ℝ)) * Real.log (T : ℝ) ^ 3 := by
  obtain ⟨C, hC, hmain⟩ := Conjectures.Goldbach.KcShiftLem31DivisorProgression
  refine ⟨C, hC, fun T hT a k ℓ hsq hcard hℓ hℓ1 hℓT u₀ => ?_⟩
  have hT3 : (3 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have h := hmain (T : ℝ) hT3 ℓ hℓ1 hℓT u₀
  rw [Nat.floor_natCast] at h
  refine le_trans h ?_
  have h4 := tau4_le_of_sqf hsq hcard hℓ
  have hlog : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by linarith)
  have hpos : 0 ≤ (T : ℝ) / (ℓ : ℝ) * Real.log (T : ℝ) ^ 3 := by positivity
  calc C * (∑ d₁ ∈ ℓ.divisors, ∑ d₂ ∈ (ℓ / d₁).divisors,
        (((ℓ / (d₁ * d₂)).divisors).card : ℝ)) * ((T : ℝ) / (ℓ : ℝ)) * Real.log (T : ℝ) ^ 3
      = C * (∑ d₁ ∈ ℓ.divisors, ∑ d₂ ∈ (ℓ / d₁).divisors,
        (((ℓ / (d₁ * d₂)).divisors).card : ℝ)) * ((T : ℝ) / (ℓ : ℝ) * Real.log (T : ℝ) ^ 3) := by
        ring
    _ ≤ C * (8 : ℝ) ^ k * ((T : ℝ) / (ℓ : ℝ) * Real.log (T : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hC.le) hpos
    _ = _ := by ring

lemma emod_eq_of_dvd_sub {u u₀ m : ℤ} (h : m ∣ u - u₀) : u % m = u₀ % m :=
  Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h)

/-- The counting step of Lemma 3.5(ii): `b u - a l = t N` with `u, l ≤ T`. -/
lemma pair_tau_bound {C₃₁ : ℝ} (hC : 0 < C₃₁)
    (h31 : ∀ T : ℕ, 3 ≤ T → ∀ a k ℓ : ℕ, Squarefree a →
      a.primeFactors.card = k → ℓ ∣ a → 1 ≤ ℓ → (ℓ : ℝ) ≤ (T : ℝ) ^ (1 / 8 : ℝ) → ∀ u₀ : ℤ,
      ∑ u ∈ (Finset.Icc 1 T).filter (fun u : ℕ => (u : ℤ) % (ℓ : ℤ) = u₀ % (ℓ : ℤ)),
          ((u.divisors.card : ℝ) ^ 2) ≤
        C₃₁ * (8 : ℝ) ^ k * ((T : ℝ) / (ℓ : ℝ)) * Real.log (T : ℝ) ^ 3)
    (T : ℕ) (hT : 3 ≤ T) (a b k : ℕ) (hasq : Squarefree a) (hacard : a.primeFactors.card = k)
    (hbsq : Squarefree b) (hbcard : b.primeFactors.card = k)
    (haT : (a : ℝ) ≤ (T : ℝ) ^ (1 / 8 : ℝ)) (hbT : (b : ℝ) ≤ (T : ℝ) ^ (1 / 8 : ℝ))
    (t N : ℤ) :
    ∑ u ∈ Finset.Icc 1 T, ∑ l ∈ Finset.Icc 1 T,
        (if (b : ℤ) * (u : ℤ) - (a : ℤ) * (l : ℤ) = t * N then
          (u.divisors.card : ℝ) * (l.divisors.card : ℝ) else 0) ≤
      C₃₁ * (8 : ℝ) ^ k * (T : ℝ) * Real.log (T : ℝ) ^ 3 * (Nat.gcd a b : ℝ) *
        ((1 / (a : ℝ) + 1 / (b : ℝ)) / 2) := by
  classical
  set P : ℕ → ℕ → Prop := fun u l => (b : ℤ) * (u : ℤ) - (a : ℤ) * (l : ℤ) = t * N with hP
  have ha0 : a ≠ 0 := hasq.ne_zero
  have hb0 : b ≠ 0 := hbsq.ne_zero
  have hT3 : (3 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hlog : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by linarith)
  have hRHS : 0 ≤ C₃₁ * (8 : ℝ) ^ k * (T : ℝ) * Real.log (T : ℝ) ^ 3 * (Nat.gcd a b : ℝ) *
      ((1 / (a : ℝ) + 1 / (b : ℝ)) / 2) := by positivity
  by_cases hex : ∃ u₀ ∈ Finset.Icc 1 T, ∃ l₀ ∈ Finset.Icc 1 T, P u₀ l₀
  swap
  · push_neg at hex
    have : ∀ u ∈ Finset.Icc 1 T, ∀ l ∈ Finset.Icc 1 T,
        (if P u l then (u.divisors.card : ℝ) * (l.divisors.card : ℝ) else 0) = 0 :=
      fun u hu l hl => if_neg (hex u hu l hl)
    rw [Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun l hl => this u hu l hl]
    exact hRHS
  obtain ⟨u₀, hu₀, l₀, hl₀, hP₀⟩ := hex
  set g := Nat.gcd a b with hg
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha0)
  set a₀ := a / g with ha₀
  set b₀ := b / g with hb₀
  have hga : a = g * a₀ := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)).symm
  have hgb : b = g * b₀ := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)).symm
  have hcop : Nat.Coprime a₀ b₀ := Nat.coprime_div_gcd_div_gcd hgpos
  have ha₀1 : 1 ≤ a₀ := by
    rcases Nat.eq_zero_or_pos a₀ with h | h
    · exfalso; apply ha0; rw [hga, h, mul_zero]
    · exact h
  have hb₀1 : 1 ≤ b₀ := by
    rcases Nat.eq_zero_or_pos b₀ with h | h
    · exfalso; apply hb0; rw [hgb, h, mul_zero]
    · exact h
  have hcopZ : IsCoprime (a₀ : ℤ) (b₀ : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  set S₁ := (Finset.Icc 1 T).filter (fun u : ℕ => (u : ℤ) % (a₀ : ℤ) = (u₀ : ℤ) % (a₀ : ℤ))
  set S₂ := (Finset.Icc 1 T).filter (fun l : ℕ => (l : ℤ) % (b₀ : ℤ) = (l₀ : ℤ) % (b₀ : ℤ))
  have hrel : ∀ u l, P u l → (b₀ : ℤ) * ((u : ℤ) - u₀) = (a₀ : ℤ) * ((l : ℤ) - l₀) := by
    intro u l hPul
    have h1 : (b : ℤ) * (u : ℤ) - (a : ℤ) * (l : ℤ) = (b : ℤ) * (u₀ : ℤ) - (a : ℤ) * (l₀ : ℤ) := by
      rw [hPul, hP₀]
    rw [hga, hgb] at h1
    push_cast at h1
    have hg' : (g : ℤ) ≠ 0 := by exact_mod_cast hgpos.ne'
    have : (g : ℤ) * ((b₀ : ℤ) * ((u : ℤ) - u₀)) = (g : ℤ) * ((a₀ : ℤ) * ((l : ℤ) - l₀)) := by
      linear_combination h1
    exact mul_left_cancel₀ hg' this
  have hS : ∀ u ∈ Finset.Icc 1 T, ∀ l ∈ Finset.Icc 1 T, P u l → u ∈ S₁ ∧ l ∈ S₂ := by
    intro u hu l hl hPul
    have hr := hrel u l hPul
    refine ⟨Finset.mem_filter.mpr ⟨hu, emod_eq_of_dvd_sub ?_⟩,
      Finset.mem_filter.mpr ⟨hl, emod_eq_of_dvd_sub ?_⟩⟩
    · have : (a₀ : ℤ) ∣ (b₀ : ℤ) * ((u : ℤ) - u₀) := ⟨(l : ℤ) - l₀, hr⟩
      exact hcopZ.dvd_of_dvd_mul_left this
    · have : (b₀ : ℤ) ∣ (a₀ : ℤ) * ((l : ℤ) - l₀) := ⟨(u : ℤ) - u₀, hr.symm⟩
      exact hcopZ.symm.dvd_of_dvd_mul_left this
  have h1 : ∀ u ∈ Finset.Icc 1 T, ∀ l ∈ Finset.Icc 1 T, ∀ l' ∈ Finset.Icc 1 T,
      P u l → P u l' → l = l' := by
    intro u _ l _ l' _ h h'
    have : (a : ℤ) * (l : ℤ) = (a : ℤ) * (l' : ℤ) := by
      simp only [hP] at h h'; linarith
    have ha' : (a : ℤ) ≠ 0 := by exact_mod_cast ha0
    exact_mod_cast mul_left_cancel₀ ha' this
  have h2 : ∀ u ∈ Finset.Icc 1 T, ∀ u' ∈ Finset.Icc 1 T, ∀ l ∈ Finset.Icc 1 T,
      P u l → P u' l → u = u' := by
    intro u _ u' _ l _ h h'
    have : (b : ℤ) * (u : ℤ) = (b : ℤ) * (u' : ℤ) := by
      simp only [hP] at h h'; linarith
    have hb' : (b : ℤ) ≠ 0 := by exact_mod_cast hb0
    exact_mod_cast mul_left_cancel₀ hb' this
  have hG := sum_graph_le (Finset.Icc 1 T) P S₁ S₂ (fun u => (u.divisors.card : ℝ))
    (fun u => Nat.cast_nonneg _) hS h1 h2
  refine le_trans hG ?_
  have ha₀a : a₀ ∣ a := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left a b)
  have hb₀b : b₀ ∣ b := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right a b)
  have ha₀T : (a₀ : ℝ) ≤ (T : ℝ) ^ (1 / 8 : ℝ) :=
    le_trans (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) ha₀a) haT
  have hb₀T : (b₀ : ℝ) ≤ (T : ℝ) ^ (1 / 8 : ℝ) :=
    le_trans (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) hb₀b) hbT
  have hs1 := h31 T hT a k a₀ hasq hacard ha₀a ha₀1 ha₀T (u₀ : ℤ)
  have hs2 := h31 T hT b k b₀ hbsq hbcard hb₀b hb₀1 hb₀T (l₀ : ℤ)
  have ha₀R : (a₀ : ℝ) = (a : ℝ) / (g : ℝ) := by
    rw [hga]; push_cast; field_simp
  have hb₀R : (b₀ : ℝ) = (b : ℝ) / (g : ℝ) := by
    rw [hgb]; push_cast; field_simp
  have haR : (0 : ℝ) < a := by exact_mod_cast Nat.pos_of_ne_zero ha0
  have hbR : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero hb0
  have hgR : (0 : ℝ) < g := by exact_mod_cast hgpos
  have e1 : (T : ℝ) / (a₀ : ℝ) = (T : ℝ) * (g : ℝ) * (1 / (a : ℝ)) := by
    rw [ha₀R]; field_simp
  have e2 : (T : ℝ) / (b₀ : ℝ) = (T : ℝ) * (g : ℝ) * (1 / (b : ℝ)) := by
    rw [hb₀R]; field_simp
  rw [e1] at hs1
  rw [e2] at hs2
  have : (∑ u ∈ S₁, ((u.divisors.card : ℝ)) ^ 2 + ∑ l ∈ S₂, ((l.divisors.card : ℝ)) ^ 2) / 2 ≤
      (C₃₁ * 8 ^ k * ((T : ℝ) * (g : ℝ) * (1 / (a : ℝ))) * Real.log (T : ℝ) ^ 3 +
        C₃₁ * 8 ^ k * ((T : ℝ) * (g : ℝ) * (1 / (b : ℝ))) * Real.log (T : ℝ) ^ 3) / 2 := by
    exact div_le_div_of_nonneg_right (add_le_add hs1 hs2) (by norm_num)
  refine le_trans this (le_of_eq ?_)
  ring

/-- The counting step of Lemma 3.2: `(u - N)/a = (l - N)/b` a positive integer. -/
lemma pair_tau_bound32 {C₃₁ : ℝ} (hC : 0 < C₃₁)
    (h31 : ∀ T : ℕ, 3 ≤ T → ∀ a k ℓ : ℕ, Squarefree a →
      a.primeFactors.card = k → ℓ ∣ a → 1 ≤ ℓ → (ℓ : ℝ) ≤ (T : ℝ) ^ (1 / 8 : ℝ) → ∀ u₀ : ℤ,
      ∑ u ∈ (Finset.Icc 1 T).filter (fun u : ℕ => (u : ℤ) % (ℓ : ℤ) = u₀ % (ℓ : ℤ)),
          ((u.divisors.card : ℝ) ^ 2) ≤
        C₃₁ * (8 : ℝ) ^ k * ((T : ℝ) / (ℓ : ℝ)) * Real.log (T : ℝ) ^ 3)
    (T : ℕ) (hT : 3 ≤ T) (a b k : ℕ) (hasq : Squarefree a) (hacard : a.primeFactors.card = k)
    (hbsq : Squarefree b) (hbcard : b.primeFactors.card = k)
    (haT : (a : ℝ) ≤ (T : ℝ) ^ (1 / 8 : ℝ)) (hbT : (b : ℝ) ≤ (T : ℝ) ^ (1 / 8 : ℝ))
    (N : ℤ) :
    ∑ u ∈ Finset.Icc 1 T, ∑ l ∈ Finset.Icc 1 T,
        (if 0 < (u : ℤ) - N ∧ (a : ℤ) ∣ (u : ℤ) - N ∧ (b : ℤ) ∣ (l : ℤ) - N ∧
            ((u : ℤ) - N) / (a : ℤ) = ((l : ℤ) - N) / (b : ℤ) then
          (u.divisors.card : ℝ) * (l.divisors.card : ℝ) else 0) ≤
      C₃₁ * (8 : ℝ) ^ k * (T : ℝ) * Real.log (T : ℝ) ^ 3 *
        ((1 / (a : ℝ) + 1 / (b : ℝ)) / 2) := by
  classical
  set P : ℕ → ℕ → Prop := fun u l => 0 < (u : ℤ) - N ∧ (a : ℤ) ∣ (u : ℤ) - N ∧
    (b : ℤ) ∣ (l : ℤ) - N ∧ ((u : ℤ) - N) / (a : ℤ) = ((l : ℤ) - N) / (b : ℤ) with hP
  have ha0 : a ≠ 0 := hasq.ne_zero
  have hb0 : b ≠ 0 := hbsq.ne_zero
  set S₁ := (Finset.Icc 1 T).filter (fun u : ℕ => (u : ℤ) % (a : ℤ) = N % (a : ℤ))
  set S₂ := (Finset.Icc 1 T).filter (fun l : ℕ => (l : ℤ) % (b : ℤ) = N % (b : ℤ))
  have hS : ∀ u ∈ Finset.Icc 1 T, ∀ l ∈ Finset.Icc 1 T, P u l → u ∈ S₁ ∧ l ∈ S₂ := by
    intro u hu l hl hPul
    exact ⟨Finset.mem_filter.mpr ⟨hu, emod_eq_of_dvd_sub hPul.2.1⟩,
      Finset.mem_filter.mpr ⟨hl, emod_eq_of_dvd_sub hPul.2.2.1⟩⟩
  have h1 : ∀ u ∈ Finset.Icc 1 T, ∀ l ∈ Finset.Icc 1 T, ∀ l' ∈ Finset.Icc 1 T,
      P u l → P u l' → l = l' := by
    intro u _ l _ l' _ h h'
    have e : ((l : ℤ) - N) / (b : ℤ) = ((l' : ℤ) - N) / (b : ℤ) := by rw [← h.2.2.2, h'.2.2.2]
    have e1 := Int.ediv_mul_cancel h.2.2.1
    have e2 := Int.ediv_mul_cancel h'.2.2.1
    have : (l : ℤ) - N = (l' : ℤ) - N := by rw [← e1, ← e2, e]
    exact_mod_cast (sub_left_inj.mp this)
  have h2 : ∀ u ∈ Finset.Icc 1 T, ∀ u' ∈ Finset.Icc 1 T, ∀ l ∈ Finset.Icc 1 T,
      P u l → P u' l → u = u' := by
    intro u _ u' _ l _ h h'
    have e : ((u : ℤ) - N) / (a : ℤ) = ((u' : ℤ) - N) / (a : ℤ) := by rw [h.2.2.2, h'.2.2.2]
    have e1 := Int.ediv_mul_cancel h.2.1
    have e2 := Int.ediv_mul_cancel h'.2.1
    have : (u : ℤ) - N = (u' : ℤ) - N := by rw [← e1, ← e2, e]
    exact_mod_cast (sub_left_inj.mp this)
  have hG := sum_graph_le (Finset.Icc 1 T) P S₁ S₂ (fun u => (u.divisors.card : ℝ))
    (fun u => Nat.cast_nonneg _) hS h1 h2
  refine le_trans hG ?_
  have hs1 := h31 T hT a k a hasq hacard dvd_rfl (Nat.pos_of_ne_zero ha0) haT N
  have hs2 := h31 T hT b k b hbsq hbcard dvd_rfl (Nat.pos_of_ne_zero hb0) hbT N
  have : (∑ u ∈ S₁, ((u.divisors.card : ℝ)) ^ 2 + ∑ l ∈ S₂, ((l.divisors.card : ℝ)) ^ 2) / 2 ≤
      (C₃₁ * 8 ^ k * ((T : ℝ) / (a : ℝ)) * Real.log (T : ℝ) ^ 3 +
        C₃₁ * 8 ^ k * ((T : ℝ) / (b : ℝ)) * Real.log (T : ℝ) ^ 3) / 2 :=
    div_le_div_of_nonneg_right (add_le_add hs1 hs2) (by norm_num)
  refine le_trans this (le_of_eq ?_)
  ring

end KcShiftTII.HA

end
end SourcePart003

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Red.PairAD.
Source SHA256 01dfaacd6745f48be7f7f5fd812660d95f6629d910e23347431cc4a48034ff31; Git blob 872efa3eda4f8f295b4837294dfa655226c0091d.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart004

/-!
# Interpolation for one scale `D` (Lemma 5.2 summed over the fibres)

`|pairA| ≤ (κ Σ_g ‖f_g‖²)^(1 - 1/(2R)) (2^23 R D Y s² ‖T_R‖)^(1/(2R))`, from `lem52_finset` in
each fibre, the interaction count `interaction_card_le` and Hölder's inequality over the
fibres (`holder_sum_rpow` of KcThm26.MinRed).  The moment `T_R` of the Defs is
`κ Σ_g Σ_v ‖A^R u_v‖²` with `u_v` the indicator of the states at the position `v`.
-/

namespace KcShiftTII
namespace C2Red

open Finset KcThm26.MinRed Classical

variable {σ : Type} [DecidableEq σ]

/-- The diagonal block of `A^(2R)` at a set of states is a squared norm. -/
lemma block_eq_normSq (S : Finset σ) (K : σ → σ → ℂ)
    (hK : ∀ u ∈ S, ∀ u' ∈ S, K u' u = star (K u u')) (R : ℕ) (P : Finset σ) (hP : P ⊆ S) :
    (∑ u ∈ P, ∑ u' ∈ P, matPow S K (2 * R) u u') =
      ((∑ w ∈ S, ‖∑ u' ∈ P, matPow S K R w u'‖ ^ 2 : ℝ) : ℂ) := by
  classical
  let fv : σ → ℂ := fun u => if u ∈ P then 1 else 0
  have h := hermitian_normSq_applyK_eq S K hK 1 R fv
  simp only [one_mul, Complex.ofReal_one] at h
  have e1 : ∀ w, (∑ u' ∈ S, matPow S K R w u' * fv u') = ∑ u' ∈ P, matPow S K R w u' := by
    intro w
    simp only [fv, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hP]
  simp only [e1] at h
  rw [h]
  have hsub : ∀ (F : σ → ℂ), (∑ u ∈ S, if u ∈ P then F u else 0) = ∑ u ∈ P, F u := by
    intro F
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hP]
  have e2 : ∀ u u', star (fv u) * matPow S K (2 * R) u u' * fv u' =
      if u ∈ P then (if u' ∈ P then matPow S K (2 * R) u u' else 0) else 0 := by
    intro u u'
    by_cases hu : u ∈ P <;> by_cases hu' : u' ∈ P <;> simp [fv, hu, hu']
  simp only [e2]
  rw [← hsub]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  split_ifs
  · rw [hsub]
  · simp

/-- The states of a fibre at a given position. -/
lemma stateSet_filter_pos {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {J D Y M₁ M₂ g : ℕ}
    (v : ℕ × ℕ) (hv : v ∈ (boxD D Y M₁ M₂).filter (inFiber N g)) :
    (stateSet x N k lam J D Y M₁ M₂ g).filter (fun u => u.1 = v) =
      (v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard x N k lam (J + 1) c)).image
        (fun c => (v, c)) := by
  classical
  ext u
  simp only [Finset.mem_filter, Finset.mem_image, stateSet, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨v', hv', c, hc, rfl⟩, rfl⟩
    exact ⟨c, hc, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨⟨v, Finset.mem_filter.mp hv, c, hc, rfl⟩, rfl⟩

lemma Apow_eq_matPow {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {η ψ : ℝ → ℝ} {A₀ : ℝ}
    {h : ℕ → ℂ} {J D Y M₁ M₂ g : ℕ} (m : ℕ) :
    Apow x N k lam η ψ A₀ h J D Y M₁ M₂ g m =
      matPow (stateSet x N k lam J D Y M₁ M₂ g) (KA x N k lam η ψ A₀ h J D Y g) m := by
  rw [matPow_eq_natRec]; rfl

/-- `T_R` is real: `T_R = κ Σ_g Σ_v Q_{g,v}` with `Q_{g,v} = Σ_w ‖A^R u_v‖²`. -/
lemma TR_eq_real {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {η ψ : ℝ → ℝ} {A₀ : ℝ}
    {h : ℕ → ℂ} {J R D Y M₁ M₂ : ℕ} (hψ_even : ∀ u, ψ (-u) = ψ u) :
    TR x N k lam η ψ A₀ h J R D Y M₁ M₂ =
      ((∑ g ∈ Finset.range N.natAbs, ∑ v ∈ (boxD D Y M₁ M₂).filter (inFiber N g),
        kappaJ x N k lam J * ∑ w ∈ stateSet x N k lam J D Y M₁ M₂ g,
          ‖∑ u' ∈ (stateSet x N k lam J D Y M₁ M₂ g).filter (fun u => u.1 = v),
            matPow (stateSet x N k lam J D Y M₁ M₂ g) (KA x N k lam η ψ A₀ h J D Y g) R w u'‖ ^ 2
        : ℝ) : ℂ) := by
  classical
  unfold TR
  push_cast
  refine Finset.sum_congr rfl (fun g _ => Finset.sum_congr rfl (fun v hv => ?_))
  congr 1
  set S := stateSet x N k lam J D Y M₁ M₂ g
  set K := KA x N k lam η ψ A₀ h J D Y g
  have hK : ∀ u ∈ S, ∀ u' ∈ S, K u' u = star (K u u') :=
    fun u _ u' _ => KA_herm hψ_even u u'
  have hP : S.filter (fun u => u.1 = v) ⊆ S := Finset.filter_subset _ _
  have hb := block_eq_normSq S K hK R _ hP
  push_cast at hb
  rw [← hb, stateSet_filter_pos v hv]
  have hinj : Set.InjOn (fun c : ℕ => (v, c))
      (v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard x N k lam (J + 1) c)) :=
    fun a _ b _ hab => (Prod.mk.inj hab).2
  rw [Finset.sum_image hinj]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Finset.sum_image hinj]
  refine Finset.sum_congr rfl (fun c' _ => ?_)
  rw [Apow_eq_matPow]

/-- Lemma 5.2 for one scale, summed over the fibres. -/
theorem pairA_le (h51 : Lem51Stmt) (h52 : Lem52Stmt) {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}
    {η ψ : ℝ → ℝ} {A₀ : ℝ} {h : ℕ → ℂ} {J R D Y M₁ M₂ : ℕ}
    (f : (ℕ × ℕ) × ℕ → ℂ) (s : ℝ) (hκ : 0 ≤ kappaJ x N k lam J) (hs0 : 0 ≤ s)
    (hs : ∀ u, ‖f u‖ ≤ s) (hψ : IsCutoff ψ) (hD : 1 ≤ D) (hY : 1 ≤ Y) (hM : 1 ≤ M₁)
    (hR : 1 ≤ R) (hN : N ≠ 0)
    (huniq : ∀ g, ∀ u ∈ stateSet x N k lam J D Y M₁ M₂ g, f u ≠ 0 →
      ∀ u' ∈ stateSet x N k lam J D Y M₁ M₂ g, u'.1 = u.1 → u' = u) :
    ‖∑ g ∈ Finset.range N.natAbs, (kappaJ x N k lam J : ℂ) *
        ∑ u ∈ stateSet x N k lam J D Y M₁ M₂ g, ∑ u' ∈ stateSet x N k lam J D Y M₁ M₂ g,
          star (f u) * KA x N k lam η ψ A₀ h J D Y g u u' * f u'‖ ≤
      (kappaJ x N k lam J * ∑ g ∈ Finset.range N.natAbs,
          ∑ u ∈ stateSet x N k lam J D Y M₁ M₂ g, ‖f u‖ ^ 2) ^ (1 - 1 / (2 * (R : ℝ))) *
        (2 ^ 23 * (R : ℝ) * ((D * Y : ℕ) : ℝ) * s ^ 2 *
          ‖TR x N k lam η ψ A₀ h J R D Y M₁ M₂‖) ^ (1 / (2 * (R : ℝ))) := by
  classical
  have hψ_even : ∀ u, ψ (-u) = ψ u := hψ.2.2.2.1
  set κ := kappaJ x N k lam J
  set θ : ℝ := 1 / (2 * (R : ℝ)) with hθ
  set Kc : ℝ := 2 ^ 23 * (R : ℝ) * ((D * Y : ℕ) : ℝ) with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  let S := fun g => stateSet x N k lam J D Y M₁ M₂ g
  let K := fun g => KA x N k lam η ψ A₀ h J D Y g
  let Ss := fun g => (S g).filter (fun u => f u ≠ 0)
  let n := fun g => ∑ u ∈ S g, ‖f u‖ ^ 2
  let T := fun g => ∑ u ∈ Ss g, ∑ w ∈ S g, ‖matPow (S g) (K g) R w u‖ ^ 2
  have hn0 : ∀ g, 0 ≤ n g := fun g => Finset.sum_nonneg (fun _ _ => by positivity)
  have hT0 : ∀ g, 0 ≤ T g := fun g => Finset.sum_nonneg (fun _ _ =>
    Finset.sum_nonneg (fun _ _ => by positivity))
  have hfib : ∀ g, ‖∑ u ∈ S g, ∑ u' ∈ S g, star (f u) * K g u u' * f u'‖ ≤
      n g ^ (1 - θ) * (Kc * s ^ 2 * T g) ^ θ := by
    intro g
    have hherm : ∀ u ∈ S g, ∀ u' ∈ S g, K g u' u = star (K g u u') :=
      fun u _ u' _ => KA_herm hψ_even u u'
    have hSS : Ss g ⊆ S g := Finset.filter_subset _ _
    have hinj : ∀ u ∈ Ss g, ∀ u' ∈ Ss g, u.1 = u'.1 → u = u' := by
      intro u hu u' hu' he
      have hu1 := Finset.mem_filter.mp hu
      have hu2 := Finset.mem_filter.mp hu'
      exact (huniq g u hu1.1 hu1.2 u' hu2.1 he.symm).symm
    have hcnt := interaction_card_le (R := R) h51 hψ hD hY hM hR hN hherm (Ss g) hSS hinj
    let fg : (ℕ × ℕ) × ℕ → ℂ := fun u => if u ∈ Ss g then f u else 0
    have hf0 : ∀ u, u ∉ Ss g → fg u = 0 := fun u hu => by simp [fg, hu]
    have hfgs : ∀ u, ‖fg u‖ ≤ s := fun u => by
      by_cases hu : u ∈ Ss g
      · simp only [fg, hu, if_true]; exact hs u
      · simp only [fg, hu, if_false, norm_zero]; exact hs0
    have hfg : ∀ u ∈ S g, fg u = f u := by
      intro u hu
      by_cases hne : f u = 0
      · simp [fg, hne]
      · simp [fg, Ss, hu, hne]
    have key := lem52_finset h52 (S g) (K g) hherm R hR (Ss g) hSS fg hf0 s hs0 hfgs Kc hcnt
    have e1 : (∑ u ∈ S g, ∑ u' ∈ S g, star (fg u) * K g u u' * fg u') =
        ∑ u ∈ S g, ∑ u' ∈ S g, star (f u) * K g u u' * f u' :=
      Finset.sum_congr rfl (fun u hu => Finset.sum_congr rfl (fun u' hu' => by
        rw [hfg u hu, hfg u' hu']))
    have e2 : (∑ u ∈ S g, ‖fg u‖ ^ 2) = n g :=
      Finset.sum_congr rfl (fun u hu => by rw [hfg u hu])
    rw [e1, e2] at key
    exact key
  -- the moment
  have hTR : (∑ g ∈ Finset.range N.natAbs, κ * T g) ≤ ‖TR x N k lam η ψ A₀ h J R D Y M₁ M₂‖ := by
    rw [TR_eq_real hψ_even, Complex.norm_real, Real.norm_eq_abs]
    refine le_trans ?_ (le_abs_self _)
    refine Finset.sum_le_sum (fun g _ => ?_)
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hκ
    -- each active state is alone at its position
    set Q := fun v => ∑ w ∈ S g, ‖∑ u' ∈ (S g).filter (fun u => u.1 = v),
      matPow (S g) (K g) R w u'‖ ^ 2
    have hQ0 : ∀ v, 0 ≤ Q v := fun v => Finset.sum_nonneg (fun _ _ => by positivity)
    have hsingle : ∀ u ∈ Ss g, (S g).filter (fun u' => u'.1 = u.1) = {u} := by
      intro u hu
      have hu' := Finset.mem_filter.mp hu
      ext u'
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩; exact huniq g u hu'.1 hu'.2 u' h1 h2
      · rintro rfl; exact ⟨hu'.1, rfl⟩
    have hTQ : T g = ∑ v ∈ (Ss g).image Prod.fst, Q v := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl (fun u hu => ?_)
        simp only [Q, hsingle u hu, Finset.sum_singleton]
      · intro u hu u' hu' he
        have hu1 := Finset.mem_filter.mp hu
        have hu2 := Finset.mem_filter.mp hu'
        exact (huniq g u hu1.1 hu1.2 u' hu2.1 he.symm).symm
    rw [hTQ]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro v hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
      have := mem_stateSet_pos (Finset.mem_filter.mp hu).1
      exact Finset.mem_filter.mpr this
    · intro v _ _; exact hQ0 v
  -- assemble
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hθ0 : 0 < θ := by rw [hθ]; apply div_pos one_pos; linarith
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one (by linarith)]
    linarith
  have hsplit : ∀ g, κ * (n g ^ (1 - θ) * (Kc * s ^ 2 * T g) ^ θ) =
      (κ * n g) ^ (1 - θ) * (Kc * s ^ 2 * (κ * T g)) ^ θ := by
    intro g
    rw [Real.mul_rpow hκ (hn0 g), show Kc * s ^ 2 * (κ * T g) = κ * (Kc * s ^ 2 * T g) by ring,
      Real.mul_rpow hκ (by have := hT0 g; positivity)]
    have : κ = κ ^ (1 - θ) * κ ^ θ := by
      rw [← Real.rpow_add' hκ (by linarith), sub_add_cancel, Real.rpow_one]
    calc κ * (n g ^ (1 - θ) * (Kc * s ^ 2 * T g) ^ θ)
        = (κ ^ (1 - θ) * κ ^ θ) * (n g ^ (1 - θ) * (Kc * s ^ 2 * T g) ^ θ) := by
          rw [← this]
      _ = _ := by ring
  calc ‖∑ g ∈ Finset.range N.natAbs, (κ : ℂ) *
        ∑ u ∈ S g, ∑ u' ∈ S g, star (f u) * K g u u' * f u'‖
      ≤ ∑ g ∈ Finset.range N.natAbs, ‖(κ : ℂ) *
          ∑ u ∈ S g, ∑ u' ∈ S g, star (f u) * K g u u' * f u'‖ := norm_sum_le _ _
    _ ≤ ∑ g ∈ Finset.range N.natAbs, κ * (n g ^ (1 - θ) * (Kc * s ^ 2 * T g) ^ θ) := by
        refine Finset.sum_le_sum (fun g _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hκ]
        exact mul_le_mul_of_nonneg_left (hfib g) hκ
    _ = ∑ g ∈ Finset.range N.natAbs, (κ * n g) ^ (1 - θ) * (Kc * s ^ 2 * (κ * T g)) ^ θ :=
        Finset.sum_congr rfl (fun g _ => hsplit g)
    _ ≤ (∑ g ∈ Finset.range N.natAbs, κ * n g) ^ (1 - θ) *
          (∑ g ∈ Finset.range N.natAbs, Kc * s ^ 2 * (κ * T g)) ^ θ := by
        rw [hθ]
        exact holder_sum_rpow _ _ _ (fun g _ => mul_nonneg hκ (hn0 g))
          (fun g _ => by have := hT0 g; positivity) hR
    _ ≤ (κ * ∑ g ∈ Finset.range N.natAbs, n g) ^ (1 - θ) *
          (Kc * s ^ 2 * ‖TR x N k lam η ψ A₀ h J R D Y M₁ M₂‖) ^ θ := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by
          apply Real.rpow_nonneg; exact mul_nonneg hκ (Finset.sum_nonneg (fun g _ => hn0 g)))
        apply Real.rpow_le_rpow (by
          have : 0 ≤ ∑ g ∈ Finset.range N.natAbs, κ * T g :=
            Finset.sum_nonneg (fun g _ => mul_nonneg hκ (hT0 g))
          positivity) _ hθ0.le
        exact mul_le_mul_of_nonneg_left hTR (by positivity)

end C2Red
end KcShiftTII

end SourcePart004

