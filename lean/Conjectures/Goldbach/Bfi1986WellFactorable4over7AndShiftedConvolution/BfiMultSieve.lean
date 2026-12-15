import Mathlib
import Conjectures.Goldbach.SelbergSharpLargeSieve
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiDispSmooth

/-!
Layer 2C1 (`DispMultSieve`): Sharp Multiplicative Large Sieve on `Finset.Icc M₁ M₂`
proved directly from `Conjectures.Goldbach.SelbergSharpLargeSieve` + Mathlib's
`DirichletCharacter.gaussSum_mulShift_of_isPrimitive` & `norm_gaussSum_stdAddChar`,
together with primitive-conductor factorization and Dirichlet character orthogonality
for `Δ_2` and `M_1 - M_3`.
-/

namespace Bfi47

open Finset ArithmeticFunction Filter Goldbach.Dyadic2k.HighModulus
open scoped Classical

noncomputable section

/-! ### 1. Single-modulus primitive character energy via Gauss sums -/

/-- Exact character orthogonality over `DirichletCharacter ℂ q` for `u, v : (ZMod q)ˣ`. -/
theorem sum_dirichletChar_mul_conj_eq {q : ℕ} [NeZero q] (u v : (ZMod q)ˣ) :
    (∑ χ : DirichletCharacter ℂ q, χ (u : ZMod q) * starRingEnd ℂ (χ (v : ZMod q))) =
      if u = v then (Nat.totient q : ℂ) else 0 := by
  have h1 := DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) (n := q)
    (Units.isUnit v) (u : ZMod q)
  have hrew : (∑ χ : DirichletCharacter ℂ q, χ (u : ZMod q) * starRingEnd ℂ (χ (v : ZMod q))) =
      ∑ χ : DirichletCharacter ℂ q, χ (v : ZMod q)⁻¹ * χ (u : ZMod q) := by
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [mul_comm]
    congr 1
    have hnorm : ‖χ (v : ZMod q)‖ = 1 := by
      have hpow : χ (v : ZMod q) ^ Fintype.card (ZMod q)ˣ = 1 := by
        rw [← map_pow]
        have : (v : ZMod q) ^ Fintype.card (ZMod q)ˣ = 1 := by
          rw [← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one]
        rw [this, map_one]
      have hnp : ‖χ (v : ZMod q)‖ ^ Fintype.card (ZMod q)ˣ = 1 := by
        rw [← norm_pow, hpow, norm_one]
      have hge0 : 0 ≤ ‖χ (v : ZMod q)‖ := norm_nonneg _
      have hpos : 0 < Fintype.card (ZMod q)ˣ := Fintype.card_pos
      rcases lt_trichotomy ‖χ (v : ZMod q)‖ 1 with hlt | heq | hgt
      · exfalso
        have : ‖χ (v : ZMod q)‖ ^ Fintype.card (ZMod q)ˣ < 1 := pow_lt_one₀ hge0 hlt hpos.ne'
        linarith only [hnp, this]
      · exact heq
      · exfalso
        have : 1 < ‖χ (v : ZMod q)‖ ^ Fintype.card (ZMod q)ˣ := one_lt_pow₀ hgt hpos.ne'
        linarith only [hnp, this]
    have hchi_inv : χ (v : ZMod q)⁻¹ = (χ (v : ZMod q))⁻¹ := by
      have hmul : χ (v : ZMod q)⁻¹ * χ (v : ZMod q) = 1 := by
        rw [← map_mul, (ZMod.inv_mul_eq_one_of_isUnit (Units.isUnit v) (v : ZMod q)).mpr rfl, map_one]
      exact eq_inv_of_mul_eq_one_left hmul
    rw [hchi_inv, Complex.inv_def, Complex.normSq_eq_norm_sq, hnorm, one_pow]; simp
  rw [hrew, h1]
  by_cases huv : u = v
  · subst huv; simp
  · have hne : (v : ZMod q) ≠ (u : ZMod q) := fun h => huv (Units.ext h.symm)
    simp [hne, huv]

/-- Parseval identity for `DirichletCharacter ℂ q` over `(ZMod q)ˣ`. -/
theorem sum_dirichletChar_norm_sq_eq {q : ℕ} [NeZero q] (F : (ZMod q)ˣ → ℂ) :
    (∑ χ : DirichletCharacter ℂ q, ‖∑ b : (ZMod q)ˣ, χ⁻¹ (b : ZMod q) * F b‖ ^ 2) =
      (Nat.totient q : ℝ) * ∑ b : (ZMod q)ˣ, ‖F b‖ ^ 2 := by
  have hC : ((∑ χ : DirichletCharacter ℂ q, ‖∑ b : (ZMod q)ˣ, χ⁻¹ (b : ZMod q) * F b‖ ^ 2 : ℝ) : ℂ) =
      ((Nat.totient q : ℝ) * ∑ b : (ZMod q)ˣ, ‖F b‖ ^ 2 : ℝ) := by
    have hnormSq : ∀ z : ℂ, ((‖z‖ : ℂ) ^ 2) = z * starRingEnd ℂ z := fun z => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    push_cast
    simp_rw [hnormSq]
    have hexp : ∀ χ : DirichletCharacter ℂ q,
        (∑ b : (ZMod q)ˣ, χ⁻¹ (b : ZMod q) * F b) *
          starRingEnd ℂ (∑ b : (ZMod q)ˣ, χ⁻¹ (b : ZMod q) * F b) =
        ∑ u : (ZMod q)ˣ, ∑ v : (ZMod q)ˣ,
          (χ⁻¹ (u : ZMod q) * starRingEnd ℂ (χ⁻¹ (v : ZMod q))) * (F u * starRingEnd ℂ (F v)) := by
      intro χ
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [map_mul]; ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hswap2 :
        ∑ u : (ZMod q)ˣ, ∑ χ : DirichletCharacter ℂ q, ∑ v : (ZMod q)ˣ,
          (χ⁻¹ (u : ZMod q) * starRingEnd ℂ (χ⁻¹ (v : ZMod q))) * (F u * starRingEnd ℂ (F v)) =
        ∑ u : (ZMod q)ˣ, ∑ v : (ZMod q)ˣ,
          (∑ χ : DirichletCharacter ℂ q, χ⁻¹ (u : ZMod q) * starRingEnd ℂ (χ⁻¹ (v : ZMod q))) *
            (F u * starRingEnd ℂ (F v)) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ => (Finset.sum_mul _ _ _).symm
    rw [hswap2]
    have hinv_sum : ∀ u v : (ZMod q)ˣ,
        (∑ χ : DirichletCharacter ℂ q, χ⁻¹ (u : ZMod q) * starRingEnd ℂ (χ⁻¹ (v : ZMod q))) =
        if u = v then (Nat.totient q : ℂ) else 0 := by
      intro u v
      have hbij : (∑ χ : DirichletCharacter ℂ q, χ⁻¹ (u : ZMod q) * starRingEnd ℂ (χ⁻¹ (v : ZMod q))) =
          ∑ χ : DirichletCharacter ℂ q, χ (u : ZMod q) * starRingEnd ℂ (χ (v : ZMod q)) :=
        Equiv.sum_comp (Equiv.inv (DirichletCharacter ℂ q))
          (fun χ : DirichletCharacter ℂ q => χ (u : ZMod q) * starRingEnd ℂ (χ (v : ZMod q)))
      rw [hbij, sum_dirichletChar_mul_conj_eq]
    simp_rw [hinv_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp
  exact Complex.ofReal_injective hC

/-- Single-modulus Gauss-sum reduction from primitive characters mod `q` to additive fractions `b / q`. -/
theorem prim_char_energy_le_additive {q : ℕ} [NeZero q] (S : Finset ℕ) (a : ℕ → ℂ) :
    ((q : ℝ) / (Nat.totient q : ℝ)) *
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive),
        ‖∑ n ∈ S, a n * χ (n : ZMod q)‖ ^ 2 ≤
      ∑ b : (ZMod q)ˣ, ‖∑ n ∈ S, a n * ZMod.stdAddChar ((n : ZMod q) * (b : ZMod q))‖ ^ 2 := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hphipos : (0 : ℝ) < (Nat.totient q : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  let F : (ZMod q)ˣ → ℂ := fun b => ∑ n ∈ S, a n * ZMod.stdAddChar ((n : ZMod q) * (b : ZMod q))
  -- For every primitive `χ`, `∑_{b : (ZMod q)ˣ} χ⁻¹ b * F b = gaussSum χ⁻¹ stdAddChar * ∑_n a n * χ n`.
  have hgauss_id : ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      (q : ℝ) * ‖∑ n ∈ S, a n * χ (n : ZMod q)‖ ^ 2 =
        ‖∑ b : (ZMod q)ˣ, χ⁻¹ (b : ZMod q) * F b‖ ^ 2 := by
    intro χ hχ
    have hχi : χ⁻¹.IsPrimitive := hχ.inv
    have hsum_eq : ∑ b : (ZMod q)ˣ, χ⁻¹ (b : ZMod q) * F b =
        gaussSum χ⁻¹ ZMod.stdAddChar * ∑ n ∈ S, a n * χ (n : ZMod q) := by
      have hswap : ∑ b : (ZMod q)ˣ, χ⁻¹ (b : ZMod q) * F b =
          ∑ n ∈ S, a n * ∑ b : (ZMod q)ˣ, χ⁻¹ (b : ZMod q) * ZMod.stdAddChar ((n : ZMod q) * (b : ZMod q)) := by
        dsimp only [F]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ => ?_
        exact Finset.sum_congr rfl fun b _ => by ring
      rw [hswap, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      -- Rewrite the sum over units `b` as `gaussSum χ⁻¹ (stdAddChar.mulShift n)`.
      have hg : ∑ b : (ZMod q)ˣ, χ⁻¹ (b : ZMod q) * ZMod.stdAddChar ((n : ZMod q) * (b : ZMod q)) =
          gaussSum χ⁻¹ (ZMod.stdAddChar.mulShift (n : ZMod q)) := by
        unfold gaussSum
        symm
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : ZMod q => IsUnit x)]
        have hzero : ∑ x ∈ Finset.univ.filter (fun x : ZMod q => ¬ IsUnit x),
            χ⁻¹ x * (ZMod.stdAddChar.mulShift (n : ZMod q)) x = 0 :=
          Finset.sum_eq_zero fun x hx => by
            rw [MulChar.map_nonunit χ⁻¹ (Finset.mem_filter.mp hx).2, zero_mul]
        rw [hzero, add_zero]
        refine Finset.sum_bij (fun x hx => (Finset.mem_filter.mp hx).2.unit) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro x₁ hx₁ x₂ hx₂ heq
          have h1 : ((Finset.mem_filter.mp hx₁).2.unit : ZMod q) = x₁ := IsUnit.unit_spec _
          have h2 : ((Finset.mem_filter.mp hx₂).2.unit : ZMod q) = x₂ := IsUnit.unit_spec _
          rw [← h1, ← h2, heq]
        · intro b _
          refine ⟨(b : ZMod q), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Units.isUnit b⟩, ?_⟩
          exact Units.ext (IsUnit.unit_spec _)
        · intro x hx
          have h1 : ((Finset.mem_filter.mp hx).2.unit : ZMod q) = x := IsUnit.unit_spec _
          rw [h1, AddChar.mulShift_apply]
      rw [hg, gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hχi (n : ZMod q), inv_inv]
      ring
    rw [hsum_eq, norm_mul, mul_pow, DirichletCharacter.norm_gaussSum_stdAddChar hχi,
      Real.sq_sqrt hqpos.le]
  have h1 : (q : ℝ) * ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive),
        ‖∑ n ∈ S, a n * χ (n : ZMod q)‖ ^ 2 ≤
      ∑ χ : DirichletCharacter ℂ q, ‖∑ b : (ZMod q)ˣ, χ⁻¹ (b : ZMod q) * F b‖ ^ 2 := by
    rw [Finset.mul_sum]
    calc _ = ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive),
              ‖∑ b : (ZMod q)ˣ, χ⁻¹ (b : ZMod q) * F b‖ ^ 2 :=
            Finset.sum_congr rfl fun χ hχ => hgauss_id χ (Finset.mem_filter.mp hχ).2
      _ ≤ ∑ χ : DirichletCharacter ℂ q, ‖∑ b : (ZMod q)ˣ, χ⁻¹ (b : ZMod q) * F b‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
  rw [sum_dirichletChar_norm_sq_eq F] at h1
  rw [div_mul_eq_mul_div, div_le_iff₀ hphipos, mul_comm _ (Nat.totient q : ℝ)]
  exact h1

/-! ### 2. Farey frequency separation and sharp Multiplicative Large Sieve on `Icc M₁ M₂` -/

/-- Sharp Multiplicative Large Sieve on any integer interval `Icc M₁ M₂`:
`∑_{q=1}^Q (q / φ(q)) ∑_{χ* mod q} ‖∑_{n ∈ Icc M₁ M₂} a n * χ n‖² ≤ ((M₂ - M₁) + 2 Q²) * ∑ ‖a n‖²`. -/
theorem mult_large_sieve_Icc {M₁ M₂ Q : ℕ} (hM : M₁ ≤ M₂) (hQ : 1 ≤ Q) (a : ℕ → ℂ) :
    (∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive),
        ‖∑ n ∈ Finset.Icc M₁ M₂, a n * χ (n : ZMod q)‖ ^ 2) ≤
      (((M₂ - M₁ : ℕ) : ℝ) + 2 * (Q : ℝ) ^ 2) * ∑ n ∈ Finset.Icc M₁ M₂, ‖a n‖ ^ 2 := by
  classical
  -- Step 1: Bound LHS by additive Farey sum over `Σ q : Fin Q, (ZMod (q.val + 1))ˣ`.
  let I := (q : Fin Q) × (ZMod (q.val + 1))ˣ
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by positivity
  let freq : I → ℝ := fun i => (((i.2 : ZMod (i.1.val + 1)).val : ℕ) : ℝ) / ((i.1.val + 1 : ℕ) : ℝ)
  have hstep1 :
      (∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive),
          ‖∑ n ∈ Finset.Icc M₁ M₂, a n * χ (n : ZMod q)‖ ^ 2) ≤
      ∑ i : I, ‖∑ k ∈ Finset.range (M₂ - M₁ + 1),
        a (M₁ + k) * Complex.exp (((2 * Real.pi * ((k : ℝ) * freq i) : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
    have hIcc : ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive),
            ‖∑ n ∈ Finset.Icc M₁ M₂, a n * χ (n : ZMod q)‖ ^ 2 =
        ∑ q : Fin Q, (((q.val + 1 : ℕ) : ℝ) / (Nat.totient (q.val + 1) : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (q.val + 1))).filter (·.IsPrimitive),
            ‖∑ n ∈ Finset.Icc M₁ M₂, a n * χ (n : ZMod (q.val + 1))‖ ^ 2 := by
      symm
      refine Finset.sum_bij (fun q _ => q.val + 1) ?_ ?_ ?_ ?_
      · intro q _; exact Finset.mem_Icc.mpr ⟨by omega, q.isLt⟩
      · intro q₁ _ q₂ _ heq; exact Fin.ext (by omega)
      · intro q hq
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hq
        exact ⟨⟨q - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
      · intro _ _; rfl
    rw [hIcc, Fintype.sum_sigma]
    refine Finset.sum_le_sum fun q _ => ?_
    have : NeZero (q.val + 1) := ⟨Nat.succ_ne_zero q.val⟩
    refine (prim_char_energy_le_additive (q := q.val + 1) (Finset.Icc M₁ M₂) a).trans_eq ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    -- Shift `n ∈ Icc M₁ M₂` to `k = n - M₁ ∈ range (M₂ - M₁ + 1)` and pull out unit-norm phase `e(M₁ * freq)`.
    have hshift :
        ∑ n ∈ Finset.Icc M₁ M₂, a n * ZMod.stdAddChar ((n : ZMod (q.val + 1)) * (b : ZMod (q.val + 1))) =
        crossCuspExp ((M₁ : ℝ) * freq ⟨q, b⟩) *
          ∑ k ∈ Finset.range (M₂ - M₁ + 1),
            a (M₁ + k) * Complex.exp (((2 * Real.pi * ((k : ℝ) * freq ⟨q, b⟩) : ℝ) : ℂ) * Complex.I) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun n _ => n - M₁) ?_ ?_ ?_ ?_
      · intro n hn; exact Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hn; omega)
      · intro n₁ hn₁ n₂ hn₂ heq
        have := Finset.mem_Icc.mp hn₁; have := Finset.mem_Icc.mp hn₂; omega
      · intro k hk
        exact ⟨M₁ + k, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩, by omega⟩
      · intro n hn
        have hn1 : M₁ ≤ n := (Finset.mem_Icc.mp hn).1
        have hnk : M₁ + (n - M₁) = n := Nat.add_sub_cancel' hn1
        rw [hnk]
        have hchar : ZMod.stdAddChar ((n : ZMod (q.val + 1)) * (b : ZMod (q.val + 1))) =
            crossCuspExp ((n : ℝ) * freq ⟨q, b⟩) := by
          have hb_eq : (b : ZMod (q.val + 1)) = (((b : ZMod (q.val + 1)).val : ℕ) : ZMod (q.val + 1)) :=
            (ZMod.natCast_zmod_val _).symm
          have hprod : (n : ZMod (q.val + 1)) * (b : ZMod (q.val + 1)) =
              (((n * (b : ZMod (q.val + 1)).val : ℕ) : ℤ) : ZMod (q.val + 1)) := by
            rw [hb_eq]; simp
          rw [hprod, stdAddChar_intCast_eq_e (q.val + 1)]
          dsimp only [freq]
          congr 1; push_cast; ring
        have hphase : Complex.exp (((2 * Real.pi * (((n - M₁ : ℕ) : ℝ) * freq ⟨q, b⟩) : ℝ) : ℂ) * Complex.I) =
            crossCuspExp (((n - M₁ : ℕ) : ℝ) * freq ⟨q, b⟩) := by
          unfold crossCuspExp; congr 1; push_cast; ring
        rw [hchar, hphase]
        have hsum_r : (M₁ : ℝ) * freq ⟨q, b⟩ + ((n - M₁ : ℕ) : ℝ) * freq ⟨q, b⟩ = (n : ℝ) * freq ⟨q, b⟩ := by
          rw [← add_mul, show (M₁ : ℝ) + ((n - M₁ : ℕ) : ℝ) = (n : ℝ) by exact_mod_cast hnk]
        rw [← mul_assoc, mul_comm (crossCuspExp _) (a n), mul_assoc, ← crossCuspExp_add_eq, hsum_r]
    rw [hshift, norm_mul, crossCuspExp_norm, one_mul]
  -- Step 2: Reindex `I` by `Fin (Fintype.card I)` and prove `1 / Q^2` circle separation!
  let eI : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let x : Fin (Fintype.card I) → ℝ := fun j => freq (eI j)
  let δ : ℝ := 1 / (Q : ℝ) ^ 2
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hsep : ∀ j₁ j₂ : Fin (Fintype.card I), j₁ ≠ j₂ →
      δ ≤ |x j₁ - x j₂ - ((round (x j₁ - x j₂) : ℤ) : ℝ)| := by
    intro j₁ j₂ hne
    have hi_ne : eI j₁ ≠ eI j₂ := fun h => hne (eI.injective h)
    let q₁ : ℕ := (eI j₁).1.val + 1
    let q₂ : ℕ := (eI j₂).1.val + 1
    let b₁ : ℕ := ((eI j₁).2 : ZMod q₁).val
    let b₂ : ℕ := ((eI j₂).2 : ZMod q₂).val
    have hq₁_pos : 0 < q₁ := Nat.succ_pos _
    have hq₂_pos : 0 < q₂ := Nat.succ_pos _
    have hq₁_le : q₁ ≤ Q := (eI j₁).1.isLt
    have hq₂_le : q₂ ≤ Q := (eI j₂).1.isLt
    have : NeZero q₁ := ⟨hq₁_pos.ne'⟩
    have : NeZero q₂ := ⟨hq₂_pos.ne'⟩
    have hcop₁ : Nat.Coprime b₁ q₁ := by
      have hu : IsUnit ((b₁ : ℕ) : ZMod q₁) := by
        dsimp only [b₁]; rw [ZMod.natCast_zmod_val]; exact Units.isUnit _
      exact (ZMod.isUnit_iff_coprime b₁ q₁).mp hu
    have hcop₂ : Nat.Coprime b₂ q₂ := by
      have hu : IsUnit ((b₂ : ℕ) : ZMod q₂) := by
        dsimp only [b₂]; rw [ZMod.natCast_zmod_val]; exact Units.isUnit _
      exact (ZMod.isUnit_iff_coprime b₂ q₂).mp hu
    have hb₁_lt : b₁ < q₁ := ZMod.val_lt _
    have hb₂_lt : b₂ < q₂ := ZMod.val_lt _
    let m : ℤ := round (x j₁ - x j₂)
    let num : ℤ := (b₁ : ℤ) * (q₂ : ℤ) - (b₂ : ℤ) * (q₁ : ℤ) - m * ((q₁ : ℤ) * (q₂ : ℤ))
    have hnum_ne : num ≠ 0 := by
      intro h0
      have hdiv_q1 : (q₁ : ℤ) ∣ (b₁ : ℤ) * (q₂ : ℤ) := by
        refine ⟨(b₂ : ℤ) + m * (q₂ : ℤ), ?_⟩
        linear_combination h0
      have hdiv_q2 : (q₂ : ℤ) ∣ (b₂ : ℤ) * (q₁ : ℤ) := by
        refine ⟨(b₁ : ℤ) - m * (q₁ : ℤ), ?_⟩
        linear_combination -h0
      have hq1_dvd_q2 : q₁ ∣ q₂ := by
        have hnat : q₁ ∣ b₁ * q₂ := Int.ofNat_dvd.mp (by simpa using hdiv_q1)
        exact hcop₁.symm.dvd_of_dvd_mul_left hnat
      have hq2_dvd_q1 : q₂ ∣ q₁ := by
        have hnat : q₂ ∣ b₂ * q₁ := Int.ofNat_dvd.mp (by simpa using hdiv_q2)
        exact hcop₂.symm.dvd_of_dvd_mul_left hnat
      have hqeq : q₁ = q₂ := Nat.dvd_antisymm hq1_dvd_q2 hq2_dvd_q1
      have hfin_eq : (eI j₁).1 = (eI j₂).1 := Fin.ext (by dsimp only [q₁, q₂] at hqeq; omega)
      have hb_dvd : (q₁ : ℤ) ∣ (b₁ : ℤ) - (b₂ : ℤ) := by
        have hq1_ne : (q₁ : ℤ) ≠ 0 := by positivity
        refine ⟨m, ?_⟩
        have hmul0 : ((b₁ : ℤ) - (b₂ : ℤ) - m * (q₁ : ℤ)) * (q₁ : ℤ) = 0 := by
          have hq21 : (q₂ : ℤ) = (q₁ : ℤ) := by exact_mod_cast hqeq.symm
          have h0' : (b₁ : ℤ) * (q₂ : ℤ) - (b₂ : ℤ) * (q₁ : ℤ) - m * ((q₁ : ℤ) * (q₂ : ℤ)) = 0 := h0
          rw [hq21] at h0'; linear_combination h0'
        have : (b₁ : ℤ) - (b₂ : ℤ) - m * (q₁ : ℤ) = 0 := (mul_eq_zero.mp hmul0).resolve_right hq1_ne
        linear_combination this
      have hb_eq : b₁ = b₂ := by
        obtain ⟨k, hk⟩ := hb_dvd
        have hlt1 : (b₁ : ℤ) < (q₁ : ℤ) := by exact_mod_cast hb₁_lt
        have hlt2 : (b₂ : ℤ) < (q₁ : ℤ) := by exact_mod_cast (hqeq ▸ hb₂_lt)
        have hnn1 : (0 : ℤ) ≤ (b₁ : ℤ) := Nat.cast_nonneg _
        have hnn2 : (0 : ℤ) ≤ (b₂ : ℤ) := Nat.cast_nonneg _
        have hk0 : k = 0 := by nlinarith
        subst hk0; omega
      apply hi_ne
      rcases h1 : eI j₁ with ⟨r₁, u₁⟩
      rcases h2 : eI j₂ with ⟨r₂, u₂⟩
      rw [h1, h2] at hfin_eq
      subst hfin_eq
      congr 1
      apply Units.ext
      apply ZMod.val_injective
      have hbe1 : b₁ = (u₁ : ZMod (r₁.val + 1)).val := by dsimp only [b₁]; rw [h1]
      have hbe2 : b₂ = (u₂ : ZMod (r₁.val + 1)).val := by dsimp only [b₂]; rw [h2]
      rw [← hbe1, ← hbe2]; exact hb_eq
    have hdiff_eq : x j₁ - x j₂ - (m : ℝ) = (num : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ)) := by
      dsimp only [x, freq, num, q₁, q₂, b₁, b₂]
      have h1 : (q₁ : ℝ) ≠ 0 := by positivity
      have h2 : (q₂ : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [h1, h2]
    rw [hdiff_eq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (q₁ : ℝ) * (q₂ : ℝ))]
    have hnum1 : (1 : ℝ) ≤ |(num : ℝ)| := by
      have : (1 : ℤ) ≤ |num| := Int.one_le_abs hnum_ne
      exact_mod_cast this
    have hden_le : (q₁ : ℝ) * (q₂ : ℝ) ≤ (Q : ℝ) ^ 2 := by
      have h1 : (q₁ : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hq₁_le
      have h2 : (q₂ : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hq₂_le
      nlinarith only [h1, h2, hQ_pos]
    calc δ = 1 / (Q : ℝ) ^ 2 := rfl
      _ ≤ 1 / ((q₁ : ℝ) * (q₂ : ℝ)) := one_div_le_one_div_of_le (by positivity) hden_le
      _ ≤ |(num : ℝ)| / ((q₁ : ℝ) * (q₂ : ℝ)) := div_le_div_of_nonneg_right hnum1 (by positivity)
  -- Step 3: Apply `Conjectures.Goldbach.SelbergSharpLargeSieve`!
  have hs := Conjectures.Goldbach.SelbergSharpLargeSieve (Fintype.card I) (M₂ - M₁) x δ
    (fun k => a (M₁ + k)) hδ_pos hsep
  have hsum_I_eq :
      ∑ i : I, ‖∑ k ∈ Finset.range (M₂ - M₁ + 1),
        a (M₁ + k) * Complex.exp (((2 * Real.pi * ((k : ℝ) * freq i) : ℝ) : ℂ) * Complex.I)‖ ^ 2 =
      ∑ j : Fin (Fintype.card I), ‖∑ k ∈ Finset.range (M₂ - M₁ + 1),
        a (M₁ + k) * Complex.exp (((2 * Real.pi * ((k : ℝ) * x j) : ℝ) : ℂ) * Complex.I)‖ ^ 2 :=
    (Equiv.sum_comp eI _).symm
  have hmax : max (1 : ℝ) (2 / δ) = 2 * (Q : ℝ) ^ 2 := by
    have h2d : 2 / δ = 2 * (Q : ℝ) ^ 2 := by dsimp only [δ]; field_simp [hQ_pos.ne']
    rw [h2d]
    apply max_eq_right
    have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    nlinarith only [hQ1]
  have hnorm_sum : ∑ k ∈ Finset.range (M₂ - M₁ + 1), ‖a (M₁ + k)‖ ^ 2 = ∑ n ∈ Finset.Icc M₁ M₂, ‖a n‖ ^ 2 := by
    refine Finset.sum_bij (fun k _ => M₁ + k) ?_ ?_ ?_ ?_
    · intro k hk; exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩
    · intro k₁ _ k₂ _ heq; omega
    · intro n hn; exact ⟨n - M₁, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hn; omega), Nat.add_sub_cancel' (Finset.mem_Icc.mp hn).1⟩
    · intro _ _; rfl
  rw [hmax, hnorm_sum] at hs
  exact hstep1.trans (hsum_I_eq.le.trans hs)

/-- Dyadic bilinear Multiplicative Large Sieve on `q ∈ Icc Q₁ Q₂` (`1 ≤ Q₁ ≤ Q₂`):
`∑_{q ∈ Icc Q₁ Q₂} (1 / φ(q)) ∑_{χ* mod q} ‖∑_{m ∈ Icc M₁ M₂} α m χ m‖ * ‖∑_{k ∈ Icc K₁ K₂} β k χ k‖`
`≤ (1 / Q₁) * √(((M₂ - M₁) + 2 Q₂²) * ∑ ‖α m‖²) * √(((K₂ - K₁) + 2 Q₂²) * ∑ ‖β k‖²)`. -/
theorem mult_large_sieve_bilinear_Icc {M₁ M₂ K₁ K₂ Q₁ Q₂ : ℕ}
    (hM : M₁ ≤ M₂) (hK : K₁ ≤ K₂) (hQ₁ : 1 ≤ Q₁) (hQ : Q₁ ≤ Q₂)
    (α β : ℕ → ℂ) :
    (∑ q ∈ Finset.Icc Q₁ Q₂, (1 / (Nat.totient q : ℝ)) *
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive),
        ‖∑ m ∈ Finset.Icc M₁ M₂, α m * χ (m : ZMod q)‖ *
          ‖∑ k ∈ Finset.Icc K₁ K₂, β k * χ (k : ZMod q)‖) ≤
      (1 / (Q₁ : ℝ)) *
        Real.sqrt ((((M₂ - M₁ : ℕ) : ℝ) + 2 * (Q₂ : ℝ) ^ 2) * ∑ m ∈ Finset.Icc M₁ M₂, ‖α m‖ ^ 2) *
        Real.sqrt ((((K₂ - K₁ : ℕ) : ℝ) + 2 * (Q₂ : ℝ) ^ 2) * ∑ k ∈ Finset.Icc K₁ K₂, ‖β k‖ ^ 2) := by
  have hQ₁_pos : (0 : ℝ) < (Q₁ : ℝ) := by positivity
  -- Pull `1 / Q₁` out using `1 / φ(q) = (1 / q) * (q / φ(q)) ≤ (1 / Q₁) * (q / φ(q))`.
  have h1 :
      (∑ q ∈ Finset.Icc Q₁ Q₂, (1 / (Nat.totient q : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive),
          ‖∑ m ∈ Finset.Icc M₁ M₂, α m * χ (m : ZMod q)‖ *
            ‖∑ k ∈ Finset.Icc K₁ K₂, β k * χ (k : ZMod q)‖) ≤
      (1 / (Q₁ : ℝ)) *
        ∑ q ∈ Finset.Icc 1 Q₂, ((q : ℝ) / (Nat.totient q : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive),
            ‖∑ m ∈ Finset.Icc M₁ M₂, α m * χ (m : ZMod q)‖ *
              ‖∑ k ∈ Finset.Icc K₁ K₂, β k * χ (k : ZMod q)‖ := by
    rw [Finset.mul_sum]
    have hsub :
        (∑ q ∈ Finset.Icc Q₁ Q₂,
          (1 / (Q₁ : ℝ)) * (((q : ℝ) / (Nat.totient q : ℝ)) *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive),
              ‖∑ m ∈ Finset.Icc M₁ M₂, α m * χ (m : ZMod q)‖ *
                ‖∑ k ∈ Finset.Icc K₁ K₂, β k * χ (k : ZMod q)‖)) ≤
        ∑ q ∈ Finset.Icc 1 Q₂,
          (1 / (Q₁ : ℝ)) * (((q : ℝ) / (Nat.totient q : ℝ)) *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive),
              ‖∑ m ∈ Finset.Icc M₁ M₂, α m * χ (m : ZMod q)‖ *
                ‖∑ k ∈ Finset.Icc K₁ K₂, β k * χ (k : ZMod q)‖) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun q hq => Finset.mem_Icc.mpr ⟨hQ₁.trans (Finset.mem_Icc.mp hq).1, (Finset.mem_Icc.mp hq).2⟩)
        (fun q _ _ => mul_nonneg (by positivity) (mul_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))))
    refine (Finset.sum_le_sum fun q hq => ?_).trans hsub
    have hq_ge : (Q₁ : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hq).1
    have hq_pos : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le hQ₁_pos hq_ge
    have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) :=
      Nat.cast_pos.mpr (Nat.totient_pos.mpr (by have := (Finset.mem_Icc.mp hq).1; omega))
    have hcoef : 1 / (Nat.totient q : ℝ) ≤ (1 / (Q₁ : ℝ)) * ((q : ℝ) / (Nat.totient q : ℝ)) := by
      have : 1 / (Nat.totient q : ℝ) = (1 / (q : ℝ)) * ((q : ℝ) / (Nat.totient q : ℝ)) := by
        field_simp [hq_pos.ne', hphi_pos.ne']
      rw [this]
      exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hQ₁_pos hq_ge) (by positivity)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcoef (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  -- Apply Cauchy–Schwarz over `(q, χ*)` with weight `q / φ(q)`!
  let S := (Finset.Icc 1 Q₂).sigma fun q =>
    (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive)
  let A : (Σ q : ℕ, DirichletCharacter ℂ q) → ℝ := fun p =>
    Real.sqrt ((p.1 : ℝ) / (Nat.totient p.1 : ℝ)) * ‖∑ m ∈ Finset.Icc M₁ M₂, α m * p.2 (m : ZMod p.1)‖
  let B : (Σ q : ℕ, DirichletCharacter ℂ q) → ℝ := fun p =>
    Real.sqrt ((p.1 : ℝ) / (Nat.totient p.1 : ℝ)) * ‖∑ k ∈ Finset.Icc K₁ K₂, β k * p.2 (k : ZMod p.1)‖
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq S A B
  have hLHS_S :
      ∑ q ∈ Finset.Icc 1 Q₂, ((q : ℝ) / (Nat.totient q : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive),
          ‖∑ m ∈ Finset.Icc M₁ M₂, α m * χ (m : ZMod q)‖ *
            ‖∑ k ∈ Finset.Icc K₁ K₂, β k * χ (k : ZMod q)‖ =
      ∑ p ∈ S, A p * B p := by
    dsimp only [S]
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ => ?_
    dsimp only [A, B]
    have hsq : Real.sqrt ((q : ℝ) / (Nat.totient q : ℝ)) * Real.sqrt ((q : ℝ) / (Nat.totient q : ℝ)) =
        (q : ℝ) / (Nat.totient q : ℝ) := Real.mul_self_sqrt (by positivity)
    calc ((q : ℝ) / (Nat.totient q : ℝ)) * (‖_‖ * ‖_‖)
        = (Real.sqrt ((q : ℝ) / (Nat.totient q : ℝ)) * Real.sqrt ((q : ℝ) / (Nat.totient q : ℝ))) * (‖_‖ * ‖_‖) := by rw [hsq]
      _ = _ := by ring
  have hA_sq : ∑ p ∈ S, A p ^ 2 =
      ∑ q ∈ Finset.Icc 1 Q₂, ((q : ℝ) / (Nat.totient q : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive),
          ‖∑ m ∈ Finset.Icc M₁ M₂, α m * χ (m : ZMod q)‖ ^ 2 := by
    dsimp only [S]
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ => ?_
    dsimp only [A]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hB_sq : ∑ p ∈ S, B p ^ 2 =
      ∑ q ∈ Finset.Icc 1 Q₂, ((q : ℝ) / (Nat.totient q : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive),
          ‖∑ k ∈ Finset.Icc K₁ K₂, β k * χ (k : ZMod q)‖ ^ 2 := by
    dsimp only [S]
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ => ?_
    dsimp only [B]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hS_le : ∑ p ∈ S, A p * B p ≤
      Real.sqrt ((((M₂ - M₁ : ℕ) : ℝ) + 2 * (Q₂ : ℝ) ^ 2) * ∑ m ∈ Finset.Icc M₁ M₂, ‖α m‖ ^ 2) *
      Real.sqrt ((((K₂ - K₁ : ℕ) : ℝ) + 2 * (Q₂ : ℝ) ^ 2) * ∑ k ∈ Finset.Icc K₁ K₂, ‖β k‖ ^ 2) := by
    have hAB_nn : 0 ≤ ∑ p ∈ S, A p * B p := Finset.sum_nonneg fun p _ => mul_nonneg (by dsimp [A]; positivity) (by dsimp [B]; positivity)
    have hA_le := mult_large_sieve_Icc hM (hQ₁.trans hQ) α
    have hB_le := mult_large_sieve_Icc hK (hQ₁.trans hQ) β
    rw [← hA_sq] at hA_le
    rw [← hB_sq] at hB_le
    have hsq_le : (∑ p ∈ S, A p * B p) ^ 2 ≤
        ((((M₂ - M₁ : ℕ) : ℝ) + 2 * (Q₂ : ℝ) ^ 2) * ∑ m ∈ Finset.Icc M₁ M₂, ‖α m‖ ^ 2) *
        ((((K₂ - K₁ : ℕ) : ℝ) + 2 * (Q₂ : ℝ) ^ 2) * ∑ k ∈ Finset.Icc K₁ K₂, ‖β k‖ ^ 2) :=
      hCS.trans (mul_le_mul hA_le hB_le (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    calc ∑ p ∈ S, A p * B p
        = Real.sqrt ((∑ p ∈ S, A p * B p) ^ 2) := (Real.sqrt_sq hAB_nn).symm
      _ ≤ Real.sqrt (((((M₂ - M₁ : ℕ) : ℝ) + 2 * (Q₂ : ℝ) ^ 2) * ∑ m ∈ Finset.Icc M₁ M₂, ‖α m‖ ^ 2) *
            ((((K₂ - K₁ : ℕ) : ℝ) + 2 * (Q₂ : ℝ) ^ 2) * ∑ k ∈ Finset.Icc K₁ K₂, ‖β k‖ ^ 2)) :=
          Real.sqrt_le_sqrt hsq_le
      _ = _ := Real.sqrt_mul (by positivity) _
  rw [hLHS_S] at h1
  calc _ ≤ (1 / (Q₁ : ℝ)) * ∑ p ∈ S, A p * B p := h1
    _ ≤ (1 / (Q₁ : ℝ)) * (_ * _) := mul_le_mul_of_nonneg_left hS_le (by positivity)
    _ = _ := by ring

/-! ### 3. Character orthogonality and primitive-conductor factorization -/

/-- Exact indicator `1_{m k ≡ a [MOD d]} - 1_{Coprime (m k) d} / φ(d)` via nonprincipal characters mod `d`. -/
theorem modEq_sub_totient_eq_sum_nonprincipal {d a m k : ℕ} [NeZero d] (hcop_a : Nat.Coprime a d) :
    ((if (m * k) % d = a % d then (1 : ℂ) else 0) -
      (if Nat.Coprime (m * k) d then (1 : ℂ) else 0) / (Nat.totient d : ℂ)) =
    (1 / (Nat.totient d : ℂ)) *
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter (· ≠ 1),
        χ⁻¹ (a : ZMod d) * χ (m : ZMod d) * χ (k : ZMod d) := by
  have hphi_ne : (Nat.totient d : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos d)).ne'
  have hua : IsUnit (a : ZMod d) := (ZMod.isUnit_iff_coprime a d).mpr hcop_a
  have h1 := DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) (n := d)
    hua ((m * k : ℕ) : ZMod d)
  have hsplit :
      (∑ χ : DirichletCharacter ℂ d, χ⁻¹ (a : ZMod d) * χ ((m * k : ℕ) : ZMod d)) =
      (1 : DirichletCharacter ℂ d)⁻¹ (a : ZMod d) * (1 : DirichletCharacter ℂ d) ((m * k : ℕ) : ZMod d) +
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter (· ≠ 1),
        χ⁻¹ (a : ZMod d) * χ ((m * k : ℕ) : ZMod d) := by
    have hmem : (1 : DirichletCharacter ℂ d) ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)) := Finset.mem_univ 1
    rw [← Finset.add_sum_erase _ _ hmem]
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext χ; simp [Finset.mem_erase, Finset.mem_filter]
  have htriv :
      (1 : DirichletCharacter ℂ d)⁻¹ (a : ZMod d) * (1 : DirichletCharacter ℂ d) ((m * k : ℕ) : ZMod d) =
      if Nat.Coprime (m * k) d then (1 : ℂ) else 0 := by
    rw [inv_one, MulChar.one_apply hua, one_mul]
    by_cases hc : Nat.Coprime (m * k) d
    · rw [ite_eq_left hc, MulChar.one_apply ((ZMod.isUnit_iff_coprime (m * k) d).mpr hc)]
    · rw [ite_eq_right hc, MulChar.map_nonunit (1 : DirichletCharacter ℂ d) (mt (ZMod.isUnit_iff_coprime (m * k) d).mp hc)]
  have hmod_iff : ((a : ZMod d) = ((m * k : ℕ) : ZMod d)) ↔ (m * k) % d = a % d := by
    rw [eq_comm, ZMod.natCast_eq_natCast_iff]; rfl
  have hsum_all :
      (∑ χ : DirichletCharacter ℂ d, χ⁻¹ (a : ZMod d) * χ ((m * k : ℕ) : ZMod d)) =
      if (m * k) % d = a % d then (Nat.totient d : ℂ) else 0 := by
    have hinv_eq : ∀ χ : DirichletCharacter ℂ d, χ⁻¹ (a : ZMod d) = χ (a : ZMod d)⁻¹ := by
      intro χ
      have hmul1 : χ⁻¹ (a : ZMod d) * χ (a : ZMod d) = 1 := by
        rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply hua]
      have hmul2 : χ (a : ZMod d)⁻¹ * χ (a : ZMod d) = 1 := by
        rw [← map_mul, (ZMod.inv_mul_eq_one_of_isUnit hua (a : ZMod d)).mpr rfl, map_one]
      have hne : χ (a : ZMod d) ≠ 0 := by
        intro hz; rw [hz, mul_zero] at hmul1; exact zero_ne_one hmul1
      exact mul_right_cancel₀ hne (hmul1.trans hmul2.symm)
    have hrew : (∑ χ : DirichletCharacter ℂ d, χ⁻¹ (a : ZMod d) * χ ((m * k : ℕ) : ZMod d)) =
        ∑ χ : DirichletCharacter ℂ d, χ (a : ZMod d)⁻¹ * χ ((m * k : ℕ) : ZMod d) :=
      Finset.sum_congr rfl fun χ _ => by rw [hinv_eq χ]
    rw [hrew, h1]
    by_cases hm : (m * k) % d = a % d
    · rw [ite_eq_left hm, ite_eq_left (hmod_iff.mpr hm)]
    · rw [ite_eq_right hm, ite_eq_right (fun h => hm (hmod_iff.mp h))]
  have hmul_rw :
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter (· ≠ 1),
        χ⁻¹ (a : ZMod d) * χ ((m * k : ℕ) : ZMod d) =
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter (· ≠ 1),
        χ⁻¹ (a : ZMod d) * χ (m : ZMod d) * χ (k : ZMod d) :=
    Finset.sum_congr rfl fun χ _ => by rw [Nat.cast_mul, map_mul χ, mul_assoc]
  rw [← hmul_rw]
  have hsub : ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter (· ≠ 1),
        χ⁻¹ (a : ZMod d) * χ ((m * k : ℕ) : ZMod d) =
      (if (m * k) % d = a % d then (Nat.totient d : ℂ) else 0) -
      (if Nat.Coprime (m * k) d then (1 : ℂ) else 0) := by
    rw [hsplit, htriv] at hsum_all
    linear_combination hsum_all
  rw [hsub]
  have hcop_of_mod : (m * k) % d = a % d → Nat.Coprime (m * k) d := by
    intro hm
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec d (m * k), hm, ← Nat.gcd_rec d a, Nat.gcd_comm]
    exact hcop_a
  by_cases hm : (m * k) % d = a % d
  · have hc := hcop_of_mod hm
    simp only [hm, hc, ↓reduceIte]; field_simp [hphi_ne]
  · simp only [hm, ↓reduceIte]; field_simp [hphi_ne]; ring

/-- Every Dirichlet character `χ (mod d)` equals `if Nat.Coprime n d then χ₀ (n : ZMod q) else 0`
where `q = χ.conductor` and `χ₀ = χ.primitiveCharacter`. -/
theorem dirichletChar_apply_eq_primitive {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (n : ℕ) :
    χ (n : ZMod d) =
      if Nat.Coprime n d then χ.primitiveCharacter (n : ZMod χ.conductor) else 0 := by
  by_cases hc : Nat.Coprime n d
  · rw [ite_eq_left hc]
    have hcopZ : IsCoprime (n : ℤ) (d : ℤ) := Nat.isCoprime_iff_coprime.mpr hc
    have h := DirichletCharacter.primitiveCharacter_apply_of_isCoprime (χ := χ) hcopZ
    simpa only [Int.cast_natCast] using h.symm
  · rw [ite_eq_right hc]
    exact MulChar.map_nonunit χ (mt (ZMod.isUnit_iff_coprime n d).mp hc)

private lemma dirichletChar_eval_of_heq {q₁ q₂ : ℕ}
    {ψ₁ : DirichletCharacter ℂ q₁} {ψ₂ : DirichletCharacter ℂ q₂}
    (hq : q₁ = q₂) (hψ : HEq ψ₁ ψ₂) (n : ℕ) :
    ψ₁ (n : ZMod q₁) = ψ₂ (n : ZMod q₂) := by
  subst hq; cases hψ; rfl

/-- Injectivity of `χ ↦ (χ.conductor, χ.primitiveCharacter)` on `DirichletCharacter ℂ d`. -/
theorem conductor_primitive_injective {d : ℕ} [NeZero d] {χ₁ χ₂ : DirichletCharacter ℂ d}
    (hc : χ₁.conductor = χ₂.conductor)
    (hp : HEq χ₁.primitiveCharacter χ₂.primitiveCharacter) : χ₁ = χ₂ := by
  ext u
  have hx : (u : ZMod d) = (((u : ZMod d).val : ℕ) : ZMod d) := (ZMod.natCast_zmod_val (u : ZMod d)).symm
  rw [hx, dirichletChar_apply_eq_primitive χ₁, dirichletChar_apply_eq_primitive χ₂]
  split_ifs with hcop
  · exact dirichletChar_eval_of_heq hc hp ((u : ZMod d).val)
  · rfl

/-- Fiberwise grouping of nonprincipal characters `χ (mod d)` by their primitive conductor `1 < q ∣ d`. -/
theorem norm_sum_nonprincipal_le_sum_prim {d : ℕ} [NeZero d] (f : DirichletCharacter ℂ d → ℂ)
    (g : ∀ q : ℕ, DirichletCharacter ℂ q → ℝ)
    (hg_nn : ∀ q : ℕ, ∀ χ₀ : DirichletCharacter ℂ q, 0 ≤ g q χ₀)
    (hfg : ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 → ‖f χ‖ ≤ g χ.conductor χ.primitiveCharacter) :
    ‖∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter (· ≠ 1), f χ‖ ≤
      ∑ q ∈ d.divisors.filter (fun q => 1 < q),
        ∑ χ₀ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive), g q χ₀ := by
  let S_src := (Finset.univ : Finset (DirichletCharacter ℂ d)).filter (· ≠ 1)
  let S_tgt := (d.divisors.filter (fun q => 1 < q)).sigma fun q =>
    (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive)
  let emb : DirichletCharacter ℂ d → Σ q : ℕ, DirichletCharacter ℂ q :=
    fun χ => ⟨χ.conductor, χ.primitiveCharacter⟩
  have hemb_inj : Set.InjOn emb S_src := by
    intro χ₁ _ χ₂ _ h
    have h1 : χ₁.conductor = χ₂.conductor := congrArg Sigma.fst h
    have h2 : HEq χ₁.primitiveCharacter χ₂.primitiveCharacter := (Sigma.ext_iff.mp h).2
    exact conductor_primitive_injective h1 h2
  have hemb_sub : S_src.image emb ⊆ S_tgt := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨χ, hχ, rfl⟩
    have hne1 : χ ≠ 1 := (Finset.mem_filter.mp hχ).2
    have hdvd : χ.conductor ∣ d := DirichletCharacter.conductor_dvd_level χ
    have hpos : 0 < χ.conductor := Nat.pos_of_dvd_of_pos hdvd (NeZero.pos d)
    have hgt1 : 1 < χ.conductor := by
      by_contra hle
      have h1 : χ.conductor = 1 := by omega
      exact hne1 (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h1)
    have hprim : χ.primitiveCharacter.IsPrimitive := χ.primitiveCharacter_isPrimitive
    refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, NeZero.ne d⟩, hgt1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprim⟩⟩
  calc ‖∑ χ ∈ S_src, f χ‖
      ≤ ∑ χ ∈ S_src, ‖f χ‖ := norm_sum_le _ _
    _ ≤ ∑ χ ∈ S_src, g χ.conductor χ.primitiveCharacter :=
        Finset.sum_le_sum fun χ hχ => hfg χ (Finset.mem_filter.mp hχ).2
    _ = ∑ p ∈ S_src.image emb, g p.1 p.2 :=
        (Finset.sum_image (f := fun p : Σ q : ℕ, DirichletCharacter ℂ q => g p.1 p.2) hemb_inj).symm
    _ ≤ ∑ p ∈ S_tgt, g p.1 p.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hemb_sub (fun p _ _ => hg_nn p.1 p.2)
    _ = _ := Finset.sum_sigma _ _ _

/-- Exact cardinality `Fintype.card (DirichletCharacter ℂ q) = Nat.totient q` for `NeZero q`. -/
theorem card_dirichletCharacter_eq_totient_ms (q : ℕ) [NeZero q] :
    Fintype.card (DirichletCharacter ℂ q) = Nat.totient q := by
  have h := sum_dirichletChar_mul_conj_eq (q := q) 1 1
  simp only [Units.val_one, map_one, mul_one, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact_mod_cast h

/-- Generalized fiberwise grouping over ANY subset `S_sub ⊆ (Finset.univ).filter (· ≠ 1)`. -/
theorem norm_sum_subset_nonprincipal_le_sum_prim {d : ℕ} [NeZero d]
    (S_sub : Finset (DirichletCharacter ℂ d))
    (hsub : ∀ χ ∈ S_sub, χ ≠ 1)
    (f : DirichletCharacter ℂ d → ℂ)
    (g : ∀ q : ℕ, DirichletCharacter ℂ q → ℝ)
    (hg_nn : ∀ q : ℕ, ∀ χ₀ : DirichletCharacter ℂ q, 0 ≤ g q χ₀)
    (hfg : ∀ χ ∈ S_sub, ‖f χ‖ ≤ g χ.conductor χ.primitiveCharacter) :
    ‖∑ χ ∈ S_sub, f χ‖ ≤
      ∑ q ∈ d.divisors.filter (fun q => 1 < q),
        ∑ χ₀ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive), g q χ₀ := by
  have h1 := norm_sum_nonprincipal_le_sum_prim (d := d)
    (f := fun χ => if χ ∈ S_sub then f χ else 0) (g := g) hg_nn
    (fun χ _ => by
      by_cases hm : χ ∈ S_sub
      · rw [ite_eq_left hm]; exact hfg χ hm
      · rw [ite_eq_right hm, norm_zero]; exact hg_nn _ _)
  have heq : ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter (· ≠ 1),
        (if χ ∈ S_sub then f χ else 0) = ∑ χ ∈ S_sub, f χ := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext χ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨hsub χ h, h⟩⟩
  rwa [heq] at h1

/-! ### 4. Multiplicative Large Sieve restricted to multiples `q = g₂ * q'` -/

/-- Sharp Multiplicative Large Sieve over multiples `q = g₂ * q'` (`1 ≤ q' ≤ Q'`):
Farey spacing is `g₂ / (g₂ Q')^2 = 1 / (g₂ (Q')^2)`, saving a full factor `g₂` in the `Q^2` term! -/
theorem mult_large_sieve_Icc_dvd {M₁ M₂ g₂ Q' : ℕ}
    (hM : M₁ ≤ M₂) (hg₂ : 1 ≤ g₂) (hQ' : 1 ≤ Q') (a : ℕ → ℂ) :
    (∑ q' ∈ Finset.Icc 1 Q', (((g₂ * q' : ℕ) : ℝ) / (Nat.totient (g₂ * q') : ℝ)) *
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (g₂ * q'))).filter (·.IsPrimitive),
        ‖∑ n ∈ Finset.Icc M₁ M₂, a n * χ (n : ZMod (g₂ * q'))‖ ^ 2) ≤
      (((M₂ - M₁ : ℕ) : ℝ) + 2 * (g₂ : ℝ) * (Q' : ℝ) ^ 2) * ∑ n ∈ Finset.Icc M₁ M₂, ‖a n‖ ^ 2 := by
  haveI : ∀ q' : Fin Q', NeZero (g₂ * (q'.val + 1)) := fun q' => ⟨Nat.mul_ne_zero (by omega) (Nat.succ_ne_zero _)⟩
  let I := (q' : Fin Q') × (ZMod (g₂ * (q'.val + 1)))ˣ
  have hg₂_pos : (0 : ℝ) < (g₂ : ℝ) := by positivity
  have hQ'_pos : (0 : ℝ) < (Q' : ℝ) := by positivity
  let freq : I → ℝ := fun i =>
    (((i.2 : ZMod (g₂ * (i.1.val + 1))).val : ℕ) : ℝ) / ((g₂ * (i.1.val + 1) : ℕ) : ℝ)
  have hstep1 :
      (∑ q' ∈ Finset.Icc 1 Q', (((g₂ * q' : ℕ) : ℝ) / (Nat.totient (g₂ * q') : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (g₂ * q'))).filter (·.IsPrimitive),
          ‖∑ n ∈ Finset.Icc M₁ M₂, a n * χ (n : ZMod (g₂ * q'))‖ ^ 2) ≤
      ∑ i : I, ‖∑ k ∈ Finset.range (M₂ - M₁ + 1),
        a (M₁ + k) * Complex.exp (((2 * Real.pi * ((k : ℝ) * freq i) : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
    have hIcc :
        ∑ q' ∈ Finset.Icc 1 Q', (((g₂ * q' : ℕ) : ℝ) / (Nat.totient (g₂ * q') : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (g₂ * q'))).filter (·.IsPrimitive),
            ‖∑ n ∈ Finset.Icc M₁ M₂, a n * χ (n : ZMod (g₂ * q'))‖ ^ 2 =
        ∑ q' : Fin Q', (((g₂ * (q'.val + 1) : ℕ) : ℝ) / (Nat.totient (g₂ * (q'.val + 1)) : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (g₂ * (q'.val + 1)))).filter (·.IsPrimitive),
            ‖∑ n ∈ Finset.Icc M₁ M₂, a n * χ (n : ZMod (g₂ * (q'.val + 1)))‖ ^ 2 := by
      symm
      refine Finset.sum_bij (fun q' _ => q'.val + 1) ?_ ?_ ?_ ?_
      · intro q' _; exact Finset.mem_Icc.mpr ⟨by omega, q'.isLt⟩
      · intro q₁ _ q₂ _ heq; exact Fin.ext (by omega)
      · intro q' hq'
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hq'
        exact ⟨⟨q' - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
      · intro _ _; rfl
    rw [hIcc, Fintype.sum_sigma]
    refine Finset.sum_le_sum fun q' _ => ?_
    have : NeZero (g₂ * (q'.val + 1)) := ⟨Nat.mul_ne_zero (by omega) (Nat.succ_ne_zero _)⟩
    refine (prim_char_energy_le_additive (q := g₂ * (q'.val + 1)) (Finset.Icc M₁ M₂) a).trans_eq ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    have hshift :
        ∑ n ∈ Finset.Icc M₁ M₂, a n * ZMod.stdAddChar ((n : ZMod (g₂ * (q'.val + 1))) * (b : ZMod (g₂ * (q'.val + 1)))) =
        crossCuspExp ((M₁ : ℝ) * freq ⟨q', b⟩) *
          ∑ k ∈ Finset.range (M₂ - M₁ + 1),
            a (M₁ + k) * Complex.exp (((2 * Real.pi * ((k : ℝ) * freq ⟨q', b⟩) : ℝ) : ℂ) * Complex.I) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun n _ => n - M₁) ?_ ?_ ?_ ?_
      · intro n hn; exact Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hn; omega)
      · intro n₁ hn₁ n₂ hn₂ heq
        have := Finset.mem_Icc.mp hn₁; have := Finset.mem_Icc.mp hn₂; omega
      · intro k hk
        exact ⟨M₁ + k, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩, by omega⟩
      · intro n hn
        have hn1 : M₁ ≤ n := (Finset.mem_Icc.mp hn).1
        have hnk : M₁ + (n - M₁) = n := Nat.add_sub_cancel' hn1
        rw [hnk]
        have hchar : ZMod.stdAddChar ((n : ZMod (g₂ * (q'.val + 1))) * (b : ZMod (g₂ * (q'.val + 1)))) =
            crossCuspExp ((n : ℝ) * freq ⟨q', b⟩) := by
          have hb_eq : (b : ZMod (g₂ * (q'.val + 1))) = (((b : ZMod (g₂ * (q'.val + 1))).val : ℕ) : ZMod (g₂ * (q'.val + 1))) :=
            (ZMod.natCast_zmod_val _).symm
          have hprod : (n : ZMod (g₂ * (q'.val + 1))) * (b : ZMod (g₂ * (q'.val + 1))) =
              (((n * (b : ZMod (g₂ * (q'.val + 1))).val : ℕ) : ℤ) : ZMod (g₂ * (q'.val + 1))) := by
            rw [hb_eq]; simp
          rw [hprod, stdAddChar_intCast_eq_e (g₂ * (q'.val + 1))]
          dsimp only [freq]; congr 1; push_cast; ring
        have hphase : Complex.exp (((2 * Real.pi * (((n - M₁ : ℕ) : ℝ) * freq ⟨q', b⟩) : ℝ) : ℂ) * Complex.I) =
            crossCuspExp (((n - M₁ : ℕ) : ℝ) * freq ⟨q', b⟩) := by
          unfold crossCuspExp; congr 1; push_cast; ring
        rw [hchar, hphase]
        have hsum_r : (M₁ : ℝ) * freq ⟨q', b⟩ + ((n - M₁ : ℕ) : ℝ) * freq ⟨q', b⟩ = (n : ℝ) * freq ⟨q', b⟩ := by
          rw [← add_mul, show (M₁ : ℝ) + ((n - M₁ : ℕ) : ℝ) = (n : ℝ) by exact_mod_cast hnk]
        rw [← mul_assoc, mul_comm (crossCuspExp _) (a n), mul_assoc, ← crossCuspExp_add_eq, hsum_r]
    rw [hshift, norm_mul, crossCuspExp_norm, one_mul]
  let eI : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let x : Fin (Fintype.card I) → ℝ := fun j => freq (eI j)
  let δ : ℝ := 1 / ((g₂ : ℝ) * (Q' : ℝ) ^ 2)
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hsep : ∀ j₁ j₂ : Fin (Fintype.card I), j₁ ≠ j₂ →
      δ ≤ |x j₁ - x j₂ - ((round (x j₁ - x j₂) : ℤ) : ℝ)| := by
    intro j₁ j₂ hne
    have hi_ne : eI j₁ ≠ eI j₂ := fun h => hne (eI.injective h)
    let r₁ : ℕ := (eI j₁).1.val + 1
    let r₂ : ℕ := (eI j₂).1.val + 1
    let q₁ : ℕ := g₂ * r₁
    let q₂ : ℕ := g₂ * r₂
    let b₁ : ℕ := ((eI j₁).2 : ZMod q₁).val
    let b₂ : ℕ := ((eI j₂).2 : ZMod q₂).val
    have hr₁_pos : 0 < r₁ := Nat.succ_pos _
    have hr₂_pos : 0 < r₂ := Nat.succ_pos _
    have hr₁_le : r₁ ≤ Q' := (eI j₁).1.isLt
    have hr₂_le : r₂ ≤ Q' := (eI j₂).1.isLt
    have : NeZero q₁ := ⟨Nat.mul_ne_zero (by omega) hr₁_pos.ne'⟩
    have : NeZero q₂ := ⟨Nat.mul_ne_zero (by omega) hr₂_pos.ne'⟩
    have hb₁_lt : b₁ < q₁ := ZMod.val_lt _
    have hb₂_lt : b₂ < q₂ := ZMod.val_lt _
    have hcop₁ : Nat.Coprime b₁ q₁ := by
      have hu : IsUnit ((b₁ : ℕ) : ZMod q₁) := by
        dsimp only [b₁]; rw [ZMod.natCast_zmod_val]; exact Units.isUnit _
      exact (ZMod.isUnit_iff_coprime b₁ q₁).mp hu
    have hcop₂ : Nat.Coprime b₂ q₂ := by
      have hu : IsUnit ((b₂ : ℕ) : ZMod q₂) := by
        dsimp only [b₂]; rw [ZMod.natCast_zmod_val]; exact Units.isUnit _
      exact (ZMod.isUnit_iff_coprime b₂ q₂).mp hu
    let m : ℤ := round (x j₁ - x j₂)
    let num : ℤ := (b₁ : ℤ) * (r₂ : ℤ) - (b₂ : ℤ) * (r₁ : ℤ) - m * ((g₂ : ℤ) * (r₁ : ℤ) * (r₂ : ℤ))
    have hnum_ne : num ≠ 0 := by
      intro h0
      have hdiv_r1 : (r₁ : ℤ) ∣ (b₁ : ℤ) * (r₂ : ℤ) := by
        refine ⟨(b₂ : ℤ) + m * (g₂ : ℤ) * (r₂ : ℤ), ?_⟩
        linear_combination h0
      have hdiv_r2 : (r₂ : ℤ) ∣ (b₂ : ℤ) * (r₁ : ℤ) := by
        refine ⟨(b₁ : ℤ) - m * (g₂ : ℤ) * (r₁ : ℤ), ?_⟩
        linear_combination -h0
      have hr1_dvd_r2 : r₁ ∣ r₂ :=
        (hcop₁.coprime_dvd_right (dvd_mul_left r₁ g₂)).symm.dvd_of_dvd_mul_left (Int.ofNat_dvd.mp (by simpa using hdiv_r1))
      have hr2_dvd_r1 : r₂ ∣ r₁ :=
        (hcop₂.coprime_dvd_right (dvd_mul_left r₂ g₂)).symm.dvd_of_dvd_mul_left (Int.ofNat_dvd.mp (by simpa using hdiv_r2))
      have hreq : r₁ = r₂ := Nat.dvd_antisymm hr1_dvd_r2 hr2_dvd_r1
      have hfin_eq : (eI j₁).1 = (eI j₂).1 := Fin.ext (by dsimp only [r₁, r₂] at hreq; omega)
      have hb_dvd : (q₁ : ℤ) ∣ (b₁ : ℤ) - (b₂ : ℤ) := by
        have hr1_ne : (r₁ : ℤ) ≠ 0 := by positivity
        refine ⟨m, ?_⟩
        have hmul0 : ((b₁ : ℤ) - (b₂ : ℤ) - m * ((g₂ : ℤ) * (r₁ : ℤ))) * (r₁ : ℤ) = 0 := by
          have hr21 : (r₂ : ℤ) = (r₁ : ℤ) := by exact_mod_cast hreq.symm
          have h0' : (b₁ : ℤ) * (r₂ : ℤ) - (b₂ : ℤ) * (r₁ : ℤ) - m * ((g₂ : ℤ) * (r₁ : ℤ) * (r₂ : ℤ)) = 0 := h0
          rw [hr21] at h0'; linear_combination h0'
        have : (b₁ : ℤ) - (b₂ : ℤ) - m * ((g₂ : ℤ) * (r₁ : ℤ)) = 0 := (mul_eq_zero.mp hmul0).resolve_right hr1_ne
        dsimp only [q₁]; push_cast; linear_combination this
      have hb_eq : b₁ = b₂ := by
        obtain ⟨k, hk⟩ := hb_dvd
        have hlt1 : (b₁ : ℤ) < (q₁ : ℤ) := by exact_mod_cast hb₁_lt
        have hlt2 : (b₂ : ℤ) < (q₁ : ℤ) := by
          have hqeq : q₁ = q₂ := by dsimp only [q₁, q₂]; rw [hreq]
          exact_mod_cast (hqeq ▸ hb₂_lt)
        have hnn1 : (0 : ℤ) ≤ (b₁ : ℤ) := Nat.cast_nonneg _
        have hnn2 : (0 : ℤ) ≤ (b₂ : ℤ) := Nat.cast_nonneg _
        have hk0 : k = 0 := by nlinarith
        subst hk0; omega
      apply hi_ne
      rcases h1 : eI j₁ with ⟨s₁, u₁⟩
      rcases h2 : eI j₂ with ⟨s₂, u₂⟩
      rw [h1, h2] at hfin_eq
      subst hfin_eq
      congr 1
      apply Units.ext
      apply ZMod.val_injective
      have hbe1 : b₁ = (u₁ : ZMod (g₂ * (s₁.val + 1))).val := by dsimp only [b₁, q₁, r₁]; rw [h1]
      have hbe2 : b₂ = (u₂ : ZMod (g₂ * (s₁.val + 1))).val := by dsimp only [b₂, q₂, r₂]; rw [h2]
      rw [← hbe1, ← hbe2]; exact hb_eq
    have hdiff_eq : x j₁ - x j₂ - (m : ℝ) = (num : ℝ) / ((g₂ : ℝ) * (r₁ : ℝ) * (r₂ : ℝ)) := by
      dsimp only [x, freq, num, q₁, q₂, r₁, r₂, b₁, b₂]
      have h1 : ((eI j₁).1.val + 1 : ℝ) ≠ 0 := by positivity
      have h2 : ((eI j₂).1.val + 1 : ℝ) ≠ 0 := by positivity
      have hg : (g₂ : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [h1, h2, hg]
    rw [hdiff_eq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (g₂ : ℝ) * (r₁ : ℝ) * (r₂ : ℝ))]
    have hnum1 : (1 : ℝ) ≤ |(num : ℝ)| := by exact_mod_cast Int.one_le_abs hnum_ne
    have hden_le : (g₂ : ℝ) * (r₁ : ℝ) * (r₂ : ℝ) ≤ (g₂ : ℝ) * (Q' : ℝ) ^ 2 := by
      have h1 : (r₁ : ℝ) ≤ (Q' : ℝ) := by exact_mod_cast hr₁_le
      have h2 : (r₂ : ℝ) ≤ (Q' : ℝ) := by exact_mod_cast hr₂_le
      have hmul : (r₁ : ℝ) * (r₂ : ℝ) ≤ (Q' : ℝ) ^ 2 := by nlinarith only [h1, h2, hQ'_pos]
      calc (g₂ : ℝ) * (r₁ : ℝ) * (r₂ : ℝ) = (g₂ : ℝ) * ((r₁ : ℝ) * (r₂ : ℝ)) := by ring
        _ ≤ (g₂ : ℝ) * (Q' : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hmul hg₂_pos.le
    calc δ = 1 / ((g₂ : ℝ) * (Q' : ℝ) ^ 2) := rfl
      _ ≤ 1 / ((g₂ : ℝ) * (r₁ : ℝ) * (r₂ : ℝ)) := one_div_le_one_div_of_le (by positivity) hden_le
      _ ≤ |(num : ℝ)| / ((g₂ : ℝ) * (r₁ : ℝ) * (r₂ : ℝ)) := div_le_div_of_nonneg_right hnum1 (by positivity)
  have hs := Conjectures.Goldbach.SelbergSharpLargeSieve (Fintype.card I) (M₂ - M₁) x δ
    (fun k => a (M₁ + k)) hδ_pos hsep
  have hsum_I_eq :
      ∑ i : I, ‖∑ k ∈ Finset.range (M₂ - M₁ + 1),
        a (M₁ + k) * Complex.exp (((2 * Real.pi * ((k : ℝ) * freq i) : ℝ) : ℂ) * Complex.I)‖ ^ 2 =
      ∑ j : Fin (Fintype.card I), ‖∑ k ∈ Finset.range (M₂ - M₁ + 1),
        a (M₁ + k) * Complex.exp (((2 * Real.pi * ((k : ℝ) * x j) : ℝ) : ℂ) * Complex.I)‖ ^ 2 :=
    (Equiv.sum_comp eI _).symm
  have hmax : max (1 : ℝ) (2 / δ) = 2 * (g₂ : ℝ) * (Q' : ℝ) ^ 2 := by
    have h2d : 2 / δ = 2 * (g₂ : ℝ) * (Q' : ℝ) ^ 2 := by
      dsimp only [δ]; field_simp [hg₂_pos.ne', hQ'_pos.ne']
    rw [h2d]
    apply max_eq_right
    have hg1 : (1 : ℝ) ≤ (g₂ : ℝ) := by exact_mod_cast hg₂
    have hq1 : (1 : ℝ) ≤ (Q' : ℝ) := by exact_mod_cast hQ'
    have hq2 : (1 : ℝ) ≤ (Q' : ℝ) ^ 2 := one_le_pow₀ hq1
    nlinarith only [hg1, hq2]
  have hnorm_sum : ∑ k ∈ Finset.range (M₂ - M₁ + 1), ‖a (M₁ + k)‖ ^ 2 = ∑ n ∈ Finset.Icc M₁ M₂, ‖a n‖ ^ 2 := by
    refine Finset.sum_bij (fun k _ => M₁ + k) ?_ ?_ ?_ ?_
    · intro k hk; exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩
    · intro k₁ _ k₂ _ heq; omega
    · intro n hn; exact ⟨n - M₁, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hn; omega), Nat.add_sub_cancel' (Finset.mem_Icc.mp hn).1⟩
    · intro _ _; rfl
  rw [hmax, hnorm_sum] at hs
  exact hstep1.trans (hsum_I_eq.le.trans hs)

/-- Dyadic bilinear Multiplicative Large Sieve over multiples `q = g₂ * q'` (`Q₁' ≤ q' ≤ Q₂'`). -/
theorem mult_large_sieve_bilinear_Icc_dvd {M₁ M₂ K₁ K₂ g₂ Q₁' Q₂' : ℕ}
    (hM : M₁ ≤ M₂) (hK : K₁ ≤ K₂) (hg₂ : 1 ≤ g₂) (hQ₁' : 1 ≤ Q₁') (hQ' : Q₁' ≤ Q₂')
    (α β : ℕ → ℂ) :
    (∑ q' ∈ Finset.Icc Q₁' Q₂', (1 / (Nat.totient (g₂ * q') : ℝ)) *
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (g₂ * q'))).filter (·.IsPrimitive),
        ‖∑ m ∈ Finset.Icc M₁ M₂, α m * χ (m : ZMod (g₂ * q'))‖ *
          ‖∑ k ∈ Finset.Icc K₁ K₂, β k * χ (k : ZMod (g₂ * q'))‖) ≤
      (1 / ((g₂ : ℝ) * (Q₁' : ℝ))) *
        Real.sqrt ((((M₂ - M₁ : ℕ) : ℝ) + 2 * (g₂ : ℝ) * (Q₂' : ℝ) ^ 2) * ∑ m ∈ Finset.Icc M₁ M₂, ‖α m‖ ^ 2) *
        Real.sqrt ((((K₂ - K₁ : ℕ) : ℝ) + 2 * (g₂ : ℝ) * (Q₂' : ℝ) ^ 2) * ∑ k ∈ Finset.Icc K₁ K₂, ‖β k‖ ^ 2) := by
  have hgQ₁_pos : (0 : ℝ) < (g₂ : ℝ) * (Q₁' : ℝ) := by positivity
  have h1 :
      (∑ q' ∈ Finset.Icc Q₁' Q₂', (1 / (Nat.totient (g₂ * q') : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (g₂ * q'))).filter (·.IsPrimitive),
          ‖∑ m ∈ Finset.Icc M₁ M₂, α m * χ (m : ZMod (g₂ * q'))‖ *
            ‖∑ k ∈ Finset.Icc K₁ K₂, β k * χ (k : ZMod (g₂ * q'))‖) ≤
      (1 / ((g₂ : ℝ) * (Q₁' : ℝ))) *
        ∑ q' ∈ Finset.Icc 1 Q₂', (((g₂ * q' : ℕ) : ℝ) / (Nat.totient (g₂ * q') : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (g₂ * q'))).filter (·.IsPrimitive),
            ‖∑ m ∈ Finset.Icc M₁ M₂, α m * χ (m : ZMod (g₂ * q'))‖ *
              ‖∑ k ∈ Finset.Icc K₁ K₂, β k * χ (k : ZMod (g₂ * q'))‖ := by
    rw [Finset.mul_sum]
    have hsub :
        (∑ q' ∈ Finset.Icc Q₁' Q₂',
          (1 / ((g₂ : ℝ) * (Q₁' : ℝ))) * ((((g₂ * q' : ℕ) : ℝ) / (Nat.totient (g₂ * q') : ℝ)) *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (g₂ * q'))).filter (·.IsPrimitive),
              ‖∑ m ∈ Finset.Icc M₁ M₂, α m * χ (m : ZMod (g₂ * q'))‖ *
                ‖∑ k ∈ Finset.Icc K₁ K₂, β k * χ (k : ZMod (g₂ * q'))‖)) ≤
        ∑ q' ∈ Finset.Icc 1 Q₂',
          (1 / ((g₂ : ℝ) * (Q₁' : ℝ))) * ((((g₂ * q' : ℕ) : ℝ) / (Nat.totient (g₂ * q') : ℝ)) *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (g₂ * q'))).filter (·.IsPrimitive),
              ‖∑ m ∈ Finset.Icc M₁ M₂, α m * χ (m : ZMod (g₂ * q'))‖ *
                ‖∑ k ∈ Finset.Icc K₁ K₂, β k * χ (k : ZMod (g₂ * q'))‖) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun q' hq' => Finset.mem_Icc.mpr ⟨hQ₁'.trans (Finset.mem_Icc.mp hq').1, (Finset.mem_Icc.mp hq').2⟩)
        (fun _ _ _ => mul_nonneg (by positivity) (mul_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))))
    refine (Finset.sum_le_sum fun q' hq' => ?_).trans hsub
    have hq'_ge : (Q₁' : ℝ) ≤ (q' : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hq').1
    have hmul_ge : (g₂ : ℝ) * (Q₁' : ℝ) ≤ ((g₂ * q' : ℕ) : ℝ) := by
      rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left hq'_ge (by positivity)
    have hmul_pos : (0 : ℝ) < ((g₂ * q' : ℕ) : ℝ) := lt_of_lt_of_le hgQ₁_pos hmul_ge
    have hphi_pos : (0 : ℝ) < (Nat.totient (g₂ * q') : ℝ) :=
      Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.mul_pos (by omega) (by have := (Finset.mem_Icc.mp hq').1; omega)))
    have hcoef : 1 / (Nat.totient (g₂ * q') : ℝ) ≤
        (1 / ((g₂ : ℝ) * (Q₁' : ℝ))) * (((g₂ * q' : ℕ) : ℝ) / (Nat.totient (g₂ * q') : ℝ)) := by
      have : 1 / (Nat.totient (g₂ * q') : ℝ) =
          (1 / ((g₂ * q' : ℕ) : ℝ)) * (((g₂ * q' : ℕ) : ℝ) / (Nat.totient (g₂ * q') : ℝ)) := by
        field_simp [hmul_pos.ne', hphi_pos.ne']
      rw [this]
      exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hgQ₁_pos hmul_ge) (by positivity)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcoef (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  let S := (Finset.Icc 1 Q₂').sigma fun q' =>
    (Finset.univ : Finset (DirichletCharacter ℂ (g₂ * q'))).filter (·.IsPrimitive)
  let A : (Σ q' : ℕ, DirichletCharacter ℂ (g₂ * q')) → ℝ := fun p =>
    Real.sqrt (((g₂ * p.1 : ℕ) : ℝ) / (Nat.totient (g₂ * p.1) : ℝ)) *
      ‖∑ m ∈ Finset.Icc M₁ M₂, α m * p.2 (m : ZMod (g₂ * p.1))‖
  let B : (Σ q' : ℕ, DirichletCharacter ℂ (g₂ * q')) → ℝ := fun p =>
    Real.sqrt (((g₂ * p.1 : ℕ) : ℝ) / (Nat.totient (g₂ * p.1) : ℝ)) *
      ‖∑ k ∈ Finset.Icc K₁ K₂, β k * p.2 (k : ZMod (g₂ * p.1))‖
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq S A B
  have hLHS_S :
      ∑ q' ∈ Finset.Icc 1 Q₂', (((g₂ * q' : ℕ) : ℝ) / (Nat.totient (g₂ * q') : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (g₂ * q'))).filter (·.IsPrimitive),
          ‖∑ m ∈ Finset.Icc M₁ M₂, α m * χ (m : ZMod (g₂ * q'))‖ *
            ‖∑ k ∈ Finset.Icc K₁ K₂, β k * χ (k : ZMod (g₂ * q'))‖ =
      ∑ p ∈ S, A p * B p := by
    dsimp only [S]
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun q' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ => ?_
    dsimp only [A, B]
    have hsq : Real.sqrt (((g₂ * q' : ℕ) : ℝ) / (Nat.totient (g₂ * q') : ℝ)) *
        Real.sqrt (((g₂ * q' : ℕ) : ℝ) / (Nat.totient (g₂ * q') : ℝ)) =
        ((g₂ * q' : ℕ) : ℝ) / (Nat.totient (g₂ * q') : ℝ) := Real.mul_self_sqrt (by positivity)
    calc (((g₂ * q' : ℕ) : ℝ) / (Nat.totient (g₂ * q') : ℝ)) * (‖_‖ * ‖_‖)
        = (Real.sqrt (((g₂ * q' : ℕ) : ℝ) / (Nat.totient (g₂ * q') : ℝ)) *
            Real.sqrt (((g₂ * q' : ℕ) : ℝ) / (Nat.totient (g₂ * q') : ℝ))) * (‖_‖ * ‖_‖) := by rw [hsq]
      _ = _ := by ring
  have hA_sq : ∑ p ∈ S, A p ^ 2 =
      ∑ q' ∈ Finset.Icc 1 Q₂', (((g₂ * q' : ℕ) : ℝ) / (Nat.totient (g₂ * q') : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (g₂ * q'))).filter (·.IsPrimitive),
          ‖∑ m ∈ Finset.Icc M₁ M₂, α m * χ (m : ZMod (g₂ * q'))‖ ^ 2 := by
    dsimp only [S]; rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun q' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ => ?_
    dsimp only [A]; rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hB_sq : ∑ p ∈ S, B p ^ 2 =
      ∑ q' ∈ Finset.Icc 1 Q₂', (((g₂ * q' : ℕ) : ℝ) / (Nat.totient (g₂ * q') : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (g₂ * q'))).filter (·.IsPrimitive),
          ‖∑ k ∈ Finset.Icc K₁ K₂, β k * χ (k : ZMod (g₂ * q'))‖ ^ 2 := by
    dsimp only [S]; rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun q' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ => ?_
    dsimp only [B]; rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hS_le : ∑ p ∈ S, A p * B p ≤
      Real.sqrt ((((M₂ - M₁ : ℕ) : ℝ) + 2 * (g₂ : ℝ) * (Q₂' : ℝ) ^ 2) * ∑ m ∈ Finset.Icc M₁ M₂, ‖α m‖ ^ 2) *
      Real.sqrt ((((K₂ - K₁ : ℕ) : ℝ) + 2 * (g₂ : ℝ) * (Q₂' : ℝ) ^ 2) * ∑ k ∈ Finset.Icc K₁ K₂, ‖β k‖ ^ 2) := by
    have hAB_nn : 0 ≤ ∑ p ∈ S, A p * B p :=
      Finset.sum_nonneg fun p _ => mul_nonneg (by dsimp [A]; positivity) (by dsimp [B]; positivity)
    have hA_le := mult_large_sieve_Icc_dvd hM hg₂ (hQ₁'.trans hQ') α
    have hB_le := mult_large_sieve_Icc_dvd hK hg₂ (hQ₁'.trans hQ') β
    rw [← hA_sq] at hA_le; rw [← hB_sq] at hB_le
    have hsq_le : (∑ p ∈ S, A p * B p) ^ 2 ≤
        ((((M₂ - M₁ : ℕ) : ℝ) + 2 * (g₂ : ℝ) * (Q₂' : ℝ) ^ 2) * ∑ m ∈ Finset.Icc M₁ M₂, ‖α m‖ ^ 2) *
        ((((K₂ - K₁ : ℕ) : ℝ) + 2 * (g₂ : ℝ) * (Q₂' : ℝ) ^ 2) * ∑ k ∈ Finset.Icc K₁ K₂, ‖β k‖ ^ 2) :=
      hCS.trans (mul_le_mul hA_le hB_le (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    calc ∑ p ∈ S, A p * B p = Real.sqrt ((∑ p ∈ S, A p * B p) ^ 2) := (Real.sqrt_sq hAB_nn).symm
      _ ≤ Real.sqrt _ := Real.sqrt_le_sqrt hsq_le
      _ = _ := Real.sqrt_mul (by positivity) _
  rw [hLHS_S] at h1
  calc _ ≤ (1 / ((g₂ : ℝ) * (Q₁' : ℝ))) * ∑ p ∈ S, A p * B p := h1
    _ ≤ (1 / ((g₂ : ℝ) * (Q₁' : ℝ))) * (_ * _) := mul_le_mul_of_nonneg_left hS_le (by positivity)
    _ = _ := by ring

end
end Bfi47
