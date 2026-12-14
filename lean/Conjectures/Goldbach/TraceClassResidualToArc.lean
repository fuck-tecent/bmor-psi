import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Coprime.Lemmas

theorem Conjectures.Goldbach.TraceClassResidualToArc : (by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t:ℝ):ℂ)*Complex.I)

    ∀ X q : ℕ, 0 < X → 0 < q → ∀ a : ℤ, ∀ β : ℝ,
    ∀ u : ℕ → ℂ, (∀ p, Nat.Prime p → ‖u p‖ ≤ 2) →
    ∀ M : ℕ → ℕ → ℂ, ∀ E : ℝ, 0 ≤ E →
    let R := (Finset.range q).filter fun r => Nat.Coprime r q
    let v := fun j : ℕ => if Nat.Prime j then u j * (Real.log j:ℂ) else 0
    let d := fun r j : ℕ =>
      (if j % q = r ∧ ¬ j ∣ 229*q then v j else 0) - M r j
    (∀ r ∈ R, ∀ y ∈ Finset.Icc 1 X, ‖∑ j ∈ Finset.Icc 1 y, d r j‖ ≤ E) →
    ‖(∑ j ∈ Finset.Icc 1 X, v j * e (((a:ℝ)/q+β)*j)) -
     (∑ r ∈ R, e ((a:ℝ)*r/q) * ∑ j ∈ Finset.Icc 1 X, M r j * e (β*j))‖ ≤
      (1+2*Real.pi*X*|β|)*Nat.totient q*E + 2*Real.log (229*(q:ℝ))) := by
  classical
  intro e X q hX hq a β u hu M E hE R v d h

  have he_norm : ∀ t : ℝ, ‖e t‖ = 1 := fun t =>
    Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t)
  have he_add : ∀ s t : ℝ, e (s + t) = e s * e t := by
    intro s t
    dsimp only [e]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have he_int : ∀ n : ℤ, e (n : ℝ) = 1 := by
    intro n
    dsimp only [e]
    have h1 : ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I =
        (n : ℂ) * (2 * ↑Real.pi * Complex.I) := by push_cast; ring
    rw [h1, Complex.exp_int_mul_two_pi_mul_I]

  have hlog0 : ∀ j : ℕ, 1 ≤ j → 0 ≤ Real.log (j : ℝ) := fun j hj =>
    Real.log_nonneg (by exact_mod_cast hj)

  have hv_le : ∀ j : ℕ, Nat.Prime j → ‖v j‖ ≤ 2 * Real.log (j : ℝ) := by
    intro j hj
    have hvj : v j = u j * (Real.log j : ℂ) := by dsimp only [v]; exact if_pos hj
    rw [hvj, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hl : 0 ≤ Real.log (j : ℝ) := hlog0 j (by have := Nat.Prime.two_le hj; omega)
    calc ‖u j‖ * |Real.log (j : ℝ)|
        ≤ 2 * |Real.log (j : ℝ)| := mul_le_mul_of_nonneg_right (hu j hj) (abs_nonneg _)
      _ = 2 * Real.log (j : ℝ) := by rw [abs_of_nonneg hl]

  have hlog_sum : ∀ (n : ℕ) (S : Finset ℕ), 0 < n →
      (∀ j ∈ S, Nat.Prime j ∧ j ∣ n) →
      ∑ j ∈ S, Real.log (j : ℝ) ≤ Real.log (n : ℝ) := by
    intro n S hn hS
    have hprod_dvd : (∏ j ∈ S, j) ∣ n := by
      have hz : (∏ j ∈ S, (j : ℤ)) ∣ (n : ℤ) := by
        refine Finset.prod_dvd_of_coprime ?_ ?_
        · intro p hp p' hp' hne
          have hpp : Nat.Prime p := (hS p hp).1
          have hp'p : Nat.Prime p' := (hS p' hp').1
          have hcop : p.Coprime p' := (Nat.Prime.coprime_iff_not_dvd hpp).mpr (by
            intro hdvd
            exact hne ((Nat.dvd_prime_two_le hp'p (Nat.Prime.two_le hpp)).mp hdvd))
          exact Nat.Coprime.isCoprime hcop
        · intro j hj
          exact_mod_cast (hS j hj).2
      have hz' : ((∏ j ∈ S, j : ℕ) : ℤ) ∣ (n : ℤ) := by rw [Nat.cast_prod]; exact hz
      exact Int.natCast_dvd_natCast.mp hz'
    have hle : (∏ j ∈ S, j) ≤ n := Nat.le_of_dvd hn hprod_dvd
    have hpos : (0 : ℝ) < ∏ j ∈ S, (j : ℝ) :=
      Finset.prod_pos fun j hj => by
        have h2 : 2 ≤ j := Nat.Prime.two_le (hS j hj).1
        exact_mod_cast (by omega : 0 < j)
    have hne : ∀ j ∈ S, (j : ℝ) ≠ 0 := by
      intro j hj
      have h2 : 2 ≤ j := Nat.Prime.two_le (hS j hj).1
      exact_mod_cast (by omega : j ≠ 0)
    have hcast : ∏ j ∈ S, (j : ℝ) = ((∏ j ∈ S, j : ℕ) : ℝ) := (Nat.cast_prod id S).symm
    calc ∑ j ∈ S, Real.log (j : ℝ)
        = Real.log (∏ j ∈ S, (j : ℝ)) := (Real.log_prod hne).symm
      _ = Real.log ((∏ j ∈ S, j : ℕ) : ℝ) := by rw [hcast]
      _ ≤ Real.log (n : ℝ) := by
        refine Real.log_le_log ?_ (by exact_mod_cast hle)
        rw [← hcast]; exact hpos

  have hAbel : ∀ (f : ℕ → ℂ) (g : ℕ → ℂ) (c : ℝ),
      (∀ y ∈ Finset.Icc 1 X, ‖∑ j ∈ Finset.Icc 1 y, f j‖ ≤ E) →
      (∀ j, ‖g j‖ ≤ 1) → (∀ j, ‖g (j + 1) - g j‖ ≤ c) → 0 ≤ c →
      ‖∑ j ∈ Finset.Icc 1 X, f j * g j‖ ≤ (1 + (X : ℝ) * c) * E := by
    intro f g c hf hg hgc hc
    let F : ℕ → ℂ := fun y => ∑ j ∈ Finset.Icc 1 y, f j
    have hkey : ∀ n : ℕ, (∑ j ∈ Finset.Icc 1 n, f j * g j) - F n * g n =
        ∑ j ∈ Finset.Ico 1 n, F j * (g j - g (j + 1)) := by
      intro n
      induction n with
      | zero => simp [F]
      | succ n ih =>
        have h1 : (∑ j ∈ Finset.Icc 1 (n + 1), f j * g j) =
            (∑ j ∈ Finset.Icc 1 n, f j * g j) + f (n + 1) * g (n + 1) :=
          Finset.sum_Icc_succ_top (by omega) _
        have h2 : F (n + 1) = F n + f (n + 1) := Finset.sum_Icc_succ_top (by omega) _
        have h3 : (∑ j ∈ Finset.Ico 1 (n + 1), F j * (g j - g (j + 1))) =
            (∑ j ∈ Finset.Ico 1 n, F j * (g j - g (j + 1))) + F n * (g n - g (n + 1)) := by
          by_cases hn : 1 ≤ n
          · exact Finset.sum_Ico_succ_top hn _
          · have hn0 : n = 0 := by omega
            subst hn0
            simp [F]
        rw [h1, h2, h3, ← ih]
        ring
    have hFX : ‖F X‖ ≤ E := hf X (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have hFy : ∀ j ∈ Finset.Ico 1 X, ‖F j‖ ≤ E := fun j hj =>
      hf j (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hj).1,
        le_of_lt (Finset.mem_Ico.mp hj).2⟩)
    have hcard : (Finset.Ico 1 X).card ≤ X := by
      calc (Finset.Ico 1 X).card ≤ (Finset.range X).card :=
            Finset.card_le_card fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
        _ = X := Finset.card_range X
    have hsum : ‖∑ j ∈ Finset.Ico 1 X, F j * (g j - g (j + 1))‖ ≤ (X : ℝ) * (E * c) := by
      calc ‖∑ j ∈ Finset.Ico 1 X, F j * (g j - g (j + 1))‖
          ≤ ∑ j ∈ Finset.Ico 1 X, ‖F j * (g j - g (j + 1))‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.Ico 1 X, E * c := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [norm_mul, norm_sub_rev]
            exact mul_le_mul (hFy j hj) (hgc j) (norm_nonneg _) hE
        _ = ((Finset.Ico 1 X).card : ℝ) * (E * c) := by simp
        _ ≤ (X : ℝ) * (E * c) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg hE hc)
    calc ‖∑ j ∈ Finset.Icc 1 X, f j * g j‖
        ≤ ‖(∑ j ∈ Finset.Icc 1 X, f j * g j) - F X * g X‖ + ‖F X * g X‖ := by
            have h0 : (∑ j ∈ Finset.Icc 1 X, f j * g j) =
                ((∑ j ∈ Finset.Icc 1 X, f j * g j) - F X * g X) + F X * g X := by ring
            conv_lhs => rw [h0]
            exact norm_add_le _ _
      _ = ‖∑ j ∈ Finset.Ico 1 X, F j * (g j - g (j + 1))‖ + ‖F X‖ * ‖g X‖ := by
            rw [hkey X, norm_mul]
      _ ≤ (X : ℝ) * (E * c) + E * 1 := by
            refine add_le_add hsum ?_
            exact mul_le_mul hFX (hg X) (norm_nonneg _) hE
      _ = (1 + (X : ℝ) * c) * E := by ring

  have hg1 : ∀ j : ℕ, ‖e (β * (j : ℝ))‖ ≤ 1 := fun j => by rw [he_norm]
  have hg2 : ∀ j : ℕ, ‖e (β * ((j + 1 : ℕ) : ℝ)) - e (β * (j : ℝ))‖ ≤ 2 * Real.pi * |β| := by
    intro j
    have hfac : e (β * ((j + 1 : ℕ) : ℝ)) - e (β * (j : ℝ)) =
        e (β * (j : ℝ)) * (e β - 1) := by
      have hh : β * ((j + 1 : ℕ) : ℝ) = β * (j : ℝ) + β := by push_cast; ring
      rw [hh, he_add]
      ring
    rw [hfac, norm_mul, he_norm, one_mul]
    have h1 : e β - 1 = Complex.exp (Complex.I * ↑(2 * Real.pi * β)) - 1 := by
      dsimp only [e]
      congr 1
      ring
    rw [h1]
    calc ‖Complex.exp (Complex.I * ↑(2 * Real.pi * β)) - 1‖
        ≤ ‖(2 * Real.pi * β : ℝ)‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
      _ = 2 * Real.pi * |β| := by
          rw [Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

  have hD : ∀ r ∈ R, ‖∑ j ∈ Finset.Icc 1 X, d r j * e (β * (j : ℝ))‖ ≤
      (1 + (X : ℝ) * (2 * Real.pi * |β|)) * E := fun r hr =>
    hAbel (d r) (fun j => e (β * (j : ℝ))) (2 * Real.pi * |β|)
      (fun y hy => h r hr y hy) hg1 hg2 (by positivity)

  have hpt : ∀ r j : ℕ, (if j % q = r then v j else 0) =
      d r j + M r j + (if j % q = r ∧ j ∣ 229 * q then v j else 0) := by
    intro r j
    dsimp only [d]
    by_cases h1 : j % q = r
    · by_cases h2 : j ∣ 229 * q
      · simp [h1, h2] <;> ring
      · simp [h1, h2] <;> ring
    · simp [h1] <;> ring

  have hite : ∀ (P Q : Prop) [Decidable P] [Decidable Q] (x : ℝ),
      (if P ∧ Q then x else 0) = (if P then (if Q then x else 0) else 0) := by
    intro P Q _ _ x
    by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

  let W : ℕ → ℂ := fun r => ∑ j ∈ Finset.Icc 1 X, (if j % q = r then v j else 0) * e (β * (j : ℝ))
  let Z : ℕ → ℂ := fun r =>
    ∑ j ∈ Finset.Icc 1 X, (if j % q = r ∧ j ∣ 229 * q then v j else 0) * e (β * (j : ℝ))
  let D : ℕ → ℂ := fun r => ∑ j ∈ Finset.Icc 1 X, d r j * e (β * (j : ℝ))
  let T' : ℕ → ℂ := fun r => ∑ j ∈ Finset.Icc 1 X, M r j * e (β * (j : ℝ))

  have hW : ∀ r : ℕ, W r = D r + T' r + Z r := by
    intro r
    dsimp only [W, D, T', Z]
    have hsum : (∑ j ∈ Finset.Icc 1 X, (if j % q = r then v j else 0) * e (β * (j : ℝ))) =
        ∑ j ∈ Finset.Icc 1 X, ((d r j * e (β * (j : ℝ)) + M r j * e (β * (j : ℝ))) +
          (if j % q = r ∧ j ∣ 229 * q then v j else 0) * e (β * (j : ℝ))) :=
      Finset.sum_congr rfl fun j _ => by rw [hpt r j]; ring
    rw [hsum, Finset.sum_add_distrib, Finset.sum_add_distrib]

  have hS : (∑ j ∈ Finset.Icc 1 X, v j * e ((↑a / ↑q + β) * (j : ℝ))) =
      ∑ r ∈ Finset.range q, e ((a : ℝ) * (r : ℝ) / (q : ℝ)) * W r := by
    have hterm : ∀ j ∈ Finset.Icc 1 X, v j * e ((↑a / ↑q + β) * (j : ℝ)) =
        ∑ r ∈ Finset.range q, if j % q = r then
          v j * e ((a : ℝ) * (r : ℝ) / (q : ℝ)) * e (β * (j : ℝ)) else 0 := by
      intro j _
      have h1 : ((a : ℝ) / (q : ℝ) + β) * (j : ℝ) =
          (a : ℝ) * (j : ℝ) / (q : ℝ) + β * (j : ℝ) := by ring
      have h2 : (a : ℝ) * (j : ℝ) / (q : ℝ) =
          (a : ℝ) * ((j % q : ℕ) : ℝ) / (q : ℝ) + ((a * (j / q : ℕ) : ℤ) : ℝ) := by
        have hdm : (j : ℝ) = (q : ℝ) * ((j / q : ℕ) : ℝ) + ((j % q : ℕ) : ℝ) := by
          exact_mod_cast (Nat.div_add_mod j q).symm
        have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
        have hmul : (a : ℝ) * (j : ℝ) =
            (a : ℝ) * ((j % q : ℕ) : ℝ) + (q : ℝ) * ((a * (j / q : ℕ) : ℤ) : ℝ) := by
          have hk : ((a * (j / q : ℕ) : ℤ) : ℝ) = (a : ℝ) * ((j / q : ℕ) : ℝ) := by
            rw [Int.cast_mul, Int.cast_natCast]
          rw [hdm, hk]; ring
        rw [hmul, add_div, mul_div_cancel_left₀ _ hq0]
      have h3 : e ((a : ℝ) * (j : ℝ) / (q : ℝ)) =
          e ((a : ℝ) * ((j % q : ℕ) : ℝ) / (q : ℝ)) := by
        rw [h2, he_add, he_int, mul_one]
      rw [h1, he_add, h3]
      symm
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (Nat.mod_lt j hq))]
      ring
    calc (∑ j ∈ Finset.Icc 1 X, v j * e ((↑a / ↑q + β) * (j : ℝ)))
        = ∑ j ∈ Finset.Icc 1 X, ∑ r ∈ Finset.range q, if j % q = r then
            v j * e ((a : ℝ) * (r : ℝ) / (q : ℝ)) * e (β * (j : ℝ)) else 0 :=
          Finset.sum_congr rfl hterm
      _ = ∑ r ∈ Finset.range q, ∑ j ∈ Finset.Icc 1 X, if j % q = r then
            v j * e ((a : ℝ) * (r : ℝ) / (q : ℝ)) * e (β * (j : ℝ)) else 0 := Finset.sum_comm
      _ = ∑ r ∈ Finset.range q, e ((a : ℝ) * (r : ℝ) / (q : ℝ)) * W r := by
          refine Finset.sum_congr rfl fun r _ => ?_
          dsimp only [W]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> ring

  have hdiff : (∑ j ∈ Finset.Icc 1 X, v j * e ((↑a / ↑q + β) * (j : ℝ))) -
      (∑ r ∈ R, e ((a : ℝ) * (r : ℝ) / (q : ℝ)) * T' r) =
      (∑ r ∈ Finset.range q with ¬Nat.Coprime r q, e ((a : ℝ) * (r : ℝ) / (q : ℝ)) * W r) +
      (∑ r ∈ R, e ((a : ℝ) * (r : ℝ) / (q : ℝ)) * (D r + Z r)) := by
    rw [hS]
    have hsplit : (∑ r ∈ R, e ((a : ℝ) * (r : ℝ) / (q : ℝ)) * W r) +
        (∑ r ∈ Finset.range q with ¬Nat.Coprime r q, e ((a : ℝ) * (r : ℝ) / (q : ℝ)) * W r) =
        ∑ r ∈ Finset.range q, e ((a : ℝ) * (r : ℝ) / (q : ℝ)) * W r :=
      Finset.sum_filter_add_sum_filter_not (Finset.range q) (fun r => Nat.Coprime r q)
        (fun r => e ((a : ℝ) * (r : ℝ) / (q : ℝ)) * W r)
    have hsub : (∑ r ∈ R, e ((a : ℝ) * (r : ℝ) / (q : ℝ)) * W r) -
        (∑ r ∈ R, e ((a : ℝ) * (r : ℝ) / (q : ℝ)) * T' r) =
        ∑ r ∈ R, e ((a : ℝ) * (r : ℝ) / (q : ℝ)) * (D r + Z r) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hW r]
      ring
    calc (∑ r ∈ Finset.range q, e ((a : ℝ) * (r : ℝ) / (q : ℝ)) * W r) -
          (∑ r ∈ R, e ((a : ℝ) * (r : ℝ) / (q : ℝ)) * T' r)
        = ((∑ r ∈ R, e ((a : ℝ) * (r : ℝ) / (q : ℝ)) * W r) +
            (∑ r ∈ Finset.range q with ¬Nat.Coprime r q,
              e ((a : ℝ) * (r : ℝ) / (q : ℝ)) * W r)) -
          (∑ r ∈ R, e ((a : ℝ) * (r : ℝ) / (q : ℝ)) * T' r) := by rw [← hsplit]
      _ = (∑ r ∈ Finset.range q with ¬Nat.Coprime r q,
            e ((a : ℝ) * (r : ℝ) / (q : ℝ)) * W r) +
          ((∑ r ∈ R, e ((a : ℝ) * (r : ℝ) / (q : ℝ)) * W r) -
            (∑ r ∈ R, e ((a : ℝ) * (r : ℝ) / (q : ℝ)) * T' r)) := by ring
      _ = _ := by rw [hsub]

  have hD_bound : (∑ r ∈ R, ‖D r‖) ≤
      (R.card : ℝ) * ((1 + (X : ℝ) * (2 * Real.pi * |β|)) * E) := by
    calc (∑ r ∈ R, ‖D r‖)
        ≤ ∑ _r ∈ R, (1 + (X : ℝ) * (2 * Real.pi * |β|)) * E :=
          Finset.sum_le_sum fun r hr => hD r hr
      _ = (R.card : ℝ) * ((1 + (X : ℝ) * (2 * Real.pi * |β|)) * E) := by simp

  have hnn229 : ∀ j : ℕ, 0 ≤ (if Nat.Prime j ∧ j ∣ 229 then 2 * Real.log (j : ℝ) else 0) := by
    intro j
    by_cases hp : Nat.Prime j ∧ j ∣ 229
    · rw [if_pos hp]
      exact mul_nonneg (by norm_num)
        (hlog0 j (by have := Nat.Prime.two_le hp.1; omega))
    · rw [if_neg hp]

  have hZ_bound : (∑ r ∈ R, ‖Z r‖) ≤ 2 * Real.log (229 : ℝ) := by
    have h1 : ∀ r : ℕ, ‖Z r‖ ≤ ∑ j ∈ Finset.Icc 1 X,
        (if j % q = r ∧ j ∣ 229 * q then ‖v j‖ else 0) := by
      intro r
      dsimp only [Z]
      calc ‖∑ j ∈ Finset.Icc 1 X,
              (if j % q = r ∧ j ∣ 229 * q then v j else 0) * e (β * (j : ℝ))‖
          ≤ ∑ j ∈ Finset.Icc 1 X,
              ‖(if j % q = r ∧ j ∣ 229 * q then v j else 0) * e (β * (j : ℝ))‖ :=
            norm_sum_le _ _
        _ = ∑ j ∈ Finset.Icc 1 X, (if j % q = r ∧ j ∣ 229 * q then ‖v j‖ else 0) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs <;> simp [he_norm]
    have hpt2 : ∀ j : ℕ, (if j % q ∈ R then (if j ∣ 229 * q then ‖v j‖ else 0) else 0) ≤
        (if Nat.Prime j ∧ j ∣ 229 then 2 * Real.log (j : ℝ) else 0) := by
      intro j
      by_cases hmem : j % q ∈ R
      · by_cases hjj : j ∣ 229 * q
        · have hcopq : Nat.Coprime (j % q) q := (Finset.mem_filter.mp hmem).2
          have hcopj : Nat.Coprime j q := (ZMod.coprime_mod_iff_coprime j q).mp hcopq
          have hdvd229 : j ∣ 229 :=
            Nat.Coprime.dvd_of_dvd_mul_left hcopj (by rw [mul_comm]; exact hjj)
          by_cases hj : Nat.Prime j
          · rw [if_pos hmem, if_pos hjj, if_pos ⟨hj, hdvd229⟩]
            exact hv_le j hj
          · have hv0 : v j = 0 := by dsimp only [v]; exact if_neg hj
            rw [if_pos hmem, if_pos hjj, hv0, norm_zero]
            exact hnn229 j
        · rw [if_pos hmem, if_neg hjj]
          exact hnn229 j
      · rw [if_neg hmem]
        exact hnn229 j
    calc (∑ r ∈ R, ‖Z r‖)
        ≤ ∑ r ∈ R, ∑ j ∈ Finset.Icc 1 X, (if j % q = r ∧ j ∣ 229 * q then ‖v j‖ else 0) :=
          Finset.sum_le_sum fun r _ => h1 r
      _ = ∑ j ∈ Finset.Icc 1 X, ∑ r ∈ R,
            (if j % q = r ∧ j ∣ 229 * q then ‖v j‖ else 0) := Finset.sum_comm
      _ = ∑ j ∈ Finset.Icc 1 X,
            (if j % q ∈ R then (if j ∣ 229 * q then ‖v j‖ else 0) else 0) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hstep : (∑ r ∈ R, (if j % q = r ∧ j ∣ 229 * q then ‖v j‖ else 0)) =
              ∑ r ∈ R, (if j % q = r then (if j ∣ 229 * q then ‖v j‖ else 0) else 0) :=
            Finset.sum_congr rfl fun r _ => hite (j % q = r) (j ∣ 229 * q) ‖v j‖
          rw [hstep]
          exact Finset.sum_ite_eq R (j % q) (fun _ => if j ∣ 229 * q then ‖v j‖ else 0)
      _ ≤ ∑ j ∈ Finset.Icc 1 X,
            (if Nat.Prime j ∧ j ∣ 229 then 2 * Real.log (j : ℝ) else 0) :=
          Finset.sum_le_sum fun j _ => hpt2 j
      _ = 2 * ∑ j ∈ (Finset.Icc 1 X).filter (fun j => Nat.Prime j ∧ j ∣ 229),
            Real.log (j : ℝ) := by
          rw [Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> ring
      _ ≤ 2 * Real.log (229 : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact hlog_sum 229 _ (by norm_num) fun j hj => (Finset.mem_filter.mp hj).2

  have hnnq : ∀ j : ℕ, 0 ≤ (if Nat.Prime j ∧ j ∣ q then 2 * Real.log (j : ℝ) else 0) := by
    intro j
    by_cases hp : Nat.Prime j ∧ j ∣ q
    · rw [if_pos hp]
      exact mul_nonneg (by norm_num)
        (hlog0 j (by have := Nat.Prime.two_le hp.1; omega))
    · rw [if_neg hp]

  have hN_bound : (∑ r ∈ Finset.range q with ¬Nat.Coprime r q,
      ‖e ((a : ℝ) * (r : ℝ) / (q : ℝ)) * W r‖) ≤ 2 * Real.log (q : ℝ) := by
    have h1 : ∀ r : ℕ, ‖e ((a : ℝ) * (r : ℝ) / (q : ℝ)) * W r‖ ≤
        ∑ j ∈ Finset.Icc 1 X, (if j % q = r then ‖v j‖ else 0) := by
      intro r
      rw [norm_mul, he_norm, one_mul]
      dsimp only [W]
      calc ‖∑ j ∈ Finset.Icc 1 X, (if j % q = r then v j else 0) * e (β * (j : ℝ))‖
          ≤ ∑ j ∈ Finset.Icc 1 X, ‖(if j % q = r then v j else 0) * e (β * (j : ℝ))‖ :=
            norm_sum_le _ _
        _ = ∑ j ∈ Finset.Icc 1 X, (if j % q = r then ‖v j‖ else 0) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs <;> simp [he_norm]
    have hpt3 : ∀ j : ℕ, (if j % q ∈ (Finset.range q).filter (fun r => ¬Nat.Coprime r q) then
          ‖v j‖ else 0) ≤
        (if Nat.Prime j ∧ j ∣ q then 2 * Real.log (j : ℝ) else 0) := by
      intro j
      by_cases hmem : j % q ∈ (Finset.range q).filter (fun r => ¬Nat.Coprime r q)
      · by_cases hj : Nat.Prime j
        · have hnc : ¬Nat.Coprime (j % q) q := (Finset.mem_filter.mp hmem).2
          have hncj : ¬Nat.Coprime j q := fun hh =>
            hnc ((ZMod.coprime_mod_iff_coprime j q).mpr hh)
          have hdvd : j ∣ q := by
            by_contra hnd
            exact hncj ((Nat.Prime.coprime_iff_not_dvd hj).mpr hnd)
          rw [if_pos hmem, if_pos ⟨hj, hdvd⟩]
          exact hv_le j hj
        · have hv0 : v j = 0 := by dsimp only [v]; exact if_neg hj
          rw [if_pos hmem, hv0, norm_zero]
          exact hnnq j
      · rw [if_neg hmem]
        exact hnnq j
    calc (∑ r ∈ Finset.range q with ¬Nat.Coprime r q,
            ‖e ((a : ℝ) * (r : ℝ) / (q : ℝ)) * W r‖)
        ≤ ∑ r ∈ Finset.range q with ¬Nat.Coprime r q,
            ∑ j ∈ Finset.Icc 1 X, (if j % q = r then ‖v j‖ else 0) :=
          Finset.sum_le_sum fun r _ => h1 r
      _ = ∑ j ∈ Finset.Icc 1 X, ∑ r ∈ Finset.range q with ¬Nat.Coprime r q,
            (if j % q = r then ‖v j‖ else 0) := Finset.sum_comm
      _ = ∑ j ∈ Finset.Icc 1 X,
            (if j % q ∈ (Finset.range q).filter (fun r => ¬Nat.Coprime r q) then
              ‖v j‖ else 0) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          exact Finset.sum_ite_eq _ (j % q) (fun _ => ‖v j‖)
      _ ≤ ∑ j ∈ Finset.Icc 1 X, (if Nat.Prime j ∧ j ∣ q then 2 * Real.log (j : ℝ) else 0) :=
          Finset.sum_le_sum fun j _ => hpt3 j
      _ = 2 * ∑ j ∈ (Finset.Icc 1 X).filter (fun j => Nat.Prime j ∧ j ∣ q),
            Real.log (j : ℝ) := by
          rw [Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> ring
      _ ≤ 2 * Real.log (q : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact hlog_sum q _ hq fun j hj => (Finset.mem_filter.mp hj).2

  have hRcard : R.card = q.totient := by
    rw [Nat.totient_eq_card_coprime]
    congr 1
    exact Finset.filter_congr fun _ _ => ⟨Nat.Coprime.symm, Nat.Coprime.symm⟩

  have hlog229q : Real.log (229 * (q : ℝ)) = Real.log (229 : ℝ) + Real.log (q : ℝ) :=
    Real.log_mul (by norm_num) (by exact_mod_cast hq.ne')

  have hDZ : (∑ r ∈ R, ‖e ((a : ℝ) * (r : ℝ) / (q : ℝ)) * (D r + Z r)‖) ≤
      (∑ r ∈ R, ‖D r‖) + (∑ r ∈ R, ‖Z r‖) := by
    calc (∑ r ∈ R, ‖e ((a : ℝ) * (r : ℝ) / (q : ℝ)) * (D r + Z r)‖)
        ≤ ∑ r ∈ R, (‖D r‖ + ‖Z r‖) := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [norm_mul, he_norm, one_mul]
          exact norm_add_le _ _
      _ = (∑ r ∈ R, ‖D r‖) + (∑ r ∈ R, ‖Z r‖) := Finset.sum_add_distrib

  have hfin : ‖(∑ j ∈ Finset.Icc 1 X, v j * e ((↑a / ↑q + β) * (j : ℝ))) -
      (∑ r ∈ R, e ((a : ℝ) * (r : ℝ) / (q : ℝ)) * T' r)‖ ≤
      (1 + 2 * Real.pi * (X : ℝ) * |β|) * (q.totient : ℝ) * E +
        2 * Real.log (229 * (q : ℝ)) := by
    calc ‖(∑ j ∈ Finset.Icc 1 X, v j * e ((↑a / ↑q + β) * (j : ℝ))) -
            (∑ r ∈ R, e ((a : ℝ) * (r : ℝ) / (q : ℝ)) * T' r)‖
        = ‖(∑ r ∈ Finset.range q with ¬Nat.Coprime r q,
              e ((a : ℝ) * (r : ℝ) / (q : ℝ)) * W r) +
            (∑ r ∈ R, e ((a : ℝ) * (r : ℝ) / (q : ℝ)) * (D r + Z r))‖ := by rw [hdiff]
      _ ≤ ‖∑ r ∈ Finset.range q with ¬Nat.Coprime r q,
              e ((a : ℝ) * (r : ℝ) / (q : ℝ)) * W r‖ +
            ‖∑ r ∈ R, e ((a : ℝ) * (r : ℝ) / (q : ℝ)) * (D r + Z r)‖ := norm_add_le _ _
      _ ≤ (∑ r ∈ Finset.range q with ¬Nat.Coprime r q,
              ‖e ((a : ℝ) * (r : ℝ) / (q : ℝ)) * W r‖) +
            (∑ r ∈ R, ‖e ((a : ℝ) * (r : ℝ) / (q : ℝ)) * (D r + Z r)‖) :=
          by exact add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
      _ ≤ 2 * Real.log (q : ℝ) + ((∑ r ∈ R, ‖D r‖) + (∑ r ∈ R, ‖Z r‖)) :=
          by exact add_le_add hN_bound hDZ
      _ ≤ 2 * Real.log (q : ℝ) +
            ((R.card : ℝ) * ((1 + (X : ℝ) * (2 * Real.pi * |β|)) * E) +
              2 * Real.log (229 : ℝ)) :=
          by exact add_le_add le_rfl (add_le_add hD_bound hZ_bound)
      _ = (1 + 2 * Real.pi * (X : ℝ) * |β|) * (q.totient : ℝ) * E +
            2 * Real.log (229 * (q : ℝ)) := by
          rw [hRcard, hlog229q]
          ring
  exact hfin
