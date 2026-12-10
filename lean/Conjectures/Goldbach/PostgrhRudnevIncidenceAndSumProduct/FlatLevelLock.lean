import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.FlatLevelLock

open Finset BigOperators

noncomputable section

private def addChar (q : ℕ) (x : ZMod q) : ℂ :=
  Complex.exp ((((2 * Real.pi * ((x.val : ℕ) : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I)

private lemma addChar_zero (q : ℕ) [NeZero q] : addChar q (0 : ZMod q) = 1 := by
  unfold addChar
  simp

private lemma addChar_add (q : ℕ) [NeZero q] (x y : ZMod q) :
    addChar q (x + y) = addChar q x * addChar q y := by
  unfold addChar
  rw [← Complex.exp_add]
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hval : ((x + y).val : ℕ) + q * ((x.val + y.val) / q) = x.val + y.val := by
    rw [ZMod.val_add]
    have hdiv := Nat.mod_add_div (x.val + y.val) q
    linarith
  have hvalR : (((x + y).val : ℕ) : ℝ) = ((x.val : ℕ) : ℝ) + ((y.val : ℕ) : ℝ) -
      (q : ℝ) * (((x.val + y.val) / q : ℕ) : ℝ) := by
    have hcast : ((((x + y).val : ℕ) : ℝ)) + (q : ℝ) * (((x.val + y.val) / q : ℕ) : ℝ) =
        ((x.val : ℕ) : ℝ) + ((y.val : ℕ) : ℝ) := by
      exact_mod_cast hval
    linarith
  set k : ℕ := (x.val + y.val) / q
  have harg : ((((2 * Real.pi * (((x + y).val : ℕ) : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I) =
      ((((2 * Real.pi * ((x.val : ℕ) : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I +
       (((2 * Real.pi * ((y.val : ℕ) : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I) +
      (-((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I))) := by
    rw [hvalR]
    push_cast
    have hqne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
    field_simp [hqne]
    ring
  rw [harg, Complex.exp_add]
  have hper : Complex.exp (-((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I))) = 1 := by
    rw [Complex.exp_neg]
    have h1 : Complex.exp ((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = 1 := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using Complex.exp_nat_mul_two_pi_mul_I k
    rw [h1, inv_one]
  rw [hper, mul_one]

private lemma addChar_neg (q : ℕ) [NeZero q] (x : ZMod q) :
    star (addChar q x) = addChar q (-x) := by
  have hmul : addChar q x * addChar q (-x) = 1 := by
    rw [← addChar_add, add_neg_cancel, addChar_zero]
  have hnorm : ‖addChar q x‖ = 1 := by
    unfold addChar
    exact Complex.norm_exp_ofReal_mul_I _
  have hstar : addChar q x * star (addChar q x) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  have hne : addChar q x ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  exact mul_left_cancel₀ hne (hstar.trans hmul.symm)

private lemma sum_addChar_eq_zero {q : ℕ} [NeZero q] {d : ZMod q} (hd : d ≠ 0) :
    ∑ n : ZMod q, addChar q (n * d) = 0 := by
  have hvalpos : 0 < d.val := by
    by_contra h0
    have hdv : d.val = 0 := by omega
    apply hd
    exact (ZMod.val_eq_zero d).mp hdv
  have hvallt : d.val < q := ZMod.val_lt d
  have hne1 : addChar q d ≠ 1 := by
    unfold addChar
    intro heq
    set θ : ℝ := 2 * Real.pi * ((d.val : ℕ) : ℝ) / (q : ℝ)
    have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
    have hθ0 : 0 < θ := by
      dsimp [θ]
      have hdpos : (0 : ℝ) < ((d.val : ℕ) : ℝ) := Nat.cast_pos.mpr hvalpos
      have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
      positivity
    have hθ2pi : θ < 2 * Real.pi := by
      dsimp [θ]
      rw [div_lt_iff₀ hqpos]
      have hdlt : ((d.val : ℕ) : ℝ) < (q : ℝ) := by exact_mod_cast hvallt
      nlinarith [Real.pi_pos]
    have hcos : Real.cos θ = 1 := by
      have hre := congrArg Complex.re heq
      rw [Complex.exp_ofReal_mul_I_re] at hre
      simpa using hre
    have hlt1 : Real.cos θ < 1 := by
      by_cases hle : θ ≤ Real.pi
      · have := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨hθ0.le, hle⟩ hθ0
        simpa [Real.cos_zero] using this
      · push Not at hle
        have hsub0 : 0 < 2 * Real.pi - θ := by linarith
        have hsubpi : 2 * Real.pi - θ ≤ Real.pi := by linarith
        have := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨hsub0.le, hsubpi⟩ hsub0
        rw [Real.cos_two_pi_sub, Real.cos_zero] at this
        exact this
    linarith
  have hshift : addChar q d * ∑ n : ZMod q, addChar q (n * d) =
      ∑ n : ZMod q, addChar q (n * d) := by
    rw [Finset.mul_sum]
    have hre : ∑ n : ZMod q, addChar q d * addChar q (n * d) =
        ∑ n : ZMod q, addChar q ((n + 1) * d) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← addChar_add]
      congr 1
      ring
    rw [hre]
    exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod q)) _ _ fun n => rfl
  have hsub : (addChar q d - 1) * ∑ n : ZMod q, addChar q (n * d) = 0 := by
    linear_combination hshift
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne1)

private lemma parseval_zmod (q : ℕ) [NeZero q] (h : ZMod q → ℂ) :
    ∑ n : ZMod q, ‖∑ r : ZMod q, h r * addChar q (n * r)‖ ^ 2 =
      (q : ℝ) * ∑ r : ZMod q, ‖h r‖ ^ 2 := by
  have hC : (∑ n : ZMod q, (‖∑ r : ZMod q, h r * addChar q (n * r)‖ ^ 2 : ℂ)) =
      (q : ℂ) * ∑ r : ZMod q, (‖h r‖ ^ 2 : ℂ) := by
    have hterm : ∀ n : ZMod q,
        (‖∑ r : ZMod q, h r * addChar q (n * r)‖ ^ 2 : ℂ) =
          ∑ r₁ : ZMod q, ∑ r₂ : ZMod q,
            h r₁ * star (h r₂) * addChar q (n * (r₁ - r₂)) := by
      intro n
      have hsq : (‖∑ r : ZMod q, h r * addChar q (n * r)‖ ^ 2 : ℂ) =
          (∑ r : ZMod q, h r * addChar q (n * r)) *
          star (∑ r : ZMod q, h r * addChar q (n * r)) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast
        rfl
      rw [hsq, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r₂ _ => ?_
      rw [star_mul, addChar_neg]
      have harg : addChar q (n * r₁) * addChar q (-(n * r₂)) =
          addChar q (n * (r₁ - r₂)) := by
        rw [← addChar_add]
        congr 1
        ring
      calc
        h r₁ * addChar q (n * r₁) * (addChar q (-(n * r₂)) * star (h r₂))
            = h r₁ * star (h r₂) * (addChar q (n * r₁) * addChar q (-(n * r₂))) := by ring
        _ = h r₁ * star (h r₂) * addChar q (n * (r₁ - r₂)) := by rw [harg]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hswap : ∀ r₁ : ZMod q,
        ∑ n : ZMod q, ∑ r₂ : ZMod q, h r₁ * star (h r₂) * addChar q (n * (r₁ - r₂)) =
          ∑ r₂ : ZMod q, h r₁ * star (h r₂) * ∑ n : ZMod q, addChar q (n * (r₁ - r₂)) := by
      intro r₁
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r₂ _ => ?_
      rw [← Finset.mul_sum]
    simp_rw [hswap]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r₁ _ => ?_
    rw [Finset.sum_eq_single r₁]
    · simp only [sub_self, mul_zero, addChar_zero, Finset.sum_const, Finset.card_univ,
        ZMod.card, nsmul_eq_mul, mul_one]
      have hsq : h r₁ * star (h r₁) = (‖h r₁‖ ^ 2 : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast
        rfl
      rw [hsq]
      ring
    · intro r₂ _ hne
      have hd : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      rw [sum_addChar_eq_zero hd, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ r₁) hmem
  exact_mod_cast hC

theorem flat_level_lock :
    ∀ (q : ℕ) [NeZero q] (h v : ZMod q → ℂ) (a : ZMod q) (M_h M_v lam : ℝ),
      2 ≤ q → Nat.Coprime a.val q → 0 < M_h → 0 < M_v → 0 < lam →
      Finset.sum Finset.univ (fun r : ZMod q => ‖h r‖ ^ 2) ≤ M_h →
      (∀ n : ZMod q, ‖v n‖ ≤ M_v) →
      let h_hat : ZMod q → ℂ := fun n => Finset.sum Finset.univ (fun r : ZMod q =>
        h r * Complex.exp ((((2 * Real.pi * (((n * r).val : ℕ) : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I))
      let A_lam : Finset (ZMod q) := Finset.univ.filter (fun n : ZMod q =>
        lam ≤ ‖h_hat (a * n)‖ ∧ ‖h_hat (a * n)‖ < 2 * lam)
      ‖Finset.sum A_lam (fun n => h_hat (a * n) * star (v n))‖ ≤
        2 * M_v * min ((q : ℝ) * M_h / lam) ((q : ℝ) * lam) := by
  intro q _ h v a M_h M_v lam _ hcop _ hMv hlam hMh hv h_hat A_lam
  have hunit : IsUnit a := (ZMod.isUnit_iff_coprime a.val q).mpr hcop |> fun hu => by
    rwa [ZMod.natCast_zmod_val] at hu
  obtain ⟨u, rfl⟩ := hunit
  have hparseval : ∑ n : ZMod q, ‖h_hat ((u : ZMod q) * n)‖ ^ 2 =
      (q : ℝ) * ∑ r : ZMod q, ‖h r‖ ^ 2 := by
    let e : ZMod q ≃ ZMod q :=
      { toFun := fun n => (u : ZMod q) * n
        invFun := fun n => ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * n
        left_inv := fun n => by simp [← mul_assoc]
        right_inv := fun n => by simp [← mul_assoc] }
    have hbij : ∑ n : ZMod q, ‖h_hat ((u : ZMod q) * n)‖ ^ 2 =
        ∑ m : ZMod q, ‖h_hat m‖ ^ 2 :=
      Fintype.sum_equiv e _ _ fun _ => rfl
    rw [hbij]
    exact parseval_zmod q h
  have hA_card_q : (A_lam.card : ℝ) ≤ (q : ℝ) := by
    have h1 : A_lam.card ≤ (Finset.univ : Finset (ZMod q)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    rw [Finset.card_univ, ZMod.card] at h1
    exact_mod_cast h1
  have hA_card_parseval : (A_lam.card : ℝ) ≤ (q : ℝ) * M_h / lam ^ 2 := by
    have hlam2 : 0 < lam ^ 2 := sq_pos_of_pos hlam
    rw [le_div_iff₀ hlam2]
    calc
      (A_lam.card : ℝ) * lam ^ 2
          = ∑ _n ∈ A_lam, lam ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ A_lam, ‖h_hat ((u : ZMod q) * n)‖ ^ 2 := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hle : lam ≤ ‖h_hat ((u : ZMod q) * n)‖ := (Finset.mem_filter.mp hn).2.1
            exact pow_le_pow_left₀ hlam.le hle 2
      _ ≤ ∑ n : ZMod q, ‖h_hat ((u : ZMod q) * n)‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      _ = (q : ℝ) * ∑ r : ZMod q, ‖h r‖ ^ 2 := hparseval
      _ ≤ (q : ℝ) * M_h := mul_le_mul_of_nonneg_left hMh (Nat.cast_nonneg q)
  have htri : ‖∑ n ∈ A_lam, h_hat ((u : ZMod q) * n) * star (v n)‖ ≤
      (A_lam.card : ℝ) * (2 * lam * M_v) := by
    calc
      ‖∑ n ∈ A_lam, h_hat ((u : ZMod q) * n) * star (v n)‖
          ≤ ∑ n ∈ A_lam, ‖h_hat ((u : ZMod q) * n) * star (v n)‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ A_lam, (2 * lam * M_v) := by
            refine Finset.sum_le_sum fun n hn => ?_
            rw [norm_mul, norm_star]
            have hlt : ‖h_hat ((u : ZMod q) * n)‖ ≤ 2 * lam :=
              (Finset.mem_filter.mp hn).2.2.le
            exact mul_le_mul hlt (hv n) (norm_nonneg _) (by positivity)
      _ = (A_lam.card : ℝ) * (2 * lam * M_v) := by rw [Finset.sum_const, nsmul_eq_mul]
  have h1 : (A_lam.card : ℝ) * (2 * lam * M_v) ≤ 2 * M_v * ((q : ℝ) * M_h / lam) := by
    calc
      (A_lam.card : ℝ) * (2 * lam * M_v)
          ≤ ((q : ℝ) * M_h / lam ^ 2) * (2 * lam * M_v) :=
            mul_le_mul_of_nonneg_right hA_card_parseval (by positivity)
      _ = 2 * M_v * ((q : ℝ) * M_h / lam) := by
            field_simp [hlam.ne']
  have h2 : (A_lam.card : ℝ) * (2 * lam * M_v) ≤ 2 * M_v * ((q : ℝ) * lam) := by
    calc
      (A_lam.card : ℝ) * (2 * lam * M_v)
          ≤ (q : ℝ) * (2 * lam * M_v) :=
            mul_le_mul_of_nonneg_right hA_card_q (by positivity)
      _ = 2 * M_v * ((q : ℝ) * lam) := by ring
  rw [mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 2 * M_v)]
  exact htri.trans (le_min h1 h2)

end

end Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.FlatLevelLock
