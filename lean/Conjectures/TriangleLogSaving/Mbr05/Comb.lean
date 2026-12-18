import Conjectures.TriangleLogSaving.Mbr05.Abel

namespace Conjectures.TriangleLogSaving.Mbr05Proof

open scoped Classical BigOperators
open MeasureTheory intervalIntegral

noncomputable section

/-! ### Patterson sumset combinatorics and exact phase computations for Mbr05 -/

def A_val : Fin 4 → ℕ := ![0, 1, 2, 4]
def B0_val : Fin 8 → ℕ := ![0, 1, 5, 8, 9, 12, 13, 16]
def B0_rev : Fin 8 → ℕ := fun b => 16 - B0_val b

def e3 (K : ℕ) : (Fin 4 × Fin 8) × Fin K ≃ Fin (32 * K) :=
  (finProdFinEquiv.prodCongr (Equiv.refl (Fin K))).trans finProdFinEquiv

lemma A_val_le (a : Fin 4) : A_val a ≤ 4 := by
  fin_cases a <;> decide

lemma A_val_inj : Function.Injective A_val := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [A_val]

lemma B0_val_le (b : Fin 8) : B0_val b ≤ 16 := by
  fin_cases b <;> decide

lemma B0_rev_le (b : Fin 8) : B0_rev b ≤ 16 := by
  fin_cases b <;> decide

lemma B0_val_inj : Function.Injective B0_val := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [B0_val]

lemma B0_rev_inj : Function.Injective B0_rev := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [B0_rev, B0_val]

lemma sum_B0_eq : (∑ b : Fin 8, (B0_val b : ℝ)) = 64 := by
  rw [Fin.sum_univ_eight]
  simp only [B0_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

lemma sum_B0_rev_eq : (∑ b : Fin 8, (B0_rev b : ℝ)) = 64 := by
  rw [Fin.sum_univ_eight]
  simp only [B0_rev, B0_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

lemma E_pi_div_two : E (Real.pi / 2) = Complex.I := by
  unfold E
  rw [mul_comm, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]

lemma E_mul_pi_div_two (m : ℕ) : E ((m : ℝ) * (Real.pi / 2)) = Complex.I ^ m := by
  have h1 : E ((m : ℝ) * (Real.pi / 2)) = (E (Real.pi / 2)) ^ m := by
    unfold E
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  rw [h1, E_pi_div_two]

lemma sum_E_B0 : (∑ b : Fin 8, E ((B0_val b : ℝ) * (Real.pi / 2))) = 4 + 4 * Complex.I := by
  rw [Fin.sum_univ_eight]
  simp only [B0_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, E_mul_pi_div_two]
  have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hi4 : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hi2]; norm_num
  have hi5 : Complex.I ^ 5 = Complex.I := by rw [pow_succ, hi4, one_mul]
  have hi8 : Complex.I ^ 8 = 1 := by rw [show (8 : ℕ) = 4 * 2 by rfl, pow_mul, hi4, one_pow]
  have hi9 : Complex.I ^ 9 = Complex.I := by rw [pow_succ, hi8, one_mul]
  have hi12 : Complex.I ^ 12 = 1 := by rw [show (12 : ℕ) = 4 * 3 by rfl, pow_mul, hi4, one_pow]
  have hi13 : Complex.I ^ 13 = Complex.I := by rw [pow_succ, hi12, one_mul]
  have hi16 : Complex.I ^ 16 = 1 := by rw [show (16 : ℕ) = 4 * 4 by rfl, pow_mul, hi4, one_pow]
  rw [pow_zero, pow_one, hi5, hi8, hi9, hi12, hi13, hi16]
  ring

lemma sum_E_B0_rev : (∑ b : Fin 8, E ((B0_rev b : ℝ) * (Real.pi / 2))) = 4 - 4 * Complex.I := by
  rw [Fin.sum_univ_eight]
  simp only [B0_rev, B0_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, E_mul_pi_div_two]
  norm_num
  ring

lemma SA_bounds {L ω : ℝ} (hL : 30 ≤ L) (hω_nn : 0 ≤ ω) (hω_hi : ω ≤ 3 * L) :
    let SA : ℂ := ∑ a : Fin 4, E ((A_val a : ℝ) / (10 * L) * ω)
    (3 : ℝ) ≤ ‖SA‖ ∧ ‖SA‖ ≤ 4 := by
  intro SA
  have hLpos : 0 < L := by linarith only [hL]
  have hθ_nn : 0 ≤ ω / (10 * L) := by positivity
  have hθ_le : ω / (10 * L) ≤ 3 / 10 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hω_hi]
  have hre : (3 : ℝ) ≤ SA.re := by
    dsimp only [SA]
    rw [Complex.re_sum, Fin.sum_univ_four]
    simp only [A_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hEre : ∀ x : ℝ, (E x).re = Real.cos x := fun x => by
      unfold E; rw [mul_comm, Complex.exp_ofReal_mul_I_re]
    simp_rw [hEre]
    set θ : ℝ := ω / (10 * L)
    have h0 : ((0 : ℕ) : ℝ) / (10 * L) * ω = 0 := by simp
    have h1 : ((1 : ℕ) : ℝ) / (10 * L) * ω = θ := by dsimp only [θ]; ring
    have h2 : ((2 : ℕ) : ℝ) / (10 * L) * ω = 2 * θ := by dsimp only [θ]; ring
    have h4 : ((4 : ℕ) : ℝ) / (10 * L) * ω = 4 * θ := by dsimp only [θ]; ring
    rw [h0, h1, h2, h4, Real.cos_zero]
    have hc1 := one_sub_sq_div_two_le_cos θ
    have hc2 := one_sub_sq_div_two_le_cos (2 * θ)
    have hc4 := one_sub_sq_div_two_le_cos (4 * θ)
    have hθ2 : θ ^ 2 ≤ (3 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ hθ_nn hθ_le 2
    linarith only [hc1, hc2, hc4, hθ2,
      show (2 * θ) ^ 2 = 4 * θ ^ 2 by ring,
      show (4 * θ) ^ 2 = 16 * θ ^ 2 by ring]
  constructor
  · exact hre.trans (Complex.re_le_norm SA)
  · dsimp only [SA]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    calc
      (∑ a : Fin 4, ‖E ((A_val a : ℝ) / (10 * L) * ω)‖)
        = ∑ _a : Fin 4, (1 : ℝ) := Finset.sum_congr rfl fun _ _ => norm_E _
      _ = 4 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num

/-! ### Construction of X and Y and verification of all combinatorial constraints -/

def patPoint (x₀ L Δ : ℝ) (Bfn : Fin 8 → ℕ) {K : ℕ} (j : Fin (32 * K)) : ℝ :=
  let p := (e3 K).symm j
  x₀ + (A_val p.1.1 : ℝ) / (10 * L) + (Bfn p.1.2 : ℝ) * (Δ / 4) + (p.2.val : ℝ) * (5 * Δ)

lemma patPoint_apply (x₀ L Δ : ℝ) (Bfn : Fin 8 → ℕ) {K : ℕ} (a : Fin 4) (b : Fin 8) (k : Fin K) :
    patPoint x₀ L Δ Bfn (e3 K ((a, b), k)) =
      x₀ + (A_val a : ℝ) / (10 * L) + (Bfn b : ℝ) * (Δ / 4) + (k.val : ℝ) * (5 * Δ) := by
  unfold patPoint
  rw [Equiv.symm_apply_apply]

lemma patPoint_spacing {x₀ L Δ : ℝ} (hL : 0 < L) (hΔ : 2 / (4 * L) ≤ Δ / 4)
    {Bfn : Fin 8 → ℕ} (hB_le : ∀ b, Bfn b ≤ 16) (hB_inj : Function.Injective Bfn)
    {K : ℕ} (i j : Fin (32 * K)) (hij : i ≠ j) :
    1 / (10 * L) ≤ |patPoint x₀ L Δ Bfn i - patPoint x₀ L Δ Bfn j| := by
  set p := (e3 K).symm i
  set q := (e3 K).symm j
  have hpq : p ≠ q := fun h => hij ((e3 K).symm.injective h)
  have hdiff : patPoint x₀ L Δ Bfn i - patPoint x₀ L Δ Bfn j =
      (((A_val p.1.1 : ℤ) - (A_val q.1.1 : ℤ) : ℤ) : ℝ) / (10 * L) +
      ((((Bfn p.1.2 : ℤ) - (Bfn q.1.2 : ℤ) + 20 * ((p.2.val : ℤ) - (q.2.val : ℤ)) : ℤ) : ℝ)) * (Δ / 4) := by
    unfold patPoint
    change (x₀ + (A_val p.1.1 : ℝ) / (10 * L) + (Bfn p.1.2 : ℝ) * (Δ / 4) + (p.2.val : ℝ) * (5 * Δ)) -
      (x₀ + (A_val q.1.1 : ℝ) / (10 * L) + (Bfn q.1.2 : ℝ) * (Δ / 4) + (q.2.val : ℝ) * (5 * Δ)) = _
    push_cast; ring
  rw [hdiff]
  set m : ℤ := (Bfn p.1.2 : ℤ) - (Bfn q.1.2 : ℤ) + 20 * ((p.2.val : ℤ) - (q.2.val : ℤ))
  by_cases hm0 : m = 0
  · have hb1 : Bfn p.1.2 ≤ 16 := hB_le p.1.2
    have hb2 : Bfn q.1.2 ≤ 16 := hB_le q.1.2
    have hk_eq : p.2 = q.2 := Fin.ext (by omega)
    have hb_eq : p.1.2 = q.1.2 := hB_inj (by omega)
    have ha_ne : p.1.1 ≠ q.1.1 := by
      intro ha
      apply hpq
      ext
      · exact congrArg Fin.val ha
      · exact congrArg Fin.val hb_eq
      · exact congrArg Fin.val hk_eq
    have hA_ne : (A_val p.1.1 : ℤ) - (A_val q.1.1 : ℤ) ≠ 0 := by
      intro h0
      exact ha_ne (A_val_inj (by omega))
    have hA_ge : (1 : ℝ) ≤ |(((A_val p.1.1 : ℤ) - (A_val q.1.1 : ℤ) : ℤ) : ℝ)| := by
      have : (1 : ℤ) ≤ |(A_val p.1.1 : ℤ) - (A_val q.1.1 : ℤ)| := Int.one_le_abs hA_ne
      exact_mod_cast this
    rw [hm0, Int.cast_zero, zero_mul, add_zero, abs_div, abs_of_pos (by positivity : 0 < 10 * L)]
    exact div_le_div_of_nonneg_right hA_ge (by positivity)
  · have hm_ge : (1 : ℝ) ≤ |(m : ℝ)| := by
      have : (1 : ℤ) ≤ |m| := Int.one_le_abs hm0
      exact_mod_cast this
    have hA_le : |(((A_val p.1.1 : ℤ) - (A_val q.1.1 : ℤ) : ℤ) : ℝ)| ≤ 4 := by
      have h1 := A_val_le p.1.1
      have h2 := A_val_le q.1.1
      have : |(A_val p.1.1 : ℤ) - (A_val q.1.1 : ℤ)| ≤ 4 := by rw [abs_le]; omega
      exact_mod_cast this
    have hA_div : |(((A_val p.1.1 : ℤ) - (A_val q.1.1 : ℤ) : ℤ) : ℝ) / (10 * L)| ≤ 4 / (10 * L) := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 10 * L)]
      exact div_le_div_of_nonneg_right hA_le (by positivity)
    have hΔpos : 0 < Δ / 4 := by
      have : 0 < 2 / (4 * L) := by positivity
      linarith only [hΔ, this]
    have hm_mul : 5 / (10 * L) ≤ |(m : ℝ) * (Δ / 4)| := by
      rw [abs_mul, abs_of_pos hΔpos]
      have h1 : 1 * (2 / (4 * L)) ≤ |(m : ℝ)| * (Δ / 4) :=
        mul_le_mul hm_ge hΔ (by positivity) (by norm_num)
      have h2 : (5 : ℝ) / (10 * L) = 1 * (2 / (4 * L)) := by field_simp [hL.ne']; ring
      linarith only [h1, h2]
    have htri := abs_sub_abs_le_abs_add ((m : ℝ) * (Δ / 4))
      ((((A_val p.1.1 : ℤ) - (A_val q.1.1 : ℤ) : ℤ) : ℝ) / (10 * L))
    rw [add_comm] at htri
    linarith only [htri, hm_mul, hA_div,
      show (5 : ℝ) / (10 * L) - 4 / (10 * L) = 1 / (10 * L) by ring]

lemma patPoint_sum_eq (x₀ L Δ : ℝ) (K : ℕ) :
    (∑ j : Fin (32 * K), patPoint x₀ L Δ B0_val j) =
      ∑ j : Fin (32 * K), patPoint x₀ L Δ B0_rev j := by
  rw [← (e3 K).sum_comp, ← (e3 K).sum_comp]
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [patPoint_apply]
  have hsplit : ∀ Bfn : Fin 8 → ℕ,
      (∑ b : Fin 8, ∑ k : Fin K, (x₀ + (A_val a : ℝ) / (10 * L) + (Bfn b : ℝ) * (Δ / 4) + (k.val : ℝ) * (5 * Δ))) =
      (∑ b : Fin 8, ∑ k : Fin K, (x₀ + (A_val a : ℝ) / (10 * L) + (k.val : ℝ) * (5 * Δ))) +
      (K : ℝ) * (Δ / 4) * (∑ b : Fin 8, (Bfn b : ℝ)) := by
    intro Bfn
    have h1 : ∀ b : Fin 8,
        (∑ k : Fin K, (x₀ + (A_val a : ℝ) / (10 * L) + (Bfn b : ℝ) * (Δ / 4) + (k.val : ℝ) * (5 * Δ))) =
        (∑ k : Fin K, (x₀ + (A_val a : ℝ) / (10 * L) + (k.val : ℝ) * (5 * Δ))) +
        (K : ℝ) * ((Bfn b : ℝ) * (Δ / 4)) := by
      intro b
      calc
        (∑ k : Fin K, (x₀ + (A_val a : ℝ) / (10 * L) + (Bfn b : ℝ) * (Δ / 4) + (k.val : ℝ) * (5 * Δ)))
          = ∑ k : Fin K, ((x₀ + (A_val a : ℝ) / (10 * L) + (k.val : ℝ) * (5 * Δ)) + (Bfn b : ℝ) * (Δ / 4)) :=
            Finset.sum_congr rfl fun k _ => by ring
        _ = (∑ k : Fin K, (x₀ + (A_val a : ℝ) / (10 * L) + (k.val : ℝ) * (5 * Δ))) +
            ∑ _k : Fin K, (Bfn b : ℝ) * (Δ / 4) := Finset.sum_add_distrib
        _ = (∑ k : Fin K, (x₀ + (A_val a : ℝ) / (10 * L) + (k.val : ℝ) * (5 * Δ))) +
            (K : ℝ) * ((Bfn b : ℝ) * (Δ / 4)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp_rw [h1, Finset.sum_add_distrib]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [hsplit B0_val, hsplit B0_rev, sum_B0_eq, sum_B0_rev_eq]

lemma patPoint_diff_card_eq (x₀ L Δ : ℝ) (K : ℕ) (v : ℝ) :
    (Finset.univ.filter fun p : Fin (32 * K) × Fin (32 * K) =>
      patPoint x₀ L Δ B0_val p.1 - patPoint x₀ L Δ B0_val p.2 = v).card =
    (Finset.univ.filter fun p : Fin (32 * K) × Fin (32 * K) =>
      patPoint x₀ L Δ B0_rev p.1 - patPoint x₀ L Δ B0_rev p.2 = v).card := by
  let τ : Fin (32 * K) × Fin (32 * K) → Fin (32 * K) × Fin (32 * K) := fun p =>
    let q1 := (e3 K).symm p.1
    let q2 := (e3 K).symm p.2
    (e3 K ((q1.1.1, q2.1.2), Fin.rev q2.2), e3 K ((q2.1.1, q1.1.2), Fin.rev q1.2))
  have hτ_inv : ∀ p, τ (τ p) = p := by
    intro p
    dsimp only [τ]
    simp only [Equiv.symm_apply_apply, Fin.rev_rev, Prod.eta, Equiv.apply_symm_apply]
  have hτ_diff : ∀ p,
      patPoint x₀ L Δ B0_rev (τ p).1 - patPoint x₀ L Δ B0_rev (τ p).2 =
      patPoint x₀ L Δ B0_val p.1 - patPoint x₀ L Δ B0_val p.2 := by
    intro p
    set q1 := (e3 K).symm p.1
    set q2 := (e3 K).symm p.2
    have hrev : ((Fin.rev q2.2).val : ℝ) - ((Fin.rev q1.2).val : ℝ) = (q1.2.val : ℝ) - (q2.2.val : ℝ) := by
      simp only [Fin.val_rev]
      rw [Nat.cast_sub q2.2.isLt, Nat.cast_sub q1.2.isLt]
      push_cast; ring
    have hB1 : (B0_rev q2.1.2 : ℝ) = 16 - (B0_val q2.1.2 : ℝ) := by
      dsimp only [B0_rev]; rw [Nat.cast_sub (B0_val_le _)]; norm_num
    have hB2 : (B0_rev q1.1.2 : ℝ) = 16 - (B0_val q1.1.2 : ℝ) := by
      dsimp only [B0_rev]; rw [Nat.cast_sub (B0_val_le _)]; norm_num
    dsimp only [τ]
    change patPoint x₀ L Δ B0_rev (e3 K ((q1.1.1, q2.1.2), Fin.rev q2.2)) -
        patPoint x₀ L Δ B0_rev (e3 K ((q2.1.1, q1.1.2), Fin.rev q1.2)) =
        patPoint x₀ L Δ B0_val p.1 - patPoint x₀ L Δ B0_val p.2
    rw [patPoint_apply, patPoint_apply, hB1, hB2]
    unfold patPoint
    change (x₀ + (A_val q1.1.1 : ℝ) / (10 * L) + (16 - (B0_val q2.1.2 : ℝ)) * (Δ / 4) +
        ((Fin.rev q2.2).val : ℝ) * (5 * Δ)) -
      (x₀ + (A_val q2.1.1 : ℝ) / (10 * L) + (16 - (B0_val q1.1.2 : ℝ)) * (Δ / 4) +
        ((Fin.rev q1.2).val : ℝ) * (5 * Δ)) =
      (x₀ + (A_val q1.1.1 : ℝ) / (10 * L) + (B0_val q1.1.2 : ℝ) * (Δ / 4) + (q1.2.val : ℝ) * (5 * Δ)) -
      (x₀ + (A_val q2.1.1 : ℝ) / (10 * L) + (B0_val q2.1.2 : ℝ) * (Δ / 4) + (q2.2.val : ℝ) * (5 * Δ))
    linear_combination (5 * Δ) * hrev
  refine Finset.card_bij (fun p _ => τ p) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rw [hτ_diff p, hp]
  · intro p1 _ p2 _ h
    have := congrArg τ h
    rwa [hτ_inv, hτ_inv] at this
  · intro q hq
    refine ⟨τ q, ?_, hτ_inv q⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    have := hτ_diff (τ q)
    rw [hτ_inv] at this
    rw [← this, hq]

lemma patPoint_non_reflection {x₀ L Δ : ℝ} (hL : 0 < L) (hΔ : 2 / (4 * L) ≤ Δ / 4)
    {K : ℕ} (hK : 1 ≤ K) :
    let X := patPoint x₀ L Δ B0_val (K := K)
    let Y := patPoint x₀ L Δ B0_rev (K := K)
    ∃ a b : ℝ, a ∈ Set.range X ∧ a ∈ Set.range Y ∧ b ∈ Set.range X ∧ b ∈ Set.range Y ∧
      (∀ j, X j ∈ Set.Icc a b ∧ Y j ∈ Set.Icc a b) ∧ ∃ i, a + b - X i ∉ Set.range Y := by
  intro X Y
  have hΔpos : 0 < Δ / 4 := by
    have : 0 < 2 / (4 * L) := by positivity
    linarith only [hΔ, this]
  set a : ℝ := x₀
  set b : ℝ := x₀ + 4 / (10 * L) + 16 * (Δ / 4) + ((K - 1 : ℕ) : ℝ) * (5 * Δ)
  refine ⟨a, b, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨e3 K ((⟨0, by omega⟩, ⟨0, by omega⟩), ⟨0, hK⟩), ?_⟩
    dsimp only [X, a]; rw [patPoint_apply]; simp [A_val, B0_val]
  · refine ⟨e3 K ((⟨0, by omega⟩, ⟨7, by omega⟩), ⟨0, hK⟩), ?_⟩
    dsimp only [Y, a]; rw [patPoint_apply]; simp [A_val, B0_rev, B0_val]
  · refine ⟨e3 K ((⟨3, by omega⟩, ⟨7, by omega⟩), ⟨K - 1, by omega⟩), ?_⟩
    dsimp only [X, b]; rw [patPoint_apply]; simp [A_val, B0_val]
  · refine ⟨e3 K ((⟨3, by omega⟩, ⟨0, by omega⟩), ⟨K - 1, by omega⟩), ?_⟩
    dsimp only [Y, b]; rw [patPoint_apply]; simp [A_val, B0_rev, B0_val]
  · intro j
    have hbd : ∀ Bfn : Fin 8 → ℕ, (∀ c, Bfn c ≤ 16) → patPoint x₀ L Δ Bfn j ∈ Set.Icc a b := by
      intro Bfn hBle
      unfold patPoint
      set p := (e3 K).symm j
      have hA_lo : (0 : ℝ) ≤ (A_val p.1.1 : ℝ) / (10 * L) := by positivity
      have hA_hi : (A_val p.1.1 : ℝ) / (10 * L) ≤ 4 / (10 * L) :=
        div_le_div_of_nonneg_right (by exact_mod_cast A_val_le p.1.1) (by positivity)
      have hB_lo : (0 : ℝ) ≤ (Bfn p.1.2 : ℝ) * (Δ / 4) := mul_nonneg (Nat.cast_nonneg _) hΔpos.le
      have hB_hi : (Bfn p.1.2 : ℝ) * (Δ / 4) ≤ 16 * (Δ / 4) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hBle p.1.2) hΔpos.le
      have hk_lo : (0 : ℝ) ≤ (p.2.val : ℝ) * (5 * Δ) := mul_nonneg (Nat.cast_nonneg _) (by linarith only [hΔpos])
      have hk_hi : (p.2.val : ℝ) * (5 * Δ) ≤ ((K - 1 : ℕ) : ℝ) * (5 * Δ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_sub_one_of_lt p.2.isLt) (by linarith only [hΔpos])
      exact ⟨by dsimp only [a]; linarith only [hA_lo, hB_lo, hk_lo],
             by dsimp only [b]; linarith only [hA_hi, hB_hi, hk_hi]⟩
    exact ⟨hbd B0_val B0_val_le, hbd B0_rev B0_rev_le⟩
  · -- Non-reflection witness: i = ((1, 0), 0) gives X i = x₀ + 1/(10*L), so a + b - X i = b - 1/(10*L)
    refine ⟨e3 K ((⟨1, by omega⟩, ⟨0, by omega⟩), ⟨0, hK⟩), ?_⟩
    rintro ⟨j, hj⟩
    have hXi : X (e3 K ((⟨1, by omega⟩, ⟨0, by omega⟩), ⟨0, hK⟩)) = x₀ + 1 / (10 * L) := by
      dsimp only [X]; rw [patPoint_apply]; simp [A_val, B0_val]
    rw [hXi] at hj
    set p := (e3 K).symm j
    have hYj : Y j = x₀ + (A_val p.1.1 : ℝ) / (10 * L) + (B0_rev p.1.2 : ℝ) * (Δ / 4) + (p.2.val : ℝ) * (5 * Δ) := rfl
    rw [hYj] at hj
    have heq : (A_val p.1.1 : ℝ) / (10 * L) + (B0_rev p.1.2 : ℝ) * (Δ / 4) + (p.2.val : ℝ) * (5 * Δ) =
        3 / (10 * L) + 16 * (Δ / 4) + ((K - 1 : ℕ) : ℝ) * (5 * Δ) := by
      dsimp only [a, b] at hj
      linarith only [hj, show (4 : ℝ) / (10 * L) - 1 / (10 * L) = 3 / (10 * L) by ring]
    -- Show B0_rev p.1.2 = 16 and p.2.val = K - 1, otherwise RHS - LHS >= Δ/4 - 4/(10*L) > 0
    have hmax_B : B0_rev p.1.2 = 16 ∧ p.2.val = K - 1 := by
      by_contra hne
      have h1 : B0_rev p.1.2 ≤ 16 := B0_rev_le p.1.2
      have h2 : p.2.val ≤ K - 1 := Nat.le_sub_one_of_lt p.2.isLt
      have hgap : (1 : ℝ) ≤ (16 - (B0_rev p.1.2 : ℝ)) + 20 * (((K - 1 : ℕ) : ℝ) - (p.2.val : ℝ)) := by
        have hnat : 1 ≤ (16 - B0_rev p.1.2) + 20 * ((K - 1) - p.2.val) := by omega
        have hcast : (((16 - B0_rev p.1.2) + 20 * ((K - 1) - p.2.val) : ℕ) : ℝ) =
            (16 - (B0_rev p.1.2 : ℝ)) + 20 * (((K - 1 : ℕ) : ℝ) - (p.2.val : ℝ)) := by
          push_cast [Nat.cast_sub h1, Nat.cast_sub h2]; ring
        rw [← hcast]; exact_mod_cast hnat
      have hdiff_Δ : 5 / (10 * L) ≤
          (16 * (Δ / 4) + ((K - 1 : ℕ) : ℝ) * (5 * Δ)) -
          ((B0_rev p.1.2 : ℝ) * (Δ / 4) + (p.2.val : ℝ) * (5 * Δ)) := by
        have hrew : (16 * (Δ / 4) + ((K - 1 : ℕ) : ℝ) * (5 * Δ)) -
            ((B0_rev p.1.2 : ℝ) * (Δ / 4) + (p.2.val : ℝ) * (5 * Δ)) =
            ((16 - (B0_rev p.1.2 : ℝ)) + 20 * (((K - 1 : ℕ) : ℝ) - (p.2.val : ℝ))) * (Δ / 4) := by ring
        rw [hrew]
        have hm := mul_le_mul hgap hΔ (by positivity) (by linarith only [hgap])
        have h5 : (5 : ℝ) / (10 * L) = 1 * (2 / (4 * L)) := by field_simp [hL.ne']; ring
        linarith only [hm, h5]
      have hA_hi : (A_val p.1.1 : ℝ) / (10 * L) ≤ 4 / (10 * L) :=
        div_le_div_of_nonneg_right (by exact_mod_cast A_val_le p.1.1) (by positivity)
      have hL10 : 0 < 1 / (10 * L) := by positivity
      linarith only [heq, hdiff_Δ, hA_hi, hL10,
        show (5 : ℝ) / (10 * L) = 5 * (1 / (10 * L)) by ring,
        show (4 : ℝ) / (10 * L) = 4 * (1 / (10 * L)) by ring,
        show (3 : ℝ) / (10 * L) = 3 * (1 / (10 * L)) by ring]
    rw [hmax_B.1, hmax_B.2] at heq
    have hA3 : (A_val p.1.1 : ℝ) = 3 := by
      have h1 : (A_val p.1.1 : ℝ) / (10 * L) = 3 / (10 * L) := by
        push_cast at heq; linarith only [heq]
      have hne : (10 * L : ℝ) ≠ 0 := by positivity
      exact (div_left_inj₀ hne).mp h1
    have hA3_nat : A_val p.1.1 = 3 := by exact_mod_cast hA3
    have hne3 : ∀ a0 : Fin 4, A_val a0 ≠ 3 := by decide
    exact hne3 p.1.1 hA3_nat

end

end Conjectures.TriangleLogSaving.Mbr05Proof
