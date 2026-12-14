import Mathlib
import Conjectures.TwinPrimes.TwoSlopeTwistedFibreBound

namespace TwoSlopeRectangleSumAux

private lemma card_fiber_le_ker {m : ℕ} [NeZero m] (a s u : ZMod m) :
    (Finset.univ.filter fun d : ZMod m => s + a * d = u).card ≤
    (Finset.univ.filter fun x : ZMod m => a * x = 0).card := by
  classical
  let A := Finset.univ.filter fun d : ZMod m => s + a * d = u
  let K := Finset.univ.filter fun x : ZMod m => a * x = 0
  change A.card ≤ K.card
  rcases A.eq_empty_or_nonempty with hA | ⟨d0, hd0⟩
  · simp [hA]
  · have hd0' : s + a * d0 = u := (Finset.mem_filter.mp hd0).2
    refine Finset.card_le_card_of_injOn (fun d => d - d0) ?_ ?_
    · intro d hd
      have hd' : s + a * d = u := (Finset.mem_filter.mp hd).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hsub : (s + a * d) - (s + a * d0) = 0 := by rw [hd', hd0', sub_self]
      have hring : a * (d - d0) = (s + a * d) - (s + a * d0) := by ring
      rw [hring, hsub]
    · intro d1 _ d2 _ heq
      exact sub_left_inj.mp heq

private lemma card_preimage_le {m : ℕ} [NeZero m] (a s : ZMod m) (U : Finset (ZMod m)) :
    (Finset.univ.filter fun d : ZMod m => s + a * d ∈ U).card ≤
    (Finset.univ.filter fun x : ZMod m => a * x = 0).card * U.card := by
  classical
  let K := (Finset.univ.filter fun x : ZMod m => a * x = 0).card
  have hsub : (Finset.univ.filter fun d : ZMod m => s + a * d ∈ U) ⊆
      U.biUnion (fun u => Finset.univ.filter fun d : ZMod m => s + a * d = u) := by
    intro d hd
    have hmem : s + a * d ∈ U := (Finset.mem_filter.mp hd).2
    exact Finset.mem_biUnion.mpr ⟨s + a * d, hmem, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  calc
    (Finset.univ.filter fun d : ZMod m => s + a * d ∈ U).card
        ≤ (U.biUnion (fun u => Finset.univ.filter fun d : ZMod m => s + a * d = u)).card :=
          Finset.card_le_card hsub
    _ ≤ ∑ u ∈ U, (Finset.univ.filter fun d : ZMod m => s + a * d = u).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ U, K := Finset.sum_le_sum fun u _ => card_fiber_le_ker a s u
    _ = K * U.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

private lemma sum_card_F_le {m : ℕ} [NeZero m] (a c : ZMod m) (U : Finset (ZMod m)) :
    (∑ p : ZMod m × ZMod m,
      ((U.filter (fun s => s + a * p.1 ∈ U ∧ s + c * p.2 ∈ U ∧
        s + a * p.1 + c * p.2 ∈ U)).card : ℝ)) ≤
    (((Finset.univ.filter fun x : ZMod m => a * x = 0).card : ℝ) *
      ((Finset.univ.filter fun x : ZMod m => c * x = 0).card : ℝ) *
      (U.card : ℝ) ^ 3) := by
  classical
  let ka := (Finset.univ.filter fun x : ZMod m => a * x = 0).card
  let kc := (Finset.univ.filter fun x : ZMod m => c * x = 0).card
  have hnat : (∑ p : ZMod m × ZMod m,
      (U.filter (fun s => s + a * p.1 ∈ U ∧ s + c * p.2 ∈ U ∧
        s + a * p.1 + c * p.2 ∈ U)).card) ≤ ka * kc * U.card ^ 3 := by
    rw [Fintype.sum_prod_type]
    have hcard : ∀ d e : ZMod m,
        (U.filter (fun s => s + a * d ∈ U ∧ s + c * e ∈ U ∧ s + a * d + c * e ∈ U)).card =
        ∑ s ∈ U, if s + a * d ∈ U ∧ s + c * e ∈ U ∧ s + a * d + c * e ∈ U then 1 else 0 := by
      intro d e
      rw [Finset.card_filter]
    simp_rw [hcard]
    calc
      (∑ d : ZMod m, ∑ e : ZMod m, ∑ s ∈ U,
          if s + a * d ∈ U ∧ s + c * e ∈ U ∧ s + a * d + c * e ∈ U then 1 else 0)
          = ∑ d : ZMod m, ∑ s ∈ U, ∑ e : ZMod m,
              if s + a * d ∈ U ∧ s + c * e ∈ U ∧ s + a * d + c * e ∈ U then 1 else 0 := by
            refine Finset.sum_congr rfl fun d _ => Finset.sum_comm
      _ = ∑ s ∈ U, ∑ d : ZMod m, ∑ e : ZMod m,
            if s + a * d ∈ U ∧ s + c * e ∈ U ∧ s + a * d + c * e ∈ U then 1 else 0 := by
          exact Finset.sum_comm
      _ ≤ ∑ s ∈ U, (ka * U.card) * (kc * U.card) := by
          refine Finset.sum_le_sum fun s _ => ?_
          have h1 : (∑ d : ZMod m, ∑ e : ZMod m,
              if s + a * d ∈ U ∧ s + c * e ∈ U ∧ s + a * d + c * e ∈ U then 1 else 0) ≤
              ∑ d : ZMod m, ∑ e : ZMod m,
                (if s + a * d ∈ U then 1 else 0) * (if s + c * e ∈ U then 1 else 0) := by
            refine Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun e _ => ?_
            split_ifs <;> simp_all
          have h2 : (∑ d : ZMod m, ∑ e : ZMod m,
              (if s + a * d ∈ U then 1 else 0) * (if s + c * e ∈ U then 1 else 0)) =
              (Finset.univ.filter fun d : ZMod m => s + a * d ∈ U).card *
              (Finset.univ.filter fun e : ZMod m => s + c * e ∈ U).card := by
            rw [← Finset.sum_mul_sum, Finset.card_filter, Finset.card_filter]
          calc
            _ ≤ _ := h1
            _ = _ := h2
            _ ≤ (ka * U.card) * (kc * U.card) :=
              Nat.mul_le_mul (card_preimage_le a s U) (card_preimage_le c s U)
      _ = ka * kc * U.card ^ 3 := by
          rw [Finset.sum_const, smul_eq_mul]
          ring
  exact_mod_cast hnat

end TwoSlopeRectangleSumAux

theorem Conjectures.TwinPrimes.TwoSlopeRectangleSumWithKernelCosts : (by
  classical
  exact
    ∀ m : ℕ, ∀ hm : 0 < m,
    letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
    ∀ (χ : ZMod m → ℂ), (∀ x, ‖χ x‖ = 1) → (∀ x y, χ (x+y) = χ x*χ y) →
    (∀ z : ZMod m, z ≠ 0 → (∑ s : ZMod m, χ (z*s)) = 0) →
    let g := fun a : ZMod m => (((Finset.univ.filter (fun x : ZMod m => a*x=0)).card):ℝ)
    ∀ (A B C E : ZMod m) (S T : Finset (ZMod m)) (b : ZMod m → ZMod m → ZMod m → ℂ) (K : ℝ),
    (∀ d e z, ‖∑ x : ZMod m, b d e x * χ (z*x)‖ ≤ K) →
    let F := fun (U : Finset (ZMod m)) (a c : ZMod m) =>
     U.filter (fun s => s+a ∈ U ∧ s+c ∈ U ∧ s+a+c ∈ U)
    let R := fun (d e : ZMod m) => ∑ x : ZMod m, ∑ j : ZMod m,
     if A*x+(A+B)*j ∈ F S (A*d) (B*e) ∧ C*x+(C+E)*j ∈ F T (C*d) (E*e)
     then b d e x else 0
    (∑ d, ∑ e, ‖R d e‖)^2 ≤ K^2*g (A+B)*g (C+E)*g A*g B*g C*g E*(S.card:ℝ)^3*(T.card:ℝ)^3) := by
  classical
  intro m hm
  let _ : NeZero m := ⟨Nat.ne_of_gt hm⟩
  intro χ hχ1 hχmul hχorth g A B C E S T b K hb F R
  have hK : 0 ≤ K := le_trans (norm_nonneg _) (hb 0 0 0)
  have hg_nn : ∀ a : ZMod m, 0 ≤ g a := fun _ => Nat.cast_nonneg _
  let c0 : ℝ := K * Real.sqrt (g (A + B) * g (C + E))
  have hc0_nn : 0 ≤ c0 := mul_nonneg hK (Real.sqrt_nonneg _)
  let u : ZMod m × ZMod m → ℝ := fun p => Real.sqrt ((F S (A * p.1) (B * p.2)).card : ℝ)
  let v : ZMod m × ZMod m → ℝ := fun p => Real.sqrt ((F T (C * p.1) (E * p.2)).card : ℝ)
  have hpt : ∀ p : ZMod m × ZMod m, ‖R p.1 p.2‖ ≤ c0 * (u p * v p) := by
    rintro ⟨d, e⟩
    have hfib := Conjectures.TwinPrimes.TwoSlopeTwistedFibreBound m hm χ hχ1 hχmul hχorth
      A B C E (F S (A * d) (B * e)) (F T (C * d) (E * e)) (b d e) K (hb d e)
    have hsq_eq : (c0 * (u (d, e) * v (d, e))) ^ 2 =
        K ^ 2 * g (A + B) * g (C + E) * ((F S (A * d) (B * e)).card : ℝ) *
          ((F T (C * d) (E * e)).card : ℝ) := by
      dsimp only [c0, u, v]
      rw [mul_pow, mul_pow, mul_pow,
        Real.sq_sqrt (mul_nonneg (hg_nn (A + B)) (hg_nn (C + E))),
        Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
      ring
    have hsq_le : ‖R d e‖ ^ 2 ≤ (c0 * (u (d, e) * v (d, e))) ^ 2 := by
      rw [hsq_eq]
      exact hfib
    have hrhs_nn : 0 ≤ c0 * (u (d, e) * v (d, e)) :=
      mul_nonneg hc0_nn (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hlhs_nn : 0 ≤ ‖R d e‖ := norm_nonneg _
    nlinarith
  have hsum_le : (∑ d : ZMod m, ∑ e : ZMod m, ‖R d e‖) ≤
      c0 * ∑ p : ZMod m × ZMod m, u p * v p := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun d _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun e _ => hpt (d, e)
  have hsum_nn : 0 ≤ ∑ d : ZMod m, ∑ e : ZMod m, ‖R d e‖ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hcs : (∑ p : ZMod m × ZMod m, u p * v p) ^ 2 ≤
      (∑ p : ZMod m × ZMod m, u p ^ 2) * (∑ p : ZMod m × ZMod m, v p ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have hu2 : (∑ p : ZMod m × ZMod m, u p ^ 2) =
      ∑ p : ZMod m × ZMod m, ((F S (A * p.1) (B * p.2)).card : ℝ) := by
    refine Finset.sum_congr rfl fun p _ => Real.sq_sqrt (Nat.cast_nonneg _)
  have hv2 : (∑ p : ZMod m × ZMod m, v p ^ 2) =
      ∑ p : ZMod m × ZMod m, ((F T (C * p.1) (E * p.2)).card : ℝ) := by
    refine Finset.sum_congr rfl fun p _ => Real.sq_sqrt (Nat.cast_nonneg _)
  have hS_bound : (∑ p : ZMod m × ZMod m, ((F S (A * p.1) (B * p.2)).card : ℝ)) ≤
      g A * g B * (S.card : ℝ) ^ 3 :=
    TwoSlopeRectangleSumAux.sum_card_F_le A B S
  have hT_bound : (∑ p : ZMod m × ZMod m, ((F T (C * p.1) (E * p.2)).card : ℝ)) ≤
      g C * g E * (T.card : ℝ) ^ 3 :=
    TwoSlopeRectangleSumAux.sum_card_F_le C E T
  have hu2_nn : 0 ≤ ∑ p : ZMod m × ZMod m, u p ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv2_nn : 0 ≤ ∑ p : ZMod m × ZMod m, v p ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS_nn : 0 ≤ g A * g B * (S.card : ℝ) ^ 3 := by positivity
  have hc0_sq : c0 ^ 2 = K ^ 2 * g (A + B) * g (C + E) := by
    dsimp only [c0]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (hg_nn (A + B)) (hg_nn (C + E)))]
    ring
  calc
    (∑ d : ZMod m, ∑ e : ZMod m, ‖R d e‖) ^ 2
        ≤ (c0 * ∑ p : ZMod m × ZMod m, u p * v p) ^ 2 := by
          nlinarith [mul_nonneg hc0_nn (Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) =>
            mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) :
            0 ≤ ∑ p : ZMod m × ZMod m, u p * v p)]
    _ = c0 ^ 2 * (∑ p : ZMod m × ZMod m, u p * v p) ^ 2 := by ring
    _ ≤ c0 ^ 2 * ((∑ p : ZMod m × ZMod m, u p ^ 2) * (∑ p : ZMod m × ZMod m, v p ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg c0)
    _ ≤ c0 ^ 2 * ((g A * g B * (S.card : ℝ) ^ 3) * (g C * g E * (T.card : ℝ) ^ 3)) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg c0)
          rw [hu2, hv2]
          exact mul_le_mul hS_bound hT_bound (by rw [← hv2]; exact hv2_nn) hS_nn
    _ = K ^ 2 * g (A + B) * g (C + E) * g A * g B * g C * g E *
          (S.card : ℝ) ^ 3 * (T.card : ℝ) ^ 3 := by
          rw [hc0_sq]
          ring
