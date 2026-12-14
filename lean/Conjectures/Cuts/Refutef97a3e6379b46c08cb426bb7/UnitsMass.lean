import Conjectures.Cuts.Refutef97a3e6379b46c08cb426bb7.Defs

/-!
# Harmonic mass of reduced residue classes

The bounded error in counting complete periods is harmless after Abel
summation. We absorb the errors only after fixing the modulus.
-/

namespace PreGcd

open Filter Finset

private theorem recip_remainder {f : ℕ → ℝ} {C D : ℝ}
    (h : ∀ Y : ℕ, 1 ≤ Y → (∑ n ∈ Icc 1 Y, f n) ≤ C * Y + D)
    (N : ℕ) :
    (∑ n ∈ Icc 1 N, f n / n) ≤ C * (harmonic N : ℝ) + D +
      ((∑ n ∈ Icc 1 N, f n) - (C * N + D)) / ((N:ℝ)+1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h' := sub_nonpos.mpr (h (N+1) (by omega))
    have hlt : ((∑ n ∈ Icc 1 (N+1), f n) - (C * (N+1:ℕ) + D)) / ((N:ℝ)+1) ≤
        ((∑ n ∈ Icc 1 (N+1), f n) - (C * (N+1:ℕ) + D)) / (((N+1:ℕ):ℝ)+1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast at h' ⊢
      linarith
    refine le_trans ?_ (add_le_add_right hlt _)
    rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), harmonic_succ]
    refine (add_le_add_left ih _).trans ?_
    push_cast
    apply le_of_eq
    field_simp
    ring

theorem recip_of_partial_sum {f : ℕ → ℝ} {C D : ℝ} (hC : 0 ≤ C)
    (h : ∀ Y : ℕ, 1 ≤ Y → (∑ n ∈ Icc 1 Y, f n) ≤ C * Y + D)
    {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ Icc 1 N, f n / n) ≤ C * (1 + Real.log N) + D := by
  refine (recip_remainder h N).trans ?_
  refine (add_le_of_nonpos_right
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h N hN)) (by positivity))).trans ?_
  exact add_le_add_left (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) hC) _

theorem recip_of_sum {f : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ Y : ℕ, 1 ≤ Y → (∑ n ∈ Icc 1 Y, f n) ≤ C * Y)
    {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ Icc 1 N, f n / n) ≤ C * (1 + Real.log N) := by
  simpa only [add_zero] using
    recip_of_partial_sum (f := f) (D := 0) hC (by simpa only [add_zero]) hN

theorem unitsTo_card_bound {W : ℕ} (hW : Suitable W) (Y : ℕ) :
    ((unitsTo W Y).card:ℝ) ≤ density W * Y + W := by
  have hW' : 0 < W := hW.1
  have hcount : (unitsTo W Y).card ≤
      (range (Y / W + 1) ×ˢ ((range W).filter (fun a => W.Coprime a))).card := by
    apply card_le_card_of_injOn (fun a => (a / W, a % W))
    · intro a ha
      obtain ⟨ha', hac⟩ := mem_filter.mp ha
      apply mem_product.mpr
      refine ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp ha').2)),
        mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt a hW'), ?_⟩⟩
      rw [Nat.coprime_comm]
      change Nat.gcd (a % W) W = 1
      rw [← Nat.gcd_rec]
      exact hac.symm
    · intro a _ b _ hab
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj hab
      exact (Nat.div_add_mod a W).symm.trans
        (by rw [h₁,h₂]; exact Nat.div_add_mod b W)
  rw [card_product, card_range, ← Nat.totient_eq_card_coprime] at hcount
  refine le_trans (Nat.cast_le.mpr hcount) ?_
  push_cast
  calc
    _ ≤ ((Y:ℝ) / W + 1) * W.totient :=
      mul_le_mul_of_nonneg_right (add_le_add_left Nat.cast_div_le _) (by positivity)
    _ = density W * Y + W.totient := by unfold density; ring
    _ ≤ _ := add_le_add_right (Nat.cast_le.mpr (Nat.totient_le W)) _

private lemma units_inverse_sq {W N : ℕ} (hN : 1 ≤ N) :
    (∑ i ∈ unitsTo W N, 1 / (i:ℝ)^2) ≤ 2 := by
  calc
    _ ≤ ∑ i ∈ Icc 1 N, 1 / (i:ℝ)^2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ ≤ ∑ i ∈ Icc 1 N, (-(2 / ((i+1:ℕ):ℝ)) - -(2 / (i:ℝ))) := by
      apply sum_le_sum
      intro i hi
      have h : (1:ℝ) ≤ i := by exact_mod_cast (mem_Icc.mp hi).1
      have hi' : (0:ℝ) < i := by linarith
      push_cast
      field_simp
      linarith
    _ ≤ 2 := by
      rw [sum_Icc_sub hN (fun i : ℕ => -(2 / (i:ℝ)))]
      rw [Nat.cast_one, div_one, sub_neg_eq_add]
      exact add_le_of_nonpos_left (neg_nonpos.mpr (by positivity))

private lemma units_reciprocal {W N : ℕ} (hW : Suitable W) (hN : 1 ≤ N) :
    (∑ d ∈ unitsTo W N, 1 / (d:ℝ)) ≤ density W * (1 + Real.log N) + W := by
  let f := fun d : ℕ => if d.Coprime W then (1:ℝ) else 0
  have h : ∀ Y : ℕ, 1 ≤ Y → (∑ d ∈ Icc 1 Y, f d) ≤ density W * Y + W := by
    intro Y _
    simpa only [f, unitsTo, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      using unitsTo_card_bound hW Y
  have hp : 0 ≤ density W := by unfold density; positivity
  simpa only [unitsTo, f, ite_div, zero_div, ← sum_filter] using recip_of_partial_sum hp h hN

private lemma inner_mass {W v : ℕ} (hW : Suitable W) (hv : 1 ≤ v) :
    (∑ _u ∈ unitsTo W (v-1), 1 / (v:ℝ)^2) ≤
      density W * (1 / (v:ℝ)) + (W:ℝ) * (1 / (v:ℝ)^2) := by
  have hw : 0 ≤ density W := by unfold density; positivity
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  have ht : ((unitsTo W (v-1)).card:ℝ) ≤ density W * v + W := by
    apply (unitsTo_card_bound hW _).trans
    gcongr
    exact Nat.sub_le _ _
  rw [sum_const, nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 1 / (v:ℝ)^2)).trans
  apply le_of_eq
  field_simp

theorem units_mass (W : ℕ) (hW : Suitable W) : ∀ᶠ X : ℕ in atTop,
    (∑ d ∈ unitsTo W X.sqrt, 1 / (d:ℝ)) ≤ 2*density W*Real.log X ∧
    (∑ v ∈ unitsTo W X.sqrt, ∑ _u ∈ unitsTo W (v-1), 1 / (v:ℝ)^2) ≤
      4*density W^2*Real.log X := by
  have hp : 0 < density W := by
    unfold density
    exact div_pos (by exact_mod_cast Nat.totient_pos.mpr hW.1) (by exact_mod_cast hW.1)
  have hlog : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,
    (hlog.const_mul_atTop hp).eventually (eventually_ge_atTop (density W + W)),
    (hlog.const_mul_atTop (pow_pos hp 2)).eventually (eventually_ge_atTop (W:ℝ))]
    with X hx h1 h2
  have hs : 1 ≤ X.sqrt := Nat.sqrt_pos.mpr hx
  have hroot : Real.log X.sqrt ≤ Real.log X :=
    Real.log_le_log (by exact_mod_cast hs) (by exact_mod_cast Nat.sqrt_le_self X)
  have hsum : (∑ d ∈ unitsTo W X.sqrt, 1 / (d:ℝ)) ≤ 2*density W*Real.log X := by
    refine (units_reciprocal hW hs).trans ?_
    linarith [mul_le_mul_of_nonneg_left hroot hp.le]
  refine ⟨hsum, ?_⟩
  calc
    _ ≤ ∑ v ∈ unitsTo W X.sqrt, (density W * (1 / (v:ℝ)) + (W:ℝ) * (1 / (v:ℝ)^2)) :=
      sum_le_sum fun v hv => inner_mass hW (mem_Icc.mp (mem_filter.mp hv).1).1
    _ ≤ density W * (2 * density W * Real.log X) + (W:ℝ) * 2 := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left hsum hp.le)
        (mul_le_mul_of_nonneg_left (units_inverse_sq hs) (by positivity))
    _ ≤ _ := by linarith

end PreGcd
