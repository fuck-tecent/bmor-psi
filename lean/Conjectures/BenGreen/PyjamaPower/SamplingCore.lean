import Conjectures.BenGreen.PyjamaPower.Defs
import Conjectures.BenGreen.PyjamaPower.PrimesAndDiff
import Conjectures.BenGreen.PyjamaPower.RingAlgebra

noncomputable section

namespace PyjamaUpper

namespace SamplingMod

open scoped BigOperators Classical

/-! ## Section A: Discrete Unit-Circle Phases and Product Bound -/

/-- Discrete unit-circle phase `exp(2πi k / Q)` for `k : ZMod Q`. -/
def phaseC (Q : ℕ) (k : ZMod Q) : ℂ :=
  Complex.exp (((2 * Real.pi * (k.val : ℝ) / (Q : ℝ) : ℝ) : ℂ) * Complex.I)

lemma norm_phaseC (Q : ℕ) (k : ZMod Q) : ‖phaseC Q k‖ = 1 := by
  unfold phaseC
  exact Complex.norm_exp_ofReal_mul_I _

lemma phaseC_zero (Q : ℕ) : phaseC Q 0 = 1 := by
  unfold phaseC
  simp

lemma phaseC_add (Q : ℕ) [NeZero Q] (k₁ k₂ : ZMod Q) :
    phaseC Q (k₁ + k₂) = phaseC Q k₁ * phaseC Q k₂ := by
  unfold phaseC
  rw [← Complex.exp_add]
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Q))
  have hval : (k₁ + k₂).val = (k₁.val + k₂.val) % Q := ZMod.val_add k₁ k₂
  have hmod : ((k₁.val + k₂.val : ℕ) : ℤ) =
      (((k₁ + k₂).val : ℕ) : ℤ) + ((k₁.val + k₂.val) / Q : ℕ) * (Q : ℤ) := by
    rw [hval]
    have h := Nat.mod_add_div (k₁.val + k₂.val) Q
    have h' : ((k₁.val + k₂.val : ℕ) : ℤ) =
        (((k₁.val + k₂.val) % Q : ℕ) : ℤ) + ((Q : ℤ) * ((k₁.val + k₂.val) / Q : ℕ)) := by
      exact_mod_cast h.symm
    linarith
  let q : ℤ := ((k₁.val + k₂.val) / Q : ℕ)
  have hreal : (2 * Real.pi * (k₁.val : ℝ) / (Q : ℝ)) +
      (2 * Real.pi * (k₂.val : ℝ) / (Q : ℝ)) =
      (2 * Real.pi * ((k₁ + k₂).val : ℝ) / (Q : ℝ)) + (q : ℝ) * (2 * Real.pi) := by
    have hR : ((k₁.val : ℝ) + (k₂.val : ℝ)) = ((k₁ + k₂).val : ℝ) + (q : ℝ) * (Q : ℝ) := by
      have h1 := congrArg (Int.cast (R := ℝ)) hmod
      simpa [q] using h1
    field_simp [hQpos.ne']
    nlinarith
  have hC : (((2 * Real.pi * (k₁.val : ℝ) / (Q : ℝ) : ℝ) : ℂ) * Complex.I) +
      (((2 * Real.pi * (k₂.val : ℝ) / (Q : ℝ) : ℝ) : ℂ) * Complex.I) =
      (((2 * Real.pi * ((k₁ + k₂).val : ℝ) / (Q : ℝ) : ℝ) : ℂ) * Complex.I) +
      (q : ℂ) * (2 * Real.pi * Complex.I) := by
    have := congrArg (fun x : ℝ => (x : ℂ) * Complex.I) hreal
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast,
      Complex.ofReal_ofNat, add_mul] at this
    simpa [mul_assoc] using this
  rw [hC, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma phaseC_two_mul (Q : ℕ) [NeZero Q] (k : ZMod Q) :
    phaseC Q (2 * k) = (phaseC Q k) ^ 2 := by
  rw [two_mul, phaseC_add, sq]

lemma phaseC_sum {ι : Type*} [DecidableEq ι] (Q : ℕ) [NeZero Q]
    (s : Finset ι) (f : ι → ZMod Q) :
    phaseC Q (∑ i ∈ s, f i) = ∏ i ∈ s, phaseC Q (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [phaseC_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, phaseC_add, ih]

lemma re_mul_phaseC (Q : ℕ) (w : ℂ) (k : ZMod Q) :
    (w * phaseC Q k).re = ‖w‖ * Real.cos (2 * Real.pi * (k.val : ℝ) / (Q : ℝ) + Complex.arg w) := by
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
  unfold phaseC
  rw [mul_assoc, ← Complex.exp_add]
  have harg : (Complex.arg w : ℂ) * Complex.I +
      (((2 * Real.pi * (k.val : ℝ) / (Q : ℝ) : ℝ) : ℂ) * Complex.I) =
      (((2 * Real.pi * (k.val : ℝ) / (Q : ℝ) + Complex.arg w : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]

lemma mul_two_bijective_zmod (Q : ℕ) (hQ : Odd Q) :
    Function.Bijective (fun k : ZMod Q => (2 : ZMod Q) * k) := by
  have hcop : Nat.Coprime 2 Q := Nat.coprime_two_left.mpr hQ
  have hunit : IsUnit (2 : ZMod Q) := (ZMod.isUnit_iff_coprime 2 Q).mpr hcop
  obtain ⟨u, hu⟩ := hunit
  refine ⟨fun a b hab => ?_, fun b => ⟨((u⁻¹ : (ZMod Q)ˣ) : ZMod Q) * b, ?_⟩⟩
  · have h1 := congrArg (fun x => ((u⁻¹ : (ZMod Q)ˣ) : ZMod Q) * x) hab
    simp only [← hu, ← mul_assoc, Units.inv_mul, one_mul] at h1
    exact h1
  · dsimp only
    rw [← hu, ← mul_assoc, Units.mul_inv, one_mul]

lemma card_primeFactors_le_log (m m₀ : ℕ) (hm1 : 1 ≤ m) (hm0 : m ≤ m₀) :
    (m.primeFactors.card : ℝ) ≤ Real.log (m₀ : ℝ) / Real.log 2 := by
  have hpow : 2 ^ m.primeFactors.card ≤ m := by
    have hdvd_gen : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ p ∣ m) → ∏ p ∈ s, p ∣ m := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro h
        rw [Finset.prod_insert ha]
        have haP := (h a (Finset.mem_insert_self a s)).1
        have haD := (h a (Finset.mem_insert_self a s)).2
        have hsD := ih (fun p hp => h p (Finset.mem_insert_of_mem hp))
        have hcop : Nat.Coprime a (∏ p ∈ s, p) :=
          Nat.Coprime.prod_right fun p hp =>
            (Nat.coprime_primes haP (h p (Finset.mem_insert_of_mem hp)).1).mpr
              (fun heq => ha (heq ▸ hp))
        exact hcop.mul_dvd_of_dvd_of_dvd haD hsD
    have hdvd : ∏ p ∈ m.primeFactors, p ∣ m :=
      hdvd_gen m.primeFactors fun p hp =>
        ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp⟩
    calc 2 ^ m.primeFactors.card
        = ∏ _p ∈ m.primeFactors, (2 : ℕ) := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ m.primeFactors, p :=
          Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ m := Nat.le_of_dvd (by omega) hdvd
  have hpow_le : (2 : ℝ) ^ m.primeFactors.card ≤ (m₀ : ℝ) := by
    exact_mod_cast hpow.trans hm0
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hlog2]
  have hlog := Real.log_le_log (by positivity) hpow_le
  rwa [Real.log_pow] at hlog

private lemma one_sub_sum_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a : ι → ℝ) (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hx0 : 0 ≤ a x := ha0 x (Finset.mem_insert_self x s)
    have hx1 : a x ≤ 1 := ha1 x (Finset.mem_insert_self x s)
    have hs_ih : 1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) :=
      ih (fun i hi => ha0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => ha1 i (Finset.mem_insert_of_mem hi))
    have hsum_nn : 0 ≤ ∑ i ∈ s, a i :=
      Finset.sum_nonneg fun i hi => ha0 i (Finset.mem_insert_of_mem hi)
    have hmul : (1 - a x) * (1 - ∑ i ∈ s, a i) ≤ (1 - a x) * ∏ i ∈ s, (1 - a i) :=
      mul_le_mul_of_nonneg_left hs_ih (by linarith)
    nlinarith

lemma prod_one_sub_ge_half {C_loc : ℝ} (hC : 0 < C_loc) {m m₀ Y : ℕ}
    (hm1 : 1 ≤ m) (hm0 : m ≤ m₀) (hm₀2 : 2 ≤ m₀)
    (hpY : ∀ p : ℕ, p.Prime → p ∣ m → Y < p)
    (hY : (2 * C_loc * (Real.log (m₀ : ℝ) / Real.log 2 + 1)) ^ 4 ≤ (Y : ℝ)) :
    (1 / 2 : ℝ) ≤ ∏ p ∈ m.primeFactors, (1 - C_loc * (p : ℝ) ^ (-(1 / 4 : ℝ))) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogm₀ : 0 ≤ Real.log (m₀ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m₀))
  set L := Real.log (m₀ : ℝ) / Real.log 2 + 1
  have hL_pos : 0 < L := by positivity
  have hY_pos : (0 : ℝ) < (Y : ℝ) := lt_of_lt_of_le (by positivity) hY
  have hterm : ∀ p ∈ m.primeFactors, C_loc * (p : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 / (2 * L) := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    have hp_gt : (Y : ℝ) < (p : ℝ) := by exact_mod_cast hpY p hp_prime hp_dvd
    have hp_pos : (0 : ℝ) < (p : ℝ) := hY_pos.trans hp_gt
    have hYp : (2 * C_loc * L) ^ 4 ≤ (p : ℝ) := hY.trans hp_gt.le
    have h2CL : 2 * C_loc * L ≤ (p : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : ((2 * C_loc * L) ^ 4) ^ (1 / 4 : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hYp (by norm_num)
      have h2 : ((2 * C_loc * L) ^ 4) ^ (1 / 4 : ℝ) = 2 * C_loc * L := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      rwa [h2] at h1
    rw [Real.rpow_neg hp_pos.le, ← div_eq_mul_inv, div_le_div_iff₀ (Real.rpow_pos_of_pos hp_pos _) (by positivity)]
    linarith
  have h1 := one_sub_sum_le_prod m.primeFactors
    (fun p => C_loc * (p : ℝ) ^ (-(1 / 4 : ℝ)))
    (fun p hp => by
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
      positivity)
    (fun p hp => (hterm p hp).trans (by
      rw [div_le_one (by positivity)]; linarith [show 1 ≤ L by simp only [L]; linarith [div_nonneg hlogm₀ hlog2.le]]))
  have hsum : ∑ p ∈ m.primeFactors, C_loc * (p : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 / 2 := by
    calc ∑ p ∈ m.primeFactors, C_loc * (p : ℝ) ^ (-(1 / 4 : ℝ))
        ≤ ∑ _p ∈ m.primeFactors, (1 / (2 * L)) := Finset.sum_le_sum hterm
      _ = (m.primeFactors.card : ℝ) * (1 / (2 * L)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ L * (1 / (2 * L)) := by
          have hcard := card_primeFactors_le_log m m₀ hm1 hm0
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 1 / 2 := by field_simp [hL_pos.ne']
  linarith

/-! ## Section B: Ideal Experiment Lower Bound (Discrete `G_m × (ZMod Q)^d`) -/

/-- The ideal hit event on `circleGroup ℓ m × (Fin d → ZMod Q)`. -/
def IdealHit (ℓ m Q : ℕ) (Λ : CycloGaussMod ℓ m →+ ZMod m)
    (a : Fin ((ℓ - 1) / 2) → ℂ) (δ : ℝ)
    (x : CycloGaussMod.circleGroup ℓ m × (Fin ((ℓ - 1) / 2) → ZMod Q)) : Prop :=
  distInt (((Λ (x.1.1 : CycloGaussMod ℓ m)).val : ℝ) / (m : ℝ) +
    (∑ j : Fin ((ℓ - 1) / 2), a j * phaseC Q (x.2 j)).re) ≤ δ

private lemma distInt_zmod_sub_eq {m : ℕ} [NeZero m] (x y : ZMod m) (t : ℝ) :
    distInt (((x - y).val : ℝ) / (m : ℝ) + t) =
      distInt ((x.val : ℝ) / (m : ℝ) - (y.val : ℝ) / (m : ℝ) + t) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have hdvd : (m : ℤ) ∣ (((x - y).val : ℤ) - ((x.val : ℤ) - (y.val : ℤ))) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_self]
  obtain ⟨k, hk⟩ := hdvd
  have hreal : ((x - y).val : ℝ) / (m : ℝ) + t =
      ((x.val : ℝ) / (m : ℝ) - (y.val : ℝ) / (m : ℝ) + t) + (k : ℝ) := by
    have hkR : ((x - y).val : ℝ) - ((x.val : ℝ) - (y.val : ℝ)) = (m : ℝ) * (k : ℝ) := by
      exact_mod_cast hk
    field_simp [hm_pos.ne']
    linarith
  rw [hreal, distInt_add_int]

/-- Discrete ideal experiment lower bound: hitting probability at half-width `ε/4` is `≥ ε/256`. -/
lemma ideal_hit_prob_ge
    (ℓ m Q : ℕ) (_hℓ3 : 3 ≤ ℓ) [NeZero m] [NeZero Q]
    (hGmFin : Fintype (CycloGaussMod.circleGroup ℓ m))
    (Λ : CycloGaussMod ℓ m →+ ZMod m)
    {ε U : ℝ} (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4) (_hU : 0 ≤ U)
    (a : Fin ((ℓ - 1) / 2) → ℂ) (ha : ∀ j, ‖a j‖ ≤ U)
    (hQ : 128 * ((((ℓ - 1) / 2 : ℕ) : ℝ) * U + 1) / (ε / 4) ≤ (Q : ℝ))
    {Ω : Type} [Fintype Ω] [Nonempty Ω] (X : Ω → ZMod m)
    (hdom : ∀ y : ZMod m,
      (1 / 2 : ℝ) *
        (((Finset.univ.filter fun pq : Ω × Ω => X pq.1 - X pq.2 = y).card : ℝ) /
          ((Fintype.card Ω : ℝ) ^ 2)) ≤
      ((Finset.univ.filter fun g : CycloGaussMod.circleGroup ℓ m =>
          Λ (g.1 : CycloGaussMod ℓ m) = y).card : ℝ) /
        (Fintype.card (CycloGaussMod.circleGroup ℓ m) : ℝ)) :
    (ε / 256) * (Fintype.card (CycloGaussMod.circleGroup ℓ m ×
        (Fin ((ℓ - 1) / 2) → ZMod Q)) : ℝ) ≤
      ((Finset.univ.filter fun x : CycloGaussMod.circleGroup ℓ m × (Fin ((ℓ - 1) / 2) → ZMod Q) =>
        IdealHit ℓ m Q Λ a (ε / 4) x).card : ℝ) := by
  classical
  let G := CycloGaussMod.circleGroup ℓ m
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Q))
  -- Step 1: For any fixed `k : Fin d → ZMod Q`, average over common phase shift `k₀ : ZMod Q`
  have hfixed_k : ∀ k : Fin ((ℓ - 1) / 2) → ZMod Q,
      (ε / 256) * ((Fintype.card G : ℝ) * (Q : ℝ)) ≤
        ((Finset.univ.filter fun p : G × ZMod Q =>
          IdealHit ℓ m Q Λ a (ε / 4) (p.1, fun j => k j + p.2)).card : ℝ) := by
    intro k
    let w : ℂ := ∑ j : Fin ((ℓ - 1) / 2), a j * phaseC Q (k j)
    have hw_le : ‖w‖ ≤ (((ℓ - 1) / 2 : ℕ) : ℝ) * U := by
      calc ‖w‖ ≤ ∑ j : Fin ((ℓ - 1) / 2), ‖a j * phaseC Q (k j)‖ := norm_sum_le _ _
        _ = ∑ j : Fin ((ℓ - 1) / 2), ‖a j‖ := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [norm_mul, norm_phaseC, mul_one]
        _ ≤ ∑ _j : Fin ((ℓ - 1) / 2), U := Finset.sum_le_sum fun j _ => ha j
        _ = (((ℓ - 1) / 2 : ℕ) : ℝ) * U := by simp
    have hQ_w : 128 * (‖w‖ + 1) / (ε / 4) ≤ (Q : ℝ) := by
      have hnum : 128 * (‖w‖ + 1) ≤ 128 * ((((ℓ - 1) / 2 : ℕ) : ℝ) * U + 1) := by linarith
      exact (div_le_div_of_nonneg_right hnum (by positivity)).trans hQ
    have hshift : ∀ k₀ : ZMod Q,
        (∑ j : Fin ((ℓ - 1) / 2), a j * phaseC Q (k j + k₀)).re =
          ‖w‖ * Real.cos (2 * Real.pi * (k₀.val : ℝ) / (Q : ℝ) + Complex.arg w) := by
      intro k₀
      have hsum : ∑ j : Fin ((ℓ - 1) / 2), a j * phaseC Q (k j + k₀) = w * phaseC Q k₀ := by
        dsimp [w]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [phaseC_add, mul_assoc]
      rw [hsum, re_mul_phaseC]
    -- Apply `lem_diff_discrete` to `X_R ω = (X ω).val / m`
    let XR : Ω → ℝ := fun ω => ((X ω).val : ℝ) / (m : ℝ)
    have hdiff := lem_diff_discrete XR (norm_nonneg w) (by positivity : 0 < ε / 4)
      (by linarith : ε / 4 < 1 / 2) (Complex.arg w) hQ_w
    -- Count hits in `ZMod Q` for each fixed `y : ZMod m`
    let cY (y : ZMod m) : ℕ :=
      (Finset.univ.filter fun k₀ : ZMod Q =>
        distInt ((y.val : ℝ) / (m : ℝ) +
          ‖w‖ * Real.cos (2 * Real.pi * (k₀.val : ℝ) / (Q : ℝ) + Complex.arg w)) ≤ ε / 4).card
    -- Express `(Ω × Ω) × Fin Q` filter card via `∑ y : ZMod m`
    have hΩ_sum :
        ((Finset.univ.filter fun p : (Ω × Ω) × Fin Q =>
          distInt (XR p.1.1 - XR p.1.2 +
            ‖w‖ * Real.cos (2 * Real.pi * (p.2.val : ℝ) / (Q : ℝ) + Complex.arg w)) ≤ ε / 4).card : ℝ) =
        ∑ y : ZMod m,
          ((Finset.univ.filter fun pq : Ω × Ω => X pq.1 - X pq.2 = y).card : ℝ) * (cY y : ℝ) := by
      have hnat :
          (Finset.univ.filter fun p : (Ω × Ω) × Fin Q =>
            distInt (XR p.1.1 - XR p.1.2 +
              ‖w‖ * Real.cos (2 * Real.pi * (p.2.val : ℝ) / (Q : ℝ) + Complex.arg w)) ≤ ε / 4).card =
          ∑ y : ZMod m,
            (Finset.univ.filter fun pq : Ω × Ω => X pq.1 - X pq.2 = y).card * cY y := by
        have hpart := Finset.card_eq_sum_card_fiberwise
          (f := fun p : (Ω × Ω) × Fin Q => X p.1.1 - X p.1.2)
          (s := Finset.univ.filter fun p : (Ω × Ω) × Fin Q =>
            distInt (XR p.1.1 - XR p.1.2 +
              ‖w‖ * Real.cos (2 * Real.pi * (p.2.val : ℝ) / (Q : ℝ) + Complex.arg w)) ≤ ε / 4)
          (t := (Finset.univ : Finset (ZMod m)))
          (fun _ _ => Finset.mem_univ _)
        rw [hpart]
        refine Finset.sum_congr rfl fun y _ => ?_
        -- Bijection from fiber to `(filter (X p.1 - X p.2 = y)) × (filter k₀)` via `Fin Q ≃ ZMod Q`
        let eQ : Fin Q ≃ ZMod Q :=
          { toFun := fun k => (k.val : ZMod Q)
            invFun := fun k => ⟨k.val, k.val_lt⟩
            left_inv := fun k => Fin.ext (ZMod.val_natCast_of_lt k.isLt)
            right_inv := fun k => ZMod.natCast_zmod_val k }
        have hbij :
            ((Finset.univ.filter fun p : (Ω × Ω) × Fin Q =>
              distInt (XR p.1.1 - XR p.1.2 +
                ‖w‖ * Real.cos (2 * Real.pi * (p.2.val : ℝ) / (Q : ℝ) + Complex.arg w)) ≤ ε / 4).filter
              (fun p => X p.1.1 - X p.1.2 = y)).card =
            ((Finset.univ.filter fun pq : Ω × Ω => X pq.1 - X pq.2 = y) ×ˢ
             (Finset.univ.filter fun k₀ : ZMod Q =>
              distInt ((y.val : ℝ) / (m : ℝ) +
                ‖w‖ * Real.cos (2 * Real.pi * (k₀.val : ℝ) / (Q : ℝ) + Complex.arg w)) ≤ ε / 4)).card := by
          refine Finset.card_bij (fun p _ => (p.1, eQ p.2)) ?_ ?_ ?_
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hp ⊢
            refine ⟨hp.2, ?_⟩
            have hval : (eQ p.2).val = p.2.val := ZMod.val_natCast_of_lt p.2.isLt
            rw [hval, ← hp.2, distInt_zmod_sub_eq]
            exact hp.1
          · intro p₁ _ p₂ _ heq
            simp only [Prod.mk.injEq] at heq
            exact Prod.ext heq.1 (eQ.injective heq.2)
          · rintro ⟨pq, k₀⟩ hmem
            simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
            refine ⟨(pq, eQ.symm k₀), ?_, by simp⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨?_, hmem.1⟩
            have hval : (eQ.symm k₀).val = k₀.val := rfl
            rw [hval, ← distInt_zmod_sub_eq, hmem.1]
            exact hmem.2
        rw [hbij, Finset.card_product]
      exact_mod_cast hnat
    -- Express `G × ZMod Q` filter card via `∑ y : ZMod m`
    have hG_sum :
        ((Finset.univ.filter fun p : G × ZMod Q =>
          IdealHit ℓ m Q Λ a (ε / 4) (p.1, fun j => k j + p.2)).card : ℝ) =
        ∑ y : ZMod m,
          ((Finset.univ.filter fun g : G => Λ (g.1 : CycloGaussMod ℓ m) = y).card : ℝ) * (cY y : ℝ) := by
      have hnat :
          (Finset.univ.filter fun p : G × ZMod Q =>
            IdealHit ℓ m Q Λ a (ε / 4) (p.1, fun j => k j + p.2)).card =
          ∑ y : ZMod m,
            (Finset.univ.filter fun g : G => Λ (g.1 : CycloGaussMod ℓ m) = y).card * cY y := by
        have hpart := Finset.card_eq_sum_card_fiberwise
          (f := fun p : G × ZMod Q => Λ (p.1.1 : CycloGaussMod ℓ m))
          (s := Finset.univ.filter fun p : G × ZMod Q =>
            IdealHit ℓ m Q Λ a (ε / 4) (p.1, fun j => k j + p.2))
          (t := (Finset.univ : Finset (ZMod m)))
          (fun _ _ => Finset.mem_univ _)
        rw [hpart]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hbij :
            ((Finset.univ.filter fun p : G × ZMod Q =>
              IdealHit ℓ m Q Λ a (ε / 4) (p.1, fun j => k j + p.2)).filter
              (fun p => Λ (p.1.1 : CycloGaussMod ℓ m) = y)).card =
            ((Finset.univ.filter fun g : G => Λ (g.1 : CycloGaussMod ℓ m) = y) ×ˢ
             (Finset.univ.filter fun k₀ : ZMod Q =>
              distInt ((y.val : ℝ) / (m : ℝ) +
                ‖w‖ * Real.cos (2 * Real.pi * (k₀.val : ℝ) / (Q : ℝ) + Complex.arg w)) ≤ ε / 4)).card := by
          congr 1
          ext ⟨g, k₀⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, IdealHit]
          constructor
          · rintro ⟨hhit, hy⟩
            rw [hy, hshift k₀] at hhit
            exact ⟨hy, hhit⟩
          · rintro ⟨hy, hhit⟩
            refine ⟨?_, hy⟩
            rw [hy, hshift k₀]
            exact hhit
        rw [hbij, Finset.card_product]
      exact_mod_cast hnat
    -- Combine via `hdom`
    have hcomp : (1 / 2 : ℝ) *
        (((Finset.univ.filter fun p : (Ω × Ω) × Fin Q =>
          distInt (XR p.1.1 - XR p.1.2 +
            ‖w‖ * Real.cos (2 * Real.pi * (p.2.val : ℝ) / (Q : ℝ) + Complex.arg w)) ≤ ε / 4).card : ℝ) /
          ((Fintype.card Ω : ℝ) ^ 2)) ≤
        ((Finset.univ.filter fun p : G × ZMod Q =>
          IdealHit ℓ m Q Λ a (ε / 4) (p.1, fun j => k j + p.2)).card : ℝ) / (Fintype.card G : ℝ) := by
      rw [hΩ_sum, hG_sum, Finset.sum_div, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      have hy := hdom y
      have hcy : 0 ≤ (cY y : ℝ) := Nat.cast_nonneg _
      have hlhs : (1 / 2 : ℝ) * (((Finset.univ.filter fun pq : Ω × Ω => X pq.1 - X pq.2 = y).card : ℝ) *
          (cY y : ℝ) / (Fintype.card Ω : ℝ) ^ 2) =
          ((1 / 2 : ℝ) * (((Finset.univ.filter fun pq : Ω × Ω => X pq.1 - X pq.2 = y).card : ℝ) /
            (Fintype.card Ω : ℝ) ^ 2)) * (cY y : ℝ) := by ring
      have hrhs : ((Finset.univ.filter fun g : G => Λ (g.1 : CycloGaussMod ℓ m) = y).card : ℝ) *
          (cY y : ℝ) / (Fintype.card G : ℝ) =
          (((Finset.univ.filter fun g : G => Λ (g.1 : CycloGaussMod ℓ m) = y).card : ℝ) /
            (Fintype.card G : ℝ)) * (cY y : ℝ) := by ring
      rw [hlhs, hrhs]
      exact mul_le_mul_of_nonneg_right hy hcy
    have hdiv : (ε / 256) * (Q : ℝ) ≤
        ((Finset.univ.filter fun p : G × ZMod Q =>
          IdealHit ℓ m Q Λ a (ε / 4) (p.1, fun j => k j + p.2)).card : ℝ) / (Fintype.card G : ℝ) := by
      have hdiff' : (ε / 128) * (Q : ℝ) ≤
          ((Finset.univ.filter fun p : (Ω × Ω) × Fin Q =>
            distInt (XR p.1.1 - XR p.1.2 +
              ‖w‖ * Real.cos (2 * Real.pi * (p.2.val : ℝ) / (Q : ℝ) + Complex.arg w)) ≤ ε / 4).card : ℝ) /
            ((Fintype.card Ω : ℝ) ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        have : (ε / 128) * (Q : ℝ) * (Fintype.card Ω : ℝ) ^ 2 =
            ((ε / 4) / 32) * ((Fintype.card Ω : ℝ) ^ 2 * (Q : ℝ)) := by ring
        rw [this]
        exact hdiff
      linarith
    rw [le_div_iff₀ hG_pos] at hdiv
    linarith
  -- Step 2: Sum `hfixed_k` over all `k : Fin d → ZMod Q` and divide by `Q`
  have hsum_shift :
      ∑ k : Fin ((ℓ - 1) / 2) → ZMod Q,
        (Finset.univ.filter fun p : G × ZMod Q =>
          IdealHit ℓ m Q Λ a (ε / 4) (p.1, fun j => k j + p.2)).card =
      Q * (Finset.univ.filter fun x : G × (Fin ((ℓ - 1) / 2) → ZMod Q) =>
        IdealHit ℓ m Q Λ a (ε / 4) x).card := by
    have h1 :
        ∑ k : Fin ((ℓ - 1) / 2) → ZMod Q,
          (Finset.univ.filter fun p : G × ZMod Q =>
            IdealHit ℓ m Q Λ a (ε / 4) (p.1, fun j => k j + p.2)).card =
        (Finset.univ.filter fun q : (Fin ((ℓ - 1) / 2) → ZMod Q) × (G × ZMod Q) =>
          IdealHit ℓ m Q Λ a (ε / 4) (q.2.1, fun j => q.1 j + q.2.2)).card := by
      simp_rw [Finset.card_filter]
      exact (Fintype.sum_prod_type (fun q : (Fin ((ℓ - 1) / 2) → ZMod Q) × (G × ZMod Q) =>
        if IdealHit ℓ m Q Λ a (ε / 4) (q.2.1, fun j => q.1 j + q.2.2) then (1 : ℕ) else 0)).symm
    rw [h1]
    have hbij :
        (Finset.univ.filter fun q : (Fin ((ℓ - 1) / 2) → ZMod Q) × (G × ZMod Q) =>
          IdealHit ℓ m Q Λ a (ε / 4) (q.2.1, fun j => q.1 j + q.2.2)).card =
        ((Finset.univ : Finset (ZMod Q)) ×ˢ
         (Finset.univ.filter fun x : G × (Fin ((ℓ - 1) / 2) → ZMod Q) =>
          IdealHit ℓ m Q Λ a (ε / 4) x)).card := by
      refine Finset.card_bij (fun q _ => (q.2.2, (q.2.1, fun j => q.1 j + q.2.2))) ?_ ?_ ?_
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hq ⊢
        exact hq
      · intro q₁ _ q₂ _ heq
        simp only [Prod.mk.injEq] at heq
        obtain ⟨h22, h21, hfun⟩ := heq
        refine Prod.ext (funext fun j => ?_) (Prod.ext h21 h22)
        have hj := congrFun hfun j
        rw [h22] at hj
        exact add_right_cancel hj
      · rintro ⟨k₀, ⟨g, k'⟩⟩ hmem
        simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter] at hmem
        refine ⟨(fun j => k' j - k₀, (g, k₀)), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          simpa [sub_add_cancel] using hmem
        · simp [sub_add_cancel]
    rw [hbij, Finset.card_product, Finset.card_univ, ZMod.card]
  have hsum_ge :
      (Fintype.card (Fin ((ℓ - 1) / 2) → ZMod Q) : ℝ) * ((ε / 256) * ((Fintype.card G : ℝ) * (Q : ℝ))) ≤
      (Q : ℝ) * ((Finset.univ.filter fun x : G × (Fin ((ℓ - 1) / 2) → ZMod Q) =>
        IdealHit ℓ m Q Λ a (ε / 4) x).card : ℝ) := by
    have hsumR :
        ∑ k : Fin ((ℓ - 1) / 2) → ZMod Q,
          ((Finset.univ.filter fun p : G × ZMod Q =>
            IdealHit ℓ m Q Λ a (ε / 4) (p.1, fun j => k j + p.2)).card : ℝ) =
        (Q : ℝ) * ((Finset.univ.filter fun x : G × (Fin ((ℓ - 1) / 2) → ZMod Q) =>
          IdealHit ℓ m Q Λ a (ε / 4) x).card : ℝ) := by
      exact_mod_cast hsum_shift
    rw [← hsumR]
    calc (Fintype.card (Fin ((ℓ - 1) / 2) → ZMod Q) : ℝ) *
            ((ε / 256) * ((Fintype.card G : ℝ) * (Q : ℝ)))
        = ∑ _k : Fin ((ℓ - 1) / 2) → ZMod Q, (ε / 256) * ((Fintype.card G : ℝ) * (Q : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun k _ => hfixed_k k
  have hcard_prod :
      (Fintype.card (G × (Fin ((ℓ - 1) / 2) → ZMod Q)) : ℝ) =
      (Fintype.card G : ℝ) * (Fintype.card (Fin ((ℓ - 1) / 2) → ZMod Q) : ℝ) := by
    rw [Fintype.card_prod, Nat.cast_mul]
  rw [hcard_prod]
  nlinarith

/-! ## Section C: Pairwise-Independent Subset Products + Chebyshev Inequality -/

/-- Nonempty subsets of `Fin s`. -/
abbrev NonemptySub (s : ℕ) := {I : Finset (Fin s) // I.Nonempty}

lemma card_nonemptySub (s : ℕ) : Fintype.card (NonemptySub s) = 2 ^ s - 1 := by
  classical
  have h1 : (Finset.univ.filter fun I : Finset (Fin s) => I.Nonempty).card + 1 =
      Fintype.card (Finset (Fin s)) := by
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Finset (Fin s))))
      (p := fun I : Finset (Fin s) => I.Nonempty)
    have hempty : (Finset.univ.filter fun I : Finset (Fin s) => ¬ I.Nonempty) = {∅} := by
      ext I; simp [Finset.not_nonempty_iff_eq_empty]
    rw [hempty, Finset.card_singleton, Finset.card_univ] at hpart
    exact hpart
  have h2 : Fintype.card (NonemptySub s) =
      (Finset.univ.filter fun I : Finset (Fin s) => I.Nonempty).card := by
    rw [Fintype.card_subtype]
  rw [h2, Fintype.card_finset, Fintype.card_fin] at *
  omega

/-- Product of `x : Fin s → H` over a nonempty subset `I`. -/
def prodSub {H : Type*} [CommGroup H] {s : ℕ} (x : Fin s → H) (I : NonemptySub s) : H :=
  ∏ t ∈ I.1, x t

private lemma card_prodSub_mem {H : Type*} [CommGroup H] [Fintype H] {s : ℕ}
    (A : H → Prop) [DecidablePred A] (I : NonemptySub s) :
    (Finset.univ.filter fun x : Fin s → H => A (prodSub x I)).card * Fintype.card H =
      Fintype.card (Fin s → H) * (Finset.univ.filter A).card := by
  classical
  obtain ⟨t₀, ht₀⟩ := I.2
  have hbij :
      (Finset.univ.filter fun x : Fin s → H => A (prodSub x I)).card =
      ((Finset.univ : Finset ({t : Fin s // t ≠ t₀} → H)) ×ˢ (Finset.univ.filter A)).card := by
    refine Finset.card_bij
      (fun x _ => (fun t : {t : Fin s // t ≠ t₀} => x t.1, prodSub x I)) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hx ⊢
      exact hx
    · intro x₁ _ x₂ _ heq
      simp only [Prod.mk.injEq] at heq
      obtain ⟨hrest, hprod⟩ := heq
      funext t
      by_cases ht : t = t₀
      · rw [ht]
        have h1 : prodSub x₁ I = x₁ t₀ * ∏ u ∈ I.1.erase t₀, x₁ u :=
          (Finset.mul_prod_erase I.1 x₁ ht₀).symm
        have h2 : prodSub x₂ I = x₂ t₀ * ∏ u ∈ I.1.erase t₀, x₂ u :=
          (Finset.mul_prod_erase I.1 x₂ ht₀).symm
        have herase : ∏ u ∈ I.1.erase t₀, x₁ u = ∏ u ∈ I.1.erase t₀, x₂ u := by
          refine Finset.prod_congr rfl fun u hu => ?_
          have hu' : u ≠ t₀ := (Finset.mem_erase.mp hu).1
          exact congrFun hrest ⟨u, hu'⟩
        rw [h1, h2, herase] at hprod
        exact mul_right_cancel hprod
      · exact congrFun hrest ⟨t, ht⟩
    · rintro ⟨f, h⟩ hmem
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter] at hmem
      let restProd : H := ∏ u ∈ I.1.erase t₀,
        if hu : u = t₀ then 1 else f ⟨u, hu⟩
      let x : Fin s → H := fun t => if ht : t = t₀ then h * restProd⁻¹ else f ⟨t, ht⟩
      have hx_prod : prodSub x I = h := by
        rw [prodSub, ← Finset.mul_prod_erase I.1 x ht₀]
        have heq_rest : ∏ u ∈ I.1.erase t₀, x u = restProd := by
          refine Finset.prod_congr rfl fun u hu => ?_
          have hu' : u ≠ t₀ := (Finset.mem_erase.mp hu).1
          simp [x, hu']
        rw [heq_rest]
        simp [x]
      refine ⟨x, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rwa [hx_prod]
      · refine Prod.ext (funext fun ⟨t, ht⟩ => by simp [x, ht]) hx_prod
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_fin]
  have hsub : Fintype.card {t : Fin s // t ≠ t₀} = s - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  rw [hsub]
  have hpow : Fintype.card H ^ (s - 1) * Fintype.card H = Fintype.card H ^ s := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero (Fin.pos t₀).ne')]
  calc Fintype.card H ^ (s - 1) * (Finset.univ.filter A).card * Fintype.card H
      = (Fintype.card H ^ (s - 1) * Fintype.card H) * (Finset.univ.filter A).card := by ring
    _ = Fintype.card H ^ s * (Finset.univ.filter A).card := by rw [hpow]

private lemma card_prodSub_pair {H : Type*} [CommGroup H] [Fintype H] {s : ℕ}
    (A : H → Prop) [DecidablePred A] (I₁ I₂ : NonemptySub s) (hne : I₁ ≠ I₂) :
    (Finset.univ.filter fun x : Fin s → H => A (prodSub x I₁) ∧ A (prodSub x I₂)).card *
        (Fintype.card H) ^ 2 =
      Fintype.card (Fin s → H) * (Finset.univ.filter A).card ^ 2 := by
  classical
  -- Find `(t₁, t₂)` with `t₁ ≠ t₂`, `t₁ ∈ I_a \ I_b`, `t₂ ∈ I_b`
  have hex : ∃ (a b : NonemptySub s) (t₁ t₂ : Fin s),
      (a = I₁ ∧ b = I₂ ∨ a = I₂ ∧ b = I₁) ∧
      t₁ ∈ a.1 ∧ t₁ ∉ b.1 ∧ t₂ ∈ b.1 ∧ t₁ ≠ t₂ := by
    have hset_ne : I₁.1 ≠ I₂.1 := fun h => hne (Subtype.ext h)
    by_cases hsub : I₁.1 ⊆ I₂.1
    · have hss : I₁.1 ⊂ I₂.1 := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hset_ne⟩
      obtain ⟨t₁, ht₁2, ht₁1⟩ := Finset.exists_of_ssubset hss
      obtain ⟨t₂, ht₂1⟩ := I₁.2
      exact ⟨I₂, I₁, t₁, t₂, Or.inr ⟨rfl, rfl⟩, ht₁2, ht₁1, ht₂1, fun h => ht₁1 (h ▸ ht₂1)⟩
    · rw [Finset.not_subset] at hsub
      obtain ⟨t₁, ht₁1, ht₁2⟩ := hsub
      obtain ⟨t₂, ht₂2⟩ := I₂.2
      exact ⟨I₁, I₂, t₁, t₂, Or.inl ⟨rfl, rfl⟩, ht₁1, ht₁2, ht₂2, fun h => ht₁2 (h ▸ ht₂2)⟩
  obtain ⟨a, b, t₁, t₂, hab, ht₁a, ht₁b, ht₂b, htne⟩ := hex
  have hsymm :
      (Finset.univ.filter fun x : Fin s → H => A (prodSub x I₁) ∧ A (prodSub x I₂)).card =
      (Finset.univ.filter fun x : Fin s → H => A (prodSub x a) ∧ A (prodSub x b)).card := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · congr 1; ext x; simp [and_comm]
  rw [hsymm]
  have hbij :
      (Finset.univ.filter fun x : Fin s → H => A (prodSub x a) ∧ A (prodSub x b)).card =
      ((Finset.univ : Finset ({t : Fin s // t ≠ t₁ ∧ t ≠ t₂} → H)) ×ˢ
       ((Finset.univ.filter A) ×ˢ (Finset.univ.filter A))).card := by
    refine Finset.card_bij
      (fun x _ => (fun t : {t : Fin s // t ≠ t₁ ∧ t ≠ t₂} => x t.1, (prodSub x a, prodSub x b)))
      ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hx ⊢
      exact hx
    · intro x₁ _ x₂ _ heq
      simp only [Prod.mk.injEq] at heq
      obtain ⟨hrest, ha_eq, hb_eq⟩ := heq
      -- First show `x₁ t₂ = x₂ t₂` using `hb_eq` (since `t₁ ∉ b.1`)
      have ht₂_eq : x₁ t₂ = x₂ t₂ := by
        have h1 : prodSub x₁ b = x₁ t₂ * ∏ u ∈ b.1.erase t₂, x₁ u :=
          (Finset.mul_prod_erase b.1 x₁ ht₂b).symm
        have h2 : prodSub x₂ b = x₂ t₂ * ∏ u ∈ b.1.erase t₂, x₂ u :=
          (Finset.mul_prod_erase b.1 x₂ ht₂b).symm
        have herase : ∏ u ∈ b.1.erase t₂, x₁ u = ∏ u ∈ b.1.erase t₂, x₂ u := by
          refine Finset.prod_congr rfl fun u hu => ?_
          have hu2 : u ≠ t₂ := (Finset.mem_erase.mp hu).1
          have hu1 : u ≠ t₁ := fun h => ht₁b (h ▸ (Finset.mem_erase.mp hu).2)
          exact congrFun hrest ⟨u, hu1, hu2⟩
        rw [h1, h2, herase] at hb_eq
        exact mul_right_cancel hb_eq
      -- Next show `x₁ t₁ = x₂ t₁` using `ha_eq`
      have ht₁_eq : x₁ t₁ = x₂ t₁ := by
        have h1 : prodSub x₁ a = x₁ t₁ * ∏ u ∈ a.1.erase t₁, x₁ u :=
          (Finset.mul_prod_erase a.1 x₁ ht₁a).symm
        have h2 : prodSub x₂ a = x₂ t₁ * ∏ u ∈ a.1.erase t₁, x₂ u :=
          (Finset.mul_prod_erase a.1 x₂ ht₁a).symm
        have herase : ∏ u ∈ a.1.erase t₁, x₁ u = ∏ u ∈ a.1.erase t₁, x₂ u := by
          refine Finset.prod_congr rfl fun u hu => ?_
          have hu1 : u ≠ t₁ := (Finset.mem_erase.mp hu).1
          by_cases hu2 : u = t₂
          · subst hu2; exact ht₂_eq
          · exact congrFun hrest ⟨u, hu1, hu2⟩
        rw [h1, h2, herase] at ha_eq
        exact mul_right_cancel ha_eq
      funext t
      by_cases h1 : t = t₁
      · subst h1; exact ht₁_eq
      · by_cases h2 : t = t₂
        · subst h2; exact ht₂_eq
        · exact congrFun hrest ⟨t, h1, h2⟩
    · rintro ⟨f, ⟨ha_val, hb_val⟩⟩ hmem
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter] at hmem
      let restB : H := ∏ u ∈ b.1.erase t₂,
        if hu : u ≠ t₁ ∧ u ≠ t₂ then f ⟨u, hu⟩ else 1
      let val2 : H := hb_val * restB⁻¹
      let x0 : Fin s → H := fun t =>
        if h2 : t = t₂ then val2
        else if h1 : t = t₁ then 1
        else f ⟨t, h1, h2⟩
      let restA : H := ∏ u ∈ a.1.erase t₁, x0 u
      let x : Fin s → H := fun t =>
        if h1 : t = t₁ then ha_val * restA⁻¹ else x0 t
      have hx_b : prodSub x b = hb_val := by
        rw [prodSub, ← Finset.mul_prod_erase b.1 x ht₂b]
        have hxt2 : x t₂ = val2 := by simp [x, x0, htne.symm]
        have her : ∏ u ∈ b.1.erase t₂, x u = restB := by
          refine Finset.prod_congr rfl fun u hu => ?_
          have hu2 : u ≠ t₂ := (Finset.mem_erase.mp hu).1
          have hu1 : u ≠ t₁ := fun h => ht₁b (h ▸ (Finset.mem_erase.mp hu).2)
          simp [x, x0, hu1, hu2]
        rw [hxt2, her]
        simp [val2]
      have hx_a : prodSub x a = ha_val := by
        rw [prodSub, ← Finset.mul_prod_erase a.1 x ht₁a]
        have hxt1 : x t₁ = ha_val * restA⁻¹ := by simp [x]
        have her : ∏ u ∈ a.1.erase t₁, x u = restA := by
          refine Finset.prod_congr rfl fun u hu => ?_
          have hu1 : u ≠ t₁ := (Finset.mem_erase.mp hu).1
          simp [x, hu1]
        rw [hxt1, her]
        simp
      refine ⟨x, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hx_a, hx_b]; exact hmem
      · refine Prod.ext (funext fun ⟨t, ht1, ht2⟩ => by simp [x, x0, ht1, ht2])
          (Prod.ext hx_a hx_b)
  rw [hbij, Finset.card_product, Finset.card_product, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fun, Fintype.card_fin]
  have hs2 : 2 ≤ s := by
    have hcard_pair : ({t₁, t₂} : Finset (Fin s)).card = 2 := Finset.card_pair htne
    have hle := Finset.card_le_univ ({t₁, t₂} : Finset (Fin s))
    rw [hcard_pair, Fintype.card_fin] at hle
    exact hle
  have hsub : Fintype.card {t : Fin s // t ≠ t₁ ∧ t ≠ t₂} = s - 2 := by
    have hEq : (Finset.univ.filter fun t : Fin s => t ≠ t₁ ∧ t ≠ t₂) =
        Finset.univ \ {t₁, t₂} := by
      ext t; simp
    rw [Fintype.card_subtype, hEq, Finset.card_sdiff, Finset.inter_univ,
        Finset.card_univ, Fintype.card_fin, Finset.card_pair htne]
  rw [hsub]
  have hpow : Fintype.card H ^ (s - 2) * Fintype.card H ^ 2 = Fintype.card H ^ s := by
    rw [← pow_add, Nat.sub_add_cancel hs2]
  calc Fintype.card H ^ (s - 2) * ((Finset.univ.filter A).card * (Finset.univ.filter A).card) *
          Fintype.card H ^ 2
      = (Fintype.card H ^ (s - 2) * Fintype.card H ^ 2) * (Finset.univ.filter A).card ^ 2 := by
        ring
    _ = Fintype.card H ^ s * (Finset.univ.filter A).card ^ 2 := by rw [hpow]

/-- Chebyshev inequality for pairwise-independent nonempty subset products in a finite commutative
group `H`. -/
lemma chebyshev_subset_products {H : Type*} [CommGroup H] [Fintype H]
    {s : ℕ} (hs : 1 ≤ s) (A : H → Prop) [DecidablePred A]
    {p₀ : ℝ} (hp₀ : 0 < p₀)
    (hprob : p₀ * (Fintype.card H : ℝ) ≤ ((Finset.univ.filter A).card : ℝ)) :
    ((Finset.univ.filter fun x : Fin s → H =>
      ((Finset.univ.filter fun I : NonemptySub s => A (prodSub x I)).card : ℝ) <
        (p₀ / 2) * ((2 ^ s - 1 : ℕ) : ℝ)).card : ℝ) ≤
      (4 / (p₀ * ((2 ^ s - 1 : ℕ) : ℝ))) * (Fintype.card (Fin s → H) : ℝ) := by
  classical
  have hH_pos : (0 : ℝ) < (Fintype.card H : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hHs_pos : (0 : ℝ) < (Fintype.card (Fin s → H) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let p : ℝ := ((Finset.univ.filter A).card : ℝ) / (Fintype.card H : ℝ)
  have hp_ge : p₀ ≤ p := (le_div_iff₀ hH_pos).mpr hprob
  have hp_pos : 0 < p := hp₀.trans_le hp_ge
  let M : ℕ := 2 ^ s - 1
  have hM_pos_nat : 0 < M := by
    have : 2 ≤ 2 ^ s := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
    omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos_nat
  have hcard_sub : Fintype.card (NonemptySub s) = M := card_nonemptySub s
  let W (x : Fin s → H) : ℝ :=
    ((Finset.univ.filter fun I : NonemptySub s => A (prodSub x I)).card : ℝ)
  let μ : ℝ := (M : ℝ) * p
  have hμ_pos : 0 < μ := mul_pos hM_pos hp_pos
  -- First moment: `∑_x W x = |H|^s * μ`
  have hE : ∑ x : Fin s → H, W x = (Fintype.card (Fin s → H) : ℝ) * μ := by
    have h1 : ∀ I : NonemptySub s,
        ((Finset.univ.filter fun x : Fin s → H => A (prodSub x I)).card : ℝ) =
          (Fintype.card (Fin s → H) : ℝ) * p := by
      intro I
      have hnat : ((Finset.univ.filter fun x : Fin s → H => A (prodSub x I)).card : ℝ) *
          (Fintype.card H : ℝ) =
          (Fintype.card (Fin s → H) : ℝ) * ((Finset.univ.filter A).card : ℝ) := by
        exact_mod_cast card_prodSub_mem A I
      dsimp [p]
      rw [← mul_div_assoc, eq_div_iff hH_pos.ne']
      exact hnat
    have hswap : ∑ x : Fin s → H, W x =
        ∑ I : NonemptySub s, ((Finset.univ.filter fun x : Fin s → H => A (prodSub x I)).card : ℝ) := by
      simp only [W, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [Finset.sum_comm]
    rw [hswap]
    simp_rw [h1]
    rw [Finset.sum_const, Finset.card_univ, hcard_sub, nsmul_eq_mul]
    dsimp [μ]; ring
  -- Second moment: `∑_x (W x)^2 ≤ |H|^s * (μ + μ^2)`
  have hE2 : ∑ x : Fin s → H, (W x) ^ 2 ≤ (Fintype.card (Fin s → H) : ℝ) * (μ + μ ^ 2) := by
    have hpair : ∀ I₁ I₂ : NonemptySub s,
        ((Finset.univ.filter fun x : Fin s → H => A (prodSub x I₁) ∧ A (prodSub x I₂)).card : ℝ) =
          if I₁ = I₂ then (Fintype.card (Fin s → H) : ℝ) * p
          else (Fintype.card (Fin s → H) : ℝ) * p ^ 2 := by
      intro I₁ I₂
      split_ifs with heq
      · subst heq
        have hnat : ((Finset.univ.filter fun x : Fin s → H => A (prodSub x I₁)).card : ℝ) *
            (Fintype.card H : ℝ) =
            (Fintype.card (Fin s → H) : ℝ) * ((Finset.univ.filter A).card : ℝ) := by
          exact_mod_cast card_prodSub_mem A I₁
        have hf : (Finset.univ.filter fun x : Fin s → H => A (prodSub x I₁) ∧ A (prodSub x I₁)) =
            (Finset.univ.filter fun x : Fin s → H => A (prodSub x I₁)) := by
          ext x; simp
        rw [hf]
        dsimp [p]; rw [← mul_div_assoc, eq_div_iff hH_pos.ne']; exact hnat
      · have hnat : ((Finset.univ.filter fun x : Fin s → H =>
              A (prodSub x I₁) ∧ A (prodSub x I₂)).card : ℝ) * (Fintype.card H : ℝ) ^ 2 =
            (Fintype.card (Fin s → H) : ℝ) * ((Finset.univ.filter A).card : ℝ) ^ 2 := by
          exact_mod_cast card_prodSub_pair A I₁ I₂ heq
        dsimp [p]; rw [div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero 2 hH_pos.ne')]; exact hnat
    have hexpand : ∑ x : Fin s → H, (W x) ^ 2 =
        ∑ I₁ : NonemptySub s, ∑ I₂ : NonemptySub s,
          ((Finset.univ.filter fun x : Fin s → H => A (prodSub x I₁) ∧ A (prodSub x I₂)).card : ℝ) := by
      have hterm : ∀ x : Fin s → H, (W x) ^ 2 =
          ∑ I₁ : NonemptySub s, ∑ I₂ : NonemptySub s,
            (if A (prodSub x I₁) ∧ A (prodSub x I₂) then (1 : ℝ) else 0) := by
        intro x
        rw [sq]
        simp only [W, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
          Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun I₁ _ => Finset.sum_congr rfl fun I₂ _ => ?_
        split_ifs <;> simp_all
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun I₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun I₂ _ => ?_
      simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [hexpand]
    simp_rw [hpair]
    have hle_term : ∀ I₁ I₂ : NonemptySub s,
        (if I₁ = I₂ then (Fintype.card (Fin s → H) : ℝ) * p
          else (Fintype.card (Fin s → H) : ℝ) * p ^ 2) ≤
        (if I₁ = I₂ then (Fintype.card (Fin s → H) : ℝ) * p else 0) +
          (Fintype.card (Fin s → H) : ℝ) * p ^ 2 := by
      intro I₁ I₂
      have hnn : 0 ≤ (Fintype.card (Fin s → H) : ℝ) * p ^ 2 := by positivity
      split_ifs <;> linarith
    calc ∑ I₁ : NonemptySub s, ∑ I₂ : NonemptySub s,
            (if I₁ = I₂ then (Fintype.card (Fin s → H) : ℝ) * p
              else (Fintype.card (Fin s → H) : ℝ) * p ^ 2)
        ≤ ∑ I₁ : NonemptySub s, ∑ I₂ : NonemptySub s,
            ((if I₁ = I₂ then (Fintype.card (Fin s → H) : ℝ) * p else 0) +
              (Fintype.card (Fin s → H) : ℝ) * p ^ 2) :=
          Finset.sum_le_sum fun I₁ _ => Finset.sum_le_sum fun I₂ _ => hle_term I₁ I₂
      _ = (Fintype.card (Fin s → H) : ℝ) * (μ + μ ^ 2) := by
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
            Finset.sum_const, Finset.card_univ, hcard_sub, nsmul_eq_mul]
          dsimp [μ]; ring
  -- Variance bound: `∑_x (W x - μ)^2 ≤ |H|^s * μ`
  have hVar : ∑ x : Fin s → H, (W x - μ) ^ 2 ≤ (Fintype.card (Fin s → H) : ℝ) * μ := by
    have hexp : ∑ x : Fin s → H, (W x - μ) ^ 2 =
        (∑ x : Fin s → H, (W x) ^ 2) - 2 * μ * (∑ x : Fin s → H, W x) +
        (Fintype.card (Fin s → H) : ℝ) * μ ^ 2 := by
      have h1 : ∀ x : Fin s → H, (W x - μ) ^ 2 = (W x) ^ 2 - 2 * μ * W x + μ ^ 2 := fun x => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hexp, hE]
    nlinarith
  -- Apply Markov on `Bad = {x | W x < (p₀ / 2) * M}`
  let Bad := Finset.univ.filter fun x : Fin s → H => W x < (p₀ / 2) * (M : ℝ)
  have hMarkov : (Bad.card : ℝ) * (μ / 2) ^ 2 ≤ ∑ x : Fin s → H, (W x - μ) ^ 2 := by
    calc (Bad.card : ℝ) * (μ / 2) ^ 2
        = ∑ _x ∈ Bad, (μ / 2) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ Bad, (W x - μ) ^ 2 := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hxlt : W x < (p₀ / 2) * (M : ℝ) := (Finset.mem_filter.mp hx).2
          have hle : W x < μ / 2 := by
            have : (p₀ / 2) * (M : ℝ) ≤ μ / 2 := by dsimp [μ]; nlinarith
            linarith
          nlinarith
      _ ≤ ∑ x : Fin s → H, (W x - μ) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have hbad_le : (Bad.card : ℝ) ≤ (4 / μ) * (Fintype.card (Fin s → H) : ℝ) := by
    have h1 : (Bad.card : ℝ) * (μ / 2) ^ 2 ≤ (Fintype.card (Fin s → H) : ℝ) * μ := hMarkov.trans hVar
    have h2 : (Bad.card : ℝ) * μ ≤ 4 * (Fintype.card (Fin s → H) : ℝ) := by nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hμ_pos]
    exact h2
  have hmon : 4 / μ ≤ 4 / (p₀ * (M : ℝ)) := by
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    dsimp [μ]; nlinarith
  exact hbad_le.trans (mul_le_mul_of_nonneg_right hmon hHs_pos.le)

/-! ## Section D: Realization, Rounding, Telescoping, and Residue Count -/

/-- Complex rounding error bound: `‖w / conj(w) - z^2‖ ≤ 2 ‖w - T z‖ / (T - ‖w - T z‖)`. -/
lemma norm_ratio_sub_sq_le {w z : ℂ} {T δ : ℝ}
    (hz : ‖z‖ = 1) (hδ_nn : 0 ≤ δ) (hδ_lt : δ < T) (hw : ‖w - (T : ℂ) * z‖ ≤ δ) :
    T - δ ≤ ‖w‖ ∧ ‖w‖ ≤ T + δ ∧
      ‖w / starRingEnd ℂ w - z ^ 2‖ ≤ 2 * δ / (T - δ) := by
  have hT_pos : 0 < T := by linarith
  have hTz : ‖(T : ℂ) * z‖ = T := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hT_pos.le, hz, mul_one]
  have hlow : T - δ ≤ ‖w‖ := by
    have h1 := norm_sub_norm_le ((T : ℂ) * z) w
    rw [norm_sub_rev ((T : ℂ) * z) w, hTz] at h1
    linarith
  have hhigh : ‖w‖ ≤ T + δ := by
    have h1 : w = (T : ℂ) * z + (w - (T : ℂ) * z) := by ring
    calc ‖w‖ ≤ ‖(T : ℂ) * z‖ + ‖w - (T : ℂ) * z‖ := by
          conv_lhs => rw [h1]
          exact norm_add_le _ _
      _ ≤ T + δ := by rw [hTz]; linarith
  have hw_pos : 0 < ‖w‖ := by linarith
  have hw_ne : w ≠ 0 := norm_pos_iff.mp hw_pos
  have hstarw_ne : starRingEnd ℂ w ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hw_ne
  have hz_ne : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; norm_num at hz
  have hstarz_ne : starRingEnd ℂ z ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hz_ne
  have hz_ratio : z / starRingEnd ℂ z = z ^ 2 := by
    rw [div_eq_iff hstarz_ne, sq, mul_assoc, Complex.mul_conj', hz]
    simp
  have hdiff : w / starRingEnd ℂ w - z ^ 2 =
      (w - (T : ℂ) * z) / starRingEnd ℂ w +
      z * (starRingEnd ℂ ((T : ℂ) * z - w)) / (starRingEnd ℂ z * starRingEnd ℂ w) := by
    rw [← hz_ratio]
    have hT_ne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT_pos.ne'
    have hconjT : starRingEnd ℂ ((T : ℂ) * z - w) = (T : ℂ) * starRingEnd ℂ z - starRingEnd ℂ w := by
      simp [map_sub, map_mul, Complex.conj_ofReal]
    rw [hconjT]
    field_simp [hstarw_ne, hstarz_ne]
    ring
  have hnorm_diff : ‖w / starRingEnd ℂ w - z ^ 2‖ ≤ 2 * δ / (T - δ) := by
    rw [hdiff]
    calc ‖(w - (T : ℂ) * z) / starRingEnd ℂ w +
            z * (starRingEnd ℂ ((T : ℂ) * z - w)) / (starRingEnd ℂ z * starRingEnd ℂ w)‖
        ≤ ‖(w - (T : ℂ) * z) / starRingEnd ℂ w‖ +
          ‖z * (starRingEnd ℂ ((T : ℂ) * z - w)) / (starRingEnd ℂ z * starRingEnd ℂ w)‖ :=
          norm_add_le _ _
      _ = ‖w - (T : ℂ) * z‖ / ‖w‖ + ‖w - (T : ℂ) * z‖ / ‖w‖ := by
          simp only [norm_div, norm_mul, RCLike.norm_conj, hz, one_mul, norm_sub_rev]
      _ = 2 * ‖w - (T : ℂ) * z‖ / ‖w‖ := by ring
      _ ≤ 2 * δ / (T - δ) := by
          have hnum : 2 * ‖w - (T : ℂ) * z‖ ≤ 2 * δ := by linarith
          calc 2 * ‖w - (T : ℂ) * z‖ / ‖w‖
              ≤ 2 * δ / ‖w‖ := div_le_div_of_nonneg_right hnum hw_pos.le
            _ ≤ 2 * δ / (T - δ) := div_le_div_of_nonneg_left (by positivity) (by linarith) hlow
  exact ⟨hlow, hhigh, hnorm_diff⟩

/-- Telescoping bound for products of unit complex numbers. -/
lemma norm_prod_sub_prod_le {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (u v : ι → ℂ) {η : ℝ} (_hη : 0 ≤ η)
    (hu : ∀ t ∈ I, ‖u t‖ = 1) (hv : ∀ t ∈ I, ‖v t‖ = 1)
    (hdiff : ∀ t ∈ I, ‖u t - v t‖ ≤ η) :
    ‖∏ t ∈ I, u t - ∏ t ∈ I, v t‖ ≤ (I.card : ℝ) * η := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add,
        Nat.cast_one]
    have hsplit : u a * ∏ t ∈ s, u t - v a * ∏ t ∈ s, v t =
        (u a - v a) * ∏ t ∈ s, u t + v a * (∏ t ∈ s, u t - ∏ t ∈ s, v t) := by ring
    rw [hsplit]
    have hpu : ‖∏ t ∈ s, u t‖ = 1 := by
      rw [norm_prod]
      exact Finset.prod_eq_one fun t ht => hu t (Finset.mem_insert_of_mem ht)
    have hva : ‖v a‖ = 1 := hv a (Finset.mem_insert_self a s)
    have hih := ih (fun t ht => hu t (Finset.mem_insert_of_mem ht))
      (fun t ht => hv t (Finset.mem_insert_of_mem ht))
      (fun t ht => hdiff t (Finset.mem_insert_of_mem ht))
    calc ‖(u a - v a) * ∏ t ∈ s, u t + v a * (∏ t ∈ s, u t - ∏ t ∈ s, v t)‖
        ≤ ‖(u a - v a) * ∏ t ∈ s, u t‖ + ‖v a * (∏ t ∈ s, u t - ∏ t ∈ s, v t)‖ :=
          norm_add_le _ _
      _ = ‖u a - v a‖ + ‖∏ t ∈ s, u t - ∏ t ∈ s, v t‖ := by
          rw [norm_mul, norm_mul, hpu, hva, mul_one, one_mul]
      _ ≤ η + (s.card : ℝ) * η := add_le_add (hdiff a (Finset.mem_insert_self a s)) hih
      _ = ((s.card : ℝ) + 1) * η := by ring

/-- Counting solutions in `Fin B` to `(x.val : ZMod m) = a`: at most `B / m + 1`. -/
lemma card_fin_zmod_eq_le (B m : ℕ) [NeZero m] (a : ZMod m) :
    (Finset.univ.filter fun x : Fin B => (x.val : ZMod m) = a).card ≤ B / m + 1 := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  let f : Fin B → Fin (B / m + 1) := fun x =>
    ⟨min (x.val / m) (B / m), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  have hinj : Set.InjOn f (Finset.univ.filter fun x : Fin B => (x.val : ZMod m) = a) := by
    intro x hx y hy hxy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_coe] at hx hy
    have hx_le : x.val / m ≤ B / m := Nat.div_le_div_right x.isLt.le
    have hy_le : y.val / m ≤ B / m := Nat.div_le_div_right y.isLt.le
    have hq : x.val / m = y.val / m := by
      have := congrArg Fin.val hxy
      simpa [f, min_eq_left hx_le, min_eq_left hy_le] using this
    have hr : x.val % m = y.val % m := by
      have hx' : (x.val : ZMod m).val = a.val := congrArg ZMod.val hx
      have hy' : (y.val : ZMod m).val = a.val := congrArg ZMod.val hy
      rw [ZMod.val_natCast] at hx' hy'
      exact hx'.trans hy'.symm
    exact Fin.ext (by
      rw [← Nat.div_add_mod x.val m, ← Nat.div_add_mod y.val m, hq, hr])
  calc (Finset.univ.filter fun x : Fin B => (x.val : ZMod m) = a).card
      = ((Finset.univ.filter fun x : Fin B => (x.val : ZMod m) = a).image f).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin (B / m + 1))).card :=
        Finset.card_le_card (Finset.subset_univ _)
    _ = B / m + 1 := by simp

/-- `(1 + m / B)^n ≤ 2` whenever `5 * n * m ≤ B` and `1 ≤ B`. -/
lemma one_add_div_pow_le_two {m B n : ℕ} (hB : 1 ≤ B) (h5 : 5 * n * m ≤ B) :
    (1 + (m : ℝ) / (B : ℝ)) ^ n ≤ 2 := by
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  have hstep : 1 + (m : ℝ) / (B : ℝ) ≤ Real.exp ((m : ℝ) / (B : ℝ)) := by
    linarith [Real.add_one_le_exp ((m : ℝ) / (B : ℝ))]
  have hexp : (1 + (m : ℝ) / (B : ℝ)) ^ n ≤ Real.exp ((n : ℝ) * ((m : ℝ) / (B : ℝ))) := by
    calc (1 + (m : ℝ) / (B : ℝ)) ^ n
        ≤ (Real.exp ((m : ℝ) / (B : ℝ))) ^ n :=
          pow_le_pow_left₀ (by positivity) hstep n
      _ = Real.exp ((n : ℝ) * ((m : ℝ) / (B : ℝ))) := (Real.exp_nat_mul _ n).symm
  have hle5 : (n : ℝ) * ((m : ℝ) / (B : ℝ)) ≤ 1 / 5 := by
    rw [← mul_div_assoc, div_le_div_iff₀ hBpos (by norm_num)]
    have h5R : (5 : ℝ) * (n : ℝ) * (m : ℝ) ≤ (B : ℝ) := by exact_mod_cast h5
    linarith
  have hexp5 : Real.exp (1 / 5 : ℝ) ≤ 2 := by
    have hpow5 : (Real.exp (1 / 5 : ℝ)) ^ 5 ≤ (2 : ℝ) ^ 5 := by
      rw [← Real.exp_nat_mul]
      have : ((5 : ℕ) : ℝ) * (1 / 5 : ℝ) = 1 := by norm_num
      rw [this]
      have hlt := Real.exp_one_lt_d9
      norm_num at hlt ⊢
      linarith
    by_contra hgt
    push Not at hgt
    have : (2 : ℝ) ^ 5 < (Real.exp (1 / 5 : ℝ)) ^ 5 :=
      pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
    linarith
  exact hexp.trans ((Real.exp_le_exp.mpr hle5).trans hexp5)

/-- Surjective group homomorphism preserves uniform counting up to exact factor `|U|/|G|`. -/
lemma card_preimage_monoidHom_fun {U G : Type*} [Group U] [Group G] [Fintype U] [Fintype G]
    (φ : U →* G) (hφ : Function.Surjective φ) {s : ℕ}
    (P : (Fin s → G) → Prop) [DecidablePred P] :
    (Finset.univ.filter fun u : Fin s → U => P (fun t => φ (u t))).card * (Fintype.card G) ^ s =
      (Fintype.card U) ^ s * (Finset.univ.filter P).card := by
  classical
  -- Every fiber `{u : U | φ u = g}` has cardinality `K = Fintype.card φ.ker`
  let K := Fintype.card φ.ker
  have hfiber : ∀ g : G, (Finset.univ.filter fun u : U => φ u = g).card = K := by
    intro g
    obtain ⟨u₀, hu₀⟩ := hφ g
    dsimp [K]
    rw [Fintype.card_subtype]
    refine Finset.card_bij (fun u _ => u₀⁻¹ * u) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, MonoidHom.mem_ker] at hu ⊢
      rw [map_mul, map_inv, hu₀, hu, inv_mul_cancel]
    · intro u₁ _ u₂ _ h
      exact mul_left_cancel h
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, MonoidHom.mem_ker] at hk
      refine ⟨u₀ * k, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [map_mul, hu₀, hk, mul_one]
  have hU_eq : Fintype.card U = Fintype.card G * K := by
    have hpart := Finset.card_eq_sum_card_fiberwise
      (f := φ) (s := (Finset.univ : Finset U)) (t := (Finset.univ : Finset G))
      (fun _ _ => Finset.mem_univ _)
    simp only [Finset.card_univ] at hpart
    rw [hpart]
    have h1 : ∀ g : G, (Finset.univ.filter fun u : U => φ u = g).card = K := hfiber
    simp_rw [h1, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  -- Each fiber of `u ↦ (fun t => φ (u t))` over `g : Fin s → G` has size `K^s`
  have hfiber_fun : ∀ g : Fin s → G,
      (Finset.univ.filter fun u : Fin s → U => (fun t => φ (u t)) = g).card = K ^ s := by
    intro g
    have hset : (Finset.univ.filter fun u : Fin s → U => (fun t => φ (u t)) = g) =
        Fintype.piFinset (fun t : Fin s => Finset.univ.filter fun u : U => φ u = g t) := by
      ext u
      simp [Fintype.mem_piFinset, funext_iff]
    rw [hset, Fintype.card_piFinset]
    simp_rw [hfiber, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpart_fun := Finset.card_eq_sum_card_fiberwise
    (f := fun u : Fin s → U => fun t => φ (u t))
    (s := Finset.univ.filter fun u : Fin s → U => P (fun t => φ (u t)))
    (t := Finset.univ.filter P)
    (fun u hu => by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact hu)
  have hcount :
      (Finset.univ.filter fun u : Fin s → U => P (fun t => φ (u t))).card =
      (Finset.univ.filter P).card * K ^ s := by
    rw [hpart_fun]
    have hterm : ∀ g ∈ Finset.univ.filter P,
        ((Finset.univ.filter fun u : Fin s → U => P (fun t => φ (u t))).filter
          (fun u => (fun t => φ (u t)) = g)).card = K ^ s := by
      intro g hg
      have hPg : P g := (Finset.mem_filter.mp hg).2
      have hEq : ((Finset.univ.filter fun u : Fin s → U => P (fun t => φ (u t))).filter
          (fun u => (fun t => φ (u t)) = g)) =
          (Finset.univ.filter fun u : Fin s → U => (fun t => φ (u t)) = g) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hPg, h⟩⟩
      rw [hEq, hfiber_fun g]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  rw [hcount, hU_eq, mul_pow]
  ring

/-! ## Section E: Finite Net of Complex Disks `‖a_j‖ ≤ U` -/

/-- Truncation towards zero: `truncZ x` satisfies `|truncZ x| ≤ |x|` and `|x - truncZ x| ≤ 1`. -/
def truncZ (x : ℝ) : ℤ :=
  if 0 ≤ x then Int.floor x else Int.ceil x

lemma truncZ_abs_le (x : ℝ) : |(truncZ x : ℝ)| ≤ |x| := by
  unfold truncZ
  split_ifs with hx
  · have h0 : (0 : ℝ) ≤ (Int.floor x : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr hx
    rw [abs_of_nonneg h0, abs_of_nonneg hx]
    exact Int.floor_le x
  · push Not at hx
    have h0 : (Int.ceil x : ℝ) ≤ 0 := by exact_mod_cast Int.ceil_le.mpr (by exact_mod_cast hx.le)
    rw [abs_of_nonpos h0, abs_of_neg hx]
    linarith [Int.le_ceil x]

lemma abs_sub_truncZ_le_one (x : ℝ) : |x - (truncZ x : ℝ)| ≤ 1 := by
  unfold truncZ
  split_ifs with hx
  · rw [abs_le]
    constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x]
  · rw [abs_le]
    constructor <;> linarith [Int.le_ceil x, Int.ceil_lt_add_one x]

/-- Given `z : ℂ` with `‖z‖ ≤ U` and `step > 0`, find grid coordinates `(p, q)` with
`|p|, |q| ≤ ⌈U / step⌉`, `‖gridPt‖ ≤ U`, and `‖z - gridPt‖ ≤ 2 * step`. -/
lemma exists_disk_net_pt {U step : ℝ} (_hU : 0 ≤ U) (hstep : 0 < step)
    (z : ℂ) (hz : ‖z‖ ≤ U) :
    let K : ℕ := Nat.ceil (U / step) + 1
    ∃ (p q : Finset.Icc (-(K : ℤ)) (K : ℤ)),
      let w : ℂ := ((p.1 : ℝ) * step : ℝ) + (((q.1 : ℝ) * step : ℝ) : ℂ) * Complex.I
      ‖w‖ ≤ U ∧ ‖z - w‖ ≤ 2 * step := by
  intro K
  let p0 : ℤ := truncZ (z.re / step)
  let q0 : ℤ := truncZ (z.im / step)
  have hre_le : |z.re| ≤ U := (Complex.abs_re_le_norm z).trans hz
  have him_le : |z.im| ≤ U := (Complex.abs_im_le_norm z).trans hz
  have hp_abs : |(p0 : ℝ)| ≤ U / step := by
    calc |(p0 : ℝ)| ≤ |z.re / step| := truncZ_abs_le _
      _ = |z.re| / step := by rw [abs_div, abs_of_pos hstep]
      _ ≤ U / step := div_le_div_of_nonneg_right hre_le hstep.le
  have hq_abs : |(q0 : ℝ)| ≤ U / step := by
    calc |(q0 : ℝ)| ≤ |z.im / step| := truncZ_abs_le _
      _ = |z.im| / step := by rw [abs_div, abs_of_pos hstep]
      _ ≤ U / step := div_le_div_of_nonneg_right him_le hstep.le
  have hUK : U / step ≤ (K : ℝ) := by
    dsimp [K]
    have := Nat.le_ceil (U / step)
    push_cast; linarith
  have hp_mem : p0 ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) := by
    rw [Finset.mem_Icc]
    have h1 : |(p0 : ℝ)| ≤ (K : ℝ) := hp_abs.trans hUK
    rw [abs_le] at h1
    exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
  have hq_mem : q0 ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) := by
    rw [Finset.mem_Icc]
    have h1 : |(q0 : ℝ)| ≤ (K : ℝ) := hq_abs.trans hUK
    rw [abs_le] at h1
    exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
  refine ⟨⟨p0, hp_mem⟩, ⟨q0, hq_mem⟩, ?_, ?_⟩
  · -- `‖w‖ ≤ ‖z‖ ≤ U` since `|w.re| ≤ |z.re|` and `|w.im| ≤ |z.im|`
    let w : ℂ := ((p0 : ℝ) * step : ℝ) + (((q0 : ℝ) * step : ℝ) : ℂ) * Complex.I
    have hw_re : |w.re| ≤ |z.re| := by
      have : w.re = (p0 : ℝ) * step := by simp [w]
      rw [this, abs_mul, abs_of_pos hstep]
      have h1 := truncZ_abs_le (z.re / step)
      rw [abs_div, abs_of_pos hstep] at h1
      rwa [le_div_iff₀ hstep] at h1
    have hw_im : |w.im| ≤ |z.im| := by
      have : w.im = (q0 : ℝ) * step := by simp [w]
      rw [this, abs_mul, abs_of_pos hstep]
      have h1 := truncZ_abs_le (z.im / step)
      rw [abs_div, abs_of_pos hstep] at h1
      rwa [le_div_iff₀ hstep] at h1
    have hnsq : ‖w‖ ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      have h1 : w.re ^ 2 ≤ z.re ^ 2 := by nlinarith [sq_abs w.re, sq_abs z.re, abs_nonneg w.re]
      have h2 : w.im ^ 2 ≤ z.im ^ 2 := by nlinarith [sq_abs w.im, sq_abs z.im, abs_nonneg w.im]
      nlinarith
    have hnw : ‖w‖ ≤ ‖z‖ := by nlinarith [norm_nonneg w, norm_nonneg z]
    exact hnw.trans hz
  · let w : ℂ := ((p0 : ℝ) * step : ℝ) + (((q0 : ℝ) * step : ℝ) : ℂ) * Complex.I
    have hre : |z.re - w.re| ≤ step := by
      have : w.re = (p0 : ℝ) * step := by simp [w]
      rw [this]
      have h1 := abs_sub_truncZ_le_one (z.re / step)
      have h2 : z.re - (p0 : ℝ) * step = (z.re / step - (p0 : ℝ)) * step := by
        field_simp [hstep.ne']
      rw [h2, abs_mul, abs_of_pos hstep]
      nlinarith
    have him : |z.im - w.im| ≤ step := by
      have : w.im = (q0 : ℝ) * step := by simp [w]
      rw [this]
      have h1 := abs_sub_truncZ_le_one (z.im / step)
      have h2 : z.im - (q0 : ℝ) * step = (z.im / step - (q0 : ℝ)) * step := by
        field_simp [hstep.ne']
      rw [h2, abs_mul, abs_of_pos hstep]
      nlinarith
    calc ‖z - w‖ ≤ |(z - w).re| + |(z - w).im| := Complex.norm_le_abs_re_add_abs_im (z - w)
      _ = |z.re - w.re| + |z.im - w.im| := by simp
      _ ≤ step + step := add_le_add hre him
      _ = 2 * step := by ring

/-! ## Section F: Elementary Polynomial-Absorption Helper -/

lemma exists_pow_ge_const_mul_pow (C : ℝ) (k : ℕ) :
    ∃ E : ℕ, ∀ x : ℝ, 2 ≤ x → C * x ^ k ≤ x ^ E := by
  let M := Nat.ceil (max C 1)
  refine ⟨k + M, fun x hx => ?_⟩
  have hx0 : 0 ≤ x := by linarith
  have hC_le : C ≤ (2 : ℝ) ^ M := by
    have h1 : C ≤ (M : ℝ) := (le_max_left C 1).trans (Nat.le_ceil _)
    have h2 : (M : ℝ) ≤ (2 : ℝ) ^ M := by
      exact_mod_cast (Nat.lt_two_pow_self (n := M)).le
    exact h1.trans h2
  have h2x : (2 : ℝ) ^ M ≤ x ^ M := pow_le_pow_left₀ (by norm_num) hx M
  rw [pow_add, mul_comm (x ^ k)]
  exact mul_le_mul_of_nonneg_right (hC_le.trans h2x) (pow_nonneg hx0 k)


end SamplingMod

end PyjamaUpper
