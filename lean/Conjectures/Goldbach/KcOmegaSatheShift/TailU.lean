import Mathlib
import Conjectures.Goldbach.KcOmegaMertensSmooth
import Conjectures.Goldbach.KcOmegaSatheShift.Spec
import Conjectures.Goldbach.KcOmegaSatheShift.Prop1110W
import Conjectures.Goldbach.KcOmegaSatheShift.TailSieve
import Conjectures.Goldbach.KcOmegaSatheShift.TailTyp

/-!
# Block U of Section 11.9 (`Blk1110U`) for shifted primes: Cases (2), (3), (4) and assembly
-/

namespace KcSatheShift

namespace Tail

noncomputable section

open Finset Filter
open scoped Classical

/-- Weight `w_b(flat, d)` matching `TailSieve.sieve_unif` and `KcOmegaMertensSmooth`. -/
def wb (flat : Bool) (b : ℤ) : ℕ → ℝ :=
  if flat = true then (fun d => (if Squarefree d then 1 else 0) *
    (if Nat.Coprime d (Int.natAbs b) ∧ Even (b * (d : ℤ)) then
      ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) else 0))
  else (fun d => if Nat.Coprime d (Int.natAbs b) ∧ Even (b * (d : ℤ)) then
      ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) else 0)

lemma wb_nonneg (flat : Bool) (b : ℤ) (d : ℕ) : 0 ≤ wb flat b d := by
  have hρ : 0 ≤ ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    apply Finset.prod_nonneg
    intro p hp
    have : (2 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2
    apply div_nonneg <;> linarith
  unfold wb
  cases flat <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> linarith [hρ]

lemma H_eq_sieve (b : ℤ) (x r' : ℕ) :
    ((2 * ∏' (p : ℕ), if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
      ∏ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
      (x : ℝ) / Real.log (x : ℝ) ^ 2 *
      ((Real.log (Real.log (x : ℝ)) -
        ∑ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), 1 / (p : ℝ)) ^ r' /
        (Nat.factorial r' : ℝ)) = Hstar b x r' := by
  rw [Hstar, Sb, mb, sb, C2]
  field_simp

lemma Sstar_sieve_nonneg (b : ℤ) :
    0 ≤ (2 * ∏' (p : ℕ), if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
      ∏ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
  have := Sb_nonneg b
  simpa only [Sb, C2] using this

/-! ## Case (4): `p < η x` (handled directly by `TailSieve.sieve_unif` with `X1 = 2 η x`) -/

lemma u4_arith {c NP SS x L MX TT K3 K4 H ε η OT : ℝ}
    (h1 : c ≤ NP + OT)
    (h2 : NP ≤ 20 * SS * (2 * η * x) / L ^ 2 * (2 ^ 2 * MX + K4 * 2 ^ 2 * Real.exp (-2) * TT) +
      OT)
    (h3 : MX ≤ K3 * TT) (h5 : SS * x / L ^ 2 * TT = H) (hOT : 2 * OT ≤ ε * H)
    (hSS : 0 ≤ SS) (hx : 0 ≤ x) (hTT : 0 ≤ TT) (hη : 0 ≤ η) (_hK3 : 0 ≤ K3) (hK4 : 0 ≤ K4) :
    c ≤ (160 * (K3 + K4) * η + ε) * H := by
  set A : ℝ := SS * x / L ^ 2 with hA
  have hA0 : 0 ≤ A := by positivity
  have he : Real.exp (-2) ≤ 1 := by
    have := Real.exp_le_exp.mpr (show (-2 : ℝ) ≤ 0 by norm_num); rwa [Real.exp_zero] at this
  have hin : 2 ^ 2 * MX + K4 * 2 ^ 2 * Real.exp (-2) * TT ≤ 4 * (K3 + K4) * TT := by
    have hK4e : K4 * Real.exp (-2) * TT ≤ K4 * TT := by
      have := mul_le_mul_of_nonneg_left he hK4; nlinarith
    nlinarith
  have hfac : 20 * SS * (2 * η * x) / L ^ 2 = 40 * η * A := by rw [hA]; ring
  rw [hfac] at h2
  have hmul : 40 * η * A * (2 ^ 2 * MX + K4 * 2 ^ 2 * Real.exp (-2) * TT) ≤
      160 * (K3 + K4) * η * H := by
    have := mul_le_mul_of_nonneg_left hin (show 0 ≤ 40 * η * A by positivity)
    have hrw : 40 * η * A * (4 * (K3 + K4) * TT) = 160 * (K3 + K4) * η * H := by
      rw [← h5, hA]; ring
    linarith
  have hgoal : (160 * (K3 + K4) * η + ε) * H = 160 * (K3 + K4) * η * H + ε * H := by ring
  rw [hgoal]
  linarith

set_option maxHeartbeats 1200000 in
theorem u4_proof : U4Stmt := by
  intro b hb flat R hR hRC k _
  set R' : ℝ := (R + (pR R : ℝ)) / 2 with hR'def
  have hRpR := lt_pR R
  have hRR' : R < R' := by rw [hR'def]; linarith
  have hR'0 : 0 < R' := by linarith
  obtain ⟨K4, hK4, x0_s, hsu⟩ := TailSieve.sieve_unif R' hR'0
  obtain ⟨K3, hK3, x0_m, hms⟩ := Conjectures.Goldbach.KcOmegaMertensSmooth R' hR'0
  refine ⟨1, one_pos, 160 * (K3 + K4), by linarith, ?_⟩
  intro η hη hη4 lam _ _ ε hε
  set κ : ℝ := R * Real.log (2 * R + 1) with hκ
  have hκ0 : 0 ≤ κ := mul_nonneg hR.le (Real.log_nonneg (by linarith))
  have hC := C2_pos
  obtain ⟨x1, hx1⟩ := Hstar_lower b R hR
  have hτ : 0 < 1 - R / R' := by rw [sub_pos, div_lt_one hR'0]; exact hRR'
  obtain ⟨x2, hx2⟩ := sb_small b (1 - R / R') hτ
  obtain ⟨x3, hx3⟩ := oterm R (κ + 2) (ε * C2 / 2) hR (by positivity) (by positivity)
  have hconst_lim : Tendsto (fun x : ℕ => (x : ℝ) * Real.log (x : ℝ) ^ (-(κ + 2))) atTop atTop := by
    have h1 := (isLittleO_log_rpow_rpow_atTop (κ + 2) (show (0 : ℝ) < 1 / 2 by norm_num)).bound one_pos
    have h2 := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    rw [Filter.tendsto_atTop]
    intro M
    have hev := ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually (h1.and (eventually_ge_atTop (3 : ℝ)))).and
      (h2.eventually (eventually_ge_atTop M))
    filter_upwards [hev] with x ⟨⟨ho, hx3r⟩, hxM⟩
    have hxpos : 0 < (x : ℝ) := by linarith
    have hLpos : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
    have hl0 : 0 ≤ Real.log (x : ℝ) := hLpos.le
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hl0 _),
      abs_of_nonneg (Real.rpow_nonneg hxpos.le _), one_mul] at ho
    have hsplit : (x : ℝ) = (x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hxpos]; norm_num
    have hpow_pos : 0 < Real.log (x : ℝ) ^ (κ + 2) := Real.rpow_pos_of_pos hLpos _
    rw [Real.rpow_neg hl0, ← div_eq_mul_inv, le_div_iff₀ hpow_pos]
    have hmul : M * Real.log (x : ℝ) ^ (κ + 2) ≤ (x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 2 : ℝ) := by
      by_cases hM0 : 0 ≤ M
      · exact mul_le_mul hxM ho hpow_pos.le (by positivity)
      · push Not at hM0
        have : M * Real.log (x : ℝ) ^ (κ + 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hM0.le hpow_pos.le
        have : 0 ≤ (x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 2 : ℝ) := by positivity
        linarith
    linarith
  obtain ⟨x4, hx4⟩ := eventually_atTop.mp (hconst_lim.eventually_ge_atTop
    (((Int.natAbs b : ℝ) + 1) / (ε * C2 / 2)))
  obtain ⟨x5, hx5⟩ := ev_log_ge 4
  set Xmin : ℝ := max (max x0_s x0_m) (max ((Int.natAbs b : ℝ) / η) (max (1 / (4 * η ^ 2)) (max (Int.natAbs b : ℝ) 4)))
  refine ⟨max (max (max x1 x2) (max x3 x4)) (max x5 (⌈Xmin⌉₊ + 1)), ?_⟩
  intro x hx j hj1 hjR
  have hx1' : x1 ≤ x := by omega
  have hx2' : x2 ≤ x := by omega
  have hx3' : x3 ≤ x := by omega
  have hx4' : x4 ≤ x := by omega
  have hx5' : x5 ≤ x := by omega
  have hxXmin : Xmin ≤ (x : ℝ) := by
    have : ⌈Xmin⌉₊ ≤ x := by omega
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast this)
  obtain ⟨hL2, hH⟩ := hx1 x hx1'
  obtain ⟨_, hsb⟩ := hx2 x hx2'
  have hL4 : 4 ≤ Real.log (x : ℝ) := hx5 x hx5'
  set L := Real.log (x : ℝ) with hLdef
  set L2 := Real.log L with hL2def
  have hx_s : x0_s ≤ (x : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hxXmin
  have hx_m : x0_m ≤ (x : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hxXmin
  have hx_bη : (Int.natAbs b : ℝ) / η ≤ (x : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxXmin
  have hx_η2 : 1 / (4 * η ^ 2) ≤ (x : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hxXmin
  have hbx : (Int.natAbs b : ℝ) ≤ (x : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans
      (le_max_right _ _) (le_max_right _ _)))) hxXmin
  have hx4r : (4 : ℝ) ≤ (x : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans
      (le_max_right _ _) (le_max_right _ _)))) hxXmin
  have hxpos : (0 : ℝ) < x := by linarith
  have hb_le_ηx : (Int.natAbs b : ℝ) ≤ η * (x : ℝ) := by
    have := (div_le_iff₀ hη).mp hx_bη; linarith
  set r' := j - 1 - varpi b with hr'def
  have hr'R : (r' : ℝ) ≤ R * L2 := by rw [hr'def, rp_cast j (varpi b) hj1]; exact hjR
  have hHlow := hH r' hj1 hr'R
  have hm : (R / R') * L2 ≤ mb b x := by
    rw [mb, ← hLdef, ← hL2def]
    have : (1 - R / R') * L2 = L2 - (R / R') * L2 := by ring
    linarith
  have hr'm : (r' : ℝ) ≤ R' * mb b x := by
    have e1 : R * L2 = R' * ((R / R') * L2) := by field_simp
    calc (r' : ℝ) ≤ R * L2 := hr'R
      _ = R' * ((R / R') * L2) := e1
      _ ≤ R' * mb b x := mul_le_mul_of_nonneg_left hm hR'0.le
  have hflat' : flat = true ∨ ∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ R' → (p : ℤ) ∣ b := by
    cases flat
    · exact Or.inr (RCond_dvd_mid hRC)
    · exact Or.inl rfl
  have hrj : (r' + if Even b then 0 else 1) + 1 = j := by
    have : (if Even b then 0 else 1) = varpi b := rfl
    omega
  have hrj' : (r' + if Even b then 0 else 1) = j - 1 := by omega
  -- Apply `sieve_unif` with `X1 = 2 η x`, `u0 = 2`, `σ = 1`
  set X1 : ℝ := 2 * η * (x : ℝ) with hX1def
  have hX1_lo : (x : ℝ) ^ (1 / 2 : ℝ) ≤ X1 := by
    rw [← Real.sqrt_eq_rpow]
    have hsq : (x : ℝ) ≤ (2 * η * (x : ℝ)) ^ 2 := by
      have h1 : 1 ≤ (4 * η ^ 2) * (x : ℝ) := by
        have := (div_le_iff₀ (show 0 < 4 * η ^ 2 by positivity)).mp hx_η2; linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hxpos.le
      nlinarith
    calc Real.sqrt (x : ℝ) ≤ Real.sqrt ((2 * η * (x : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = X1 := Real.sqrt_sq (by positivity)
  have hX1_hi : X1 ≤ 3 * (x : ℝ) := by rw [hX1def]; nlinarith
  have hu0_hi : (2 : ℝ) ≤ L ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    calc (2 : ℝ) = Real.sqrt 4 := by norm_num
      _ ≤ Real.sqrt L := Real.sqrt_le_sqrt hL4
  have hsu1 := (hsu (x : ℝ) hx_s b hb hbx 1 (Or.inl rfl) r' (by exact hr'm) X1 2 hX1_lo hX1_hi le_rfl
    hu0_hi flat hflat' (fun _ => True)).1
  rw [hrj] at hsu1
  -- Apply `KcOmegaMertensSmooth` (`D1`)
  have hD1 : (∑ d ∈ (Finset.range (Nat.floor ((3 * (x : ℝ)) ^ ((r' + if Even b then 0 else 1 : ℕ) : ℝ)) + 1)).filter
        (fun e : ℕ => ∀ p ∈ e.primeFactors, ((p : ℕ) : ℝ) ≤ (x : ℝ)),
      if 1 ≤ d ∧ ArithmeticFunction.cardFactors d = (r' + if Even b then 0 else 1)
      then wb flat b d / (d : ℝ) else 0) ≤ K3 * (mb b x ^ r' / (Nat.factorial r' : ℝ)) := by
    have h := hms (x : ℝ) hx_m b hb hbx r' (by exact hr'm)
    cases flat with
    | true => exact h.1
    | false =>
      have hdiv : ∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ R' → (p : ℤ) ∣ b := RCond_dvd_mid hRC
      exact (h.2.2.2 hdiv).1
  -- Split `S0` into `p ≤ |b|` and `|b| < p`
  set S0 := (Pset flat b j x).filter (fun p => bad4 flat η lam (lam0Of x) (BOf x) k b x j p) with hS0
  set S_sm := S0.filter (fun p => p ≤ Int.natAbs b) with hSsm
  set S_gt := S0.filter (fun p => Int.natAbs b < p) with hSgt
  have hcard_split : (S0.card : ℝ) ≤ (S_gt.card : ℝ) + ((Int.natAbs b : ℝ) + 1) := by
    have hcov : S0 ⊆ S_gt ∪ S_sm := by
      intro p hp
      by_cases h : Int.natAbs b < p
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, by omega⟩)
    have hsm_sub : S_sm ⊆ Finset.range (Int.natAbs b + 1) := by
      intro p hp
      exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hp).2; omega)
    have hsm_card : S_sm.card ≤ Int.natAbs b + 1 :=
      (Finset.card_le_card hsm_sub).trans (by simp)
    have h1 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    have h2 : S0.card ≤ S_gt.card + (Int.natAbs b + 1) := by omega
    exact_mod_cast h2
  have hj2 : 2 ≤ j := by omega
  have hSgt_le : (S_gt.card : ℝ) ≤ ((((Finset.range (Nat.floor X1 + 1)) ×ˢ
      (Finset.range (Nat.floor X1 + 1))).filter (fun dq : ℕ × ℕ =>
        1 ≤ dq.1 ∧ Nat.Prime dq.2 ∧ dq.1.primeFactors.sup id ≤ dq.2 ∧
        (dq.1 : ℝ) * (dq.2 : ℝ) ≤ X1 ∧
        ArithmeticFunction.cardFactors dq.1 = r' + (if Even b then 0 else 1) ∧
        True ∧ True ∧ (flat = true → Squarefree (dq.1 * dq.2)) ∧
        Nat.Prime (Int.toNat (b + 1 * (dq.1 : ℤ) * (dq.2 : ℤ))))).card : ℝ) := by
    apply Nat.cast_le.mpr
    refine Finset.card_le_card_of_injOn (fun p => (cofE b p, Pplus (shiftNat b p))) ?_ ?_
    · intro p hp
      have hp1 := Finset.mem_filter.mp hp
      have hp0 := Finset.mem_filter.mp hp1.1
      have hpgt : Int.natAbs b < p := hp1.2
      have hpη : (p : ℝ) < η * (x : ℝ) := hp0.2
      obtain ⟨_, hpp, he1, hqp, heq, hle, hΩe, hsq⟩ := pair_spec hp0.1 hj2
      obtain ⟨_, hsnZ, _, hsnle⟩ := shiftNat_eq_of_gt hpgt
      have hsnX1 : (shiftNat b p : ℝ) ≤ X1 := by
        have : (shiftNat b p : ℝ) ≤ (p : ℝ) + (Int.natAbs b : ℝ) := by exact_mod_cast hsnle
        rw [hX1def]; linarith
      have heqR : (cofE b p : ℝ) * (Pplus (shiftNat b p) : ℝ) ≤ X1 := by
        have : (cofE b p : ℝ) * (Pplus (shiftNat b p) : ℝ) = (shiftNat b p : ℝ) := by exact_mod_cast heq
        linarith
      have he_le : cofE b p ≤ Nat.floor X1 := Nat.le_floor (by
        have hq1 : (1 : ℝ) ≤ (Pplus (shiftNat b p) : ℝ) := by exact_mod_cast hqp.one_lt.le
        nlinarith)
      have hq_le : Pplus (shiftNat b p) ≤ Nat.floor X1 := Nat.le_floor (by
        have he1R : (1 : ℝ) ≤ (cofE b p : ℝ) := by exact_mod_cast he1
        nlinarith)
      have hz : b + 1 * (cofE b p : ℤ) * (Pplus (shiftNat b p) : ℤ) = (p : ℤ) := by
        have h3 : ((cofE b p * Pplus (shiftNat b p) : ℕ) : ℤ) = ((shiftNat b p : ℕ) : ℤ) := by
          exact_mod_cast heq
        push_cast at h3
        linarith [h3, hsnZ]
      simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq]
      refine ⟨⟨by omega, by omega⟩, he1, hqp, Finset.sup_le hle, heqR, by rw [hrj']; exact hΩe,
        trivial, trivial, fun hf => by rw [heq]; exact hsq hf, ?_⟩
      rw [hz, Int.toNat_natCast]; exact hpp
    · intro p hp q hq hpq
      have hp1 := Finset.mem_filter.mp hp
      have hq1 := Finset.mem_filter.mp hq
      obtain ⟨_, _, _, _, heqp, _, _, _⟩ := pair_spec (Finset.mem_filter.mp hp1.1).1 hj2
      obtain ⟨_, _, _, _, heqq, _, _, _⟩ := pair_spec (Finset.mem_filter.mp hq1.1).1 hj2
      simp only [Prod.mk.injEq] at hpq
      have hsn_eq : shiftNat b p = shiftNat b q := by
        rw [← heqp, ← heqq, hpq.1, hpq.2]
      exact shiftNat_injOn b hp1.2 hq1.2 hsn_eq
  -- Small terms: `(|b| + 1) + 2 j X1^(1 - 1/j) ≤ (ε / 2) H`
  have hjR2 : (j : ℝ) ≤ R * L2 + 2 := by
    have hjeq : (j : ℝ) = (r' : ℝ) + (varpi b : ℝ) + 1 := by
      have : j = r' + varpi b + 1 := by omega
      rw [this]; push_cast; ring
    have hvp : (varpi b : ℝ) ≤ 1 := by unfold varpi; split_ifs <;> norm_num
    rw [hjeq]; linarith
  have hO := hx3 x hx3' j (by omega) hjR2
  have hj1R : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
  have hexp0 : 0 ≤ 1 - 1 / (j : ℝ) := by rw [sub_nonneg, div_le_one (by linarith)]; exact hj1R
  have hX1_2x : X1 ≤ 2 * (x : ℝ) := by rw [hX1def]; nlinarith
  have hpow_le : X1 ^ (1 - 1 / (j : ℝ)) ≤ (2 * (x : ℝ)) ^ (1 - 1 / (j : ℝ)) :=
    Real.rpow_le_rpow (by positivity) hX1_2x hexp0
  have hκe : -(κ + 2) = -(R * Real.log (2 * R + 1)) - 2 := by rw [hκ]; ring
  have hO2 : 2 * (j : ℝ) * X1 ^ (1 - 1 / (j : ℝ)) ≤ (ε / 4) * Hstar b x r' := by
    calc 2 * (j : ℝ) * X1 ^ (1 - 1 / (j : ℝ))
        ≤ 2 * (j : ℝ) * (2 * (x : ℝ)) ^ (1 - 1 / (j : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ ≤ (ε * C2 / 2) * (x : ℝ) * Real.log (x : ℝ) ^ (-(κ + 2)) := hO
      _ = (ε / 4) * (2 * C2 * (x : ℝ) * Real.log (x : ℝ) ^ (-(R * Real.log (2 * R + 1)) - 2)) := by
          rw [hκe]; ring
      _ ≤ (ε / 4) * Hstar b x r' := mul_le_mul_of_nonneg_left hHlow (by positivity)
  have hconst_le : ((Int.natAbs b : ℝ) + 1) ≤ (ε / 4) * Hstar b x r' := by
    have h4 := hx4 x hx4'
    rw [div_le_iff₀ (by positivity)] at h4
    have hstep : (Int.natAbs b : ℝ) + 1 ≤
        (ε / 4) * (2 * C2 * (x : ℝ) * Real.log (x : ℝ) ^ (-(R * Real.log (2 * R + 1)) - 2)) := by
      rw [← hκe]; linarith
    exact le_trans hstep (mul_le_mul_of_nonneg_left hHlow (by positivity))
  have hMx : (∑ d ∈ Finset.range (Nat.floor ((x : ℝ) ^ ((r' + if Even b then 0 else 1 : ℕ) : ℝ)) + 1),
      if 1 ≤ d ∧ True ∧ ArithmeticFunction.cardFactors d = (r' + if Even b then 0 else 1) ∧
          (∀ p ∈ d.primeFactors, (p : ℝ) ≤ (x : ℝ))
      then wb flat b d / (d : ℝ) else 0) ≤ K3 * (mb b x ^ r' / (Nat.factorial r' : ℝ)) :=
    le_trans (Mx_le_D (x : ℝ) (by linarith) _ (wb flat b) (wb_nonneg flat b)) hD1
  have hm0 : 0 ≤ mb b x := le_trans (by positivity) hm
  have hTT0 : 0 ≤ (Real.log (Real.log (x : ℝ)) -
      ∑ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), 1 / (p : ℝ)) ^ r' /
        (Nat.factorial r' : ℝ) := by
    have : 0 ≤ Real.log (Real.log (x : ℝ)) -
        ∑ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), 1 / (p : ℝ) := by
      simpa only [mb, sb] using hm0
    exact div_nonneg (pow_nonneg this _) (by positivity)
  set OT : ℝ := max ((Int.natAbs b : ℝ) + 1) (2 * (j : ℝ) * X1 ^ (1 - 1 / (j : ℝ))) with hOTdef
  have hOT2 : 2 * OT ≤ ε * Hstar b x r' := by
    have : OT ≤ (ε / 4) * Hstar b x r' := max_le hconst_le hO2
    linarith
  have h1' : (S0.card : ℝ) ≤ (S_gt.card : ℝ) + OT := by
    have : ((Int.natAbs b : ℝ) + 1) ≤ OT := le_max_left _ _
    linarith
  have h2' : (S_gt.card : ℝ) ≤ 20 *
      ((2 * ∏' (p : ℕ), if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
        ∏ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
      (2 * η * (x : ℝ)) / Real.log (x : ℝ) ^ 2 *
      (2 ^ 2 * (∑ d ∈ Finset.range (Nat.floor ((x : ℝ) ^ ((r' + if Even b then 0 else 1 : ℕ) : ℝ)) + 1),
          if 1 ≤ d ∧ True ∧ ArithmeticFunction.cardFactors d = (r' + if Even b then 0 else 1) ∧
              (∀ p ∈ d.primeFactors, (p : ℝ) ≤ (x : ℝ))
          then wb flat b d / (d : ℝ) else 0) +
        K4 * 2 ^ 2 * Real.exp (-2) *
          ((Real.log (Real.log (x : ℝ)) -
            ∑ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), 1 / (p : ℝ)) ^ r' /
            (Nat.factorial r' : ℝ))) + OT := by
    have hOT_r : 2 * (j : ℝ) * X1 ^ (1 - 1 / (j : ℝ)) ≤ OT := le_max_right _ _
    dsimp only at hsu1
    have hwb_id : (if flat = true then fun d : ℕ => (if Squarefree d then (1 : ℝ) else 0) *
        (if d.Coprime (Int.natAbs b) ∧ Even (b * (d : ℤ)) then
          ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) else 0)
      else fun d : ℕ => if d.Coprime (Int.natAbs b) ∧ Even (b * (d : ℤ)) then
          ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) else 0) =
      wb flat b := rfl
    refine le_trans (le_trans hSgt_le (le_trans (le_of_eq ?_) hsu1)) ?_
    · congr 2; ext dq; simp only [Finset.mem_filter]
    · refine add_le_add (le_of_eq ?_) hOT_r
      rw [hX1def, hwb_id]
      congr 3
      apply Finset.sum_congr rfl
      intro d _
      split_ifs <;> rfl
  exact u4_arith h1' h2' (by simpa only [mb, sb] using hMx) (H_eq_sieve b x r') hOT2
    (Sstar_sieve_nonneg b) hxpos.le hTT0 hη.le (by linarith) (by linarith)

/-! ## Case (3): `p ≥ η x` and `P+(|p - b|) ≤ x ^ lam` -/

set_option maxHeartbeats 1200000 in
theorem u3_proof : U3Stmt := by
  intro b hb flat R hR hRC k _
  set R' : ℝ := (R + (pR R : ℝ)) / 2 with hR'def
  have hRpR := lt_pR R
  have hRR' : R < R' := by rw [hR'def]; linarith
  have hR'0 : 0 < R' := by linarith
  obtain ⟨K4, hK4, x0_s, hsu⟩ := TailSieve.sieve_unif R' hR'0
  refine ⟨1, one_pos, 5 * K4, by linarith, ?_⟩
  intro η hη hη4 lam hl0 hl1 ε hε
  set κ : ℝ := R * Real.log (2 * R + 1) with hκ
  have hκ0 : 0 ≤ κ := mul_nonneg hR.le (Real.log_nonneg (by linarith))
  have hC := C2_pos
  obtain ⟨x1, hx1⟩ := Hstar_lower b R hR
  have hτ : 0 < 1 - R / R' := by rw [sub_pos, div_lt_one hR'0]; exact hRR'
  obtain ⟨x2, hx2⟩ := sb_small b (1 - R / R') hτ
  obtain ⟨x3, hx3⟩ := oterm R (κ + 2) (ε * C2) hR (by positivity) (by positivity)
  have hpow_o := (isLittleO_log_rpow_rpow_atTop (κ + 2) hl0).bound
    (show (0 : ℝ) < ε * C2 / 2 by positivity)
  have htx : Tendsto (fun x : ℕ => (x : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨x4, hx4⟩ := eventually_atTop.mp (htx.eventually (hpow_o.and (eventually_ge_atTop (1 : ℝ))))
  obtain ⟨x5, hx5⟩ := ev_log_ge ((1 / (3 * lam)) ^ 2)
  set Xmin : ℝ := max x0_s (max (((Int.natAbs b : ℝ) + 2) / η) (max (Int.natAbs b : ℝ) 4))
  refine ⟨max (max (max x1 x2) (max x3 x4)) (max x5 (⌈Xmin⌉₊ + 1)), ?_⟩
  intro x hx j hj1 hjR
  have hx1' : x1 ≤ x := by omega
  have hx2' : x2 ≤ x := by omega
  have hx3' : x3 ≤ x := by omega
  have hx4' : x4 ≤ x := by omega
  have hx5' : x5 ≤ x := by omega
  have hxXmin : Xmin ≤ (x : ℝ) := by
    have : ⌈Xmin⌉₊ ≤ x := by omega
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast this)
  obtain ⟨hL2, hH⟩ := hx1 x hx1'
  obtain ⟨_, hsb⟩ := hx2 x hx2'
  have hLlam : (1 / (3 * lam)) ^ 2 ≤ Real.log (x : ℝ) := hx5 x hx5'
  set L := Real.log (x : ℝ) with hLdef
  set L2 := Real.log L with hL2def
  have hx_s : x0_s ≤ (x : ℝ) := le_trans (le_max_left _ _) hxXmin
  have hx_bη : ((Int.natAbs b : ℝ) + 2) / η ≤ (x : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxXmin
  have hbx : (Int.natAbs b : ℝ) ≤ (x : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hxXmin
  have hx4r : (4 : ℝ) ≤ (x : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hxXmin
  have hxpos : (0 : ℝ) < x := by linarith
  have hηx : (Int.natAbs b : ℝ) + 2 ≤ η * (x : ℝ) := by
    have := (div_le_iff₀ hη).mp hx_bη; linarith
  have hLpos : 0 < L := Real.log_pos (by linarith)
  set r' := j - 1 - varpi b with hr'def
  have hr'R : (r' : ℝ) ≤ R * L2 := by rw [hr'def, rp_cast j (varpi b) hj1]; exact hjR
  have hHlow := hH r' hj1 hr'R
  have hm : (R / R') * L2 ≤ mb b x := by
    rw [mb, ← hLdef, ← hL2def]
    have : (1 - R / R') * L2 = L2 - (R / R') * L2 := by ring
    linarith
  have hr'm : (r' : ℝ) ≤ R' * mb b x := by
    have e1 : R * L2 = R' * ((R / R') * L2) := by field_simp
    calc (r' : ℝ) ≤ R * L2 := hr'R
      _ = R' * ((R / R') * L2) := e1
      _ ≤ R' * mb b x := mul_le_mul_of_nonneg_left hm hR'0.le
  have hflat' : flat = true ∨ ∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ R' → (p : ℤ) ∣ b := by
    cases flat
    · exact Or.inr (RCond_dvd_mid hRC)
    · exact Or.inl rfl
  have hrj : (r' + if Even b then 0 else 1) + 1 = j := by
    have : (if Even b then 0 else 1) = varpi b := rfl
    omega
  have hrj' : (r' + if Even b then 0 else 1) = j - 1 := by omega
  set X1 : ℝ := 2 * (x : ℝ) with hX1def
  set u0 : ℝ := 1 / (3 * lam) with hu0def
  have hX1_lo : (x : ℝ) ^ (1 / 2 : ℝ) ≤ X1 := by
    have : (x : ℝ) ^ (1 / 2 : ℝ) ≤ (x : ℝ) := by
      calc (x : ℝ) ^ (1 / 2 : ℝ) ≤ (x : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = (x : ℝ) := Real.rpow_one _
    rw [hX1def]; linarith
  have hX1_hi : X1 ≤ 3 * (x : ℝ) := by rw [hX1def]; linarith
  have hu0_lo : 2 ≤ u0 := by rw [hu0def, le_div_iff₀ (by positivity)]; linarith
  have hu0_hi : u0 ≤ L ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    calc u0 = Real.sqrt (u0 ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt L := Real.sqrt_le_sqrt hLlam
  have hsu2 := (hsu (x : ℝ) hx_s b hb hbx 1 (Or.inl rfl) r' (by exact hr'm) X1 u0 hX1_lo hX1_hi
    hu0_lo hu0_hi flat hflat' (fun _ => True)).2
  rw [hrj] at hsu2
  -- Split `S0` by `shiftNat b p ≤ X1 ^ (1 - lam)` vs `> X1 ^ (1 - lam)`
  set S0 := (Pset flat b j x).filter (fun p => bad3 flat η lam (lam0Of x) (BOf x) k b x j p) with hS0
  set SA := S0.filter (fun p => (shiftNat b p : ℝ) ≤ X1 ^ (1 - lam)) with hSA
  set SB := S0.filter (fun p => X1 ^ (1 - lam) < (shiftNat b p : ℝ)) with hSB
  have hcard : (S0.card : ℝ) ≤ (SA.card : ℝ) + (SB.card : ℝ) := by
    have hcov : S0 ⊆ SA ∪ SB := by
      intro p hp
      by_cases h : (shiftNat b p : ℝ) ≤ X1 ^ (1 - lam)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, not_le.mp h⟩)
    have h1 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    exact_mod_cast h1
  have hS0_gt : ∀ p ∈ S0, Int.natAbs b < p := by
    intro p hp
    have h1 := (Finset.mem_filter.mp hp).2.1
    have : (Int.natAbs b : ℝ) < (p : ℝ) := by linarith
    exact_mod_cast this
  have hSA_card : (SA.card : ℝ) ≤ X1 ^ (1 - lam) := by
    have h1 : SA.card ≤ Nat.floor (X1 ^ (1 - lam)) := by
      have hcard' := Finset.card_le_card_of_injOn (s := SA)
        (t := Finset.Icc 1 (Nat.floor (X1 ^ (1 - lam)))) (shiftNat b) ?_ ?_
      · simpa using hcard'
      · intro p hp
        have hp' := Finset.mem_filter.mp hp
        have hsn1 := (shiftNat_eq_of_gt (hS0_gt p hp'.1)).2.2.1
        simp only [Finset.mem_coe, Finset.mem_Icc]
        exact ⟨hsn1, Nat.le_floor hp'.2⟩
      · intro p hp q hq hpq
        exact shiftNat_injOn b (hS0_gt p (Finset.mem_filter.mp hp).1)
          (hS0_gt q (Finset.mem_filter.mp hq).1) hpq
    exact le_trans (by exact_mod_cast h1) (Nat.floor_le (by positivity))
  have hj2 : 2 ≤ j := by omega
  have hSB_card : (SB.card : ℝ) ≤ 20 * K4 *
      ((2 * ∏' (p : ℕ), if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
        ∏ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
      X1 / L ^ 2 * u0 ^ 2 * Real.exp (-u0) *
      ((Real.log (Real.log (x : ℝ)) -
        ∑ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), 1 / (p : ℝ)) ^ r' /
        (Nat.factorial r' : ℝ)) + 2 * (j : ℝ) * X1 ^ (1 - 1 / (j : ℝ)) := by
    refine le_trans ?_ hsu2
    apply Nat.cast_le.mpr
    refine Finset.card_le_card_of_injOn (fun p => (cofE b p, Pplus (shiftNat b p))) ?_ ?_
    · intro p hp
      have hp1 := Finset.mem_filter.mp hp
      have hp0 := Finset.mem_filter.mp hp1.1
      have hpgt := hS0_gt p hp1.1
      have hqlam : (Pplus (shiftNat b p) : ℝ) ≤ (x : ℝ) ^ lam := hp0.2.2
      obtain ⟨hpx, hpp, he1, hqp, heq, hle, hΩe, hsq⟩ := pair_spec hp0.1 hj2
      obtain ⟨_, hsnZ, _, hsnle⟩ := shiftNat_eq_of_gt hpgt
      have hsnX1 : (shiftNat b p : ℝ) ≤ X1 := by
        have : (shiftNat b p : ℝ) ≤ (p : ℝ) + (Int.natAbs b : ℝ) := by exact_mod_cast hsnle
        have hpxR : (p : ℝ) ≤ (x : ℝ) := by exact_mod_cast hpx
        rw [hX1def]; linarith
      have heqR : (cofE b p : ℝ) * (Pplus (shiftNat b p) : ℝ) = (shiftNat b p : ℝ) := by
        exact_mod_cast heq
      have he_gt : X1 ^ (1 - 1 / u0) < (cofE b p : ℝ) := by
        have hqX1 : (Pplus (shiftNat b p) : ℝ) ≤ X1 ^ lam :=
          le_trans hqlam (Real.rpow_le_rpow hxpos.le (by rw [hX1def]; linarith) hl0.le)
        have hX1pos : 0 < X1 := by rw [hX1def]; positivity
        have hX1gt1 : 1 ≤ X1 := by rw [hX1def]; linarith
        have hu0eq : 1 - 1 / u0 = 1 - 3 * lam := by rw [hu0def]; field_simp
        have hprod : X1 ^ (1 - 3 * lam) * X1 ^ lam = X1 ^ (1 - 2 * lam) := by
          rw [← Real.rpow_add hX1pos]; congr 1; ring
        have hle_exp : X1 ^ (1 - 2 * lam) ≤ X1 ^ (1 - lam) :=
          Real.rpow_le_rpow_of_exponent_le hX1gt1 (by linarith)
        have hmul1 : X1 ^ (1 - 1 / u0) * (Pplus (shiftNat b p) : ℝ) ≤ X1 ^ (1 - lam) := by
          rw [hu0eq]
          calc X1 ^ (1 - 3 * lam) * (Pplus (shiftNat b p) : ℝ)
              ≤ X1 ^ (1 - 3 * lam) * X1 ^ lam :=
                mul_le_mul_of_nonneg_left hqX1 (Real.rpow_nonneg hX1pos.le _)
            _ = X1 ^ (1 - 2 * lam) := hprod
            _ ≤ X1 ^ (1 - lam) := hle_exp
        have hqpos : (0 : ℝ) < (Pplus (shiftNat b p) : ℝ) := by exact_mod_cast hqp.pos
        have : X1 ^ (1 - 1 / u0) * (Pplus (shiftNat b p) : ℝ) <
            (cofE b p : ℝ) * (Pplus (shiftNat b p) : ℝ) := by linarith [hp1.2]
        exact lt_of_mul_lt_mul_right this hqpos.le
      have he_le : cofE b p ≤ Nat.floor X1 := Nat.le_floor (by
        have hq1 : (1 : ℝ) ≤ (Pplus (shiftNat b p) : ℝ) := by exact_mod_cast hqp.one_lt.le
        nlinarith)
      have hq_le : Pplus (shiftNat b p) ≤ Nat.floor X1 := Nat.le_floor (by
        have he1R : (1 : ℝ) ≤ (cofE b p : ℝ) := by exact_mod_cast he1
        nlinarith)
      have hz : b + 1 * (cofE b p : ℤ) * (Pplus (shiftNat b p) : ℤ) = (p : ℤ) := by
        have h3 : ((cofE b p * Pplus (shiftNat b p) : ℕ) : ℤ) = ((shiftNat b p : ℕ) : ℤ) := by
          exact_mod_cast heq
        push_cast at h3
        linarith [h3, hsnZ]
      simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq]
      refine ⟨⟨by omega, by omega⟩, he1, hqp, Finset.sup_le hle, by linarith, by rw [hrj']; exact hΩe,
        trivial, he_gt, fun hf => by rw [heq]; exact hsq hf, ?_⟩
      rw [hz, Int.toNat_natCast]; exact hpp
    · intro p hp q hq hpq
      have hp1 := Finset.mem_filter.mp hp
      have hq1 := Finset.mem_filter.mp hq
      obtain ⟨_, _, _, _, heqp, _, _, _⟩ := pair_spec (Finset.mem_filter.mp hp1.1).1 hj2
      obtain ⟨_, _, _, _, heqq, _, _, _⟩ := pair_spec (Finset.mem_filter.mp hq1.1).1 hj2
      simp only [Prod.mk.injEq] at hpq
      exact shiftNat_injOn b (hS0_gt p hp1.1) (hS0_gt q hq1.1) (by rw [← heqp, ← heqq, hpq.1, hpq.2])
  -- Bound main term and small error terms
  have hmain_eq : 20 * K4 *
      ((2 * ∏' (p : ℕ), if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
        ∏ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
      X1 / L ^ 2 * u0 ^ 2 * Real.exp (-u0) *
      ((Real.log (Real.log (x : ℝ)) -
        ∑ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), 1 / (p : ℝ)) ^ r' /
        (Nat.factorial r' : ℝ)) =
      (40 / 9) * K4 * lam⁻¹ ^ 2 * Real.exp (-1 / (3 * lam)) * Hstar b x r' := by
    have hH := H_eq_sieve b x r'
    have hu : u0 ^ 2 = lam⁻¹ ^ 2 / 9 := by rw [hu0def]; field_simp; ring
    have he : Real.exp (-u0) = Real.exp (-1 / (3 * lam)) := by rw [hu0def, neg_div]
    rw [← hH, hX1def, hu, he, ← hLdef]
    ring
  have hH0 : 0 ≤ Hstar b x r' := le_trans (by positivity) hHlow
  have hmain_le : (40 / 9) * K4 * lam⁻¹ ^ 2 * Real.exp (-1 / (3 * lam)) * Hstar b x r' ≤
      5 * K4 * lam⁻¹ ^ 2 * Real.exp (-1 / (3 * lam)) * Hstar b x r' := by
    have : 0 ≤ K4 * lam⁻¹ ^ 2 * Real.exp (-1 / (3 * lam)) * Hstar b x r' := by positivity
    linarith
  have hκe : -(κ + 2) = -(R * Real.log (2 * R + 1)) - 2 := by rw [hκ]; ring
  have hSA_err : X1 ^ (1 - lam) ≤ (ε / 2) * Hstar b x r' := by
    obtain ⟨ho, _⟩ := hx4 x hx4'
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hLpos.le _),
      abs_of_nonneg (Real.rpow_nonneg hxpos.le _)] at ho
    have hX1pow : X1 ^ (1 - lam) ≤ 2 * (x : ℝ) * ((x : ℝ) ^ lam)⁻¹ := by
      rw [hX1def, Real.mul_rpow (by norm_num) hxpos.le, Real.rpow_sub hxpos, Real.rpow_one,
        div_eq_mul_inv]
      have h2le : (2 : ℝ) ^ (1 - lam) ≤ 2 := by
        calc (2 : ℝ) ^ (1 - lam) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 2 := Real.rpow_one 2
      have h1 := mul_le_mul_of_nonneg_right h2le (by positivity : 0 ≤ (x : ℝ) * ((x : ℝ) ^ lam)⁻¹)
      linarith
    have hLinv : ((x : ℝ) ^ lam)⁻¹ ≤ (ε * C2 / 2) * L ^ (-(κ + 2)) := by
      rw [Real.rpow_neg hLpos.le, ← div_eq_mul_inv, inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hxpos _)]
      have hLpow_pos : 0 < L ^ (κ + 2) := Real.rpow_pos_of_pos hLpos _
      rw [div_mul_eq_mul_div, one_le_div hLpow_pos]
      linarith
    calc X1 ^ (1 - lam) ≤ 2 * (x : ℝ) * ((x : ℝ) ^ lam)⁻¹ := hX1pow
      _ ≤ 2 * (x : ℝ) * ((ε * C2 / 2) * L ^ (-(κ + 2))) :=
          mul_le_mul_of_nonneg_left hLinv (by positivity)
      _ = (ε / 2) * (2 * C2 * (x : ℝ) * L ^ (-(R * Real.log (2 * R + 1)) - 2)) := by
          rw [hκe]; ring
      _ ≤ (ε / 2) * Hstar b x r' := mul_le_mul_of_nonneg_left hHlow (by positivity)
  have hjR2 : (j : ℝ) ≤ R * L2 + 2 := by
    have hjeq : (j : ℝ) = (r' : ℝ) + (varpi b : ℝ) + 1 := by
      have : j = r' + varpi b + 1 := by omega
      rw [this]; push_cast; ring
    have hvp : (varpi b : ℝ) ≤ 1 := by unfold varpi; split_ifs <;> norm_num
    rw [hjeq]; linarith
  have hO := hx3 x hx3' j (by omega) hjR2
  have hO2 : 2 * (j : ℝ) * X1 ^ (1 - 1 / (j : ℝ)) ≤ (ε / 2) * Hstar b x r' := by
    rw [hX1def]
    calc 2 * (j : ℝ) * (2 * (x : ℝ)) ^ (1 - 1 / (j : ℝ))
        ≤ (ε * C2) * (x : ℝ) * Real.log (x : ℝ) ^ (-(κ + 2)) := hO
      _ = (ε / 2) * (2 * C2 * (x : ℝ) * Real.log (x : ℝ) ^ (-(R * Real.log (2 * R + 1)) - 2)) := by
          rw [hκe]; ring
      _ ≤ (ε / 2) * Hstar b x r' := mul_le_mul_of_nonneg_left hHlow (by positivity)
  rw [hmain_eq] at hSB_card
  have hgoal : (5 * K4 * lam⁻¹ ^ 2 * Real.exp (-1 / (3 * lam)) + ε) * Hstar b x r' =
      5 * K4 * lam⁻¹ ^ 2 * Real.exp (-1 / (3 * lam)) * Hstar b x r' + ε * Hstar b x r' := by ring
  rw [hgoal]
  linarith

/-! ## Case (2): `p ≥ η x` and `¬ GoodU` -/

lemma u2_arith {c NP SS x L u0 MX K3 K4 TT γ r' H OT : ℝ}
    (h1 : c ≤ NP)
    (h2 : NP ≤ 20 * SS * (2 * x) / L ^ 2 * (u0 ^ 2 * MX + K4 * u0 ^ 2 * Real.exp (-u0) * TT) + OT)
    (h3 : MX ≤ K3 * Real.exp (-γ * r') * TT)
    (h5 : SS * x / L ^ 2 * TT = H)
    (hu0 : u0 = 2 + γ * r' / 2)
    (hγr : 0 ≤ γ * r') (hSS : 0 ≤ SS) (hx : 0 ≤ x) (hTT : 0 ≤ TT) (hK3 : 0 ≤ K3) (hK4 : 0 ≤ K4) :
    c ≤ 2880 * (K3 + K4) * Real.exp (-γ * r' / 3) * H + OT := by
  have hpe := poly_exp (γ * r') hγr
  have hexp1 : Real.exp (-γ * r') ≤ Real.exp (-(γ * r' / 2)) := Real.exp_le_exp.mpr (by linarith)
  have hexp2 : Real.exp (-u0) ≤ Real.exp (-(γ * r' / 2)) := Real.exp_le_exp.mpr (by linarith)
  have hu0_pe : u0 ^ 2 * Real.exp (-(γ * r' / 2)) ≤ 72 * Real.exp (-γ * r' / 3) := by
    rw [hu0, show -γ * r' / 3 = -(γ * r' / 3) by ring]; exact hpe
  have hK34 : u0 ^ 2 * (K3 * Real.exp (-γ * r')) + K4 * u0 ^ 2 * Real.exp (-u0) ≤
      72 * (K3 + K4) * Real.exp (-γ * r' / 3) := by
    have h1' := mul_le_mul_of_nonneg_left hexp1 (show 0 ≤ K3 * u0 ^ 2 by positivity)
    have h2' := mul_le_mul_of_nonneg_left hexp2 (show 0 ≤ K4 * u0 ^ 2 by positivity)
    have h3' := mul_le_mul_of_nonneg_left hu0_pe (by linarith : 0 ≤ K3 + K4)
    nlinarith
  have hinner : u0 ^ 2 * MX + K4 * u0 ^ 2 * Real.exp (-u0) * TT ≤
      72 * (K3 + K4) * Real.exp (-γ * r' / 3) * TT := by
    have h1' := mul_le_mul_of_nonneg_left h3 (sq_nonneg u0)
    have h2' := mul_le_mul_of_nonneg_right hK34 hTT
    nlinarith
  set AA : ℝ := SS * x / L ^ 2 with hAA
  have hAA0 : 0 ≤ AA := by positivity
  have hfac : 20 * SS * (2 * x) / L ^ 2 = 40 * AA := by rw [hAA]; ring
  have hstep := mul_le_mul_of_nonneg_left hinner (show 0 ≤ 40 * AA by positivity)
  have hrew : 40 * AA * (72 * (K3 + K4) * Real.exp (-γ * r' / 3) * TT) =
      2880 * (K3 + K4) * Real.exp (-γ * r' / 3) * H := by rw [← h5, hAA]; ring
  rw [hfac] at h2
  linarith

set_option maxHeartbeats 1500000 in
theorem u2_proof : U2Stmt := by
  intro b hb flat R hR hRC k hk
  set R' : ℝ := (R + (pR R : ℝ)) / 2 with hR'def
  have hRpR := lt_pR R
  have hRR' : R < R' := by rw [hR'def]; linarith
  have hR'0 : 0 < R' := by linarith
  obtain ⟨K4, hK4, x0_s, hsu⟩ := TailSieve.sieve_unif R' hR'0
  obtain ⟨K3, hK3, x0_m, hms⟩ := Conjectures.Goldbach.KcOmegaMertensSmooth R' hR'0
  set Rp' : ℝ := (R' + (pR R' : ℝ)) / 2 with hRp'def
  have hR'p : R' < Rp' := by have := lt_pR R'; rw [hRp'def]; linarith
  have h1m : 0 < 1 - R' / Rp' := by rw [sub_pos, div_lt_one (by linarith)]; exact hR'p
  set γ : ℝ := min (1 / (40 * (k : ℝ))) (min (1 / 2) (1 - R' / Rp')) with hγdef
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hγ0 : 0 < γ := lt_min (by positivity) (lt_min (by norm_num) h1m)
  have hγ1 : γ ≤ 1 / (40 * (k : ℝ)) := min_le_left _ _
  have hγh : γ ≤ 1 / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hγ2 : γ ≤ 1 - R' / Rp' := le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨γ, hγ0, 2880 * (k : ℝ) * (K3 + K4) + 1, by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith, ?_⟩
  intro η hη hη4 lam hl0 hl1 ε hε
  set κ : ℝ := R * Real.log (2 * R + 1) with hκ
  have hκ0 : 0 ≤ κ := mul_nonneg hR.le (Real.log_nonneg (by linarith))
  have hC := C2_pos
  obtain ⟨x1, hx1⟩ := Hstar_lower b R hR
  have hτ : 0 < 1 - R / R' := by rw [sub_pos, div_lt_one hR'0]; exact hRR'
  obtain ⟨x2, hx2⟩ := sb_small b (1 - R / R') hτ
  obtain ⟨x3, hx3⟩ := Vblk_tp_lower b hb k hk
  obtain ⟨x4, hx4⟩ := oterm R (κ + 2) (ε * C2 / (2 * (k : ℝ))) hR (by positivity) (by positivity)
  obtain ⟨x5, hx5⟩ := ev_exp_lam0_ge (κ + 2) (8 / (ε * C2)) (by positivity) (by positivity)
  obtain ⟨x6, hx6⟩ := ev_log_ge ((1 / lam + 1) ^ 2)
  -- Eventual bound `2 + γ * R * L2 / 2 ≤ L^(1/2)` and `1 ≤ (ε/4) * (2 * C2 * x * L^(-κ-2))`
  have hu0_ev : ∀ᶠ L : ℝ in atTop, 2 + R * Real.log L ≤ L ^ (1 / 2 : ℝ) := by
    have ho := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).bound
      (show (0 : ℝ) < 1 / (2 * (R + 1)) by positivity)
    have hgt := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).eventually
      (eventually_ge_atTop (4 : ℝ))
    filter_upwards [ho, hgt, eventually_ge_atTop (1 : ℝ)] with L hLo hLg hL1
    have hlog0 : 0 ≤ Real.log L := Real.log_nonneg hL1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog0,
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hLo
    have h1 : R * Real.log L ≤ (R + 1) * Real.log L := mul_le_mul_of_nonneg_right (by linarith) hlog0
    have h2 : (R + 1) * Real.log L ≤ (R + 1) * (1 / (2 * (R + 1)) * L ^ (1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left hLo (by positivity)
    have h3 : (R + 1) * (1 / (2 * (R + 1)) * L ^ (1 / 2 : ℝ)) = L ^ (1 / 2 : ℝ) / 2 := by field_simp
    linarith
  have hL_tend := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨x7, hx7⟩ := eventually_atTop.mp (hL_tend.eventually hu0_ev)
  have h1_ev : ∀ᶠ x : ℕ in atTop, 1 ≤ (ε / 4) * (2 * C2 * (x : ℝ) * Real.log (x : ℝ) ^ (-(κ + 2))) := by
    have ho := (isLittleO_log_rpow_rpow_atTop (κ + 2) (show (0 : ℝ) < 1 / 2 by norm_num)).bound one_pos
    have hgt := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).eventually
      (eventually_ge_atTop (2 / (ε * C2)))
    have htx : Tendsto (fun x : ℕ => (x : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [htx.eventually (ho.and (hgt.and (eventually_ge_atTop (3 : ℝ))))] with x ⟨hLo, hLg, hx3r⟩
    have hxpos : 0 < (x : ℝ) := by linarith
    have hLpos : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hLpos.le _),
      abs_of_nonneg (Real.rpow_nonneg hxpos.le _), one_mul] at hLo
    have hpow_pos : 0 < Real.log (x : ℝ) ^ (κ + 2) := Real.rpow_pos_of_pos hLpos _
    have hdiv : ε / 4 * (2 * C2 * (x : ℝ) * Real.log (x : ℝ) ^ (-(κ + 2))) =
        (ε / 4 * (2 * C2 * (x : ℝ))) / Real.log (x : ℝ) ^ (κ + 2) := by
      rw [Real.rpow_neg hLpos.le, ← div_eq_mul_inv]; ring
    rw [hdiv, le_div_iff₀ hpow_pos, one_mul]
    have hsplit : (x : ℝ) = (x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hxpos]; norm_num
    have h1 : 1 ≤ (ε / 4) * (2 * C2) * (x : ℝ) ^ (1 / 2 : ℝ) := by
      rw [div_le_iff₀ (by positivity)] at hLg; linarith
    have h2 := mul_le_mul h1 hLo hpow_pos.le (by positivity)
    calc Real.log (x : ℝ) ^ (κ + 2) = 1 * Real.log (x : ℝ) ^ (κ + 2) := (one_mul _).symm
      _ ≤ ((ε / 4) * (2 * C2) * (x : ℝ) ^ (1 / 2 : ℝ)) * (x : ℝ) ^ (1 / 2 : ℝ) := h2
      _ = (ε / 4) * (2 * C2 * ((x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 2 : ℝ))) := by ring
      _ = (ε / 4) * (2 * C2 * (x : ℝ)) := by rw [← hsplit]
  obtain ⟨x8, hx8⟩ := eventually_atTop.mp h1_ev
  set Xmin : ℝ := max (max x0_s x0_m) (max (((Int.natAbs b : ℝ) + 2) / η) (max (Int.natAbs b : ℝ) 4))
  refine ⟨max (max (max x1 x2) (max x3 x4)) (max (max x5 x6) (max (max x7 x8) (⌈Xmin⌉₊ + 1))), ?_⟩
  intro x hx j hj1 hjR
  have hx1' : x1 ≤ x := by omega
  have hx2' : x2 ≤ x := by omega
  have hx3' : x3 ≤ x := by omega
  have hx4' : x4 ≤ x := by omega
  have hx5' : x5 ≤ x := by omega
  have hx6' : x6 ≤ x := by omega
  have hx7' : x7 ≤ x := by omega
  have hx8' : x8 ≤ x := by omega
  have hxXmin : Xmin ≤ (x : ℝ) := by
    have : ⌈Xmin⌉₊ ≤ x := by omega
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast this)
  obtain ⟨hL2, hH⟩ := hx1 x hx1'
  obtain ⟨_, hsb⟩ := hx2 x hx2'
  obtain ⟨hlam4, h4kB, hVtp⟩ := hx3 x hx3'
  obtain ⟨hL1, _, hexp_ge⟩ := hx5 x hx5'
  have hLlam : (1 / lam + 1) ^ 2 ≤ Real.log (x : ℝ) := hx6 x hx6'
  have hu0_bnd : 2 + R * Real.log (Real.log (x : ℝ)) ≤ Real.log (x : ℝ) ^ (1 / 2 : ℝ) := hx7 x hx7'
  have h1_bnd : 1 ≤ (ε / 4) * (2 * C2 * (x : ℝ) * Real.log (x : ℝ) ^ (-(κ + 2))) := hx8 x hx8'
  set L := Real.log (x : ℝ) with hLdef
  set L2 := Real.log L with hL2def
  have hLpos : 0 < L := by linarith
  have hx_s : x0_s ≤ (x : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hxXmin
  have hx_m : x0_m ≤ (x : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hxXmin
  have hx_bη : ((Int.natAbs b : ℝ) + 2) / η ≤ (x : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxXmin
  have hbx : (Int.natAbs b : ℝ) ≤ (x : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hxXmin
  have hx4r : (4 : ℝ) ≤ (x : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hxXmin
  have hxpos : (0 : ℝ) < x := by linarith
  have hηx : (Int.natAbs b : ℝ) + 2 ≤ η * (x : ℝ) := by
    have := (div_le_iff₀ hη).mp hx_bη; linarith
  set r' := j - 1 - varpi b with hr'def
  have hr'R : (r' : ℝ) ≤ R * L2 := by rw [hr'def, rp_cast j (varpi b) hj1]; exact hjR
  have hHlow := hH r' hj1 hr'R
  have hm : (R / R') * L2 ≤ mb b x := by
    rw [mb, ← hLdef, ← hL2def]
    have : (1 - R / R') * L2 = L2 - (R / R') * L2 := by ring
    linarith
  have hr'm : (r' : ℝ) ≤ R' * mb b x := by
    have e1 : R * L2 = R' * ((R / R') * L2) := by field_simp
    calc (r' : ℝ) ≤ R * L2 := hr'R
      _ = R' * ((R / R') * L2) := e1
      _ ≤ R' * mb b x := mul_le_mul_of_nonneg_left hm hR'0.le
  set lam0 := lam0Of x with hlam0def
  set B := BOf x with hBdef
  have hM : MarksBelow lam lam0 x B := marks_below lam x hL1 hxpos (small_pow5 lam L hl0 hL1 hLlam)
  have hxlam : (x : ℝ) ^ lam ≤ (x : ℝ) := by
    calc (x : ℝ) ^ lam ≤ (x : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = (x : ℝ) := Real.rpow_one _
  set u0 : ℝ := 2 + γ * (r' : ℝ) / 2 with hu0def
  have hu0_lo : 2 ≤ u0 := by
    rw [hu0def]
    have : 0 ≤ γ * (r' : ℝ) := by positivity
    linarith
  have hu0_hi : u0 ≤ L ^ (1 / 2 : ℝ) := by
    have h1 : γ * (r' : ℝ) / 2 ≤ R * L2 := by
      have : γ * (r' : ℝ) ≤ (1 / 2) * (R * L2) := mul_le_mul hγh hr'R (Nat.cast_nonneg _) (by norm_num)
      linarith
    linarith
  set X1 : ℝ := 2 * (x : ℝ) with hX1def
  have hX1_lo : (x : ℝ) ^ (1 / 2 : ℝ) ≤ X1 := by
    have : (x : ℝ) ^ (1 / 2 : ℝ) ≤ (x : ℝ) := by
      calc (x : ℝ) ^ (1 / 2 : ℝ) ≤ (x : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = (x : ℝ) := Real.rpow_one _
    rw [hX1def]; linarith
  have hX1_hi : X1 ≤ 3 * (x : ℝ) := by rw [hX1def]; linarith
  have hflat' : flat = true ∨ ∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ R' → (p : ℤ) ∣ b := by
    cases flat
    · exact Or.inr (RCond_dvd_mid hRC)
    · exact Or.inl rfl
  have hrj : (r' + if Even b then 0 else 1) + 1 = j := by
    have : (if Even b then 0 else 1) = varpi b := rfl
    omega
  have hrj' : (r' + if Even b then 0 else 1) = j - 1 := by omega
  -- `KcOmegaMertensSmooth` (`D3`)
  have hMr : ∀ V : Finset ℕ, (∀ p ∈ V, Nat.Prime p ∧ Odd p ∧ (p : ℝ) ≤ x ∧ ¬ ((p : ℤ) ∣ b)) →
      γ * (mb b x + 2) ≤ ∑ p ∈ V, tpb b p →
      (∑ d ∈ (Finset.range (Nat.floor ((3 * (x : ℝ)) ^ ((r' + if Even b then 0 else 1 : ℕ) : ℝ)) + 1)).filter
          (fun e : ℕ => (∀ p ∈ e.primeFactors, ((p : ℕ) : ℝ) ≤ (x : ℝ)) ∧ ∀ p ∈ V, ¬ (p ∣ e)),
        if 1 ≤ d ∧ ArithmeticFunction.cardFactors d = (r' + if Even b then 0 else 1)
        then wb flat b d / (d : ℝ) else 0) ≤
        K3 * Real.exp (-γ * (r' : ℝ)) * (mb b x ^ r' / (Nat.factorial r' : ℝ)) := by
    intro V hV hsum
    have h := hms (x : ℝ) hx_m b hb hbx r' (by exact hr'm)
    cases flat with
    | true => exact h.2.2.1 γ hγ0 hγh V hV (by exact hsum)
    | false =>
      have hdiv : ∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ R' → (p : ℤ) ∣ b := RCond_dvd_mid hRC
      exact (h.2.2.2 hdiv).2.2 γ hγ0 hγ2 V hV (by exact hsum)
  have hsu1 := fun S : ℕ → Prop =>
    (hsu (x : ℝ) hx_s b hb hbx 1 (Or.inl rfl) r' (by exact hr'm) X1 u0 hX1_lo hX1_hi hu0_lo hu0_hi
      flat hflat' S).1
  -- Decompose `S0` into `A1, A2, A3, A4`
  set S0 := (Pset flat b j x).filter (fun p => bad2 flat η lam lam0 B k b x j p) with hS0
  have hmem : ∀ p ∈ S0, p ≤ x ∧ Nat.Prime p ∧ ArithmeticFunction.cardFactors (shiftNat b p) = j ∧
      (flat = true → Squarefree (shiftNat b p)) ∧ Int.natAbs b < p ∧ ¬ GoodU lam0 b B k p := by
    intro p hp
    rw [hS0, Finset.mem_filter, Pset, Finset.mem_filter, Finset.mem_range] at hp
    have hpgt : Int.natAbs b < p := by
      have : (Int.natAbs b : ℝ) < (p : ℝ) := by linarith [hp.2.1]
      exact_mod_cast this
    exact ⟨by omega, hp.1.2.1, hp.1.2.2.1, hp.1.2.2.2, hpgt, hp.2.2⟩
  have hj2 : 2 ≤ j := by omega
  set A1 := S0.filter (fun p => ¬ Nat.Coprime (cofE b p) (Int.natAbs b))
  set A2 := S0.filter (fun p => ¬ Even (b * (cofE b p : ℤ)))
  set A3 := S0.filter (fun p => ∃ l : ℕ, l.Prime ∧ Real.exp lam0 < (l : ℝ) ∧ l ^ 2 ∣ shiftNat b p)
  let Mi : ℕ → Finset ℕ := fun i =>
    S0.filter (fun p => ∀ h, blkA B k i ≤ h → h ≤ blkB B k i → omegaI lam0 b h (cofE b p) = 0)
  set A4 := (Finset.range k).biUnion Mi
  have hcover : S0 ⊆ A1 ∪ (A2 ∪ (A3 ∪ A4)) := by
    intro p hp
    have hng : ¬ GoodU lam0 b B k p := (hmem p hp).2.2.2.2.2
    by_cases h1 : Nat.Coprime (cofE b p) (Int.natAbs b)
    · by_cases h2 : Even (b * (cofE b p : ℤ))
      · by_cases h3 : ∃ l : ℕ, l.Prime ∧ Real.exp lam0 < (l : ℝ) ∧ l ^ 2 ∣ shiftNat b p
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h3⟩)))
        · refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ ?_))
          have h4 : ¬ (∀ i, i < k → ∃ h, blkA B k i ≤ h ∧ h ≤ blkB B k i ∧
              1 ≤ omegaI lam0 b h (cofE b p)) := fun h => hng ⟨h1, h2, h3, h⟩
          push Not at h4
          obtain ⟨i, hik, hi⟩ := h4
          rw [Finset.mem_biUnion]
          exact ⟨i, Finset.mem_range.mpr hik, Finset.mem_filter.mpr
            ⟨hp, fun h ha hc => by have := hi h ha hc; omega⟩⟩
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h2⟩))
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h1⟩)
  have hcard_split : (S0.card : ℝ) ≤ (A1.card : ℝ) + (A2.card : ℝ) + (A3.card : ℝ) +
      ∑ i ∈ Finset.range k, ((Mi i).card : ℝ) := by
    have h1 := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_union_le A2 (A3 ∪ A4)
    have h3 := Finset.card_union_le A3 A4
    have h4 : A4.card ≤ ∑ i ∈ Finset.range k, (Mi i).card := Finset.card_biUnion_le
    have htot : S0.card ≤ A1.card + A2.card + A3.card + ∑ i ∈ Finset.range k, (Mi i).card := by omega
    exact_mod_cast htot
  have hA1 : (A1.card : ℝ) = 0 :=
    count_ncop_shift S0 b hb (fun p hp => ⟨(hmem p hp).2.1, (hmem p hp).2.2.2.2.1⟩)
  have hA2 : (A2.card : ℝ) ≤ 1 := by
    refine count_odd_shift S0 b j ?_
      (fun p hp => ⟨(hmem p hp).2.1, (hmem p hp).2.2.2.2.1, (hmem p hp).2.2.1⟩) hj2
    by_cases he : Even b
    · exact Or.inr he
    · left
      have hv1 : varpi b = 1 := by unfold varpi; rw [ite_eq_right_of_eq_false _ _ (eq_false he)]
      omega
  have hκe : -(κ + 2) = -(R * Real.log (2 * R + 1)) - 2 := by rw [hκ]; ring
  have hA2_err : (A2.card : ℝ) ≤ (ε / 4) * Hstar b x r' := by
    have h1 : 1 ≤ (ε / 4) * Hstar b x r' := by
      rw [hκe] at h1_bnd
      exact le_trans h1_bnd (mul_le_mul_of_nonneg_left hHlow (by positivity))
    linarith
  have hA3_err : (A3.card : ℝ) ≤ (ε / 4) * Hstar b x r' := by
    have hexp2 : 2 ≤ Real.exp lam0 := by have := Real.add_one_le_exp lam0; linarith
    have hY1 : 1 ≤ Nat.floor (Real.exp lam0) := Nat.le_floor (by push_cast; linarith)
    have hc3 := count_flawed_shift S0 b x lam0 hY1 (fun p hp => ⟨(hmem p hp).1, (hmem p hp).2.2.2.2.1⟩)
    have hfl_ge : Real.exp lam0 / 2 ≤ (Nat.floor (Real.exp lam0) : ℝ) := by
      have := Nat.sub_one_lt_floor (Real.exp lam0); linarith
    have hxadd : ((x + Int.natAbs b : ℕ) : ℝ) ≤ 2 * (x : ℝ) := by push_cast; linarith
    have h1 : (A3.card : ℝ) ≤ 4 * (x : ℝ) / Real.exp lam0 := by
      calc (A3.card : ℝ) ≤ ((x + Int.natAbs b : ℕ) : ℝ) / (Nat.floor (Real.exp lam0) : ℝ) := hc3
        _ ≤ (2 * (x : ℝ)) / (Real.exp lam0 / 2) :=
            div_le_div₀ (by positivity) hxadd (by positivity) hfl_ge
        _ = 4 * (x : ℝ) / Real.exp lam0 := by ring
    have h2 : 4 * (x : ℝ) / Real.exp lam0 ≤ (ε / 4) * (2 * C2 * (x : ℝ) * L ^ (-(κ + 2))) := by
      have hdiv : 4 * (x : ℝ) / Real.exp lam0 ≤ 4 * (x : ℝ) / (8 / (ε * C2) * L ^ (κ + 2)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hexp_ge
      have heq : 4 * (x : ℝ) / (8 / (ε * C2) * L ^ (κ + 2)) =
          (ε / 4) * (2 * C2 * (x : ℝ) * L ^ (-(κ + 2))) := by
        rw [Real.rpow_neg hLpos.le, ← div_eq_mul_inv]
        field_simp; ring
      linarith
    rw [hκe] at h2
    exact le_trans (h1.trans h2) (mul_le_mul_of_nonneg_left hHlow (by positivity))
  -- Bounds on `Mi i` for each `i < k`
  have hm0 : 0 ≤ mb b x := le_trans (by positivity) hm
  have hTT0 : 0 ≤ (Real.log (Real.log (x : ℝ)) -
      ∑ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), 1 / (p : ℝ)) ^ r' /
        (Nat.factorial r' : ℝ) := by
    have : 0 ≤ Real.log (Real.log (x : ℝ)) -
        ∑ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), 1 / (p : ℝ) := by
      simpa only [mb, sb] using hm0
    exact div_nonneg (pow_nonneg this _) (by positivity)
  have hMi : ∀ i ∈ Finset.range k, ((Mi i).card : ℝ) ≤
      2880 * (K3 + K4) * Real.exp (-γ * (r' : ℝ) / 3) * Hstar b x r' +
        2 * (j : ℝ) * (2 * (x : ℝ)) ^ (1 - 1 / (j : ℝ)) := by
    intro i hi
    have hik : i < k := Finset.mem_range.mp hi
    set V := Vblk lam0 b B k i with hVdef
    have hV1 : ∀ p ∈ V, Nat.Prime p ∧ Odd p ∧ (p : ℝ) ≤ x ∧ ¬ ((p : ℤ) ∣ b) := by
      intro p hp
      obtain ⟨h, h1, h2, hph⟩ := mem_Vblk lam0 b B k i p hp
      obtain ⟨_, hp2, hpp, hpb⟩ := mark_gt lam0 (by linarith) b h p hph
      have hh1 : 1 ≤ h := le_trans (by unfold blkA; omega) h1
      have hhB : h ≤ B := le_trans h2 (blk_le B k i hk hik)
      have hple : (p : ℝ) ≤ Real.exp (((2 : ℕ) ^ h : ℝ) * lam0) := (Finset.mem_filter.mp hph).2.2.2.1
      have hmark : Real.exp (((2 : ℕ) ^ h : ℝ) * lam0) < (x : ℝ) ^ lam := hM h hh1 hhB
      exact ⟨hpp, hpp.odd_of_ne_two (by omega), le_trans (le_trans hple hmark.le) hxlam, hpb⟩
    have hV2 : γ * (mb b x + 2) ≤ ∑ p ∈ V, tpb b p := by
      have hm2 : 0 ≤ mb b x + 2 := by linarith
      exact le_trans (mul_le_mul_of_nonneg_right hγ1 hm2) (hVtp i hik)
    set Si : ℕ → Prop := fun e => ∀ p ∈ V, ¬ (p ∣ e)
    have hMrV := hMr V hV1 hV2
    have hsuV := hsu1 Si
    dsimp only at hsuV
    rw [hrj, hX1def] at hsuV
    refine u2_arith ?_ hsuV ?_ (H_eq_sieve b x r') hu0def (by positivity)
      (Sstar_sieve_nonneg b) hxpos.le hTT0 (by linarith) (by linarith)
    · refine Nat.cast_le.mpr (Finset.card_le_card_of_injOn
        (fun p => (cofE b p, Pplus (shiftNat b p))) ?_ ?_)
      · intro p hp
        have hp' := Finset.mem_filter.mp hp
        have hpgt := (hmem p hp'.1).2.2.2.2.1
        obtain ⟨hpx, hpp, he1, hqp, heq, hle, hΩe, hsq⟩ := pair_spec (Finset.mem_filter.mp hp'.1).1 hj2
        obtain ⟨_, hsnZ, _, hsnle⟩ := shiftNat_eq_of_gt hpgt
        have hsn2x : (shiftNat b p : ℝ) ≤ 2 * (x : ℝ) := by
          have : (shiftNat b p : ℝ) ≤ (p : ℝ) + (Int.natAbs b : ℝ) := by exact_mod_cast hsnle
          have hpxR : (p : ℝ) ≤ (x : ℝ) := by exact_mod_cast hpx
          linarith
        have heqR : (cofE b p : ℝ) * (Pplus (shiftNat b p) : ℝ) = (shiftNat b p : ℝ) := by
          exact_mod_cast heq
        have he_le : cofE b p ≤ Nat.floor (2 * (x : ℝ)) := Nat.le_floor (by
          have hq1 : (1 : ℝ) ≤ (Pplus (shiftNat b p) : ℝ) := by exact_mod_cast hqp.one_lt.le
          nlinarith)
        have hq_le : Pplus (shiftNat b p) ≤ Nat.floor (2 * (x : ℝ)) := Nat.le_floor (by
          have he1R : (1 : ℝ) ≤ (cofE b p : ℝ) := by exact_mod_cast he1
          nlinarith)
        have hz : b + 1 * (cofE b p : ℤ) * (Pplus (shiftNat b p) : ℤ) = (p : ℤ) := by
          have h3 : ((cofE b p * Pplus (shiftNat b p) : ℕ) : ℤ) = ((shiftNat b p : ℕ) : ℤ) := by
            exact_mod_cast heq
          push_cast at h3
          linarith [h3, hsnZ]
        simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq]
        refine ⟨⟨by omega, by omega⟩, he1, hqp, Finset.sup_le hle, by linarith, by rw [hrj']; exact hΩe,
          not_dvd_of_miss lam0 b B k i (cofE b p) he1 hp'.2, trivial,
          fun hf => by rw [heq]; exact hsq hf, ?_⟩
        rw [hz, Int.toNat_natCast]; exact hpp
      · intro p hp q hq hpq
        have hp1 := Finset.mem_filter.mp hp
        have hq1 := Finset.mem_filter.mp hq
        obtain ⟨_, _, _, _, heqp, _, _, _⟩ := pair_spec (Finset.mem_filter.mp hp1.1).1 hj2
        obtain ⟨_, _, _, _, heqq, _, _, _⟩ := pair_spec (Finset.mem_filter.mp hq1.1).1 hj2
        simp only [Prod.mk.injEq] at hpq
        exact shiftNat_injOn b (hmem p hp1.1).2.2.2.2.1 (hmem q hq1.1).2.2.2.2.1
          (by rw [← heqp, ← heqq, hpq.1, hpq.2])
    · have hMx_le := le_trans (Mx_le_Mr (x : ℝ) (by linarith) _ (wb flat b)
        (wb_nonneg flat b) Si V (fun d _ hd => hd)) hMrV
      exact hMx_le
  have hsumMi : ∑ i ∈ Finset.range k, ((Mi i).card : ℝ) ≤
      2880 * (k : ℝ) * (K3 + K4) * Real.exp (-γ * (r' : ℝ) / 3) * Hstar b x r' +
        (k : ℝ) * (2 * (j : ℝ) * (2 * (x : ℝ)) ^ (1 - 1 / (j : ℝ))) := by
    calc ∑ i ∈ Finset.range k, ((Mi i).card : ℝ)
        ≤ ∑ _i ∈ Finset.range k, (2880 * (K3 + K4) * Real.exp (-γ * (r' : ℝ) / 3) * Hstar b x r' +
            2 * (j : ℝ) * (2 * (x : ℝ)) ^ (1 - 1 / (j : ℝ))) := Finset.sum_le_sum hMi
      _ = (k : ℝ) * (2880 * (K3 + K4) * Real.exp (-γ * (r' : ℝ) / 3) * Hstar b x r' +
            2 * (j : ℝ) * (2 * (x : ℝ)) ^ (1 - 1 / (j : ℝ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = _ := by ring
  have hjR2 : (j : ℝ) ≤ R * L2 + 2 := by
    have hjeq : (j : ℝ) = (r' : ℝ) + (varpi b : ℝ) + 1 := by
      have : j = r' + varpi b + 1 := by omega
      rw [this]; push_cast; ring
    have hvp : (varpi b : ℝ) ≤ 1 := by unfold varpi; split_ifs <;> norm_num
    rw [hjeq]; linarith
  have hO := hx4 x hx4' j (by omega) hjR2
  have hOk : (k : ℝ) * (2 * (j : ℝ) * (2 * (x : ℝ)) ^ (1 - 1 / (j : ℝ))) ≤ (ε / 2) * Hstar b x r' := by
    have h1 := mul_le_mul_of_nonneg_left hO hkpos.le
    have heq : (k : ℝ) * ((ε * C2 / (2 * (k : ℝ))) * (x : ℝ) * Real.log (x : ℝ) ^ (-(κ + 2))) =
        (ε / 4) * (2 * C2 * (x : ℝ) * Real.log (x : ℝ) ^ (-(R * Real.log (2 * R + 1)) - 2)) := by
      rw [hκe]; field_simp; ring
    rw [heq] at h1
    have h2 : (ε / 4) * (2 * C2 * (x : ℝ) * Real.log (x : ℝ) ^ (-(R * Real.log (2 * R + 1)) - 2)) ≤
        (ε / 4) * Hstar b x r' := mul_le_mul_of_nonneg_left hHlow (by positivity)
    have hH0 : 0 ≤ Hstar b x r' := le_trans (by positivity) hHlow
    linarith
  have hH0 : 0 ≤ Hstar b x r' := le_trans (by positivity) hHlow
  have hmain_pos : 0 ≤ Real.exp (-γ * (r' : ℝ) / 3) * Hstar b x r' :=
    mul_nonneg (Real.exp_pos _).le hH0
  show (S0.card : ℝ) ≤ ((2880 * (k : ℝ) * (K3 + K4) + 1) * Real.exp (-γ * (r' : ℝ) / 3) + ε) *
    Hstar b x r'
  have hrew : ((2880 * (k : ℝ) * (K3 + K4) + 1) * Real.exp (-γ * (r' : ℝ) / 3) + ε) * Hstar b x r' =
      2880 * (k : ℝ) * (K3 + K4) * Real.exp (-γ * (r' : ℝ) / 3) * Hstar b x r' +
        Real.exp (-γ * (r' : ℝ) / 3) * Hstar b x r' + ε * Hstar b x r' := by ring
  rw [hrew]
  linarith

/-! ## Assembly of `Blk1110U` -/

set_option maxHeartbeats 1000000 in
theorem blk1110U_of_parts (h2 : U2Stmt) (h3 : U3Stmt) (h4 : U4Stmt) : Blk1110U := by
  intro b hb flat R hR hRC k hk
  obtain ⟨γ2, hγ2, K2, hK2, H2⟩ := h2 b hb flat R hR hRC k hk
  obtain ⟨_, _, K3, hK3, H3⟩ := h3 b hb flat R hR hRC k hk
  obtain ⟨_, _, K4, hK4, H4⟩ := h4 b hb flat R hR hRC k hk
  refine ⟨γ2, hγ2, K2 + K3 + K4, by linarith only [hK2, hK3, hK4], ?_⟩
  intro η hη hη4 lam hl0 hl1 ε hε
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨x2, G2⟩ := H2 η hη hη4 lam hl0 hl1 (ε / 3) hε3
  obtain ⟨x3, G3⟩ := H3 η hη hη4 lam hl0 hl1 (ε / 3) hε3
  obtain ⟨x4, G4⟩ := H4 η hη hη4 lam hl0 hl1 (ε / 3) hε3
  obtain ⟨x5, hx5⟩ := Vblk_tp_lower b hb k hk
  obtain ⟨x6, hx6⟩ := ev_log_ge (max ((1 / lam + 1) ^ 2) 1)
  obtain ⟨x7, hx7⟩ := Hstar_lower b R hR
  refine ⟨max (max (max x2 x3) (max x4 x5)) (max x6 (max x7 4)), ?_⟩
  intro x hx j hj1 hjR
  have hx2' : x2 ≤ x := by omega
  have hx3' : x3 ≤ x := by omega
  have hx4' : x4 ≤ x := by omega
  have hx5' : x5 ≤ x := by omega
  have hx6' : x6 ≤ x := by omega
  have hx7' : x7 ≤ x := by omega
  have hx4r : 4 ≤ x := by omega
  obtain ⟨hlam4, h4kB, _⟩ := hx5 x hx5'
  have hLb := hx6 x hx6'
  have c2 := G2 x hx2' j hj1 hjR
  have c3 := G3 x hx3' j hj1 hjR
  have c4 := G4 x hx4' j hj1 hjR
  dsimp only
  set r' := j - 1 - varpi b with hr'
  set H := Hstar b x r' with hHdef
  set lam0 := lam0Of x with hlam0def
  set B := BOf x with hBdef
  set L := Real.log (x : ℝ) with hLdef
  have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hLb
  have hLlam : (1 / lam + 1) ^ 2 ≤ L := le_trans (le_max_left _ _) hLb
  have hxpos : 0 < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hM : MarksBelow lam lam0 x B := marks_below lam x hL1 hxpos (small_pow5 lam L hl0 hL1 hLlam)
  have hkB : k ≤ B := by omega
  have hmark : Real.exp (((2 : ℕ) ^ B : ℝ) * lam0) < (x : ℝ) ^ lam := hM B (by omega) le_rfl
  have hj2 : 2 ≤ j := by omega
  have hH0 : 0 ≤ H := by
    obtain ⟨_, hHl⟩ := hx7 x hx7'
    have h := hHl r' hj1 (by rw [hr', rp_cast j (varpi b) hj1]; exact hjR)
    have hC := C2_pos
    have hlow : 0 ≤ 2 * C2 * (x : ℝ) * Real.log (x : ℝ) ^ (-(R * Real.log (2 * R + 1)) - 2) := by
      have := Real.rpow_nonneg (Real.log_natCast_nonneg x) (-(R * Real.log (2 * R + 1)) - 2)
      positivity
    linarith only [h, hlow]
  set P := Pset flat b j x with hPdef
  set G1 := P.filter (fun p => p ∈ primesI η x ∧ (x : ℝ) ^ lam < (Pplus (shiftNat b p) : ℝ) ∧
    GoodU lam0 b B k p) with hG1
  set b2 := P.filter (fun p => bad2 flat η lam lam0 B k b x j p)
  set b3 := P.filter (fun p => bad3 flat η lam lam0 B k b x j p)
  set b4 := P.filter (fun p => bad4 flat η lam lam0 B k b x j p)
  have hcover : P ⊆ G1 ∪ (b2 ∪ (b3 ∪ b4)) := by
    intro p hp
    by_cases h4 : (p : ℝ) < η * (x : ℝ)
    · exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h4⟩)))
    · push Not at h4
      by_cases hg : GoodU lam0 b B k p
      · by_cases hq : (x : ℝ) ^ lam < (Pplus (shiftNat b p) : ℝ)
        · obtain ⟨hpx, hpp, _⟩ := Finset.mem_filter.mp hp
          refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, ?_, hq, hg⟩)
          unfold primesI
          exact Finset.mem_filter.mpr ⟨hpx, hpp, h4⟩
        · push Not at hq
          exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h4, hq⟩)))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h4, hg⟩))
  have hcard : (P.card : ℝ) ≤ G1.card + b2.card + b3.card + b4.card := by
    have h := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
    have h' := Finset.card_union_le b2 (b3 ∪ b4)
    have h'' := Finset.card_union_le b3 b4
    have : P.card ≤ G1.card + b2.card + b3.card + b4.card := by omega
    exact_mod_cast this
  have hW1 : ∀ p ∈ G1, Wfun flat lam lam0 b B k (j - 1) x (shiftNat b p) = 1 := by
    intro p hp
    obtain ⟨hpP, _, hqlam, hcop, hev, hfl, hhit⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, _, he1, hqp, heq, hle, hΩ, hsq⟩ := pair_spec hpP hj2
    rw [← heq]
    have hgap : ∀ i, i + 1 < k → blkB B k i + 3 ≤ blkA B k (i + 1) := by
      intro i _
      have hw : 3 ≤ B / k := by rw [Nat.le_div_iff_mul_le (by omega)]; omega
      unfold blkA blkB
      have : (i + 1) * (B / k) = i * (B / k) + B / k := by ring
      omega
    have hhit' : ∀ i, i < k → ∃ h ∈ Hn lam0 b B (cofE b p), blkA B k i ≤ h ∧ h ≤ blkB B k i := by
      intro i hi
      obtain ⟨h, h1, h2, h3⟩ := hhit i hi
      refine ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, h3⟩, h1, h2⟩
      · unfold blkA at h1; omega
      · exact le_trans h2 (blk_le B k i hk hi)
    have htyp := typical_of_blocks lam0 b B (cofE b p) k (blkA B k) (blkB B k) hgap hhit'
    apply Wfun_eq_one flat lam lam0 b B k (j - 1) x (cofE b p) (Pplus (shiftNat b p)) hb
      (by linarith only [hlam4]) hk hkB hmark hqp hqlam (by omega) hle hΩ hcop
    · intro hf; have := hsq hf; rw [← heq] at this; exact this.of_mul_left
    · intro l ⟨i, _, _, hl⟩ hl2
      apply hfl
      have hlp : l.Prime := (Finset.mem_filter.mp hl).2.1
      have hlo : Real.exp (((2 : ℕ) ^ (i - 1) : ℝ) * lam0) < (l : ℝ) := (Finset.mem_filter.mp hl).2.2.1
      have hge : Real.exp lam0 ≤ Real.exp (((2 : ℕ) ^ (i - 1) : ℝ) * lam0) :=
        exp_le_mark lam0 (by linarith only [hlam4]) (i - 1)
      refine ⟨l, hlp, lt_of_le_of_lt hge hlo, ?_⟩
      rw [← heq]; exact Dvd.dvd.mul_right hl2 _
    · intro i hi; exact (htyp i (Finset.mem_range.mp hi)).1
  have hG1W : (G1.card : ℝ) ≤ ∑ p ∈ primesI η x, Wfun flat lam lam0 b B k (j - 1) x (shiftNat b p) := by
    have hsubI : G1 ⊆ primesI η x := fun p hp => (Finset.mem_filter.mp hp).2.1
    calc (G1.card : ℝ) = ∑ p ∈ G1, Wfun flat lam lam0 b B k (j - 1) x (shiftNat b p) := by
          rw [Finset.sum_congr rfl hW1]; simp
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsubI
          (fun p _ _ => Wfun_nonneg _ _ _ _ _ _ _ _ _)
  rw [piSel_eq]
  unfold errOf
  set a := Real.exp (-γ2 * (r' : ℝ) / 3) with ha
  set d := lam⁻¹ ^ 2 * Real.exp (-1 / (3 * lam)) with hd
  have ha0 : 0 ≤ a := (Real.exp_pos _).le
  have hd0 : 0 ≤ d := by positivity
  have c2' : (b2.card : ℝ) ≤ (K2 * a + ε / 3) * H := c2
  have c3' : (b3.card : ℝ) ≤ (K3 * d + ε / 3) * H := by
    have h := c3
    dsimp only at h
    have he : K3 * lam⁻¹ ^ 2 * Real.exp (-1 / (3 * lam)) = K3 * d := by rw [hd]; ring
    rw [he] at h; exact h
  have c4' : (b4.card : ℝ) ≤ (K4 * η + ε / 3) * H := c4
  have e1 : K2 * a * H ≤ (K2 + K3 + K4) * a * H := by
    apply mul_le_mul_of_nonneg_right _ hH0
    apply mul_le_mul_of_nonneg_right _ ha0
    linarith only [hK3, hK4]
  have e2 : K3 * d * H ≤ (K2 + K3 + K4) * d * H := by
    apply mul_le_mul_of_nonneg_right _ hH0
    apply mul_le_mul_of_nonneg_right _ hd0
    linarith only [hK2, hK4]
  have e3 : K4 * η * H ≤ (K2 + K3 + K4) * η * H := by
    apply mul_le_mul_of_nonneg_right _ hH0
    apply mul_le_mul_of_nonneg_right _ hη.le
    linarith only [hK2, hK3]
  have hdeq : (K2 + K3 + K4) * lam⁻¹ ^ 2 * Real.exp (-1 / (3 * lam)) = (K2 + K3 + K4) * d := by
    rw [hd]; ring
  rw [hdeq]
  have hsum_rhs : (K2 * a + ε / 3) * H + (K3 * d + ε / 3) * H + (K4 * η + ε / 3) * H =
      K2 * a * H + K3 * d * H + K4 * η * H + ε * H := by ring
  have hgoal_rhs : ((K2 + K3 + K4) * a + (K2 + K3 + K4) * d + (K2 + K3 + K4) * η + ε) * H =
      (K2 + K3 + K4) * a * H + (K2 + K3 + K4) * d * H + (K2 + K3 + K4) * η * H + ε * H := by ring
  rw [hgoal_rhs]
  linarith only [hcard, hG1W, c2', c3', c4', e1, e2, e3, hsum_rhs]

end

end Tail

theorem blk1110U_proof : Blk1110U :=
  Tail.blk1110U_of_parts Tail.u2_proof Tail.u3_proof Tail.u4_proof

end KcSatheShift
