import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part103Trail

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Mobile.Scales
section

/-! # Scale comparisons, format estimates and terminal compilation -/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)

/-- Throughout the estimates we assume s is this large. -/
class Big (e : Layout) : Prop where
  large : exp 100 ≤ e.s

variable (e : Layout) [Big e]

lemma large : exp 100 ≤ e.s := Big.large

lemma s_ge_mil : (1000000 : ℝ) ≤ e.s := by
  have h2 : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h100 : (2 : ℝ) ^ 100 ≤ exp 100 := by
    calc (2 : ℝ) ^ 100 ≤ (exp 1) ^ 100 := by gcongr
      _ = exp 100 := by rw [← Real.exp_nat_mul]; norm_num
  have hmil : (1000000 : ℝ) ≤ (2 : ℝ) ^ 100 := by norm_num
  exact hmil.trans (h100.trans e.large)

lemma s_pos : (0 : ℝ) < e.s := by linarith [e.s_ge_mil]
lemma one_le_s' : (1 : ℝ) ≤ e.s := by linarith [e.s_ge_mil]

lemma kScale : exp 100 ≤ e.s ∧ exp ((e.s:ℝ)^1000) ≤ e.k :=
  ⟨e.large, e.valid.k_ge⟩

lemma k_ge_exp_s3 : exp ((e.s:ℝ)^3) ≤ e.k := by
  have hs := e.one_le_s'
  have hpow : (e.s : ℝ) ^ 3 ≤ (e.s : ℝ) ^ 1000 := pow_le_pow_right₀ hs (by decide)
  exact (Real.exp_le_exp.mpr hpow).trans e.valid.k_ge

lemma k_ge_s100 : (e.s : ℝ) ^ 100 ≤ e.k := by
  have hs := e.one_le_s'
  have h1 : (e.s : ℝ) ^ 100 ≤ exp (100 * (e.s : ℝ)) := by
    calc (e.s : ℝ) ^ 100 ≤ (exp (e.s : ℝ)) ^ 100 :=
          pow_le_pow_left₀ e.s_pos.le (by linarith [Real.add_one_le_exp (e.s : ℝ)]) 100
      _ = exp (100 * (e.s : ℝ)) := by rw [← Real.exp_nat_mul]; norm_num
  have h2 : 100 * (e.s : ℝ) ≤ (e.s : ℝ) ^ 3 := by
    have := e.s_ge_mil
    nlinarith [sq_nonneg ((e.s : ℝ) - 1000)]
  exact h1.trans ((Real.exp_le_exp.mpr h2).trans e.k_ge_exp_s3)

lemma k_ge_mil : (1000000 : ℝ) ≤ e.k := by
  have hs := e.s_ge_mil
  have h1 : (e.s : ℝ) ≤ (e.s : ℝ) ^ 100 := le_self_pow₀ e.one_le_s' (by decide)
  exact hs.trans (h1.trans e.k_ge_s100)

lemma k_pos_real : (0 : ℝ) < e.k := by linarith [e.k_ge_mil]
lemma one_le_k : (1 : ℝ) ≤ e.k := by linarith [e.k_ge_mil]

lemma ell_ge_k10 : (e.k : ℝ) ^ 10 ≤ e.ℓ := by
  have h1 : (e.k : ℝ) ^ 10 ≤ (e.k : ℝ) ^ (Fintype.card e.B + 10) :=
    pow_le_pow_right₀ e.one_le_k (Nat.le_add_left 10 _)
  exact h1.trans e.valid.ell_ge

lemma ellScale : exp 100 ≤ e.s ∧ exp ((e.s:ℝ)^1000) ≤ e.k ∧ 1 ≤ e.ℓ := by
  refine ⟨e.large, e.valid.k_ge, ?_⟩
  have h1 : (1 : ℝ) ≤ (e.k : ℝ) ^ 10 := one_le_pow₀ e.one_le_k
  exact h1.trans e.ell_ge_k10

lemma bScale : exp 100 ≤ e.s ∧ exp ((e.s:ℝ)^1000) ≤ e.k ∧ 1 ≤ e.ℓ ∧
    0 < Fintype.card e.B ∧ Fintype.card e.B ≤ e.s :=
  ⟨e.large, e.valid.k_ge, e.ellScale.2.2, e.valid.b_pos, e.valid.b_le⟩

lemma ell_pos : 0 < e.ℓ := by linarith [e.ellScale.2.2]

omit [Big e] in
lemma idle_pos : 0 < Fintype.card e.Idle := Fintype.card_pos

set_option maxRecDepth 8000 in
lemma idle_size :
    (Fintype.card e.Idle : ℝ) ≤ exp (e.k * e.ℓ) := by
  have eq : Fintype.card e.Clock = (e.n ^ Fintype.card e.B) ^ Fintype.card e.B := by
    rw [Fintype.card_congr Matrix.of.symm, Fintype.card_fun, Fintype.card_fun, ZMod.card]
  unfold Idle
  rw [Fintype.card_prod, Fintype.card_prod, eq, Fintype.card_fun, ZMod.card]
  push_cast
  have hb : (Fintype.card e.B : ℝ) ≤ e.s := Nat.cast_le.mpr e.valid.b_le
  have hn : (e.n : ℝ) ≤ exp e.ℓ := e.valid.n_le
  have hJ : (Fintype.card e.J : ℝ) ≤ exp e.ℓ := e.cardJ
  have h1 : ((e.n : ℝ) ^ Fintype.card e.B) ^ Fintype.card e.B ≤
      exp ((Fintype.card e.B : ℝ) * (Fintype.card e.B : ℝ) * e.ℓ) := by
    calc ((e.n : ℝ) ^ Fintype.card e.B) ^ Fintype.card e.B
        ≤ ((exp e.ℓ) ^ Fintype.card e.B) ^ Fintype.card e.B := by gcongr
      _ = exp ((Fintype.card e.B : ℝ) * (Fintype.card e.B : ℝ) * e.ℓ) := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; ring
  have h2 : (e.n : ℝ) ^ Fintype.card e.B ≤ exp ((Fintype.card e.B : ℝ) * e.ℓ) := by
    calc (e.n : ℝ) ^ Fintype.card e.B ≤ (exp e.ℓ) ^ Fintype.card e.B := by gcongr
      _ = exp ((Fintype.card e.B : ℝ) * e.ℓ) := by rw [← Real.exp_nat_mul]
  calc (e.n : ℝ) ^ Fintype.card e.B * (((e.n : ℝ) ^ Fintype.card e.B) ^ Fintype.card e.B * (Fintype.card e.J : ℝ))
      ≤ exp ((Fintype.card e.B : ℝ) * e.ℓ) * (exp ((Fintype.card e.B : ℝ) * (Fintype.card e.B : ℝ) * e.ℓ) * exp e.ℓ) := by gcongr
    _ = exp ((1 + (Fintype.card e.B : ℝ) * (Fintype.card e.B : ℝ) + Fintype.card e.B) * e.ℓ) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ exp (e.k * e.ℓ) := by
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_right _ e.ell_pos.le
        have hs := e.s_ge_mil
        have hk : (e.s : ℝ) ^ 100 ≤ e.k := e.k_ge_s100
        have hs3 : (e.s : ℝ) ^ 3 ≤ (e.s : ℝ) ^ 100 := pow_le_pow_right₀ e.one_le_s' (by decide)
        have hbb : (Fintype.card e.B : ℝ) * (Fintype.card e.B : ℝ) ≤ (e.s : ℝ) ^ 2 := by
          rw [sq]; exact mul_self_le_mul_self (by positivity) hb
        nlinarith [sq_nonneg ((e.s : ℝ) - 10)]

lemma setup_valid : e.setup.Valid where
  pos := e.valid.b_pos
  idle := inferInstanceAs (Nonempty e.Idle)
  slack := by
    change 100 + (Fintype.card e.B : ℝ) + Fintype.card e.B ≤ (e.s:ℝ)^3
    have hb : (Fintype.card e.B : ℝ) ≤ e.s := Nat.cast_le.mpr e.valid.b_le
    have hs := e.s_ge_mil
    nlinarith [sq_nonneg ((e.s : ℝ) - 10)]
  size := by
    change ((e.s:ℝ)^3)^100 ≤ log e.k
    have h1 : (e.s : ℝ) ^ 1000 ≤ log e.k := by
      have := Real.log_le_log (Real.exp_pos _) e.valid.k_ge
      rwa [Real.log_exp] at this
    have h2 : ((e.s : ℝ) ^ 3) ^ 100 ≤ (e.s : ℝ) ^ 1000 := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ e.one_le_s' (by decide)
    exact h2.trans h1
  length := by
    change 10 * ((e.k:ℝ)^(Fintype.card e.B + 1) + log (Fintype.card e.Idle)) ≤
      (e.k:ℝ)^10 * e.ℓ
    have hlog : log (Fintype.card e.Idle) ≤ e.k * e.ℓ := by
      have := Real.log_le_log (Nat.cast_pos.mpr e.idle_pos) e.idle_size
      rwa [Real.log_exp] at this
    have hkb : (e.k : ℝ) ^ (Fintype.card e.B + 1) ≤ e.ℓ := by
      refine le_trans (pow_le_pow_right₀ e.one_le_k (by omega)) e.valid.ell_ge
    have hk10 : (20 : ℝ) * e.k ≤ (e.k : ℝ) ^ 10 := by
      have hk := e.k_ge_mil
      have h1 : (e.k : ℝ) ^ 2 ≤ (e.k : ℝ) ^ 10 := pow_le_pow_right₀ e.one_le_k (by decide)
      nlinarith
    have hk_le : (1 : ℝ) ≤ (e.k : ℝ) := e.one_le_k
    have hkl : e.ℓ ≤ e.k * e.ℓ := le_mul_of_one_le_left e.ell_pos.le hk_le
    nlinarith [mul_le_mul_of_nonneg_right hk10 e.ell_pos.le]

omit [Big e] in
lemma mem_card :
    Fintype.card e.Memory = 2 * Fintype.card e.B := by
  rw [Fintype.card_sum, two_mul]

omit [Big e] in
lemma joint_card :
    Fintype.card e.JointIdx = 3 * Fintype.card e.B := by
  rw [Fintype.card_sum, mem_card]; omega

lemma format_aux (m : ℕ) (hm : m ≤ 3 * e.s) :
    ((e.deg + 1 : ℝ)^m) ≤ exp ((e.s:ℝ)^3 / 2) * (e.k:ℝ)^m := by
  calc
    _ ≤ ((e.s:ℝ)^2 * e.k)^m := by
      gcongr
      unfold deg Config.D
      push_cast
      have hb : (Fintype.card e.B : ℝ) ≤ e.s := Nat.cast_le.mpr e.valid.b_le
      have hs := e.s_ge_mil
      have hk := e.k_ge_mil
      have h1 : 200 * (Fintype.card e.B : ℝ) ≤ 200 * (e.s : ℝ) := by linarith
      have h2 : 200 * (e.s : ℝ) + 1 ≤ (e.s : ℝ) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hb e.k_pos_real.le,
                 mul_le_mul_of_nonneg_right h2 e.k_pos_real.le]
    _ ≤ _ := by
      rw [mul_pow]; gcongr
      have h1 : ((e.s : ℝ) ^ 2) ^ m ≤ exp (2 * (m : ℝ) * (e.s : ℝ)) := by
        calc ((e.s : ℝ) ^ 2) ^ m = (e.s : ℝ) ^ (2 * m) := (pow_mul ..).symm
          _ ≤ (exp (e.s : ℝ)) ^ (2 * m) :=
              pow_le_pow_left₀ e.s_pos.le (by linarith [Real.add_one_le_exp (e.s : ℝ)]) _
          _ = exp (2 * (m : ℝ) * (e.s : ℝ)) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
      refine h1.trans (Real.exp_le_exp.mpr ?_)
      have hm' : (m : ℝ) ≤ 3 * (e.s : ℝ) := by exact_mod_cast hm
      have hs := e.s_ge_mil
      nlinarith [mul_le_mul_of_nonneg_right hm' e.s_pos.le, sq_nonneg ((e.s : ℝ) - 100)]

lemma format_mon (X : Type) [Fintype X] {d : ℕ} (hd : d ≤ e.deg)
    (hm : Fintype.card X ≤ 3 * e.s) :
    (Fintype.card (Mon X d) : ℝ) ≤ exp ((e.s:ℝ)^3) * (e.k:ℝ)^Fintype.card X := by
  calc
    _ ≤ (d + 1 : ℝ)^Fintype.card X := by exact_mod_cast Mon.card_le X d
    _ ≤ (e.deg + 1 : ℝ)^Fintype.card X := by gcongr
    _ ≤ _ := (e.format_aux _ hm).trans (by gcongr; have := pow_nonneg e.s_pos.le 3; linarith)

lemma format_Y {d} (hd : d ≤ e.deg) :
    (Fintype.card (e.Y d) : ℝ) ≤ exp ((e.s:ℝ)^3) * (e.k:ℝ)^Fintype.card e.B :=
  e.format_mon _ hd (by have := e.valid.b_le; omega)

lemma format_joint :
    (Fintype.card e.MonIdx : ℝ) ≤ exp ((e.s:ℝ)^3) * (e.k:ℝ)^(3 * Fintype.card e.B) := by
  rw [← joint_card]
  exact e.format_mon _ le_rfl (by rw [joint_card]; gcongr; exact e.valid.b_le)

lemma guess_size :
    (Fintype.card e.Guess : ℝ) ≤ exp ((e.s:ℝ)^3 / 2) := by
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Int.card_Icc]
  have hr : 0 ≤ e.carryRadius := by
    unfold carryRadius; exact Int.ceil_nonneg (Real.exp_nonneg _)
  have hcast : ((e.carryRadius + 1 - -e.carryRadius).toNat : ℝ) = 2 * (e.carryRadius : ℝ) + 1 := by
    have hnn : 0 ≤ e.carryRadius + 1 - -e.carryRadius := by omega
    have hz : ((e.carryRadius + 1 - -e.carryRadius).toNat : ℤ) = e.carryRadius + 1 - -e.carryRadius :=
      Int.toNat_of_nonneg hnn
    have hR : ((e.carryRadius + 1 - -e.carryRadius).toNat : ℝ) = ((e.carryRadius + 1 - -e.carryRadius : ℤ) : ℝ) := by
      exact_mod_cast hz
    rw [hR]; push_cast; ring
  have hcr : (e.carryRadius : ℝ) ≤ exp (5 * (e.s : ℝ)) + 1 := by
    unfold carryRadius; exact (Int.ceil_lt_add_one _).le
  have h1 : (2 * (e.carryRadius : ℝ) + 1) ≤ exp (5 * (e.s : ℝ) + 2) := by
    have hexp : (3 : ℝ) ≤ exp (5 * (e.s : ℝ)) := by
      have : (5 : ℝ) ≤ 5 * (e.s : ℝ) := by linarith [e.s_ge_mil]
      have : (6 : ℝ) ≤ exp 5 := by linarith [Real.add_one_le_exp (5 : ℝ)]
      linarith [Real.exp_le_exp.mpr ‹(5 : ℝ) ≤ 5 * (e.s : ℝ)›]
    have he2 : (3 : ℝ) ≤ exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    rw [Real.exp_add]
    nlinarith
  have h2 : (((e.carryRadius + 1 - -e.carryRadius).toNat ^ Fintype.card e.B) ^ 2 : ℕ) ≤
      (exp (5 * (e.s : ℝ) + 2) ^ Fintype.card e.B) ^ 2 := by
    push_cast
    rw [hcast]
    gcongr
  refine h2.trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hb : (Fintype.card e.B : ℝ) ≤ e.s := Nat.cast_le.mpr e.valid.b_le
  have hs := e.s_ge_mil
  have hmul : (Fintype.card e.B : ℝ) * (5 * (e.s : ℝ) + 2) ≤ (e.s : ℝ) * (5 * (e.s : ℝ) + 2) :=
    mul_le_mul_of_nonneg_right hb (by positivity)
  nlinarith [sq_nonneg ((e.s : ℝ) - 100)]

lemma format_sector :
    (Fintype.card e.Sector : ℝ) ≤ exp ((e.s:ℝ)^3) *
      Fintype.card e.Idle * (e.k:ℝ)^Fintype.card e.B := by
  rw [Fintype.card_congr e.sectorEquiv, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fin]
  have aux : (e.deg:ℝ)^Fintype.card e.B ≤ _ :=
    le_trans (by gcongr; simp)
      (e.format_aux (Fintype.card e.B) (by have := e.valid.b_le; omega))
  push_cast
  refine le_trans (mul_le_mul aux (mul_le_mul_of_nonneg_left e.guess_size (by positivity))
    (by positivity) (by positivity)) ?_
  nth_rw 3 [show (e.s:ℝ)^3 = (e.s:ℝ)^3/2 + (e.s:ℝ)^3/2 by ring]
  rw [Real.exp_add]
  exact le_of_eq (by ring)

lemma format_volume :
    e.volume ≤ exp (2 * (e.s:ℝ)^3) * Fintype.card e.Idle *
      (e.k:ℝ)^(4 * Fintype.card e.B) := by
  rw [volume, Fintype.card_prod, Nat.cast_mul]
  refine le_trans (mul_le_mul e.format_sector e.format_joint (by positivity) (by positivity)) ?_
  rw [two_mul, Real.exp_add, show 4 * Fintype.card e.B = Fintype.card e.B + 3 * Fintype.card e.B by omega, pow_add]
  exact le_of_eq (by ring)

omit [Big e] in
lemma slot_pos : 0 < Fintype.card e.Slot := by
  rw [Fintype.card_congr e.slotEquiv]
  exact Fintype.card_pos

omit [Big e] in
lemma volume_pos : 0 < e.volume := by
  have := Fintype.card_pos_iff.mp e.slot_pos
  unfold volume
  exact Nat.cast_pos.mpr Fintype.card_pos

lemma bit_cap : e.volume ≤ exp ((e.k:ℝ)^2*e.ℓ) := by
  refine e.format_volume.trans ?_
  have hkb : (e.k : ℝ) ^ (4 * Fintype.card e.B) ≤ exp (4 * (Fintype.card e.B : ℝ) * (e.k : ℝ)) := by
    calc (e.k : ℝ) ^ (4 * Fintype.card e.B) ≤ (exp (e.k : ℝ)) ^ (4 * Fintype.card e.B) :=
          pow_le_pow_left₀ e.k_pos_real.le (by linarith [Real.add_one_le_exp (e.k : ℝ)]) _
      _ = exp (4 * (Fintype.card e.B : ℝ) * (e.k : ℝ)) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  calc exp (2 * (e.s:ℝ)^3) * Fintype.card e.Idle * (e.k:ℝ)^(4 * Fintype.card e.B)
      ≤ exp (2 * (e.s:ℝ)^3) * exp (e.k * e.ℓ) * exp (4 * (Fintype.card e.B : ℝ) * (e.k : ℝ)) := by
        gcongr; exact e.idle_size
    _ = exp (2 * (e.s:ℝ)^3 + e.k * e.ℓ + 4 * (Fintype.card e.B : ℝ) * (e.k : ℝ)) := by
        rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ exp ((e.k:ℝ)^2 * e.ℓ) := by
        apply Real.exp_le_exp.mpr
        have hb : (Fintype.card e.B : ℝ) ≤ e.s := Nat.cast_le.mpr e.valid.b_le
        have hs3 : (e.s : ℝ) ^ 3 ≤ e.k := (pow_le_pow_right₀ e.one_le_s' (by decide)).trans e.k_ge_s100
        have hbk : 4 * (Fintype.card e.B : ℝ) * (e.k : ℝ) ≤ 4 * (e.s : ℝ) * (e.k : ℝ) := by
          gcongr
        have hs_le_k : (e.s : ℝ) ≤ e.k := (le_self_pow₀ e.one_le_s' (by decide)).trans e.k_ge_s100
        have hk := e.k_ge_mil
        have hell := e.ellScale.2.2
        have h1 : 2 * (e.s : ℝ) ^ 3 ≤ 2 * (e.k : ℝ) * e.ℓ := by
          have : (e.k : ℝ) ≤ (e.k : ℝ) * e.ℓ := le_mul_of_one_le_right e.k_pos_real.le hell
          linarith
        have h2 : 4 * (Fintype.card e.B : ℝ) * (e.k : ℝ) ≤ 4 * (e.k : ℝ) ^ 2 := by
          nlinarith [mul_le_mul_of_nonneg_right hs_le_k e.k_pos_real.le]
        have h3 : 4 * (e.k : ℝ) ^ 2 ≤ 4 * (e.k : ℝ) ^ 2 * e.ℓ :=
          le_mul_of_one_le_right (by positivity) hell
        have h4 : 3 * (e.k : ℝ) * e.ℓ ≤ (e.k : ℝ) ^ 2 * e.ℓ / 2 := by
          have : 6 * (e.k : ℝ) ≤ (e.k : ℝ) ^ 2 := by nlinarith
          have := mul_le_mul_of_nonneg_right this e.ell_pos.le
          linarith
        have h5 : 4 * (e.k : ℝ) ^ 2 ≤ (e.k : ℝ) ^ 2 * e.ℓ / 2 := by
          have hell' : (10 : ℝ) ≤ e.ℓ := by
            have := e.ell_ge_k10
            have : (e.k : ℝ) ≤ (e.k : ℝ) ^ 10 := le_self_pow₀ e.one_le_k (by decide)
            linarith
          have := mul_le_mul_of_nonneg_left hell' (show (0 : ℝ) ≤ (e.k : ℝ) ^ 2 by positivity)
          linarith
        linarith

lemma bit_size : e.bits ≤ (e.k:ℝ)^2*e.ℓ := by
  simpa [bits] using Real.log_le_log e.volume_pos e.bit_cap

omit [Big e] in
lemma move_bits : log (Fintype.card (e.J × e.MonIdx)) ≤ e.bits := by
  apply Real.log_le_log (Nat.cast_pos.mpr Fintype.card_pos)
  rw [volume, Nat.cast_le, Fintype.card_prod e.Sector, Fintype.card_prod e.Slot,
    Fintype.card_prod, Nat.mul_assoc]
  exact Nat.le_mul_of_pos_left _ e.slot_pos

/-- The price-demonstration log bound. -/
def quota : ℝ := (e.k:ℝ)^10 * e.ℓ

lemma sectors_quota : (Fintype.card e.Sector : ℝ) ≤ exp e.quota := by
  apply le_trans (b := e.volume)
  · rw [volume, Nat.cast_le, Fintype.card_prod e.Sector]
    exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  · refine e.bit_cap.trans (Real.exp_le_exp.mpr ?_)
    unfold quota
    have h1 : (e.k : ℝ) ^ 2 ≤ (e.k : ℝ) ^ 10 := pow_le_pow_right₀ e.one_le_k (by decide)
    exact mul_le_mul_of_nonneg_right h1 e.ell_pos.le

private lemma mon_quota (X : Type) [Fintype X] {d : ℕ} (hd : d ≤ e.deg)
    (hm : Fintype.card X ≤ 3 * e.s) :
    (Fintype.card (Mon X d) : ℝ) ≤ exp e.quota := by
  refine (e.format_mon X hd hm).trans ?_
  have h1 : (e.k : ℝ) ^ Fintype.card X ≤ exp ((Fintype.card X : ℝ) * (e.k : ℝ)) := by
    calc (e.k : ℝ) ^ Fintype.card X ≤ (exp (e.k : ℝ)) ^ Fintype.card X :=
          pow_le_pow_left₀ e.k_pos_real.le (by linarith [Real.add_one_le_exp (e.k : ℝ)]) _
      _ = exp ((Fintype.card X : ℝ) * (e.k : ℝ)) := by rw [← Real.exp_nat_mul]
  calc exp ((e.s:ℝ)^3) * (e.k:ℝ)^Fintype.card X
      ≤ exp ((e.s:ℝ)^3) * exp ((Fintype.card X : ℝ) * (e.k : ℝ)) := by gcongr
    _ = exp ((e.s:ℝ)^3 + (Fintype.card X : ℝ) * (e.k : ℝ)) := (Real.exp_add ..).symm
    _ ≤ exp e.quota := by
        apply Real.exp_le_exp.mpr
        unfold quota
        have hm' : (Fintype.card X : ℝ) ≤ 3 * (e.s : ℝ) := by exact_mod_cast hm
        have hs3 : (e.s : ℝ) ^ 3 ≤ e.k := (pow_le_pow_right₀ e.one_le_s' (by decide)).trans e.k_ge_s100
        have hs_le_k : (e.s : ℝ) ≤ e.k := (le_self_pow₀ e.one_le_s' (by decide)).trans e.k_ge_s100
        have hk2 : (e.k : ℝ) ^ 2 ≤ (e.k : ℝ) ^ 10 := pow_le_pow_right₀ e.one_le_k (by decide)
        have hk := e.k_ge_mil
        have hell := e.ellScale.2.2
        have hxk : (Fintype.card X : ℝ) * (e.k : ℝ) ≤ 3 * (e.k : ℝ) ^ 2 := by
          nlinarith [mul_le_mul_of_nonneg_right hm' e.k_pos_real.le,
                     mul_le_mul_of_nonneg_right hs_le_k e.k_pos_real.le]
        have h10 : 10 * (e.k : ℝ) ^ 2 ≤ (e.k : ℝ) ^ 10 * e.ℓ := by
          have hk3 : 10 * (e.k : ℝ) ^ 2 ≤ (e.k : ℝ) ^ 3 := by nlinarith
          have hk3' : (e.k : ℝ) ^ 3 ≤ (e.k : ℝ) ^ 10 := pow_le_pow_right₀ e.one_le_k (by decide)
          have hmul : (e.k : ℝ) ^ 10 ≤ (e.k : ℝ) ^ 10 * e.ℓ := le_mul_of_one_le_right (by positivity) hell
          linarith
        nlinarith

lemma Y_quota {d} (hd : d ≤ e.deg) :
    (Fintype.card (e.Y d) : ℝ) ≤ exp e.quota :=
  e.mon_quota _ hd (by have := e.valid.b_le; omega)

lemma M_quota {d} (hd : d ≤ e.deg) :
    (Fintype.card (e.M d) : ℝ) ≤ exp e.quota :=
  e.mon_quota _ hd (by rw [mem_card]; have := e.valid.b_le; omega)

lemma quota_pos : 0 < e.quota := by
  unfold quota; have := e.k_pos_real; have := e.ell_pos; positivity

lemma degree_lt_edge : e.setup.degree < e.edge := by
  change 4 * (Fintype.card e.B + Fintype.card e.B) * e.k < 20 * Fintype.card e.B * e.k
  have hb := e.valid.b_pos
  have hk : 0 < e.k := by
    have : (0 : ℝ) < e.k := e.k_pos_real
    exact_mod_cast this
  nlinarith

omit [Big e] in
lemma edge_le_deg : e.edge ≤ e.deg := by rw [e.deg_eq]; omega

lemma threshold_le :
    e.setup.threshold e.quota ≤ (e.k:ℝ)^20*e.ℓ := by
  change (((e.s:ℝ)^3)^10)^101 * (e.quota + e.quota) ≤ (e.k:ℝ)^20*e.ℓ
  unfold quota
  have h1 : (((e.s : ℝ) ^ 3) ^ 10) ^ 101 ≤ (e.k : ℝ) ^ 4 := by
    have hpow : (((e.s : ℝ) ^ 3) ^ 10) ^ 101 = (e.s : ℝ) ^ 3030 := by
      rw [← pow_mul, ← pow_mul]
    rw [hpow]
    have h2 : (e.s : ℝ) ^ 3030 ≤ exp (3030 * (e.s : ℝ)) := by
      calc (e.s : ℝ) ^ 3030 ≤ (exp (e.s : ℝ)) ^ 3030 :=
            pow_le_pow_left₀ e.s_pos.le (by linarith [Real.add_one_le_exp (e.s : ℝ)]) _
        _ = exp (3030 * (e.s : ℝ)) := by rw [← Real.exp_nat_mul]; norm_num
    have h3 : 3030 * (e.s : ℝ) ≤ (e.s : ℝ) ^ 1000 := by
      have hs := e.s_ge_mil
      have hs2 : (e.s : ℝ) ^ 2 ≤ (e.s : ℝ) ^ 1000 := pow_le_pow_right₀ e.one_le_s' (by decide)
      nlinarith
    have h4 : (e.k : ℝ) ≤ (e.k : ℝ) ^ 4 := le_self_pow₀ e.one_le_k (by decide)
    exact h2.trans ((Real.exp_le_exp.mpr h3).trans (e.valid.k_ge.trans h4))
  have h2 : 2 * (e.k : ℝ) ^ 4 ≤ (e.k : ℝ) ^ 10 := by
    have hk := e.k_ge_mil
    have h5 : (e.k : ℝ) ^ 5 ≤ (e.k : ℝ) ^ 10 := pow_le_pow_right₀ e.one_le_k (by decide)
    have h4 : 2 * (e.k : ℝ) ^ 4 ≤ (e.k : ℝ) ^ 5 := by
      rw [pow_succ]; nlinarith [pow_nonneg e.k_pos_real.le 4]
    exact h4.trans h5
  have h3 : (((e.s : ℝ) ^ 3) ^ 10) ^ 101 * 2 ≤ (e.k : ℝ) ^ 10 := by linarith
  have hkel : 0 ≤ (e.k : ℝ) ^ 10 * e.ℓ := mul_nonneg (pow_nonneg e.k_pos_real.le 10) e.ell_pos.le
  calc (((e.s:ℝ)^3)^10)^101 * ((e.k:ℝ)^10 * e.ℓ + (e.k:ℝ)^10 * e.ℓ)
      = ((((e.s:ℝ)^3)^10)^101 * 2) * ((e.k:ℝ)^10 * e.ℓ) := by ring
    _ ≤ (e.k:ℝ)^10 * ((e.k:ℝ)^10 * e.ℓ) := mul_le_mul_of_nonneg_right h3 hkel
    _ = (e.k:ℝ)^20 * e.ℓ := by ring

/-! ## Rank losses -/

/-- Cost in rank for one set of instruction approximations. -/
def chip : ℝ := e.recipe.length * e.dust

omit [Big e] in
lemma chip_nonneg : 0 ≤ e.chip :=
  mul_nonneg (by positivity) e.dust_nonneg

lemma chips_fit :
    (e.maxDepth + 2) * (4 * e.chip) ≤ e.setup.budget := by
  change (_ + _) * (4 * (e.recipe.length * (e.rankRatio * e.volume))) ≤
    exp (-(((e.s:ℝ)^3)^12)) * Fintype.card e.Idle *
      (e.k:ℝ)^(2 * (Fintype.card e.B + Fintype.card e.B))
  rw [show 2 * (Fintype.card e.B + Fintype.card e.B) = 4 * Fintype.card e.B by omega]
  calc
    _ ≤ (e.maxDepth + 2) * (4 * (e.recipe.length * (e.rankRatio *
        (exp (2 * (e.s:ℝ)^3) * Fintype.card e.Idle * (e.k:ℝ)^(4 * Fintype.card e.B))))) := by
        have hr : 0 ≤ e.rankRatio := Real.exp_nonneg _
        have hd : 0 ≤ e.maxDepth := Real.exp_nonneg _
        gcongr
        exact e.format_volume
    _ = ((e.maxDepth + 2) * 4 * e.recipe.length * e.rankRatio * exp (2 * (e.s:ℝ)^3)) *
        Fintype.card e.Idle * (e.k:ℝ)^(4 * Fintype.card e.B) := by simp only [mul_assoc]
    _ ≤ _ := by
      gcongr
      rw [recipe_length]
      unfold Config.maxDepth Config.rankRatio
      have hs := e.s_ge_mil
      have hb : (Fintype.card e.B : ℝ) ≤ e.s := Nat.cast_le.mpr e.valid.b_le
      have hmd : exp (2 * (e.s : ℝ) ^ 2) + 2 ≤ 3 * exp (2 * (e.s : ℝ) ^ 2) := by
        have : (1 : ℝ) ≤ exp (2 * (e.s : ℝ) ^ 2) := Real.one_le_exp (by positivity)
        linarith
      have hlen : 4 * ((6 * Fintype.card e.B + 4 : ℕ) : ℝ) ≤ exp (e.s : ℝ) := by
        push_cast
        have hex : (e.s : ℝ) / 2 ≤ exp ((e.s : ℝ) / 2) := by linarith [Real.add_one_le_exp ((e.s : ℝ) / 2)]
        have hsq : ((e.s : ℝ) / 2) ^ 2 ≤ (exp ((e.s : ℝ) / 2)) ^ 2 := by gcongr
        rw [← Real.exp_nat_mul] at hsq
        have heq : ((2 : ℕ) : ℝ) * ((e.s : ℝ) / 2) = (e.s : ℝ) := by ring
        rw [heq] at hsq
        nlinarith
      have h3 : (3 : ℝ) ≤ exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      calc (exp (2 * (e.s : ℝ) ^ 2) + 2) * 4 * ((6 * Fintype.card e.B + 4 : ℕ) : ℝ) *
            exp (-((e.s : ℝ) ^ 50)) * exp (2 * (e.s : ℝ) ^ 3)
          ≤ (exp 2 * exp (2 * (e.s : ℝ) ^ 2)) * exp (e.s : ℝ) *
            exp (-((e.s : ℝ) ^ 50)) * exp (2 * (e.s : ℝ) ^ 3) := by
            have hA : (exp (2 * (e.s : ℝ) ^ 2) + 2) * (4 * ((6 * Fintype.card e.B + 4 : ℕ) : ℝ)) ≤
                (exp 2 * exp (2 * (e.s : ℝ) ^ 2)) * exp (e.s : ℝ) := by
              apply mul_le_mul (by nlinarith) hlen (by positivity) (by positivity)
            have hB : (exp (2 * (e.s : ℝ) ^ 2) + 2) * 4 * ((6 * Fintype.card e.B + 4 : ℕ) : ℝ) =
                (exp (2 * (e.s : ℝ) ^ 2) + 2) * (4 * ((6 * Fintype.card e.B + 4 : ℕ) : ℝ)) := by ring
            rw [hB]
            gcongr
        _ = exp (2 + 2 * (e.s : ℝ) ^ 2 + (e.s : ℝ) - (e.s : ℝ) ^ 50 + 2 * (e.s : ℝ) ^ 3) := by
            simp only [← Real.exp_add]; ring_nf
        _ ≤ exp (-(((e.s : ℝ) ^ 3) ^ 12)) := by
            apply Real.exp_le_exp.mpr
            have h36 : (e.s : ℝ) ^ 36 ≤ (e.s : ℝ) ^ 49 := pow_le_pow_right₀ e.one_le_s' (by decide)
            have h3' : (e.s : ℝ) ^ 3 ≤ (e.s : ℝ) ^ 36 := pow_le_pow_right₀ e.one_le_s' (by decide)
            have h2' : (e.s : ℝ) ^ 2 ≤ (e.s : ℝ) ^ 3 := pow_le_pow_right₀ e.one_le_s' (by decide)
            have h50 : (e.s : ℝ) ^ 50 = (e.s : ℝ) * (e.s : ℝ) ^ 49 := by rw [← pow_succ']
            have hpow36 : ((e.s : ℝ) ^ 3) ^ 12 = (e.s : ℝ) ^ 36 := by rw [← pow_mul]
            rw [hpow36]
            nlinarith

/-! ## Precision costs at the sample scale -/

/-- Generous log bound for samples, controls and gauges. -/
def cap : ℝ := (e.k:ℝ)^3 * e.ℓ

lemma cap_pos : 0 < e.cap := by
  unfold cap; have := e.k_pos_real; have := e.ell_pos; positivity

lemma bits_le_quota : e.bits ≤ e.quota := by
  refine e.bit_size.trans ?_
  unfold quota
  have : (e.k : ℝ) ^ 2 ≤ (e.k : ℝ) ^ 10 := pow_le_pow_right₀ e.one_le_k (by decide)
  exact mul_le_mul_of_nonneg_right this e.ell_pos.le

lemma toll_le {a : ℝ} (h : a ≤ e.cap) :
    e.toll a 1 ≤ e.quota / 10 := by
  unfold toll
  rw [joint_card]
  apply le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add h le_rfl) le_rfl) (by positivity))
  unfold deg Config.D cap padding quota
  push_cast
  have hb : (Fintype.card e.B : ℝ) ≤ e.s := Nat.cast_le.mpr e.valid.b_le
  have hs_le_k : (e.s : ℝ) ≤ e.k := (le_self_pow₀ e.one_le_s' (by decide)).trans e.k_ge_s100
  have hk := e.k_ge_mil
  have hell := e.ellScale.2.2
  have hdeg : (200 * (Fintype.card e.B : ℝ) * (e.k : ℝ)) ≤ 200 * (e.k : ℝ) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right (hb.trans hs_le_k) e.k_pos_real.le]
  have hinner : (e.k : ℝ) ^ 3 * e.ℓ + (e.ℓ + 5 * (e.s : ℝ) + 2) * 1 + 3 * (Fintype.card e.B : ℝ) * 1 ≤
      2 * (e.k : ℝ) ^ 3 * e.ℓ := by
    have h1 : (e.k : ℝ) ^ 3 * e.ℓ ≥ 100 * e.k * e.ℓ := by
      have : 100 * (e.k : ℝ) ≤ (e.k : ℝ) ^ 3 := by
        have : (e.k : ℝ) ^ 2 ≤ (e.k : ℝ) ^ 3 := pow_le_pow_right₀ e.one_le_k (by decide)
        nlinarith
      exact mul_le_mul_of_nonneg_right this e.ell_pos.le
    have h2 : e.k ≤ e.k * e.ℓ := le_mul_of_one_le_right e.k_pos_real.le hell
    nlinarith
  have hprod : (200 * (Fintype.card e.B : ℝ) * (e.k : ℝ)) *
      ((e.k : ℝ) ^ 3 * e.ℓ + (e.ℓ + 5 * (e.s : ℝ) + 2) * 1 + 3 * (Fintype.card e.B : ℝ) * 1) ≤
      (200 * (e.k : ℝ) ^ 2) * (2 * (e.k : ℝ) ^ 3 * e.ℓ) :=
    mul_le_mul hdeg hinner (by positivity) (by positivity)
  have hk5 : 4000 * (e.k : ℝ) ^ 5 ≤ (e.k : ℝ) ^ 10 := by
    have h6 : (e.k : ℝ) ^ 6 ≤ (e.k : ℝ) ^ 10 := pow_le_pow_right₀ e.one_le_k (by decide)
    have h56 : 4000 * (e.k : ℝ) ^ 5 ≤ (e.k : ℝ) ^ 6 := by
      rw [pow_succ]; nlinarith [pow_nonneg e.k_pos_real.le 5]
    exact h56.trans h6
  have hfinal : 400 * (e.k : ℝ) ^ 5 * e.ℓ ≤ (e.k : ℝ) ^ 10 * e.ℓ / 10 := by
    have := mul_le_mul_of_nonneg_right hk5 e.ell_pos.le
    linarith
  linarith [show (200 * (e.k : ℝ) ^ 2) * (2 * (e.k : ℝ) ^ 3 * e.ℓ) = 400 * (e.k : ℝ) ^ 5 * e.ℓ by ring]

lemma dye_le {a : ℝ} (h : a ≤ e.cap) :
    e.dye a ≤ e.quota := by
  have hb : e.bits ≤ e.quota / 10 := by
    refine e.bit_size.trans ?_
    unfold quota
    have hk := e.k_ge_mil
    have h3 : (e.k : ℝ) ^ 3 ≤ (e.k : ℝ) ^ 10 := pow_le_pow_right₀ e.one_le_k (by decide)
    have h2 : 10 * (e.k : ℝ) ^ 2 ≤ (e.k : ℝ) ^ 3 := by rw [pow_succ]; nlinarith [sq_nonneg (e.k : ℝ)]
    have := mul_le_mul_of_nonneg_right (h2.trans h3) e.ell_pos.le
    linarith
  unfold dye; linarith [e.toll_le h, e.quota_pos]

lemma shift_le : e.deg * (e.cap + 3) ≤ e.quota := by
  unfold deg Config.D cap quota
  push_cast
  have hb : (Fintype.card e.B : ℝ) ≤ e.s := Nat.cast_le.mpr e.valid.b_le
  have hs_le_k : (e.s : ℝ) ≤ e.k := (le_self_pow₀ e.one_le_s' (by decide)).trans e.k_ge_s100
  have hk := e.k_ge_mil
  have hell := e.ellScale.2.2
  have hdeg : (200 * (Fintype.card e.B : ℝ) * (e.k : ℝ)) ≤ 200 * (e.k : ℝ) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right (hb.trans hs_le_k) e.k_pos_real.le]
  have hcap : (e.k : ℝ) ^ 3 * e.ℓ + 3 ≤ 2 * (e.k : ℝ) ^ 3 * e.ℓ := by
    have : (3 : ℝ) ≤ (e.k : ℝ) ^ 3 := by
      have : (e.k : ℝ) ≤ (e.k : ℝ) ^ 3 := le_self_pow₀ e.one_le_k (by decide)
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hell (show (0 : ℝ) ≤ (e.k : ℝ) ^ 3 by positivity)]
  have hprod := mul_le_mul hdeg hcap (by positivity) (by positivity)
  have hk5 : 400 * (e.k : ℝ) ^ 5 ≤ (e.k : ℝ) ^ 10 := by
    have h6 : (e.k : ℝ) ^ 6 ≤ (e.k : ℝ) ^ 10 := pow_le_pow_right₀ e.one_le_k (by decide)
    have h56 : 400 * (e.k : ℝ) ^ 5 ≤ (e.k : ℝ) ^ 6 := by
      rw [pow_succ]; nlinarith [pow_nonneg e.k_pos_real.le 5]
    exact h56.trans h6
  have := mul_le_mul_of_nonneg_right hk5 e.ell_pos.le
  linarith [show (200 * (e.k : ℝ) ^ 2) * (2 * (e.k : ℝ) ^ 3 * e.ℓ) = 400 * (e.k : ℝ) ^ 5 * e.ℓ by ring]

lemma gas_le {a : ℝ} (h : e.quota ≤ a) : e.gas a ≤ (e.s:ℝ)^2 * a := by
  unfold gas
  rw [recipe_length]
  push_cast
  have hq : 2 ≤ e.quota := by
    unfold quota
    have hk := e.k_ge_mil
    have h1 : (e.k : ℝ) ≤ (e.k : ℝ) ^ 10 := le_self_pow₀ e.one_le_k (by decide)
    have h2 : (e.k : ℝ) ^ 10 ≤ (e.k : ℝ) ^ 10 * e.ℓ := le_mul_of_one_le_right (by positivity) e.ellScale.2.2
    linarith
  have ha2 : 2 ≤ a := hq.trans h
  have hbits : e.bits ≤ a := e.bits_le_quota.trans h
  have hb : (Fintype.card e.B : ℝ) ≤ e.s := Nat.cast_le.mpr e.valid.b_le
  have hs := e.s_ge_mil
  have hlen : 3 * (6 * (Fintype.card e.B : ℝ) + 4) ≤ (e.s : ℝ) ^ 2 := by nlinarith
  have hsum : a + e.bits + 2 ≤ 3 * a := by linarith
  calc (6 * (Fintype.card e.B : ℝ) + 4) * (a + e.bits + 2)
      ≤ (6 * (Fintype.card e.B : ℝ) + 4) * (3 * a) := by gcongr
    _ = (3 * (6 * (Fintype.card e.B : ℝ) + 4)) * a := by ring
    _ ≤ (e.s : ℝ) ^ 2 * a := by gcongr

lemma toll_to_quota {a : ℝ} (h : a ≤ e.cap) : e.toll a 1 ≤ e.quota :=
  (e.toll_le h).trans (by linarith [e.quota_pos])

lemma ell_le_cap : e.ℓ ≤ e.cap := by
  unfold cap
  exact le_mul_of_one_le_left e.ell_pos.le (one_le_pow₀ e.one_le_k)

lemma s_le_ell : 10*(e.s:ℝ) ≤ e.ℓ := by
  have hs := e.s_ge_mil
  have hsk : (e.s : ℝ) ≤ e.k := (le_self_pow₀ e.one_le_s' (by decide)).trans e.k_ge_s100
  have hk2 : 10 * (e.k : ℝ) ≤ (e.k : ℝ) ^ 10 := by
    have hk := e.k_ge_mil
    have h2 : (e.k : ℝ) ^ 2 ≤ (e.k : ℝ) ^ 10 := pow_le_pow_right₀ e.one_le_k (by decide)
    nlinarith
  linarith [e.ell_ge_k10]

lemma quota_le_goodPrec : e.quota ≤ e.goodPrec := by
  unfold quota Config.goodPrec
  have : (e.k : ℝ) ^ 10 ≤ (e.k : ℝ) ^ 1000 := pow_le_pow_right₀ e.one_le_k (by decide)
  exact mul_le_mul_of_nonneg_right this e.ell_pos.le

lemma Machine.Small.opBound {e : Layout} [Big e]
    {K : Type} [NormedField K] {m : e.Machine K} {a : ℝ}
    (h : m.Small e.cap a) (ha : e.quota ≤ a) :
    m.OpBound a :=
  h.ops fee_one e.cap_pos.le ((e.toll_to_quota le_rfl).trans ha) le_rfl

/-! ## Terminal compilation -/

private lemma alphabet_cost :
    log ((Fintype.card (e.Tile (7*e.frameBound)) ^ e.recipe.length : ℕ) : ℝ)^4 ≤ log e.k := by
  rw [recipe_length]
  have h := e.card_tile (r := 7 * e.frameBound) (by unfold Config.frameBound; positivity)
  by_cases hcard : Fintype.card (e.Tile (7 * e.frameBound)) = 0
  · simp [hcard]
    exact Real.log_natCast_nonneg _
  have hpos : (0 : ℝ) < Fintype.card (e.Tile (7 * e.frameBound)) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
  have hlog : log ((Fintype.card (e.Tile (7 * e.frameBound)) ^ (6 * Fintype.card e.B + 4) : ℕ) : ℝ) ≤
      ((6 * Fintype.card e.B + 4 : ℕ) : ℝ) *
        (((Fintype.card e.B : ℝ)^2 + Fintype.card e.B) * (7 * e.frameBound + 5) + (5 * e.s + 5)) := by
    rw [Nat.cast_pow, Real.log_pow]
    gcongr
    have := Real.log_le_log hpos h
    rwa [Real.log_exp] at this
  have hlog_nn : 0 ≤ log ((Fintype.card (e.Tile (7 * e.frameBound)) ^ (6 * Fintype.card e.B + 4) : ℕ) : ℝ) :=
    Real.log_natCast_nonneg _
  have hb : (Fintype.card e.B : ℝ) ≤ e.s := Nat.cast_le.mpr e.valid.b_le
  have hs := e.s_ge_mil
  have hbound : ((6 * Fintype.card e.B + 4 : ℕ) : ℝ) *
      (((Fintype.card e.B : ℝ)^2 + Fintype.card e.B) * (7 * e.frameBound + 5) + (5 * e.s + 5)) ≤
      (e.s : ℝ) ^ 250 := by
    unfold Config.frameBound
    push_cast
    have h1 : 6 * (Fintype.card e.B : ℝ) + 4 ≤ 10 * (e.s : ℝ) := by linarith
    have h2 : (Fintype.card e.B : ℝ) ^ 2 + (Fintype.card e.B : ℝ) ≤ 2 * (e.s : ℝ) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card e.B)]
    have h3 : 7 * (e.s : ℝ) ^ 200 + 5 ≤ 8 * (e.s : ℝ) ^ 200 := by
      have : (e.s : ℝ) ≤ (e.s : ℝ) ^ 200 := le_self_pow₀ e.one_le_s' (by decide)
      linarith
    have h4 : 5 * (e.s : ℝ) + 5 ≤ (e.s : ℝ) ^ 202 := by
      have : (e.s : ℝ) ^ 2 ≤ (e.s : ℝ) ^ 202 := pow_le_pow_right₀ e.one_le_s' (by decide)
      nlinarith
    have h5 : (2 * (e.s : ℝ) ^ 2) * (8 * (e.s : ℝ) ^ 200) + (e.s : ℝ) ^ 202 = 17 * (e.s : ℝ) ^ 202 := by ring
    have h6 : (10 * (e.s : ℝ)) * (17 * (e.s : ℝ) ^ 202) = 170 * (e.s : ℝ) ^ 203 := by ring
    have h7 : 170 * (e.s : ℝ) ^ 203 ≤ (e.s : ℝ) ^ 250 := by
      have h204 : (e.s : ℝ) ^ 204 ≤ (e.s : ℝ) ^ 250 := pow_le_pow_right₀ e.one_le_s' (by decide)
      have h203 : 170 * (e.s : ℝ) ^ 203 ≤ (e.s : ℝ) ^ 204 := by
        rw [pow_succ]; nlinarith [pow_nonneg e.s_pos.le 203]
      exact h203.trans h204
    have hinner : ((Fintype.card e.B : ℝ) ^ 2 + (Fintype.card e.B : ℝ)) * (7 * (e.s : ℝ) ^ 200 + 5) +
        (5 * (e.s : ℝ) + 5) ≤ 17 * (e.s : ℝ) ^ 202 := by
      have hm := mul_le_mul h2 h3 (by positivity) (by positivity)
      linarith
    have hmul := mul_le_mul h1 hinner (by positivity) (by positivity)
    linarith
  have hklog : (e.s : ℝ) ^ 1000 ≤ log e.k := by
    have := Real.log_le_log (Real.exp_pos _) e.valid.k_ge
    rwa [Real.log_exp] at this
  calc log ((Fintype.card (e.Tile (7 * e.frameBound)) ^ (6 * Fintype.card e.B + 4) : ℕ) : ℝ) ^ 4
      ≤ ((e.s : ℝ) ^ 250) ^ 4 := pow_le_pow_left₀ hlog_nn (hlog.trans hbound) 4
    _ = (e.s : ℝ) ^ 1000 := by rw [← pow_mul]
    _ ≤ log e.k := hklog

private lemma degree_cost :
    ((e.recipe.length * e.deg : ℕ) : ℝ) ≤ exp ((e.s:ℝ)^3) * e.k := by
  rw [recipe_length]
  unfold deg Config.D
  push_cast
  have hb : (Fintype.card e.B : ℝ) ≤ e.s := Nat.cast_le.mpr e.valid.b_le
  have hs := e.s_ge_mil
  have h1 : (6 * (Fintype.card e.B : ℝ) + 4) * (200 * (Fintype.card e.B : ℝ)) ≤ (e.s : ℝ) ^ 3 := by
    have hA : 6 * (Fintype.card e.B : ℝ) + 4 ≤ 10 * (e.s : ℝ) := by linarith
    have hB : 200 * (Fintype.card e.B : ℝ) ≤ 200 * (e.s : ℝ) := by linarith
    have hm := mul_le_mul hA hB (by positivity) (by positivity)
    nlinarith [sq_nonneg ((e.s : ℝ) - 1000)]
  have h2 : (e.s : ℝ) ^ 3 ≤ exp ((e.s : ℝ) ^ 3) := by linarith [Real.add_one_le_exp ((e.s : ℝ) ^ 3)]
  calc (6 * (Fintype.card e.B : ℝ) + 4) * (200 * (Fintype.card e.B : ℝ) * (e.k : ℝ))
      = ((6 * (Fintype.card e.B : ℝ) + 4) * (200 * (Fintype.card e.B : ℝ))) * (e.k : ℝ) := by ring
    _ ≤ exp ((e.s : ℝ) ^ 3) * (e.k : ℝ) := mul_le_mul_of_nonneg_right (h1.trans h2) e.k_pos_real.le

private lemma plane_cost :
    e.planeCount * (e.k:ℝ)^(Fintype.card e.B - 1) ≤
      exp (((Fintype.card e.B : ℝ) - ((e.s:ℝ)^3)⁻¹) * log e.k) := by
  have hk : 0 < (e.k:ℝ) := e.k_pos_real
  have hk' : 0 ≤ log e.k := Real.log_natCast_nonneg _
  rw [Config.planeCount, ← Real.rpow_natCast, ← Real.rpow_add hk,
    Real.rpow_def_of_pos hk, mul_comm (log _), Nat.cast_sub e.valid.b_pos]
  gcongr
  have hs := e.s_ge_mil
  have hpow : (e.s : ℝ) ≤ (e.s : ℝ) ^ 3 := le_self_pow₀ e.one_le_s' (by decide)
  have hinv : ((e.s : ℝ) ^ 3)⁻¹ ≤ (e.s : ℝ)⁻¹ := inv_anti₀ e.s_pos hpow
  linarith

/-- Exact localized down criterion. -/
lemma down_terminal {e : Layout} [Big e] (G : Strategy e.setup)
    {w : e.WorldData} {f : Net w e.frameBound} {m : e.Machine ℂ}
    (hm : f.Local m)
    (l : Lifts m e.frameBound)
    {g : e.B → ℂ} (hg : g ≠ 0) {vals : Finset ℂ}
    (hv : (vals.card : ℝ) ≤ e.planeCount)
    (hc : ∀ i, g ⬝ᵥ l.point (w.P false) i ∈ vals)
    {t r} (ht : t ≤ 1) (hr : r ≤ e.setup.budget) :
    Down G t r m.full := by
  obtain ⟨_,hd,hsize,h⟩ := f.flat_expands l hm
  obtain ⟨_,h',hd',he⟩ := expands_rectified h hd
  refine Down.unwear (g := f.flat false) (g' := f.flat false) ?_
  exact G.terminal_of_expands h' e.format_sector (e.format_Y e.edge_le_deg)
    (e.format_Y le_rfl) hd' e.degree_cost
    (by rw [he,hsize]; exact e.alphabet_cost)
    (Compiler.Samples.covered_of_hyperplanes g hg vals hv (fun s => hc s.1.tag))
    (Nat.sub_le ..) e.plane_cost ht hr

end OAI.NumberTheory.Transcendence.Mobile.Layout

end
end
end
