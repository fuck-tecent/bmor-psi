import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcFoldComposition.Fold.Encoding
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part029SlotDefs
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcFoldSmallMasks.Fold.SmallMasks
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcScaleParameters.Bounds
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part092ExpansionMain
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part043Slot

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Fold/ElementaryMove.lean
Changes: adjusted module headers, reused verified libraries, and exported a Goldbach entry.
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Fold.Pad
open ABC.Transport ABC.Decoder
open Hermite Real

variable {p : Params} {P : PacketSys (G p.s ℤ)} {L : ℝ}
  {σ : ℝ} {m ν : ℕ}

 
def cost (m ν : ℕ) (t : ℤ) : ℝ := 10 * m * ν * log (2 + m + |(t : ℝ)|)

 
def shift (t : ℤ) : p.Label → ℤ
  | none => t
  | some ℓ => t % (ℓ.val ^ p.s : ℕ)

 
structure Affordable (p : Params) (m ν : ℕ) : Prop where
  small : (m : ℝ) ≤ exp (p.X ^ 2)
  budget (t : ℤ) (ℓ : p.primes) : cost m ν (shift t (some ℓ)) ≤ p.q * p.X ^ 570

private lemma s_le_X (p : Params) : (p.s : ℝ) ≤ p.X := p.s_le_k.trans p.k_le_X

private lemma small_constant (p : Params) {c : ℝ} (h : c ≤ 10 ^ 10) : c ≤ p.X :=
  (h.trans p.s_lo).trans (s_le_X p)

private lemma X_pow (p : Params) {a b : ℕ} (h : a ≤ b) : p.X ^ a ≤ p.X ^ b :=
  pow_le_pow_right₀ p.one_le_X h

private lemma X_nonneg_pow (p : Params) (a : ℕ) : 0 ≤ p.X ^ a := pow_nonneg p.X_pos.le a

private lemma X_pow_le_exp_sq (p : Params) (a : ℕ) (ha : (a : ℝ) ≤ p.X) :
    p.X ^ a ≤ exp (p.X ^ 2) := by
  apply (log_le_iff_le_exp (pow_pos p.X_pos a)).mp
  rw [log_pow]
  calc
    _ ≤ (a : ℝ) * p.X := mul_le_mul_of_nonneg_left (log_le_self p.X_pos.le) (Nat.cast_nonneg a)
    _ ≤ p.X * p.X := mul_le_mul_of_nonneg_right ha p.X_pos.le
    _ = p.X ^ 2 := by rw [pow_two]

set_option maxRecDepth 8192 in
private lemma exp_sq_bound (p : Params) : 4 * exp (p.X ^ 2) ≤ exp (p.X ^ 3) := by
  have hlog : log 4 ≤ p.X ^ 2 :=
    ((log_le_self (by norm_num : (0 : ℝ) ≤ 4)).trans
      (small_constant p (by norm_num))).trans (le_self_pow₀ p.one_le_X (by decide))
  have h2 : 2 * p.X ^ 2 ≤ p.X ^ 3 := by
    rw [pow_succ' p.X 2]
    exact mul_le_mul_of_nonneg_right (small_constant p (by norm_num : (2 : ℝ) ≤ 10 ^ 10)) (X_nonneg_pow p 2)
  rw [← exp_log (by norm_num : (0 : ℝ) < 4), ← exp_add]
  exact exp_le_exp.mpr ((add_le_add hlog le_rfl).trans (by linarith only [h2]))

set_option maxRecDepth 8192 in
lemma affordable (hσ : 1 / p.X ^ 510 ≤ σ) (hm : (m : ℝ) ≤ 12 * (p.s : ℝ) ^ 2 / σ ^ 2)
    (hν : (ν : ℝ) ≤ σ * p.q) : Affordable p m ν := by
  have hσp : 0 < σ := (one_div_pos.mpr (pow_pos p.X_pos 510)).trans_le hσ
  have hInv : 1 / σ ≤ p.X ^ 510 := by
    have h := one_div_le_one_div_of_le (one_div_pos.mpr (pow_pos p.X_pos 510)) hσ
    simpa only [one_div_one_div] using h
  have hS : 12 * (p.s : ℝ) ^ 2 ≤ p.X ^ 3 := by
    rw [pow_succ' p.X 2]
    exact mul_le_mul (small_constant p (by norm_num : (12 : ℝ) ≤ 10 ^ 10))
      (pow_le_pow_left₀ p.s_pos.le (s_le_X p) 2) (pow_nonneg p.s_pos.le 2) p.X_pos.le
  have hM : (m : ℝ) ≤ p.X ^ 1023 := by
    calc
      _ ≤ 12 * (p.s : ℝ) ^ 2 / σ ^ 2 := hm
      _ = (12 * (p.s : ℝ) ^ 2) * (1 / σ) ^ 2 := by rw [div_pow, one_pow, mul_one_div]
      _ ≤ p.X ^ 3 * (p.X ^ 510) ^ 2 :=
        mul_le_mul hS (pow_le_pow_left₀ (one_div_pos.mpr hσp).le hInv 2)
          (pow_nonneg (one_div_pos.mpr hσp).le 2) (X_nonneg_pow p 3)
      _ = p.X ^ 1023 := by rw [← pow_mul, ← pow_add]
  have small : (m : ℝ) ≤ exp (p.X ^ 2) :=
    hM.trans (X_pow_le_exp_sq p 1023 (small_constant p (by norm_num)))
  have hMN : (m : ℝ) * ν ≤ p.q * p.X ^ 513 := by
    calc
      _ ≤ (12 * (p.s : ℝ)^2 / σ^2) * (σ * p.q) :=
        mul_le_mul hm hν (Nat.cast_nonneg _) (by positivity)
      _ = (p.q : ℝ) * ((12 * (p.s : ℝ)^2) * (1 / σ)) := by
        field_simp [hσp.ne']
      _ ≤ (p.q : ℝ) * (p.X ^ 3 * p.X ^ 510) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hS hInv (one_div_pos.mpr hσp).le (X_nonneg_pow p 3)) p.q_pos.le
      _ = p.q * p.X ^ 513 := by rw [← pow_add]
  refine ⟨small, fun t ℓ => ?_⟩
  have hShift : |(shift t (some ℓ) : ℝ)| ≤ exp (p.X ^ 2) := p.small_mod ℓ t
  have hArg : 0 < 2 + (m : ℝ) + |(shift t (some ℓ) : ℝ)| := by positivity
  have hLog : log (2 + (m : ℝ) + |(shift t (some ℓ) : ℝ)|) ≤ p.X ^ 3 := by
    apply (log_le_iff_le_exp hArg).mpr
    have hExp : 1 ≤ exp (p.X ^ 2) := Real.one_le_exp (X_nonneg_pow p 2)
    refine le_trans ?_ (exp_sq_bound p)
    linarith only [hExp, small, hShift]
  have hLog0 : 0 ≤ log (2 + (m : ℝ) + |(shift t (some ℓ) : ℝ)|) := by
    apply Real.log_nonneg
    linarith only [Nat.cast_nonneg (α := ℝ) m, abs_nonneg (shift t (some ℓ) : ℝ)]
  unfold cost
  calc
    _ = 10 * ((m : ℝ) * ν * log (2 + m + |(shift t (some ℓ) : ℝ)|)) := by ring
    _ ≤ 10 * ((p.q * p.X ^ 513) * p.X ^ 3) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hMN hLog hLog0 (mul_nonneg p.q_pos.le (X_nonneg_pow p 513))) (by norm_num)
    _ = (p.q : ℝ) * (10 * p.X ^ 516) := by
      rw [show (516 : ℕ) = 513 + 3 from rfl, pow_add]; ring
    _ ≤ (p.q : ℝ) * (p.X * p.X ^ 516) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (small_constant p (by norm_num : (10 : ℝ) ≤ 10 ^ 10))
        (X_nonneg_pow p 516)) p.q_pos.le
    _ ≤ p.q * p.X ^ 570 := by
      rw [← pow_succ' p.X 516]
      exact mul_le_mul_of_nonneg_left (X_pow p (by decide)) p.q_pos.le

lemma shift_zero (i : p.Label) : shift 0 i = 0 := by cases i <;> simp [shift]

lemma shift_red (t : ℤ) (ℓ : p.primes) :
    (shift t (some ℓ) : ZMod ℓ) = t := by
  
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mpr
  exact dvd_trans (b := ((ℓ.val ^ p.s : ℕ) : ℤ))
    (by exact_mod_cast dvd_pow_self ℓ.val (NeZero.ne p.s))
    (by unfold shift; exact Int.dvd_self_sub_emod ..)

 
def node (g : G p.s ℤ) (k : Fin p.s) (t : ℤ) (j : Slot m ν) (i : p.Label) :
    G p.s ℤ :=
  rep g i * simple k (shift t i + j.1.val)

set_option maxRecDepth 8192 in
lemma fits_node (A : Affordable p m ν) (g : G p.s ℤ) (k : Fin p.s) (t : ℤ) (j : Slot m ν) :
    FitsLabel (node g k t j) := by
  intro ℓ
  refine ⟨?_, ?_⟩
  · unfold node
    have hj : (j.1.val : ℝ) ≤ exp (p.X ^ 2) :=
      (Nat.cast_le.mpr j.1.isLt.le).trans A.small
    have ht : |(shift t (some ℓ) : ℝ)| ≤ exp (p.X ^ 2) := p.small_mod ..
    have sx := p.s_le_k.trans p.k_le_X
    have bound : |((shift t (some ℓ) + (j.1.val : ℤ) : ℤ) : ℝ)| ≤ exp (p.X ^ 3) := by
      push_cast
      refine (abs_add_le ..).trans ?_
      refine le_trans ?_ (exp_sq_bound p)
      rw [abs_of_nonneg (show (0 : ℝ) ≤ (j.1.val : ℝ) from Nat.cast_nonneg _)]
      linarith only [hj, ht, exp_pos (p.X ^ 2)]
    refine ((p.tiny_reduce ℓ g).mul (Tiny.simple k (pow_nonneg p.X_pos.le _) bound)).mono ?_
    calc
      _ ≤ 3 * p.X ^ 3 := by
        have hX3 : p.X ≤ p.X ^ (3 : ℕ) := le_self_pow₀ p.one_le_X (by decide)
        linarith only [sx, hX3, X_pow p (by decide : 2 ≤ 3)]
      _ ≤ p.X * p.X ^ 3 :=
        mul_le_mul_of_nonneg_right (small_constant p (by norm_num : (3 : ℝ) ≤ 10 ^ 10))
          (X_nonneg_pow p 3)
      _ = p.X ^ 4 := (pow_succ' p.X 3).symm
      _ ≤ p.X ^ 10 := X_pow p (by decide)
  · simp only [node, shift, rep, map_mul, reduceHom_reduce, reduceHom_simple, Int.cast_add,
      ZMod.intCast_mod]

variable (b : Pad p P L) (str : P.Strong p.σ.a p.q)
  (fit : Fits p.s p.σ.a σ p.q m ν) (A : Affordable p m ν)
include str fit A


 
lemma raw (g : G p.s ℤ) (k : Fin p.s) (t : ℤ) :
    FamilyTrip P Subtype.val
      (fun i (j : Slot m ν) => node g k 0 j i)
      (fun i j => node g k t j i)
      (labelCost (cost m ν t) (p.q * p.X ^ 570)) (10 * (p.s : ℝ) ^ 3 * σ / p.σ.a) := by
  refine ⟨fun i => matrix (shift t i), fun i => ?_, fun ℓ => ?_⟩
  · simp only [node, shift_zero, zero_add]
    refine (fit.good P str k (rep g i) _).mono ?_ le_rfl
    cases i with
    | none => exact le_rfl
    | some ℓ => exact A.budget t ℓ
  · simp only [red, matrix_map]
    simp only [Int.coe_castRingHom, shift_red]
    rfl

 
set_option maxRecDepth 8192 in
lemma padded (g : G p.s ℤ) (k : Fin p.s) (t : ℤ) :
    FamilyTrip P Subtype.val
      (fun i (jb : Slot m ν × b.I) => b.enc i (node g k 0 jb.1 none) jb.2)
      (fun i jb => b.enc i (node g k t jb.1 none) jb.2)
      (labelCost (cost m ν t) (p.q * p.X ^ 600)) ((10 * (p.s : ℝ) ^ 3 * σ / p.σ.a) + 1 / p.X ^ 40) := by
  let dst (t : ℤ) (i : p.Label) (jb : Slot m ν × b.I) := b.mask jb.2 * node g k t jb.1 i
  have along : FamilyTrip P Subtype.val (dst 0) (dst t)
      (labelCost (cost m ν t) (p.q * p.X ^ 570)) (10 * (p.s : ℝ) ^ 3 * σ / p.σ.a) :=
    .batch_right fun v =>
      (raw str fit A g k t).leftTranslate (fun _ => b.mask v)
  refine FamilyTrip.mono
    (.trans (.batch fun j => b.of_enc (fits_node A g k 0 j))
      (along.trans (.batch fun j => b.to_enc (fits_node A g k t j))))
    ?_ ?_
  · rintro (_ | ℓ)
    · simp
    · simp only [Pi.add_apply, labelCost_some]
      have h := mul_le_mul_of_nonneg_left (X_pow p (by decide : 200 ≤ 570)) p.q_pos.le
      calc
        _ ≤ (3 : ℝ) * ((p.q : ℝ) * p.X ^ 570) := by linarith only [h]
        _ ≤ p.X * ((p.q : ℝ) * p.X ^ 570) :=
          mul_le_mul_of_nonneg_right (small_constant p (by norm_num))
            (mul_nonneg p.q_pos.le (X_nonneg_pow p 570))
        _ = p.q * p.X ^ 571 := by rw [pow_succ' p.X 570]; ring
        _ ≤ p.q * p.X ^ 600 := mul_le_mul_of_nonneg_left (X_pow p (by decide)) p.q_pos.le
  · 
    have h : 2 * (1 / p.X ^ 50) ≤ 1 / p.X ^ 40 := by
      rw [mul_one_div, div_le_div_iff₀ (pow_pos p.X_pos _) (pow_pos p.X_pos _), one_mul]
      calc
        _ ≤ p.X * p.X ^ 40 :=
          mul_le_mul_of_nonneg_right (small_constant p (by norm_num : (2 : ℝ) ≤ 10 ^ 10))
            (X_nonneg_pow p 40)
        _ = p.X ^ 41 := (pow_succ' p.X 40).symm
        _ ≤ p.X ^ 50 := X_pow p (by decide)
    linarith only [h]

lemma move (k : Fin p.s) (g : G p.s ℤ) (t : ℤ) :
    b.routing.ride
      (fun j : Slot m ν => g * simple k (j.1.val : ℤ))
      (fun j => g * simple k (t + j.1.val))
      (labelCost (cost m ν t) (p.q * p.X ^ 600)) ((10 * (p.s : ℝ) ^ 3 * σ / p.σ.a) + 1 / p.X ^ 40) := by
  have hx := p.X_pos
  refine ⟨Ride.mono ⟨⟨_, fit.good P str k g t⟩, ⟨matrix (-t), ?_⟩⟩
    le_rfl (le_add_of_nonneg_right (by positivity)), ?_, ?_⟩
  · simpa only [mul_assoc, ← simple_add, add_neg_cancel_left, Int.cast_neg, abs_neg]
      using fit.good P str k (g * simple k t) (-t)
  · intro u
    unfold encode
    simpa only [node, rep, shift, zero_add, mul_assoc]
      using padded b str fit A (u * g) k t
  · intro u
    unfold encode
    simpa only [node, rep, shift, zero_add, cost, mul_assoc, ← simple_add, add_neg_cancel_left, Int.cast_neg, abs_neg]
      using padded b str fit A (u * g * simple k t) k (-t)

omit fit A

 
set_option maxRecDepth 8192 in
theorem canMove : CanMove p b.routing := by
  intro σ hσ hσ'
  have hs : 2 ≤ p.s := by exact_mod_cast (le_trans (by norm_num) p.s_lo : (2 : ℝ) ≤ p.s)
  have ha : 0 < p.σ.a ∧ p.σ.a ≤ 1 / 4 := by
    change 0 < 1 / (p.s : ℝ) ^ 7 ∧ 1 / (p.s : ℝ) ^ 7 ≤ 1 / 4
    refine ⟨one_div_pos.mpr (pow_pos p.s_pos 7), ?_⟩
    apply one_div_le_one_div_of_le (by norm_num)
    exact ((by norm_num : (4 : ℝ) ≤ 10 ^ 10).trans p.s_lo).trans
      (le_self_pow₀ p.one_le_s (by decide))
  have hq : (p.s : ℝ) ^ 3 ≤ σ * p.q := by
    have q_large : p.X ^ 513 ≤ (p.q : ℝ) := by
      refine (X_pow p (by decide : 513 ≤ 3000)).trans ?_
      rw [← show (1000 : ℕ) * 3 = 3000 by decide, pow_mul, ← p.H_eq]
      exact p.q_lo
    calc
      _ ≤ p.X ^ 3 := pow_le_pow_left₀ p.s_pos.le (s_le_X p) 3
      _ = p.X ^ 513 / p.X ^ 510 := by
        apply (eq_div_iff (pow_pos p.X_pos 510).ne').mpr
        rw [← pow_add]
      _ = (1 / p.X ^ 510) * p.X ^ 513 := by ring
      _ ≤ _ := mul_le_mul hσ q_large (X_nonneg_pow p 513)
        ((one_div_pos.mpr (pow_pos p.X_pos 510)).trans_le hσ).le
  have hσ₀ := lt_of_lt_of_le (one_div_pos.mpr (pow_pos p.X_pos _)) hσ
  obtain ⟨m, ν, mp, νp, hm, fit⟩ := choose_parameters hs ha.1 ha.2 hσ₀ hσ' hq
  exact ⟨m, ν, mp, νp, hm, fit.many, b.move str fit (affordable hσ hm fit.many)⟩

end OAI.NumberTheory.ABC.Effective.Fold.Pad
