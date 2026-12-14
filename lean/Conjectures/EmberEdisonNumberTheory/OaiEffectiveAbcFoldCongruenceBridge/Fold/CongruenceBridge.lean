import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcFoldSmallMasks.Fold.Padding
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part029SlotDefs
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcFoldCongruenceBridge.Fold.IntegralWord
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcFoldSmallMasks.Fold.SmallMasks
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcFoldCongruenceBridge.Fold.HermiteBridge
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcScaleParameters.Bounds
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part078BoxMain
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part062Shuttle
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part043Slot

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Fold/CongruenceBridge.lean
Changes: adjusted module headers, reused verified libraries, and exported a Goldbach entry.
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport
open scoped Pointwise
open Real (exp log)
open BoxAux Hermite

 

section

variable {M I J : Type} [Fintype I] [Fintype J] {h e d : ℝ}

set_option maxRecDepth 8192 in
private lemma match_mono {x y : I → M} (m : Match x y e) (he : e ≤ d) :
    Match x y d :=
  m.imp fun _ hi => hi.trans (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _))

set_option maxRecDepth 8192 in
private lemma match_batch {x y : I × J → M}
    (m : ∀ j, Match (fun i => x (i, j)) (fun i => y (i, j)) e) :
    Match x y e := by
  choose π hπ using m
  let f := Equiv.prodCongrLeft π
  refine ⟨f, ?_⟩
  let E : {a // x a ≠ y (f a)} ≃ Σ j, {i // x (i, j) ≠ y (π j i, j)} :=
    ⟨fun ⟨⟨i, j⟩, hj⟩ => ⟨j, i, hj⟩, fun ⟨j, i, hj⟩ => ⟨(i, j), hj⟩,
     fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr E, Nat.card_sigma, Nat.cast_sum]
  refine (Finset.sum_le_sum (fun j _ => hπ j)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod,
    Nat.cast_mul, mul_comm, mul_assoc]

 
set_option maxRecDepth 8192 in
private lemma word [Monoid M] {P : PacketSys M} {ℓ : ℕ}
    {S : Set M} {g : I → M} {z : M} {n : ℕ}
    (move : ∀ a ∈ S, Match g (fun i => g i * a) d ∧ IdTrip P ℓ g (fun i => g i * a) h e)
    (hz : z ∈ S ^ n) :
    IdTrip P ℓ g (fun i => g i * z) (n * h) (n * (e + 2 * d)) := by
  induction n generalizing z with
  | zero =>
    rw [pow_zero, Set.mem_one] at hz
    simpa [hz] using IdTrip.refl P ℓ g
  | succ n ih =>
    rw [pow_succ'] at hz
    obtain ⟨a, ha, b, hb, rfl⟩ := hz
    obtain ⟨m, trip⟩ := move a ha
    
    simp only [← mul_assoc]
    refine (trip.trans (IdTrip.rematch (· * b) m.symm (ih hb))).mono ?_ ?_ <;>
      rw [Nat.cast_succ] <;> exact le_of_eq (by ring)

end

 

section

variable {p : Params} {L : ℝ} {m ν : ℕ}


set_option maxRecDepth 8192 in
private lemma sx (p : Params) : (p.s : ℝ) ≤ p.X := p.s_le_k.trans p.k_le_X

set_option maxRecDepth 8192 in
private lemma large (p : Params) {a : ℝ} (h : a ≤ 10 ^ 10) : a ≤ p.X :=
  (h.trans p.s_lo).trans (sx p)

set_option maxRecDepth 8192 in
private lemma XP (p : Params) {i j : ℕ} (h : i ≤ j) : p.X ^ i ≤ p.X ^ j :=
  pow_le_pow_right₀ p.one_le_X h

set_option maxRecDepth 8192 in
private lemma X0 (p : Params) (i : ℕ) : 0 ≤ p.X ^ i := pow_nonneg p.X_pos.le i

set_option maxRecDepth 8192 in
private lemma q_lo_X (p : Params) : p.X ^ 3000 ≤ (p.q : ℝ) := by
  rw [← show (1000 : ℕ) * 3 = 3000 from rfl, pow_mul, ← p.H_eq]
  exact p.q_lo

set_option maxRecDepth 8192 in
private lemma q_hi_X (p : Params) : (p.q : ℝ) ≤ p.X ^ 4000 := by
  rw [← show (1000 : ℕ) * 4 = 4000 from rfl, pow_mul, ← p.H_eq]
  exact p.q_hi

set_option maxRecDepth 8192 in
private lemma cS (p : Params) {c : ℝ} {i : ℕ} (hc : c ≤ p.s)
    (hi : i + 1 ≤ 300) : c * (p.s : ℝ) ^ i ≤ p.X := by
  calc
    _ ≤ (p.s : ℝ) * (p.s : ℝ) ^ i :=
      mul_le_mul_of_nonneg_right hc (pow_nonneg p.s_pos.le i)
    _ = (p.s : ℝ) ^ (i + 1) := (pow_succ' _ _).symm
    _ ≤ p.k := (pow_le_pow_right₀ p.one_le_s hi).trans p.s_pow
    _ ≤ p.X := p.k_le_X

set_option maxRecDepth 8192 in
private lemma cX (p : Params) {c : ℝ} {i : ℕ} (hc : c ≤ p.X) :
    c * p.X ^ i ≤ p.X ^ (i + 1) := by
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right hc (X0 p i)

set_option maxRecDepth 8192 in
private lemma small_log (p : Params) {a : ℝ} (ha : 0 < a) {i : ℕ}
    (hle : a ≤ p.X ^ i) (hi : (i : ℝ) ≤ p.X) : log a ≤ p.X ^ 2 := by
  calc
    _ ≤ log (p.X ^ i) := Real.log_le_log ha hle
    _ = (i : ℝ) * log p.X := Real.log_pow _ _
    _ ≤ (i : ℝ) * p.X := mul_le_mul_of_nonneg_left (Real.log_le_self p.X_pos.le) (Nat.cast_nonneg _)
    _ ≤ p.X ^ 2 := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right hi p.X_pos.le

set_option maxRecDepth 8192 in
private lemma m_small (h : (m : ℝ) ≤ 12 * (p.s : ℝ) ^ 2 / (1 / p.X ^ 80) ^ 2) :
    (m : ℝ) ≤ p.X ^ 161 := by
  have c : 12 * (p.s : ℝ) ^ 2 ≤ p.X :=
    cS p ((by norm_num : (12 : ℝ) ≤ 10 ^ 10).trans p.s_lo) (by decide)
  calc
    _ ≤ 12 * (p.s : ℝ) ^ 2 / (1 / p.X ^ 80) ^ 2 := h
    _ = (12 * (p.s : ℝ) ^ 2) * p.X ^ 160 := by
      have hdiv : (1 / p.X ^ 80) ^ 2 = 1 / p.X ^ 160 := by
        rw [div_pow, one_pow, ← pow_mul]
      rw [hdiv, div_div_eq_mul_div, div_one]
    _ ≤ p.X * p.X ^ 160 := mul_le_mul_of_nonneg_right c (X0 p 160)
    _ = p.X ^ 161 := (pow_succ' _ _).symm

set_option maxRecDepth 8192 in
private lemma m_exp (h : (m : ℝ) ≤ 12 * (p.s : ℝ) ^ 2 / (1 / p.X ^ 80) ^ 2) :
    (m : ℝ) ≤ exp (p.X ^ 20) := by
  have hx := small_log p (pow_pos p.X_pos 161) (le_refl _) (large p (by norm_num))
  apply (m_small h).trans
  exact (Real.log_le_iff_le_exp (pow_pos p.X_pos 161)).mp (hx.trans (XP p (by decide)))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private lemma n_small (fit : Fits p.s p.σ.a (1 / p.X ^ 80) p.q m ν) :
    (ν : ℝ) ≤ p.X ^ 4000 := by
  have h : 1 / p.X ^ 80 ≤ 1 := by
    simpa only [div_one] using one_div_le_one_div_of_le zero_lt_one
      (show 1 ≤ p.X ^ 80 from one_le_pow₀ p.one_le_X)
  exact (fit.many.trans (mul_le_of_le_one_left p.q_pos.le h)).trans (q_hi_X p)

set_option maxRecDepth 8192 in
private lemma log_four_exp (a : ℝ) : log (4 * exp a) ≤ a + 4 := by
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  linarith only [Real.log_le_self (by norm_num : (0 : ℝ) ≤ 4)]

set_option maxRecDepth 8192 in
private lemma le_thousand (p : Params) : 1000 ≤ p.s := by
  exact_mod_cast ((by norm_num : (1000 : ℝ) ≤ 10 ^ 10).trans p.s_lo)

set_option maxRecDepth 8192 in
private lemma scales (hL : p.X ^ 100 ≤ L) : Scales p.s L (L / (8 * p.s)) :=
  Scales.of_ge (le_thousand p)
    (((pow_le_pow_right₀ p.one_le_s (by decide : 4 ≤ 300)).trans p.s_pow).trans
      (p.k_le_X.trans ((le_self_pow₀ p.one_le_X (by decide : 100 ≠ 0)).trans hL)))

set_option maxRecDepth 8192 in
private lemma stable (hL : p.X ^ 100 ≤ L) {z : G p.s ℤ} (hz : Tiny (p.X ^ 20  ) z) :
    Match Box.val (fun i : Box p.s L => i.val * z) (1 / p.X ^ 70  ) := by
  refine match_mono (Box.match_right (scales hL) ?_).symm ?_
  · refine bound_dil_sub fun r => (hz r.i r.j).trans (Real.exp_le_exp.mpr ?_)
    have hL0 : 0 ≤ L := (X0 p 100).trans hL
    have hhalf : L / (8 * (p.s : ℝ)) ≤ L / 2 :=
      div_le_div_of_nonneg_left hL0 (by norm_num) (by linarith only [p.one_le_s])
    have hw : p.X ^ 20 ≤ L / 2 := by
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
      rw [mul_comm]
      exact (cX p (large p (by norm_num : (2 : ℝ) ≤ 10 ^ 10))).trans
        ((XP p (by decide : 21 ≤ 100)).trans hL)
    have hstep : (1 : ℝ) ≤ r.step := by exact_mod_cast (show 1 ≤ r.step from r.step_pos)
    have hm : L ≤ (r.step : ℝ) * L := le_mul_of_one_le_left hL0 hstep
    linarith only [hhalf, hw, hm]
  · have hs : 16 * (p.s : ℝ) ≤ p.X := by
      simpa only [pow_one] using cS p
        ((by norm_num : (16 : ℝ) ≤ 10 ^ 10).trans p.s_lo) (i := 1) (by decide)
    have hsize : p.X ^ 70 ≤ L / (16 * (p.s : ℝ)) := by
      apply (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 16) p.s_pos)).mpr
      calc
        _ ≤ p.X ^ 70 * p.X := mul_le_mul_of_nonneg_left hs (X0 p 70)
        _ = p.X ^ 71 := (pow_succ _ _).symm
        _ ≤ _ := (XP p (by decide : 71 ≤ 100)).trans hL
    have hexp (t : ℝ) : t ≤ exp t :=
      (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)).trans (Real.add_one_le_exp t)
    rw [show L / (8 * (p.s : ℝ)) / 2 = L / (16 * (p.s : ℝ)) by ring, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (pow_pos p.X_pos 70) (hsize.trans (hexp _))

variable {P : PacketSys (G p.s ℤ)}
  (hL : p.X ^ 100 ≤ L) (hm : (m : ℝ) ≤ 12 * (p.s : ℝ) ^ 2 / (1 / p.X ^ 80) ^ 2)
  (fit : Fits p.s p.σ.a (1 / p.X ^ 80) p.q m ν)

include hL in
set_option maxRecDepth 8192 in
private lemma initial_match {x : G p.s ℤ} (hx : Tiny (p.X ^ 10) x) :
    Match (fun b : (Box p.s L × Hermite.Slot m ν) => b.1.val) (fun b => b.1.val * x) (1 / p.X ^ 70  ) :=
  match_batch fun _ => stable hL (hx.mono (pow_le_pow_right₀ p.one_le_X (by decide)))

include hL hm fit

set_option maxRecDepth 8192 in
private lemma card (hL' : L ≤ p.X ^ 101) (hm₀ : 0 < m) (hν₀ : 0 < ν) :
    log (Fintype.card (Box p.s L × Hermite.Slot m ν)) ≤ p.X ^ 200 := by
  have hb : 0 < (Fintype.card (Box p.s L) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm₀
  have hνR : 0 < (ν : ℝ) := by exact_mod_cast hν₀
  have lc := Box.card_bound (scales hL)
  have hC : log (Fintype.card (Box p.s L)) ≤ p.X ^ 102 := by
    calc
      _ ≤ 4 * (p.s : ℝ) ^ 3 * L := lc
      _ ≤ p.X * p.X ^ 101 := mul_le_mul
        (cS p ((by norm_num : (4 : ℝ) ≤ 10 ^ 10).trans p.s_lo) (by decide)) hL'
        ((X0 p 100).trans hL) p.X_pos.le
      _ = p.X ^ 102 := (pow_succ' _ _).symm
  have hM := small_log p hmR (m_small hm) (large p (by norm_num))
  have hN := small_log p hνR (n_small fit) (large p (by norm_num))
  simp only [Hermite.Slot, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
    Real.log_mul hb.ne' (mul_pos hmR hνR).ne', Real.log_mul hmR.ne' hνR.ne']
  calc
    _ ≤ 3 * p.X ^ 102 := by linarith only [hC, hM, hN, XP p (by decide : 2 ≤ 102)]
    _ ≤ p.X ^ 103 := cX p (large p (by norm_num))
    _ ≤ p.X ^ 200 := XP p (by decide)

variable (hP : P.Strong p.σ.a p.q)
include hP

 
omit hL hP in
set_option maxRecDepth 8192 in
private lemma letter_cost (ℓ : p.primes) {t : ℤ} (ht : |(t : ℝ)| ≤ exp (p.X ^ 20  )) :
    10 * m * ν * log (2 + m + |(t : ℝ)|) + log (1 + (ℓ.val : ℝ) * m * ν)
      ≤ p.q * p.X ^ 150 := by
  have hσ : 0 < p.X ^ 80 := pow_pos p.X_pos 80
  have hprod : (m : ℝ) * ν ≤ p.q * p.X ^ 81 := by
    calc
      _ ≤ p.X ^ 161 * ((1 / p.X ^ 80) * p.q) :=
        mul_le_mul (m_small hm) fit.many (Nat.cast_nonneg _) (X0 p 161)
      _ = p.q * p.X ^ 81 := by
        rw [show (161 : ℕ) = 80 + 81 from rfl, pow_add]
        field_simp [hσ.ne']
  have hs : log (2 + (m : ℝ) + |(t : ℝ)|) ≤ p.X ^ 21 := by
    have hone := Real.one_le_exp (X0 p 20)
    have h : 2 + (m : ℝ) + |(t : ℝ)| ≤ 4 * exp (p.X ^ 20) := by
      linarith only [m_exp hm, ht, hone]
    have hp : 0 < 2 + (m : ℝ) + |(t : ℝ)| := by positivity
    refine (Real.log_le_log hp h).trans ((log_four_exp _).trans ?_)
    have h4 : (4 : ℝ) ≤ p.X ^ 20 :=
      (large p (by norm_num)).trans (le_self_pow₀ p.one_le_X (by decide))
    exact (show p.X ^ 20 + 4 ≤ 2 * p.X ^ 20 by linarith only [h4]).trans
      (cX p (large p (by norm_num)))
  have hlog0 : 0 ≤ log (2 + (m : ℝ) + |(t : ℝ)|) :=
    Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) m, abs_nonneg (t : ℝ)])
  have hfirst : 10 * (m : ℝ) * ν * log (2 + m + |(t : ℝ)|) ≤ p.q * p.X ^ 103 := by
    calc
      _ = 10 * ((m : ℝ) * ν * log (2 + m + |(t : ℝ)|)) := by ring
      _ ≤ 10 * ((p.q * p.X ^ 81) * p.X ^ 21) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hprod hs hlog0 (mul_nonneg p.q_pos.le (X0 p 81))) (by norm_num)
      _ = p.q * (10 * p.X ^ 102) := by
        rw [show (102 : ℕ) = 81 + 21 from rfl, pow_add]
        ring
      _ ≤ p.q * p.X ^ 103 := mul_le_mul_of_nonneg_left (cX p (large p (by norm_num))) p.q_pos.le
  have hP : (ℓ.val : ℝ) ≤ p.X ^ 100000 := by
    simpa only [p.H_eq, ← pow_mul] using p.prime_hi ℓ
  have ha : (ℓ.val : ℝ) * m * ν ≤ p.X ^ 104161 := by
    calc
      _ ≤ p.X ^ 100000 * p.X ^ 161 * p.X ^ 4000 :=
        mul_le_mul (mul_le_mul hP (m_small hm) (Nat.cast_nonneg _) (X0 p 100000))
          (n_small fit) (Nat.cast_nonneg _) (mul_nonneg (X0 p 100000) (X0 p 161))
      _ = _ := by rw [← pow_add, ← pow_add]
  have hb : 1 + (ℓ.val : ℝ) * m * ν ≤ p.X ^ 104162 :=
    (show 1 + (ℓ.val : ℝ) * m * ν ≤ 2 * p.X ^ 104161 by
      linarith only [ha, one_le_pow₀ p.one_le_X (n := 104161)]).trans
      (cX p (large p (by norm_num)))
  have hq : 1 ≤ (p.q : ℝ) := (one_le_pow₀ p.one_le_X).trans (q_lo_X p)
  have hsecond : log (1 + (ℓ.val : ℝ) * m * ν) ≤ p.q * p.X ^ 103 :=
    (small_log p (by positivity) hb (large p (by norm_num))).trans
      ((XP p (by decide : 2 ≤ 103)).trans (le_mul_of_one_le_left (X0 p 103) hq))
  calc
    _ ≤ p.q * (2 * p.X ^ 103) := by linarith only [hfirst, hsecond]
    _ ≤ p.q * p.X ^ 104 := mul_le_mul_of_nonneg_left
      (cX p (large p (by norm_num))) p.q_pos.le
    _ ≤ p.q * p.X ^ 150 := mul_le_mul_of_nonneg_left (XP p (by decide)) p.q_pos.le

set_option maxRecDepth 8192 in
private lemma letter (ℓ : p.primes) :
    ∀ a ∈ alphabet p.s ℓ (p.X ^ 20  ),
      Match (fun b : (Box p.s L × Hermite.Slot m ν) => b.1.val) (fun b => b.1.val * a) (1 / p.X ^ 70  ) ∧
      IdTrip P ℓ (fun b : (Box p.s L × Hermite.Slot m ν) => b.1.val) (fun b => b.1.val * a)
        (p.q * p.X ^ 150) ((1 / p.X ^ 70  ) + 2 * (1 / p.X ^ 70  )) := by
  rintro _ ⟨i, t, ht, hd, rfl⟩
  have hW : 0 ≤ (p.X ^ 20  ) := pow_nonneg p.X_pos.le _
  refine ⟨match_batch (fun _ => stable hL (Tiny.simple i hW ht)), ?_⟩
  
  
  have offsets : Match (fun b : (Box p.s L × Hermite.Slot m ν) => b.1.val)
      (fun b => b.1.val * simple i (b.2.1.val : ℤ)) (1 / p.X ^ 70  ) := by
    refine match_batch fun j => ?_
    change Match Box.val (fun g : Box p.s L => g.val * simple i (j.1.val : ℤ)) (1 / p.X ^ 70  )
    refine stable hL (Tiny.simple i hW ?_)
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact (Nat.cast_le.mpr j.1.isLt.le).trans (m_exp hm)
  refine IdTrip.rematch (· * simple i t) offsets (IdTrip.batch fun g => ?_)
  simp only [Function.comp_apply, mul_assoc, ← simple_add, add_comm _ t]
  refine (hermite_idTrip fit P hP i g.val t ℓ (p.prime ℓ) ?_ hd).mono ?_ ?_
  · have hp : p.X ^ 50000 ≤ (ℓ.val : ℝ) := by
      simpa only [p.H_eq, ← pow_mul] using p.prime_lo ℓ
    exact_mod_cast ((m_small hm).trans ((XP p (by decide : 161 ≤ 50000)).trans hp))
  · exact letter_cost hm fit ℓ ht
  · have ha : p.σ.a = 1 / (p.s : ℝ) ^ 7 := rfl
    rw [ha]
    have hS : 10 * (p.s : ℝ) ^ 10 ≤ p.X :=
      cS p ((by norm_num : (10 : ℝ) ≤ 10 ^ 10).trans p.s_lo) (by decide)
    have hle : 10 * (p.s : ℝ) ^ 10 ≤ p.X ^ 10 :=
      hS.trans (le_self_pow₀ p.one_le_X (by decide))
    calc
      _ = (10 * (p.s : ℝ) ^ 10) / p.X ^ 80 := by
        rw [div_div_eq_mul_div, div_one, mul_one_div]
        ring
      _ ≤ p.X ^ 10 / p.X ^ 80 := div_le_div_of_nonneg_right hle (X0 p 80)
      _ = 1 / p.X ^ 70 := by
        rw [show (80 : ℕ) = 10 + 70 from rfl, pow_add]
        field_simp [p.X_pos.ne']

set_option maxRecDepth 8192 in
private lemma repair (ℓ : p.primes) {x y : G p.s ℤ} (hx : Tiny (p.X ^ 10) x)
    (hy : Tiny (p.X ^ 10) y) (hxy : reduceHom p.s ℓ x = reduceHom p.s ℓ y) :
    IdTrip P ℓ (fun b : (Box p.s L × Hermite.Slot m ν) => b.1.val * x) (fun b => b.1.val * y)
      (p.q * p.X ^ 200) (1 / p.X ^ 50) := by
  have hlen : (wordLength p.s : ℝ) ≤ p.X :=
    (boxTheorems.wordLength_le (le_thousand p)).trans
      (((Real.exp_le_exp.mpr (pow_le_pow_right₀ p.one_le_s (by decide : 2 ≤ 300))).trans
        p.k_lo).trans p.k_le_X)
  have small : Tiny (p.X ^ 20  ) (x⁻¹ * y) := by
    refine ((hx.inv (X0 p 10)).mul hy).mono ?_
    have hs : (p.s : ℝ) ≤ p.X ^ 10 :=
      (sx p).trans (le_self_pow₀ p.one_le_X (by decide))
    have hp : (wordLength p.s : ℝ) * ((p.s : ℝ) + p.X ^ 10) ≤ p.X ^ 12 := by
      calc
        _ ≤ p.X * (2 * p.X ^ 10) :=
          mul_le_mul hlen (by linarith only [hs]) (by positivity) p.X_pos.le
        _ = 2 * p.X ^ 11 := by rw [pow_succ']; ring
        _ ≤ p.X ^ 12 := cX p (large p (by norm_num))
    calc
      _ ≤ 3 * p.X ^ 12 := by linarith only [hs, hp, XP p (by decide : 10 ≤ 12)]
      _ ≤ p.X ^ 13 := cX p (large p (by norm_num))
      _ ≤ _ := XP p (by decide)
  
  have t := word (letter hL hm fit hP ℓ)
    (small.word (by rw [map_mul, map_inv, hxy, inv_mul_cancel]))
  have r := IdTrip.rematch (· * (x⁻¹ * y)) (initial_match hL hx).symm t
  simp only [Function.comp_def, mul_assoc, mul_inv_cancel_left] at r
  refine r.mono ?_ ?_
  · calc
      _ ≤ p.X * (p.q * p.X ^ 150) :=
        mul_le_mul_of_nonneg_right hlen (mul_nonneg p.q_pos.le (X0 p 150))
      _ = p.q * p.X ^ 151 := by rw [pow_succ']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (XP p (by decide)) p.q_pos.le
  · have hC : (5 : ℝ) * p.X + 2 ≤ p.X ^ 3 := by
      have h2 := large p (by norm_num : (2 : ℝ) ≤ 10 ^ 10)
      calc
        _ ≤ 7 * p.X := by linarith only [h2]
        _ ≤ p.X ^ 2 := by simpa only [pow_one] using
          (cX p (i := 1) (large p (by norm_num : (7 : ℝ) ≤ 10 ^ 10)))
        _ ≤ _ := XP p (by decide)
    calc
      _ = (5 * (wordLength p.s : ℝ) + 2) / p.X ^ 70 := by ring
      _ ≤ p.X ^ 3 / p.X ^ 70 := div_le_div_of_nonneg_right
        ((show 5 * (wordLength p.s : ℝ) + 2 ≤ 5 * p.X + 2 by linarith only [hlen]).trans hC) (X0 p 70)
      _ = 1 / p.X ^ 67 := by
        rw [show (70 : ℕ) = 3 + 67 from rfl, pow_add]
        field_simp [p.X_pos.ne']
      _ ≤ _ := one_div_le_one_div_of_le (pow_pos p.X_pos 50) (XP p (by decide))

end

 
set_option maxRecDepth 8192 in
theorem exists_pad (p : Params) (P : PacketSys (G p.s ℤ))
    (hP : P.Strong p.σ.a p.q) {L : ℝ} (hL : p.X ^ 100 ≤ L) (hL' : L ≤ p.X ^ 101) :
    Nonempty (Pad p P L) := by
  let σ := 1 / p.X ^ 80
  obtain ⟨m, ν, hm₀, hν₀, hm, fit⟩ : ∃ m ν : ℕ, 0 < m ∧ 0 < ν ∧
      (m : ℝ) ≤ 12 * (p.s : ℝ) ^ 2 / σ ^ 2 ∧ Fits p.s p.σ.a σ p.q m ν := by
    have ha : p.σ.a = 1 / (p.s : ℝ) ^ 7 := rfl
    have h2 : (2 : ℝ) ≤ p.s := (by norm_num : (2 : ℝ) ≤ 10 ^ 10).trans p.s_lo
    have hp : 0 < (p.s : ℝ) ^ 7 := pow_pos p.s_pos 7
    refine choose_parameters (by exact_mod_cast h2) (ha ▸ ?_) (ha ▸ ?_) ?_ ?_ ?_
    · exact one_div_pos.mpr hp
    · exact one_div_le_one_div_of_le (by norm_num)
        (((by norm_num : (4 : ℝ) ≤ 10 ^ 10).trans p.s_lo).trans
          (le_self_pow₀ p.one_le_s (by decide)))
    · exact one_div_pos.mpr (pow_pos p.X_pos 80)
    · rw [ha, div_div]
      apply one_div_le_one_div_of_le (mul_pos hp (mul_pos (by norm_num) (pow_pos p.s_pos 3)))
      calc
        (p.s : ℝ) ^ 7 * (2 * (p.s : ℝ) ^ 3) = 2 * (p.s : ℝ) ^ 10 := by ring
        _ ≤ p.X := cS p h2 (by decide)
        _ ≤ p.X ^ 80 := le_self_pow₀ p.one_le_X (by decide)
    · have hs : (p.s : ℝ) ^ 3 ≤ p.X ^ 3 := pow_le_pow_left₀ p.s_pos.le (sx p) 3
      calc
        _ ≤ p.X ^ 3 := hs
        _ = (1 / p.X ^ 80) * p.X ^ 83 := by
          rw [show (83 : ℕ) = 3 + 80 from rfl, pow_add]
          field_simp [p.X_pos.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left ((XP p (by decide : 83 ≤ 3000)).trans (q_lo_X p))
          (one_div_pos.mpr (pow_pos p.X_pos 80)).le
  have : NeZero m := ⟨hm₀.ne'⟩
  have : NeZero ν := ⟨hν₀.ne'⟩
  exact ⟨{
    I := Box p.s L × Hermite.Slot m ν
    box := Prod.fst
    even := EvenFibers.fst
    log_card := card hL hm fit hL' hm₀ hν₀
    match_small hx := match_mono (initial_match hL hx)
      (one_div_le_one_div_of_le (pow_pos p.X_pos 50) (XP p (by decide)))
    repair ℓ := repair hL hm fit hP ℓ
  }⟩

end OAI.NumberTheory.ABC.Effective.Fold
