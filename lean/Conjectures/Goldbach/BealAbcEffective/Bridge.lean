import Conjectures.Goldbach.BealAbcEffective.Safe
import Conjectures.Goldbach.BealAbcEffective.Arith1
import Mathlib
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul
import Conjectures.Goldbach.BealAbcEffective.Part3
import Conjectures.Goldbach.BealAbcEffective.Bases

open BealLinear OAI.NumberTheory.Transcendence.Arith.Scl

-- Adapted for version 4.36 from OpenAI/math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Apache License 2.0. Modules combined and local abbreviations expanded.

-- OAI.NumberTheory.ABC.Effective.Fold.IntegralWord
section


noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport
open scoped Pointwise
open Real (exp)
open OAI.LinearAlgebra
open BoxAux

set_option maxRecDepth 2400 in
set_option maxHeartbeats 850000 in
def alphabet (s ℓ : ℕ) (W : ℝ) : Set (G s ℤ) :=
  {g | ∃ (i : Fin s) (t : ℤ), |(t : ℝ)| ≤ exp W ∧ (ℓ : ℤ) ∣ t ∧ g = simple i t}

variable {s ℓ : ℕ} {W : ℝ}

set_option maxRecDepth 2400 in
set_option maxHeartbeats 850000 in
lemma elem_signed [NeZero s] (r : Root s) (d : ℤ) :
    r.elem d ∈ letters s d.natAbs ^ (8 ^ s : ℕ) := by
  rcases eq_or_ne d 0 with rfl | hd
  · rw [Root.elem_zero]
    exact Set.one_mem_pow (one_letters ..)
  have h := elem_cost (Int.natAbs_pos.mpr hd) s r r.step_le d.natAbs
    (Nat.le_self_pow r.step_pos.ne' _)
  rw [Int.natCast_natAbs] at h
  rcases abs_choice d with he | he
  · rwa [he] at h
  · rw [he, Root.elem_neg] at h
    simpa only [inv_inv] using inv_letters_pow h

set_option maxRecDepth 2400 in
set_option maxHeartbeats 850000 in
lemma scale_elem (c : ℤ) (r : Root s) (t : ℤ) :
    Unitriangular.scale c (r.elem t) = r.elem (c ^ r.step * t) := by
  apply entry_ext
  intro w
  change c ^ w.step * Decoder.entry (r.elem t) w = _
  rw [Root.entry_elem, Root.entry_elem]
  split
  · subst w; rfl
  · exact mul_zero _

set_option maxRecDepth 2400 in
set_option maxHeartbeats 850000 in
lemma elem_dvd [NeZero s] (r : Root s) {z : ℤ}
    (hz : |(z : ℝ)| ≤ exp W) (hd : (ℓ : ℤ) ^ r.step ∣ z) :
    r.elem z ∈ alphabet s ℓ W ^ (8 ^ s : ℕ) := by
  obtain ⟨d, rfl⟩ := hd
  have h : Unitriangular.scale (ℓ : ℤ) '' letters s d.natAbs ⊆ alphabet s ℓ W := by
    rintro _ ⟨_, ⟨i, t, ht, rfl⟩, rfl⟩
    refine ⟨i, ℓ * t, le_trans ?_ hz, dvd_mul_right .., ?_⟩
    · simp only [← Int.cast_abs, ← Nat.cast_natAbs, Nat.cast_le,
        Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      exact Nat.mul_le_mul (Nat.le_self_pow r.step_pos.ne' _) ht
    · simp [simple, scale_elem]
  apply Set.pow_subset_pow_left h
  rw [← scale_elem, ← Set.image_pow]
  exact Set.mem_image_of_mem _ (elem_signed ..)

variable {x : G s ℤ}

set_option maxRecDepth 2400 in
set_option maxHeartbeats 850000 in
lemma word_of_dvd [NeZero s] (hx : Tiny W x)
    (hd : ∀ r : Root s, (ℓ : ℤ) ^ r.step ∣ Decoder.entry x r) :
    x ∈ alphabet s ℓ W ^ wordLength s := by
  have ho : 1 ∈ alphabet s ℓ W :=
    ⟨0, 0, by simpa using (Real.exp_pos W).le, dvd_zero _, (simple_zero _).symm⟩
  rw [wordLength, mul_comm, pow_mul]
  apply Set.pow_subset_pow_right (Set.one_mem_pow ho) (Box.root_card_aux s)
  exact mem_pow_card_root _ x (fun r => elem_dvd r (hx _ _) (hd r))

set_option maxRecDepth 2400 in
set_option maxHeartbeats 850000 in
lemma Tiny.word [NeZero s] (hx : Tiny W x) (h : reduceHom s ℓ x = 1) :
    x ∈ alphabet s ℓ W ^ wordLength s := by
  refine word_of_dvd hx fun r => dvd_trans (pow_dvd_pow _ r.step_le) ?_
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change Decoder.entry (reduceHom s ℓ x) r = _
  rw [h, entry_one]

set_option maxRecDepth 2400 in
set_option maxHeartbeats 850000 in
lemma inv_word (hW : 0 ≤ W) {n : ℕ} (hx : x ∈ alphabet s ℓ W ^ n) :
    Tiny (n * (s + W)) x⁻¹ := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero, Set.mem_one] at hx
    rw [hx, inv_one, Nat.cast_zero, zero_mul]
    exact Tiny.of_entry le_rfl (by simp)
  | succ n ih =>
    rw [pow_succ] at hx
    obtain ⟨z, hz, _, ⟨i, t, ht, _, rfl⟩, rfl⟩ := hx
    rw [mul_inv_rev, ← simple_neg, Nat.cast_succ, add_mul, one_mul, add_comm (_ * _)]
    exact (Tiny.simple i hW (by rwa [Int.cast_neg, abs_neg])).mul (ih hz)

set_option maxRecDepth 2400 in
set_option maxHeartbeats 850000 in
lemma Tiny.inv [NeZero s] (hx : Tiny W x) (hW : 0 ≤ W) :
    Tiny (wordLength s * (s + W)) x⁻¹ :=
  inv_word hW (word_of_dvd (ℓ := 1) hx (by simp))

end OAI.NumberTheory.ABC.Effective.Fold
end
end

-- OAI.NumberTheory.ABC.Effective.Fold.HermiteBridge
section


section

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Fold
open ABC.Transport ABC.Decoder
open Hermite Matrix

set_option maxRecDepth 2400 in
set_option maxHeartbeats 850000 in
private theorem correct {M ι : Type} [Mul M] [Fintype ι] [DecidableEq ι]
    {P : PacketSys M} {x y : ι → M} {R : Matrix ι ι ℤ} {h l : ℝ}
    (g : Good P x y R h l) (ℓ : ℕ) [Fact ℓ.Prime]
    (unit : IsUnit (red ℓ R))
    (off : ∀ i j, y i ≠ y j → red ℓ R i j = 0) :
    IdTrip P ℓ x y (h + Real.log (1 + (ℓ : ℝ) * Fintype.card ι)) l := by
  classical
  obtain ⟨A, inv⟩ : ∃ A, A * red ℓ R = 1 := unit.exists_left_inv

  let B : Matrix ι ι ℤ := .of fun i j => if y i = y j then ↑(A i j).val else 0
  have cancel : red ℓ B * red ℓ R = 1 := by
    ext i j
    by_cases same : y i = y j
    · rw [← inv, Matrix.mul_apply, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro k _
      by_cases eq : y i = y k
      · simp [red, B, eq]
      · rw [off k j (fun e => eq (same.trans e.symm)), mul_zero, mul_zero]
    · rw [one_apply_ne (ne_of_apply_ne _ same), Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      by_cases eq : y i = y k
      · rw [off k j (fun e => same (eq.trans e)), mul_zero]
      · simp [red, B, eq]

  have corr : Good P y y B (Real.log (1 + (ℓ : ℝ) * Fintype.card ι)) 0 := by
    apply Good.mk'
    · have d := congrArg det cancel
      rw [det_mul, det_one] at d
      have map : (red ℓ B).det = (Int.castRingHom (ZMod ℓ)) B.det :=
        ((Int.castRingHom (ZMod ℓ)).map_det B).symm
      intro z
      rw [map, z, map_zero, zero_mul] at d
      exact zero_ne_one d
    · intro i
      rw [Real.exp_log (by positivity)]
      have small (j) : |(B i j : ℝ)| ≤ ℓ := by
        simp only [B, of_apply]
        split
        · rw [Int.cast_natCast, abs_of_nonneg (by positivity)]
          exact_mod_cast (A i j).val_lt.le
        · simp
      refine (Finset.sum_le_sum (fun j _ => small j)).trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
      exact le_add_of_nonneg_left zero_le_one
    · apply Filter.Eventually.of_forall
      intro p _ a
      have z : discrepancy ((P p).F ∘ (a * y ·)) ((P p).F ∘ (a * y ·)) (red p B) = 0 := by
        ext ⟨i, v⟩ ⟨j, b⟩
        rw [discrepancy_apply, Matrix.zero_apply]
        by_cases same : y i = y j
        · simp [same]
        · simp [red, B, same]
      unfold Leaks OAI.NumberTheory.Transcendence.MatrixApprox.LowRank
      rw [z]
      simp
  exact IdTrip.mk (by simpa only [add_zero] using g.trans corr)
    (show red ℓ (B * R) = 1 by rw [red_mul, cancel])

set_option maxRecDepth 2400 in
set_option maxHeartbeats 850000 in
theorem hermite_idTrip {s q m ν : ℕ} {a σ : ℝ}
    (fit : Fits s a σ q m ν) (P : PacketSys (G s ℤ)) (str : P.Strong a q)
    (i : Fin s) (g : G s ℤ) (t : ℤ) (ℓ : ℕ) (hl : ℓ.Prime) (hm : m ≤ ℓ) (ht : (ℓ : ℤ) ∣ t) :
    IdTrip P ℓ
      (fun j : Slot m ν => g * simple i (j.1.val : ℤ))
      (fun j => g * simple i (t + j.1.val))
      (10 * m * ν * Real.log (2 + m + |(t : ℝ)|) + Real.log (1 + (ℓ : ℝ) * m * ν))
      (10 * (s : ℝ)^3 * σ / a) := by
  have : Fact ℓ.Prime := ⟨hl⟩
  have map : red ℓ (matrix (m := m) (ν := ν) t) = matrix 0 := by
    have z : (Int.castRingHom (ZMod ℓ)) t = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr ht
    rw [red, matrix_map, z]
  rw [show (ℓ : ℝ) * m * ν = ℓ * (Fintype.card (Hermite.Slot m ν) : ℝ) by simp [Hermite.Slot, mul_assoc]]
  refine correct (fit.good P str i g t) ℓ ?_ ?_
  · rw [map, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    refine Hermite.det_ne_zero ?_ _
    intro j k e
    have hv := congrArg ZMod.val e
    rw [ZMod.val_natCast_of_lt (j.isLt.trans_le hm),
      ZMod.val_natCast_of_lt (k.isLt.trans_le hm)] at hv
    exact Fin.ext hv
  · intro j k ne
    rw [map]
    apply fundamental_off
    intro eq
    exact ne (by rw [eq])

end OAI.NumberTheory.ABC.Effective.Fold
end
end
end

-- OAI.NumberTheory.ABC.Effective.Fold.CongruenceBridge
section


noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport
open scoped Pointwise
open Real (log)
open BoxAux Hermite

section

variable {M I J : Type} [Fintype I] [Fintype J] {h e d : ℝ}

set_option maxRecDepth 2400 in
set_option maxHeartbeats 850000 in
lemma match_mono {x y : I → M} (m : Match x y e) (he : e ≤ d) :
    Match x y d :=
  m.imp fun _ hi => hi.trans (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _))

set_option maxRecDepth 2400 in
set_option maxHeartbeats 850000 in
lemma match_batch {x y : I × J → M}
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

set_option maxRecDepth 2400 in
set_option maxHeartbeats 850000 in
lemma word [Monoid M] {P : PacketSys M} {ℓ : ℕ}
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


set_option maxRecDepth 2400 in
set_option maxHeartbeats 850000 in
lemma scales (hL : p.X ^ 100 ≤ L) : Scales p.s L (L / (8 * p.s)) :=
  Scales.of_ge (by exact (Classical.byContradiction (fun aHx0 => (by let zz5 := (↑1000 : ℝ); let zz6 := ((p.s : ℝ) : ℝ); let zz43 := (1000 : ℕ); let zz52 := (10 ^ 10 : ℝ); exact (arithmetic40 zz5 zz6 (@RealTerm.eqLe zz5 (1000 * (1 : ℝ)) (@Rules.Scale.linear zz5 (1 : ℝ) false 1000 0 (@Rules.Scale.nat zz43))) (@chainWW (10000000000 * (1 : ℝ)) zz52 zz6 (@RealTerm.eqGe zz52 (10000000000 * (1 : ℝ)) (@Rules.Scale.linear zz52 (1 : ℝ) false 10000000000 0 (@Rules.Scale.pow (10 : ℝ) (10 : ℕ) 10 1 (@Rules.Scale.nat 10)))) p.s_lo) (@Rules.one_rule) ((@Asym.natNLe zz43 (p.s : ℕ) aHx0).1)))))) (by exact (Classical.byContradiction (fun aHx0 => (by let zz38 := ((p.s : ℝ) ^ 4 : ℝ); let zz30 := (Real.exp (spow p.s 300) : ℝ); let zz29 := (spow p.s 300 : ℝ); let zz27 := (Real.exp (spow p.k 10000) : ℝ); let zz24 := (spow p.k 10000 : ℝ); let zz40 := (p.X ^ 100 : ℝ); let zz22 := (p.X : ℝ); let zz36 := ((p.s : ℝ) : ℝ); let zz32 := ((p.k : ℝ) : ℝ); let zz25 := (10 ^ 10 : ℝ); let zz247 := ((@Rules.npowLit false zz22 (100 : ℕ) rfl).2); let zz249 := (@Rules.exp_false zz24); let zz250 := (zz249.1); let zz251 := (boundsSafe p); let zz252 := (zz251.2); let zz254 := ((zz252.2).1); let zz256 := ((zz247.1) (@chainSW (0 : ℝ) zz27 zz22 zz250 zz254)); let zz265 := (@Rules.one_rule); let zz281 := (@Rules.exp_false zz29); let zz317 := (300 : ℕ); let zz328 := (10000 : ℕ); let zz340 := (@Rules.Scale.pow (10 : ℝ) (10 : ℕ) 10 1 (@Rules.Scale.nat 10)); let zz416 := (arithmetic18 zz25 zz265 (@Rules.Scale.linear zz25 (1 : ℝ) false 10000000000 0 zz340)); exact (arithmetic98 (@Rules.L false (L : ℝ)) (@Rules.L false zz38) (@Rules.L false (2 : ℝ)) (@Rules.L false zz30) zz29 (@Rules.L false zz27) zz24 (@Rules.L false zz40) (@Rules.L false zz22) (@Rules.L false zz36) (@Rules.L false zz29) (@Rules.L false zz24) (@Rules.L false zz32) (@Rules.L false zz25) (@Rules.Scale.K false 10000000000 1) (@Rules.Scale.K false 2 1) (@Rules.Scale.K false 9765625 1) (@Rules.Scale.K false 5 1) (@liftLt false (L : ℝ) zz38 (@Asym.realNLe zz38 (L : ℝ) aHx0) (@chainSW (0 : ℝ) zz40 (L : ℝ) zz256 hL)) zz265 ((@Rules.log_two_false).1) (zz281.2) (zz249.2) ((zz247.2).1) ((((@Rules.npowLit false zz36 (4 : ℕ) rfl).2).2).1) ((((@slit false zz36 zz317 rfl).2).2).1) ((((@slit false zz32 zz328 rfl).2).2).1) (@Rules.Scale.liftUnit false zz25 false 10000000000 1 zz340) (@Rules.Scale.Kproduct false 10000000000 10 2 9765625 rfl rfl) (@Rules.Scale.K2 false) (@Rules.Scale.Kpower false 9765625 10 5 rfl) ((@Rules.Scale.enclose false 5 256 594 595 rfl rfl).1) (@liftLe false zz25 zz36 (zz251.1) zz416) (@liftLe false zz30 zz32 (zz252.1) (zz281.1)) (@liftLe false zz27 zz22 zz254 zz250) ((((@Rules.log_rules false zz29).2).1) ((@seven zz36 zz317 (@Rules.powEven 150)).1)) ((((@Rules.log_rules false zz24).2).1) ((@seven zz32 zz328 (@Rules.powEven 5000)).1)) (@liftLe false zz40 (L : ℝ) hL zz256))))))

set_option maxRecDepth 2400 in
set_option maxHeartbeats 850000 in
lemma stable (hL : p.X ^ 100 ≤ L) {z : G p.s ℤ} (hz : Tiny (p.X ^ 20) z) :
    Match Box.val (fun i : Box p.s L => i.val * z) (1 / p.X ^ 70) := by
  refine match_mono (Box.match_right (scales hL) ?_).symm ?_
  · refine bound_dil_sub fun r => (hz r.i r.j).trans (Real.exp_le_exp.mpr ?_)
    exact (Classical.byContradiction (fun aHx0 => (by let zz30 := (L * (8 * (p.s : ℝ))⁻¹ : ℝ); let zz31 := (@Rules.L false zz30); let zz38 := (p.X ^ 20 : ℝ); let zz49 := (@Rules.L false (2 : ℝ)); let zz26 := (Real.exp (spow p.s 300) : ℝ); let zz25 := (spow p.s 300 : ℝ); let zz23 := (Real.exp (spow p.k 10000) : ℝ); let zz21 := (spow p.k 10000 : ℝ); let zz40 := (p.X ^ 100 : ℝ); let zz50 := (p.X : ℝ); let zz37 := (@Rules.L false zz25); let zz35 := ((p.s : ℝ) : ℝ); let zz36 := (@Rules.L false zz35); let zz32 := ((p.k : ℝ) : ℝ); let zz53 := ((8 * (p.s : ℝ))⁻¹ : ℝ); let zz54 := (@Rules.L false zz53); let zz46 := (8 * (p.s : ℝ) : ℝ); let zz47 := (@Rules.L false zz46); let zz45 := (@Rules.Scale.K false 8 1); let zz43 := (@Rules.Scale.K false 2 1); let zz29 := (@Rules.L false (L : ℝ)); let zz229 := (@Rules.mul_rules false (L : ℝ) zz53); let zz235 := ((@Rules.npowLit false zz50 (100 : ℕ) rfl).2); let zz237 := (@Rules.exp_false zz21); let zz238 := (zz237.1); let zz239 := (boundsSafe p); let zz240 := (zz239.2); let zz242 := ((zz240.2).1); let zz244 := ((zz235.1) (@chainSW (0 : ℝ) zz23 zz50 zz238 zz242)); let zz246 := (@chainSW (0 : ℝ) zz40 (L : ℝ) zz244 hL); let zz248 := (@Rules.inv_rules false zz46); let zz275 := (10 ^ 10 : ℝ); let zz301 := (@Rules.one_rule); let zz312 := (@Rules.Scale.pow (10 : ℝ) (10 : ℕ) 10 1 (@Rules.Scale.nat 10)); let zz316 := (arithmetic18 zz275 zz301 (@Rules.Scale.linear zz275 (1 : ℝ) false 10000000000 0 zz312)); let zz317 := (zz239.1); let zz318 := (@chainSW (0 : ℝ) zz275 zz35 zz316 zz317); let zz327 := (@Rules.Scale.left (8 : ℝ) zz35 false 8 1 (@Rules.Scale.nat 8)); let zz331 := (arithmetic44 zz46 zz35 zz318 (@Rules.Scale.linear zz46 zz35 false 8 0 zz327)); let zz333 := (((zz229.1) zz246) (((zz248.2).1) zz331)); let zz342 := (-(L / (8 * (p.s : ℝ))) + (r.step : ℝ) * L : ℝ); let zz341 := (-(L / (8 * (p.s : ℝ))) : ℝ); let zz340 := ((r.step : ℝ) * L : ℝ); let zz400 := (@Rules.L false zz340); let zz403 := ((r.step : ℝ) : ℝ); let zz404 := (@Rules.mul_rules false zz403 (L : ℝ)); let zz409 := (@Rules.Scale.linear (↑1 : ℝ) (1 : ℝ) false 1 0 (@Rules.Scale.nat (1 : ℕ))); let zz411 := (@chainSW (0 : ℝ) (1 : ℝ) (↑1 : ℝ) zz301 (@RealTerm.eqGe (↑1 : ℝ) (1 : ℝ) zz409)); let zz414 := (@Asym.natLe (1 : ℕ) (r.step : ℕ) r.step_pos); let zz417 := (((zz404.1) (@chainSW (0 : ℝ) (↑1 : ℝ) zz403 zz411 zz414)) zz246); let zz445 := (@Rules.L false (1 : ℝ)); let zz444 := (@Rules.L false zz275); let zz442 := (@Rules.Scale.K false 10000000000 1); let zz441 := (@Rules.Scale.K false 9765625 1); let zz439 := (@Rules.Scale.K false 5 1); let zz605 := (@Rules.log_one_rule false); let zz613 := (@Rules.log_two_false); let zz614 := (zz613.1); let zz622 := (zz248.1); let zz629 := (@Rules.Scale.Kpower false 8 3 2 rfl); let zz635 := (@Rules.Scale.K2 false); let zz640 := (@Rules.Scale.liftUnit false zz275 false 10000000000 1 zz312); let zz652 := (@Rules.Scale.Kproduct false 10000000000 10 2 9765625 rfl rfl); let zz659 := (@Rules.Scale.Kpower false 9765625 10 5 rfl); let zz670 := ((@Rules.Scale.enclose false 5 256 594 595 rfl rfl).1); let zz675 := (@liftLe false zz275 zz35 zz317 zz316); let zz692 := (((@Rules.Scale.lift false zz46 zz35 false 8 1 zz327 rfl).1) zz318); let zz731 := ((((((((((((zz229.2).2).2).2).2).2).2).2).2).2).1) zz333); let zz738 := (arithmetic101 zz31 zz49 zz400 (@Rules.L false (↑1 : ℝ)) zz445 zz54 zz47 zz45 zz43 zz444 zz442 zz441 zz439 zz36 (@Rules.L false zz403) zz29 (@Rules.compareEq false (↑1 : ℝ) (1 : ℝ) zz409) zz301 zz605 zz614 zz622 zz629 zz635 zz640 zz652 zz659 zz670 zz675 (@liftLe false (↑1 : ℝ) zz403 zz414 zz411) zz692 ((((((((((((zz404.2).2).2).2).2).2).2).2).2).2).1) zz417) zz731); let zz744 := (arithmetic100 zz30 zz38 zz342 zz341 zz340 (@Asym.realNLe zz38 zz342 aHx0) (@Rules.add_rule zz341 zz340) (@Rules.neg_rule (L / (8 * (p.s : ℝ)) : ℝ)) (@RealTerm.notLe zz340 (2 * zz30) (@revLe (@RealTerm.le zz340 (2 * zz30)) zz400 (zz31 + (1 * zz49)) (@Rules.compareLe false false false 0 1 zz340 zz30 zz417) zz738))); let zz764 := (zz613.2); let zz769 := (@Rules.exp_false zz25); let zz805 := (300 : ℕ); let zz807 := ((@slit false zz35 zz805 rfl).2); let zz809 := ((zz807.2).1); let zz816 := (10000 : ℕ); let zz1010 := (arithmetic25 zz49 zz764); let zz1219 := (arithmetic15 zz43 zz49 zz614 zz635); let zz1313 := (arithmetic17 zz439 zz49 zz614 zz670); let zz1322 := (arithmetic16 zz441 zz439 zz1313 zz659); let zz1334 := (arithmetic14 zz442 zz43 zz441 zz1219 zz1322 zz652); let zz1341 := (arithmetic13 zz444 zz442 zz1334 zz640); let zz1348 := (arithmetic12 zz36 zz444 zz1341 zz675); let zz1357 := (arithmetic11 zz37 zz36 zz1348 zz809); let zz1365 := (arithmetic24 zz445 zz49 zz37 (@RealTerm.eqLe zz445 (0 : ℝ) zz605) zz1010 zz1357 zz301); exact (arithmetic99 zz31 (@Rules.L false zz38) zz49 (@Rules.L false zz26) zz25 (@Rules.L false zz23) zz21 (@Rules.L false zz40) (@Rules.L false zz50) zz37 zz36 (@Rules.L false zz21) (@Rules.L false zz32) zz54 zz47 zz45 zz43 zz29 (@Rules.compareLe false false false 0 0 zz30 zz38 zz333 zz744) zz301 zz764 (zz769.2) (zz237.2) ((zz235.2).1) ((((@Rules.npowLit false zz50 (20 : ℕ) rfl).2).2).1) zz809 ((((@slit false zz32 zz816 rfl).2).2).1) zz622 zz629 zz635 (@liftLe false zz26 zz32 (zz240.1) (zz769.1)) (@liftLe false zz23 zz50 zz242 zz238) ((((@Rules.log_rules false zz25).2).1) ((@seven zz35 zz805 (@Rules.powEven 150)).1)) ((((@Rules.log_rules false zz21).2).1) ((@seven zz32 zz816 (@Rules.powEven 5000)).1)) zz692 (@liftLe false zz40 (L : ℝ) hL zz244) zz731 (@RealTerm.notLe zz25 (18446744073709551616 * (1 : ℝ)) (@revLe (@RealTerm.le zz25 (18446744073709551616 * (1 : ℝ))) zz37 (zz445 + (64 * zz49)) (@Rules.compareLe false false false 0 64 zz25 (1 : ℝ) ((zz807.1) zz318)) zz1365))))))
  · exact (Classical.byContradiction (fun aHx0 => (by let zz64 := (1 * (p.X ^ 70)⁻¹ : ℝ); let zz48 := (Real.exp (-(L / (8 * (p.s : ℝ)) / 2)) : ℝ); let zz62 := (Real.exp (spow p.s 300) : ℝ); let zz45 := (spow p.s 300 : ℝ); let zz54 := (Real.exp (spow p.k 10000) : ℝ); let zz41 := (spow p.k 10000 : ℝ); let zz50 := (p.X ^ 100 : ℝ); let zz52 := (p.X : ℝ); let zz37 := ((p.X ^ 70)⁻¹ : ℝ); let zz47 := (-(L / (8 * (p.s : ℝ)) / 2) : ℝ); let zz43 := ((p.s : ℝ) : ℝ); let zz39 := ((p.k : ℝ) : ℝ); let zz35 := (p.X ^ 70 : ℝ); let zz34 := (L / (8 * (p.s : ℝ)) * 2⁻¹ : ℝ); let zz32 := (L * (8 * (p.s : ℝ))⁻¹ : ℝ); let zz74 := ((8 * (p.s : ℝ))⁻¹ : ℝ); let zz70 := (8 * (p.s : ℝ) : ℝ); let zz66 := (10 ^ 10 : ℝ); let zz345 := (@Rules.inv_rules false zz35); let zz351 := ((@Rules.npowLit false zz52 (70 : ℕ) rfl).2); let zz353 := (@Rules.exp_false zz41); let zz354 := (zz353.1); let zz355 := (boundsSafe p); let zz356 := (zz355.2); let zz358 := ((zz356.2).1); let zz359 := (@chainSW (0 : ℝ) zz54 zz52 zz354 zz358); let zz364 := (@Rules.Scale.linear zz64 zz37 false 1 0 (@Rules.Scale.left (1 : ℝ) zz37 false 1 1 (@Rules.Scale.one))); let zz380 := (@Rules.one_rule); let zz397 := (@Rules.exp_false zz45); let zz411 := (100 : ℕ); let zz413 := ((@Rules.npowLit false zz52 zz411 rfl).2); let zz436 := (300 : ℕ); let zz448 := (10000 : ℕ); let zz484 := (L / (8 * (p.s : ℝ)) : ℝ); let zz496 := (@Rules.inv_rules false zz70); let zz520 := (@Rules.Scale.pow (10 : ℝ) (10 : ℕ) 10 1 (@Rules.Scale.nat 10)); let zz556 := (zz355.1); let zz590 := (arithmetic18 zz66 zz380 (@Rules.Scale.linear zz66 (1 : ℝ) false 10000000000 0 zz520)); let zz651 := (@Rules.Scale.left (8 : ℝ) zz43 false 8 1 (@Rules.Scale.nat 8)); let zz654 := (@chainSW (0 : ℝ) zz66 zz43 zz590 zz556); let zz662 := ((zz413.1) zz359); let zz676 := (@Rules.mul_rules false (L : ℝ) zz74); let zz680 := ((((zz676.2).2).2).2); let zz688 := (zz496.2); let zz725 := (@Rules.Scale.linear zz70 zz43 false 8 0 zz651); let zz728 := (arithmetic53 zz70 zz43 ((@Rules.nat_rules (p.s : ℕ)).1) zz725); let zz753 := (arithmetic44 zz70 zz43 zz654 zz725); exact (arithmetic102 (@Rules.L false zz64) (@Rules.L false zz48) (@Rules.L false (2 : ℝ)) (@Rules.L false zz62) zz45 (@Rules.L false zz54) zz41 (@Rules.L false zz50) (@Rules.L false zz52) (@Rules.L false zz37) zz47 (@Rules.L false zz45) (@Rules.L false zz43) (@Rules.L false zz41) (@Rules.L false zz39) (@Rules.L false zz35) zz34 zz32 (@Rules.L false zz74) (@Rules.L false zz70) (@Rules.Scale.K false 2 1) (@Rules.Scale.K false 8 1) (@Rules.L false zz66) (@Rules.Scale.K false 10000000000 1) (@Rules.Scale.K false 9765625 1) (@Rules.Scale.K false 5 1) (@Rules.L false (L : ℝ)) (@Rules.L false zz32) (@liftLt false zz64 zz48 (@Asym.realNLe zz48 (1 / p.X ^ 70 : ℝ) aHx0) (@chainSW (0 : ℝ) zz37 zz64 (((zz345.2).1) ((zz351.1) zz359)) (@RealTerm.eqGe zz64 zz37 zz364))) zz380 ((@Rules.log_two_false).1) (zz397.2) (zz353.2) ((zz413.2).1) (@Rules.compareEq false zz64 zz37 zz364) ((@Rules.exp_false zz47).2) ((((@slit false zz43 zz436 rfl).2).2).1) ((((@slit false zz39 zz448 rfl).2).2).1) (zz345.1) (@Rules.neg_rule (L / (8 * (p.s : ℝ)) / 2 : ℝ)) ((zz351.2).1) (@Rules.Scale.linear zz34 zz484 false 1 1 (@Rules.Scale.right zz484 (2⁻¹ : ℝ) false 1 2 (@Rules.Scale.inv (2 : ℝ) false 2 1 (@Rules.Scale.nat 2)))) (zz496.1) (@Rules.Scale.K2 false) (@Rules.Scale.Kpower false 8 3 2 rfl) (@Rules.Scale.liftUnit false zz66 false 10000000000 1 zz520) (@Rules.Scale.Kproduct false 10000000000 10 2 9765625 rfl rfl) (@Rules.Scale.Kpower false 9765625 10 5 rfl) ((@Rules.Scale.enclose false 5 256 594 595 rfl rfl).1) (@liftLe false zz66 zz43 zz556 zz590) (@liftLe false zz62 zz39 (zz356.1) (zz397.1)) (@liftLe false zz54 zz52 zz358 zz354) ((((@Rules.log_rules false zz45).2).1) ((@seven zz43 zz436 (@Rules.powEven 150)).1)) ((((@Rules.log_rules false zz41).2).1) ((@seven zz39 zz448 (@Rules.powEven 5000)).1)) (((@Rules.Scale.lift false zz70 zz43 false 8 1 zz651 rfl).1) zz654) (@liftLe false zz50 (L : ℝ) hL zz662) ((((@Rules.log_rules false zz32).2).1) (((zz680.1) (@chainWW (0 : ℝ) zz50 (L : ℝ) ((@Rules.powEvenRules zz52 zz411 (@Rules.powEven 50)).1) hL)) ((((zz688.2).2).1) zz728))) ((((((((zz680.2).2).2).2).2).2).1) (((zz676.1) (@chainSW (0 : ℝ) zz50 (L : ℝ) zz662 hL)) ((zz688.1) zz753)))))))

variable {P : PacketSys (G p.s ℤ)}
  (hL : p.X ^ 100 ≤ L) (hm : (m : ℝ) ≤ 12 * (p.s : ℝ) ^ 2 / (1 / p.X ^ 80) ^ 2)
  (fit : Fits p.s p.σ.a (1 / p.X ^ 80) p.q m ν)

include hL in
set_option maxRecDepth 2400 in
set_option maxHeartbeats 850000 in
lemma initial_match {x : G p.s ℤ} (hx : Tiny (p.X ^ 10) x) :
    Match (fun b : (Box p.s L × Slot m ν) => b.1.val) (fun b => b.1.val * x) (1 / p.X ^ 70) :=
  match_batch fun _ => stable hL (hx.mono (pow_le_pow_right₀ p.one_le_X (by decide)))

include hL hm fit

set_option maxRecDepth 2400 in
set_option maxHeartbeats 850000 in
lemma card (hL' : L ≤ p.X ^ 101) (hm₀ : 0 < m) (hν₀ : 0 < ν) :
    log (Fintype.card (Box p.s L × Slot m ν)) ≤ p.X ^ 200 := by
  simp only [Hermite.Slot, Fintype.card_prod, Fintype.card_fin]
  exact (Classical.byContradiction (fun aHx0 => (by let zz24 := (@Rules.L false (L : ℝ)); let zz57 := (p.X ^ 101 : ℝ); let zz53 := (@Rules.L false (2 : ℝ)); let zz49 := (Real.exp (spow p.s 300) : ℝ); let zz50 := (@Rules.L false zz49); let zz45 := (spow p.s 300 : ℝ); let zz43 := (Real.exp (spow p.k 10000) : ℝ); let zz44 := (@Rules.L false zz43); let zz40 := (spow p.k 10000 : ℝ); let zz38 := (p.X : ℝ); let zz39 := (@Rules.L false zz38); let zz54 := (p.X ^ 200 : ℝ); let zz55 := (@Rules.L false zz54); let zz51 := (@Rules.L false zz45); let zz47 := ((p.s : ℝ) : ℝ); let zz48 := (@Rules.L false zz47); let zz46 := (@Rules.L false zz40); let zz41 := ((p.k : ℝ) : ℝ); let zz42 := (@Rules.L false zz41); let zz36 := ((p.s : ℝ) ^ 3 : ℝ); let zz37 := (@Rules.L false zz36); let zz35 := (@Rules.Scale.K false 4 1); let zz30 := (@Rules.Scale.K false 2 1); let zz25 := (4 * (p.s : ℝ) ^ 3 : ℝ); let zz26 := (@Rules.L false zz25); let zz27 := (4 * (p.s : ℝ) ^ 3 * L : ℝ); let zz28 := (@Rules.L false zz27); let zz31 := (↑(Fintype.card (Box p.s L)) : ℝ); let zz32 := (@Rules.L false zz31); let zz254 := (p.X ^ 100 : ℝ); let zz258 := ((@Rules.npowLit false zz38 (100 : ℕ) rfl).2); let zz260 := (@Rules.exp_false zz40); let zz261 := (zz260.1); let zz262 := (boundsSafe p); let zz263 := (zz262.2); let zz264 := (zz263.2); let zz265 := (zz264.1); let zz266 := (@chainSW (0 : ℝ) zz43 zz38 zz261 zz265); let zz267 := ((zz258.1) zz266); let zz269 := (@chainSW (0 : ℝ) zz254 (L : ℝ) zz267 hL); let zz275 := (@Rules.one_rule); let zz284 := (@Rules.log_two_false); let zz285 := (zz284.2); let zz290 := (@Rules.exp_false zz45); let zz291 := (zz290.2); let zz296 := (zz260.2); let zz317 := (200 : ℕ); let zz319 := ((@Rules.npowLit false zz38 zz317 rfl).2); let zz321 := ((zz319.2).1); let zz329 := (300 : ℕ); let zz331 := ((@slit false zz47 zz329 rfl).2); let zz333 := ((zz331.2).1); let zz340 := (10000 : ℕ); let zz344 := ((((@slit false zz41 zz340 rfl).2).2).1); let zz353 := ((@Rules.npowLit false zz47 (3 : ℕ) rfl).2); let zz355 := ((zz353.2).1); let zz366 := (@Rules.Scale.Kpower false 4 2 2 rfl); let zz371 := (@Rules.Scale.K2 false); let zz379 := (@liftLe false zz49 zz41 (zz263.1) (zz290.1)); let zz383 := (@liftLe false zz43 zz38 zz265 zz261); let zz401 := ((((@Rules.log_rules false zz45).2).1) ((@seven zz47 zz329 (@Rules.powEven 150)).1)); let zz418 := ((@seven zz41 zz340 (@Rules.powEven 5000)).1); let zz419 := ((((@Rules.log_rules false zz40).2).1) zz418); let zz429 := (@Rules.Scale.left (4 : ℝ) zz36 false 4 1 (@Rules.Scale.nat 4)); let zz433 := (10 ^ 10 : ℝ); let zz469 := (@Rules.Scale.pow (10 : ℝ) (10 : ℕ) 10 1 (@Rules.Scale.nat 10)); let zz473 := (arithmetic18 zz433 zz275 (@Rules.Scale.linear zz433 (1 : ℝ) false 10000000000 0 zz469)); let zz474 := (zz262.1); let zz475 := (@chainSW (0 : ℝ) zz433 zz47 zz473 zz474); let zz476 := ((zz353.1) zz475); let zz477 := (((@Rules.Scale.lift false zz25 zz36 false 4 1 zz429 rfl).1) zz476); let zz485 := (@Rules.mul_rules false zz25 (L : ℝ)); let zz530 := (arithmetic104 zz25 zz36 zz476 (@Rules.Scale.linear zz25 zz36 false 4 0 zz429)); let zz533 := ((((((((((((zz485.2).2).2).2).2).2).2).2).2).2).1) (((zz485.1) zz530) zz269)); let zz542 := (@Rules.L false (1 : ℝ)); let zz605 := (@Rules.log_one_rule false); let zz643 := (arithmetic25 zz53 zz285); let zz701 := (@Rules.L false zz433); let zz733 := (@Rules.Scale.K false 10000000000 1); let zz764 := (@Rules.Scale.K false 9765625 1); let zz853 := (zz284.1); let zz860 := (arithmetic15 zz30 zz53 zz853 zz371); let zz873 := (@Rules.Scale.K false 5 1); let zz958 := ((@Rules.Scale.enclose false 5 256 594 595 rfl rfl).1); let zz962 := (arithmetic17 zz873 zz53 zz853 zz958); let zz969 := (@Rules.Scale.Kpower false 9765625 10 5 rfl); let zz973 := (arithmetic16 zz764 zz873 zz962 zz969); let zz983 := (@Rules.Scale.Kproduct false 10000000000 10 2 9765625 rfl rfl); let zz988 := (arithmetic14 zz733 zz30 zz764 zz860 zz973 zz983); let zz992 := (@Rules.Scale.liftUnit false zz433 false 10000000000 1 zz469); let zz996 := (arithmetic13 zz701 zz733 zz988 zz992); let zz1000 := (@liftLe false zz433 zz47 zz474 zz473); let zz1004 := (arithmetic12 zz48 zz701 zz996 zz1000); let zz1013 := (arithmetic11 zz51 zz48 zz1004 zz333); let zz1021 := (arithmetic24 zz542 zz53 zz51 (@RealTerm.eqLe zz542 (0 : ℝ) zz605) zz643 zz1013 zz275); let zz1030 := (Fintype.card (Box p.s L) : ℕ); let zz1041 := (@chainWS (0 : ℝ) (↑0 : ℝ) zz31 (@RealTerm.eqGe (↑0 : ℝ) (0 : ℝ) (@Rules.Scale.zeroLinear (↑0 : ℝ) (1 : ℝ) false 1 (@Rules.Scale.nat (0 : ℕ)))) ((@Asym.natLt (0 : ℕ) zz1030 (show 0 < Fintype.card (Box p.s L) from Fintype.card_pos)).1)); let zz1176 := (arithmetic107 zz53 (@RealTerm.weaken (0 : ℝ) (1 : ℝ) zz275) zz853); let zz1178 := (@chainSW (0 : ℝ) zz53 zz30 zz1176 (@RealTerm.eqGe zz30 zz53 zz371)); let zz1235 := (arithmetic108 zz873 zz53 zz1176 zz958); let zz1243 := (arithmetic32 zz764 zz873 zz1235 zz969); let zz1254 := (arithmetic106 zz733 zz30 zz764 zz1178 (@RealTerm.weaken (0 : ℝ) zz764 zz1243) zz983); let zz1265 := (arithmetic21 zz37 zz48 (@chainSW (0 : ℝ) zz701 zz48 (@chainSW (0 : ℝ) zz733 zz701 zz1254 (@RealTerm.eqGe zz701 zz733 zz992)) zz1000) zz355); let zz1294 := (arithmetic109 zz35 zz30 zz1178 zz366); let zz1304 := (arithmetic105 zz26 zz37 zz35 zz1265 (@RealTerm.weaken (0 : ℝ) zz35 zz1294) zz477); let zz1307 := (@Rules.L false zz254); let zz1343 := (arithmetic110 zz1307 zz39 (@chainWW (0 : ℝ) zz44 zz39 (@chainWW (0 : ℝ) zz40 zz44 zz418 (@RealTerm.eqGe zz44 zz40 zz296)) zz383) ((zz258.2).1)); let zz1354 := (arithmetic105 zz28 zz26 zz24 zz1304 (@chainWW (0 : ℝ) zz1307 zz24 zz1343 (@liftLe false zz254 (L : ℝ) hL zz267)) zz533); let zz1366 := ((zz319.1) zz266); let zz1418 := ((p.q : ℝ) : ℝ); let zz1422 := (p.H ^ 4 : ℝ); let zz1424 := (p.H : ℝ); let zz1426 := (spow p.X 1000 : ℝ); let zz1409 := (↑(Fintype.card (Box p.s L) * (m * ν)) : ℝ); let zz1410 := (@Rules.L false zz1409); let zz1437 := (↑(Fintype.card (Box p.s L)) * ↑(m * ν) : ℝ); let zz1412 := (((1 / p.X ^ 80) ^ 2)⁻¹ : ℝ); let zz1444 := ((1 / p.X ^ 80) ^ 2 : ℝ); let zz1405 := (1 * (p.X ^ 80)⁻¹ : ℝ); let zz1439 := ((p.X ^ 80)⁻¹ : ℝ); let zz1442 := ((p.s : ℝ) ^ 2 : ℝ); let zz1434 := (p.X ^ 80 : ℝ); let zz1420 := (↑(Fintype.card (Box p.s L)) * ((m : ℝ) * (ν : ℝ)) : ℝ); let zz1416 := (12 * (p.s : ℝ) ^ 2 * ((1 / p.X ^ 80) ^ 2)⁻¹ : ℝ); let zz1407 := (1 / p.X ^ 80 * (p.q : ℝ) : ℝ); let zz1414 := (12 * (p.s : ℝ) ^ 2 : ℝ); let zz1432 := ((m : ℝ) * (ν : ℝ) : ℝ); let zz1754 := (zz264.2); let zz1759 := (1 / p.X ^ 80 : ℝ); let zz1765 := ((((((@Rules.mul_rules false zz1759 zz1418).2).2).2).2).2); let zz1767 := (@Rules.inv_rules false zz1434); let zz1780 := (@Rules.Scale.linear zz1405 zz1439 false 1 0 (@Rules.Scale.left (1 : ℝ) zz1439 false 1 1 (@Rules.Scale.one))); let zz1788 := (@chainWS (0 : ℝ) (↑0 : ℝ) ((ν : ℝ) : ℝ) (@RealTerm.eqGe (↑0 : ℝ) (0 : ℝ) (@Rules.Scale.zeroLinear (↑0 : ℝ) (1 : ℝ) false 1 (@Rules.Scale.nat (0 : ℕ)))) ((@Asym.natLt (0 : ℕ) (ν : ℕ) hν₀).1)); let zz1790 := (@chainSW (0 : ℝ) ((ν : ℝ) : ℝ) zz1407 zz1788 fit.many); let zz1832 := (@Asym.realNLe (log ↑(Fintype.card (Box p.s L) * (m * ν)) : ℝ) zz54 aHx0); let zz1914 := ((@Rules.npowLit false zz47 (2 : ℕ) rfl).2); let zz2017 := (@chainWS (0 : ℝ) (↑0 : ℝ) ((m : ℝ) : ℝ) (@RealTerm.eqGe (↑0 : ℝ) (0 : ℝ) (@Rules.Scale.zeroLinear (↑0 : ℝ) (1 : ℝ) false 1 (@Rules.Scale.nat (0 : ℕ)))) ((@Asym.natLt (0 : ℕ) (m : ℕ) hm₀).1)); let zz2106 := (@Rules.mul_rules false ((m : ℝ) : ℝ) ((ν : ℝ) : ℝ)); let zz2120 := (((zz2106.1) zz2017) zz1788); let zz2129 := (@Rules.mul_rules false zz31 zz1432); let zz2157 := (arithmetic111 zz54 zz32 (@Rules.L false zz1418) (@Rules.L false zz1422) zz53 (@Rules.L false zz1424) (@Rules.L false zz1426) zz1410 zz50 zz45 zz44 zz40 zz39 zz55 (@Rules.L false zz1437) zz51 zz48 zz46 zz42 (@Rules.L false zz1412) (@Rules.L false zz1444) (@Rules.L false zz1405) (@Rules.L false zz1439) (@Rules.L false zz1442) (@Rules.Scale.K false 12 1) zz30 (@Rules.Scale.K false 3 1) (@Rules.L false zz1434) (@Rules.L false zz1420) (@Rules.L false ((m : ℝ) : ℝ)) (@Rules.L false zz1416) (@Rules.L false ((ν : ℝ) : ℝ)) (@Rules.L false zz1407) (@Rules.L false zz1410) (@Rules.L false zz1414) (@Rules.L false zz1432) (@liftLe false zz1418 zz1422 (((zz1754.2).2).1) (@RealTerm.notLe zz1418 (0 : ℝ) (@revLe (@RealTerm.le zz1418 (0 : ℝ)) zz1407 (0 : ℝ) ((zz1765.1) (@chainWW (0 : ℝ) zz1439 zz1405 (((((zz1767.2).2).2).1) ((@Rules.powEvenRules zz38 (80 : ℕ) (@Rules.powEven 40)).1)) (@RealTerm.eqGe zz1405 zz1439 zz1780))) zz1790))) zz275 zz285 (@Rules.compareEq false zz1424 zz1426 (zz1754.1)) zz1832 zz291 zz296 ((((@slit false zz38 (1000 : ℕ) rfl).2).2).1) ((((@Rules.npowLit false zz1424 (4 : ℕ) rfl).2).2).1) zz321 (@Rules.compareEq false zz1409 zz1437 (@Rules.nat_mul zz1030 (m * ν : ℕ))) zz333 zz344 ((@Rules.inv_rules false zz1444).1) (@Rules.compareEq false zz1405 zz1439 zz1780) ((zz1914.2).1) ((((@Rules.npowLit false zz1759 (2 : ℕ) rfl).2).2).1) (@Rules.Scale.Kproduct false 12 2 2 3 rfl rfl) (zz1767.1) zz371 ((@Rules.Scale.enclose false 3 256 405 406 rfl rfl).2) ((((@Rules.npowLit false zz38 (80 : ℕ) rfl).2).2).1) (@Rules.compareEq false zz1437 zz1420 (@Monomial.Proof.dist zz31 (↑(m * ν) : ℝ) zz1432 zz1437 zz1420 (@Monomial.Proof.rfl' zz1437) (@Monomial.Proof.rfl' zz1420) (@Rules.nat_mul (m : ℕ) (ν : ℕ)))) zz379 zz383 zz401 zz419 (@liftLe false ((m : ℝ) : ℝ) zz1416 hm zz2017) (@liftLe false ((ν : ℝ) : ℝ) zz1407 fit.many zz1788) ((((@Rules.log_rules false zz1410).2).1) (@RealTerm.weaken (0 : ℝ) zz1410 (@chainWS (0 : ℝ) zz54 zz1410 ((@Rules.powEvenRules zz38 zz317 (@Rules.powEven 100)).1) zz1832))) (@liftLt false zz54 zz1410 zz1832 zz1366) (((((((((((((@Rules.mul_rules false zz1414 zz1412).2).2).2).2).2).2).2).2).2).2).1) (@chainSW (0 : ℝ) ((m : ℝ) : ℝ) zz1416 zz2017 hm)) (((((((zz1765.2).2).2).2).2).1) zz1790) (((@Rules.Scale.lift false zz1414 zz1442 false 12 1 (@Rules.Scale.left (12 : ℝ) zz1442 false 12 1 (@Rules.Scale.nat 12)) rfl).1) ((zz1914.1) zz475)) ((((((((((((zz2106.2).2).2).2).2).2).2).2).2).2).1) zz2120) ((((((((((((zz2129.2).2).2).2).2).2).2).2).2).2).1) (((zz2129.1) zz1041) zz2120)) (@RealTerm.notLe zz45 (18446744073709551616 * (1 : ℝ)) (@revLe (@RealTerm.le zz45 (18446744073709551616 * (1 : ℝ))) zz51 (zz542 + (64 * zz53)) (@Rules.compareLe false false false 0 64 zz45 (1 : ℝ) ((zz331.1) zz475)) zz1021))); exact (arithmetic103 zz24 (@Rules.L false zz57) zz53 zz50 zz45 zz44 zz40 zz39 zz55 zz51 zz48 zz46 zz42 zz37 zz35 zz30 zz26 zz28 (@Rules.L false zz32) (@liftLe false (L : ℝ) zz57 hL' zz269) zz275 zz285 zz291 zz296 ((((@Rules.npowLit false zz38 (101 : ℕ) rfl).2).2).1) zz321 zz333 zz344 zz355 zz366 zz371 zz379 zz383 zz401 zz419 zz477 zz533 (@RealTerm.notLe zz45 (18446744073709551616 * (1 : ℝ)) (@revLe (@RealTerm.le zz45 (18446744073709551616 * (1 : ℝ))) zz51 (zz542 + (64 * zz53)) (@Rules.compareLe false false false 0 64 zz45 (1 : ℝ) ((zz331.1) zz475)) zz1021)) (@Rules.weak_le false zz32 zz27 (Box.card_bound (scales hL)) (@chainWW (0 : ℝ) zz542 zz32 (@RealTerm.eqGe zz542 (0 : ℝ) zz605) (@liftLe false (1 : ℝ) zz31 (((@Rules.nat_rules zz1030).2) zz1041) zz275)) (@RealTerm.weaken (0 : ℝ) zz28 zz1354)) (@Rules.compareLe false false false 0 2 zz54 zz32 zz1366 zz2157)))))

end
end OAI.NumberTheory.ABC.Effective.Fold
end
end
