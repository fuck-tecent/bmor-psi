import Conjectures.Erdos.P1110.Entropy
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.Tuple.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Conjectures.Erdos.P1110.ResiduesPart1

-- Adapted for the Goldbach research desk from Erdos 1110 by Ben Cresswell, copyright 2026.
-- Licensed under the Apache License, Version 2.0. Upstream revision 4c889214cbaad7d085bdf2564ce9f07e040a1dc6.
-- The generating set and representability predicate are adapted from Formal Conjectures.
-- Copyright 2026 The Formal Conjectures Authors, also under the Apache License, Version 2.0.
-- The adaptation reorganizes source modules, omits optional material and uses the desk's module naming.

section MenuTerminal

namespace Erdos1110.Menu
open Finset

variable {p q A a t r h w k v x y c z P Q R : ℕ} {D E : Finset ℕ}

theorem Supply.pair (hs : Supply A Q 2 1 D)
    (hA : 0 < A) (hQ : 0 < Q) (hv : v ≡ 1 [MOD A]) :
    ∃ E ⊆ insert v (insert (v + A * Q) D), Balanced A Q 2 1 E ∧ ExactPair A Q E := by
  obtain ⟨j, hj⟩ := extend hA hQ hv.symm
  choose f hf hg using fun i : Fin Q => hs _ (label_cover A 1 i)
  let g (i : Fin Q) (b : Fin 2) :=
    if i = j then v + A*Q*b.val else f i b
  have hgi (i : Fin Q) : Function.Injective (g i) := by
    intro b b' he
    by_cases h : i = j
    · simp only [g, ite_eq_left h] at he
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hA hQ) (Nat.add_left_cancel he))
    · simp only [g, ite_eq_right h] at he
      exact hf i he
  have hgc (i : Fin Q) (b : Fin 2) : g i b ≡ 1 + A * i.val [MOD A * Q] := by
    by_cases h : i = j
    · subst i
      simp only [g, ite_true]
      have he := (dvd_mul_right (A*Q) b.val).modEq_zero_nat.add_left v
      rw [add_zero] at he
      exact he.trans hj.symm
    · simp only [g, ite_eq_right h]
      exact (hg i b).2

  refine ⟨(univ : Finset (Fin Q × Fin 2)).image (Function.uncurry g),
    ?_, (enumerate hA hQ g hgi hgc).1, v, ?_, ?_⟩
  · apply image_subset_iff.mpr
    rintro ⟨i,b⟩ _
    change g i b ∈ _
    by_cases h : i = j
    · have hb : b.val = 0 ∨ b.val = 1 := by omega
      rcases hb with hb | hb <;> simp [g,h,hb]
    · exact mem_insert_of_mem (mem_insert_of_mem (by simpa [g,h] using (hg i b).1))
  · exact mem_image.mpr ⟨(j,0), mem_univ _, by simp [Function.uncurry,g]⟩
  · exact mem_image.mpr ⟨(j,1), mem_univ _, by simp [Function.uncurry,g]⟩

theorem terminal (s : MenuSeed p q A a t r) :
    ∃ (J : ℕ) (D : Finset ℕ), q^(2*t) < p^J ∧ (∀ d ∈ D, BoxRep p q J (2*t) d ∧ d < p^J) ∧
      Balanced A (q^(2*t)) 2 1 D ∧ ExactPair A (q^(2*t)) D := by
  obtain ⟨v, hv, hvb, hvb'⟩ := s.pair
  obtain ⟨D, hd, hb, _, _⟩ := seed_group s 2 (by decide) (k := 2) (by decide)
  rw [Nat.mul_comm t 2] at hd hb
  have hp := Nat.zero_lt_of_lt s.hq
  obtain ⟨E, hE, hh, he⟩ := hd.pair (Nat.zero_lt_of_lt s.hA) (Nat.pow_pos hp) hv
  let J := E.sup id + (r*2)*2 + 10 + q^(2*t)
  refine ⟨J, E, ?_, ?_, hh, he⟩
  · exact lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_pow_self s.hp)

  intro d hd'
  refine ⟨?_, ?_⟩
  · have hm := hE hd'
    simp only [mem_insert] at hm
    rcases hm with rfl | rfl | hdD
    · exact hvb.mono (by dsimp [J]; omega) le_rfl
    · exact hvb'.mono (by dsimp [J]; omega) le_rfl
    · exact (hb _ hdD).mono (by dsimp [J]; omega) le_rfl
  · have hl : d ≤ E.sup id := le_sup (f := id) hd'
    exact lt_of_le_of_lt (by dsimp [J]; omega : d ≤ J) (Nat.lt_pow_self s.hp)

theorem ExactPair.join (he : ExactPair A R E) (hd : D.Nonempty) (P Q : ℕ) :
    ExactPair A (Q * R) (joinMenu P Q D E) := by
  obtain ⟨v, hv, hv'⟩ := he
  obtain ⟨d, hd'⟩ := hd
  exact ⟨P*d + Q*v, mem_joinMenu.mpr ⟨_,hd',_,hv,rfl⟩,
    mem_joinMenu.mpr ⟨_,hd',_,hv',by ring⟩⟩

theorem patch (s : MenuSeed p q A a t r)
    (hd : Physical p q A a h w D) (hcap : ∀ d ∈ D, d < p^h)
    (hne : D.Nonempty) (hb : Balanced A (q^w) k (p^h*a) D)
    {J : ℕ} (hE : ∀ d ∈ E, BoxRep p q J (2*t) d ∧ d < p^J)
    (he : Balanced A (q^(2*t)) 2 1 E) (hex : ExactPair A (q^(2*t)) E)
    (hJ : q^(2*t) < p^J) :
    ∃ S : Finset ℕ, Physical p q A a (h+J+r) (w+2*t) S ∧
      (∀ d ∈ S, d < p^(h+J+r)) ∧
      Balanced A (q^(w+2*t)) (k*2) (p^(h+J+r)*a) S ∧ ExactPair A (q^(w+2*t)) S := by
  let S := joinMenu (p^J) (q^w) D E
  have hi : Set.InjOn (fun x => x % p^J) (E : Set ℕ) := by
    intro x hx y hy heq
    exact Nat.ModEq.eq_of_lt_of_lt heq (hE _ hx).2 (hE _ hy).2

  have hp := Nat.zero_lt_of_lt s.hp
  have hq := Nat.zero_lt_of_lt s.hq
  have hw : 0 < q^w := Nat.pow_pos hq
  have hj : 0 < p^J := Nat.pow_pos hp
  have hP : q^(w+2*t) < p^(h+J+r) := by
    rw [pow_add q]
    have hh : q^w * q^(2*t) < p^h * p^J :=
      (Nat.mul_le_mul_right _ hd.drift.le).trans_lt (Nat.mul_lt_mul_of_pos_left hJ (Nat.pow_pos hp))
    rw [← pow_add p h J] at hh
    exact hh.trans_le (Nat.pow_le_pow_right hp (Nat.le_add_right _ _))
  have hb' := hb.join he (Nat.zero_lt_of_lt s.hA) hw (Nat.pow_pos hq) hj
    ((s.coprime.mul_left (s.hc.symm.pow_left w)).pow_right J) hd.peel hi
  rw [← pow_add q] at hb'
  have hcos : p^J * (p^h * a) + q^w * 1 ≡ p^(h+J+r)*a [MOD A] := by
    have hper := (s.period.of_mul_right (q^t)).symm
    have h1 := hd.width.modEq_zero_nat.add_left (p^J * (p^h * a))
    rw [add_zero] at h1
    rw [mul_one, pow_add p (h+J) r]
    apply h1.trans
    have h2 := (hper.mul_left (p^(h+J))).mul_right a
    rw [mul_one] at h2
    rw [← mul_assoc (p^J) (p^h) a, ← pow_add p J h, add_comm J h]
    exact h2
  have hbal : Balanced A (q^(w+2*t)) (k*2) (p^(h+J+r)*a) S :=
    ⟨fun d hh => (hb'.1 d hh).trans hcos, fun z hz => hb'.2 z (hz.trans hcos.symm)⟩

  have cap (z : ℕ) (hz : z ∈ S) : z < p^(h+J+r) := by
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_joinMenu.mp hz
    have hu := Nat.mul_lt_mul_of_pos_left (hcap x hx) hj
    have hv := (Nat.mul_le_mul_right y hd.drift.le).trans_lt
      (Nat.mul_lt_mul_of_pos_left (hE y hy).2 (Nat.pow_pos hp))
    rw [mul_comm (p^J) (p^h)] at hu
    have hpr : 2 ≤ p^r := (show 2 ≤ p from s.hp).trans (Nat.le_self_pow s.hr.ne' p)
    rw [pow_add p (h+J) r, pow_add p h J]
    exact (Nat.add_lt_add hu hv).trans_le
      (by simpa only [mul_two] using Nat.mul_le_mul_left (p^h * p^J) hpr)
  refine ⟨S, ⟨hP, hd.width.trans (pow_dvd_pow q (Nat.le_add_right _ _)),
    ?_, ?_, hbal.1⟩, cap, hbal, ?_⟩
  · intro d hx
    exact (joinMenu_box s.hp s.hq s.hc hd.box (fun _ h => (hE _ h).1) d hx).mono
      (Nat.le_add_right _ _) le_rfl
  · intro x hx y hy hxy
    exact Nat.ModEq.eq_of_lt_of_lt hxy (cap _ hx) (cap _ hy)
  · rw [pow_add q]
    exact hex.join hne _ _

end Erdos1110.Menu

end MenuTerminal

section PricePatch

open Real Finset

namespace Erdos1110.Menu

def CoreMenus (p q A a : ℕ) (c : ℝ) : Prop :=
  ∀ B : ℝ, ∃ (h w k : ℕ) (D : Finset ℕ), 0 < w ∧ 0 < k ∧ Physical p q A a h w D ∧
    (∀ d ∈ D, d < p^h) ∧ Balanced A (q^w) k (p^h*a) D ∧
    B < Price.physicalDrift p q h w ∧
    c * Price.physicalDrift p q h w + B < Real.log (k:ℝ)

variable {p q A a t r h w : ℕ} {c : ℝ}

private lemma three_of_drift (hp : 1 < p) (hq : 1 < q)
    (he : Real.log 3 < Price.physicalDrift p q h w) : 3*q^w ≤ p^h := by
  have hP : 0 < ((p^h:ℕ):ℝ) := by exact_mod_cast Nat.pow_pos (Nat.zero_lt_of_lt hp)
  have hQ : 0 < ((q^w:ℕ):ℝ) := by exact_mod_cast Nat.pow_pos (Nat.zero_lt_of_lt hq)
  have h₃ : (3:ℝ) * ((q^w:ℕ):ℝ) < ((p^h:ℕ):ℝ) := by
    rw [← Real.log_lt_log_iff (by positivity) hP, Real.log_mul (by norm_num) hQ.ne']
    exact lt_sub_iff_add_lt.mp he
  exact_mod_cast h₃.le

theorem core_patch (s : MenuSeed p q A a t r) (hc : 0 < c)
    (h : CoreMenus p q A a c) (B : ℝ) :
    ∃ (h w k : ℕ) (D : Finset ℕ), 0 < w ∧ 0 < k ∧ Physical p q A a h w D ∧
      (∀ d ∈ D, d < p^h) ∧ Balanced A (q^w) k (p^h*a) D ∧ ExactPair A (q^w) D ∧
      3*q^w ≤ p^h ∧ B < Price.physicalDrift p q h w ∧
      c * Price.physicalDrift p q h w + B < Real.log (k:ℝ) := by
  obtain ⟨J,E,hJ,hE,he,hex⟩ := terminal s
  let Δ := Price.physicalDrift p q (J+r) (2*t)
  have hΔ : 0 < Δ := by
    have hpow := hJ.trans_le (Nat.pow_le_pow_right (Nat.zero_lt_of_lt s.hp)
        (Nat.le_add_right J r))
    exact sub_pos.mpr (Real.log_lt_log
      (by exact_mod_cast Nat.pow_pos (Nat.zero_lt_of_lt s.hq)) (by exact_mod_cast hpow))
  obtain ⟨H,W,k,D,hW,hk,hd,hcap,hb,hB,hcB⟩ := h (max B (log 3) + c*Δ)
  have hne : D.Nonempty := by
    have eq := hb.2 (p^H*a) (Nat.ModEq.refl _)
    rw [← eq] at hk
    obtain ⟨d,hmem⟩ := card_pos.mp hk
    exact ⟨d,(mem_filter.mp hmem).1⟩
  obtain ⟨S,hS,hcap',hb',hex'⟩ := patch s hd hcap hne hb hE he hex hJ
  have hsum : Price.physicalDrift p q (H+J+r) (W+2*t) =
      Price.physicalDrift p q H W + Δ := by
    simp only [Δ, Price.drift_eq, Nat.cast_add]
    ring
  have large : max B (log 3) < Price.physicalDrift p q (H+J+r) (W+2*t) := by
    rw [hsum]
    exact ((lt_add_of_pos_right _ (mul_pos hc hΔ)).trans hB).trans (lt_add_of_pos_right _ hΔ)
  refine ⟨H+J+r, W+2*t, k*2, S, by omega, by omega, hS, hcap', hb', hex',
    three_of_drift s.hp s.hq ((le_max_right _ _).trans_lt large),
    (le_max_left _ _).trans_lt large, ?_⟩
  rw [hsum]
  have hlog : log (k:ℝ) ≤ log ((k*2:ℕ):ℝ) :=
    Real.log_le_log (by exact_mod_cast hk) (by exact_mod_cast (show k ≤ k*2 by omega))
  linarith [le_max_left B (log 3)]

end Erdos1110.Menu

end PricePatch

section MenuSelect

namespace Erdos1110.Menu
open Finset

variable {A a Q R P U V n W S x : ℕ}

theorem shift_join (A a : ℕ) (hP : Q ≤ P) (hU : R ≤ U) :
    U * shift A a P Q + Q * shift A a U R = shift A a (P*U) (Q*R) := by
  unfold shift
  rw [← mul_assoc, ← mul_assoc Q, ← add_mul]
  congr 1
  apply Nat.eq_sub_of_add_eq
  rw [add_assoc, ← mul_add, Nat.sub_add_cancel hU, mul_comm Q U, ← mul_add,
    Nat.sub_add_cancel hP, mul_comm]

theorem word_shift {M D E : ℕ → ℕ}
    (hP : ∀ i < n, Q ≤ M i)
    (hD : ∀ i < n, A * D i = E i + shift A a (M i) Q) :
    Q^n ≤ ∏ i ∈ range n, M i ∧
    A * wordValue Q M D n =
      wordValue Q M E n + shift A a (∏ i ∈ range n, M i) (Q^n) := by
  induction n with
  | zero => simp [shift]
  | succ n ih =>
    obtain ⟨hp,he⟩ := ih (fun i hi => hP i (by omega)) (fun i hi => hD i (by omega))
    have hn := hP n (by omega)
    rw [pow_succ, prod_range_succ]
    refine ⟨Nat.mul_le_mul hp hn, ?_⟩
    rw [wordValue_succ, wordValue_succ, mul_add, mul_left_comm A (M n),
      mul_left_comm A (Q^n), he, hD n (by omega), ← shift_join A a hp hn]
    ring

def offset (A a P V : ℕ) := ((P*V-P)*(A-a)) / A

theorem offset_eq (A a P : ℕ) (hv : 1 ≤ V) (hV : V ≡ 1 [MOD A]) :
    A * offset A a P V = (P*V-P)*(A-a) := by
  have h : P*V ≡ P [MOD A] := by simpa only [mul_one] using hV.mul_left P
  exact Nat.mul_div_cancel' (dvd_mul_of_dvd_left ((Nat.modEq_iff_dvd' (Nat.le_mul_of_pos_right _ hv)).mp h.symm) _)

theorem pad_shift_aux (A a : ℕ) (hP : Q ≤ P) (hU : 1 ≤ U) (hV : 1 ≤ V) :
    shift A a (U*P*V) Q =
      U * shift A a P Q + Q*(U-1)*(A-a) + (U*P*V-U*P)*(A-a) := by
  unfold shift
  rw [← mul_assoc U, ← add_mul, ← add_mul]
  have he : U*(P-Q)+Q*(U-1)+Q = U*P := by
    rw [add_assoc, show Q*(U-1)+Q = U*Q by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hU, mul_comm], ← mul_add,
      Nat.sub_add_cancel hP]
  congr 1
  symm
  apply Nat.eq_sub_of_add_eq
  rw [add_right_comm _ _ Q, he, Nat.add_sub_of_le (Nat.le_mul_of_pos_right _ hV)]

theorem pad_shift (hA : 0 < A) (ha : a ≤ A) (hP : Q ≤ P) (hQ : A ∣ Q)
    (hu : 1 ≤ U) (hv : 1 ≤ V) (hU : U ≡ 1 [MOD A]) (hV : V ≡ 1 [MOD A])
    (hW : A * W = S + shift A a P Q) (hw : W ≡ P*x [MOD Q]) :
    U*S ≡ U*P*V*a [MOD A] ∧
      normDigit A a (U*P*V) Q (U*S) ≡ U*P*x + offset A a (U*P) V [MOD Q] := by
  have hp := (hP.trans (Nat.le_mul_of_pos_left _ hu)).trans (Nat.le_mul_of_pos_right _ hv)
  have hD : A*Q ∣ Q*(U-1)*(A-a) := by
    rw [mul_comm A Q]
    exact dvd_mul_of_dvd_left (mul_dvd_mul_left Q ((Nat.modEq_iff_dvd' hu).mp hU.symm)) _
  have hE : U*S + shift A a (U*P*V) Q ≡ A*(U*P*x + offset A a (U*P) V) [MOD A*Q] := by
    have he : U*S + U*shift A a P Q = A*(U*W) := by
      rw [← mul_add, ← hW, mul_left_comm]
    rw [pad_shift_aux A a hP hu hv, ← add_assoc, ← add_assoc, he, mul_add A,
      offset_eq A a (U*P) hv hV]
    apply Nat.ModEq.add_right
    have hh : A*(U*W) + Q*(U-1)*(A-a) ≡ A*(U*W) [MOD A*Q] := by
      simpa only [add_zero] using hD.modEq_zero_nat.add_left (A*(U*W))
    rw [mul_assoc U P x]
    exact hh.trans ((hw.mul_left U).mul_left' A)
  have hS : U*S ≡ U*P*V*a [MOD A] := by
    apply Nat.ModEq.add_right_cancel' (shift A a (U*P*V) Q)
    exact ((hE.of_mul_right Q).trans (dvd_mul_right _ _).modEq_zero_nat).trans
      (shift_mod ha hp hQ).symm
  refine ⟨hS, Nat.ModEq.mul_left_cancel' hA.ne' ?_⟩
  rw [normDigit_eq ha hp hQ hS]
  exact hE

end Erdos1110.Menu

namespace Erdos1110.Menu
open Finset

variable {p q A a h H w L t r n Q : ℕ} {s : MenuSeed p q A a t r}

structure Pool (s : MenuSeed p q A a t r) (h H w L : ℕ) where
  D : Finset ℕ
  E : Finset ℕ
  normal : Physical p q A a h w D
  extra : Physical p q A a H w E
  enough : q^w ≤ D.card
  many : q^w ≤ L
  tall : h ≤ H
  equal : Balanced A (q^w) L (p^H*a) E

namespace Pool
variable (u : Pool s h H w L)

def height (h H : ℕ) : Option (Fin Q) → ℕ
  | none => h
  | some _ => H

def alphabet : Option (Fin (q^w)) → Finset ℕ
  | none => u.D
  | some i => u.E.filter fun d => normDigit A a (p^H) (q^w) d ≡ i.val [MOD q^w]

theorem physical (i : Option (Fin (q^w))) :
    Physical p q A a (height h H i) w (u.alphabet i) := by
  cases i with
  | none => exact u.normal
  | some i => exact u.extra.subset (filter_subset _ _)

def letters (i : Option (Fin (q^w))) : Finset ℕ :=
  normalize A a (p^(height h H i)) (q^w) (u.alphabet i)

theorem size_none : (u.letters none).card = u.D.card :=
  normalize_card s.ha u.normal.drift.le u.normal.width u.normal.label

theorem size_some (i : Fin (q^w)) : (u.letters (some i)).card = L := by
  have h := u.equal.normalize s.ha (Nat.zero_lt_of_lt s.hA) u.extra.drift.le u.extra.width
    (Nat.pow_pos (Nat.zero_lt_of_lt s.hq))
  have e := h.2 i.val Nat.modEq_one
  rw [one_mul, normalize, filter_image] at e
  exact e

theorem letter_rescue (i : Fin (q^w)) (d : ℕ) (hd : d ∈ u.letters (some i)) :
    d ≡ i.val [MOD q^w] := by
  obtain ⟨d', hd', rfl⟩ := mem_image.mp hd
  exact (mem_filter.mp hd').2

def bank : Bank (q^w) where
  pos := Nat.pow_pos (Nat.zero_lt_of_lt s.hq)
  modulus := fun i => p^(height h H i)
  digits := u.letters
  tall := fun i => (u.physical i).drift
  prime := fun _ => s.hc.symm.pow _ _
  size := by
    intro i
    cases i with
    | none => rw [u.size_none]; exact u.enough
    | some i => rw [u.size_some]; exact u.many
  peel := fun i => normalize_inj s.ha (u.physical i).drift.le (u.physical i).width
    (u.physical i).label (u.physical i).peel
  fixed := fun _ _ => rfl
  rescue := u.letter_rescue

def decode (i : Option (Fin (q^w))) (d : ℕ) :=
  A*d - shift A a (u.bank.modulus i) (q^w)

theorem decode_spec (i : Option (Fin (q^w))) (d : ℕ) (hd : d ∈ u.letters i) :
    u.decode i d ∈ u.alphabet i ∧
    A*d = u.decode i d + shift A a (u.bank.modulus i) (q^w) := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
  have hp := u.physical i
  have he : A * normDigit A a (u.bank.modulus i) (q^w) x =
      x + shift A a (u.bank.modulus i) (q^w) :=
    normDigit_eq s.ha hp.drift.le hp.width (hp.label _ hx)
  unfold decode
  change A * normDigit A a (u.bank.modulus i) (q^w) x - _ ∈ _ ∧
      A * normDigit A a (u.bank.modulus i) (q^w) x =
        A * normDigit A a (u.bank.modulus i) (q^w) x - shift A a (u.bank.modulus i) (q^w) +
          shift A a (u.bank.modulus i) (q^w)
  rw [he, Nat.add_sub_cancel]
  exact ⟨hx,rfl⟩

def cap : ℕ := max (u.D.sup id) (u.E.sup id)

theorem le_cap (i : Option (Fin (q^w))) (d : ℕ) (hd : d ∈ u.alphabet i) :
    d ≤ u.cap := by
  cases i with
  | none => exact le_max_of_le_left (le_sup (f := id) hd)
  | some _ => exact le_max_of_le_right (le_sup (f := id) (mem_filter.mp hd).1)

def active (h H : ℕ) (χ : Profile Q) (n : ℕ) := ∑ i ∈ range n, height h H (χ i)

theorem active_eq (χ : Profile Q) (n : ℕ) (hh : h ≤ H) :
    active h H χ n = n*h + rescues n χ*(H-h) := by
  unfold active rescues
  have he : n*h = ∑ _i ∈ range n, h := by rw [sum_const, smul_eq_mul, card_range]
  rw [sum_mul, he, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases χ i <;> simp [increment,height,Nat.add_sub_of_le hh]

theorem mult_eq (χ : Profile (q^w)) (n : ℕ) :
    mult (u.bank.P χ) n = p^(active h H χ n) := by
  change (∏ i ∈ range n, p^(height h H (χ i))) = _
  rw [Finset.prod_pow_eq_pow_sum]
  rfl

end Pool
end Erdos1110.Menu

namespace Erdos1110.Menu.Pool
open Finset

variable {p q A a h H w L t r n x J K T : ℕ} {s : MenuSeed p q A a t r}
  (u : Pool s h H w L) (χ : Profile (q^w))

def target (n x : ℕ) :=
  fiberSet (q^w) (u.bank.P χ) (u.bank.W χ) n (mult (u.bank.P χ) n * x)

theorem target_letter {d : Fin n → ℕ} (hd : d ∈ u.target χ n x) (i : ℕ) (hi : i < n) :
    rawWord d i ∈ u.letters (χ i) := by
  rw [rawWord, dite_eq_left hi]
  exact Fintype.mem_piFinset.mp (mem_filter.mp hd).1 ⟨i,hi⟩

theorem recover {d e : Fin n → ℕ} (hd : d ∈ u.target χ n x) (he : e ∈ u.target χ n x)
    (hw : wordValue (q^w) (u.bank.P χ) (rawWord d) n =
      wordValue (q^w) (u.bank.P χ) (rawWord e) n) : d = e := by
  have hh := wordValue_peel (Q := q^w) (P := u.bank.P χ) (n := n)
    (D := rawWord d) (E := rawWord e)
    (fun i _ => u.bank.pos.trans (u.bank.tall (χ i)))
    (fun i _ => (u.bank.prime (χ i)).symm)
    (fun i hi => u.bank.peel (χ i) (u.target_letter χ hd i hi)
      (u.target_letter χ he i hi)) (by rw [hw])
  funext i
  simpa only [rawWord, dite_eq_left i.isLt] using hh i.val i.isLt

def rawPhysical (d : Fin n → ℕ) (i : ℕ) := u.decode (χ i) (rawWord d i)

def value (d : Fin n → ℕ) :=
  wordValue (q^w) (u.bank.P χ) (u.rawPhysical χ d) n

theorem value_shift {d : Fin n → ℕ} (hd : d ∈ u.target χ n x) :
    (q^w)^n ≤ p^(active h H χ n) ∧
    A*wordValue (q^w) (u.bank.P χ) (rawWord d) n =
      u.value χ d + shift A a (p^(active h H χ n)) ((q^w)^n) := by
  rw [← u.mult_eq]
  exact word_shift (fun i _ => (u.bank.tall (χ i)).le)
    (fun i hi => (u.decode_spec (χ i) _ (u.target_letter χ hd i hi)).2)

theorem value_inj (n x : ℕ) :
    Set.InjOn (u.value χ) (u.target χ n x : Set (Fin n → ℕ)) := by
  intro d hd e he hv
  apply u.recover χ hd he
  apply Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt s.hA)
  rw [(u.value_shift χ hd).2, (u.value_shift χ he).2, hv]

theorem value_box {d : Fin n → ℕ} (hd : d ∈ u.target χ n x) :
    BoxRep p q (active h H χ n) (w*n) (u.value χ d) :=
  wordValue_box (H := fun i => height h H (χ i)) s.hp s.hq s.hc (fun i hi =>
    (u.physical (χ i)).box _ (u.decode_spec (χ i) _ (u.target_letter χ hd i hi)).1)

def padded (K : ℕ) (d : Fin n → ℕ) :=
  p^(K-active h H χ n) * u.value χ d

theorem padded_inj (n x K : ℕ) :
    Set.InjOn (u.padded χ K) (u.target χ n x : Set (Fin n → ℕ)) := by
  intro d hd e he hv
  exact u.value_inj χ n x hd he (Nat.eq_of_mul_eq_mul_left
    (Nat.pow_pos (Nat.zero_lt_of_lt s.hp)) hv)

theorem padded_spec (hn : 0 < n) (hK : active h H χ n ≤ K)
    (hper : r ∣ K-active h H χ n) (hJ : r ∣ J) (hcap : u.cap < p^J)
    {d : Fin n → ℕ} (hd : d ∈ u.target χ n x) :
    u.padded χ K d < p^(K+J) ∧ BoxRep p q (K+J) (w*n) (u.padded χ K d) ∧
    u.padded χ K d ≡ p^(K+J)*a [MOD A] ∧
    normDigit A a (p^(K+J)) (q^(w*n)) (u.padded χ K d) ≡
      p^K*x + offset A a (p^K) (p^J) [MOD q^(w*n)] := by
  have hp := Nat.zero_lt_of_lt s.hp
  refine ⟨?_, ?_, ?_⟩
  · exact Price.padded_word_lt (D := u.rawPhysical χ d) (Q := q^w) s.hp
      (fun i _ => u.bank.tall (χ i)) (fun i hi => u.le_cap (χ i) _
        (u.decode_spec (χ i) _ (u.target_letter χ hd i hi)).1)
      (u.mult_eq χ n) hK hcap
  · have hb := (u.value_box χ hd).join (BoxRep.zero p q (K-active h H χ n) 0)
      s.hp s.hq s.hc
    rw [mul_zero, add_zero, add_zero, Nat.add_sub_of_le hK] at hb
    exact hb.mono (Nat.le_add_right _ _) le_rfl
  obtain ⟨hpw,hval⟩ := u.value_shift χ hd
  have hw : wordValue (q^w) (u.bank.P χ) (rawWord d) n ≡
      p^(active h H χ n)*x [MOD (q^w)^n] := by
    rw [← u.mult_eq]
    exact (mem_filter.mp hd).2
  have hpA := s.period.of_mul_right (q^t)
  have hpad := pad_shift (Nat.zero_lt_of_lt s.hA) s.ha hpw
    (u.normal.width.trans (dvd_pow_self _ hn.ne'))
    (Nat.pow_pos hp) (Nat.pow_pos hp) (Price.period_power hpA hper)
    (Price.period_power hpA hJ) hval hw
  rw [← pow_add p (K-active h H χ n), Nat.sub_add_cancel hK, ← pow_add p K J,
    ← pow_mul q w n] at hpad
  exact hpad

theorem padded_list (hn : 0 < n) (hK : active h H χ n ≤ K)
    (hper : r ∣ K-active h H χ n) (hJ : r ∣ J) (hcap : u.cap < p^J)
    (hsize : T ≤ u.bank.count χ n x) :
    ∃ F : Finset ℕ, F.card = T ∧ ∀ d ∈ F, d < p^(K+J) ∧ BoxRep p q (K+J) (w*n) d ∧
      d ≡ p^(K+J)*a [MOD A] ∧
      normDigit A a (p^(K+J)) (q^(w*n)) d ≡
        p^K*x + offset A a (p^K) (p^J) [MOD q^(w*n)] := by
  let D := (u.target χ n x).image (u.padded χ K)
  have hl : T ≤ D.card := by
    rw [show D.card = _ from card_image_of_injOn (u.padded_inj χ n x K)]
    exact hsize
  obtain ⟨F,hF,hc⟩ := exists_subset_card_eq hl
  refine ⟨F,hc,?_⟩
  intro d hd
  obtain ⟨e,he,rfl⟩ := mem_image.mp (hF hd)
  exact u.padded_spec χ hn hK hper hJ hcap he

end Erdos1110.Menu.Pool

namespace Erdos1110.Menu
open Finset

variable {p q A a h H w L t r n x J K T P Q b : ℕ} {s : MenuSeed p q A a t r}
  {D : Finset ℕ}

theorem even_full {G : Finset (Fin Q)} (ha : a ≤ A) (hA : 0 < A)
    (hP : Q ≤ P) (hd : A ∣ Q) (hQ : 0 < Q)
    (hc : ∀ d ∈ D, d ≡ P*a [MOD A])
    (hg : G.card = Q) (he : EvenOn hQ G T (normalize A a P Q D)) :
    Balanced A Q T (P*a) D := by
  refine ⟨hc,?_⟩
  have hu : G = univ := eq_of_subset_of_card_le (subset_univ _)
    (by rw [card_univ, Fintype.card_fin, hg])
  intro z hz
  let i := residue hQ (normDigit A a P Q z)
  have hi := he.2 i (hu.symm ▸ mem_univ i)
  rw [normalize, filter_image, card_image_of_injOn
    ((normDigit_injOn ha hP hd hc).mono (filter_subset _ _))] at hi
  refine Eq.trans (congrArg Finset.card (filter_congr ?_)) hi
  intro d h
  rw [Fin.ext_iff]
  change d ≡ z [MOD A*Q] ↔ normDigit A a P Q d ≡ normDigit A a P Q z [MOD Q]
  constructor
  · intro e
    apply Nat.ModEq.mul_left_cancel' hA.ne'
    rw [normDigit_eq ha hP hd (hc d h), normDigit_eq ha hP hd hz]
    exact e.add_right _
  · intro e
    have m := e.mul_left' A
    rw [normDigit_eq ha hP hd (hc d h), normDigit_eq ha hP hd hz] at m
    exact Nat.ModEq.add_right_cancel' _ m

theorem merge (s : MenuSeed p q A a t r) (hP : q^w < p^h)
    (hd : A ∣ q^w) (hQ : 0 < q^w) {G : Finset ℕ} (hG : G ⊆ range (q^w))
    (hp : Nat.Coprime (q^w) P)
    (hs : ∀ x ∈ G, ∃ F : Finset ℕ, F.card = T ∧ ∀ d ∈ F,
      d < p^h ∧ BoxRep p q h w d ∧ d ≡ p^h*a [MOD A] ∧
        normDigit A a (p^h) (q^w) d ≡ P*x+b [MOD q^w]) :
    ∃ (D : Finset ℕ) (U : Finset (Fin (q^w))),
      Physical p q A a h w D ∧ (∀ d ∈ D, d < p^h) ∧ U.card = G.card ∧
      EvenOn hQ U T (normalize A a (p^h) (q^w) D) := by
  choose! F hF hFD using hs
  let D := G.biUnion F
  let f := fun x => residue hQ (P*x+b)
  have inj : Set.InjOn f (G : Set ℕ) := by
    intro x hx y hy he
    have h : P*x+b ≡ P*y+b [MOD q^w] := congrArg Fin.val he
    exact (Nat.ModEq.cancel_left_of_coprime hp (Nat.ModEq.add_right_cancel' _ h)).eq_of_lt_of_lt
      (mem_range.mp (hG hx)) (mem_range.mp (hG hy))
  have hD (d : ℕ) (hm : d ∈ D) : d < p^h ∧ BoxRep p q h w d ∧ d ≡ p^h*a [MOD A] := by
    obtain ⟨x,hx,hf⟩ := mem_biUnion.mp hm
    obtain ⟨hb,hb',hc,_⟩ := hFD x hx d hf
    exact ⟨hb,hb',hc⟩
  have hres (x : ℕ) (hx : x ∈ G) (d : ℕ) (hm : d ∈ F x) :
      residue hQ (normDigit A a (p^h) (q^w) d) = f x :=
    Fin.ext (hFD x hx d hm).2.2.2
  have phys : Physical p q A a h w D :=
    ⟨hP,hd,fun d h => (hD d h).2.1,fun d e d' e' he =>
      Nat.ModEq.eq_of_lt_of_lt he (hD d e).1 (hD d' e').1,fun d h => (hD d h).2.2⟩
  refine ⟨D,G.image f,phys,fun d h => (hD d h).1,card_image_of_injOn inj,?_,?_⟩
  · intro z hz
    obtain ⟨d,h,rfl⟩ := mem_image.mp hz
    obtain ⟨x,hx,hf⟩ := mem_biUnion.mp h
    exact mem_image.mpr ⟨x,hx,(hres x hx d hf).symm⟩
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    have he : (D.filter fun d => residue hQ (normDigit A a (p^h) (q^w) d) = f x) = F x := by
      ext d
      constructor
      · intro e
        obtain ⟨h,r⟩ := mem_filter.mp e
        obtain ⟨y,hy,hf⟩ := mem_biUnion.mp h
        have hh := inj hy hx ((hres y hy d hf).symm.trans r)
        exact hh ▸ hf
      · intro h
        exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨x,hx,h⟩,hres x hx d h⟩
    rw [normalize, filter_image, card_image_of_injOn
      ((normDigit_injOn s.ha hP.le hd phys.label).mono (filter_subset _ _)), he,hF x hx]

theorem Pool.materialize (u : Pool s h H w L)
    (hn : 0 < n) (hP : q^(w*n) < p^K)
    (hQ : 0 < q^(w*n)) (hK : J ≤ K) (hJ : r ∣ J) (hcap : u.cap < p^J)
    {G : Finset ℕ} (hG : G ⊆ range ((q^w)^n))
    (hs : ∀ x ∈ G, ∃ χ, T ≤ u.bank.count χ n x ∧
      Pool.active h H χ n ≤ K-J ∧ r ∣ K-J-Pool.active h H χ n) :
    ∃ (D : Finset ℕ) (U : Finset (Fin (q^(w*n)))),
      Physical p q A a K (w*n) D ∧ (∀ d ∈ D, d < p^K) ∧ U.card = G.card ∧
      EvenOn hQ U T (normalize A a (p^K) (q^(w*n)) D) := by
  rw [← pow_mul] at hG
  refine merge (b := offset A a (p^(K-J)) (p^J)) s hP
    (u.normal.width.trans (pow_dvd_pow q (Nat.le_mul_of_pos_right w hn))) hQ hG
    (s.hc.symm.pow _ (K-J)) ?_
  intro x hx
  obtain ⟨χ,hc,hl,hr⟩ := hs x hx
  have hu := u.padded_list χ hn hl hr hJ hcap hc
  rw [Nat.sub_add_cancel hK] at hu
  exact hu

end Erdos1110.Menu

namespace Erdos1110.Menu.Bank
open Finset Price Real

variable {Q n j x T : ℕ} (b : Bank Q) (s : Profile Q) {δ η ε : ℝ}

theorem first_move (hδ : 0 < δ) (hδu : δ ≤ 1/2) (hv : b.valid j x s) :
    ∃ next, (∀ t, b.valid (j+1) (child j x t) (next t)) ∧
      FirstMove Q δ b.F rescues j x s next := by
  have hs : ∑ t, b.C s j x t = 1 := carry_one b.pos hv
  rcases first_split b.pos hδ.le hs with hc | ⟨i,hi⟩
  · obtain ⟨hm,hr⟩ := ratio_normal b.pos (b.prime none) (b.prime_mult s j)
      (b.pos.trans_le (b.size none)) hs hc
    obtain ⟨next,hv',h⟩ := b.normal_move s hv
      (fun t => lt_of_lt_of_le (by linarith : 0 < 1-δ) (hr t).1)
    exact ⟨next,hv', Or.inl ⟨b.gain s j x none,hm,fun t =>
      ⟨(hr t).1,(hr t).2,h t⟩⟩⟩
  · obtain ⟨hp,hg⟩ := first_rescue b.pos hδ.le hδu hi
    obtain ⟨next,hv',h⟩ := b.rescue_move s hv i hp
    exact ⟨next,hv',Or.inr fun t =>
      ⟨(h t).1, (add_le_add le_rfl hg).trans_eq (h t).2.symm⟩⟩

theorem second_move {G : Finset (Fin Q)} (hε : 0 < ε) (hεu : ε ≤ 1/4)
    (hd : (1-ε)*(Q : ℝ) ≤ G.card) (he : EvenOn b.pos G T (b.digits none))
    (ht : 0 < T) (hv : b.valid j x s) :
    ∃ next, (∀ t, b.valid (j+1) (child j x t) (next t)) ∧
      SecondMove Q ε b.F rescues j x s next := by
  have hs : ∑ t, b.C s j x t = 1 := carry_one b.pos hv
  by_cases hc : ∀ i, (Q:ℝ) * b.C s j x i ≤ 2
  · have hg (t : Fin Q) : 0 < b.gain s j x none t ∧
        -4*ε ≤ log (b.gain s j x none t) := by
      rw [gain, ratio_partial _ _ _ _ he ht]
      exact (second_normal b.pos hε.le hεu hs hc hd _).2
    obtain ⟨next,hv',h⟩ := b.normal_move s hv (fun t => (hg t).1)
    refine ⟨next,hv',Or.inl (fun t => ⟨(h t).1,?_⟩)⟩
    rw [(h t).2]
    linarith [(hg t).2]
  · push Not at hc
    obtain ⟨i,hi⟩ := hc
    obtain ⟨hp,hg⟩ := second_rescue hi
    obtain ⟨next,hv',h⟩ := b.rescue_move s hv i hp
    exact ⟨next,hv',Or.inr fun t =>
      ⟨(h t).1, (add_le_add le_rfl hg).trans_eq (h t).2.symm⟩⟩

open Filter

theorem select₁ (hu : UniformTransport Q) {L : ℕ} (hL : ∀ a, (b.digits a).card = L)
    (hδ : 0 < δ) (hδu : δ ≤ 1/2) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, 0 < n →
      ∃ G : Finset ℕ, G ⊆ range (Q^n) ∧ (1-6*Q*δ/η)*(Q:ℝ)^n ≤ G.card ∧
        ∀ x ∈ G, ∃ s, rawCount (log ((L : ℝ)/Q)) δ n ≤ b.count s n x ∧
          rescues n s ≤ ⌈(n:ℝ)*η⌉₊ := by
  obtain ⟨N,hN⟩ := b.uniform hu (show 0 < δ^2 by positivity)
  filter_upwards [eventually_ge_atTop N] with n hn
  intro hp
  obtain ⟨G,hG,hd,hg⟩ := select_first b.pos hp hδ hδu hη le_rfl b.valid b.F rescues
    (fun _ => none) (by simp [valid,count]) (by simp [F]) (by simp [rescues])
    (fun _ _ _ _ s hv => b.first_move s hδ hδu hv) (hN n hn)
  refine ⟨G,hG,hd,?_⟩
  intro x hx
  obtain ⟨s,hv,hf,hr⟩ := hg x hx
  refine ⟨s, first_count b.pos (b.pos.trans_le ((b.size none).trans_eq (hL none))) hv ?_,hr⟩
  simpa only [F,score,weight,W,hL,prod_const,card_range,count] using hf

theorem weight_lower (hε : ε ≤ 1/4) (hT : ∀ a, (1-ε)*(Q:ℝ)*T ≤ (b.digits a).card)
    (n : ℕ) : ((1-ε)*(Q:ℝ)*T)^n ≤ weight (b.W s) n := by
  have hp : 0 < 1-ε := by linarith
  calc
    _ = ∏ _i ∈ range n, (1-ε)*(Q:ℝ)*T := by rw [prod_const, card_range]
    _ ≤ _ := prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => hT (s i))

theorem select₂ (hu : UniformTransport Q) {G : Finset (Fin Q)} {q : ℕ} {e : ℝ}
    (hq : 0 < q) (hQ : Q = q^n)
    (hε : 0 < ε) (hεu : ε ≤ 1/4)
    (hd : (1-ε)*(Q : ℝ) ≤ G.card) (he : EvenOn b.pos G (rawCount e δ n) (b.digits none))
    (ht : 0 < rawCount e δ n)
    (hL : ∀ i, Q * rawCount e δ n ≤ (b.digits (some i)).card) :
    ∀ᶠ N : ℕ in atTop, ∀ x < Q^N, ∃ s, coarseCount e δ ε n N ≤ b.count s N x ∧
      rescues N s ≤ ⌈(5*ε/log 2)*N⌉₊ := by
  obtain ⟨N₀,hN₀⟩ := b.uniform hu hε
  have hT (a : Option (Fin Q)) : (1-ε)*(Q:ℝ)*rawCount e δ n ≤ (b.digits a).card := by
    cases a with
    | none =>
      rw [he.card, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _)
    | some i =>
      rw [mul_assoc]
      exact (mul_le_of_le_one_left (by positivity : 0 ≤ (Q:ℝ)*rawCount e δ n)
        (by linarith : 1-ε ≤ 1)).trans (by exact_mod_cast hL i)
  filter_upwards [eventually_ge_atTop N₀] with N hN
  intro x hx
  obtain ⟨s,hv,hf,hr⟩ := select_second b.pos hε.le le_rfl b.valid b.F rescues
    (fun _ => none) (by simp [valid,count]) (by simp [F]) (by simp [rescues])
    (fun _ _ _ _ s hv => b.second_move s hε hεu hd he ht hv) (hN₀ N hN) x hx
  refine ⟨s, second_count hq hv (b.weight_pos s N) (by linarith) ht ?_ ?_,hr⟩
  · rw [← Nat.cast_pow, ← hQ]
    exact b.weight_lower s hεu hT N
  · rw [← hQ]
    exact hf

end Erdos1110.Menu.Bank

namespace Erdos1110.Menu
open Finset Price Real Filter

variable {p q A a h H w L t r n x J K T P Q b : ℕ} {s : MenuSeed p q A a t r}
  {D : Finset ℕ} {δ η ε : ℝ}

theorem dense_enough {hQ : 0 < Q} {G : Finset (Fin Q)} (hεu : ε ≤ 1/4)
    (hd : (1-ε)*(Q:ℝ) ≤ G.card) (ht : 2 ≤ T) (he : EvenOn hQ G T D) :
    Q ≤ D.card := by
  rw [he.card]
  have hl : (Q:ℝ) ≤ G.card * (2:ℝ) := by
    linarith [mul_le_mul_of_nonneg_right hεu (Nat.cast_nonneg Q), Nat.cast_nonneg (α := ℝ) Q]
  exact (show Q ≤ G.card * 2 by exact_mod_cast hl).trans (Nat.mul_le_mul_left _ ht)

theorem Pool.first_pass (u : Pool s h H w L) (hL : u.D.card = L)
    (hu : UniformTransport (q^w))
    (hδ : 0 < δ) (hδu : δ ≤ 1/2) (hη : 0 < η)
    (hεu : ε ≤ 1/4) (heq : ε = 6*((q^w:ℕ):ℝ)*δ/η)
    (hr : r ∣ H-h) (hJ : r ∣ J) (hcap : u.cap < p^J) :
    let e := log ((L:ℝ)/((q^w:ℕ):ℝ))
    ∀ᶠ n : ℕ in atTop, 0 < n → 2 ≤ rawCount e δ n →
      firstHeight h H J η n < n*H →
      ∃ (v : Pool s (firstHeight h H J η n) (n*H) (w*n) (L^n))
        (U : Finset (Fin (q^(w*n)))),
        (1-ε)*((q^(w*n):ℕ):ℝ) ≤ U.card ∧
        EvenOn v.bank.pos U (rawCount e δ n) (v.bank.digits none) := by
  have hs (i) : (u.bank.digits i).card = L := by
    cases i with
    | none => exact u.size_none.trans hL
    | some i => exact u.size_some i
  filter_upwards [u.bank.select₁ hu hs hδ hδu hη] with n hn
  intro hn' hT hH
  let e := log ((L:ℝ)/((q^w:ℕ):ℝ))
  let h₁ := firstHeight h H J η n
  obtain ⟨G,hG,hg,hχ⟩ := hn hn'
  rw [← heq] at hg
  have hpos : 0 < q^(w*n) := Nat.pow_pos (Nat.zero_lt_of_lt s.hq)
  have hP := firstHeight_strict s.hp u.normal.drift H J η hn'
  have hpack (x : ℕ) (hx : x ∈ G) : ∃ χ, rawCount e δ n ≤ u.bank.count χ n x ∧
      Pool.active h H χ n ≤ h₁-J ∧ r ∣ h₁-J-Pool.active h H χ n := by
    obtain ⟨χ,hc,hrχ⟩ := hχ x hx
    refine ⟨χ,hc,?_⟩
    rw [Pool.active_eq χ n u.tall]
    exact first_pad hr hrχ J
  obtain ⟨E,U,hE,_,hU,hB⟩ := u.materialize hn' hP hpos
    (Nat.le_add_left _ _) hJ hcap hG hpack
  have hu' : (1-ε)*((q^(w*n):ℕ):ℝ) ≤ U.card := by
    rw [hU, pow_mul, Nat.cast_pow]
    exact hg
  have hsize : q^(w*n) ≤ E.card := by
    rw [← normalize_card s.ha hP.le hE.width hE.label]
    exact dense_enough hεu hu' hT hB
  obtain ⟨F,hF,hb⟩ := u.extra.group s u.equal hn'
  have hpow : q^(w*n) ≤ L^n := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left u.many n
  exact ⟨⟨E,F,hE,hF,hsize,hpow,hH.le,hb⟩, U, hu', hB⟩

theorem Pool.second_pass (v : Pool s (firstHeight h H J η n) (n*H) (w*n) (L^n))
    (hL : 0 < L) (hu : UniformTransport (q^(w*n)))
    (hδ : 0 < δ) (hε : 0 < ε) (hεu : ε ≤ 1/4)
    (hh : h ≤ H) (hr : r ∣ H-h) (hJ : r ∣ J)
    (hK : r ∣ K) (hcap : v.cap < p^K)
    {U : Finset (Fin (q^(w*n)))} (hd : (1-ε)*((q^(w*n):ℕ):ℝ) ≤ U.card)
    (he : EvenOn v.bank.pos U (rawCount (log ((L:ℝ)/((q^w:ℕ):ℝ))) δ n)
      (v.bank.digits none))
    (hT : 0 < rawCount (log ((L:ℝ)/((q^w:ℕ):ℝ))) δ n) :
    let e := log ((L:ℝ)/((q^w:ℕ):ℝ))
    ∀ᶠ N : ℕ in atTop, 0 < N →
      let h₂ := secondHeight h H J K η ε n N
      ∃ E : Finset ℕ, Physical p q A a h₂ (w*n*N) E ∧
        (∀ d ∈ E, d < p^h₂) ∧ Balanced A (q^(w*n*N)) (coarseCount e δ ε n N) (p^h₂*a) E := by
  have hq := Nat.zero_lt_of_lt s.hq
  let e := log ((L:ℝ)/((q^w:ℕ):ℝ))
  have hres (i : Fin (q^(w*n))) :
      q^(w*n) * rawCount e δ n ≤ (v.bank.digits (some i)).card := by
    rw [show (v.bank.digits (some i)).card = L^n from v.size_some i, pow_mul]
    exact rawCount_le hL (Nat.pow_pos hq) hδ.le n
  filter_upwards [v.bank.select₂ hu (Nat.pow_pos hq) (pow_mul q w n)
    hε hεu hd he hT hres] with N hN
  intro hN'
  let h₁ := firstHeight h H J η n
  let h₂ := secondHeight h H J K η ε n N
  let G := range ((q^(w*n))^N)
  have hP : q^(w*n*N) < p^h₂ := by
    rw [pow_mul q (w*n) N]
    refine (pow_lt_pow_left₀ v.normal.drift (Nat.zero_le _) hN'.ne').trans_le ?_
    rw [← pow_mul p, mul_comm (firstHeight _ _ _ _ _)]
    exact Nat.pow_le_pow_right s.hp.le
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have hpack (x : ℕ) (hx : x ∈ G) : ∃ χ, coarseCount e δ ε n N ≤ v.bank.count χ N x ∧
      Pool.active h₁ (n*H) χ N ≤ h₂-K ∧ r ∣ h₂-K-Pool.active h₁ (n*H) χ N := by
    obtain ⟨χ,hc,hrχ⟩ := hN x (mem_range.mp hx)
    refine ⟨χ,hc,?_⟩
    rw [Pool.active_eq χ N v.tall]
    exact second_pad hh hr hJ hrχ K η n
  obtain ⟨E,V,hE,hbound,hV,hB⟩ := v.materialize hN' hP (Nat.pow_pos hq)
    (Nat.le_add_left _ _) hK hcap (Subset.refl G) hpack
  refine ⟨E,hE,hbound,even_full s.ha (Nat.zero_lt_of_lt s.hA) hP.le hE.width
    (Nat.pow_pos hq) hE.label ?_ hB⟩
  simpa only [G, card_range, ← pow_mul] using hV

theorem core_menus (s : MenuSeed p q A a t r) {c : ℝ} (hc : 0 < c)
    (hs : StrictMenu p q c) (hu : ∀ w : ℕ, 0 < w → UniformTransport (q^w)) :
    CoreMenus p q A a c := by
  obtain ⟨h,w,D,hh,hw,ht,hd,hL,he⟩ := normal s hs
  have hq := Nat.zero_lt_of_lt s.hq
  have hQ : 0 < q^w := Nat.pow_pos hq
  have hl := hQ.trans hL
  obtain ⟨H,E,hh',hr,hE,hB⟩ := rescue s hh hw ht hd.drift hl
  let u : Pool s h H w D.card := ⟨D,E,hd,hE,hL.le,hL.le,hh'.le,hB⟩
  obtain ⟨J,hJ,hcap⟩ := cap_columns s.hp s.hr u.cap
  rw [← Real.log_div (by exact_mod_cast hl.ne' : (D.card:ℝ) ≠ 0)
    (by exact_mod_cast hQ.ne' : ((q^w:ℕ):ℝ) ≠ 0)] at he
  intro B
  obtain ⟨δ,η,ε,hδ,hδu,hη,_,hε,hεu,heq,hn⟩ :=
    height_budget s.hp hq hd.drift hh' hc he J B
  have hp := u.first_pass rfl (hu _ hw) hδ hδu hη hεu heq hr hJ hcap
  obtain ⟨n,⟨hn',hT,h₁,_,hN⟩,hn₁⟩ := (hn.and hp).exists
  obtain ⟨v,U,hU,hb⟩ := hn₁ hn' hT h₁
  obtain ⟨K,hK,hcap'⟩ := cap_columns s.hp s.hr v.cap
  have hw' := Nat.mul_pos hw hn'
  have hv := v.second_pass hl (hu _ hw') hδ hε hεu hh'.le hr hJ hK hcap'
    hU hb (lt_of_lt_of_le (by decide : 0 < 2) hT)
  obtain ⟨N,⟨hN',hk,hdr,hcost⟩,hN₁⟩ := ((hN K).and hv).exists
  obtain ⟨F,hF,hcF,hbal⟩ := hN₁ hN'
  exact ⟨_,_,_,F,Nat.mul_pos hw' hN',hk,hF,hcF,hbal,hdr,hcost⟩

end Erdos1110.Menu

end MenuSelect

section ExtraMenuSeeds

namespace Erdos1110

namespace ExtraSeed

variable {p q h w A B r g i j k f n : ℕ}

theorem coverBy (index : ℕ → ℕ)
    (ok : ∀ x : Fin B, index x.val < r ∧
      p ^ (index x.val) ≡ 1 + A * x.val [MOD A * B]) :
    ∀ x : Fin B, ∃ y : Fin r, p ^ y.val ≡ 1 + A * x.val [MOD A * B] :=
  fun x => ⟨⟨index x.val, (ok x).1⟩, (ok x).2⟩

theorem lead (hp : 1 < p) (hq : 1 < q) (hc : Nat.Coprime p q)
    (hg : g < h) (hj : 0 < j) (hw : j ≤ w)
    (tail : BoxRep p q g (w-j) n) : BoxRep p q h w (p^g + q^j * n) := by
  have head : BoxRep p q 1 j 1 := (BoxRep.one p q).mono le_rfl hj
  simpa only [mul_one] using
    (head.join tail hp hq hc).mono (h' := h) (w' := w) (by omega) (by omega)

theorem two (hp : 1 < p) (hq : 1 < q) (hc : Nat.Coprime p q)
    (hi : i < g) (hg : g < h) (hj : 0 < j) (hw : j < w) :
    BoxRep p q h w (p^g + q^j * p^i) := by
  refine lead hp hq hc hg hj hw.le ?_
  simpa only [pow_zero, mul_one] using
    BoxRep.single (p := p) (q := q) hi (show 0 < w - j by omega)

theorem three (hp : 1 < p) (hq : 1 < q) (hc : Nat.Coprime p q)
    (hf : f < i) (hi : i < g) (hg : g < h) (hj : 0 < j) (hk : 0 < k)
    (hw : j + k < w) :
    BoxRep p q h w (p^g + q^j * (p^i + q^k * p^f)) :=
  lead hp hq hc hg hj (by omega) (two hp hq hc hf hi hk (by omega))

end ExtraSeed

open ExtraSeed

theorem seed25 : MenuSeed 2 5 5 3 2 100 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide,
    coverBy (fun j => 4 * ((2*j + 20*j*(j-1)) % 25)) (by decide), ?_⟩
  refine ⟨456, by decide, ?_, ?_⟩
  · refine two (g := 8) (i := 3) (j := 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide
  · refine three (g := 8) (i := 7) (f := 0) (j := 2) (k := 1)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide

theorem seed52 : MenuSeed 5 2 4 1 2 4 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, coverBy id (by decide), ?_⟩
  refine ⟨1, by decide, (BoxRep.one 5 2).mono (by decide) (by decide), ?_⟩
  refine two (g := 2) (i := 1) (j := 3) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide

theorem seed27 : MenuSeed 2 7 7 4 1 21 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide,
    coverBy (fun j => 3*j) (by decide), ?_⟩
  refine ⟨176, by decide, ?_, ?_⟩
  · refine two (g := 6) (i := 4) (j := 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide
  · refine two (g := 9) (i := 0) (j := 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide

theorem seed72 : MenuSeed 7 2 16 7 4 32 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide,
    coverBy (fun j => 2 * ((11*j) % 16)) (by decide), ?_⟩
  refine ⟨1, by decide, (BoxRep.one 7 2).mono (by decide) (by decide), ?_⟩
  refine three (g := 4) (i := 2) (f := 0) (j := 5) (k := 2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide

theorem seed34 : MenuSeed 3 4 8 3 3 128 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide,
    coverBy (fun j => 2 * ((j + 12*j*(j-1)) % 64)) (by decide), ?_⟩
  refine ⟨793, by decide, ?_, ?_⟩
  · refine two (g := 6) (i := 0) (j := 3) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide
  · refine three (g := 6) (i := 4) (f := 3) (j := 3) (k := 2)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide

theorem seed43 : MenuSeed 4 3 3 1 1 3 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, coverBy id (by decide), ?_⟩
  refine ⟨1, by decide, (BoxRep.one 4 3).mono (by decide) (by decide), ?_⟩
  refine two (g := 2) (i := 1) (j := 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide

end Erdos1110

end ExtraMenuSeeds
