import Conjectures.Goldbach.BealAbcEffective.Safe
import Conjectures.Goldbach.BealAbcEffective.Arith1
import Mathlib
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul
import Conjectures.Goldbach.BealAbcEffective.Part3

open BealLinear OAI.NumberTheory.Transcendence.Arith.Scl

-- Adapted for version 4.36 from OpenAI/math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Apache License 2.0. Modules combined and local abbreviations expanded.

-- OAI.NumberTheory.ABC.Effective.Fold.BoxScales
section


section

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC.Transport

set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
structure Plan (p : Params) where
  start : ℝ
  hub : ℝ
  far : ℝ
  pad : ℝ
  grid_hub : ∃ j, hub = Expansion.level p.s start j
  grid_far : ∃ j, far = Expansion.level p.s hub j
  grid_pad : ∃ j, pad = Expansion.level p.s hub j
  bounds :
    start = 512 * (p.s : ℝ) ^ 196 ∧
    (p.s : ℝ) ^ 214 ≤ hub ∧ hub ≤ 2 * (p.s : ℝ) ^ 214 ∧
    10 * p.H / p.k ≤ far ∧ far ≤ 2 * (10 * p.H / p.k) ∧
    p.X ^ 100 ≤ pad ∧ pad ≤ 2 * p.X ^ 100

set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
theorem plan (p : Params) : Nonempty (Plan p) := by
  obtain ⟨B, gB, Blo, Bhi⟩ := ABC.Assembly.exists_grid_scale
    (u := 512 * (p.s : ℝ) ^ 196) (x := (p.s : ℝ) ^ 214)
    p.one_le_s (by have := p.s_pos; positivity) (by exact (Classical.byContradiction (fun aHx0 => (by let zz27 := (↑p.s ^ 214 : ℝ); let zz19 := (512 * ↑p.s ^ 196 : ℝ); let zz30 := (@Rules.L true (2 : ℝ)); let zz25 := (↑p.s : ℝ); let zz23 := (↑p.s ^ 196 : ℝ); let zz21 := (10 ^ 10 : ℝ); let zz151 := (@Asym.realNLe zz19 zz27 aHx0); let zz152 := (214 : ℕ); let zz155 := ((@Rules.npowLit true zz25 zz152 rfl).2); let zz182 := (@Rules.one_rule); let zz192 := (@Rules.Scale.pow (10 : ℝ) (10 : ℕ) 10 1 (@Rules.Scale.nat 10)); let zz196 := (arithmetic18 zz21 zz182 (@Rules.Scale.linear zz21 (1 : ℝ) false 10000000000 0 zz192)); let zz299 := (@Rules.Scale.left (512 : ℝ) zz23 false 512 1 (@Rules.Scale.nat 512)); let zz337 := (arithmetic29 zz23 zz19 (@chainWS (0 : ℝ) zz27 zz19 ((@Rules.powEvenRules zz25 zz152 (@Rules.powEven 107)).1) zz151) (@Rules.Scale.linear zz19 zz23 false 512 0 zz299)); exact (arithmetic28 (@Rules.L true zz27) (@Rules.L true zz19) zz30 (@Rules.L true zz25) (@Rules.L true zz23) (@Rules.L true zz21) (@Rules.Scale.K true 10000000000 1) (@Rules.Scale.K true 2 1) (@Rules.Scale.K true 9765625 1) (@Rules.Scale.K true 512 1) (@Rules.Scale.K true 5 1) (@liftLt true zz27 zz19 zz151 ((zz155.1) (@chainSW (0 : ℝ) zz21 zz25 zz196 p.s_lo))) zz182 (@Rules.Scale.linear zz30 (1 : ℝ) false 1 0 (@Rules.Scale.logTwo)) ((zz155.2).1) ((((@Rules.npowLit true zz25 (196 : ℕ) rfl).2).2).1) (@Rules.Scale.liftUnit true zz21 false 10000000000 1 zz192) (@Rules.Scale.Kproduct true 10000000000 10 2 9765625 rfl rfl) (@Rules.Scale.Kpower true 512 9 2 rfl) (@Rules.Scale.K2 true) (@Rules.Scale.Kpower true 9765625 10 5 rfl) ((@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1) (@liftLe true zz21 zz25 p.s_lo zz196) (((@Rules.Scale.lift true zz19 zz23 false 512 1 zz299 rfl).1) zz337))))))
  have hB : 0 < B := (pow_pos p.s_pos _).trans_le Blo
  obtain ⟨F, gF, Flo, Fhi⟩ := ABC.Assembly.exists_grid_scale (x := 10 * p.H / p.k)
    p.one_le_s hB (by exact (Classical.byContradiction (fun aHx0 => (by let zz64 := (2 * ↑p.s ^ 214 : ℝ); let zz50 := (p.H : ℝ); let zz54 := (spow p.X 1000 : ℝ); let zz58 := (Real.exp (spow p.s 300) : ℝ); let zz42 := (spow p.s 300 : ℝ); let zz56 := (Real.exp (spow p.k 10000) : ℝ); let zz38 := (spow p.k 10000 : ℝ); let zz52 := (p.X : ℝ); let zz40 := (↑p.s : ℝ); let zz36 := (↑p.k : ℝ); let zz34 := (↑p.s ^ 214 : ℝ); let zz44 := ((↑p.k)⁻¹ : ℝ); let zz68 := (10 ^ 10 : ℝ); let zz48 := (10 * p.H * (↑p.k)⁻¹ : ℝ); let zz46 := (10 * p.H : ℝ); let zz306 := (@Rules.mul_rules false zz46 zz44); let zz310 := ((((zz306.2).2).2).2); let zz337 := (1000 : ℕ); let zz342 := (boundsSafe p); let zz343 := (zz342.2); let zz344 := (zz343.2); let zz346 := ((zz344.2).1); let zz356 := (@Rules.Scale.nat 10); let zz357 := (@Rules.Scale.left (10 : ℝ) zz50 false 10 1 zz356); let zz358 := (@Rules.Scale.linear zz46 zz50 false 10 0 zz357); let zz361 := (arithmetic31 zz46 zz50 (@chainWW (0 : ℝ) zz54 zz50 ((@seven zz52 zz337 (@Rules.powEven 500)).1) (@RealTerm.eqGe zz50 zz54 zz346)) zz358); let zz363 := (@Rules.inv_rules false zz36); let zz364 := (zz363.2); let zz375 := (@Asym.realNLe (B : ℝ) (10 * p.H / ↑p.k : ℝ) aHx0); let zz385 := (@Rules.one_rule); let zz407 := (@Rules.exp_false zz42); let zz413 := (@Rules.exp_false zz38); let zz425 := ((@slit false zz52 zz337 rfl).2); let zz434 := (300 : ℕ); let zz445 := (10000 : ℕ); let zz460 := ((@Rules.npowLit false zz40 (214 : ℕ) rfl).2); let zz505 := (@Rules.Scale.pow (10 : ℝ) (10 : ℕ) 10 1 zz356); let zz527 := (zz342.1); let zz561 := (arithmetic18 zz68 zz385 (@Rules.Scale.linear zz68 (1 : ℝ) false 10000000000 0 zz505)); let zz566 := (zz343.1); let zz567 := (zz407.1); let zz576 := (zz344.1); let zz577 := (zz413.1); let zz647 := (@chainSW (0 : ℝ) zz54 zz50 ((zz425.1) (@chainSW (0 : ℝ) zz56 zz52 zz577 zz576)) (@RealTerm.eqGe zz50 zz54 zz346)); let zz651 := (arithmetic32 zz46 zz50 zz647 zz358); let zz656 := (((zz306.1) zz651) ((zz364.1) (@chainSW (0 : ℝ) zz58 zz36 zz567 zz566))); exact (arithmetic30 (@Rules.L false (B : ℝ)) (@Rules.L false zz64) (@Rules.L false (2 : ℝ)) (@Rules.L false zz50) (@Rules.L false zz54) (@Rules.L false zz58) zz42 (@Rules.L false zz56) zz38 (@Rules.L false zz52) (@Rules.L false zz42) (@Rules.L false zz40) (@Rules.L false zz38) (@Rules.L false zz36) (@Rules.L false zz34) (@Rules.L false zz44) (@Rules.Scale.K false 10 1) (@Rules.Scale.K false 2 1) (@Rules.Scale.K false 5 1) (@Rules.L false zz68) (@Rules.Scale.K false 10000000000 1) (@Rules.Scale.K false 9765625 1) (@Rules.L false zz48) (@Rules.L false zz46) (@liftLe false (B : ℝ) zz64 Bhi (@chainWS (0 : ℝ) zz48 (B : ℝ) (((zz310.1) zz361) ((((zz364.2).2).1) ((@Rules.nat_rules (p.k : ℕ)).1))) zz375)) zz385 ((@Rules.log_two_false).1) (@Rules.compareEq false zz50 zz54 zz346) (zz407.2) (zz413.2) ((zz425.2).1) ((((@slit false zz40 zz434 rfl).2).2).1) ((((@slit false zz36 zz445 rfl).2).2).1) ((zz460.2).1) (zz363.1) (@Rules.Scale.Kproduct false 10 1 2 5 rfl rfl) (@Rules.Scale.K2 false) ((@Rules.Scale.enclose false 5 256 594 595 rfl rfl).1) (@Rules.Scale.liftUnit false zz68 false 10000000000 1 zz505) (@Rules.Scale.Kproduct false 10000000000 10 2 9765625 rfl rfl) (@Rules.Scale.Kpower false 9765625 10 5 rfl) (@liftLe false zz68 zz40 zz527 zz561) (@liftLe false zz58 zz36 zz566 zz567) (@liftLe false zz56 zz52 zz576 zz577) ((((@Rules.log_rules false zz42).2).1) ((@seven zz40 zz434 (@Rules.powEven 150)).1)) ((((@Rules.log_rules false zz38).2).1) ((@seven zz36 zz445 (@Rules.powEven 5000)).1)) (((@Rules.Scale.lift false zz64 zz34 false 2 1 (@Rules.Scale.left (2 : ℝ) zz34 false 2 1 (@Rules.Scale.nat 2)) rfl).1) ((zz460.1) (@chainSW (0 : ℝ) zz68 zz40 zz561 zz527))) ((((((((zz310.2).2).2).2).2).2).1) zz656) (((@Rules.Scale.lift false zz46 zz50 false 10 1 zz357 rfl).1) zz647) (@liftLt false zz48 (B : ℝ) zz375 zz656))))))
  obtain ⟨L, gL, Llo, Lhi⟩ := ABC.Assembly.exists_grid_scale (x := p.X ^ 100)
    p.one_le_s hB (by exact (Classical.byContradiction (fun aHx0 => (by let zz51 := (2 * ↑p.s ^ 214 : ℝ); let zz33 := (↑p.s ^ 214 : ℝ); let zz31 := (Real.exp (spow p.s 300) : ℝ); let zz30 := (spow p.s 300 : ℝ); let zz28 := (Real.exp (spow p.k 10000) : ℝ); let zz27 := (spow p.k 10000 : ℝ); let zz41 := (p.X ^ 100 : ℝ); let zz23 := (p.X : ℝ); let zz38 := (↑p.s : ℝ); let zz35 := (↑p.k : ℝ); let zz25 := (10 ^ 10 : ℝ); let zz260 := ((@Rules.npowLit false zz38 (214 : ℕ) rfl).2); let zz287 := (@Rules.one_rule); let zz297 := (@Rules.Scale.pow (10 : ℝ) (10 : ℕ) 10 1 (@Rules.Scale.nat 10)); let zz301 := (arithmetic18 zz25 zz287 (@Rules.Scale.linear zz25 (1 : ℝ) false 10000000000 0 zz297)); let zz302 := (boundsSafe p); let zz303 := (zz302.1); let zz329 := (@Rules.exp_false zz30); let zz335 := (@Rules.exp_false zz27); let zz346 := (100 : ℕ); let zz348 := ((@Rules.npowLit false zz23 zz346 rfl).2); let zz357 := (300 : ℕ); let zz369 := (10000 : ℕ); let zz434 := (zz302.2); let zz443 := ((zz434.2).1); let zz444 := (zz335.1); let zz492 := (@Asym.realNLe (B : ℝ) zz41 aHx0); exact (arithmetic33 (@Rules.L false zz51) (@Rules.L false zz33) (@Rules.Scale.K false 2 1) (@Rules.L false (2 : ℝ)) (@Rules.L false zz31) zz30 (@Rules.L false zz28) zz27 (@Rules.L false zz41) (@Rules.L false zz23) (@Rules.L false zz30) (@Rules.L false zz38) (@Rules.L false zz27) (@Rules.L false zz35) (@Rules.L false zz25) (@Rules.Scale.K false 10000000000 1) (@Rules.Scale.K false 9765625 1) (@Rules.Scale.K false 5 1) (@Rules.L false (B : ℝ)) (((@Rules.Scale.lift false zz51 zz33 false 2 1 (@Rules.Scale.left (2 : ℝ) zz33 false 2 1 (@Rules.Scale.nat 2)) rfl).1) ((zz260.1) (@chainSW (0 : ℝ) zz25 zz38 zz301 zz303))) zz287 ((@Rules.log_two_false).1) (zz329.2) (zz335.2) ((zz348.2).1) ((((@slit false zz38 zz357 rfl).2).2).1) ((((@slit false zz35 zz369 rfl).2).2).1) ((zz260.2).1) (@Rules.Scale.liftUnit false zz25 false 10000000000 1 zz297) (@Rules.Scale.Kproduct false 10000000000 10 2 9765625 rfl rfl) (@Rules.Scale.K2 false) (@Rules.Scale.Kpower false 9765625 10 5 rfl) ((@Rules.Scale.enclose false 5 256 594 595 rfl rfl).1) (@liftLe false zz25 zz38 zz303 zz301) (@liftLe false zz31 zz35 (zz434.1) (zz329.1)) (@liftLe false zz28 zz23 zz443 zz444) ((((@Rules.log_rules false zz30).2).1) ((@seven zz38 zz357 (@Rules.powEven 150)).1)) ((((@Rules.log_rules false zz27).2).1) ((@seven zz35 zz369 (@Rules.powEven 5000)).1)) (@liftLe false (B : ℝ) zz51 Bhi (@chainWS (0 : ℝ) zz41 (B : ℝ) ((@Rules.powEvenRules zz23 zz346 (@Rules.powEven 50)).1) zz492)) (@liftLt false zz41 (B : ℝ) zz492 ((zz348.1) (@chainSW (0 : ℝ) zz28 zz23 zz444 zz443))))))))
  exact ⟨⟨_, B, F, L, gB, gF, gL, rfl, Blo, Bhi, Flo, Fhi, Llo, Lhi⟩⟩

end OAI.NumberTheory.ABC.Effective.Fold
end
end

-- OAI.NumberTheory.ABC.Effective.Fold.IdentityTransport
section


section

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport

variable {M ι κ : Type} [Mul M] [Fintype ι] [Fintype κ]

set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
def IdTrip (P : PacketSys M) (ℓ : ℕ) (x y : ι → M) (h e : ℝ) : Prop :=
  ∃ R, Good P x y R h e ∧ ∀ [DecidableEq ι], red ℓ R = 1

namespace IdTrip

variable {P : PacketSys M} {ℓ : ℕ} {x y z : ι → M} {h e h' e' : ℝ}

set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
theorem mk [d : DecidableEq ι] {R : Matrix ι ι ℤ}
    (good : Good P x y R h e) (red_eq : red ℓ R = 1) : IdTrip P ℓ x y h e := by
  refine ⟨R, good, ?_⟩
  intro d'
  obtain rfl : d = d' := Subsingleton.elim _ _
  exact red_eq

set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
theorem mono (t : IdTrip P ℓ x y h e) (hh : h ≤ h') (he : e ≤ e') :
    IdTrip P ℓ x y h' e' := by
  obtain ⟨R, ht, hr⟩ := t
  exact ⟨R, ht.mono hh he, hr⟩

set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
theorem trans (t : IdTrip P ℓ x y h e) (u : IdTrip P ℓ y z h' e') :
    IdTrip P ℓ x z (h + h') (e + e') := by
  obtain ⟨R, ht, hr⟩ := t
  obtain ⟨S, hu, hs⟩ := u
  refine ⟨S * R, ht.trans hu, ?_⟩
  intro _
  rw [red_mul, hs, hr, one_mul]

set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
theorem reindex (t : IdTrip P ℓ x y h e) (f : κ ≃ ι) :
    IdTrip P ℓ (x ∘ f) (y ∘ f) h e := by
  classical
  obtain ⟨R, ht, hr⟩ := t
  apply mk (ht.reindex f f)
  change (red ℓ R).submatrix f f = _
  rw [hr, Matrix.submatrix_one_equiv]

set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
theorem batch {x y : ι × κ → M}
    (t : ∀ i, IdTrip P ℓ (fun k => x (i, k)) (fun k => y (i, k)) h e) :
    IdTrip P ℓ x y h e := by
  classical
  choose R ht hr using t
  have u : IdTrip P ℓ (x ∘ Prod.swap) (y ∘ Prod.swap) h e := by
    refine mk (Good.blockDiagonal ht) ?_
    rw [red_blockDiagonal, show (fun i => red ℓ (R i)) = 1 from funext fun i => hr i,
      Matrix.blockDiagonal_one]
  exact u.reindex (.prodComm _ _)

set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
theorem of_close (P : PacketSys M) (ℓ : ℕ)
    (close : (Nat.card {i // x i ≠ y i} : ℝ) ≤ e * Fintype.card ι) :
    IdTrip P ℓ x y 0 e := by
  classical
  exact mk (Good.one P close) (red_one ℓ)

set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
theorem refl (P : PacketSys M) (ℓ : ℕ) (x : ι → M) :
    IdTrip P ℓ x x 0 0 :=
  of_close P ℓ (by simp)

set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
theorem rematch (f : M → M) (m : Match x y e')
    (t : IdTrip P ℓ y (f ∘ y) h e) :
    IdTrip P ℓ x (f ∘ x) h (e + 2 * e') := by
  obtain ⟨π, hπ⟩ := m
  have back : IdTrip P ℓ ((f ∘ y) ∘ π) (f ∘ x) 0 e' := by
    apply of_close
    refine le_trans (Nat.cast_le.mpr ?_) hπ
    exact Nat.card_le_card_of_injective _
      (Subtype.impEmbedding _ _ (fun _ he he' => he (congrArg f he'.symm))).injective
  have there : IdTrip P ℓ x (y ∘ π) 0 e' := of_close P ℓ hπ
  rw [two_mul, ← add_assoc, add_comm e e']
  simpa only [zero_add, add_zero] using (there.trans (t.reindex π)).trans back

end IdTrip
end OAI.NumberTheory.ABC.Effective.Fold
end
end

-- OAI.NumberTheory.ABC.Effective.Fold.Padding
section


section
noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport
open Real (exp log)
open OAI.LinearAlgebra

set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
def reduceHom (s ℓ : ℕ) : G s ℤ →* G s (ZMod (ℓ^s)) :=
  Unitriangular.map (Int.castRingHom _)

set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
def reduce {s : ℕ} (ℓ : ℕ) (x : G s ℤ) : G s ℤ :=
  G.ofEntry fun r => Decoder.entry x r % (ℓ^s : ℕ)

set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
def Tiny {s : ℕ} (W : ℝ) (x : G s ℤ) : Prop :=
  ∀ i j, |(x i j : ℝ)| ≤ exp W

set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
structure Pad (p : Params) (P : PacketSys (G p.s ℤ)) (L : ℝ) where
  I : Type
  [finite : Fintype I]
  [nonempty : Nonempty I]
  box : I → Box p.s L
  even : EvenFibers box
  log_card : log (Fintype.card I) ≤ p.X ^ 200
  match_small {x : G p.s ℤ} : Tiny (p.X ^ 10) x →
    Match (fun i => (box i).val) (fun i => (box i).val * x) (1 / p.X ^ 50)
  repair (ℓ : p.primes) {x y : G p.s ℤ} :
    Tiny (p.X ^ 10) x → Tiny (p.X ^ 10) y → reduceHom p.s ℓ x = reduceHom p.s ℓ y →
    IdTrip P ℓ (fun i => (box i).val * x) (fun i => (box i).val * y)
      (p.q * p.X ^ 200) (1 / p.X ^ 50)

set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
instance {p : Params} {P : PacketSys (G p.s ℤ)} {L : ℝ} (b : Pad p P L) : Fintype b.I := b.finite
set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
instance {p : Params} {P : PacketSys (G p.s ℤ)} {L : ℝ} (b : Pad p P L) : Nonempty b.I := b.nonempty

abbrev Pad.mask {p : Params} {P : PacketSys (G p.s ℤ)} {L : ℝ} (b : Pad p P L)
    (i : b.I) : G p.s ℤ :=
  (b.box i).val

end OAI.NumberTheory.ABC.Effective.Fold
end
end
end

-- OAI.NumberTheory.ABC.Effective.Fold.CongruentTransport
section


section

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Fold
open ABC.Transport ABC.Decoder

variable {G I ι κ : Type} [Fintype ι] [Fintype κ] {m : I → ℕ} {P : PacketSys G}

set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
def FamilyTrip [Mul G] (P : PacketSys G) (m : I → ℕ) (x y : Option I → ι → G)
    (h : Option I → ℝ) (l : ℝ) : Prop :=
  ∃ R : Option I → Matrix ι ι ℤ, (∀ i, Good P (x i) (y i) (R i) (h i) l) ∧
    ∀ i, red (m i) (R (some i)) = red (m i) (R none)

namespace FamilyTrip

variable {x y z : Option I → ι → G} {h k : Option I → ℝ} {l l' : ℝ}

section

variable [Mul G]

set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
theorem mono (t : FamilyTrip P m x y h l) (hh : h ≤ k) (hl : l ≤ l') :
    FamilyTrip P m x y k l' := by
  obtain ⟨_, g, c⟩ := t
  exact ⟨_, fun i => (g i).mono (hh i) hl, c⟩

set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
theorem trans (t : FamilyTrip P m x y h l) (u : FamilyTrip P m y z k l') :
    FamilyTrip P m x z (h + k) (l + l') := by
  obtain ⟨R, g, c⟩ := t
  obtain ⟨S, g', c'⟩ := u
  refine ⟨fun i => S i * R i, fun i => (g i).trans (g' i), fun i => ?_⟩
  rw [red_mul, red_mul, c i, c' i]

set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
theorem reindex (t : FamilyTrip P m x y h l) (e f : κ ≃ ι) :
    FamilyTrip P m (fun i => x i ∘ e) (fun i => y i ∘ f) h l := by
  obtain ⟨R, g, c⟩ := t
  exact ⟨fun i => (R i).submatrix f e, fun i => (g i).reindex e f,
    fun i => congrArg (·.submatrix f e) (c i)⟩

set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
theorem batch_right {x y : Option I → ι × κ → G}
    (t : ∀ k : κ, FamilyTrip P m (fun i j => x i (j, k)) (fun i j => y i (j, k)) h l) :
    FamilyTrip P m x y h l := by
  classical
  choose R g c using t
  refine ⟨fun i => Matrix.blockDiagonal fun k => R k i,
    fun i => Good.blockDiagonal fun k => g k i, fun i => ?_⟩
  rw [red_blockDiagonal, red_blockDiagonal]
  exact congrArg Matrix.blockDiagonal (funext fun k => c k i)

set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
theorem batch {x y : Option I → ι × κ → G}
    (t : ∀ j : ι, FamilyTrip P m (fun i k => x i (j, k)) (fun i k => y i (j, k)) h l) :
    FamilyTrip P m x y h l := by
  have u : FamilyTrip P m (fun i => x i ∘ Prod.swap) (fun i => y i ∘ Prod.swap) h l :=
    batch_right t
  exact u.reindex (.prodComm ι κ) (.prodComm ι κ)

set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
theorem of_trip {x y : ι → G} {h : ℝ} (t : Trip P x y h l) :
    FamilyTrip P m (fun _ => x) (fun _ => y) (fun _ => h) l := by
  obtain ⟨R, g⟩ := t
  exact ⟨fun _ => R, fun _ => g, fun _ => rfl⟩

set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
theorem of_match (P : PacketSys G) {A : Type} {x y : ι → A}
    (hm : Match x y l) (f : Option I → A → G) :
    FamilyTrip P m (fun i => f i ∘ x) (fun i => f i ∘ y) 0 l := by
  classical
  obtain ⟨e, he⟩ := hm
  have t : FamilyTrip P m (fun i => f i ∘ x) (fun i => (f i ∘ y) ∘ e) 0 l := by
    refine ⟨fun _ => 1, fun i => Good.one P ?_, fun _ => rfl⟩
    refine le_trans (Nat.cast_le.mpr ?_) he
    exact Nat.card_le_card_of_injective (fun j => ⟨j.val, fun h => j.property (congrArg (f i) h)⟩) (fun j k h => Subtype.ext (congrArg (fun z : { j // x j ≠ y (e j) } => z.val) h))
  simpa [Function.comp_assoc] using t.reindex (.refl _) e.symm

end

set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
theorem leftTranslate [Semigroup G] (t : FamilyTrip P m x y h l) (a : Option I → G) :
    FamilyTrip P m (fun i j => a i * x i j) (fun i j => a i * y i j) h l := by
  obtain ⟨R, g, c⟩ := t
  exact ⟨R, fun i => (g i).leftTranslate (a i), c⟩

end FamilyTrip
end OAI.NumberTheory.ABC.Effective.Fold
end
end
end

-- OAI.NumberTheory.ABC.Effective.Fold.FoldableTransport
section


section

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Fold
open ABC.Transport ABC.Decoder

variable {G I B ι κ : Type} [Fintype ι] [Fintype κ] [Fintype B]
  {P : PacketSys G} {m : I → ℕ} {f : Option I → G → B → G}
  {x y z : ι → G} {h k : Option I → ℝ} {l l' : ℝ}

set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
def encode [Mul G] (f : Option I → G → B → G) (u : G) (x : ι → G) :
    Option I → ι × B → G :=
  fun i jb => f i (u * x jb.1) jb.2

set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
structure FoldRide [Mul G] (P : PacketSys G) (m : I → ℕ)
    (f : Option I → G → B → G) (x y : ι → G) (h : Option I → ℝ) (l : ℝ) : Prop where
  plain : Ride P x y (h none) l
  forward (u : G) : FamilyTrip P m (encode f u x) (encode f u y) h l
  backward (u : G) : FamilyTrip P m (encode f u y) (encode f u x) h l

namespace FoldRide

section

variable [Mul G]

set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
theorem mono (t : FoldRide P m f x y h l) (hh : h ≤ k) (hl : l ≤ l') :
    FoldRide P m f x y k l' :=
  ⟨t.plain.mono (hh none) hl,
   fun u => (t.forward u).mono hh hl, fun u => (t.backward u).mono hh hl⟩

set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
theorem symm (t : FoldRide P m f x y h l) : FoldRide P m f y x h l :=
  ⟨t.plain.symm, t.backward, t.forward⟩

set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
theorem trans (s : FoldRide P m f x y h l) (t : FoldRide P m f y z k l') :
    FoldRide P m f x z (h + k) (l + l') := by
  refine ⟨s.plain.trans t.plain, fun u => (s.forward u).trans (t.forward u), fun u => ?_⟩
  rw [add_comm h, add_comm l]
  exact (t.backward u).trans (s.backward u)

set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
theorem reindex (t : FoldRide P m f x y h l) (e d : κ ≃ ι) :
    FoldRide P m f (x ∘ e) (y ∘ d) h l :=
  ⟨t.plain.reindex₂ e d,
    fun u => (t.forward u).reindex (e.prodCongr (.refl B)) (d.prodCongr (.refl B)),
    fun u => (t.backward u).reindex (d.prodCongr (.refl B)) (e.prodCongr (.refl B))⟩

set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
private lemma batch_encoded {x y : ι × κ → G} {u : G}
    (t : ∀ j : ι, FamilyTrip P m
      (encode f u fun k => x (j, k)) (encode f u fun k => y (j, k)) h l) :
    FamilyTrip P m (encode f u x) (encode f u y) h l := by
  let e := Equiv.prodAssoc ι κ B
  have v : FamilyTrip P m
      (fun i => encode f u x i ∘ e.symm) (fun i => encode f u y i ∘ e.symm) h l :=
    FamilyTrip.batch t
  exact v.reindex e e

set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
theorem batch {x y : ι × κ → G}
    (t : ∀ j : ι, FoldRide P m f (fun k => x (j, k)) (fun k => y (j, k)) h l) :
    FoldRide P m f x y h l :=
  ⟨Ride.batch fun j => (t j).plain,
   fun u => batch_encoded fun j => (t j).forward u,
   fun u => batch_encoded fun j => (t j).backward u⟩

set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
theorem of_match (hm : Match x y l) : FoldRide P m f x y 0 l :=
  ⟨Ride.of_match P hm,
   fun u => FamilyTrip.batch_right fun b => FamilyTrip.of_match P hm
     (fun i g => f i (u * g) b),
   fun u => FamilyTrip.batch_right fun b => FamilyTrip.of_match P hm.symm
     (fun i g => f i (u * g) b)⟩

end

set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
theorem leftTranslate [Semigroup G] (t : FoldRide P m f x y h l) (a : G) :
    FoldRide P m f (fun j => a * x j) (fun j => a * y j) h l := by
  refine ⟨t.plain.leftTranslate a, fun u => ?_, fun u => ?_⟩
  · unfold encode
    simp only [← mul_assoc]
    exact t.forward (u * a)
  · unfold encode
    simp only [← mul_assoc]
    exact t.backward (u * a)

end FoldRide
end OAI.NumberTheory.ABC.Effective.Fold
end
end
end

-- OAI.NumberTheory.ABC.Effective.Fold.ExpansionBounds
section


section
noncomputable section
namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport Real

variable (p : Params) {I : Type}

set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
def labelCost (a b : ℝ) : Option I → ℝ
  | none => a
  | some _ => b

@[simp] theorem labelCost_none (a b : ℝ) : labelCost (I := I) a b none = a := rfl
@[simp] theorem labelCost_some (a b : ℝ) (i : I) : labelCost a b (some i) = b := rfl

set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
def CanMove (R : Routing (G p.s ℤ) (Option I → ℝ)) : Prop :=
  ∀ σ : ℝ, 1 / p.X ^ 510 ≤ σ → σ ≤ p.σ.a / (2 * (p.s : ℝ)^3) →
    ∃ m ν : ℕ, 0 < m ∧ 0 < ν ∧
      (m : ℝ) ≤ 12 * (p.s : ℝ)^2 / σ^2 ∧ (ν : ℝ) ≤ σ * p.q ∧
      ∀ (i : Fin p.s) (g : G p.s ℤ) (t : ℤ),
        R.ride (fun j : Fin m × Fin ν => g * simple i (j.1.val : ℤ))
          (fun j => g * simple i (t + j.1.val))
          (labelCost (10 * m * ν * log (2 + m + |(t : ℝ)|)) (p.q * p.X^600))
          (10 * (p.s : ℝ)^3 * σ / p.σ.a + 1 / p.X^40)

set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
def CanExpand (R : Routing (G p.s ℤ) (Option I → ℝ)) : Prop :=
  ∀ (A : ℝ) (j : ℕ) (B : ℝ), (p.s : ℝ)^56 ≤ A → A ≤ (p.s : ℝ)^220 →
    B = Expansion.level p.s A j → B ≤ p.X^1000 →
      ∃ D : ℕ, log D ≤ p.X^1100 ∧
        Routing.Shuttle R (fun g : Box p.s A => g.val) (fun g : Box p.s B => g.val)
          (labelCost (p.q * B * exp A) (p.q * p.X^610))
          (2 * exp (-A / (64 * p.s))) D

end OAI.NumberTheory.ABC.Effective.Fold
end
end
end

-- OAI.NumberTheory.ABC.Effective.Fold.SmallMasks
section


section

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport
open Real (exp log)
open OAI.LinearAlgebra

variable {s : ℕ} {x y : G s ℤ} {W V : ℝ}

@[simp] lemma reduceHom_simple (ℓ : ℕ) (i : Fin s) (z : ℤ) :
    reduceHom s ℓ (simple i z) = simple i (z : ZMod (ℓ ^ s)) :=
  map_simple ..

@[simp] lemma reduceHom_central [NeZero s] (ℓ : ℕ) (z : ℤ) :
    reduceHom s ℓ (central s z) = central s (z : ZMod (ℓ ^ s)) :=
  map_central ..

@[simp] lemma reduceHom_reduce (ℓ : ℕ) (x : G s ℤ) :
    reduceHom s ℓ (reduce ℓ x) = reduceHom s ℓ x := by
  apply entry_ext
  intro r
  change ((Decoder.entry (reduce ℓ x) r : ℤ) : ZMod (ℓ ^ s)) = _
  rw [reduce, entry_ofEntry, ZMod.intCast_mod]
  rfl

set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
lemma Tiny.mono (hx : Tiny V x) (h : V ≤ W) : Tiny W x :=
  fun i j => (hx i j).trans (Real.exp_le_exp.mpr h)

set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
lemma Tiny.mul (hx : Tiny V x) (hy : Tiny W y) : Tiny (s + V + W) (x * y) := by
  change BoxAux.Bound (Unitriangular.map (Int.castRingHom ℝ) (x * y)).toMatrix (s + V + W)
  rw [map_mul, Unitriangular.toMatrix_mul]
  apply BoxAux.Bound.mul hx hy

set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
lemma Tiny.of_entry (hW : 0 ≤ W) (h : ∀ r, |((Decoder.entry x r : ℤ) : ℝ)| ≤ exp W) :
    Tiny W x := by
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact h ⟨i, j, hij⟩
  · rw [x.diag_one, Int.cast_one, abs_one]
    exact Real.one_le_exp hW
  · rw [x.below_diag_zero hij, Int.cast_zero, abs_zero]
    exact (Real.exp_pos _).le

set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
lemma Tiny.elem (r : Root s) {z : ℤ} (hW : 0 ≤ W) (h : |(z : ℝ)| ≤ exp W) :
    Tiny W (r.elem z) := by
  apply Tiny.of_entry hW
  intro q
  rw [Root.entry_elem]
  split
  · exact h
  · simpa only [Int.cast_zero, abs_zero] using (Real.exp_pos W).le

set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
lemma Tiny.simple (i : Fin s) {z : ℤ} (hW : 0 ≤ W) (h : |(z : ℝ)| ≤ exp W) :
    Tiny W (simple i z) :=
  Tiny.elem _ hW h

set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
lemma Tiny.central [NeZero s] {z : ℤ} (hW : 0 ≤ W) (h : |(z : ℝ)| ≤ exp W) :
    Tiny W (central s z) :=
  Tiny.elem _ hW h

end OAI.NumberTheory.ABC.Effective.Fold

namespace OAI.NumberTheory.ABC.Effective.Params
open ABC Decoder Transport Fold Real

variable (p : Params)

set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
lemma modulus_small (ℓ : p.primes) :
    ((ℓ.val ^ p.s : ℕ) : ℝ) ≤ exp (p.X ^ 2) := by
  rw [Nat.cast_pow]
  calc
    _ ≤ (p.H ^ 100) ^ p.s := pow_le_pow_left₀ (by positivity) (p.prime_hi ℓ) _
    _ ≤ exp (p.X ^ 2) := by
      rw [← log_le_iff_le_exp (by have := p.H_pos; positivity),
        log_pow, log_pow, ← mul_assoc, mul_comm _ (↑(100 : ℕ) : ℝ), sq p.X]
      have : (↑(100 : ℕ) : ℝ) * p.s ≤ p.X := by
        calc
          _ ≤ (p.s : ℝ) ^ 2 := by
            rw [sq]
            exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) p.s_lo) (Nat.cast_nonneg _)
          _ ≤ p.k := (pow_le_pow_right₀ p.one_le_s (by decide)).trans p.s_pow
          _ ≤ p.X := p.k_le_X
      exact mul_le_mul_of_nonneg_left p.log_H (by positivity) |>.trans
        (mul_le_mul_of_nonneg_right this p.X_pos.le)

set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
lemma tiny_box {A : ℝ} (hA : A ≤ (p.s : ℝ) ^ 220) (x : Box p.s A) : Tiny p.X x.val := by
  apply Tiny.of_entry p.X_pos.le
  intro r
  rw [Box.entry_val, Int.cast_natCast, abs_of_nonneg (by positivity)]
  refine (x.coord_lt r).le.trans (exp_le_exp.mpr ?_)
  calc
    _ ≤ r.step * (p.s : ℝ) ^ 220 := by gcongr
    _ ≤ (p.s : ℝ) ^ 221 := by rw [pow_succ' _ 220]; gcongr; exact r.step_le
    _ ≤ p.X := (pow_le_pow_right₀ p.one_le_s (by decide)).trans (p.s_pow.trans p.k_le_X)

set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
lemma small_mod (ℓ : p.primes) (z : ℤ) :
    |((z % (ℓ.val ^ p.s : ℕ) : ℤ) : ℝ)| ≤ exp (p.X ^ 2) := by
  refine le_trans ?_ (p.modulus_small ℓ)
  have h : 0 < ((ℓ.val ^ p.s : ℕ) : ℤ) := by exact_mod_cast pow_pos (p.prime ℓ).pos p.s
  exact_mod_cast (abs_of_nonneg (Int.emod_nonneg z h.ne')).le.trans
    (Int.emod_lt_of_pos z h).le

set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
lemma tiny_reduce (ℓ : p.primes) (x : G p.s ℤ) :
    Tiny (p.X ^ 2) (reduce ℓ x) := by
  apply Tiny.of_entry (sq_nonneg _)
  intro r
  rw [reduce, entry_ofEntry]
  exact p.small_mod ℓ _

end OAI.NumberTheory.ABC.Effective.Params
end
end

-- OAI.NumberTheory.ABC.Effective.Fold.Encoding
section


section

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Fold
open ABC.Transport ABC.Decoder

variable {p : Params} {P : PacketSys (G p.s ℤ)} {L : ℝ}

set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
def FitsLabel (x : p.Label → G p.s ℤ) : Prop :=
  ∀ ℓ : p.primes, Tiny (p.X ^ 10) (x (some ℓ)) ∧
    reduceHom p.s ℓ (x (some ℓ)) = reduceHom p.s ℓ (x none)

set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
def rep (x : G p.s ℤ) : p.Label → G p.s ℤ
  | none => x
  | some ℓ => reduce ℓ x

set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
lemma fits_rep (x : G p.s ℤ) : FitsLabel (rep x) :=
  fun ℓ => ⟨(p.tiny_reduce ℓ x).mono (pow_le_pow_right₀ p.one_le_X (by decide)),
    reduceHom_reduce _ x⟩

namespace Pad

variable (b : Pad p P L)

set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
def enc (i : p.Label) (x : G p.s ℤ) (j : b.I) : G p.s ℤ :=
  b.mask j * rep x i

set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
def routing : Routing (G p.s ℤ) (p.Label → ℝ) where
  ride := FoldRide P Subtype.val b.enc
  mono := FoldRide.mono
  symm := FoldRide.symm
  trans := FoldRide.trans
  reindex := FoldRide.reindex
  of_match := FoldRide.of_match
  batch := FoldRide.batch
  leftTranslate _ := FoldRide.leftTranslate

variable {x y : p.Label → G p.s ℤ}

set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
private lemma amendment (hx : FitsLabel x) (hy : FitsLabel y) (h : x none = y none) :
    FamilyTrip P Subtype.val (fun i j => b.mask j * x i) (fun i j => b.mask j * y i)
      (labelCost 0 (p.q * p.X ^ 200)) (1 / p.X ^ 50) := by
  classical
  choose R good rid using fun ℓ =>
    b.repair ℓ (hx ℓ).1 (hy ℓ).1 (by rw [(hx ℓ).2, (hy ℓ).2, h])
  refine ⟨fun i => i.elim 1 R, ?_, fun ℓ => (rid ℓ).trans (red_one ℓ.val).symm⟩
  rintro (_ | ℓ)
  · apply Good.one
    have := p.X_pos
    simp [h]
    positivity
  · exact good ℓ

set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
theorem to_enc (hx : FitsLabel x) :
    FamilyTrip P Subtype.val (fun i j => b.mask j * x i) (fun i j => b.enc i (x none) j)
      (labelCost 0 (p.q * p.X ^ 200)) (1 / p.X ^ 50) :=
  b.amendment hx (fits_rep (x none)) rfl

set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
theorem of_enc (hx : FitsLabel x) :
    FamilyTrip P Subtype.val (fun i j => b.enc i (x none) j) (fun i j => b.mask j * x i)
      (labelCost 0 (p.q * p.X ^ 200)) (1 / p.X ^ 50) :=
  b.amendment (fits_rep (x none)) hx rfl

end Pad
end OAI.NumberTheory.ABC.Effective.Fold
end
end
end

-- OAI.NumberTheory.ABC.Effective.Fold.PaddedPath
section


section
noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport Real

variable {p : Params} {P : PacketSys (G p.s ℤ)} {L : ℝ}
    (b : Pad p P L)

set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
def connectorCost (p : Params) : p.Label → ℝ :=
  labelCost 0 (p.q * p.X ^ 200)

set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
def connectorLeak (p : Params) : ℝ :=
  1 / p.X ^ 50 + 1 / p.X ^ 50

set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
private theorem Pad.start {x : G p.s ℤ} (hx : Tiny (p.X ^ 10) x) :
    FamilyTrip P Subtype.val (fun _ => b.mask) (fun i => b.enc i x)
      (connectorCost p) (connectorLeak p) := by
  rw [← zero_add (connectorCost p)]
  have hx' : FitsLabel (p := p) (fun _ => x) := fun _ => ⟨hx, rfl⟩
  exact (FamilyTrip.of_match P (b.match_small hx) (fun _ => id)).trans (b.to_enc hx')

variable (y : p.Label → ℤ)

set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
private theorem Pad.stop {x : G p.s ℤ} (hx : Tiny (p.X ^ 10) x)
    (h : FitsLabel (fun i => central p.s (y i) * x)) :
    FamilyTrip P Subtype.val (fun i => b.enc i (central p.s (y none) * x))
      (fun i j => central p.s (y i) * b.mask j) (connectorCost p) (connectorLeak p) := by
  rw [← add_zero (connectorCost p)]
  refine (b.of_enc h).trans (l' := 1 / p.X ^ 50) ?_

  have comm (i) (u : G p.s ℤ) :
      u * (central p.s (y i) * x) = central p.s (y i) * (u * x) := by
    rw [← mul_assoc, ← central_comm, mul_assoc]
  simp_rw [comm]
  exact FamilyTrip.of_match P (b.match_small hx).symm (fun i u => central p.s (y i) * u)

variable (small : ∀ ℓ, |(y (some ℓ) : ℝ)| ≤ exp (p.X ^ 6))
    (cong : ∀ ℓ : p.primes, (ℓ.val : ℤ) ^ p.s ∣ y none - y (some ℓ))
include small cong

set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
private lemma fits_central {x : G p.s ℤ} (hx : Tiny p.X x) :
    FitsLabel (fun i => central p.s (y i) * x) := by
  intro ℓ
  refine ⟨((Tiny.central (pow_nonneg p.X_pos.le _) (small ℓ)).mul hx).mono
    (by exact (Classical.byContradiction (fun aHx0 => (by let zz24 := (p.X ^ 10 : ℝ); let zz25 := (@Rules.L false zz24); let zz13 := (p.X : ℝ); let zz14 := (@Rules.L false zz13); let zz27 := (@Rules.L false (2 : ℝ)); let zz22 := (Real.exp (spow p.s 300) : ℝ); let zz23 := (@Rules.L false zz22); let zz21 := (spow p.s 300 : ℝ); let zz19 := (Real.exp (spow p.k 10000) : ℝ); let zz20 := (@Rules.L false zz19); let zz17 := (spow p.k 10000 : ℝ); let zz18 := (@Rules.L false zz17); let zz15 := (↑p.k : ℝ); let zz16 := (@Rules.L false zz15); let zz141 := ((@Rules.npowLit false zz13 (10 : ℕ) rfl).2); let zz144 := (@Rules.exp_false zz17); let zz145 := (zz144.1); let zz146 := (boundsSafe p); let zz147 := (zz146.2); let zz149 := ((zz147.2).1); let zz151 := ((zz141.1) (@chainSW (0 : ℝ) zz19 zz13 zz145 zz149)); let zz168 := (↑p.s + p.X ^ 6 + p.X : ℝ); let zz171 := (↑p.s + p.X ^ 6 : ℝ); let zz172 := (↑p.s : ℝ); let zz169 := (p.X ^ 6 : ℝ); let zz170 := (@Rules.L false zz169); let zz312 := (@Rules.one_rule); let zz323 := (@Rules.exp_false zz21); let zz324 := (zz323.2); let zz331 := (zz144.2); let zz347 := (10000 : ℕ); let zz351 := ((((@slit false zz15 zz347 rfl).2).2).1); let zz373 := ((((@Rules.npowLit false zz13 (6 : ℕ) rfl).2).2).1); let zz380 := (@liftLe false zz22 zz15 (zz147.1) (zz323.1)); let zz386 := (@liftLe false zz19 zz13 zz149 zz145); let zz404 := ((((@Rules.log_rules false zz17).2).1) ((@seven zz15 zz347 (@Rules.powEven 5000)).1)); let zz428 := (@Rules.L false zz21); let zz429 := (@Rules.L false (1 : ℝ)); let zz433 := (300 : ℕ); let zz435 := ((@slit false zz172 zz433 rfl).2); let zz437 := (10 ^ 10 : ℝ); let zz471 := (@Rules.Scale.pow (10 : ℝ) (10 : ℕ) 10 1 (@Rules.Scale.nat 10)); let zz475 := (arithmetic18 zz437 zz312 (@Rules.Scale.linear zz437 (1 : ℝ) false 10000000000 0 zz471)); let zz476 := (zz146.1); let zz575 := (@Rules.log_two_false); let zz576 := (zz575.2); let zz578 := (arithmetic25 zz27 zz576); let zz592 := (@Rules.L false zz172); let zz638 := (@Rules.L false zz437); let zz670 := (@Rules.Scale.K false 10000000000 1); let zz699 := (@Rules.Scale.K false 2 1); let zz698 := (@Rules.Scale.K false 9765625 1); let zz788 := (zz575.1); let zz796 := (arithmetic15 zz699 zz27 zz788 (@Rules.Scale.K2 false)); let zz809 := (@Rules.Scale.K false 5 1); let zz898 := (arithmetic17 zz809 zz27 zz788 ((@Rules.Scale.enclose false 5 256 594 595 rfl rfl).1)); let zz909 := (arithmetic16 zz698 zz809 zz898 (@Rules.Scale.Kpower false 9765625 10 5 rfl)); let zz924 := (arithmetic14 zz670 zz699 zz698 zz796 zz909 (@Rules.Scale.Kproduct false 10000000000 10 2 9765625 rfl rfl)); let zz932 := (arithmetic13 zz638 zz670 zz924 (@Rules.Scale.liftUnit false zz437 false 10000000000 1 zz471)); let zz940 := (arithmetic12 zz592 zz638 zz932 (@liftLe false zz437 zz172 zz476 zz475)); let zz948 := ((zz435.2).1); let zz952 := (arithmetic11 zz428 zz592 zz940 zz948); let zz960 := (arithmetic24 zz429 zz27 zz428 (@RealTerm.eqLe zz429 (0 : ℝ) (@Rules.log_one_rule false)) zz578 zz952 zz312); let zz1107 := ((zz141.2).1); let zz1148 := (arithmetic36 zz170 zz27 zz25 zz23 zz21 zz20 zz17 zz14 zz18 zz16 zz312 zz576 zz324 zz331 zz1107 zz351 zz373 zz380 zz386 zz404 (@RealTerm.notLe zz21 (18446744073709551616 * (1 : ℝ)) (@revLe (@RealTerm.le zz21 (18446744073709551616 * (1 : ℝ))) zz428 (zz429 + (64 * zz27)) (@Rules.compareLe false false false 0 64 zz21 (1 : ℝ) ((zz435.1) (@chainSW (0 : ℝ) zz437 zz172 zz475 zz476))) zz960))); let zz1367 := (arithmetic37 zz592 zz27 zz25 zz23 zz21 zz20 zz17 zz14 zz428 zz18 zz16 zz312 zz576 zz324 zz331 zz1107 zz948 zz351 zz380 zz386 ((((@Rules.log_rules false zz21).2).1) ((@seven zz172 zz433 (@Rules.powEven 150)).1)) zz404 (@RealTerm.notLe zz21 (18446744073709551616 * (1 : ℝ)) (@revLe (@RealTerm.le zz21 (18446744073709551616 * (1 : ℝ))) zz428 (zz429 + (64 * zz27)) (@Rules.compareLe false false false 0 64 zz21 (1 : ℝ) ((zz435.1) (@chainSW (0 : ℝ) zz437 zz172 zz475 zz476))) zz960))); let zz1375 := (arithmetic35 zz24 zz13 zz168 zz23 zz21 zz20 zz17 zz171 zz18 zz16 zz172 zz169 zz170 zz14 zz312 (@Asym.realNLe zz168 zz24 aHx0) zz324 zz331 (@Rules.add_rule zz171 zz13) zz351 (@Rules.add_rule zz172 zz169) zz373 zz380 zz386 zz404 ((((@Rules.log_rules false zz169).2).1) ((@Rules.powEvenRules zz13 (6 : ℕ) (@Rules.powEven 3)).1)) (@RealTerm.notLe zz21 (18446744073709551616 * (1 : ℝ)) (@revLe (@RealTerm.le zz21 (18446744073709551616 * (1 : ℝ))) zz428 (zz429 + (64 * zz27)) (@Rules.compareLe false false false 0 64 zz21 (1 : ℝ) ((zz435.1) (@chainSW (0 : ℝ) zz437 zz172 zz475 zz476))) zz960)) (@RealTerm.notLe zz24 (4 * zz169) (@revLe (@RealTerm.le zz24 (4 * zz169)) zz25 (zz170 + (2 * zz27)) (@Rules.compareLe false false false 0 2 zz24 zz169 zz151) zz1148)) (@RealTerm.notLe zz24 (4 * zz172) (@revLe (@RealTerm.le zz24 (4 * zz172)) zz25 (zz592 + (2 * zz27)) (@Rules.compareLe false false false 0 2 zz24 zz172 zz151) zz1367))); exact (arithmetic34 zz25 zz14 zz27 zz23 zz21 zz20 zz17 zz18 zz16 (@Rules.compareLe false false false 0 2 zz24 zz13 zz151 zz1375) zz312 zz576 zz324 zz331 zz1107 zz351 zz380 zz386 zz404 (@RealTerm.notLe zz21 (18446744073709551616 * (1 : ℝ)) (@revLe (@RealTerm.le zz21 (18446744073709551616 * (1 : ℝ))) zz428 (zz429 + (64 * zz27)) (@Rules.compareLe false false false 0 64 zz21 (1 : ℝ) ((zz435.1) (@chainSW (0 : ℝ) zz437 zz172 zz475 zz476))) zz960))))))), ?_⟩
  have he : (y none : ZMod (ℓ.val ^ p.s)) = y (some ℓ) := by
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd,
      Int.natCast_pow]
    exact cong ℓ
  simp [he]

set_option maxRecDepth 2200 in
set_option maxHeartbeats 500000 in
theorem Pad.wrap {J : Type} [Fintype J] {x : J → G p.s ℤ} (hx : ∀ j, Tiny p.X (x j))
    {h : p.Label → ℝ} {l : ℝ}
    (t : b.routing.ride x (fun j => central p.s (y none) * x j) h l) :
    FamilyTrip P Subtype.val (fun _ (j : J × b.I) => b.mask j.2)
      (fun i j => central p.s (y i) * b.mask j.2)
      (connectorCost p + h + connectorCost p) (connectorLeak p + l + connectorLeak p) := by
  have hx' j : Tiny (p.X ^ 10) (x j) := (hx j).mono (le_self_pow₀ p.one_le_X (by decide))
  have path := FoldRide.forward t 1
  unfold encode at path
  simp only [one_mul] at path
  refine (FamilyTrip.trans ?_ path).trans ?_
  · exact FamilyTrip.batch fun j => b.start (x := x j) (hx' j)
  · exact FamilyTrip.batch fun j =>
      b.stop y (x := x j) (hx' j) (fits_central y small cong (x := x j) (hx j))

end OAI.NumberTheory.ABC.Effective.Fold
end
end
end

