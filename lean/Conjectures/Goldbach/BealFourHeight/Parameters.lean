import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul
/-
Adapted from OpenAI/math (Apache License 2.0, https://github.com/openai/math).
Regrouped for version 4.36.0, with explicit instances and arithmetic proofs.
-/
-- Effective/Params.lean
section
section

noncomputable section

namespace OAI.NumberTheory.ABC.Effective

open Real

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
structure Params where

  s : ℕ

  k : ℕ

  H : ℝ

  X : ℝ

  q : ℕ

  T : ℕ
  s_lo : 10 ^ 10 ≤ (s : ℝ)
  k_pow : ∃ l : ℕ, k = 2 ^ l
  k_lo : exp ((s : ℝ) ^ 300) ≤ k
  X_lo : exp ((k : ℝ) ^ 10000) ≤ X
  H_eq : H = X ^ 1000
  q_lo : H ^ 3 ≤ q
  q_hi : (q : ℝ) ≤ H ^ 4
  T_eq : (T : ℝ) = (1 / (s : ℝ)^3) * (k : ℝ)^6 * (q : ℝ)

namespace Params

variable (P : Params)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
lemma s_pos : 0 < (P.s : ℝ) := lt_of_lt_of_le (by norm_num) P.s_lo
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
lemma k_pos : 0 < (P.k : ℝ) := (exp_pos _).trans_le P.k_lo
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
lemma X_pos : 0 < P.X := (exp_pos _).trans_le P.X_lo
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
lemma H_pos : 0 < P.H := by
  have haux (x y : ℝ) (n : ℕ) (h : y = x ^ n) (hx : 0 < x) : 0 < y := h.symm ▸ pow_pos hx _
  exact haux P.X P.H 1000 P.H_eq P.X_pos
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
lemma q_pos : 0 < (P.q : ℝ) := (pow_pos P.H_pos _).trans_le P.q_lo

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
lemma T_pos : 0 < (P.T : ℝ) := by
  rw [P.T_eq]
  exact mul_pos (mul_pos (one_div_pos.mpr (pow_pos P.s_pos _)) (pow_pos P.k_pos _)) P.q_pos

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
instance : NeZero P.s := ⟨(Nat.cast_pos.mp P.s_pos).ne'⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
instance : NeZero P.k := ⟨(Nat.cast_pos.mp P.k_pos).ne'⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
instance : NeZero P.q := ⟨(Nat.cast_pos.mp P.q_pos).ne'⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
instance : NeZero P.T := ⟨(Nat.cast_pos.mp P.T_pos).ne'⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
def Q : ℕ := P.k ^ 3

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
def σ : ABC.Scale :=
  ⟨P.s, P.s_lo, P.k ^ 6, pow_pos (NeZero.pos P.k) 6⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
def primes : Finset ℕ :=
  (Finset.Icc ⌈P.H ^ 50⌉₊ ⌊P.H ^ 100⌋₊).filter Nat.Prime

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
lemma mem_primes {p : ℕ} :
    p ∈ P.primes ↔ (P.H ^ 50 ≤ p ∧ (p : ℝ) ≤ P.H ^ 100) ∧ p.Prime := by
  rw [primes, Finset.mem_filter, Finset.mem_Icc, Nat.ceil_le,
    Nat.le_floor_iff (pow_nonneg P.H_pos.le _)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
lemma prime_lo (ℓ : P.primes) : P.H ^ 50 ≤ (ℓ.val : ℝ) :=
  (P.mem_primes.mp ℓ.property).1.1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
lemma prime_hi (ℓ : P.primes) : (ℓ.val : ℝ) ≤ P.H ^ 100 :=
  (P.mem_primes.mp ℓ.property).1.2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
lemma prime (ℓ : P.primes) : ℓ.val.Prime :=
  (P.mem_primes.mp ℓ.property).2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
abbrev Label := Option ↥P.primes

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
def height : P.Label → ℝ
  | none => P.T * P.H
  | some _ => P.T * P.X ^ 995

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
lemma height_pos : ∀ i, 0 < P.height i
  | none => mul_pos P.T_pos P.H_pos
  | some _ => mul_pos P.T_pos (pow_pos P.X_pos _)

end Params
end OAI.NumberTheory.ABC.Effective
end
end
end

-- Effective/Controlled.lean
section
section

namespace OAI.NumberTheory.ABC.Effective

open ABC NumberField
open Real (log)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
structure Controlled (P : Params) {K : Type} [Field K] [NumberField K]
    (d : LooseProbeData K P.σ P.Label) : Prop where
  height : d.h = P.height
  row : log (Fintype.card d.Row) ≤ P.X ^ 5
  col : log (Fintype.card d.Col) ≤ P.X ^ 5
  saving : d.Saves none
  congr (ℓ : P.primes) (l : d.Alt) (r : d.Row) (c : d.Col) :
    (ℓ.val : 𝓞 K) ∣ d.probe none l r c - d.probe (some ℓ) l r c

end OAI.NumberTheory.ABC.Effective
end
end

-- Effective/Criterion.lean
section
section

namespace OAI.NumberTheory.ABC.Effective

open ABC NumberField Filter
open Real (exp)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
structure Example (P : Params) (K : Type) [Field K] [NumberField K]
    extends LooseProbeData K P.σ P.Label where
  controlled : Controlled P toLooseProbeData

  Axis : Type
  [axisFin : Fintype Axis]
  [axisDec : DecidableEq Axis]
  [axisNe : Nonempty Axis]
  axis_bound : Fintype.card Axis ≤ P.Q
  z : P.Label → Axis → ℤ
  z_none (x) : |(z none x : ℝ)| ≤ exp (2 * P.H / P.k)
  z_some (ℓ x) : |(z (some ℓ) x : ℝ)| ≤ exp (P.X ^ 5)
  z_congr (ℓ : P.primes) (x : Axis) : (ℓ.val : ℤ) ^ P.s ∣ z none x - z (some ℓ) x
  cert : ∃ᶠ p : ℕ in atTop,
    ∃ (_ : Fact p.Prime) (red : 𝓞 K →+* ZMod p),
    ∀ target, HasCert (fun i x => (z i x : Witt.W p P.s (ZMod p)))
      (fun i l => (probe i l).map red) first target
      (P.σ.Cstar * P.T * (p : ℝ) ^ (P.s - 1))
      (P.σ.rho * P.T * (p : ℝ) ^ (P.s - 1))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
noncomputable instance {P K} [Field K] [NumberField K] (d : Example P K) : Fintype d.Axis := d.axisFin
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
noncomputable instance {P K} [Field K] [NumberField K] (d : Example P K) : DecidableEq d.Axis := d.axisDec
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
instance {P K} [Field K] [NumberField K] (d : Example P K) : Nonempty d.Axis := d.axisNe

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
def Criterion : Prop :=
  ∀ (P : Params) (K : Type) [Field K] [NumberField K] (_ : Example P K), False

end OAI.NumberTheory.ABC.Effective
end
end

-- Effective/Fold/Network.lean
section
section

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport Real

noncomputable section

variable (p : Params)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
structure Network (P : PacketSys (G p.s ℤ)) (y : p.Label → Fin p.σ.n → ℤ) where
  start : ℝ
  hub : ℝ
  D : Type
  [fin : Fintype D]
  [dec : DecidableEq D]
  [nonempty : Nonempty D]
  size : log (Fintype.card D) ≤ p.H ^ 3
  size_minus : log (Fintype.card (Box p.s start)) ≤ p.σ.B
  size_plus : log (Fintype.card (Box p.s hub)) ≤ p.σ.cmask * p.σ.B
  minus : D → Box p.s start
  plus : D → Box p.s hub
  minus_even : EvenFibers minus
  plus_even : EvenFibers plus
  via : Matrix D D ℤ
  leg : p.Label → Fin p.σ.n → Matrix D D ℤ
  via_good (i : p.Label) :
    Good P (fun x => (minus x).val) (fun x => (plus x).val)
      via (p.σ.zeta * p.height i / (8 * p.σ.n)) (exp (-p.σ.lam * p.σ.B))
  leg_good (i j) :
    Good P (fun x => (plus x).val) (fun x => (plus x).val * central p.s (y i j))
      (leg i j) (p.σ.zeta * p.height i / (8 * p.σ.n)) (exp (-p.σ.kappa * p.σ.B))
  leg_cong (ℓ : p.primes) (j) : red ℓ (leg (some ℓ) j) = red ℓ (leg none j)

variable {p : Params} {P : PacketSys (G p.s ℤ)} {y : p.Label → Fin p.σ.n → ℤ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
instance (d : Network p P y) : Fintype d.D := d.fin
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
instance (d : Network p P y) : DecidableEq d.D := d.dec
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
instance (d : Network p P y) : Nonempty d.D := d.nonempty

end

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
def SimultaneousTransport : Prop :=
  ∀ (p : Params) (P : PacketSys (G p.s ℤ)) (y : p.Label → Fin p.σ.n → ℤ),
    P.Strong p.σ.a p.q →
    (∀ j, |(y none j : ℝ)| ≤ exp (3 * p.H / p.k)) →
    (∀ ℓ j, |(y (some ℓ) j : ℝ)| ≤ exp (p.X ^ 6)) →
    (∀ (ℓ : p.primes) j, (ℓ.val : ℤ) ^ p.s ∣ y none j - y (some ℓ) j) →
    Nonempty (Network p P y)

end OAI.NumberTheory.ABC.Effective.Fold
end
end

-- Effective/Price/Obstruction.lean
section
section

namespace OAI.NumberTheory.ABC.Effective.Price
open ABC

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
def Obstruction : Prop :=
  ∀ (p : Params) {K : Type} [Field K] [NumberField K] (d : Cost.Data K p.σ p.Label),
    Controlled p d.toLooseProbeData →
    Real.log (Fintype.card d.D) ≤ p.H ^ 3 →
    (∀ ℓ : p.primes, ∀ j, Transport.red ℓ (d.R (some ℓ) j) = Transport.red ℓ (d.R none j)) →
    (∀ f : Fin p.σ.N → p.Label, (d.restrict f).Decodable) →
    False

end OAI.NumberTheory.ABC.Effective.Price
end
end

-- Effective/Bounds.lean
section
section

namespace OAI.NumberTheory.ABC.Effective.Params

open Real
variable (P : Params)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
lemma s_pow : (P.s : ℝ) ^ 300 ≤ P.k :=
  (le_add_of_nonneg_right zero_le_one).trans ((add_one_le_exp _).trans P.k_lo)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
lemma k_pow_le : (P.k : ℝ) ^ 10000 ≤ P.X :=
  (le_add_of_nonneg_right zero_le_one).trans ((add_one_le_exp _).trans P.X_lo)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
lemma one_le_s : 1 ≤ (P.s : ℝ) := le_trans (by norm_num) P.s_lo

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
lemma s_le_k : (P.s : ℝ) ≤ P.k :=
  (le_self_pow₀ P.one_le_s (by decide)).trans P.s_pow

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
lemma one_le_k : 1 ≤ (P.k : ℝ) := P.one_le_s.trans P.s_le_k

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
lemma k_le_X : (P.k : ℝ) ≤ P.X :=
  (le_self_pow₀ P.one_le_k (by decide)).trans P.k_pow_le

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
lemma one_le_X : 1 ≤ P.X := P.one_le_k.trans P.k_le_X

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
lemma X_le_H : P.X ≤ P.H :=
  by rw [P.H_eq]; exact le_self_pow₀ P.one_le_X (by decide)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
lemma one_le_H : 1 ≤ P.H := P.one_le_X.trans P.X_le_H

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
lemma two_le_Q : 2 ≤ P.Q := by
  have hk : (2 : ℝ) ≤ P.k := (le_trans (by norm_num) P.s_lo).trans P.s_le_k
  unfold Q
  exact_mod_cast hk.trans (le_self_pow₀ P.one_le_k (show 3 ≠ 0 from by decide))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
lemma T_lo : (P.q : ℝ) ≤ P.T := by
  rw [P.T_eq, one_div_mul_eq_div]
  apply le_mul_of_one_le_left P.q_pos.le
  rw [one_le_div (pow_pos P.s_pos _)]
  exact (pow_le_pow_left₀ P.s_pos.le P.s_le_k _).trans
    (pow_le_pow_right₀ P.one_le_k (by decide))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
lemma T_hi : (P.T : ℝ) ≤ P.H ^ 5 := by
  rw [P.T_eq, one_div_mul_eq_div, pow_succ' P.H]
  apply mul_le_mul _ P.q_hi P.q_pos.le P.H_pos.le
  exact (div_le_self (pow_nonneg P.k_pos.le _) (one_le_pow₀ P.one_le_s)).trans
    ((pow_le_pow_right₀ P.one_le_k (by decide)).trans (P.k_pow_le.trans P.X_le_H))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
lemma log_H : log P.H ≤ P.X := by
  rw [P.H_eq, log_pow]
  norm_num
  have hX : 10^10 ≤ P.X := (P.s_lo.trans P.s_le_k).trans P.k_le_X
  have h : log (P.X / 10000) ≤ P.X / 10000 := log_le_self (by positivity)
  rw [log_div P.X_pos.ne' (by norm_num)] at h
  linarith [log_le_self (by norm_num : (0 : ℝ) ≤ 10000)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
lemma bounds :
    10 ^ 10 ≤ (P.s : ℝ) ∧
    exp ((P.s : ℝ) ^ 300) ≤ P.k ∧
    exp ((P.k : ℝ) ^ 10000) ≤ P.X ∧
    P.H = P.X ^ 1000 ∧
    P.H ^ 3 ≤ P.q ∧
    (P.q : ℝ) ≤ P.H ^ 4 ∧
    (P.T : ℝ) = (1 / (P.s : ℝ)^3) * (P.k : ℝ)^6 * P.q ∧
    P.σ.S = P.s ∧ P.σ.n = P.k ^ 6 ∧ P.Q = P.k ^ 3 :=
  ⟨P.s_lo, P.k_lo, P.X_lo, P.H_eq, P.q_lo, P.q_hi, P.T_eq, rfl, rfl, rfl⟩

end OAI.NumberTheory.ABC.Effective.Params
end
end

-- Effective/Primes.lean
section
namespace OAI.NumberTheory.ABC.Effective.Params

open Real

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
private lemma primes_up_to (x : ℝ) (h : 10000 ≤ x) :
    3 * x ^ 90 ≤ (Nat.primeCounting ⌊x ^ 100⌋₊ : ℝ) := by
  have hx : 1 ≤ x := le_trans (by norm_num) h
  have h100 : 1 < x ^ 100 := one_lt_pow₀ (lt_of_lt_of_le (by norm_num) h) (by decide)
  apply le_trans _ (Chebyshev.pi_ge' h100)
  rw [le_div_iff₀ (log_pos h100), log_pow, Nat.cast_ofNat]
  have hl := log_le_self (show 0 ≤ x from by linarith)
  have h1 : 3 * x ^ 90 * (100 * log x) ≤ 300 * x ^ 91 := by
    rw [show 300 * x ^ 91 = 3 * x ^ 90 * (100 * x) by ring]
    gcongr
  have h2 : log (x ^ 100 + 2) ≤ 3 + 100 * x := by
    calc
      _ ≤ log (3 * x ^ 100) := log_le_log (by positivity) (by linarith)
      _ ≤ _ := by
        rw [log_mul (by norm_num) (by positivity), log_pow, Nat.cast_ofNat]
        linarith [log_le_self (show (0 : ℝ) ≤ 3 from by norm_num)]
  have h3 : (1/2 : ℝ) ≤ log 2 := by
    linarith [one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 from by norm_num)]
  have h4 : 10000 * x ^ 91 ≤ x ^ 100 := by
    rw [show x ^ 100 = x ^ 9 * x ^ 91 by ring]
    exact mul_le_mul_of_nonneg_right (h.trans (le_self_pow₀ hx (by decide))) (by positivity)
  linarith [mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr h100.le),
    show x ≤ x ^ 91 from le_self_pow₀ hx (by decide)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem primes_card (P : Params) : P.H ^ 90 ≤ (P.primes.card : ℝ) := by
  have hsub : Nat.primesLE ⌊P.H ^ 100⌋₊ ⊆ Finset.range ⌈P.H ^ 50⌉₊ ∪ P.primes := by
    intro p hp
    rw [Finset.mem_union, Finset.mem_range]
    refine or_iff_not_imp_left.mpr fun h => ?_
    obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hp
    exact P.mem_primes.mpr ⟨⟨Nat.ceil_le.mp (not_lt.mp h),
      (Nat.le_floor_iff (pow_nonneg P.H_pos.le _)).mp hle⟩, hpr⟩
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le ..)
  rw [Finset.card_range, Nat.primesLE_card_eq_primeCounting] at hc
  replace hc := (Nat.cast_le (α := ℝ)).mpr hc
  rw [Nat.cast_add] at hc
  have h : 10000 ≤ P.H :=
    (((le_trans (by norm_num) P.s_lo).trans P.s_le_k).trans P.k_le_X).trans P.X_le_H
  linarith [primes_up_to P.H h,
    Nat.ceil_lt_add_one (pow_nonneg P.H_pos.le 50),
    pow_le_pow_right₀ P.one_le_H (by decide : 50 ≤ 90),
    one_le_pow₀ (n := 90) P.one_le_H]

end OAI.NumberTheory.ABC.Effective.Params
end

-- Effective/Statement.lean
section
section

namespace OAI.NumberTheory.ABC.Effective

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
noncomputable def eta (δ : ℝ) : ℝ := δ / (1 + 2 * δ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
noncomputable def wittLength (η : ℝ) : ℕ := 2 ^ ⌈64000 / η⌉₊

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
noncomputable def digitCount (η : ℝ) : ℕ := 2 ^ ((wittLength η) ^ 50)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
noncomputable def heightThreshold (η : ℝ) : ℕ := 2 ^ ((digitCount η) ^ 3)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
noncomputable def cutoff (δ : ℝ) : ℕ := 3 ^ heightThreshold (eta δ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
def LogRadicalBound : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 2 → ∀ a b c : ℕ,
    0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    (heightThreshold η : ℝ) ≤ Real.log c →
    (1 - η) * Real.log c < Real.log (radical (a * b * c))

end OAI.NumberTheory.ABC.Effective
end
end

-- Effective/Line/Statement.lean
section
section

namespace OAI.NumberTheory.ABC.Effective.Line

open ABC.Witt ABC.Vanishing Filter

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
def Nonvanishing : Prop :=
  ∀ {ε : ℝ} {s T : ℕ} [NeZero s], 0 < ε → ε ≤ 1/100 →
    40 ≤ ε * Real.log s → 2 ≤ s → s^6 + 2 ≤ T →
    ∀ᶠ p : ℕ in atTop,
      ∀ [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectRing K p]
        (c : Fin 3 → Matrix (Fin 2) (Fin 2) (Witt.W p s K)),
        (∀ i, ∃ d : Matrix (Fin 2) (Fin 2) (Witt.W p s K), c i * d = 1) →
        ∀ x y : Witt.W p s K, W.base y ≠ 0 →
        (∀ i, W.base (c i 0 1) - W.base x / W.base y * W.base (c i 1 1) ≠ 0) →
        ∃ f, TargetGood ε (T * (p:ℝ)^(s-1)) c f ∧ waeval ![x,y] f ≠ 0

end OAI.NumberTheory.ABC.Effective.Line
end
end
