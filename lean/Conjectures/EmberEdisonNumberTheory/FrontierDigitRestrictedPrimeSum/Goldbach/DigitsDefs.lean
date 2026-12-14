import Statements
import Conjectures.EmberEdisonNumberTheory.FrontierDigitRestrictedPrimeSum.Goldbach.Exceptional
import Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeWindow.Goldbach.Fourier
import Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeWindow.Goldbach.ModelCountAux2

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DigitsDefs (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach

open Finset Filter
open scoped Classical

noncomputable section

namespace Digits

def digitSet (g b : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | k + 1 => ((digitSet g b k) ×ˢ ((range g).erase b)).image (fun p => p.2 + g * p.1)

def digitPoly (g b : ℕ) (t : ℝ) : ℂ := ∑ d ∈ (range g).erase b, e ((d : ℝ) * t)

def digitSum (g b k : ℕ) (α : ℝ) : ℂ := ∑ a ∈ digitSet g b k, e ((a : ℝ) * α)

def localAvg (g b : ℕ) (p t : ℝ) : ℝ :=
  (∑ c ∈ range g, ‖digitPoly g b (((c : ℝ) + t) / g)‖ ^ p) / g

def moment (g b k K : ℕ) (p : ℝ) : ℝ :=
  (∑ ℓ ∈ range (g ^ K), ‖digitSum g b k ((ℓ : ℝ) / ((g ^ K : ℕ) : ℝ))‖ ^ p) / ((g ^ K : ℕ) : ℝ)

def Mbound (g : ℕ) : ℝ := 4 + Real.log g

def kdig (g N : ℕ) : ℕ := Nat.log g N

def dset (g b N : ℕ) : Finset ℕ := digitSet g b (kdig g N)

def singA (g b N : ℕ) : ℝ :=
  (g : ℝ) / (Nat.totient g : ℝ) *
    ((((range g).erase b).filter (fun l => Nat.Coprime (N - l) g)).card : ℝ) / ((g : ℝ) - 1)

def digitLam (g b N : ℕ) : ℝ := ∑ a ∈ dset g b N, ArithmeticFunction.vonMangoldt (N - a)

def digitPrime (g b N : ℕ) : ℝ :=
  ∑ a ∈ (dset g b N).filter (fun a => (N - a).Prime), Real.log ((N - a : ℕ) : ℝ)

def digitModel (g b N : ℕ) : ℝ := ∑ a ∈ dset g b N, modelR (Exc.Q0par N) (N - a)

def fracMass (g b k : ℕ) (Q : Finset ℕ) : ℝ :=
  ∑ q ∈ Q, (∑ h ∈ (range q).filter (fun h => Nat.Coprime h q),
    ‖digitSum g b k ((h : ℝ) / q)‖) / (Nat.totient q : ℝ)

def badModuli (g Q0 : ℕ) : Finset ℕ := (Icc 1 Q0).filter (fun q => Squarefree q ∧ ¬ q ∣ g)

end Digits

open Digits

def dg_digits : Prop :=
  ∀ g b k : ℕ, 2 ≤ g → b < g →
    (digitSet g b k).card = (g - 1) ^ k ∧ digitSet g b k ⊆ range (g ^ k) ∧
    (∀ a ∈ digitSet g b k, b ∉ Nat.digits g a) ∧
    ∀ α : ℝ, ‖digitSum g b k α‖ ≤ ((g : ℝ) - 1) ^ k

def dg_split : Prop :=
  ∀ g b j l : ℕ, ∀ α : ℝ,
    digitSum g b (j + l) α = digitSum g b j α * digitSum g b l ((g : ℝ) ^ j * α) ∧
    digitSum g b 1 α = digitPoly g b α

def dg_moment : Prop :=
  ∀ (g b k K : ℕ) (p M : ℝ), 2 ≤ g → 0 < p → k ≤ K →
    (∀ t : ℝ, 0 ≤ t → t < 1 → localAvg g b p t ≤ M) → moment g b k K p ≤ M ^ k

def dg_local_l1 : Prop :=
  ∀ g b : ℕ, 3 ≤ g → b < g → ∀ t : ℝ, 0 ≤ t → t < 1 → localAvg g b 1 t ≤ Mbound g

def dg_threshold : Prop :=
  ∀ g : ℕ, 10 ^ 5 ≤ g →
    (g : ℝ) ^ (3 / 4 : ℝ) * Mbound g < (g : ℝ) - 1 ∧
    ((g : ℝ) * Mbound g / ((g : ℝ) - 1)) ^ 2 < (g : ℝ) ^ (3 / 4 : ℝ) ∧
    (g : ℝ) ^ (99 / 100 : ℝ) ≤ (g : ℝ) - 1

def dg_convolution : Prop :=
  ∀ (F : ℕ → ℂ) (N K : ℕ) (S : Finset ℕ), 0 < K → N ≤ K → (∀ a ∈ S, a < N) →
    (K : ℂ) * ∑ a ∈ S, F (N - a) =
      ∑ ℓ ∈ range K, expSum F N ((ℓ : ℝ) / K) * (∑ a ∈ S, e ((a : ℝ) * ((ℓ : ℝ) / K))) *
        e (-((N : ℝ) * ((ℓ : ℝ) / K)))

def dg_error : Prop :=
  DirichletLZerosOnLine → ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ g b N : ℕ, 3 ≤ g → b < g →
    16 ^ 12 ≤ N → g ≤ N →
    |digitLam g b N - digitModel g b N| ≤
      C * (N : ℝ) ^ (3 / 4 : ℝ) * Real.log N ^ B * Mbound g ^ kdig g N

def dg_model_ramanujan : Prop :=
  ∀ Q0 m : ℕ, modelR Q0 m = ∑ q ∈ Icc 1 Q0,
    ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) * ModelCount.ram q m

def dg_kluyver : Prop :=
  ∀ q n : ℕ, 0 < q →
    ((ModelCount.ram q n : ℝ) : ℂ) =
      ∑ h ∈ (range q).filter (fun h => Nat.Coprime h q), e ((h : ℝ) * n / q)

def dg_local_main : Prop :=
  ∀ g b k N : ℕ, 2 ≤ g → b < g → 1 ≤ k → g ^ k ≤ N →
    ∑ a ∈ digitSet g b k, ∑ q ∈ g.divisors,
        ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) * ModelCount.ram q (N - a) =
      singA g b N * ((g : ℝ) - 1) ^ k

def dg_singular_pos : Prop :=
  ∀ g b N : ℕ, 3 ≤ g → b < g → g ≤ N → 1 / 2 ≤ singA g b N

def dg_pointwise : Prop :=
  ∀ g b k q h : ℕ, 43 ≤ g → b < g → Squarefree q → ¬ q ∣ g → Nat.Coprime h q →
    ‖digitSum g b k ((h : ℝ) / q)‖ ≤ ((g : ℝ) - 1) ^ k * (7 / 10 : ℝ) ^ (k / (Nat.log g q + 2))

def dg_large_sieve : Prop :=
  ∀ (g b k j R : ℕ) (M : ℝ), 2 ≤ g → b < g → j ≤ k → 1 ≤ R → R ^ 2 ≤ g ^ j →
    (∀ t : ℝ, 0 ≤ t → t < 1 → localAvg g b 1 t ≤ M) →
    ∑ q ∈ Icc 1 R, ∑ h ∈ (range q).filter (fun h => Nat.Coprime h q),
        ‖digitSum g b k ((h : ℝ) / q)‖ ≤
      (3 + 2 * Real.log R) * ((g : ℝ) - 1) ^ (k - j) * (g : ℝ) ^ j * M ^ j

def dg_main_error : Prop :=
  ∀ g b : ℕ, 10 ^ 5 ≤ g → b < g → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    fracMass g b (kdig g N) (badModuli g (Exc.Q0par N)) ≤ ε * ((g : ℝ) - 1) ^ kdig g N

def dg_main : Prop :=
  ∀ g b : ℕ, 10 ^ 5 ≤ g → b < g → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    |digitModel g b N - singA g b N * ((g : ℝ) - 1) ^ kdig g N| ≤ ε * ((g : ℝ) - 1) ^ kdig g N

def dg_prime_powers : Prop :=
  ∀ g b N : ℕ, 2 ≤ g → b < g → 1 ≤ N →
    0 ≤ digitLam g b N - digitPrime g b N ∧
      digitLam g b N - digitPrime g b N ≤ 2 * Real.sqrt N * Real.log N

def dg_quantitative : Prop :=
  DirichletLZerosOnLine → ∀ g b : ℕ, 10 ^ 5 ≤ g → b < g → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ N : ℕ in atTop,
      |digitLam g b N - singA g b N * ((g : ℝ) - 1) ^ kdig g N| ≤ ε * ((g : ℝ) - 1) ^ kdig g N

def dg_target : Prop :=
  DirichletLZerosOnLine → ∀ g b : ℕ, 10 ^ 5 ≤ g → b < g →
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ p a : ℕ, p.Prime ∧ b ∉ Nat.digits g a ∧ p + a = N

def MobiusExpSumBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (α : ℝ), 2 ≤ N →
    ‖∑ m ∈ Icc 1 N, ((ArithmeticFunction.moebius m : ℤ) : ℂ) * e ((m : ℝ) * α)‖ ≤
      C * (N : ℝ) ^ (3 / 4 + ε)

def dg_chowla : Prop :=
  MobiusExpSumBound → ∀ g b : ℕ, 10 ^ 5 ≤ g → b < g → ∃ (C δ : ℝ), 0 < C ∧ 0 < δ ∧
    ∀ N : ℕ, g ≤ N →
      |∑ a ∈ dset g b N, ((ArithmeticFunction.moebius (N - a) : ℤ) : ℝ)| ≤
        C * ((g : ℝ) - 1) ^ kdig g N * (N : ℝ) ^ (-δ)

example : (10 : ℕ) ^ 5 = 100000 := by norm_num

example : dg_target = (DirichletLZerosOnLine → ∀ g b : ℕ, 100000 ≤ g → b < g →
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ p a : ℕ, p.Prime ∧ b ∉ Nat.digits g a ∧ p + a = N) := rfl

example (g : ℕ) : Mbound g = 4 + Real.log g := rfl
example (g N : ℕ) : kdig g N = Nat.log g N := rfl
example (g b N : ℕ) : dset g b N = digitSet g b (Nat.log g N) := rfl
example : kdig 10 12345 = 4 := by
  unfold kdig
  exact (Nat.log_eq_iff (by norm_num)).2 ⟨by norm_num, by norm_num⟩

example (g b N : ℕ) : digitModel g b N =
    ∑ a ∈ digitSet g b (Nat.log g N), modelR ⌊Exc.tpar N ^ 4 / 2⌋₊ (N - a) := rfl

example (N : ℕ) : Exc.tpar N ^ 9 = (N : ℝ) ^ (3 / 4 : ℝ) := Exc.tpar_pow9 N
private theorem digitSet_card_of_lt (g b k : ℕ) (hb : b < g) :
    (digitSet g b k).card = (g - 1) ^ k := by
  have hg : 0 < g := Nat.zero_lt_of_lt hb
  induction k with
  | zero => simp only [digitSet, card_singleton, pow_zero]
  | succ k ih =>
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.2 + g * p.1)
        (↑((digitSet g b k) ×ˢ ((range g).erase b)) : Set (ℕ × ℕ)) := by
      intro x hx y hy hxy
      change x ∈ (digitSet g b k) ×ˢ ((range g).erase b) at hx
      change y ∈ (digitSet g b k) ×ˢ ((range g).erase b) at hy
      have hx' : x.2 < g := mem_range.mp (mem_erase.mp (mem_product.mp hx).2).2
      have hy' : y.2 < g := mem_range.mp (mem_erase.mp (mem_product.mp hy).2).2
      have hdiv (p : ℕ × ℕ) (hp : p.2 < g) : (p.2 + g * p.1) / g = p.1 := by
        rw [Nat.add_mul_div_left _ _ hg, Nat.div_eq_of_lt hp, Nat.zero_add]
      have hmod (p : ℕ × ℕ) (hp : p.2 < g) : (p.2 + g * p.1) % g = p.2 := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp]
      have hfst := congrArg (fun n : ℕ => n / g) hxy
      have hsnd := congrArg (fun n : ℕ => n % g) hxy
      exact Prod.ext ((hdiv x hx').symm.trans (hfst.trans (hdiv y hy')))
        ((hmod x hx').symm.trans (hsnd.trans (hmod y hy')))
    rw [digitSet, card_image_of_injOn hinj, card_product, card_erase_of_mem (mem_range.mpr hb),
      card_range, ih, pow_succ]

example : digitSet 10 3 0 = {0} := rfl
example : digitSet 3 1 2 = {0, 2, 6, 8} := by decide
example : (digitSet 4 2 3).card = 27 := by decide
example : (digitSet 10 0 2).card = 81 := by
  calc (digitSet 10 0 2).card = (10 - 1) ^ 2 := digitSet_card_of_lt 10 0 2 (by decide)
    _ = 81 := by decide
example : ∀ a ∈ digitSet 3 1 2, 1 ∉ Nat.digits 3 a := by decide

example : singA 10 3 100 = 5 / 6 := by
  have hc : ((((range 10).erase 3).filter (fun l => Nat.Coprime (100 - l) 10)).card) = 3 := by
    decide
  have ht : Nat.totient 10 = 4 := by decide
  unfold singA
  rw [hc, ht]
  norm_num

example : badModuli 6 10 = {5, 7, 10} := by decide +kernel

example (hs : dg_split) (g b k : ℕ) (α : ℝ) :
    digitSum g b (k + 1) α = digitPoly g b α * digitSum g b k ((g : ℝ) * α) := by
  have h := hs g b 1 k α
  rw [Nat.add_comm k 1, h.1, h.2, pow_one]

example (hm : dg_moment) (hl : dg_local_l1) (g b k : ℕ) (hg : 3 ≤ g) (hb : b < g) :
    moment g b k (k + 1) 1 ≤ Mbound g ^ k :=
  hm g b k (k + 1) 1 (Mbound g) (by omega) one_pos (by omega)
    (fun t h0 h1 => hl g b hg hb t h0 h1)

example (hl : dg_local_l1) (hs : dg_large_sieve) (g b k j R : ℕ) (hg : 3 ≤ g) (hb : b < g)
    (hjk : j ≤ k) (hR : 1 ≤ R) (hRj : R ^ 2 ≤ g ^ j) :
    ∑ q ∈ Icc 1 R, ∑ h ∈ (range q).filter (fun h => Nat.Coprime h q),
        ‖digitSum g b k ((h : ℝ) / q)‖ ≤
      (3 + 2 * Real.log R) * ((g : ℝ) - 1) ^ (k - j) * (g : ℝ) ^ j * Mbound g ^ j :=
  hs g b k j R (Mbound g) (by omega) hb hjk hR hRj (fun t h0 h1 => hl g b hg hb t h0 h1)

example (hd : dg_digits) (g b N : ℕ) (hg : 2 ≤ g) (hb : b < g) (hN : 1 ≤ N) :
    ∀ a ∈ dset g b N, a < N := by
  intro a ha
  have h1 := (hd g b (kdig g N) hg hb).2.1 ha
  have h2 : g ^ kdig g N ≤ N := Nat.pow_log_le_self g (by omega)
  exact lt_of_lt_of_le (Finset.mem_range.1 h1) h2

example : ((10 ^ 5 : ℕ) : ℝ) ^ (3 / 4 : ℝ) * Mbound (10 ^ 5) < ((10 ^ 5 : ℕ) : ℝ) - 1 ∧
    (((10 ^ 5 : ℕ) : ℝ) * Mbound (10 ^ 5) / (((10 ^ 5 : ℕ) : ℝ) - 1)) ^ 2 <
      ((10 ^ 5 : ℕ) : ℝ) ^ (3 / 4 : ℝ) ∧
    ((10 ^ 5 : ℕ) : ℝ) ^ (99 / 100 : ℝ) ≤ ((10 ^ 5 : ℕ) : ℝ) - 1 := by
  have hx : (0 : ℝ) ≤ ((10 ^ 5 : ℕ) : ℝ) := by positivity
  have hlog2 := Real.log_two_lt_d9
  have h54 : Real.log (5 / 4 : ℝ) ≤ 1 / 4 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 / 4 by norm_num)
    linarith
  have hlog10 : Real.log 10 ≤ 2.33 := by
    have h : Real.log 10 = 3 * Real.log 2 + Real.log (5 / 4) := by
      have e10 : (10 : ℝ) = 2 ^ 3 * (5 / 4) := by norm_num
      rw [e10, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      norm_num
    rw [h]
    norm_num at hlog2 ⊢
    linarith
  have hM : Mbound (10 ^ 5) ≤ 15.65 := by
    unfold Mbound
    have h : Real.log (((10 ^ 5 : ℕ) : ℝ)) = 5 * Real.log 10 := by
      rw [show (((10 ^ 5 : ℕ) : ℝ)) = (10 : ℝ) ^ 5 by norm_num, Real.log_pow]
      norm_num
    rw [h]
    linarith
  have hMpos : 0 < Mbound (10 ^ 5) := by
    unfold Mbound
    have : 0 ≤ Real.log (((10 ^ 5 : ℕ) : ℝ)) := Real.log_nonneg (by norm_num)
    linarith
  have h4 : (((10 ^ 5 : ℕ) : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = ((10 ^ 5 : ℕ) : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  have hup : ((10 ^ 5 : ℕ) : ℝ) ^ (3 / 4 : ℝ) ≤ 5624 := by
    by_contra hcon
    replace hcon := not_le.mp hcon
    have := pow_lt_pow_left₀ hcon (by norm_num) (by norm_num : (4 : ℕ) ≠ 0)
    rw [h4] at this
    norm_num at this
  have hlo : 4999 ≤ ((10 ^ 5 : ℕ) : ℝ) ^ (3 / 4 : ℝ) := by
    by_contra hcon
    replace hcon := not_le.mp hcon
    have h0 : (0 : ℝ) ≤ ((10 ^ 5 : ℕ) : ℝ) ^ (3 / 4 : ℝ) := by positivity
    have := pow_lt_pow_left₀ hcon h0 (by norm_num : (4 : ℕ) ≠ 0)
    rw [h4] at this
    norm_num at this
  refine ⟨?_, ?_, ?_⟩
  · calc ((10 ^ 5 : ℕ) : ℝ) ^ (3 / 4 : ℝ) * Mbound (10 ^ 5) ≤ 5624 * 15.65 :=
          mul_le_mul hup hM hMpos.le (by norm_num)
      _ < ((10 ^ 5 : ℕ) : ℝ) - 1 := by norm_num
  · have h1 : ((10 ^ 5 : ℕ) : ℝ) * Mbound (10 ^ 5) / (((10 ^ 5 : ℕ) : ℝ) - 1) ≤ 15.66 := by
      rw [div_le_iff₀ (by norm_num)]
      push_cast
      nlinarith
    have h2 : 0 ≤ ((10 ^ 5 : ℕ) : ℝ) * Mbound (10 ^ 5) / (((10 ^ 5 : ℕ) : ℝ) - 1) := by
      have : (0 : ℝ) < ((10 ^ 5 : ℕ) : ℝ) - 1 := by norm_num
      positivity
    calc (((10 ^ 5 : ℕ) : ℝ) * Mbound (10 ^ 5) / (((10 ^ 5 : ℕ) : ℝ) - 1)) ^ 2 ≤ 15.66 ^ 2 :=
          pow_le_pow_left₀ h2 h1 2
      _ < 4999 := by norm_num
      _ ≤ _ := hlo
  ·
    let x : ℝ := ((10 ^ 5 : ℕ) : ℝ)
    change x ^ (99 / 100 : ℝ) ≤ x - 1
    have htwo : 2 ≤ x := by norm_num [x]
    have hxpos : 0 < x := zero_lt_two.trans_le htwo
    have hxsub : 0 < x - 1 := sub_pos.mpr (one_lt_two.trans_le htwo)
    have hlogx : Real.log 2 ≤ Real.log x := Real.log_le_log zero_lt_two htwo
    have hlogratio : Real.log (x / (x - 1)) ≤ 1 / 99999 := by
      calc
        Real.log (x / (x - 1)) ≤ x / (x - 1) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hxpos hxsub)
        _ = 1 / 99999 := by norm_num [x]
    rw [Real.log_div hxpos.ne' hxsub.ne'] at hlogratio
    have hhalf : (1 / 2 : ℝ) < Real.log 2 := by
      refine lt_trans ?_ Real.log_two_gt_d9
      norm_num
    have hdiff : 100 * (Real.log x - Real.log (x - 1)) ≤ Real.log x := calc
      _ ≤ 100 * (1 / 99999) := mul_le_mul_of_nonneg_left hlogratio (by norm_num)
      _ ≤ 1 / 2 := by norm_num
      _ ≤ Real.log 2 := hhalf.le
      _ ≤ Real.log x := hlogx
    apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hxpos _) hxsub).mp
    rw [Real.log_rpow hxpos, div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 100)]
    calc
      99 * Real.log x = (100 * (Real.log x - Real.log (x - 1)) - Real.log x) +
          Real.log (x - 1) * 100 := by ring
      _ ≤ 0 + Real.log (x - 1) * 100 := by
        have hle := add_le_add_right (sub_nonpos.mpr hdiff) (Real.log (x - 1) * 100)
        convert hle using 1 <;> ring
      _ = _ := zero_add _

end
end Goldbach
