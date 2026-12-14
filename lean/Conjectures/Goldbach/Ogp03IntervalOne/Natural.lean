import Mathlib
import Conjectures.Goldbach.Ogp03IntervalOne.Rate

open Finset Filter Topology ChowlaPoolTypeI
open scoped Classical
noncomputable section
namespace Ogp

def Raw (f : ℕ → ℂ) : Prop := (∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1) ∧
  ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → f (a*b) = f a * f b

def nz (f : ℕ → ℂ) (n : ℕ) : ℂ := if n = 0 then 0 else f n

lemma nz_eq {n : ℕ} (hn : 0 < n) (f : ℕ → ℂ) : nz f n = f n :=
  ite_eq_right hn.ne'

lemma Raw.extend {f : ℕ → ℂ} (hf : Raw f) (h1 : f 1 = 1) : Bdd (nz f) := by
  constructor
  · intro n
    by_cases h : n = 0
    · simp [nz,h]
    rw [nz_eq (Nat.pos_of_ne_zero h)]
    exact hf.1 n (Nat.pos_of_ne_zero h)
  · simpa [nz] using h1
  · intro a b hc
    by_cases ha : a = 0
    · simp [nz,ha]
    by_cases hb : b = 0
    · simp [nz,hb]
    have hp := Nat.pos_of_ne_zero ha
    have hq := Nat.pos_of_ne_zero hb
    rw [nz_eq (Nat.mul_pos hp hq),nz_eq hp,nz_eq hq,hf.2 a b hp hq hc]

def Large (L δ : ℝ) (f : ℕ → ℂ) : Prop :=
  ∀ p : ℕ, p.Prime → Real.exp (L^(1-δ)) < (p : ℝ) → f p = -1

lemma Large.matches {L δ e : ℝ} {H : ℕ} {f : ℕ → ℂ} (hf : Large L δ f)
    (hl : 1 ≤ L) (hm : L ≤ Real.log H) (hd : δ < 1) (he : e ≤ δ) (hd' : 0 < δ) :
    Matches (bigZ e H) (nz f) := by
  intro p hp hz
  have hc := Real.rpow_le_rpow (zero_le_one.trans hl) hm (show 0 ≤ 1-δ by linarith)
  have hl' := Real.rpow_le_rpow_of_exponent_le (hl.trans hm) (show 1-δ ≤ 1-e/8 by linarith)
  rw [nz_eq hp.pos]
  exact hf p hp ((Real.exp_le_exp.mpr (hc.trans hl')).trans_lt
    ((Nat.floor_lt (Real.exp_nonneg _)).mp hz))

lemma reduce_b {q : ℕ} (hq : 1 ≤ q) (b : ℤ) (n : ℕ) :
    ((n:ℤ) ≡ b [ZMOD (q:ℤ)]) ↔ n % q = (b % q).toNat % q := by
  have hb : (↑(b % q).toNat : ℤ) = b % q :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  change _ ↔ n ≡ (b % q).toNat [MOD q]
  rw [← Int.natCast_modEq_iff,hb]
  simp only [Int.ModEq,Int.emod_emod]

def NatEstimate (both : Bool) (r D K δ ε X : ℝ) : Prop :=
  let L := Real.log X
  ∀ (a T h q : ℕ) (b : ℤ) (f g : ℕ → ℂ),
    1 ≤ a → ((a+T:ℕ):ℝ) ≤ 3*X → X/L^D/2 ≤ T →
    1 ≤ h → (h:ℝ) ≤ L^K → 1 ≤ q → (q:ℝ) ≤ L^K →
    Raw f → Raw g → f 1 = 1 → g 1 = 1 → requireAt both (Large L δ f) (Large L δ g) →
    ‖∑ n ∈ (Ico a (a+T)).filter (fun n : ℕ => (n:ℤ) ≡ b [ZMOD (q:ℤ)]), f n * g (n+h)‖ ≤
      5 * ((T:ℝ)/q*L^(-r+ε))

lemma budget_X {H X L M T D K : ℝ} (hx : 0 ≤ X) (hL : 16 ≤ L) (hM : L ≤ M)
    (hD : 0 < D) (hK : 0 < K) (hH : H ≤ 8*X*L^K)
    (ht : X/L^D/2 ≤ T) : H / M^(D+K+1) ≤ T := by
  have hl : 0 < L := by linarith
  have hm := hl.trans_le hM
  apply le_trans _ ht
  calc
    _ ≤ (8*X*L^K)/M^(D+K+1) := div_le_div_of_nonneg_right hH (by positivity)
    _ ≤ (8*X*L^K)/L^(D+K+1) := div_le_div_of_nonneg_left (by positivity)
      (by positivity) (Real.rpow_le_rpow hl.le hM (by positivity))
    _ = 8 * (X/L^D) / L := by
      rw [Real.rpow_add hl,Real.rpow_add hl,Real.rpow_one]
      field_simp
    _ ≤ _ := by
      rw [div_le_div_iff₀ hl (by norm_num)]
      nlinarith only [mul_le_mul_of_nonneg_right hL (show 0 ≤ X/L^D by positivity)]

theorem nat_estimate {both : Bool} {r D K δ ε : ℝ} (hr : 1/2 ≤ r) (rate : Rate both r)
    (hd : 0 < D) (hk : 0 < K) (hd0 : 0 < δ) (hd1 : δ < 1)
    (he : 0 < ε) (he' : ε < 1/2) : ∀ᶠ X : ℝ in atTop, NatEstimate both r D K δ ε X := by
  let e := min ε δ
  have hee : e ≤ ε := min_le_left _ _
  have hed : e ≤ δ := min_le_right _ _
  obtain ⟨N,hn⟩ := eventually_atTop.mp
    (rate (lt_min he hd0) (hee.trans_lt he') hk (show 0 < D+K+1 by positivity))
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 16,eventually_ge_atTop 1,
    eventually_ge_atTop (N:ℝ)] with X hL hX hN
  unfold NatEstimate
  intro L a T h q b f g ha ht ht' hh hb hq hq' hf hg hf1 hg1 hm
  let H := 4 * ⌈X⌉₊ * h
  have hx := Nat.le_ceil X
  have hcap : 1 ≤ ⌈X⌉₊ := Nat.one_le_cast.mp (hX.trans hx)
  have hlow : 4*⌈X⌉₊ ≤ H := Nat.le_mul_of_pos_right _ hh
  have hxh : X ≤ H := hx.trans (Nat.cast_le.mpr (by omega))
  have hend : a + T + h ≤ H := by
    have hle : a + T ≤ 3*⌈X⌉₊ := by
      exact_mod_cast (ht.trans (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 3)))
    unfold H
    nlinarith only [hle,hh,hcap,Nat.mul_le_mul_left h hcap,Nat.mul_le_mul_left ⌈X⌉₊ hh]
  have hu : (H:ℝ) ≤ 8*X*L^K := by
    have htop : (⌈X⌉₊:ℝ) ≤ 2*X := by linarith only [Nat.ceil_lt_add_one (zero_le_one.trans hX),hX]
    unfold H
    push_cast
    exact mul_le_mul (by linarith only [htop]) hb (by positivity) (by linarith)
  have hl : 1 ≤ L := by dsimp [L];linarith
  have hx0 := zero_lt_one.trans_le hX
  have hlog : L ≤ Real.log H := Real.log_le_log hx0 hxh
  have hpow := Real.rpow_le_rpow (zero_le_one.trans hl) hlog hk.le
  have hdv : h ∣ H := dvd_mul_left h _
  have hmatch := hm.map (fun h => h.matches hl hlog hd1 hed hd0)
    (fun h => h.matches hl hlog hd1 hed hd0)
  have hs := hn H (Nat.cast_le.mp (hN.trans hxh)) a T q (b % q).toNat h ha hend
    (budget_X hx0.le hL hlog hd hk hu ht') hh hdv (hb.trans hpow) hq (hq'.trans hpow)
    _ _ (hf.extend hf1) (hg.extend hg1) hmatch
  simp_rw [reduce_b hq]
  have hw := (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hl) hlog
    (show -r+e ≤ 0 by linarith)).trans
    (Real.rpow_le_rpow_of_exponent_le hl (show -r+e ≤ -r+ε by linarith))
  apply le_trans _ (hs.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hw (by positivity)) (by norm_num)))
  apply le_of_eq
  congr 1
  refine sum_congr rfl fun n hn => ?_
  have hn1 := ha.trans (mem_Ico.mp (mem_filter.mp hn).1).1
  rw [nz_eq hn1,nz_eq (show 0 < n+h by omega)]

end Ogp
end
