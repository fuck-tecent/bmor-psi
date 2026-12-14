import Mathlib
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleRoughBFIReduction
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleRoughBFICompletion
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleRoughBDH

















namespace Conjectures.Goldbach.Maynard11over21.TripleRoughBFIExp

open Finset Complex
open Conjectures.Goldbach.Maynard11over21
open Conjectures.Goldbach.Maynard11over21.TripleRoughBFIReduction
open Conjectures.Goldbach.Maynard11over21.TripleRoughBFICompletion
open scoped BigOperators Classical ComplexConjugate

noncomputable section



def e0_crt (e₁ e₂ : ℕ) : ℕ := Nat.gcd e₁ e₂
def e1p_crt (e₁ e₂ : ℕ) : ℕ := e₁ / Nat.gcd e₁ e₂
def e2p_crt (e₁ e₂ : ℕ) : ℕ := e₂ / Nat.gcd e₁ e₂
def n0_crt (ℓ₁ ℓ₂ : ℕ) : ℕ := Nat.gcd ℓ₁ ℓ₂
def l1p_crt (ℓ₁ ℓ₂ : ℕ) : ℕ := ℓ₁ / Nat.gcd ℓ₁ ℓ₂
def l2p_crt (ℓ₁ ℓ₂ : ℕ) : ℕ := ℓ₂ / Nat.gcd ℓ₁ ℓ₂


def B_crt (r e₁ e₂ : ℕ) : ℕ := r * e0_crt e₁ e₂ * e1p_crt e₁ e₂ * e2p_crt e₁ e₂


def r2_crt (e₁ e₂ ℓ₁ ℓ₂ : ℕ) : ℕ :=
  n0_crt ℓ₁ ℓ₂ * l1p_crt ℓ₁ ℓ₂ * l2p_crt ℓ₁ ℓ₂ * e1p_crt e₁ e₂ * e2p_crt e₁ e₂


def m_crt (a : ℤ) (h₁ h₂ : ℤ) (e₁ e₂ ℓ₁ ℓ₂ : ℕ) : ℤ :=
  a * (h₁ * ((e1p_crt e₁ e₂ * l2p_crt ℓ₁ ℓ₂ : ℕ) : ℤ) -
       h₂ * ((e2p_crt e₁ e₂ * l1p_crt ℓ₁ ℓ₂ : ℕ) : ℤ))



def mu_crt (r e₁ e₂ ℓ₁ ℓ₂ : ℕ) : ℕ :=
  let u₁ : ℕ := ((ℓ₁ : ZMod (r * e₁))⁻¹).val
  let u₂ : ℕ := ((ℓ₂ : ZMod (r * e₂))⁻¹).val
  let re0 : ℕ := r * e0_crt e₁ e₂
  let e1p : ℕ := e1p_crt e₁ e₂
  let e2p : ℕ := e2p_crt e₁ e₂
  let diff_q : ℤ := ((u₂ : ℤ) - (u₁ : ℤ)) / (re0 : ℤ)
  let t_z : ℕ := ((diff_q : ZMod e2p) * (e1p : ZMod e2p)⁻¹).val
  (u₁ + r * e₁ * t_z) % B_crt r e₁ e₂


def f_crt (r e₁ e₂ ℓ₁ ℓ₂ S : ℕ) : ℕ := Nat.gcd (B_crt r e₁ e₂) (r2_crt e₁ e₂ ℓ₁ ℓ₂ * S)
def q1_crt (r e₁ e₂ ℓ₁ ℓ₂ S : ℕ) : ℕ := B_crt r e₁ e₂ / f_crt r e₁ e₂ ℓ₁ ℓ₂ S
def Np_crt (r e₁ e₂ ℓ₁ ℓ₂ S : ℕ) : ℕ := (r2_crt e₁ e₂ ℓ₁ ℓ₂ * S) / f_crt r e₁ e₂ ℓ₁ ℓ₂ S

lemma e0_mul_e1p (e₁ e₂ : ℕ) : e0_crt e₁ e₂ * e1p_crt e₁ e₂ = e₁ :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left e₁ e₂)

lemma e0_mul_e2p (e₁ e₂ : ℕ) : e0_crt e₁ e₂ * e2p_crt e₁ e₂ = e₂ :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_right e₁ e₂)

lemma n0_mul_l1p (ℓ₁ ℓ₂ : ℕ) : n0_crt ℓ₁ ℓ₂ * l1p_crt ℓ₁ ℓ₂ = ℓ₁ :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left ℓ₁ ℓ₂)

lemma n0_mul_l2p (ℓ₁ ℓ₂ : ℕ) : n0_crt ℓ₁ ℓ₂ * l2p_crt ℓ₁ ℓ₂ = ℓ₂ :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_right ℓ₁ ℓ₂)

lemma e0_pos {e₁ e₂ : ℕ} (he₁ : 0 < e₁) : 0 < e0_crt e₁ e₂ :=
  Nat.gcd_pos_of_pos_left e₂ he₁

lemma e1p_pos {e₁ e₂ : ℕ} (he₁ : 0 < e₁) : 0 < e1p_crt e₁ e₂ := by
  have h := e0_mul_e1p e₁ e₂
  by_contra h0; have hz : e1p_crt e₁ e₂ = 0 := Nat.eq_zero_of_not_pos h0
  rw [hz, mul_zero] at h; omega

lemma e2p_pos {e₁ e₂ : ℕ} (he₂ : 0 < e₂) : 0 < e2p_crt e₁ e₂ := by
  have h := e0_mul_e2p e₁ e₂
  by_contra h0; have hz : e2p_crt e₁ e₂ = 0 := Nat.eq_zero_of_not_pos h0
  rw [hz, mul_zero] at h; omega

lemma n0_pos {ℓ₁ ℓ₂ : ℕ} (hℓ₁ : 0 < ℓ₁) : 0 < n0_crt ℓ₁ ℓ₂ :=
  Nat.gcd_pos_of_pos_left ℓ₂ hℓ₁

lemma l1p_pos {ℓ₁ ℓ₂ : ℕ} (hℓ₁ : 0 < ℓ₁) : 0 < l1p_crt ℓ₁ ℓ₂ := by
  have h := n0_mul_l1p ℓ₁ ℓ₂
  by_contra h0; have hz : l1p_crt ℓ₁ ℓ₂ = 0 := Nat.eq_zero_of_not_pos h0
  rw [hz, mul_zero] at h; omega

lemma l2p_pos {ℓ₁ ℓ₂ : ℕ} (hℓ₂ : 0 < ℓ₂) : 0 < l2p_crt ℓ₁ ℓ₂ := by
  have h := n0_mul_l2p ℓ₁ ℓ₂
  by_contra h0; have hz : l2p_crt ℓ₁ ℓ₂ = 0 := Nat.eq_zero_of_not_pos h0
  rw [hz, mul_zero] at h; omega

lemma e1p_coprime_e2p {e₁ e₂ : ℕ} (he₁ : 0 < e₁) :
    (e1p_crt e₁ e₂).Coprime (e2p_crt e₁ e₂) :=
  Nat.coprime_div_gcd_div_gcd (e0_pos he₁)

lemma l1p_coprime_l2p {ℓ₁ ℓ₂ : ℕ} (hℓ₁ : 0 < ℓ₁) :
    (l1p_crt ℓ₁ ℓ₂).Coprime (l2p_crt ℓ₁ ℓ₂) :=
  Nat.coprime_div_gcd_div_gcd (n0_pos hℓ₁)

lemma B_crt_eq_re1_mul_e2p (r e₁ e₂ : ℕ) :
    B_crt r e₁ e₂ = (r * e₁) * e2p_crt e₁ e₂ := by
  unfold B_crt
  have h1 := e0_mul_e1p e₁ e₂
  calc r * e0_crt e₁ e₂ * e1p_crt e₁ e₂ * e2p_crt e₁ e₂
      = r * (e0_crt e₁ e₂ * e1p_crt e₁ e₂) * e2p_crt e₁ e₂ := by ring
    _ = (r * e₁) * e2p_crt e₁ e₂ := by rw [h1]

lemma B_crt_eq_re2_mul_e1p (r e₁ e₂ : ℕ) :
    B_crt r e₁ e₂ = (r * e₂) * e1p_crt e₁ e₂ := by
  unfold B_crt
  have h2 := e0_mul_e2p e₁ e₂
  calc r * e0_crt e₁ e₂ * e1p_crt e₁ e₂ * e2p_crt e₁ e₂
      = r * (e0_crt e₁ e₂ * e2p_crt e₁ e₂) * e1p_crt e₁ e₂ := by ring
    _ = (r * e₂) * e1p_crt e₁ e₂ := by rw [h2]

lemma B_crt_pos {r e₁ e₂ : ℕ} (hr : 0 < r) (he₁ : 0 < e₁) (he₂ : 0 < e₂) :
    0 < B_crt r e₁ e₂ := by
  rw [B_crt_eq_re1_mul_e2p]
  exact Nat.mul_pos (Nat.mul_pos hr he₁) (e2p_pos he₂)

lemma r2_crt_eq_l1_mul (e₁ e₂ ℓ₁ ℓ₂ : ℕ) :
    r2_crt e₁ e₂ ℓ₁ ℓ₂ = ℓ₁ * l2p_crt ℓ₁ ℓ₂ * e1p_crt e₁ e₂ * e2p_crt e₁ e₂ := by
  unfold r2_crt; rw [n0_mul_l1p]

lemma r2_crt_eq_l2_mul (e₁ e₂ ℓ₁ ℓ₂ : ℕ) :
    r2_crt e₁ e₂ ℓ₁ ℓ₂ = ℓ₂ * l1p_crt ℓ₁ ℓ₂ * e1p_crt e₁ e₂ * e2p_crt e₁ e₂ := by
  unfold r2_crt
  have h2 := n0_mul_l2p ℓ₁ ℓ₂
  calc n0_crt ℓ₁ ℓ₂ * l1p_crt ℓ₁ ℓ₂ * l2p_crt ℓ₁ ℓ₂ * e1p_crt e₁ e₂ * e2p_crt e₁ e₂
      = (n0_crt ℓ₁ ℓ₂ * l2p_crt ℓ₁ ℓ₂) * l1p_crt ℓ₁ ℓ₂ * e1p_crt e₁ e₂ * e2p_crt e₁ e₂ := by ring
    _ = ℓ₂ * l1p_crt ℓ₁ ℓ₂ * e1p_crt e₁ e₂ * e2p_crt e₁ e₂ := by rw [h2]

lemma r2_crt_pos {e₁ e₂ ℓ₁ ℓ₂ : ℕ} (he₁ : 0 < e₁) (he₂ : 0 < e₂) (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂) :
    0 < r2_crt e₁ e₂ ℓ₁ ℓ₂ := by
  rw [r2_crt_eq_l1_mul]
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hℓ₁ (l2p_pos hℓ₂)) (e1p_pos he₁)) (e2p_pos he₂)

lemma one_lt_r2_crt {e₁ e₂ ℓ₁ ℓ₂ : ℕ} (he₁ : 0 < e₁) (he₂ : 0 < e₂) (hℓ₁ : 2 ≤ ℓ₁) (hℓ₂ : 0 < ℓ₂) :
    1 < r2_crt e₁ e₂ ℓ₁ ℓ₂ := by
  rw [r2_crt_eq_l1_mul]
  have hp : 1 ≤ l2p_crt ℓ₁ ℓ₂ * e1p_crt e₁ e₂ * e2p_crt e₁ e₂ :=
    Nat.mul_pos (Nat.mul_pos (l2p_pos hℓ₂) (e1p_pos he₁)) (e2p_pos he₂)
  calc 1 < ℓ₁ := hℓ₁
    _ = ℓ₁ * 1 := (mul_one ℓ₁).symm
    _ ≤ ℓ₁ * (l2p_crt ℓ₁ ℓ₂ * e1p_crt e₁ e₂ * e2p_crt e₁ e₂) := Nat.mul_le_mul_left ℓ₁ hp
    _ = ℓ₁ * l2p_crt ℓ₁ ℓ₂ * e1p_crt e₁ e₂ * e2p_crt e₁ e₂ := by ring



lemma crt_div_ell_sub {r e₁ e₂ c d ℓ₁ ℓ₂ : ℕ}
    (hcop_d : d.Coprime (r * e₁))
    (hd1 : ((r * e₁ : ℕ) : ℤ) ∣ (c : ℤ) - ((d * ℓ₁ : ℕ) : ℤ))
    (hd2 : ((r * e₂ : ℕ) : ℤ) ∣ (c : ℤ) - ((d * ℓ₂ : ℕ) : ℤ)) :
    ((r * e0_crt e₁ e₂ : ℕ) : ℤ) ∣ (ℓ₁ : ℤ) - (ℓ₂ : ℤ) := by
  have hdvd1 : r * e0_crt e₁ e₂ ∣ r * e₁ := Nat.mul_dvd_mul_left r (Nat.gcd_dvd_left e₁ e₂)
  have hdvd2 : r * e0_crt e₁ e₂ ∣ r * e₂ := Nat.mul_dvd_mul_left r (Nat.gcd_dvd_right e₁ e₂)
  have h1 : ((r * e0_crt e₁ e₂ : ℕ) : ℤ) ∣ (c : ℤ) - ((d * ℓ₁ : ℕ) : ℤ) :=
    (Int.natCast_dvd_natCast.mpr hdvd1).trans hd1
  have h2 : ((r * e0_crt e₁ e₂ : ℕ) : ℤ) ∣ (c : ℤ) - ((d * ℓ₂ : ℕ) : ℤ) :=
    (Int.natCast_dvd_natCast.mpr hdvd2).trans hd2
  have hsub : ((r * e0_crt e₁ e₂ : ℕ) : ℤ) ∣ (d : ℤ) * ((ℓ₁ : ℤ) - (ℓ₂ : ℤ)) := by
    have heq : (d : ℤ) * ((ℓ₁ : ℤ) - (ℓ₂ : ℤ)) =
        ((c : ℤ) - ((d * ℓ₂ : ℕ) : ℤ)) - ((c : ℤ) - ((d * ℓ₁ : ℕ) : ℤ)) := by push_cast; ring
    rw [heq]; exact dvd_sub h2 h1
  have hcop_re0 : (r * e0_crt e₁ e₂).Coprime d := (hcop_d.coprime_dvd_right hdvd1).symm
  exact (Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_natCast_natCast]; exact hcop_re0)).dvd_of_dvd_mul_left hsub



lemma crt_div_lp_sub {r e₁ e₂ ℓ₁ ℓ₂ : ℕ}
    (hcop_l1 : ℓ₁.Coprime (r * e₁))
    (hdvd : ((r * e0_crt e₁ e₂ : ℕ) : ℤ) ∣ (ℓ₁ : ℤ) - (ℓ₂ : ℤ)) :
    ((r * e0_crt e₁ e₂ : ℕ) : ℤ) ∣ (l1p_crt ℓ₁ ℓ₂ : ℤ) - (l2p_crt ℓ₁ ℓ₂ : ℤ) := by
  have hdvd_re0 : r * e0_crt e₁ e₂ ∣ r * e₁ := Nat.mul_dvd_mul_left r (Nat.gcd_dvd_left e₁ e₂)
  have hcop_n0 : (r * e0_crt e₁ e₂).Coprime (n0_crt ℓ₁ ℓ₂) :=
    ((hcop_l1.coprime_dvd_left (Nat.gcd_dvd_left ℓ₁ ℓ₂)).coprime_dvd_right hdvd_re0).symm
  have hmul : ((r * e0_crt e₁ e₂ : ℕ) : ℤ) ∣ (n0_crt ℓ₁ ℓ₂ : ℤ) * ((l1p_crt ℓ₁ ℓ₂ : ℤ) - (l2p_crt ℓ₁ ℓ₂ : ℤ)) := by
    have heq : (n0_crt ℓ₁ ℓ₂ : ℤ) * ((l1p_crt ℓ₁ ℓ₂ : ℤ) - (l2p_crt ℓ₁ ℓ₂ : ℤ)) = (ℓ₁ : ℤ) - (ℓ₂ : ℤ) := by
      have h1 := congrArg (fun n : ℕ => (n : ℤ)) (n0_mul_l1p ℓ₁ ℓ₂)
      have h2 := congrArg (fun n : ℕ => (n : ℤ)) (n0_mul_l2p ℓ₁ ℓ₂)
      push_cast at h1 h2; linarith
    rwa [heq]
  exact (Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_natCast_natCast]; exact hcop_n0)).dvd_of_dvd_mul_left hmul


lemma crt_re0_le_lp_max {r e₁ e₂ ℓ₁ ℓ₂ : ℕ}
    (hne : ℓ₁ ≠ ℓ₂)
    (hdvd : ((r * e0_crt e₁ e₂ : ℕ) : ℤ) ∣ (l1p_crt ℓ₁ ℓ₂ : ℤ) - (l2p_crt ℓ₁ ℓ₂ : ℤ)) :
    r * e0_crt e₁ e₂ ≤ max (l1p_crt ℓ₁ ℓ₂) (l2p_crt ℓ₁ ℓ₂) := by
  have hlp_ne : (l1p_crt ℓ₁ ℓ₂ : ℤ) - (l2p_crt ℓ₁ ℓ₂ : ℤ) ≠ 0 := by
    intro h0
    have heq : l1p_crt ℓ₁ ℓ₂ = l2p_crt ℓ₁ ℓ₂ := by omega
    have h1 := n0_mul_l1p ℓ₁ ℓ₂
    have h2 := n0_mul_l2p ℓ₁ ℓ₂
    rw [heq] at h1
    exact hne (h1.symm.trans h2)
  have hdvd_nat : r * e0_crt e₁ e₂ ∣ ((l1p_crt ℓ₁ ℓ₂ : ℤ) - (l2p_crt ℓ₁ ℓ₂ : ℤ)).natAbs := by
    have h1 := Int.natAbs_dvd_natAbs.mpr hdvd
    rwa [Int.natAbs_natCast] at h1
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hlp_ne) hdvd_nat
  have habs : ((l1p_crt ℓ₁ ℓ₂ : ℤ) - (l2p_crt ℓ₁ ℓ₂ : ℤ)).natAbs ≤ max (l1p_crt ℓ₁ ℓ₂) (l2p_crt ℓ₁ ℓ₂) := by
    omega
  exact hle.trans habs



theorem mu_crt_spec {r e₁ e₂ ℓ₁ ℓ₂ : ℕ}
    (hr : 0 < r) (he₁ : 0 < e₁) (he₂ : 0 < e₂)
    (hcop1 : ℓ₁.Coprime (r * e₁)) (hcop2 : ℓ₂.Coprime (r * e₂))
    (hdvd_ell : ((r * e0_crt e₁ e₂ : ℕ) : ℤ) ∣ (ℓ₁ : ℤ) - (ℓ₂ : ℤ)) :
    mu_crt r e₁ e₂ ℓ₁ ℓ₂ < B_crt r e₁ e₂ ∧
    ((r * e₁ : ℕ) : ℤ) ∣ (mu_crt r e₁ e₂ ℓ₁ ℓ₂ : ℤ) * (ℓ₁ : ℤ) - 1 ∧
    ((r * e₂ : ℕ) : ℤ) ∣ (mu_crt r e₁ e₂ ℓ₁ ℓ₂ : ℤ) * (ℓ₂ : ℤ) - 1 ∧
    (mu_crt r e₁ e₂ ℓ₁ ℓ₂).Coprime (B_crt r e₁ e₂) := by
  have hre1_pos : 0 < r * e₁ := Nat.mul_pos hr he₁
  have hre2_pos : 0 < r * e₂ := Nat.mul_pos hr he₂
  have hre0_pos : 0 < r * e0_crt e₁ e₂ := Nat.mul_pos hr (e0_pos he₁)
  have he1p_pos : 0 < e1p_crt e₁ e₂ := e1p_pos he₁
  have he2p_pos : 0 < e2p_crt e₁ e₂ := e2p_pos he₂
  have hB_pos : 0 < B_crt r e₁ e₂ := B_crt_pos hr he₁ he₂
  have : NeZero (r * e₁) := ⟨hre1_pos.ne'⟩
  have : NeZero (r * e₂) := ⟨hre2_pos.ne'⟩
  have : NeZero (e2p_crt e₁ e₂) := ⟨he2p_pos.ne'⟩
  set u₁ : ℕ := ((ℓ₁ : ZMod (r * e₁))⁻¹).val
  set u₂ : ℕ := ((ℓ₂ : ZMod (r * e₂))⁻¹).val
  set re0 : ℕ := r * e0_crt e₁ e₂
  set e1p : ℕ := e1p_crt e₁ e₂
  set e2p : ℕ := e2p_crt e₁ e₂
  set diff_q : ℤ := ((u₂ : ℤ) - (u₁ : ℤ)) / (re0 : ℤ)
  set t_z : ℕ := ((diff_q : ZMod e2p) * (e1p : ZMod e2p)⁻¹).val
  set μ0 : ℕ := u₁ + r * e₁ * t_z
  have hmu_eq : mu_crt r e₁ e₂ ℓ₁ ℓ₂ = μ0 % B_crt r e₁ e₂ := rfl
  have hlt : mu_crt r e₁ e₂ ℓ₁ ℓ₂ < B_crt r e₁ e₂ := by
    rw [hmu_eq]; exact Nat.mod_lt _ hB_pos

  have hu1_dvd : ((r * e₁ : ℕ) : ℤ) ∣ (u₁ : ℤ) * (ℓ₁ : ℤ) - 1 := by
    have hunit : IsUnit (ℓ₁ : ZMod (r * e₁)) := (ZMod.isUnit_iff_coprime ℓ₁ (r * e₁)).mpr hcop1
    have hz : ((u₁ : ℤ) * (ℓ₁ : ℤ) - 1 : ZMod (r * e₁)) = 0 := by
      simp only [Int.cast_natCast, u₁, ZMod.natCast_zmod_val]
      rw [ZMod.inv_mul_of_unit _ hunit, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa using hz)
  have hu2_dvd : ((r * e₂ : ℕ) : ℤ) ∣ (u₂ : ℤ) * (ℓ₂ : ℤ) - 1 := by
    have hunit : IsUnit (ℓ₂ : ZMod (r * e₂)) := (ZMod.isUnit_iff_coprime ℓ₂ (r * e₂)).mpr hcop2
    have hz : ((u₂ : ℤ) * (ℓ₂ : ℤ) - 1 : ZMod (r * e₂)) = 0 := by
      simp only [Int.cast_natCast, u₂, ZMod.natCast_zmod_val]
      rw [ZMod.inv_mul_of_unit _ hunit, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa using hz)

  have hdvd_u21 : (re0 : ℤ) ∣ (u₂ : ℤ) - (u₁ : ℤ) := by
    have hre0_1 : re0 ∣ r * e₁ := Nat.mul_dvd_mul_left r (Nat.gcd_dvd_left e₁ e₂)
    have hre0_2 : re0 ∣ r * e₂ := Nat.mul_dvd_mul_left r (Nat.gcd_dvd_right e₁ e₂)
    have h1 : (re0 : ℤ) ∣ (u₁ : ℤ) * (ℓ₁ : ℤ) - 1 := (Int.natCast_dvd_natCast.mpr hre0_1).trans hu1_dvd
    have h2 : (re0 : ℤ) ∣ (u₂ : ℤ) * (ℓ₂ : ℤ) - 1 := (Int.natCast_dvd_natCast.mpr hre0_2).trans hu2_dvd
    have hmul : (re0 : ℤ) ∣ (ℓ₁ : ℤ) * ((u₂ : ℤ) - (u₁ : ℤ)) := by
      have heq : (ℓ₁ : ℤ) * ((u₂ : ℤ) - (u₁ : ℤ)) =
          ((u₂ : ℤ) * (ℓ₂ : ℤ) - 1) - ((u₁ : ℤ) * (ℓ₁ : ℤ) - 1) + (u₂ : ℤ) * ((ℓ₁ : ℤ) - (ℓ₂ : ℤ)) := by ring
      rw [heq]; exact dvd_add (dvd_sub h2 h1) (dvd_mul_of_dvd_right hdvd_ell _)
    have hcop_re0 : re0.Coprime ℓ₁ := (hcop1.coprime_dvd_right hre0_1).symm
    exact (Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_natCast_natCast]; exact hcop_re0)).dvd_of_dvd_mul_left hmul
  have hdiff_mul : (re0 : ℤ) * diff_q = (u₂ : ℤ) - (u₁ : ℤ) := Int.mul_ediv_cancel' hdvd_u21

  have htz_dvd : (e2p : ℤ) ∣ (e1p : ℤ) * (t_z : ℤ) - diff_q := by
    have hunit : IsUnit (e1p : ZMod e2p) :=
      (ZMod.isUnit_iff_coprime e1p e2p).mpr (e1p_coprime_e2p he₁)
    have hz : (((e1p : ℤ) * (t_z : ℤ) - diff_q : ℤ) : ZMod e2p) = 0 := by
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, t_z, ZMod.natCast_zmod_val]
      rw [mul_left_comm, ZMod.mul_inv_of_unit _ hunit, mul_one, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  have hmu0_1 : ((r * e₁ : ℕ) : ℤ) ∣ (μ0 : ℤ) * (ℓ₁ : ℤ) - 1 := by
    have heq : (μ0 : ℤ) * (ℓ₁ : ℤ) - 1 = ((u₁ : ℤ) * (ℓ₁ : ℤ) - 1) + ((r * e₁ : ℕ) : ℤ) * ((t_z : ℤ) * (ℓ₁ : ℤ)) := by
      dsimp only [μ0]; push_cast; ring
    rw [heq]; exact dvd_add hu1_dvd (dvd_mul_right _ _)
  have hmu0_u2 : ((r * e₂ : ℕ) : ℤ) ∣ (μ0 : ℤ) - (u₂ : ℤ) := by
    have hre2_eq : ((r * e₂ : ℕ) : ℤ) = (re0 : ℤ) * (e2p : ℤ) := by
      have h1 : r * e₂ = re0 * e2p := by dsimp only [re0, e2p]; rw [mul_assoc, e0_mul_e2p]
      exact_mod_cast h1
    have hre1_eq : ((r * e₁ : ℕ) : ℤ) = (re0 : ℤ) * (e1p : ℤ) := by
      have h1 : r * e₁ = re0 * e1p := by dsimp only [re0, e1p]; rw [mul_assoc, e0_mul_e1p]
      exact_mod_cast h1
    have heq : (μ0 : ℤ) - (u₂ : ℤ) = (re0 : ℤ) * ((e1p : ℤ) * (t_z : ℤ) - diff_q) := by
      dsimp only [μ0]; push_cast
      have h1 : (r : ℤ) * (e₁ : ℤ) = (re0 : ℤ) * (e1p : ℤ) := by simpa using hre1_eq
      rw [h1]; linear_combination hdiff_mul
    rw [hre2_eq, heq]; exact mul_dvd_mul_left (re0 : ℤ) htz_dvd
  have hmu0_2 : ((r * e₂ : ℕ) : ℤ) ∣ (μ0 : ℤ) * (ℓ₂ : ℤ) - 1 := by
    have heq : (μ0 : ℤ) * (ℓ₂ : ℤ) - 1 = ((u₂ : ℤ) * (ℓ₂ : ℤ) - 1) + ((μ0 : ℤ) - (u₂ : ℤ)) * (ℓ₂ : ℤ) := by ring
    rw [heq]; exact dvd_add hu2_dvd (dvd_mul_of_dvd_left hmu0_u2 _)

  have hmod_dvd : ((B_crt r e₁ e₂ : ℕ) : ℤ) ∣ (μ0 : ℤ) - (mu_crt r e₁ e₂ ℓ₁ ℓ₂ : ℤ) := by
    rw [hmu_eq]
    have h1 := Nat.div_add_mod μ0 (B_crt r e₁ e₂)
    refine ⟨(μ0 / B_crt r e₁ e₂ : ℕ), ?_⟩
    have h2 := congrArg (fun n : ℕ => (n : ℤ)) h1
    push_cast at h2 ⊢; linarith
  have hre1_dvd_B : r * e₁ ∣ B_crt r e₁ e₂ := ⟨e2p_crt e₁ e₂, B_crt_eq_re1_mul_e2p r e₁ e₂⟩
  have hre2_dvd_B : r * e₂ ∣ B_crt r e₁ e₂ := ⟨e1p_crt e₁ e₂, B_crt_eq_re2_mul_e1p r e₁ e₂⟩
  have h1 : ((r * e₁ : ℕ) : ℤ) ∣ (mu_crt r e₁ e₂ ℓ₁ ℓ₂ : ℤ) * (ℓ₁ : ℤ) - 1 := by
    have heq : (mu_crt r e₁ e₂ ℓ₁ ℓ₂ : ℤ) * (ℓ₁ : ℤ) - 1 =
        ((μ0 : ℤ) * (ℓ₁ : ℤ) - 1) - ((μ0 : ℤ) - (mu_crt r e₁ e₂ ℓ₁ ℓ₂ : ℤ)) * (ℓ₁ : ℤ) := by ring
    rw [heq]
    exact dvd_sub hmu0_1 (dvd_mul_of_dvd_left ((Int.natCast_dvd_natCast.mpr hre1_dvd_B).trans hmod_dvd) _)
  have h2 : ((r * e₂ : ℕ) : ℤ) ∣ (mu_crt r e₁ e₂ ℓ₁ ℓ₂ : ℤ) * (ℓ₂ : ℤ) - 1 := by
    have heq : (mu_crt r e₁ e₂ ℓ₁ ℓ₂ : ℤ) * (ℓ₂ : ℤ) - 1 =
        ((μ0 : ℤ) * (ℓ₂ : ℤ) - 1) - ((μ0 : ℤ) - (mu_crt r e₁ e₂ ℓ₁ ℓ₂ : ℤ)) * (ℓ₂ : ℤ) := by ring
    rw [heq]
    exact dvd_sub hmu0_2 (dvd_mul_of_dvd_left ((Int.natCast_dvd_natCast.mpr hre2_dvd_B).trans hmod_dvd) _)

  have hcop_B : (mu_crt r e₁ e₂ ℓ₁ ℓ₂).Coprime (B_crt r e₁ e₂) := by
    rw [B_crt_eq_re1_mul_e2p]
    refine Nat.Coprime.mul_right ?_ ?_
    · refine Nat.coprime_of_dvd fun p hp hpm hpre => ?_
      have hpz : (p : ℤ) ∣ (mu_crt r e₁ e₂ ℓ₁ ℓ₂ : ℤ) * (ℓ₁ : ℤ) - 1 :=
        (Int.natCast_dvd_natCast.mpr hpre).trans h1
      have hp1 : (p : ℤ) ∣ 1 := by
        have h := dvd_sub (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpm) (ℓ₁ : ℤ)) hpz
        simpa using h
      exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hp1)
    · refine Nat.coprime_of_dvd fun p hp hpm hpe2p => ?_
      have hpre2 : p ∣ r * e₂ := hpe2p.trans ((Nat.div_dvd_of_dvd (Nat.gcd_dvd_right e₁ e₂)).trans (dvd_mul_left e₂ r))
      have hpz : (p : ℤ) ∣ (mu_crt r e₁ e₂ ℓ₁ ℓ₂ : ℤ) * (ℓ₂ : ℤ) - 1 :=
        (Int.natCast_dvd_natCast.mpr hpre2).trans h2
      have hp1 : (p : ℤ) ∣ 1 := by
        have h := dvd_sub (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpm) (ℓ₂ : ℤ)) hpz
        simpa using h
      exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hp1)
  exact ⟨hlt, h1, h2, hcop_B⟩



theorem crt_d_filter_iff {r e₁ e₂ c d ℓ₁ ℓ₂ : ℕ}
    (hr : 0 < r) (he₁ : 0 < e₁) (he₂ : 0 < e₂)
    (hcop1 : ℓ₁.Coprime (r * e₁)) (hcop2 : ℓ₂.Coprime (r * e₂))
    (hdvd_ell : ((r * e0_crt e₁ e₂ : ℕ) : ℤ) ∣ (ℓ₁ : ℤ) - (ℓ₂ : ℤ))
    (hcop_cB : c.Coprime (B_crt r e₁ e₂)) :
    (d.Coprime (r * e₁) ∧ d.Coprime (r * e₂) ∧
      ((r * e₁ : ℕ) : ℤ) ∣ (c : ℤ) - ((d * ℓ₁ : ℕ) : ℤ) ∧
      ((r * e₂ : ℕ) : ℤ) ∣ (c : ℤ) - ((d * ℓ₂ : ℕ) : ℤ)) ↔
    ((B_crt r e₁ e₂ : ℕ) : ℤ) ∣ (d : ℤ) - (c : ℤ) * (mu_crt r e₁ e₂ ℓ₁ ℓ₂ : ℤ) := by
  obtain ⟨_, hμ1, hμ2, hcop_μB⟩ := mu_crt_spec hr he₁ he₂ hcop1 hcop2 hdvd_ell
  set μ := mu_crt r e₁ e₂ ℓ₁ ℓ₂
  have hre1_dvd_B : r * e₁ ∣ B_crt r e₁ e₂ := ⟨e2p_crt e₁ e₂, B_crt_eq_re1_mul_e2p r e₁ e₂⟩
  have hre2_dvd_B : r * e₂ ∣ B_crt r e₁ e₂ := ⟨e1p_crt e₁ e₂, B_crt_eq_re2_mul_e1p r e₁ e₂⟩
  constructor
  · rintro ⟨_, _, hd1, hd2⟩
    have h1 : ((r * e₁ : ℕ) : ℤ) ∣ (d : ℤ) - (c : ℤ) * (μ : ℤ) := by
      have hmul : ((r * e₁ : ℕ) : ℤ) ∣ (ℓ₁ : ℤ) * ((d : ℤ) - (c : ℤ) * (μ : ℤ)) := by
        have heq : (ℓ₁ : ℤ) * ((d : ℤ) - (c : ℤ) * (μ : ℤ)) =
            -((c : ℤ) - ((d * ℓ₁ : ℕ) : ℤ)) - (c : ℤ) * ((μ : ℤ) * (ℓ₁ : ℤ) - 1) := by push_cast; ring
        rw [heq]; exact dvd_sub (dvd_neg.mpr hd1) (dvd_mul_of_dvd_right hμ1 _)
      have hc1 : (r * e₁).Coprime ℓ₁ := hcop1.symm
      exact (Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_natCast_natCast]; exact hc1)).dvd_of_dvd_mul_left hmul
    have h2 : ((r * e₂ : ℕ) : ℤ) ∣ (d : ℤ) - (c : ℤ) * (μ : ℤ) := by
      have hmul : ((r * e₂ : ℕ) : ℤ) ∣ (ℓ₂ : ℤ) * ((d : ℤ) - (c : ℤ) * (μ : ℤ)) := by
        have heq : (ℓ₂ : ℤ) * ((d : ℤ) - (c : ℤ) * (μ : ℤ)) =
            -((c : ℤ) - ((d * ℓ₂ : ℕ) : ℤ)) - (c : ℤ) * ((μ : ℤ) * (ℓ₂ : ℤ) - 1) := by push_cast; ring
        rw [heq]; exact dvd_sub (dvd_neg.mpr hd2) (dvd_mul_of_dvd_right hμ2 _)
      have hc2 : (r * e₂).Coprime ℓ₂ := hcop2.symm
      exact (Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_natCast_natCast]; exact hc2)).dvd_of_dvd_mul_left hmul

    have hlcm : Nat.lcm (r * e₁) (r * e₂) = B_crt r e₁ e₂ := by
      have hgcd : Nat.gcd (r * e₁) (r * e₂) = r * e0_crt e₁ e₂ := Nat.gcd_mul_left r e₁ e₂
      have hmul_lcm := Nat.gcd_mul_lcm (r * e₁) (r * e₂)
      rw [hgcd] at hmul_lcm
      have hpos : 0 < r * e0_crt e₁ e₂ := Nat.mul_pos hr (e0_pos he₁)
      apply Nat.eq_of_mul_eq_mul_left hpos
      rw [hmul_lcm]
      unfold B_crt
      have h1' := e0_mul_e1p e₁ e₂
      have h2' := e0_mul_e2p e₁ e₂
      calc r * e₁ * (r * e₂)
          = r * (e0_crt e₁ e₂ * e1p_crt e₁ e₂) * (r * (e0_crt e₁ e₂ * e2p_crt e₁ e₂)) := by rw [h1', h2']
        _ = (r * e0_crt e₁ e₂) * (r * e0_crt e₁ e₂ * e1p_crt e₁ e₂ * e2p_crt e₁ e₂) := by ring
    have hdvd_lcm : ((Nat.lcm (r * e₁) (r * e₂) : ℕ) : ℤ) ∣ (d : ℤ) - (c : ℤ) * (μ : ℤ) := by
      have h1' : r * e₁ ∣ ((d : ℤ) - (c : ℤ) * (μ : ℤ)).natAbs := by
        have ht := Int.natAbs_dvd_natAbs.mpr h1; rwa [Int.natAbs_natCast] at ht
      have h2' : r * e₂ ∣ ((d : ℤ) - (c : ℤ) * (μ : ℤ)).natAbs := by
        have ht := Int.natAbs_dvd_natAbs.mpr h2; rwa [Int.natAbs_natCast] at ht
      have hnat : Nat.lcm (r * e₁) (r * e₂) ∣ ((d : ℤ) - (c : ℤ) * (μ : ℤ)).natAbs :=
        Nat.lcm_dvd h1' h2'
      exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hnat)
    rwa [hlcm] at hdvd_lcm
  · intro hB
    have hcop_dB : d.Coprime (B_crt r e₁ e₂) := by
      refine Nat.coprime_of_dvd fun p hp hpd hpB => ?_
      have hp_cμ : (p : ℤ) ∣ (c : ℤ) * (μ : ℤ) := by
        have h := dvd_sub (Int.natCast_dvd_natCast.mpr hpd) ((Int.natCast_dvd_natCast.mpr hpB).trans hB)
        simpa using h
      have hp_nat : p ∣ c * μ := Int.natCast_dvd_natCast.mp (by simpa using hp_cμ)
      rcases hp.dvd_mul.mp hp_nat with hpc | hpμ
      · exact hp.not_dvd_one (hcop_cB.gcd_eq_one ▸ Nat.dvd_gcd hpc hpB)
      · exact hp.not_dvd_one (hcop_μB.gcd_eq_one ▸ Nat.dvd_gcd hpμ hpB)
    refine ⟨hcop_dB.coprime_dvd_right hre1_dvd_B, hcop_dB.coprime_dvd_right hre2_dvd_B, ?_, ?_⟩
    · have h1 := (Int.natCast_dvd_natCast.mpr hre1_dvd_B).trans hB
      have heq : (c : ℤ) - ((d * ℓ₁ : ℕ) : ℤ) =
          -(ℓ₁ : ℤ) * ((d : ℤ) - (c : ℤ) * (μ : ℤ)) - (c : ℤ) * ((μ : ℤ) * (ℓ₁ : ℤ) - 1) := by push_cast; ring
      rw [heq]; exact dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right hμ1 _)
    · have h2 := (Int.natCast_dvd_natCast.mpr hre2_dvd_B).trans hB
      have heq : (c : ℤ) - ((d * ℓ₂ : ℕ) : ℤ) =
          -(ℓ₂ : ℤ) * ((d : ℤ) - (c : ℤ) * (μ : ℤ)) - (c : ℤ) * ((μ : ℤ) * (ℓ₂ : ℤ) - 1) := by push_cast; ring
      rw [heq]; exact dvd_sub (dvd_mul_of_dvd_right h2 _) (dvd_mul_of_dvd_right hμ2 _)




theorem crt_c_coprime_iff {r e₁ e₂ ℓ₁ ℓ₂ c : ℕ} :
    (c.Coprime (r * e₁) ∧ c.Coprime (r * e₂) ∧ c.Coprime ℓ₁ ∧ c.Coprime ℓ₂) ↔
    (c.Coprime (r * e0_crt e₁ e₂) ∧ c.Coprime (r2_crt e₁ e₂ ℓ₁ ℓ₂)) := by
  have he1 : e₁ = e0_crt e₁ e₂ * e1p_crt e₁ e₂ := (e0_mul_e1p e₁ e₂).symm
  have he2 : e₂ = e0_crt e₁ e₂ * e2p_crt e₁ e₂ := (e0_mul_e2p e₁ e₂).symm
  have hl1 : ℓ₁ = n0_crt ℓ₁ ℓ₂ * l1p_crt ℓ₁ ℓ₂ := (n0_mul_l1p ℓ₁ ℓ₂).symm
  have hl2 : ℓ₂ = n0_crt ℓ₁ ℓ₂ * l2p_crt ℓ₁ ℓ₂ := (n0_mul_l2p ℓ₁ ℓ₂).symm
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    rw [he1, ← mul_assoc, Nat.coprime_mul_iff_right] at h1
    rw [he2, ← mul_assoc, Nat.coprime_mul_iff_right] at h2
    rw [hl1, Nat.coprime_mul_iff_right] at h3
    rw [hl2, Nat.coprime_mul_iff_right] at h4
    refine ⟨h1.1, ?_⟩
    unfold r2_crt
    exact (((h3.1.mul_right h3.2).mul_right h4.2).mul_right h1.2).mul_right h2.2
  · rintro ⟨hre0, hr2⟩
    unfold r2_crt at hr2
    simp only [Nat.coprime_mul_iff_right] at hr2
    obtain ⟨⟨⟨⟨hn0, hl1p⟩, hl2p⟩, he1p⟩, he2p⟩ := hr2
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [he1, ← mul_assoc]; exact hre0.mul_right he1p
    · rw [he2, ← mul_assoc]; exact hre0.mul_right he2p
    · rw [hl1]; exact hn0.mul_right hl1p
    · rw [hl2]; exact hn0.mul_right hl2p

lemma crt_coprime_B_of_re0_r2 {r e₁ e₂ ℓ₁ ℓ₂ c : ℕ}
    (hre0 : c.Coprime (r * e0_crt e₁ e₂)) (hr2 : c.Coprime (r2_crt e₁ e₂ ℓ₁ ℓ₂)) :
    c.Coprime (B_crt r e₁ e₂) := by
  unfold r2_crt at hr2; simp only [Nat.coprime_mul_iff_right] at hr2
  unfold B_crt
  exact (hre0.mul_right hr2.1.2).mul_right hr2.2


theorem crt_f_q1_Np_spec {r e₁ e₂ ℓ₁ ℓ₂ S : ℕ}
    (hr : 0 < r) (he₁ : 0 < e₁) (he₂ : 0 < e₂) (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂) (hS : 0 < S)
    (hcop1 : ℓ₁.Coprime (r * e₁)) (hcop2 : ℓ₂.Coprime (r * e₂))
    (hdvd_ell : ((r * e0_crt e₁ e₂ : ℕ) : ℤ) ∣ (ℓ₁ : ℤ) - (ℓ₂ : ℤ)) :
    0 < f_crt r e₁ e₂ ℓ₁ ℓ₂ S ∧
    0 < q1_crt r e₁ e₂ ℓ₁ ℓ₂ S ∧
    0 < Np_crt r e₁ e₂ ℓ₁ ℓ₂ S ∧
    f_crt r e₁ e₂ ℓ₁ ℓ₂ S * q1_crt r e₁ e₂ ℓ₁ ℓ₂ S = B_crt r e₁ e₂ ∧
    f_crt r e₁ e₂ ℓ₁ ℓ₂ S * Np_crt r e₁ e₂ ℓ₁ ℓ₂ S = r2_crt e₁ e₂ ℓ₁ ℓ₂ * S ∧
    (Np_crt r e₁ e₂ ℓ₁ ℓ₂ S).Coprime (q1_crt r e₁ e₂ ℓ₁ ℓ₂ S) ∧
    (mu_crt r e₁ e₂ ℓ₁ ℓ₂).Coprime (q1_crt r e₁ e₂ ℓ₁ ℓ₂ S) := by
  have hB := B_crt_pos hr he₁ he₂
  have hr2S := Nat.mul_pos (r2_crt_pos he₁ he₂ hℓ₁ hℓ₂) hS
  have hf : 0 < f_crt r e₁ e₂ ℓ₁ ℓ₂ S := Nat.gcd_pos_of_pos_left _ hB
  have hfq : f_crt r e₁ e₂ ℓ₁ ℓ₂ S * q1_crt r e₁ e₂ ℓ₁ ℓ₂ S = B_crt r e₁ e₂ :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hfN : f_crt r e₁ e₂ ℓ₁ ℓ₂ S * Np_crt r e₁ e₂ ℓ₁ ℓ₂ S = r2_crt e₁ e₂ ℓ₁ ℓ₂ * S :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hq1 : 0 < q1_crt r e₁ e₂ ℓ₁ ℓ₂ S := by
    by_contra h0; have hz := Nat.eq_zero_of_not_pos h0; rw [hz, mul_zero] at hfq; omega
  have hNp : 0 < Np_crt r e₁ e₂ ℓ₁ ℓ₂ S := by
    by_contra h0; have hz := Nat.eq_zero_of_not_pos h0; rw [hz, mul_zero] at hfN; omega
  have hcop_Nq : (Np_crt r e₁ e₂ ℓ₁ ℓ₂ S).Coprime (q1_crt r e₁ e₂ ℓ₁ ℓ₂ S) :=
    (Nat.coprime_div_gcd_div_gcd hf).symm
  have hcop_μB := (mu_crt_spec hr he₁ he₂ hcop1 hcop2 hdvd_ell).2.2.2
  have hq1_dvd_B : q1_crt r e₁ e₂ ℓ₁ ℓ₂ S ∣ B_crt r e₁ e₂ := ⟨f_crt r e₁ e₂ ℓ₁ ℓ₂ S, by rw [mul_comm, hfq]⟩
  exact ⟨hf, hq1, hNp, hfq, hfN, hcop_Nq, hcop_μB.coprime_dvd_right hq1_dvd_B⟩

private lemma star_stdAddChar_loc {c : ℕ} [NeZero c] (x : ZMod c) :
    star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  have hx : x = ((x.val : ℤ) : ZMod c) := by simp
  rw [hx, ← Int.cast_neg, stdAddChar_intCast_eq_phase, stdAddChar_intCast_eq_phase, star_phase]
  congr 1; push_cast; ring


theorem recipPhase_mul_star_eq_stageA {c r e₁ e₂ d ℓ₁ ℓ₂ : ℕ} [NeZero c]
    (_hB : 0 < B_crt r e₁ e₂)
    (hcop_cB : c.Coprime (B_crt r e₁ e₂)) (hcop_cr2 : c.Coprime (r2_crt e₁ e₂ ℓ₁ ℓ₂))
    (hcop_dc : d.Coprime c)
    (hdvd : ((B_crt r e₁ e₂ : ℕ) : ℤ) ∣ (d : ℤ) - (c : ℤ) * (mu_crt r e₁ e₂ ℓ₁ ℓ₂ : ℤ))
    (a h₁ h₂ : ℤ) :
    recipPhase c a h₁ r e₁ d ℓ₁ * star (recipPhase c a h₂ r e₂ d ℓ₂) =
      ZMod.stdAddChar (((m_crt a h₁ h₂ e₁ e₂ ℓ₁ ℓ₂ : ZMod c) * (r2_crt e₁ e₂ ℓ₁ ℓ₂ : ZMod c)⁻¹) *
        ((((d : ℤ) - (c : ℤ) * (mu_crt r e₁ e₂ ℓ₁ ℓ₂ : ℤ)) / (B_crt r e₁ e₂ : ℤ) : ℤ) : ZMod c)⁻¹) := by
  have hc : 0 < c := NeZero.pos c
  unfold recipPhase
  simp only [hc, ↓reduceDIte]
  rw [star_stdAddChar_loc, ← AddChar.map_add_eq_mul]
  refine congrArg ZMod.stdAddChar ?_
  set B : ℕ := B_crt r e₁ e₂
  set r₂ : ℕ := r2_crt e₁ e₂ ℓ₁ ℓ₂
  set z : ℤ := ((d : ℤ) - (c : ℤ) * (mu_crt r e₁ e₂ ℓ₁ ℓ₂ : ℤ)) / (B : ℤ)
  have hBz : (B : ℤ) * z = (d : ℤ) - (c : ℤ) * (mu_crt r e₁ e₂ ℓ₁ ℓ₂ : ℤ) :=
    Int.mul_ediv_cancel' hdvd
  have hd_mod : (d : ZMod c) = (B : ZMod c) * (z : ZMod c) := by
    have h1 : (d : ℤ) = (B : ℤ) * z + (c : ℤ) * (mu_crt r e₁ e₂ ℓ₁ ℓ₂ : ℤ) := by linarith
    have h2 := congrArg (fun t : ℤ => (t : ZMod c)) h1
    simpa [Int.cast_natCast, ZMod.natCast_self] using h2
  have hu_B : IsUnit (B : ZMod c) := (ZMod.isUnit_iff_coprime B c).mpr hcop_cB.symm
  have hu_r2 : IsUnit (r₂ : ZMod c) := (ZMod.isUnit_iff_coprime r₂ c).mpr hcop_cr2.symm
  have hu_d : IsUnit (d : ZMod c) := (ZMod.isUnit_iff_coprime d c).mpr hcop_dc
  have hu_z : IsUnit (z : ZMod c) := by
    rw [hd_mod] at hu_d; exact isUnit_of_mul_isUnit_right hu_d
  have hc_all := (crt_c_coprime_iff (r := r)).mpr
    ⟨hcop_cB.coprime_dvd_right (by dsimp only [B]; unfold B_crt; exact ⟨e1p_crt e₁ e₂ * e2p_crt e₁ e₂, by ring⟩), hcop_cr2⟩
  have hu_l1 : IsUnit (ℓ₁ : ZMod c) := (ZMod.isUnit_iff_coprime ℓ₁ c).mpr hc_all.2.2.1.symm
  have hu_l2 : IsUnit (ℓ₂ : ZMod c) := (ZMod.isUnit_iff_coprime ℓ₂ c).mpr hc_all.2.2.2.symm
  have hu_dl1 : IsUnit ((d * ℓ₁ : ℕ) : ZMod c) := by rw [Nat.cast_mul]; exact hu_d.mul hu_l1
  have hu_dl2 : IsUnit ((d * ℓ₂ : ℕ) : ZMod c) := by rw [Nat.cast_mul]; exact hu_d.mul hu_l2

  have hterm1 : (((a * h₁ : ℤ) : ZMod c) * ((r * e₁ : ℕ) : ZMod c)) * ((d * ℓ₁ : ℕ) : ZMod c)⁻¹ =
      (((a * (h₁ * ((e1p_crt e₁ e₂ * l2p_crt ℓ₁ ℓ₂ : ℕ) : ℤ)) : ℤ) : ZMod c) * (r₂ : ZMod c)⁻¹) * (z : ZMod c)⁻¹ := by
    have hmul_id : ((r * e₁ : ℕ) : ZMod c) * (r₂ : ZMod c) * (z : ZMod c) =
        ((e1p_crt e₁ e₂ * l2p_crt ℓ₁ ℓ₂ : ℕ) : ZMod c) * ((d * ℓ₁ : ℕ) : ZMod c) := by
      rw [Nat.cast_mul d ℓ₁, hd_mod]
      have hnat : (r * e₁) * r₂ = (e1p_crt e₁ e₂ * l2p_crt ℓ₁ ℓ₂) * (B * ℓ₁) := by
        dsimp only [B, r₂]
        rw [B_crt_eq_re1_mul_e2p, r2_crt_eq_l1_mul]; ring
      have hc_nat := congrArg (fun n : ℕ => (n : ZMod c)) hnat
      simp only [Nat.cast_mul] at hc_nat ⊢
      linear_combination (z : ZMod c) * hc_nat
    have hu_lhs : IsUnit (((d * ℓ₁ : ℕ) : ZMod c) * (r₂ : ZMod c) * (z : ZMod c)) :=
      (hu_dl1.mul hu_r2).mul hu_z
    refine hu_lhs.mul_right_cancel ?_
    have hi_dl1 := ZMod.inv_mul_of_unit _ hu_dl1
    have hi_r2 := ZMod.inv_mul_of_unit _ hu_r2
    have hi_z := ZMod.inv_mul_of_unit _ hu_z
    calc ((((a * h₁ : ℤ) : ZMod c) * ((r * e₁ : ℕ) : ZMod c)) * ((d * ℓ₁ : ℕ) : ZMod c)⁻¹) *
            (((d * ℓ₁ : ℕ) : ZMod c) * (r₂ : ZMod c) * (z : ZMod c))
        = ((a * h₁ : ℤ) : ZMod c) * (((d * ℓ₁ : ℕ) : ZMod c)⁻¹ * ((d * ℓ₁ : ℕ) : ZMod c)) *
            (((r * e₁ : ℕ) : ZMod c) * (r₂ : ZMod c) * (z : ZMod c)) := by ring
      _ = ((a * h₁ : ℤ) : ZMod c) * 1 *
            (((e1p_crt e₁ e₂ * l2p_crt ℓ₁ ℓ₂ : ℕ) : ZMod c) * ((d * ℓ₁ : ℕ) : ZMod c)) := by rw [hi_dl1, hmul_id]
      _ = (((a * (h₁ * ((e1p_crt e₁ e₂ * l2p_crt ℓ₁ ℓ₂ : ℕ) : ℤ)) : ℤ) : ZMod c) *
            ((r₂ : ZMod c)⁻¹ * (r₂ : ZMod c)) * ((z : ZMod c)⁻¹ * (z : ZMod c))) *
            ((d * ℓ₁ : ℕ) : ZMod c) := by rw [hi_r2, hi_z]; push_cast; ring
      _ = ((((a * (h₁ * ((e1p_crt e₁ e₂ * l2p_crt ℓ₁ ℓ₂ : ℕ) : ℤ)) : ℤ) : ZMod c) * (r₂ : ZMod c)⁻¹) *
            (z : ZMod c)⁻¹) * (((d * ℓ₁ : ℕ) : ZMod c) * (r₂ : ZMod c) * (z : ZMod c)) := by ring
  have hterm2 : (((a * h₂ : ℤ) : ZMod c) * ((r * e₂ : ℕ) : ZMod c)) * ((d * ℓ₂ : ℕ) : ZMod c)⁻¹ =
      (((a * (h₂ * ((e2p_crt e₁ e₂ * l1p_crt ℓ₁ ℓ₂ : ℕ) : ℤ)) : ℤ) : ZMod c) * (r₂ : ZMod c)⁻¹) * (z : ZMod c)⁻¹ := by
    have hmul_id : ((r * e₂ : ℕ) : ZMod c) * (r₂ : ZMod c) * (z : ZMod c) =
        ((e2p_crt e₁ e₂ * l1p_crt ℓ₁ ℓ₂ : ℕ) : ZMod c) * ((d * ℓ₂ : ℕ) : ZMod c) := by
      rw [Nat.cast_mul d ℓ₂, hd_mod]
      have hnat : (r * e₂) * r₂ = (e2p_crt e₁ e₂ * l1p_crt ℓ₁ ℓ₂) * (B * ℓ₂) := by
        dsimp only [B, r₂]
        rw [B_crt_eq_re2_mul_e1p, r2_crt_eq_l2_mul]; ring
      have hc_nat := congrArg (fun n : ℕ => (n : ZMod c)) hnat
      simp only [Nat.cast_mul] at hc_nat ⊢
      linear_combination (z : ZMod c) * hc_nat
    have hu_lhs : IsUnit (((d * ℓ₂ : ℕ) : ZMod c) * (r₂ : ZMod c) * (z : ZMod c)) :=
      (hu_dl2.mul hu_r2).mul hu_z
    refine hu_lhs.mul_right_cancel ?_
    have hi_dl2 := ZMod.inv_mul_of_unit _ hu_dl2
    have hi_r2 := ZMod.inv_mul_of_unit _ hu_r2
    have hi_z := ZMod.inv_mul_of_unit _ hu_z
    calc ((((a * h₂ : ℤ) : ZMod c) * ((r * e₂ : ℕ) : ZMod c)) * ((d * ℓ₂ : ℕ) : ZMod c)⁻¹) *
            (((d * ℓ₂ : ℕ) : ZMod c) * (r₂ : ZMod c) * (z : ZMod c))
        = ((a * h₂ : ℤ) : ZMod c) * (((d * ℓ₂ : ℕ) : ZMod c)⁻¹ * ((d * ℓ₂ : ℕ) : ZMod c)) *
            (((r * e₂ : ℕ) : ZMod c) * (r₂ : ZMod c) * (z : ZMod c)) := by ring
      _ = ((a * h₂ : ℤ) : ZMod c) * 1 *
            (((e2p_crt e₁ e₂ * l1p_crt ℓ₁ ℓ₂ : ℕ) : ZMod c) * ((d * ℓ₂ : ℕ) : ZMod c)) := by rw [hi_dl2, hmul_id]
      _ = (((a * (h₂ * ((e2p_crt e₁ e₂ * l1p_crt ℓ₁ ℓ₂ : ℕ) : ℤ)) : ℤ) : ZMod c) *
            ((r₂ : ZMod c)⁻¹ * (r₂ : ZMod c)) * ((z : ZMod c)⁻¹ * (z : ZMod c))) *
            ((d * ℓ₂ : ℕ) : ZMod c) := by rw [hi_r2, hi_z]; push_cast; ring
      _ = ((((a * (h₂ * ((e2p_crt e₁ e₂ * l1p_crt ℓ₁ ℓ₂ : ℕ) : ℤ)) : ℤ) : ZMod c) * (r₂ : ZMod c)⁻¹) *
            (z : ZMod c)⁻¹) * (((d * ℓ₂ : ℕ) : ZMod c) * (r₂ : ZMod c) * (z : ZMod c)) := by ring
  rw [hterm1, hterm2]
  unfold m_crt
  push_cast
  ring




structure LogRegime (ε q k l e h : ℝ) : Prop where
  hε_pos : 0 < ε
  hε_le : ε ≤ 1 / 1000
  hq_lo : 1 / 2 - ε / 2 ≤ q
  hq_hi : q ≤ 11 / 21
  hl_lo : ε ≤ l
  hl_le_k : l ≤ k
  hq_kl : q + ε ≤ k + l
  he_eq : e = max 0 (2 * k + l - (1 - ε / 2))
  hh_nn : 0 ≤ h
  hh_hi : h ≤ q + k + l - 1 + ε / 50
  hbranch :
    (k + l ≤ 4 / 7 - ε ∧ k ≤ 3 / 4 * (k + l)) ∨
    (1 / 7 ≤ l ∧ k ≤ 3 / 7 + ε ∧ k + l ≤ 3 / 5 + ε ∧ k + 4 * l ≤ 26 / 21 + 2 * ε)


lemma le_rpow_of_log_div_le {x A B c : ℝ} (hx : 1 < x) (hA : 0 < A) (hB : 0 < B)
    (hlog : Real.log A / Real.log x ≤ Real.log B / Real.log x + c) :
    A ≤ B * x ^ c := by
  have hlx : 0 < Real.log x := Real.log_pos hx
  have h1 : Real.log A ≤ Real.log B + c * Real.log x := by
    have := (mul_le_mul_of_nonneg_right hlog hlx.le)
    field_simp [hlx.ne'] at this
    linarith
  have h2 : Real.log A ≤ Real.log (B * x ^ c) := by
    rw [Real.log_mul hB.ne' (Real.rpow_pos_of_pos (zero_lt_one.trans hx) c).ne',
      Real.log_rpow (zero_lt_one.trans hx)]
    exact h1
  exact (Real.log_le_log_iff hA (mul_pos hB (Real.rpow_pos_of_pos (zero_lt_one.trans hx) c))).mp h2

lemma logRegime_e_nonneg {ε q k l e h : ℝ} (R : LogRegime ε q k l e h) : 0 ≤ e := by
  rw [R.he_eq]; exact le_max_left _ _

lemma logRegime_e_ge {ε q k l e h : ℝ} (R : LogRegime ε q k l e h) :
    2 * k + l - (1 - ε / 2) ≤ e := by
  rw [R.he_eq]; exact le_max_right _ _


theorem logRegime_q_add_e_le {ε q k l e h : ℝ} (R : LogRegime ε q k l e h) :
    q + e + ε ≤ k + l := by
  rcases R.hbranch with ⟨hkl, hk34⟩ | ⟨hl17, hk37, hkl35, hkl4⟩
  · have he0 : e = 0 := by
      rw [R.he_eq, max_eq_left]
      linarith [R.hε_pos, R.hε_le]
    linarith [R.hq_kl]
  · rcases max_cases (0 : ℝ) (2 * k + l - (1 - ε / 2)) with ⟨hmax, _⟩ | ⟨hmax, _⟩
    · rw [R.he_eq, hmax]; linarith [R.hq_kl]
    · rw [R.he_eq, hmax]; linarith [R.hq_hi, R.hε_le]


theorem logRegime_diag {ε q k l e h r : ℝ} (R : LogRegime ε q k l e h)
    (hr_hi : r ≤ k + l - q - e) :
    r + 2 * k + 2 * l + h ≤ 2 * k + 3 * l - 48 * ε / 100 := by
  linarith [logRegime_e_ge R, R.hh_hi, R.hε_pos]


theorem logRegime_zero_freq_eq {ε q k l e h r : ℝ} (R : LogRegime ε q k l e h)
    (hr_hi : r ≤ k + l - q - e) :
    r + k + l + 2 * h ≤ 2 * k + 3 * l - 1 / 3 := by
  have he0 := logRegime_e_nonneg R
  rcases R.hbranch with ⟨hkl, hk34⟩ | ⟨hl17, hk37, hkl35, hkl4⟩
  · linarith [R.hq_hi, R.hh_hi, R.hε_pos, R.hε_le]
  · linarith [R.hq_hi, R.hh_hi, R.hε_pos, R.hε_le]


theorem logRegime_zero_freq_ne {ε q k l e h : ℝ} (R : LogRegime ε q k l e h) :
    k + 2 * l + 2 * h ≤ 2 * k + 3 * l - 1 / 3 := by
  rcases R.hbranch with ⟨hkl, _⟩ | ⟨_, _, hkl35, _⟩
  · linarith [R.hq_hi, R.hh_hi, R.hε_pos, R.hε_le]
  · linarith [R.hq_hi, R.hh_hi, R.hε_pos, R.hε_le]


theorem logRegime_Y_lo_eq {ε q k l e h r e0 pm p : ℝ} (R : LogRegime ε q k l e h)
    (hr_hi : r ≤ k + l - q - e) (_he0_hi : e0 ≤ e)
    (hpm_hi : pm ≤ h + (e - e0)) (hp_hi : p ≤ (r + 2 * e - e0) + l + ε / 1000) :
    let r2 := l + 2 * (e - e0)
    (k + l) + r2 / 2 - (p + pm) / 2 ≥ 2 / 5 := by
  rcases R.hbranch with ⟨hkl, _⟩ | ⟨_, _, hkl35, _⟩ <;>
    linarith [R.hq_lo, R.hq_hi, R.hh_hi, R.hε_pos, R.hε_le]


theorem logRegime_Y_lo_ne {ε q k l e h r e0 n0 pm p : ℝ} (R : LogRegime ε q k l e h)
    (hr_hi : r ≤ k + l - q - e) (_he0_hi : e0 ≤ e)
    (hpm_hi : pm ≤ h + (e - e0) + (l - n0))
    (hp_hi : p ≤ (r + 2 * e - e0) + l + ε / 1000) :
    let r2 := 2 * l - n0 + 2 * (e - e0)
    (k + l) + r2 / 2 - (p + pm) / 2 ≥ 2 / 5 := by
  rcases R.hbranch with ⟨hkl, _⟩ | ⟨_, _, hkl35, _⟩ <;>
    linarith [R.hq_lo, R.hq_hi, R.hh_hi, R.hε_pos, R.hε_le]


theorem logRegime_B_eq {ε q k l e h r e0 s pm p : ℝ} (R : LogRegime ε q k l e h)
    (hr_nn : 0 ≤ r) (hr_hi : r ≤ k + l - q - e)
    (he0_nn : 0 ≤ e0) (he0_hi : e0 ≤ e)
    (hs_nn : 0 ≤ s) (_hs_hi : s ≤ r + e0)
    (_hpm_nn : 0 ≤ pm) (hpm_hi : pm ≤ h + (e - e0))
    (_hp_nn : 0 ≤ p) (hp_hi : p ≤ (r + 2 * e - e0) + l + ε / 1000) :
    let b := r + 2 * e - e0
    let r2 := l + 2 * (e - e0)
    let mlev := r2 + s
    let l_uv := e - e0
    let idx := b + l
    let pref := r + k - b + r2 / 2
    let Y := (k + l) + r2 / 2 - (p + pm) / 2
    let z1 := max 0 (mlev - p)
    let z2 := max 0 (mlev - pm)
    let g_exp := max 0 ((2 * Y - z1 - z2) / 4)
    let s1 := max 0 (p - mlev) + (idx + p)
    let s2 := max 0 (pm - mlev) + (idx + 2 * h + max 0 (h - l_uv))
    pref + g_exp + s1 / 2 + s2 / 2 ≤ 2 * k + 3 * l - 1 / 50 := by
  intro b r2 mlev l_uv idx pref Y z1 z2 g_exp s1 s2
  have he_nn := logRegime_e_nonneg R
  have he_ge := logRegime_e_ge R
  have hcase : ∀ (zp sp : ℝ), (zp = mlev - p ∧ sp = 0 ∧ p ≤ mlev ∨ zp = 0 ∧ sp = p - mlev ∧ mlev ≤ p) →
      ∀ (zm sm : ℝ), (zm = mlev - pm ∧ sm = 0 ∧ pm ≤ mlev ∨ zm = 0 ∧ sm = pm - mlev ∧ mlev ≤ pm) →
      ∀ (hl_ex : ℝ), (hl_ex = 0 ∧ h ≤ l_uv ∨ hl_ex = h - l_uv ∧ l_uv ≤ h) →
      ∀ (gv : ℝ), (gv = 0 ∨ gv = (2 * Y - zp - zm) / 4) →
      pref + gv + (sp + (idx + p)) / 2 + (sm + (idx + 2 * h + hl_ex)) / 2 ≤ 2 * k + 3 * l - 1 / 50 := by
    intro zp sp hpc zm sm hmc hl_ex hhc gv hgc
    rcases R.hbranch with ⟨hkl, hk34⟩ | ⟨hl17, hk37, hkl35, hkl4⟩
    · have he0_eq : e = 0 := by
        rw [R.he_eq, max_eq_left]; linarith [R.hε_pos, R.hε_le]
      rcases hpc with ⟨rfl, rfl, hp1⟩ | ⟨rfl, rfl, hp1⟩ <;>
        rcases hmc with ⟨rfl, rfl, hm1⟩ | ⟨rfl, rfl, hm1⟩ <;>
        rcases hhc with ⟨rfl, hh1⟩ | ⟨rfl, hh1⟩ <;>
        rcases hgc with rfl | rfl <;>
        dsimp only [b, r2, mlev, l_uv, idx, pref, Y] at * <;>
        linarith [R.hε_pos, R.hε_le, R.hq_lo, R.hq_hi, R.hl_lo, R.hl_le_k, R.hq_kl, R.hh_nn, R.hh_hi]
    · rcases max_cases (0 : ℝ) (2 * k + l - (1 - ε / 2)) with ⟨hmax, hle_e⟩ | ⟨hmax, hge_e⟩
      · have he0_eq : e = 0 := by rw [R.he_eq, hmax]
        rcases hpc with ⟨rfl, rfl, hp1⟩ | ⟨rfl, rfl, hp1⟩ <;>
          rcases hmc with ⟨rfl, rfl, hm1⟩ | ⟨rfl, rfl, hm1⟩ <;>
          rcases hhc with ⟨rfl, hh1⟩ | ⟨rfl, hh1⟩ <;>
          rcases hgc with rfl | rfl <;>
          dsimp only [b, r2, mlev, l_uv, idx, pref, Y] at * <;>
          linarith [R.hε_pos, R.hε_le, R.hq_lo, R.hq_hi, R.hl_lo, R.hl_le_k, R.hq_kl, R.hh_nn, R.hh_hi]
      · have he_lin : e = 2 * k + l - (1 - ε / 2) := by rw [R.he_eq, hmax]
        rcases hpc with ⟨rfl, rfl, hp1⟩ | ⟨rfl, rfl, hp1⟩ <;>
          rcases hmc with ⟨rfl, rfl, hm1⟩ | ⟨rfl, rfl, hm1⟩ <;>
          rcases hhc with ⟨rfl, hh1⟩ | ⟨rfl, hh1⟩ <;>
          rcases hgc with rfl | rfl <;>
          dsimp only [b, r2, mlev, l_uv, idx, pref, Y] at * <;>
          linarith [R.hε_pos, R.hε_le, R.hq_lo, R.hq_hi, R.hl_lo, R.hl_le_k, R.hq_kl, R.hh_nn, R.hh_hi]
  have hp_disj : (z1 = mlev - p ∧ max 0 (p - mlev) = 0 ∧ p ≤ mlev) ∨
      (z1 = 0 ∧ max 0 (p - mlev) = p - mlev ∧ mlev ≤ p) := by
    rcases le_total p mlev with h1 | h1
    · left; exact ⟨max_eq_right (by linarith), max_eq_left (by linarith), h1⟩
    · right; exact ⟨max_eq_left (by linarith), max_eq_right (by linarith), h1⟩
  have hm_disj : (z2 = mlev - pm ∧ max 0 (pm - mlev) = 0 ∧ pm ≤ mlev) ∨
      (z2 = 0 ∧ max 0 (pm - mlev) = pm - mlev ∧ mlev ≤ pm) := by
    rcases le_total pm mlev with h1 | h1
    · left; exact ⟨max_eq_right (by linarith), max_eq_left (by linarith), h1⟩
    · right; exact ⟨max_eq_left (by linarith), max_eq_right (by linarith), h1⟩
  have hh_disj : (max 0 (h - l_uv) = 0 ∧ h ≤ l_uv) ∨ (max 0 (h - l_uv) = h - l_uv ∧ l_uv ≤ h) := by
    rcases le_total h l_uv with h1 | h1
    · left; exact ⟨max_eq_left (by linarith), h1⟩
    · right; exact ⟨max_eq_right (by linarith), h1⟩
  have hg_disj : g_exp = 0 ∨ g_exp = (2 * Y - z1 - z2) / 4 := by
    rcases le_total ((2 * Y - z1 - z2) / 4) 0 with h1 | h1
    · left; exact max_eq_left h1
    · right; exact max_eq_right h1
  exact hcase z1 (max 0 (p - mlev)) hp_disj z2 (max 0 (pm - mlev)) hm_disj (max 0 (h - l_uv)) hh_disj g_exp hg_disj


lemma logRegime_B_ne_struct {ε q k l e h r e0 n0 s pm p : ℝ} (R : LogRegime ε q k l e h)
    (_he0_nn : 0 ≤ e0) (_he0_hi : e0 ≤ e)
    (hn0_nn : 0 ≤ n0) (hre0n0 : r + e0 + n0 ≤ l)
    (hs_nn : 0 ≤ s) (hpm_hi : pm ≤ h + (e - e0) + (l - n0))
    (hp_hi : p ≤ (r + 2 * e - e0) + l + ε / 1000) :
    let b := r + 2 * e - e0
    let r2 := 2 * l - n0 + 2 * (e - e0)
    let mlev := r2 + s
    let l_uv := (e - e0) + (l - n0)
    b ≤ mlev ∧ p ≤ mlev + ε / 1000 ∧ (h ≤ l_uv → pm ≤ mlev) := by
  refine ⟨by linarith [R.hl_lo, R.hε_pos], by linarith, fun hh => by linarith⟩



theorem logRegime_B_ne_modeA {ε q k l e h r e0 n0 s pm p : ℝ} (R : LogRegime ε q k l e h)
    (hr_nn : 0 ≤ r) (hr_hi : r ≤ k + l - q - e)
    (he0_nn : 0 ≤ e0) (_he0_hi : e0 ≤ e)
    (hn0_nn : 0 ≤ n0) (_hre0n0 : r + e0 + n0 ≤ l)
    (_hs_nn : 0 ≤ s) (_hs_hi : s ≤ r + e0)
    (_hh_luv : h ≤ (e - e0) + (l - n0))
    (_hpm_lo : (e - e0) + (l - n0) ≤ pm) (hpm_hi : pm ≤ h + (e - e0) + (l - n0))
    (_hp_nn : 0 ≤ p) (hp_hi : p ≤ (r + 2 * e - e0) + l + ε / 1000) :
    let b := r + 2 * e - e0
    let r2 := 2 * l - n0 + 2 * (e - e0)
    let mlev := r2 + s
    let l_uv := (e - e0) + (l - n0)
    let idx := r2
    let pref := r + k - b + r2 / 2
    let Y := (k + l) + r2 / 2 - (p + pm) / 2
    let z1 := mlev - b
    let z2 := (s + n0) + l_uv + h
    let g_exp := max 0 ((2 * Y - z1 - z2) / 4)
    let s1 := idx + p
    let s2 := (s + n0) + pm + h + l_uv
    pref + g_exp + s1 / 2 + s2 / 2 ≤ 2 * k + 3 * l - 80 * ε / 100 := by
  intro b r2 mlev l_uv idx pref Y z1 z2 g_exp s1 s2
  have he_nn := logRegime_e_nonneg R
  have he_ge := logRegime_e_ge R
  have hg_disj : g_exp = 0 ∨ g_exp = (2 * Y - z1 - z2) / 4 := by
    rcases le_total ((2 * Y - z1 - z2) / 4) 0 with h1 | h1
    · left; exact max_eq_left h1
    · right; exact max_eq_right h1
  rcases R.hbranch with ⟨hkl, hk34⟩ | ⟨hl17, hk37, hkl35, hkl4⟩
  · have he0_eq : e = 0 := by rw [R.he_eq, max_eq_left]; linarith [R.hε_pos, R.hε_le]
    rcases hg_disj with hgv | hgv <;> rw [hgv] <;>
      dsimp only [b, r2, mlev, l_uv, idx, pref, Y, z1, z2, s1, s2] <;>
      linarith [R.hε_pos, R.hε_le, R.hq_lo, R.hq_hi, R.hl_lo, R.hl_le_k, R.hq_kl, R.hh_nn, R.hh_hi]
  · rcases max_cases (0 : ℝ) (2 * k + l - (1 - ε / 2)) with ⟨hmax, hle_e⟩ | ⟨hmax, hge_e⟩
    · have he0_eq : e = 0 := by rw [R.he_eq, hmax]
      rcases hg_disj with hgv | hgv <;> rw [hgv] <;>
        dsimp only [b, r2, mlev, l_uv, idx, pref, Y, z1, z2, s1, s2] <;>
        linarith [R.hε_pos, R.hε_le, R.hq_lo, R.hq_hi, R.hl_lo, R.hl_le_k, R.hq_kl, R.hh_nn, R.hh_hi]
    · have he_lin : e = 2 * k + l - (1 - ε / 2) := by rw [R.he_eq, hmax]
      rcases hg_disj with hgv | hgv <;> rw [hgv] <;>
        dsimp only [b, r2, mlev, l_uv, idx, pref, Y, z1, z2, s1, s2] <;>
        linarith [R.hε_pos, R.hε_le, R.hq_lo, R.hq_hi, R.hl_lo, R.hl_le_k, R.hq_kl, R.hh_nn, R.hh_hi]



theorem logRegime_B_ne_modeB {ε q k l e h r e0 n0 s pm p : ℝ} (R : LogRegime ε q k l e h)
    (hr_nn : 0 ≤ r) (hr_hi : r ≤ k + l - q - e)
    (he0_nn : 0 ≤ e0) (he0_hi : e0 ≤ e)
    (hn0_nn : 0 ≤ n0) (hre0n0 : r + e0 + n0 ≤ l)
    (hs_nn : 0 ≤ s) (_hs_hi : s ≤ r + e0)
    (_hpm_nn : 0 ≤ pm) (hpm_hi : pm ≤ h + (e - e0) + (l - n0))
    (_hp_nn : 0 ≤ p) (hp_hi : p ≤ (r + 2 * e - e0) + l + ε / 1000)
    (hmodeB : pm ≤ (e - e0) + (l - n0) ∨ (e - e0) + (l - n0) ≤ h) :
    let b := r + 2 * e - e0
    let r2 := 2 * l - n0 + 2 * (e - e0)
    let mlev := r2 + s
    let l_uv := (e - e0) + (l - n0)
    let idx := r2
    let pref := r + k - b + r2 / 2
    let Y := (k + l) + r2 / 2 - (p + pm) / 2
    let z1 := mlev - b
    let z2 := max 0 (mlev - pm)
    let g_exp := max 0 ((2 * Y - z1 - z2) / 4)
    let s1 := idx + p
    let s2 := max 0 (pm - mlev) + (l + (e - e0) + h + pm + max 0 (h - l_uv))
    pref + g_exp + s1 / 2 + s2 / 2 ≤ 2 * k + 3 * l - 80 * ε / 100 := by
  intro b r2 mlev l_uv idx pref Y z1 z2 g_exp s1 s2
  have he_nn := logRegime_e_nonneg R
  have he_ge := logRegime_e_ge R
  have hcase : ∀ (zm sm : ℝ), (zm = mlev - pm ∧ sm = 0 ∧ pm ≤ mlev ∨ zm = 0 ∧ sm = pm - mlev ∧ mlev ≤ pm) →
      ∀ (hl_ex : ℝ), (hl_ex = 0 ∧ h ≤ l_uv ∨ hl_ex = h - l_uv ∧ l_uv ≤ h) →
      ∀ (gv : ℝ), (gv = 0 ∨ gv = (2 * Y - z1 - zm) / 4) →
      pref + gv + s1 / 2 + (sm + (l + (e - e0) + h + pm + hl_ex)) / 2 ≤ 2 * k + 3 * l - 80 * ε / 100 := by
    intro zm sm hmc hl_ex hhc gv hgc
    rcases hmodeB with hpm_le | hluv_le
    · rcases R.hbranch with ⟨hkl, hk34⟩ | ⟨hl17, hk37, hkl35, hkl4⟩
      · have he0_eq : e = 0 := by rw [R.he_eq, max_eq_left]; linarith [R.hε_pos, R.hε_le]
        rcases hmc with ⟨rfl, rfl, hm1⟩ | ⟨rfl, rfl, hm1⟩ <;>
          rcases hhc with ⟨rfl, hh1⟩ | ⟨rfl, hh1⟩ <;>
          rcases hgc with rfl | rfl <;>
          dsimp only [b, r2, mlev, l_uv, idx, pref, Y, z1, s1] at * <;>
          linarith [R.hε_pos, R.hε_le, R.hq_lo, R.hq_hi, R.hl_lo, R.hl_le_k, R.hq_kl, R.hh_nn, R.hh_hi]
      · rcases max_cases (0 : ℝ) (2 * k + l - (1 - ε / 2)) with ⟨hmax, hle_e⟩ | ⟨hmax, hge_e⟩
        · have he0_eq : e = 0 := by rw [R.he_eq, hmax]
          rcases hmc with ⟨rfl, rfl, hm1⟩ | ⟨rfl, rfl, hm1⟩ <;>
            rcases hhc with ⟨rfl, hh1⟩ | ⟨rfl, hh1⟩ <;>
            rcases hgc with rfl | rfl <;>
            dsimp only [b, r2, mlev, l_uv, idx, pref, Y, z1, s1] at * <;>
            linarith [R.hε_pos, R.hε_le, R.hq_lo, R.hq_hi, R.hl_lo, R.hl_le_k, R.hq_kl, R.hh_nn, R.hh_hi]
        · have he_lin : e = 2 * k + l - (1 - ε / 2) := by rw [R.he_eq, hmax]
          rcases hmc with ⟨rfl, rfl, hm1⟩ | ⟨rfl, rfl, hm1⟩ <;>
            rcases hhc with ⟨rfl, hh1⟩ | ⟨rfl, hh1⟩ <;>
            rcases hgc with rfl | rfl <;>
            dsimp only [b, r2, mlev, l_uv, idx, pref, Y, z1, s1] at * <;>
            linarith [R.hε_pos, R.hε_le, R.hq_lo, R.hq_hi, R.hl_lo, R.hl_le_k, R.hq_kl, R.hh_nn, R.hh_hi]
    · rcases R.hbranch with ⟨hkl, hk34⟩ | ⟨hl17, hk37, hkl35, hkl4⟩
      · have he0_eq : e = 0 := by rw [R.he_eq, max_eq_left]; linarith [R.hε_pos, R.hε_le]
        rcases hmc with ⟨rfl, rfl, hm1⟩ | ⟨rfl, rfl, hm1⟩ <;>
          rcases hhc with ⟨rfl, hh1⟩ | ⟨rfl, hh1⟩ <;>
          rcases hgc with rfl | rfl <;>
          dsimp only [b, r2, mlev, l_uv, idx, pref, Y, z1, s1] at * <;>
          linarith [R.hε_pos, R.hε_le, R.hq_lo, R.hq_hi, R.hl_lo, R.hl_le_k, R.hq_kl, R.hh_nn, R.hh_hi]
      · rcases max_cases (0 : ℝ) (2 * k + l - (1 - ε / 2)) with ⟨hmax, hle_e⟩ | ⟨hmax, hge_e⟩
        · have he0_eq : e = 0 := by rw [R.he_eq, hmax]
          rcases hmc with ⟨rfl, rfl, hm1⟩ | ⟨rfl, rfl, hm1⟩ <;>
            rcases hhc with ⟨rfl, hh1⟩ | ⟨rfl, hh1⟩ <;>
            rcases hgc with rfl | rfl <;>
            dsimp only [b, r2, mlev, l_uv, idx, pref, Y, z1, s1] at * <;>
            linarith [R.hε_pos, R.hε_le, R.hq_lo, R.hq_hi, R.hl_lo, R.hl_le_k, R.hq_kl, R.hh_nn, R.hh_hi]
        · have he_lin : e = 2 * k + l - (1 - ε / 2) := by rw [R.he_eq, hmax]
          rcases hmc with ⟨rfl, rfl, hm1⟩ | ⟨rfl, rfl, hm1⟩ <;>
            rcases hhc with ⟨rfl, hh1⟩ | ⟨rfl, hh1⟩ <;>
            rcases hgc with rfl | rfl <;>
            dsimp only [b, r2, mlev, l_uv, idx, pref, Y, z1, s1] at * <;>
            linarith [R.hε_pos, R.hε_le, R.hq_lo, R.hq_hi, R.hl_lo, R.hl_le_k, R.hq_kl, R.hh_nn, R.hh_hi]
  have hm_disj : (z2 = mlev - pm ∧ max 0 (pm - mlev) = 0 ∧ pm ≤ mlev) ∨
      (z2 = 0 ∧ max 0 (pm - mlev) = pm - mlev ∧ mlev ≤ pm) := by
    rcases le_total pm mlev with h1 | h1
    · left; exact ⟨max_eq_right (by linarith), max_eq_left (by linarith), h1⟩
    · right; exact ⟨max_eq_left (by linarith), max_eq_right (by linarith), h1⟩
  have hh_disj : (max 0 (h - l_uv) = 0 ∧ h ≤ l_uv) ∨ (max 0 (h - l_uv) = h - l_uv ∧ l_uv ≤ h) := by
    rcases le_total h l_uv with h1 | h1
    · left; exact ⟨max_eq_left (by linarith), h1⟩
    · right; exact ⟨max_eq_right (by linarith), h1⟩
  have hg_disj : g_exp = 0 ∨ g_exp = (2 * Y - z1 - z2) / 4 := by
    rcases le_total ((2 * Y - z1 - z2) / 4) 0 with h1 | h1
    · left; exact max_eq_left h1
    · right; exact max_eq_right h1
  exact hcase z2 (max 0 (pm - mlev)) hm_disj (max 0 (h - l_uv)) hh_disj g_exp hg_disj

end

end Conjectures.Goldbach.Maynard11over21.TripleRoughBFIExp
