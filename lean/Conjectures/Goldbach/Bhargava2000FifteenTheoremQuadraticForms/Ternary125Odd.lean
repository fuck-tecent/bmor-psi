import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.Remainders
import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.Core01
import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.MinkowskiKernel

/- Adapted from the Conway–Schneeberger fifteen theorem formalization
by Kenta Kitamura. Copyright 2026 Kenta Kitamura.
Apache License, Version 2.0. Ported to the Goldbach toolchain. -/

namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen

open Matrix

namespace Ternary125

lemma comp12 (x y u v : ℤ) :
    (x ^ 2 + 2 * y ^ 2) * (u ^ 2 + 2 * v ^ 2)
      = (x * u + 2 * y * v) ^ 2 + 2 * (x * v - y * u) ^ 2 := by
  ring

lemma balanced12 (x : ℤ) (k : ℕ) (hk : 0 < k) :
    ∃ t s : ℤ, x - t = (k : ℤ) * s ∧ 4 * t ^ 2 ≤ ((k : ℕ) : ℤ) ^ 2 := by
  have hkz : (0:ℤ) < (k:ℤ) := by exact_mod_cast hk
  have h0 : 0 ≤ (HMod.hMod x (k:ℤ)) := Int.emod_nonneg x (by omega)
  have h1 : (HMod.hMod x (k:ℤ)) < (k:ℤ) := Int.emod_lt_of_pos x hkz
  by_cases hb : 2 * (HMod.hMod x (k:ℤ)) ≤ (k:ℤ)
  · refine ⟨(HMod.hMod x (k:ℤ)), x / (k:ℤ), ?_, by nlinarith⟩
    rw [Int.emod_def]
    ring
  · refine ⟨(HMod.hMod x (k:ℤ)) - (k:ℤ), x / (k:ℤ) + 1, ?_, by nlinarith⟩
    rw [Int.emod_def]
    ring

lemma descent12 : ∀ k : ℕ, 0 < k → ∀ p : ℕ, p.Prime → k < p →
    (∃ x y : ℤ, x ^ 2 + 2 * y ^ 2 = (k : ℤ) * p) →
    ∃ x y : ℤ, x ^ 2 + 2 * y ^ 2 = (p : ℤ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k IH =>
    intro hk p hp hkp hex
    obtain ⟨x, y, hxy⟩ := hex
    by_cases h1 : k = 1
    · subst h1
      exact ⟨x, y, by simpa using hxy⟩
    · have hkz : ((k:ℕ):ℤ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      obtain ⟨x', sx, hsx, hxb⟩ := balanced12 x k (by omega)
      obtain ⟨y', sy, hsy, hyb⟩ := balanced12 y k (by omega)
      have hx' : x' = x - (k:ℤ) * sx := by omega
      have hy' : y' = y - (k:ℤ) * sy := by omega
      rw [hx'] at hxb
      rw [hy'] at hyb
      set K : ℤ := (p:ℤ) + (k:ℤ)*sx^2 - 2*sx*x + 2*(k:ℤ)*sy^2 - 4*sy*y with hKdef
      have hE1 : (x - (k:ℤ)*sx)^2 + 2*(y - (k:ℤ)*sy)^2 = (k:ℤ) * K := by
        rw [hKdef]
        linear_combination hxy
      have hK0 : 0 ≤ K := by
        nlinarith [sq_nonneg (x - (k:ℤ)*sx), sq_nonneg (y - (k:ℤ)*sy), hE1]
      have hKk : 4 * K ≤ 3 * (k:ℤ) := by nlinarith [hE1, hxb, hyb]
      have hKlt : K < (k:ℤ) := by omega
      rcases (by omega : K = 0 ∨ (1 ≤ K ∧ K < (k:ℤ))) with h0 | ⟨hK1, hKlt'⟩
      ·
        exfalso
        have hx0 : (x - (k:ℤ)*sx)^2 = 0 := by
          nlinarith [sq_nonneg (x - (k:ℤ)*sx), sq_nonneg (y - (k:ℤ)*sy), hE1]
        have hy0 : (y - (k:ℤ)*sy)^2 = 0 := by
          nlinarith [sq_nonneg (x - (k:ℤ)*sx), sq_nonneg (y - (k:ℤ)*sy), hE1]
        have hxe : x = (k:ℤ)*sx := by nlinarith [sq_nonneg (x - (k:ℤ)*sx)]
        have hye : y = (k:ℤ)*sy := by nlinarith [sq_nonneg (y - (k:ℤ)*sy)]
        have hdp : ((k:ℕ):ℤ) * (p:ℤ) = (k:ℤ) * ((k:ℤ) * (sx^2 + 2*sy^2)) := by
          linear_combination -hxy + (x + (k:ℤ)*sx) * hxe + 2 * (y + (k:ℤ)*sy) * hye
        have hpk : (p:ℤ) = (k:ℤ) * (sx^2 + 2*sy^2) :=
          mul_left_cancel₀ hkz hdp
        have hdvd : (k:ℕ) ∣ p := by
          have : ((k:ℕ):ℤ) ∣ (p:ℤ) := Dvd.intro _ hpk.symm
          exact_mod_cast this
        rcases (Nat.Prime.eq_one_or_self_of_dvd hp k hdvd) with h | h <;> omega
      ·
        have hbig : ((k:ℕ):ℤ)^2 * (((p:ℤ) - sx*x - 2*sy*y)^2 + 2*(y*sx - x*sy)^2)
            = ((k:ℕ):ℤ)^2 * (K * p) := by
          rw [hKdef]
          linear_combination ((k:ℤ)^2*sx^2 + 2*(k:ℤ)^2*sy^2) * hxy
        have hcomp : (((p:ℤ) - sx*x - 2*sy*y)^2 + 2*(y*sx - x*sy)^2)
            = K * p := by
          have hk2 : ((k:ℕ):ℤ)^2 ≠ 0 := pow_ne_zero 2 hkz
          exact mul_left_cancel₀ hk2 hbig
        have hKt : K.toNat < k := by omega
        have hKt0 : 0 < K.toNat := by omega
        have hKtp : K.toNat < p := by omega
        refine IH K.toNat hKt hKt0 p hp hKtp ⟨(p:ℤ) - sx*x - 2*sy*y, y*sx - x*sy, ?_⟩
        have hc : ((K.toNat : ℕ) : ℤ) = K := Int.toNat_of_nonneg hK0
        rw [hc]
        exact hcomp

theorem prime_sq_add_two_sq (p : ℕ) (hp : p.Prime)
    (h8 : (Nat.mod p 8) = 1 ∨ (Nat.mod p 8) = 3) :
    ∃ x y : ℤ, x ^ 2 + 2 * y ^ 2 = (p : ℤ) := by
  simp only [natRemainder_eq] at *
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hsq : IsSquare (-2 : ZMod p) :=
    (ZMod.exists_sq_eq_neg_two_iff hp2).mpr h8
  obtain ⟨r, hr⟩ := hsq
  set s : ℤ := ((r.val : ℕ) : ℤ) with hs
  have hcast : ((s : ℤ) : ZMod p) = r := by
    rw [hs]
    push_cast
    rw [ZMod.natCast_val, ZMod.cast_id]
  have hdvd : (p : ℤ) ∣ s ^ 2 + 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hcast]
    linear_combination -hr
  obtain ⟨kz, hkz⟩ := hdvd
  have hkpos : 0 < kz := by nlinarith [sq_nonneg s]
  have hsbound : s < p := by
    rw [hs]
    exact_mod_cast ZMod.val_lt r
  have hs0 : 0 ≤ s := by
    rw [hs]
    positivity
  have hkbound : kz < p := by nlinarith [hkz]
  refine descent12 kz.toNat (by omega) p hp (by omega) ⟨s, 1, ?_⟩
  have hc : ((kz.toNat : ℕ) : ℤ) = kz := Int.toNat_of_nonneg (by omega)
  rw [hc]
  linear_combination hkz

lemma sq2_mul {a b : ℤ} (ha : ∃ x y : ℤ, x ^ 2 + 2 * y ^ 2 = a)
    (hb : ∃ x y : ℤ, x ^ 2 + 2 * y ^ 2 = b) :
    ∃ x y : ℤ, x ^ 2 + 2 * y ^ 2 = a * b := by
  obtain ⟨x, y, hx⟩ := ha
  obtain ⟨u, v, hu⟩ := hb
  refine ⟨x * u + 2 * y * v, x * v - y * u, ?_⟩
  rw [← hx, ← hu]
  exact (comp12 x y u v).symm

lemma sq2_squarefree : ∀ c : ℕ, Squarefree c →
    (∀ p : ℕ, p.Prime → p ∣ c → (Nat.mod p 8) ≠ 5 ∧ (Nat.mod p 8) ≠ 7) →
    ∃ x y : ℤ, x ^ 2 + 2 * y ^ 2 = (c : ℤ) := by
  simp only [natRemainder_eq] at *
  intro c
  induction c using Nat.strong_induction_on with
  | _ c IH =>
    intro hsf hcond
    by_cases hc1 : c = 1
    · exact ⟨1, 0, by rw [hc1]; norm_num⟩
    · have hc0 : c ≠ 0 := by
        intro h0
        rw [h0] at hsf
        exact not_squarefree_zero hsf
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hc1
      obtain ⟨c', rfl⟩ := hpd
      have hc'0 : c' ≠ 0 := by
        intro h0
        exact hc0 (by rw [h0, Nat.mul_zero])
      have hp8 := hcond p hp (dvd_mul_right p c')
      have hsf' : Squarefree c' := Squarefree.squarefree_of_dvd (dvd_mul_left c' p) hsf
      have hlt : c' < p * c' := by
        have h2 := hp.two_le
        have h1 : 1 ≤ c' := by omega
        nlinarith
      have hrepc' := IH c' hlt hsf'
        (fun q hq hqd => hcond q hq (hqd.mul_left p))
      have hrepp : ∃ x y : ℤ, x ^ 2 + 2 * y ^ 2 = (p : ℤ) := by
        by_cases hp2 : p = 2
        · exact ⟨0, 1, by rw [hp2]; norm_num⟩
        · have hodd : (HMod.hMod p 2) = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
          exact prime_sq_add_two_sq p hp (by (simp only [natRemainder_eq] at * <;> omega))
      have := sq2_mul hrepp hrepc'
      rwa [show ((p : ℤ)) * (c' : ℤ) = ((p * c' : ℕ) : ℤ) by push_cast; ring] at this

theorem sq_add_two_sq_of_even_valuations (v : ℕ) (hv : v ≠ 0)
    (h : ∀ p : ℕ, p.Prime → (Nat.mod p 8) = 5 ∨ (Nat.mod p 8) = 7 → Even (multiplicity p v)) :
    ∃ x y : ℤ, x ^ 2 + 2 * y ^ 2 = (v : ℤ) := by
  simp only [natRemainder_eq] at *
  obtain ⟨c, k, hck, hsf⟩ := Nat.sq_mul_squarefree v
  have hk0 : k ≠ 0 := by
    intro h0
    rw [h0] at hck
    simp at hck
    exact hv hck.symm
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0] at hck
    simp at hck
    exact hv hck.symm
  have hcond : ∀ p : ℕ, p.Prime → p ∣ c → (HMod.hMod p 8) ≠ 5 ∧ (HMod.hMod p 8) ≠ 7 := by
    intro p hpp hpc
    haveI : Fact p.Prime := ⟨hpp⟩
    have key : ¬ ((HMod.hMod p 8) = 5 ∨ (HMod.hMod p 8) = 7) := by
      intro h8
      have heven := h p hpp h8
      obtain ⟨c', hc'⟩ := hpc
      have hc'ne : c' ≠ 0 := by
        rintro rfl
        rw [Nat.mul_zero] at hc'
        exact hc0 hc'
      have hpc' : ¬ p ∣ c' := by
        rintro ⟨w, hw⟩
        have hunit := Nat.isUnit_iff.mp (hsf p ⟨w, by rw [hc', hw]; ring⟩)
        have h2le := hpp.two_le
        omega
      have hval : multiplicity p v = 2 * multiplicity p k + 1 := by
        rw [← hck, hc']
        rw [show k ^ 2 * (p * c') = p * (c' * k ^ 2) by ring]
        rw [Nat.multiplicity_mul hpp.pos.ne'
            (Nat.mul_ne_zero hc'ne (pow_ne_zero 2 hk0)),
          Nat.multiplicity_self hpp.one_lt,
          Nat.multiplicity_mul hc'ne (pow_ne_zero 2 hk0),
          Nat.multiplicity_pow]
        have h0 : multiplicity p c' = 0 := multiplicity_eq_zero_of_not_dvd hpc'
        omega
      rw [hval] at heven
      obtain ⟨j, hj⟩ := heven
      omega
    exact ⟨fun h5 => key (Or.inl h5), fun h7 => key (Or.inr h7)⟩
  obtain ⟨x, y, hxy⟩ := sq2_squarefree c hsf hcond
  refine ⟨(k : ℤ) * x, (k : ℤ) * y, ?_⟩
  rw [← hck]
  push_cast
  linear_combination ((k : ℤ) ^ 2) * hxy

end Ternary125

namespace Ankeny125
open Ankeny

lemma gamma_five_half' :
    Real.Gamma ((3 : ℝ) / 2 + 1) = 3 / 4 * Real.sqrt Real.pi := by
  rw [Real.Gamma_add_one (by norm_num), show ((3 : ℝ) / 2) = 1 / 2 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  ring

open Ankeny Ternary125

def formR125 (m c B t x y z : ℤ) : ℤ := t * (c * x + B * y) + 2 * m * z

def formQ125I (m c B h' t x y z : ℤ) : ℤ :=
  5 * formR125 m c B t x y z ^ 2 + formPsi c B h' x y

def formQ125II (u c b h' t x y z : ℤ) : ℤ :=
  formR125 u c b t x y z ^ 2 + 5 * formPsi c b h' x y

theorem formQ125I_pos {m c B h' t : ℤ} (hc : 0 < c) (hm : 0 < m)
    (hch : c * h' = B ^ 2 + 40 * m) {x y z : ℤ}
    (hxyz : ¬(x = 0 ∧ y = 0 ∧ z = 0)) :
    0 < formQ125I m c B h' t x y z := by
  have h40 : (0 : ℤ) < 40 * m := by linarith
  by_cases hxy : x = 0 ∧ y = 0
  · obtain ⟨rfl, rfl⟩ := hxy
    have hz : z ≠ 0 := fun hz => hxyz ⟨rfl, rfl, hz⟩
    have hQ : formQ125I m c B h' t 0 0 z = 5 * (2 * m * z) ^ 2 := by
      unfold formQ125I formR125 formPsi
      ring
    rw [hQ]
    have hmz : 2 * m * z ≠ 0 := mul_ne_zero (by positivity) hz
    rcases lt_or_gt_of_ne hmz with h' | h' <;> nlinarith
  · have hxy' : x ≠ 0 ∨ y ≠ 0 := by tauto
    have h1 := formPsi_pos hc h40 hch hxy'
    have h2 := sq_nonneg (formR125 m c B t x y z)
    unfold formQ125I
    linarith

theorem formQ125II_pos {u c b h' t : ℤ} (hc : 0 < c) (hu : 0 < u)
    (hch : c * h' = b ^ 2 + 8 * u) {x y z : ℤ}
    (hxyz : ¬(x = 0 ∧ y = 0 ∧ z = 0)) :
    0 < formQ125II u c b h' t x y z := by
  have h8 : (0 : ℤ) < 8 * u := by linarith
  by_cases hxy : x = 0 ∧ y = 0
  · obtain ⟨rfl, rfl⟩ := hxy
    have hz : z ≠ 0 := fun hz => hxyz ⟨rfl, rfl, hz⟩
    have hQ : formQ125II u c b h' t 0 0 z = (2 * u * z) ^ 2 := by
      unfold formQ125II formR125 formPsi
      ring
    rw [hQ]
    have hmz : 2 * u * z ≠ 0 := mul_ne_zero (by positivity) hz
    rcases lt_or_gt_of_ne hmz with h' | h' <;> nlinarith
  · have hxy' : x ≠ 0 ∨ y ≠ 0 := by tauto
    have h1 := formPsi_pos hc h8 hch hxy'
    have h2 := sq_nonneg (formR125 u c b t x y z)
    unfold formQ125II
    linarith

theorem mu_dvd_formQ125I {m c B h' t : ℤ} (hch : c * h' = B ^ 2 + 40 * m)
    (hmt : 4 * m ∣ 5 * c * t ^ 2 + 1) (hcm : IsCoprime c (4 * m)) (x y z : ℤ) :
    4 * m ∣ formQ125I m c B h' t x y z := by
  obtain ⟨k, hk⟩ := hmt
  have hdvd : 4 * m ∣ c * formQ125I m c B h' t x y z := by
    refine ⟨k * (c * x + B * y) ^ 2 + 5 * c * t * (c * x + B * y) * z
      + 5 * c * m * z ^ 2 + 10 * y ^ 2, ?_⟩
    unfold formQ125I formR125 formPsi
    linear_combination ((c * x + B * y) ^ 2) * hk + y ^ 2 * hch
  exact hcm.symm.dvd_of_dvd_mul_left hdvd

theorem mu_dvd_formQ125II {u c b h' t : ℤ} (hch : c * h' = b ^ 2 + 8 * u)
    (hut : 4 * u ∣ c * t ^ 2 + 5) (hcu : IsCoprime c (4 * u)) (x y z : ℤ) :
    4 * u ∣ formQ125II u c b h' t x y z := by
  obtain ⟨k, hk⟩ := hut
  have hdvd : 4 * u ∣ c * formQ125II u c b h' t x y z := by
    refine ⟨k * (c * x + b * y) ^ 2 + c * t * (c * x + b * y) * z
      + c * u * z ^ 2 + 10 * y ^ 2, ?_⟩
    unfold formQ125II formR125 formPsi
    linear_combination ((c * x + b * y) ^ 2) * hk + 5 * y ^ 2 * hch
  exact hcu.symm.dvd_of_dvd_mul_left hdvd

theorem eq_mu_or_23 {μ v : ℤ} (hμ : 0 < μ) (hv : μ ∣ v)
    (h0 : 0 < v) (h2 : 4 * v < 15 * μ) : v = μ ∨ v = 2 * μ ∨ v = 3 * μ := by
  obtain ⟨k, rfl⟩ := hv
  have h1 : 1 ≤ k := by nlinarith
  have hk2 : k < 4 := by nlinarith
  interval_cases k
  · exact Or.inl (by ring)
  · exact Or.inr (Or.inl (by ring))
  · exact Or.inr (Or.inr (by ring))

lemma zmod5_sq (a : ZMod 5) : a ^ 2 ≠ 2 ∧ a ^ 2 ≠ 3 := by
  revert a; decide

theorem cQ125I_mod5 {m c B h' t : ℤ} (hch : c * h' = B ^ 2 + 40 * m) (x y z : ℤ) :
    c * formQ125I m c B h' t x y z
      = (c * x + B * y) ^ 2
        + 5 * (c * t ^ 2 * (c * x + B * y) ^ 2
          + 4 * c * t * (c * x + B * y) * m * z + 4 * c * m ^ 2 * z ^ 2
          + 8 * m * y ^ 2) := by
  unfold formQ125I formR125 formPsi
  linear_combination y ^ 2 * hch

theorem cQ125II_mod5 {u c b h' t : ℤ} (hch : c * h' = b ^ 2 + 8 * u) (x y z : ℤ) :
    c * formQ125II u c b h' t x y z
      = c * formR125 u c b t x y z ^ 2
        + 5 * ((c * x + b * y) ^ 2 + 8 * u * y ^ 2) := by
  unfold formQ125II formR125 formPsi
  linear_combination 5 * y ^ 2 * hch

theorem formQ125I_kill {m c B h' t : ℤ} (hch : c * h' = B ^ 2 + 40 * m)
    (hc5 : ((c * m : ℤ) : ZMod 5) = 1) (x y z : ℤ) :
    formQ125I m c B h' t x y z ≠ 8 * m ∧ formQ125I m c B h' t x y z ≠ 12 * m := by
  constructor <;> intro hQ <;>
  · have hkey := cQ125I_mod5 (t := t) hch x y z
    rw [hQ] at hkey
    have hcast := congrArg (fun w : ℤ => (w : ZMod 5)) hkey
    push_cast at hcast
    have h5 : (5 : ZMod 5) = 0 := by decide
    rw [h5, zero_mul, add_zero] at hcast
    push_cast at hc5
    first
      | (exact (zmod5_sq (((c : ℤ) : ZMod 5) * ((x : ℤ) : ZMod 5)
          + ((B : ℤ) : ZMod 5) * ((y : ℤ) : ZMod 5))).2
          (by linear_combination -hcast + 8 * hc5 + h5))
      | (exact (zmod5_sq (((c : ℤ) : ZMod 5) * ((x : ℤ) : ZMod 5)
          + ((B : ℤ) : ZMod 5) * ((y : ℤ) : ZMod 5))).1
          (by linear_combination -hcast + 12 * hc5 + 2 * h5))

theorem formQ125II_kill {u c b h' t : ℤ} (hch : c * h' = b ^ 2 + 8 * u)
    (hc0 : ((c : ℤ) : ZMod 5) ≠ 0)
    (hu5 : ((u : ℤ) : ZMod 5) = 1 ∨ ((u : ℤ) : ZMod 5) = 4) (x y z : ℤ) :
    formQ125II u c b h' t x y z ≠ 8 * u ∧ formQ125II u c b h' t x y z ≠ 12 * u := by
  have hbad : ∀ cc w v5 : ZMod 5, cc ≠ 0 → (v5 = 1 ∨ v5 = 4) →
      cc * (8 * v5) ≠ cc * w ^ 2 ∧ cc * (12 * v5) ≠ cc * w ^ 2 := by decide
  constructor <;> intro hQ <;>
  · have hkey := cQ125II_mod5 (t := t) hch x y z
    rw [hQ] at hkey
    have hcast := congrArg (fun w : ℤ => (w : ZMod 5)) hkey
    push_cast at hcast
    have h5 : (5 : ZMod 5) = 0 := by decide
    rw [h5, zero_mul, add_zero] at hcast
    first
      | (exact (hbad ((c : ℤ) : ZMod 5) ((formR125 u c b t x y z : ℤ) : ZMod 5)
          ((u : ℤ) : ZMod 5) hc0 hu5).1 (by push_cast; linear_combination hcast))
      | (exact (hbad ((c : ℤ) : ZMod 5) ((formR125 u c b t x y z : ℤ) : ZMod 5)
          ((u : ℤ) : ZMod 5) hc0 hu5).2 (by push_cast; linear_combination hcast))

theorem descent125I {m R X Y : ℤ} (hodd : (Int.emod m 2) = 1)
    (h : 5 * R ^ 2 + X ^ 2 + 2 * Y ^ 2 = 4 * m) :
    ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 5 * z ^ 2 = m := by
  simp only [intRemainder_eq] at *
  rcases Int.even_or_odd R with ⟨r, hR⟩ | ⟨r, hR⟩ <;>
    rcases Int.even_or_odd X with ⟨s, hX⟩ | ⟨s, hX⟩ <;>
      rcases Int.even_or_odd Y with ⟨w, hY⟩ | ⟨w, hY⟩
  ·
    refine ⟨s, w, r, ?_⟩
    have h4 : 4 * (s ^ 2 + 2 * w ^ 2 + 5 * r ^ 2) = 4 * m := by
      rw [hR, hX, hY] at h
      linear_combination h
    omega
  · exfalso
    rw [hR, hX, hY] at h
    have hexp : 5 * (r + r) ^ 2 + (s + s) ^ 2 + 2 * (2 * w + 1) ^ 2
        = 4 * (5 * r ^ 2 + s ^ 2 + 2 * w ^ 2 + 2 * w) + 2 := by ring
    omega
  · exfalso
    rw [hR, hX, hY] at h
    have hexp : 5 * (r + r) ^ 2 + (2 * s + 1) ^ 2 + 2 * (w + w) ^ 2
        = 4 * (5 * r ^ 2 + s ^ 2 + s + 2 * w ^ 2) + 1 := by ring
    omega
  · exfalso
    rw [hR, hX, hY] at h
    have hexp : 5 * (r + r) ^ 2 + (2 * s + 1) ^ 2 + 2 * (2 * w + 1) ^ 2
        = 4 * (5 * r ^ 2 + s ^ 2 + s + 2 * w ^ 2 + 2 * w) + 3 := by ring
    omega
  · exfalso
    rw [hR, hX, hY] at h
    have hexp : 5 * (2 * r + 1) ^ 2 + (s + s) ^ 2 + 2 * (w + w) ^ 2
        = 4 * (5 * r ^ 2 + 5 * r + s ^ 2 + 2 * w ^ 2 + 1) + 1 := by ring
    omega
  · exfalso
    rw [hR, hX, hY] at h
    have hexp : 5 * (2 * r + 1) ^ 2 + (s + s) ^ 2 + 2 * (2 * w + 1) ^ 2
        = 4 * (5 * r ^ 2 + 5 * r + s ^ 2 + 2 * w ^ 2 + 2 * w + 1) + 3 := by ring
    omega
  · exfalso
    rw [hR, hX, hY] at h
    have hexp : 5 * (2 * r + 1) ^ 2 + (2 * s + 1) ^ 2 + 2 * (w + w) ^ 2
        = 4 * (5 * r ^ 2 + 5 * r + s ^ 2 + s + 2 * w ^ 2 + 1) + 2 := by ring
    omega
  ·
    exfalso
    rw [hR, hX, hY] at h
    obtain ⟨e, he⟩ := Int.even_mul_succ_self r
    obtain ⟨f, hf⟩ := Int.even_mul_succ_self s
    obtain ⟨g, hg⟩ := Int.even_mul_succ_self w
    have hexp : 5 * (2 * r + 1) ^ 2 + (2 * s + 1) ^ 2 + 2 * (2 * w + 1) ^ 2
        = 8 * (5 * e + f + 2 * g + 1) := by
      linear_combination 20 * he + 4 * hf + 8 * hg
    omega

theorem descent125II {u R X Y : ℤ} (hodd : (Int.emod u 2) = 1)
    (h : R ^ 2 + 5 * X ^ 2 + 10 * Y ^ 2 = 4 * u) :
    ∃ x y z : ℤ, x ^ 2 + 5 * y ^ 2 + 10 * z ^ 2 = u := by
  simp only [intRemainder_eq] at *
  rcases Int.even_or_odd R with ⟨r, hR⟩ | ⟨r, hR⟩ <;>
    rcases Int.even_or_odd X with ⟨s, hX⟩ | ⟨s, hX⟩ <;>
      rcases Int.even_or_odd Y with ⟨w, hY⟩ | ⟨w, hY⟩
  · refine ⟨r, s, w, ?_⟩
    have h4 : 4 * (r ^ 2 + 5 * s ^ 2 + 10 * w ^ 2) = 4 * u := by
      rw [hR, hX, hY] at h
      linear_combination h
    omega
  · exfalso
    rw [hR, hX, hY] at h
    have hexp : (r + r) ^ 2 + 5 * (s + s) ^ 2 + 10 * (2 * w + 1) ^ 2
        = 4 * (r ^ 2 + 5 * s ^ 2 + 10 * w ^ 2 + 10 * w + 2) + 2 := by ring
    omega
  · exfalso
    rw [hR, hX, hY] at h
    have hexp : (r + r) ^ 2 + 5 * (2 * s + 1) ^ 2 + 10 * (w + w) ^ 2
        = 4 * (r ^ 2 + 5 * s ^ 2 + 5 * s + 10 * w ^ 2 + 1) + 1 := by ring
    omega
  · exfalso
    rw [hR, hX, hY] at h
    have hexp : (r + r) ^ 2 + 5 * (2 * s + 1) ^ 2 + 10 * (2 * w + 1) ^ 2
        = 4 * (r ^ 2 + 5 * s ^ 2 + 5 * s + 10 * w ^ 2 + 10 * w + 3) + 3 := by ring
    omega
  · exfalso
    rw [hR, hX, hY] at h
    have hexp : (2 * r + 1) ^ 2 + 5 * (s + s) ^ 2 + 10 * (w + w) ^ 2
        = 4 * (r ^ 2 + r + 5 * s ^ 2 + 10 * w ^ 2) + 1 := by ring
    omega
  · exfalso
    rw [hR, hX, hY] at h
    have hexp : (2 * r + 1) ^ 2 + 5 * (s + s) ^ 2 + 10 * (2 * w + 1) ^ 2
        = 4 * (r ^ 2 + r + 5 * s ^ 2 + 10 * w ^ 2 + 10 * w + 2) + 3 := by ring
    omega
  · exfalso
    rw [hR, hX, hY] at h
    have hexp : (2 * r + 1) ^ 2 + 5 * (2 * s + 1) ^ 2 + 10 * (w + w) ^ 2
        = 4 * (r ^ 2 + r + 5 * s ^ 2 + 5 * s + 10 * w ^ 2 + 1) + 2 := by ring
    omega
  ·
    exfalso
    rw [hR, hX, hY] at h
    obtain ⟨e, he⟩ := Int.even_mul_succ_self r
    obtain ⟨f, hf⟩ := Int.even_mul_succ_self s
    obtain ⟨g, hg⟩ := Int.even_mul_succ_self w
    have hexp : (2 * r + 1) ^ 2 + 5 * (2 * s + 1) ^ 2 + 10 * (2 * w + 1) ^ 2
        = 8 * (e + 5 * f + 10 * g + 2) := by
      linear_combination 4 * he + 20 * hf + 40 * hg
    omega

theorem core125I {m : ℕ} (hm : 0 < m) (hsf : Squarefree m) (hm5 : ¬ 5 ∣ m)
    {q : ℕ} (hq : q.Prime) (hq8 : (Nat.mod q 8) = 3)
    {c B h' t : ℤ} (hcq : c = (q : ℤ))
    (hch : c * h' = B ^ 2 + 40 * (m : ℤ))
    (hmt : 4 * (m : ℤ) ∣ 5 * c * t ^ 2 + 1)
    (hcm : IsCoprime c (4 * (m : ℤ)))
    (hc5 : ((c * (m : ℤ) : ℤ) : ZMod 5) = 1)
    {x y z : ℤ} (hne : ¬(x = 0 ∧ y = 0 ∧ z = 0))
    (hlt : 4 * formQ125I (m : ℤ) c B h' t x y z < 15 * (4 * (m : ℤ))) :
    ∃ R X Y : ℤ, 5 * R ^ 2 + X ^ 2 + 2 * Y ^ 2 = 4 * (m : ℤ) := by
  simp only [natRemainder_eq] at *
  have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hc : 0 < c := by
    rw [hcq]
    exact_mod_cast hq.pos
  have hμ : (0 : ℤ) < 4 * (m : ℤ) := by linarith
  have hQ4 : formQ125I (m : ℤ) c B h' t x y z = 4 * (m : ℤ) := by
    rcases eq_mu_or_23 hμ (mu_dvd_formQ125I hch hmt hcm x y z)
      (formQ125I_pos hc hmZ hch (t := t) hne) hlt with h | h | h
    · exact h
    · exact absurd (by linarith [h] : formQ125I (m : ℤ) c B h' t x y z = 8 * (m : ℤ))
        (formQ125I_kill hch hc5 x y z).1
    · exact absurd (by linarith [h] : formQ125I (m : ℤ) c B h' t x y z = 12 * (m : ℤ))
        (formQ125I_kill hch hc5 x y z).2
  set v : ℤ := formPsi c B h' x y with hvd
  set R₁ : ℤ := formR125 (m : ℤ) c B t x y z with hRd
  have hv : 5 * R₁ ^ 2 + v = 4 * (m : ℤ) := by rw [hRd, hvd]; exact hQ4
  have hcpsi : c * v = (c * x + B * y) ^ 2 + 40 * (m : ℤ) * y ^ 2 := by
    rw [hvd]; exact c_mul_formPsi hch x y
  have hv0 : 0 ≤ v := by
    rw [hvd]; exact formPsi_nonneg hc (by linarith) hch x y
  have hVv : ((v.toNat : ℕ) : ℤ) = v := Int.toNat_of_nonneg hv0
  by_cases hV0 : v.toNat = 0
  ·
    exfalso
    have hv00 : v = 0 := by omega
    rw [hv00] at hv
    have h5d : (5 : ℤ) ∣ 4 * (m : ℤ) := ⟨R₁ ^ 2, by linarith⟩
    have : (5 : ℤ) ∣ (m : ℤ) := by omega
    exact hm5 (by exact_mod_cast this)
  have h2sq : ∃ X Y : ℤ, X ^ 2 + 2 * Y ^ 2 = ((v.toNat : ℕ) : ℤ) := by
    refine sq_add_two_sq_of_even_valuations v.toNat hV0 ?_
    intro p hpp hp8
    haveI : Fact p.Prime := ⟨hpp⟩
    by_cases hpV : p ∣ v.toNat
    swap
    · rw [multiplicity_eq_zero_of_not_dvd hpV]
      exact Even.zero
    have hp2 : p ≠ 2 := by (simp only [natRemainder_eq] at * <;> omega)
    have hpq : p ≠ q := by
      intro h
      rw [h] at hp8
      (simp only [natRemainder_eq] at * <;> omega)
    have hppZ : Prime ((p : ℕ) : ℤ) := Nat.prime_iff_prime_int.mp hpp
    have hpvZ : ((p : ℕ) : ℤ) ∣ v := by
      have h := Int.natCast_dvd_natCast.mpr hpV
      rwa [hVv] at h
    have hpc : ¬ ((p : ℕ) : ℤ) ∣ c := by
      rw [hcq]
      intro hdvd
      have hq' : p ∣ q := by exact_mod_cast hdvd
      exact hpq ((Nat.prime_dvd_prime_iff_eq hpp hq).mp hq')
    have hp5 : p ≠ 5 := by
      intro rfl5
      subst rfl5
      have h5v : (5 : ℤ) ∣ v := by exact_mod_cast hpvZ
      have h5m : (5 : ℤ) ∣ 4 * (m : ℤ) := by
        have : (5 : ℤ) ∣ 5 * R₁ ^ 2 + v := dvd_add ⟨R₁ ^ 2, by ring⟩ h5v
        rwa [hv] at this
      have : (5 : ℤ) ∣ (m : ℤ) := by omega
      exact hm5 (by exact_mod_cast this)
    by_cases hpm : p ∣ m
    ·
      exfalso
      have hpmZ : ((p : ℕ) : ℤ) ∣ (m : ℤ) := Int.natCast_dvd_natCast.mpr hpm
      have hpR : ((p : ℕ) : ℤ) ∣ R₁ := by
        have hp5Z : ¬ ((p : ℕ) : ℤ) ∣ (5 : ℤ) := by
          intro hd
          have h5' : p ∣ 5 := by exact_mod_cast hd
          exact hp5 ((Nat.prime_dvd_prime_iff_eq hpp (by decide)).mp h5')
        have hd52 : ((p : ℕ) : ℤ) ∣ 5 * R₁ ^ 2 := by
          have hRe : 5 * R₁ ^ 2 = 4 * (m : ℤ) - v := by rw [← hv]; ring
          rw [hRe]
          exact dvd_sub (Dvd.dvd.mul_left hpmZ 4) hpvZ
        rcases hppZ.dvd_mul.mp hd52 with h5 | hR2
        · exact absurd h5 hp5Z
        · exact hppZ.dvd_of_dvd_pow (n := 2) hR2
      have hpA : ((p : ℕ) : ℤ) ∣ (c * x + B * y) := by
        refine hppZ.dvd_of_dvd_pow (n := 2) ?_
        have hAe : (c * x + B * y) ^ 2 = c * v - 40 * (m : ℤ) * y ^ 2 := by
          rw [hcpsi]; ring
        rw [hAe]
        exact dvd_sub (Dvd.dvd.mul_left hpvZ c)
          ((hpmZ.mul_left 40).mul_right (y ^ 2))
      obtain ⟨m₁, hm₁⟩ := hpm
      have hpm₁ : ¬ p ∣ m₁ := by
        rintro ⟨k, hk⟩
        have hu := Nat.isUnit_iff.mp (hsf p ⟨k, by rw [hm₁, hk]; ring⟩)
        have h2le := hpp.two_le
        omega
      obtain ⟨R', hR'⟩ := hpR
      obtain ⟨A', hA'⟩ := hpA
      have hmZcast : (m : ℤ) = ((p : ℕ) : ℤ) * ((m₁ : ℕ) : ℤ) := by
        exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) hm₁
      have hpne : ((p : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hpp.pos.ne'
      have hcancel : 4 * ((m₁ : ℕ) : ℤ) * (c - 10 * y ^ 2)
          = ((p : ℕ) : ℤ) * (5 * c * R' ^ 2 + A' ^ 2) := by
        refine mul_left_cancel₀ hpne ?_
        linear_combination (-c) * hv + hcpsi
          + (5 * c * (R₁ + ((p : ℕ) : ℤ) * R')) * hR'
          + ((c * x + B * y) + ((p : ℕ) : ℤ) * A') * hA'
          + (-(4 * c - 40 * y ^ 2)) * hmZcast
      have hdvd2 : ((p : ℕ) : ℤ) ∣ (c - 10 * y ^ 2) := by
        rcases hppZ.dvd_mul.mp ⟨5 * c * R' ^ 2 + A' ^ 2, hcancel⟩ with h | h
        · rcases hppZ.dvd_mul.mp h with h4 | hm₁'
          · exfalso
            have h4' : p ∣ 4 := by exact_mod_cast h4
            have h2' : p ∣ 2 := hpp.dvd_of_dvd_pow
              (n := 2) (by rwa [show (2 : ℕ) ^ 2 = 4 by norm_num])
            exact hp2 ((Nat.prime_dvd_prime_iff_eq hpp (by decide)).mp h2')
          · exact absurd (Int.natCast_dvd_natCast.mp hm₁') hpm₁
        · exact h
      have hsq10c : IsSquare ((10 * c : ℤ) : ZMod p) := by
        have h0 : ((c - 10 * y ^ 2 : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd2
        push_cast at h0 ⊢
        exact ⟨10 * ((y : ℤ) : ZMod p), by linear_combination 10 * h0⟩
      have hsqn5c : IsSquare ((-(5 * c) : ℤ) : ZMod p) := by
        have hpd : ((p : ℕ) : ℤ) ∣ 5 * c * t ^ 2 + 1 :=
          dvd_trans (Dvd.dvd.mul_left hpmZ 4) hmt
        have h0 : ((5 * c * t ^ 2 + 1 : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpd
        push_cast at h0 ⊢
        exact ⟨5 * ((c : ℤ) : ZMod p) * ((t : ℤ) : ZMod p),
          by linear_combination (-(5 : ZMod p) * ((c : ℤ) : ZMod p)) * h0⟩

      obtain ⟨r₁, hr₁⟩ := hsq10c
      obtain ⟨r₂, hr₂⟩ := hsqn5c
      have hc0p : ((c : ℤ) : ZMod p) ≠ 0 := by
        intro h0
        exact hpc ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp h0)
      have h5cne : ((5 * c : ℤ) : ZMod p) ≠ 0 := by
        push_cast
        intro h0
        rcases mul_eq_zero.mp h0 with h5' | hc'
        · have : ((5 : ℤ) : ZMod p) = 0 := by push_cast at h5' ⊢; exact h5'
          have hd : ((p : ℕ) : ℤ) ∣ 5 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp this
          have h5'' : p ∣ 5 := by exact_mod_cast hd
          exact hp5 ((Nat.prime_dvd_prime_iff_eq hpp (by decide)).mp h5'')
        · exact hc0p hc'
      have hsqneg2 : IsSquare (-2 : ZMod p) := by
        refine ⟨r₁ * r₂ * (((5 * c : ℤ) : ZMod p))⁻¹, ?_⟩
        have hinv := mul_inv_cancel₀ h5cne
        have hkey : (r₁ * r₂) ^ 2 = -2 * ((5 * c : ℤ) : ZMod p) ^ 2 := by
          have e1 : ((10 * c : ℤ) : ZMod p) * ((-(5 * c) : ℤ) : ZMod p)
              = -2 * ((5 * c : ℤ) : ZMod p) ^ 2 := by
            push_cast
            ring
          calc (r₁ * r₂) ^ 2 = (r₁ * r₁) * (r₂ * r₂) := by ring
            _ = ((10 * c : ℤ) : ZMod p) * ((-(5 * c) : ℤ) : ZMod p) := by
                rw [← hr₁, ← hr₂]
            _ = -2 * ((5 * c : ℤ) : ZMod p) ^ 2 := e1
        calc (-2 : ZMod p)
            = -2 * (((5 * c : ℤ) : ZMod p) * (((5 * c : ℤ) : ZMod p))⁻¹) ^ 2 := by
              rw [hinv]; ring
          _ = (r₁ * r₂) ^ 2 * ((((5 * c : ℤ) : ZMod p))⁻¹) ^ 2 := by
              rw [hkey]; ring
          _ = (r₁ * r₂ * (((5 * c : ℤ) : ZMod p))⁻¹)
              * (r₁ * r₂ * (((5 * c : ℤ) : ZMod p))⁻¹) := by ring
      have h813 := (ZMod.exists_sq_eq_neg_two_iff (p := p) hp2).mp hsqneg2
      (simp only [natRemainder_eq] at * <;> omega)
    ·
      have hns : ¬ IsSquare (-((40 * m : ℕ)) : ZMod p) := by
        intro hsq
        have hveq : ((v : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpvZ
        have hsqm : IsSquare (((20 * m : ℕ)) : ZMod p) := by
          have hcast := congrArg (fun w : ℤ => (w : ZMod p)) hv
          push_cast at hcast
          refine ⟨5 * ((R₁ : ℤ) : ZMod p), ?_⟩
          push_cast
          linear_combination -5 * hcast + 5 * hveq
        obtain ⟨r₁, hr₁⟩ := hsq
        obtain ⟨r₂, hr₂⟩ := hsqm
        have h20ne : (((20 * m : ℕ)) : ZMod p) ≠ 0 := by
          intro h0
          have hd : p ∣ 20 * m := (CharP.cast_eq_zero_iff (ZMod p) p _).mp h0
          rcases (Nat.Prime.dvd_mul hpp).mp hd with h20 | hm'
          · have h45 : p ∣ 4 * 5 := by rwa [show (4 * 5 : ℕ) = 20 by norm_num]
            rcases (Nat.Prime.dvd_mul hpp).mp h45 with h4 | h5
            · have h2' : p ∣ 2 := hpp.dvd_of_dvd_pow
                (n := 2) (by rwa [show (2 : ℕ) ^ 2 = 4 by norm_num])
              exact hp2 ((Nat.prime_dvd_prime_iff_eq hpp (by decide)).mp h2')
            · exact hp5 ((Nat.prime_dvd_prime_iff_eq hpp (by decide)).mp h5)
          · exact hpm hm'
        have hsqneg2 : IsSquare (-2 : ZMod p) := by
          refine ⟨r₁ * r₂ * ((((20 * m : ℕ)) : ZMod p))⁻¹, ?_⟩
          have hinv := mul_inv_cancel₀ h20ne
          have hkey : (r₁ * r₂) ^ 2 = -2 * (((20 * m : ℕ)) : ZMod p) ^ 2 := by
            have e1 : (-((40 * m : ℕ)) : ZMod p) * (((20 * m : ℕ)) : ZMod p)
                = -2 * (((20 * m : ℕ)) : ZMod p) ^ 2 := by
              push_cast
              ring
            calc (r₁ * r₂) ^ 2 = (r₁ * r₁) * (r₂ * r₂) := by ring
              _ = (-((40 * m : ℕ)) : ZMod p) * (((20 * m : ℕ)) : ZMod p) := by
                  rw [← hr₁, ← hr₂]
              _ = -2 * (((20 * m : ℕ)) : ZMod p) ^ 2 := e1
          calc (-2 : ZMod p)
              = -2 * ((((20 * m : ℕ)) : ZMod p) * ((((20 * m : ℕ)) : ZMod p))⁻¹) ^ 2 := by
                rw [hinv]; ring
            _ = (r₁ * r₂) ^ 2 * (((((20 * m : ℕ)) : ZMod p))⁻¹) ^ 2 := by
                rw [hkey]; ring
            _ = (r₁ * r₂ * ((((20 * m : ℕ)) : ZMod p))⁻¹)
                * (r₁ * r₂ * ((((20 * m : ℕ)) : ZMod p))⁻¹) := by ring
        have h813 := (ZMod.exists_sq_eq_neg_two_iff (p := p) hp2).mp hsqneg2
        (simp only [natRemainder_eq] at * <;> omega)
      have hcN : ((c.natAbs : ℕ) : ℤ) = c := Int.natAbs_of_nonneg hc.le
      have hEqN : c.natAbs * v.toNat
          = (c * x + B * y).natAbs ^ 2 + (40 * m) * y.natAbs ^ 2 := by
        have hcast : ((c.natAbs * v.toNat : ℕ) : ℤ)
            = (((c * x + B * y).natAbs ^ 2 + (40 * m) * y.natAbs ^ 2 : ℕ) : ℤ) := by
          push_cast
          rw [abs_of_nonneg hc.le, sq_abs, sq_abs, hVv]
          linarith [hcpsi]
        exact_mod_cast hcast
      have hcabs0 : c.natAbs ≠ 0 := by
        intro h0
        rw [Int.natAbs_eq_zero] at h0
        exact hc.ne' h0
      have hprod0 : c.natAbs * v.toNat ≠ 0 := Nat.mul_ne_zero hcabs0 hV0
      have heven := even_padicValNat_of_not_isSquare hns
        (c.natAbs * v.toNat) (c * x + B * y).natAbs y.natAbs hEqN hprod0
      have hpcabs : ¬ p ∣ c.natAbs := by
        intro hdvd
        exact hpc (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hdvd))
      rw [Nat.multiplicity_mul hcabs0 hV0,
        multiplicity_eq_zero_of_not_dvd hpcabs, zero_add] at heven
      exact heven
  obtain ⟨X, Y, hXY⟩ := h2sq
  refine ⟨R₁, X, Y, ?_⟩
  rw [hVv] at hXY
  linarith [hv, hXY]

lemma zmod5_no_neg8u : ∀ v5 : ZMod 5, (v5 = 1 ∨ v5 = 4) →
    ¬ IsSquare (-(8 * v5)) := by decide

theorem core125II {u : ℕ} (hu : 0 < u) (hsf : Squarefree u)
    (hu5 : (Nat.mod u 5) = 1 ∨ (Nat.mod u 5) = 4)
    {q : ℕ} (hq : q.Prime) (hq8 : (Nat.mod q 8) = 3)
    {c b h' t : ℤ} (hcq : c = (q : ℤ))
    (hch : c * h' = b ^ 2 + 8 * (u : ℤ))
    (hut : 4 * (u : ℤ) ∣ c * t ^ 2 + 5)
    (hcu : IsCoprime c (4 * (u : ℤ)))
    {x y z : ℤ} (hne : ¬(x = 0 ∧ y = 0 ∧ z = 0))
    (hlt : 4 * formQ125II (u : ℤ) c b h' t x y z < 15 * (4 * (u : ℤ))) :
    ∃ R X Y : ℤ, R ^ 2 + 5 * X ^ 2 + 10 * Y ^ 2 = 4 * (u : ℤ) := by
  simp only [natRemainder_eq] at *
  have huZ : (0 : ℤ) < (u : ℤ) := by exact_mod_cast hu
  have hc : 0 < c := by
    rw [hcq]
    exact_mod_cast hq.pos
  have hμ : (0 : ℤ) < 4 * (u : ℤ) := by linarith
  have hq5 : ¬ (5 : ℕ) ∣ q := by
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq (by decide) hq).mp hd
    omega
  have hc50 : ((c : ℤ) : ZMod 5) ≠ 0 := by
    rw [hcq]
    intro h0
    have hd : ((5 : ℕ) : ℤ) ∣ (q : ℤ) := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd (q : ℤ) 5).mp (by push_cast at h0 ⊢; exact h0)
      exact_mod_cast this
    exact hq5 (by exact_mod_cast hd)
  have hu5Z : ((u : ℤ) : ZMod 5) = 1 ∨ ((u : ℤ) : ZMod 5) = 4 := by
    rcases hu5 with h | h
    · left
      have h1 : ((u : ℕ) : ZMod 5) = (((HMod.hMod u 5) : ℕ) : ZMod 5) := (ZMod.natCast_mod u 5).symm
      rw [h] at h1
      push_cast at h1 ⊢
      rw [h1]
    · right
      have h1 : ((u : ℕ) : ZMod 5) = (((HMod.hMod u 5) : ℕ) : ZMod 5) := (ZMod.natCast_mod u 5).symm
      rw [h] at h1
      push_cast at h1 ⊢
      rw [h1]
  have hQ4 : formQ125II (u : ℤ) c b h' t x y z = 4 * (u : ℤ) := by
    rcases eq_mu_or_23 hμ (mu_dvd_formQ125II hch hut hcu x y z)
      (formQ125II_pos hc huZ hch (t := t) hne) hlt with h | h | h
    · exact h
    · exact absurd (by linarith [h] : formQ125II (u : ℤ) c b h' t x y z = 8 * (u : ℤ))
        (formQ125II_kill hch hc50 hu5Z x y z).1
    · exact absurd (by linarith [h] : formQ125II (u : ℤ) c b h' t x y z = 12 * (u : ℤ))
        (formQ125II_kill hch hc50 hu5Z x y z).2
  set v : ℤ := formPsi c b h' x y with hvd
  set R₁ : ℤ := formR125 (u : ℤ) c b t x y z with hRd
  have hv : R₁ ^ 2 + 5 * v = 4 * (u : ℤ) := by rw [hRd, hvd]; exact hQ4
  have hcpsi : c * v = (c * x + b * y) ^ 2 + 8 * (u : ℤ) * y ^ 2 := by
    rw [hvd]; exact c_mul_formPsi hch x y
  have hv0 : 0 ≤ v := by
    rw [hvd]; exact formPsi_nonneg hc (by linarith) hch x y
  have hVv : ((v.toNat : ℕ) : ℤ) = v := Int.toNat_of_nonneg hv0
  by_cases hV0 : v.toNat = 0
  ·

    have hv00 : v = 0 := by omega
    rw [hv00] at hv
    refine ⟨R₁, 0, 0, ?_⟩
    linarith [hv]
  have h2sq : ∃ X Y : ℤ, X ^ 2 + 2 * Y ^ 2 = ((v.toNat : ℕ) : ℤ) := by
    refine sq_add_two_sq_of_even_valuations v.toNat hV0 ?_
    intro p hpp hp8
    haveI : Fact p.Prime := ⟨hpp⟩
    by_cases hpV : p ∣ v.toNat
    swap
    · rw [multiplicity_eq_zero_of_not_dvd hpV]
      exact Even.zero
    have hp2 : p ≠ 2 := by (simp only [natRemainder_eq] at * <;> omega)
    have hpq : p ≠ q := by
      intro h
      rw [h] at hp8
      (simp only [natRemainder_eq] at * <;> omega)
    have hppZ : Prime ((p : ℕ) : ℤ) := Nat.prime_iff_prime_int.mp hpp
    have hpvZ : ((p : ℕ) : ℤ) ∣ v := by
      have h := Int.natCast_dvd_natCast.mpr hpV
      rwa [hVv] at h
    have hpc : ¬ ((p : ℕ) : ℤ) ∣ c := by
      rw [hcq]
      intro hdvd
      have hq' : p ∣ q := by exact_mod_cast hdvd
      exact hpq ((Nat.prime_dvd_prime_iff_eq hpp hq).mp hq')
    by_cases hpu : p ∣ u
    ·
      exfalso
      have hp5 : p ≠ 5 := by
        intro rfl5
        subst rfl5
        obtain ⟨w, hw⟩ := hpu
        omega
      have hpuZ : ((p : ℕ) : ℤ) ∣ (u : ℤ) := Int.natCast_dvd_natCast.mpr hpu
      have hpR : ((p : ℕ) : ℤ) ∣ R₁ := by
        refine hppZ.dvd_of_dvd_pow (n := 2) ?_
        have hRe : R₁ ^ 2 = 4 * (u : ℤ) - 5 * v := by rw [← hv]; ring
        rw [hRe]
        exact dvd_sub (Dvd.dvd.mul_left hpuZ 4) (Dvd.dvd.mul_left hpvZ 5)
      have hpA : ((p : ℕ) : ℤ) ∣ (c * x + b * y) := by
        refine hppZ.dvd_of_dvd_pow (n := 2) ?_
        have hAe : (c * x + b * y) ^ 2 = c * v - 8 * (u : ℤ) * y ^ 2 := by
          rw [hcpsi]; ring
        rw [hAe]
        exact dvd_sub (Dvd.dvd.mul_left hpvZ c)
          ((hpuZ.mul_left 8).mul_right (y ^ 2))
      obtain ⟨u₁, hu₁⟩ := hpu
      have hpu₁ : ¬ p ∣ u₁ := by
        rintro ⟨k, hk⟩
        have hun := Nat.isUnit_iff.mp (hsf p ⟨k, by rw [hu₁, hk]; ring⟩)
        have h2le := hpp.two_le
        omega
      obtain ⟨R', hR'⟩ := hpR
      obtain ⟨A', hA'⟩ := hpA
      have huZcast : (u : ℤ) = ((p : ℕ) : ℤ) * ((u₁ : ℕ) : ℤ) := by
        exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) hu₁
      have hpne : ((p : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hpp.pos.ne'
      have hcancel : 4 * ((u₁ : ℕ) : ℤ) * (c - 10 * y ^ 2)
          = ((p : ℕ) : ℤ) * (c * R' ^ 2 + 5 * A' ^ 2) := by
        refine mul_left_cancel₀ hpne ?_
        linear_combination (-c) * hv + 5 * hcpsi
          + (c * (R₁ + ((p : ℕ) : ℤ) * R')) * hR'
          + (5 * ((c * x + b * y) + ((p : ℕ) : ℤ) * A')) * hA'
          + (-(4 * c - 40 * y ^ 2)) * huZcast
      have hdvd2 : ((p : ℕ) : ℤ) ∣ (c - 10 * y ^ 2) := by
        rcases hppZ.dvd_mul.mp ⟨c * R' ^ 2 + 5 * A' ^ 2, hcancel⟩ with h | h
        · rcases hppZ.dvd_mul.mp h with h4 | hu₁'
          · exfalso
            have h4' : p ∣ 4 := by exact_mod_cast h4
            have h2' : p ∣ 2 := hpp.dvd_of_dvd_pow
              (n := 2) (by rwa [show (2 : ℕ) ^ 2 = 4 by norm_num])
            exact hp2 ((Nat.prime_dvd_prime_iff_eq hpp (by decide)).mp h2')
          · exact absurd (Int.natCast_dvd_natCast.mp hu₁') hpu₁
        · exact h
      have hsq10c : IsSquare ((10 * c : ℤ) : ZMod p) := by
        have h0 : ((c - 10 * y ^ 2 : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd2
        push_cast at h0 ⊢
        exact ⟨10 * ((y : ℤ) : ZMod p), by linear_combination 10 * h0⟩
      have hsqn5c : IsSquare ((-(5 * c) : ℤ) : ZMod p) := by
        have hpd : ((p : ℕ) : ℤ) ∣ c * t ^ 2 + 5 :=
          dvd_trans (Dvd.dvd.mul_left hpuZ 4) hut
        have h0 : ((c * t ^ 2 + 5 : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpd
        push_cast at h0 ⊢
        exact ⟨((c : ℤ) : ZMod p) * ((t : ℤ) : ZMod p),
          by linear_combination (-((c : ℤ) : ZMod p)) * h0⟩
      obtain ⟨r₁, hr₁⟩ := hsq10c
      obtain ⟨r₂, hr₂⟩ := hsqn5c
      have hc0p : ((c : ℤ) : ZMod p) ≠ 0 := by
        intro h0
        exact hpc ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp h0)
      have h5cne : ((5 * c : ℤ) : ZMod p) ≠ 0 := by
        push_cast
        intro h0
        rcases mul_eq_zero.mp h0 with h5' | hc'
        · have : ((5 : ℤ) : ZMod p) = 0 := by push_cast at h5' ⊢; exact h5'
          have hd : ((p : ℕ) : ℤ) ∣ 5 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp this
          have h5'' : p ∣ 5 := by exact_mod_cast hd
          exact hp5 ((Nat.prime_dvd_prime_iff_eq hpp (by decide)).mp h5'')
        · exact hc0p hc'
      have hsqneg2 : IsSquare (-2 : ZMod p) := by
        refine ⟨r₁ * r₂ * (((5 * c : ℤ) : ZMod p))⁻¹, ?_⟩
        have hinv := mul_inv_cancel₀ h5cne
        have hkey : (r₁ * r₂) ^ 2 = -2 * ((5 * c : ℤ) : ZMod p) ^ 2 := by
          have e1 : ((10 * c : ℤ) : ZMod p) * ((-(5 * c) : ℤ) : ZMod p)
              = -2 * ((5 * c : ℤ) : ZMod p) ^ 2 := by
            push_cast
            ring
          calc (r₁ * r₂) ^ 2 = (r₁ * r₁) * (r₂ * r₂) := by ring
            _ = ((10 * c : ℤ) : ZMod p) * ((-(5 * c) : ℤ) : ZMod p) := by
                rw [← hr₁, ← hr₂]
            _ = -2 * ((5 * c : ℤ) : ZMod p) ^ 2 := e1
        calc (-2 : ZMod p)
            = -2 * (((5 * c : ℤ) : ZMod p) * (((5 * c : ℤ) : ZMod p))⁻¹) ^ 2 := by
              rw [hinv]; ring
          _ = (r₁ * r₂) ^ 2 * ((((5 * c : ℤ) : ZMod p))⁻¹) ^ 2 := by
              rw [hkey]; ring
          _ = (r₁ * r₂ * (((5 * c : ℤ) : ZMod p))⁻¹)
              * (r₁ * r₂ * (((5 * c : ℤ) : ZMod p))⁻¹) := by ring
      have h813 := (ZMod.exists_sq_eq_neg_two_iff (p := p) hp2).mp hsqneg2
      (simp only [natRemainder_eq] at * <;> omega)
    ·
      have hns : ¬ IsSquare (-((8 * u : ℕ)) : ZMod p) := by
        by_cases hp5 : p = 5
        · subst hp5
          intro hsq
          refine zmod5_no_neg8u ((u : ℤ) : ZMod 5) hu5Z ?_
          have hrw : (-((8 * u : ℕ)) : ZMod 5) = -(8 * ((u : ℤ) : ZMod 5)) := by
            push_cast
            ring
          rwa [hrw] at hsq
        · intro hsq
          have hveq : ((v : ℤ) : ZMod p) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpvZ
          have hsqm : IsSquare (((4 * u : ℕ)) : ZMod p) := by
            have hcast := congrArg (fun w : ℤ => (w : ZMod p)) hv
            push_cast at hcast
            refine ⟨((R₁ : ℤ) : ZMod p), ?_⟩
            push_cast
            linear_combination -hcast + 5 * hveq
          obtain ⟨r₁, hr₁⟩ := hsq
          obtain ⟨r₂, hr₂⟩ := hsqm
          have h4une : (((4 * u : ℕ)) : ZMod p) ≠ 0 := by
            intro h0
            have hd : p ∣ 4 * u := (CharP.cast_eq_zero_iff (ZMod p) p _).mp h0
            rcases (Nat.Prime.dvd_mul hpp).mp hd with h4 | hu'
            · have h2' : p ∣ 2 := hpp.dvd_of_dvd_pow
                (n := 2) (by rwa [show (2 : ℕ) ^ 2 = 4 by norm_num])
              exact hp2 ((Nat.prime_dvd_prime_iff_eq hpp (by decide)).mp h2')
            · exact hpu hu'
          have hsqneg2 : IsSquare (-2 : ZMod p) := by
            refine ⟨r₁ * r₂ * ((((4 * u : ℕ)) : ZMod p))⁻¹, ?_⟩
            have hinv := mul_inv_cancel₀ h4une
            have hkey : (r₁ * r₂) ^ 2 = -2 * (((4 * u : ℕ)) : ZMod p) ^ 2 := by
              have e1 : (-((8 * u : ℕ)) : ZMod p) * (((4 * u : ℕ)) : ZMod p)
                  = -2 * (((4 * u : ℕ)) : ZMod p) ^ 2 := by
                push_cast
                ring
              calc (r₁ * r₂) ^ 2 = (r₁ * r₁) * (r₂ * r₂) := by ring
                _ = (-((8 * u : ℕ)) : ZMod p) * (((4 * u : ℕ)) : ZMod p) := by
                    rw [← hr₁, ← hr₂]
                _ = -2 * (((4 * u : ℕ)) : ZMod p) ^ 2 := e1
            calc (-2 : ZMod p)
                = -2 * ((((4 * u : ℕ)) : ZMod p) * ((((4 * u : ℕ)) : ZMod p))⁻¹) ^ 2 := by
                  rw [hinv]; ring
              _ = (r₁ * r₂) ^ 2 * (((((4 * u : ℕ)) : ZMod p))⁻¹) ^ 2 := by
                  rw [hkey]; ring
              _ = (r₁ * r₂ * ((((4 * u : ℕ)) : ZMod p))⁻¹)
                  * (r₁ * r₂ * ((((4 * u : ℕ)) : ZMod p))⁻¹) := by ring
          have h813 := (ZMod.exists_sq_eq_neg_two_iff (p := p) hp2).mp hsqneg2
          (simp only [natRemainder_eq] at * <;> omega)
      have hcN : ((c.natAbs : ℕ) : ℤ) = c := Int.natAbs_of_nonneg hc.le
      have hEqN : c.natAbs * v.toNat
          = (c * x + b * y).natAbs ^ 2 + (8 * u) * y.natAbs ^ 2 := by
        have hcast : ((c.natAbs * v.toNat : ℕ) : ℤ)
            = (((c * x + b * y).natAbs ^ 2 + (8 * u) * y.natAbs ^ 2 : ℕ) : ℤ) := by
          push_cast
          rw [abs_of_nonneg hc.le, sq_abs, sq_abs, hVv]
          linarith [hcpsi]
        exact_mod_cast hcast
      have hcabs0 : c.natAbs ≠ 0 := by
        intro h0
        rw [Int.natAbs_eq_zero] at h0
        exact hc.ne' h0
      have hprod0 : c.natAbs * v.toNat ≠ 0 := Nat.mul_ne_zero hcabs0 hV0
      have heven := even_padicValNat_of_not_isSquare hns
        (c.natAbs * v.toNat) (c * x + b * y).natAbs y.natAbs hEqN hprod0
      have hpcabs : ¬ p ∣ c.natAbs := by
        intro hdvd
        exact hpc (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hdvd))
      rw [Nat.multiplicity_mul hcabs0 hV0,
        multiplicity_eq_zero_of_not_dvd hpcabs, zero_add] at heven
      exact heven
  obtain ⟨X, Y, hXY⟩ := h2sq
  refine ⟨R₁, X, Y, ?_⟩
  rw [hVv] at hXY
  linarith [hv, hXY]

open scoped NumberTheorySymbols

theorem exists_prime_125I (m : ℕ) (hm : 0 < m) (hmodd : (Nat.mod m 2) = 1) (hm5 : ¬ 5 ∣ m) :
    ∃ q : ℕ, q.Prime ∧ 4 * m < q ∧ (Nat.mod q 8) = 3 ∧
      ((m : ℕ) : ℤ) ∣ 5 * (q : ℤ) + 1 ∧ ((q * m : ℕ) : ZMod 5) = 1 := by
  simp only [natRemainder_eq] at *
  haveI : NeZero m := ⟨by omega⟩
  haveI : NeZero (m * 5) := ⟨by positivity⟩
  haveI : NeZero (8 * (m * 5)) := ⟨by positivity⟩
  have hcopm5 : Nat.Coprime m 5 :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hm5).symm
  have hcop8 : Nat.Coprime 8 (m * 5) := by
    have h2 : Nat.Coprime 2 (m * 5) := by
      refine (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr ?_
      intro hd
      rcases (Nat.Prime.dvd_mul (by decide)).mp hd with h | h
      · omega
      · revert h; decide
    have h8 := h2.pow_left 3
    norm_num at h8
    exact h8
  have h5u : IsUnit ((5 : ℕ) : ZMod m) := by
    rw [ZMod.isUnit_iff_coprime]
    exact hcopm5.symm
  have hmu : IsUnit ((m : ℕ) : ZMod 5) := by
    rw [ZMod.isUnit_iff_coprime]
    exact hcopm5
  set wm : ZMod m := -(((5 : ℕ) : ZMod m))⁻¹ with hwm
  have hwmu : IsUnit wm := by
    rw [hwm]
    exact (IsUnit.of_mul_eq_one _ (ZMod.inv_mul_of_unit _ h5u)).neg
  set w5 : ZMod 5 := (((m : ℕ) : ZMod 5))⁻¹ with hw5
  have hw5u : IsUnit w5 := by
    rw [hw5]
    exact IsUnit.of_mul_eq_one _ (ZMod.inv_mul_of_unit _ hmu)
  have h8u3 : IsUnit ((3 : ℕ) : ZMod 8) := by
    refine ⟨⟨3, 3, by decide, by decide⟩, ?_⟩
    decide
  set e2 := ZMod.chineseRemainder hcopm5 with he2
  set e1 := ZMod.chineseRemainder hcop8 with he1
  set α : ZMod (8 * (m * 5)) := e1.symm (((3 : ℕ) : ZMod 8), e2.symm (wm, w5)) with hα
  have hunitα : IsUnit α := by
    refine IsUnit.map e1.symm ?_
    rw [Prod.isUnit_iff]
    refine ⟨h8u3, ?_⟩
    refine IsUnit.map e2.symm ?_
    rw [Prod.isUnit_iff]
    exact ⟨hwmu, hw5u⟩
  obtain ⟨q, hqgt, hqp, hqeq⟩ := Nat.forall_exists_prime_gt_and_eq_mod hunitα (4 * m)
  have hsplit1 : ((q : ZMod 8), (q : ZMod (m * 5)))
      = (((3 : ℕ) : ZMod 8), e2.symm (wm, w5)) := by
    have h1 : e1 ((q : ℕ) : ZMod (8 * (m * 5)))
        = (((3 : ℕ) : ZMod 8), e2.symm (wm, w5)) := by
      rw [hqeq, hα, RingEquiv.apply_symm_apply]
    rw [map_natCast] at h1
    rw [← h1, Prod.ext_iff]
    exact ⟨(Prod.fst_natCast q).symm, (Prod.snd_natCast q).symm⟩
  have hsplit2 : ((q : ZMod m), (q : ZMod 5)) = (wm, w5) := by
    have h2 : (q : ZMod (m * 5)) = e2.symm (wm, w5) :=
      (Prod.mk.injEq _ _ _ _).mp hsplit1 |>.2
    have h3 : e2 ((q : ℕ) : ZMod (m * 5)) = (wm, w5) := by
      rw [h2, RingEquiv.apply_symm_apply]
    rw [map_natCast] at h3
    rw [← h3, Prod.ext_iff]
    exact ⟨(Prod.fst_natCast q).symm, (Prod.snd_natCast q).symm⟩
  have hq8 : (HMod.hMod q 8) = 3 := by
    have h1 : (q : ZMod 8) = ((3 : ℕ) : ZMod 8) := (Prod.mk.injEq _ _ _ _).mp hsplit1 |>.1
    have h2 : (HMod.hMod q 8) = (HMod.hMod 3 8) := (ZMod.natCast_eq_natCast_iff' q 3 8).mp h1
    omega
  have hqm : ((m : ℕ) : ℤ) ∣ 5 * (q : ℤ) + 1 := by
    have h1 : (q : ZMod m) = wm := (Prod.mk.injEq _ _ _ _).mp hsplit2 |>.1
    have h2 : ((5 * (q : ℤ) + 1 : ℤ) : ZMod m) = 0 := by
      push_cast
      rw [h1, hwm]
      have hmul := ZMod.mul_inv_of_unit _ h5u
      push_cast at hmul
      ring_nf
      ring_nf at hmul
      linear_combination -hmul
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp h2
  have hq5 : ((q * m : ℕ) : ZMod 5) = 1 := by
    have h1 : (q : ZMod 5) = w5 := (Prod.mk.injEq _ _ _ _).mp hsplit2 |>.2
    push_cast
    rw [h1, hw5]
    exact ZMod.inv_mul_of_unit _ hmu
  exact ⟨q, hqp, hqgt, hq8, hqm, hq5⟩

theorem exists_prime_125II (u : ℕ) (hu : 0 < u) (huodd : (Nat.mod u 2) = 1) (hu5 : ¬ 5 ∣ u) :
    ∃ q : ℕ, q.Prime ∧ 4 * u < q ∧ (Nat.mod q 8) = 3 ∧
      ((u : ℕ) : ℤ) ∣ (q : ℤ) + 5 := by
  simp only [natRemainder_eq] at *
  haveI : NeZero u := ⟨by omega⟩
  haveI : NeZero (8 * u) := ⟨by positivity⟩
  have hcop8 : Nat.Coprime 8 u := by
    have h2 : Nat.Coprime 2 u :=
      (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr (by omega)
    have h8 := h2.pow_left 3
    norm_num at h8
    exact h8
  have h5unit : IsUnit ((5 : ℕ) : ZMod u) := by
    rw [ZMod.isUnit_iff_coprime]
    exact (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hu5
  set wu : ZMod u := -(((5 : ℕ) : ZMod u)) with hwu
  have hwuu : IsUnit wu := by
    rw [hwu]
    exact h5unit.neg
  have h8u3 : IsUnit ((3 : ℕ) : ZMod 8) := by
    refine ⟨⟨3, 3, by decide, by decide⟩, ?_⟩
    decide
  set e1 := ZMod.chineseRemainder hcop8 with he1
  set α : ZMod (8 * u) := e1.symm (((3 : ℕ) : ZMod 8), wu) with hα
  have hunitα : IsUnit α := by
    refine IsUnit.map e1.symm ?_
    rw [Prod.isUnit_iff]
    exact ⟨h8u3, hwuu⟩
  obtain ⟨q, hqgt, hqp, hqeq⟩ := Nat.forall_exists_prime_gt_and_eq_mod hunitα (4 * u)
  have hsplit : ((q : ZMod 8), (q : ZMod u)) = (((3 : ℕ) : ZMod 8), wu) := by
    have h1 : e1 ((q : ℕ) : ZMod (8 * u)) = (((3 : ℕ) : ZMod 8), wu) := by
      rw [hqeq, hα, RingEquiv.apply_symm_apply]
    rw [map_natCast] at h1
    rw [← h1, Prod.ext_iff]
    exact ⟨(Prod.fst_natCast q).symm, (Prod.snd_natCast q).symm⟩
  have hq8 : (HMod.hMod q 8) = 3 := by
    have h1 : (q : ZMod 8) = ((3 : ℕ) : ZMod 8) := (Prod.mk.injEq _ _ _ _).mp hsplit |>.1
    have h2 : (HMod.hMod q 8) = (HMod.hMod 3 8) := (ZMod.natCast_eq_natCast_iff' q 3 8).mp h1
    omega
  have hqu : ((u : ℕ) : ℤ) ∣ (q : ℤ) + 5 := by
    have h1 : (q : ZMod u) = wu := (Prod.mk.injEq _ _ _ _).mp hsplit |>.2
    have h2 : (((q : ℤ) + 5 : ℤ) : ZMod u) = 0 := by
      push_cast
      rw [h1, hwu]
      push_cast
      ring
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ u).mp h2
  exact ⟨q, hqp, hqgt, hq8, hqu⟩

theorem jacobi_chain_125I {m q : ℕ} (hm : 0 < m) (hmodd : (Nat.mod m 2) = 1) (hm5 : ¬ 5 ∣ m)
    (hq2 : (Nat.mod q 2) = 1) (hq8 : (Nat.mod q 8) = 3)
    (hdvdm : ((m : ℕ) : ℤ) ∣ 5 * (q : ℤ) + 1)
    (hq5 : ((q * m : ℕ) : ZMod 5) = 1) :
    J((-(40 * ((m : ℕ) : ℤ))) | q) = 1 := by
  simp only [natRemainder_eq] at *
  have hoddq : Odd q := Nat.odd_iff.mpr hq2
  have hoddm : Odd m := Nat.odd_iff.mpr hmodd
  have hq4 : (HMod.hMod q 4) = 3 := by omega
  have hg2q : Int.gcd (2 : ℤ) q = 1 := by
    have hc : Nat.Coprime 2 q := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr (by omega)
    simpa [Int.gcd] using hc
  have hg5m : Int.gcd (5 : ℤ) m = 1 := by
    have hc : Nat.Coprime 5 m := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hm5
    simpa [Int.gcd] using hc
  have hgm5 : Int.gcd ((m : ℕ) : ℤ) 5 = 1 := by
    have hc : Nat.Coprime m 5 :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hm5).symm
    simpa [Int.gcd] using hc
  have hsplit : J((-(40 * ((m : ℕ) : ℤ))) | q)
      = J((-1 : ℤ) | q) * (J((4 : ℤ) | q) * (J((2 : ℤ) | q)
          * (J((5 : ℤ) | q) * J(((m : ℕ) : ℤ) | q)))) := by
    rw [show (-(40 * ((m : ℕ) : ℤ))) = (-1) * (4 * (2 * (5 * ((m : ℕ) : ℤ)))) by ring,
      jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.mul_left]
  have e1 : J((-1 : ℤ) | q) = -1 := by
    rw [jacobiSym.at_neg_one hoddq, ZMod.χ₄_nat_eq_if_mod_four]
    simp [hq2, hq4]
  have e4 : J((4 : ℤ) | q) = 1 := by
    rw [show (4 : ℤ) = 2 ^ 2 by norm_num]
    exact jacobiSym.sq_one' hg2q
  have e2 : J((2 : ℤ) | q) = -1 := by
    rw [jacobiSym.at_two hoddq, ZMod.χ₈_nat_eq_if_mod_eight]
    simp [hq2, hq8]

  have e5 : J((5 : ℤ) | q) = J(((m : ℕ) : ℤ) | 5) := by
    have h5q : J(((5 : ℕ) : ℤ) | q) = J(((q : ℕ) : ℤ) | 5) :=
      jacobiSym.quadratic_reciprocity_one_mod_four (by norm_num) hoddq
    have hqm5 : (HMod.hMod ((q : ℤ) * (m : ℤ)) 5) = (HMod.hMod (1 : ℤ) 5) := by
      have h0 : (((q : ℤ) * (m : ℤ) - 1 : ℤ) : ZMod 5) = 0 := by
        push_cast
        push_cast at hq5
        linear_combination hq5
      have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp h0
      omega
    have hmul : J((((q : ℕ) : ℤ) * ((m : ℕ) : ℤ)) | 5) = 1 := by
      have := jacobiSym.mod_left' (b := 5) (a₁ := ((q : ℕ) : ℤ) * ((m : ℕ) : ℤ))
        (a₂ := 1) (by push_cast; omega)
      rw [this]
      exact jacobiSym.one_left 5
    have hprod : J(((q : ℕ) : ℤ) | 5) * J(((m : ℕ) : ℤ) | 5) = 1 := by
      rw [← jacobiSym.mul_left]
      exact hmul
    have hsq := jacobiSym.sq_one hgm5
    have : J(((q : ℕ) : ℤ) | 5) = J(((m : ℕ) : ℤ) | 5) := by
      calc J(((q : ℕ) : ℤ) | 5)
          = J(((q : ℕ) : ℤ) | 5) * (J(((m : ℕ) : ℤ) | 5) ^ 2) := by rw [hsq, mul_one]
        _ = (J(((q : ℕ) : ℤ) | 5) * J(((m : ℕ) : ℤ) | 5)) * J(((m : ℕ) : ℤ) | 5) := by
            ring
        _ = J(((m : ℕ) : ℤ) | 5) := by rw [hprod, one_mul]
    calc J((5 : ℤ) | q) = J(((5 : ℕ) : ℤ) | q) := by norm_num
      _ = J(((q : ℕ) : ℤ) | 5) := h5q
      _ = J(((m : ℕ) : ℤ) | 5) := this

  have hqm : J(((q : ℕ) : ℤ) | m) = J((5 : ℤ) | m) * J((-1 : ℤ) | m) := by
    have hmodeq : (5 * (q : ℤ)) ≡ (-1 : ℤ) [ZMOD (m : ℕ)] :=
      Int.ModEq.symm (Int.modEq_iff_dvd.mpr (by
        rw [show (5 * (q : ℤ)) - (-1) = 5 * (q : ℤ) + 1 by ring]
        exact hdvdm))
    have h1 : J((5 * (q : ℤ)) | m) = J((-1 : ℤ) | m) := jacobiSym.mod_left' hmodeq
    have h2 : J((5 : ℤ) | m) * J(((q : ℕ) : ℤ) | m) = J((-1 : ℤ) | m) := by
      rw [← jacobiSym.mul_left]
      exact h1
    have hsq := jacobiSym.sq_one hg5m
    calc J(((q : ℕ) : ℤ) | m)
        = J((5 : ℤ) | m) ^ 2 * J(((q : ℕ) : ℤ) | m) := by rw [hsq, one_mul]
      _ = J((5 : ℤ) | m) * (J((5 : ℤ) | m) * J(((q : ℕ) : ℤ) | m)) := by ring
      _ = J((5 : ℤ) | m) * J((-1 : ℤ) | m) := by rw [h2]
  have e5m : J((5 : ℤ) | m) = J(((m : ℕ) : ℤ) | 5) := by
    have h5m : J(((5 : ℕ) : ℤ) | m) = J(((m : ℕ) : ℤ) | 5) :=
      jacobiSym.quadratic_reciprocity_one_mod_four (by norm_num) hoddm
    calc J((5 : ℤ) | m) = J(((5 : ℕ) : ℤ) | m) := by norm_num
      _ = J(((m : ℕ) : ℤ) | 5) := h5m
  have hsqm5 := jacobiSym.sq_one hgm5
  rcases Nat.even_or_odd (m / 2) with h4 | h4
  ·
    have hm4 : (HMod.hMod m 4) = 1 := by
      rcases h4 with ⟨j, hj⟩
      omega
    have em : J(((m : ℕ) : ℤ) | q) = J(((q : ℕ) : ℤ) | m) :=
      jacobiSym.quadratic_reciprocity_one_mod_four hm4 hoddq
    have em1 : J((-1 : ℤ) | m) = 1 := by
      rw [jacobiSym.at_neg_one hoddm, ZMod.χ₄_nat_eq_if_mod_four]
      simp [hmodd, hm4]
    rw [hsplit, e1, e4, e2, e5, em, hqm, e5m, em1]
    first
      | linear_combination hsqm5
      | linear_combination -hsqm5
  ·
    have hm4 : (HMod.hMod m 4) = 3 := by
      rcases h4 with ⟨j, hj⟩
      omega
    have em : J(((m : ℕ) : ℤ) | q) = -J(((q : ℕ) : ℤ) | m) :=
      jacobiSym.quadratic_reciprocity_three_mod_four hm4 hq4
    have em1 : J((-1 : ℤ) | m) = -1 := by
      rw [jacobiSym.at_neg_one hoddm, ZMod.χ₄_nat_eq_if_mod_four]
      simp [hmodd, hm4]
    rw [hsplit, e1, e4, e2, e5, em, hqm, e5m, em1]
    first
      | linear_combination hsqm5
      | linear_combination -hsqm5

theorem jacobi_chain_125II {u q : ℕ} (hu : 0 < u) (huodd : (Nat.mod u 2) = 1)
    (hu5 : (Nat.mod u 5) = 1 ∨ (Nat.mod u 5) = 4)
    (hq2 : (Nat.mod q 2) = 1) (hq8 : (Nat.mod q 8) = 3)
    (hdvdu : ((u : ℕ) : ℤ) ∣ (q : ℤ) + 5) :
    J((-(8 * ((u : ℕ) : ℤ))) | q) = 1 := by
  simp only [natRemainder_eq] at *
  have hoddq : Odd q := Nat.odd_iff.mpr hq2
  have hoddu : Odd u := Nat.odd_iff.mpr huodd
  have hq4 : (HMod.hMod q 4) = 3 := by omega
  have hg2q : Int.gcd (2 : ℤ) q = 1 := by
    have hc : Nat.Coprime 2 q := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr (by omega)
    simpa [Int.gcd] using hc
  have hsplit : J((-(8 * ((u : ℕ) : ℤ))) | q)
      = J((-1 : ℤ) | q) * (J((4 : ℤ) | q) * (J((2 : ℤ) | q) * J(((u : ℕ) : ℤ) | q))) := by
    rw [show (-(8 * ((u : ℕ) : ℤ))) = (-1) * (4 * (2 * ((u : ℕ) : ℤ))) by ring,
      jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.mul_left]
  have e1 : J((-1 : ℤ) | q) = -1 := by
    rw [jacobiSym.at_neg_one hoddq, ZMod.χ₄_nat_eq_if_mod_four]
    simp [hq2, hq4]
  have e4 : J((4 : ℤ) | q) = 1 := by
    rw [show (4 : ℤ) = 2 ^ 2 by norm_num]
    exact jacobiSym.sq_one' hg2q
  have e2 : J((2 : ℤ) | q) = -1 := by
    rw [jacobiSym.at_two hoddq, ZMod.χ₈_nat_eq_if_mod_eight]
    simp [hq2, hq8]

  have hqu : J(((q : ℕ) : ℤ) | u) = J((-1 : ℤ) | u) * J((5 : ℤ) | u) := by
    have hmodeq : (((q : ℕ) : ℤ)) ≡ (-5 : ℤ) [ZMOD (u : ℕ)] :=
      Int.ModEq.symm (Int.modEq_iff_dvd.mpr (by
        rw [show ((q : ℕ) : ℤ) - (-5) = (q : ℤ) + 5 by ring]
        exact hdvdu))
    have h1 : J(((q : ℕ) : ℤ) | u) = J((-5 : ℤ) | u) := jacobiSym.mod_left' hmodeq
    rw [h1, show (-5 : ℤ) = (-1) * 5 by ring, jacobiSym.mul_left]
  have e5u : J((5 : ℤ) | u) = J(((u : ℕ) : ℤ) | 5) := by
    have h5u' : J(((5 : ℕ) : ℤ) | u) = J(((u : ℕ) : ℤ) | 5) :=
      jacobiSym.quadratic_reciprocity_one_mod_four (by norm_num) hoddu
    calc J((5 : ℤ) | u) = J(((5 : ℕ) : ℤ) | u) := by norm_num
      _ = J(((u : ℕ) : ℤ) | 5) := h5u'
  have eu5 : J(((u : ℕ) : ℤ) | 5) = 1 := by
    rcases hu5 with h | h
    · have hmod : (HMod.hMod ((u : ℕ) : ℤ) 5) = (HMod.hMod (1 : ℤ) 5) := by omega
      rw [jacobiSym.mod_left' hmod]
      exact jacobiSym.one_left 5
    · have hmod : (HMod.hMod ((u : ℕ) : ℤ) 5) = (HMod.hMod (4 : ℤ) 5) := by omega
      rw [jacobiSym.mod_left' hmod, show (4 : ℤ) = 2 ^ 2 by norm_num]
      exact jacobiSym.sq_one' (by simpa [Int.gcd] using
        (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr (by decide : ¬ (5:ℕ) ∣ 2)|>.symm)
  rcases Nat.even_or_odd (u / 2) with h4 | h4
  · have hu4 : (HMod.hMod u 4) = 1 := by
      rcases h4 with ⟨j, hj⟩
      omega
    have eu : J(((u : ℕ) : ℤ) | q) = J(((q : ℕ) : ℤ) | u) :=
      jacobiSym.quadratic_reciprocity_one_mod_four hu4 hoddq
    have eu1 : J((-1 : ℤ) | u) = 1 := by
      rw [jacobiSym.at_neg_one hoddu, ZMod.χ₄_nat_eq_if_mod_four]
      simp [huodd, hu4]
    rw [hsplit, e1, e4, e2, eu, hqu, eu1, e5u, eu5]
    ring
  · have hu4 : (HMod.hMod u 4) = 3 := by
      rcases h4 with ⟨j, hj⟩
      omega
    have eu : J(((u : ℕ) : ℤ) | q) = -J(((q : ℕ) : ℤ) | u) :=
      jacobiSym.quadratic_reciprocity_three_mod_four hu4 hq4
    have eu1 : J((-1 : ℤ) | u) = -1 := by
      rw [jacobiSym.at_neg_one hoddu, ZMod.χ₄_nat_eq_if_mod_four]
      simp [huodd, hu4]
    rw [hsplit, e1, e4, e2, eu, hqu, eu1, e5u, eu5]
    ring

lemma sqrt_two_lt : Real.sqrt 2 < 1.41422 := by
  rw [show (1.41422 : ℝ) = Real.sqrt (1.41422 ^ 2) from
    (Real.sqrt_sq (by norm_num)).symm]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

lemma sqrt_fifteen_gt : (3.8729 : ℝ) < Real.sqrt 15 := by
  rw [show (3.8729 : ℝ) = Real.sqrt (3.8729 ^ 2) from
    (Real.sqrt_sq (by norm_num)).symm]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

lemma volume_const_125 {x : ℝ} (hx : 0 < x) :
    8 * (20 * Real.sqrt 2 * (x * Real.sqrt x))
      < Real.sqrt (15 * x) ^ 3
        * (Real.sqrt Real.pi ^ 3 / Real.Gamma ((3 : ℝ) / 2 + 1)) := by
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hs15 : 0 < Real.sqrt 15 := Real.sqrt_pos.mpr (by norm_num)
  have hsπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have h15x : Real.sqrt (15 * x) = Real.sqrt 15 * Real.sqrt x :=
    Real.sqrt_mul (by norm_num) x
  have hxx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  have h1515 : Real.sqrt 15 * Real.sqrt 15 = 15 := Real.mul_self_sqrt (by norm_num)
  have hππ : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  have hπ3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h2lt := sqrt_two_lt
  have h15gt := sqrt_fifteen_gt
  have hs2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hgam : Real.sqrt Real.pi ^ 3 / (3 / 4 * Real.sqrt Real.pi)
      = 4 / 3 * Real.pi := by
    rw [div_eq_iff (by positivity)]
    linear_combination Real.sqrt Real.pi * hππ
  have hcube : (Real.sqrt 15 * Real.sqrt x) ^ 3
      = 15 * Real.sqrt 15 * (x * Real.sqrt x) := by
    linear_combination (Real.sqrt 15 * Real.sqrt x ^ 3) * h1515
      + (15 * Real.sqrt 15 * Real.sqrt x) * hxx
  rw [gamma_five_half', h15x, hgam, hcube,
    show 15 * Real.sqrt 15 * (x * Real.sqrt x) * (4 / 3 * Real.pi)
      = 15 * Real.sqrt 15 * (4 / 3 * Real.pi) * (x * Real.sqrt x) by ring,
    show (8 : ℝ) * (20 * Real.sqrt 2 * (x * Real.sqrt x))
      = 160 * Real.sqrt 2 * (x * Real.sqrt x) by ring]
  refine mul_lt_mul_of_pos_right ?_ (mul_pos hx hsx)
  nlinarith [hπ3, h15gt, h2lt, hs15, hs2pos]

private noncomputable def matM125I (m c B t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.sqrt 5 * (t * c), Real.sqrt 5 * (t * B), Real.sqrt 5 * (2 * m);
     Real.sqrt c, B / Real.sqrt c, 0;
     0, Real.sqrt (40 * m / c), 0]

lemma matM125I_entries (m c B t : ℝ) (w : Fin 3 → ℝ) :
    (matM125I m c B t).mulVec w 0
        = Real.sqrt 5 * (t * c) * w 0 + Real.sqrt 5 * (t * B) * w 1
          + Real.sqrt 5 * (2 * m) * w 2
    ∧ (matM125I m c B t).mulVec w 1
        = Real.sqrt c * w 0 + B / Real.sqrt c * w 1
    ∧ (matM125I m c B t).mulVec w 2 = Real.sqrt (40 * m / c) * w 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [matM125I, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

lemma matM125I_det {m c B t : ℝ} (hc : 0 < c) :
    (matM125I m c B t).det = 20 * Real.sqrt 2 * (m * Real.sqrt m) := by
  have h1 : Real.sqrt c * Real.sqrt (40 * m / c) = Real.sqrt (40 * m) := by
    rw [← Real.sqrt_mul hc.le, mul_div_cancel₀ _ hc.ne']
  have h2 : Real.sqrt 5 * Real.sqrt (40 * m) = 10 * Real.sqrt 2 * Real.sqrt m := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 5),
      show (5 : ℝ) * (40 * m) = 200 * m by ring,
      Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 200),
      show (200 : ℝ) = 2 * 10 ^ 2 by norm_num,
      Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
      Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 10)]
    ring
  rw [matM125I, Matrix.det_fin_three]
  simp only [Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_fin_const,
    Matrix.cons_val_fin_one, Matrix.of_apply]
  linear_combination (Real.sqrt 5 * 2 * m) * h1 + (2 * m) * h2

lemma matM125I_normsq {m c B h' t : ℝ} (hm : 0 < m) (hc : 0 < c)
    (hch : c * h' = B ^ 2 + 40 * m) (w : Fin 3 → ℝ) :
    ((matM125I m c B t).mulVec w 0) ^ 2 + ((matM125I m c B t).mulVec w 1) ^ 2
      + ((matM125I m c B t).mulVec w 2) ^ 2
      = 5 * (t * (c * w 0 + B * w 1) + 2 * m * w 2) ^ 2
        + (c * w 0 ^ 2 + 2 * B * w 0 * w 1 + h' * w 1 ^ 2) := by
  obtain ⟨e0, e1, e2⟩ := matM125I_entries m c B t w
  rw [e0, e1, e2]
  set sc : ℝ := Real.sqrt c with hscdef
  set s5 : ℝ := Real.sqrt 5 with hs5def
  set u : ℝ := Real.sqrt (40 * m / c) with hudef
  have hscpos : 0 < sc := Real.sqrt_pos.mpr hc
  have hscne : sc ≠ 0 := hscpos.ne'
  have hsc : sc * sc = c := Real.mul_self_sqrt hc.le
  have hs5 : s5 * s5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hu : u * u * c = 40 * m := by
    rw [hudef, Real.mul_self_sqrt (by positivity)]
    exact div_mul_cancel₀ _ hc.ne'
  have hbs : B / sc = B * sc / c := by
    rw [div_eq_div_iff hscne hc.ne']
    linear_combination (-B) * hsc
  rw [hbs]
  field_simp
  ring_nf
  linear_combination (w 1 ^ 2 * c) * hu + ((c * w 0 + B * w 1) ^ 2) * hsc
    + (-(c * w 1 ^ 2)) * hch
    + ((t * (c * w 0 + B * w 1) + 2 * m * w 2) ^ 2 * c ^ 2) * hs5

private noncomputable def matM125II (u c b t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![t * c, t * b, 2 * u;
     Real.sqrt (5 * c), Real.sqrt 5 * b / Real.sqrt c, 0;
     0, Real.sqrt (40 * u / c), 0]

lemma matM125II_entries (u c b t : ℝ) (w : Fin 3 → ℝ) :
    (matM125II u c b t).mulVec w 0 = t * c * w 0 + t * b * w 1 + 2 * u * w 2
    ∧ (matM125II u c b t).mulVec w 1
        = Real.sqrt (5 * c) * w 0 + Real.sqrt 5 * b / Real.sqrt c * w 1
    ∧ (matM125II u c b t).mulVec w 2 = Real.sqrt (40 * u / c) * w 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [matM125II, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

lemma matM125II_det {u c b t : ℝ} (hc : 0 < c) :
    (matM125II u c b t).det = 20 * Real.sqrt 2 * (u * Real.sqrt u) := by
  have h1 : Real.sqrt (5 * c) * Real.sqrt (40 * u / c)
      = 10 * Real.sqrt 2 * Real.sqrt u := by
    rw [← Real.sqrt_mul (by positivity : (0:ℝ) ≤ 5 * c),
      show (5 * c) * (40 * u / c) = 200 * u * (c / c) by ring,
      div_self hc.ne', mul_one,
      Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 200),
      show (200 : ℝ) = 2 * 10 ^ 2 by norm_num,
      Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
      Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 10)]
    ring
  rw [matM125II, Matrix.det_fin_three]
  simp only [Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_fin_const,
    Matrix.cons_val_fin_one, Matrix.of_apply]
  linear_combination (2 * u) * h1

lemma matM125II_normsq {u c b h' t : ℝ} (hu : 0 < u) (hc : 0 < c)
    (hch : c * h' = b ^ 2 + 8 * u) (w : Fin 3 → ℝ) :
    ((matM125II u c b t).mulVec w 0) ^ 2 + ((matM125II u c b t).mulVec w 1) ^ 2
      + ((matM125II u c b t).mulVec w 2) ^ 2
      = (t * (c * w 0 + b * w 1) + 2 * u * w 2) ^ 2
        + 5 * (c * w 0 ^ 2 + 2 * b * w 0 * w 1 + h' * w 1 ^ 2) := by
  obtain ⟨e0, e1, e2⟩ := matM125II_entries u c b t w
  rw [e0, e1, e2]
  set sc : ℝ := Real.sqrt c with hscdef
  set s5 : ℝ := Real.sqrt 5 with hs5def
  set s5c : ℝ := Real.sqrt (5 * c) with hs5cdef
  set v : ℝ := Real.sqrt (40 * u / c) with hvdef
  have hscpos : 0 < sc := Real.sqrt_pos.mpr hc
  have hscne : sc ≠ 0 := hscpos.ne'
  have hsc : sc * sc = c := Real.mul_self_sqrt hc.le
  have hs5 : s5 * s5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hs5c : s5c = s5 * sc := by
    rw [hs5cdef, hs5def, hscdef, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 5)]
  have hv : v * v * c = 40 * u := by
    rw [hvdef, Real.mul_self_sqrt (by positivity)]
    exact div_mul_cancel₀ _ hc.ne'
  have hbs : s5 * b / sc = s5 * b * sc / c := by
    rw [div_eq_div_iff hscne hc.ne']
    linear_combination (-(s5 * b)) * hsc
  rw [hs5c, hbs]
  field_simp
  ring_nf
  linear_combination (w 1 ^ 2 * c) * hv
    + ((c * w 0 + b * w 1) ^ 2 * c) * hs5
    + ((c * w 0 + b * w 1) ^ 2 * s5 * s5) * hsc
    + (-(5 * c * w 1 ^ 2)) * hch

open MeasureTheory in
theorem exists_point_125I_real {m c B h' t : ℝ} (hm : 0 < m) (hc : 0 < c)
    (hch : c * h' = B ^ 2 + 40 * m) :
    ∃ n : Fin 3 → ℤ, ¬(n 0 = 0 ∧ n 1 = 0 ∧ n 2 = 0) ∧
      5 * (t * (c * (n 0 : ℝ) + B * (n 1 : ℝ)) + 2 * m * (n 2 : ℝ)) ^ 2
        + (c * (n 0 : ℝ) ^ 2 + 2 * B * (n 0 : ℝ) * (n 1 : ℝ)
            + h' * (n 1 : ℝ) ^ 2) < 15 * m := by
  have hdet : LinearMap.det (Matrix.toLin' (matM125I m c B t))
      = 20 * Real.sqrt 2 * (m * Real.sqrt m) := by
    rw [LinearMap.det_toLin']
    exact matM125I_det hc
  have hdetpos : (0 : ℝ) < 20 * Real.sqrt 2 * (m * Real.sqrt m) := by
    have h1 := Real.sqrt_pos.mpr hm
    have h2 : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    positivity
  obtain ⟨v, hv0, hvlt⟩ := exists_int_point_of_det (M := matM125I m c B t)
    (lam := 15 * m) (by linarith)
    (by rw [hdet]; exact hdetpos.ne')
    (by rw [hdet, abs_of_pos hdetpos]
        have := volume_const_125 hm
        linarith)
  refine ⟨v, hv0, ?_⟩
  have := hvlt
  rwa [matM125I_normsq hm hc hch] at this

open MeasureTheory in
theorem exists_point_125II_real {u c b h' t : ℝ} (hu : 0 < u) (hc : 0 < c)
    (hch : c * h' = b ^ 2 + 8 * u) :
    ∃ n : Fin 3 → ℤ, ¬(n 0 = 0 ∧ n 1 = 0 ∧ n 2 = 0) ∧
      (t * (c * (n 0 : ℝ) + b * (n 1 : ℝ)) + 2 * u * (n 2 : ℝ)) ^ 2
        + 5 * (c * (n 0 : ℝ) ^ 2 + 2 * b * (n 0 : ℝ) * (n 1 : ℝ)
            + h' * (n 1 : ℝ) ^ 2) < 15 * u := by
  have hdet : LinearMap.det (Matrix.toLin' (matM125II u c b t))
      = 20 * Real.sqrt 2 * (u * Real.sqrt u) := by
    rw [LinearMap.det_toLin']
    exact matM125II_det hc
  have hdetpos : (0 : ℝ) < 20 * Real.sqrt 2 * (u * Real.sqrt u) := by
    have h1 := Real.sqrt_pos.mpr hu
    have h2 : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    positivity
  obtain ⟨v, hv0, hvlt⟩ := exists_int_point_of_det (M := matM125II u c b t)
    (lam := 15 * u) (by linarith)
    (by rw [hdet]; exact hdetpos.ne')
    (by rw [hdet, abs_of_pos hdetpos]
        have := volume_const_125 hu
        linarith)
  refine ⟨v, hv0, ?_⟩
  have := hvlt
  rwa [matM125II_normsq hu hc hch] at this

theorem exists_point_125I {m : ℕ} (hm : 0 < m) {c B h' t : ℤ} (hc : 0 < c)
    (hch : c * h' = B ^ 2 + 40 * (m : ℤ)) :
    ∃ x y z : ℤ, ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧
      4 * formQ125I (m : ℤ) c B h' t x y z < 15 * (4 * (m : ℤ)) := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hchR : (c : ℝ) * (h' : ℝ) = (B : ℝ) ^ 2 + 40 * (m : ℝ) := by exact_mod_cast hch
  obtain ⟨n, hn0, hnlt⟩ := exists_point_125I_real (t := (t : ℝ)) hmR hcR hchR
  refine ⟨n 0, n 1, n 2, hn0, ?_⟩
  have hcast : ((formQ125I (m : ℤ) c B h' t (n 0) (n 1) (n 2) : ℤ) : ℝ)
      < ((15 * (m : ℤ) : ℤ) : ℝ) := by
    unfold formQ125I formR125 formPsi
    push_cast
    ring_nf
    ring_nf at hnlt
    linarith
  have hZ : formQ125I (m : ℤ) c B h' t (n 0) (n 1) (n 2) < 15 * (m : ℤ) := by
    exact_mod_cast hcast
  linarith

theorem exists_point_125II {u : ℕ} (hu : 0 < u) {c b h' t : ℤ} (hc : 0 < c)
    (hch : c * h' = b ^ 2 + 8 * (u : ℤ)) :
    ∃ x y z : ℤ, ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧
      4 * formQ125II (u : ℤ) c b h' t x y z < 15 * (4 * (u : ℤ)) := by
  have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hchR : (c : ℝ) * (h' : ℝ) = (b : ℝ) ^ 2 + 8 * (u : ℝ) := by exact_mod_cast hch
  obtain ⟨n, hn0, hnlt⟩ := exists_point_125II_real (t := (t : ℝ)) huR hcR hchR
  refine ⟨n 0, n 1, n 2, hn0, ?_⟩
  have hcast : ((formQ125II (u : ℤ) c b h' t (n 0) (n 1) (n 2) : ℤ) : ℝ)
      < ((15 * (u : ℤ) : ℤ) : ℝ) := by
    unfold formQ125II formR125 formPsi
    push_cast
    ring_nf
    ring_nf at hnlt
    linarith
  have hZ : formQ125II (u : ℤ) c b h' t (n 0) (n 1) (n 2) < 15 * (u : ℤ) := by
    exact_mod_cast hcast
  linarith

theorem exists_data_125I (m : ℕ) (hm : 0 < m) (hmodd : (Nat.mod m 2) = 1)
    (hm5 : ¬ 5 ∣ m) (hsf : Squarefree m) :
    ∃ (q : ℕ) (B h' : ℤ), q.Prime ∧ (Nat.mod q 8) = 3 ∧
      ((q : ℤ)) * h' = B ^ 2 + 40 * (m : ℤ) ∧
      (4 * (m : ℤ) ∣ 5 * (q : ℤ) * 1 ^ 2 + 1) ∧
      IsCoprime ((q : ℤ) : ℤ) (4 * (m : ℤ)) ∧
      (((q : ℤ) * (m : ℤ) : ℤ) : ZMod 5) = 1 := by
  simp only [natRemainder_eq] at *
  obtain ⟨q, hqp, hqgt, hq8, hqm, hq5⟩ := exists_prime_125I m hm hmodd hm5
  haveI : Fact q.Prime := ⟨hqp⟩
  have hq2 : (HMod.hMod q 2) = 1 := by (simp only [natRemainder_eq] at * <;> omega)
  have hdvd4 : (4 : ℤ) ∣ 5 * (q : ℤ) + 1 := by (simp only [natRemainder_eq] at * <;> omega)
  have hcop4m : IsCoprime (4 : ℤ) ((m : ℕ) : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one,
      show (4 : ℤ) = ((4 : ℕ) : ℤ) by norm_num, Int.gcd_natCast_natCast]
    have h2 : Nat.Coprime 2 m := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr (by omega)
    have h4 := h2.pow_left 2
    norm_num at h4
    exact h4
  have hdvd4m : 4 * (m : ℤ) ∣ 5 * (q : ℤ) + 1 := hcop4m.mul_dvd hdvd4 hqm
  have hJ := jacobi_chain_125I hm hmodd hm5 hq2 hq8 hqm hq5
  have hsq : IsSquare ((-(40 * ((m : ℕ) : ℤ)) : ℤ) : ZMod q) :=
    ZMod.isSquare_of_jacobiSym_eq_one hJ
  obtain ⟨r, hr⟩ := hsq
  have hb₀ : (q : ℤ) ∣ ((r.val : ℤ)) ^ 2 + 40 * (m : ℤ) := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp ?_
    push_cast at hr ⊢
    rw [ZMod.natCast_val, ZMod.cast_id]
    linear_combination -hr
  obtain ⟨h', hh'⟩ := hb₀
  have hcop : Nat.Coprime q (4 * m) := by
    have hd1 : (Nat.gcd q (4 * m) : ℤ) ∣ 5 * (q : ℤ) + 1 :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right q (4 * m)))
        (by exact_mod_cast hdvd4m)
    have hd2 : (Nat.gcd q (4 * m) : ℤ) ∣ 5 * (q : ℤ) :=
      Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left q (4 * m))) 5
    have hd3 : (Nat.gcd q (4 * m) : ℤ) ∣ 1 := by
      have hsub := dvd_sub hd1 hd2
      simpa using hsub
    have hd4 : (Nat.gcd q (4 * m) : ℤ) = 1 :=
      Int.eq_one_of_dvd_one (by positivity) hd3
    exact_mod_cast hd4
  have hcm : IsCoprime ((q : ℤ) : ℤ) (4 * (m : ℤ)) := by
    rw [Int.isCoprime_iff_gcd_eq_one,
      show (4 * (m : ℤ)) = ((4 * m : ℕ) : ℤ) by push_cast; ring,
      Int.gcd_natCast_natCast]
    exact hcop
  refine ⟨q, (r.val : ℤ), h', hqp, hq8, by linarith [hh'], ?_, hcm, ?_⟩
  · rw [one_pow, mul_one]
    have hcast : 4 * (m : ℤ) = ((4 * m : ℕ) : ℤ) := by push_cast; ring
    exact hdvd4m
  · push_cast
    push_cast at hq5
    linear_combination hq5

theorem exists_data_125II (u : ℕ) (hu : 0 < u) (huodd : (Nat.mod u 2) = 1)
    (hu5mod : (Nat.mod u 5) = 1 ∨ (Nat.mod u 5) = 4) :
    ∃ (q : ℕ) (b h' : ℤ), q.Prime ∧ (Nat.mod q 8) = 3 ∧
      ((q : ℤ)) * h' = b ^ 2 + 8 * (u : ℤ) ∧
      (4 * (u : ℤ) ∣ (q : ℤ) * 1 ^ 2 + 5) ∧
      IsCoprime ((q : ℤ) : ℤ) (4 * (u : ℤ)) := by
  simp only [natRemainder_eq] at *
  have hu5 : ¬ 5 ∣ u := by omega
  obtain ⟨q, hqp, hqgt, hq8, hqu⟩ := exists_prime_125II u hu huodd hu5
  haveI : Fact q.Prime := ⟨hqp⟩
  have hq2 : (HMod.hMod q 2) = 1 := by (simp only [natRemainder_eq] at * <;> omega)
  have hdvd4 : (4 : ℤ) ∣ (q : ℤ) + 5 := by (simp only [natRemainder_eq] at * <;> omega)
  have hcop4u : IsCoprime (4 : ℤ) ((u : ℕ) : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one,
      show (4 : ℤ) = ((4 : ℕ) : ℤ) by norm_num, Int.gcd_natCast_natCast]
    have h2 : Nat.Coprime 2 u := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr (by omega)
    have h4 := h2.pow_left 2
    norm_num at h4
    exact h4
  have hdvd4u : 4 * (u : ℤ) ∣ (q : ℤ) + 5 := hcop4u.mul_dvd hdvd4 hqu
  have hJ := jacobi_chain_125II hu huodd hu5mod hq2 hq8 hqu
  have hsq : IsSquare ((-(8 * ((u : ℕ) : ℤ)) : ℤ) : ZMod q) :=
    ZMod.isSquare_of_jacobiSym_eq_one hJ
  obtain ⟨r, hr⟩ := hsq
  have hb₀ : (q : ℤ) ∣ ((r.val : ℤ)) ^ 2 + 8 * (u : ℤ) := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp ?_
    push_cast at hr ⊢
    rw [ZMod.natCast_val, ZMod.cast_id]
    linear_combination -hr
  obtain ⟨h', hh'⟩ := hb₀
  have hcop : Nat.Coprime q (4 * u) := by
    have hd1 : (Nat.gcd q (4 * u) : ℤ) ∣ (q : ℤ) + 5 :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right q (4 * u)))
        (by exact_mod_cast hdvd4u)
    have hd2 : (Nat.gcd q (4 * u) : ℤ) ∣ (q : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left q (4 * u))
    have hd3 : (Nat.gcd q (4 * u) : ℤ) ∣ 5 := by
      have hsub := dvd_sub hd1 hd2
      simpa using hsub
    have hd3' : Nat.gcd q (4 * u) ∣ 5 := by exact_mod_cast hd3
    have hcop5 : Nat.Coprime 5 (4 * u) := by
      refine (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr ?_
      intro hd
      rcases (Nat.Prime.dvd_mul (by decide)).mp hd with h4 | hu'
      · revert h4; decide
      · exact hu5 hu'
    have hd1' : Nat.gcd q (4 * u) ∣ Nat.gcd 5 (4 * u) :=
      Nat.dvd_gcd hd3' (Nat.gcd_dvd_right q (4 * u))
    have hgcd1 : Nat.gcd 5 (4 * u) = 1 := hcop5
    rw [hgcd1] at hd1'
    exact Nat.dvd_one.mp hd1'
  have hcm : IsCoprime ((q : ℤ) : ℤ) (4 * (u : ℤ)) := by
    rw [Int.isCoprime_iff_gcd_eq_one,
      show (4 * (u : ℤ)) = ((4 * u : ℕ) : ℤ) by push_cast; ring,
      Int.gcd_natCast_natCast]
    exact hcop
  refine ⟨q, (r.val : ℤ), h', hqp, hq8, by linarith [hh'], ?_, hcm⟩
  rw [one_pow, mul_one]
  exact hdvd4u

theorem repr125_core (m : ℕ) (hm : 0 < m) (hmodd : (Nat.mod m 2) = 1) (hsf : Squarefree m)
    (hm5 : ¬ 5 ∣ m) :
    ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 5 * z ^ 2 = (m : ℤ) := by
  simp only [natRemainder_eq] at *
  obtain ⟨q, B, h', hqp, hq8, hch, hmt, hcm, hc5⟩ := exists_data_125I m hm hmodd hm5 hsf
  haveI : Fact q.Prime := ⟨hqp⟩
  have hc : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hqp.pos
  obtain ⟨x, y, z, hne, hlt⟩ := exists_point_125I hm (t := 1) hc hch
  obtain ⟨R, X, Y, hRXY⟩ := core125I hm hsf hm5 hqp hq8 rfl hch hmt hcm hc5 hne hlt
  have hmoddZ : (HMod.hMod ((m : ℕ) : ℤ) 2) = 1 := by omega
  obtain ⟨a, b₂, c₂, habc⟩ := descent125I hmoddZ hRXY
  exact ⟨a, b₂, c₂, habc⟩

theorem repr125_core5 (u : ℕ) (hu : 0 < u) (huodd : (Nat.mod u 2) = 1) (hsf : Squarefree u)
    (hu5mod : (Nat.mod u 5) = 1 ∨ (Nat.mod u 5) = 4) :
    ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 5 * z ^ 2 = ((5 * u : ℕ) : ℤ) := by
  simp only [natRemainder_eq] at *
  obtain ⟨q, b, h', hqp, hq8, hch, hut, hcu⟩ := exists_data_125II u hu huodd hu5mod
  haveI : Fact q.Prime := ⟨hqp⟩
  have hc : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hqp.pos
  obtain ⟨x, y, z, hne, hlt⟩ := exists_point_125II hu (t := 1) hc hch
  obtain ⟨R, X, Y, hRXY⟩ := core125II hu hsf hu5mod hqp hq8 rfl hch hut hcu hne hlt
  have huoddZ : (HMod.hMod ((u : ℕ) : ℤ) 2) = 1 := by omega
  obtain ⟨a, b₂, c₂, habc⟩ := descent125II huoddZ hRXY
  refine ⟨5 * b₂, 5 * c₂, a, ?_⟩
  push_cast
  linear_combination (5 : ℤ) * habc

theorem represents_125_odd (n : ℕ) (hn : 0 < n) (hodd : (Nat.mod n 2) = 1)
    (hform : ∀ a b : ℕ, n ≠ 25 ^ a * (25 * b + 10) ∧ n ≠ 25 ^ a * (25 * b + 15)) :
    ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 5 * z ^ 2 = (n : ℤ) := by
  simp only [natRemainder_eq] at *
  revert hn hodd hform
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn hodd hform
    by_cases h25 : 25 ∣ n
    · obtain ⟨n', rfl⟩ := h25
      have hrec : ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 5 * z ^ 2 = (n' : ℤ) := by
        refine IH n' (by omega) (by omega) (by omega) ?_
        intro a b
        constructor <;> intro hab <;>
          [exact (hform (a + 1) b).1 (by rw [hab]; ring);
           exact (hform (a + 1) b).2 (by rw [hab]; ring)]
      obtain ⟨x, y, z, hxyz⟩ := hrec
      exact ⟨5 * x, 5 * y, 5 * z, by push_cast; linear_combination (25 : ℤ) * hxyz⟩
    · obtain ⟨m, k, hmk, hsf⟩ := Nat.sq_mul_squarefree n
      have hk0 : k ≠ 0 := by
        rintro rfl
        simp at hmk
        omega
      have hm0 : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h | h
        · subst h; simp at hmk; omega
        · exact h
      have hkodd : (HMod.hMod k 2) = 1 := by
        by_contra h2
        have : 2 ∣ k := by omega
        obtain ⟨j, rfl⟩ := this
        have : 4 ∣ n := ⟨j ^ 2 * m, by rw [← hmk]; ring⟩
        omega
      have hmodd : (HMod.hMod m 2) = 1 := by
        by_contra h2
        have h2' : 2 ∣ m := by omega
        obtain ⟨j, rfl⟩ := h2'
        have : 2 ∣ n := ⟨k ^ 2 * j, by rw [← hmk]; ring⟩
        omega
      have hk5 : ¬ 5 ∣ k := by
        rintro ⟨j, rfl⟩
        exact h25 ⟨j ^ 2 * m, by rw [← hmk]; ring⟩
      have hk25 : (HMod.hMod (k ^ 2) 5) = 1 ∨ (HMod.hMod (k ^ 2) 5) = 4 := by
        have h5 : (HMod.hMod k 5) = 1 ∨ (HMod.hMod k 5) = 2 ∨ (HMod.hMod k 5) = 3 ∨ (HMod.hMod k 5) = 4 := by omega
        rcases h5 with h | h | h | h
        · obtain ⟨j, hj⟩ : ∃ j, k = 5 * j + 1 := ⟨k / 5, by omega⟩
          have : k ^ 2 = 5 * (5 * j ^ 2 + 2 * j) + 1 := by rw [hj]; ring
          omega
        · obtain ⟨j, hj⟩ : ∃ j, k = 5 * j + 2 := ⟨k / 5, by omega⟩
          have : k ^ 2 = 5 * (5 * j ^ 2 + 4 * j) + 4 := by rw [hj]; ring
          omega
        · obtain ⟨j, hj⟩ : ∃ j, k = 5 * j + 3 := ⟨k / 5, by omega⟩
          have : k ^ 2 = 5 * (5 * j ^ 2 + 6 * j + 1) + 4 := by rw [hj]; ring
          omega
        · obtain ⟨j, hj⟩ : ∃ j, k = 5 * j + 4 := ⟨k / 5, by omega⟩
          have : k ^ 2 = 5 * (5 * j ^ 2 + 8 * j + 3) + 1 := by rw [hj]; ring
          omega
      by_cases h5m : 5 ∣ m
      · obtain ⟨u, rfl⟩ := h5m
        have hu0 : 0 < u := by omega
        have huodd : (HMod.hMod u 2) = 1 := by omega
        have hsfu : Squarefree u := hsf.squarefree_of_dvd ⟨5, by ring⟩
        have hu5 : ¬ 5 ∣ u := by
          rintro ⟨w, rfl⟩
          have := Nat.isUnit_iff.mp (hsf 5 ⟨w, by ring⟩)
          omega
        have hu5mod : (HMod.hMod u 5) = 1 ∨ (HMod.hMod u 5) = 4 := by
          have hu14 : (HMod.hMod u 5) = 1 ∨ (HMod.hMod u 5) = 2 ∨ (HMod.hMod u 5) = 3 ∨ (HMod.hMod u 5) = 4 := by omega
          rcases hu14 with h | h | h | h
          · exact Or.inl h
          · exfalso
            obtain ⟨a₁, ha₁⟩ : ∃ a₁, k ^ 2 = 5 * a₁ + (HMod.hMod (k ^ 2) 5) := ⟨k ^ 2 / 5, by omega⟩
            obtain ⟨b₁, hb₁⟩ : ∃ b₁, u = 5 * b₁ + 2 := ⟨u / 5, by omega⟩
            rcases hk25 with hk1 | hk4
            ·
              rw [hk1] at ha₁
              refine (hform 0 (5 * a₁ * b₁ + 2 * a₁ + b₁)).1 ?_
              rw [pow_zero, one_mul, ← hmk, ha₁, hb₁]
              ring
            · rw [hk4] at ha₁
              refine (hform 0 (5 * a₁ * b₁ + 2 * a₁ + 4 * b₁ + 1)).2 ?_
              rw [pow_zero, one_mul, ← hmk, ha₁, hb₁]
              ring
          · exfalso
            obtain ⟨a₁, ha₁⟩ : ∃ a₁, k ^ 2 = 5 * a₁ + (HMod.hMod (k ^ 2) 5) := ⟨k ^ 2 / 5, by omega⟩
            obtain ⟨b₁, hb₁⟩ : ∃ b₁, u = 5 * b₁ + 3 := ⟨u / 5, by omega⟩
            rcases hk25 with hk1 | hk4
            · rw [hk1] at ha₁
              refine (hform 0 (5 * a₁ * b₁ + 3 * a₁ + b₁)).2 ?_
              rw [pow_zero, one_mul, ← hmk, ha₁, hb₁]
              ring
            · rw [hk4] at ha₁
              refine (hform 0 (5 * a₁ * b₁ + 3 * a₁ + 4 * b₁ + 2)).1 ?_
              rw [pow_zero, one_mul, ← hmk, ha₁, hb₁]
              ring
          · exact Or.inr h
        obtain ⟨x, y, z, hxyz⟩ := repr125_core5 u hu0 huodd hsfu hu5mod
        refine ⟨(k : ℤ) * x, (k : ℤ) * y, (k : ℤ) * z, ?_⟩
        have hcast : ((k : ℤ)) ^ 2 * ((5 * u : ℕ) : ℤ) = ((n : ℕ) : ℤ) := by
          exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) hmk
        push_cast at hcast hxyz ⊢
        linear_combination ((k : ℤ) ^ 2) * hxyz + hcast
      · obtain ⟨x, y, z, hxyz⟩ := repr125_core m hm0 hmodd hsf h5m
        refine ⟨(k : ℤ) * x, (k : ℤ) * y, (k : ℤ) * z, ?_⟩
        have hcast : ((k : ℤ)) ^ 2 * ((m : ℕ) : ℤ) = ((n : ℕ) : ℤ) := by
          exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) hmk
        push_cast at hcast ⊢
        linear_combination ((k : ℤ) ^ 2) * hxyz + hcast

theorem not_represents_125_of_mod25 {nz : ℤ}
    (hn : (Int.emod nz 25) = 10 ∨ (Int.emod nz 25) = 15) :
    ¬ ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 5 * z ^ 2 = nz := by
  simp only [intRemainder_eq] at *
  rintro ⟨x, y, z, h⟩
  have hdec : ∀ a b c : ZMod 25,
      a ^ 2 + 2 * b ^ 2 + 5 * c ^ 2 ≠ 10 ∧ a ^ 2 + 2 * b ^ 2 + 5 * c ^ 2 ≠ 15 := by
    decide
  rcases hn with h10 | h15
  · obtain ⟨j, hj⟩ : ∃ j, nz = 25 * j + 10 := ⟨nz / 25, by omega⟩
    subst hj
    have hcast := congrArg (fun t : ℤ => (t : ZMod 25)) h
    push_cast at hcast
    have h25 : (25 : ZMod 25) = 0 := by decide
    rw [h25, zero_mul, zero_add] at hcast
    exact (hdec _ _ _).1 hcast
  · obtain ⟨j, hj⟩ : ∃ j, nz = 25 * j + 15 := ⟨nz / 25, by omega⟩
    subst hj
    have hcast := congrArg (fun t : ℤ => (t : ZMod 25)) h
    push_cast at hcast
    have h25 : (25 : ZMod 25) = 0 := by decide
    rw [h25, zero_mul, zero_add] at hcast
    exact (hdec _ _ _).2 hcast

theorem repr125_of_25_mul {nz : ℤ}
    (h : ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 5 * z ^ 2 = 25 * nz) :
    ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 5 * z ^ 2 = nz := by
  obtain ⟨x, y, z, hxyz⟩ := h
  have hdec : ∀ a b : ZMod 5, a ^ 2 + 2 * b ^ 2 = 0 → a = 0 ∧ b = 0 := by decide
  have h5 : (5 : ZMod 5) = 0 := by decide
  have h25 : (25 : ZMod 5) = 0 := by decide
  have hmod : ((x : ZMod 5)) ^ 2 + 2 * ((y : ZMod 5)) ^ 2 = 0 := by
    have hcast := congrArg (fun t : ℤ => (t : ZMod 5)) hxyz
    push_cast at hcast
    linear_combination hcast + (-((z : ZMod 5) ^ 2)) * h5 + ((nz : ZMod 5)) * h25
  obtain ⟨hx0, hy0⟩ := hdec _ _ hmod
  obtain ⟨x', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x 5).mp hx0
  obtain ⟨y', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd y 5).mp hy0
  push_cast at hxyz
  have hz2 : 5 * z ^ 2 = 25 * (nz - x' ^ 2 - 2 * y' ^ 2) := by linear_combination hxyz
  have hz2' : z ^ 2 = 5 * (nz - x' ^ 2 - 2 * y' ^ 2) := by omega
  have hz5 : (5 : ℤ) ∣ z := by
    have hp5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    refine hp5.dvd_of_dvd_pow (n := 2) ?_
    exact ⟨nz - x' ^ 2 - 2 * y' ^ 2, hz2'⟩
  obtain ⟨z', rfl⟩ := hz5
  refine ⟨x', y', z', ?_⟩
  have h25ne : (25 : ℤ) ≠ 0 := by norm_num
  refine mul_left_cancel₀ h25ne ?_
  linear_combination hxyz

theorem not_represents_125_form (a b : ℕ) :
    (¬ ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 5 * z ^ 2
      = (25 : ℤ) ^ a * (25 * (b : ℤ) + 10)) ∧
    (¬ ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 5 * z ^ 2
      = (25 : ℤ) ^ a * (25 * (b : ℤ) + 15)) := by
  induction a with
  | zero =>
    have hb : (0 : ℤ) ≤ (b : ℤ) := Int.natCast_nonneg b
    constructor <;> intro h <;>
      [exact not_represents_125_of_mod25 (nz := (25 : ℤ) ^ 0 * (25 * (b : ℤ) + 10))
        (Or.inl (by rw [pow_zero, one_mul]; (simp only [intRemainder_eq] at * <;> omega))) h;
       exact not_represents_125_of_mod25 (nz := (25 : ℤ) ^ 0 * (25 * (b : ℤ) + 15))
        (Or.inr (by rw [pow_zero, one_mul]; (simp only [intRemainder_eq] at * <;> omega))) h]
  | succ k IHa =>
    constructor <;> intro h <;>
      [refine IHa.1 (repr125_of_25_mul ?_);
       refine IHa.2 (repr125_of_25_mul ?_)] <;>
      [rwa [show (25 : ℤ) ^ (k + 1) * (25 * (b : ℤ) + 10)
          = 25 * ((25 : ℤ) ^ k * (25 * (b : ℤ) + 10)) by ring] at h;
       rwa [show (25 : ℤ) ^ (k + 1) * (25 * (b : ℤ) + 15)
          = 25 * ((25 : ℤ) ^ k * (25 * (b : ℤ) + 15)) by ring] at h]

theorem represents_125_odd_iff (n : ℕ) (hn : 0 < n) (hodd : (Nat.mod n 2) = 1) :
    (∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 5 * z ^ 2 = (n : ℤ))
      ↔ ∀ a b : ℕ, n ≠ 25 ^ a * (25 * b + 10) ∧ n ≠ 25 ^ a * (25 * b + 15) := by
  simp only [natRemainder_eq] at *
  constructor
  · intro h a b
    constructor <;> intro hab
    · refine (not_represents_125_form a b).1 ?_
      rwa [show ((25 : ℤ) ^ a * (25 * (b : ℤ) + 10)) = ((n : ℕ) : ℤ) by
        rw [hab]; push_cast; ring]
    · refine (not_represents_125_form a b).2 ?_
      rwa [show ((25 : ℤ) ^ a * (25 * (b : ℤ) + 15)) = ((n : ℕ) : ℤ) by
        rw [hab]; push_cast; ring]
  · exact represents_125_odd n hn hodd

end Ankeny125

end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen
