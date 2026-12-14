import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound

namespace FriedlanderIwaniec1985Kl3Box

open Finset

private lemma zmod_natCast_natMod (a p : ℕ) :
    ((Nat.mod a p : ℕ) : ZMod p) = (a : ZMod p) :=
  ZMod.natCast_mod a p

private noncomputable def ep (p : ℕ) (z : ℤ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((z : ℂ) / (p : ℂ)))

private lemma ep_zero (p : ℕ) : ep p 0 = 1 := by
  simp [ep]

private lemma ep_add (p : ℕ) (z₁ z₂ : ℤ) :
    ep p (z₁ + z₂) = ep p z₁ * ep p z₂ := by
  unfold ep
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma ep_mul_nat (p : ℕ) (z : ℤ) (n : ℕ) :
    ep p (z * (n : ℤ)) = (ep p z) ^ n := by
  unfold ep
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma ep_norm (p : ℕ) (z : ℤ) : ‖ep p z‖ = 1 := by
  unfold ep
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((z : ℂ) / (p : ℂ)) =
      (((2 * Real.pi * (z : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma ep_eq_of_dvd (p : ℕ) (hp : 0 < p) {z₁ z₂ : ℤ}
    (h : (p : ℤ) ∣ (z₁ - z₂)) : ep p z₁ = ep p z₂ := by
  obtain ⟨k, hk⟩ := h
  have hz : z₁ = z₂ + (p : ℤ) * k := by linarith
  rw [hz, ep_add]
  have h1 : ep p ((p : ℤ) * k) = 1 := by
    unfold ep
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (((((p : ℤ) * k : ℤ) : ℂ) / (p : ℂ))) =
        (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast
      field_simp [hp0]
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  rw [h1, mul_one]

private lemma ep_eq_one_iff (p : ℕ) (hp : 0 < p) (z : ℤ) :
    ep p z = 1 ↔ (p : ℤ) ∣ z := by
  constructor
  · intro h
    unfold ep at h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨k, hk⟩ := h
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hdiv : (z : ℂ) / (p : ℂ) = (k : ℂ) := by
      apply mul_left_cancel₀ h2pi
      calc
        2 * (Real.pi : ℂ) * Complex.I * ((z : ℂ) / (p : ℂ))
            = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
        _ = 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) := mul_comm _ _
    have hzeq : (z : ℂ) = (((p : ℤ) * k : ℤ) : ℂ) := by
      rw [Int.cast_mul, Int.cast_natCast]
      exact ((div_eq_iff hp0).mp hdiv).trans (mul_comm _ _)
    have hzi : z = (p : ℤ) * k := Int.cast_injective hzeq
    exact ⟨k, hzi⟩
  · intro h
    rw [← ep_zero p]
    exact ep_eq_of_dvd p hp (by simpa using h)

private lemma sum_ep_range (p : ℕ) (hp : 0 < p) (k : ℤ) :
    ∑ u ∈ range p, ep p ((u : ℤ) * k) = if (p : ℤ) ∣ k then (p : ℂ) else 0 := by
  by_cases hd : (p : ℤ) ∣ k
  · simp only [hd, ite_true]
    have hterm : ∀ u ∈ range p, ep p ((u : ℤ) * k) = 1 := fun u _ =>
      (ep_eq_one_iff p hp _).mpr (dvd_mul_of_dvd_right hd _)
    rw [sum_congr rfl hterm, sum_const, card_range, nsmul_eq_mul, mul_one]
  · simp only [hd, ite_false]
    have hne : ep p k ≠ 1 := fun h => hd ((ep_eq_one_iff p hp k).mp h)
    have hrew : ∀ u ∈ range p, ep p ((u : ℤ) * k) = (ep p k) ^ u := fun u _ => by
      rw [mul_comm, ep_mul_nat]
    rw [sum_congr rfl hrew]
    have hgeom : (ep p k - 1) * ∑ u ∈ range p, (ep p k) ^ u = (ep p k) ^ p - 1 := by
      simpa [mul_comm] using geom_sum_mul (ep p k) p
    have hpow : (ep p k) ^ p = 1 := by
      rw [← ep_mul_nat]
      exact (ep_eq_one_iff p hp _).mpr (dvd_mul_left _ _)
    rw [hpow, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hne)

private noncomputable def dirKernel (p H u : ℕ) : ℂ :=
  (1 / (p : ℂ)) * ∑ t ∈ Icc 1 H, ep p (-(u : ℤ) * (t : ℤ))

private lemma indicator_eq_fourier (p H x : ℕ) (hp : 0 < p) (hH : H < p)
    (hx : x ∈ Ico 1 p) :
    ∑ u ∈ range p, dirKernel p H u * ep p ((u : ℤ) * (x : ℤ)) =
      if x ∈ Icc 1 H then (1 : ℂ) else 0 := by
  have hx1 : 1 ≤ x := (mem_Ico.mp hx).1
  have hxp : x < p := (mem_Ico.mp hx).2
  have h1 : ∑ u ∈ range p, dirKernel p H u * ep p ((u : ℤ) * (x : ℤ)) =
      (1 / (p : ℂ)) * ∑ t ∈ Icc 1 H, ∑ u ∈ range p, ep p ((u : ℤ) * ((x : ℤ) - (t : ℤ))) := by
    unfold dirKernel
    simp_rw [mul_assoc, ← mul_sum]
    congr 1
    simp_rw [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => sum_congr rfl fun u _ => ?_
    rw [← ep_add]
    congr 1
    ring
  rw [h1]
  have hinner : ∀ t ∈ Icc 1 H,
      ∑ u ∈ range p, ep p ((u : ℤ) * ((x : ℤ) - (t : ℤ))) =
        if t = x then (p : ℂ) else 0 := by
    intro t ht
    have ht1 : 1 ≤ t := (mem_Icc.mp ht).1
    have htp : t < p := lt_of_le_of_lt (mem_Icc.mp ht).2 hH
    rw [sum_ep_range p hp]
    congr 1
    exact propext ⟨fun hd => by
      obtain ⟨m, hm⟩ := hd
      have hlt1 : -(p : ℤ) < (x : ℤ) - (t : ℤ) := by omega
      have hlt2 : (x : ℤ) - (t : ℤ) < (p : ℤ) := by omega
      have hm0 : m = 0 := by nlinarith
      rw [hm0, mul_zero] at hm
      omega, fun htx => by subst htx; simp⟩
  rw [sum_congr rfl hinner, sum_ite_eq']
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  by_cases hmem : x ∈ Icc 1 H
  · simp [hmem, hp0]
  · simp [hmem]

private lemma zmod_inv_pow_eq (p : ℕ) [Fact p.Prime] {z : ZMod p} (hz : z ≠ 0) :
    z ^ (p - 2) = z⁻¹ := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpow : z * z ^ (p - 2) = 1 := by
    calc
      z * z ^ (p - 2) = z ^ (1 + (p - 2)) := by rw [pow_add, pow_one]
      _ = z ^ (p - 1) := by congr 1; omega
      _ = 1 := ZMod.pow_card_sub_one_eq_one hz
  exact mul_left_cancel₀ hz (by rw [hpow, mul_inv_cancel₀ hz])

private lemma mem_Ico_zmod_ne_zero (p : ℕ) {x : ℕ} (hx : x ∈ Ico 1 p) :
    (x : ZMod p) ≠ 0 := by
  intro h
  have hd : p ∣ x := (ZMod.natCast_eq_zero_iff x p).mp h
  have hx1 : 1 ≤ x := (mem_Ico.mp hx).1
  have hxp : x < p := (mem_Ico.mp hx).2
  have := Nat.le_of_dvd (by omega) hd
  omega

private lemma mul_mod_bijOn (p c : ℕ) (hp : p.Prime) (hc1 : 1 ≤ c) (hcp : c < p) :
    Set.BijOn (fun x => Nat.mod (c * x) p) (Ico 1 p : Set ℕ) (Ico 1 p : Set ℕ) := by
  have : Fact p.Prime := ⟨hp⟩
  have hc0 : (c : ZMod p) ≠ 0 := mem_Ico_zmod_ne_zero p (mem_Ico.mpr ⟨hc1, hcp⟩)
  have hmaps : Set.MapsTo (fun x => Nat.mod (c * x) p) (Ico 1 p : Set ℕ) (Ico 1 p : Set ℕ) := by
    intro x hx
    simp only [mem_coe, mem_Ico] at hx ⊢
    have hlt : Nat.mod (c * x) p < p := Nat.mod_lt _ hp.pos
    have hne : Nat.mod (c * x) p ≠ 0 := by
      intro h0
      have hd : p ∣ c * x := Nat.dvd_of_mod_eq_zero h0
      rcases hp.dvd_mul.mp hd with h1 | h2
      · exact absurd (Nat.le_of_dvd (by omega) h1) (by omega)
      · exact absurd (Nat.le_of_dvd (by omega) h2) (by omega)
    exact ⟨by omega, hlt⟩
  have hinj : Set.InjOn (fun x => Nat.mod (c * x) p) (Ico 1 p : Set ℕ) := by
    intro x₁ hx₁ x₂ hx₂ heq
    simp only [mem_coe, mem_Ico] at hx₁ hx₂
    have hz : ((Nat.mod (c * x₁) p : ℕ) : ZMod p) = ((Nat.mod (c * x₂) p : ℕ) : ZMod p) :=
      congrArg (Nat.cast : ℕ → ZMod p) heq
    rw [zmod_natCast_natMod, zmod_natCast_natMod, Nat.cast_mul, Nat.cast_mul] at hz
    have hxeq : (x₁ : ZMod p) = (x₂ : ZMod p) := mul_left_cancel₀ hc0 hz
    have hval := congrArg ZMod.val hxeq
    rwa [ZMod.val_natCast_of_lt hx₁.2, ZMod.val_natCast_of_lt hx₂.2] at hval
  refine ⟨hmaps, hinj, ?_⟩
  intro y hy
  obtain ⟨x, hx, hxy⟩ := Finset.surj_on_of_inj_on_of_card_le
    (fun x _ => Nat.mod (c * x) p)
    (fun x hx => by simpa using hmaps hx)
    (fun x₁ x₂ hx₁ hx₂ h => hinj hx₁ hx₂ h) le_rfl y hy
  exact ⟨x, hx, hxy.symm⟩

private lemma inv_pow_mod_bijOn (p y : ℕ) (hp : p.Prime) (hy : y ∈ Ico 1 p) :
    Set.BijOn (fun x => Nat.mod ((x * y) ^ (p - 2)) p) (Ico 1 p : Set ℕ) (Ico 1 p : Set ℕ) := by
  have : Fact p.Prime := ⟨hp⟩
  have hy0 : (y : ZMod p) ≠ 0 := mem_Ico_zmod_ne_zero p hy
  have hmaps : Set.MapsTo (fun x => Nat.mod ((x * y) ^ (p - 2)) p)
      (Ico 1 p : Set ℕ) (Ico 1 p : Set ℕ) := by
    intro x hx
    simp only [mem_coe, mem_Ico] at hx ⊢
    have hx0 : (x : ZMod p) ≠ 0 := mem_Ico_zmod_ne_zero p (mem_Ico.mpr hx)
    have hlt : Nat.mod ((x * y) ^ (p - 2)) p < p := Nat.mod_lt _ hp.pos
    have hne : Nat.mod ((x * y) ^ (p - 2)) p ≠ 0 := by
      intro h0
      have hz0 : (((Nat.mod ((x * y) ^ (p - 2)) p : ℕ) : ZMod p)) = 0 := by simp [h0]
      rw [zmod_natCast_natMod, Nat.cast_pow, Nat.cast_mul,
        zmod_inv_pow_eq p (mul_ne_zero hx0 hy0)] at hz0
      exact inv_ne_zero (mul_ne_zero hx0 hy0) hz0
    exact ⟨by omega, hlt⟩
  have hinj : Set.InjOn (fun x => Nat.mod ((x * y) ^ (p - 2)) p) (Ico 1 p : Set ℕ) := by
    intro x₁ hx₁ x₂ hx₂ heq
    simp only [mem_coe, mem_Ico] at hx₁ hx₂
    have hx₁0 : (x₁ : ZMod p) ≠ 0 := mem_Ico_zmod_ne_zero p (mem_Ico.mpr hx₁)
    have hx₂0 : (x₂ : ZMod p) ≠ 0 := mem_Ico_zmod_ne_zero p (mem_Ico.mpr hx₂)
    have hz : ((Nat.mod ((x₁ * y) ^ (p - 2)) p : ℕ) : ZMod p) =
        ((Nat.mod ((x₂ * y) ^ (p - 2)) p : ℕ) : ZMod p) :=
      congrArg (Nat.cast : ℕ → ZMod p) heq
    rw [zmod_natCast_natMod, zmod_natCast_natMod, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_mul, Nat.cast_mul,
      zmod_inv_pow_eq p (mul_ne_zero hx₁0 hy0),
      zmod_inv_pow_eq p (mul_ne_zero hx₂0 hy0)] at hz
    have hmul : (x₁ : ZMod p) * (y : ZMod p) = (x₂ : ZMod p) * (y : ZMod p) := inv_injective hz
    have hxeq : (x₁ : ZMod p) = (x₂ : ZMod p) := mul_right_cancel₀ hy0 hmul
    have hval := congrArg ZMod.val hxeq
    rwa [ZMod.val_natCast_of_lt hx₁.2, ZMod.val_natCast_of_lt hx₂.2] at hval
  refine ⟨hmaps, hinj, ?_⟩
  intro t ht
  obtain ⟨x, hx, hxt⟩ := Finset.surj_on_of_inj_on_of_card_le
    (fun x _ => Nat.mod ((x * y) ^ (p - 2)) p)
    (fun x hx => by simpa using hmaps hx)
    (fun x₁ x₂ hx₁ hx₂ h => hinj hx₁ hx₂ h) le_rfl t ht
  exact ⟨x, hx, hxt.symm⟩

private lemma inner_inv_sum_eq_neg_one (p y : ℕ) (a : ℤ) (hp : p.Prime)
    (ha : ¬ ((p : ℤ) ∣ a)) (hy : y ∈ Ico 1 p) :
    ∑ x ∈ Ico 1 p, ep p (a * (Nat.mod ((x * y) ^ (p - 2)) p : ℤ)) = -1 := by
  have hbij := inv_pow_mod_bijOn p y hp hy
  have hre : ∑ x ∈ Ico 1 p, ep p (a * (Nat.mod ((x * y) ^ (p - 2)) p : ℤ)) =
      ∑ t ∈ Ico 1 p, ep p (a * (t : ℤ)) :=
    Finset.sum_bij (fun x _ => Nat.mod ((x * y) ^ (p - 2)) p)
      (fun x hx => by simpa using hbij.1 hx)
      (fun x₁ hx₁ x₂ hx₂ h => hbij.2.1 hx₁ hx₂ h)
      (fun t ht => by
        obtain ⟨x, hx, rfl⟩ := hbij.2.2 ht
        exact ⟨x, hx, rfl⟩)
      (fun _ _ => rfl)
  rw [hre]
  have hsplit : ∑ t ∈ range p, ep p ((t : ℤ) * a) =
      ep p ((0 : ℕ) * a) + ∑ t ∈ Ico 1 p, ep p ((t : ℤ) * a) := by
    have hrange : range p = insert 0 (Ico 1 p) := by
      ext t
      simp only [mem_range, mem_insert, mem_Ico]
      have := hp.pos
      omega
    rw [hrange, sum_insert (by simp)]
  have hsum0 := sum_ep_range p hp.pos a
  simp only [ha, ite_false] at hsum0
  rw [hsum0] at hsplit
  have h0 : ep p ((0 : ℕ) * a) = 1 := by simp [ep_zero]
  rw [h0] at hsplit
  have hcomm : ∑ t ∈ Ico 1 p, ep p (a * (t : ℤ)) = ∑ t ∈ Ico 1 p, ep p ((t : ℤ) * a) :=
    sum_congr rfl fun t _ => by ring_nf
  rw [hcomm]
  linear_combination -hsplit

private noncomputable def completeTwist (p : ℕ) (a : ℤ) (u v : ℕ) : ℂ :=
  ∑ x ∈ Ico 1 p, ∑ y ∈ Ico 1 p,
    ep p ((1 + (u : ℤ)) * (x : ℤ) + (1 + (v : ℤ)) * (y : ℤ) +
      a * (Nat.mod ((x * y) ^ (p - 2)) p : ℤ))

private lemma norm_completeTwist_le (p : ℕ) (a : ℤ) (u v : ℕ)
    (hp : p.Prime) (ha : ¬ ((p : ℤ) ∣ a)) :
    ‖completeTwist p a u v‖ ≤ 3 * (p : ℝ) := by
  have : Fact p.Prime := ⟨hp⟩
  let c₁ : ℕ := Nat.mod (1 + u) p
  let c₂ : ℕ := Nat.mod (1 + v) p
  have hc₁lt : c₁ < p := Nat.mod_lt _ hp.pos
  have hc₂lt : c₂ < p := Nat.mod_lt _ hp.pos
  by_cases hc₁ : c₁ = 0
  · have hd₁ : (p : ℤ) ∣ (1 + (u : ℤ)) := by
      have hnat : p ∣ (1 + u) := Nat.dvd_of_mod_eq_zero hc₁
      exact_mod_cast hnat
    have heq : completeTwist p a u v =
        ∑ y ∈ Ico 1 p, ep p ((1 + (v : ℤ)) * (y : ℤ)) *
          ∑ x ∈ Ico 1 p, ep p (a * (Nat.mod ((x * y) ^ (p - 2)) p : ℤ)) := by
      unfold completeTwist
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [← ep_add]
      apply ep_eq_of_dvd p hp.pos
      have hsub : (1 + (u : ℤ)) * (x : ℤ) + (1 + (v : ℤ)) * (y : ℤ) +
          a * (Nat.mod ((x * y) ^ (p - 2)) p : ℤ) -
          ((1 + (v : ℤ)) * (y : ℤ) + a * (Nat.mod ((x * y) ^ (p - 2)) p : ℤ)) =
          (1 + (u : ℤ)) * (x : ℤ) := by ring
      rw [hsub]
      exact dvd_mul_of_dvd_left hd₁ _
    rw [heq]
    calc
      ‖∑ y ∈ Ico 1 p, ep p ((1 + (v : ℤ)) * (y : ℤ)) *
          ∑ x ∈ Ico 1 p, ep p (a * (Nat.mod ((x * y) ^ (p - 2)) p : ℤ))‖
          ≤ ∑ y ∈ Ico 1 p, ‖ep p ((1 + (v : ℤ)) * (y : ℤ)) *
              ∑ x ∈ Ico 1 p, ep p (a * (Nat.mod ((x * y) ^ (p - 2)) p : ℤ))‖ := norm_sum_le _ _
      _ = ∑ y ∈ Ico 1 p, (1 : ℝ) := by
          refine sum_congr rfl fun y hy => ?_
          rw [inner_inv_sum_eq_neg_one p y a hp ha hy, norm_mul, ep_norm, norm_neg, norm_one, mul_one]
      _ = ((Ico 1 p).card : ℝ) := by simp
      _ ≤ 3 * (p : ℝ) := by
          rw [Nat.card_Ico]
          have : (p - 1 : ℕ) ≤ 3 * p := by omega
          exact_mod_cast this
  · by_cases hc₂ : c₂ = 0
    · have hd₂ : (p : ℤ) ∣ (1 + (v : ℤ)) := by
        have hnat : p ∣ (1 + v) := Nat.dvd_of_mod_eq_zero hc₂
        exact_mod_cast hnat
      have heq : completeTwist p a u v =
          ∑ x ∈ Ico 1 p, ep p ((1 + (u : ℤ)) * (x : ℤ)) *
            ∑ y ∈ Ico 1 p, ep p (a * (Nat.mod ((y * x) ^ (p - 2)) p : ℤ)) := by
        unfold completeTwist
        refine sum_congr rfl fun x _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun y _ => ?_
        rw [← ep_add, mul_comm y x]
        apply ep_eq_of_dvd p hp.pos
        have hsub : (1 + (u : ℤ)) * (x : ℤ) + (1 + (v : ℤ)) * (y : ℤ) +
            a * (Nat.mod ((x * y) ^ (p - 2)) p : ℤ) -
            ((1 + (u : ℤ)) * (x : ℤ) + a * (Nat.mod ((x * y) ^ (p - 2)) p : ℤ)) =
            (1 + (v : ℤ)) * (y : ℤ) := by ring
        rw [hsub]
        exact dvd_mul_of_dvd_left hd₂ _
      rw [heq]
      calc
        ‖∑ x ∈ Ico 1 p, ep p ((1 + (u : ℤ)) * (x : ℤ)) *
            ∑ y ∈ Ico 1 p, ep p (a * (Nat.mod ((y * x) ^ (p - 2)) p : ℤ))‖
            ≤ ∑ x ∈ Ico 1 p, ‖ep p ((1 + (u : ℤ)) * (x : ℤ)) *
                ∑ y ∈ Ico 1 p, ep p (a * (Nat.mod ((y * x) ^ (p - 2)) p : ℤ))‖ := norm_sum_le _ _
        _ = ∑ x ∈ Ico 1 p, (1 : ℝ) := by
            refine sum_congr rfl fun x hx => ?_
            rw [inner_inv_sum_eq_neg_one p x a hp ha hx, norm_mul, ep_norm, norm_neg, norm_one, mul_one]
        _ = ((Ico 1 p).card : ℝ) := by simp
        _ ≤ 3 * (p : ℝ) := by
            rw [Nat.card_Ico]
            have : (p - 1 : ℕ) ≤ 3 * p := by omega
            exact_mod_cast this
    · have hc₁1 : 1 ≤ c₁ := by omega
      have hc₂1 : 1 ≤ c₂ := by omega
      have hbij₁ := mul_mod_bijOn p c₁ hp hc₁1 hc₁lt
      have hbij₂ := mul_mod_bijOn p c₂ hp hc₂1 hc₂lt
      let a' : ℤ := a * ((c₁ : ℤ) * (c₂ : ℤ))
      have ha' : ¬ ((p : ℤ) ∣ a') := by
        intro hd
        have hpint : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        rcases hpint.dvd_or_dvd hd with h1 | h2
        · exact ha h1
        · rcases hpint.dvd_or_dvd h2 with h3 | h4
          · have : p ∣ c₁ := by exact_mod_cast h3
            exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
          · have : p ∣ c₂ := by exact_mod_cast h4
            exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
      have hterm : ∀ x ∈ Ico 1 p, ∀ y ∈ Ico 1 p,
          ep p ((1 + (u : ℤ)) * (x : ℤ) + (1 + (v : ℤ)) * (y : ℤ) +
              a * (Nat.mod ((x * y) ^ (p - 2)) p : ℤ)) =
          ep p (((Nat.mod (c₁ * x) p : ℕ) : ℤ) + ((Nat.mod (c₂ * y) p : ℕ) : ℤ) +
              a' * (Nat.mod ((Nat.mod (c₁ * x) p * Nat.mod (c₂ * y) p) ^ (p - 2)) p : ℤ)) := by
        intro x hx y hy
        apply ep_eq_of_dvd p hp.pos
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        have hx0 : (x : ZMod p) ≠ 0 := mem_Ico_zmod_ne_zero p hx
        have hy0 : (y : ZMod p) ≠ 0 := mem_Ico_zmod_ne_zero p hy
        have hc₁0 : (c₁ : ZMod p) ≠ 0 := mem_Ico_zmod_ne_zero p (mem_Ico.mpr ⟨hc₁1, hc₁lt⟩)
        have hc₂0 : (c₂ : ZMod p) ≠ 0 := mem_Ico_zmod_ne_zero p (mem_Ico.mpr ⟨hc₂1, hc₂lt⟩)
        have h1u : (1 + (u : ZMod p)) = (c₁ : ZMod p) := by
          dsimp [c₁]
          rw [zmod_natCast_natMod]
          push_cast
          rfl
        have h1v : (1 + (v : ZMod p)) = (c₂ : ZMod p) := by
          dsimp [c₂]
          rw [zmod_natCast_natMod]
          push_cast
          rfl
        have hmx : ((Nat.mod (c₁ * x) p : ℕ) : ZMod p) = (c₁ : ZMod p) * (x : ZMod p) := by
          rw [zmod_natCast_natMod, Nat.cast_mul]
        have hmy : ((Nat.mod (c₂ * y) p : ℕ) : ZMod p) = (c₂ : ZMod p) * (y : ZMod p) := by
          rw [zmod_natCast_natMod, Nat.cast_mul]
        have hinv1 : ((Nat.mod ((x * y) ^ (p - 2)) p : ℕ) : ZMod p) =
            ((x : ZMod p) * (y : ZMod p))⁻¹ := by
          rw [zmod_natCast_natMod, Nat.cast_pow, Nat.cast_mul]
          exact zmod_inv_pow_eq p (mul_ne_zero hx0 hy0)
        have hprod_ne : ((c₁ : ZMod p) * (x : ZMod p)) * ((c₂ : ZMod p) * (y : ZMod p)) ≠ 0 :=
          mul_ne_zero (mul_ne_zero hc₁0 hx0) (mul_ne_zero hc₂0 hy0)
        have hinv2 : ((Nat.mod ((Nat.mod (c₁ * x) p * Nat.mod (c₂ * y) p) ^ (p - 2)) p : ℕ) : ZMod p) =
            (((c₁ : ZMod p) * (x : ZMod p)) * ((c₂ : ZMod p) * (y : ZMod p)))⁻¹ := by
          rw [zmod_natCast_natMod, Nat.cast_pow, Nat.cast_mul, hmx, hmy]
          exact zmod_inv_pow_eq p hprod_ne
        rw [h1u, h1v, hmx, hmy, hinv1, hinv2]
        dsimp [a']
        push_cast
        field_simp [hx0, hy0, hc₁0, hc₂0]
        ring
      have hre : completeTwist p a u v =
          ∑ x ∈ Ico 1 p, ∑ y ∈ Ico 1 p,
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
              (((x : ℂ) + (y : ℂ) + (a' : ℂ) * (((((x * y) ^ (p - 2)) % p : ℕ) : ℝ) : ℂ)) / (p : ℂ))) := by
        unfold completeTwist
        calc
          ∑ x ∈ Ico 1 p, ∑ y ∈ Ico 1 p,
              ep p ((1 + (u : ℤ)) * (x : ℤ) + (1 + (v : ℤ)) * (y : ℤ) +
                a * (Nat.mod ((x * y) ^ (p - 2)) p : ℤ))
              = ∑ x ∈ Ico 1 p, ∑ y ∈ Ico 1 p,
                  ep p (((Nat.mod (c₁ * x) p : ℕ) : ℤ) + ((Nat.mod (c₂ * y) p : ℕ) : ℤ) +
                    a' * (Nat.mod ((Nat.mod (c₁ * x) p * Nat.mod (c₂ * y) p) ^ (p - 2)) p : ℤ)) :=
            sum_congr rfl fun x hx => sum_congr rfl fun y hy => hterm x hx y hy
          _ = ∑ x ∈ Ico 1 p, ∑ y ∈ Ico 1 p,
                ep p ((x : ℤ) + (y : ℤ) + a' * (Nat.mod ((x * y) ^ (p - 2)) p : ℤ)) := by
            refine Finset.sum_bij (fun x _ => Nat.mod (c₁ * x) p)
              (fun x hx => by simpa using hbij₁.1 hx)
              (fun x₁ hx₁ x₂ hx₂ h => hbij₁.2.1 hx₁ hx₂ h)
              (fun t ht => by
                obtain ⟨x, hx, rfl⟩ := hbij₁.2.2 ht
                exact ⟨x, hx, rfl⟩)
              (fun x _ => ?_)
            exact Finset.sum_bij (fun y _ => Nat.mod (c₂ * y) p)
              (fun y hy => by simpa using hbij₂.1 hy)
              (fun y₁ hy₁ y₂ hy₂ h => hbij₂.2.1 hy₁ hy₂ h)
              (fun s hs => by
                obtain ⟨y, hy, rfl⟩ := hbij₂.2.2 hs
                exact ⟨y, hy, rfl⟩)
              (fun _ _ => rfl)
          _ = _ := by
            refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
            unfold ep
            congr 1
            push_cast
            rfl
      rw [hre]
      exact Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound p a' hp ha'

private lemma norm_exp_neg_I_sub_one (θ : ℝ) :
    ‖Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin (θ / 2)| := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Real.cos_neg, Real.sin_neg, sub_zero]
  have hsq : (Real.cos θ - 1) ^ 2 + (-Real.sin θ) ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have := Real.cos_two_mul' (θ / 2)
      have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      have h2 : 2 * (θ / 2) = θ := by ring
      rw [h2] at this
      linarith
    have hsc0 := Real.sin_sq_add_cos_sq θ
    nlinarith
  rw [hsq, Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

private lemma norm_dirKernel_zero (p H : ℕ) (hp : 0 < p) (hH : H < p) :
    ‖dirKernel p H 0‖ ≤ 1 := by
  unfold dirKernel
  have hsum : ∑ t ∈ Icc 1 H, ep p (-(0 : ℤ) * (t : ℤ)) = (H : ℂ) := by
    simp [ep_zero]
  rw [Nat.cast_zero, hsum, norm_mul, one_div, norm_inv, Complex.norm_natCast, Complex.norm_natCast]
  rw [inv_mul_eq_div, div_le_one (by exact_mod_cast hp)]
  exact_mod_cast hH.le

private lemma norm_dirKernel_pos (p H u : ℕ) (hp : 0 < p) (hu1 : 1 ≤ u) (hup : u < p) :
    ‖dirKernel p H u‖ ≤ 1 / (2 * ((min u (p - u) : ℕ) : ℝ)) := by
  let w : ℂ := ep p (-(u : ℤ))
  have hw1 : ‖w‖ = 1 := ep_norm p _
  have hgeom : (w - 1) * ∑ t ∈ Icc 1 H, ep p (-(u : ℤ) * (t : ℤ)) = w ^ (H + 1) - w := by
    have hrew : ∑ t ∈ Icc 1 H, ep p (-(u : ℤ) * (t : ℤ)) =
        w * ∑ j ∈ range H, w ^ j := by
      rw [mul_sum]
      refine Finset.sum_bij (fun t _ => t - 1)
        (fun t ht => mem_range.mpr (by have := mem_Icc.mp ht; omega))
        (fun t₁ ht₁ t₂ ht₂ h => by have := mem_Icc.mp ht₁; have := mem_Icc.mp ht₂; omega)
        (fun j hj => ⟨j + 1, mem_Icc.mpr ⟨by omega, by have := mem_range.mp hj; omega⟩, by omega⟩)
        (fun t ht => ?_)
      rw [ep_mul_nat]
      have ht1 : 1 ≤ t := (mem_Icc.mp ht).1
      calc
        w ^ t = w ^ (1 + (t - 1)) := by congr 1; omega
        _ = w * w ^ (t - 1) := by rw [pow_add, pow_one]
    rw [hrew]
    have hgs : (w - 1) * ∑ j ∈ range H, w ^ j = w ^ H - 1 := by
      simpa [mul_comm] using geom_sum_mul w H
    calc
      (w - 1) * (w * ∑ j ∈ range H, w ^ j) = w * ((w - 1) * ∑ j ∈ range H, w ^ j) := by ring
      _ = w * (w ^ H - 1) := by rw [hgs]
      _ = w ^ (H + 1) - w := by rw [pow_succ']; ring
  let k : ℕ := min u (p - u)
  have hk1 : 1 ≤ k := le_min hu1 (by omega)
  have hk2 : 2 * k ≤ p := by
    have h1 : k ≤ u := min_le_left _ _
    have h2 : k ≤ p - u := min_le_right _ _
    omega
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  let θ : ℝ := 2 * Real.pi * (u : ℝ) / (p : ℝ)
  have hw_eq : w = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
    unfold w ep
    congr 1
    dsimp [θ]
    push_cast
    ring
  have hnorm_w : ‖w - 1‖ = 2 * |Real.sin (Real.pi * (u : ℝ) / (p : ℝ))| := by
    rw [hw_eq, norm_exp_neg_I_sub_one]
    have hhalf : θ / 2 = Real.pi * (u : ℝ) / (p : ℝ) := by dsimp [θ]; ring
    rw [hhalf]
  have hsin_eq : Real.sin (Real.pi * (u : ℝ) / (p : ℝ)) =
      Real.sin (Real.pi * (k : ℝ) / (p : ℝ)) := by
    by_cases hle : u ≤ p - u
    · have hk : k = u := min_eq_left hle
      rw [hk]
    · have hk : k = p - u := min_eq_right (by omega)
      rw [hk]
      have hsub : Real.pi - Real.pi * ((p - u : ℕ) : ℝ) / (p : ℝ) =
          Real.pi * (u : ℝ) / (p : ℝ) := by
        rw [Nat.cast_sub hup.le]
        field_simp [hppos.ne']
        ring
      rw [← hsub, Real.sin_pi_sub]
  have harg_nonneg : 0 ≤ Real.pi * (k : ℝ) / (p : ℝ) := by positivity
  have harg_le : Real.pi * (k : ℝ) / (p : ℝ) ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ hppos (by norm_num : (0 : ℝ) < 2)]
    have hk2r : (2 : ℝ) * (k : ℝ) ≤ (p : ℝ) := by exact_mod_cast hk2
    nlinarith [Real.pi_pos]
  have hsin_lb : 2 * (k : ℝ) / (p : ℝ) ≤ Real.sin (Real.pi * (k : ℝ) / (p : ℝ)) := by
    have hmul := Real.mul_le_sin harg_nonneg harg_le
    have hsimp : 2 / Real.pi * (Real.pi * (k : ℝ) / (p : ℝ)) = 2 * (k : ℝ) / (p : ℝ) := by
      field_simp [Real.pi_ne_zero, hppos.ne']
    linarith
  have hsin_nonneg : 0 ≤ Real.sin (Real.pi * (k : ℝ) / (p : ℝ)) := by
    linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hkpos.le) hppos.le]
  have hnorm_lb : 4 * (k : ℝ) / (p : ℝ) ≤ ‖w - 1‖ := by
    rw [hnorm_w, hsin_eq, abs_of_nonneg hsin_nonneg]
    have h4 : 4 * (k : ℝ) / (p : ℝ) = 2 * (2 * (k : ℝ) / (p : ℝ)) := by ring
    linarith
  have hnorm_pos : 0 < ‖w - 1‖ := lt_of_lt_of_le (by positivity) hnorm_lb
  have hsum_ub : ‖∑ t ∈ Icc 1 H, ep p (-(u : ℤ) * (t : ℤ))‖ ≤ 2 / ‖w - 1‖ := by
    rw [le_div_iff₀ hnorm_pos, mul_comm, ← norm_mul, hgeom]
    calc
      ‖w ^ (H + 1) - w‖ ≤ ‖w ^ (H + 1)‖ + ‖w‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [norm_pow, hw1, one_pow]
      _ = 2 := by norm_num
  unfold dirKernel
  rw [norm_mul, one_div, norm_inv, Complex.norm_natCast]
  calc
    (p : ℝ)⁻¹ * ‖∑ t ∈ Icc 1 H, ep p (-(u : ℤ) * (t : ℤ))‖
        ≤ (p : ℝ)⁻¹ * (2 / ‖w - 1‖) := by gcongr
    _ ≤ (p : ℝ)⁻¹ * (2 / (4 * (k : ℝ) / (p : ℝ))) := by gcongr
    _ = 1 / (2 * (k : ℝ)) := by
        field_simp [hppos.ne', hkpos.ne']
        ring

private lemma harmonic_le_one_add_log (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Icc 1 n, (1 / (k : ℝ)) ≤ 1 + Real.log (n : ℝ) := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      simp
    · have hm1 : 1 ≤ m := by omega
      have hsplit : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
        ext k
        simp only [mem_Icc, mem_insert]
        omega
      rw [hsplit, sum_insert (by simp)]
      have hih := ih hm1
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hstep : 1 / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have hratio : Real.log ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤
            (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hmpos hm1pos)
        rw [Real.log_div hmpos.ne' hm1pos.ne'] at hratio
        have hdiff : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) := by
          push_cast
          field_simp [hm1pos.ne']
          ring
        linarith
      linarith

private lemma sum_norm_dirKernel_le (p H : ℕ) (hp : 2 ≤ p) (hH : H < p) :
    ∑ u ∈ range p, ‖dirKernel p H u‖ ≤ 2 + Real.log (p : ℝ) := by
  have hp0 : 0 < p := by omega
  have hrange : range p = insert 0 (Ico 1 p) := by
    ext u
    simp only [mem_range, mem_insert, mem_Ico]
    omega
  rw [hrange, sum_insert (by simp)]
  have h0 : ‖dirKernel p H 0‖ ≤ 1 := norm_dirKernel_zero p H hp0 hH
  have hpos_sum : ∑ u ∈ Ico 1 p, ‖dirKernel p H u‖ ≤
      ∑ u ∈ Ico 1 p, (1 / (2 * ((min u (p - u) : ℕ) : ℝ))) :=
    sum_le_sum fun u hu => norm_dirKernel_pos p H u hp0 (mem_Ico.mp hu).1 (mem_Ico.mp hu).2
  have hsplit_min : ∑ u ∈ Ico 1 p, (1 / (2 * ((min u (p - u) : ℕ) : ℝ))) ≤
      ∑ u ∈ Ico 1 p, (1 / (2 * (u : ℝ)) + 1 / (2 * ((p - u : ℕ) : ℝ))) := by
    refine sum_le_sum fun u hu => ?_
    have hu1 : 1 ≤ u := (mem_Ico.mp hu).1
    have hup : u < p := (mem_Ico.mp hu).2
    by_cases hle : u ≤ p - u
    · have hmin : min u (p - u) = u := min_eq_left hle
      rw [hmin]
      have : (0 : ℝ) ≤ 1 / (2 * ((p - u : ℕ) : ℝ)) := by positivity
      linarith
    · have hmin : min u (p - u) = p - u := min_eq_right (by omega)
      rw [hmin]
      have : (0 : ℝ) ≤ 1 / (2 * (u : ℝ)) := by positivity
      linarith
  have hrev : ∑ u ∈ Ico 1 p, (1 / (2 * ((p - u : ℕ) : ℝ))) =
      ∑ u ∈ Ico 1 p, (1 / (2 * (u : ℝ))) := by
    refine Finset.sum_bij (fun u _ => p - u)
      (fun u hu => mem_Ico.mpr ⟨by have := mem_Ico.mp hu; omega, by have := mem_Ico.mp hu; omega⟩)
      (fun u₁ hu₁ u₂ hu₂ h => by have := mem_Ico.mp hu₁; have := mem_Ico.mp hu₂; omega)
      (fun v hv => ⟨p - v, mem_Ico.mpr ⟨by have := mem_Ico.mp hv; omega,
        by have := mem_Ico.mp hv; omega⟩, by have := mem_Ico.mp hv; omega⟩)
      (fun _ _ => rfl)
  have hcomb : ∑ u ∈ Ico 1 p, (1 / (2 * (u : ℝ)) + 1 / (2 * ((p - u : ℕ) : ℝ))) =
      ∑ u ∈ Ico 1 p, (1 / (u : ℝ)) := by
    rw [sum_add_distrib, hrev, ← sum_add_distrib]
    refine sum_congr rfl fun u _ => by ring
  have hsub : ∑ u ∈ Ico 1 p, (1 / (u : ℝ)) ≤ ∑ k ∈ Icc 1 p, (1 / (k : ℝ)) :=
    sum_le_sum_of_subset_of_nonneg (fun u hu => mem_Icc.mpr ⟨(mem_Ico.mp hu).1, (mem_Ico.mp hu).2.le⟩)
      (fun _ _ _ => by positivity)
  have hharm := harmonic_le_one_add_log p (by omega)
  linarith

private lemma two_add_log_sq_le_rpow {p : ℕ} (hp : 1 ≤ p) {ε : ℝ} (hε : 0 < ε) :
    (2 + Real.log (p : ℝ)) ^ 2 ≤ (2 + 2 / ε) ^ 2 * (p : ℝ) ^ ε := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hpow1 : (1 : ℝ) ≤ (p : ℝ) ^ δ := Real.one_le_rpow hp1 hδ.le
  have hlog_le : Real.log (p : ℝ) ≤ (1 / δ) * (p : ℝ) ^ δ := by
    have hsub := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hp0 δ)
    rw [Real.log_rpow hp0] at hsub
    have hmul : δ * Real.log (p : ℝ) ≤ (p : ℝ) ^ δ := by linarith
    calc
      Real.log (p : ℝ) = (1 / δ) * (δ * Real.log (p : ℝ)) := by field_simp [hδ.ne']
      _ ≤ (1 / δ) * (p : ℝ) ^ δ := by gcongr
  have hlin : 2 + Real.log (p : ℝ) ≤ (2 + 2 / ε) * (p : ℝ) ^ δ := by
    have h1d : 1 / δ = 2 / ε := by dsimp [δ]; field_simp [hε.ne']
    rw [h1d] at hlog_le
    nlinarith [hpow1]
  have hnonneg : 0 ≤ 2 + Real.log (p : ℝ) := add_nonneg (by norm_num) (Real.log_nonneg hp1)
  have hsq : (2 + Real.log (p : ℝ)) ^ 2 ≤ ((2 + 2 / ε) * (p : ℝ) ^ δ) ^ 2 :=
    pow_le_pow_left₀ hnonneg hlin 2
  calc
    (2 + Real.log (p : ℝ)) ^ 2 ≤ ((2 + 2 / ε) * (p : ℝ) ^ δ) ^ 2 := hsq
    _ = (2 + 2 / ε) ^ 2 * ((p : ℝ) ^ δ) ^ 2 := by ring
    _ = (2 + 2 / ε) ^ 2 * (p : ℝ) ^ ε := by
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
      congr 1
      dsimp [δ]
      ring

end FriedlanderIwaniec1985Kl3Box

theorem Conjectures.Goldbach.FriedlanderIwaniec1985IncompleteKl3BoxBound : (letI := Classical.propDecidable;
∀ (ε : ℝ), 0 < ε →
  ∃ (C : ℝ), 0 < C ∧
    ∀ (p H₁ H₂ : ℕ) (a : ℤ),
      Nat.Prime p → ¬ ((p : ℤ) ∣ a) →
      1 ≤ H₁ → H₁ < p → 1 ≤ H₂ → H₂ < p →
      ‖∑ x ∈ Finset.Icc 1 H₁, ∑ y ∈ Finset.Icc 1 H₂,
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            (((x : ℂ) + (y : ℂ) + (a : ℂ) * (((((x * y) ^ (p - 2)) % p : ℕ) : ℝ) : ℂ)) / (p : ℂ)))‖ ≤
        C * ((p : ℝ) ^ ((1 : ℝ) + ε))) := by
  classical
  open Finset FriedlanderIwaniec1985Kl3Box in
  intro ε hε
  refine ⟨3 * (2 + 2 / ε) ^ 2, by positivity, ?_⟩
  intro p H₁ H₂ a hp ha _ hH₁ _ hH₂
  let f : ℕ → ℕ → ℂ := fun x y =>
    ep p ((x : ℤ) + (y : ℤ) + a * (Nat.mod ((x * y) ^ (p - 2)) p : ℤ))
  have hbox : ∑ x ∈ Icc 1 H₁, ∑ y ∈ Icc 1 H₂,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        (((x : ℂ) + (y : ℂ) + (a : ℂ) * (((((x * y) ^ (p - 2)) % p : ℕ) : ℝ) : ℂ)) / (p : ℂ))) =
      ∑ x ∈ Ico 1 p, ∑ y ∈ Ico 1 p,
        (if x ∈ Icc 1 H₁ then (1 : ℂ) else 0) *
        (if y ∈ Icc 1 H₂ then (1 : ℂ) else 0) * f x y := by
    have hsub₁ : Icc 1 H₁ ⊆ Ico 1 p := fun x hx =>
      mem_Ico.mpr ⟨(mem_Icc.mp hx).1, lt_of_le_of_lt (mem_Icc.mp hx).2 hH₁⟩
    have hsub₂ : Icc 1 H₂ ⊆ Ico 1 p := fun y hy =>
      mem_Ico.mpr ⟨(mem_Icc.mp hy).1, lt_of_le_of_lt (mem_Icc.mp hy).2 hH₂⟩
    have hf₁ : (Ico 1 p).filter (fun x => x ∈ Icc 1 H₁) = Icc 1 H₁ := by
      ext x
      simp only [mem_filter, and_iff_right_iff_imp]
      exact fun hx => hsub₁ hx
    have hf₂ : (Ico 1 p).filter (fun y => y ∈ Icc 1 H₂) = Icc 1 H₂ := by
      ext y
      simp only [mem_filter, and_iff_right_iff_imp]
      exact fun hy => hsub₂ hy
    symm
    calc
      ∑ x ∈ Ico 1 p, ∑ y ∈ Ico 1 p,
          (if x ∈ Icc 1 H₁ then (1 : ℂ) else 0) *
          (if y ∈ Icc 1 H₂ then (1 : ℂ) else 0) * f x y
          = ∑ x ∈ Ico 1 p, if x ∈ Icc 1 H₁ then
              (∑ y ∈ Ico 1 p, if y ∈ Icc 1 H₂ then f x y else 0) else 0 := by
            refine sum_congr rfl fun x _ => ?_
            by_cases hx : x ∈ Icc 1 H₁
            · simp only [hx, ite_true, one_mul]
              refine sum_congr rfl fun y _ => ?_
              by_cases hy : y ∈ Icc 1 H₂ <;> simp [hy]
            · simp [hx]
      _ = ∑ x ∈ (Ico 1 p).filter (fun x => x ∈ Icc 1 H₁),
            ∑ y ∈ (Ico 1 p).filter (fun y => y ∈ Icc 1 H₂), f x y := by
            rw [sum_filter]
            refine sum_congr rfl fun x _ => ?_
            by_cases hx : x ∈ Icc 1 H₁
            · simp only [hx, ite_true, sum_filter]
            · simp [hx]
      _ = ∑ x ∈ Icc 1 H₁, ∑ y ∈ Icc 1 H₂, f x y := by rw [hf₁, hf₂]
      _ = _ := by
            refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
            dsimp [f, ep]
            congr 1
            push_cast
            rfl
  have hexp : ∑ x ∈ Ico 1 p, ∑ y ∈ Ico 1 p,
      (if x ∈ Icc 1 H₁ then (1 : ℂ) else 0) *
      (if y ∈ Icc 1 H₂ then (1 : ℂ) else 0) * f x y =
      ∑ u ∈ range p, ∑ v ∈ range p,
        dirKernel p H₁ u * dirKernel p H₂ v * completeTwist p a u v := by
    have h1 : ∀ x ∈ Ico 1 p, ∀ y ∈ Ico 1 p,
        (if x ∈ Icc 1 H₁ then (1 : ℂ) else 0) *
        (if y ∈ Icc 1 H₂ then (1 : ℂ) else 0) * f x y =
        ∑ u ∈ range p, ∑ v ∈ range p,
          dirKernel p H₁ u * dirKernel p H₂ v *
            ep p ((1 + (u : ℤ)) * (x : ℤ) + (1 + (v : ℤ)) * (y : ℤ) +
              a * (Nat.mod ((x * y) ^ (p - 2)) p : ℤ)) := by
      intro x hx y hy
      rw [← indicator_eq_fourier p H₁ x hp.pos hH₁ hx,
          ← indicator_eq_fourier p H₂ y hp.pos hH₂ hy,
          sum_mul_sum, sum_mul]
      refine sum_congr rfl fun u _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun v _ => ?_
      dsimp [f]
      have he : ep p ((u : ℤ) * (x : ℤ)) * ep p ((v : ℤ) * (y : ℤ)) *
          ep p ((x : ℤ) + (y : ℤ) + a * (Nat.mod ((x * y) ^ (p - 2)) p : ℤ)) =
          ep p ((1 + (u : ℤ)) * (x : ℤ) + (1 + (v : ℤ)) * (y : ℤ) +
            a * (Nat.mod ((x * y) ^ (p - 2)) p : ℤ)) := by
        rw [← ep_add, ← ep_add]
        congr 1
        ring
      calc
        dirKernel p H₁ u * ep p ((u : ℤ) * (x : ℤ)) *
            (dirKernel p H₂ v * ep p ((v : ℤ) * (y : ℤ))) *
            ep p ((x : ℤ) + (y : ℤ) + a * (Nat.mod ((x * y) ^ (p - 2)) p : ℤ))
            = dirKernel p H₁ u * dirKernel p H₂ v *
              (ep p ((u : ℤ) * (x : ℤ)) * ep p ((v : ℤ) * (y : ℤ)) *
                ep p ((x : ℤ) + (y : ℤ) + a * (Nat.mod ((x * y) ^ (p - 2)) p : ℤ))) := by ring
        _ = _ := by rw [he]
    calc
      ∑ x ∈ Ico 1 p, ∑ y ∈ Ico 1 p,
          (if x ∈ Icc 1 H₁ then (1 : ℂ) else 0) *
          (if y ∈ Icc 1 H₂ then (1 : ℂ) else 0) * f x y
          = ∑ x ∈ Ico 1 p, ∑ y ∈ Ico 1 p, ∑ u ∈ range p, ∑ v ∈ range p,
              dirKernel p H₁ u * dirKernel p H₂ v *
                ep p ((1 + (u : ℤ)) * (x : ℤ) + (1 + (v : ℤ)) * (y : ℤ) +
                  a * (Nat.mod ((x * y) ^ (p - 2)) p : ℤ)) :=
        sum_congr rfl fun x hx => sum_congr rfl fun y hy => h1 x hx y hy
      _ = ∑ x ∈ Ico 1 p, ∑ u ∈ range p, ∑ y ∈ Ico 1 p, ∑ v ∈ range p,
            dirKernel p H₁ u * dirKernel p H₂ v *
              ep p ((1 + (u : ℤ)) * (x : ℤ) + (1 + (v : ℤ)) * (y : ℤ) +
                a * (Nat.mod ((x * y) ^ (p - 2)) p : ℤ)) :=
        sum_congr rfl fun _ _ => sum_comm
      _ = ∑ u ∈ range p, ∑ x ∈ Ico 1 p, ∑ y ∈ Ico 1 p, ∑ v ∈ range p,
            dirKernel p H₁ u * dirKernel p H₂ v *
              ep p ((1 + (u : ℤ)) * (x : ℤ) + (1 + (v : ℤ)) * (y : ℤ) +
                a * (Nat.mod ((x * y) ^ (p - 2)) p : ℤ)) := sum_comm
      _ = ∑ u ∈ range p, ∑ x ∈ Ico 1 p, ∑ v ∈ range p, ∑ y ∈ Ico 1 p,
            dirKernel p H₁ u * dirKernel p H₂ v *
              ep p ((1 + (u : ℤ)) * (x : ℤ) + (1 + (v : ℤ)) * (y : ℤ) +
                a * (Nat.mod ((x * y) ^ (p - 2)) p : ℤ)) :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
      _ = ∑ u ∈ range p, ∑ v ∈ range p, ∑ x ∈ Ico 1 p, ∑ y ∈ Ico 1 p,
            dirKernel p H₁ u * dirKernel p H₂ v *
              ep p ((1 + (u : ℤ)) * (x : ℤ) + (1 + (v : ℤ)) * (y : ℤ) +
                a * (Nat.mod ((x * y) ^ (p - 2)) p : ℤ)) :=
        sum_congr rfl fun _ _ => sum_comm
      _ = ∑ u ∈ range p, ∑ v ∈ range p,
            dirKernel p H₁ u * dirKernel p H₂ v * completeTwist p a u v := by
        refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
        unfold completeTwist
        rw [mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [mul_sum]
  rw [hbox, hexp]
  have htri : ‖∑ u ∈ range p, ∑ v ∈ range p,
        dirKernel p H₁ u * dirKernel p H₂ v * completeTwist p a u v‖ ≤
      (3 * (p : ℝ)) * (∑ u ∈ range p, ‖dirKernel p H₁ u‖) *
        (∑ v ∈ range p, ‖dirKernel p H₂ v‖) := by
    calc
      ‖∑ u ∈ range p, ∑ v ∈ range p,
          dirKernel p H₁ u * dirKernel p H₂ v * completeTwist p a u v‖
          ≤ ∑ u ∈ range p, ‖∑ v ∈ range p,
              dirKernel p H₁ u * dirKernel p H₂ v * completeTwist p a u v‖ := norm_sum_le _ _
      _ ≤ ∑ u ∈ range p, ∑ v ∈ range p,
            ‖dirKernel p H₁ u * dirKernel p H₂ v * completeTwist p a u v‖ :=
        sum_le_sum fun u _ => norm_sum_le _ _
      _ ≤ ∑ u ∈ range p, ∑ v ∈ range p,
            ‖dirKernel p H₁ u‖ * ‖dirKernel p H₂ v‖ * (3 * (p : ℝ)) := by
        refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
        rw [norm_mul, norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_completeTwist_le p a u v hp ha) (by positivity)
      _ = (3 * (p : ℝ)) * (∑ u ∈ range p, ‖dirKernel p H₁ u‖) *
            (∑ v ∈ range p, ‖dirKernel p H₂ v‖) := by
        have hstep : ∑ u ∈ range p, ∑ v ∈ range p,
              ‖dirKernel p H₁ u‖ * ‖dirKernel p H₂ v‖ * (3 * (p : ℝ)) =
            (∑ u ∈ range p, ‖dirKernel p H₁ u‖) *
              (∑ v ∈ range p, ‖dirKernel p H₂ v‖) * (3 * (p : ℝ)) := by
          simp_rw [← sum_mul]
          refine congrArg (· * (3 * (p : ℝ))) ?_
          rw [sum_mul]
          refine sum_congr rfl fun u _ => ?_
          rw [mul_sum]
        rw [hstep]
        ring
  have hd₁ := sum_norm_dirKernel_le p H₁ hp.two_le hH₁
  have hd₂ := sum_norm_dirKernel_le p H₂ hp.two_le hH₂
  have hlog := two_add_log_sq_le_rpow hp.one_le hε
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hrpow : (p : ℝ) ^ ((1 : ℝ) + ε) = (p : ℝ) * (p : ℝ) ^ ε := by
    rw [Real.rpow_add hppos, Real.rpow_one]
  calc
    ‖∑ u ∈ range p, ∑ v ∈ range p,
        dirKernel p H₁ u * dirKernel p H₂ v * completeTwist p a u v‖
        ≤ (3 * (p : ℝ)) * (∑ u ∈ range p, ‖dirKernel p H₁ u‖) *
          (∑ v ∈ range p, ‖dirKernel p H₂ v‖) := htri
    _ ≤ (3 * (p : ℝ)) * (2 + Real.log (p : ℝ)) * (2 + Real.log (p : ℝ)) := by
        have hnn₁ : 0 ≤ ∑ u ∈ range p, ‖dirKernel p H₁ u‖ := sum_nonneg fun _ _ => norm_nonneg _
        have hnn₂ : 0 ≤ ∑ v ∈ range p, ‖dirKernel p H₂ v‖ := sum_nonneg fun _ _ => norm_nonneg _
        have h2nn : 0 ≤ 2 + Real.log (p : ℝ) := by
          exact add_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hp.one_le))
        have h3p : 0 ≤ 3 * (p : ℝ) := by positivity
        nlinarith [mul_le_mul hd₁ hd₂ hnn₂ h2nn]
    _ = 3 * (p : ℝ) * (2 + Real.log (p : ℝ)) ^ 2 := by ring
    _ ≤ 3 * (p : ℝ) * ((2 + 2 / ε) ^ 2 * (p : ℝ) ^ ε) := by
        exact mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = 3 * (2 + 2 / ε) ^ 2 * ((p : ℝ) * (p : ℝ) ^ ε) := by ring
    _ = 3 * (2 + 2 / ε) ^ 2 * (p : ℝ) ^ ((1 : ℝ) + ε) := by rw [hrpow]
