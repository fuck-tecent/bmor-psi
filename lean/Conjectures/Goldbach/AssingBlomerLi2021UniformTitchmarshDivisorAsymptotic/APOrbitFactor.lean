import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APOrbitJoin

/-! Separate the full part of n supported on the primes of m. -/

noncomputable section
open Dwork.Tau.Mean.Geom Finset
open scoped Classical

namespace TDAP.Complete


open Goldbach.Dyadic2k.HighModulus
open scoped SchwartzMap FourierTransform
open scoped ContDiff Topology

open Fold Filter

variable {x M N Q c n m g e f d s : ℕ} {a Δ : ℤ}


namespace Frame


/-- The largest divisor supported on primes of m. -/
theorem separate (hn : 0 < n) (m : ℕ) :
    ∃ d s k : ℕ, n = d*s ∧ s.Coprime m ∧ d ∣ m^(k+1) := by
  let A := n.divisors.filter (fun u => ∃ k : ℕ, u ∣ m^(k+1))
  have ha : A.Nonempty := ⟨1,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _,hn.ne'⟩,
      0,one_dvd _⟩⟩
  let d := A.max' ha
  obtain ⟨hd,k,hk⟩ := mem_filter.mp (max'_mem A ha)
  obtain ⟨s,h⟩ := Nat.dvd_of_mem_divisors hd
  have hp : 0 < d := Nat.pos_of_mem_divisors hd
  refine ⟨d,s,k,h,?_,hk⟩
  have hv : d * s.gcd m ∈ A := by
    apply mem_filter.mpr
    refine ⟨Nat.mem_divisors.mpr ⟨?_,hn.ne'⟩,k+1,?_⟩
    · rw [h]
      exact Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_left _ _)
    · rw [pow_succ]
      exact Nat.mul_dvd_mul hk (Nat.gcd_dvd_right _ _)
  have hle : d*s.gcd m ≤ d*1 := by rw [mul_one]; exact le_max' A _ hv
  have hs : 0 < s := Nat.pos_of_ne_zero (fun h' => by rw [h',mul_zero] at h;omega)
  exact (Nat.le_of_mul_le_mul_left hle hp).antisymm (Nat.gcd_pos_of_pos_left _ hs)

def clear (x n : ℕ) : Prop := ∀ v : ℕ, v^2 ∣ n → (v:ℝ) ≤ W x

theorem parts (hn : 0 < n) (hsq : clear x n) (hg : (n.gcd m:ℝ) ≤ W x) :
    ∃ d s : ℕ, n = d*s ∧ (d:ℝ) ≤ W x ^ 3 ∧ s.Coprime m ∧ s.Coprime d ∧
      ∀ y, m.Coprime y → d.Coprime y := by
  obtain ⟨d,s,k,h,hsm,hd⟩ := separate hn m
  have hd' : d ∣ n := by rw [h]; exact dvd_mul_right _ _
  have hy (y : ℕ) (hym : m.Coprime y) := (hym.pow_left (k+1)).of_dvd_left hd
  refine ⟨d,s,h,?_,hsm,(hy s hsm.symm).symm,hy⟩
  obtain ⟨v,u,hvu,hsf⟩ := exists_sq_mul_squarefree d
  have hv : v^2 ∣ d := by rw [← hvu]; exact dvd_mul_right _ _
  have hu : u ∣ d := by rw [← hvu]; exact dvd_mul_left _ _
  have hug := Nat.dvd_gcd (hu.trans hd') ((hsf.dvd_pow_iff_dvd (Nat.succ_ne_zero k)).mp
    (hu.trans hd))
  have hh : (u:ℝ) ≤ W x := (Nat.cast_le.mpr
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hn) hug)).trans hg
  have hw : 0 ≤ W x := (Nat.cast_nonneg u).trans hh
  rw [← hvu,Nat.cast_mul,Nat.cast_pow,pow_succ (W x) 2]
  exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg v) (hsq v (hv.trans hd')) 2) hh
    (Nat.cast_nonneg u) (sq_nonneg _)

structure Pad (x M N Q c b : ℕ) (a : ℤ) : Prop where
  box : Box x M N
  near : Near x Q
  basic : Basic x a c b
  large : 100 ≤ L x
  tau : ∀ u : ℕ, u ≤ x^10 → (u.divisors.card:ℝ) ≤ L x

structure Short (N c : ℕ) (a : ℤ) (n : ℕ) : Prop where
  lo : N ≤ 10*n
  hi : n ≤ N
  unit : n.Coprime (cop a c)

variable {b : ℕ}

theorem Short.unitA (h : Short N c a n) : n.Coprime a.natAbs := h.unit.coprime_mul_left_right

theorem Short.unitC (h : Short N c a n) : n.Coprime c :=
  h.unit.of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)

theorem Pad.lone (p : Pad x M N Q c b a) : 1 ≤ L x := one_le_L (by have := p.box.hx;omega)

theorem Pad.wlo (p : Pad x M N Q c b a) : 100 ≤ W x := p.large.trans
  (le_self_pow₀ p.lone (by decide : 10000 ≠ 0))

theorem Pad.qpos (p : Pad x M N Q c b a) : 0 < Q := (p.near.bounds p.box.hx).1

theorem Pad.nlarge (p : Pad x M N Q c b a) (hn : Short N c a n) : 2 ≤ n := by
  have hu : 100 ≤ (N:ℝ) := p.wlo.trans (W_le p.box)
  have hn' : 100 ≤ N := by exact_mod_cast hu
  have := hn.lo
  omega

theorem small_factors : ∀ᶠ x : ℕ in atTop, ∀ {M N Q c n m g e f b : ℕ} {a : ℤ},
    Pad x M N Q c b a → Short N c a n → Short N c a m → n ≠ m →
    clear x n → (n.gcd m:ℝ) ≤ W x → (g:ℤ) ∣ (n:ℤ) - m →
    0 < g → (g:ℝ) ≤ W x → e ∈ a.natAbs.divisors → f ∈ a.natAbs.divisors →
    (e:ℝ) ≤ W x → (f:ℝ) ≤ W x → ∀ {S r : ℝ}, 1 ≤ S → S ≤ P x → r ≤ 2 →
    ‖mass M Q c b n m g e f a S r‖ ≤ (M:ℝ)/W x^17000 := by
  filter_upwards [mass_bound] with x hx
  intro M N Q c n m g e f b a p hn hm hne hsq hgc hg hg₀ hg₁ he hf he₁ hf₁ S r hs hS hr
  obtain ⟨Δ,hΔ⟩ := hg
  obtain ⟨d,s,h,hd,hsm,hsd,hdy⟩ :=
    parts (lt_of_lt_of_le (by decide : 0 < 2) (p.nlarge hn)) hsq hgc
  have h₀ : L x ^ 50 ≤ W x := pow_le_pow_right₀ p.lone (by decide : 50 ≤ 10000)
  have hsf := (hn.unitA.of_dvd_left (show s ∣ n by rw [h];exact dvd_mul_left _ _)).of_dvd_right
    (Nat.dvd_of_mem_divisors hf)
  have pp : Frame x M N Q c a n m g e f d s Δ :=
    ⟨p.box,p.near,p.wlo,p.basic.ha,p.basic.hab.trans (mul_le_mul_of_nonneg_left h₀ (by positivity)),
      p.basic.hc,p.basic.hcb.trans h₀,hn.lo,hn.hi,hm.lo,hm.hi,hΔ,hne,hgc,hn.unitA,hm.unitA,hg₀,
      hg₁,Nat.pos_of_mem_divisors he,he₁,Nat.pos_of_mem_divisors hf,hf₁,h,hd,hsm,hsd⟩
  exact hx pp p.basic.hbc hn.unitC hdy hsf hs hS hr

end Frame

end TDAP.Complete
end
