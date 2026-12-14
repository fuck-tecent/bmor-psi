import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibTDispS2Bad

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.ETwo
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

section
/-! ## Frequency mass in the switching estimate

We use Li, arXiv:2611.29075v2, §11.2, (83)–(87), at κ = 1.
The elementary divisor estimate is SwitchSqrt.tau_le_const_rpow from
WeakChen17693SmallFactorTail.Dispersion.Common, imported via ETwoDI.
-/

open Finset

namespace TwinSwitch.ETwo

/-- Two triples after Cauchy–Schwarz and the surviving modulus and quotient.
See Li, §11.2, formula (83), with the first common factor equal to one. -/
structure MassPoint where
  a₁ : ℕ
  a₁' : ℕ
  a₂ : ℕ
  a₂' : ℕ
  s : ℕ
  h : ℤ
  h' : ℤ
  f : ℤ
  deriving DecidableEq

namespace MassPoint

lemma ext {p q : MassPoint} (h₁ : p.a₁ = q.a₁) (h₁' : p.a₁' = q.a₁')
    (h₂ : p.a₂ = q.a₂) (h₂' : p.a₂' = q.a₂') (hs : p.s = q.s)
    (hh : p.h = q.h) (hh' : p.h' = q.h') (hf : p.f = q.f) : p = q := by
  cases p
  cases q
  simp only [MassPoint.mk.injEq]
  exact ⟨h₁,h₁',h₂,h₂',hs,hh,hh',hf⟩

def K (p : MassPoint) : ℤ :=
  let g := Nat.gcd p.a₂ p.a₂'
  p.h * (p.a₁' * (p.a₂' / g) : ℕ) - p.h' * (p.a₁ * (p.a₂ / g) : ℕ)

def ρ (p : MassPoint) : ℕ := p.a₁ * p.a₁'

def σ (p : MassPoint) : ℕ := p.s * Nat.lcm p.a₂ p.a₂'

def w (p : MassPoint) : ℤ := 2 * p.f * p.K

def key (p : MassPoint) : ℕ × ℕ × ℤ := (p.ρ, p.σ, p.w)

def InBox (p : MassPoint) (T R S H F : ℕ) : Prop :=
  p.a₁ ∈ Icc T (4*T) ∧ p.a₁' ∈ Icc T (4*T) ∧
  p.a₂ ∈ Icc R (2*R) ∧ p.a₂' ∈ Icc R (2*R) ∧
  p.s ∈ Icc S (2*S) ∧
  p.h.natAbs ∈ Icc 1 H ∧ p.h'.natAbs ∈ Icc 1 H ∧ p.f.natAbs ∈ Icc 1 F

end MassPoint

end TwinSwitch.ETwo

namespace TwinSwitch.ETwo

/-- The number of ordered pairs with a common key and common secondary label. -/
def paired {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (U : Finset α) (key : α → β) (tag : α → γ) : Finset (α × α) :=
  (U ×ˢ U).filter fun pq => key pq.1 = key pq.2 ∧ tag pq.1 = tag pq.2

private lemma square_fiber {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (U : Finset α) (key : α → β) (tag : α → γ) (j : β) :
    (((U.filter fun p => key p = j).card : ℝ)) ^ 2 ≤
    (((U.filter fun p => key p = j).image tag).card : ℝ) *
      (((paired U key tag).filter fun pq => key pq.1 = j).card : ℝ) := by
  classical
  let V := U.filter fun p => key p = j
  let I := V.image tag
  let P := (paired U key tag).filter fun pq => key pq.1 = j
  let W := fun b => V.filter fun p => tag p = b
  have hc : (V.card : ℝ) = ∑ b ∈ I, ((W b).card : ℝ) := by
    exact_mod_cast card_eq_sum_card_image tag V
  have he : (∑ b ∈ I, ((W b).card : ℝ)^2) = (P.card : ℝ) := by
    have hm : ∀ pq ∈ P, tag pq.1 ∈ I := by
      rintro ⟨p,q⟩ hpq
      have hpq' : p ∈ U ∧ q ∈ U := mem_product.mp (mem_filter.mp (mem_filter.mp hpq).1).1
      exact mem_image_of_mem tag (mem_filter.mpr ⟨hpq'.1, (mem_filter.mp hpq).2⟩)
    rw [card_eq_sum_card_fiberwise hm, Nat.cast_sum]
    refine sum_congr rfl ?_
    intro b _
    have hset : P.filter (fun pq => tag pq.1 = b) = W b ×ˢ W b := by
      ext ⟨p,q⟩
      simp only [P, paired, W, V, mem_filter, mem_product]
      grind
    rw [hset, card_product, Nat.cast_mul, sq]
  change (V.card : ℝ)^2 ≤ (I.card : ℝ) * (P.card : ℝ)
  rw [hc, ← he]
  exact sq_sum_le_card_mul_sum_sq

theorem square_group_bound {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (U : Finset α) (key : α → β) (tag : α → γ) (J : Finset β)
    {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ j ∈ J, (((U.filter fun p => key p = j).image tag).card : ℝ) ≤ D) :
    (∑ j ∈ J, (((U.filter fun p => key p = j).card : ℝ)) ^ 2) ≤
      D * ((paired U key tag).card : ℝ) := by
  classical
  let P := paired U key tag
  calc
    _ ≤ ∑ j ∈ J, D * ((P.filter fun pq => key pq.1 = j).card : ℝ) :=
      sum_le_sum fun j hj => (square_fiber U key tag j).trans
        (mul_le_mul_of_nonneg_right (h j hj) (Nat.cast_nonneg _))
    _ ≤ D * (P.card : ℝ) := by
      rw [← mul_sum, ← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_filter_le _ _)) hD

theorem card_le_of_real_fibers {α β : Type*} [DecidableEq β]
    (U : Finset α) (f : α → β) (D : ℝ)
    (h : ∀ b ∈ U.image f, ((U.filter fun p => f p = b).card : ℝ) ≤ D) :
    (U.card : ℝ) ≤ ((U.image f).card : ℝ) * D := by
  have hc : (U.card : ℝ) = ∑ b ∈ U.image f, ((U.filter fun p => f p = b).card : ℝ) := by
    exact_mod_cast card_eq_sum_card_image f U
  rw [hc]
  simpa [nsmul_eq_mul] using (sum_le_sum h)

namespace MassPoint

def shape (p : MassPoint) : ℕ × ℕ × ℕ × ℕ × ℕ × ℤ :=
  (p.a₁, p.a₁', p.a₂, p.a₂', p.s, p.f)

def delta (u : MassPoint × MassPoint) : MassPoint :=
  {u.1 with h := u.1.h - u.2.h, h' := u.1.h' - u.2.h'}

/-- Equal shape and frequency force the difference of the two pairs of integers
to lie on the homogeneous line. -/
lemma delta_w_eq_zero {p q : MassPoint} (he : p.key = q.key) (hs : p.shape = q.shape) :
    (delta (p,q)).w = 0 := by
  have hw := (Prod.mk.inj (Prod.mk.inj he).2).2
  simp only [shape, Prod.mk.injEq] at hs
  change p.w = q.w at hw
  simp only [w, K, delta] at hw ⊢
  rw [← hs.1, ← hs.2.1, ← hs.2.2.1, ← hs.2.2.2.1, ← hs.2.2.2.2.2] at hw
  linear_combination hw

end MassPoint

end TwinSwitch.ETwo

namespace TwinSwitch.ETwo

/-- A common divisor bound for every integer appearing in the two Cauchy triples. -/
def DivisorCap (X : ℕ) (D : ℝ) : Prop :=
  1 ≤ D ∧ ∀ n : ℕ, 0 < n → n ≤ 32 * X ^ 4 → ((Nat.divisors n).card : ℝ) ≤ D

theorem exists_divisorCap (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ∃ D : ℝ, DivisorCap X D ∧ D ^ 8 ≤ C * (X : ℝ) ^ ε := by
  obtain ⟨A, hA, hτ⟩ := SwitchSqrt.tau_le_const_rpow (ε/32) (by positivity)
  let B := A * (32 : ℝ) ^ (ε/32)
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B ^ 8, by positivity, ?_⟩
  intro X hX
  let D := A * ((32 : ℝ) * (X : ℝ)^4) ^ (ε / 32)
  have hbound (n : ℕ) (hn : 0 < n) (hnX : n ≤ 32 * X ^ 4) :
      ((Nat.divisors n).card : ℝ) ≤ D := by
    exact (hτ n hn).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hnX) (by positivity)) hA.le)
  have hD := hbound 1 (by norm_num) (by
    have hx4 : 1 ≤ X ^ 4 := Nat.one_le_pow _ _ hX
    omega)
  refine ⟨D, ⟨by simpa using hD, hbound⟩, ?_⟩
  apply le_of_eq
  unfold D B
  rw [Real.mul_rpow (by positivity) (by positivity), ← mul_assoc, mul_pow]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    ← Real.rpow_natCast (X : ℝ), ← Real.rpow_mul (by positivity)]
  congr 1
  norm_num
  ring

end TwinSwitch.ETwo

namespace TwinSwitch.ETwo

def signedRange (N : ℕ) := Icc (-(N : ℤ)) (N : ℤ)

lemma mem_signedRange {m : ℤ} {N : ℕ} (h : m.natAbs ≤ N) : m ∈ signedRange N := by
  exact mem_Icc.mpr (by omega)

lemma card_signedRange {N : ℕ} (hN : 1 ≤ N) : (signedRange N).card ≤ 3 * N := by
  rw [signedRange, Int.card_Icc]
  omega

namespace MassPoint

def diagTag (p : MassPoint) : ℤ × ℕ × ℕ × ℕ × ℤ :=
  (p.h, p.a₁', p.a₂', p.s, p.f)

lemma line_of_w_zero {p : MassPoint} (hf : p.f ≠ 0) (hw : p.w = 0) :
    p.h * (p.a₁' * p.a₂' : ℕ) = p.h' * (p.a₁ * p.a₂ : ℕ) := by
  have hk : p.K = 0 := (mul_eq_zero.mp hw).resolve_left (mul_ne_zero (by norm_num) hf)
  let g := Nat.gcd p.a₂ p.a₂'
  have h₁ : p.a₂' / g * g = p.a₂' := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have h₂ : p.a₂ / g * g = p.a₂ := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have he : p.h * (p.a₁' * (p.a₂' / g) : ℕ) =
      p.h' * (p.a₁ * (p.a₂ / g) : ℕ) := sub_eq_zero.mp hk
  have he' := congrArg (fun x : ℤ => x * g) he
  simpa only [mul_assoc, ← Nat.cast_mul, h₁, h₂] using he'

lemma diag_fiber {X T R S H F : ℕ} {D : ℝ}
    (ht : 1 ≤ T) (hr : 1 ≤ R) (hTX : T ≤ X) (hRX : R ≤ X)
    (hHX : H ≤ 2 * X) (hD : DivisorCap X D)
    (U : Finset MassPoint) (hU : ∀ p ∈ U, p.InBox T R S H F)
    (hw : ∀ p ∈ U, p.w = 0)
    (b : ℤ × ℕ × ℕ × ℕ × ℤ) (hb : b ∈ U.image diagTag) :
    ((U.filter fun p => p.diagTag = b).card : ℝ) ≤ D ^ 2 := by
  classical
  obtain ⟨t, htU, rfl⟩ := mem_image.mp hb
  let m := t.h.natAbs * (t.a₁' * t.a₂')
  have hbox := hU t htU
  simp only [InBox, mem_Icc] at hbox
  have hm : 0 < m := Nat.mul_pos hbox.2.2.2.2.2.1.1
    (Nat.mul_pos (ht.trans hbox.2.1.1) (hr.trans hbox.2.2.2.1.1))
  have hmX : m ≤ 32 * X ^ 4 := by
    calc
      m ≤ (2 * X) * (4 * X * (2 * X)) := by
        unfold m
        exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
      _ = 16 * X ^ 3 := by ring
      _ ≤ 32 * X ^ 4 := Nat.mul_le_mul (by norm_num)
        (Nat.pow_le_pow_right (by omega) (by norm_num))
  let W := U.filter fun p => p.diagTag = t.diagTag
  have hline (p : MassPoint) (hp : p ∈ W) :
      t.h * (t.a₁' * t.a₂' : ℕ) = p.h' * (p.a₁ * p.a₂ : ℕ) := by
    obtain ⟨hpU, hpTag⟩ := mem_filter.mp hp
    have hbp := hU p hpU
    simp only [InBox, mem_Icc] at hbp
    simp only [diagTag, Prod.mk.injEq] at hpTag
    rw [← hpTag.1, ← hpTag.2.1, ← hpTag.2.2.1]
    exact line_of_w_zero (by omega) (hw p hpU)
  have hinj : W.card ≤ (m.divisors ×ˢ m.divisors).card := by
    apply card_le_card_of_injOn (fun p : MassPoint => (p.a₁,p.a₂))
    · intro p hp
      have hp' : m = p.h'.natAbs * (p.a₁ * p.a₂) := by
        simpa [m, Int.natAbs_mul] using congrArg Int.natAbs (hline p hp)
      apply mem_product.mpr
      constructor
      · exact Nat.mem_divisors.mpr ⟨by rw [hp']; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _, hm.ne'⟩
      · exact Nat.mem_divisors.mpr ⟨by rw [hp']; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _, hm.ne'⟩
    · intro p hp q hq heq
      have hb := hU p (mem_filter.mp hp).1
      simp only [InBox, mem_Icc] at hb
      have ha : p.a₁ = q.a₁ ∧ p.a₂ = q.a₂ := Prod.mk.inj heq
      have he := (hline p hp).symm.trans (hline q hq)
      rw [← ha.1, ← ha.2] at he
      have hn : (p.a₁ * p.a₂ : ℕ) ≠ 0 := (Nat.mul_pos
        (ht.trans hb.1.1) (hr.trans hb.2.2.1.1)).ne'
      have hh' := mul_right_cancel₀ (Int.natCast_ne_zero.mpr hn) he
      have hg := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
      simp only [diagTag, Prod.mk.injEq] at hg
      exact MassPoint.ext ha.1 hg.2.1 ha.2 hg.2.2.1 hg.2.2.2.1 hg.1 hh' hg.2.2.2.2
  rw [card_product] at hinj
  calc
    _ ≤ ((m.divisors.card * m.divisors.card : ℕ) : ℝ) := Nat.cast_le.mpr hinj
    _ ≤ D ^ 2 := by
      rw [Nat.cast_mul, sq]
      exact mul_self_le_mul_self (Nat.cast_nonneg _) (hD.2 m hm hmX)

lemma diagonal_bound {X T R S H F : ℕ} {D : ℝ}
    (ht : 1 ≤ T) (hr : 1 ≤ R) (hs : 1 ≤ S) (hh : 1 ≤ H) (hf : 1 ≤ F)
    (hTX : T ≤ X) (hRX : R ≤ X) (hHX : H ≤ 2 * X) (hD : DivisorCap X D)
    (U : Finset MassPoint) (hU : ∀ p ∈ U, p.InBox T R S H F)
    (hw : ∀ p ∈ U, p.w = 0) :
    (U.card : ℝ) ≤ 144 * D^2 * F * S * H * T * R := by
  have htag : U.image diagTag ⊆ signedRange H ×ˢ Icc 1 (4*T) ×ˢ Icc 1 (2*R) ×ˢ
      Icc 1 (2*S) ×ˢ signedRange F := by
    intro b hb
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hb
    have hbp := hU p hp
    simp only [InBox, mem_Icc] at hbp
    simp only [diagTag, mem_product, mem_Icc]
    exact ⟨mem_signedRange (by omega), ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
      ⟨by omega, by omega⟩, mem_signedRange (by omega)⟩
  have hc := card_le_card htag
  simp only [card_product, Nat.card_Icc, Nat.add_sub_cancel] at hc
  have hn : (U.image diagTag).card ≤ 3*H*(4*T*(2*R*(2*S*(3*F)))) :=
    hc.trans (Nat.mul_le_mul (card_signedRange hh) (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (card_signedRange hf)))))
  refine (card_le_of_real_fibers U diagTag (D^2)
    (diag_fiber ht hr hTX hRX hHX hD U hU hw)).trans ?_
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hn)
    (sq_nonneg D)).trans ?_
  push_cast
  exact le_of_eq (by ring)

end MassPoint

end TwinSwitch.ETwo

namespace TwinSwitch.ETwo

def signedDiv (n : ℕ) : Finset ℤ :=
  n.divisors.image (fun x : ℕ => (x : ℤ)) ∪ n.divisors.image (fun x : ℕ => -(x : ℤ))

lemma signedDiv_size (n : ℕ) :
    ((signedDiv n).card : ℝ) ≤ 2 * (n.divisors.card : ℝ) := by
  have h : (signedDiv n).card ≤ n.divisors.card + n.divisors.card :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  rw [two_mul]
  exact_mod_cast h

lemma signedDiv_mem {z w : ℤ} (hw : w ≠ 0) (hz : z ∣ w) :
    z ∈ signedDiv w.natAbs := by
  have hm : z.natAbs ∈ w.natAbs.divisors :=
    Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr hz, by omega⟩
  apply mem_union.mpr
  rcases le_or_gt 0 z with h|h
  · exact Or.inl (mem_image.mpr ⟨z.natAbs, hm, by omega⟩)
  · exact Or.inr (mem_image.mpr ⟨z.natAbs, hm, by omega⟩)

namespace MassPoint

lemma key_sizes {X T R S H F : ℕ}
    (ht : 1 ≤ T) (hr : 1 ≤ R) (hs : 1 ≤ S)
    (hTX : T ≤ X) (hRX : R ≤ X) (hSX : S ≤ X) (hHX : H ≤ X) (hFX : F ≤ X)
    {p : MassPoint} (hbp : p.InBox T R S H F) :
    0 < p.ρ ∧ p.ρ ≤ 32 * X ^ 4 ∧ 0 < p.σ ∧ p.σ ≤ 32 * X ^ 4 ∧ p.w.natAbs ≤ 32 * X ^ 4 := by
  simp only [InBox, mem_Icc] at hbp
  have h₁ : 0 < p.a₁ := by omega
  have h₁' : 0 < p.a₁' := by omega
  have h₂ : 0 < p.a₂ := by omega
  have h₂' : 0 < p.a₂' := by omega
  have hs' : 0 < p.s := by omega
  have hrho : 0 < p.ρ := Nat.mul_pos h₁ h₁'
  have hsig : 0 < p.σ := Nat.mul_pos hs' (Nat.lcm_pos h₂ h₂')
  refine ⟨hrho, ?_, hsig, ?_, ?_⟩
  · calc
      p.ρ ≤ 4 * X * (4 * X) := Nat.mul_le_mul (by omega) (by omega)
      _ = 16 * X ^ 2 := by ring
      _ ≤ 32 * X ^ 4 := Nat.mul_le_mul (by norm_num)
        (Nat.pow_le_pow_right (by omega) (by norm_num))
  · have hl : Nat.lcm p.a₂ p.a₂' ≤ p.a₂ * p.a₂' :=
      Nat.le_of_dvd (Nat.mul_pos h₂ h₂')
        (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
    calc
      p.σ ≤ 2 * X * (2 * X * (2 * X)) :=
        Nat.mul_le_mul (by omega) (hl.trans (Nat.mul_le_mul (by omega) (by omega)))
      _ = 8 * X ^ 3 := by ring
      _ ≤ 32 * X ^ 4 := Nat.mul_le_mul (by norm_num)
        (Nat.pow_le_pow_right (by omega) (by norm_num))
  · have hk : p.K.natAbs ≤ X * (4 * X * (2 * X)) + X * (4 * X * (2 * X)) := by
      refine (Int.natAbs_sub_le _ _).trans ?_
      simp only [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.add_le_add
        (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) ((Nat.div_le_self _ _).trans (by omega))))
        (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) ((Nat.div_le_self _ _).trans (by omega))))
    rw [w, Int.natAbs_mul, Int.natAbs_mul]
    calc
      _ ≤ 2 * X * (X * (4 * X * (2 * X)) + X * (4 * X * (2 * X))) :=
        Nat.mul_le_mul (Nat.mul_le_mul le_rfl (by omega)) hk
      _ = 32 * X ^ 4 := by ring

/-- The two factors of ρ, the three divisors of σ, and the signed divisor of w. -/
lemma shape_image_bound {X T R S H F : ℕ} {D : ℝ}
    (ht : 1 ≤ T) (hr : 1 ≤ R) (hs : 1 ≤ S)
    (hTX : T ≤ X) (hRX : R ≤ X) (hSX : S ≤ X) (hHX : H ≤ X) (hFX : F ≤ X)
    (hD : DivisorCap X D)
    (U : Finset MassPoint) (hU : ∀ p ∈ U, p.InBox T R S H F)
    (j : ℕ × ℕ × ℤ) (hj : j.2.2 ≠ 0) :
    (((U.filter fun p => p.key = j).image shape).card : ℝ) ≤ 2 * D ^ 6 := by
  classical
  by_cases hne : (U.filter fun p => p.key = j).Nonempty
  · obtain ⟨t, ht'⟩ := hne
    obtain ⟨htU, rfl⟩ := mem_filter.mp ht'
    change t.w ≠ 0 at hj
    obtain ⟨hρ, hρX, hσ, hσX, hwX⟩ := key_sizes ht hr hs hTX hRX hSX hHX hFX (hU t htU)
    have hsub : (U.filter fun p => p.key = t.key).image shape ⊆
        t.ρ.divisors ×ˢ t.ρ.divisors ×ˢ t.σ.divisors ×ˢ t.σ.divisors ×ˢ
          t.σ.divisors ×ˢ signedDiv t.w.natAbs := by
      intro b hb
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hb
      have he := (mem_filter.mp hp).2
      simp only [key, Prod.mk.injEq] at he
      rw [← he.1, ← he.2.1, ← he.2.2]
      have hρp : p.ρ ≠ 0 := he.1.trans_ne hρ.ne'
      have hσp : p.σ ≠ 0 := he.2.1.trans_ne hσ.ne'
      simp only [shape, mem_product]
      exact ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, hρp⟩,
        Nat.mem_divisors.mpr ⟨dvd_mul_left _ _, hρp⟩,
        Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_right (Nat.dvd_lcm_left _ _) _, hσp⟩,
        Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_right (Nat.dvd_lcm_right _ _) _, hσp⟩,
        Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, hσp⟩,
        signedDiv_mem (he.2.2.trans_ne hj) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)⟩
    have hrho := hD.2 t.ρ hρ hρX
    have hsig := hD.2 t.σ hσ hσX
    have hw := (signedDiv_size t.w.natAbs).trans
      (mul_le_mul_of_nonneg_left (hD.2 t.w.natAbs (by omega) hwX) (by norm_num))
    have hd : 0 ≤ D := le_trans zero_le_one hD.1
    refine (Nat.cast_le (α := ℝ) |>.mpr (card_le_card hsub)).trans ?_
    simp only [card_product, Nat.cast_mul]
    calc
      _ ≤ D * (D * (D * (D * (D * (2 * D))))) := by gcongr
      _ = 2 * D^6 := by ring
  · rw [not_nonempty_iff_eq_empty.mp hne]
    simp only [image_empty, card_empty, Nat.cast_zero]
    positivity

end MassPoint

end TwinSwitch.ETwo

namespace TwinSwitch.ETwo.MassPoint

lemma full_box_bound {T R S H F : ℕ}
    (ht : 1 ≤ T) (hr : 1 ≤ R) (hs : 1 ≤ S) (hh : 1 ≤ H) (hf : 1 ≤ F)
    (U : Finset MassPoint) (hU : ∀ p ∈ U, p.InBox T R S H F) :
    (U.card : ℝ) ≤ 3456 * F * S * (H : ℝ)^2 * (T : ℝ)^2 * (R : ℝ)^2 := by
  have hinj : U.card ≤
      (Icc 1 (4*T) ×ˢ Icc 1 (4*T) ×ˢ Icc 1 (2*R) ×ˢ Icc 1 (2*R) ×ˢ
        Icc 1 (2*S) ×ˢ signedRange H ×ˢ signedRange H ×ˢ signedRange F).card := by
    apply card_le_card_of_injOn (fun p : MassPoint =>
      (p.a₁, p.a₁', p.a₂, p.a₂', p.s, p.h, p.h', p.f))
    · intro p hp
      have hbp := hU p hp
      simp only [InBox, mem_Icc] at hbp
      simp only [Finset.mem_coe, mem_product, mem_Icc]
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
        ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
        mem_signedRange (by omega), mem_signedRange (by omega), mem_signedRange (by omega)⟩
    · intro p _ q _ he
      simp only [Prod.mk.injEq] at he
      exact MassPoint.ext he.1 he.2.1 he.2.2.1 he.2.2.2.1 he.2.2.2.2.1
        he.2.2.2.2.2.1 he.2.2.2.2.2.2.1 he.2.2.2.2.2.2.2
  simp only [card_product, Nat.card_Icc, Nat.add_sub_cancel] at hinj
  have hh' := card_signedRange hh
  have hf' := card_signedRange hf
  have hn : U.card ≤ 4*T*(4*T*(2*R*(2*R*(2*S*(3*H*(3*H*(3*F))))))) :=
    hinj.trans (by gcongr)
  refine (Nat.cast_le (α := ℝ) |>.mpr hn).trans ?_
  push_cast
  exact le_of_eq (by ring)

/-- Distinct points in a common shape and frequency fiber give a nonzero
solution of the homogeneous equation with both integer ranges doubled. -/
lemma delta_in_box {T R S H F : ℕ} (ht : 1 ≤ T) (hr : 1 ≤ R)
    {p q : MassPoint} (hp : p.InBox T R S H F) (hq : q.InBox T R S H F)
    (he : p.key = q.key) (hs : p.shape = q.shape) (hne : p ≠ q) :
    (delta (p,q)).InBox T R S (2*H) F := by
  have hw := delta_w_eq_zero he hs
  have hf : (delta (p,q)).f ≠ 0 := by
    change p.f ≠ 0
    have := (mem_Icc.mp hp.2.2.2.2.2.2.2).1
    omega
  have heq := line_of_w_zero hf hw
  simp only [delta] at heq
  have hp₁ : p.a₁ * p.a₂ ≠ 0 :=
    (Nat.mul_pos (ht.trans (mem_Icc.mp hp.1).1) (hr.trans (mem_Icc.mp hp.2.2.1).1)).ne'
  have hp₂ : p.a₁' * p.a₂' ≠ 0 :=
    (Nat.mul_pos (ht.trans (mem_Icc.mp hp.2.1).1) (hr.trans (mem_Icc.mp hp.2.2.2.1).1)).ne'
  have hn : ¬(p.h = q.h ∧ p.h' = q.h') := by
    intro h
    simp only [shape, Prod.mk.injEq] at hs
    exact hne (MassPoint.ext hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1
      h.1 h.2 hs.2.2.2.2.2)
  have hn₁ : p.h ≠ q.h := by
    intro h
    rw [h, sub_self, zero_mul] at heq
    exact hn ⟨h, sub_eq_zero.mp ((mul_eq_zero.mp heq.symm).resolve_right (Int.natCast_ne_zero.mpr hp₁))⟩
  have hn₂ : p.h' ≠ q.h' := by
    intro h
    rw [h, sub_self, zero_mul] at heq
    exact hn₁ (sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right (Int.natCast_ne_zero.mpr hp₂)))
  simp only [InBox, mem_Icc, delta] at hp hq ⊢
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, hp.2.2.2.2.2.2.2⟩

lemma delta_injective {p q p' q' : MassPoint}
    (hs : p.shape = q.shape) (hs' : p'.shape = q'.shape)
    (he : (p.h,p.h',delta (p,q)) = (p'.h,p'.h',delta (p',q'))) :
    (p,q) = (p',q') := by
  obtain ⟨hh,he⟩ := Prod.mk.inj he
  obtain ⟨hh',hd⟩ := Prod.mk.inj he
  simp only [delta, MassPoint.mk.injEq] at hd
  have hp : p = p' := MassPoint.ext hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1
    hd.2.2.2.2.1 hh hh' hd.2.2.2.2.2.2.2
  subst p'
  have heq := hs.symm.trans hs'
  simp only [shape, Prod.mk.injEq] at heq
  have hq : q = q' := MassPoint.ext heq.1 heq.2.1 heq.2.2.1 heq.2.2.2.1 heq.2.2.2.2.1
      (by omega) (by omega) heq.2.2.2.2.2
  rw [hq]

set_option maxHeartbeats 600000 in
lemma paired_bound {X T R S H F : ℕ} {D : ℝ}
    (ht : 1 ≤ T) (hr : 1 ≤ R) (hs : 1 ≤ S) (hh : 1 ≤ H) (hf : 1 ≤ F)
    (hTX : T ≤ X) (hRX : R ≤ X) (hHX : H ≤ X) (hD : DivisorCap X D)
    (U : Finset MassPoint) (hU : ∀ p ∈ U, p.InBox T R S H F) :
    ((paired U key shape).card : ℝ) ≤ 3456 * F * S * (H : ℝ)^2 * (T : ℝ)^2 * (R : ℝ)^2 +
      2592 * D^2 * F * S * (H : ℝ)^3 * T * R := by
  let P := paired U key shape
  let V := P.filter fun pq => pq.1 ≠ pq.2
  let W := V.image delta
  have hW : ∀ p ∈ W, p.InBox T R S (2 * H) F ∧ p.w = 0 := by
    intro p hp
    obtain ⟨⟨q,r⟩,hq,rfl⟩ := mem_image.mp hp
    obtain ⟨hP,hne⟩ := mem_filter.mp hq
    obtain ⟨hqr,he,he'⟩ := mem_filter.mp hP
    obtain ⟨hq,hr'⟩ := mem_product.mp hqr
    exact ⟨delta_in_box ht hr (hU q hq) (hU r hr') he he' hne, delta_w_eq_zero he he'⟩
  have hwcard := diagonal_bound ht hr hs (show 1 ≤ 2*H by omega) hf
    hTX hRX (by omega) hD W (fun p hp => (hW p hp).1) (fun p hp => (hW p hp).2)
  have hvinj : V.card ≤ (signedRange H ×ˢ signedRange H ×ˢ W).card := by
    apply card_le_card_of_injOn (fun pq : MassPoint × MassPoint => (pq.1.h,pq.1.h',delta pq))
    · intro pq hpq
      have hp := hU pq.1 (mem_product.mp (mem_filter.mp (mem_filter.mp hpq).1).1).1
      exact mem_product.mpr ⟨mem_signedRange (mem_Icc.mp hp.2.2.2.2.2.1).2, mem_product.mpr
        ⟨mem_signedRange (mem_Icc.mp hp.2.2.2.2.2.2.1).2, mem_image_of_mem _ hpq⟩⟩
    · rintro ⟨p,q⟩ hp ⟨p',q'⟩ hp' he
      exact delta_injective (mem_filter.mp (mem_filter.mp hp).1).2.2
        (mem_filter.mp (mem_filter.mp hp').1).2.2 he
  have hvcard : (V.card : ℝ) ≤ 2592 * D^2 * F * S * (H : ℝ)^3 * T * R := by
    rw [card_product, card_product] at hvinj
    have hn := hvinj.trans (Nat.mul_le_mul (card_signedRange hh)
      (Nat.mul_le_mul (card_signedRange hh) le_rfl))
    refine (Nat.cast_le (α := ℝ) |>.mpr hn).trans ?_
    rw [Nat.cast_mul, Nat.cast_mul (3*H) W.card]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwcard
      (Nat.cast_nonneg (3*H))) (Nat.cast_nonneg (3*H))).trans ?_
    push_cast
    exact le_of_eq (by ring)
  have hsub : P ⊆ U.image (fun p => (p,p)) ∪ V := by
    rintro ⟨p,q⟩ hp
    by_cases he : p = q
    · subst q
      exact mem_union_left _ (mem_image.mpr
        ⟨p,(mem_product.mp (mem_filter.mp hp).1).1,rfl⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,he⟩)
  have hn : P.card ≤ U.card + V.card :=
    (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right card_image_le _))
  refine (Nat.cast_le (α := ℝ) |>.mpr hn).trans ?_
  rw [Nat.cast_add]
  exact add_le_add (full_box_bound ht hr hs hh hf U hU) hvcard

end TwinSwitch.ETwo.MassPoint

namespace TwinSwitch.ETwo

private lemma combine_square_bound (T R S H F : ℝ) (hT : 0 < T) (hR : 0 < R)
    (hS : 0 ≤ S) (hH : 0 ≤ H) (hF : 0 ≤ F) (D C : ℝ)
    (hD : 1 ≤ D) (hC : 6912 * D^8 ≤ C) :
    2 * D^6 * (3456 * F * S * H^2 * T^2 * R^2 + 2592 * D^2 * F * S * H^3 * T * R) ≤
      C * F * S * H^2 * T^2 * R^2 * (1 + H/(T*R)) := by
  have hd : 0 ≤ D := zero_le_one.trans hD
  have hc₁ : 6912 * D^6 ≤ C :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD (by norm_num : 6 ≤ 8))
      (by norm_num)) hC
  have hc₂ : 5184 * D^8 ≤ C :=
    le_trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity : 0 ≤ D^8)) hC
  calc
    _ = 6912 * D^6 * (F*S*H^2*T^2*R^2) + 5184 * D^8 * (F*S*H^3*T*R) := by ring
    _ ≤ C * (F*S*H^2*T^2*R^2) + C * (F*S*H^3*T*R) :=
      (add_le_add) (mul_le_mul_of_nonneg_right hc₁ (by positivity))
        (mul_le_mul_of_nonneg_right hc₂ (by positivity))
    _ = _ := by field_simp

/-- Diagonal mass and square mass of nonzero coefficient fibers in Li §11.2,
(84) and (87), before substitution of the auxiliary scales.
All additional support restrictions can be imposed by choosing U. -/
theorem mass_bounds (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X T R S H F : ℕ),
      1 ≤ T → 1 ≤ R → 1 ≤ S → 1 ≤ H → 1 ≤ F →
      T ≤ X → R ≤ X → S ≤ X → H ≤ X → F ≤ X →
      ∀ (U : Finset MassPoint), (∀ p ∈ U, p.InBox T R S H F) →
      ((U.filter (fun p => p.w = 0)).card : ℝ) ≤ C * (X : ℝ)^ε * F * S * H * T * R ∧
      ∀ (J : Finset (ℕ × ℕ × ℤ)), (∀ j ∈ J, j.2.2 ≠ 0) →
        (∑ j ∈ J, ((U.filter (fun p => p.key = j)).card : ℝ)^2) ≤
          C * (X : ℝ)^ε * F * S * (H : ℝ)^2 * (T : ℝ)^2 * (R : ℝ)^2 *
            (1 + (H : ℝ)/(T*R)) := by
  obtain ⟨A,hA,hcap⟩ := exists_divisorCap ε hε
  refine ⟨6912 * A, by positivity, ?_⟩
  intro X T R S H F ht hr hs hh hf hTX hRX hSX hHX hFX U hU
  obtain ⟨D,hD,hpow⟩ := hcap X (ht.trans hTX)
  have hd : 0 ≤ D := zero_le_one.trans hD.1
  have hscale : 6912 * D^8 ≤ 6912 * A * (X : ℝ)^ε := by
    rw [mul_assoc 6912 A]
    exact mul_le_mul_of_nonneg_left hpow (by norm_num)
  constructor
  · refine (MassPoint.diagonal_bound ht hr hs hh hf hTX hRX (by omega) hD
      (U.filter (fun p => p.w = 0)) (fun p hp => hU p (mem_filter.mp hp).1)
      (fun _ hp => (mem_filter.mp hp).2)).trans ?_
    have hsmall : 144 * D^2 ≤ 6912 * A * (X : ℝ)^ε := by
      refine le_trans ?_ hscale
      exact mul_le_mul (by norm_num) (pow_le_pow_right₀ hD.1 (by norm_num))
        (sq_nonneg D) (by norm_num)
    gcongr
  · intro J hJ
    refine (square_group_bound U MassPoint.key MassPoint.shape J
      (by positivity : 0 ≤ 2 * D^6) (fun j hj =>
        MassPoint.shape_image_bound ht hr hs hTX hRX hSX hHX hFX hD U hU j (hJ j hj))).trans ?_
    refine (mul_le_mul_of_nonneg_left
      (MassPoint.paired_bound ht hr hs hh hf hTX hRX hHX hD U hU)
      (by positivity : 0 ≤ 2 * D^6)).trans ?_
    exact combine_square_bound T R S H F (by positivity) (by positivity)
      (by positivity) (by positivity) (by positivity) D _ hD.1 hscale

private lemma norm_filtered_le {U : Finset MassPoint} {v : MassPoint → ℂ} {B : ℝ}
    (hv : ∀ p ∈ U, ‖v p‖ ≤ B)
    (P : MassPoint → Prop) [DecidablePred P] :
    ‖∑ p ∈ U.filter P, v p‖ ≤ (U.filter P).card * B := by
  refine (norm_sum_le _ _).trans ?_
  simpa only [sum_const, nsmul_eq_mul] using
    (sum_le_sum (s := U.filter P) (fun p hp => hv p (mem_filter.mp hp).1))

theorem weighted_mass_bounds (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X T R S H F : ℕ),
      1 ≤ T → 1 ≤ R → 1 ≤ S → 1 ≤ H → 1 ≤ F →
      T ≤ X → R ≤ X → S ≤ X → H ≤ X → F ≤ X →
      ∀ (U : Finset MassPoint), (∀ p ∈ U, p.InBox T R S H F) →
      ∀ (v : MassPoint → ℂ) (B : ℝ), 0 ≤ B → (∀ p ∈ U, ‖v p‖ ≤ B) →
      ‖∑ p ∈ U.filter (fun p => p.w = 0), v p‖ ≤ C * (X : ℝ)^ε * F * S * H * T * R * B ∧
      ∀ (J : Finset (ℕ × ℕ × ℤ)), (∀ j ∈ J, j.2.2 ≠ 0) →
        (∑ j ∈ J, ‖∑ p ∈ U.filter (fun p => p.key = j), v p‖^2) ≤
          C * (X : ℝ)^ε * F * S * (H : ℝ)^2 * (T : ℝ)^2 * (R : ℝ)^2 *
            (1 + (H : ℝ)/(T*R)) * B^2 := by
  obtain ⟨C,hC,h⟩ := mass_bounds ε hε
  refine ⟨C,hC,?_⟩
  intro X T R S H F ht hr hs hh hf hTX hRX hSX hHX hFX U hU v B hB hv
  obtain ⟨h₁,h₂⟩ := h X T R S H F ht hr hs hh hf hTX hRX hSX hHX hFX U hU
  refine ⟨(norm_filtered_le hv _).trans (mul_le_mul_of_nonneg_right h₁ hB), ?_⟩
  intro J hJ
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h₂ J hJ) (sq_nonneg B))
  rw [sum_mul]
  refine sum_le_sum ?_
  intro j _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_filtered_le hv _) _

end TwinSwitch.ETwo

namespace TwinSwitch.ETwo

noncomputable def massBudget (N : ℝ) (T R S H F : ℕ) : ℝ :=
  (F : ℝ) * S * H * T * R * N^2 +
    Real.sqrt ((N^2 * (R : ℝ)^8 * (S : ℝ)^6 + N^3 * (R : ℝ)^5 * (S : ℝ)^3 * Real.sqrt S) *
      F * S * (H : ℝ)^2 * (T : ℝ)^2 * (R : ℝ)^2 * (1 + (H : ℝ)/(T*R)))

end TwinSwitch.ETwo

namespace TwinSwitch.ETwo

private lemma mass_cost_small {R S M N Q Z : ℝ}
    (hN : 0 ≤ N)
    (h8 : Q * R^8 * S^7 * Z^2 ≤ M^2 * N)
    (h5 : Q * R^5 * S^4 * Real.sqrt S * Z^2 ≤ M^2) :
    Q * S * Z^2 * (N^2 * R^8 * S^6 + N^3 * R^5 * S^3 * Real.sqrt S) ≤ 2 * M^2 * N^3 := by
  calc
    _ = N^2 * (Q * R^8 * S^7 * Z^2) + N^3 * (Q * R^5 * S^4 * Real.sqrt S * Z^2) := by ring
    _ ≤ N^2 * (M^2 * N) + N^3 * M^2 :=
      (add_le_add) (mul_le_mul_of_nonneg_left h8 (sq_nonneg _))
        (mul_le_mul_of_nonneg_left h5 (by positivity))
    _ = _ := by ring

private lemma mass_diag_small {T R S H F M N Q Y Z : ℝ}
    (ht : 0 < T) (hr : 0 < R) (hs : 0 < S) (hh : 0 ≤ H)
    (hm : 0 < M) (hn : 0 < N) (hq : 0 < Q) (hy : 0 < Y) (hz : 0 < Z)
    (heq : T = R*S) (hH : H ≤ Y*Q*T^2/M) (hF : F ≤ 3*N/Q)
    (hNSZ : N*S*Z ≤ M) :
    S * (F*S*H*T*R*N^2) ≤ 3 * Y * T^4 * N^2 / Z := by
  calc
    _ ≤ S * ((3*N/Q)*S*(Y*Q*T^2/M)*T*R*N^2) := by gcongr
    _ = 3 * Y * T^4 * N^2 / Z * (N*S*Z/M) := by
      rw [heq]
      field_simp
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one hm).mpr hNSZ)

private lemma mass_spectral_small {T R S H F M N Q Y Z D : ℝ}
    (ht : 0 < T) (hr : 0 < R) (hs : 0 < S) (hh : 0 ≤ H) (hf : 0 ≤ F)
    (hm : 0 < M) (hn : 0 < N) (hq : 0 < Q) (hy : 0 < Y) (hz : 0 < Z)
    (heq : T = R*S) (hH : H ≤ Y*Q*T^2/M) (hF : F ≤ 3*N/Q)
    (hQN : Q ≤ N) (hNSZ : N*S*Z ≤ M) (hYZ : Y ≤ Z)
    (hd : 0 ≤ D) (hcost : Q*S*Z^2*D ≤ 2*M^2*N^3) :
    S * Real.sqrt (D*F*S*H^2*T^2*R^2*(1+H/(T*R))) ≤ 4 * Y * T^4 * N^2 / Z := by
  have hratio : 1 + H/(T*R) ≤ 2 := by
    have h : H/(T*R) ≤ 1 := by
      calc
        _ ≤ (Y*Q*T^2/M)/(T*R) := by gcongr
        _ = Q*S*Y/M := by rw [heq]; field_simp
        _ ≤ 1 := (div_le_one hm).mpr ((show Q*S*Y ≤ N*S*Z by gcongr).trans hNSZ)
    linarith only [h]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  calc
    _ ≤ S^2 * (D*(3*N/Q)*S*(Y*Q*T^2/M)^2*T^2*R^2*2) := by gcongr
    _ = Q*S*Z^2*D * (6 * Y^2 * T^8 * N / (M^2 * Z^2)) := by
      rw [heq]
      field_simp; ring
    _ ≤ 2*M^2*N^3 * (6 * Y^2 * T^8 * N / (M^2 * Z^2)) :=
      mul_le_mul_of_nonneg_right hcost (by positivity)
    _ = 12 * (Y * T^4 * N^2 / Z)^2 := by field_simp; norm_num
    _ ≤ 16 * (Y * T^4 * N^2 / Z)^2 := by gcongr; norm_num
    _ = (4 * Y * T^4 * N^2 / Z)^2 := by ring

/-- Substituting the κ = 1 parameter inequalities into the complete mass budget. -/
theorem massBudget_le (T R S H F : ℕ) (M N Q Y Z : ℝ)
    (ht : 1 ≤ T) (hr : 1 ≤ R) (hs : 1 ≤ S) (hh : 1 ≤ H) (hf : 1 ≤ F)
    (hm : 1 ≤ M) (hn : 1 ≤ N) (hq : 1 ≤ Q) (hy : 1 ≤ Y) (hz : 1 ≤ Z)
    (heq : T = R*S) (hH : (H : ℝ) ≤ Y*Q*(T : ℝ)^2/M) (hF : (F : ℝ) ≤ 3*N/Q)
    (hQN : Q ≤ N) (hNSZ : N*S*Z ≤ M)
    (h8 : Q * (R : ℝ)^8 * (S : ℝ)^7 * Z^2 ≤ M^2*N)
    (h5 : Q * (R : ℝ)^5 * (S : ℝ)^4 * Real.sqrt S * Z^2 ≤ M^2)
    (hYZ : Y ≤ Z) :
    (S : ℝ) * massBudget N T R S H F ≤ 10 * Y * (T : ℝ)^4 * N^2 / Z := by
  have he : (T : ℝ) = (R : ℝ)*S := by exact_mod_cast heq
  have ht' : 0 < (T : ℝ) := by positivity
  have hr' : 0 < (R : ℝ) := by positivity
  have hs' : 0 < (S : ℝ) := by positivity
  have hh' : 0 ≤ (H : ℝ) := le_trans zero_le_one (by exact_mod_cast hh)
  have hf' : 0 ≤ (F : ℝ) := le_trans zero_le_one (by exact_mod_cast hf)
  have hδ := mass_diag_small ht' hr' hs' hh' (zero_lt_one.trans_le hm)
    (zero_lt_one.trans_le hn) (zero_lt_one.trans_le hq) (zero_lt_one.trans_le hy)
    (zero_lt_one.trans_le hz) he hH hF hNSZ
  have hcost := mass_cost_small (zero_le_one.trans hn) h8 h5
  have hD := mass_spectral_small ht' hr' hs' hh' hf' (zero_lt_one.trans_le hm)
    (zero_lt_one.trans_le hn) (zero_lt_one.trans_le hq) (zero_lt_one.trans_le hy)
    (zero_lt_one.trans_le hz) he hH hF hQN hNSZ hYZ (by positivity) hcost
  rw [massBudget, mul_add]
  refine (add_le_add hδ hD).trans ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by
    calc
      _ = 7 * Y * (T : ℝ)^4 * N^2 := by ring
      _ ≤ _ := by gcongr; norm_num) (zero_le_one.trans hz)

end TwinSwitch.ETwo

namespace TwinSwitch.ETwo

/-- Sizes for the frequency blocks after the second Cauchy inequality. -/
structure MassScales (x : ℝ) (T R S H F : ℕ) : Prop where
  ht : 1 ≤ T
  hr : 1 ≤ R
  hs : 1 ≤ S
  hh : 1 ≤ H
  hf : 1 ≤ F
  eq : T = R * S
  lower : x ^ (16/1000 : ℝ) ≤ (T : ℝ)^2 / 2
  upper : 16 * (T : ℝ)^2 ≤ x
  upper' : 8 * (R : ℝ)^2 * S ≤ x
  small : 256 * H * F ≤ T^2

lemma MassScales.floor_bounds {x : ℝ} {T R S H F : ℕ}
    (m : MassScales x T R S H F) :
    T ≤ ⌊x⌋₊ ∧ R ≤ ⌊x⌋₊ ∧ S ≤ ⌊x⌋₊ ∧ H ≤ ⌊x⌋₊ ∧ F ≤ ⌊x⌋₊ := by
  have ht2 : T^2 ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; nlinarith [m.upper])
  have ht : T ≤ ⌊x⌋₊ := (Nat.le_self_pow (by norm_num : 2 ≠ 0) _).trans ht2
  have hr : R ≤ T := m.eq.symm ▸ (Nat.le_mul_of_pos_right _ m.hs)
  have hs : S ≤ T := m.eq.symm ▸ (Nat.le_mul_of_pos_left _ m.hr)
  have hh : H ≤ 256 * H * F :=
    (show H ≤ 256 * H by omega).trans (Nat.le_mul_of_pos_right _ m.hf)
  have hf : F ≤ 256 * H * F := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by norm_num) m.hh)
  exact ⟨ht,hr.trans ht,hs.trans ht,hh.trans (m.small.trans ht2),hf.trans (m.small.trans ht2)⟩

def dyStart (n : ℕ) : ℕ := 2 ^ Nat.log 2 n

lemma dyStart_pos (n : ℕ) : 1 ≤ dyStart n := Nat.one_le_pow _ _ (by norm_num)

lemma dyStart_le {n : ℕ} (hn : 0 < n) : dyStart n ≤ n := Nat.pow_log_le_self 2 hn.ne'

lemma le_twice_dyStart (n : ℕ) : n ≤ 2 * dyStart n := by
  simpa [dyStart, pow_succ, mul_comm] using
    (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n).le

lemma mem_dyStart_window {n : ℕ} (hn : 0 < n) :
    n ∈ diWindow (dyStart n : ℝ) := by
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hn,
    Nat.le_floor (by exact_mod_cast le_twice_dyStart n)⟩, Nat.cast_le.mpr (dyStart_le hn)⟩

structure MassTile where
  u : ℕ
  v : ℕ
  k : ℕ
  neg : Bool
  deriving DecidableEq

namespace MassPoint

def tile (p : MassPoint) : MassTile :=
  ⟨dyStart p.ρ, dyStart p.σ, dyStart p.w.natAbs, decide (p.w < 0)⟩

lemma frequency_gcd_bound {T R S H F : ℕ} {p : MassPoint} (hp : p.InBox T R S H F) :
    p.w.natAbs * Nat.gcd p.a₂ p.a₂' ≤ 32 * H * F * T * R := by
  let g := Nat.gcd p.a₂ p.a₂'
  have h₁ : p.a₂' / g * g = p.a₂' := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have h₂ : p.a₂ / g * g = p.a₂ := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hkg : p.K * (g : ℤ) =
      p.h * (p.a₁' * p.a₂' : ℕ) - p.h' * (p.a₁ * p.a₂ : ℕ) := by
    unfold K
    simp only [sub_mul, mul_assoc, ← Nat.cast_mul, h₁, h₂, g]
  have hk : p.K.natAbs * g ≤ H * (4*T*(2*R)) + H * (4*T*(2*R)) := by
    have h := congrArg Int.natAbs hkg
    rw [Int.natAbs_mul, Int.natAbs_natCast] at h
    rw [h]
    refine (Int.natAbs_sub_le _ _).trans ?_
    simp only [Int.natAbs_mul, Int.natAbs_natCast]
    simp only [InBox, mem_Icc] at hp
    exact Nat.add_le_add (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega)))
      (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega)))
  rw [w, Int.natAbs_mul, Int.natAbs_mul, mul_assoc]
  have hf := (mem_Icc.mp hp.2.2.2.2.2.2.2).2
  refine (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 2) hf) hk).trans ?_
  exact le_of_eq (by ring)

lemma tile_parameters {x : ℝ} {T R S H F : ℕ} (m : MassScales x T R S H F)
    {p : MassPoint} (hp : p.InBox T R S H F) (hw : p.w ≠ 0) :
    1 ≤ (p.tile.v : ℝ) ∧ 1 ≤ (p.tile.k : ℝ) ∧
    (p.tile.k : ℝ) ≤ (p.tile.u : ℝ) * p.tile.v ∧
    x ^ (16/1000 : ℝ) ≤ (p.tile.u : ℝ) ∧
    (p.tile.u : ℝ) ≤ 16 * (T : ℝ)^2 ∧
    (p.tile.v : ℝ) ≤ 8 * (R : ℝ)^2 * S := by
  let g := Nat.gcd p.a₂ p.a₂'
  have h₂ : 0 < p.a₂ := m.hr.trans (mem_Icc.mp hp.2.2.1).1
  have h₂' : 0 < p.a₂' := m.hr.trans (mem_Icc.mp hp.2.2.2.1).1
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ h₂
  have hρ : T^2 ≤ p.ρ := by
    rw [sq]
    exact Nat.mul_le_mul (mem_Icc.mp hp.1).1 (mem_Icc.mp hp.2.1).1
  have hT : 0 < T := m.ht
  have hρ' : 0 < p.ρ := (pow_pos hT 2).trans_le hρ
  have hσ' : 0 < p.σ :=
    Nat.mul_pos (m.hs.trans (mem_Icc.mp hp.2.2.2.2.1).1) (Nat.lcm_pos h₂ h₂')
  have hσg : T * R ≤ p.σ * g := by
    calc
      T * R = S * (R * R) := by rw [m.eq]; ring
      _ ≤ p.s * (p.a₂ * p.a₂') := Nat.mul_le_mul (mem_Icc.mp hp.2.2.2.2.1).1
        (Nat.mul_le_mul (mem_Icc.mp hp.2.2.1).1 (mem_Icc.mp hp.2.2.2.1).1)
      _ = p.σ * g := by
        rw [σ, mul_assoc, mul_comm (Nat.lcm _ _), Nat.gcd_mul_lcm]
  have hlow : T^2 ≤ 2 * p.tile.u := hρ.trans (le_twice_dyStart p.ρ)
  have huw : p.tile.k ≤ p.tile.u * p.tile.v := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (pow_pos hT 2) hg)
    calc
      p.tile.k * (T^2 * g) = p.tile.k * g * T^2 := by ring
      _ ≤ 32 * H * F * T * R * T^2 := Nat.mul_le_mul_right _
        (le_trans (Nat.mul_le_mul_right _ (dyStart_le (show 0 < p.w.natAbs by omega)))
          (frequency_gcd_bound hp))
      _ = 32 * H * F * (T*R) * T^2 := by ring
      _ ≤ 32 * H * F * (2 * p.tile.v * g) * (2 * p.tile.u) := Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (hσg.trans (Nat.mul_le_mul_right _ (le_twice_dyStart _)))) hlow
      _ = p.tile.u * p.tile.v * ((128 * H * F) * g) := by ring
      _ ≤ p.tile.u * p.tile.v * (T^2 * g) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
          ((Nat.mul_le_mul_right F (Nat.mul_le_mul_right H (by norm_num : 128 ≤ 256))).trans m.small))
  have hu : p.tile.u ≤ 16*T^2 := by
    refine (dyStart_le hρ').trans ?_
    refine (Nat.mul_le_mul (mem_Icc.mp hp.1).2 (mem_Icc.mp hp.2.1).2).trans ?_
    exact le_of_eq (by ring)
  have hv : p.tile.v ≤ 8 * R^2 * S := by
    refine (dyStart_le hσ').trans ?_
    have hl : Nat.lcm p.a₂ p.a₂' ≤ p.a₂ * p.a₂' :=
      Nat.le_of_dvd (Nat.mul_pos h₂ h₂') (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
    refine (Nat.mul_le_mul (mem_Icc.mp hp.2.2.2.2.1).2 (hl.trans
      (Nat.mul_le_mul (mem_Icc.mp hp.2.2.1).2 (mem_Icc.mp hp.2.2.2.1).2))).trans ?_
    exact le_of_eq (by ring)
  refine ⟨by exact_mod_cast dyStart_pos p.σ, by exact_mod_cast dyStart_pos p.w.natAbs,
    by exact_mod_cast huw, m.lower.trans ?_, by exact_mod_cast hu, by exact_mod_cast hv⟩
  have h : (T : ℝ)^2 ≤ 2 * (p.tile.u : ℝ) := by exact_mod_cast hlow
  linarith

lemma tile_card {x : ℝ} {T R S H F : ℕ} {D : ℝ}
    (m : MassScales x T R S H F) (hD : DivisorCap ⌊x⌋₊ D)
    (U : Finset MassPoint) (hU : ∀ p ∈ U, p.InBox T R S H F) :
    ((U.image tile).card : ℝ) ≤ 2 * D^3 := by
  obtain ⟨ht,hr,hs,hh,hf⟩ := m.floor_bounds
  let n := 32 * ⌊x⌋₊ ^ 4
  let L := (dyStart n).divisors
  have hmem {b : ℕ} (hb : b ≤ n) : dyStart b ∈ L :=
    Nat.mem_divisors.mpr ⟨pow_dvd_pow 2 (Nat.log_monotone hb), (show 0 < dyStart n from dyStart_pos n).ne'⟩
  have hinj : (U.image tile).card ≤ (L ×ˢ L ×ˢ L ×ˢ (univ : Finset Bool)).card := by
    apply card_le_card_of_injOn (fun j : MassTile => (j.u,j.v,j.k,j.neg))
    · intro j hj
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
      obtain ⟨_,hu,_,hv,hw⟩ := key_sizes m.ht m.hr m.hs ht hr hs hh hf (hU p hp)
      exact mem_product.mpr ⟨hmem hu,mem_product.mpr ⟨hmem hv,
        mem_product.mpr ⟨hmem hw,mem_univ _⟩⟩⟩
    · rintro ⟨u,v,k,b⟩ _ ⟨u',v',k',b'⟩ _ he
      simpa using he
  have hn : 0 < n := Nat.mul_pos (by norm_num) (pow_pos (m.ht.trans ht) 4)
  have hl : (L.card : ℝ) ≤ D := hD.2 _ (dyStart_pos n) (dyStart_le hn)
  have hd : 0 ≤ D := zero_le_one.trans hD.1
  refine (Nat.cast_le (α := ℝ) |>.mpr hinj).trans ?_
  simp only [card_product, card_univ, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
  calc
    _ ≤ D * (D * (D * 2)) := by gcongr
    _ = 2 * D^3 := by ring

end MassPoint

end TwinSwitch.ETwo

namespace TwinSwitch.ETwo

lemma norm_DIKernel_le {ψ : ℕ → ℝ} {N : ℝ} (hN : 1 ≤ N)
    (hψ : ∀ n, 0 ≤ ψ n ∧ ψ n ≤ 1) (u v : ℕ) (w : ℤ) :
    ‖DIKernel ψ N u v w‖ ≤ 36 * N^2 := by
  have hterm (n₁ n₂ : ℕ) :
      ‖if Nat.Coprime (n₂*u) (n₁*v) then
        (ψ n₁ : ℂ) * (ψ n₂ : ℂ) * phaseInv (n₂*u) (n₁*v) w else 0‖ ≤ 1 := by
    split
    · rw [norm_mul, norm_mul, phaseInv, SwitchSqrt.norm_eC, mul_one,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (hψ _).1, abs_of_nonneg (hψ _).1]
      exact (mul_le_of_le_one_right (hψ n₁).1 (hψ n₂).2).trans (hψ n₁).2
    · norm_num
  let I := Icc 1 ⌈5*N⌉₊
  have hc : (I.card : ℝ) ≤ 6*N := by
    simp only [I, Nat.card_Icc, Nat.add_sub_cancel]
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ 5*N)]
  calc
    _ ≤ ∑ _n₁ ∈ I, ∑ _n₂ ∈ I, (1 : ℝ) := by
      unfold DIKernel
      refine (norm_sum_le _ _).trans (sum_le_sum ?_)
      intro n₁ _
      exact (norm_sum_le _ _).trans (sum_le_sum fun n₂ _ => hterm _ _)
    _ = (I.card : ℝ)^2 := by simp [nsmul_eq_mul, sq]
    _ ≤ (6*N)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hc _
    _ = 36*N^2 := by ring

/-- Uniform cost in a frequency block under the size restrictions from §11.2. -/
lemma diCost_bound {N U V W R S : ℝ}
    (hn : 0 ≤ N) (hu : 1 ≤ U) (hv : 1 ≤ V) (hw : 1 ≤ W)
    (hr : 0 ≤ R) (hs : 0 ≤ S) (hwu : W ≤ U*V)
    (hur : U ≤ 16 * (R * S)^2) (hvr : V ≤ 8 * R^2 * S) :
    diCost N U V W ≤ 81920 * (N^2 * R^8 * S^6 + N^3 * R^5 * S^3 * Real.sqrt S) := by
  have hu0 : 0 ≤ U := zero_le_one.trans hu
  have hv0 : 0 ≤ V := zero_le_one.trans hv
  have hw0 : 0 ≤ W := zero_le_one.trans hw
  have hw' : U*V + W ≤ 2 * U * V := by linarith
  have hnu : N + N*U ≤ 2*N*U := by nlinarith
  have h₁ : N * V * (U * V + W) * (N + N * U) ≤ 65536 * N^2 * R^8 * S^6 := by
    calc
      _ ≤ N * V * (2*U*V) * (2*N*U) := by gcongr
      _ ≤ N * (8 * R^2 * S) * (2*(16*(R*S)^2)*(8 * R^2 * S)) *
          (2*N*(16*(R*S)^2)) := by gcongr
      _ = _ := by ring
  have hsqrt : Real.sqrt ((U * V + W) * U) ≤ 64 * R^3 * S^2 * Real.sqrt S := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ 2 * U * V * U := by gcongr
      _ ≤ 2 * (16*(R*S)^2) * (8 * R^2 * S) * (16*(R*S)^2) := by gcongr
      _ = _ := by rw [mul_pow _ (Real.sqrt S), Real.sq_sqrt hs]; ring
  have h₂ : N ^ 3 * V * Real.sqrt ((U * V + W) * U) ≤
      81920 * (N^3 * R^5 * S^3 * Real.sqrt S) := by
    calc
      _ ≤ N^3 * (8 * R^2 * S) * (64 * R^3 * S^2 * Real.sqrt S) := by gcongr
      _ = 512 * (N^3 * R^5 * S^3 * Real.sqrt S) := by ring
      _ ≤ _ := by gcongr; norm_num
  have h₃ : N ^ 2 * W * U ≤ 16384 * N^2 * R^8 * S^6 := by
    calc
      _ ≤ N^2 * (U*V) * U := by gcongr
      _ ≤ N^2 * (U*V) * U * V := le_mul_of_one_le_right (by positivity) hv
      _ ≤ N^2 * ((16*(R*S)^2)*(8 * R^2 * S)) * (16*(R*S)^2) * (8 * R^2 * S) := by gcongr
      _ = _ := by ring
  unfold diCost
  linarith only [h₁,h₂,h₃]

end TwinSwitch.ETwo

namespace TwinSwitch.ETwo

namespace MassTile

noncomputable def window (t : MassTile) : Finset (ℕ × ℕ × ℤ) :=
  (diWindow t.u ×ˢ diWindow t.v ×ˢ diWindow t.k).image
    (fun a => (a.1, a.2.1, diSign t.neg a.2.2))

lemma sum_window {M : Type*} [AddCommMonoid M] (t : MassTile)
    (g : ℕ × ℕ × ℤ → M) :
    ∑ j ∈ t.window, g j = ∑ u ∈ diWindow t.u, ∑ v ∈ diWindow t.v,
      ∑ k ∈ diWindow t.k, g (u,v,diSign t.neg k) := by
  unfold window
  rw [sum_image, sum_product]
  · simp only [sum_product]
  · rintro ⟨u,v,k⟩ _ ⟨u',v',k'⟩ _ he
    cases h : t.neg <;> simpa [diSign,h] using he

lemma window_nonzero (t : MassTile) (j : ℕ × ℕ × ℤ) (hj : j ∈ t.window) :
    j.2.2 ≠ 0 := by
  obtain ⟨⟨u,v,k⟩,h,rfl⟩ := mem_image.mp hj
  have hk := (mem_Icc.mp (mem_filter.mp (mem_product.mp (mem_product.mp h).2).2).1).1
  change 1 ≤ k at hk
  change diSign t.neg k ≠ 0
  unfold diSign
  split <;> omega

lemma key_mem {p : MassPoint} (hρ : 0 < p.ρ) (hσ : 0 < p.σ) (hw : p.w ≠ 0) :
    p.key ∈ p.tile.window := by
  apply mem_image.mpr
  refine ⟨(p.ρ,p.σ,p.w.natAbs),mem_product.mpr ⟨mem_dyStart_window hρ,
    mem_product.mpr ⟨mem_dyStart_window hσ,mem_dyStart_window (by omega : 0 < p.w.natAbs)⟩⟩,?_⟩
  simp only [MassPoint.key, MassPoint.tile, diSign, decide_eq_true_eq, Prod.mk.injEq, true_and]
  split <;> omega

lemma regroup (t : MassTile) (U : Finset MassPoint)
    (hU : ∀ p ∈ U, p.key ∈ t.window)
    (b : MassPoint → ℂ) (f : ℕ → ℕ → ℤ → ℂ) :
    (∑ p ∈ U, b p * f p.ρ p.σ p.w) =
      ∑ u ∈ diWindow t.u, ∑ v ∈ diWindow t.v, ∑ k ∈ diWindow t.k,
        (∑ p ∈ U.filter (fun p => p.key = (u,v,diSign t.neg k)), b p) * f u v (diSign t.neg k) := by
  let W := fun j : ℕ × ℕ × ℤ =>
    (∑ p ∈ U.filter (fun p => p.key = j), b p) * f j.1 j.2.1 j.2.2
  refine Eq.trans ?_ (sum_window t W)
  rw [← sum_fiberwise_of_maps_to hU (fun p => b p * f p.ρ p.σ p.w)]
  refine sum_congr rfl ?_
  intro j _
  dsimp only [W]
  rw [sum_mul]
  refine sum_congr rfl ?_
  intro p hp
  rw [← (mem_filter.mp hp).2]
  rfl

end MassTile

noncomputable def massCost (N : ℝ) (R S : ℕ) : ℝ :=
  N^2 * (R : ℝ)^8 * (S : ℝ)^6 + N^3 * (R : ℝ)^5 * (S : ℝ)^3 * Real.sqrt S

set_option maxHeartbeats 400000 in
theorem mass_block_squared {x N C : ℝ} {ψ : ℕ → ℝ} {T R S H F : ℕ}
    (hn : 1 ≤ N) (hc : 1 ≤ C) (hψ : SpectralAt x N C ψ)
    (m : MassScales x T R S H F)
    (U : Finset MassPoint) (t : MassTile)
    (hne : U.Nonempty) (hU : ∀ p ∈ U, p.InBox T R S H F)
    (ht : ∀ p ∈ U, p.w ≠ 0 ∧ p.tile = t) (b : MassPoint → ℂ) :
    ‖∑ p ∈ U, b p * DIKernel ψ N p.ρ p.σ p.w‖^2 ≤
      C * x ^ (1/10^12 : ℝ) * (81920 * massCost N R S) *
        (∑ j ∈ t.window, ‖∑ p ∈ U.filter (fun p => p.key = j), b p‖^2) := by
  obtain ⟨hTX,hRX,hSX,hHX,hFX⟩ := m.floor_bounds
  have hmem (p : MassPoint) (hp : p ∈ U) : p.key ∈ t.window := by
    obtain ⟨hρ,_,hσ,_⟩ := MassPoint.key_sizes m.ht m.hr m.hs hTX hRX hSX hHX hFX (hU p hp)
    rw [← (ht p hp).2]
    exact MassTile.key_mem hρ hσ (ht p hp).1
  obtain ⟨p,hp⟩ := hne
  have hparams := MassPoint.tile_parameters m (hU p hp) (ht p hp).1
  have hu : (1 : ℝ) ≤ t.u := by
    rw [← (ht p hp).2]
    exact_mod_cast dyStart_pos p.ρ
  rw [(ht p hp).2] at hparams
  obtain ⟨hv,hw,hwuv,hxlow,hup,hvp⟩ := hparams
  have huR : (t.u : ℝ) ≤ 16 * ((R : ℝ)*S)^2 := by
    rw [m.eq, Nat.cast_mul] at hup
    exact hup
  have hcost := diCost_bound (zero_le_one.trans hn) hu hv hw (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hwuv huR hvp
  let B := fun u v w => ∑ q ∈ U.filter (fun q => q.key = (u,v,w)), b q
  have hsp := hψ.2.2 t.u t.v t.k t.neg B hv hw hwuv hxlow
    (hup.trans m.upper) (hvp.trans m.upper')
  rw [MassTile.regroup t U hmem b, MassTile.sum_window]
  refine hsp.trans ?_
  have hx : 0 ≤ x := (by positivity : (0 : ℝ) ≤ 16 * (T : ℝ)^2).trans m.upper
  have hc' : 0 ≤ C := zero_le_one.trans hc
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcost (by positivity))
    (by positivity)

end TwinSwitch.ETwo

namespace TwinSwitch.ETwo

noncomputable def diagVolume (T R S H F : ℕ) : ℝ :=
  (F : ℝ) * S * H * T * R

noncomputable def squareVolume (T R S H F : ℕ) : ℝ :=
  (F : ℝ) * S * (H : ℝ)^2 * (T : ℝ)^2 * (R : ℝ)^2 * (1 + (H : ℝ) / (T*R))

lemma massBudget_eq (N : ℝ) (T R S H F : ℕ) :
    massBudget N T R S H F = diagVolume T R S H F * N^2 +
      Real.sqrt (massCost N R S * squareVolume T R S H F) := by
  simp only [massBudget, massCost, diagVolume, squareVolume, mul_assoc]

/-- Use one common majorant for the dyadic partition and the two mass estimates. -/
structure MassControl (T R S H F : ℕ) (A : ℝ) : Prop where
  tiles : ∀ U : Finset MassPoint, (∀ p ∈ U, p.InBox T R S H F) →
    ((U.image MassPoint.tile).card : ℝ) ≤ A
  diag : ∀ U : Finset MassPoint, (∀ p ∈ U, p.InBox T R S H F) →
    ((U.filter (fun p => p.w = 0)).card : ℝ) ≤ A * diagVolume T R S H F
  off : ∀ U : Finset MassPoint, (∀ p ∈ U, p.InBox T R S H F) →
    ∀ (b : MassPoint → ℂ) (B : ℝ), 0 ≤ B → (∀ p ∈ U, ‖b p‖ ≤ B) →
    ∀ J : Finset (ℕ × ℕ × ℤ), (∀ j ∈ J, j.2.2 ≠ 0) →
    (∑ j ∈ J, ‖∑ p ∈ U.filter (fun p => p.key = j), b p‖^2) ≤ A * squareVolume T R S H F * B^2

theorem exists_mass_control (δ : ℝ) (hδ : 0 < δ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (x : ℝ) (T R S H F : ℕ),
      MassScales x T R S H F → MassControl T R S H F (A * x^δ) := by
  obtain ⟨A₁,h₁,hdiag⟩ := mass_bounds δ hδ
  obtain ⟨A₂,h₂,hoff⟩ := weighted_mass_bounds δ hδ
  obtain ⟨A₃,h₃,hcap⟩ := exists_divisorCap δ hδ
  let A := 1 + A₁ + A₂ + 2*A₃
  have hA : 1 ≤ A := by unfold A; linarith
  refine ⟨A,hA,?_⟩
  intro x T R S H F m
  obtain ⟨ht,hr,hs,hh,hf⟩ := m.floor_bounds
  obtain ⟨D,hD,hpow⟩ := hcap ⌊x⌋₊ (m.ht.trans ht)
  have hx : 0 ≤ x := (by positivity : (0 : ℝ) ≤ 16 * (T : ℝ)^2).trans m.upper
  have hmon : (⌊x⌋₊ : ℝ)^δ ≤ x^δ :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le hx) hδ.le
  have hb {B : ℝ} (hB : B ≤ A) : B * (⌊x⌋₊ : ℝ)^δ ≤ A*x^δ :=
    mul_le_mul hB hmon (by positivity) (zero_le_one.trans hA)
  constructor
  · intro U hU
    refine (MassPoint.tile_card m hD U hU).trans ?_
    calc
      _ ≤ 2 * (A₃ * (⌊x⌋₊ : ℝ)^δ) := mul_le_mul_of_nonneg_left
        ((pow_le_pow_right₀ hD.1 (by norm_num : 3 ≤ 8)).trans hpow) (by norm_num)
      _ ≤ A * x^δ := by rw [← mul_assoc]; exact hb (by unfold A; linarith)
  · intro U hU
    refine (hdiag _ _ _ _ _ _ m.ht m.hr m.hs m.hh m.hf ht hr hs hh hf U hU).1.trans ?_
    simpa only [diagVolume, mul_assoc] using
      mul_le_mul_of_nonneg_right (hb (show A₁ ≤ A by unfold A; linarith))
        (show 0 ≤ diagVolume T R S H F by unfold diagVolume; positivity)
  · intro U hU b B hB hv J hJ
    refine ((hoff _ _ _ _ _ _ m.ht m.hr m.hs m.hh m.hf ht hr hs hh hf U hU b B hB hv).2 J hJ).trans ?_
    simpa only [squareVolume, mul_assoc] using
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hb (show A₂ ≤ A by unfold A; linarith))
          (show 0 ≤ squareVolume T R S H F by unfold squareVolume; positivity))
        (sq_nonneg B)

lemma mass_di_zero {N : ℝ} {ψ : ℕ → ℝ} {T R S H F : ℕ} {A B : ℝ}
    (hn : 1 ≤ N) (hψ : ∀ n, 0 ≤ ψ n ∧ ψ n ≤ 1)
    (c : MassControl T R S H F A)
    (U : Finset MassPoint) (hU : ∀ p ∈ U, p.InBox T R S H F)
    (b : MassPoint → ℂ) (hB : 0 ≤ B) (hb : ∀ p ∈ U, ‖b p‖ ≤ B) :
    ‖∑ p ∈ U.filter (fun p => p.w = 0), b p * DIKernel ψ N p.ρ p.σ p.w‖ ≤
      36 * A * B * (diagVolume T R S H F * N^2) := by
  let V := U.filter (fun p => p.w = 0)
  calc
    _ ≤ ∑ _p ∈ V, B * (36*N^2) := by
      refine (norm_sum_le _ _).trans (sum_le_sum ?_)
      intro p hp
      rw [norm_mul]
      exact mul_le_mul (hb p (mem_filter.mp hp).1) (norm_DIKernel_le hn hψ _ _ _) (norm_nonneg _) hB
    _ = (V.card : ℝ) * (B * (36*N^2)) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ A * diagVolume T R S H F * (B * (36*N^2)) :=
      mul_le_mul_of_nonneg_right (c.diag U hU) (by positivity)
    _ = _ := by ring

private lemma block_norm_of_square {a C Y A B d z : ℝ}
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hB : 0 ≤ B) (hY : 0 ≤ Y)
    (hd : 0 ≤ d) (hz : 0 ≤ z)
    (h : a^2 ≤ C * Y * (81920 * d) * (A * z * B^2)) :
    a ≤ Real.sqrt (81920*C*A*Y) * B * Real.sqrt (d*z) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  exact h.trans_eq (by ring)

theorem mass_di_nonzero {x N C : ℝ} {ψ : ℕ → ℝ} {T R S H F : ℕ} {A B : ℝ}
    (hx : 1 ≤ x) (hn : 1 ≤ N) (hc : 1 ≤ C) (hψ : SpectralAt x N C ψ)
    (m : MassScales x T R S H F) (hA : 0 ≤ A) (c : MassControl T R S H F A)
    (U : Finset MassPoint) (hU : ∀ p ∈ U, p.InBox T R S H F)
    (b : MassPoint → ℂ) (hB : 0 ≤ B) (hb : ∀ p ∈ U, ‖b p‖ ≤ B) :
    ‖∑ p ∈ U.filter (fun p => ¬ p.w = 0), b p * DIKernel ψ N p.ρ p.σ p.w‖ ≤
      A * (Real.sqrt (81920*C*A*x^(1/10^12 : ℝ)) * B *
        Real.sqrt (massCost N R S * squareVolume T R S H F)) := by
  let V := U.filter (fun p => ¬ p.w = 0)
  let I := V.image MassPoint.tile
  let L := Real.sqrt (81920*C*A*x^(1/10^12 : ℝ)) * B *
    Real.sqrt (massCost N R S * squareVolume T R S H F)
  have hv : ∀ p ∈ V, p.InBox T R S H F := fun p hp => hU p (mem_filter.mp hp).1
  have hmaps : ∀ p ∈ V, p.tile ∈ I := fun p hp => mem_image_of_mem _ hp
  have hfiber (t : MassTile) (ht : t ∈ I) :
      ‖∑ p ∈ V.filter (fun p => p.tile = t), b p * DIKernel ψ N p.ρ p.σ p.w‖ ≤ L := by
    let W := V.filter (fun p => p.tile = t)
    have hw : ∀ p ∈ W, p.InBox T R S H F := fun p hp => hv p (mem_filter.mp hp).1
    have htile : ∀ p ∈ W, p.w ≠ 0 ∧ p.tile = t :=
      fun p hp => ⟨(mem_filter.mp (mem_filter.mp hp).1).2,(mem_filter.mp hp).2⟩
    have hne : W.Nonempty := by
      obtain ⟨p,hp,hpt⟩ := mem_image.mp ht
      exact ⟨p,mem_filter.mpr ⟨hp,hpt⟩⟩
    have hmass := c.off W hw b B hB
      (fun p hp => hb p (mem_filter.mp (mem_filter.mp hp).1).1) t.window t.window_nonzero
    have hcost : 0 ≤ massCost N R S := by unfold massCost; positivity
    have hz : 0 ≤ squareVolume T R S H F := by unfold squareVolume; positivity
    exact block_norm_of_square (zero_le_one.trans hc) hA hB (by positivity) hcost hz
      ((mass_block_squared hn hc hψ m W t hne hw htile b).trans
        (mul_le_mul_of_nonneg_left hmass (by positivity)))
  rw [← sum_fiberwise_of_maps_to hmaps (fun p => b p * DIKernel ψ N p.ρ p.σ p.w)]
  refine (norm_sum_le _ _).trans ((sum_le_sum hfiber).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (c.tiles V hv) (by unfold L; positivity)

end TwinSwitch.ETwo

namespace TwinSwitch.ETwo

private lemma di_combine {A B C E Y d z : ℝ} (hA : 1 ≤ A) (hB : 0 ≤ B) (hC : 1 ≤ C)
    (hE : 1 ≤ E) (hY : 1 ≤ Y) (hd : 0 ≤ d) (hz : 0 ≤ z) :
    36 * (A*E) * B * d + A*E * (Real.sqrt (81920*C*(A*E)*Y) * B * z) ≤
      (36*A+A*Real.sqrt (81920*C*A)) * B * (E^2*Y) * (d+z) := by
  have hEY := one_le_mul_of_one_le_of_one_le hE hY
  have hs : Real.sqrt (81920*C*(A*E)*Y) ≤ Real.sqrt (81920*C*A)*(E*Y) := by
    rw [show 81920*C*(A*E)*Y = 81920*C*A*(E*Y) by ring, Real.sqrt_mul (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr
      ⟨zero_le_one.trans hEY,by nlinarith only [hEY]⟩) (Real.sqrt_nonneg _)
  have h₁ : 36 * (A*E) * B * d ≤ 36*A * B * (E^2*Y) * d := by
    calc
      _ = 36*A * B * E * d := by ring
      _ ≤ _ := by
        have he : E ≤ E^2*Y := by
          calc
            _ ≤ E^2 := by nlinarith only [hE]
            _ ≤ _ := le_mul_of_one_le_right (sq_nonneg E) hY
        gcongr
  have h₂ : A*E * (Real.sqrt (81920*C*(A*E)*Y) * B * z) ≤
      A * Real.sqrt (81920*C*A) * B * (E^2*Y) * z := by
    calc
      _ ≤ A*E * (Real.sqrt (81920*C*A)*(E*Y) * B * z) := by gcongr
      _ = _ := by ring
  refine (add_le_add h₁ h₂).trans ?_
  calc
    _ ≤ (36*A+A*Real.sqrt (81920*C*A)) * B * (E^2*Y) * d +
        (36*A+A*Real.sqrt (81920*C*A)) * B * (E^2*Y) * z := by
      gcongr
      · exact le_add_of_nonneg_right (by positivity)
      · exact le_add_of_nonneg_left (by positivity)
    _ = _ := by ring

/-- The complete diagonal and off-diagonal estimate for the two Cauchy triples.
The spectral input is used on signed dyadic blocks and the mass estimate
applies to arbitrary restrictions on the eight variables. -/
theorem mass_di (ε C : ℝ) (hε : 0 < ε) (hC : 1 ≤ C) :
    ∃ A : ℝ, 0 < A ∧ ∀ (x N : ℝ) (ψ : ℕ → ℝ), 1 ≤ x → 1 ≤ N → SpectralAt x N C ψ →
      ∀ (T R S H F : ℕ), 1 ≤ T → 1 ≤ R → 1 ≤ S → 1 ≤ H → 1 ≤ F →
        T = R*S → x ^ (16/1000 : ℝ) ≤ (T : ℝ)^2/2 →
        16*(T : ℝ)^2 ≤ x → 8*(R : ℝ)^2*S ≤ x → 256*H*F ≤ T^2 →
      ∀ (U : Finset MassPoint), (∀ p ∈ U, p.InBox T R S H F) →
      ∀ (v : MassPoint → ℂ) (B : ℝ), 0 ≤ B → (∀ p ∈ U, ‖v p‖ ≤ B) →
      ‖∑ p ∈ U, v p * DIKernel ψ N p.ρ p.σ p.w‖ ≤
        A * B * x ^ (ε + 1/10^12 : ℝ) * massBudget N T R S H F := by
  obtain ⟨A,hA,hc⟩ := exists_mass_control (ε/2) (by positivity)
  refine ⟨36*A+A*Real.sqrt (81920*C*A),by positivity,?_⟩
  intro x N ψ hx hn hψ T R S H F ht hr hs hh hf heq hlo hup hup' hsmall U hU v B hB hv
  have m : MassScales x T R S H F := ⟨ht,hr,hs,hh,hf,heq,hlo,hup,hup',hsmall⟩
  have c := hc x T R S H F m
  have hzero := mass_di_zero hn hψ.1 c U hU v hB hv
  have hnonzero := mass_di_nonzero hx hn hC hψ m (by positivity) c U hU v hB hv
  rw [← sum_filter_add_sum_filter_not U (fun p => p.w = 0)]
  refine ((norm_add_le _ _).trans (add_le_add hzero hnonzero)).trans ?_
  have hpow : x ^ (ε + 1/10^12 : ℝ) = (x^(ε/2 : ℝ))^2 * x^(1/10^12 : ℝ) := by
    rw [Real.rpow_add (by positivity), ← Real.rpow_natCast (x^(ε/2 : ℝ)) 2, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [massBudget_eq, hpow]
  exact di_combine hA hB hC (Real.one_le_rpow hx (by positivity))
    (Real.one_le_rpow hx (by positivity)) (by unfold diagVolume; positivity) (Real.sqrt_nonneg _)

end TwinSwitch.ETwo
end

section
namespace TwinSwitch.ETwo

open WeakChen17693 (zmodInvNat zmodInvNat_eq)

private theorem cast_mul_zmodInvNat {a q : ℕ} [NeZero q]
    (hcop : Nat.Coprime a q) :
    (a : ZMod q) * (zmodInvNat q a : ZMod q) = 1 := by
  rw [zmodInvNat_eq, ZMod.natCast_zmod_val]
  exact ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime a q).2 hcop)

/-- Enlarging the denominator and the inverse argument rescales the coefficient. -/
theorem phaseInv_scale {a q t d : ℕ} (hq : 0 < q) (hd : 0 < d)
    (hcop : Nat.Coprime (a * t) (q * d)) (c : ℤ) :
    phaseInv a q c = phaseInv (a * t) (q * d) (c * (t : ℤ) * (d : ℤ)) := by
  let _ : NeZero q := ⟨hq.ne'⟩
  let _ : NeZero (q * d) := ⟨(Nat.mul_pos hq hd).ne'⟩
  have hsmall : Nat.Coprime a q :=
    Nat.Coprime.coprime_dvd_right (dvd_mul_right q d)
      (Nat.Coprime.coprime_dvd_left (dvd_mul_right a t) hcop)
  let i := zmodInvNat (q * d) (a * t)
  let j := zmodInvNat q a
  have hlarge : (a * t * i) ≡ 1 [MOD q * d] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).1
    simpa only [Nat.cast_mul, Nat.cast_one, i] using cast_mul_zmodInvNat hcop
  have hsmall' : (a : ZMod q) * (j : ZMod q) = 1 := cast_mul_zmodInvNat hsmall
  have hpull : (a : ZMod q) * ((t * i : ℕ) : ZMod q) = 1 := by
    have hh := (ZMod.natCast_eq_natCast_iff _ _ _).2
      (hlarge.of_dvd (dvd_mul_right q d))
    simpa only [Nat.cast_mul, Nat.cast_one, mul_assoc] using hh
  have hcongr : j ≡ (t * i) [MOD q] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).1
    calc
      (j : ZMod q) = (j : ZMod q) * 1 := by rw [mul_one]
      _ = (j : ZMod q) * ((a : ZMod q) * ((t * i : ℕ) : ZMod q)) := by rw [hpull]
      _ = (a : ZMod q) * (j : ZMod q) * ((t * i : ℕ) : ZMod q) := by ring
      _ = ((t * i : ℕ) : ZMod q) := by rw [hsmall', one_mul]
  obtain ⟨k, hk⟩ := Nat.modEq_iff_dvd.mp hcongr
  have hk' : (t : ℝ) * (i : ℝ) - (j : ℝ) = (q : ℝ) * (k : ℝ) := by
    exact_mod_cast hk
  have hq' : (q : ℝ) ≠ 0 := by positivity
  have hd' : (d : ℝ) ≠ 0 := by positivity
  unfold phaseInv
  change SwitchSqrt.eC ((c : ℝ) * (j : ℝ) / (q : ℝ)) =
    SwitchSqrt.eC (((c * (t : ℤ) * (d : ℤ) : ℤ) : ℝ) * (i : ℝ) /
      ((q * d : ℕ) : ℝ))
  symm
  apply SwitchSqrt.eC_eq_of_int_sub (k := c * k)
  push_cast
  field_simp
  linear_combination (c : ℝ) * hk'

private theorem mul_div_gcd_eq_lcm (a b : ℕ) :
    a * (b / Nat.gcd a b) = Nat.lcm a b := by
  rw [← Nat.mul_div_assoc a (Nat.gcd_dvd_right a b), Nat.lcm_eq_mul_div]

/-- Li's merged inverse phase for two triples with fixed surviving factor. -/
theorem MassPoint.phase_merge (p : MassPoint) {n₁ n₂ : ℕ}
    (hn₁ : 0 < n₁) (hs : 0 < p.s) (ha₂ : 0 < p.a₂) (ha₂' : 0 < p.a₂')
    (hcop : Nat.Coprime (n₂ * p.ρ) (n₁ * p.σ)) :
    phaseInv (n₂ * p.a₁) (n₁ * p.s * p.a₂) (2 * p.h * p.f) *
        starRingEnd ℂ (phaseInv (n₂ * p.a₁') (n₁ * p.s * p.a₂') (2 * p.h' * p.f)) =
      phaseInv (n₂ * p.ρ) (n₁ * p.σ) p.w := by
  let g := Nat.gcd p.a₂ p.a₂'
  have hq : (n₁ * p.s * p.a₂) * (p.a₂' / g) = n₁ * p.σ := by
    rw [mul_assoc (n₁ * p.s), mul_div_gcd_eq_lcm, MassPoint.σ, mul_assoc]
  have hq' : (n₁ * p.s * p.a₂') * (p.a₂ / g) = n₁ * p.σ := by
    rw [mul_assoc (n₁ * p.s), show g = Nat.gcd p.a₂' p.a₂ from Nat.gcd_comm _ _,
      mul_div_gcd_eq_lcm, Nat.lcm_comm p.a₂' p.a₂, MassPoint.σ, mul_assoc]
  have ha : (n₂ * p.a₁) * p.a₁' = n₂ * p.ρ := by rw [MassPoint.ρ, mul_assoc]
  have ha' : (n₂ * p.a₁') * p.a₁ = n₂ * p.ρ := by
    rw [MassPoint.ρ, mul_assoc, mul_comm p.a₁' p.a₁]
  have hd : 0 < p.a₂' / g :=
    Nat.div_pos (Nat.gcd_le_right _ ha₂') (Nat.gcd_pos_of_pos_left _ ha₂)
  have hd' : 0 < p.a₂ / g :=
    Nat.div_pos (Nat.gcd_le_left _ ha₂) (Nat.gcd_pos_of_pos_left _ ha₂)
  have he := phaseInv_scale (Nat.mul_pos (Nat.mul_pos hn₁ hs) ha₂) hd
    (by rw [ha, hq]; exact hcop) (2 * p.h * p.f)
  have he' := phaseInv_scale (Nat.mul_pos (Nat.mul_pos hn₁ hs) ha₂') hd'
    (by rw [ha', hq']; exact hcop) (2 * p.h' * p.f)
  rw [ha, hq] at he
  rw [ha', hq'] at he'
  rw [he, he', phaseInv, phaseInv, phaseInv, SwitchSqrt.star_eC, ← SwitchSqrt.eC_add]
  congr 1
  unfold MassPoint.w MassPoint.K
  change _ = (((2 * p.f * (p.h * ((p.a₁' * (p.a₂' / g) : ℕ) : ℤ) -
    p.h' * ((p.a₁ * (p.a₂ / g) : ℕ) : ℤ)) : ℤ) : ℝ) *
      (zmodInvNat (n₁ * p.σ) (n₂ * p.ρ) : ℝ) / ((n₁ * p.σ : ℕ) : ℝ))
  push_cast
  ring

end TwinSwitch.ETwo
end

section
open Finset

namespace TwinSwitch.ETwo

private def colorFits {α : Type*} (S : Finset α) (b : Bool) (χ : α → Bool) : Prop :=
  ∀ x ∈ S, χ x = b

/-- A forced color on `S` occurs with weight compensating for its probability. -/
noncomputable def colorWeight {α : Type*} (S : Finset α) (b : Bool) (χ : α → Bool) : ℕ :=
  open Classical in
  if colorFits S b χ then 2 ^ S.card else 0

private theorem disjoint_of_colorFits {α : Type*} {S T : Finset α} {χ : α → Bool}
    (hS : colorFits S true χ) (hT : colorFits T false χ) : Disjoint S T := by
  exact Finset.disjoint_left.2 fun x hx hy => Bool.noConfusion ((hS x hx).symm.trans (hT x hy))

private noncomputable def colorFitsEquiv {α : Type*} [DecidableEq α]
    (S T : Finset α) (hST : Disjoint S T) :
    {χ : α → Bool // colorFits S true χ ∧ colorFits T false χ} ≃
      ({x : α // x ∉ S ∪ T} → Bool) where
  toFun χ x := χ.1 x.1
  invFun χ := ⟨fun x => if h : x ∈ S ∪ T then decide (x ∈ S) else χ ⟨x, h⟩,
    fun x hx => by simp [mem_union_left T hx, hx],
    fun x hx => by
      have hn : x ∉ S := fun hs => Finset.disjoint_left.mp hST hs hx
      simp [mem_union_right S hx, hn]⟩
  left_inv χ := by
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ S
    · simp [mem_union_left T hx, hx, χ.2.1 x hx]
    · by_cases hy : x ∈ T
      · simp [mem_union_right S hy, hx, χ.2.2 x hy]
      · simp [Finset.mem_union, hx, hy]
  right_inv χ := by
    funext x
    simp [x.2]

theorem colorWeight_le {α : Type*} (S : Finset α) (b : Bool) (χ : α → Bool) :
    colorWeight S b χ ≤ 2 ^ S.card := by
  classical
  unfold colorWeight
  split_ifs <;> simp

/-- The weighted count of red/blue assignments recovers the disjointness indicator. -/
theorem sum_colorWeight_mul {α : Type*} [Fintype α] [DecidableEq α]
    (S T : Finset α) :
    ∑ χ : α → Bool, (colorWeight S true χ : ℂ) * colorWeight T false χ =
      if Disjoint S T then (Fintype.card (α → Bool) : ℂ) else 0 := by
  classical
  by_cases hST : Disjoint S T
  · have hcard :
        (univ.filter fun χ : α → Bool => colorFits S true χ ∧ colorFits T false χ).card =
          2 ^ (Fintype.card α - (S.card + T.card)) := by
      rw [← Fintype.card_subtype, Fintype.card_congr (colorFitsEquiv S T hST),
        Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_coe,
        Finset.card_union_of_disjoint hST]
    have hle : S.card + T.card ≤ Fintype.card α := by
      rw [← Finset.card_union_of_disjoint hST, ← Finset.card_univ]
      exact Finset.card_le_card (Finset.subset_univ _)
    simp only [ite_eq_left hST]
    calc
      _ = ∑ χ : α → Bool, if colorFits S true χ ∧ colorFits T false χ then
          (2 : ℂ) ^ (S.card + T.card) else 0 := by
        apply Finset.sum_congr rfl
        intro χ _
        by_cases hS : colorFits S true χ <;> by_cases hT : colorFits T false χ <;>
          simp [colorWeight, hS, hT, pow_add]
      _ = _ := by
        rw [← Finset.sum_filter]
        simp only [Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_pow, Nat.cast_ofNat,
          ← pow_add, Nat.sub_add_cancel hle, Fintype.card_fun, Fintype.card_bool]
  · rw [ite_eq_right hST]
    apply Finset.sum_eq_zero
    intro χ _
    by_cases hS : colorFits S true χ
    · have hnT : ¬colorFits T false χ := fun hT => hST (disjoint_of_colorFits hS hT)
      simp [colorWeight, hnT]
    · simp [colorWeight, hS]

/-- The prime support of `n`, viewed inside the finite universe of colors. -/
def primeColors (P : Finset ℕ) (n : ℕ) : Finset P :=
  P.attach.filter fun p => p.1 ∈ n.primeFactors

theorem card_primeColors_le (P : Finset ℕ) (n : ℕ) :
    (primeColors P n).card ≤ n.primeFactors.card := by
  exact Finset.card_le_card_of_injOn (fun p : P => p.1)
    (fun p hp => (mem_filter.mp hp).2) (fun _ _ _ _ h => Subtype.ext h)

private theorem coprime_iff_disjoint_primeColors {P : Finset ℕ} {a b : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hPa : a.primeFactors ⊆ P) :
    Nat.Coprime a b ↔ Disjoint (primeColors P a) (primeColors P b) := by
  rw [← Nat.disjoint_primeFactors ha hb, Finset.disjoint_left, Finset.disjoint_left]
  constructor
  · exact fun h p hpa hpb => h ((mem_filter.mp hpa).2) ((mem_filter.mp hpb).2)
  · intro h p hpa hpb
    let i : P := ⟨p, hPa hpa⟩
    exact h (a := i) (mem_filter.mpr ⟨mem_attach _ _, hpa⟩)
      (mem_filter.mpr ⟨mem_attach _ _, hpb⟩)

/-- The red/blue weight of a pair of positive integers. -/
noncomputable def primeColorWeight (P : Finset ℕ) (χ : P → Bool) (a b : ℕ) : ℕ :=
  colorWeight (primeColors P a) true χ * colorWeight (primeColors P b) false χ

theorem primeColorWeight_le_card (P : Finset ℕ) (χ : P → Bool) (a b : ℕ) :
    primeColorWeight P χ a b ≤ 2 ^ (a.primeFactors.card + b.primeFactors.card) := by
  rw [primeColorWeight, pow_add]
  apply Nat.mul_le_mul
  · exact (colorWeight_le _ _ _).trans (Nat.pow_le_pow_right (by decide)
      (card_primeColors_le P a))
  · exact (colorWeight_le _ _ _).trans (Nat.pow_le_pow_right (by decide)
      (card_primeColors_le P b))

theorem primeColorWeight_le {P : Finset ℕ} {χ : P → Bool} {a b L : ℕ}
    (ha : a.primeFactors.card ≤ L) (hb : b.primeFactors.card ≤ L) :
    primeColorWeight P χ a b ≤ 2 ^ (2 * L) := by
  exact (primeColorWeight_le_card P χ a b).trans
    (Nat.pow_le_pow_right (by decide) (by omega))

theorem two_pow_primeFactors_card_le_divisors_card {n : ℕ} (hn : n ≠ 0) :
    2 ^ n.primeFactors.card ≤ n.divisors.card := by
  have hdiv : n.divisors.card = ∏ p ∈ n.primeFactors, (n.factorization p + 1) := by
    simpa only [Nat.support_factorization] using Nat.card_divisors hn
  rw [hdiv, ← Finset.prod_const]
  apply Finset.prod_le_prod
  intro p hp
  have hp' : n.factorization p ≠ 0 :=
    Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
  omega

/-- Any two surviving pairs in a color block are cross-coprime. -/
theorem coprime_of_primeColorWeight_ne_zero {P : Finset ℕ} {χ : P → Bool} {a b a' b' : ℕ}
    (ha : a ≠ 0) (hb' : b' ≠ 0) (hPa : a.primeFactors ⊆ P)
    (hab : primeColorWeight P χ a b ≠ 0) (ha'b' : primeColorWeight P χ a' b' ≠ 0) :
    Nat.Coprime a b' := by
  classical
  apply (coprime_iff_disjoint_primeColors ha hb' hPa).2
  apply disjoint_of_colorFits (χ := χ)
  · by_contra h
    simp [primeColorWeight, colorWeight, h] at hab
  · by_contra h
    simp [primeColorWeight, colorWeight, h] at ha'b'

/-- An exact finite average of cross-coprime weighted blocks. -/
theorem sum_coprime_eq_color_average {ι : Type*} (I : Finset ι) (P : Finset ℕ)
    (a b : ι → ℕ) (c : ι → ℂ)
    (ha : ∀ i ∈ I, a i ≠ 0) (hb : ∀ i ∈ I, b i ≠ 0)
    (hPa : ∀ i ∈ I, (a i).primeFactors ⊆ P) :
    ∑ i ∈ I.filter (fun i => Nat.Coprime (a i) (b i)), c i =
      (∑ χ : P → Bool, ∑ i ∈ I, (primeColorWeight P χ (a i) (b i) : ℂ) * c i) /
        (Fintype.card (P → Bool) : ℂ) := by
  classical
  have hcard : (Fintype.card (P → Bool) : ℂ) ≠ 0 := by
    simp
  apply (eq_div_iff hcard).2
  rw [Finset.sum_comm, Finset.sum_mul, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_mul]
  simp only [primeColorWeight, Nat.cast_mul, sum_colorWeight_mul,
    ← coprime_iff_disjoint_primeColors (ha i hi) (hb i hi) (hPa i hi)]
  split_ifs <;> simp [mul_comm]

end TwinSwitch.ETwo
end

section
open Finset
open scoped Classical ComplexConjugate

namespace TwinSwitch.ETwo

abbrev Triple := ℕ × ℕ × ℤ

/-- The two triples share the second short factor and the complementary divisor. -/
def pack (s : ℕ) (f : ℤ) (p p' : Triple) : MassPoint :=
  ⟨p.1, p'.1, p.2.1, p'.2.1, s, p.2.2, p'.2.2, f⟩

noncomputable section

/-- Li (81), with the coprimality of j and s imposed outside. -/
def line (J : Finset Triple) (ξ : Triple → ℂ) (f : ℤ) (i j s : ℕ) : ℂ :=
  ∑ p ∈ J, if i.Coprime p.1 ∧ j.Coprime p.2.1 then
    ξ p * phaseInv (j*p.1) (i*s*p.2.1) (2*p.2.2*f)
    else 0

def lineMass (ψ : ℕ → ℝ) (N : ℝ) (J : Finset Triple) (ξ : Triple → ℂ)
    (f : ℤ) (s : ℕ) : ℝ :=
  ∑ i ∈ Icc 1 ⌈5*N⌉₊, ∑ j ∈ Icc 1 ⌈5*N⌉₊, if i.Coprime j ∧ j.Coprime s then
    ψ i * ψ j * ‖line J ξ f i j s‖^2 else 0

def CrossGood (s : ℕ) (J : Finset Triple) : Prop :=
  0 < s ∧
  (∀ p ∈ J, 0 < p.1 ∧ 0 < p.2.1 ∧ p.1.Coprime s) ∧
  (∀ p ∈ J, ∀ p' ∈ J, p.1.Coprime p'.2.1)

end

end TwinSwitch.ETwo
end

section
open Finset
open scoped Classical ComplexConjugate

namespace TwinSwitch.ETwo

private theorem coprime_lcm_right_iff (x a b : ℕ) :
    x.Coprime (Nat.lcm a b) ↔ x.Coprime a ∧ x.Coprime b := by
  constructor
  · intro h
    exact ⟨Nat.Coprime.coprime_dvd_right (Nat.dvd_lcm_left a b) h,
      Nat.Coprime.coprime_dvd_right (Nat.dvd_lcm_right a b) h⟩
  · rintro ⟨ha, hb⟩
    exact Nat.Coprime.coprime_dvd_right
      (Nat.lcm_dvd (dvd_mul_right a b) (dvd_mul_left b a))
      (Nat.coprime_mul_iff_right.2 ⟨ha, hb⟩)

theorem pack_coprime_iff {s i j : ℕ} (f : ℤ) {J : Finset Triple} (hJ : CrossGood s J)
    {p p' : Triple} (hp : p ∈ J) (hp' : p' ∈ J) :
    Nat.Coprime (j * (pack s f p p').ρ) (i * (pack s f p p').σ) ↔
      i.Coprime j ∧ j.Coprime s ∧
        (i.Coprime p.1 ∧ j.Coprime p.2.1) ∧ (i.Coprime p'.1 ∧ j.Coprime p'.2.1) := by
  have hps : p.1.Coprime s := (hJ.2.1 p hp).2.2
  have hp's : p'.1.Coprime s := (hJ.2.1 p' hp').2.2
  have hpp : p.1.Coprime p.2.1 := hJ.2.2 p hp p hp
  have hpp' : p.1.Coprime p'.2.1 := hJ.2.2 p hp p' hp'
  have hp'p : p'.1.Coprime p.2.1 := hJ.2.2 p' hp' p hp
  have hp'p' : p'.1.Coprime p'.2.1 := hJ.2.2 p' hp' p' hp'
  simp only [MassPoint.ρ, MassPoint.σ, pack, Nat.coprime_mul_iff_left,
    Nat.coprime_mul_iff_right, coprime_lcm_right_iff,
    show j.Coprime i ↔ i.Coprime j from Nat.coprime_comm,
    show p.1.Coprime i ↔ i.Coprime p.1 from Nat.coprime_comm,
    show p'.1.Coprime i ↔ i.Coprime p'.1 from Nat.coprime_comm]
  tauto

private theorem sum_four_swap {α β γ : Type*} [AddCommMonoid γ]
    (A : Finset α) (B : Finset β) (F : α → α → β → β → γ) :
    (∑ i ∈ A, ∑ j ∈ A, ∑ p ∈ B, ∑ p' ∈ B, F i j p p') =
      ∑ p ∈ B, ∑ p' ∈ B, ∑ i ∈ A, ∑ j ∈ A, F i j p p' := by
  calc
    _ = ∑ i ∈ A, ∑ p ∈ B, ∑ j ∈ A, ∑ p' ∈ B, F i j p p' :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ p ∈ B, ∑ i ∈ A, ∑ j ∈ A, ∑ p' ∈ B, F i j p p' := Finset.sum_comm
    _ = ∑ p ∈ B, ∑ i ∈ A, ∑ p' ∈ B, ∑ j ∈ A, F i j p p' :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Expand the square and merge the two inverse phases as in Li (81)–(83). -/
theorem lineMass_eq (ψ : ℕ → ℝ) (N : ℝ) (J : Finset Triple) (ξ : Triple → ℂ)
    (f : ℤ) (s : ℕ) (hJ : CrossGood s J) :
    (lineMass ψ N J ξ f s : ℂ) =
      ∑ p ∈ J, ∑ p' ∈ J, ξ p * conj (ξ p') *
        DIKernel ψ N (pack s f p p').ρ (pack s f p p').σ (pack s f p p').w := by
  let A := Icc 1 ⌈5*N⌉₊
  let F (i j : ℕ) (p p' : Triple) : ℂ :=
    let m := pack s f p p'
    if Nat.Coprime (j * m.ρ) (i * m.σ) then
      ξ p * conj (ξ p') * ((ψ i : ℂ) * (ψ j : ℂ) * phaseInv (j * m.ρ) (i * m.σ) m.w)
    else 0
  calc
    _ = ∑ i ∈ A, ∑ j ∈ A, ∑ p ∈ J, ∑ p' ∈ J, F i j p p' := by
      unfold lineMass
      simp only [Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : 0 < i := (Finset.mem_Icc.mp hi).1
      apply Finset.sum_congr rfl
      intro j _
      by_cases hcut : i.Coprime j ∧ j.Coprime s
      · have hn : (↑(‖line J ξ f i j s‖ ^ 2) : ℂ) =
            line J ξ f i j s * conj (line J ξ f i j s) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [ite_eq_left hcut, Complex.ofReal_mul, Complex.ofReal_mul, hn]
        unfold line
        rw [map_sum, Finset.sum_mul]
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p hp
        apply Finset.sum_congr rfl
        intro p' hp'
        have hiff := pack_coprime_iff (i := i) (j := j) f hJ hp hp'
        by_cases hc : Nat.Coprime (j * (pack s f p p').ρ) (i * (pack s f p p').σ)
        · obtain ⟨_, _, hcp, hcp'⟩ := hiff.mp hc
          have hm := (pack s f p p').phase_merge hi' hJ.1
            (hJ.2.1 p hp).2.1 (hJ.2.1 p' hp').2.1 hc
          simp only [F, ite_eq_left hc, ite_eq_left hcp, ite_eq_left hcp', map_mul]
          rw [← hm]
          simp only [pack]
          ring
        · by_cases hcp : i.Coprime p.1 ∧ j.Coprime p.2.1
          · have hcp' : ¬(i.Coprime p'.1 ∧ j.Coprime p'.2.1) :=
              fun h => hc (hiff.mpr ⟨hcut.1, hcut.2, hcp, h⟩)
            simp [F, hc, hcp']
          · simp [F, hc, hcp]
      · symm
        simp only [ite_eq_right hcut, Complex.ofReal_zero]
        apply Finset.sum_eq_zero
        intro p hp
        apply Finset.sum_eq_zero
        intro p' hp'
        have hc : ¬Nat.Coprime (j * (pack s f p p').ρ) (i * (pack s f p p').σ) :=
          fun h => hcut ⟨((pack_coprime_iff f hJ hp hp').mp h).1,
            ((pack_coprime_iff f hJ hp hp').mp h).2.1⟩
        simp [F, hc]
    _ = ∑ p ∈ J, ∑ p' ∈ J, ∑ i ∈ A, ∑ j ∈ A, F i j p p' := sum_four_swap A J F
    _ = _ := by
      simp only [DIKernel, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro p' _
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases hc : Nat.Coprime (j * (pack s f p p').ρ) (i * (pack s f p p').σ) <;>
        simp [F, hc]

end TwinSwitch.ETwo
end

section
open Finset
open scoped Classical

namespace TwinSwitch.ETwo

private theorem norm_sq_average_le {α : Type*} [Fintype α] (z : α → ℂ) :
    ‖(∑ a, z a) / (Fintype.card α : ℂ)‖ ^ 2 ≤
      (∑ a, ‖z a‖ ^ 2) / (Fintype.card α : ℝ) := by
  rw [norm_div, Complex.norm_natCast]
  calc
    _ ≤ ((∑ a, ‖z a‖) / (Fintype.card α : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right
        (norm_sum_le Finset.univ z) (Nat.cast_nonneg _)) _
    _ ≤ _ := by
      simpa only [Finset.card_univ] using
        (sum_div_card_sq_le_sum_sq_div_card (s := (univ : Finset α)) (f := fun a => ‖z a‖))

/-- A single color block controls the sum of line energies over all complementary divisors. -/
theorem exists_color_lineMass_ge
    (ψ : ℕ → ℝ) (N : ℝ) (F L : ℕ) (J : Finset Triple) (ξ : Triple → ℂ)
    (B : ℝ) (s : ℕ) (hs : 0 < s) (hψ : ∀ n, 0 ≤ ψ n)
    (hJ : ∀ p ∈ J, 0 < p.1 ∧ 0 < p.2.1 ∧ p.1.Coprime s ∧ p.1.Coprime p.2.1)
    (hL : ∀ p ∈ J, 2 ^ (p.1.primeFactors.card + p.2.1.primeFactors.card) ≤ L)
    (hξ : ∀ p ∈ J, ‖ξ p‖ ≤ B) :
    ∃ J' : Finset Triple, ∃ ξ' : Triple → ℂ, J' ⊆ J ∧ CrossGood s J' ∧
      (∀ p ∈ J', ‖ξ' p‖ ≤ (L : ℝ) * B) ∧
      (∑ f ∈ freqs F, lineMass ψ N J ξ f s) ≤ ∑ f ∈ freqs F, lineMass ψ N J' ξ' f s := by
  let P := J.biUnion fun p => p.1.primeFactors
  let weight (χ : P → Bool) (p : Triple) := primeColorWeight P χ p.1 p.2.1
  let block (χ : P → Bool) := J.filter fun p => weight χ p ≠ 0
  let coeff (χ : P → Bool) (p : Triple) := (weight χ p : ℂ) * ξ p
  have hP : ∀ p ∈ J, p.1.primeFactors ⊆ P :=
    fun p hp k hk => Finset.mem_biUnion.mpr ⟨p, hp, hk⟩
  have hline (f : ℤ) (i j : ℕ) :
      line J ξ f i j s = (∑ χ : P → Bool, line (block χ) (coeff χ) f i j s) /
        (Fintype.card (P → Bool) : ℂ) := by
    let c (p : Triple) : ℂ := if i.Coprime p.1 ∧ j.Coprime p.2.1 then
      ξ p * phaseInv (j*p.1) (i*s*p.2.1) (2*p.2.2*f) else 0
    have h := sum_coprime_eq_color_average J P Prod.fst (fun (p : Triple) => p.2.1) c
      (fun p hp => (hJ p hp).1.ne') (fun p hp => (hJ p hp).2.1.ne') hP
    rw [Finset.filter_true_of_mem (fun p hp => (hJ p hp).2.2.2)] at h
    change (∑ p ∈ J, c p) = _
    rw [h]
    congr 1
    apply Finset.sum_congr rfl
    intro χ _
    unfold line block
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hw : weight χ p = 0
    · simp [← show weight χ p = primeColorWeight P χ p.1 p.2.1 from rfl, hw]
    · by_cases hp : i.Coprime p.1 ∧ j.Coprime p.2.1 <;>
        simp [← show weight χ p = primeColorWeight P χ p.1 p.2.1 from rfl, hw, hp,
          c, coeff, mul_assoc]
  let A := Icc 1 ⌈5*N⌉₊
  let C : ℝ := Fintype.card (P → Bool)
  have hC : 0 < C := Nat.cast_pos.mpr Fintype.card_pos
  let term (χ : P → Bool) (f : ℤ) (i j : ℕ) :=
    if i.Coprime j ∧ j.Coprime s then ψ i * ψ j * ‖line (block χ) (coeff χ) f i j s‖^2
    else 0
  have hMass (f : ℤ) : lineMass ψ N J ξ f s ≤
      (∑ χ : P → Bool, lineMass ψ N (block χ) (coeff χ) f s) / C := by
    calc
      _ ≤ ∑ i ∈ A, ∑ j ∈ A, (∑ χ : P → Bool, term χ f i j) / C := by
        unfold lineMass
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        by_cases hc : i.Coprime j ∧ j.Coprime s
        · simp only [term, ite_eq_left hc, ← Finset.mul_sum, mul_div_assoc]
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hψ i) (hψ j))
          rw [hline]
          exact norm_sq_average_le _
        · simp [term, hc]
      _ = _ := by
        simp only [← Finset.sum_div]
        congr 1
        calc
          _ = ∑ i ∈ A, ∑ χ : P → Bool, ∑ j ∈ A, term χ f i j :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
  let score (χ : P → Bool) := ∑ f ∈ freqs F, lineMass ψ N (block χ) (coeff χ) f s
  obtain ⟨χ, _, hmax⟩ := Finset.exists_max_image (univ : Finset (P → Bool)) score univ_nonempty
  refine ⟨block χ, coeff χ, filter_subset _ _, ⟨hs, ?_, ?_⟩, ?_, ?_⟩
  · intro p hp
    exact ⟨(hJ p (mem_filter.mp hp).1).1, (hJ p (mem_filter.mp hp).1).2.1,
      (hJ p (mem_filter.mp hp).1).2.2.1⟩
  · intro p hp p' hp'
    have hpJ := (mem_filter.mp hp).1
    have hp'J := (mem_filter.mp hp').1
    exact coprime_of_primeColorWeight_ne_zero (hJ p hpJ).1.ne' (hJ p' hp'J).2.1.ne'
      (hP p hpJ) (mem_filter.mp hp).2 (mem_filter.mp hp').2
  · intro p hp
    have hpJ := (mem_filter.mp hp).1
    have hw : weight χ p ≤ L := (primeColorWeight_le_card P χ p.1 p.2.1).trans (hL p hpJ)
    change ‖(weight χ p : ℂ) * ξ p‖ ≤ _
    rw [norm_mul, Complex.norm_natCast]
    exact mul_le_mul (Nat.cast_le.mpr hw) (hξ p hpJ) (norm_nonneg _) (Nat.cast_nonneg _)
  · calc
      _ ≤ ∑ f ∈ freqs F, (∑ χ' : P → Bool, lineMass ψ N (block χ') (coeff χ') f s) / C :=
        Finset.sum_le_sum fun f _ => hMass f
      _ = (∑ χ' : P → Bool, score χ') / C := by rw [← Finset.sum_div, Finset.sum_comm]
      _ ≤ score χ := by
        apply (div_le_iff₀ hC).2
        calc
          _ ≤ ∑ _χ' : P → Bool, score χ := Finset.sum_le_sum fun x hx => hmax x hx
          _ = _ := by simp [C, mul_comm]

/-- A common divisor bound on the two factors gives a squared loss in the coefficients. -/
theorem exists_color_lineMass_ge_of_divisor_bound
    (ψ : ℕ → ℝ) (N : ℝ) (F : ℕ) (J : Finset Triple) (ξ : Triple → ℂ)
    (B D : ℝ) (s : ℕ) (hs : 0 < s) (hψ : ∀ n, 0 ≤ ψ n) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hJ : ∀ p ∈ J, 0 < p.1 ∧ 0 < p.2.1 ∧ p.1.Coprime s ∧ p.1.Coprime p.2.1)
    (hτ : ∀ p ∈ J, (p.1.divisors.card : ℝ) ≤ D ∧ (p.2.1.divisors.card : ℝ) ≤ D)
    (hξ : ∀ p ∈ J, ‖ξ p‖ ≤ B) :
    ∃ J' : Finset Triple, ∃ ξ' : Triple → ℂ, J' ⊆ J ∧ CrossGood s J' ∧
      (∀ p ∈ J', ‖ξ' p‖ ≤ D ^ 2 * B) ∧
      (∑ f ∈ freqs F, lineMass ψ N J ξ f s) ≤ ∑ f ∈ freqs F, lineMass ψ N J' ξ' f s := by
  let L := ⌊D ^ 2⌋₊
  have hL (p : Triple) (hp : p ∈ J) :
      2 ^ (p.1.primeFactors.card + p.2.1.primeFactors.card) ≤ L := by
    apply Nat.le_floor
    have ha : (2 : ℝ) ^ p.1.primeFactors.card ≤ p.1.divisors.card := by
      exact_mod_cast two_pow_primeFactors_card_le_divisors_card (hJ p hp).1.ne'
    have hb : (2 : ℝ) ^ p.2.1.primeFactors.card ≤ p.2.1.divisors.card := by
      exact_mod_cast two_pow_primeFactors_card_le_divisors_card (hJ p hp).2.1.ne'
    push_cast
    rw [pow_add, pow_two]
    exact mul_le_mul (ha.trans (hτ p hp).1) (hb.trans (hτ p hp).2) (by positivity) hD
  obtain ⟨J', ξ', hsub, hCross, hξ', hMass⟩ :=
    exists_color_lineMass_ge ψ N F L J ξ B s hs hψ hJ hL hξ
  exact ⟨J', ξ', hsub, hCross, fun p hp => (hξ' p hp).trans
    (mul_le_mul_of_nonneg_right (Nat.floor_le (sq_nonneg D)) hB), hMass⟩

end TwinSwitch.ETwo
end

section
open Finset
open scoped Classical ComplexConjugate

namespace TwinSwitch.ETwo

private abbrev PackIndex := Σ _ : ℕ, Σ _ : ℤ, Triple × Triple

private def packEmbedding : PackIndex ↪ MassPoint where
  toFun x := pack x.1 x.2.1 x.2.2.1 x.2.2.2
  inj' := by
    intro a b hab
    let unpack (p : MassPoint) : PackIndex :=
      ⟨p.s, p.f, (p.a₁, p.a₂, p.h), (p.a₁', p.a₂', p.h')⟩
    exact congrArg unpack hab

/-- Choose one color for each surviving factor and assemble the squared lines into a kernel sum. -/
theorem exists_pack_lineMass
    (ψ : ℕ → ℝ) (N : ℝ) (T R S H F : ℕ)
    (J : ℕ → Finset Triple) (ξ : ℕ → Triple → ℂ) (B D : ℝ)
    (hS : 0 < S) (hψ : ∀ n, 0 ≤ ψ n) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hbox : ∀ s ∈ Icc S (2*S), ∀ p ∈ J s,
      p.1 ∈ Icc T (4*T) ∧ p.2.1 ∈ Icc R (2*R) ∧ p.2.2.natAbs ∈ Icc 1 H)
    (hJ : ∀ s ∈ Icc S (2*S), ∀ p ∈ J s,
      0 < p.1 ∧ 0 < p.2.1 ∧ p.1.Coprime s ∧ p.1.Coprime p.2.1)
    (hτ : ∀ s ∈ Icc S (2*S), ∀ p ∈ J s,
      (p.1.divisors.card : ℝ) ≤ D ∧ (p.2.1.divisors.card : ℝ) ≤ D)
    (hξ : ∀ s ∈ Icc S (2*S), ∀ p ∈ J s, ‖ξ s p‖ ≤ B) :
    ∃ U : Finset MassPoint, ∃ v : MassPoint → ℂ, (∀ p ∈ U, p.InBox T R S H F) ∧
      (∀ p ∈ U, ‖v p‖ ≤ (D^2 * B)^2) ∧
      (∑ s ∈ Icc S (2*S), ∑ f ∈ freqs F, lineMass ψ N (J s) (ξ s) f s) ≤
        ‖∑ p ∈ U, v p * DIKernel ψ N p.ρ p.σ p.w‖ := by
  let W := Icc S (2*S)
  have hchoice (s : ℕ) : ∃ Js : Finset Triple, ∃ ξs : Triple → ℂ, s ∈ W →
      Js ⊆ J s ∧ CrossGood s Js ∧ (∀ p ∈ Js, ‖ξs p‖ ≤ D^2 * B) ∧
      (∑ f ∈ freqs F, lineMass ψ N (J s) (ξ s) f s) ≤
        ∑ f ∈ freqs F, lineMass ψ N Js ξs f s := by
    by_cases hs : s ∈ W
    · obtain ⟨Js, ξs, hJs⟩ :=
        exists_color_lineMass_ge_of_divisor_bound ψ N F (J s) (ξ s) B D s
          (hS.trans_le (mem_Icc.mp hs).1) hψ hB hD (hJ s hs) (hτ s hs) (hξ s hs)
      exact ⟨Js, ξs, fun _ => hJs⟩
    · exact ⟨∅, ξ s, fun h => (hs h).elim⟩
  choose Js ξs hJs using hchoice
  let I : Finset PackIndex := W.sigma fun s => (freqs F).sigma fun _ => Js s ×ˢ Js s
  let U := I.map packEmbedding
  let v (p : MassPoint) :=
    ξs p.s (p.a₁, p.a₂, p.h) * conj (ξs p.s (p.a₁', p.a₂', p.h'))
  have hmem (x : PackIndex) (hx : x ∈ I) :
      x.1 ∈ W ∧ x.2.1 ∈ freqs F ∧ x.2.2.1 ∈ Js x.1 ∧ x.2.2.2 ∈ Js x.1 := by
    simpa only [I, Finset.mem_sigma, Finset.mem_product] using hx
  refine ⟨U, v, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨hs, hf, ha, hb⟩ := hmem x hx
    obtain ⟨h₁, h₂, hh⟩ := hbox x.1 hs x.2.2.1 ((hJs x.1 hs).1 ha)
    obtain ⟨h₁', h₂', hh'⟩ := hbox x.1 hs x.2.2.2 ((hJs x.1 hs).1 hb)
    have hf' : x.2.1.natAbs ∈ Icc 1 F := by
      simp only [freqs, mem_erase, mem_Icc] at hf ⊢
      omega
    exact ⟨h₁, h₁', h₂, h₂', hs, hh, hh', hf'⟩
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨hs, _, ha, hb⟩ := hmem x hx
    change ‖ξs x.1 x.2.2.1 * conj (ξs x.1 x.2.2.2)‖ ≤ _
    rw [norm_mul, Complex.norm_conj, pow_two]
    exact mul_le_mul ((hJs x.1 hs).2.2.1 _ ha) ((hJs x.1 hs).2.2.1 _ hb)
      (norm_nonneg _) (mul_nonneg (sq_nonneg D) hB)
  · let E := ∑ s ∈ W, ∑ f ∈ freqs F, lineMass ψ N (Js s) (ξs s) f s
    have heq : (E : ℂ) = ∑ p ∈ U, v p * DIKernel ψ N p.ρ p.σ p.w := by
      simp only [E, Complex.ofReal_sum, U, Finset.sum_map, I, Finset.sum_sigma, Finset.sum_product]
      apply Finset.sum_congr rfl
      intro s hs
      apply Finset.sum_congr rfl
      intro f _
      rw [lineMass_eq ψ N (Js s) (ξs s) f s (hJs s hs).2.1]
      rfl
    calc
      _ ≤ E := Finset.sum_le_sum fun s hs => (hJs s hs).2.2.2
      _ ≤ |E| := le_abs_self _
      _ = _ := by rw [← heq, Complex.norm_real, Real.norm_eq_abs]

end TwinSwitch.ETwo
end

section
open MeasureTheory Finset SwitchSqrt
open scoped Classical ComplexConjugate

namespace TwinSwitch.ETwo

noncomputable section

/-- The change of variables in Li (79) also absorbs the small rational phase
exactly. This includes a translation of the original long bump. -/
def centerShift (M : ℕ) (M₀ : ℝ) (i : ℕ) : ℝ :=
  (2 / i - M₀) / M

def density (M : ℕ) (M₀ : ℝ) (q i : ℕ) (τ : ℝ) : ℂ :=
  bumpC (q * τ + centerShift M M₀ i)

def freePhase (M t u : ℕ) (h : ℤ) (τ : ℝ) : ℂ :=
  eC (-τ * h * M / ((t:ℝ) * u))

def τSet (Q : ℕ) : Set ℝ :=
  Set.Icc (-20 / (Q:ℝ)) (20 / (Q:ℝ))

lemma density_norm (M : ℕ) (M₀ : ℝ) (q i : ℕ) (τ : ℝ) :
    ‖density M M₀ q i τ‖ ≤ 1 := by
  rw [density, bumpC, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (bumpFun_nonneg _)]
  exact bumpFun_le_one _

lemma density_zero {M Q q i : ℕ} {M₀ τ : ℝ}
    (hM : 1 ≤ M) (hM₀ : |M₀| ≤ 4 * M) (hi : 1 ≤ i)
    (hq : q ∈ qWindow Q) (hτ : τ ∉ τSet Q) :
    density M M₀ q i τ = 0 := by
  have hm : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  have hii : 1 ≤ (i:ℝ) := by exact_mod_cast hi
  have hq1 : 1 ≤ q := (mem_Icc.mp (mem_filter.mp hq).1).1
  have hq3 : q ≤ 3*Q := (mem_Icc.mp (mem_filter.mp hq).1).2
  have hq2 : (Q:ℝ) ≤ 2*q := by exact_mod_cast (mem_filter.mp hq).2.1
  have hQ : 0 < (Q:ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hδ : |centerShift M M₀ i| ≤ 6 := by
    rw [centerShift, abs_div, abs_of_pos (show (0:ℝ) < M by linarith),
      div_le_iff₀ (show (0:ℝ) < M by linarith)]
    have hi' : |2 / (i:ℝ)| ≤ 2 := by
      rw [abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
      linarith
    linarith [abs_sub (2 / (i:ℝ)) M₀]
  rw [density, bumpC]
  simp only [τSet, Set.mem_Icc, not_and_or, not_le] at hτ
  rcases hτ with h | h
  · have ht : τ < 0 := lt_trans h (div_neg_of_neg_of_pos (by norm_num) hQ)
    have hτQ := (lt_div_iff₀ hQ).mp h
    rw [bumpFun_eq_zero_of_le, Complex.ofReal_zero]
    linarith [(abs_le.mp hδ).2, mul_le_mul_of_nonpos_left hq2 ht.le]
  · have ht : 0 < τ := lt_trans (by positivity) h
    have hτQ := (div_lt_iff₀ hQ).mp h
    rw [bumpFun_eq_zero_of_ge, Complex.ofReal_zero]
    linarith [(abs_le.mp hδ).1, mul_le_mul_of_nonneg_left hq2 ht.le]

lemma freePhase_continuous (M t u : ℕ) (h : ℤ) :
    Continuous (freePhase M t u h) := by
  unfold freePhase eC
  fun_prop

lemma density_continuous (M : ℕ) (M₀ : ℝ) (q i : ℕ) :
    Continuous (density M M₀ q i) := by
  unfold density
  exact bumpC_contDiff.continuous.comp (by fun_prop)

lemma smoothPhase_eq {M Q q i : ℕ} {M₀ : ℝ}
    (hM : 1 ≤ M) (hM₀ : |M₀| ≤ 4*M) (hi : 1 ≤ i)
    (hq : q ∈ qWindow Q) {t u : ℕ} (ht : 1 ≤ t) (hu : 1 ≤ u) (h : ℤ) :
    smoothPhase M M₀ q i t u h / (q:ℂ) =
      ∫ τ in τSet Q, density M M₀ q i τ * freePhase M t u h τ := by
  have hq1 : 1 ≤ q := (mem_Icc.mp (mem_filter.mp hq).1).1
  have hq0 : (0:ℝ) < q := by positivity
  let ξ : ℝ := (h:ℝ)*M / ((q:ℝ)*t*u)
  let c : ℝ := centerShift M M₀ i
  let φ (x : ℝ) : ℂ := eC (-(x * ξ)) * bumpC x
  have hφ : (∫ x : ℝ, φ x) = bumpHat ξ := by
    rw [bumpHat, fourier_real_eq_eC]
  have hsub : (∫ τ : ℝ, φ (q*τ+c)) = |(q:ℝ)⁻¹| • ∫ x : ℝ, φ x := by
    have hm := Measure.integral_comp_mul_left (fun y : ℝ => φ (y+c)) (q:ℝ)
    have ha := integral_add_right_eq_self (μ := volume) φ c
    simpa [ha] using hm
  have hs : ∀ τ : ℝ, density M M₀ q i τ * freePhase M t u h τ =
      φ (q*τ+c) * eC (-(h:ℝ)*M₀/((q:ℝ)*t*u)) * eC (2*(h:ℝ)/((q:ℝ)*t*u*i)) := by
    intro τ
    change bumpC (q*τ+c) * eC _ = eC _ * bumpC (q*τ+c) * _ * _
    rw [mul_right_comm (eC _) (bumpC _) _, mul_right_comm (eC _ * _) (bumpC _) _,
      ← eC_add, ← eC_add, mul_comm (bumpC _)]
    congr 2
    dsimp only [ξ, c, centerShift]
    field_simp
    ring
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun τ hτ => by
       rw [density_zero hM hM₀ hi hq hτ, zero_mul])]
  simp_rw [hs]
  rw [integral_mul_const, integral_mul_const, hsub, hφ, Complex.real_smul,
    abs_of_pos (inv_pos.mpr hq0), Complex.ofReal_inv, Complex.ofReal_natCast]
  unfold smoothPhase
  dsimp only [ξ]
  ring

end
end TwinSwitch.ETwo
end

section
open MeasureTheory Finset SwitchSqrt
open scoped Classical ComplexConjugate

namespace TwinSwitch.ETwo

noncomputable section

def bare (lwt : ℕ → ℂ) (M H T : ℕ) (f : ℤ) (i j : ℕ) (τ : ℝ) : ℂ :=
  ∑ t ∈ Icc T (4*T), ∑ u ∈ Icc T (4*T),
    if modCond i j t u then
      lwt t * conj (lwt u) / ((t:ℂ)*u) *
        ∑ h ∈ freqs H, freePhase M t u h τ * phaseInv (j*t) (i*u) (2*h*f)
    else 0

lemma bare_continuous (lwt : ℕ → ℂ) (M H T : ℕ) (f : ℤ) (i j : ℕ) :
    Continuous (bare lwt M H T f i j) := by
  apply continuous_finsetSum
  intro t _
  apply continuous_finsetSum
  intro u _
  by_cases hc : modCond i j t u
  · simp only [ite_eq_left hc]
    exact continuous_const.mul (continuous_finsetSum _ fun h _ =>
      (freePhase_continuous M t u h).mul continuous_const)
  · simp only [ite_eq_right hc]
    exact continuous_const

lemma rawInner_eq_integral (lwt : ℕ → ℂ) (H : ℕ)
    {M Q q i T : ℕ} {M₀ : ℝ} (j : ℕ)
    (hM : 1 ≤ M) (hM₀ : |M₀| ≤ 4*M) (hi : 1 ≤ i)
    (hT : 1 ≤ T) (hq : q ∈ qWindow Q) :
    rawInner lwt M H T M₀ q i j =
      ∫ τ in τSet Q, density M M₀ q i τ * bare lwt M H T (compDiv q i j) i j τ := by
  let g (t u : ℕ) (τ : ℝ) :=
    if modCond i j t u then
      lwt t * conj (lwt u) / ((t:ℂ)*u) *
        ∑ h ∈ freqs H, freePhase M t u h τ * phaseInv (j*t) (i*u) (2*h*compDiv q i j)
    else 0
  have hg (t u : ℕ) : Continuous (g t u) := by
    unfold g
    by_cases hc : modCond i j t u
    · simp only [ite_eq_left hc]
      exact continuous_const.mul (continuous_finsetSum _ fun h _ =>
        (freePhase_continuous M t u h).mul continuous_const)
    · simp only [ite_eq_right hc]
      exact continuous_const
  change _ = ∫ τ in τSet Q, density M M₀ q i τ *
    (∑ t ∈ Icc T (4*T), ∑ u ∈ Icc T (4*T), g t u τ)
  have hcont (t u : ℕ) : Continuous (fun τ => density M M₀ q i τ * g t u τ) :=
    (density_continuous _ _ _ _).mul (hg t u)
  simp_rw [Finset.mul_sum]
  unfold τSet
  rw [integral_finsetSum _ fun t _ =>
    (continuous_finsetSum _ fun u _ => hcont t u).integrableOn_Icc]
  apply sum_congr rfl
  intro t ht
  rw [integral_finsetSum _ fun u _ => (hcont t u).integrableOn_Icc]
  apply sum_congr rfl
  intro u hu
  have ht1 := hT.trans (mem_Icc.mp ht).1
  have hu1 := hT.trans (mem_Icc.mp hu).1
  by_cases hc : modCond i j t u
  · simp only [g, ite_eq_left hc]
    simp_rw [mul_left_comm (density _ _ _ _ _) (lwt t * _ / _) _, Finset.mul_sum,
      ← mul_assoc]
    rw [integral_finsetSum]
    · apply sum_congr rfl
      intro h _
      rw [smoothPhase_eq hM hM₀ hi hq ht1 hu1 h, integral_mul_const, ← integral_const_mul]
      congr 1
      exact integral_congr_ae (Filter.Eventually.of_forall fun τ => (mul_assoc _ _ _).symm)
    · intro h _
      exact (((continuous_const.mul (density_continuous _ _ _ _)).mul
        (freePhase_continuous _ _ _ _)).mul continuous_const).integrableOn_Icc
  · simp [g, hc]

def outerSet (N Q : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((qWindow Q) ×ˢ Icc N (2*N) ×ˢ Icc N (2*N)).filter
    fun p => pairCond p.1 p.2.1 p.2.2

lemma mem_outerSet {N Q : ℕ} {p : ℕ × ℕ × ℕ} :
    p ∈ outerSet N Q ↔ p.1 ∈ qWindow Q ∧ p.2.1 ∈ Icc N (2*N) ∧
                         p.2.2 ∈ Icc N (2*N) ∧ pairCond p.1 p.2.1 p.2.2 := by
  simp only [outerSet, mem_filter, mem_product]
  tauto

def outerTerm (α lwt : ℕ → ℂ) (M Q T H : ℕ) (M₀ : ℝ)
    (p : ℕ × ℕ × ℕ) (τ : ℝ) : ℂ :=
  let q := p.1
  let i := p.2.1
  let j := p.2.2
  (bumpFun ((q:ℝ)/Q):ℂ) * α i * conj (α j) *
    (density M M₀ q i τ * bare lwt M H T (compDiv q i j) i j τ)

lemma raw_eq_integral (α lwt : ℕ → ℂ) (H : ℕ)
    {M N Q R S : ℕ} {M₀ : ℝ}
    (hM : 1 ≤ M) (hM₀ : |M₀| ≤ 4*M) (hN : 1 ≤ N) (hT : 1 ≤ R*S) :
    raw α lwt M N Q R S H M₀ =
      ∫ τ in τSet Q, ∑ p ∈ outerSet N Q, outerTerm α lwt M Q (R*S) H M₀ p τ := by
  have hcont (p : ℕ × ℕ × ℕ) :
      Continuous (outerTerm α lwt M Q (R*S) H M₀ p) :=
    continuous_const.mul ((density_continuous _ _ _ _).mul (bare_continuous _ _ _ _ _ _ _))
  unfold τSet
  rw [integral_finsetSum _ fun p _ => (hcont p).integrableOn_Icc]
  simp only [outerSet, sum_filter, sum_product, raw]
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j _
  split_ifs
  · rw [rawInner_eq_integral lwt H j hM hM₀ (hN.trans (mem_Icc.mp hi).1) hT hq,
      ← integral_const_mul]
    rfl
  · rfl

end
end TwinSwitch.ETwo
end

section
open Finset MeasureTheory
open scoped Classical

namespace TwinSwitch.ETwo

noncomputable section

def quotientIndex (p : ℕ × ℕ × ℕ) : ℤ × ℕ × ℕ :=
  (compDiv p.1 p.2.1 p.2.2, p.2.1, p.2.2)

lemma compDiv_mul {q i j : ℕ} (h : pairCond q i j) :
    compDiv q i j * q = (i:ℤ) - j :=
  Int.ediv_mul_cancel (Nat.modEq_iff_dvd.mp (show j ≡ i [MOD q] from h.2.2.symm))

lemma compDiv_ne_zero {q i j : ℕ} (h : pairCond q i j) : compDiv q i j ≠ 0 := by
  intro h0
  have he := compDiv_mul h
  rw [h0, zero_mul] at he
  exact h.1 (by omega)

lemma mem_freqs {x : ℤ} {F : ℕ} :
    x ∈ freqs F ↔ x.natAbs ∈ Icc 1 F := by
  simp only [freqs, mem_erase, mem_Icc]
  omega

lemma quotientIndex_mem {N Q F : ℕ} (hQ : 1 ≤ Q) (hF : 2*N ≤ F*Q)
    {p : ℕ × ℕ × ℕ} (hp : p ∈ outerSet N Q) :
    quotientIndex p ∈ freqs F ×ˢ Icc N (2*N) ×ˢ Icc N (2*N) := by
  obtain ⟨hq, hi, hj, h⟩ := mem_outerSet.mp hp
  refine mem_product.mpr ⟨mem_freqs.mpr (mem_Icc.mpr ⟨?_, ?_⟩), mem_product.mpr ⟨hi, hj⟩⟩
  · exact Int.natAbs_pos.mpr (compDiv_ne_zero h)
  · have he := congrArg Int.natAbs (compDiv_mul h)
    rw [Int.natAbs_mul, Int.natAbs_natCast] at he
    have hi' := mem_Icc.mp hi
    have hj' := mem_Icc.mp hj
    have hq' := (mem_filter.mp hq).2.1
    apply Nat.le_of_mul_le_mul_right _ hQ
    calc
      _ ≤ (compDiv p.1 p.2.1 p.2.2).natAbs * (2*p.1) :=
        Nat.mul_le_mul_left _ hq'
      _ = 2 * ((p.2.1:ℤ) - p.2.2).natAbs := by rw [← he]; ring
      _ ≤ 2*N := by omega
      _ ≤ F*Q := hF

lemma quotientIndex_inj (N Q : ℕ) :
    Set.InjOn quotientIndex (outerSet N Q) := by
  rintro ⟨q,i,j⟩ hp ⟨q',i',j'⟩ hp' he
  simp only [quotientIndex, Prod.mk.injEq] at he
  obtain ⟨he, rfl, rfl⟩ := he
  have hc : pairCond q i j := (mem_outerSet.mp hp).2.2.2
  have hc' : pairCond q' i j := (mem_outerSet.mp hp').2.2.2
  have hq : (q:ℤ) = q' := mul_left_cancel₀ (compDiv_ne_zero hc)
    ((compDiv_mul hc).trans (by rw [he, compDiv_mul hc']))
  have : q = q' := by exact_mod_cast hq
  subst q'
  rfl

lemma outerSet_card {N Q F : ℕ} (hN : 1 ≤ N) (hQ : 1 ≤ Q) (hF : 2*N ≤ F*Q)
    (hF' : F*Q ≤ 3*N) (hF1 : 1 ≤ F) :
    (outerSet N Q).card ≤ 54*N^2 := by
  let f : ℕ × ℕ × ℕ → ℕ × ℕ × ℤ :=
    fun p => (p.1,p.2.1,compDiv p.1 p.2.1 p.2.2)
  have hcard : (outerSet N Q).card ≤
      (Icc 1 (3*Q) ×ˢ Icc N (2*N) ×ˢ Icc (-(F:ℤ)) F).card := by
    apply card_le_card_of_injOn f
    · intro p hp
      obtain ⟨hq,hi,hj,_⟩ := mem_outerSet.mp hp
      exact mem_product.mpr ⟨(mem_filter.mp hq).1, mem_product.mpr
        ⟨hi, (mem_erase.mp (mem_product.mp (quotientIndex_mem hQ hF hp)).1).2⟩⟩
    · rintro ⟨q,i,j⟩ hp ⟨q',i',j'⟩ hp' he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨rfl,rfl,he⟩ := he
      have hc : pairCond q i j := (mem_outerSet.mp hp).2.2.2
      have hc' : pairCond q i j' := (mem_outerSet.mp hp').2.2.2
      have h := compDiv_mul hc
      rw [he, compDiv_mul hc'] at h
      have h' : j = j' := by omega
      subst j'
      rfl
  apply hcard.trans
  rw [card_product, card_product]
  have h₁ : (Icc 1 (3*Q)).card ≤ 3*Q := by rw [Nat.card_Icc]; omega
  have h₂ : (Icc N (2*N)).card ≤ 2*N := by rw [Nat.card_Icc]; omega
  have h₃ : (Icc (-(F:ℤ)) F).card ≤ 3*F := by rw [Int.card_Icc]; omega
  calc
    _ ≤ 3*Q*(2*N*(3*F)) := Nat.mul_le_mul h₁ (Nat.mul_le_mul h₂ h₃)
    _ = 18*N*(F*Q) := by ring
    _ ≤ 18*N*(3*N) := Nat.mul_le_mul_left _ hF'
    _ = 54*N^2 := by ring

lemma outerTerm_norm {α : ℕ → ℂ} {B : ℝ} {N Q : ℕ}
    (hα : ∀ n ∈ Icc N (2*N), ‖α n‖ ≤ B)
    (lwt : ℕ → ℂ) (M T H : ℕ) (M₀ : ℝ)
    {p : ℕ × ℕ × ℕ} (hp : p ∈ outerSet N Q) (τ : ℝ) :
    ‖outerTerm α lwt M Q T H M₀ p τ‖ ≤
      B^2 * ‖bare lwt M H T (quotientIndex p).1 p.2.1 p.2.2 τ‖ := by
  obtain ⟨_,hi,hj,_⟩ := mem_outerSet.mp hp
  have hb : ‖(SwitchSqrt.bumpFun ((p.1:ℝ) / Q):ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (SwitchSqrt.bumpFun_nonneg _)]
    exact SwitchSqrt.bumpFun_le_one _
  simp only [outerTerm, quotientIndex, norm_mul, RCLike.norm_conj, sq]
  calc
    _ ≤ 1 * B * B * (1 * ‖bare lwt M H T (compDiv p.1 p.2.1 p.2.2) p.2.1 p.2.2 τ‖) := by
      have hB := (norm_nonneg _).trans (hα _ hi)
      gcongr
      · exact hα _ hi
      · exact hα _ hj
      · exact density_norm _ _ _ _ _
    _ = _ := by simp

end
end TwinSwitch.ETwo
end

section
open Finset
open scoped Classical ComplexConjugate

namespace TwinSwitch.ETwo

noncomputable section

def triples (R S H s : ℕ) : Finset Triple :=
  (Icc (R*S) (4*(R*S)) ×ˢ Icc R (2*R) ×ˢ freqs H).filter fun p =>
    p.1.Coprime p.2.1 ∧ p.1.Coprime s ∧ Odd p.1 ∧ Odd (p.2.1*s)

def coeff (w : ℕ → ℕ → ℂ) (M R S : ℕ) (τ : ℝ) (s : ℕ) (p : Triple) : ℂ :=
  splitWeight R S w p.1 * conj (w p.2.1 s) / ((p.1:ℂ)*↑(p.2.1*s)) *
    freePhase M p.1 (p.2.1*s) p.2.2 τ

lemma splitWeight_sum (R S : ℕ) (w : ℕ → ℕ → ℂ) (g : ℕ → ℂ) :
    ∑ u ∈ Icc (R*S) (4*(R*S)), conj (splitWeight R S w u) * g u =
      ∑ s ∈ Icc S (2*S), ∑ r ∈ Icc R (2*R), conj (w r s) * g (r*s) := by
  simp only [splitWeight, map_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  rw [sum_comm]
  refine sum_congr rfl fun r hr => ?_
  have hrs : r*s ∈ Icc (R*S) (4*(R*S)) := by
    obtain ⟨hr₁,hr₂⟩ := mem_Icc.mp hr
    obtain ⟨hs₁,hs₂⟩ := mem_Icc.mp hs
    exact mem_Icc.mpr ⟨Nat.mul_le_mul hr₁ hs₁,
      (Nat.mul_le_mul hr₂ hs₂).trans_eq (by ring)⟩
  rw [sum_eq_single_of_mem (r*s) hrs]
  · simp
  · intro u _ hne
    simp [hne]

/-- Separate the factor s of the second modulus, keeping the first modulus intact. -/
lemma bare_eq_lines (w : ℕ → ℕ → ℂ) (M R S H : ℕ) (f : ℤ) (i j : ℕ) (τ : ℝ) :
    bare (splitWeight R S w) M H (R*S) f i j τ =
      ∑ s ∈ Icc S (2*S), if j.Coprime s then
        line (triples R S H s) (coeff w M R S τ s) f i j s else 0 := by
  let g (t u : ℕ) := if modCond i j t u then
    splitWeight R S w t / ((t:ℂ)*u) *
      ∑ h ∈ freqs H, freePhase M t u h τ * phaseInv (j*t) (i*u) (2*h*f) else 0
  have he : bare (splitWeight R S w) M H (R*S) f i j τ =
      ∑ t ∈ Icc (R*S) (4*(R*S)), ∑ s ∈ Icc S (2*S),
        ∑ r ∈ Icc R (2*R), conj (w r s) * g t (r*s) := by
    refine sum_congr rfl fun t _ => ?_
    rw [← splitWeight_sum R S w (g t)]
    refine sum_congr rfl fun u _ => ?_
    unfold g
    split_ifs <;> ring
  rw [he, sum_comm]
  refine sum_congr rfl fun s _ => ?_
  by_cases hjs : j.Coprime s
  · rw [ite_eq_left hjs]
    simp only [line, triples, sum_filter, sum_product]
    refine sum_congr rfl fun t _ => sum_congr rfl fun r _ => ?_
    have he' : i * (r*s) = i*s*r := by ring
    simp only [g, modCond, Nat.coprime_mul_iff_right, he', coeff]
    by_cases htr : t.Coprime r
    · by_cases hts : t.Coprime s
      · by_cases ht : Odd t
        · by_cases hu : Odd (r*s)
          · by_cases hi : i.Coprime t
            · by_cases hj : j.Coprime r
              · simp [ht, hu, mul_sum]
                rw [ite_eq_left ⟨⟨htr,hts⟩,hi,hj,hjs⟩, ite_eq_left ⟨htr,hts⟩, ite_eq_left ⟨hi,hj⟩]
                refine sum_congr rfl fun h _ => ?_
                ring
              · simp [hj]
            · simp [hi]
          · simp [hu]
        · simp [ht]
      · simp [hts]
    · simp [htr]
  · simp [g, modCond, Nat.coprime_mul_iff_right, hjs]

end
end TwinSwitch.ETwo
end

section
open Finset
open scoped Classical

namespace TwinSwitch.ETwo

private theorem mem_triples_iff {R S H s : ℕ} {p : Triple} :
    p ∈ triples R S H s ↔
      p.1 ∈ Icc (R*S) (4*(R*S)) ∧ p.2.1 ∈ Icc R (2*R) ∧ p.2.2.natAbs ∈ Icc 1 H ∧
        p.1.Coprime p.2.1 ∧ p.1.Coprime s ∧ Odd p.1 ∧ Odd (p.2.1*s) := by
  simp only [triples, mem_filter, mem_product, mem_freqs, and_assoc]

/-- Each surviving factor of a modulus contributes at most one summand. -/
theorem norm_splitWeight_le {R S t : ℕ} (w : ℕ → ℕ → ℂ) {B : ℝ}
    (hS : 1 ≤ S) (ht : 0 < t) (hB : 0 ≤ B)
    (hw : ∀ r ∈ Icc R (2*R), ∀ s ∈ Icc S (2*S), ‖w r s‖ ≤ B) :
    ‖splitWeight R S w t‖ ≤ (t.divisors.card : ℝ) * B := by
  let A := (Icc S (2*S) ×ˢ Icc R (2*R)).filter fun p => t = p.2 * p.1
  have hsum : splitWeight R S w t = ∑ p ∈ A, w p.2 p.1 := by
    simp only [splitWeight, A, Finset.sum_filter, Finset.sum_product]
  have hcard : A.card ≤ t.divisors.card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro p hp
      have he : t = p.2 * p.1 := (mem_filter.mp hp).2
      exact Nat.mem_divisors.mpr ⟨⟨p.2, he.trans (mul_comm _ _)⟩, ht.ne'⟩
    · intro p hp q hq hpq
      have hp₁ : 0 < p.1 :=
        hS.trans ((mem_Icc.mp (mem_product.mp (mem_filter.mp hp).1).1).1)
      have hpe : t = p.2 * p.1 := (mem_filter.mp hp).2
      have hqe : t = q.2 * q.1 := (mem_filter.mp hq).2
      apply Prod.ext hpq
      apply mul_right_cancel₀ hp₁.ne'
      exact hpe.symm.trans (hqe.trans (by rw [hpq]))
  calc
    _ ≤ ∑ p ∈ A, ‖w p.2 p.1‖ := hsum ▸ norm_sum_le A (fun p => w p.2 p.1)
    _ ≤ ∑ _p ∈ A, B := Finset.sum_le_sum fun _ hp =>
      hw _ (mem_product.mp (mem_filter.mp hp).1).2 _ (mem_product.mp (mem_filter.mp hp).1).1
    _ = (A.card : ℝ) * B := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hB

/-- Pointwise bound for the coefficient of one bare line. -/
theorem norm_coeff_le {M R S H s : ℕ} (w : ℕ → ℕ → ℂ) (τ : ℝ) {B D : ℝ}
    (hR : 1 ≤ R) (hS : 1 ≤ S) (hB : 0 ≤ B)
    (hd : ∀ t ∈ Icc 1 (4*(R*S)), (t.divisors.card : ℝ) ≤ D)
    (hw : ∀ r ∈ Icc R (2*R), ∀ v ∈ Icc S (2*S), ‖w r v‖ ≤ B)
    (hs : s ∈ Icc S (2*S)) {p : Triple} (hp : p ∈ triples R S H s) :
    ‖coeff w M R S τ s p‖ ≤ D * B^2 / ((R*S : ℕ) : ℝ)^2 := by
  obtain ⟨ht, hr, _, _, _, _, _⟩ := mem_triples_iff.mp hp
  have hT : 0 < R*S := Nat.mul_pos hR hS
  have htpos : 0 < p.1 := hT.trans_le (mem_Icc.mp ht).1
  have ht' : p.1 ∈ Icc 1 (4*(R*S)) := mem_Icc.mpr ⟨htpos, (mem_Icc.mp ht).2⟩
  have hsplit : ‖splitWeight R S w p.1‖ ≤ D * B :=
    (norm_splitWeight_le w hS htpos hB hw).trans (mul_le_mul_of_nonneg_right (hd _ ht') hB)
  have hnum : ‖splitWeight R S w p.1‖ * ‖w p.2.1 s‖ ≤ D * B^2 := by
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul hsplit (hw _ hr s hs) (norm_nonneg _)
      ((norm_nonneg _).trans hsplit)
  have htR : ((R*S : ℕ) : ℝ) ≤ p.1 := by exact_mod_cast (mem_Icc.mp ht).1
  have hrR : ((R*S : ℕ) : ℝ) ≤ (p.2.1 * s : ℕ) := by
    exact_mod_cast Nat.mul_le_mul (mem_Icc.mp hr).1 (mem_Icc.mp hs).1
  have hden : ((R*S : ℕ) : ℝ)^2 ≤ (p.1 : ℝ) * ((p.2.1 * s : ℕ) : ℝ) := by
    rw [pow_two]
    exact mul_le_mul htR hrR (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  simp only [coeff, norm_mul, norm_div, Complex.norm_conj, Complex.norm_natCast,
    freePhase, SwitchSqrt.norm_eC, mul_one]
  apply (div_le_div_of_nonneg_right hnum (by positivity)).trans
  exact div_le_div_of_nonneg_left ((by positivity : 0 ≤
    ‖splitWeight R S w p.1‖ * ‖w p.2.1 s‖).trans hnum) (by positivity) hden

/-- Apply coloring and the exact square expansion to the bare line coefficients. -/
theorem exists_pack_coeff (ψ : ℕ → ℝ) (N : ℝ) (M R S H F : ℕ)
    (w : ℕ → ℕ → ℂ) (τ B D : ℝ)
    (hR : 1 ≤ R) (hS : 1 ≤ S) (hψ : ∀ n, 0 ≤ ψ n) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hd : ∀ t ∈ Icc 1 (4*(R*S)), (t.divisors.card : ℝ) ≤ D)
    (hw : ∀ r ∈ Icc R (2*R), ∀ s ∈ Icc S (2*S), ‖w r s‖ ≤ B) :
    ∃ U : Finset MassPoint, ∃ v : MassPoint → ℂ, (∀ p ∈ U, p.InBox (R*S) R S H F) ∧
      (∀ p ∈ U, ‖v p‖ ≤ (D^3 * B^2 / ((R*S : ℕ) : ℝ)^2)^2) ∧
      (∑ s ∈ Icc S (2*S), ∑ f ∈ freqs F,
        lineMass ψ N (triples R S H s) (coeff w M R S τ s) f s) ≤
        ‖∑ p ∈ U, v p * DIKernel ψ N p.ρ p.σ p.w‖ := by
  have hT : 1 ≤ R*S := Nat.mul_pos hR hS
  have hRT : R ≤ R*S := by simpa only [mul_one] using Nat.mul_le_mul_left R hS
  have hbox (s : ℕ) (_hs : s ∈ Icc S (2*S)) (p : Triple) (hp : p ∈ triples R S H s) :
      p.1 ∈ Icc (R*S) (4*(R*S)) ∧ p.2.1 ∈ Icc R (2*R) ∧ p.2.2.natAbs ∈ Icc 1 H :=
    let ⟨ht, hr, hh, _⟩ := mem_triples_iff.mp hp
    ⟨ht, hr, hh⟩
  have hJ (s : ℕ) (_hs : s ∈ Icc S (2*S)) (p : Triple) (hp : p ∈ triples R S H s) :
      0 < p.1 ∧ 0 < p.2.1 ∧ p.1.Coprime s ∧ p.1.Coprime p.2.1 :=
    let ⟨ht, hr, _, htr, hts, _, _⟩ := mem_triples_iff.mp hp
    ⟨hT.trans (mem_Icc.mp ht).1, hR.trans (mem_Icc.mp hr).1, hts, htr⟩
  have hτ (s : ℕ) (_hs : s ∈ Icc S (2*S)) (p : Triple) (hp : p ∈ triples R S H s) :
      (p.1.divisors.card : ℝ) ≤ D ∧ (p.2.1.divisors.card : ℝ) ≤ D := by
    obtain ⟨ht, hr, _⟩ := mem_triples_iff.mp hp
    obtain ⟨ht₁, ht₂⟩ := mem_Icc.mp ht
    obtain ⟨hr₁, hr₂⟩ := mem_Icc.mp hr
    exact ⟨hd _ (mem_Icc.mpr ⟨hT.trans ht₁, ht₂⟩),
      hd _ (mem_Icc.mpr ⟨hR.trans hr₁, by omega⟩)⟩
  have hcoeff (s : ℕ) (hs : s ∈ Icc S (2*S)) (p : Triple) (hp : p ∈ triples R S H s) :
      ‖coeff w M R S τ s p‖ ≤ D * B^2 / ((R*S : ℕ) : ℝ)^2 :=
    norm_coeff_le w τ hR hS hB hd hw hs hp
  have hscale : D^2 * (D * B^2 / ((R*S : ℕ) : ℝ)^2) =
      D^3 * B^2 / ((R*S : ℕ) : ℝ)^2 := by ring
  simpa only [hscale] using
    exists_pack_lineMass ψ N (R*S) R S H F (triples R S H) (coeff w M R S τ)
      (D * B^2 / ((R*S : ℕ) : ℝ)^2) D hS hψ (by positivity) hD hbox hJ hτ hcoeff

end TwinSwitch.ETwo
end

section
open Finset MeasureTheory
open scoped Classical

namespace TwinSwitch.ETwo

noncomputable section

lemma raw_bound {α : ℕ → ℂ} (lwt : ℕ → ℂ) {M N Q R S H : ℕ} {M₀ A U : ℝ}
    (hM : 1 ≤ M) (hM₀ : |M₀| ≤ 4*M) (hN : 1 ≤ N) (hT : 1 ≤ R*S)
    (hα : ∀ n ∈ Icc N (2*N), ‖α n‖ ≤ A)
    (hU : ∀ τ : ℝ, ∑ p ∈ outerSet N Q,
      ‖bare lwt M H (R*S) (quotientIndex p).1 p.2.1 p.2.2 τ‖ ≤ U) :
    ‖raw α lwt M N Q R S H M₀‖ ≤ A^2 * U * (40 / Q) := by
  have hvol : volume.real (τSet Q) = 40 / Q := by
    rw [τSet, Real.volume_real_Icc_of_le]
    · ring
    · exact le_trans (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
        (by positivity)
  rw [raw_eq_integral α lwt H hM hM₀ hN hT, ← hvol]
  refine norm_setIntegral_le_of_norm_le_const (measure_Icc_lt_top) ?_
  intro τ _
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (sum_le_sum fun p hp => outerTerm_norm hα lwt M (R*S) H M₀ hp τ) ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (hU τ) (sq_nonneg _)

lemma lineMass_bound {N Q F : ℕ} {ψ : ℕ → ℝ} {x C : ℝ}
    (hψ : SpectralAt x N C ψ) (hN : 1 ≤ N) (hQ : 1 ≤ Q) (hF : 2*N ≤ F*Q)
    (J : Finset Triple) (ξ : Triple → ℂ) (s : ℕ) :
    ∑ p ∈ outerSet N Q,
      ‖if p.2.2.Coprime s then line J ξ (quotientIndex p).1 p.2.1 p.2.2 s else 0‖^2 ≤
        ∑ f ∈ freqs F, lineMass ψ N J ξ f s := by
  let g (v : ℤ × ℕ × ℕ) : ℝ :=
    if v.2.1.Coprime v.2.2 ∧ v.2.2.Coprime s then
      ψ v.2.1 * ψ v.2.2 * ‖line J ξ v.1 v.2.1 v.2.2 s‖^2 else 0
  let I := Icc 1 ⌈5*(N:ℝ)⌉₊
  have hI : Icc N (2*N) ⊆ I := by
    intro i hi
    obtain ⟨hi₁,hi₂⟩ := mem_Icc.mp hi
    apply mem_Icc.mpr
    refine ⟨hN.trans hi₁, ?_⟩
    exact hi₂.trans ((show 2*N ≤ 5*N by omega).trans
      (by exact_mod_cast Nat.le_ceil (5*(N:ℝ))))
  have hsub : (outerSet N Q).image quotientIndex ⊆ freqs F ×ˢ I ×ˢ I := by
    intro v hv
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    obtain ⟨hf,hij⟩ := mem_product.mp (quotientIndex_mem hQ hF hp)
    exact mem_product.mpr ⟨hf, mem_product.mpr
      ⟨hI (mem_product.mp hij).1, hI (mem_product.mp hij).2⟩⟩
  have hψ₁ (i : ℕ) (hi : i ∈ Icc N (2*N)) : ψ i = 1 :=
    hψ.2.1 i (by exact_mod_cast (mem_Icc.mp hi).1) (by exact_mod_cast (mem_Icc.mp hi).2)
  calc
    _ = ∑ v ∈ (outerSet N Q).image quotientIndex, g v := by
      rw [sum_image (quotientIndex_inj N Q)]
      refine sum_congr rfl fun p hp => ?_
      obtain ⟨_,hi,hj,hij⟩ := mem_outerSet.mp hp
      by_cases hs : p.2.2.Coprime s
      · rw [ite_eq_left hs]
        unfold g
        rw [ite_eq_left ⟨hij.2.1, hs⟩]
        simp only [quotientIndex, hψ₁ _ hi, hψ₁ _ hj, one_mul]
      · simp [g, quotientIndex, hs]
    _ ≤ ∑ v ∈ freqs F ×ˢ I ×ˢ I, g v := by
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro v _ _
      unfold g
      split_ifs
      · exact mul_nonneg (mul_nonneg (hψ.1 _).1 (hψ.1 _).1) (sq_nonneg _)
      · exact le_rfl
    _ = _ := by simp only [sum_product, lineMass, g, I]

set_option maxHeartbeats 600000 in
lemma bare_sum_sq {N Q R S F : ℕ} {ψ : ℕ → ℝ} {x C : ℝ}
    (hψ : SpectralAt x N C ψ) (hN : 1 ≤ N) (hQ : 1 ≤ Q) (hS : 1 ≤ S)
    (hF : 2*N ≤ F*Q) (hF' : F*Q ≤ 3*N) (hF1 : 1 ≤ F)
    (w : ℕ → ℕ → ℂ) (M H : ℕ) (τ : ℝ) :
    (∑ p ∈ outerSet N Q,
      ‖bare (splitWeight R S w) M H (R*S) (quotientIndex p).1 p.2.1 p.2.2 τ‖)^2 ≤
      108 * (N:ℝ)^2 * S * (∑ s ∈ Icc S (2*S), ∑ f ∈ freqs F,
        lineMass ψ N (triples R S H s) (coeff w M R S τ s) f s) := by
  let D := Icc S (2*S) ×ˢ outerSet N Q
  let g (v : ℕ × ℕ × ℕ × ℕ) : ℝ :=
    ‖if v.2.2.2.Coprime v.1 then
      line (triples R S H v.1) (coeff w M R S τ v.1) (quotientIndex v.2).1
        v.2.2.1 v.2.2.2 v.1 else 0‖
  have hsum : ∑ p ∈ outerSet N Q,
      ‖bare (splitWeight R S w) M H (R*S) (quotientIndex p).1 p.2.1 p.2.2 τ‖ ≤
      ∑ v ∈ D, g v := by
    unfold D
    rw [sum_product, sum_comm]
    refine sum_le_sum fun p hp => ?_
    rw [bare_eq_lines]
    exact norm_sum_le _ _
  have hc : (D.card:ℝ) ≤ 108 * (N:ℝ)^2 * S := by
    have hc' : D.card ≤ 108*N^2*S := by
      unfold D
      rw [card_product]
      have hs : (Icc S (2*S)).card ≤ 2*S := by rw [Nat.card_Icc]; omega
      exact (Nat.mul_le_mul hs (outerSet_card hN hQ hF hF' hF1)).trans_eq (by ring)
    exact_mod_cast hc'
  have hsq : (∑ v ∈ D, g v)^2 ≤ (D.card:ℝ) * ∑ v ∈ D, g v ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  apply le_trans (pow_le_pow_left₀ (by positivity) hsum 2)
  refine hsq.trans (mul_le_mul hc ?_ (by positivity) (by positivity))
  unfold D
  rw [sum_product]
  exact sum_le_sum fun s _ => lineMass_bound hψ hN hQ hF (triples R S H s) (coeff w M R S τ s) s

end
end TwinSwitch.ETwo
end

section
open Finset

namespace TwinSwitch.ETwo

structure Ranges (x Y Z : ℝ) (M N Q R S H : ℕ) : Prop where
  hm : 1 ≤ M
  hn : 1 < N
  hq : 1 ≤ Q
  hr : 1 ≤ R
  hs : 1 ≤ S
  hy : 1 ≤ Y
  hyz : Y ≤ Z
  hnlo : x ^ (3/10:ℝ) ≤ N
  hnhi : (N:ℝ) ≤ x
  hqn : Q ≤ N
  htlo : 1 ≤ H → x ^ (16/1000:ℝ) ≤ ((R*S:ℕ):ℝ)^2/2
  hthi : 16*((R*S:ℕ):ℝ)^2 ≤ x
  hh : (H:ℝ) ≤ Y*Q*((R*S:ℕ):ℝ)^2/M
  hgap : 768*Y*N ≤ (M:ℝ)
  hnsz : (N:ℝ)*S*Z ≤ M
  h8 : (Q:ℝ)*(R:ℝ)^8*(S:ℝ)^7*Z^2 ≤ (M:ℝ)^2*N
  h5 : (Q:ℝ)*(R:ℝ)^5*(S:ℝ)^4*Real.sqrt S*Z^2 ≤ (M:ℝ)^2

namespace Ranges

variable {x Y Z : ℝ} {M N Q R S H : ℕ}

lemma tpos (m : Ranges x Y Z M N Q R S H) : 1 ≤ R*S := Nat.mul_pos m.hr m.hs

lemma tbound (m : Ranges x Y Z M N Q R S H) : ((4*(R*S):ℕ):ℝ) ≤ x := by
  have ht : 1 ≤ ((R*S:ℕ):ℝ) := by exact_mod_cast m.tpos
  rw [Nat.cast_mul, Nat.cast_ofNat]
  nlinarith only [ht, m.hthi]

lemma spect_upper (m : Ranges x Y Z M N Q R S H) :
    8*(R:ℝ)^2*S ≤ x := by
  have hs : 1 ≤ (S:ℝ) := by exact_mod_cast m.hs
  apply le_trans _ m.hthi
  rw [Nat.cast_mul, mul_pow, ← mul_assoc]
  calc
    _ ≤ 16*(R:ℝ)^2*(S:ℝ)^2 := by
      gcongr
      · norm_num
      · nlinarith only [hs]
    _ = _ := by ring

lemma choose_F (m : Ranges x Y Z M N Q R S H) :
    ∃ F : ℕ, 1 ≤ F ∧ 2*N ≤ F*Q ∧ F*Q ≤ 3*N := by
  refine ⟨2*N/Q+1,Nat.succ_pos _,?_⟩
  have h := Nat.div_add_mod (2*N) Q
  have h' := Nat.mod_lt (2*N) m.hq
  rw [Nat.mul_comm Q _] at h
  rw [Nat.add_mul, Nat.one_mul]
  have hqn := m.hqn
  omega

lemma short_product (m : Ranges x Y Z M N Q R S H) {F : ℕ} (hF : F*Q ≤ 3*N) :
    256*H*F ≤ (R*S)^2 := by
  have hq : 0 < (Q:ℝ) := by exact_mod_cast m.hq
  have hm : 0 < (M:ℝ) := by exact_mod_cast m.hm
  have hy := m.hy
  have hf : (F:ℝ) ≤ 3*N/Q := (le_div_iff₀ hq).mpr (by exact_mod_cast hF)
  have hi : 256*(H:ℝ)*F ≤ ((R*S:ℕ):ℝ)^2 := by
    calc
      _ ≤ 256*(Y*Q*((R*S:ℕ):ℝ)^2/M)*(3*N/Q) := by gcongr; exact m.hh
      _ = 768*Y*N*((R*S:ℕ):ℝ)^2/M := by field_simp; ring
      _ ≤ _ := (div_le_iff₀ hm).mpr (by
        rw [mul_comm _ (M:ℝ)]
        exact mul_le_mul_of_nonneg_right m.hgap (sq_nonneg _))
  exact_mod_cast hi

lemma budget (m : Ranges x Y Z M N Q R S H) (hH : 1 ≤ H) {F : ℕ}
    (hF1 : 1 ≤ F) (hF : F*Q ≤ 3*N) :
    (S:ℝ) * massBudget N (R*S) R S H F ≤ 10*Y*((R*S:ℕ):ℝ)^4*(N:ℝ)^2/Z := by
  have hq : 0 < (Q:ℝ) := by exact_mod_cast m.hq
  have hf : (F:ℝ) ≤ 3*N/Q := (le_div_iff₀ hq).mpr (by exact_mod_cast hF)
  exact massBudget_le (R*S) R S H F M N Q Y Z m.tpos m.hr m.hs hH hF1
    (by exact_mod_cast m.hm) (by exact_mod_cast m.hn.le)
    (by exact_mod_cast m.hq) m.hy (m.hy.trans m.hyz) rfl m.hh hf
    (by exact_mod_cast m.hqn) m.hnsz m.h8 m.h5 m.hyz

end Ranges
end TwinSwitch.ETwo
end

section
open Filter Finset

namespace TwinSwitch.ETwo

private lemma absorb (C D : ℝ) :
    ∀ᶠ x : ℝ in atTop,
      1728000*C*(D*x^(1/10^12:ℝ))^6*x^(1/10^12+1/10^12:ℝ) ≤
        (x^(1/10^10:ℝ))^2 := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 192/10^12)).eventually
      (eventually_ge_atTop (1728000*C*D^6))] with x hx h
  change 1728000*C*D^6 ≤ x^(192/10^12:ℝ) at h
  calc
    _ = (1728000*C*D^6) * (x^(1/10^12:ℝ))^6 * x^(1/10^12+1/10^12:ℝ) := by ring
    _ ≤ x^(192/10^12:ℝ) * (x^(1/10^12:ℝ))^6 * x^(1/10^12+1/10^12:ℝ) := by gcongr
    _ = _ := by
      rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_mul_natCast hx.le,
        ← Real.rpow_add hx, ← Real.rpow_add hx]
      norm_num

private lemma scale_sq {N T S Y Z C B D P E U : ℝ}
    (hT : 0 < T) (hY : 0 < Y) (hZ : 0 < Z) (hC : 0 < C) (hP : 0 < P)
    (hU : S*U ≤ 10*Y*T^4*N^2/Z)
    (habs : 1728000*C*D^6*P ≤ E^2) :
    108*N^2*S * (C*(D^3*B^2/T^2)^2*P*U) ≤
      (B^2*N^2*E*Real.sqrt (Y/Z)/40)^2 := by
  calc
    _ = 108*N^2*C*(D^3*B^2/T^2)^2*P * (S*U) := by ring
    _ ≤ 108*N^2*C*(D^3*B^2/T^2)^2*P * (10*Y*T^4*N^2/Z) :=
      mul_le_mul_of_nonneg_left hU (by positivity)
    _ = (1728000*C*D^6*P) * ((B^2*N^2/40)^2*(Y/Z)) := by field_simp; ring
    _ ≤ E^2 * ((B^2*N^2/40)^2*(Y/Z)) :=
      mul_le_mul_of_nonneg_right habs (by positivity)
    _ = _ := by
      rw [div_pow, div_pow, mul_pow _ (Real.sqrt _), Real.sq_sqrt (by positivity)]
      ring

lemma raw_zero (α lwt : ℕ → ℂ) (M N Q R S : ℕ) (M₀ : ℝ) :
    raw α lwt M N Q R S 0 M₀ = 0 := by
  have he : freqs 0 = ∅ := by
    ext i
    simp [mem_freqs]
  simp [raw, rawInner, he]

set_option maxHeartbeats 800000 in
/-- Li (77) at e=d=1. The loss Y comes from the Fourier truncation and Z
is the common margin in the three dispersion inequalities. -/
theorem raw_le (hspec : SpectralInput) :
    ∀ᶠ x : ℝ in atTop, ∀ {Y Z : ℝ} {M N Q R S H : ℕ},
      Ranges x Y Z M N Q R S H →
      ∀ {M₀ A B : ℝ} {α : ℕ → ℂ} {w : ℕ → ℕ → ℂ},
      |M₀| ≤ 4*M → 0 ≤ B →
      (∀ n ∈ Icc N (2*N), ‖α n‖ ≤ A) →
      (∀ r ∈ Icc R (2*R), ∀ s ∈ Icc S (2*S), ‖w r s‖ ≤ B) →
      ‖raw α (splitWeight R S w) M N Q R S H M₀‖ ≤
        A^2*B^2*(N:ℝ)^2/Q*x^(1/10^10:ℝ)*Real.sqrt (Y/Z) := by
  obtain ⟨C,hC,hsp⟩ := hspec
  obtain ⟨L,hL,hdi⟩ := mass_di (1/10^12) C (by norm_num) hC
  obtain ⟨D,hD,hτ⟩ := SwitchSqrt.tau_le_const_rpow (1/10^12) (by norm_num)
  filter_upwards [eventually_ge_atTop (1:ℝ), hsp, absorb L D] with x hx hψ habs
  intro Y Z M N Q R S H m M₀ A B α w hM₀ hB hα hw
  by_cases hH : 1 ≤ H
  · obtain ⟨ψ,hψ⟩ := hψ N (by exact_mod_cast m.hn) m.hnlo m.hnhi
    obtain ⟨F,hF1,hF,hF'⟩ := m.choose_F
    have ht : 0 < ((R*S:ℕ):ℝ) := by exact_mod_cast m.tpos
    have hY : 0 < Y := zero_lt_one.trans_le m.hy
    have hZ : 0 < Z := hY.trans_le m.hyz
    have hd (t : ℕ) (ht' : t ∈ Icc 1 (4*(R*S))) :
        (t.divisors.card:ℝ) ≤ D*x^(1/10^12:ℝ) :=
      (hτ _ (mem_Icc.mp ht').1).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _)
          (le_trans (by exact_mod_cast (mem_Icc.mp ht').2) m.tbound) (by norm_num)) hD.le)
    have hmass := hdi x N ψ hx (by exact_mod_cast m.hn.le) hψ (R*S) R S H F
      m.tpos m.hr m.hs hH hF1 rfl (m.htlo hH) m.hthi m.spect_upper (m.short_product hF')
    have hsum (τ : ℝ) : ∑ p ∈ outerSet N Q,
        ‖bare (splitWeight R S w) M H (R*S) (quotientIndex p).1 p.2.1 p.2.2 τ‖ ≤
        B^2*(N:ℝ)^2*x^(1/10^10:ℝ)*Real.sqrt (Y/Z)/40 := by
      obtain ⟨U,v,hU,hv,hle⟩ := exists_pack_coeff ψ N M R S H F w τ B
        (D*x^(1/10^12:ℝ)) m.hr m.hs (fun n => (hψ.1 n).1) hB (by positivity) hd hw
      have he := hle.trans (hmass U hU v _ (sq_nonneg _) hv)
      apply le_of_sq_le_sq _ (by positivity)
      refine (bare_sum_sq (R := R) hψ m.hn.le m.hq m.hs hF hF' hF1 w M H τ).trans ?_
      refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
      exact scale_sq ht hY hZ hL (by positivity) (m.budget hH hF1 hF') habs
    refine (raw_bound (splitWeight R S w) m.hm hM₀ m.hn.le m.tpos hα hsum).trans_eq ?_
    ring
  · have : H = 0 := by omega
    rw [this, raw_zero, norm_zero]
    positivity

end TwinSwitch.ETwo
end
