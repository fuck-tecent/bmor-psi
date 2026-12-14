import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.GoldstonSplittingCubic

/-!
# Module 8O: Prime Cross-Product Dispersion and 3D Large Sieve Variance Bounds

Combines the 3D projective-line Fourier identity (Module 8M, sum_cross3_dvd_prime_eq_fourier)
with the dyadic 3D Large Sieve tail bound (Module 8L, sum_inv_cube_prim_tail_le) to prove
the Heath-Brown (2001) prime cross-product dispersion estimates for Type II bilinear sums:

1. Characterization of primModTriples p for prime p and cancellation of the t = 0 frequency
   against the a = (0, 0, 0) main term when no element of I is divisible by p.
2. Exact Fourier identity for the prime cross-product discrepancy
     sum_{u1, u2 in I, p | u1 x u2} c(u1) conj(c(u2)) - ((p - 1) / p^3) |sum_{u in I} c(u)|^2.
3. Pointwise prime dispersion bound norm_sum_cross3_dvd_prime_sub_main_le via AM-GM and
   bijectivity of scalar multiplication t * a mod p on primModTriples p.
4. Summed prime dispersion bounds over p in [Q0, Q] (weighted by 1/p and unweighted)
   directly from the 3D Large Sieve tail bound sum_inv_cube_prim_tail_le.
-/

namespace HeathBrown2001

open Finset

noncomputable section

/-! ## Section 1: Primitive Triples Modulo a Prime and Scalar Bijection -/

/-- For a prime p, a triple a = (a1, a2, a3) belongs to primModTriples p iff
    a1, a2, a3 < p and a != (0, 0, 0). -/
lemma mem_primModTriples_prime {p : ℕ} (hp : p.Prime) {a : ℕ × ℕ × ℕ} :
    a ∈ primModTriples p ↔ a.1 < p ∧ a.2.1 < p ∧ a.2.2 < p ∧ a ≠ (0, 0, 0) := by
  rw [mem_primModTriples]
  constructor
  · rintro ⟨h1, h2, h3, hgcd⟩
    refine ⟨h1, h2, h3, ?_⟩
    intro h0
    rw [h0] at hgcd
    simp only [Nat.gcd_zero_left] at hgcd
    exact hp.ne_one hgcd
  · rintro ⟨h1, h2, h3, hne⟩
    refine ⟨h1, h2, h3, ?_⟩
    set g := Nat.gcd a.1 (Nat.gcd a.2.1 (Nat.gcd a.2.2 p))
    have hgp : g ∣ p :=
      dvd_trans (Nat.gcd_dvd_right _ _)
        (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
    rcases hp.eq_one_or_self_of_dvd g hgp with h1' | hp'
    · exact h1'
    · exfalso
      have hd1 : p ∣ a.1 := hp' ▸ Nat.gcd_dvd_left _ _
      have hd2 : p ∣ a.2.1 := hp' ▸ dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
      have hd3 : p ∣ a.2.2 := hp' ▸ dvd_trans (Nat.gcd_dvd_right _ _)
        (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
      have ha1 : a.1 = 0 := Nat.eq_zero_of_dvd_of_lt hd1 h1
      have ha2 : a.2.1 = 0 := Nat.eq_zero_of_dvd_of_lt hd2 h2
      have ha3 : a.2.2 = 0 := Nat.eq_zero_of_dvd_of_lt hd3 h3
      exact hne (Prod.ext ha1 (Prod.ext ha2 ha3))

/-- Splitting a triple sum over [0, p)^3 into (0, 0, 0) and primModTriples p for prime p. -/
lemma sum_range_cube_eq_zero_add_prim {p : ℕ} (hp : p.Prime) (f : ℕ × ℕ × ℕ → ℂ) :
    (∑ a1 ∈ Finset.range p, ∑ a2 ∈ Finset.range p, ∑ a3 ∈ Finset.range p, f (a1, a2, a3)) =
      f (0, 0, 0) + ∑ a ∈ primModTriples p, f a := by
  let C : Finset (ℕ × ℕ × ℕ) :=
    ((Finset.range p ×ˢ Finset.range p) ×ˢ Finset.range p).image (fun t => (t.1.1, t.1.2, t.2))
  have hC_sum : (∑ a1 ∈ Finset.range p, ∑ a2 ∈ Finset.range p, ∑ a3 ∈ Finset.range p,
      f (a1, a2, a3)) = ∑ a ∈ C, f a := by
    dsimp only [C]
    rw [Finset.sum_image]
    · rw [Finset.sum_product, Finset.sum_product]
    · intro x _ y _ heq
      rcases x with ⟨⟨x1, x2⟩, x3⟩
      rcases y with ⟨⟨y1, y2⟩, y3⟩
      simp only [Prod.mk.injEq] at heq ⊢
      exact ⟨⟨heq.1, heq.2.1⟩, heq.2.2⟩
  rw [hC_sum]
  have h0_mem : (0, 0, 0) ∈ C := by
    dsimp only [C]
    rw [Finset.mem_image]
    exact ⟨((0, 0), 0), by simp [hp.pos], rfl⟩
  have herase : C.erase (0, 0, 0) = primModTriples p := by
    ext a
    rw [Finset.mem_erase, mem_primModTriples_prime hp]
    dsimp only [C]
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨hne, ⟨⟨b1, b2⟩, b3⟩, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
      exact ⟨h1, h2, h3, hne⟩
    · rintro ⟨h1, h2, h3, hne⟩
      exact ⟨hne, ((a.1, a.2.1), a.2.2), ⟨⟨h1, h2⟩, h3⟩, by rcases a with ⟨x, y, z⟩; rfl⟩
  rw [← Finset.add_sum_erase C f h0_mem, herase]

/-- Scalar multiplication modulo p on residue triples. -/
def scaleMod3 (p t : ℕ) (a : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  ((t * a.1) % p, (t * a.2.1) % p, (t * a.2.2) % p)

/-- For prime p and 1 <= t < p, scaleMod3 p t maps primModTriples p into itself. -/
lemma scaleMod3_mem_primModTriples {p t : ℕ} (hp : p.Prime) (ht1 : 1 ≤ t) (htp : t < p)
    {a : ℕ × ℕ × ℕ} (ha : a ∈ primModTriples p) :
    scaleMod3 p t a ∈ primModTriples p := by
  rw [mem_primModTriples_prime hp] at ha ⊢
  refine ⟨Nat.mod_lt _ hp.pos, Nat.mod_lt _ hp.pos, Nat.mod_lt _ hp.pos, ?_⟩
  intro h0
  simp only [scaleMod3, Prod.mk.injEq] at h0
  have hnt : ¬ p ∣ t := Nat.not_dvd_of_pos_of_lt ht1 htp
  have hd1 : p ∣ a.1 := (hp.dvd_mul.mp (Nat.dvd_of_mod_eq_zero h0.1)).resolve_left hnt
  have hd2 : p ∣ a.2.1 := (hp.dvd_mul.mp (Nat.dvd_of_mod_eq_zero h0.2.1)).resolve_left hnt
  have hd3 : p ∣ a.2.2 := (hp.dvd_mul.mp (Nat.dvd_of_mod_eq_zero h0.2.2)).resolve_left hnt
  have ha1 : a.1 = 0 := Nat.eq_zero_of_dvd_of_lt hd1 ha.1
  have ha2 : a.2.1 = 0 := Nat.eq_zero_of_dvd_of_lt hd2 ha.2.1
  have ha3 : a.2.2 = 0 := Nat.eq_zero_of_dvd_of_lt hd3 ha.2.2.1
  exact ha.2.2.2 (Prod.ext ha1 (Prod.ext ha2 ha3))

/-- For prime p and 1 <= t < p, scaleMod3 p t is injective on primModTriples p. -/
lemma scaleMod3_injOn {p t : ℕ} (hp : p.Prime) (ht1 : 1 ≤ t) (htp : t < p) :
    Set.InjOn (scaleMod3 p t) ((primModTriples p : Finset (ℕ × ℕ × ℕ)) : Set (ℕ × ℕ × ℕ)) := by
  have : Fact p.Prime := ⟨hp⟩
  intro a ha b hb heq
  have ha' := (mem_primModTriples_prime hp).mp ha
  have hb' := (mem_primModTriples_prime hp).mp hb
  simp only [scaleMod3, Prod.mk.injEq] at heq
  have ht_ne : (t : ZMod p) ≠ 0 := by
    intro hz
    have hd : p ∣ t := (ZMod.natCast_eq_zero_iff t p).mp hz
    exact Nat.not_dvd_of_pos_of_lt ht1 htp hd
  have hcoord : ∀ x y : ℕ, x < p → y < p → (t * x) % p = (t * y) % p → x = y := by
    intro x y hx hy hmod
    have hzm : ((t * x : ℕ) : ZMod p) = ((t * y : ℕ) : ZMod p) := by
      rw [← ZMod.natCast_mod (t * x) p, ← ZMod.natCast_mod (t * y) p, hmod]
    push_cast at hzm
    have hxy : (x : ZMod p) = (y : ZMod p) := mul_left_cancel₀ ht_ne hzm
    have hval := congr_arg ZMod.val hxy
    rwa [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy] at hval
  exact Prod.ext
    (hcoord a.1 b.1 ha'.1 hb'.1 heq.1)
    (Prod.ext
      (hcoord a.2.1 b.2.1 ha'.2.1 hb'.2.1 heq.2.1)
      (hcoord a.2.2 b.2.2 ha'.2.2.1 hb'.2.2.1 heq.2.2))

/-- Invariance of any sum over primModTriples p under scaleMod3 p t for 1 <= t < p. -/
lemma sum_primModTriples_scaleMod3 {p t : ℕ} (hp : p.Prime) (ht1 : 1 ≤ t) (htp : t < p)
    (g : ℕ × ℕ × ℕ → ℝ) :
    ∑ a ∈ primModTriples p, g (scaleMod3 p t a) = ∑ a ∈ primModTriples p, g a := by
  have hinj := scaleMod3_injOn hp ht1 htp
  have hsub : (primModTriples p).image (scaleMod3 p t) ⊆ primModTriples p := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact scaleMod3_mem_primModTriples hp ht1 htp ha
  have hcard : ((primModTriples p).image (scaleMod3 p t)).card = (primModTriples p).card :=
    Finset.card_image_of_injOn hinj
  have himg_eq : (primModTriples p).image (scaleMod3 p t) = primModTriples p :=
    Finset.eq_of_subset_of_card_le hsub hcard.ge
  conv_rhs => rw [← himg_eq]
  rw [Finset.sum_image hinj]

/-! ## Section 2: Fourier Expansion of Orthogonal Sums and Cancellation of t = 0 -/

/-- Periodicity of eChar under integer shifts. -/
lemma eChar_eq_of_int_sub {x y : ℝ} {k : ℤ} (h : x - y = (k : ℝ)) : eChar x = eChar y := by
  have hx : x = y + (k : ℝ) := by linarith
  rw [hx, eChar_add]
  have hk : eChar (k : ℝ) = 1 := by
    unfold eChar
    rw [show (2 : ℂ) * Real.pi * Complex.I * ((k : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) by
      push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I k
  rw [hk, mul_one]

/-- Sum of trigPoly3 I c (a / p) over all a in primModTriples p equals -trigPoly3 I c (0, 0, 0)
    when no vector in I is divisible by p. -/
lemma sum_primModTriples_trigPoly3_eq_neg_zero {p : ℕ} (hp : p.Prime)
    (I : Finset Vec3Z) (hI : ∀ u ∈ I, ¬ vec3Dvd (p : ℤ) u) (c : Vec3Z → ℂ) :
    ∑ a ∈ primModTriples p,
        trigPoly3 I c ((a.1 : ℝ) / (p : ℝ), (a.2.1 : ℝ) / (p : ℝ), (a.2.2 : ℝ) / (p : ℝ)) =
      - trigPoly3 I c (0, 0, 0) := by
  have hfull : (∑ a1 ∈ Finset.range p, ∑ a2 ∈ Finset.range p, ∑ a3 ∈ Finset.range p,
      trigPoly3 I c ((a1 : ℝ) / (p : ℝ), (a2 : ℝ) / (p : ℝ), (a3 : ℝ) / (p : ℝ))) = 0 := by
    unfold trigPoly3
    have hswap1 : ∀ a1 a2 : ℕ,
        (∑ a3 ∈ Finset.range p, ∑ u ∈ I,
          c u * eChar ((a1 : ℝ) / (p : ℝ) * (u.1 : ℝ) +
            (a2 : ℝ) / (p : ℝ) * (u.2.1 : ℝ) + (a3 : ℝ) / (p : ℝ) * (u.2.2 : ℝ))) =
        ∑ u ∈ I, ∑ a3 ∈ Finset.range p,
          c u * eChar ((a1 : ℝ) / (p : ℝ) * (u.1 : ℝ) +
            (a2 : ℝ) / (p : ℝ) * (u.2.1 : ℝ) + (a3 : ℝ) / (p : ℝ) * (u.2.2 : ℝ)) :=
      fun _ _ => Finset.sum_comm
    simp_rw [hswap1]
    have hswap2 : ∀ a1 : ℕ,
        (∑ a2 ∈ Finset.range p, ∑ u ∈ I, ∑ a3 ∈ Finset.range p,
          c u * eChar ((a1 : ℝ) / (p : ℝ) * (u.1 : ℝ) +
            (a2 : ℝ) / (p : ℝ) * (u.2.1 : ℝ) + (a3 : ℝ) / (p : ℝ) * (u.2.2 : ℝ))) =
        ∑ u ∈ I, ∑ a2 ∈ Finset.range p, ∑ a3 ∈ Finset.range p,
          c u * eChar ((a1 : ℝ) / (p : ℝ) * (u.1 : ℝ) +
            (a2 : ℝ) / (p : ℝ) * (u.2.1 : ℝ) + (a3 : ℝ) / (p : ℝ) * (u.2.2 : ℝ)) :=
      fun _ => Finset.sum_comm
    simp_rw [hswap2]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun u hu => ?_)
    have hpull : (∑ a1 ∈ Finset.range p, ∑ a2 ∈ Finset.range p, ∑ a3 ∈ Finset.range p,
        c u * eChar ((a1 : ℝ) / (p : ℝ) * (u.1 : ℝ) +
          (a2 : ℝ) / (p : ℝ) * (u.2.1 : ℝ) + (a3 : ℝ) / (p : ℝ) * (u.2.2 : ℝ))) =
        c u * (∑ a1 ∈ Finset.range p, ∑ a2 ∈ Finset.range p, ∑ a3 ∈ Finset.range p,
          eChar ((a1 : ℝ) / (p : ℝ) * (u.1 : ℝ) +
            (a2 : ℝ) / (p : ℝ) * (u.2.1 : ℝ) + (a3 : ℝ) / (p : ℝ) * (u.2.2 : ℝ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a1 _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a2 _ => ?_)
      rw [Finset.mul_sum]
    rw [hpull, sum_eChar_cube_eq_ite hp.one_le u]
    have hnot : ¬ ((p : ℤ) ∣ u.1 ∧ (p : ℤ) ∣ u.2.1 ∧ (p : ℤ) ∣ u.2.2) := hI u hu
    rw [ite_eq_right hnot, mul_zero]
  have hsplit := sum_range_cube_eq_zero_add_prim hp
    (fun a => trigPoly3 I c ((a.1 : ℝ) / (p : ℝ), (a.2.1 : ℝ) / (p : ℝ), (a.2.2 : ℝ) / (p : ℝ)))
  dsimp only at hsplit
  have h0_eq : trigPoly3 I c (((0 : ℕ) : ℝ) / (p : ℝ), ((0 : ℕ) : ℝ) / (p : ℝ), ((0 : ℕ) : ℝ) / (p : ℝ)) =
      trigPoly3 I c (0, 0, 0) := by simp
  rw [hfull, h0_eq] at hsplit
  exact eq_neg_of_add_eq_zero_right hsplit.symm

/-- Orthogonal filter sum expressed as an average of trigPoly3 over scalar multiples mod p. -/
lemma sum_orthog_filter_eq_avg_trigPoly3 {p : ℕ} (hp : p.Prime)
    (I : Finset Vec3Z) (c : Vec3Z → ℂ) (a : ℕ × ℕ × ℕ) :
    ((p : ℂ) * ∑ u ∈ I.filter (fun u => (p : ℤ) ∣ dot3 ((a.1 : ℤ), (a.2.1 : ℤ), (a.2.2 : ℤ)) u), c u) =
      ∑ t ∈ Finset.range p,
        trigPoly3 I c
          (((scaleMod3 p t a).1 : ℝ) / (p : ℝ),
           ((scaleMod3 p t a).2.1 : ℝ) / (p : ℝ),
           ((scaleMod3 p t a).2.2 : ℝ) / (p : ℝ)) := by
  have hL : ((p : ℂ) * ∑ u ∈ I.filter (fun u => (p : ℤ) ∣ dot3 ((a.1 : ℤ), (a.2.1 : ℤ), (a.2.2 : ℤ)) u), c u) =
      ∑ u ∈ I, c u * ∑ t ∈ Finset.range p,
        eChar ((t : ℝ) / (p : ℝ) * (dot3 ((a.1 : ℤ), (a.2.1 : ℤ), (a.2.2 : ℤ)) u : ℝ)) := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [sum_eChar_mod_eq_ite hp.one_le (dot3 ((a.1 : ℤ), (a.2.1 : ℤ), (a.2.2 : ℤ)) u)]
    split_ifs <;> ring
  rw [hL]
  unfold trigPoly3
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  congr 1
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  -- Show the phase difference is an integer.
  let q1 : ℕ := t * a.1 / p
  let q2 : ℕ := t * a.2.1 / p
  let q3 : ℕ := t * a.2.2 / p
  let k : ℤ := (q1 : ℤ) * u.1 + (q2 : ℤ) * u.2.1 + (q3 : ℤ) * u.2.2
  refine eChar_eq_of_int_sub (k := k) ?_
  have h1 : (t : ℝ) * (a.1 : ℝ) - ((t * a.1 % p : ℕ) : ℝ) = (p : ℝ) * (q1 : ℝ) := by
    have h := Nat.div_add_mod (t * a.1) p
    have hR : (p : ℝ) * (q1 : ℝ) + ((t * a.1 % p : ℕ) : ℝ) = (t : ℝ) * (a.1 : ℝ) := by
      exact_mod_cast h
    linarith
  have h2 : (t : ℝ) * (a.2.1 : ℝ) - ((t * a.2.1 % p : ℕ) : ℝ) = (p : ℝ) * (q2 : ℝ) := by
    have h := Nat.div_add_mod (t * a.2.1) p
    have hR : (p : ℝ) * (q2 : ℝ) + ((t * a.2.1 % p : ℕ) : ℝ) = (t : ℝ) * (a.2.1 : ℝ) := by
      exact_mod_cast h
    linarith
  have h3 : (t : ℝ) * (a.2.2 : ℝ) - ((t * a.2.2 % p : ℕ) : ℝ) = (p : ℝ) * (q3 : ℝ) := by
    have h := Nat.div_add_mod (t * a.2.2) p
    have hR : (p : ℝ) * (q3 : ℝ) + ((t * a.2.2 % p : ℕ) : ℝ) = (t : ℝ) * (a.2.2 : ℝ) := by
      exact_mod_cast h
    linarith
  have hk_cast : (k : ℝ) = (q1 : ℝ) * (u.1 : ℝ) + (q2 : ℝ) * (u.2.1 : ℝ) + (q3 : ℝ) * (u.2.2 : ℝ) := by
    dsimp only [k]; push_cast; ring
  have hdot_cast : ((dot3 ((a.1 : ℤ), (a.2.1 : ℤ), (a.2.2 : ℤ)) u : ℤ) : ℝ) =
      (a.1 : ℝ) * (u.1 : ℝ) + (a.2.1 : ℝ) * (u.2.1 : ℝ) + (a.2.2 : ℝ) * (u.2.2 : ℝ) := by
    dsimp only [dot3]; push_cast; ring
  rw [hk_cast, hdot_cast]
  dsimp only [scaleMod3]
  field_simp [hp_ne]
  linear_combination (u.1 : ℝ) * h1 + (u.2.1 : ℝ) * h2 + (u.2.2 : ℝ) * h3

/-! ## Section 3: Exact Prime Cross-Product Discrepancy Identity and Pointwise Bound -/

/-- Exact Fourier identity for the prime cross-product discrepancy:
      p^3 * sum_{u1, u2 in I, p | u1 x u2} c(u1) conj(c(u2)) - (p - 1) * ||sum_{u in I} c(u)||^2
        = sum_{t in [1, p)} sum_{a in primModTriples p}
            trigPoly3 I c (scaleMod3 p t a / p) * conj(trigPoly3 I c (a / p)). -/
theorem sum_cross3_dvd_prime_sub_main_eq {p : ℕ} (hp : p.Prime)
    (I : Finset Vec3Z) (hI : ∀ u ∈ I, ¬ vec3Dvd (p : ℤ) u) (c : Vec3Z → ℂ) :
    ((p : ℂ) ^ 3) *
        (∑ u1 ∈ I, ∑ u2 ∈ I.filter (fun u2 => vec3Dvd (p : ℤ) (cross3 u1 u2)),
          c u1 * starRingEnd ℂ (c u2)) -
      (((p : ℂ) - 1) * ((‖∑ u ∈ I, c u‖ ^ 2 : ℝ) : ℂ)) =
      ∑ t ∈ Finset.Ico 1 p, ∑ a ∈ primModTriples p,
        trigPoly3 I c
          (((scaleMod3 p t a).1 : ℝ) / (p : ℝ),
           ((scaleMod3 p t a).2.1 : ℝ) / (p : ℝ),
           ((scaleMod3 p t a).2.2 : ℝ) / (p : ℝ)) *
          starRingEnd ℂ
            (trigPoly3 I c ((a.1 : ℝ) / (p : ℝ), (a.2.1 : ℝ) / (p : ℝ), (a.2.2 : ℝ) / (p : ℝ))) := by
  have hfour := sum_cross3_dvd_prime_eq_fourier hp I hI c
  -- Multiply both sides of hfour by p.
  have hmul_p := congr_arg (fun z : ℂ => (p : ℂ) * z) hfour
  have hL_pow : (p : ℂ) * ((p : ℂ) ^ 2 *
      (∑ u1 ∈ I, ∑ u2 ∈ I.filter (fun u2 => vec3Dvd (p : ℤ) (cross3 u1 u2)),
        c u1 * starRingEnd ℂ (c u2))) =
      ((p : ℂ) ^ 3) *
        (∑ u1 ∈ I, ∑ u2 ∈ I.filter (fun u2 => vec3Dvd (p : ℤ) (cross3 u1 u2)),
          c u1 * starRingEnd ℂ (c u2)) := by ring
  rw [hL_pow] at hmul_p
  -- Split the triple sum on RHS into a = (0, 0, 0) and a in primModTriples p.
  have hsplit := sum_range_cube_eq_zero_add_prim hp
    (fun a =>
      (∑ u1 ∈ I.filter (fun u1 => (p : ℤ) ∣ dot3 ((a.1 : ℤ), (a.2.1 : ℤ), (a.2.2 : ℤ)) u1), c u1) *
        starRingEnd ℂ
          (trigPoly3 I c ((a.1 : ℝ) / (p : ℝ), (a.2.1 : ℝ) / (p : ℝ), (a.2.2 : ℝ) / (p : ℝ))))
  rw [hsplit, mul_add] at hmul_p
  -- Evaluate the a = (0, 0, 0) term.
  have hnorm_sq : (∑ u ∈ I, c u) * starRingEnd ℂ (∑ u ∈ I, c u) =
      ((‖∑ u ∈ I, c u‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hzero_term :
      (p : ℂ) *
        ((∑ u1 ∈ I.filter (fun u1 => (p : ℤ) ∣ dot3 ((0 : ℤ), (0 : ℤ), (0 : ℤ)) u1), c u1) *
          starRingEnd ℂ
            (trigPoly3 I c ((0 : ℝ) / (p : ℝ), (0 : ℝ) / (p : ℝ), (0 : ℝ) / (p : ℝ)))) =
      (p : ℂ) * ((‖∑ u ∈ I, c u‖ ^ 2 : ℝ) : ℂ) := by
    have hfilt : I.filter (fun u1 => (p : ℤ) ∣ dot3 ((0 : ℤ), (0 : ℤ), (0 : ℤ)) u1) = I := by
      ext u; simp [dot3]
    rw [hfilt]
    have h0_eq : trigPoly3 I c ((0 : ℝ) / (p : ℝ), (0 : ℝ) / (p : ℝ), (0 : ℝ) / (p : ℝ)) =
        ∑ u ∈ I, c u := by
      simp [trigPoly3_zero]
    rw [h0_eq, hnorm_sq]
  -- Rewrite the primModTriples p sum via sum_orthog_filter_eq_avg_trigPoly3.
  have hprim_term :
      (p : ℂ) * ∑ a ∈ primModTriples p,
        (∑ u1 ∈ I.filter (fun u1 => (p : ℤ) ∣ dot3 ((a.1 : ℤ), (a.2.1 : ℤ), (a.2.2 : ℤ)) u1), c u1) *
          starRingEnd ℂ
            (trigPoly3 I c ((a.1 : ℝ) / (p : ℝ), (a.2.1 : ℝ) / (p : ℝ), (a.2.2 : ℝ) / (p : ℝ))) =
      -((‖∑ u ∈ I, c u‖ ^ 2 : ℝ) : ℂ) +
        ∑ t ∈ Finset.Ico 1 p, ∑ a ∈ primModTriples p,
          trigPoly3 I c
            (((scaleMod3 p t a).1 : ℝ) / (p : ℝ),
             ((scaleMod3 p t a).2.1 : ℝ) / (p : ℝ),
             ((scaleMod3 p t a).2.2 : ℝ) / (p : ℝ)) *
            starRingEnd ℂ
              (trigPoly3 I c ((a.1 : ℝ) / (p : ℝ), (a.2.1 : ℝ) / (p : ℝ), (a.2.2 : ℝ) / (p : ℝ))) := by
    rw [Finset.mul_sum]
    have hstep1 : ∀ a ∈ primModTriples p,
        (p : ℂ) *
          ((∑ u1 ∈ I.filter (fun u1 => (p : ℤ) ∣ dot3 ((a.1 : ℤ), (a.2.1 : ℤ), (a.2.2 : ℤ)) u1), c u1) *
            starRingEnd ℂ
              (trigPoly3 I c ((a.1 : ℝ) / (p : ℝ), (a.2.1 : ℝ) / (p : ℝ), (a.2.2 : ℝ) / (p : ℝ)))) =
        (∑ t ∈ Finset.range p,
          trigPoly3 I c
            (((scaleMod3 p t a).1 : ℝ) / (p : ℝ),
             ((scaleMod3 p t a).2.1 : ℝ) / (p : ℝ),
             ((scaleMod3 p t a).2.2 : ℝ) / (p : ℝ)) *
            starRingEnd ℂ
              (trigPoly3 I c ((a.1 : ℝ) / (p : ℝ), (a.2.1 : ℝ) / (p : ℝ), (a.2.2 : ℝ) / (p : ℝ)))) := by
      intro a _
      rw [← mul_assoc, sum_orthog_filter_eq_avg_trigPoly3 hp I c a, Finset.sum_mul]
    rw [Finset.sum_congr rfl hstep1, Finset.sum_comm]
    -- Split t in range p into t = 0 and t in Ico 1 p.
    have hrange_split : Finset.range p = insert 0 (Finset.Ico 1 p) := by
      have hp_pos : 0 < p := hp.pos
      ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have h0_not : (0 : ℕ) ∉ Finset.Ico 1 p := by simp
    rw [hrange_split, Finset.sum_insert h0_not]
    congr 1
    -- Evaluate t = 0 term using sum_primModTriples_trigPoly3_eq_neg_zero.
    have ht0 : ∀ a ∈ primModTriples p,
        trigPoly3 I c
          (((scaleMod3 p 0 a).1 : ℝ) / (p : ℝ),
           ((scaleMod3 p 0 a).2.1 : ℝ) / (p : ℝ),
           ((scaleMod3 p 0 a).2.2 : ℝ) / (p : ℝ)) = trigPoly3 I c (0, 0, 0) := by
      intro a _; simp [scaleMod3]
    calc ∑ a ∈ primModTriples p,
            trigPoly3 I c
              (((scaleMod3 p 0 a).1 : ℝ) / (p : ℝ),
               ((scaleMod3 p 0 a).2.1 : ℝ) / (p : ℝ),
               ((scaleMod3 p 0 a).2.2 : ℝ) / (p : ℝ)) *
              starRingEnd ℂ
                (trigPoly3 I c ((a.1 : ℝ) / (p : ℝ), (a.2.1 : ℝ) / (p : ℝ), (a.2.2 : ℝ) / (p : ℝ)))
        = ∑ a ∈ primModTriples p,
            trigPoly3 I c (0, 0, 0) *
              starRingEnd ℂ
                (trigPoly3 I c ((a.1 : ℝ) / (p : ℝ), (a.2.1 : ℝ) / (p : ℝ), (a.2.2 : ℝ) / (p : ℝ))) :=
          Finset.sum_congr rfl (fun a ha => by rw [ht0 a ha])
      _ = trigPoly3 I c (0, 0, 0) *
            starRingEnd ℂ (∑ a ∈ primModTriples p,
              trigPoly3 I c ((a.1 : ℝ) / (p : ℝ), (a.2.1 : ℝ) / (p : ℝ), (a.2.2 : ℝ) / (p : ℝ))) := by
          rw [← Finset.mul_sum, map_sum]
      _ = trigPoly3 I c (0, 0, 0) * starRingEnd ℂ (- trigPoly3 I c (0, 0, 0)) := by
          rw [sum_primModTriples_trigPoly3_eq_neg_zero hp I hI c]
      _ = -(trigPoly3 I c (0, 0, 0) * starRingEnd ℂ (trigPoly3 I c (0, 0, 0))) := by
          rw [map_neg, mul_neg]
      _ = -((‖∑ u ∈ I, c u‖ ^ 2 : ℝ) : ℂ) := by
          rw [trigPoly3_zero, hnorm_sq]
  dsimp only at hmul_p
  simp only [Nat.cast_zero] at hmul_p
  rw [hzero_term, hprim_term] at hmul_p
  linear_combination hmul_p

/-- **Pointwise Prime Cross-Product Dispersion Bound**:
    For any prime p, finite set I with no element divisible by p, and weights c : Vec3Z -> C,
      ||sum_{u1, u2 in I, p | u1 x u2} c(u1) conj(c(u2)) - ((p - 1) / p^3) * ||sum c||^2||
        <= ((p - 1) / p^3) * sum_{a in primModTriples p} ||trigPoly3 I c (a / p)||^2. -/
theorem norm_sum_cross3_dvd_prime_sub_main_le {p : ℕ} (hp : p.Prime)
    (I : Finset Vec3Z) (hI : ∀ u ∈ I, ¬ vec3Dvd (p : ℤ) u) (c : Vec3Z → ℂ) :
    ‖(∑ u1 ∈ I, ∑ u2 ∈ I.filter (fun u2 => vec3Dvd (p : ℤ) (cross3 u1 u2)),
        c u1 * starRingEnd ℂ (c u2)) -
      ((((p : ℝ) - 1) / (p : ℝ) ^ 3 * ‖∑ u ∈ I, c u‖ ^ 2 : ℝ) : ℂ)‖ ≤
      (((p : ℝ) - 1) / (p : ℝ) ^ 3) *
        ∑ a ∈ primModTriples p,
          ‖trigPoly3 I c ((a.1 : ℝ) / (p : ℝ), (a.2.1 : ℝ) / (p : ℝ), (a.2.2 : ℝ) / (p : ℝ))‖ ^ 2 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp3_pos : (0 : ℝ) < (p : ℝ) ^ 3 := by positivity
  have hp3_ne : ((p : ℂ) ^ 3) ≠ 0 := by
    have : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
    exact pow_ne_zero 3 this
  -- Bound the norm of the RHS of sum_cross3_dvd_prime_sub_main_eq.
  have hrhs_bound :
      ‖∑ t ∈ Finset.Ico 1 p, ∑ a ∈ primModTriples p,
          trigPoly3 I c
            (((scaleMod3 p t a).1 : ℝ) / (p : ℝ),
             ((scaleMod3 p t a).2.1 : ℝ) / (p : ℝ),
             ((scaleMod3 p t a).2.2 : ℝ) / (p : ℝ)) *
            starRingEnd ℂ
              (trigPoly3 I c ((a.1 : ℝ) / (p : ℝ), (a.2.1 : ℝ) / (p : ℝ), (a.2.2 : ℝ) / (p : ℝ)))‖ ≤
        ((p : ℝ) - 1) *
          ∑ a ∈ primModTriples p,
            ‖trigPoly3 I c ((a.1 : ℝ) / (p : ℝ), (a.2.1 : ℝ) / (p : ℝ), (a.2.2 : ℝ) / (p : ℝ))‖ ^ 2 := by
    calc ‖∑ t ∈ Finset.Ico 1 p, ∑ a ∈ primModTriples p,
            trigPoly3 I c
              (((scaleMod3 p t a).1 : ℝ) / (p : ℝ),
               ((scaleMod3 p t a).2.1 : ℝ) / (p : ℝ),
               ((scaleMod3 p t a).2.2 : ℝ) / (p : ℝ)) *
              starRingEnd ℂ
                (trigPoly3 I c ((a.1 : ℝ) / (p : ℝ), (a.2.1 : ℝ) / (p : ℝ), (a.2.2 : ℝ) / (p : ℝ)))‖
        ≤ ∑ t ∈ Finset.Ico 1 p,
            ‖∑ a ∈ primModTriples p,
              trigPoly3 I c
                (((scaleMod3 p t a).1 : ℝ) / (p : ℝ),
                 ((scaleMod3 p t a).2.1 : ℝ) / (p : ℝ),
                 ((scaleMod3 p t a).2.2 : ℝ) / (p : ℝ)) *
                starRingEnd ℂ
                  (trigPoly3 I c ((a.1 : ℝ) / (p : ℝ), (a.2.1 : ℝ) / (p : ℝ), (a.2.2 : ℝ) / (p : ℝ)))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _t ∈ Finset.Ico 1 p,
            ∑ a ∈ primModTriples p,
              ‖trigPoly3 I c ((a.1 : ℝ) / (p : ℝ), (a.2.1 : ℝ) / (p : ℝ), (a.2.2 : ℝ) / (p : ℝ))‖ ^ 2 := by
          refine Finset.sum_le_sum (fun t ht => ?_)
          have ht1 : 1 ≤ t := (Finset.mem_Ico.mp ht).1
          have htp : t < p := (Finset.mem_Ico.mp ht).2
          have hstep :
              ‖∑ a ∈ primModTriples p,
                trigPoly3 I c
                  (((scaleMod3 p t a).1 : ℝ) / (p : ℝ),
                   ((scaleMod3 p t a).2.1 : ℝ) / (p : ℝ),
                   ((scaleMod3 p t a).2.2 : ℝ) / (p : ℝ)) *
                  starRingEnd ℂ
                    (trigPoly3 I c ((a.1 : ℝ) / (p : ℝ), (a.2.1 : ℝ) / (p : ℝ), (a.2.2 : ℝ) / (p : ℝ)))‖ ≤
              ∑ a ∈ primModTriples p,
                (‖trigPoly3 I c
                  (((scaleMod3 p t a).1 : ℝ) / (p : ℝ),
                   ((scaleMod3 p t a).2.1 : ℝ) / (p : ℝ),
                   ((scaleMod3 p t a).2.2 : ℝ) / (p : ℝ))‖ ^ 2 +
                 ‖trigPoly3 I c ((a.1 : ℝ) / (p : ℝ), (a.2.1 : ℝ) / (p : ℝ), (a.2.2 : ℝ) / (p : ℝ))‖ ^ 2) / 2 := by
            calc ‖∑ a ∈ primModTriples p,
                    trigPoly3 I c
                      (((scaleMod3 p t a).1 : ℝ) / (p : ℝ),
                       ((scaleMod3 p t a).2.1 : ℝ) / (p : ℝ),
                       ((scaleMod3 p t a).2.2 : ℝ) / (p : ℝ)) *
                      starRingEnd ℂ
                        (trigPoly3 I c ((a.1 : ℝ) / (p : ℝ), (a.2.1 : ℝ) / (p : ℝ), (a.2.2 : ℝ) / (p : ℝ)))‖
                ≤ ∑ a ∈ primModTriples p,
                    ‖trigPoly3 I c
                      (((scaleMod3 p t a).1 : ℝ) / (p : ℝ),
                       ((scaleMod3 p t a).2.1 : ℝ) / (p : ℝ),
                       ((scaleMod3 p t a).2.2 : ℝ) / (p : ℝ)) *
                      starRingEnd ℂ
                        (trigPoly3 I c ((a.1 : ℝ) / (p : ℝ), (a.2.1 : ℝ) / (p : ℝ), (a.2.2 : ℝ) / (p : ℝ)))‖ :=
                  norm_sum_le _ _
              _ ≤ ∑ a ∈ primModTriples p,
                    (‖trigPoly3 I c
                      (((scaleMod3 p t a).1 : ℝ) / (p : ℝ),
                       ((scaleMod3 p t a).2.1 : ℝ) / (p : ℝ),
                       ((scaleMod3 p t a).2.2 : ℝ) / (p : ℝ))‖ ^ 2 +
                     ‖trigPoly3 I c ((a.1 : ℝ) / (p : ℝ), (a.2.1 : ℝ) / (p : ℝ), (a.2.2 : ℝ) / (p : ℝ))‖ ^ 2) / 2 := by
                  refine Finset.sum_le_sum (fun a _ => ?_)
                  rw [norm_mul, Complex.norm_conj]
                  nlinarith [sq_nonneg
                    (‖trigPoly3 I c
                      (((scaleMod3 p t a).1 : ℝ) / (p : ℝ),
                       ((scaleMod3 p t a).2.1 : ℝ) / (p : ℝ),
                       ((scaleMod3 p t a).2.2 : ℝ) / (p : ℝ))‖ -
                     ‖trigPoly3 I c ((a.1 : ℝ) / (p : ℝ), (a.2.1 : ℝ) / (p : ℝ), (a.2.2 : ℝ) / (p : ℝ))‖)]
          have hbij :
              ∑ a ∈ primModTriples p,
                (‖trigPoly3 I c
                  (((scaleMod3 p t a).1 : ℝ) / (p : ℝ),
                   ((scaleMod3 p t a).2.1 : ℝ) / (p : ℝ),
                   ((scaleMod3 p t a).2.2 : ℝ) / (p : ℝ))‖ ^ 2 +
                 ‖trigPoly3 I c ((a.1 : ℝ) / (p : ℝ), (a.2.1 : ℝ) / (p : ℝ), (a.2.2 : ℝ) / (p : ℝ))‖ ^ 2) / 2 =
              ∑ a ∈ primModTriples p,
                ‖trigPoly3 I c ((a.1 : ℝ) / (p : ℝ), (a.2.1 : ℝ) / (p : ℝ), (a.2.2 : ℝ) / (p : ℝ))‖ ^ 2 := by
            rw [← Finset.sum_div, Finset.sum_add_distrib]
            have hinv := sum_primModTriples_scaleMod3 hp ht1 htp
              (fun a => ‖trigPoly3 I c ((a.1 : ℝ) / (p : ℝ), (a.2.1 : ℝ) / (p : ℝ), (a.2.2 : ℝ) / (p : ℝ))‖ ^ 2)
            rw [hinv]; ring
          linarith
      _ = ((Finset.Ico 1 p).card : ℝ) *
            ∑ a ∈ primModTriples p,
              ‖trigPoly3 I c ((a.1 : ℝ) / (p : ℝ), (a.2.1 : ℝ) / (p : ℝ), (a.2.2 : ℝ) / (p : ℝ))‖ ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((p : ℝ) - 1) *
            ∑ a ∈ primModTriples p,
              ‖trigPoly3 I c ((a.1 : ℝ) / (p : ℝ), (a.2.1 : ℝ) / (p : ℝ), (a.2.2 : ℝ) / (p : ℝ))‖ ^ 2 := by
          rw [Nat.card_Ico, Nat.cast_sub hp.one_le, Nat.cast_one]
  -- Divide both sides by p^3.
  have hident := sum_cross3_dvd_prime_sub_main_eq hp I hI c
  have hdiv_eq :
      (∑ u1 ∈ I, ∑ u2 ∈ I.filter (fun u2 => vec3Dvd (p : ℤ) (cross3 u1 u2)),
        c u1 * starRingEnd ℂ (c u2)) -
      ((((p : ℝ) - 1) / (p : ℝ) ^ 3 * ‖∑ u ∈ I, c u‖ ^ 2 : ℝ) : ℂ) =
      (((p : ℂ) ^ 3) *
        (∑ u1 ∈ I, ∑ u2 ∈ I.filter (fun u2 => vec3Dvd (p : ℤ) (cross3 u1 u2)),
          c u1 * starRingEnd ℂ (c u2)) -
        (((p : ℂ) - 1) * ((‖∑ u ∈ I, c u‖ ^ 2 : ℝ) : ℂ))) / ((p : ℂ) ^ 3) := by
    have hp_neC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
    push_cast
    field_simp [hp_neC]
  rw [hdiv_eq, hident, norm_div, norm_pow, Complex.norm_natCast]
  calc ‖∑ t ∈ Finset.Ico 1 p, ∑ a ∈ primModTriples p,
          trigPoly3 I c
            (((scaleMod3 p t a).1 : ℝ) / (p : ℝ),
             ((scaleMod3 p t a).2.1 : ℝ) / (p : ℝ),
             ((scaleMod3 p t a).2.2 : ℝ) / (p : ℝ)) *
            starRingEnd ℂ
              (trigPoly3 I c ((a.1 : ℝ) / (p : ℝ), (a.2.1 : ℝ) / (p : ℝ), (a.2.2 : ℝ) / (p : ℝ)))‖ /
        (p : ℝ) ^ 3
      ≤ (((p : ℝ) - 1) *
          ∑ a ∈ primModTriples p,
            ‖trigPoly3 I c ((a.1 : ℝ) / (p : ℝ), (a.2.1 : ℝ) / (p : ℝ), (a.2.2 : ℝ) / (p : ℝ))‖ ^ 2) /
        (p : ℝ) ^ 3 := div_le_div_of_nonneg_right hrhs_bound hp3_pos.le
    _ = (((p : ℝ) - 1) / (p : ℝ) ^ 3) *
          ∑ a ∈ primModTriples p,
            ‖trigPoly3 I c ((a.1 : ℝ) / (p : ℝ), (a.2.1 : ℝ) / (p : ℝ), (a.2.2 : ℝ) / (p : ℝ))‖ ^ 2 := by
        ring

/-- Corollary for zero-mean weights (sum_{u in I} c(u) = 0):
    the main term vanishes identically. -/
theorem norm_sum_cross3_dvd_prime_zero_mean_le {p : ℕ} (hp : p.Prime)
    (I : Finset Vec3Z) (hI : ∀ u ∈ I, ¬ vec3Dvd (p : ℤ) u) (c : Vec3Z → ℂ)
    (hmean : ∑ u ∈ I, c u = 0) :
    ‖∑ u1 ∈ I, ∑ u2 ∈ I.filter (fun u2 => vec3Dvd (p : ℤ) (cross3 u1 u2)),
        c u1 * starRingEnd ℂ (c u2)‖ ≤
      (((p : ℝ) - 1) / (p : ℝ) ^ 3) *
        ∑ a ∈ primModTriples p,
          ‖trigPoly3 I c ((a.1 : ℝ) / (p : ℝ), (a.2.1 : ℝ) / (p : ℝ), (a.2.2 : ℝ) / (p : ℝ))‖ ^ 2 := by
  have h := norm_sum_cross3_dvd_prime_sub_main_le hp I hI c
  simpa [hmean] using h

/-! ## Section 4: Summed Prime Cross-Product Dispersion via 3D Large Sieve -/

/-- **Weighted Summed Prime Cross-Product Dispersion Bound (Heath-Brown Section 13)**:
    For any 1 <= Q0 <= Q, G >= 0, I inside [-G, G]^3 with no element divisible by any prime
    p in [Q0, Q], and any weights c : Vec3Z -> C:
      sum_{p in [Q0, Q] prime} (1 / p) * ||cross3_sum(p) - ((p - 1)/p^3) ||sum c||^2||
        <= (512 * Q^3 + 8 * (4 * pi * G)^3 / Q0^3) * sum_{u in I} ||c(u)||^2. -/
theorem sum_prime_inv_cross3_dispersion_le (I : Finset Vec3Z) (c : Vec3Z → ℂ)
    {G : ℝ} (hG : 0 ≤ G)
    (hI_box : ∀ n ∈ I, |(n.1 : ℝ)| ≤ G ∧ |(n.2.1 : ℝ)| ≤ G ∧ |(n.2.2 : ℝ)| ≤ G)
    {Q0 Q : ℕ} (hQ0 : 1 ≤ Q0) (hQ0Q : Q0 ≤ Q)
    (hI_ndvd : ∀ p ∈ (Finset.Icc (Q0 + 1) Q).filter Nat.Prime, ∀ u ∈ I, ¬ vec3Dvd (p : ℤ) u) :
    ∑ p ∈ (Finset.Icc (Q0 + 1) Q).filter Nat.Prime,
        (1 / (p : ℝ)) *
          ‖(∑ u1 ∈ I, ∑ u2 ∈ I.filter (fun u2 => vec3Dvd (p : ℤ) (cross3 u1 u2)),
              c u1 * starRingEnd ℂ (c u2)) -
            ((((p : ℝ) - 1) / (p : ℝ) ^ 3 * ‖∑ u ∈ I, c u‖ ^ 2 : ℝ) : ℂ)‖ ≤
      (512 * (Q : ℝ) ^ 3 + 8 * (4 * Real.pi * G) ^ 3 / ((Q0 : ℝ) ^ 3)) *
        ∑ n ∈ I, ‖c n‖ ^ 2 := by
  have hstep1 :
      ∑ p ∈ (Finset.Icc (Q0 + 1) Q).filter Nat.Prime,
          (1 / (p : ℝ)) *
            ‖(∑ u1 ∈ I, ∑ u2 ∈ I.filter (fun u2 => vec3Dvd (p : ℤ) (cross3 u1 u2)),
                c u1 * starRingEnd ℂ (c u2)) -
              ((((p : ℝ) - 1) / (p : ℝ) ^ 3 * ‖∑ u ∈ I, c u‖ ^ 2 : ℝ) : ℂ)‖ ≤
      ∑ p ∈ (Finset.Icc (Q0 + 1) Q).filter Nat.Prime,
          (1 / (p : ℝ) ^ 3) *
            ∑ a ∈ primModTriples p,
              ‖trigPoly3 I c ((a.1 : ℝ) / (p : ℝ), (a.2.1 : ℝ) / (p : ℝ), (a.2.2 : ℝ) / (p : ℝ))‖ ^ 2 := by
    refine Finset.sum_le_sum (fun p hp => ?_)
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
    have hpt := norm_sum_cross3_dvd_prime_sub_main_le hp_prime I (hI_ndvd p hp) c
    have hmul := mul_le_mul_of_nonneg_left hpt (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ))
    have hcoeff : (1 / (p : ℝ)) * (((p : ℝ) - 1) / (p : ℝ) ^ 3) ≤ 1 / (p : ℝ) ^ 3 := by
      have h1 : (p : ℝ) - 1 ≤ (p : ℝ) := by linarith
      have h2 : ((p : ℝ) - 1) / (p : ℝ) ≤ 1 := (div_le_one hp_pos).mpr h1
      calc (1 / (p : ℝ)) * (((p : ℝ) - 1) / (p : ℝ) ^ 3)
          = (((p : ℝ) - 1) / (p : ℝ)) * (1 / (p : ℝ) ^ 3) := by ring
        _ ≤ 1 * (1 / (p : ℝ) ^ 3) := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = 1 / (p : ℝ) ^ 3 := one_mul _
    have hsum_nn : 0 ≤ ∑ a ∈ primModTriples p,
        ‖trigPoly3 I c ((a.1 : ℝ) / (p : ℝ), (a.2.1 : ℝ) / (p : ℝ), (a.2.2 : ℝ) / (p : ℝ))‖ ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    calc (1 / (p : ℝ)) *
            ‖(∑ u1 ∈ I, ∑ u2 ∈ I.filter (fun u2 => vec3Dvd (p : ℤ) (cross3 u1 u2)),
                c u1 * starRingEnd ℂ (c u2)) -
              ((((p : ℝ) - 1) / (p : ℝ) ^ 3 * ‖∑ u ∈ I, c u‖ ^ 2 : ℝ) : ℂ)‖
        ≤ (1 / (p : ℝ)) * ((((p : ℝ) - 1) / (p : ℝ) ^ 3) *
            ∑ a ∈ primModTriples p,
              ‖trigPoly3 I c ((a.1 : ℝ) / (p : ℝ), (a.2.1 : ℝ) / (p : ℝ), (a.2.2 : ℝ) / (p : ℝ))‖ ^ 2) := hmul
      _ = ((1 / (p : ℝ)) * (((p : ℝ) - 1) / (p : ℝ) ^ 3)) *
            ∑ a ∈ primModTriples p,
              ‖trigPoly3 I c ((a.1 : ℝ) / (p : ℝ), (a.2.1 : ℝ) / (p : ℝ), (a.2.2 : ℝ) / (p : ℝ))‖ ^ 2 := by ring
      _ ≤ (1 / (p : ℝ) ^ 3) *
            ∑ a ∈ primModTriples p,
              ‖trigPoly3 I c ((a.1 : ℝ) / (p : ℝ), (a.2.1 : ℝ) / (p : ℝ), (a.2.2 : ℝ) / (p : ℝ))‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcoeff hsum_nn
  have hsub : (Finset.Icc (Q0 + 1) Q).filter Nat.Prime ⊆ Finset.Icc (Q0 + 1) Q := Finset.filter_subset _ _
  have hstep2 :
      (∑ p ∈ (Finset.Icc (Q0 + 1) Q).filter Nat.Prime,
          (1 / (p : ℝ) ^ 3) *
            ∑ a ∈ primModTriples p,
              ‖trigPoly3 I c ((a.1 : ℝ) / (p : ℝ), (a.2.1 : ℝ) / (p : ℝ), (a.2.2 : ℝ) / (p : ℝ))‖ ^ 2) ≤
      ∑ d ∈ Finset.Icc (Q0 + 1) Q,
          (1 / (d : ℝ) ^ 3) *
            ∑ a ∈ primModTriples d,
              ‖trigPoly3 I c ((a.1 : ℝ) / (d : ℝ), (a.2.1 : ℝ) / (d : ℝ), (a.2.2 : ℝ) / (d : ℝ))‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun d _ _ => mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  exact le_trans (le_trans hstep1 hstep2) (sum_inv_cube_prim_tail_le I c hG hI_box hQ0 hQ0Q)

/-- **Unweighted Summed Prime Cross-Product Dispersion Bound**:
    For any 1 <= Q0 <= Q, G >= 0, I inside [-G, G]^3 with no element divisible by any prime
    p in (Q0, Q], and any weights c : Vec3Z -> C:
      sum_{p in (Q0, Q] prime} ||cross3_sum(p) - ((p - 1)/p^3) ||sum c||^2||
        <= Q * (512 * Q^3 + 8 * (4 * pi * G)^3 / Q0^3) * sum_{u in I} ||c(u)||^2. -/
theorem sum_prime_cross3_dispersion_le (I : Finset Vec3Z) (c : Vec3Z → ℂ)
    {G : ℝ} (hG : 0 ≤ G)
    (hI_box : ∀ n ∈ I, |(n.1 : ℝ)| ≤ G ∧ |(n.2.1 : ℝ)| ≤ G ∧ |(n.2.2 : ℝ)| ≤ G)
    {Q0 Q : ℕ} (hQ0 : 1 ≤ Q0) (hQ0Q : Q0 ≤ Q)
    (hI_ndvd : ∀ p ∈ (Finset.Icc (Q0 + 1) Q).filter Nat.Prime, ∀ u ∈ I, ¬ vec3Dvd (p : ℤ) u) :
    ∑ p ∈ (Finset.Icc (Q0 + 1) Q).filter Nat.Prime,
        ‖(∑ u1 ∈ I, ∑ u2 ∈ I.filter (fun u2 => vec3Dvd (p : ℤ) (cross3 u1 u2)),
            c u1 * starRingEnd ℂ (c u2)) -
          ((((p : ℝ) - 1) / (p : ℝ) ^ 3 * ‖∑ u ∈ I, c u‖ ^ 2 : ℝ) : ℂ)‖ ≤
      (Q : ℝ) * (512 * (Q : ℝ) ^ 3 + 8 * (4 * Real.pi * G) ^ 3 / ((Q0 : ℝ) ^ 3)) *
        ∑ n ∈ I, ‖c n‖ ^ 2 := by
  have hQ_nn : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg Q
  have h1 :
      ∑ p ∈ (Finset.Icc (Q0 + 1) Q).filter Nat.Prime,
          ‖(∑ u1 ∈ I, ∑ u2 ∈ I.filter (fun u2 => vec3Dvd (p : ℤ) (cross3 u1 u2)),
              c u1 * starRingEnd ℂ (c u2)) -
            ((((p : ℝ) - 1) / (p : ℝ) ^ 3 * ‖∑ u ∈ I, c u‖ ^ 2 : ℝ) : ℂ)‖ ≤
      (Q : ℝ) * ∑ p ∈ (Finset.Icc (Q0 + 1) Q).filter Nat.Prime,
          (1 / (p : ℝ)) *
            ‖(∑ u1 ∈ I, ∑ u2 ∈ I.filter (fun u2 => vec3Dvd (p : ℤ) (cross3 u1 u2)),
                c u1 * starRingEnd ℂ (c u2)) -
              ((((p : ℝ) - 1) / (p : ℝ) ^ 3 * ‖∑ u ∈ I, c u‖ ^ 2 : ℝ) : ℂ)‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun p hp => ?_)
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
    have hp_le : (p : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    have h1_le : (1 : ℝ) ≤ (Q : ℝ) * (1 / (p : ℝ)) := by
      rw [mul_one_div, one_le_div hp_pos]
      exact hp_le
    calc ‖(∑ u1 ∈ I, ∑ u2 ∈ I.filter (fun u2 => vec3Dvd (p : ℤ) (cross3 u1 u2)),
              c u1 * starRingEnd ℂ (c u2)) -
            ((((p : ℝ) - 1) / (p : ℝ) ^ 3 * ‖∑ u ∈ I, c u‖ ^ 2 : ℝ) : ℂ)‖
        = 1 * ‖(∑ u1 ∈ I, ∑ u2 ∈ I.filter (fun u2 => vec3Dvd (p : ℤ) (cross3 u1 u2)),
              c u1 * starRingEnd ℂ (c u2)) -
            ((((p : ℝ) - 1) / (p : ℝ) ^ 3 * ‖∑ u ∈ I, c u‖ ^ 2 : ℝ) : ℂ)‖ := (one_mul _).symm
      _ ≤ ((Q : ℝ) * (1 / (p : ℝ))) *
            ‖(∑ u1 ∈ I, ∑ u2 ∈ I.filter (fun u2 => vec3Dvd (p : ℤ) (cross3 u1 u2)),
                c u1 * starRingEnd ℂ (c u2)) -
              ((((p : ℝ) - 1) / (p : ℝ) ^ 3 * ‖∑ u ∈ I, c u‖ ^ 2 : ℝ) : ℂ)‖ :=
          mul_le_mul_of_nonneg_right h1_le (norm_nonneg _)
      _ = (Q : ℝ) * ((1 / (p : ℝ)) *
            ‖(∑ u1 ∈ I, ∑ u2 ∈ I.filter (fun u2 => vec3Dvd (p : ℤ) (cross3 u1 u2)),
                c u1 * starRingEnd ℂ (c u2)) -
              ((((p : ℝ) - 1) / (p : ℝ) ^ 3 * ‖∑ u ∈ I, c u‖ ^ 2 : ℝ) : ℂ)‖) := by ring
  have h2 := mul_le_mul_of_nonneg_left
    (sum_prime_inv_cross3_dispersion_le I c hG hI_box hQ0 hQ0Q hI_ndvd) hQ_nn
  linarith [show (Q : ℝ) * ((512 * (Q : ℝ) ^ 3 + 8 * (4 * Real.pi * G) ^ 3 / ((Q0 : ℝ) ^ 3)) *
      ∑ n ∈ I, ‖c n‖ ^ 2) =
      (Q : ℝ) * (512 * (Q : ℝ) ^ 3 + 8 * (4 * Real.pi * G) ^ 3 / ((Q0 : ℝ) ^ 3)) *
        ∑ n ∈ I, ‖c n‖ ^ 2 by ring]

end

end HeathBrown2001
