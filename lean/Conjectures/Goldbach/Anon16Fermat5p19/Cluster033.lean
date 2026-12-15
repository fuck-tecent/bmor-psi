import Conjectures.Goldbach.Anon16Fermat5p19.Cluster032

/-! Integral refinement of the two rational curve reductions. -/

namespace F519Arithmetic

theorem H_pos {x y : ℤ} (hn : x*y ≠ 0) : 0 < H x y := by
  have hx : 0 < x^2 := sq_pos_of_ne_zero (left_ne_zero_of_mul hn)
  unfold H
  nlinarith [sq_pos_of_pos hx, sq_nonneg (y^2), sq_nonneg (x^2-x*y), sq_nonneg (y^2-x*y)]

theorem b_pos {b : ℤ} (h : 0 < b^19) : 0 < b := by
  apply (Odd.strictMono_pow (by decide : Odd 19)).lt_iff_lt.mp
  simpa using h

private theorem mod5 {b t c : ℤ} (ht : ¬ (5:ℤ) ∣ t) (hh : b^19 = t^4+5*c) :
    (5:ℤ) ∣ b-1 := by
  have nz : (t : ZMod 5) ≠ 0 := by
    intro h
    exact ht ((ZMod.intCast_zmod_eq_zero_iff_dvd t 5).mp h)
  have eq : (b : ZMod 5)^19 = (t : ZMod 5)^4 := by
    have h5 : (5 : ZMod 5) = 0 := by decide
    simpa only [Int.cast_pow, Int.cast_add, Int.cast_mul, Int.cast_ofNat, h5, zero_mul, add_zero]
      using congrArg (fun n : ℤ => (n : ZMod 5)) hh
  have finite : ∀ a d : ZMod 5, d ≠ 0 → a^19 = d^4 → a = 1 := by decide +kernel
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd (b-1) 5).mp
  rw [Int.cast_sub, Int.cast_one, finite _ _ nz eq, sub_self]

theorem unramified_residue {x y b : ℤ} (hs : ¬ (5 : ℤ) ∣ x+y) (hh : H x y = b^19) :
    (5 : ℤ) ∣ b-1 := by
  apply mod5 (c := -(x^3*y + x^2*y^2 + x*y^3)) hs
  rw [← hh]
  unfold H
  ring

theorem ramified_residue {x y u b : ℤ} (hc : IsCoprime x y)
    (hs : x+y = 5^18*u^19) (hh : H x y = 5*b^19) : (5 : ℤ) ∣ b-1 := by
  have hs5 : (5 : ℤ) ∣ x+y := by
    rw [hs]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 18 ≠ 0)) _
  have hy : ¬ (5:ℤ) ∣ y := fun h =>
    prime_five.not_isUnit ((coprime_sum_y hc).isUnit_of_dvd' hs5 h)
  let q := x^3 - 2*x^2*y + 3*x*y^2 - 4*y^3
  apply mod5 (c := 5^16*u^19*q) hy
  apply mul_left_cancel₀ (by decide : (5:ℤ) ≠ 0)
  rw [← hh]
  calc
    H x y = 5*y^4 + (x+y)*q := by unfold H q; ring
    _ = _ := by rw [hs]; ring

end F519Arithmetic

namespace Fermat519

open F519Arithmetic

structure CWitness (a b v w : ℤ) : Prop where
  nz : a ≠ 0
  coprime : IsCoprime a b
  a5 : ¬ (5:ℤ) ∣ a
  bpos : 0 < b
  b5 : (5:ℤ) ∣ b-1
  vpos : 0 < v
  curve : 5*v^2 = 4*b^19 + a^76
  square : w^2 = 2*v - a^38
  nontrivial : w^2 ≠ a^38

structure DWitness (u b v w : ℤ) : Prop where
  nz : u ≠ 0
  coprime : IsCoprime u b
  bpos : 0 < b
  b5 : (5:ℤ) ∣ b-1
  vpos : 0 < v
  curve : v^2 = 4*b^19 + 5^71*u^76
  square : w^2 = 2*v - 5^36*u^38
  nontrivial : w^2 ≠ 5^36*u^38

theorem normalized_split {x y z : ℤ}
    (hg : Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1)
    (hn : x*y*z ≠ 0) (he : x^5 + y^5 = z^19) :
    (¬ (5:ℤ) ∣ z ∧ ∃ a b : ℤ, x+y = a^19 ∧ z = a*b ∧
      CWitness a b (x^2+y^2) (x-y)) ∨
    ((5:ℤ) ∣ z ∧ ∃ u b : ℤ, x+y = 5^18*u^19 ∧ z = 5*u*b ∧
      DWitness u b (x^2+y^2) (x-y)) := by
  have hxy : x*y ≠ 0 := left_ne_zero_of_mul hn
  have hs := sum_ne_zero hn he
  have hv : 0 < x^2+y^2 := by
    have hx : 0 < x^2 := sq_pos_of_ne_zero (left_ne_zero_of_mul hxy)
    exact add_pos_of_pos_of_nonneg hx (sq_nonneg _)
  have hd : (x-y)^2 = 2*(x^2+y^2) - (x+y)^2 := by ring
  have hnt : (x-y)^2 ≠ (x+y)^2 := by
    intro eq
    exact hxy (by nlinarith)
  have hc := F519Arithmetic.curve x y
  have hf := (F519Arithmetic.factor x y).trans he
  have hpos := H_pos hxy
  rcases F519Arithmetic.split hg he with ⟨h5,a,b,hab,ha,hb⟩ | ⟨h5,a,b,hab,ha,hb⟩
  · have hz : z = a*b := by
      apply Odd.pow_injective (by decide : Odd 19)
      dsimp only
      rw [mul_pow, ← ha, ← hb, hf]
    have haz : a ≠ 0 := fun h => hs (by rw [ha, h]; norm_num)
    have ha5 : ¬ (5 : ℤ) ∣ a := fun h => h5 (hz ▸ dvd_mul_of_dvd_left h b)
    have hs5 : ¬ (5 : ℤ) ∣ x+y := by
      rw [ha]
      exact fun h => ha5 (prime_five.dvd_of_dvd_pow h)
    rw [hb] at hpos
    rw [ha, hb] at hc
    rw [ha] at hd hnt
    refine Or.inl ⟨h5,a,b,ha,hz,haz,hab,ha5,b_pos hpos,unramified_residue hs5 hb,hv,?_,?_,?_⟩
    · linear_combination hc
    · linear_combination hd
    · exact fun eq => hnt (by rw [eq]; ring)
  · have ha5 : (5 : ℤ) ∣ a := prime_five.dvd_of_dvd_pow (n := 19) (by rw [←ha]; exact dvd_mul_right _ _)
    obtain ⟨u,rfl⟩ := ha5
    have hu : x+y = 5^18*u^19 := by
      apply mul_left_cancel₀ (by decide : (5:ℤ) ≠ 0)
      rw [ha]
      ring
    have hz : z = 5*u*b := by
      apply Odd.pow_injective (by decide : Odd 19)
      dsimp only
      rw [← hf, hu, hb]
      ring
    have huz : u ≠ 0 := fun h => hs (by rw [hu,h]; norm_num)
    have hub : IsCoprime u b := hab.of_isCoprime_of_dvd_left (dvd_mul_left _ _)
    have hb5 := ramified_residue (coprime_xy hg he) hu hb
    rw [hb] at hpos
    have hbp : 0 < b := b_pos (by linarith)
    rw [hu, hb] at hc
    rw [hu] at hd hnt
    refine Or.inr ⟨h5,u,b,hu,hz,huz,hub,hbp,hb5,hv,?_,?_,?_⟩
    · apply mul_left_cancel₀ (by decide : (5:ℤ) ≠ 0)
      linear_combination hc
    · linear_combination hd
    · exact fun eq => hnt (by rw [eq]; ring)

theorem from_D_integral (hD : ∀ u b v w : ℤ, ¬ DWitness u b v w) : NoRamified := by
  intro x y z hg hn h5 he
  rcases normalized_split hg hn he with h | ⟨_,u,b,_,_,hw⟩
  · exact h.1 h5
  · exact hD _ _ _ _ hw

theorem from_integral_endpoints (hC : ∀ a b v w : ℤ, ¬ CWitness a b v w)
    (hD : ∀ u b v w : ℤ, ¬ DWitness u b v w) :
    (by
      classical
      exact
        ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 → x*y*z ≠ 0 → x^5 + y^5 ≠ z^19) := by
  intro x y z hg hn he
  rcases normalized_split hg hn he with ⟨_,a,b,_,_,hw⟩ | ⟨_,u,b,_,_,hw⟩
  · exact hC _ _ _ _ hw
  · exact hD _ _ _ _ hw

end Fermat519
