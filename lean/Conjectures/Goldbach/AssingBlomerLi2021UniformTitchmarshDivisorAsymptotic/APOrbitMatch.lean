import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APOrbitFrame

/-! Arithmetic level and common-divisor loss at the second completion. -/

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

private theorem delta_div {k : ℕ} (h : (n:ℤ)-m = g*Δ) (hk : k ∣ Δ.natAbs) :
    (k:ℤ) ∣ (n:ℤ) - m := by
  rw [h]
  exact dvd_mul_of_dvd_right (Int.natAbs_dvd_natAbs.mp (by simpa using hk)) g

variable (p : Frame x M N Q c a n m g e f d s Δ)
include p

theorem eq_rs : R c d m e * s = c*d*e * (n*m) := by
  rw [R,J,D,p.split]; ring

theorem gcd_bound : (a*Δ).natAbs.gcd (R c d m e*s) ∣ c*d*e*(n.gcd m)^2 := by
  have h₁ : Δ.natAbs.gcd n ∣ n.gcd m := by
    have hn := Nat.gcd_dvd_right Δ.natAbs n
    exact Nat.dvd_gcd hn (Int.natCast_dvd_natCast.mp
      ((dvd_sub_right (Int.natCast_dvd_natCast.mpr hn)).mp
        (delta_div p.diff (Nat.gcd_dvd_left _ _))))
  have h₂ : Δ.natAbs.gcd m ∣ n.gcd m := by
    have hm := Nat.gcd_dvd_right Δ.natAbs m
    exact Nat.dvd_gcd (Int.natCast_dvd_natCast.mp
      ((dvd_sub_left (Int.natCast_dvd_natCast.mpr hm)).mp
        (delta_div p.diff (Nat.gcd_dvd_left _ _)))) hm
  rw [p.eq_rs,Int.natAbs_mul,sq]
  refine (Nat.gcd_mul_right_dvd_mul_gcd _ _ _).trans
    (mul_dvd_mul (Nat.gcd_dvd_right _ _) ?_)
  rw [(p.nunit.symm.mul_right p.munit.symm).gcd_mul_left_cancel]
  exact (Nat.gcd_mul_right_dvd_mul_gcd _ _ _).trans (mul_dvd_mul h₁ h₂)

theorem gcd_hi : ((a*Δ).natAbs.gcd (R c d m e*s):ℝ) ≤ W x^7 := by
  have hpos := Nat.gcd_pos_of_pos_left m p.pos.1
  have h := Nat.le_of_dvd (mul_pos (mul_pos (mul_pos p.clo p.pos.2.2.1) p.elo)
    (pow_pos hpos _)) p.gcd_bound
  refine (Nat.cast_le.mpr h).trans ?_
  push_cast
  calc
    _ ≤ W x*W x^3*W x* W x^2 := by
      have hw := p.wzero
      gcongr
      · exact p.chi
      · exact p.dhi
      · exact p.ehi
      · exact p.common
    _ = W x^7 := by ring

theorem rs_level : (N:ℝ)^2 ≤ 100 * ((R c d m e*s:ℕ):ℝ) := by
  rw [p.eq_rs]
  have hl := Nat.mul_le_mul p.nlo p.mlo
  have hp := mul_pos (mul_pos p.clo p.pos.2.2.1) p.elo
  have ht : N^2 ≤ 100*(c*d*e*(n*m)) :=
    calc
      _ ≤ 10*n*(10*m) := by rwa [sq]
      _ = 100*(n*m) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hp)
  exact_mod_cast ht

theorem rlo : 2 ≤ R c d m e := by
  have h : (100:ℝ) ≤ 10*m :=
    p.tall.trans ((W_le p.box).trans (by exact_mod_cast p.mlo))
  have hm : 2 ≤ m := by
    have : 100 ≤ 10*m := by exact_mod_cast h
    omega
  exact hm.trans ((Nat.le_mul_of_pos_right _ p.elo).trans
    ((Nat.le_mul_of_pos_left _ p.pos.2.2.1).trans (Nat.le_mul_of_pos_left _ p.jpos)))

theorem rhi : (R c d m e:ℝ) ≤ (N:ℝ)*W x^10 := by
  have hw := p.wzero
  unfold R J D
  push_cast
  calc
    _ ≤ W x * W x^3 * (W x^3 * ((N:ℝ)*W x)) := by
      gcongr
      · exact p.chi
      · exact p.dhi
      · exact p.dhi
      · exact p.mhi
      · exact p.ehi
    _ = (N:ℝ)*W x^8 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ p.wone (by decide)) (by positivity)

theorem hhi : ((f*J c d:ℕ):ℝ) ≤ W x^10 := by
  have hw := p.wzero
  unfold J
  push_cast
  calc
    _ ≤ W x*(W x * W x^3) := by
      gcongr
      · exact p.fhi
      · exact p.chi
      · exact p.dhi
    _ = W x^5 := by ring
    _ ≤ _ := pow_le_pow_right₀ p.wone (by decide)

theorem match_scale :
    Real.sqrt (T N Q c m g e d s) * N = Real.sqrt (R c d m e) * C s Q g := by
  have hn : (0:ℝ) < N := by exact_mod_cast p.box.hn
  rw [T, Real.sqrt_div (by positivity),Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_sq p.cpos.le,
    Real.sqrt_sq hn.le,div_mul_cancel₀ _ hn.ne']

end Frame

end TDAP.Complete
end
