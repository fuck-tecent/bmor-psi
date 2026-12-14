import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APOrbitMatch

/-! Match the analytic level of one arithmetic frame to the geometric estimate. -/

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

private theorem scale_bounds {x N Q n m c e g w T : ℝ}
    (hw : 100 ≤ w) (hn : 0 < N) (hg : 1 ≤ g) (hg' : g ≤ w)
    (hc : 1 ≤ c) (hc' : c ≤ w) (he : 1 ≤ e) (he' : e ≤ w)
    (hn₁ : N ≤ 10*n) (hn₂ : n ≤ N) (hm₁ : N ≤ 10*m) (hm₂ : m ≤ N)
    (hq₁ : x ≤ Q^2*w^2) (hq₂ : Q^2 ≤ x*w^2) (hx : 1 ≤ x)
    (ht : T * (N^2*g^2) = c*e*n^2*m*Q^2) :
    x*N ≤ w^7*T ∧ T ≤ x*N*w^4 := by
  have hw₀ : 0 < w := by linarith
  have hw₁ : 1 ≤ w := by linarith
  have hm : 0 ≤ m := by linarith
  have hn₀ : 0 ≤ n := by linarith
  have hlo : 1000 ≤ w^3 :=
    (by norm_num : (1000:ℝ) ≤ 100^3).trans (pow_le_pow_left₀ (by norm_num) hw 3)
  have hp : 0 < N^2*g^2 := by positivity
  constructor
  · apply le_of_mul_le_mul_right _ hp
    rw [mul_assoc (w^7),ht]
    calc
      _ = x*N^2*N*g^2 := by ring
      _ ≤ Q^2*w^2*(10*n)^2*(10*m)*w^2 := by gcongr
      _ = 1000*w^4*(1*1*n^2*m*Q^2) := by ring
      _ ≤ w^3*w^4*(c*e*n^2*m*Q^2) := by gcongr
      _ = _ := by ring
  · apply le_of_mul_le_mul_right _ hp
    rw [ht]
    calc
      _ ≤ w*w*N^2*N*(x*w^2) := by gcongr
      _ = x*N*w^4*(N^2*1^2) := by ring
      _ ≤ _ := by gcongr

private theorem prices {x N w T l s : ℝ}
    (hw : 100 ≤ w) (hw' : w ≤ x) (hN : 0 < N) (hn : N ≤ x)
    (hl : 0 ≤ l) (hl' : l ≤ x*w*N) (hs : 0 ≤ s) (hs' : s ≤ N)
    (ht : x*N ≤ w^7*T) (ht' : T ≤ x*N*w^4) :
    0 < T ∧ l/T ≤ w^50 ∧ l*s ≤ x^100 ∧ (1+T)*l ≤ x^100 := by
  have hw₀ : 1 ≤ w := by linarith
  have hx : 1 ≤ x := hw₀.trans hw'
  have ht₀ : 0 < T := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity : 0 < x*N) ht)
    (by positivity)
  have hb : l ≤ x^3 := hl'.trans (calc
    _ ≤ x*x*x := by gcongr
    _ = x^3 := by ring)
  have hp : T ≤ x^6 := ht'.trans (calc
    _ ≤ x*x*x^4 := by gcongr
    _ = x^6 := by ring)
  refine ⟨ht₀,(div_le_iff₀ ht₀).mpr ?_,?_,?_⟩
  · calc
      _ ≤ x*w*N := hl'
      _ = x*N*w := by ring
      _ ≤ w^7*T*w := by gcongr
      _ = w^8*T := by ring
      _ ≤ _ := by gcongr; norm_num
  · calc
      _ ≤ x^3*x := by gcongr; exact hs'.trans hn
      _ = x^4 := by ring
      _ ≤ _ := pow_le_pow_right₀ hx (by decide)
  · have hh : 1+T ≤ x^7 := by
      calc
        _ ≤ x^6+x^6 := add_le_add (one_le_pow₀ hx) hp
        _ = 2*x^6 := by ring
        _ ≤ x*x^6 := by gcongr; linarith
        _ = _ := by ring
    calc
      _ ≤ x^7*x^3 := by gcongr
      _ = x^10 := by ring
      _ ≤ _ := pow_le_pow_right₀ hx (by decide)

variable (p : Frame x M N Q c a n m g e f d s Δ)
include p

theorem t_bounds :
    (x:ℝ)*N ≤ W x^7 * T N Q c m g e d s ∧ T N Q c m g e d s ≤ (x:ℝ)*N*W x^4 := by
  have hn : (0:ℝ) < N := by exact_mod_cast p.box.hn
  have hg : (0:ℝ) < g := by exact_mod_cast p.glo
  refine scale_bounds (n:=n) (m:=m) p.tall hn (by exact_mod_cast p.glo) p.ghi
    (by exact_mod_cast p.clo) p.chi (by exact_mod_cast p.elo) p.ehi
    (by exact_mod_cast p.nlo) (by exact_mod_cast p.nhi)
    (by exact_mod_cast p.mlo) (by exact_mod_cast p.mhi) p.square_lo p.square_hi p.xone ?_
  rw [T,R,J,D,C,p.split]
  push_cast
  field_simp

theorem data :
    Data x M N Q (J c d*D d m e) s (f*J c d) (a*Δ).natAbs (X x N)
      (C s Q g) (T N Q c m g e d s) := by
  have hsn : s ≤ N := (Nat.le_mul_of_pos_left s p.pos.2.2.1).trans
    (p.split.ge.trans p.nhi)
  obtain ⟨ht,hl,hs,hz⟩ := prices p.tall p.wx (by exact_mod_cast p.box.hn) p.nn
    (Nat.cast_nonneg _) p.ell_bound (Nat.cast_nonneg _) (Nat.cast_le.mpr hsn)
    p.t_bounds.1 p.t_bounds.2
  refine ⟨p.box,p.near,p.rlo,p.rhi,p.pos.2.2.2,mul_pos p.flo p.jpos,p.hhi,
    p.ell_pos,p.xp,p.xhi,p.cpos,ht,p.match_scale,p.rs_level,hl,?_,?_,hz⟩
  · refine (mul_le_mul p.t_bounds.2 p.gcd_hi (Nat.cast_nonneg _) ?_).trans ?_
    · exact mul_nonneg (by positivity) (pow_nonneg p.wzero _)
    · rw [mul_assoc,← pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ p.wone (by decide)) (by positivity)
  · exact_mod_cast hs

end Frame

end TDAP.Complete
end
