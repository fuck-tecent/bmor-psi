import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APOrbitData

/-! Uniform frequency and derivative bounds for a single residue packet. -/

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

private theorem packet_scale {w U J C n N c e : ℝ}
    (hw : 100 ≤ w) (hu : 0 < U) (hn : 0 ≤ n) (hn₁ : N ≤ 10*n) (hn₂ : n ≤ N)
    (hc : 1 ≤ c) (hc' : c ≤ w) (he : 1 ≤ e) (he' : e ≤ w)
    (hh : J*C = c*e*n*U) :
    w^11*(J*(3*C))/U ≤ N*w^14 ∧ N*U ≤ 10*(J*C) := by
  have hw₁ : 1 ≤ w := by linarith
  have hN : 0 ≤ N := hn.trans hn₂
  constructor
  · rw [div_le_iff₀ hu,show J*(3*C)=3*(J*C) by ring,hh]
    calc
      _ ≤ w^11*(w*(w*w*N*U)) := by gcongr; linarith
      _ = _ := by ring
  · rw [hh]
    calc
      _ ≤ 10*n*U := by gcongr
      _ = 10*(1*1*n*U) := by ring
      _ ≤ _ := by gcongr

private theorem first_scale {w Q x a h g n M N : ℝ}
    (hw : 100 ≤ w) (hq : 0 < Q) (hg : 0 ≤ g) (hg' : g ≤ w)
    (hm : 0 ≤ M) (hn : 0 < n) (hn₁ : N ≤ 10*n) (hN : 0 ≤ N)
    (hM : M*N ≤ x) (hQ : x ≤ Q^2*w^2) (ha : |a| ≤ x*w) (hh : |h| ≤ N*w^5) :
    2*|h*M*g/Q^2| ≤ w^11 ∧ 2*|h*a*g/(n*Q^2)| ≤ w^11 := by
  have hw₁ : 1 ≤ w := by linarith
  simp only [abs_div, abs_mul, abs_of_nonneg hm, abs_of_nonneg hg,
    abs_of_pos hn, abs_of_pos (by positivity : 0 < Q^2),mul_div_assoc']
  constructor
  · rw [div_le_iff₀ (by positivity)]
    calc
      _ ≤ w*(N*w^5*M*w) := by gcongr; linarith
      _ = M*N*w^7 := by ring
      _ ≤ Q^2*w^2*w^7 := mul_le_mul_of_nonneg_right (hM.trans hQ) (by positivity)
      _ = w^9*Q^2 := by ring
      _ ≤ _ := by gcongr; norm_num
  · rw [div_le_iff₀ (by positivity)]
    calc
      _ ≤ 2*(10*n*w^5*(Q^2*w^2*w)*w) := by
        have h₁ := hh.trans (mul_le_mul_of_nonneg_right hn₁ (by positivity))
        have h₂ := ha.trans (mul_le_mul_of_nonneg_right hQ (by positivity))
        gcongr
      _ = 20*w^9*(n*Q^2) := by ring
      _ ≤ w*w^9*(n*Q^2) := by gcongr; linarith
      _ = w^10*(n*Q^2) := by ring
      _ ≤ _ := by gcongr; norm_num

private theorem second_scale {w N J U C k : ℝ}
    (hw : 100 ≤ w) (hJ : 0 < J) (hU : 0 < U) (hC : 0 < C)
    (hk : |k| ≤ N*w^19) (hn : N*U ≤ 10*(J*C)) :
    3*|k*U/(J*C)| ≤ w^50 := by
  have hw₁ : 1 ≤ w := by linarith
  rw [abs_div,abs_mul,abs_of_pos hU,abs_of_pos (mul_pos hJ hC),← mul_div_assoc,
    div_le_iff₀ (by positivity)]
  calc
    _ ≤ 3*(N*w^19*U) := by gcongr
    _ = 3*(N*U)*w^19 := by ring
    _ ≤ 3*(10*(J*C))*w^19 := by gcongr
    _ = 30*w^19*(J*C) := by ring
    _ ≤ w*w^19*(J*C) := by gcongr; linarith
    _ = w^20*(J*C) := by ring
    _ ≤ _ := by gcongr; norm_num

variable (p : Frame x M N Q c a n m g e f d s Δ)
include p

theorem u_le : U Q g e ≤ Q := by
  exact div_le_self (Nat.cast_nonneg _) (one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast p.glo) (by exact_mod_cast p.elo))

theorem jc : (J c d:ℝ)*C s Q g = (c:ℝ)*e*n*U Q g e := by
  have hg := p.glo
  have he := p.elo
  rw [J,C,p.split,U]
  push_cast
  field_simp

theorem bounds : P x*((J c d:ℝ)*(3*C s Q g))/U Q g e ≤ (N:ℝ)*W x^14 ∧
    (N:ℝ) * U Q g e ≤ 10*((J c d:ℝ)*C s Q g) :=
  packet_scale p.tall p.upos (Nat.cast_nonneg _) (by exact_mod_cast p.nlo)
    (by exact_mod_cast p.nhi) (by exact_mod_cast p.clo) p.chi (by exact_mod_cast p.elo) p.ehi p.jc

theorem first {h : ℤ} (hh : h ∈ live (F x N)) :
    2*|alpha M Q g h| ≤ P x ∧ 2*|beta a n Q g h| ≤ P x := by
  have hf : 0 ≤ F x N := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg p.wzero _)
  exact first_scale p.tall (by exact_mod_cast p.qpos)
    (Nat.cast_nonneg _) p.ghi (Nat.cast_nonneg _) (by exact_mod_cast p.pos.1)
    (by exact_mod_cast p.nlo) (Nat.cast_nonneg _) (by exact_mod_cast p.box.hi) p.square_lo
    (by simpa using p.ahi) (small_mode hf (mem_erase.mp hh).2)

theorem second {k : ℤ} (hk : k ∈ modes (K x N)) :
    3*|freq (U Q g e) (C s Q g) (J c d) k| ≤ W x ^ 50 := by
  have hK : 0 ≤ K x N := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg p.wzero _)
  exact second_scale p.tall (by exact_mod_cast p.jpos) p.upos p.cpos
    (small_mode hK hk) p.bounds.2

end Frame

end TDAP.Complete
end
