import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.TaperDefs
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.CorrelationDefs
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauCubic
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauCRT

/-!
## Exact finite Fourier transforms at two distinct primes

The two frequencies of the bilinear phase separate by orthogonality.
For the third variable we group the two units of the ternary sum by
their product, leaving an ordinary Kloosterman sum.
-/

noncomputable section
namespace Dwork.FKM
open Finset Dwork.Tau

variable {p c : ℕ} [Fact p.Prime] [Fact c.Prime]

/-- The two additive frequencies, expressed in one cyclic group. -/
def glue (a : ZMod p) (b : ZMod c) : ZMod (p*c) :=
  c * (a.val : ZMod (p*c)) + p * b.val

def fstP (p c : ℕ) := ZMod.castHom (dvd_mul_right p c) (ZMod p)
def sndP (p c : ℕ) := ZMod.castHom (dvd_mul_left c p) (ZMod c)

omit [Fact c.Prime] in
@[simp] theorem fst_glue (a : ZMod p) (b : ZMod c) :
    fstP p c (glue a b) = c*a := by
  rw [glue, map_add, map_mul, map_mul, map_natCast, map_natCast, map_natCast, map_natCast,
    ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, add_zero]

omit [Fact p.Prime] in
@[simp] theorem snd_glue (a : ZMod p) (b : ZMod c) :
    sndP p c (glue a b) = p*b := by
  rw [glue, map_add, map_mul, map_mul, map_natCast, map_natCast, map_natCast, map_natCast,
    ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, zero_add]

theorem glue_phase (a : ZMod p) (b : ZMod c) (x : ZMod (p*c)) :
    phase (glue a b * x) = phase (a * fstP p c x) * phase (b * sndP p c x) := by
  rw [glue, add_mul, phase_add, mul_assoc, mul_assoc (p : ZMod (p*c)),
    phase_reduce, phase_reduce_left]
  unfold fstP sndP
  rw [map_mul, map_mul, map_natCast, map_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

theorem eq_of_projections (hc : p.Coprime c) {x y : ZMod (p*c)}
    (hp : fstP p c x = fstP p c y) (hq : sndP p c x = sndP p c y) : x = y := by
  apply (ZMod.chineseRemainder hc).injective
  obtain ⟨m,rfl⟩ : ∃ n : ℕ, (n : ZMod (p*c)) = x := ⟨x.val,ZMod.natCast_zmod_val x⟩
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, (n : ZMod (p*c)) = y := ⟨y.val,ZMod.natCast_zmod_val y⟩
  simp only [map_natCast] at hp hq ⊢
  exact Prod.ext hp hq

theorem glue_mul (hc : p.Coprime c) (a r : ZMod p) (b s : ZMod c)
    (h : (c:ZMod p)^2 * a * r = 1) (h' : (p:ZMod c)^2 * b * s = 1) :
    glue a b * glue r s = 1 := by
  apply eq_of_projections hc
  · rw [map_mul, map_one, fst_glue, fst_glue, ← h]
    ring
  · rw [map_mul, map_one, snd_glue, snd_glue, ← h']
    ring

theorem bilinear_atom {q : ℕ} [NeZero q] {A R : ZMod q}
    (h : A*R=1) (x y : ZMod q) :
    (∑ u : ZMod q, ∑ v : ZMod q, phase (x*u) * phase (y*v) * phase (-(R*(u*v)))) =
    q * phase (A*(x*y)) := by
  rw [sum_comm]
  have ha (v : ZMod q) :
      (∑ u : ZMod q, phase (x*u) * phase (y*v) * phase (-(R*(u*v)))) =
      (if A*x = v then (q:ℂ) * phase (A*(x*y)) else 0) := by
    have hz : x - R*v = 0 ↔ A*x = v := by
      constructor
      · intro e
        rw [sub_eq_zero.mp e, ← mul_assoc, h, one_mul]
      · intro e
        rw [← e, ← mul_assoc, mul_comm R A, h, one_mul, sub_self]
    have hw (u : ZMod q) :
        phase (x*u) * phase (y*v) * phase (-(R*(u*v))) =
        phase ((x - R*v)*u) * phase (y*v) := by
      rw [mul_right_comm, ← phase_add]
      congr 2
      ring
    simp_rw [hw]
    rw [← sum_mul, phase_orthog]
    simp only [hz]
    by_cases hv : A*x = v
    · rw [ite_eq_left hv, ite_eq_left hv, ← hv, show y*(A*x) = A*(x*y) by ring]
    · rw [ite_eq_right hv, ite_eq_right hv, zero_mul]
  simp_rw [ha]
  simp

theorem K3_by_product (z : ZMod p) :
    K3 z = ∑ t : (ZMod p)ˣ, kl (t:ZMod p) * phase (z/(t:ZMod p)) := by
  simp only [K3, K, kl, sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft x)]
  refine sum_congr rfl fun y _ => ?_
  simp only [Equiv.coe_mulLeft, ← phase_add, Units.val_mul, Units.val_inv_eq_inv_val,
    one_mul, div_eq_mul_inv]
  congr 1
  field_simp

end Dwork.FKM
