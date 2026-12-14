import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APCrossEntryChar

/-! Split the first complete phase without inverting either short variable
at a common prime. The additive-character comparison and the CRT computation
adapt the Goldbach-Proofs module FixedEvenShortBilinearThreePrimeModuli,
TriPhaseCore (Apache-2.0). -/

noncomputable section
open Dwork.Tau.Mean.Geom Finset
open scoped Classical

namespace TDAP.Complete


def ch {q : ℕ} (u : ZMod q) : ℂ :=
  if h : q ≠ 0 then
    let _ : NeZero q := ⟨h⟩
    ZMod.stdAddChar u
  else 0

theorem ch_eq {q : ℕ} [NeZero q] (u : ZMod q) :
    ch u = ZMod.stdAddChar u := by
  rw [ch,dite_eq_left (NeZero.ne q)]

theorem ch_int {q : ℕ} [NeZero q] (h : ℤ) :
    ch (h : ZMod q) = expo ((h:ℝ)/q) := by
  rw [ch_eq,ZMod.stdAddChar_coe,expo]
  push_cast
  congr 1
  ring

theorem ch_norm {q : ℕ} [NeZero q] (u : ZMod q) : ‖ch u‖ = 1 := by
  rw [ch_eq,AddChar.norm_apply]

theorem expo_sum (x y : ℝ) : expo (x+y) = expo x * expo y := by
  simp only [expo, Complex.ofReal_add, mul_add, Complex.exp_add]

theorem phase_crt {p r : ℕ} [NeZero p] [NeZero r] (hc : p.Coprime r) (z : ℤ) :
    expo ((z:ℝ)/((p:ℝ)*r)) =
      ch ((z : ZMod r) * (p : ZMod r)⁻¹) *
      ch ((z : ZMod p) * (r : ZMod p)⁻¹) := by
  obtain ⟨a,b,hab⟩ := hc.isCoprime
  have ha : (a:ZMod r) = (p:ZMod r)⁻¹ := by
    have h := congrArg (fun k : ℤ => (k:ZMod r)) hab
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
      mul_zero, add_zero, Int.cast_one] at h
    rw [← one_mul ((p:ZMod r)⁻¹), ← h, mul_assoc, ZMod.coe_mul_inv_eq_one _ hc, mul_one]
  have hb : (b:ZMod p) = (r:ZMod p)⁻¹ := by
    have h := congrArg (fun k : ℤ => (k:ZMod p)) hab
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
      mul_zero, zero_add, Int.cast_one] at h
    rw [← one_mul ((r:ZMod p)⁻¹), ← h, mul_assoc, ZMod.coe_mul_inv_eq_one _ hc.symm, mul_one]
  rw [← ha, ← hb, ← Int.cast_mul, ← Int.cast_mul, ch_int, ch_int, ← expo_sum]
  have hbr : (a:ℝ)*p + (b:ℝ)*r = 1 := by exact_mod_cast hab
  have hp := NeZero.pos p
  have hr := NeZero.pos r
  push_cast
  congr 1
  field_simp
  linear_combination -z * hbr


variable {n n' d s g x y t : ℕ} {m a u v Δ : ℤ}

private theorem quotient (hg : 0 < g) (hΔ : (n:ℤ)-n' = g*Δ)
    (hu : m*n - a = g*x*u) (hv : m*n' - a = g*y*v) :
    (n':ℤ)*x*u = a*Δ + n*y*v := by
  apply mul_left_cancel₀ (show (g:ℤ) ≠ 0 by positivity)
  linear_combination -(n':ℤ) * hu + n * hv + a * hΔ

private theorem quotient_phase (h : ℤ) (hg : 0 < g) (hx : 0 < x)
    (hy : 0 < y) (hn : 0 < n) (hu : m*n - a = g*x*u) :
    expo ((h:ℝ)*m/((g:ℝ)*x*y)) =
      expo ((h:ℝ)*a/((g:ℝ)*x*y*n)) * expo (((h*u:ℤ):ℝ)/((n:ℝ)*y)) := by
  have h₁ : (m:ℝ)*n - a = (g:ℝ)*x*u := by exact_mod_cast hu
  rw [← expo_sum, Int.cast_mul]
  congr 1
  field_simp
  linear_combination h * h₁

theorem inv_pair {p q r : ℕ} (hp : p.Coprime r) (hq : q.Coprime r) :
    ((p*q:ℕ):ZMod r)⁻¹ = (p:ZMod r)⁻¹ * (q:ZMod r)⁻¹ := by
  apply ((ZMod.isUnit_iff_coprime _ _).mpr (hp.mul_left hq)).mul_left_cancel
  rw [ZMod.coe_mul_inv_eq_one _ (hp.mul_left hq),Nat.cast_mul,mul_mul_mul_comm,
    ZMod.coe_mul_inv_eq_one _ hp,ZMod.coe_mul_inv_eq_one _ hq,mul_one]

private theorem solve {a u : ℤ} {q r : ℕ} (h : q.Coprime r)
    (hc : (q : ZMod r) * (u:ZMod r) = a) :
    (u:ZMod r) = (a:ZMod r) * (q:ZMod r)⁻¹ := by
  rw [← hc, mul_right_comm, ZMod.coe_mul_inv_eq_one _ h, one_mul]

theorem phase (h : ℤ) (hg : 0 < g) (hx : 0 < x) (hy : 0 < y) (hn : 0 < n)
    (hΔ : (n:ℤ)-n' = g*Δ) (hd : n = d*s) (ht : t = s*y)
    (hdt : d.Coprime t) (hdx : (g*x).Coprime d) (hxt : (n'*x).Coprime t)
    (h₁ : ((g*x:ℕ):ℤ) ∣ m*n-a) (h₂ : ((g*y:ℕ):ℤ) ∣ m*n'-a) :
    expo ((h:ℝ)*m/((g:ℝ)*x*y)) =
      expo ((h:ℝ)*a/((g:ℝ)*x*y*n)) *
        (ch (((a*h*Δ:ℤ):ZMod t) * ((d*(n'*x):ℕ):ZMod t)⁻¹) *
         ch (((-(a*h):ℤ):ZMod d) * ((((g*x)*t:ℕ)):ZMod d)⁻¹)) := by
  have hd' : 0 < d*s := hd ▸ hn
  have hp : 0 < d := Nat.pos_of_mul_pos_right hd'
  have ht' : 0 < t := ht.symm ▸ Nat.mul_pos (Nat.pos_of_mul_pos_left hd') hy
  let id : NeZero d := ⟨hp.ne'⟩
  let it : NeZero t := ⟨ht'.ne'⟩
  obtain ⟨u,hu⟩ := h₁
  obtain ⟨v,hv⟩ := h₂
  rw [Nat.cast_mul] at hu hv
  have hq := quotient hg hΔ hu hv
  have h₃ : (n:ℤ)*y = (d:ℤ)*t := by rw [hd,ht]; push_cast; ring
  have hq' : ((n'*x:ℕ):ZMod t) * (u:ZMod t) = ((a*Δ:ℤ):ZMod t) := by
    rw [h₃] at hq
    have hh := congrArg (fun z : ℤ => (z:ZMod t)) hq
    simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_add, ZMod.natCast_self, mul_zero,
      zero_mul,add_zero,Nat.cast_mul] using hh
  have hr : ((g*x:ℕ):ZMod d) * (u:ZMod d) = ((-a:ℤ):ZMod d) := by
    have hh := congrArg (fun z : ℤ => (z:ZMod d)) hu.symm
    rw [hd] at hh
    simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_sub, Int.cast_neg, Nat.cast_mul,
      ZMod.natCast_self,zero_mul,mul_zero,zero_sub] using hh
  have hreal : (n:ℝ)*y = (d:ℝ)*t := by exact_mod_cast h₃
  rw [quotient_phase h hg hx hy hn hu,hreal,phase_crt hdt,
    inv_pair hdt hxt,inv_pair hdx hdt.symm]
  rw [Int.cast_mul h u,Int.cast_mul h u, solve hxt hq',solve hdx hr]
  push_cast
  congr 3 <;> ring

end TDAP.Complete
end
