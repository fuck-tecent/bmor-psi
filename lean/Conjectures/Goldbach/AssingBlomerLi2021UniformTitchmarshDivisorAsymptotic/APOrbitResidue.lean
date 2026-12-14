import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APOrbitPoint

/-! Lift a fixed residue of the second modulus and identify its Fourier sum. -/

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


def strip (Q s c d m g e f j : ℕ) : Finset ℕ :=
  window (J c d*D d m e) s (fun l : ZMod (f*J c d) => l = j) (C s Q g)

def panel (x M N Q c n m g e f d s : ℕ) (a Δ : ℤ) (S r : ℝ) (i j : ℕ) :=
  subtotal (fun l : ZMod (f*J c d) => l = j) s (J c d) (D d m e) (C s Q g) (U Q g e) S r (F x N)
    i (alpha M Q g) (beta a n Q g) (a*Δ) (spin a g e d i j)

def row (M Q c n m g e f d s : ℕ) (a : ℤ) (S r : ℝ) (i j : ℕ) : ℂ :=
  ∑ t ∈ strip Q s c d m g e f j, ∑ z ∈ Icc 1 ⌊4*U Q g e⌋₊,
    if (z:ZMod (J c d)) = i ∧ z.Coprime t then
      weighted M Q S r a n m (g*(e*z)) (g*(t/s)) else 0

def rect (x M N Q c n m g e d s : ℕ) (a Δ : ℤ) (S r : ℝ) (i j t z : ℕ) : ℂ :=
  if (z:ZMod (J c d)) = i ∧ z.Coprime t then
    ∑ h ∈ live (F x N), wavelet M Q n d m e g s a Δ S r (spin a g e d i j) h t z
  else 0

theorem panel_eq (x M N Q c n m g e f d s : ℕ) (a Δ : ℤ) (S r : ℝ) (i j : ℕ) :
    panel x M N Q c n m g e f d s a Δ S r i j =
    ∑ t ∈ strip Q s c d m g e f j, ∑ z ∈ Icc 1 ⌊4*U Q g e⌋₊,
      rect x M N Q c n m g e d s a Δ S r i j t z := by
  unfold panel subtotal strip
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  simp only [piece,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  by_cases hc : (z:ZMod (J c d)) = i ∧ z.Coprime t
  · rw [rect,ite_eq_left hc]
    exact sum_congr rfl fun h _ => by rw [ite_eq_left hc,wavelet]
  · simp only [rect,hc,ite_false,mul_zero,sum_const_zero]

theorem mem_strip {j t : ℕ} : t ∈ strip Q s c d m g e f j ↔
    t ∈ Icc 1 ⌊3*C s Q g⌋₊ ∧ s ∣ t ∧ (J c d*D d m e).Coprime t ∧
      (t:ZMod (f*J c d)) = j := by
  have hw (A : ZMod (f*J c d) → Prop) :
      t ∈ window (J c d*D d m e) s A (C s Q g) ↔ t ∈ Icc 1 ⌊3*C s Q g⌋₊ ∧
      s ∣ t ∧ (J c d*D d m e).Coprime t ∧ A t := by rw [window,mem_filter]
  exact hw (fun l => l = j)

theorem strip_class {j t : ℕ} (ht : t ∈ strip Q s c d m g e f j) :
    t ≡ j [MOD J c d] :=
  ((ZMod.natCast_eq_natCast_iff _ _ _).mp (mem_strip.mp ht).2.2.2).of_dvd (dvd_mul_left _ _)

variable (p : Frame x M N Q c a n m g e f d s Δ)
include p


theorem members {i j t z : ℕ} (hn : n.Coprime g) (hm : m.Coprime g) (he : n.Coprime e)
    (hi : i.Coprime d)
    (ht : t ∈ strip Q s c d m g e f j)
    (hz : (z:ZMod (J c d)) = i ∧ z.Coprime t) :
    0 < t/s ∧ n.Coprime (g*(e*z)) ∧ m.Coprime (g*(t/s)) ∧ (e*z).Coprime (t/s) ∧
      d.Coprime (t/s) := by
  obtain ⟨th,hst,htc,_⟩ := mem_strip.mp ht
  have hzz := (ZMod.natCast_eq_natCast_iff _ _ _).mp hz.1
  have hc : z.Coprime d := by
    rw [Nat.coprime_iff_gcd_eq_one,(hzz.of_dvd (dvd_mul_left d c)).gcd_eq]
    exact hi
  have hy := Nat.div_dvd_of_dvd hst
  have hcz : n.Coprime z := by
    rw [p.split]
    exact hc.symm.mul_left (hz.2.of_dvd_right hst).symm
  have hh : (d*(m*e)).Coprime (t/s) := htc.coprime_mul_left.of_dvd_right hy
  exact ⟨Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp th).1 hst) p.pos.2.2.2,
    hn.mul_right (he.mul_right hcz),hm.mul_right hh.coprime_mul_left.coprime_mul_right,
    hh.coprime_mul_left.coprime_mul_left.mul_left (hz.2.of_dvd_right hy),
    hh.coprime_mul_right⟩

omit p in
theorem residual : ∀ᶠ x : ℕ in atTop, ∀ {M N Q c n m g e f d s : ℕ} {a Δ : ℤ},
    Frame x M N Q c a n m g e f d s Δ →
    ∀ {S r : ℝ}, 0 < S → r ≤ 2 → ∀ {i j : ℕ}, n.Coprime g → m.Coprime g →
    n.Coprime e → i.Coprime d →
    ‖row M Q c n m g e f d s a S r i j -
      gain M Q g * panel x M N Q c n m g e f d s a Δ S r i j‖ ≤
      (3*C s Q g)*(4*U Q g e)*(1/(x:ℝ)^22) := by
  filter_upwards [point] with x hx
  intro M N Q c n m g e f d s a Δ p S r hs hr i j hn hm he hi
  rw [row,panel_eq,mul_sum]
  simp_rw [mul_sum]
  refine (norm_grid _ _ _ _ (D:=1/(x:ℝ)^22) ?_).trans ?_
  · intro t ht z hz
    unfold rect
    split
    · rename_i h
      obtain ⟨hy,hn',hm',hzy,hdy⟩ := p.members hn hm he hi ht h
      have eq := Nat.mul_div_cancel' (mem_strip.mp ht).2.1
      have pr := hx p hs hr (mem_Icc.mp hz).1 hy ((ZMod.natCast_eq_natCast_iff _ _ _).mp h.1)
        (show s * (t / s) ≡ j [MOD J c d] by rw [eq]; exact strip_class ht) hn' hm' hzy hdy
      rw [eq] at pr
      exact pr
    · rw [mul_zero,sub_zero,norm_zero]; positivity
  · have hv : ((Icc 1 ⌊4*U Q g e⌋₊).card:ℝ) ≤ 4*U Q g e := by
      rw [Nat.card_Icc,Nat.add_sub_cancel]
      exact Nat.floor_le (mul_nonneg (by norm_num) p.upos.le)
    have hc : ((strip Q s c d m g e f j).card:ℝ) ≤ 3*C s Q g := win_card _ _ _ p.cpos
    have := p.cpos
    gcongr

end Frame

end TDAP.Complete
end
