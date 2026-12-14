import Conjectures.Goldbach.PcFixedShiftApDistribution.Total

noncomputable section
open Finset ArithmeticFunction
open KcOmegaVeryShortAsymptotic.Basic PCFourier
open scoped Classical ComplexConjugate
namespace PCDist

variable {b X Y D u x n : ℕ} {a : ℤ}

theorem short_ortho (hb : 0 < b) (hy : 0 < Y) (he : X = b*Y)
    (hx : x < X) (hn : n < X) (hc : Nat.ModEq b x n) :
    ∑ j ∈ range Y, ee ((j:ℝ)/X*n) * conj (ee ((j:ℝ)/X*x)) =
      if n = x then (Y:ℂ) else 0 := by
  obtain ⟨k,hk⟩ := Nat.modEq_iff_dvd.mp hc
  have hi : (Y:ℤ) ∣ k ↔ n = x := by
    constructor
    · rintro ⟨l,rfl⟩
      have h : Nat.ModEq X x n :=
        Nat.modEq_iff_dvd.mpr ⟨l,by rw [hk,he,Nat.cast_mul,mul_assoc]⟩
      exact (h.eq_of_lt_of_lt hx hn).symm
    · rintro rfl
      have h : k = 0 := (mul_eq_zero.mp (hk.symm.trans (sub_self _))).resolve_left (by omega)
      rw [h]
      exact dvd_zero _
  have hh := geom_ortho hy k
  simp only [hi] at hh
  refine Eq.trans (sum_congr rfl ?_) hh
  intro j _
  rw [conj_ee,← ee_add]
  congr 1
  rw [he,Nat.cast_mul]
  have hk' : (n:ℝ)-x = b*(k:ℝ) := by exact_mod_cast hk
  field_simp
  linear_combination (j:ℝ)*hk'

namespace Packet
variable (P : Packet b D u a)

theorem support (hc : ¬ Nat.ModEq b n u) : P.f n = 0 := by
  refine sum_eq_zero fun d hd => ?_
  rw [ap,ite_eq_right (fun h => hc ((P.spec d hd n).mp h).1),mul_zero]

theorem inversion (hb : 0 < b) (hy : 0 < Y) (he : X = b*Y) (hx : x < X)
    (hu : Nat.ModEq b x u) :
    ∑ j ∈ range Y, four X P.f ((j:ℝ)/X) * conj (ee ((j:ℝ)/X*x)) = (Y:ℂ) * P.f x := by
  simp only [four,sum_mul]
  rw [sum_comm]
  calc
    _ = ∑ n ∈ range X, (if n = x then (Y:ℂ) else 0) * P.f n := by
      apply sum_congr rfl
      intro n hn
      by_cases hc : Nat.ModEq b n u
      · rw [← short_ortho hb hy he hx (mem_range.mp hn) (hu.trans hc.symm),sum_mul]
        exact sum_congr rfl fun _ _ => by ring
      · simp [P.support hc]
    _ = _ := by simp [ite_mul,hx]

end Packet

variable {ι : Type} {B : Finset ι} {v : ι → ℕ}

def signal (B : Finset ι) (v : ι → ℕ) (X j : ℕ) :=
  ∑ x ∈ B, conj (ee ((j:ℝ)/X * v x))

theorem signal_zero (B : Finset ι) (v : ι → ℕ) (X : ℕ) : signal B v X 0 = B.card := by
  simp [signal,ee_zero]

namespace Packet
variable (P : Packet b D u a)

theorem on_box (hb : 0 < b) (hy : 0 < Y) (he : X = b*Y)
    (hx : ∀ x ∈ B, v x < X ∧ Nat.ModEq b (v x) u) :
    (Y:ℂ) * (∑ x ∈ B, P.f (v x)) =
      ∑ j ∈ range Y, signal B v X j * four X P.f ((j:ℝ)/X) := by
  rw [mul_sum]
  simp only [signal,sum_mul]
  conv => rhs; rw [sum_comm]
  refine sum_congr rfl fun x h => ?_
  rw [← P.inversion hb hy he (hx x h).1 (hx x h).2]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem box_eq (hb : 0 < b) (hy : 0 < Y) (he : X = b*Y)
    (hx : ∀ x ∈ B, v x < X ∧ Nat.ModEq b (v x) u) :
    (Y:ℂ) * ((∑ x ∈ B, P.f (v x)) - (b:ℂ) * B.card * P.mean) =
      (B.card:ℂ) * (four X P.f 0 - X * P.mean) +
        ∑ j ∈ (range Y).erase 0, signal B v X j * four X P.f ((j:ℝ)/X) := by
  rw [mul_sub,P.on_box hb hy he hx,← add_sum_erase _ _ (mem_range.mpr hy : 0 ∈ range Y),
    signal_zero,Nat.cast_zero,zero_div,
    show (X:ℂ) = b*(Y:ℂ) by exact_mod_cast he]
  ring

theorem box_norm {H k L : ℕ} {m : ℕ → ℕ} {U C V : ℝ}
    (s : Scale b X D U) (hc : 0 < C) (h : Usable C) (he : X = b*b^H) (hm : Valid b m H)
    (hL : rho b ^ L ≤ ((b:ℝ)^4)⁻¹) (hk : 0 < k) (hH : 5 * (L*k*k) ≤ H)
    (hkh : 175*k ≤ H+1) (hv : 1 ≤ V) (hV : TauBound V)
    (hx : ∀ x ∈ B, v x < X ∧ Nat.ModEq b (v x) u)
    (hz : ∀ j, ‖signal B v X j‖ ≤ (B.card:ℝ) * A b m H (grid (b^H) j)) :
    ‖(∑ x ∈ B, P.f (v x)) - (b:ℂ) * B.card * P.mean‖ ≤
      b * totalC b C V * B.card * (logs X ^ 5 * saving b k) := by
  have hy := pow_pos s.bp H
  have ht := mul_le_mul_of_nonneg_left (P.total s hc h he hm hL hk hH hkh hv hV)
    (Nat.cast_nonneg (α := ℝ) B.card)
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hy : (0:ℝ) < ↑(b^H : ℕ))
  rw [← Complex.norm_natCast,← norm_mul,P.box_eq s.bp hy he hx,Complex.norm_natCast]
  refine (norm_add_le _ _).trans (le_trans ?_ (ht.trans_eq ?_))
  · rw [norm_mul,Complex.norm_natCast,mul_add,mul_sum]
    refine add_le_add le_rfl ((norm_sum_le _ _).trans (sum_le_sum ?_))
    intro j _
    rw [norm_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hz j) (norm_nonneg _)
  · have he' : (X:ℝ) = b*↑(b^H : ℕ) := by exact_mod_cast he
    conv => lhs; arg 2; arg 1; arg 1; arg 2; rw [he']
    ring

end Packet
end PCDist
