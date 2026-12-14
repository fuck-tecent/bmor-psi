import Conjectures.Goldbach.PcFixedShiftApDistribution.Minor

noncomputable section
open Finset ArithmeticFunction
open PCMom PCFourier
open scoped Classical ComplexConjugate
namespace PCDist

variable {b X D H k L u : ℕ} {U C V : ℝ} {m : ℕ → ℕ} {a : ℤ}

theorem arc_sum (s : Scale b X D U) (he : X = b*b^H) (hm : Valid b m H)
    (hL : rho b ^ L ≤ ((b:ℝ)^4)⁻¹) (hk : 0 < k) (hH : 5 * (L*k*k) ≤ H)
    (hv : 1 ≤ V) (hV : TauBound V)
    (c : Centers U (b^H)) (w : Finset ℕ) (hw : ∀ j ∈ w, j < b^H) :
    ∑ j ∈ w, A b m H (grid (b^H) j) * arc b X (b^H) j (c j).r (c j).t ≤
      480 * V * (b:ℝ)^2 * X * logs X ^ 5 * saving b k := by
  have hl := zero_le_one.trans (one_le_logs s.ten)
  have hv' := zero_le_one.trans hv
  have hs := save_pos s k
  have h1 := length_le s he
  have h2 := harm_logs s.ten (grid_le s he)
  have h3 : cost b H k V * harm (b^H) ≤
      logs X * (V * ((b:ℝ)^2 * saving b k)) * (2 * logs X) :=
    mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity)) h2
      (harm_nonneg _) (by positivity)
  calc
    _ = 120 * logs X ^ 3 * X * ∑ j ∈ w, major b (b^H) H m c j := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      unfold arc major tauWeight
      ring
    _ ≤ 120 * logs X ^ 3 * X *
        (2 * (logs X * (V * ((b:ℝ)^2 * saving b k)) * (2 * logs X))) := by
      exact mul_le_mul_of_nonneg_left
        ((major_sum s he hm hL hk hH hv hV c w hw).trans
          (mul_le_mul_of_nonneg_left h3 (by norm_num))) (by positivity)
    _ = _ := by ring

def totalC (b : ℕ) (C V : ℝ) := 2*(62+3*C) + 480 * V * (b:ℝ)^2

namespace Packet

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
theorem total (P : Packet b D u a) (s : Scale b X D U)
    (hc : 0 < C) (h : Usable C) (he : X = b*b^H) (hm : Valid b m H)
    (hL : rho b ^ L ≤ ((b:ℝ)^4)⁻¹) (hk : 0 < k) (hH : 5 * (L*k*k) ≤ H)
    (hkh : 175*k ≤ H+1) (hv : 1 ≤ V) (hV : TauBound V) :
    ‖four X P.f 0 - X * P.mean‖ +
      ∑ j ∈ (range (b^H)).erase 0,
        A b m H (grid (b^H) j) * ‖four X P.f ((j:ℝ)/X)‖ ≤
      totalC b C V * X * logs X ^ 5 * saving b k := by
  let w := (range (b^H)).erase 0
  let c : Centers U (b^H) := fun j => Classical.choice (center_exists s (grid (b^H) j))
  have hw (j : ℕ) (hj : j ∈ w) : j < b^H := mem_range.mp (mem_erase.mp hj).2
  have h0 := (P.zero s hc h).trans (err_rate s hc he hkh)
  have h1 := P.minor s hc he hkh hm w (erase_subset _ _)
  have h2 := arc_sum s he hm hL hk hH hv hV c w hw
  have h3 (j : ℕ) (hj : j ∈ w) :
      ‖four X P.f ((j:ℝ)/X)‖ ≤
        P.clip X U C j + arc b X (b^H) j (c j).r (c j).t := by
    have hp : 0 < j := Nat.pos_of_ne_zero (mem_erase.mp hj).1
    rw [clip,← min_add_add_right]
    apply le_min
    · refine le_add_of_nonneg_right ?_
      have hl := zero_le_one.trans (one_le_logs s.ten)
      have := arcWt_nn b (b^H) j (c j).r (c j).t
      unfold arc
      positivity
    · exact P.nonzero s hc h he hp (hw j hj) (c j)
  have hs := sum_le_sum (s := w) fun j hj =>
    mul_le_mul_of_nonneg_left (h3 j hj) (A_nn b m H (grid (b^H) j))
  simp only [mul_add,sum_add_distrib] at hs
  refine (add_le_add h0 (hs.trans (add_le_add h1 h2))).trans_eq ?_
  unfold totalC
  ring

end Packet
end PCDist
