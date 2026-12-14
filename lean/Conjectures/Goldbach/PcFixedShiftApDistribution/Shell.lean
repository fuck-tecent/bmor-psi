import Conjectures.Goldbach.PcFixedShiftApDistribution.Band

noncomputable section
open Finset ArithmeticFunction
open PCMom PCFourier
open scoped Classical ComplexConjugate
namespace PCDist

variable {b X D H Y k L : ℕ} {U C : ℝ} {m : ℕ → ℕ}

def major (b Y H : ℕ) (m : ℕ → ℕ) (c : Centers U Y) (j : ℕ) :=
  A b m H (grid Y j) * tauWeight (c j).r * arcWt b Y j (c j).r (c j).t

def cost (b H k : ℕ) (C : ℝ) := ((H:ℝ)+1) * (C * ((b:ℝ)^2 * saving b k))

theorem band_sum (s : Scale b X D U) (he : X = b*b^H) (hm : Valid b m H)
    (hL : rho b ^ L ≤ ((b:ℝ)^4)⁻¹) (hk : 0 < k) (hH : 5 * (L*k*k) ≤ H)
    (hc : 1 ≤ C) (hC : TauBound C)
    (c : Centers U (b^H)) (w : Finset ℕ)
    (hw : ∀ j ∈ w, j < b^H)
    (ha : ∀ j ∈ w, 1 < (c j).r ∧ (c j).r.Coprime b)
    (hd : ∀ i ∈ w, ∀ j ∈ w, |diff (b^H) i (c i) - diff (b^H) j (c j)| < 1) :
    ∑ j ∈ w, A b m H (grid (b^H) j) * tauWeight (c j).r ≤ cost b H k C := by
  let f := fun j => Nat.log b (c j).r
  have hf (j : ℕ) (_hj : j ∈ w) : f j ∈ range (H+1) := by
    have h := band_depth s he (c j) rfl
    rw [mem_range]
    unfold f
    omega
  rw [← sum_fiberwise_of_maps_to hf]
  calc
    _ ≤ ∑ _n ∈ range (H+1), C * ((b:ℝ)^2 * saving b k) := by
      refine sum_le_sum fun n _ => band s he hm hL hk hH hc hC c _
        (fun j hj => hw j (mem_filter.mp hj).1) (fun j hj => ha j (mem_filter.mp hj).1)
        (fun _ hj => (mem_filter.mp hj).2) ?_
      exact fun i hi j hj => hd i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
    _ = _ := by simp [cost]

theorem sign_sum (s : Scale b X D U) (he : X = b*b^H) (hm : Valid b m H)
    (hL : rho b ^ L ≤ ((b:ℝ)^4)⁻¹) (hk : 0 < k) (hH : 5 * (L*k*k) ≤ H)
    (hc : 1 ≤ C) (hC : TauBound C)
    (c : Centers U (b^H)) (w : Finset ℕ)
    (hw : ∀ j ∈ w, j < b^H)
    (ha : ∀ j ∈ w, 1 < (c j).r ∧ (c j).r.Coprime b)
    (hs : ∀ i ∈ w, ∀ j ∈ w, |diff (b^H) i (c i) - diff (b^H) j (c j)| =
        abs (|diff (b^H) i (c i)| - |diff (b^H) j (c j)|)) :
    ∑ j ∈ w, major b (b^H) H m c j ≤ cost b H k C * harm (b^H) := by
  let f := fun j => diff (b^H) j (c j)
  let g := fun j => ⌊|f j|⌋₊ + 1
  have hu (j : ℕ) : (g j:ℝ) ≤ 1 + |f j| ∧ |f j| < g j := by
    dsimp [g]
    push_cast
    exact ⟨by linarith [Nat.floor_le (abs_nonneg (f j))],Nat.lt_floor_add_one _⟩
  have hf (j : ℕ) (_hj : j ∈ w) : g j ∈ Icc 1 (b^H) := by
    have hj : |f j| < ↑(b^H : ℕ) := diff_bound s (pow_pos s.bp H) j (c j)
    exact mem_Icc.mpr ⟨Nat.succ_pos _,(Nat.floor_lt (abs_nonneg _)).mpr hj⟩
  rw [← sum_fiberwise_of_maps_to hf,harm,mul_sum]
  refine sum_le_sum fun i hi => ?_
  let t := w.filter (fun j => g j = i)
  have hw' (j : ℕ) (hj : j ∈ t) := hw j (mem_filter.mp hj).1
  have ha' (j : ℕ) (hj : j ∈ t) := ha j (mem_filter.mp hj).1
  have hu' (j : ℕ) (hj : j ∈ t) : (i:ℝ) ≤ 1 + |f j| ∧ |f j| < i := by
    rw [← (mem_filter.mp hj).2]
    exact hu j
  have hd (j : ℕ) (hj : j ∈ t) (l : ℕ) (hl : l ∈ t) :
      |diff (b^H) j (c j) - diff (b^H) l (c l)| < 1 := by
    rw [hs j (mem_filter.mp hj).1 l (mem_filter.mp hl).1]
    change abs (|f j| - |f l|) < 1
    rw [abs_lt]
    constructor <;> linarith [hu' j hj,hu' l hl]
  have h := band_sum s he hm hL hk hH hc hC c t hw' ha' hd
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun j hj => ?_
  rw [major,arcWt,ite_eq_left (ha' j hj)]
  have hpos : 0 < i := (mem_Icc.mp hi).1
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (hu' j hj).1)
    (mul_nonneg (A_nn _ _ _ _) (tau_nn _))

theorem major_sum (s : Scale b X D U) (he : X = b*b^H) (hm : Valid b m H)
    (hL : rho b ^ L ≤ ((b:ℝ)^4)⁻¹) (hk : 0 < k) (hH : 5 * (L*k*k) ≤ H)
    (hc : 1 ≤ C) (hC : TauBound C)
    (c : Centers U (b^H)) (w : Finset ℕ) (hw : ∀ j ∈ w, j < b^H) :
    ∑ j ∈ w, major b (b^H) H m c j ≤ 2 * (cost b H k C * harm (b^H)) := by
  let a := fun j => 1 < (c j).r ∧ (c j).r.Coprime b
  let p := fun j => 0 ≤ diff (b^H) j (c j)
  have heq : ∑ j ∈ w, major b (b^H) H m c j =
      ∑ j ∈ w.filter a, major b (b^H) H m c j := by
    symm
    refine sum_subset (filter_subset _ _) fun j hj h => ?_
    have hn : ¬ a j := fun h1 => h (mem_filter.mpr ⟨hj,h1⟩)
    rw [major,arcWt,ite_eq_right hn,mul_zero]
  rw [heq,← sum_filter_add_sum_filter_not _ p,two_mul]
  apply add_le_add
  · refine sign_sum s he hm hL hk hH hc hC c ((w.filter a).filter p)
      (fun j hj => hw j (mem_filter.mp (mem_filter.mp hj).1).1)
      (fun j hj => (mem_filter.mp (mem_filter.mp hj).1).2) ?_
    intro i hi j hj
    rw [abs_of_nonneg (show 0 ≤ diff _ i (c i) from (mem_filter.mp hi).2),
      abs_of_nonneg (show 0 ≤ diff _ j (c j) from (mem_filter.mp hj).2)]
  · refine sign_sum s he hm hL hk hH hc hC c ((w.filter a).filter (fun j => ¬ p j))
      (fun j hj => hw j (mem_filter.mp (mem_filter.mp hj).1).1)
      (fun j hj => (mem_filter.mp (mem_filter.mp hj).1).2) ?_
    intro i hi j hj
    rw [abs_of_neg (show diff _ i (c i) < 0 from not_le.mp (mem_filter.mp hi).2),
      abs_of_neg (show diff _ j (c j) < 0 from not_le.mp (mem_filter.mp hj).2),
      neg_sub_neg,abs_sub_comm]

end PCDist
