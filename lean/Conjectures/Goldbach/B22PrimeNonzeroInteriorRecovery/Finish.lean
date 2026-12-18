import Conjectures.Goldbach.B22PrimeNonzeroInteriorRecovery.Growth
import Conjectures.Goldbach.B22PrimeNonzeroInteriorRecovery.Coeff
namespace GBNZ
noncomputable section
open Finset Filter
open scoped Classical Topology

def original (n x y : ℕ) : ℂ := if interiorCut n x y then physicalCoefficient n x y else 0
def model (n x y : ℕ) : ℂ := if logInteriorCut n x y then
  (if twicePrime n ∧ x + y ≠ n then coeff n x y else physicalCoefficient n x y) else 0
def modelSum (n : ℕ) := ∑ x ∈ Icc 1 n, ∑ y ∈ Icc 1 n,
  model n x y * I n ((x:ℤ)+y-n)

lemma model_prime {n : ℕ} (hp : twicePrime n) :
    modelSum n = totalValue n (fun x y => logInteriorCut n x y ∧ x+y = n) + independent n := by
  rw [independent_eq,modelSum,totalValue, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : logInteriorCut n x y <;> by_cases he : x+y=n <;>
    simp [model,h,he,hp,choose]

lemma model_other {n : ℕ} (hp : ¬twicePrime n) :
    modelSum n = totalValue n (logInteriorCut n) := by
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp [model,choose,hp,ite_mul]

lemma same {n x y : ℕ} (hx : x ∈ Icc 1 n) (hy : y ∈ Icc 1 n)
    (hl : floorLow n ≤ logCutoff n) (hb : ¬bad n x y) :
    original n x y = model n x y := by
  by_cases hi : interiorCut n x y
  · have ho : logInteriorCut n x y := Classical.byContradiction fun h => hb (cut_bad hx hy hl hi h)
    rw [original,ite_eq_left hi,model,ite_eq_left ho]
    split
    · rename_i h
      exact agree (fun ha => hb ⟨h.2,Or.inr ha⟩)
    · rfl
  · have ho : ¬logInteriorCut n x y := fun h => hi h.1.1.1
    simp [original,model,hi,ho]

lemma diff_le (n x y : ℕ) :
    ‖original n x y - model n x y‖ ≤ 2 * envelope n x y := by
  have hp : ‖physicalCoefficient n x y‖ ≤ envelope n x y := coeff_le n x y pairWeight pair_le
  have hi : ‖coeff n x y‖ ≤ envelope n x y := coeff_le n x y indepPair indep_le
  rw [two_mul]
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · unfold original
    split
    · exact hp
    · rw [norm_zero]; exact env_nn ..
  · unfold model
    split_ifs
    · exact hi
    · exact hp
    · rw [norm_zero]; exact env_nn ..

lemma term_le {n x y : ℕ} (hn : 1 ≤ n) (hs : 2*shortUpper n*height n<n)
    (hl : floorLow n ≤ logCutoff n) (hx : x ∈ Icc 1 n) (hy : y ∈ Icc 1 n) :
    ‖(original n x y - model n x y) * I n ((x:ℤ)+y-n)‖ ≤
      2 * scale n * logBudget n ^ 2 * ((T x ^ 6 + T y ^ 6) * row n x y) := by
  by_cases hb : bad n x y
  · have h : (x:ℤ)+y-n ≠ 0 := by have := hb.1; omega
    rw [norm_mul,row,ite_eq_left hb]
    refine (mul_le_mul (diff_le n x y) (kernel_bound hn hs _ h) (norm_nonneg _)
      (mul_nonneg (by norm_num) (env_nn ..))).trans_eq ?_
    unfold envelope delta
    ring
  · simp [same hx hy hl hb,row,hb]

lemma sum_bound {n : ℕ} (hr : ∀ x ∈ Icc 1 n, ∑ y ∈ Icc 1 n, row n x y ≤ budget n) :
    (∑ x ∈ Icc 1 n, ∑ y ∈ Icc 1 n, (T x ^ 6 + T y ^ 6) * row n x y) ≤
      2 * ((n:ℝ) * logBudget n ^ 64) * budget n := by
  have h : (∑ x ∈ Icc 1 n, ∑ y ∈ Icc 1 n, T x ^ 6 * row n x y) ≤
      (n:ℝ) * logBudget n ^ 64 * budget n := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (moment (le_refl n) 6) (bn n))
    rw [sum_mul]
    refine sum_le_sum fun x hx => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hr x hx) (by positivity)
  simp_rw [add_mul, sum_add_distrib]
  rw [mul_assoc (2:ℝ),two_mul]
  apply add_le_add h
  rw [sum_comm]
  refine le_trans (le_of_eq ?_) h
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [row_symm n y x]

lemma diff_budget {n : ℕ} (hn : 1 ≤ n) (hs : 2*shortUpper n*height n<n)
    (hl : logBudget n ^ 262 ≤ V n) (hv : ∀ j ∈ Icc 1 n, T j ≤ V n) :
    ‖totalValue n (interiorCut n) - modelSum n‖ ≤ 57344 / logBudget n * n := by
  obtain ⟨hc,he⟩ := scalar_bounds hn hl
  have hr (x : ℕ) (hx : x ∈ Icc 1 n) := (row_sum hn hx hv (Z_le hn)).trans he
  have hnn := scale_nn n
  refine le_trans ?_ (final_budget hn)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_bound hr) (by positivity))
  rw [totalValue,modelSum,← sum_sub_distrib,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun x hx => ?_)
  rw [← sum_sub_distrib,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun y hy => ?_)
  have h := term_le hn hs hc hx hy
  rw [sub_mul,original,ite_mul,zero_mul] at h
  exact h

lemma recovery : exactTask → nonzeroTask → otherTask → parentTask := by
  intro hzero hnon hother e he
  have he' : 0 < e/3 := by positivity
  obtain ⟨X,hX⟩ := hzero (e/3) he'
  obtain ⟨Y,hY⟩ := hnon (e/3) he'
  obtain ⟨Z,hZ⟩ := hother (e/3) he'
  obtain ⟨N,hN⟩ := eventually_atTop.1 (show ∀ᶠ n : ℕ in atTop,
      ‖totalValue n (interiorCut n) - modelSum n‖ ≤ e/3 * n from by
    filter_upwards [eventually_ge_atTop (1:ℕ),wide_arcs_eventually_disjoint, log_bound,
      V_bound,logs_grow.eventually (eventually_ge_atTop (57344/(e/3)))] with n hn hs hl hv h
    refine (diff_budget hn hs hl hv).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    rw [div_le_iff₀ (lp n),mul_comm,← div_le_iff₀ he']
    unfold logBudget
    linarith only [h])
  refine ⟨max (max X Y) (max Z N),?_⟩
  intro k n hk hn
  obtain ⟨hxy,hzn⟩ := max_le_iff.mp hk
  obtain ⟨hx,hy⟩ := max_le_iff.mp hxy
  obtain ⟨hz,hN'⟩ := max_le_iff.mp hzn
  have hg := hN n (hN'.trans (mem_Icc.mp (mem_filter.mp (mem_filter.mp hn).1).1).1)
  have hb : ‖modelSum n‖ ≤ e/3 * n + e/3 * n := by
    by_cases hp : twicePrime n
    · rw [model_prime hp]
      have ha := hX k n hx hn
      have hd := hY k n hy hn
      simp only [choose,ite_eq_left hp] at ha hd
      exact (norm_add_le _ _).trans (add_le_add ha hd)
    · rw [model_other hp]
      have ha := hZ k n hz hn
      simp only [choose,ite_eq_right hp] at ha
      exact ha.trans (le_add_of_nonneg_right (by positivity))
  exact (norm_le_norm_sub_add (totalValue n (interiorCut n)) (modelSum n)).trans
    ((add_le_add hg hb).trans_eq (by ring))
end
end GBNZ
