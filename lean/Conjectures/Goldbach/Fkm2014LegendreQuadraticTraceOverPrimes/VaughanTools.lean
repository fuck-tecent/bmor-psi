import Mathlib

/- Gram inequality, cutoff weights and logarithm budgets adapted from team109. -/

namespace Fkm2014.FM
open Finset
lemma bounded_gram (X Y : Finset ℕ) (α β : ℕ → ℂ) (f : ℕ → ℕ → ℂ)
    (ha : ∀ m, ‖α m‖ ≤ 1) (hb : ∀ n, ‖β n‖ ≤ 1) :
    ‖∑ m ∈ X, ∑ n ∈ Y, α m * β n * f m n‖ ^ 2 ≤
      (X.card : ℝ) * ∑ i ∈ Y, ∑ j ∈ Y,
        ‖∑ m ∈ X, f m i * (starRingEnd ℂ) (f m j)‖ := by
  classical
  let row m := ∑ n ∈ Y, β n * f m n
  have he : (∑ i ∈ Y, ∑ j ∈ Y, β i * (starRingEnd ℂ) (β j) *
        ∑ m ∈ X, f m i * (starRingEnd ℂ) (f m j)) =
      ((∑ m ∈ X, ‖row m‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs => enter [2, j]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro m _
    rw [← Complex.ofReal_pow, Complex.sq_norm, ← Complex.mul_conj]
    simp only [row, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have he' : (∑ m ∈ X, ‖row m‖ ^ 2) ≤ ∑ i ∈ Y, ∑ j ∈ Y, ‖∑ m ∈ X, f m i * (starRingEnd ℂ) (f m j)‖ := by
    have ht := norm_sum_le Y (fun i => ∑ j ∈ Y, β i * (starRingEnd ℂ) (β j) * ∑ m ∈ X, f m i * (starRingEnd ℂ) (f m j))
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _))] at ht
    refine ht.trans (Finset.sum_le_sum (fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => ?_))))
    rw [norm_mul, norm_mul, Complex.norm_conj]
    exact mul_le_of_le_one_left (norm_nonneg _) ((mul_le_of_le_one_right (norm_nonneg _) (hb j)).trans (hb i))
  have hL : (∑ m ∈ X, ∑ n ∈ Y, α m * β n * f m n) = ∑ m ∈ X, α m * row m := by
    simp only [row, Finset.mul_sum, mul_assoc]
  rw [hL]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul]
  apply (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
  apply mul_le_mul _ he' (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
  simpa using Finset.sum_le_sum (s := X) (fun m _ => (pow_le_one₀ (norm_nonneg _) (ha m) : ‖α m‖ ^ 2 ≤ 1))

lemma restricted_bound (S T I J : Finset ℕ) (hI : I ⊆ S) (hJ : J ⊆ T)
    (k : ℕ → ℕ → ℂ) (F G : ℕ → ℂ) (A B W : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hf : ∀ i ∈ I, ‖F i‖ ≤ A) (hg : ∀ j ∈ J, ‖G j‖ ≤ B)
    (h : ∀ α β : ℕ → ℂ, (∀ i, ‖α i‖ ≤ 1) → (∀ j, ‖β j‖ ≤ 1) →
      ‖∑ i ∈ S, ∑ j ∈ T, α i*β j*k i j‖ ≤ W) :
    ‖∑ i ∈ I, ∑ j ∈ J, F i*G j*k i j‖ ≤ A*B*W := by
  classical
  let f i := if i ∈ I then F i/(A:ℂ) else 0
  let g j := if j ∈ J then G j/(B:ℂ) else 0
  have weight (H : Finset ℕ) (w : ℕ → ℂ) (C : ℝ) (hc : 0<C) (hh : ∀ i ∈ H, ‖w i‖ ≤ C) (i) :
      ‖(if i ∈ H then w i/(C:ℂ) else 0)‖ ≤ 1 := by
    by_cases hi : i ∈ H
    · rw [ite_eq_left hi,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc]
      exact (div_le_one hc).2 (hh i hi)
    · simp [hi]
  have hh := h f g (weight I F A hA hf) (weight J G B hB hg)
  have H :
      (∑ i ∈ I, ∑ j ∈ J, F i*G j*k i j) =
      (A:ℂ)*(B:ℂ)*(∑ i ∈ S, ∑ j ∈ T, f i*g j*k i j) := by
    rw [← sum_subset hI (f := fun i => ∑ j ∈ T, f i*g j*k i j) (by
      intro i hi hn; simp [f,hn]), mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [← sum_subset hJ (f := fun j => f i*g j*k i j) (by intro j hj hn; simp [g,hn]),mul_sum]
    apply sum_congr rfl
    intro j hj
    simp only [f,g,ite_eq_left hi,ite_eq_left hj]
    field_simp [Complex.ofReal_ne_zero.mpr hA.ne',Complex.ofReal_ne_zero.mpr hB.ne']
  rw [H,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hA,abs_of_pos hB]
  exact mul_le_mul_of_nonneg_left hh (by positivity)
end Fkm2014.FM
namespace Fkm2014.FM
open Real
lemma log_budget {δ : ℝ} (hd : 0<δ) : ∃ K : ℝ, 1 ≤ K ∧
    ∀ p X : ℕ, 1 ≤ X → X ≤ p →
     Real.log X ≤ K*(p:ℝ)^δ ∧
     1+Real.log X / Real.log 2 ≤ K*(p:ℝ)^δ ∧
     3+2*Real.log ((X+1:ℕ):ℝ) ≤ K*(p:ℝ)^δ := by
  let k := 1/δ
  let b := 1+k/Real.log 2
  let c := 3+2*(Real.log 2+k)
  let K := max 1 (max k (max b c))
  refine ⟨K,le_max_left ..,?_⟩
  intro p X hX hXp
  let Y := (p:ℝ)^δ
  have hp : 1 ≤ (p:ℝ) := by exact_mod_cast hX.trans hXp
  have hx : 0 < (X:ℝ) := by exact_mod_cast hX
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hY : 1 ≤ Y := Real.one_le_rpow hp hd.le
  have hl : Real.log X ≤ k*Y := by
    refine (Real.log_le_log hx (by exact_mod_cast hXp)).trans ((Real.log_le_rpow_div (Nat.cast_nonneg p) hd).trans_eq ?_)
    dsimp [k,Y]; ring
  have hj : Real.log ((X+1:ℕ):ℝ) ≤ Real.log 2 + Real.log X := by
    rw [← Real.log_mul (by norm_num) hx.ne']
    apply Real.log_le_log (by positivity)
    push_cast
    linarith [show (1:ℝ) ≤ X by exact_mod_cast hX]
  have compare {z : ℝ} (hz : z ≤ K) : z*Y ≤ K*Y := mul_le_mul_of_nonneg_right hz (by linarith)
  refine ⟨hl.trans (compare ((le_max_left ..).trans (le_max_right ..))),?_,?_⟩
  · apply le_trans _ (compare (((le_max_left b c).trans (le_max_right ..)).trans (le_max_right ..)))
    have ht := div_le_div_of_nonneg_right hl h2.le
    change 1+Real.log X/Real.log 2 ≤ (1+k/Real.log 2)*Y
    calc _ ≤ Y+(k*Y)/Real.log 2 := add_le_add hY ht
         _ = _ := by ring
  · apply le_trans _ (compare (((le_max_right b c).trans (le_max_right ..)).trans (le_max_right ..)))
    dsimp [c]
    nlinarith only [hj,hl,hY,mul_nonneg h2.le (sub_nonneg.mpr hY)]

noncomputable def level (p : ℕ) := max 2 ⌊(p:ℝ)^(1/8:ℝ)⌋₊

lemma level_bounds {p : ℕ} (hp : 3 ≤ p) :
    2 ≤ level p ∧ level p ≤ p ∧ (level p : ℝ) ≤ 2*(p:ℝ)^(1/8:ℝ) ∧ (p:ℝ)^(1/8:ℝ) ≤ 2*level p := by
  let Z := (p:ℝ)^(1/8:ℝ)
  have h1 : 1 ≤ (p:ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
  have hz : 1 ≤ Z := Real.one_le_rpow h1 (by norm_num)
  have hzp : Z ≤ (p:ℝ) := by dsimp [Z]; exact (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1/8:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
  have hf : (⌊Z⌋₊:ℝ) ≤ Z := Nat.floor_le (by linarith)
  have hf2 : Z < (⌊Z⌋₊:ℝ)+1 := Nat.lt_floor_add_one _
  have hU : 2 ≤ level p := le_max_left ..
  have hUf : ⌊Z⌋₊ ≤ level p := le_max_right ..
  refine ⟨hU,max_le (by omega) (by exact_mod_cast hf.trans hzp),?_,?_⟩
  · change ((max 2 ⌊Z⌋₊ : ℕ):ℝ) ≤ 2*Z
    rw [Nat.cast_max]
    exact max_le (by norm_num; linarith) (by linarith)
  · change Z ≤ 2*(level p:ℝ)
    have hh : (⌊Z⌋₊:ℝ) ≤ level p := by exact_mod_cast hUf
    have hh' : (2:ℝ) ≤ level p := by exact_mod_cast hU
    linarith
end Fkm2014.FM
