import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

theorem Conjectures.Erdos.BealWitt2DegreeAndContactMargin : ((∀ e : ℕ, 1 ≤ e →
  let j := (e + 4095) / 4096
  let d := e / j
  let r := e % j
  1 ≤ j ∧ e = j * d + r ∧ r < j ∧
  (4095 / 4096 : ℝ) * (e : ℝ) ≤ ((j * d : ℕ) : ℝ) ∧ min e 7 ≤ d) ∧
(∀ a b c : ℕ, 2 ≤ a → 2 ≤ b → 2 ≤ c →
  let σ := fun x y z : ℕ => 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)
  σ a b c < 1 → σ (min a 7) (min b 7) (min c 7) ≤ 41 / 42) ∧
(∀ p : ℕ, 1 ≤ p →
  let T : ℕ := 60000
  let R : ℕ := 20000
  let h : ℕ := 20040
  let M := Nat.choose (R + 2) 2
  ((Finset.range (R + 1)).sum fun m =>
    ((m : ℚ) + 1) * (((T : ℚ) - (m : ℚ)) * (p : ℚ) + 1)) =
      (M : ℚ) * ((p : ℚ) * ((T : ℚ) - 2 * (R : ℚ) / 3) + 1) ∧
  ∀ σ : ℚ, σ ≤ 41 / 42 →
    0 < (2440 / 63 : ℚ) * (p : ℚ) - 2 ∧
    (2440 / 63 : ℚ) * (p : ℚ) - 2 ≤
      (p : ℚ) * ((1 - σ) * (R : ℚ) / 3 - (3 * (h : ℚ) - (T : ℚ))) - 2) ∧
(∀ (T h p u v rX rY : ℕ) (n₁ n₂ w₁ w₂ E_inv K : ℝ),
  h ≤ T → 0 < K → 0 ≤ w₁ → w₁ ≤ w₂ → 0 ≤ E_inv →
  u + v = T * p → h * p ≤ u → rX ≤ u → rY ≤ v → 0 ≤ n₁ → 0 ≤ n₂ →
  n₁ ≤ K * (w₁ + E_inv) + 2 → n₂ ≤ K * (w₂ + E_inv) + 2 →
  ((u - rX : ℕ) : ℝ) * n₁ + ((v - rY : ℕ) : ℝ) * n₂ ≤ (u : ℝ) * n₁ + (v : ℝ) * n₂ ∧
  (u : ℝ) * n₁ + (v : ℝ) * n₂ ≤ K * (p : ℝ) *
    ((h : ℝ) * w₁ + ((T - h : ℕ) : ℝ) * w₂ + (T : ℝ) * E_inv + 2 * (T : ℝ) / K)) ∧
(∀ p : ℕ, 0 < p → ∃ u v rX rY : ℕ,
  u + v = 60000 * p ∧ u = 20040 * p ∧ rX = p ∧ rY = 0 ∧
  rX ≤ u ∧ rY ≤ v ∧ u - rX < 20040 * p) ∧
(∀ d : ℕ, 2 ≤ d → (20022 : ℚ) ≤
  ((20040 * (d : ℤ) - 9 * ((d : ℤ) + 2) : ℤ) : ℚ) / (d : ℚ)) ∧
(1 < (1872231 / 51200 : ℚ)) ∧
(∀ w₁ w₂ K : ℚ, 0 ≤ w₁ → w₁ ≤ w₂ → w₂ ≤ 1 → 1000000 ≤ K →
  let r : ℚ := 20022 * (1 - 1 / 4096)
  1872231 / 51200 ≤ r * (w₁ + w₂ + 1) -
    (20040 * w₁ + 39960 * w₂ + 60000 / 4096 + 120000 / K))) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro e he j d r
    have hj : 1 ≤ j := by unfold j; omega
    have hr : r < j := Nat.mod_lt _ hj
    have heq : e = j*d+r := (Nat.div_add_mod e j).symm
    refine ⟨hj,heq,hr,?_,?_⟩
    · have h : 4095*e ≤ 4096*(j*d) := by unfold j at *; omega
      have h' : (4095:ℝ)*e ≤ 4096*((j*d:ℕ):ℝ) := by exact_mod_cast h
      linarith
    · apply (Nat.le_div_iff_mul_le hj).mpr
      by_cases hs : e ≤ 7
      · have : j = 1 := by unfold j; omega
        rw [this,mul_one]
        exact min_le_left _ _
      · rw [min_eq_right (by omega : 7 ≤ e)]
        unfold j
        omega
  · intro a b c ha hb hc σ h
    have dec (x y : ℕ) (hx : 1 ≤ x) (hxy : x ≤ y) :
        1 / (y:ℚ) ≤ 1 / (x:ℚ) :=
      one_div_le_one_div_of_le (Nat.cast_pos.mpr hx) (Nat.cast_le.mpr hxy)
    have bound (x y z : ℕ) (hx : 2 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
        (hs : σ x y z < 1) : σ (min x 7) (min y 7) (min z 7) ≤ 41/42 := by
      have low (u v w : ℕ) (hu : x ≤ u) (hv : y ≤ v) (hw : z ≤ w) : σ u v w < 1 :=
        lt_of_le_of_lt (add_le_add (add_le_add (dec x u (by omega) hu)
          (dec y v (by omega) hv)) (dec z w (by omega) hw)) hs
      have up (u v w : ℕ) (hu : 1 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w)
          (h1 : u ≤ min x 7) (h2 : v ≤ min y 7) (h3 : w ≤ min z 7)
          (he : σ u v w ≤ 41/42) : σ (min x 7) (min y 7) (min z 7) ≤ 41/42 :=
        le_trans (add_le_add (add_le_add (dec _ _ hu h1) (dec _ _ hv h2)) (dec _ _ hw h3)) he
      by_cases h3 : 3 ≤ x
      · have h4 : 4 ≤ z := by
          by_contra hle
          have := low 3 3 3 (by omega) (by omega) (by omega)
          norm_num [σ] at this
        apply up 3 3 4 <;> first | omega | norm_num [σ]
      have hy : 3 ≤ y := by
        by_contra hle
        have := low 2 2 z (by omega) (by omega) le_rfl
        have hz : (0:ℚ) < z := Nat.cast_pos.mpr (by omega)
        norm_num [σ] at this
        linarith [one_div_pos.mpr hz]
      by_cases h4 : 4 ≤ y
      · have h5 : 5 ≤ z := by
          by_contra hle
          have := low 2 4 4 (by omega) (by omega) (by omega)
          norm_num [σ] at this
        apply up 2 4 5 <;> first | omega | norm_num [σ]
      have h7 : 7 ≤ z := by
        by_contra hle
        have := low 2 3 6 (by omega) (by omega) (by omega)
        norm_num [σ] at this
      apply up 2 3 7 <;> first | omega | norm_num [σ]
    unfold σ at h ⊢
    rcases le_total a b with hab|hab
    · rcases le_total b c with hbc|hbc
      · exact bound a b c ha hab hbc h
      rcases le_total a c with hac|hac
      · have H := bound a c b ha hac hbc (by unfold σ; linarith)
        unfold σ at H; linarith
      · have H := bound c a b hc hac hab (by unfold σ; linarith)
        unfold σ at H; linarith
    · rcases le_total a c with hac|hac
      · have H := bound b a c hb hab hac (by unfold σ; linarith)
        unfold σ at H; linarith
      rcases le_total b c with hbc|hbc
      · have H := bound b c a hb hbc hac (by unfold σ; linarith)
        unfold σ at H; linarith
      · have H := bound c b a hc hbc hab (by unfold σ; linarith)
        unfold σ at H; linarith
  · intro p hp T R h M
    constructor
    · have formula (r : ℕ) :
          (∑ m ∈ Finset.range (r+1), ((m:ℚ)+1)*(((T:ℚ)-m)*p+1)) =
          ((r:ℚ)+1)*((r:ℚ)+2)/2 * ((p:ℚ)*((T:ℚ)-2*(r:ℚ)/3)+1) := by
        induction r with
        | zero => simp; ring
        | succ r ih =>
          rw [Finset.sum_range_succ, ih]
          push_cast
          ring
      rw [formula]
      have hm : (M:ℚ) = ((R:ℚ)+1)*((R:ℚ)+2)/2 := by
        unfold M
        rw [Nat.choose_two_right]
        norm_num [R]
      rw [hm]
    · intro s hs
      have h1 : (1:ℚ) ≤ p := by exact_mod_cast hp
      norm_num [R,h,T]
      constructor
      · linarith
      · nlinarith [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg p)]
  · intro T h p u v rX rY n₁ n₂ w₁ w₂ E K ht hK _ hw _ huv hu _ _ hn hm h1 h2
    constructor
    · exact add_le_add
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) hn)
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) hm)
    have e : (u:ℝ) + v = (T:ℝ)*p := by exact_mod_cast huv
    have l : (h:ℝ)*p ≤ (u:ℝ) := by exact_mod_cast hu
    have hh := mul_nonneg hK.le (mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr hw))
    rw [Nat.cast_sub ht]
    apply le_trans (add_le_add (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg u))
      (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg v)))
    have e' : K * (p:ℝ) * (2 * (T:ℝ) / K) = 2 * T * p := by field_simp
    rw [mul_add (K * (p:ℝ)),e']
    linarith only [hh,congrArg (fun x => x * (K * (w₂+E) + 2)) e]
  · intro p hp
    exact ⟨20040*p,39960*p,p,0,by omega⟩
  · intro d hd
    have h : (2:ℚ) ≤ d := by exact_mod_cast hd
    apply (le_div_iff₀ (by linarith : 0 < (d:ℚ))).mpr
    push_cast
    linarith
  · norm_num
  · intro w₁ w₂ K _ h1 h2 hK r
    have e := div_le_div_of_nonneg_left (by norm_num : (0:ℚ) ≤ 120000) (by norm_num : (0:ℚ) < 1000000) hK
    unfold r
    linarith
