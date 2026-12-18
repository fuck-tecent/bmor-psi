import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open Set
noncomputable section

namespace D04bFinite

def idx (X : ℕ) : Finset ℕ := Finset.Icc 1 (3*(X^2+1))

def a (v : ℝ) (n : ℕ) : ℝ := (n:ℝ)*Real.exp (-v)

def b (v : ℝ) (n : ℕ) : ℝ :=
  if 2 ≤ a v n then ArithmeticFunction.vonMangoldt n else 0

def atom (X : ℕ) (u v w : ℝ) : ℝ :=
  ∑ n ∈ idx X, ∑ m ∈ idx X,
    if a v n + a w m ≤ u then b v n * b w m else 0

def mix (X : ℕ) (u v : ℝ) : ℝ :=
  ∑ n ∈ idx X, b v n * max 0 (u-a v n-2)

def area (u : ℝ) : ℝ := (max 0 (u-4))^2/2

def d (X : ℕ) (u v w : ℝ) : ℝ :=
  atom X u v w - Real.exp w*mix X u v - Real.exp v*mix X u w +
    Real.exp (v+w)*area u

def z (n : ℕ) : ℝ := (ArithmeticFunction.vonMangoldt n:ℝ)-1

def t (N : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 N, z n * ∑ m ∈ Finset.Icc 1 (N-n), z m

theorem log_large {X : ℕ} (hX : 3 ≤ X) : 1 ≤ Real.log (X:ℝ) := by
  have hX' : (3:ℝ) ≤ X := by exact_mod_cast hX
  exact (Real.le_log_iff_exp_le (by linarith)).mpr (Real.exp_one_lt_three.le.trans hX')

theorem idx_log_bound {X n : ℕ} (hX : 3 ≤ X) (hn : n ∈ idx X) :
    ArithmeticFunction.vonMangoldt n ≤ 4*Real.log (X:ℝ) := by
  obtain ⟨hn1,hn2⟩ := Finset.mem_Icc.mp hn
  have hX' : (3:ℝ) ≤ X := by exact_mod_cast hX
  have hnpos : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn2' : (n:ℝ) ≤ 3*((X:ℝ)^2+1) := by exact_mod_cast hn2
  have hpow : 3*((X:ℝ)^2+1) ≤ (X:ℝ)^4 := by
    have hX2 : (9:ℝ) ≤ (X:ℝ)^2 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hX2) (sq_nonneg (X:ℝ))]
  calc
    _ ≤ Real.log (n:ℝ) := ArithmeticFunction.vonMangoldt_le_log
    _ ≤ Real.log ((X:ℝ)^4) := Real.log_le_log hnpos (hn2'.trans hpow)
    _ = _ := by rw [Real.log_pow]; norm_num

theorem exp_box {x : ℝ} (hx : |x| ≤ 1) :
    1/3 ≤ Real.exp x ∧ Real.exp x ≤ 3 := by
  have hm := abs_le.mp hx
  exact ⟨(by norm_num : (1:ℝ)/3 ≤ 0.36787944116).trans
      (Real.exp_neg_one_gt_d9.le.trans (Real.exp_le_exp.mpr hm.1)),
    (Real.exp_le_exp.mpr hm.2).trans Real.exp_one_lt_three.le⟩

theorem a_nonneg (v : ℝ) (n : ℕ) : 0 ≤ a v n := by unfold a; positivity

theorem b_nonneg (v : ℝ) (n : ℕ) : 0 ≤ b v n := by
  unfold b
  split <;> positivity

theorem b_le_log {X n : ℕ} (hX : 3 ≤ X) (hn : n ∈ idx X) (v : ℝ) :
    b v n ≤ 4*Real.log (X:ℝ) := by
  unfold b
  split
  · exact idx_log_bound hX hn
  · linarith [log_large hX]

theorem active_le {n : ℕ} {u v : ℝ} (hv : |v| ≤ 1) (h : a v n ≤ u) :
    (n:ℝ) ≤ 3*u := by
  have hex := (exp_box (by simpa using hv : |-v| ≤ 1)).1
  have hb := mul_le_mul_of_nonneg_left hex (Nat.cast_nonneg n)
  unfold a at h
  linarith

theorem filter_card_cast_le {R : ℝ} (hR : 0 ≤ R) (s : Finset ℕ)
    (hs : ∀ n ∈ s, 1 ≤ n ∧ (n:ℝ) ≤ R) :
    (s.card:ℝ) ≤ R := by
  have hsub : s ⊆ Finset.Icc 1 ⌊R⌋₊ := by
    intro n hn
    exact Finset.mem_Icc.mpr ⟨(hs n hn).1, Nat.le_floor (hs n hn).2⟩
  have hC := Finset.card_le_card hsub
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hC
  exact (by exact_mod_cast hC : (s.card:ℝ) ≤ ⌊R⌋₊).trans (Nat.floor_le hR)

theorem active_sum {X : ℕ} (hX : 3 ≤ X) {u v : ℝ} (hu : 0 ≤ u) (hv : |v| ≤ 1) :
    (∑ n ∈ idx X, if a v n ≤ u then b v n else 0) ≤ 12*u*Real.log (X:ℝ) := by
  rw [← Finset.sum_filter]
  have hh : (((idx X).filter (fun n => a v n ≤ u)).card:ℝ) ≤ 3*u := by
    refine filter_card_cast_le (by positivity) _ (fun n hn => ?_)
    obtain ⟨hi,ha⟩ := Finset.mem_filter.mp hn
    exact ⟨(Finset.mem_Icc.mp hi).1, active_le hv ha⟩
  have hi : ∀ n ∈ (idx X).filter (fun n => a v n ≤ u),
      b v n ≤ 4*Real.log (X:ℝ) := fun n hn => b_le_log hX (Finset.mem_filter.mp hn).1 v
  calc
    _ ≤ ∑ _n ∈ (idx X).filter (fun n => a v n ≤ u), 4*Real.log (X:ℝ) :=
      Finset.sum_le_sum hi
    _ = (((idx X).filter (fun n => a v n ≤ u)).card:ℝ)*(4*Real.log (X:ℝ)) := by simp
    _ ≤ 3*u*(4*Real.log (X:ℝ)) := mul_le_mul_of_nonneg_right hh (by linarith [log_large hX])
    _ = _ := by ring

theorem atom_global {X : ℕ} (hX : 3 ≤ X) {u v w : ℝ}
    (hu : 0 ≤ u) (hv : |v| ≤ 1) (hw : |w| ≤ 1) :
    0 ≤ atom X u v w ∧ atom X u v w ≤ 144*u^2*Real.log (X:ℝ)^2 := by
  constructor
  · unfold atom
    refine Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun m _ => ?_
    split <;> positivity [b_nonneg v n, b_nonneg w m]
  let f := fun n : ℕ => if a v n ≤ u then b v n else 0
  let g := fun m : ℕ => if a w m ≤ u then b w m else 0
  have hfg (n m : ℕ) : (if a v n+a w m ≤ u then b v n*b w m else 0) ≤ f n*g m := by
    by_cases h : a v n+a w m ≤ u
    · have h₁ := (le_add_of_nonneg_right (a_nonneg w m)).trans h
      have h₂ := (le_add_of_nonneg_left (a_nonneg v n)).trans h
      simp [f,g,h,h₁,h₂]
    · rw [ite_eq_right h]
      exact mul_nonneg (by unfold f; split <;> positivity [b_nonneg v n])
        (by unfold g; split <;> positivity [b_nonneg w m])
  have hg0 : 0 ≤ ∑ m ∈ idx X, g m := by
    exact Finset.sum_nonneg (fun m _ => by unfold g; split <;> positivity [b_nonneg w m])
  calc
    atom X u v w ≤ ∑ n ∈ idx X, ∑ m ∈ idx X, f n*g m :=
      Finset.sum_le_sum (fun n _ => Finset.sum_le_sum (fun m _ => hfg n m))
    _ = (∑ n ∈ idx X, f n)*(∑ m ∈ idx X, g m) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ (12*u*Real.log (X:ℝ))*(12*u*Real.log (X:ℝ)) :=
      mul_le_mul (active_sum hX hu hv) (active_sum hX hu hw) hg0
        (by positivity [show 0 ≤ Real.log (X:ℝ) by linarith [log_large hX]])
    _ = _ := by ring

theorem mix_global {X : ℕ} (hX : 3 ≤ X) {u v : ℝ} (hu : 0 ≤ u) (hv : |v| ≤ 1) :
    0 ≤ mix X u v ∧ mix X u v ≤ 12*u^2*Real.log (X:ℝ) := by
  constructor
  · exact Finset.sum_nonneg (fun n _ => mul_nonneg (b_nonneg v n) (le_max_left _ _))
  unfold mix
  calc
    _ ≤ ∑ n ∈ idx X, u*(if a v n ≤ u then b v n else 0) := by
      refine Finset.sum_le_sum (fun n _ => ?_)
      by_cases h : a v n ≤ u
      · rw [ite_eq_left h, mul_comm u]
        exact mul_le_mul_of_nonneg_left
          (max_le_iff.mpr ⟨hu, by linarith [a_nonneg v n]⟩) (b_nonneg v n)
      · have hh : u-a v n-2 ≤ 0 := by linarith
        rw [ite_eq_right h, max_eq_left hh]
        simp
    _ ≤ u*(12*u*Real.log (X:ℝ)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (active_sum hX hu hv) hu
    _ = _ := by ring

theorem area_box {u : ℝ} (hu : 0 ≤ u) : 0 ≤ area u ∧ area u ≤ u^2/2 := by
  unfold area
  exact ⟨by positivity, div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (le_max_left _ _) (max_le_iff.mpr ⟨hu, by linarith⟩) _) (by norm_num)⟩

theorem global_bound (X : ℕ) (hX : 3 ≤ X) {u v w : ℝ}
    (hu : (X:ℝ) ≤ u) (hv : |v| ≤ 1) (hw : |w| ≤ 1) :
    |d X u v w| ≤ 1000*u^2*Real.log (X:ℝ)^2 := by
  have hX' : (3:ℝ) ≤ X := by exact_mod_cast hX
  have hU : 0 ≤ u := by linarith
  obtain ⟨ha0,ha⟩ := atom_global hX hU hv hw
  obtain ⟨hm0,hm⟩ := mix_global hX hU hv
  obtain ⟨hn0,hn⟩ := mix_global hX hU hw
  obtain ⟨hr0,hr⟩ := area_box hU
  have he_v := (exp_box hv).2
  have he_w := (exp_box hw).2
  have hm' := mul_le_mul he_w hm hm0 (by norm_num : (0:ℝ) ≤ 3)
  have hn' := mul_le_mul he_v hn hn0 (by norm_num : (0:ℝ) ≤ 3)
  have hr' : Real.exp (v+w)*area u ≤ 9*(u^2/2) := by
    rw [Real.exp_add]
    have he : Real.exp v*Real.exp w ≤ (3:ℝ)*3 :=
      mul_le_mul he_v he_w (Real.exp_pos _).le (by norm_num)
    norm_num at he
    exact mul_le_mul he hr hr0 (by norm_num)
  have hlog := log_large hX
  have ht₀ : u^2 ≤ u^2*Real.log (X:ℝ)^2 := by
    have hh : 1 ≤ Real.log (X:ℝ)^2 := by nlinarith
    simpa using mul_le_mul_of_nonneg_left hh (sq_nonneg u)
  have ht₁ : u^2*Real.log (X:ℝ) ≤ u^2*Real.log (X:ℝ)^2 := by
    exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg u)
  have hm0' : 0 ≤ Real.exp w*mix X u v := by positivity
  have hn0' : 0 ≤ Real.exp v*mix X u w := by positivity
  have hr0' : 0 ≤ Real.exp (v+w)*area u := by positivity
  unfold d
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

end D04bFinite

open Set
noncomputable section

namespace D04bFinite

def atom0 (X : ℕ) (u : ℝ) : ℝ :=
  ∑ n ∈ idx X, ∑ m ∈ idx X,
    if (n:ℝ)+(m:ℝ) ≤ u then ArithmeticFunction.vonMangoldt n*
      ArithmeticFunction.vonMangoldt m else 0

theorem x_sq {X : ℕ} (hX : 3 ≤ X) : (9:ℝ) ≤ (X:ℝ)^2 := by
  have hh : (3:ℝ) ≤ X := by exact_mod_cast hX
  nlinarith

theorem near_one {X : ℕ} (hX : 3 ≤ X) {v : ℝ} (hv : |v| ≤ ((X:ℝ)^2)⁻¹) : |v| ≤ 1 :=
  hv.trans ((inv_le_one₀ (by linarith [x_sq hX] : (0:ℝ)<(X:ℝ)^2)).mpr (by linarith [x_sq hX]))

theorem exp_near {X : ℕ} (hX : 3 ≤ X) {v : ℝ} (hv : |v| ≤ ((X:ℝ)^2)⁻¹) :
    |Real.exp v-1| ≤ 2*((X:ℝ)^2)⁻¹ :=
  (Real.abs_exp_sub_one_le (near_one hX hv)).trans (mul_le_mul_of_nonneg_left hv (by norm_num))

theorem a_near {X n : ℕ} (hX : 3 ≤ X) (hn : n ∈ idx X)
    {v : ℝ} (hv : |v| ≤ ((X:ℝ)^2)⁻¹) : |a v n - (n:ℝ)| ≤ 7 := by
  have hns : (n:ℝ) ≤ 3*((X:ℝ)^2+1) := by exact_mod_cast (Finset.mem_Icc.mp hn).2
  have hX0 : 0 < (X:ℝ)^2 := by linarith [x_sq hX]
  have h := exp_near (v := -v) hX (by simpa using hv)
  unfold a
  rw [show (n:ℝ)*Real.exp (-v)-(n:ℝ) = (n:ℝ)*(Real.exp (-v)-1) by ring, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg n)]
  calc
    _ ≤ (n:ℝ)*(2*((X:ℝ)^2)⁻¹) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = (2*(n:ℝ))/((X:ℝ)^2) := by ring
    _ ≤ _ := (div_le_iff₀ hX0).mpr (by nlinarith [x_sq hX])

theorem b_near_eq {X n : ℕ} (hX : 3 ≤ X) (hn : 3 ≤ n)
    {v : ℝ} (hv : |v| ≤ ((X:ℝ)^2)⁻¹) :
    b v n = ArithmeticFunction.vonMangoldt n := by
  have h := (abs_le.mp (exp_near (v := -v) hX (by simpa using hv))).1
  have hinv : ((X:ℝ)^2)⁻¹ ≤ (1:ℝ)/9 := by
    rw [one_div]
    exact (inv_le_inv₀ (by linarith [x_sq hX] : (0:ℝ)<(X:ℝ)^2)
      (by norm_num : (0:ℝ)<9)).mpr (x_sq hX)
  have ht : (7:ℝ)/9 ≤ Real.exp (-v) := by linarith
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have ha : (2:ℝ) ≤ a v n := by
    unfold a
    nlinarith [mul_le_mul hn' ht (by norm_num : (0:ℝ) ≤ 7/9) (Nat.cast_nonneg n)]
  simp [b,ha]

def mask (p : Prop) [Decidable p] : ℝ := if p then 1 else 0

theorem mask_nonneg (p : Prop) [Decidable p] : 0 ≤ mask p := by unfold mask; split <;> norm_num

theorem sum_mask {α : Type*} (I : Finset α) (p : α → Prop) [DecidablePred p] :
    (∑ i ∈ I, mask (p i)) = ((I.filter p).card:ℝ) := by
  unfold mask
  rw [← Finset.sum_filter]
  simp

theorem sum_mask_rect (I : Finset ℕ) (p q : ℕ → Prop)
    [DecidablePred p] [DecidablePred q] :
    (∑ n ∈ I, ∑ m ∈ I, mask (p n ∧ q m)) =
      ((I.filter p).card:ℝ)*((I.filter q).card:ℝ) := by
  have he : ∀ n m, mask (p n ∧ q m) = mask (p n)*mask (q m) := by
    intro n m
    by_cases hp : p n <;> by_cases hq : q m <;> simp [mask,hp,hq]
  simp_rw [he, ← Finset.mul_sum, ← Finset.sum_mul, sum_mask]

theorem card_strip (s : Finset ℕ) (u : ℝ)
    (h : ∀ m ∈ s, |(m:ℝ)-u| ≤ 14) : s.card ≤ 29 := by
  by_cases he : s.Nonempty
  · let k := s.min' he
    have hk : k ∈ s := Finset.min'_mem s he
    have hp := abs_le.mp (h k hk)
    have hh : s.card ≤ (Finset.Icc (0:ℕ) 28).card := by
      refine Finset.card_le_card_of_injOn (fun m => m-k) (fun m hm => ?_) ?_
      · have hm' : m ∈ s := hm
        have hl : k ≤ m := Finset.min'_le s m hm'
        have hz := (abs_le.mp (h m hm')).2
        have hab : (m:ℝ)-(k:ℝ) ≤ 28 := by linarith
        have hab' : ((m-k:ℕ):ℝ) ≤ 28 := by rwa [Nat.cast_sub hl]
        exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, by exact_mod_cast hab'⟩
      · intro m hm n hn hmn
        have hm' : k ≤ m := Finset.min'_le s m hm
        have hn' : k ≤ n := Finset.min'_le s n hn
        change m-k = n-k at hmn
        omega
    simpa using hh
  · simp [Finset.not_nonempty_iff_eq_empty.mp he]

theorem mask_narrow_sum (X : ℕ) (u : ℝ) (hu : 3 ≤ u) :
    (∑ n ∈ idx X, ∑ m ∈ idx X,
      mask (((n:ℝ) ≤ u+14) ∧ |(n:ℝ)+(m:ℝ)-u| ≤ 14)) ≤ 174*u := by
  classical
  have hrow (n : ℕ) :
      (∑ m ∈ idx X, mask (((n:ℝ) ≤ u+14) ∧ |(n:ℝ)+(m:ℝ)-u| ≤ 14)) ≤
        29*mask ((n:ℝ) ≤ u+14) := by
    by_cases hn : (n:ℝ) ≤ u+14
    · simp only [hn,true_and,mask,ite_eq_left,mul_one]
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
      have hcard := card_strip ((idx X).filter (fun m : ℕ => |(n:ℝ)+(m:ℝ)-u| ≤ 14))
        (u-(n:ℝ)) (fun m hm => by
          have hh := (Finset.mem_filter.mp hm).2
          rw [show (m:ℝ)-(u-(n:ℝ)) = (n:ℝ)+(m:ℝ)-u by ring]
          exact hh)
      exact_mod_cast hcard
    · simp [mask,hn]
  have hcount : (((idx X).filter (fun n : ℕ => (n:ℝ) ≤ u+14)).card:ℝ) ≤ 6*u := by
    have h := filter_card_cast_le (R := u+14) (by linarith)
      ((idx X).filter (fun n : ℕ => (n:ℝ) ≤ u+14)) (fun n hn =>
        ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1,(Finset.mem_filter.mp hn).2⟩)
    linarith
  calc
    _ ≤ ∑ n ∈ idx X, 29*mask ((n:ℝ) ≤ u+14) := Finset.sum_le_sum (fun n _ => hrow n)
    _ ≤ _ := by
      rw [← Finset.mul_sum, sum_mask]
      linarith

theorem mask_small_sum (X : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    (∑ n ∈ idx X, ∑ m ∈ idx X, mask (n≤2 ∧ (m:ℝ)≤3*u)) ≤ 6*u ∧
    (∑ n ∈ idx X, ∑ m ∈ idx X, mask (m≤2 ∧ (n:ℝ)≤3*u)) ≤ 6*u := by
  classical
  have hsmall : (((idx X).filter (fun n => n ≤ 2)).card:ℝ) ≤ 2 := by
    refine filter_card_cast_le (R := 2) (by norm_num)
      ((idx X).filter (fun n : ℕ => n ≤ 2)) (fun n hn => ?_)
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hn
    exact ⟨(Finset.mem_Icc.mp h₁).1, by exact_mod_cast h₂⟩
  have hlarge : (((idx X).filter (fun n : ℕ => (n:ℝ) ≤ 3*u)).card:ℝ) ≤ 3*u := by
    refine filter_card_cast_le (R := 3*u) (by positivity)
      ((idx X).filter (fun n : ℕ => (n:ℝ) ≤ 3*u)) (fun n hn => ?_)
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hn
    exact ⟨(Finset.mem_Icc.mp h₁).1,h₂⟩
  constructor
  · rw [sum_mask_rect]
    have h := mul_le_mul hsmall hlarge (by positivity) (by norm_num : (0:ℝ)≤2)
    linarith
  · have hs (n m : ℕ) : mask (m≤2 ∧ (n:ℝ)≤3*u) = mask ((n:ℝ)≤3*u ∧ m≤2) := by
      simp [mask,and_comm]
    simp_rw [hs]
    rw [sum_mask_rect]
    have h := mul_le_mul hlarge hsmall (by positivity) (by positivity)
    linarith

theorem atom_near (X : ℕ) (hX : 3 ≤ X) {u v w : ℝ}
    (hu : (X:ℝ) ≤ u) (hv : |v| ≤ ((X:ℝ)^2)⁻¹) (hw : |w| ≤ ((X:ℝ)^2)⁻¹) :
    |atom X u v w-atom0 X u| ≤ 3000*u*Real.log (X:ℝ)^2 := by
  classical
  let A : ℕ → ℕ → ℝ := fun n m => if a v n+a w m ≤ u then b v n*b w m else 0
  let E : ℕ → ℕ → ℝ := fun n m => if (n:ℝ)+(m:ℝ) ≤ u then
    ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt m else 0
  let p : ℕ → ℕ → Prop := fun n m => n ≤ 2 ∧ (m:ℝ) ≤ 3*u
  let q : ℕ → ℕ → Prop := fun n m => m ≤ 2 ∧ (n:ℝ) ≤ 3*u
  let r : ℕ → ℕ → Prop := fun n m =>
    (n:ℝ) ≤ u+14 ∧ |(n:ℝ)+(m:ℝ)-u| ≤ 14
  let Q : ℝ := 16*Real.log (X:ℝ)^2
  have Q0 : 0 ≤ Q := by unfold Q; positivity
  have hA n m (hn : n ∈ idx X) (hm : m ∈ idx X) : 0 ≤ A n m ∧ A n m ≤ Q := by
    unfold A Q
    split
    · refine ⟨mul_nonneg (b_nonneg v n) (b_nonneg w m), ?_⟩
      have h := mul_le_mul (b_le_log hX hn v) (b_le_log hX hm w) (b_nonneg w m)
        (by linarith [log_large hX] : 0 ≤ 4 * Real.log (X:ℝ))
      nlinarith
    · exact ⟨le_rfl,Q0⟩
  have hE n m (hn : n ∈ idx X) (hm : m ∈ idx X) : 0 ≤ E n m ∧ E n m ≤ Q := by
    unfold E Q
    split
    · refine ⟨mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg,?_⟩
      have h := mul_le_mul (idx_log_bound hX hn) (idx_log_bound hX hm)
        ArithmeticFunction.vonMangoldt_nonneg (by linarith [log_large hX] : 0 ≤ 4*Real.log (X:ℝ))
      nlinarith
    · exact ⟨le_rfl,Q0⟩
  have hpt n m (hn : n ∈ idx X) (hm : m ∈ idx X) :
      |A n m-E n m| ≤ Q*(mask (p n m)+mask (q n m)+mask (r n m)) := by
    have ha := hA n m hn hm
    have he := hE n m hn hm
    have hg : |A n m-E n m| ≤ Q := abs_le.mpr ⟨by linarith, by linarith⟩
    by_cases hp : p n m
    · exact hg.trans (le_mul_of_one_le_right Q0 (by
        rw [show mask (p n m) = 1 by simp [mask,hp]]
        linarith [mask_nonneg (q n m),mask_nonneg (r n m)]))
    by_cases hq : q n m
    · exact hg.trans (le_mul_of_one_le_right Q0 (by
        rw [show mask (q n m) = 1 by simp [mask,hq]]
        linarith [mask_nonneg (p n m),mask_nonneg (r n m)]))
    by_cases hR : r n m
    · exact hg.trans (le_mul_of_one_le_right Q0 (by
        rw [show mask (r n m) = 1 by simp [mask,hR]]
        linarith [mask_nonneg (p n m),mask_nonneg (q n m)]))
    have hnearN := abs_le.mp (a_near hX hn hv)
    have hnearM := abs_le.mp (a_near hX hm hw)
    have hN0 : (0:ℝ) ≤ n := by positivity
    have hM0 : (0:ℝ) ≤ m := by positivity
    have ht : (a v n+a w m ≤ u) ↔ (n:ℝ)+(m:ℝ) ≤ u := by
      constructor
      · intro h
        by_contra h'
        exact hR ⟨by linarith [hnearN.1,hnearM.1],
          abs_le.mpr ⟨by linarith,by linarith [hnearN.1,hnearM.1]⟩⟩
      · intro h
        by_contra h'
        exact hR ⟨by linarith, abs_le.mpr ⟨by linarith [hnearN.2,hnearM.2],by linarith⟩⟩
    have hab : A n m = E n m := by
      by_cases h : (n:ℝ)+(m:ℝ) ≤ u
      · have H := ht.mpr h
        have hn3 : 3 ≤ n := by
          by_contra H'
          exact hp ⟨by omega, active_le (near_one hX hw) ((le_add_of_nonneg_left (a_nonneg v n)).trans H)⟩
        have hm3 : 3 ≤ m := by
          by_contra H'
          exact hq ⟨by omega, active_le (near_one hX hv) ((le_add_of_nonneg_right (a_nonneg w m)).trans H)⟩
        simp only [A,E,ite_eq_left h,ite_eq_left H,b_near_eq hX hn3 hv,b_near_eq hX hm3 hw]
      · simp only [A,E,ite_eq_right h,ite_eq_right (fun H => h (ht.mp H))]
    simp [hab,mask,hp,hq,hR]
  have hU : 3 ≤ u := (by exact_mod_cast hX : (3:ℝ)≤X).trans hu
  have hmask1 := (mask_small_sum X u (by linarith)).1
  have hmask2 := (mask_small_sum X u (by linarith)).2
  have hmask3 := mask_narrow_sum X u hU
  change |(∑ n ∈ idx X, ∑ m ∈ idx X, A n m)-
      (∑ n ∈ idx X, ∑ m ∈ idx X, E n m)| ≤ _
  simp_rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ idx X, ∑ m ∈ idx X, Q*(mask (p n m)+mask (q n m)+mask (r n m)) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun n hn =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun m hm => hpt n m hn hm))))
    _ ≤ Q*(186*u) := by
      simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
      apply mul_le_mul_of_nonneg_left _ Q0
      exact (add_le_add (add_le_add hmask1 hmask2) hmask3).trans_eq (by ring)
    _ ≤ _ := by
      unfold Q
      calc
        _ = 2976*u*Real.log (X:ℝ)^2 := by ring
        _ ≤ _ := by gcongr; norm_num

end D04bFinite

open Set
noncomputable section

namespace D04bFinite

theorem b_zero (n : ℕ) : b 0 n = ArithmeticFunction.vonMangoldt n := by
  have ha : a 0 n = (n:ℝ) := by simp [a]
  unfold b
  rw [ha]
  split
  · rfl
  · next h =>
      have hh : ¬ 2 ≤ n := by exact_mod_cast h
      have hn : n=0 ∨ n=1 := by omega
      rcases hn with hin|hin <;> simp [hin]

theorem atom_zero (X : ℕ) (u : ℝ) : atom X u 0 0 = atom0 X u := by
  simp [atom,atom0,a,b_zero]

theorem max_lip (s t : ℝ) : |max 0 s-max 0 t| ≤ |s-t| := by
  have h := abs_nonneg (s-t)
  have h₁ : max 0 s ≤ max 0 t + |s-t| := by
    rw [← max_add_add_right]
    exact max_le_max (by linarith) (by linarith [le_abs_self (s-t)])
  have h₂ : max 0 t ≤ max 0 s + |s-t| := by
    rw [← max_add_add_right]
    exact max_le_max (by linarith) (by linarith [neg_le_abs (s-t)])
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem b_le_value (v : ℝ) (n : ℕ) : b v n ≤ ArithmeticFunction.vonMangoldt n := by
  unfold b
  split
  · rfl
  · exact ArithmeticFunction.vonMangoldt_nonneg

theorem mix_near (X : ℕ) (hX : 3 ≤ X) {u v : ℝ}
    (hu : (X:ℝ) ≤ u) (hv : |v| ≤ ((X:ℝ)^2)⁻¹) :
    |mix X u v-mix X u 0| ≤ 100*u*Real.log (X:ℝ) := by
  classical
  have hu3 : 3 ≤ u := (by exact_mod_cast hX : (3:ℝ) ≤ X).trans hu
  have hU : 0 ≤ u := by linarith
  let F : ℕ → ℝ := fun n => max 0 (u-a v n-2)
  let G : ℕ → ℝ := fun n => max 0 (u-(n:ℝ)-2)
  let H : ℝ := 4*Real.log (X:ℝ)
  have hH : 0 ≤ H := by unfold H; linarith [log_large hX]
  have hcntA : (((idx X).filter (fun n : ℕ => (n:ℝ)≤3*u)).card:ℝ) ≤ 3*u :=
    filter_card_cast_le (by positivity) ((idx X).filter (fun n : ℕ => (n:ℝ)≤3*u)) (fun n hn =>
      ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1,(Finset.mem_filter.mp hn).2⟩)
  have hcntB : (((idx X).filter (fun n => n≤2)).card:ℝ) ≤ 2 :=
    filter_card_cast_le (by norm_num) ((idx X).filter (fun n : ℕ => n≤2)) (fun n hn =>
      ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1,by exact_mod_cast (Finset.mem_filter.mp hn).2⟩)
  have hpt (n : ℕ) (hn : n ∈ idx X) :
      |b v n*F n - ArithmeticFunction.vonMangoldt n*G n| ≤
      7*H*mask ((n:ℝ)≤3*u)+u*H*mask (n≤2) := by
    have hF : |F n-G n| ≤ 7 := by
      unfold F G
      exact (max_lip _ _).trans (by
        rw [show (u-a v n-2)-(u-(n:ℝ)-2) = -(a v n-(n:ℝ)) by ring, abs_neg]
        exact a_near hX hn hv)
    have hG : 0 ≤ G n ∧ G n ≤ u := by
      unfold G
      exact ⟨le_max_left _ _,max_le_iff.mpr ⟨hU, by linarith [show (0:ℝ) ≤ n from Nat.cast_nonneg n]⟩⟩
    have h1 : |b v n*(F n-G n)| ≤ 7*H*mask ((n:ℝ)≤3*u) := by
      by_cases h : (n:ℝ) ≤ 3*u
      · simp only [mask, ite_eq_left h, mul_one, abs_mul, abs_of_nonneg (b_nonneg v n)]
        exact (mul_le_mul (b_le_log hX hn v) hF (abs_nonneg _) hH).trans_eq (mul_comm _ _)
      · have hnA : u < a v n := lt_of_not_ge (fun hnu => h (active_le (near_one hX hv) hnu))
        have hf0 : F n = 0 := max_eq_left (by linarith)
        have hg0 : G n = 0 := max_eq_left (by linarith [lt_of_not_ge h])
        simp [mask,h,hf0,hg0]
    have h2 : |(b v n-ArithmeticFunction.vonMangoldt n)*G n| ≤ u*H*mask (n≤2) := by
      by_cases h : n≤2
      · rw [abs_mul, abs_of_nonneg hG.1, abs_of_nonpos (sub_nonpos.mpr (b_le_value v n))]
        simp only [mask,ite_eq_left h,mul_one]
        have hb : -(b v n-ArithmeticFunction.vonMangoldt n) ≤ H := by
          linarith [idx_log_bound hX hn,b_nonneg v n]
        exact (mul_le_mul hb hG.2 hG.1 hH).trans_eq (mul_comm _ _)
      · rw [b_near_eq hX (by omega) hv, sub_self]
        simp [mask,h]
    rw [show b v n*F n-ArithmeticFunction.vonMangoldt n*G n =
       b v n*(F n-G n)+(b v n-ArithmeticFunction.vonMangoldt n)*G n by ring]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hx : (fun n : ℕ => b 0 n * max 0 (u-a 0 n-2)) =
      fun n => ArithmeticFunction.vonMangoldt n*G n := by
    funext n
    simp [a,b_zero,G]
  unfold mix
  rw [hx,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ idx X, |b v n*F n-ArithmeticFunction.vonMangoldt n*G n| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ idx X, (7*H*mask ((n:ℝ)≤3*u)+u*H*mask (n≤2)) :=
      Finset.sum_le_sum (fun n hn => hpt n hn)
    _ ≤ _ := by
      simp_rw [Finset.sum_add_distrib,← Finset.mul_sum,sum_mask]
      have h := add_le_add (mul_le_mul_of_nonneg_left hcntA (by positivity : 0 ≤ 7*H))
        (mul_le_mul_of_nonneg_left hcntB (by positivity : 0 ≤ u*H))
      refine h.trans ?_
      unfold H
      have he : 7*(4*Real.log (X:ℝ))*(3*u)+u*(4*Real.log (X:ℝ))*2 =
          92*u*Real.log (X:ℝ) := by ring
      rw [he]
      have hlog : 0 ≤ Real.log (X:ℝ) := by linarith [log_large hX]
      gcongr
      norm_num


theorem u_near {X : ℕ} (hX : 3 ≤ X) {u : ℝ} (hu : u < (X:ℝ)^2+1) :
    u*((X:ℝ)^2)⁻¹ ≤ (10:ℝ)/9 := by
  rw [← div_eq_mul_inv]
  exact (div_le_iff₀ (by linarith [x_sq hX])).mpr (by linarith [x_sq hX])

theorem mix_scaled_near (X : ℕ) (hX : 3 ≤ X) {u v w : ℝ}
    (hu : (X:ℝ) ≤ u) (hu' : u < (X:ℝ)^2+1)
    (hv : |v| ≤ ((X:ℝ)^2)⁻¹) (hw : |w| ≤ ((X:ℝ)^2)⁻¹) :
    |Real.exp w*mix X u v-mix X u 0| ≤ 400*u*Real.log (X:ℝ)^2 := by
  have hu3 : 3 ≤ u := (by exact_mod_cast hX : (3:ℝ) ≤ X).trans hu
  have hU : 0 ≤ u := by linarith
  have hl := log_large hX
  have hl0 : 0 ≤ Real.log (X:ℝ) := by linarith
  have hδ := u_near hX hu'
  have hE := (exp_box (near_one hX hw)).2
  have hdiff := mix_near X hX hu hv
  obtain ⟨h₀,hB⟩ := mix_global hX hU (v := 0) (by norm_num)
  have hshift : |Real.exp w*mix X u v-mix X u 0| ≤
      Real.exp w * |mix X u v-mix X u 0| + |Real.exp w-1| *mix X u 0 := by
    rw [show Real.exp w*mix X u v-mix X u 0 =
        Real.exp w*(mix X u v-mix X u 0)+(Real.exp w-1)*mix X u 0 by ring]
    simpa only [abs_mul,abs_of_pos (Real.exp_pos _),abs_of_nonneg h₀] using abs_add_le
      (Real.exp w*(mix X u v-mix X u 0)) ((Real.exp w-1)*mix X u 0)
  refine hshift.trans ?_
  calc
    _ ≤ 3*(100*u*Real.log (X:ℝ))+
        (2*((X:ℝ)^2)⁻¹)*(12*u^2*Real.log (X:ℝ)) := add_le_add (mul_le_mul hE hdiff (abs_nonneg _) (by norm_num))
        (mul_le_mul (exp_near hX hw) hB h₀ (by positivity))
    _ = (300+24*(u*((X:ℝ)^2)⁻¹))*(u*Real.log (X:ℝ)) := by ring
    _ ≤ 400*(u*Real.log (X:ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hU hl0)
    _ ≤ _ := by
      have hm := mul_nonneg (mul_nonneg hU hl0) (sub_nonneg.mpr hl)
      nlinarith

theorem area_near (X : ℕ) (hX : 3 ≤ X) {u v w : ℝ}
    (hu : (X:ℝ) ≤ u) (hu' : u < (X:ℝ)^2+1)
    (hv : |v| ≤ ((X:ℝ)^2)⁻¹) (hw : |w| ≤ ((X:ℝ)^2)⁻¹) :
    |Real.exp (v+w)*area u-area u| ≤ 3*u := by
  have hu3 : 3 ≤ u := (by exact_mod_cast hX : (3:ℝ)≤X).trans hu
  have hU : 0 ≤ u := by linarith
  obtain ⟨hA,hA'⟩ := area_box hU
  have hinv : ((X:ℝ)^2)⁻¹ ≤ (1:ℝ)/9 := by
    rw [one_div]
    exact (inv_le_inv₀ (by linarith [x_sq hX] : (0:ℝ)<(X:ℝ)^2)
      (by norm_num : (0:ℝ)<9)).mpr (x_sq hX)
  have he : |v+w| ≤ 2*((X:ℝ)^2)⁻¹ := (abs_add_le _ _).trans (by linarith)
  have he₁ : |v+w| ≤ 1 := he.trans (by linarith)
  have huδ := u_near hX hu'
  rw [← sub_one_mul, abs_mul, abs_of_nonneg hA]
  calc
    _ ≤ (4*((X:ℝ)^2)⁻¹)*(u^2/2) :=
      mul_le_mul ((Real.abs_exp_sub_one_le he₁).trans (by linarith)) hA' hA (by positivity)
    _ = (2*(u*((X:ℝ)^2)⁻¹))*u := by ring
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_right (by linarith : 2*(u*((X:ℝ)^2)⁻¹) ≤ 3) hU
      linarith

theorem near_shift (X : ℕ) (hX : 3 ≤ X) {u v w : ℝ}
    (hu : (X:ℝ) ≤ u) (hu' : u < (X:ℝ)^2+1)
    (hv : |v| ≤ ((X:ℝ)^2)⁻¹) (hw : |w| ≤ ((X:ℝ)^2)⁻¹) :
    |d X u v w-d X u 0 0| ≤ 5000*u*Real.log (X:ℝ)^2 := by
  have hA := atom_near X hX hu hv hw
  rw [← atom_zero] at hA
  have hV := mix_scaled_near X hX hu hu' hv hw
  have hW := mix_scaled_near X hX hu hu' hw hv
  have hR := area_near X hX hu hu' hv hw
  have hl := log_large hX
  have hX' : (3:ℝ) ≤ X := by exact_mod_cast hX
  have hU : 0 ≤ u := by linarith
  have hL : u ≤ u*Real.log (X:ℝ)^2 := by
    conv_lhs => rw [← mul_one u]
    exact mul_le_mul_of_nonneg_left (by nlinarith) hU
  obtain ⟨hAl,hAu⟩ := abs_le.mp hA
  obtain ⟨hVl,hVu⟩ := abs_le.mp hV
  obtain ⟨hWl,hWu⟩ := abs_le.mp hW
  obtain ⟨hRl,hRu⟩ := abs_le.mp hR
  unfold d
  simp only [add_zero,Real.exp_zero,one_mul]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end D04bFinite

open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace D04BSmooth

def p (U v : ℝ) : ℝ := U/(Real.pi*(1+U^2*v^2))

def J : Set ℝ := Icc (-1) 1

def mass (U a : ℝ) : ℝ := ∫ v in Icc (-a) a, p U v

theorem p_nonneg {U : ℝ} (hU : 0 ≤ U) (v : ℝ) : 0 ≤ p U v := by
  unfold p
  positivity

theorem p_continuous (U : ℝ) : Continuous (p U) := by
  have hd : Continuous (fun v : ℝ => Real.pi*(1+U^2*v^2)) := by fun_prop
  have hn (x : ℝ) : Real.pi*(1+U^2*x^2) ≠ 0 :=
    (mul_pos Real.pi_pos (add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (sq_nonneg U) (sq_nonneg x)))).ne'
  exact continuous_const.div hd hn

private theorem primitive (U x : ℝ) :
    HasDerivAt (fun v : ℝ => Real.arctan (U*v)/Real.pi) (p U x) x := by
  have h := (((hasDerivAt_id' x).const_mul U).arctan).div_const Real.pi
  convert h using 1
  simp only [p, mul_pow, div_eq_mul_inv, mul_inv, one_mul, mul_one]
  ring

private theorem interval_mass (U : ℝ) {a : ℝ} (_ha : 0 ≤ a) :
    (∫ v in -a..a, p U v) = 2*Real.arctan (U*a)/Real.pi := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => primitive U x)
    ((p_continuous U).intervalIntegrable _ _)]
  rw [mul_neg, Real.arctan_neg]
  ring

theorem mass_formula (U : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    mass U a = 2*Real.arctan (U*a)/Real.pi := by
  unfold mass
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -a ≤ a)]
  exact interval_mass U ha

theorem mass_bounds {U a : ℝ} (hU : 0 ≤ U) (ha : 0 ≤ a) :
    0 ≤ mass U a ∧ mass U a ≤ 1 := by
  refine ⟨setIntegral_nonneg measurableSet_Icc (fun x _ => p_nonneg hU x), ?_⟩
  rw [mass_formula U ha]
  exact (div_le_one Real.pi_pos).2 (by linarith [Real.arctan_lt_pi_div_two (U*a)])

theorem tail_bound {U a : ℝ} (hU : 0 < U) (ha : 0 < a) :
    1 - mass U a ≤ 2/(U*a) := by
  rw [mass_formula U ha.le]
  have hUa : 0 < U*a := mul_pos hU ha
  have hPi : (1:ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  calc
    _ = 2*Real.arctan (U*a)⁻¹/Real.pi := by
      rw [Real.arctan_inv_of_pos hUa]
      field_simp
    _ ≤ 2*(U*a)⁻¹/Real.pi :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.arctan_le_self (inv_nonneg.mpr hUa.le)) (by norm_num))
        Real.pi_pos.le
    _ ≤ 2/(U*a) := by
      rw [div_eq_mul_inv 2 (U*a)]
      exact (div_le_self (by positivity) hPi)

theorem p_integral {U : ℝ} (hU : 0 < U) :
    Integrable (p U) ∧ (∫ v : ℝ, p U v) = 1 := by
  have hUtop : Tendsto (fun x : ℝ => U*x) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hU tendsto_id
  have htan : Tendsto (fun x : ℝ => Real.arctan (U*x)) atTop (𝓝 (Real.pi/2)) :=
    (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp hUtop
  have ht : Tendsto (fun a : ℝ => ∫ v in -a..a, p U v) atTop (𝓝 1) := by
    have h := (htan.const_mul 2).div_const Real.pi
    rw [show 2*(Real.pi/2)/Real.pi = 1 by field_simp] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with a ha
    exact (interval_mass U ha).symm
  have htn : Tendsto (fun a : ℝ => ∫ v in -a..a, ‖p U v‖) atTop (𝓝 1) := by
    simpa only [Real.norm_of_nonneg (p_nonneg hU.le _)] using ht
  have hi : Integrable (p U) := integrable_of_intervalIntegral_norm_tendsto 1
    (fun a => ((p_continuous U).intervalIntegrable (-a) a).1)
    tendsto_neg_atTop_atBot tendsto_id htn
  exact ⟨hi, tendsto_nhds_unique (intervalIntegral_tendsto_integral hi
    tendsto_neg_atTop_atBot tendsto_id) ht⟩

def weight (U : ℝ) (f : ℝ → ℝ → ℝ) (v w : ℝ) : ℝ :=
  p U v*p U w*f v w

private abbrev μ₂ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume

private def kern (U : ℝ) (x : ℝ × ℝ) : ℝ := p U x.1 * p U x.2

private theorem kern_integrable {U : ℝ} (hU : 0 < U) : Integrable (kern U) μ₂ :=
  (p_integral hU).1.mul_prod (p_integral hU).1

private theorem kern_nonneg {U : ℝ} (hU : 0 < U) (x : ℝ × ℝ) : 0 ≤ kern U x :=
  mul_nonneg (p_nonneg hU.le _) (p_nonneg hU.le _)

private theorem weight_measurable (U : ℝ) {f : ℝ → ℝ → ℝ}
    (hf : Measurable (Function.uncurry f)) : Measurable (Function.uncurry (weight U f)) :=
  (((p_continuous U).measurable.comp measurable_fst).mul
    ((p_continuous U).measurable.comp measurable_snd)).mul hf

private theorem weight_on {U K : ℝ} {S : Set (ℝ × ℝ)} {f : ℝ → ℝ → ℝ}
    (hU : 0 < U) (hS : MeasurableSet S) (hf : Measurable (Function.uncurry f))
    (h : ∀ x ∈ S, |f x.1 x.2| ≤ K) :
    IntegrableOn (Function.uncurry (weight U f)) S μ₂ := by
  have hk : IntegrableOn (kern U) S μ₂ := (kern_integrable hU).integrableOn
  refine (hk.const_mul K).mono' (weight_measurable (f:=f) U hf).aestronglyMeasurable ?_
  rw [ae_restrict_iff' hS]
  refine Eventually.of_forall fun x hx => ?_
  change ‖kern U x * f x.1 x.2‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kern_nonneg hU x), mul_comm K]
  exact mul_le_mul_of_nonneg_left (h x hx) (kern_nonneg hU x)

theorem weighted_integrable {U K : ℝ} {f : ℝ → ℝ → ℝ}
    (hU : 0 < U) (hf : Measurable (Function.uncurry f))
    (h : ∀ v ∈ J, ∀ w ∈ J, |f v w| ≤ K) :
    (∀ v ∈ J, IntegrableOn (weight U f v) J) ∧
    IntegrableOn (fun v => ∫ w in J, weight U f v w) J := by
  have hJ : MeasurableSet J := measurableSet_Icc
  constructor
  · intro v hv
    have hx : Measurable (fun w : ℝ => (v,w)) := measurable_const.prodMk measurable_id
    have hmf : Measurable (fun w : ℝ => f v w) := by
      change Measurable ((Function.uncurry f) ∘ (fun w : ℝ => (v,w)))
      exact hf.comp hx
    have hvp : Measurable (fun _ : ℝ => p U v) := measurable_const
    have hm : Measurable (weight U f v) := (hvp.mul (p_continuous U).measurable).mul hmf
    have hp : IntegrableOn (p U) J := (p_integral hU).1.integrableOn
    have hmajor : Integrable (fun w : ℝ => p U v * K * p U w) (volume.restrict J) :=
      hp.const_mul (p U v * K)
    refine hmajor.mono' hm.aestronglyMeasurable ?_
    rw [ae_restrict_iff' hJ]
    refine Eventually.of_forall fun w hw => ?_
    rw [Real.norm_eq_abs, weight, abs_mul, abs_of_nonneg
      (mul_nonneg (p_nonneg hU.le _) (p_nonneg hU.le _)), mul_right_comm (p U v) K]
    exact mul_le_mul_of_nonneg_left (h v hv w hw)
      (mul_nonneg (p_nonneg hU.le _) (p_nonneg hU.le _))
  · have hi := weight_on (f:=f) (K:=K) hU (hJ.prod hJ) hf (fun x hx => h x.1 hx.1 x.2 hx.2)
    rw [IntegrableOn, ← Measure.prod_restrict] at hi
    exact hi.integral_prod_left

private theorem weighted_fubini {U K : ℝ} {f : ℝ → ℝ → ℝ}
    (hU : 0 < U) (hf : Measurable (Function.uncurry f))
    (h : ∀ v ∈ J, ∀ w ∈ J, |f v w| ≤ K) :
    (∫ v in J, ∫ w in J, weight U f v w) =
    ∫ x in J ×ˢ J, Function.uncurry (weight U f) x ∂μ₂ := by
  have hJ : MeasurableSet J := measurableSet_Icc
  have hi := weight_on (f:=f) (K:=K) hU (hJ.prod hJ) hf (fun x hx => h x.1 hx.1 x.2 hx.2)
  rw [IntegrableOn, ← Measure.prod_restrict] at hi
  rw [← Measure.prod_restrict]
  exact integral_integral hi

private theorem square_mass (U a : ℝ) :
    (∫ x in Icc (-a) a ×ˢ Icc (-a) a, kern U x ∂μ₂) = (mass U a)^2 := by
  rw [pow_two, mass]
  exact setIntegral_prod_mul (p U) (p U) _ _

private theorem norm_weight_on {U K : ℝ} {S : Set (ℝ × ℝ)} {f : ℝ → ℝ → ℝ}
    (hU : 0 < U) (hS : MeasurableSet S) (h : ∀ x ∈ S, |f x.1 x.2| ≤ K) :
    |∫ x in S, Function.uncurry (weight U f) x ∂μ₂| ≤
      K*(∫ x in S, kern U x ∂μ₂) := by
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  have hk : IntegrableOn (kern U) S μ₂ := (kern_integrable hU).integrableOn
  refine norm_integral_le_of_norm_le (hk.const_mul K) ?_
  rw [ae_restrict_iff' hS]
  refine Eventually.of_forall fun x hx => ?_
  change ‖kern U x * f x.1 x.2‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kern_nonneg hU x), mul_comm K]
  exact mul_le_mul_of_nonneg_left (h x hx) (kern_nonneg hU x)

private theorem tail_square {U a : ℝ} (hU : 0 < U) (ha : 0 < a) :
    1-(mass U a)^2 ≤ 4/(U*a) := by
  obtain ⟨hb0, hb1⟩ := mass_bounds hU.le ha.le
  have ht := tail_bound hU ha
  calc
    _ = (1-mass U a)*(1+mass U a) := by ring
    _ ≤ (2/(U*a))*2 :=
      mul_le_mul ht (by linarith) (by linarith) (by positivity)
    _ = _ := by ring

private theorem average_arith {b b' t K E g q C : ℝ}
    (hb : 0 ≤ b ∧ b ≤ 1) (hb' : 0 ≤ b' ∧ b' ≤ 1)
    (hK : 0 ≤ K) (hE : 0 ≤ E)
    (hgood : |g-t*b^2| ≤ E*b^2)
    (hbad : |q| ≤ K*((b')^2-b^2)) (hsmall : 1-b^2 ≤ C) :
    |g+q-t| ≤ E + (K+|t|)*C := by
  have hbsq : b^2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hb.1 hb.2 2
  have hbsq' : (b')^2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hb'.1 hb'.2 2
  rw [show g+q-t = ((g-t*b^2)+q)+t*(b^2-1) by ring]
  calc
    _ ≤ (|g-t*b^2|+|q|)+|t*(b^2-1)| :=
      (abs_add_le ((g-t*b^2)+q) (t*(b^2-1))).trans
        (add_le_add (abs_add_le (g-t*b^2) q) le_rfl)
    _ ≤ E*b^2 + K*(1-b^2) + |t| *(1-b^2) := by
      rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr hbsq), neg_sub]
      have hq : |q| ≤ K*(1-b^2) := hbad.trans
        (mul_le_mul_of_nonneg_left (sub_le_sub_right hbsq' (b^2)) hK)
      exact add_le_add (add_le_add hgood hq) le_rfl
    _ ≤ E + (K+|t|)*(1-b^2) := by
      have hG : E*b^2 ≤ E := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hbsq hE
      calc
        _ ≤ E+K*(1-b^2)+|t| *(1-b^2) := add_le_add (add_le_add hG le_rfl) le_rfl
        _ = _ := by ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hsmall (by positivity))

private theorem good_integral {U a E t : ℝ} {f : ℝ → ℝ → ℝ}
    (hU : 0 < U)
    (hF : IntegrableOn (Function.uncurry (weight U f)) (Icc (-a) a ×ˢ Icc (-a) a) μ₂)
    (hlocal : ∀ v ∈ Icc (-a) a, ∀ w ∈ Icc (-a) a, |f v w - t| ≤ E) :
    |(∫ x in Icc (-a) a ×ˢ Icc (-a) a, Function.uncurry (weight U f) x ∂μ₂) -
      t*(mass U a)^2| ≤ E*(mass U a)^2 := by
  let T : Set (ℝ × ℝ) := Icc (-a) a ×ˢ Icc (-a) a
  let F : ℝ × ℝ → ℝ := Function.uncurry (weight U f)
  let Q : ℝ × ℝ → ℝ := kern U
  have hT : MeasurableSet T := measurableSet_Icc.prod measurableSet_Icc
  have hQ : IntegrableOn Q T μ₂ := (kern_integrable hU).integrableOn
  have hm : (∫ x in T, Q x ∂μ₂) = (mass U a)^2 := square_mass U a
  have he : (∫ x in T, Function.uncurry (weight U (fun v w => f v w - t)) x ∂μ₂) =
        (∫ x in T, F x ∂μ₂) - t*(mass U a)^2 := by
      have hFun : Function.uncurry (weight U (fun v w => f v w - t)) =
          (fun x => F x - t*Q x) := by
        funext x
        change Q x*(f x.1 x.2 - t) = Q x*f x.1 x.2 - t*Q x
        ring
      have hQt : IntegrableOn (fun x => t*Q x) T μ₂ := hQ.const_mul t
      rw [hFun, integral_sub hF hQt, integral_const_mul, hm]
  change |(∫ x in T, F x ∂μ₂) - t*(mass U a)^2| ≤ _
  rw [← he, ← hm]
  exact norm_weight_on (f:=fun v w => f v w - t) (K:=E) hU hT
    (fun x hx => hlocal x.1 hx.1 x.2 hx.2)

private theorem bad_integral {U a K : ℝ} {f : ℝ → ℝ → ℝ}
    (hU : 0 < U) (ha1 : a ≤ 1)
    (hglobal : ∀ v ∈ J, ∀ w ∈ J, |f v w| ≤ K) :
    |∫ x in ((J ×ˢ J) \ (Icc (-a) a ×ˢ Icc (-a) a)),
      Function.uncurry (weight U f) x ∂μ₂| ≤ K*((mass U 1)^2-(mass U a)^2) := by
  let S : Set (ℝ × ℝ) := J ×ˢ J
  let T : Set (ℝ × ℝ) := Icc (-a) a ×ˢ Icc (-a) a
  let Q : ℝ × ℝ → ℝ := kern U
  have hS : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hT : MeasurableSet T := measurableSet_Icc.prod measurableSet_Icc
  have hsub : T ⊆ S := by
    have hs : Icc (-a) a ⊆ J := Icc_subset_Icc (by linarith) ha1
    exact prod_mono hs hs
  have hQ : IntegrableOn Q S μ₂ := (kern_integrable hU).integrableOn
  have hm : (∫ x in T, Q x ∂μ₂) = (mass U a)^2 := square_mass U a
  have hj : (∫ x in S, Q x ∂μ₂) = (mass U 1)^2 := square_mass U 1
  have hST : MeasurableSet (S \ T) := hS.diff hT
  have he := norm_weight_on (f:=f) (K:=K) hU hST
    (fun x hx => hglobal x.1 hx.1.1 x.2 hx.1.2)
  change _ ≤ K*(∫ x in (S \ T), Q x ∂μ₂) at he
  rwa [setIntegral_sdiff hT hQ hsub, hm, hj] at he

theorem average_error {U a K E t : ℝ} {f : ℝ → ℝ → ℝ}
    (hU : 0 < U) (ha : 0 < a) (ha1 : a ≤ 1) (hK : 0 ≤ K) (hE : 0 ≤ E)
    (hf : Measurable (Function.uncurry f))
    (hglobal : ∀ v ∈ J, ∀ w ∈ J, |f v w| ≤ K)
    (hlocal : ∀ v ∈ Icc (-a) a, ∀ w ∈ Icc (-a) a, |f v w - t| ≤ E) :
    |(∫ v in J, ∫ w in J, weight U f v w) - t| ≤ E + 4*(K+|t|)/(U*a) := by
  let S : Set (ℝ × ℝ) := J ×ˢ J
  let T : Set (ℝ × ℝ) := Icc (-a) a ×ˢ Icc (-a) a
  let F : ℝ × ℝ → ℝ := Function.uncurry (weight U f)
  have hS : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hT : MeasurableSet T := measurableSet_Icc.prod measurableSet_Icc
  have hsub : T ⊆ S := by
    have hs : Icc (-a) a ⊆ J := Icc_subset_Icc (by linarith) ha1
    exact prod_mono hs hs
  have hF : IntegrableOn F S μ₂ :=
    weight_on (f:=f) (K:=K) hU hS hf (fun x hx => hglobal x.1 hx.1 x.2 hx.2)
  rw [weighted_fubini (f:=f) (K:=K) hU hf hglobal]
  change |(∫ x in S, F x ∂μ₂)-t| ≤ _
  rw [show (∫ x in S, F x ∂μ₂) = (∫ x in T, F x ∂μ₂) +
      ∫ x in (S \ T), F x ∂μ₂ by
        rw [setIntegral_sdiff hT hF hsub]
        ring,
    show 4*(K+|t|)/(U*a) = (K+|t|)*(4/(U*a)) by ring]
  exact average_arith (mass_bounds hU.le ha.le) (mass_bounds (a:=1) hU.le zero_le_one)
    hK hE (good_integral (f:=f) hU (hF.mono_set hsub) hlocal)
    (bad_integral (f:=f) hU ha1 hglobal) (tail_square hU ha)

private theorem tilt_arg {a v w : ℝ} (hv : |v| ≤ a) (hw : |w| ≤ a) :
    |-(v+w)/2| ≤ a := by
  rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [abs_add_le v w]

private theorem tilt_size {v w : ℝ} (hv : |v| ≤ 1) (hw : |w| ≤ 1) :
    Real.exp (-(v+w)/2) ≤ 3 := by
  have h := Real.abs_exp_sub_one_le (tilt_arg hv hw)
  linarith [tilt_arg hv hw, le_abs_self (Real.exp (-(v+w)/2) - 1)]

/-- Transfer bounds on the raw function to the tilted, truncated average at
the scales U=x^4 and a=x^(-2). -/
theorem tilted_transfer (x u k g t : ℝ) (d : ℝ → ℝ → ℝ)
    (hx : 3 ≤ x) (hu : x ≤ u) (hu₂ : u < x^2+1)
    (hk : 0 ≤ k) (hg : 0 ≤ g) (hmeas : Measurable (Function.uncurry d))
    (hglobal : ∀ v w : ℝ, |v| ≤ 1 → |w| ≤ 1 → |d v w| ≤ k*u^2*(Real.log x)^2)
    (hlocal : ∀ v w : ℝ, |v| ≤ (x^2)⁻¹ → |w| ≤ (x^2)⁻¹ →
      |d v w - t| ≤ g*u*(Real.log x)^2) :
    let U := x^4
    let f : ℝ → ℝ → ℝ := fun v w => Real.exp (-(v+w)/2) * d v w
    ( (∀ v ∈ J, IntegrableOn (weight U f v) J) ∧
      IntegrableOn (fun v => ∫ w in J, weight U f v w) J ) ∧
    |(∫ v in J, ∫ w in J, weight U f v w) - t| ≤ (5*g+36*k)*u*(Real.log x)^2 := by
  dsimp only
  let U := x^4
  let a := (x^2)⁻¹
  let K := k*u^2*(Real.log x)^2
  let E := g*u*(Real.log x)^2
  let H := u*(Real.log x)^2
  let f : ℝ → ℝ → ℝ := fun v w => Real.exp (-(v+w)/2) * d v w
  have hx0 : 0 < x := by linarith
  have hu0 : 0 ≤ u := (by linarith : 0 ≤ x).trans hu
  have hx2 : 0 < x^2 := by positivity
  have hU : 0 < U := by dsimp [U]; positivity
  have ha : 0 < a := inv_pos.mpr hx2
  have ha1 : a ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (x-1)])
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hfm : Measurable (Function.uncurry f) := by
    have hp : Measurable (fun q : ℝ × ℝ => Real.exp (-(q.1+q.2)/2)) :=
      ((measurable_fst.add measurable_snd).neg.div_const 2).exp
    exact hp.mul hmeas
  have ht : |t| ≤ K+E := by
    have hd0 : |d 0 0| ≤ K := hglobal 0 0 (by norm_num) (by norm_num)
    have hzero : |(0:ℝ)| ≤ (x^2)⁻¹ := by rw [abs_zero]; exact ha.le
    have hd1 : |d 0 0 - t| ≤ E := hlocal 0 0 hzero hzero
    have he : t = d 0 0 + -(d 0 0 - t) := by ring
    calc
      _ = |d 0 0 + -(d 0 0 - t)| := congrArg abs he
      _ ≤ _ := (abs_add_le _ _).trans (by rw [abs_neg]; exact add_le_add hd0 hd1)
  have hfG : ∀ v ∈ J, ∀ w ∈ J, |f v w| ≤ 3*K := by
    intro v hv w hw
    have hv' : |v| ≤ 1 := abs_le.mpr hv
    have hw' : |w| ≤ 1 := abs_le.mpr hw
    dsimp only [f]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (tilt_size hv' hw') (hglobal v w hv' hw') (abs_nonneg _) (by norm_num)
  have hfE : ∀ v ∈ Icc (-a) a, ∀ w ∈ Icc (-a) a, |f v w-t| ≤ E+2*a*K := by
    intro v hv w hw
    have hv' : |v| ≤ a := abs_le.mpr hv
    have hw' : |w| ≤ a := abs_le.mpr hw
    have he : f v w-t = (d v w-t)+(Real.exp (-(v+w)/2)-1)*d v w := by dsimp [f]; ring
    rw [he]
    refine (abs_add_le _ _).trans (add_le_add (hlocal v w hv' hw') ?_)
    rw [abs_mul]
    have hb := tilt_arg hv' hw'
    exact mul_le_mul
      ((Real.abs_exp_sub_one_le (hb.trans ha1)).trans (mul_le_mul_of_nonneg_left hb (by norm_num)))
      (hglobal v w (hv'.trans ha1) (hw'.trans ha1)) (abs_nonneg _) (by positivity)
  have hf := average_error hU ha ha1 (mul_nonneg (by norm_num) hK)
    (add_nonneg hE (mul_nonneg (mul_nonneg (by norm_num) ha.le) hK)) hfm hfG hfE
  refine ⟨weighted_integrable hU hfm hfG, hf.trans ?_⟩
  have hUa : U*a = x^2 := by
    change x^4*(x^2)⁻¹ = x^2
    rw [show x^4 = x^2*x^2 by ring, mul_assoc, mul_inv_cancel₀ hx2.ne', mul_one]
  have haMul : a*x^2 = 1 := inv_mul_cancel₀ hx2.ne'
  have hau : a*u ≤ 2 := calc
    _ ≤ a*(x^2+1) := mul_le_mul_of_nonneg_left hu₂.le ha.le
    _ = 1+a := by rw [mul_add, mul_one, haMul]
    _ ≤ _ := by linarith
  have hKg : a*K ≤ 2*k*H := by
    have h := mul_le_mul_of_nonneg_right hau (mul_nonneg hk hH)
    calc
      _ = (a*u)*(k*H) := by dsimp only [K, H]; ring
      _ ≤ _ := h
      _ = _ := by ring
  have hEg : a*E ≤ E := by
    simpa using mul_le_mul_of_nonneg_right ha1 hE
  calc
    _ ≤ E+2*a*K+4*(3*K+(K+E))/(U*a) := by
      have ht' : 3*K+|t| ≤ 3*K+(K+E) := add_le_add le_rfl ht
      exact add_le_add le_rfl (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left ht' (by norm_num : (0:ℝ) ≤ 4))
        (mul_nonneg hU.le ha.le))
    _ = E+(18*(a*K)+4*(a*E)) := by
      rw [hUa, div_eq_mul_inv]
      change E+2*a*K+4*(3*K+(K+E))*a = _
      ring
    _ ≤ E+(18*(2*k*H)+4*E) := by
      exact add_le_add le_rfl (add_le_add
        (mul_le_mul_of_nonneg_left hKg (by norm_num : (0:ℝ) ≤ 18))
        (mul_le_mul_of_nonneg_left hEg (by norm_num : (0:ℝ) ≤ 4)))
    _ = (5*g+36*k)*u*(Real.log x)^2 := by dsimp only [E, H]; ring

end D04BSmooth

open Finset D04bFinite
noncomputable section
namespace D04bBaseline

def lam (n : ℕ) : ℝ := ArithmeticFunction.vonMangoldt n

theorem a_zero (n : ℕ) : a 0 n = (n:ℝ) := by simp [a]
theorem b_zero {n : ℕ} (hn : 1 ≤ n) : b 0 n = lam n := by
  unfold b
  rw [a_zero]
  by_cases h : 2 ≤ n
  · have h' : (2:ℝ) ≤ n := by exact_mod_cast h
    rw [ite_eq_left h']
    rfl
  · have : n = 1 := by omega
    subst n
    simp [lam]

def series (N : ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (N-n), f n m

theorem series_rect (H N : ℕ) (hHN : N ≤ H) (f : ℕ → ℕ → ℝ) :
    series N f = ∑ n ∈ Finset.Icc 1 H, ∑ m ∈ Finset.Icc 1 H, if n+m ≤ N then f n m else 0 := by
  classical
  unfold series
  have hin (n : ℕ) (hn : 1 ≤ n) :
      (Finset.Icc 1 H).filter (fun m => n+m ≤ N) = Finset.Icc 1 (N-n) := by
    ext m
    simp only [mem_filter,Finset.mem_Icc]
    omega
  calc
    _ = ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 H, if n+m ≤ N then f n m else 0 :=
      sum_congr rfl (fun n hn ↦ by rw [← sum_filter, hin n (Finset.mem_Icc.mp hn).1])
    _ = _ := by
      refine sum_subset (Finset.Icc_subset_Icc_right hHN) ?_
      intro n hn hnot
      apply sum_eq_zero
      intro m hm
      have hh := (Finset.mem_Icc.mp hn).1
      have hmn := (Finset.mem_Icc.mp hm).1
      have he : ¬ n+m ≤ N := by
        intro h
        exact hnot (Finset.mem_Icc.mpr ⟨hh,by omega⟩)
      rw [ite_eq_right he]

theorem series_swap (N : ℕ) (f : ℕ → ℕ → ℝ) :
    series N f = series N (fun n m => f m n) := by
  rw [series_rect N N le_rfl, series_rect N N le_rfl]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  apply sum_congr rfl
  intro m _
  rw [Nat.add_comm m n]

theorem series_sub (N : ℕ) (f g : ℕ → ℕ → ℝ) :
    series N (fun n m => f n m-g n m) = series N f-series N g := by
  simp only [series, sum_sub_distrib]

theorem series_add (N : ℕ) (f g : ℕ → ℕ → ℝ) :
    series N (fun n m => f n m+g n m) = series N f+series N g := by
  simp only [series, sum_add_distrib]

theorem series_first (N : ℕ) (f : ℕ → ℝ) :
    series N (fun n _ => f n) = ∑ n ∈ Finset.Icc 1 N, f n*((N-n:ℕ):ℝ) := by
  unfold series
  apply sum_congr rfl
  intro n _
  simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  ring

def cmix (N : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 N, lam n*((N-n:ℕ):ℝ)

def ct (N : ℕ) : ℝ := series N (fun _ _ => 1)

theorem expand_t (N : ℕ) :
    t N = series N (fun n m => lam n*lam m) - cmix N - cmix N + ct N := by
  have ht : t N = series N (fun n m => z n*z m) := by
    unfold t series
    simp only [mul_sum]
  have hf : (fun n m => z n*z m) = fun n m =>
      lam n*lam m-lam n-lam m+1 := by
    funext n m
    unfold z lam
    ring
  rw [ht,hf,series_add,series_sub,series_sub,series_first]
  have hs : series N (fun _ m => lam m) = cmix N := by
    rw [series_swap,series_first]
    rfl
  rw [hs]
  rfl

theorem ct_formula (N : ℕ) : ct N = (N:ℝ)*((N:ℝ)-1)/2 := by
  rw [ct,series_first]
  simp only [one_mul]
  have hsum : (∑ n ∈ Finset.Icc 1 N, ((N-n:ℕ):ℝ)) = ∑ k ∈ range N, (k:ℝ) := by
    refine sum_bij (fun n _ => N-n) ?_ ?_ ?_ ?_
    · intro n hn
      have h := Finset.mem_Icc.mp hn
      apply Finset.mem_range.mpr
      omega
    · intro n hn m hm he
      have hh := (Finset.mem_Icc.mp hn).2
      have hj := (Finset.mem_Icc.mp hm).2
      omega
    · intro k hk
      have h := Finset.mem_range.mp hk
      refine ⟨N-k, Finset.mem_Icc.mpr ⟨by omega,by omega⟩, ?_⟩
      omega
    · intro a _
      rfl
  rw [hsum]
  clear hsum
  calc
    _ = (N:ℝ)*((N:ℝ)-1)/2 := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [sum_range_succ,ih]
        push_cast
        ring

theorem atom_base {X : ℕ} {u : ℝ} (hu : 0 ≤ u) (hup : u < (X:ℝ)^2+1) :
    atom X u 0 0 = series ⌊u⌋₊ (fun n m => lam n*lam m) := by
  let N := ⌊u⌋₊
  let H := 3*(X^2+1)
  have hHN : N ≤ H := by
    apply Nat.le_of_lt
    exact (Nat.floor_lt hu).2 (by
      dsimp [H]
      push_cast
      nlinarith [sq_nonneg (X:ℝ)])
  rw [series_rect H N hHN]
  unfold atom idx
  apply sum_congr rfl
  intro n hn
  apply sum_congr rfl
  intro m hm
  have hk : ((n:ℝ)+(m:ℝ) ≤ u) ↔ n+m ≤ N := by
    rw [← Nat.cast_add]
    exact (Nat.le_floor_iff hu).symm
  rw [a_zero,a_zero,b_zero (Finset.mem_Icc.mp hn).1,b_zero (Finset.mem_Icc.mp hm).1]
  simp only [hk]

theorem mix_restrict {X : ℕ} {u : ℝ} (hu : 0 ≤ u) (hup : u < (X:ℝ)^2+1) :
    mix X u 0 = ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, lam n * max 0 (u-(n:ℝ)-2) := by
  let N := ⌊u⌋₊
  let H := 3*(X^2+1)
  have hHN : N ≤ H := by
    apply Nat.le_of_lt
    exact (Nat.floor_lt hu).2 (by
      dsimp [H]
      push_cast
      nlinarith [sq_nonneg (X:ℝ)])
  unfold mix idx
  have hsub : Finset.Icc 1 N ⊆ Finset.Icc 1 H := Finset.Icc_subset_Icc_right hHN
  rw [← sum_subset hsub (f := fun n => b 0 n*max 0 (u-a 0 n-2)) (by
    intro n hn hnot
    have hn1 := (Finset.mem_Icc.mp hn).1
    have hnN : ¬ n ≤ N := fun h => hnot (Finset.mem_Icc.mpr ⟨hn1,h⟩)
    have hNu : u < (n:ℝ) := lt_of_not_ge (fun h => hnN ((Nat.le_floor_iff hu).2 h))
    rw [a_zero, max_eq_left (by linarith : u-(n:ℝ)-2≤0),mul_zero])]
  apply sum_congr rfl
  intro n hn
  rw [a_zero,b_zero (Finset.mem_Icc.mp hn).1]

theorem mix_error {X : ℕ} (hX : 3 ≤ X) {u : ℝ} (hu : 0 ≤ u) (hup : u < (X:ℝ)^2+1) :
    |mix X u 0 - cmix ⌊u⌋₊| ≤ 8*u*Real.log (X:ℝ) := by
  let N := ⌊u⌋₊
  let L := Real.log (X:ℝ)
  have hL := log_large hX
  have hNu : (N:ℝ) ≤ u := Nat.floor_le hu
  have huN : u < (N:ℝ)+1 := Nat.lt_floor_add_one u
  have hsub : Finset.Icc 1 N ⊆ idx X := by
    apply Finset.Icc_subset_Icc_right
    apply Nat.le_of_lt
    apply (Nat.floor_lt (by positivity)).2
    push_cast
    nlinarith [sq_nonneg (X:ℝ)]
  rw [mix_restrict hu hup, cmix, ← sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 N, |lam n * max 0 (u-(n:ℝ)-2)-lam n*((N-n:ℕ):ℝ)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ Finset.Icc 1 N, 8*L := by
      refine sum_le_sum (fun n hn => ?_)
      have hnN := (Finset.mem_Icc.mp hn).2
      have htr : ((N-n:ℕ):ℝ) = (N:ℝ)-(n:ℝ) := Nat.cast_sub hnN
      have hnN' : (n:ℝ) ≤ N := by exact_mod_cast hnN
      have hΔ : |max 0 (u-(n:ℝ)-2)-((N-n:ℕ):ℝ)| ≤ 2 := by
        rw [htr]
        apply abs_le.mpr
        constructor
        · linarith [le_max_right (0:ℝ) (u-(n:ℝ)-2)]
        · have hq : max 0 (u-(n:ℝ)-2) ≤ (N:ℝ)-(n:ℝ) :=
            max_le (by linarith) (by linarith)
          linarith
      have hnon : 0 ≤ lam n := ArithmeticFunction.vonMangoldt_nonneg
      have hlog : lam n ≤ 4*L := idx_log_bound hX (hsub hn)
      rw [← mul_sub,abs_mul,abs_of_nonneg hnon]
      have hh := mul_le_mul hlog hΔ (abs_nonneg _) (by dsimp [L]; linarith)
      linarith
    _ = (N:ℝ)*(8*L) := by simp [Nat.card_Icc, nsmul_eq_mul]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right hNu (by dsimp [L]; linarith : 0 ≤ 8*L)
      dsimp [L] at h ⊢
      linarith

theorem area_error {u : ℝ} (hu : 0 ≤ u) : |area u - ct ⌊u⌋₊| ≤ 5*u := by
  let N := ⌊u⌋₊
  let q := max 0 (u-4)
  have hNu : (N:ℝ) ≤ u := Nat.floor_le hu
  have huN : u < (N:ℝ)+1 := Nat.lt_floor_add_one u
  have hN0 : 0 ≤ (N:ℝ) := Nat.cast_nonneg _
  have hq0 : 0 ≤ q := le_max_left _ _
  have hqu : q ≤ u := max_le hu (by linarith)
  have hqN : q ≤ (N:ℝ) := max_le hN0 (by linarith)
  have hqlo : u-4 ≤ q := le_max_right _ _
  have hΔ : 0 ≤ (N:ℝ)-q ∧ (N:ℝ)-q ≤ 4 := ⟨by linarith,by linarith⟩
  have hprod : ((N:ℝ)-q)*((N:ℝ)+q) ≤ 4*(2*u) :=
    mul_le_mul hΔ.2 (by linarith) (by linarith) (by norm_num)
  have hpn : 0 ≤ ((N:ℝ)-q)*((N:ℝ)+q) := mul_nonneg hΔ.1 (by linarith)
  rw [area,ct_formula]
  change |q^2/2 - (N:ℝ)*((N:ℝ)-1)/2| ≤ _
  apply abs_le.mpr
  constructor <;> nlinarith

theorem baseline {X : ℕ} (hX : 3 ≤ X) {u : ℝ}
    (hxu : (X:ℝ) ≤ u) (hup : u < (X:ℝ)^2+1) :
    |d X u 0 0 - t ⌊u⌋₊| ≤ 21*u*Real.log (X:ℝ)^2 := by
  have hu : 0 ≤ u := (Nat.cast_nonneg X).trans hxu
  let N := ⌊u⌋₊
  have h1 := mix_error hX hu hup
  have h2 := area_error hu
  have hl := log_large hX
  have hq := mul_le_mul_of_nonneg_left hl (show 0 ≤ u*Real.log (X:ℝ) by positivity)
  rw [d,atom_base hu hup,expand_t]
  simp only [Real.exp_zero,one_mul,add_zero]
  have hEq : (series N (fun n m => lam n*lam m)-mix X u 0-mix X u 0+area u)-
      (series N (fun n m => lam n*lam m)-cmix N-cmix N+ct N) =
      -(mix X u 0-cmix N)-(mix X u 0-cmix N)+(area u-ct N) := by ring
  change |(series N (fun n m => lam n*lam m)-mix X u 0-mix X u 0+area u)-
      (series N (fun n m => lam n*lam m)-cmix N-cmix N+ct N)| ≤ _
  rw [hEq]
  calc
    _ ≤ |-(mix X u 0-cmix N)-(mix X u 0-cmix N)| + |area u-ct N| := abs_add_le _ _
    _ ≤ (|-(mix X u 0-cmix N)|+|mix X u 0-cmix N|) + |area u-ct N| :=
      by exact add_le_add (abs_sub _ _) le_rfl
    _ ≤ 8*u*Real.log (X:ℝ)+8*u*Real.log (X:ℝ)+5*u := by
      rw [abs_neg]
      exact add_le_add (add_le_add h1 h1) h2
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hl hu]

end D04bBaseline

open Set MeasureTheory
noncomputable section
namespace D04bMeas

def pos (v : ℝ) (n : ℕ) : ℝ := (n:ℝ)*Real.exp (-v)
def weight (v : ℝ) (n : ℕ) : ℝ :=
  if 2 ≤ pos v n then ArithmeticFunction.vonMangoldt n else 0

def d (X : ℕ) (u v w : ℝ) : ℝ :=
  let I := Finset.Icc 1 (3*(X^2+1))
  (∑ n ∈ I, ∑ m ∈ I, if pos v n + pos w m ≤ u then weight v n * weight w m else 0)
    - Real.exp w*(∑ n ∈ I, weight v n * max 0 (u-pos v n-2))
    - Real.exp v*(∑ m ∈ I, weight w m * max 0 (u-pos w m-2))
    + Real.exp (v+w)*(max 0 (u-4))^2/2

theorem measurable_pos (n : ℕ) : Measurable (fun x : ℝ ↦ pos x n) :=
  measurable_const.mul (Real.continuous_exp.measurable.comp measurable_id.neg)

theorem measurable_weight (n : ℕ) : Measurable (fun x : ℝ ↦ weight x n) := by
  unfold weight
  exact Measurable.ite (measurableSet_le measurable_const (measurable_pos n))
    measurable_const measurable_const

theorem d_joint (X : ℕ) (u : ℝ) : Measurable (fun p : ℝ × ℝ ↦ d X u p.1 p.2) := by
  have hv (n : ℕ) : Measurable (fun p : ℝ × ℝ ↦ pos p.1 n) :=
    (measurable_pos n).comp measurable_fst
  have hw (n : ℕ) : Measurable (fun p : ℝ × ℝ ↦ pos p.2 n) :=
    (measurable_pos n).comp measurable_snd
  have bv (n : ℕ) : Measurable (fun p : ℝ × ℝ ↦ weight p.1 n) :=
    (measurable_weight n).comp measurable_fst
  have bw (n : ℕ) : Measurable (fun p : ℝ × ℝ ↦ weight p.2 n) :=
    (measurable_weight n).comp measurable_snd
  have expm : Measurable Real.exp := Real.continuous_exp.measurable
  let I : Finset ℕ := Finset.Icc 1 (3*(X^2+1))
  have htri : Measurable (fun p : ℝ × ℝ => ∑ n ∈ I, ∑ m ∈ I,
      if pos p.1 n + pos p.2 m ≤ u then weight p.1 n * weight p.2 m else 0) := by
    refine Finset.measurable_sum I (fun n _ => ?_)
    refine Finset.measurable_sum I (fun m _ => ?_)
    exact Measurable.ite (measurableSet_le ((hv n).add (hw m)) measurable_const)
      ((bv n).mul (bw m)) measurable_const
  have ht1 : Measurable (fun p : ℝ × ℝ => ∑ n ∈ I,
      weight p.1 n * max 0 (u-pos p.1 n-2)) :=
    Finset.measurable_sum I (fun n _ =>
      (bv n).mul (measurable_const.max ((measurable_const.sub (hv n)).sub measurable_const)))
  have ht2 : Measurable (fun p : ℝ × ℝ => ∑ m ∈ I,
      weight p.2 m * max 0 (u-pos p.2 m-2)) :=
    Finset.measurable_sum I (fun m _ =>
      (bw m).mul (measurable_const.max ((measurable_const.sub (hw m)).sub measurable_const)))
  exact ((htri.sub ((expm.comp measurable_snd).mul ht1)).sub
    ((expm.comp measurable_fst).mul ht2)).add
      (((expm.comp (measurable_fst.add measurable_snd)).mul measurable_const).div measurable_const)

end D04bMeas

open Set MeasureTheory

namespace D04bAssemble

theorem d_frozen_eq (X : ℕ) (u v w : ℝ) : D04bFinite.d X u v w = D04bMeas.d X u v w := by
  simp only [D04bFinite.d,D04bFinite.atom,D04bFinite.mix,D04bFinite.area,D04bFinite.idx,
    D04bFinite.a,D04bFinite.b,D04bMeas.d,D04bMeas.pos,D04bMeas.weight,mul_div_assoc]
  rfl

theorem weight_section (U : ℝ) (f : ℝ → ℝ → ℝ) (v : ℝ) :
    D04BSmooth.weight U f v = fun w => D04BSmooth.p U v * D04BSmooth.p U w * f v w := rfl

end D04bAssemble

theorem Conjectures.TriangleLogSaving.D04bV2 : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
let U := (X:ℝ)^4
let P : ℝ → ℝ := fun v => U/(Real.pi*(1+U^2*v^2))
let D : ℝ → ℝ → ℝ → ℝ := fun u v w =>
  let I := Finset.Icc 1 (3*(X^2+1))
  let A : ℝ → ℕ → ℝ := fun r n => (n:ℝ)*Real.exp (-r)
  let B : ℝ → ℕ → ℝ := fun r n =>
    if 2 ≤ A r n then ArithmeticFunction.vonMangoldt n else 0
  (∑ n ∈ I, ∑ m ∈ I, if A v n + A w m ≤ u then B v n * B w m else 0)
   - Real.exp w*(∑ n ∈ I, B v n * max 0 (u-A v n-2))
   - Real.exp v*(∑ m ∈ I, B w m * max 0 (u-A w m-2))
   + Real.exp (v+w)*(max 0 (u-4))^2/2
let J := Set.Icc (-1:ℝ) 1
let W : ℝ → ℝ → ℝ → ℝ := fun u v w =>
  P v*P w*Real.exp (-(v+w)/2)*D u v w
let S : ℝ → ℝ := fun u => ∫ v in J, ∫ w in J, W u v w
let ok : ℝ → Prop := fun u => (∀ v ∈ J, MeasureTheory.IntegrableOn (W u v) J) ∧
  MeasureTheory.IntegrableOn (fun v => ∫ w in J, W u v w) J
let z : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n - 1
let T : ℕ → ℝ := fun N =>
  ∑ n ∈ Finset.Icc 1 N, z n * ∑ m ∈ Finset.Icc 1 (N-n), z m
∀ u : ℝ, (X:ℝ) ≤ u → u < (X:ℝ)^2+1 →
ok u ∧ |S u-T ⌊u⌋₊| ≤ C*u*Real.log X^2 := by
  refine ⟨62000, by norm_num, ?_⟩
  intro X hX
  dsimp only
  intro u hu hup
  have hx : (3:ℝ) ≤ (X:ℝ) := by exact_mod_cast hX
  have hu0 : 0 ≤ u := (Nat.cast_nonneg X).trans hu
  have hR : 0 ≤ u*Real.log (X:ℝ)^2 := mul_nonneg hu0 (sq_nonneg _)
  have hMeas : Measurable (Function.uncurry (D04bFinite.d X u)) := by
    simpa only [Function.uncurry_def,D04bAssemble.d_frozen_eq] using D04bMeas.d_joint X u
  have hloc : ∀ v w : ℝ, |v| ≤ ((X:ℝ)^2)⁻¹ → |w| ≤ ((X:ℝ)^2)⁻¹ →
      |D04bFinite.d X u v w - D04bFinite.t ⌊u⌋₊| ≤ 5200*u*Real.log (X:ℝ)^2 := by
    intro v w hv hw
    have h1 := D04bFinite.near_shift X hX hu hup hv hw
    have h2 := D04bBaseline.baseline hX hu hup
    calc
      _ ≤ |D04bFinite.d X u v w - D04bFinite.d X u 0 0| +
          |D04bFinite.d X u 0 0 - D04bFinite.t ⌊u⌋₊| := by
        rw [show D04bFinite.d X u v w - D04bFinite.t ⌊u⌋₊ =
          (D04bFinite.d X u v w-D04bFinite.d X u 0 0)+(D04bFinite.d X u 0 0-D04bFinite.t ⌊u⌋₊) by ring]
        exact abs_add_le _ _
      _ ≤ 5000*u*Real.log (X:ℝ)^2+21*u*Real.log (X:ℝ)^2 := add_le_add h1 h2
      _ ≤ _ := by nlinarith
  have ht := D04BSmooth.tilted_transfer (X:ℝ) u 1000 5200 (D04bFinite.t ⌊u⌋₊)
    (D04bFinite.d X u) hx hu hup (by norm_num) (by norm_num) hMeas
    (fun v w hv hw => D04bFinite.global_bound X hX hu hv hw) hloc
  have hC : (5*5200+36*1000:ℝ) = 62000 := by norm_num
  dsimp only at ht
  rw [hC] at ht
  simp only [D04bAssemble.weight_section,D04BSmooth.weight,D04BSmooth.J,D04BSmooth.p,D04bAssemble.d_frozen_eq,
    D04bMeas.d,D04bMeas.pos,D04bMeas.weight,D04bFinite.t,D04bFinite.z,mul_assoc] at ht ⊢
  exact ht
