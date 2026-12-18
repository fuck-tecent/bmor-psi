import Conjectures.Cuts.Refute20a9f61063251284452456cd.Shape
import Conjectures.Cuts.Refute20a9f61063251284452456cd.GoodDefs

noncomputable section
namespace Shift20.Dir
open Finset ArithmeticFunction

def eval (K : ℕ) (f : ArithmeticFunction ℂ) (y : ℝ) : ℂ := poly K f y

def twist (s : ℝ) (f : ArithmeticFunction ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => Shift18.e (-s*Real.log n) * f n, by simp⟩

theorem twist_apply (s : ℝ) (f : ArithmeticFunction ℂ) (n : ℕ) :
    twist s f n = Shift18.e (-s*Real.log n) * f n := rfl

theorem mod_e (s : ℝ) : ‖Shift18.e s‖ = 1 := by simp [Shift18.e,Complex.norm_exp]

theorem mod_twist (s : ℝ) (f : ArithmeticFunction ℂ) (n : ℕ) : ‖twist s f n‖ = ‖f n‖ := by
  rw [twist_apply,norm_mul,mod_e,one_mul]

theorem twist_flat {f : ArithmeticFunction ℂ} (hf : Flat f) (s : ℝ) :
    Flat (twist s f) := by
  refine ⟨IsMultiplicative.iff_ne_zero.mpr ⟨by simp [twist_apply,hf.mult.1,Shift18.e], ?_⟩,
    fun p hp j => by rw [mod_twist]; exact hf.le p hp j⟩
  intro x y hx hy h
  simp only [twist_apply,hf.mult.2 h,Nat.cast_mul,
    Real.log_mul (by exact_mod_cast hx : (x:ℝ) ≠ 0) (by exact_mod_cast hy : (y:ℝ) ≠ 0),
    Shift18.e]
  push_cast
  rw [mul_add, mul_add, Complex.exp_add]
  ring

theorem major_lift {f : ArithmeticFunction ℝ} (hp : ∀ n, 0 ≤ f n) :
    Major (liftC f) f := fun n => (Complex.norm_of_nonneg (hp n)).le

theorem major_twist {f : ArithmeticFunction ℂ} {g : ArithmeticFunction ℝ}
    (hf : Major f g) (s : ℝ) : Major (twist s f) g := by
  intro n
  rw [mod_twist]
  exact hf n

theorem mul_cpow {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (s : ℂ) :
    ((↑(m*n : ℕ)):ℂ)^s = (m:ℂ)^s * (n:ℂ)^s := by
  have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast hm
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn
  have h : Complex.log ((↑(m*n : ℕ)):ℂ) = Complex.log (m:ℂ) + Complex.log (n:ℂ) := by
    have h' := Real.log_mul (by exact_mod_cast hm : (m:ℝ) ≠ 0)
      (by exact_mod_cast hn : (n:ℝ) ≠ 0)
    rw [← Nat.cast_mul] at h'
    have hx (x : ℕ) : Complex.log (x:ℂ) = (Real.log (x:ℝ):ℂ) := by
      rw [Complex.ofReal_log (by positivity), Complex.ofReal_natCast]
    rw [hx,hx,hx,h',Complex.ofReal_add]
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast mul_ne_zero hm hn :
      ((↑(m*n : ℕ)):ℂ) ≠ 0), Complex.cpow_def_of_ne_zero hm',
    Complex.cpow_def_of_ne_zero hn',h,add_mul,Complex.exp_add]

theorem eval_twist (K : ℕ) (s : ℝ) (f : ArithmeticFunction ℂ) (y : ℝ) :
    eval K (twist s f) y = eval K f (y+s) := by
  unfold eval poly
  refine sum_congr rfl fun n hn => ?_
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hn).1)
  rw [twist_apply, Complex.cpow_def_of_ne_zero hn', Complex.cpow_def_of_ne_zero hn']
  unfold Shift18.e
  rw [Complex.ofReal_mul,Complex.ofReal_log (by positivity),Complex.ofReal_natCast]
  push_cast
  rw [mul_comm _ (f n), mul_assoc, ← Complex.exp_add]
  congr 2
  ring

theorem eval_extend {K L : ℕ} {f : ArithmeticFunction ℂ}
    (hf : Supported f K) (h : K ≤ L) (y : ℝ) : eval K f y = eval L f y := by
  unfold eval poly
  apply sum_subset (Icc_subset_Icc le_rfl h)
  intro n hn hn'
  have hz : f n = 0 := by
    by_contra hc
    exact hn' (mem_Icc.mpr ⟨(mem_Icc.mp hn).1,hf n hc⟩)
  rw [hz,zero_mul]

private theorem sum_mul_support {f g : ArithmeticFunction ℂ} {K L : ℕ}
    (hf : Supported f K) (hg : Supported g L) (s : ℂ) :
    ∑ d ∈ Icc 1 (K*L), (f*g) d * (d:ℂ)^s =
      (∑ i ∈ Icc 1 K, f i * (i:ℂ)^s) * ∑ j ∈ Icc 1 L, g j * (j:ℂ)^s := by
  let S := Icc 1 K ×ˢ Icc 1 L
  let b (d : ℕ × ℕ) := d.1*d.2
  let w (d : ℕ × ℕ) := f d.1 * (d.1:ℂ)^s * (g d.2 * (d.2:ℂ)^s)
  have hs : ∀ i ∈ S, b i ∈ Icc 1 (K*L) := by
    intro i hi
    simp only [S,mem_product,mem_Icc] at hi
    exact mem_Icc.mpr ⟨Nat.mul_pos hi.1.1 hi.2.1,Nat.mul_le_mul hi.1.2 hi.2.2⟩
  rw [sum_mul_sum, ← sum_product']
  change _ = ∑ d ∈ S, w d
  rw [← sum_fiberwise_of_maps_to hs]
  refine sum_congr rfl fun d hd => ?_
  have hd' := Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hd).1
  have hi : S.filter (fun i => b i = d) ⊆ d.divisorsAntidiagonal :=
    fun i h => Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp h).2,hd'⟩
  rw [ArithmeticFunction.mul_apply, sum_mul, ← sum_subset hi]
  · refine sum_congr rfl fun i h => ?_
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    simp only [S,mem_product,mem_Icc] at h₁
    rw [← h₂]
    unfold w b
    rw [mul_cpow (Nat.one_le_iff_ne_zero.mp h₁.1.1) (Nat.one_le_iff_ne_zero.mp h₁.2.1)]
    ring
  intro i h h'
  obtain ⟨_,_,hm,_⟩ := factor h
  by_cases h₁ : f i.1 = 0
  · simp [h₁]
  by_cases h₂ : g i.2 = 0
  · simp [h₂]
  have hx : i.1 ≠ 0 ∧ i.2 ≠ 0 := by
    apply not_or.mp
    rw [← mul_eq_zero,hm]; exact hd'
  exact (h' (mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hx.1,hf _ h₁⟩,
     mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hx.2,hg _ h₂⟩⟩,hm⟩)).elim

theorem eval_mul {f g : ArithmeticFunction ℂ} {K L N : ℕ}
    (hf : Supported f K) (hg : Supported g L)
    (hK : 0 < K) (hL : 0 < L) (h : K*L ≤ N) (y : ℝ) :
    eval N (f*g) y = eval N f y * eval N g y := by
  rw [← eval_extend (hf.mul hg) h, ← eval_extend hf ((Nat.le_mul_of_pos_right _ hL).trans h),
    ← eval_extend hg ((Nat.le_mul_of_pos_left _ hK).trans h)]
  exact sum_mul_support hf hg (-1/2-Complex.I*y)

theorem eval_pow {f : ArithmeticFunction ℂ} {K N : ℕ}
    (hf : Supported f K) (hK : 0 < K) (k : ℕ) (h : K^k ≤ N) (y : ℝ) :
    eval N (f^k) y = (eval N f y)^k := by
  induction k with
  | zero =>
    rw [pow_zero,pow_zero] at *
    simp [eval,poly,ArithmeticFunction.one_apply,h]
  | succ k ih =>
    rw [pow_succ] at h
    rw [pow_succ,pow_succ,eval_mul (hf.pow k) hf (by positivity) hK h,
      ih ((Nat.le_mul_of_pos_right _ hK).trans h)]

end Shift20.Dir
