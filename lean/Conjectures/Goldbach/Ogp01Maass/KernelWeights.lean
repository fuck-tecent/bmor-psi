import Conjectures.Goldbach.Ogp01Maass.KernelWindow
import Conjectures.Goldbach.Ogp01Maass.KernelSeries
import Conjectures.Goldbach.Ogp01Maass.KernelMesh

noncomputable section
namespace MaassReduction.Harcos.KernelAux
open Finset Filter MaassMode
open scoped Topology ContDiff

variable {f : ℂ → ℂ} (w : Window f)

def Window.size (i : ℕ) := w.b^(i+1)
def Window.node (i : ℕ) := w.z / (w.size i : ℂ)
def Window.seq (W : ℝ → ℝ) (r i : ℕ) :=
  coeff (w.size i) (w.shape W (r*w.size i))

lemma Window.size_ge (i : ℕ) : 1 ≤ w.size i := one_le_pow₀ w.hb.le
lemma Window.size_pos (i : ℕ) : 0 < w.size i := zero_lt_one.trans_le (w.size_ge i)
lemma Window.node_pos (i : ℕ) : 0 < (w.node i).im := by
  rw [node,Complex.div_ofReal_im]
  exact div_pos w.hz (w.size_pos i)

lemma Window.profile_eq (x : ℝ) :
    w.profile x * wave f w.z x = ((Real.sqrt x * tile w.b x : ℝ) : ℂ) := by
  by_cases h : x ∈ Set.Icc w.l 1
  · rw [profile,mul_assoc,inv_mul_cancel₀ (w.nz x h),mul_one]
  · have h' : x ≤ w.l ∨ 1 ≤ x := by simp only [Set.mem_Icc] at h; grind
    rw [w.out h',tile_out w.hb w.small h']
    simp

lemma Window.term (W : ℝ → ℝ) (r i n : ℕ) :
    w.seq W r i n * mode (horizontal f (n*w.node i)) 1 =
      ((W (r*n) : ℂ) * Real.sqrt n) * tile w.b (n/w.size i) := by
  let Y := w.size i
  have hp : 0 < Y := w.size_pos i
  have he : mode (horizontal f (n*w.node i)) 1 = wave f w.z (n/Y) := by
    unfold wave node
    push_cast
    rw [show (n:ℂ)*(w.z/(w.size i:ℂ)) = (n:ℂ)/Y*w.z by unfold Y; ring]
  rw [he]
  change ((Real.sqrt Y:ℂ) * ((W (r*Y*(n/Y)):ℂ) * w.profile (n/Y))) *
      wave f w.z (n/Y) = _ * (tile w.b (n/Y) : ℂ)
  rw [show (r:ℝ)*Y*(n/Y) = r*n by field_simp,mul_assoc,mul_assoc,w.profile_eq]
  have hs : Real.sqrt Y * Real.sqrt (n/Y) = Real.sqrt n := by
    rw [← Real.sqrt_mul hp.le,mul_div_cancel₀ _ hp.ne']
  push_cast
  rw [← hs]
  push_cast
  ring

lemma Window.reconstruct (W : ℝ → ℝ) (r m n : ℕ) (hn : 1 ≤ n)
    (hu : w.b*n ≤ w.b^m) :
    ∑ i ∈ range m, w.seq W r i n * mode (horizontal f (n*w.node i)) 1 =
      (W (r*n):ℂ)*Real.sqrt n := by
  simp_rw [w.term]
  rw [← mul_sum,← Complex.ofReal_sum]
  unfold size
  rw [tile_sum w.hb (by exact_mod_cast hn : (1:ℝ) ≤ n) hu,Complex.ofReal_one,mul_one]

lemma Window.decay_all (D : ℕ → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {W M U}, Test D M U W → 1 ≤ M → 0 < U →
      ∀ {T r : ℕ}, 0 < r → (∀ n : ℕ, T < n → W (r*n) = 0) →
      ∀ i : ℕ, ∀ t : ℝ, |t| ≤ 1/2 →
        (1+w.size i*|t|)^2 * ‖kernel T (w.seq W r i) t‖ ≤
          16*(C*M^2)*Real.sqrt (w.size i)*w.size i := by
  obtain ⟨C,hc,h⟩ := w.bounds D
  refine ⟨C,hc,?_⟩
  intro W M U ht hm hu T r hr hend i t h₁
  have hp := w.size_pos i
  refine decay (w.size_ge i) (w.shape_reg ht.1 _) (fun _ hx => w.shape_zero hx)
    (h ht hm hu (by positivity)) ?_ h₁
  intro n hn
  rw [shape,Pi.mul_apply,show (r:ℝ)*w.size i*(n/w.size i) = r*n by field_simp,
    hend n hn,Complex.ofReal_zero,zero_mul]

lemma weighted_point {a V S X Y B F : ℝ} (ha : 0 < a) (hv : 0 ≤ V) (hs : 0 < S)
    (hf : 0 ≤ F) (hd : a^2 * V ≤ B*S*Y) (hw : S*F ≤ X*a) :
    a*(V*F) ≤ B*X*Y := by
  apply le_of_mul_le_mul_left _ (mul_pos ha hs)
  calc
    _ = (a^2*V)*(S*F) := by ring
    _ ≤ (B*S*Y)*(X*a) := mul_le_mul hd hw (mul_nonneg hs.le hf)
      ((mul_nonneg (sq_nonneg _) hv).trans hd)
    _ = _ := by ring

set_option maxHeartbeats 700000 in
lemma Window.weighted {m L T : ℕ} {C M X : ℝ} (hc : 0 < C) (hx : 0 ≤ X)
    (hl : w.b^m ≤ (L:ℝ)) {c : ℕ → ℕ → ℂ} {F : ℕ × ℕ → ℝ}
    (hd : ∀ i : ℕ, ∀ t : ℝ, |t| ≤ 1/2 →
        (1+w.size i*|t|)^2 * ‖kernel T (c i) t‖ ≤
          16*(C*M^2)*Real.sqrt (w.size i)*w.size i)
    (hw : ∀ i ∈ range m, ∀ j : ℕ, 0 ≤ F (i,j) ∧
      Real.sqrt (w.size i)*F (i,j) ≤ X*(1+w.size i*|mesh L j|)) :
    (∑ v ∈ range m ×ˢ range L, ‖sampleC T L c v‖ * F v) ≤
      48*w.b*C*((m:ℝ)+1)^2*M^2*X := by
  have hb := w.hb
  have hb' : 0 < w.b := by linarith
  rw [sum_product]
  refine (sum_le_card_nsmul _ _ (((m:ℝ)+1)*3*w.b*(16*(C*M^2)*X)) ?_).trans ?_
  · intro i hi
    have hy : w.size i ≤ w.b^m := pow_le_pow_right₀ hb.le (mem_range.mp hi)
    have hp := w.size_pos i
    let u (j : ℕ) := ‖kernel T (c i) (mesh L j)‖ * F (i,j)
    have hu (j : ℕ) (hj : j ∈ range L) : 0 ≤ u j ∧
        (1+w.size i*|mesh L j|)*u j ≤ 16*(C*M^2)*X*w.size i := by
      obtain ⟨hf,hf'⟩ := hw i hi j
      exact ⟨mul_nonneg (norm_nonneg _) hf,
        weighted_point (by positivity) (norm_nonneg _) (Real.sqrt_pos.mpr hp) hf
          (hd i _ (mesh_abs hj)) hf'⟩
    refine le_trans ?_ (mesh_sum (w.size_ge i) (hy.trans hl) hb hy (by positivity) hu)
    apply sum_le_sum
    intro j hj
    simp only [sampleC,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
      (show 0 ≤ 1/(L:ℝ) by positivity),mul_assoc,u,le_refl]
  · rw [card_range,nsmul_eq_mul]
    calc
      _ ≤ ((m:ℝ)+1)*(((m:ℝ)+1)*3*w.b*(16*(C*M^2)*X)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring

end MaassReduction.Harcos.KernelAux
end

