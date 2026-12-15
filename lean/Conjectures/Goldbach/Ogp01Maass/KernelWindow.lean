import Conjectures.Goldbach.Ogp01Maass.KernelTransfer

noncomputable section
namespace MaassReduction.Harcos.KernelAux
open Finset Filter MaassMode
open scoped Topology ContDiff

def wave (f : ℂ → ℂ) (z : ℂ) (x : ℝ) := mode (horizontal f (x*z)) 1

lemma wave_smooth {N : ℕ} {χ : DirichletCharacter ℂ N} {f : ℂ → ℂ} {a : ℕ → ℂ}
    (H : Form χ f a) {z : ℂ} (hz : 0 < z.im) :
    ContDiffOn ℝ 2 (wave f z) (Set.Ioi 0) := by
  apply ContDiffOn.parametric_intervalIntegral (n := 2)
    (f := fun x t : ℝ => e (↑(1:ℕ)*t) * f (x*z+t)) isOpen_Ioi
  unfold Function.uncurry
  apply ContDiffOn.mul
  · unfold e
    simp only [← Complex.ofRealCLM_apply]
    fun_prop
  · apply H.smooth.comp
    · simp only [← Complex.ofRealCLM_apply]
      fun_prop
    · intro p hp
      have h : 0 < p.1 := hp.1
      simpa using mul_pos h hz

def rise (b x : ℝ) := Real.smoothTransition ((b*x-1)/(b-1))

lemma rise_zero {b x : ℝ} (hb : 1 < b) (hx : b*x ≤ 1) : rise b x = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

lemma rise_one {b x : ℝ} (hb : 1 < b) (hx : 1 ≤ x) : rise b x = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith : 0 < b-1)).2 (by nlinarith))

def tile (b x : ℝ) : ℝ := rise b (b*x) - rise b x

lemma tile_out {b l x : ℝ} (hb : 1 < b) (hl : b^2*l ≤ 1)
    (hx : x ≤ l ∨ 1 ≤ x) : tile b x = 0 := by
  unfold tile
  have hb' : 0 < b := by linarith
  rcases hx with h|h
  · have ht : b*(b*x) ≤ 1 := by
      rw [← mul_assoc, ← sq]
      exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans hl
    rw [rise_zero hb ht, rise_zero hb (show b*x ≤ 1 by
      by_contra! h'
      nlinarith [one_lt_mul_of_lt_of_le hb h'.le]), sub_self]
  · rw [rise_one hb (one_le_mul_of_one_le_of_one_le hb.le h), rise_one hb h, sub_self]

lemma tile_sum {b : ℝ} (hb : 1 < b) {m : ℕ} {x : ℝ} (hx : 1 ≤ x)
    (hu : b*x ≤ b^m) : ∑ i ∈ range m, tile b (x/b^(i+1)) = 1 := by
  have h : 0 < b := by linarith
  have he (i : ℕ) : tile b (x/b^(i+1)) = rise b (x/b^i) - rise b (x/b^(i+1)) := by
    rw [tile,pow_succ,show b*(x/(b^i*b)) = x/b^i by field_simp]
  simp_rw [he]
  rw [sum_range_sub',pow_zero,div_one,rise_one hb hx,rise_zero hb
    (by rw [← mul_div_assoc]; exact (div_le_one (by positivity)).mpr hu),sub_zero]

structure Window (f : ℂ → ℂ) where
  z : ℂ
  hz : 0 < z.im
  b : ℝ
  hb : 1 < b
  l : ℝ
  hl : 0 < l
  small : b^2*l ≤ 1
  nz : ∀ x ∈ Set.Icc l 1, wave f z x ≠ 0
  smooth : ContDiffOn ℝ 2 (wave f z) (Set.Ioi 0)

lemma window_exists {N : ℕ} {χ : DirichletCharacter ℂ N} {f : ℂ → ℂ} {a : ℕ → ℂ}
    (H : Form χ f a) (hn : Normalized f a) : Nonempty (Window f) := by
  obtain ⟨z,hz,h⟩ := hn.1
  obtain ⟨l,c,hl,hu,hc,hw⟩ := window H.smooth.continuousOn hz h
  have hs : 1 < Real.sqrt (1/l) := by
    rw [Real.lt_sqrt (by norm_num),one_pow,one_lt_div hl]; exact hu
  exact ⟨⟨z,hz,_,hs,l,hl,by rw [Real.sq_sqrt (by positivity),one_div,inv_mul_cancel₀ hl.ne'],
    fun x hx => norm_pos_iff.mp (hc.trans_le (hw x hx.1 hx.2)),wave_smooth H hz⟩⟩

variable {f : ℂ → ℂ} (w : Window f)

def Window.profile (x : ℝ) : ℂ :=
  (Real.sqrt x * tile w.b x : ℝ) * (wave f w.z x)⁻¹

lemma Window.out {x : ℝ} (h : x ≤ w.l ∨ 1 ≤ x) : w.profile x = 0 := by
  simp [profile,tile_out w.hb w.small h]

lemma Window.away {x : ℝ} (h : x ∉ Set.Icc w.l 1) :
    w.profile =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds h] with t ht
  exact w.out (by simp only [Set.mem_compl_iff,Set.mem_Icc] at ht; grind)

lemma Window.reg : ContDiff ℝ 2 w.profile := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h : x ∈ Set.Icc w.l 1
  · have hx := w.hl.trans_le h.1
    have ht : ContDiff ℝ 2 (rise w.b) :=
      Real.smoothTransition.contDiff.comp (by fun_prop)
    have hd : ContDiff ℝ 2 (tile w.b) :=
      (ht.comp (contDiff_const.mul contDiff_id)).sub ht
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp x
      ((contDiffAt_id.sqrt hx.ne').mul hd.contDiffAt)).mul
        ((w.smooth.contDiffAt (isOpen_Ioi.mem_nhds hx)).inv (w.nz x h))
  · exact contDiffAt_const.congr_of_eventuallyEq (w.away h)

lemma lift_deriv {W : ℝ → ℝ} (hw : ContDiff ℝ ∞ W) (i : ℕ) :
    iteratedDeriv i (fun x => (W x : ℂ)) = fun x => ((iteratedDeriv i W x : ℝ) : ℂ) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iteratedDeriv_succ,ih,iteratedDeriv_succ]
    funext x
    exact (((hw.of_le (by simp : ((i+1:ℕ):ℕ∞ω) ≤ ∞)).differentiable_iteratedDeriv i
      (by exact_mod_cast Nat.lt_succ_self i) x).hasDerivAt.ofReal_comp).deriv

def Window.shape (W : ℝ → ℝ) (A : ℝ) : ℝ → ℂ :=
  (fun x => (W (A*x) : ℂ)) * w.profile

lemma Window.shape_reg {W : ℝ → ℝ} (hw : ContDiff ℝ ∞ W) (A : ℝ) :
    ContDiff ℝ 2 (w.shape W A) :=
  (Complex.ofRealCLM.contDiff.comp ((hw.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).comp
    (contDiff_const.mul contDiff_id))).mul w.reg

lemma Window.shape_zero {W : ℝ → ℝ} {A x : ℝ} (h : x ≤ 0 ∨ 1 ≤ x) :
    w.shape W A x = 0 := by
  simp [shape,w.out (h.imp_left fun h' => h'.trans w.hl.le)]

lemma test_bound {D : ℕ → ℝ} {M U A x l : ℝ} {W : ℝ → ℝ}
    (ht : Test D M U W) (hm : 1 ≤ M) (hu : 0 < U) (ha : 0 < A)
    (hl : 0 < l) (hx : l ≤ x) (i : ℕ) (hi : i ≤ 2) :
    ‖iteratedDeriv i (fun y => (W (A*y) : ℂ)) x‖ ≤ |D i| / l^i * M^2 := by
  have hp := hl.trans_le hx
  have hw : ContDiff ℝ ∞ (fun y => W (A*y)) := ht.1.comp (contDiff_const.mul contDiff_id)
  rw [lift_deriv hw,Complex.norm_real,Real.norm_eq_abs,
    iteratedDeriv_comp_const_mul (ht.1.of_le (by simp) : ContDiff ℝ i W),
    abs_mul,abs_of_pos (pow_pos ha i),div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have hb := ht.2 i (A*x) (mul_pos ha hp)
  calc
    _ = (A*l)^i * |iteratedDeriv i W (A*x)| := by rw [mul_pow]; ring
    _ ≤ (A*x)^i * |iteratedDeriv i W (A*x)| := by gcongr
    _ ≤ D i * M^i := (le_mul_of_one_le_left (by positivity)
      (by simpa using (div_nonneg (mul_pos ha hp).le hu.le) :
        1 ≤ 1+A*x/U)).trans hb
    _ ≤ _ := mul_le_mul (le_abs_self _) (pow_le_pow_right₀ hm hi) (by positivity) (abs_nonneg _)

set_option maxHeartbeats 750000 in
lemma Window.order_bound (D : ℕ → ℝ) (n : ℕ) (hn : n ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {W M U A}, Test D M U W → 1 ≤ M → 0 < U → 0 < A →
      ∀ x, ‖iteratedDeriv n (w.shape W A) x‖ ≤ C * M^2 := by
  have hs (j : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ (j ≤ 2 → ∀ x ∈ Set.Icc w.l 1,
      ‖iteratedDeriv j w.profile x‖ ≤ c) := by
    by_cases hj : j ≤ 2
    · have he := w.reg.continuous_iteratedDeriv j (by exact_mod_cast hj)
      obtain ⟨c,hc⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (s := Set.Icc w.l 1) he.continuousOn
      exact ⟨max 0 c,le_max_left _ _,fun _ x hx => (hc x hx).trans (le_max_right _ _)⟩
    · exact ⟨0,le_rfl,fun h => (hj h).elim⟩
  choose B hB hB' using hs
  let C := ∑ i ∈ range (n+1), (n.choose i : ℝ) * (|D i| / w.l^i) * B (n-i)
  have hl := w.hl
  have hc : 0 ≤ C := sum_nonneg fun i _ => mul_nonneg (by positivity) (hB _)
  refine ⟨C,hc,?_⟩
  intro W M U A ht hm hu ha x
  by_cases hx : x ∈ Set.Icc w.l 1
  · have hd : ContDiff ℝ n (fun y => (W (A*y) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp ((ht.1.of_le (by simp)).comp
        (contDiff_const.mul contDiff_id))
    have hp : ContDiff ℝ n w.profile := w.reg.of_le (by exact_mod_cast hn)
    rw [shape,iteratedDeriv_mul hd.contDiffAt hp.contDiffAt]
    unfold C
    rw [sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
    have hi' : i ≤ 2 := (Nat.le_of_lt_succ (mem_range.mp hi)).trans hn
    rw [norm_mul,norm_mul,Complex.norm_natCast]
    refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left
      (test_bound ht hm hu ha hl hx.1 i hi') (Nat.cast_nonneg _))
      (hB' (n-i) (by omega) x hx) (norm_nonneg _) (by positivity)) ?_
    exact le_of_eq (by ring)
  · have he : w.shape W A =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [w.away hx] with y hy
      simp [shape,hy]
    rw [he.iteratedDeriv_eq n,iteratedDeriv_const]
    split <;> simp <;> positivity

lemma Window.bounds (D : ℕ → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {W M U A}, Test D M U W → 1 ≤ M → 0 < U → 0 < A →
      ∀ x, ‖w.shape W A x‖ ≤ C * M^2 ∧ ‖deriv (deriv (w.shape W A)) x‖ ≤ C * M^2 := by
  obtain ⟨c,hc,h⟩ := w.order_bound D 0 (by decide)
  obtain ⟨d,hd,g⟩ := w.order_bound D 2 le_rfl
  refine ⟨1+c+d,by positivity,?_⟩
  intro W M U A ht hm hu ha x
  have h₀ := h ht hm hu ha x
  have h₂ := g ht hm hu ha x
  rw [iteratedDeriv_zero] at h₀
  rw [show 2 = 1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one] at h₂
  exact ⟨h₀.trans (by gcongr; linarith),h₂.trans (by gcongr; linarith)⟩

end MaassReduction.Harcos.KernelAux
end

