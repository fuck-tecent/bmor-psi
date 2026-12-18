import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Conjectures.ArxivProblems.KrzyzCoefficients.Part12

/-
Mira and contributors, Krzyz coefficient conjecture.
https://github.com/Mira-Cult/math/tree/7f4b795ce07c9d5318fa052b767281559d46b321/notes/analysis/krzyz/lean

MIT License

Copyright (c) 2026 Mira and the respective contributors

Permission is hereby granted, free of charge, to any person obtaining a copy of this software and
associated documentation files (the 'Software'), to deal in the Software without restriction, including
without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the
following conditions:

The above copyright notice and this permission notice shall be included in all copies or substantial
portions of the Software.

THE SOFTWARE IS PROVIDED 'AS IS', WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT
LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO
EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER
IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE
USE OR OTHER DEALINGS IN THE SOFTWARE.
-/

/- Original module Krzyz.GraphOrder. -/
section SourceGraphOrder

open Complex Set Filter Topology
section
noncomputable section
namespace Krzyz.Phase

variable {n N : ℕ} {f : ℂ → ℂ}

def graphPoint (w : ℝ → ℝ) (x : ℝ) : ℂ := (x : ℂ) + (w x : ℂ) * I

def chi (a : Atoms N f) (n : ℕ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  (Q a n (graphPoint w x)).re

lemma continuous_graphPoint {w : ℝ → ℝ} (hw : Continuous w) :
    Continuous (graphPoint w) := by
  unfold graphPoint
  fun_prop

lemma continuous_chi (a : Atoms N f) (n : ℕ) (w : ℝ → ℝ)
    (hw : Continuous w) (hreg : ∀ x, RegularAt a n (graphPoint w x)) :
    Continuous (chi a n w) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact Complex.continuous_re.continuousAt.comp
    ((analytic_Q a (hreg x)).continuousAt.comp
      ((continuous_graphPoint hw).continuousAt))

lemma graphPoint_periodic (w : ℝ → ℝ) (n : ℕ)
    (hw : ∀ x, w (x + period n) = w x) (x : ℝ) :
    graphPoint w (x + period n) = graphPoint w x + period n := by
  simp only [graphPoint, hw]
  push_cast
  ring

lemma chi_periodic (a : Atoms N f) (n : ℕ) (hn : 1 ≤ n)
    (w : ℝ → ℝ) (hw : ∀ x, w (x + period n) = w x) (x : ℝ) :
    chi a n w (x + period n) = chi a n w x + period n := by
  rw [chi, graphPoint_periodic w n hw, periodic a hn]
  simp [chi]

private lemma primary_horizontal_strictMono (a : Atoms N f) (n : ℕ) (hn : 1 ≤ n)
    {X : ℂ → ℂ} (hX : IsPrimary a n X) {ε : ℝ} (hε : 0 < ε) :
    StrictMono (fun t : ℝ => (X ((t : ℂ) + (ε : ℂ) * I)).re) := by
  apply strictMono_of_deriv_pos
  intro t
  have hq : ((t : ℂ) + (ε : ℂ) * I) ∈ Krzyz.Slit.upper := by
    simpa [Krzyz.Slit.upper, Complex.add_im, Complex.mul_im] using hε
  have hdX : HasDerivAt (fun q : ℂ => X (q + (ε : ℂ) * I))
      (deriv X ((t : ℂ) + (ε : ℂ) * I)) (t : ℂ) := by
    convert ((hX.1 _ hq).differentiableAt.hasDerivAt).comp (t : ℂ)
      ((hasDerivAt_id' (t : ℂ)).add_const ((ε : ℂ) * I)) using 1
      <;> simp [Function.comp_def]
  have hd : HasDerivAt
      (fun s : ℝ => (X ((s : ℂ) + (ε : ℂ) * I)).re)
      (deriv X ((t : ℂ) + (ε : ℂ) * I)).re t := by
    convert HasDerivAt.real_of_complex (z := t) hdX using 1
  rw [hd.deriv]
  exact (hX.derivative hn hq).2

def verticalPoint (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * I

private lemma continuous_verticalPoint (x : ℝ) : Continuous (verticalPoint x) := by
  unfold verticalPoint
  fun_prop

private lemma verticalPoint_graph (w : ℝ → ℝ) (x : ℝ) :
    verticalPoint x (w x) = graphPoint w x := rfl

private lemma verticalPoint_im (x y : ℝ) : (verticalPoint x y).im = y := by
  simp [verticalPoint]

private lemma near_graph_lift (a : Atoms N f) (n : ℕ) (hn : 1 ≤ n)
    (w : ℝ → ℝ) (hw0 : ∀ x, 0 ≤ w x)
    (hreg : ∀ x, RegularAt a n (graphPoint w x))
    (htrace : ∀ x, (Q a n (graphPoint w x)).im = 0)
    (hside : ∀ x y, w x < y → 0 < (Q a n (verticalPoint x y)).im)
    (x : ℝ) (U : Set ℂ) (hU : IsOpen U) (hUg : Q a n (graphPoint w x) ∈ U) :
    ∃ εmax : ℝ, 0 < εmax ∧ ∀ ε : ℝ, 0 < ε → ε < εmax →
      ∃ y : ℝ, w x < y ∧ (Q a n (verticalPoint x y)).im = ε ∧
        Q a n (verticalPoint x y) ∈ U := by
  have hcont : ContinuousAt (fun y : ℝ => Q a n (verticalPoint x y)) (w x) := by
    exact (analytic_Q a (by simpa [verticalPoint_graph] using hreg x)).continuousAt.comp
      ((continuous_verticalPoint x).continuousAt)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (hcont.eventually (hU.mem_nhds hUg))
  let y₀ := w x + δ / 2
  have hy₀ : w x < y₀ := by dsimp [y₀]; linarith
  have hy₀ball : y₀ ∈ Metric.ball (w x) δ := by
    simp only [Metric.mem_ball, Real.dist_eq]
    dsimp [y₀]
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hεmax : 0 < (Q a n (verticalPoint x y₀)).im := hside x y₀ hy₀
  refine ⟨(Q a n (verticalPoint x y₀)).im, hεmax, ?_⟩
  intro ε hε hε'
  have hci : ContinuousOn (fun y : ℝ => (Q a n (verticalPoint x y)).im)
      (Icc (w x) y₀) := by
    intro y hy
    have hregular : RegularAt a n (verticalPoint x y) := by
      by_cases he : y = w x
      · simpa [he, verticalPoint_graph] using hreg x
      · have hypos : 0 < y := by have := hw0 x; exact lt_of_le_of_lt this (lt_of_le_of_ne hy.1 (Ne.symm he))
        exact regular_nonreal a hn (by simpa [verticalPoint_im] using ne_of_gt hypos)
    exact (Complex.continuous_im.continuousAt.comp
      ((analytic_Q a hregular).continuousAt.comp
        ((continuous_verticalPoint x).continuousAt))).continuousWithinAt
  have him0 : (Q a n (verticalPoint x (w x))).im = 0 := by
    simpa [verticalPoint_graph] using htrace x
  have hmem : ε ∈ Icc ((Q a n (verticalPoint x (w x))).im)
      ((Q a n (verticalPoint x y₀)).im) := by
    rw [him0]
    exact ⟨le_of_lt hε, le_of_lt hε'⟩
  obtain ⟨y, hy, heq⟩ :=
    (intermediate_value_Icc (le_of_lt hy₀) hci hmem)
  have hygt : w x < y := by
    rcases hy with ⟨hyl, _⟩
    exact lt_of_le_of_ne hyl (by
      intro h
      subst y
      change (Q a n (verticalPoint x (w x))).im = ε at heq
      rw [him0] at heq
      linarith)
  refine ⟨y, hygt, heq, ?_⟩
  apply hball
  simp only [Metric.mem_ball, Real.dist_eq]
  rw [abs_of_nonneg (by linarith [hy.1])]
  dsimp [y₀] at hy
  linarith [hy.2]

theorem chi_mono (a : Atoms N f) (n : ℕ) (hn : 1 ≤ n)
    (w : ℝ → ℝ) (hw0 : ∀ x, 0 ≤ w x)
    (hreg : ∀ x, RegularAt a n (graphPoint w x))
    (htrace : ∀ x, (Q a n (graphPoint w x)).im = 0)
    (hside : ∀ x y, w x < y → 0 < (Q a n (verticalPoint x y)).im) :
    Monotone (chi a n w) := by
  obtain ⟨X, hX⟩ := primary a hn
  intro x y hxy
  by_contra hnot
  have hrev : chi a n w y < chi a n w x := lt_of_not_ge hnot
  let b := (chi a n w x + chi a n w y) / 2
  have hbx : b < chi a n w x := by dsimp [b]; linarith
  have hby : chi a n w y < b := by dsimp [b]; linarith
  let Ux : Set ℂ := {q | b < q.re}
  let Uy : Set ℂ := {q | q.re < b}
  have hUx : IsOpen Ux := isOpen_Ioi.preimage Complex.continuous_re
  have hUy : IsOpen Uy := isOpen_Iio.preimage Complex.continuous_re
  obtain ⟨εx, hεx, hliftx⟩ := near_graph_lift a n hn w hw0 hreg htrace hside x Ux hUx
    (by exact hbx)
  obtain ⟨εy, hεy, hlifty⟩ := near_graph_lift a n hn w hw0 hreg htrace hside y Uy hUy
    (by exact hby)
  let ε := min εx εy / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεx' : ε < εx := by dsimp [ε]; have := min_le_left εx εy; linarith
  have hεy' : ε < εy := by dsimp [ε]; have := min_le_right εx εy; linarith
  obtain ⟨yx, hyx, hix, hUx'⟩ := hliftx ε hε hεx'
  obtain ⟨yy, hyy, hiy, hUy'⟩ := hlifty ε hε hεy'
  let qx := Q a n (verticalPoint x yx)
  let qy := Q a n (verticalPoint y yy)
  have hqxr : b < qx.re := hUx'
  have hqyr : qy.re < b := hUy'
  have hqord : qy.re < qx.re := lt_trans hqyr hqxr
  have hqx : qx = (qx.re : ℂ) + (ε : ℂ) * I := by
    apply Complex.ext <;> simp [qx, hix]
  have hqy : qy = (qy.re : ℂ) + (ε : ℂ) * I := by
    apply Complex.ext <;> simp [qy, hiy]
  have hqxU : qx ∈ Krzyz.Slit.upper := by simpa [Krzyz.Slit.upper, qx, hix] using hε
  have hqyU : qy ∈ Krzyz.Slit.upper := by simpa [Krzyz.Slit.upper, qy, hiy] using hε
  have hzxU : verticalPoint x yx ∈ Krzyz.Slit.upper := by
    simpa [Krzyz.Slit.upper, verticalPoint_im] using lt_of_le_of_lt (hw0 x) hyx
  have hzyU : verticalPoint y yy ∈ Krzyz.Slit.upper := by
    simpa [Krzyz.Slit.upper, verticalPoint_im] using lt_of_le_of_lt (hw0 y) hyy
  have hXx : verticalPoint x yx = X qx :=
    (hX.2 qx hqxU).2.2.1 _ hzxU rfl
  have hXy : verticalPoint y yy = X qy :=
    (hX.2 qy hqyU).2.2.1 _ hzyU rfl
  have hmonoX := primary_horizontal_strictMono a n hn hX hε hqord
  change (X ((qy.re : ℂ) + (ε : ℂ) * I)).re <
    (X ((qx.re : ℂ) + (ε : ℂ) * I)).re at hmonoX
  rw [← hqy, ← hqx, ← hXy, ← hXx] at hmonoX
  simp [verticalPoint] at hmonoX
  exact (not_lt_of_ge hxy) hmonoX

theorem chi_strictMono (a : Atoms N f) (n : ℕ) (hn : 1 ≤ n)
    (w : ℝ → ℝ) (hw : Continuous w) (hw0 : ∀ x, 0 ≤ w x)
    (hreg : ∀ x, RegularAt a n (graphPoint w x))
    (htrace : ∀ x, (Q a n (graphPoint w x)).im = 0)
    (hside : ∀ x y, w x < y → 0 < (Q a n (verticalPoint x y)).im) :
    StrictMono (chi a n w) := by
  have hmono := chi_mono a n hn w hw0 hreg htrace hside
  intro x y hxy
  have hle : chi a n w x ≤ chi a n w y := hmono hxy.le
  by_contra hnot
  have heq : chi a n w x = chi a n w y :=
    le_antisymm hle (le_of_not_gt hnot)
  let z₀ := graphPoint w x
  let c := Q a n z₀
  have hflat : ∀ t ∈ Ioo x y, chi a n w t = chi a n w x := by
    intro t ht
    exact le_antisymm (by rw [heq]; exact hmono ht.2.le) (hmono ht.1.le)
  have hcl : x ∈ closure (Ioo x y) := by
    rw [closure_Ioo (ne_of_lt hxy)]
    exact left_mem_Icc.mpr hxy.le
  have hclimg : z₀ ∈ closure ((graphPoint w) '' (Ioo x y)) :=
    mem_closure_image (continuous_graphPoint hw).continuousAt hcl
  have hsubset : (graphPoint w) '' (Ioo x y) ⊆
      {z : ℂ | Q a n z = c} \ {z₀} := by
    rintro z ⟨t, ht, rfl⟩
    constructor
    · apply Complex.ext
      · simpa [chi, c, z₀] using hflat t ht
      · simp [htrace t, htrace x, c, z₀]
    · change graphPoint w t ≠ z₀
      intro he
      have hr := congrArg Complex.re he
      simp [graphPoint, z₀] at hr
      linarith [ht.1]
  have hclzero : z₀ ∈ closure ({z : ℂ | Q a n z = c} \ {z₀}) :=
    closure_mono hsubset hclimg
  have hfreq : ∃ᶠ z in 𝓝[≠] z₀, Q a n z = c :=
    mem_closure_ne_iff_frequently_within.mp hclzero
  have hev : ∀ᶠ z in 𝓝 z₀, Q a n z = c :=
    ((analytic_Q a (hreg x)).frequently_eq_iff_eventually_eq analyticAt_const).mp hfreq
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hev
  let z₁ := verticalPoint x (w x + δ / 2)
  have hz₁ : z₁ ∈ Metric.ball z₀ δ := by
    simp only [Metric.mem_ball, dist_eq_norm]
    change ‖((x : ℂ) + ((w x + δ / 2 : ℝ) : ℂ) * I) -
      ((x : ℂ) + (w x : ℂ) * I)‖ < δ
    have he : ((x : ℂ) + ((w x + δ / 2 : ℝ) : ℂ) * I) -
        ((x : ℂ) + (w x : ℂ) * I) = ((δ / 2 : ℝ) : ℂ) * I := by push_cast; ring
    rw [he, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith : 0 < δ / 2)]
    linarith
  have heq₁ : Q a n z₁ = c := hball hz₁
  have hpos : 0 < (Q a n z₁).im := by
    exact hside x (w x + δ / 2) (by linarith)
  rw [heq₁] at hpos
  have hzero : c.im = 0 := htrace x
  linarith

private lemma shift_nat {g : ℝ → ℝ} {P : ℝ} (h : ∀ x, g (x + P) = g x + P)
    (x : ℝ) (k : ℕ) : g (x + k * P) = g x + k * P := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      g (x + (k + 1 : ℕ) * P) = g ((x + k * P) + P) := by push_cast; congr 1; ring
      _ = g (x + k * P) + P := h _
      _ = g x + (k + 1 : ℕ) * P := by rw [ih]; push_cast; ring

private lemma shift_neg_nat {g : ℝ → ℝ} {P : ℝ} (h : ∀ x, g (x + P) = g x + P)
    (x : ℝ) (k : ℕ) : g (x - k * P) = g x - k * P := by
  have hback (t : ℝ) : g (t - P) = g t - P := by
    have ht := h (t - P)
    have he : t - P + P = t := by ring
    rw [he] at ht
    linarith
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      g (x - (k + 1 : ℕ) * P) = g ((x - k * P) - P) := by push_cast; congr 1; ring
      _ = g (x - k * P) - P := hback _
      _ = g x - (k + 1 : ℕ) * P := by rw [ih]; push_cast; ring

lemma shift_surjective {g : ℝ → ℝ} {P : ℝ} (hP : 0 < P)
    (h : ∀ x, g (x + P) = g x + P) (hc : Continuous g) (hm : Monotone g) :
    Function.Surjective g := by
  have htop : Tendsto g atTop atTop := hm.tendsto_atTop_atTop (by
    intro b
    obtain ⟨k, hk⟩ := exists_nat_gt ((b - g 0) / P)
    refine ⟨(k : ℝ) * P, ?_⟩
    have hkc : (b - g 0) / P < k := by exact_mod_cast hk
    have hbp : b - g 0 < (k : ℝ) * P := (div_lt_iff₀ hP).mp hkc
    have he := shift_nat h 0 k
    simp only [zero_add] at he
    rw [he]
    linarith)
  have hbot : Tendsto g atBot atBot := hm.tendsto_atBot_atBot (by
    intro b
    obtain ⟨k, hk⟩ := exists_nat_gt ((g 0 - b) / P)
    refine ⟨-(k : ℝ) * P, ?_⟩
    have hkc : (g 0 - b) / P < k := by exact_mod_cast hk
    have hbp : g 0 - b < (k : ℝ) * P := (div_lt_iff₀ hP).mp hkc
    have he := shift_neg_nat h 0 k
    simp only [zero_sub] at he
    rw [show -(k : ℝ) * P = -((k : ℝ) * P) by ring, he]
    linarith)
  exact hc.surjective htop hbot

noncomputable def chi_orderIso (a : Atoms N f) (n : ℕ) (hn : 1 ≤ n)
    (w : ℝ → ℝ) (hw : Continuous w)
    (hper : ∀ x, w (x + period n) = w x)
    (hw0 : ∀ x, 0 ≤ w x)
    (hreg : ∀ x, RegularAt a n (graphPoint w x))
    (htrace : ∀ x, (Q a n (graphPoint w x)).im = 0)
    (hside : ∀ x y, w x < y → 0 < (Q a n (verticalPoint x y)).im) :
    ℝ ≃o ℝ :=
  let hs := chi_strictMono a n hn w hw hw0 hreg htrace hside
  hs.orderIsoOfSurjective (chi a n w)
    (shift_surjective (by unfold period; positivity)
      (chi_periodic a n hn w hper) (continuous_chi a n w hw hreg) hs.monotone)

@[simp] theorem chi_orderIso_apply (a : Atoms N f) (n : ℕ) (hn : 1 ≤ n)
    (w : ℝ → ℝ) (hw : Continuous w)
    (hper : ∀ x, w (x + period n) = w x)
    (hw0 : ∀ x, 0 ≤ w x)
    (hreg : ∀ x, RegularAt a n (graphPoint w x))
    (htrace : ∀ x, (Q a n (graphPoint w x)).im = 0)
    (hside : ∀ x y, w x < y → 0 < (Q a n (verticalPoint x y)).im)
    (x : ℝ) :
    chi_orderIso a n hn w hw hper hw0 hreg htrace hside x = chi a n w x := rfl

end Krzyz.Phase
end
end

end SourceGraphOrder

/- Original module Krzyz.GraphLimit. -/
section SourceGraphLimit

open Complex Filter Topology Set Metric
section
noncomputable section
namespace Krzyz.Phase

variable {N : ℕ} {f : ℂ → ℂ}

private def point (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * I

private lemma point_re (x y : ℝ) : (point x y).re = x := by simp [point]
private lemma point_im (x y : ℝ) : (point x y).im = y := by simp [point]
private lemma point_add_period (n : ℕ) (x y : ℝ) :
    point (x + period n) y = point x y + period n := by
  simp [point]
  ring

private lemma regular_epigraph (a : Atoms N f) (n : ℕ) (hn : 1 ≤ n)
    (w : ℝ → ℝ) (hw0 : ∀ x, 0 ≤ w x)
    (hreg : ∀ x, RegularAt a n (point x (w x)))
    (x y : ℝ) (hy : w x ≤ y) : RegularAt a n (point x y) := by
  by_cases hzero : y = 0
  · have he : w x = 0 := le_antisymm (hzero ▸ hy) (hw0 x)
    simpa [hzero, he] using hreg x
  · have hypos : 0 < y := lt_of_le_of_ne (le_trans (hw0 x) hy) (Ne.symm hzero)
    exact regular_nonreal a hn (by simpa [point_im] using hypos.ne')

private lemma graph_period_pos (n : ℕ) (hn : 1 ≤ n) : 0 < period n := by
  unfold period
  positivity

private def lowSet (n : ℕ) (w : ℝ → ℝ) (H : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc 0 (period n) ∧ p.2 ∈ Icc 0 H ∧ w p.1 ≤ p.2}

private lemma lowSet_compact (n : ℕ) (w : ℝ → ℝ) (H : ℝ) (hw : Continuous w) :
    IsCompact (lowSet n w H) := by
  have hr : IsCompact (Icc (0:ℝ) (period n) ×ˢ Icc (0:ℝ) H) :=
    isCompact_Icc.prod isCompact_Icc
  have hc : IsClosed {p : ℝ × ℝ | w p.1 ≤ p.2} :=
    isClosed_le (hw.comp continuous_fst) continuous_snd
  simpa [lowSet, Set.prod, Set.inter_def, Prod.le_def, and_assoc, and_left_comm, and_comm] using hr.inter_right hc

private lemma Y_continuousOn_lowSet (a : Atoms N f) (n : ℕ) (hn : 1 ≤ n)
    (w : ℝ → ℝ) (hw0 : ∀ x, 0 ≤ w x)
    (hreg : ∀ x, RegularAt a n (point x (w x))) (H : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => Y a n (point p.1 p.2)) (lowSet n w H) := by
  intro p hp
  have hy : w p.1 ≤ p.2 := hp.2.2
  have hr := regular_epigraph a n hn w hw0 hreg p.1 p.2 hy
  have hQ := (analytic_Q a hr).continuousAt
  have hY : ContinuousAt (Y a n) (point p.1 p.2) := by
    have h := continuousAt_id.sub hQ
    convert h using 1
    funext z
    simp [Q]
  have hpoint : ContinuousAt (fun p : ℝ × ℝ => point p.1 p.2) p := by
    unfold point
    fun_prop
  exact (hY.comp (f := fun p : ℝ × ℝ => point p.1 p.2) hpoint).continuousWithinAt

private lemma Y_low_bounded (a : Atoms N f) (n : ℕ) (hn : 1 ≤ n)
    (w : ℝ → ℝ) (hw : Continuous w) (hw0 : ∀ x, 0 ≤ w x)
    (hreg : ∀ x, RegularAt a n (point x (w x))) (H : ℝ) :
    ∃ C : ℝ, ∀ x y : ℝ, x ∈ Icc 0 (period n) → 0 ≤ y → y ≤ H →
      w x ≤ y → ‖Y a n (point x y)‖ ≤ C := by
  have hcompact := lowSet_compact n w H hw
  have hcont := Y_continuousOn_lowSet a n hn w hw0 hreg H
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp
    (hcompact.image_of_continuousOn hcont).isBounded
  refine ⟨C, ?_⟩
  intro x y hx hy0 hyH hwy
  exact hC _ ⟨(x, y), ⟨hx, ⟨hy0, hyH⟩, hwy⟩, rfl⟩

private lemma reduce_x (a : Atoms N f) (n : ℕ) (hn : 1 ≤ n)
    (w : ℝ → ℝ) (hwper : ∀ x, w (x + period n) = w x)
    (x y : ℝ) : ∃ u ∈ Icc 0 (period n), w u = w x ∧
      Y a n (point u y) = Y a n (point x y) := by
  let g : ℝ → ℝ × ℂ := fun t => (w t, lift n (point t y))
  have hp : Function.Periodic g (period n) := by
    intro t
    dsimp [g]
    rw [hwper t, point_add_period, lift_periodic hn]
  obtain ⟨u, hu, hg⟩ := hp.exists_mem_Ico₀ (graph_period_pos n hn) x
  have hw : w x = w u := congrArg Prod.fst hg
  have hl : lift n (point x y) = lift n (point u y) := congrArg Prod.snd hg
  refine ⟨u, Ico_subset_Icc_self hu, hw.symm, ?_⟩
  change diskY a (lift n (point u y)) = diskY a (lift n (point x y))
  exact congrArg (diskY a) hl.symm

private lemma high_lift (n : ℕ) (hn : 1 ≤ n) (x y : ℝ)
    (hy : (n : ℝ) * Real.log 2 ≤ y) :
    lift n (point x y) ∈ closedBall (0 : ℂ) (1 / 2) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hdiv : Real.log 2 ≤ y / (n : ℝ) := (le_div_iff₀ hnpos).mpr (by nlinarith)
  rw [mem_closedBall, dist_zero_right, lift_norm, point_im]
  calc
    Real.exp (-y / n) ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by simpa [neg_div] using neg_le_neg hdiv)
    _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num

private lemma Y_high_bounded (a : Atoms N f) (n : ℕ) (hn : 1 ≤ n) :
    ∃ C : ℝ, ∀ x y : ℝ, (n : ℝ) * Real.log 2 ≤ y →
      ‖Y a n (point x y)‖ ≤ C := by
  let K : Set ℂ := closedBall 0 (1 / 2)
  have hcont : ContinuousOn (diskY a) K := by
    intro z hz
    have hz' : z ∈ ball (0 : ℂ) 1 := by
      have hzle : ‖z‖ ≤ (1 / 2 : ℝ) := by simpa [K] using hz
      simp only [mem_ball, dist_zero_right]
      linarith
    exact (analytic_diskY a z hz').continuousAt.continuousWithinAt
  have hK : IsCompact K := isCompact_closedBall (0 : ℂ) (1 / 2)
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp
    ((hK.image_of_continuousOn hcont).isBounded)
  refine ⟨C, ?_⟩
  intro x y hy
  change ‖diskY a (lift n (point x y))‖ ≤ C
  exact hC _ ⟨_, high_lift n hn x y hy, rfl⟩

theorem Y_epigraph_bounded (a : Atoms N f) (n : ℕ) (hn : 1 ≤ n)
    (w : ℝ → ℝ) (hw : Continuous w)
    (hwper : ∀ x, w (x + period n) = w x)
    (hw0 : ∀ x, 0 ≤ w x)
    (hreg : ∀ x : ℝ, RegularAt a n ((x : ℂ) + (w x : ℂ) * I)) :
    ∃ C : ℝ, ∀ z : ℂ, w z.re ≤ z.im → ‖Y a n z‖ ≤ C := by
  let H : ℝ := (n : ℝ) * Real.log 2
  obtain ⟨C₁, hC₁⟩ := Y_low_bounded a n hn w hw hw0 hreg H
  obtain ⟨C₂, hC₂⟩ := Y_high_bounded a n hn
  refine ⟨max C₁ C₂, ?_⟩
  intro z hz
  have hp : point z.re z.im = z := by
    apply Complex.ext <;> simp [point_re, point_im]
  by_cases hhigh : H ≤ z.im
  · calc
      ‖Y a n z‖ = ‖Y a n (point z.re z.im)‖ := by rw [hp]
      _ ≤ C₂ := hC₂ z.re z.im hhigh
      _ ≤ max C₁ C₂ := le_max_right _ _
  · obtain ⟨u, hu, hwu, hYu⟩ := reduce_x a n hn w hwper z.re z.im
    have hy0 : 0 ≤ z.im := le_trans (hw0 z.re) hz
    have hyH : z.im ≤ H := le_of_lt (lt_of_not_ge hhigh)
    have hwy : w u ≤ z.im := hwu ▸ hz
    calc
      ‖Y a n z‖ = ‖Y a n (point z.re z.im)‖ := by rw [hp]
      _ = ‖Y a n (point u z.im)‖ := congrArg norm hYu.symm
      _ ≤ C₁ := hC₁ u z.im hu hy0 hyH hwy
      _ ≤ max C₁ C₂ := le_max_left _ _

open Krzyz.Slit (upper)

theorem primary_displacement_bounded (a : Atoms N f) (n : ℕ) (hn : 1 ≤ n)
    (w : ℝ → ℝ) (hw : Continuous w)
    (hwper : ∀ x, w (x + period n) = w x)
    (hw0 : ∀ x, 0 ≤ w x)
    (hreg : ∀ x : ℝ, RegularAt a n ((x : ℂ) + (w x : ℂ) * I))
    (hsign : ∀ z : ℂ, 0 < z.im →
      (0 < (Q a n z).im ↔ w z.re < z.im))
    (X : ℂ → ℂ) (hX : IsPrimary a n X) :
    ∃ C : ℝ, ∀ q ∈ upper, ‖X q - q‖ ≤ C := by
  obtain ⟨C, hC⟩ := Y_epigraph_bounded a n hn w hw hwper hw0 hreg
  refine ⟨C, ?_⟩
  intro q hq
  obtain ⟨hxu, hQ, _⟩ := hX.2 q hq
  have hpos : 0 < (Q a n (X q)).im := by rw [hQ]; exact hq
  have hepi : w (X q).re ≤ (X q).im :=
    le_of_lt ((hsign (X q) hxu).mp hpos)
  have heq : X q - q = Y a n (X q) := by
    calc
      X q - q = X q - Q a n (X q) := by rw [hQ]
      _ = Y a n (X q) := by simp [Q]
  rw [heq]
  exact hC (X q) hepi

private lemma complex_point_re_im (z : ℂ) : point z.re z.im = z := by
  apply Complex.ext <;> simp [point_re, point_im]

private lemma Q_continuousOn_epigraph (a : Atoms N f) (n : ℕ) (hn : 1 ≤ n)
    (w : ℝ → ℝ) (hw0 : ∀ x, 0 ≤ w x)
    (hreg : ∀ x : ℝ, RegularAt a n (point x (w x))) :
    ContinuousOn (Q a n) {z : ℂ | w z.re ≤ z.im} := by
  intro z hz
  have hr : RegularAt a n z := by
    have h := regular_epigraph a n hn w hw0 hreg z.re z.im hz
    simpa [complex_point_re_im] using h
  exact (analytic_Q a hr).continuousAt.continuousWithinAt

private lemma unique_epigraph_real_fiber (a : Atoms N f) (n : ℕ)
    (w : ℝ → ℝ) (hw0 : ∀ x, 0 ≤ w x)
    (hgraph : ∀ x, (Q a n (point x (w x))).im = 0)
    (hsign : ∀ z : ℂ, 0 < z.im →
      (0 < (Q a n z).im ↔ w z.re < z.im))
    (hinj : Function.Injective (fun t : ℝ => (Q a n (point t (w t))).re))
    (x : ℝ) (z : ℂ) (hepi : w z.re ≤ z.im)
    (hQ : Q a n z = Q a n (point x (w x))) : z = point x (w x) := by
  have hz0 : 0 ≤ z.im := le_trans (hw0 z.re) hepi
  have hgr : z.im = w z.re := by
    by_cases hzero : z.im = 0
    · have : w z.re = 0 := le_antisymm (hzero ▸ hepi) (hw0 z.re)
      exact hzero.trans this.symm
    · have hzpos : 0 < z.im := lt_of_le_of_ne hz0 (Ne.symm hzero)
      have hnot : ¬ w z.re < z.im := by
        intro ht
        have hp : 0 < (Q a n z).im := (hsign z hzpos).mpr ht
        rw [hQ, hgraph x] at hp
        exact (lt_irrefl 0) hp
      exact le_antisymm (le_of_not_gt hnot) hepi
  have hzgraph : z = point z.re (w z.re) := by
    rw [← hgr, complex_point_re_im]
  have hreal : (Q a n (point z.re (w z.re))).re =
      (Q a n (point x (w x))).re := by
    rw [← hzgraph, hQ]
  have hxeq : z.re = x := hinj hreal
  simpa [hxeq] using hzgraph

theorem primary_tendsto_graph (a : Atoms N f) (n : ℕ) (hn : 1 ≤ n)
    (w : ℝ → ℝ) (hw : Continuous w)
    (hwper : ∀ x, w (x + period n) = w x)
    (hw0 : ∀ x, 0 ≤ w x)
    (hreg : ∀ x : ℝ, RegularAt a n ((x : ℂ) + (w x : ℂ) * I))
    (hgraph : ∀ x : ℝ, (Q a n ((x : ℂ) + (w x : ℂ) * I)).im = 0)
    (hsign : ∀ z : ℂ, 0 < z.im →
      (0 < (Q a n z).im ↔ w z.re < z.im))
    (hinj : Function.Injective
      (fun t : ℝ => (Q a n ((t : ℂ) + (w t : ℂ) * I)).re))
    (X : ℂ → ℂ) (hX : IsPrimary a n X) (x : ℝ) :
    Tendsto X (𝓝[upper] (Q a n ((x : ℂ) + (w x : ℂ) * I)))
      (𝓝 ((x : ℂ) + (w x : ℂ) * I)) := by
  let z₀ : ℂ := point x (w x)
  let q₀ : ℂ := Q a n z₀
  obtain ⟨C, hC⟩ := primary_displacement_bounded a n hn w hw hwper hw0 hreg hsign X hX
  let R : ℝ := max C 0 + ‖q₀‖ + 2
  let E : Set ℂ := {z | w z.re ≤ z.im}
  have hE : IsClosed E := isClosed_le (hw.comp Complex.continuous_re) Complex.continuous_im
  have hQC : ContinuousOn (Q a n) E := Q_continuousOn_epigraph a n hn w hw0 hreg
  have hunique : ∀ z ∈ E, Q a n z = q₀ → z = z₀ := by
    intro z hz hq
    exact unique_epigraph_real_fiber a n w hw0 hgraph hsign hinj x z hz hq
  change Tendsto X (𝓝[upper] q₀) (𝓝 z₀)
  apply tendsto_def.mpr
  intro S hS
  let U : Set ℂ := interior S
  have hzU : z₀ ∈ U := mem_interior_iff_mem_nhds.mpr hS
  let K : Set ℂ := (closedBall 0 R ∩ E) ∩ Uᶜ
  have hK : IsCompact K :=
    ((isCompact_closedBall (0 : ℂ) R).inter_right hE).inter_right isOpen_interior.isClosed_compl
  have hKQ : ContinuousOn (Q a n) K := hQC.mono (by
    intro z hz
    exact hz.1.2)
  have hIm : IsClosed (Q a n '' K) := (hK.image_of_continuousOn hKQ).isClosed
  have hqnot : q₀ ∉ Q a n '' K := by
    rintro ⟨z, hz, hq⟩
    have hz0 : z = z₀ := hunique z hz.1.2 hq
    exact hz.2 (hz0 ▸ hzU)
  have hfar : (Q a n '' K)ᶜ ∈ 𝓝[upper] q₀ :=
    mem_nhdsWithin_of_mem_nhds (hIm.isOpen_compl.mem_nhds hqnot)
  have hnear : ball q₀ 1 ∈ 𝓝[upper] q₀ :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds q₀ (by norm_num))
  filter_upwards [hfar, hnear, self_mem_nhdsWithin] with q hfarq hnearq hqu
  obtain ⟨hxu, hQ, _⟩ := hX.2 q hqu
  have hpos : 0 < (Q a n (X q)).im := by rw [hQ]; exact hqu
  have hXE : X q ∈ E := le_of_lt ((hsign (X q) hxu).mp hpos)
  have hqdist : ‖q - q₀‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hnearq
  have hqnorm : ‖q‖ ≤ ‖q - q₀‖ + ‖q₀‖ := by
    calc
      ‖q‖ = ‖(q - q₀) + q₀‖ := by simp
      _ ≤ ‖q - q₀‖ + ‖q₀‖ := norm_add_le _ _
  have hXnorm : ‖X q‖ ≤ ‖X q - q‖ + ‖q‖ := by
    calc
      ‖X q‖ = ‖(X q - q) + q‖ := by simp
      _ ≤ ‖X q - q‖ + ‖q‖ := norm_add_le _ _
  have hXR : X q ∈ closedBall (0 : ℂ) R := by
    simp only [mem_closedBall, dist_zero_right]
    have hC' := hC q hqu
    have hmax : C ≤ max C 0 := le_max_left _ _
    dsimp [R]
    linarith
  by_contra hnot
  have hnotU : X q ∉ U := by
    intro hu
    apply hnot
    exact (show interior S ⊆ S from interior_subset) hu
  exact hfarq ⟨X q, ⟨⟨hXR, hXE⟩, hnotU⟩, hQ⟩

end Krzyz.Phase
end
end

end SourceGraphLimit

/- Original module Krzyz.Lens. -/
section SourceLens

/-!
# The compact lens over a single pole

The upper boundary is parametrized by x + i w(x) and the lower
boundary by its conjugate. Their common image is a real segment.
The sign of the imaginary part inside the lens identifies the real
fibers and selects the lower arc for approach from the upper side.
-/

open Set Filter Topology Complex ComplexConjugate

section
noncomputable section
namespace Krzyz.Phase

/-- The closed region between two conjugate graphs. -/
def lens (w : ℝ → ℝ) (l r : ℝ) : Set ℂ :=
  {z | z.re ∈ Icc l r ∧ |z.im| ≤ w z.re}

theorem isCompact_lens {w : ℝ → ℝ} (hw : Continuous w) (l r : ℝ) :
    IsCompact (lens w l r) := by
  have hc : IsClosed (lens w l r) :=
    (isClosed_Icc.preimage continuous_re).inter
      (isClosed_le continuous_im.abs (hw.comp continuous_re))
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := l) (b := r)).bddAbove_image hw.continuousOn
  let F (p : ℝ × ℝ) : ℂ := p.1 + p.2 * I
  have hF : Continuous F := by unfold F; fun_prop
  have hk : IsCompact (Icc l r ×ˢ Icc (-M) M) := isCompact_Icc.prod isCompact_Icc
  apply (hk.image hF).of_isClosed_subset hc
  intro z hz
  have hi : |z.im| ≤ M := hz.2.trans (hM ⟨z.re, hz.1, rfl⟩)
  exact ⟨(z.re, z.im), ⟨hz.1, abs_le.mp hi⟩, re_add_im z⟩

variable {n N : ℕ} {f : ℂ → ℂ}

/-- Real interval and boundary data for the slit inverse at node j. -/
structure LensData (a : Atoms N f) (n : ℕ) (j : Fin N) (w χ : ℝ → ℝ)
    (l u r : ℝ) : Prop where
  degree : 1 ≤ n
  pole : a.node j * lift n u = 1
  left : l < u
  right : u < r
  continuous : Continuous w
  zeroLeft : w l = 0
  zeroRight : w r = 0
  positive : ∀ x ∈ Ioo l r, 0 < w x
  regular : ∀ x ∈ Icc l r, x ≠ u → RegularAt a n x
  slopePos : ∀ x ∈ Ioo l r, x ≠ u → 0 < (slope a n (lift n x)).re
  below : ∀ z : ℂ, 0 < z.im → ((Q a n z).im < 0 ↔ z.im < w z.re)
  increasing : StrictMono χ
  arc : ∀ x : ℝ, Q a n (x + w x * I) = χ x
  roots : ∀ z, slope a n z = 0 → ‖z‖ = 1

namespace LensData

variable {a : Atoms N f} {j : Fin N} {w χ : ℝ → ℝ} {l u r : ℝ}
    (h : LensData a n j w χ l u r)

include h

lemma real_mem {x : ℝ} (hx : x ∈ Icc l r) : (x : ℂ) ∈ lens w l r := by
  refine ⟨hx, ?_⟩
  rw [ofReal_im, abs_zero, ofReal_re]
  rcases hx.1.eq_or_lt with he | hl
  · rw [← he, h.zeroLeft]
  rcases hx.2.eq_or_lt with he | hr
  · rw [he, h.zeroRight]
  exact (h.positive x ⟨hl, hr⟩).le

lemma open_of_positive {x : ℝ} (hx : x ∈ Icc l r) (hp : 0 < w x) : x ∈ Ioo l r := by
  refine ⟨hx.1.lt_of_ne ?_, hx.2.lt_of_ne ?_⟩
  · intro he
    exact hp.ne (by rw [← he, h.zeroLeft])
  · intro he
    exact hp.ne (by rw [he, h.zeroRight])

/-- On the real axis the only pole in the interval is u. All nonreal
points are regular by the norm of the lift. -/
theorem onePole : OnePole a n j (u : ℂ) (lens w l r) where
  degree := h.degree
  compact := isCompact_lens h.continuous l r
  inside := h.real_mem ⟨h.left.le, h.right.le⟩
  pole := h.pole
  regular := by
    intro z hz hne
    by_cases hi : z.im = 0
    · have he : z = (z.re : ℂ) := Complex.ext rfl hi
      have hx : z.re ≠ u := fun e => hne (he.trans (congrArg ofReal e))
      rw [he]
      exact h.regular z.re hz.1 hx
    exact regular_nonreal a h.degree hi

lemma lower {z : ℂ} (hz : z.im < 0) :
    0 < (Q a n z).im ↔ |z.im| < w z.re := by
  have hi : 0 < (conj z).im := by rw [conj_im]; exact neg_pos.mpr hz
  simpa only [conj_Q, conj_re, conj_im, neg_lt_zero, abs_of_neg hz] using h.below _ hi

/-- Both conjugate graphs have the same image. -/
lemma boundary {z : ℂ} (hz : |z.im| = w z.re) : Q a n z = χ z.re := by
  have top (y : ℂ) (hy : y.im = w y.re) : Q a n y = χ y.re := by
    have he := h.arc y.re
    rwa [← hy, re_add_im] at he
  by_cases hi : 0 ≤ z.im
  · rw [abs_of_nonneg hi] at hz
    exact top z hz
  rw [abs_of_neg (lt_of_not_ge hi)] at hz
  have he := top (conj z) (by rw [conj_im, conj_re]; exact hz)
  rw [conj_Q, conj_re] at he
  simpa using congrArg (conj : ℂ → ℂ) he

/-- A nonreal point mapping to a real value is on a boundary arc,
strictly between the endpoints. -/
lemma real_fiber {z : ℂ} (hz : z ∈ lens w l r) (hi : z.im ≠ 0)
    (hr : (Q a n z).im = 0) : (Q a n z).re ∈ Ioo (χ l) (χ r) := by
  have he : |z.im| = w z.re := by
    apply hz.2.eq_of_not_lt
    intro ht
    rcases lt_or_gt_of_ne hi with hn | hp
    · exact hr.symm.not_lt ((h.lower hn).mpr ht)
    · rw [abs_of_pos hp] at ht
      exact hr.not_lt ((h.below z hp).mpr ht)
  have hx := h.open_of_positive hz.1 ((abs_pos.mpr hi).trans_le hz.2)
  rw [h.boundary he, ofReal_re]
  exact ⟨h.increasing hx.1, h.increasing hx.2⟩

lemma strict_height {z : ℂ} (hz : z ∈ lens w l r)
    (ht : Q a n z ∈ Slit.target (χ l) (χ r)) : |z.im| < w z.re := by
  apply hz.2.lt_of_ne
  intro he
  rw [h.boundary he, Slit.mem_target, ofReal_im, ofReal_re] at ht
  exact ht.elim (fun e => e rfl) (fun hv => hv.elim
    (h.increasing.monotone hz.1.1).not_gt (h.increasing.monotone hz.1.2).not_gt)

lemma interior_of_target {z : ℂ} (hz : z ∈ lens w l r)
    (ht : Q a n z ∈ Slit.target (χ l) (χ r)) : z ∈ interior (lens w l r) := by
  have hh := h.strict_height hz ht
  have hx := h.open_of_positive hz.1 ((abs_nonneg _).trans_lt hh)
  refine mem_interior.mpr ⟨(re ⁻¹' Ioo l r) ∩ {y : ℂ | |y.im| < w y.re},
    ?_, (isOpen_Ioo.preimage continuous_re).inter
      (isOpen_lt continuous_im.abs (h.continuous.comp continuous_re)), hx, hh⟩
  exact fun _ hy => ⟨Ioo_subset_Icc_self hy.1, hy.2.le⟩

/-- The real slope and the root location together give regular fibers
off the slit. The nonreal derivative case is in OnePole.regular_of_roots. -/
lemma quotient_regular :
    h.onePole.quotient.Regular (Slit.target (χ l) (χ r)) := by
  apply h.onePole.regular_of_roots _ h.roots
    (fun _ hz _ ht => h.interior_of_target hz ht)
  intro z hz hne ht him
  have he : z = (z.re : ℂ) := Complex.ext rfl him
  have hu : z.re ≠ u := fun e => hne (he.trans (congrArg ofReal e))
  have hx := h.open_of_positive hz.1 ((abs_nonneg _).trans_lt (h.strict_height hz ht))
  rw [he, (hasDerivAt_Q a h.degree (h.regular z.re hz.1 hu)).deriv]
  refine div_ne_zero (neg_ne_zero.mpr ?_) (by exact_mod_cast Nat.ne_of_gt h.degree)
  intro hs
  have hh := h.slopePos z.re hx hu
  rw [hs, zero_re] at hh
  exact lt_irrefl _ hh

/-- A real interval not containing the pole, with slope positive
on the interior, gives a decreasing piece of the phase. -/
lemma down {S : Set ℝ} (hc : Convex ℝ S) (hs : S ⊆ Icc l r) (hu : u ∉ S) :
    StrictAntiOn (fun x : ℝ => (h.onePole.quotient.Q x).re) S := by
  have hd (x : ℝ) (hx : x ∈ S) :
      HasDerivAt h.onePole.quotient.Q (-(slope a n (lift n x)) / n) x := by
    have hxu : x ≠ u := fun he => hu (he ▸ hx)
    exact (hasDerivAt_Q a h.degree (h.regular x (hs hx) hxu)).congr_of_eventuallyEq
      (h.onePole.germ (ofReal_injective.ne hxu))
  apply strictAntiOn_of_deriv_neg hc
    (fun x hx => (hd x hx).real_of_complex.continuousAt.continuousWithinAt)
  intro x hx
  have hxo := interior_mono hs hx
  rw [interior_Icc] at hxo
  have hxs := interior_subset hx
  have hp := h.slopePos x hxo (fun he => hu (he ▸ hxs))
  rw [(hd x hxs).real_of_complex.deriv, ← ofReal_natCast, div_ofReal_re, neg_re]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hp) (by exact_mod_cast Nat.zero_lt_of_lt h.degree)

lemma at_endpoint {x : ℝ} (hx : x ≠ u) (hw : w x = 0) :
    h.onePole.quotient.Q x = χ x := by
  rw [h.onePole.value (ofReal_injective.ne hx)]
  simpa [hw] using h.arc x

/-- All hypotheses of slit continuation for this single lens. -/
theorem geometry : Slit.Geometry h.onePole.quotient l u r (χ l) (χ r) where
  left := h.left
  right := h.right
  order := h.increasing (h.left.trans h.right)
  atLeft := h.at_endpoint h.left.ne h.zeroLeft
  atRight := h.at_endpoint h.right.ne' h.zeroRight
  pole := sub_self _
  trace := by
    intro x hx hne
    refine ⟨h.real_mem hx, sub_ne_zero.mpr (ofReal_injective.ne hne), ?_⟩
    apply conj_eq_iff_im.mp
    rw [← h.onePole.reflection, conj_ofReal]
  realFiber := by
    intro z hz hd hi ho
    have hzu : z ≠ (u : ℂ) := sub_ne_zero.mp hd
    rw [h.onePole.value hzu] at hi ho
    have he : z.im = 0 := by
      by_contra hne
      exact ho (h.real_fiber hz hne hi)
    exact ⟨z.re, hz.1, Complex.ext rfl he⟩
  downLeft := h.down (convex_Ico l u)
    (fun _ hx => ⟨hx.1, (hx.2.trans h.right).le⟩) (fun hx => lt_irrefl _ hx.2)
  downRight := h.down (convex_Ioc u r)
    (fun _ hx => ⟨(h.left.trans hx.1).le, hx.2⟩) (fun hx => lt_irrefl _ hx.1)
  regular := h.quotient_regular

/-- The local side condition used by OnePole.traces. -/
theorem side {x : ℝ} (hx : x ∈ Ioo l r) :
    ∀ᶠ y in 𝓝 (conj ((x : ℂ) + w x * I)), 0 < (Q a n y).im → y ∈ lens w l r := by
  have ho : IsOpen ((re ⁻¹' Ioo l r) ∩ (im ⁻¹' Iio 0)) :=
    (isOpen_Ioo.preimage continuous_re).inter (isOpen_Iio.preimage continuous_im)
  have he : conj ((x : ℂ) + w x * I) ∈ (re ⁻¹' Ioo l r) ∩ (im ⁻¹' Iio 0) := by
    simpa using And.intro hx (h.positive x hx)
  filter_upwards [ho.mem_nhds he] with y hy
  exact fun hp => ⟨Ioo_subset_Icc_self hy.1, ((h.lower hy.2).mp hp).le⟩

end LensData
end Krzyz.Phase
end
end

end SourceLens

/- Original module Krzyz.Graph. -/
section SourceGraph

/-!
# The boundary graph and its positive components

The geometric conclusions use the circle condition for the chosen
configuration. The height and the sign of Im Q enter through the
vertical crossing characterization.
-/

open Set Filter Topology Complex
open Krzyz.Slit (upper)
section
noncomputable section
namespace Krzyz.Phase

variable {N n : ℕ} {f : ℂ → ℂ} {a : Atoms N f}

/-- Boundary data, including the sign on either side of the graph. -/
structure Graph (a : Atoms N f) (n : ℕ) where
  hn : 1 ≤ n
  hN : 1 ≤ N
  circle : ∀ z, slope a n z = 0 → ‖z‖ = 1
  w : ℝ → ℝ
  cont : Continuous w
  per : Function.Periodic w (period n)
  nonneg : ∀ x, 0 ≤ w x
  regular : ∀ x, RegularAt a n (graphPoint w x)
  real : ∀ x, (Q a n (graphPoint w x)).im = 0
  sign : ∀ z : ℂ, 0 < z.im → (0 < (Q a n z).im ↔ w z.re < z.im) ∧
    ((Q a n z).im < 0 ↔ z.im < w z.re)
  active : ∀ x, 0 < w x ↔ ¬RegularAt a n x ∨ 0 < realSlope a n x

namespace Graph

variable (g : Graph a n) {l u r x : ℝ}

lemma side (x y : ℝ) (hy : g.w x < y) :
    0 < (Q a n (verticalPoint x y)).im := by
  have hi : (verticalPoint x y).im = y := by simp [verticalPoint]
  exact (g.sign _ (by rw [hi]; exact (g.nonneg x).trans_lt hy)).1.mpr
    (by simpa [verticalPoint] using hy)

def χ : ℝ ≃o ℝ := chi_orderIso a n g.hn g.w g.cont g.per g.nonneg g.regular g.real g.side

theorem trace (x : ℝ) : Q a n (graphPoint g.w x) = g.χ x :=
  Complex.ext (by rw [ofReal_re]; rfl) (by rw [ofReal_im, g.real])

theorem translate (x : ℝ) : g.χ (x + period n) = g.χ x + period n :=
  chi_periodic a n g.hn g.w g.per x

lemma inactive (x : ℝ) : g.w x = 0 ↔ RegularAt a n x ∧ realSlope a n x ≤ 0 := by
  have he : g.w x = 0 ↔ ¬0 < g.w x := ⟨fun h => by simp [h], fun h => le_antisymm (not_lt.mp h) (g.nonneg x)⟩
  rw [he, g.active, not_or, not_not, not_lt]

lemma at_pole {u : ℝ} (hu : ¬RegularAt a n u) : 0 < g.w u :=
  (g.active u).mpr (Or.inl hu)

lemma gap_zero (l r : ℝ) (h : Gap a n l r) : ∃ x ∈ Ioo l r, g.w x = 0 := by
  obtain ⟨x, hx, hz⟩ := h.exists_slope_zero g.hn g.hN g.circle
  exact ⟨x, hx, (g.inactive x).mpr ⟨h.2.2.2 x hx, hz.le⟩⟩

lemma gap_convex (l r : ℝ) (h : Gap a n l r) : Convex ℝ {x ∈ Ioo l r | g.w x = 0} := by
  have he : {x ∈ Ioo l r | g.w x = 0} = {x ∈ Ioo l r | realSlope a n x ≤ 0} := by
    ext x
    simp only [mem_ofPred, g.inactive]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun hx => ⟨hx.1, h.2.2.2 x hx.1, hx.2⟩⟩
  rw [he]
  exact (strictConvexOn_realSlope a g.hn g.hN (convex_Ioo l r) h.2.2.2).convexOn.convex_le 0

theorem cover (hx : 0 < g.w x) : ∃ l u r, Arc a n g.w l u r ∧ x ∈ Ioo l r :=
  exists_arc a g.hn g.hN g.cont g.per g.nonneg (fun _ => g.at_pole) g.gap_zero g.gap_convex hx

theorem arc_at (hu : ¬RegularAt a n u) : ∃ l r, Arc a n g.w l u r :=
  exists_arc_at_pole a g.hn g.hN g.cont g.per g.nonneg (fun _ => g.at_pole)
    g.gap_zero g.gap_convex hu

theorem lensData (h : Arc a n g.w l u r) {j : Fin N} (hj : a.node j * lift n u = 1) :
    LensData a n j g.w g.χ l u r := by
  have hr (t) (ht : t ∈ Icc l r) (hne : t ≠ u) : RegularAt a n t :=
    of_not_not fun hn => hne (h.only t ht hn)
  exact ⟨g.hn, hj, h.left, h.right, g.cont, h.zeroLeft, h.zeroRight, h.positive, hr,
    fun t ht hne => ((g.active t).mp (h.positive t ht)).resolve_left
      (not_not.mpr (hr t (Ioo_subset_Icc_self ht) hne)), fun z hz => (g.sign z hz).2,
    g.χ.strictMono, g.trace, g.circle⟩

def X₀ (q : ℝ) := graphPoint g.w (g.χ.symm q)

theorem X₀_continuous : Continuous g.X₀ :=
  (continuous_graphPoint g.cont).comp g.χ.symm.continuous

theorem X₀_value (q : ℝ) : Q a n (g.X₀ q) = q := by
  rw [X₀, g.trace, g.χ.apply_symm_apply]

theorem X₀_regular (q : ℝ) : RegularAt a n (g.X₀ q) := g.regular _

theorem X₀_approach {X : ℂ → ℂ} (hX : IsPrimary a n X) (q : ℝ) :
    Tendsto X (𝓝[upper] (q : ℂ)) (𝓝 (g.X₀ q)) := by
  have h := primary_tendsto_graph a n g.hn g.w g.cont g.per g.nonneg g.regular g.real
    (fun _ hz => (g.sign _ hz).1) g.χ.injective X hX (g.χ.symm q)
  change Tendsto X (𝓝[upper] (Q a n (g.X₀ q))) (𝓝 (g.X₀ q)) at h
  rw [g.X₀_value] at h
  exact h

include g in
theorem displacement {X : ℂ → ℂ} (hX : IsPrimary a n X) :
    ∃ C : ℝ, ∀ q ∈ upper, ‖X q - q‖ ≤ C :=
  primary_displacement_bounded a n g.hn g.w g.cont g.per g.nonneg g.regular
    (fun _ hz => (g.sign _ hz).1) X hX

end Graph
end Krzyz.Phase
end
end

end SourceGraph

/- Original module Krzyz.GraphBoundary. -/
section SourceGraphBoundary

/-!
# The primary derivative on the boundary

The derivative has a finite limit at each regular value. We use the
totalized reciprocal at critical values, so the density assigned to
those points is zero. The derivative of the phase vanishes at either
end of every positive interval, even when two intervals touch.
-/

open Set Filter Topology Complex
open Krzyz.Slit (upper)
section
noncomputable section
namespace Krzyz.Phase.Graph

variable {N n : ℕ} {f : ℂ → ℂ} {a : Atoms N f} (g : Graph a n)
    {l u r x t : ℝ}

def D (t : ℝ) := (deriv (Q a n) (g.X₀ t))⁻¹

def ρ (t : ℝ) := (g.D t).re

theorem X₀_im (t : ℝ) : (g.X₀ t).im = g.w (g.χ.symm t) := by
  simp [X₀, graphPoint]

theorem X₀_real (h : (g.X₀ t).im = 0) : g.X₀ t = (g.χ.symm t : ℂ) := by
  simp [X₀_im] at h
  simp [X₀, graphPoint, h]

theorem X₀_inj : Function.Injective g.X₀ := fun x y h =>
  ofReal_injective ((g.X₀_value x).symm.trans ((congrArg (Q a n) h).trans (g.X₀_value y)))

theorem derivative_limit {X : ℂ → ℂ} (hX : IsPrimary a n X)
    (hne : deriv (Q a n) (g.X₀ t) ≠ 0) :
    Tendsto (deriv X) (𝓝[upper] (t : ℂ)) (𝓝 (g.D t)) := by
  have ha := analytic_Q a (g.X₀_regular t)
  have hd := ha.deriv.continuousAt.tendsto.comp (g.X₀_approach hX t)
  apply (hd.inv₀ hne).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz using (hX.derivative g.hn hz).1.symm

theorem derivative_pos (hne : deriv (Q a n) (g.X₀ t) ≠ 0) :
    0 < (deriv (Q a n) (g.X₀ t)).re := by
  rcases (show 0 ≤ (g.X₀ t).im from (g.X₀_im t).symm ▸ g.nonneg _).eq_or_lt with he|hp
  · have hv := g.X₀_real he.symm
    have hc := (g.inactive _).mp ((g.X₀_im t).symm.trans he.symm)
    rw [hv, deriv_Q_eq_realSlope a g.hn hc.1] at hne ⊢
    have hn : realSlope a n (g.χ.symm t) ≠ 0 := fun hh => hne (by simp [hh])
    rw [← Complex.ofReal_natCast, div_ofReal_re, neg_re, ofReal_re]
    exact div_pos (neg_pos.mpr (lt_of_le_of_ne hc.2 hn)) (by have := g.hn; positivity)
  exact re_deriv_pos a g.hn hp (by simp [g.X₀_value])

theorem regular_above (hp : 0 < (g.X₀ t).im) : deriv (Q a n) (g.X₀ t) ≠ 0 := by
  have h := re_deriv_pos a g.hn (z := g.X₀ t) hp (by simp [g.X₀_value])
  intro he
  simp [he] at h

theorem ρ_pos (hne : deriv (Q a n) (g.X₀ t) ≠ 0) : 0 < g.ρ t := by
  rw [ρ, D, inv_re]
  exact div_pos (g.derivative_pos hne) (normSq_pos.mpr hne)

theorem ρ_nonneg (t : ℝ) : 0 ≤ g.ρ t := by
  by_cases h : deriv (Q a n) (g.X₀ t) = 0
  · simp [ρ, D, h]
  exact (g.ρ_pos h).le

theorem endpoint_slope (h : Arc a n g.w l u r) (hx : x ∈ ({l,r} : Set ℝ)) :
    realSlope a n x = 0 := by
  have hx' : g.w x = 0 ∧ x ∈ Icc l r := by
    have hlr := h.left.trans h.right
    rcases hx with rfl | hx
    · exact ⟨h.zeroLeft, le_rfl, hlr.le⟩
    obtain rfl : x = r := hx
    exact ⟨h.zeroRight, hlr.le, le_rfl⟩
  obtain ⟨hr, hs⟩ := (g.inactive _).mp hx'.1
  have : (𝓝[Ioo l r] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
    (by rw [closure_Ioo (h.left.trans h.right).ne]; exact hx'.2)
  refine le_antisymm hs (ge_of_tendsto
    ((hasDerivAt_realSlope a hr).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioo l r))) ?_)
  have he : ∀ᶠ y : ℝ in 𝓝 x, RegularAt a n y :=
    (continuous_ofReal.tendsto x).eventually hr.eventually
  filter_upwards [self_mem_nhdsWithin, he.filter_mono nhdsWithin_le_nhds] with y hy hy'
  exact (((g.active y).mp (h.positive y hy)).resolve_left (not_not.mpr hy')).le

theorem contact (h : Arc a n g.w l u r) {j : Fin N} (hj : a.node j * lift n u = 1)
    (hx : x ∈ ({l,r} : Set ℝ)) :
    Slit.Geometry.Contact (g.lensData h hj).onePole.quotient x := by
  have hw : g.w x = 0 := by
    rcases hx with rfl | hx
    · exact h.zeroLeft
    obtain rfl : x = r := hx
    exact h.zeroRight
  have hr := ((g.inactive x).mp hw).1
  have hne : (x : ℂ) ≠ u := fun he => hr j (by rw [he]; exact hj)
  have he := (g.lensData h hj).onePole.germ hne
  refine ⟨(analytic_Q a hr).congr he.symm, ?_, Or.inr ?_⟩
  · rw [he.deriv_eq, deriv_Q_eq_realSlope a g.hn hr, g.endpoint_slope h hx]
    simp
  rw [he.iteratedDeriv_eq]
  exact iteratedDeriv_three_Q_ne_zero a g.hn g.hN hr

end Krzyz.Phase.Graph
end
end

end SourceGraphBoundary
