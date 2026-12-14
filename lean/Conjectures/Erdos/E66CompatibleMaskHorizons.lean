import Mathlib
import Conjectures.Erdos.P66

/-
Compatible periodic masks for Erdős 66.

Use the finite experiment from the verified module P66 with parameter π.
Each cell in a dyadic block is filled by repeating the sample from its
last period. Aligned cuts of neighboring stages control the cyclic counts
and the contributions from nearby dyads. For the remote dyads, translating
a fixed copy towards the last period decreases its Bernoulli parameters.
All tests are imposed simultaneously on the same finite experiment.

The neighboring column estimates below adapt the argument of
Erdos66.Experiment.data in Conjectures.Erdos.P66.Limit, verified as
part of L-erdos-p66 by woainiaki13. That module is based on MathLab
by Chengyi Fang and OpenAI Codex agents.

MIT License

Copyright (c) 2026 Chengyi Fang

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

noncomputable section

open Finset Real Filter Erdos66
open scoped Classical Topology
namespace CompatibleMasks
/- The ideal weight in the experiment for problem 66 with parameter π. -/

abbrev w := weight π
def lg (N : ℕ) : ℝ := log N
def unitWt (N : ℕ) : ℝ := √(lg N / N)
def mass (N : ℕ) : ℝ := N * unitWt N

lemma lg_nn (N : ℕ) : 0 ≤ lg N := log_natCast_nonneg N

lemma unit_nn (N : ℕ) : 0 ≤ unitWt N := sqrt_nonneg _

lemma mass_nn (N : ℕ) : 0 ≤ mass N := mul_nonneg (Nat.cast_nonneg N) (unit_nn N)

lemma unit_sq (N : ℕ) : unitWt N ^ 2 = lg N / N :=
  sq_sqrt (div_nonneg (lg_nn N) (Nat.cast_nonneg _))

lemma unit_mass {N : ℕ} (hN : 0 < N) : unitWt N * mass N = lg N := by
  have h : (0:ℝ) < N := by exact_mod_cast hN
  rw [mass, mul_left_comm, ← sq, unit_sq, mul_div_cancel₀ _ h.ne']

lemma mass_sq (N : ℕ) : mass N ^ 2 = N * lg N := by
  by_cases h : N = 0
  · simp [mass, h]
  rw [mass, mul_pow, unit_sq]
  field_simp

lemma mass_root (N : ℕ) : mass N = √(lg N) * √(N : ℝ) := by
  rw [← Real.sqrt_mul (lg_nn N), mul_comm, ← mass_sq, Real.sqrt_sq (mass_nn N)]

lemma w_nn (x : ℕ) : 0 ≤ w x := weight_nonneg _ _

lemma w_def (x : ℕ) : w x = √(log ((x:ℝ)+2) / x) := by
  unfold w weight
  rw [mul_div_mul_left _ _ pi_pos.ne']

lemma w_sq (x : ℕ) : w x ^ 2 = log ((x:ℝ)+2) / x := by
  rw [w_def, Real.sq_sqrt (div_nonneg (log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) x]))
    (Nat.cast_nonneg _))]

lemma w_anti {x y : ℕ} (hx : 2 ≤ x) (hy : x ≤ y) : w y ≤ w x := by
  have a : (2:ℝ) ≤ x := by exact_mod_cast hx
  have b : (x:ℝ) ≤ y := by exact_mod_cast hy
  have c : 1 ≤ log ((x:ℝ)+2) := by
    apply le_trans _ (log_le_log (show (0:ℝ) < 2*2 by norm_num) (by linarith))
    rw [Real.log_mul (by norm_num) (by norm_num)]
    linarith [one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)]
  have xp : (0:ℝ) < x := by linarith
  have yp := xp.trans_le b
  have h := Real.log_le_sub_one_of_pos (show 0 < ((y:ℝ)+2)/(x+2) by positivity)
  rw [Real.log_div (by positivity) (by positivity), div_sub_one (by positivity),
    le_div_iff₀ (by positivity)] at h
  apply le_of_sq_le_sq _ (w_nn x)
  rw [w_sq, w_sq, div_le_div_iff₀ yp xp]
  nlinarith [log_le_log (by positivity : (0:ℝ) < x+2) (show (x:ℝ)+2 ≤ y+2 by linarith),
    mul_le_mul_of_nonneg_left c (sub_nonneg.mpr b)]

lemma log_bound {N t : ℕ} (hN : 4 ≤ N) (ht : t ≤ 2*N) :
    log ((t:ℝ)+2) ≤ 2 * lg N := by
  have a : (4:ℝ) ≤ N := by exact_mod_cast hN
  have b : (t:ℝ) ≤ 2*N := by exact_mod_cast ht
  have h : (t:ℝ)+2 ≤ (N:ℝ)^2 := by nlinarith
  have z := log_le_log (by positivity : (0:ℝ) < t+2) h
  rwa [log_pow, Nat.cast_ofNat] at z

lemma w_bound {N t : ℕ} (hN : 4 ≤ N) (ht : t ≤ 2*N) :
    w t ≤ 2 * √(lg N) / √(t:ℝ) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [w_sq, div_pow, mul_pow, sq_sqrt (lg_nn N), sq_sqrt (Nat.cast_nonneg _)]
  exact div_le_div_of_nonneg_right (by nlinarith [log_bound hN ht, lg_nn N]) (Nat.cast_nonneg _)

lemma local_upper {N x : ℕ} (hN : 4 ≤ N) (h : N ≤ x) : w x ≤ 2 * unitWt N := by
  apply (w_anti (by omega : 2 ≤ N) h).trans
  simpa [unitWt, Real.sqrt_div (lg_nn N), mul_div_assoc] using w_bound hN (by omega : N ≤ 2*N)

lemma fluctuation {N x y m : ℕ} (hN : 4 ≤ N) (hm : 0 < m) (hx : N ≤ x) (hy : N ≤ y)
    (ha : x*m ≤ y*m+N) (hb : y*m ≤ x*m+N) :
    |w x - w y| ≤ 2 * unitWt N / m := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have he : (0:ℝ) ≤ 1 / m := by positivity
  have h₁ : (x:ℝ) ≤ (1+1/(m:ℝ))*y := by
    have z : (x:ℝ)*m ≤ y*m+y := by exact_mod_cast ha.trans (Nat.add_le_add_left hy _)
    field_simp
    linarith
  have h₂ : (y:ℝ) ≤ (1+1/(m:ℝ))*x := by
    have z : (y:ℝ)*m ≤ x*m+x := by exact_mod_cast hb.trans (Nat.add_le_add_left hx _)
    field_simp
    linarith
  have a := Digit.weight_relative pi_pos he (by omega : 2 ≤ x) (by omega : 2 ≤ y) h₁ h₂
  have b := Digit.weight_relative pi_pos he (by omega : 2 ≤ y) (by omega : 2 ≤ x) h₂ h₁
  rw [abs_le]
  rw [show 2 * unitWt N / m = 1 / (m:ℝ) * (2 * unitWt N) by ring]
  constructor
  · linarith [mul_le_mul_of_nonneg_left (local_upper hN hx) he]
  · linarith [mul_le_mul_of_nonneg_left (local_upper hN hy) he]


lemma target_close {N x m : ℕ} (hN : 4 ≤ N) (hm : 0 < m) (hx : N ≤ x) (hk : 2*m^2 ≤ N) :
    |w x - √(log (x:ℝ) / x)| ≤ unitWt N / m := by
  have hN' : (4:ℝ) ≤ N := by exact_mod_cast hN
  have hx' : (N:ℝ) ≤ x := by exact_mod_cast hx
  have xp : (0:ℝ) < x := by linarith
  have np : (0:ℝ) < N := by linarith
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  have ha : 1 ≤ lg N := by
    have hi := log_le_log (show (0:ℝ) < 2*2 by norm_num) (show (2:ℝ)*2 ≤ N by linarith)
    rw [log_mul (by norm_num) (by norm_num)] at hi
    unfold lg
    linarith [one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)]
  have h := log_le_sub_one_of_pos (show 0 < ((x:ℝ)+2)/x by positivity)
  rw [log_div (by positivity) xp.ne',div_sub_one xp.ne', add_sub_cancel_left] at h
  have hw : √(log (x:ℝ)/x) ≤ w x := by
    rw [w_def]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (log_le_log xp (by linarith)) xp.le)
  have ht : 0 ≤ unitWt N/m := div_nonneg (unit_nn N) mp.le
  apply le_of_sq_le_sq _ ht
  rw [sq_abs, div_pow, unit_sq]
  have hh : (w x - √(log (x:ℝ)/x)) ^ 2 ≤ w x ^ 2 - (√(log (x:ℝ)/x))^2 := by
    nlinarith [Real.sqrt_nonneg (log (x:ℝ)/x)]
  apply hh.trans
  rw [w_sq, Real.sq_sqrt (div_nonneg (log_natCast_nonneg x) xp.le), ← sub_div]
  have hk' : 2*(m:ℝ)^2 ≤ x := by exact_mod_cast hk.trans hx
  calc
    _ ≤ 2 / (x:ℝ) / x := div_le_div_of_nonneg_right h xp.le
    _ ≤ 1 / (m:ℝ)^2 / N := by
      have e : 2 / (x:ℝ) ≤ 1 / (m:ℝ)^2 := (div_le_div_iff₀ xp (by positivity)).mpr (by linarith)
      exact (div_le_div_of_nonneg_right e xp.le).trans (div_le_div_of_nonneg_left (by positivity) np hx')
    _ ≤ _ := by rw [div_right_comm]; gcongr

lemma root_step {x : ℕ} (h : 0 < x) :
    1 / √(x:ℝ) ≤ 2 * (√(x:ℝ) - √((x-1:ℕ):ℝ)) := by
  have hx : ((x-1:ℕ):ℝ) = x-1 := by rw [Nat.cast_sub h,Nat.cast_one]
  have hu := sq_sqrt (Nat.cast_nonneg (α := ℝ) x)
  have hv := sq_sqrt (Nat.cast_nonneg (α := ℝ) (x-1))
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (√(x:ℝ) - √((x-1:ℕ):ℝ))]

lemma sum_w {N T : ℕ} (hN : 4 ≤ N) (hT : T ≤ 2*N) :
    ∑ x ∈ range T, w x ≤ 4 * √(lg N) * √(T:ℝ) := by
  have hs := Real.sqrt_nonneg (lg N)
  have h1 : ∀ i ∈ range T, w (i+1) ≤
      (4 * √(lg N) * √((i+1:ℕ):ℝ) - 4 * √(lg N) * √(i:ℝ)) := by
    intro i hi
    have h := w_bound hN (Nat.le_trans (mem_range.mp hi) hT)
    have u := mul_le_mul_of_nonneg_left (root_step (Nat.succ_pos i))
      (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) hs)
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one] at u h
    rw [← mul_one (2*√(lg N)), mul_div_assoc] at h
    linarith
  have h0 : ∑ x ∈ range T, w x ≤ ∑ x ∈ range (T+1), w x :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun i _ _ => w_nn i)
  rw [sum_range_succ', show w 0 = 0 from weight_zero _, add_zero] at h0
  apply h0.trans
  have hh := sum_le_sum h1
  rw [sum_range_sub (fun i : ℕ => 4 * √(lg N) * √(i:ℝ))] at hh
  simpa using hh

def rect (a b c d n : ℕ) : Finset (ℕ × ℕ) :=
  (antidiagonal n).filter fun z => a ≤ z.1 ∧ z.1 < b ∧ c ≤ z.2 ∧ z.2 < d

lemma in_rect {a b c d n : ℕ} {z : ℕ × ℕ} :
    z ∈ rect a b c d n ↔
      z.1 + z.2 = n ∧ a ≤ z.1 ∧ z.1 < b ∧ c ≤ z.2 ∧ z.2 < d := by
  simp only [rect, mem_filter, HasAntidiagonal.mem_antidiagonal]

lemma rect_conv (f g : ℕ → ℝ) (a b c d n : ℕ) :
    conv (cut f a b) (cut g c d) n = ∑ z ∈ rect a b c d n, f z.1 * g z.2 := by
  rw [conv, rect, sum_filter]
  exact sum_congr rfl fun z _ => by
    unfold cut
    split_ifs <;> first | rfl | omega | simp_all only [zero_mul,mul_zero]

lemma rect_first (F : ℕ × ℕ → ℝ) (a b c d n : ℕ) :
    ∑ z ∈ rect a b c d n, F z =
      ∑ t ∈ Ico (max a (n+1-d)) (min b (n+1-c)), F (t,n-t) := by
  refine sum_bij (fun z _ => z.1) ?_ ?_ ?_ ?_
  · intro z hz
    have := in_rect.mp hz
    exact mem_Ico.mpr (by omega)
  · intro u hu v hv h
    have := in_rect.mp hu
    have := in_rect.mp hv
    exact Prod.ext h (by omega)
  · intro t ht
    have := mem_Ico.mp ht
    refine ⟨(t,n-t),in_rect.mpr ?_,rfl⟩
    dsimp
    omega
  · intro z hz
    have := in_rect.mp hz
    rw [show n-z.1 = z.2 by omega]

lemma rect_shift (F : ℕ × ℕ → ℝ) (a b c d n u v : ℕ) :
    (∑ z ∈ rect (a+u) (b+u) (c+v) (d+v) (n+u+v), F z) =
      ∑ z ∈ rect a b c d n, F (z.1+u,z.2+v) := by
  symm
  refine sum_bij (fun z _ => (z.1+u,z.2+v)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro z hz
    have := in_rect.mp hz
    exact in_rect.mpr (by dsimp; omega)
  · intro p _ q _ h
    simp only [Prod.mk.injEq,Nat.add_right_cancel_iff] at h
    exact Prod.ext h.1 h.2
  · intro z hz
    have := in_rect.mp hz
    refine ⟨(z.1-u,z.2-v),in_rect.mpr (by dsimp; omega),Prod.ext (by dsimp; omega) (by dsimp; omega)⟩


lemma rect_total (f : ℕ → ℝ) {a b T : ℕ} (hb : 2*b ≤ T) :
    (∑ x ∈ Ico a b, f x)^2 =
      ∑ n ∈ range T, ∑ z ∈ rect a b a b n, f z.1 * f z.2 := by
  let S := Ico a b ×ˢ Ico a b
  have ha : ∀ z ∈ S, z.1+z.2 ∈ range T := by
    intro z hz
    obtain ⟨hu,hv⟩ := mem_product.mp hz
    have := mem_Ico.mp hu
    have := mem_Ico.mp hv
    exact mem_range.mpr (by omega)
  rw [sq, sum_mul_sum, ← sum_product']
  have hh := sum_fiberwise_of_maps_to (g := fun z : ℕ × ℕ => z.1 + z.2) ha
    (fun z => f z.1 * f z.2)
  rw [← hh]
  refine sum_congr rfl fun n _ => sum_congr ?_ (fun _ _ => rfl)
  ext z
  simp only [S,mem_filter,mem_product,mem_Ico,in_rect]
  tauto


lemma single_rect {N a b : ℕ} {f : ℕ → ℝ} {t : ℝ} (hb : b ≤ 2*N)
    (hf : ∀ x, 0 ≤ f x)
    (he : ∀ n, |conv (cut f a b) (cut f a b) n - conv (cut w a b) (cut w a b) n| ≤ t) :
    |∑ x ∈ Ico a b, f x - ∑ x ∈ Ico a b, w x| ≤ √(4 * N * t) := by
  have hb' : 2*b ≤ 4*N := by omega
  have hu : |(∑ x ∈ Ico a b, f x)^2 - (∑ x ∈ Ico a b, w x)^2| ≤ 4 * N * t := by
    rw [rect_total f hb',rect_total w hb', ← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    have h := sum_le_sum (s := range (4*N)) (fun n _ => he n)
    simp only [rect_conv, sum_const,card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat] at h
    exact h
  have u : 0 ≤ ∑ x ∈ Ico a b, f x := sum_nonneg (fun x _ => hf x)
  have v : 0 ≤ ∑ x ∈ Ico a b, w x := sum_nonneg (fun x _ => w_nn x)
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  rcases le_total (∑ x ∈ Ico a b, f x) (∑ x ∈ Ico a b, w x) with h|h
  · nlinarith [(abs_le.mp hu).1]
  · nlinarith [(abs_le.mp hu).2]

lemma rect_le_left {N a b c d n : ℕ} {f : ℕ → ℝ} (hf : ∀ x, 0 ≤ f x) (hb : b ≤ N) :
    ∑ z ∈ rect a b c d n, f z.1 ≤ ∑ x ∈ range N, f x := by
  rw [rect_first]
  exact sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.mpr (by
    have := mem_Ico.mp hi
    omega)) (fun x _ _ => hf x)

lemma ideal_tail {N a b c d : ℕ} (hN : 4 ≤ N) (hb : b ≤ N) (hc : N ≤ c) (n : ℕ) :
    conv (cut w a b) (cut w c d) n ≤ 8 * unitWt N * √(lg N) * √(b:ℝ) := by
  rw [rect_conv]
  calc
    _ ≤ ∑ z ∈ rect a b c d n, w z.1 * (2*unitWt N) := by
      exact sum_le_sum fun z hz => mul_le_mul_of_nonneg_left
        (local_upper hN (hc.trans (in_rect.mp hz).2.2.2.1)) (w_nn _)
    _ ≤ _ := by
      rw [← sum_mul]
      refine (mul_le_mul_of_nonneg_right ((rect_le_left w_nn le_rfl).trans
        (sum_w hN (by omega : b ≤ 2*N))) (mul_nonneg (by norm_num) (unit_nn N))).trans ?_
      exact le_of_eq (by ring)
end CompatibleMasks
end

noncomputable section

open Finset Real Filter Erdos66
open scoped Classical Topology
namespace CompatibleMasks

section
variable {V : Type*}

def pull (G : Finset V) (j : V → V) (C : Finset V) := G.filter fun x => j x ∈ C

theorem mean_insert (p : V → ℝ) (F : Finset V → ℝ) {x : V} {S : Finset V} (hx : x ∉ S) :
    bernoulliMean (insert x S) p F =
    bernoulliMean S p (fun C => p x * F (insert x C) + (1-p x) * F C) := by
  rw [show insert x S = S ∪ {x} by ext; simp,
    bernoulli_split p (by simp [hx])]
  congr 1
  funext Y
  have hs : ({x} : Finset V).powerset = {∅,{x}} := by
    ext Z
    simp [Finset.subset_singleton_iff]
  rw [bernoulliMean,hs]
  simp [bernoulliWeight,add_comm]

lemma increasing_mean {S : Finset V} {p : V → ℝ} (hp : ∀ v ∈ S, p v ∈ Set.Icc (0:ℝ) 1)
    {F G : Finset V → ℝ} (h : ∀ C ∈ S.powerset, F C ≤ G C) :
    bernoulliMean S p F ≤ bernoulliMean S p G :=
  sum_le_sum fun C hc => mul_le_mul_of_nonneg_left (h C hc) ((bernoulli_law S p hp).nonneg C hc)

lemma pull_mean {p : V → ℝ} {j : V → V} {G : Finset V}
    (hi : Set.InjOn j G) (hp : ∀ v ∈ G, p v ∈ Set.Icc (0:ℝ) 1)
    (hnn : ∀ v ∈ G, 0 ≤ p (j v)) (hle : ∀ v ∈ G, p (j v) ≤ p v)
    {F : Finset V → ℝ} (hf : Monotone F) :
    bernoulliMean (G.image j) p (fun C => F (pull G j C)) ≤ bernoulliMean G p F := by
  induction G using Finset.induction_on generalizing F with
  | empty =>
    simp [pull,bernoulliMean,bernoulliWeight]
  | @insert x G hx ih =>
    have hsub : (G : Set V) ⊆ ↑(insert x G) := by simp
    have hxx : x ∈ (↑(insert x G) : Set V) := mem_insert_self _ _
    have hnj : j x ∉ G.image j := by
      intro hh
      obtain ⟨z,hz,he⟩ := mem_image.mp hh
      exact hx ((hi (hsub hz) hxx he) ▸ hz)
    let F' (C : Finset V) := p x * F (insert x C) + (1-p x) * F C
    have hf' : Monotone F' := by
      intro C D hCD
      exact add_le_add (mul_le_mul_of_nonneg_left (hf (insert_subset_insert x hCD)) (hp x hxx).1)
        (mul_le_mul_of_nonneg_left (hf hCD) (sub_nonneg.mpr (hp x hxx).2))
    rw [image_insert, mean_insert p _ hnj,mean_insert p _ hx]
    refine le_trans ?_ (ih (hi.mono hsub) (fun v hv => hp v (hsub hv))
      (fun v hv => hnn v (hsub hv)) (fun v hv => hle v (hsub hv)) hf')
    unfold bernoulliMean
    refine sum_le_sum fun C hC => ?_
    have h0 : j x ∉ C := fun h => hnj (mem_powerset.mp hC h)
    have ha : pull (insert x G) j C = pull G j C := by simp [pull, filter_insert, h0]
    have hb : pull (insert x G) j (insert (j x) C) = insert x (pull G j C) := by
      ext z
      by_cases h : z = x
      · simp [h,pull]
      by_cases hz : z ∈ G
      · have hj : j z ≠ j x := fun e => h (hi (hsub hz) hxx e)
        simp [pull,h,hj]
      simp [pull,h,hz]
    simp only [ha,hb]
    have hmono : F (pull G j C) ≤ F (insert x (pull G j C)) :=
      hf (subset_insert _ _)
    have ht : p (j x) * F (insert x (pull G j C)) + (1 - p (j x)) * F (pull G j C) ≤
        p x * F (insert x (pull G j C)) + (1 - p x) * F (pull G j C) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr (hle x hxx)) (sub_nonneg.mpr hmono)]
    exact mul_le_mul_of_nonneg_left ht (by
      refine (bernoulli_law (G.image j) p ?_).nonneg C hC
      intro v hv
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
      exact ⟨hnn z (hsub hz), (hle z (hsub hz)).trans (hp z (hsub hz)).2⟩)


lemma event_mean (S : Finset V) (p : V → ℝ) (E : Finset V → Prop) :
    eventMass S.powerset (bernoulliWeight S p) E =
      bernoulliMean S p (fun C => if E C then 1 else 0) := by
  simp [eventMass,bernoulliMean, sum_filter]

theorem pull_event {p : V → ℝ} {S G : Finset V} {j : V → V}
    (hp : ∀ v ∈ S, p v ∈ Set.Icc (0:ℝ) 1)
    (hG : G ⊆ S) (hj : G.image j ⊆ S) (hi : Set.InjOn j G)
    (hle : ∀ v ∈ G, p (j v) ≤ p v)
    {E : Finset V → Prop} (hE : Monotone E) :
    eventMass S.powerset (bernoulliWeight S p) (fun C => E (pull G j C)) ≤
    eventMass S.powerset (bernoulliWeight S p) E := by
  let F := fun C => if E C then (1:ℝ) else 0
  have hf : Monotone F := by
    intro C D h
    unfold F
    by_cases hc : E C
    · simp [hc,show E D from hE h hc]
    simp [hc]
    split <;> norm_num
  rw [event_mean, event_mean]
  change bernoulliMean S p (fun C => F (pull G j C)) ≤ bernoulliMean S p F
  have hu : usesOnly (G.image j) (fun C => F (pull G j C)) := by
    intro X Y h
    exact congrArg F (filter_congr fun x hx => h (j x) (mem_image_of_mem _ hx))
  rw [bernoulli_restrict p hj hu]
  refine (pull_mean hi (fun v hv => hp v (hG hv))
    (fun v hv => (hp (j v) (hj (mem_image_of_mem _ hv))).1) hle hf).trans ?_
  have he : usesOnly G (fun C => F (C ∩ G)) := by
    intro X Y h
    apply congrArg F
    ext x
    by_cases hx : x ∈ G <;> simp [hx]
    exact h x hx
  have hs := bernoulli_restrict p hG he
  have ht : bernoulliMean G p (fun C => F (C ∩ G)) = bernoulliMean G p F := by
    unfold bernoulliMean
    refine sum_congr rfl fun C hc => ?_
    simp only [inter_eq_left.mpr (mem_powerset.mp hc)]
  rw [← ht, ← hs]
  exact increasing_mean hp fun _ _ => hf inter_subset_left
end
end CompatibleMasks
end

noncomputable section

open Finset Real Filter Erdos66
open scoped Classical Topology
namespace CompatibleMasks

open Erdos66.Grid Erdos66.Digit Erdos66.Experiment

/- Restrict the estimates for neighboring stages in P66.Limit to two
   whole ranges of columns. The random coordinates stay unchanged. -/

structure Lab where
  B : ℕ → ℕ
  A : Library
  timing : Timing π B
  prepared : Prepared B A

theorem lab_exists : Nonempty Lab := by
  obtain ⟨B,A,h,g⟩ := grids π
  exact ⟨B,A,h,g⟩

namespace Lab
variable (Z : Lab)

abbrev U (u : ℕ) := S Z.B u
abbrev rate := p π Z.B Z.A
abbrev risk (u : ℕ) := eventMass (Z.U u).powerset (bernoulliWeight (Z.U u) Z.rate)
abbrev pick (C : Finset V) := selected Z.B Z.A C
abbrev f (C : Finset V) := memWeight (Z.pick C)

theorem probs (u : ℕ) : ∀ v ∈ Z.U u, Z.rate v ∈ Set.Icc (0:ℝ) 1 :=
  prob pi_pos Z.timing Z.prepared u

theorem nn (u : ℕ) : ∀ C ∈ (Z.U u).powerset, 0 ≤ bernoulliWeight (Z.U u) Z.rate C :=
  (bernoulli_law _ _ (Z.probs u)).nonneg

theorem mono {u : ℕ} {E F : Finset V → Prop}
    (h : ∀ C, E C → F C) : Z.risk u E ≤ Z.risk u F :=
  eventMass_mono (Z.nn u) fun C _ => h C

theorem union_le {u : ℕ} {E F : Finset V → Prop} :
    Z.risk u (fun C => E C ∨ F C) ≤ Z.risk u E + Z.risk u F :=
  eventMass_or (Z.nn u) E F

theorem any_le {u : ℕ} {α : Type*} (t : Finset α) (F : α → Finset V → Prop) {b : ℝ}
    (h : ∀ x ∈ t, Z.risk u (F x) ≤ b) :
    Z.risk u (fun C => ∃ x ∈ t, F x C) ≤ t.card * b := by
  refine (eventMass_union_bound (Z.nn u) t F).trans ?_
  simpa using sum_le_sum h

def err (a b c d : ℕ) (C : Finset V) (n : ℕ) : ℝ :=
  |conv (cut (Z.f C) a b) (cut (Z.f C) c d) n - conv (cut w a b) (cut w c d) n|

structure Window (i j a b c d : ℕ) : Prop where
  nb : Neighbors i j
  left : X Z.B i ≤ a ∧ b ≤ X Z.B (i+1)
  right : X Z.B j ≤ c ∧ d ≤ X Z.B (j+1)
  aligned : Q Z.B j ∣ a ∧ Q Z.B j ∣ b ∧ Q Z.B j ∣ c ∧ Q Z.B j ∣ d
  shape : b ≤ c ∨ i = j ∧ a = c ∧ b = d

variable {Z} {i j a b c d u : ℕ}

def subpair {q : ℕ} (T : NearData V q) (a b c d : ℕ) : NearData V q :=
  { T with a := a/q, b := b/q, i := c/q, j := d/q }

private theorem recut {f g : ℕ → ℝ} {l r a b : ℕ}
    (h : cut f l r = cut g l r) (ha : l ≤ a) (hb : b ≤ r) : cut f a b = cut g a b := by
  funext x
  by_cases h : a ≤ x ∧ x < b
  · have hx : l ≤ x ∧ x < r := ⟨ha.trans h.1, h.2.trans_le hb⟩
    rename_i he
    simpa only [cut,h,hx,ite_true] using congrFun he x
  simp [cut,h]

lemma Window.sample (h : Z.Window i j a b c d)
    {F G : Tile (Q Z.B j)}
    (hs : (pair Z.B Z.A i j F G).Sampling π (Z.U u) Z.rate) :
    (subpair (pair Z.B Z.A i j F G) a b c d).Sampling π (Z.U u) Z.rate := by
  let q := Q Z.B j
  have hu : Ico (a/q) (b/q) ⊆ Ico (X Z.B i / q) (X Z.B (i+1) / q) :=
    Ico_subset_Ico (Nat.div_le_div_right h.left.1) (Nat.div_le_div_right h.left.2)
  have hv : Ico (c/q) (d/q) ⊆ Ico (X Z.B j / q) (X Z.B (j+1) / q) :=
    Ico_subset_Ico (Nat.div_le_div_right h.right.1) (Nat.div_le_div_right h.right.2)
  exact ⟨hs.prob,hs.left_dvd,hs.right_dvd,
    fun _ hl => hs.mem_left _ (hu hl), fun _ hr => hs.mem_right _ (hv hr),
    ⟨fun _ hl => hs.encodes.1 _ (hu hl), fun _ hr => hs.encodes.2 _ (hv hr)⟩,
    fun _ hl => hs.upper_left _ (hu hl), fun _ hr => hs.upper_right _ (hv hr)⟩

lemma Window.error (h : Z.Window i j a b c d)
    {F G : Tile (Q Z.B j)} (hf : Fits (word Z.B Z.A i) F) (hg : Fits (word Z.B Z.A j) G) :
    (subpair (pair Z.B Z.A i j F G) a b c d).error π = Z.err a b c d := by
  funext C n
  obtain ⟨u,v,y,z⟩ := h.aligned
  simp only [NearData.error, NearData.left, NearData.right,subpair,pair,maps,
    Nat.mul_div_cancel' u,Nat.mul_div_cancel' v,Nat.mul_div_cancel' y,Nat.mul_div_cancel' z]
  exact congrArg₂ (fun f g => |conv f g n - conv (cut w a b) (cut w c d) n|)
    (recut (hf.cut_eq C) h.left.1 h.left.2) (recut (hg.cut_eq C) h.right.1 h.right.2)

private theorem same_tile {q : ℕ} {F G : Tile q} {hf : F.Periodic} {hg : G.Periodic}
    (h : Word.mk q F hf = Word.mk q G hg) : F = G := by cases h; rfl

theorem Window.data (h : Z.Window i j a b c d) (hu : j < u) :
    ∃ (T : NearData V (Q Z.B j)) (z r : ℕ),
      T.Sized (schedule Z.B i).d (L Z.B j) (P Z.B i j) (precision (schedule Z.B i).d)
        (W Z.B i) z r (K Z.B i) ∧ T.Sampling π (Z.U u) Z.rate ∧ T.error π = Z.err a b c d := by
  have g := h.nb
  obtain ⟨z,r,hz,hr,F,G,hf,hg,hF,hG,hd,he⟩ := g.match_pair Z.timing Z.prepared
  have h₁ : Fits (word Z.B Z.A i) F :=
    ⟨hf,hF ▸ represents (B := Z.B) Z.A g.1⟩
  have h₂ : Fits (word Z.B Z.A j) G :=
    ⟨hg,hG ▸ represents (B := Z.B) Z.A (le_refl j)⟩
  refine ⟨_,z,r,?_,h.sample (sampling pi_pos Z.timing Z.prepared hu g h₁ h₂),h.error h₁ h₂⟩
  refine ⟨hd,?_,hz,(precision_pos _).le,precision_le _,g.step_low Z.B,g.step_high Z.B,
    (W_eq Z.B _).le, (g.start Z.B le_rfl).trans (Nat.div_le_div_right h.left.1),
    (g.start Z.B g.1).trans (Nat.div_le_div_right h.right.1),?_,hr,?_⟩
  · rcases h.shape with hbc | ⟨rfl,rfl,rfl⟩
    · exact Or.inr (Nat.div_le_div_right hbc)
    have hh : F = G := same_tile (hF.symm.trans hG)
    subst G
    exact Or.inl ⟨rfl,rfl,rfl,rfl,rfl,he⟩
  · apply le_trans _ (g.columns Z.B)
    dsimp [subpair]
    gcongr <;> first | exact h.left.2 | exact h.right.2
  · apply le_trans _ (g.length Z.B)
    dsimp [subpair]
    gcongr <;> first | exact h.left.2 | exact h.right.2

theorem local_risk (Z : Lab) {η : ℝ} (he : 0 < η) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ i : ℕ in atTop, ∀ j a b c d, Z.Window i j a b c d →
      ∀ u > j, Z.risk u (fun C => ∃ n, η * L Z.B j < Z.err a b c d C n) ≤ exp (-γ * L Z.B j) := by
  obtain ⟨γ,hγ,H⟩ := near_tail V pi_pos he
  refine ⟨γ,hγ,?_⟩
  filter_upwards [(grow_d Z.B).eventually H] with i hi
  intro j a b c d h u hu
  obtain ⟨T,z,r,hT,hs,hE⟩ := h.data hu
  have hh := hi hT hs (ready Z.timing h.nb.1).minLength (h.nb.P_sq Z.timing)
  rw [hE] at hh
  exact hh
end Lab
end CompatibleMasks
end

noncomputable section

open Finset Real Filter Erdos66
open scoped Classical Topology
namespace CompatibleMasks

open Erdos66.Grid Erdos66.Experiment

def dy (j : ℕ) := 2^j
def mesh (N m : ℕ) := N / m^128
def low (N m : ℕ) := N / m^16
def period (N m : ℕ) := N / m^3
def cellLen (N m : ℕ) := N / m
def cost (N m : ℕ) : ℝ := lg N / (m:ℝ)^128

theorem dy_pos (j : ℕ) : 0 < dy j := by unfold dy; positivity
theorem dy_succ (j : ℕ) : dy (j+1) = 2 * dy j := by simp [dy,pow_succ']
theorem dy_le {i j : ℕ} : dy i ≤ dy j ↔ i ≤ j := Nat.pow_le_pow_iff_right (by decide)
theorem dy_lt {i j : ℕ} : dy i < dy j ↔ i < j := lt_iff_lt_of_le_iff_le dy_le
theorem dy_dvd {i j : ℕ} (h : i ≤ j) : dy i ∣ dy j := pow_dvd_pow _ h
theorem dy_two {i : ℕ} (h : 1 ≤ i) : 2 ≤ dy i := dy_le.mpr h
theorem dy_log (j : ℕ) : lg (dy j) = (j:ℝ) * log 2 := by
  simp [lg,dy,log_pow]
theorem dy_pow (j k : ℕ) : dy j ^ k = dy (j*k) := (pow_mul (2:ℕ) _ _).symm
theorem dy_div {i j : ℕ} (h : i ≤ j) : dy j / dy i = dy (j-i) := Nat.pow_div h (by decide)

structure Size (N m : ℕ) : Prop where
  big : 4 ≤ N
  two : 2 ≤ m
  dvd : m^128 ∣ N

namespace Size
variable {N m : ℕ} (h : Size N m)
include h

theorem mp : 0 < m := by have := h.two; omega
theorem np : 0 < N := by have := h.big; omega

theorem pm : (0:ℝ) < m := by exact_mod_cast h.mp
theorem pn : (0:ℝ) < N := by exact_mod_cast h.np

theorem powdvd {a : ℕ} (ha : a ≤ 128) : m^a ∣ N := (pow_dvd_pow m ha).trans h.dvd

theorem pow_le {a : ℕ} (ha : a ≤ 128) : m^a ≤ N := Nat.le_of_dvd h.np (h.powdvd ha)

theorem main : 2*m^2 ≤ N := by
  apply le_trans _ (h.pow_le (show 3 ≤ 128 by decide))
  rw [show m^3 = m * m^2 by ring]
  exact Nat.mul_le_mul_right _ h.two

theorem mesh_eq : m^128 * mesh N m = N := Nat.mul_div_cancel' h.dvd
theorem low_eq : m^16 * low N m = N := Nat.mul_div_cancel' (h.powdvd (by decide))
theorem period_eq : m^3 * period N m = N := Nat.mul_div_cancel' (h.powdvd (by decide))
theorem cell_eq : m * cellLen N m = N :=
  Nat.mul_div_cancel' (by simpa using h.powdvd (show 1 ≤ 128 by decide))
theorem mesh_pos : 0 < mesh N m := Nat.div_pos (h.pow_le (by decide)) (pow_pos h.mp _)
theorem low_pos : 0 < low N m := Nat.div_pos (h.pow_le (by decide)) (pow_pos h.mp _)
theorem period_pos : 0 < period N m := Nat.div_pos (h.pow_le (by decide)) (pow_pos h.mp _)
theorem low_le : low N m ≤ N := (le_mul_of_one_le_left (Nat.zero_le _) (Nat.one_le_pow _ _ h.mp)).trans_eq h.low_eq

theorem mesh_low : mesh N m ∣ low N m :=
  Nat.div_dvd_div_left h.dvd (pow_dvd_pow m (by decide))
theorem mesh_period : mesh N m ∣ period N m :=
  Nat.div_dvd_div_left h.dvd (pow_dvd_pow m (by decide))
theorem mesh_dvd : mesh N m ∣ N := ⟨_, h.mesh_eq.symm.trans (mul_comm _ _)⟩
theorem period_dvd : period N m ∣ N := ⟨_, h.period_eq.symm.trans (mul_comm _ _)⟩
theorem periods_per_cell : m^2 * period N m = cellLen N m := by
  apply Nat.eq_of_mul_eq_mul_left h.mp
  rw [← mul_assoc,← pow_succ',h.period_eq,h.cell_eq]
theorem low_real : (m:ℝ)^16 * low N m = (N:ℝ) := by exact_mod_cast h.low_eq
theorem mesh_real : (m:ℝ)^128 * mesh N m = (N:ℝ) := by exact_mod_cast h.mesh_eq
theorem period_real : (m:ℝ)^3 * period N m = (N:ℝ) := by exact_mod_cast h.period_eq

end Size

structure Piece (N m a b : ℕ) : Prop where
  bounds : low N m ≤ a ∧ a < b ∧ b ≤ 2*N
  aligned : mesh N m ∣ a ∧ mesh N m ∣ b
  block : ∃ s, dy s ≤ a ∧ b ≤ 2*dy s

def Accurate (N m : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ a b c d, Piece N m a b → Piece N m c d → b ≤ c ∨ a = c ∧ b = d → ∀ n,
    |conv (cut f a b) (cut f c d) n - conv (cut w a b) (cut w c d) n| ≤ cost N m

namespace Lab
variable (Z : Lab)

def band (j : ℕ) := Nat.findGreatest (fun i => bits Z.B i ≤ j) j

theorem band_le (j : ℕ) : Z.band j ≤ j := Nat.findGreatest_le _

theorem band_mono : Monotone Z.band :=
  fun _ _ h => Nat.findGreatest_mono (fun _ h' => h'.trans h) h

theorem band_ge {i j : ℕ} (h : bits Z.B i ≤ j) : i ≤ Z.band j :=
  Nat.le_findGreatest (((strict_bits Z.B).id_le i).trans h) h

theorem band_lim : Tendsto Z.band atTop atTop :=
  tendsto_atTop.2 fun i => (eventually_ge_atTop (bits Z.B i)).mono fun _ h => Z.band_ge h

theorem band_first {j : ℕ} (h : bits Z.B 0 ≤ j) : bits Z.B (Z.band j) ≤ j :=
  Nat.findGreatest_spec (P := fun i => bits Z.B i ≤ j) (Nat.zero_le j) h

theorem band_last (j : ℕ) : j < bits Z.B (Z.band j+1) :=
  lt_of_not_ge fun h => (Nat.not_succ_le_self _) (Z.band_ge h)

theorem covers {i j : ℕ} (h : bits Z.B 0 ≤ i) (hl : dy i ≤ j) (hh : j < 2*dy i) :
    X Z.B (Z.band i) ≤ j ∧ j < X Z.B (Z.band i+1) :=
  ⟨(dy_le.mpr (Z.band_first h)).trans hl,
    hh.trans_le ((dy_succ i).symm.le.trans (dy_le.mpr (Z.band_last i)))⟩

structure Frame (j k t : ℕ) : Prop where
  index : Z.band j = t+1
  first : bits Z.B (t+1) ≤ j
  room : bits Z.B t + k*128 ≤ j
  mem : 1 ≤ k

variable {Z} {j k t : ℕ}

theorem frames (Z : Lab) (hk : 1 ≤ k) {I : ℕ} :
    ∀ᶠ j : ℕ in atTop, ∃ t, I ≤ t ∧ Z.Frame j k t := by
  obtain ⟨r,hr⟩ := eventually_atTop.mp ((grow_h Z.B).eventually_ge_atTop (k*128))
  filter_upwards [Z.band_lim.eventually_ge_atTop (max I r + 1),eventually_ge_atTop (bits Z.B 0)]
    with j h h0
  have hl := Z.band_first h0
  cases hz : Z.band j with
  | zero => omega
  | succ t =>
    rw [hz] at hl
    have h₁ : k*128 ≤ (schedule Z.B (t+2)).h := hr _ (by omega)
    refine ⟨t,by omega,hz,hl,?_,hk⟩
    rw [bits_step] at hl
    omega

namespace Frame
variable (h : Z.Frame j k t)
include h
theorem last : j+1 ≤ bits Z.B (t+2) := by simpa [h.index] using Z.band_last j

theorem size : Size (dy j) (dy k) := by
  have := h.mem
  have := h.room
  refine ⟨dy_le.mpr (by omega : 2 ≤ j),dy_two h.mem,?_⟩
  rw [dy_pow]
  exact dy_dvd (by omega)

theorem lower : X Z.B t ≤ low (dy j) (dy k) := by
  have := h.room
  rw [low,dy_pow,dy_div (by omega : k*16 ≤ j)]
  exact dy_le.mpr (by omega)

theorem upper : 2*dy j ≤ X Z.B (t+2) :=
  (dy_succ j).symm.le.trans (dy_le.mpr h.last)

theorem radix {i : ℕ} (hi : i ≤ t+1) : Q Z.B i ∣ mesh (dy j) (dy k) := by
  have hu := (neighbors_succ t).lo Z.B
  have hm : (schedule Z.B i).m ≤ (schedule Z.B (t+1)).m := (strict_m Z.B).monotone hi
  have := h.room
  rw [mesh,dy_pow,dy_div (by omega : k*128 ≤ j)]
  exact dy_dvd (by omega)

theorem log_lo {i : ℕ} (hi : t ≤ i) : (j:ℝ)*log 2 ≤ 16 * L Z.B i := by
  have h₁ : bits Z.B (t+2) ≤ 4*bits Z.B (t+1) := (neighbors_refl (t+1)).bit_bound Z.B
  have h₂ := (neighbors_refl t).bit_bound Z.B
  have h₃ := (strict_bits Z.B).monotone hi
  have h₄ := h.last
  have h₅ : (j:ℝ) ≤ (16:ℝ) * bits Z.B i := by exact_mod_cast (by omega : j ≤ 16 * bits Z.B i)
  rw [L,log_X,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h₅ Grid.log_two_pos.le

theorem log_hi {i : ℕ} (hi : i ≤ t+1) : L Z.B i ≤ lg (dy j) := by
  rw [L,log_X,dy_log]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (((strict_bits Z.B).monotone hi).trans
    h.first)) Grid.log_two_pos.le
end Frame


namespace Frame
variable (h : Z.Frame j k t)
include h

theorem stage {a b : ℕ} (ha : Piece (dy j) (dy k) a b) :
    ∃ i ∈ Icc t (t+1), X Z.B i ≤ a ∧ b ≤ X Z.B (i+1) := by
  obtain ⟨s,hu,hv⟩ := ha.block
  obtain ⟨hl,hb,hr⟩ := ha.bounds
  by_cases he : a < X Z.B (t+1)
  · have hx := dy_lt.mp (show dy s < dy (bits Z.B (t+1)) from hu.trans_lt he)
    refine ⟨t,mem_Icc.mpr (by omega),h.lower.trans hl,hv.trans ?_⟩
    rw [← dy_succ]
    exact dy_le.mpr hx
  exact ⟨t+1,mem_Icc.mpr (by omega),le_of_not_gt he,hr.trans h.upper⟩

theorem test {a b c d : ℕ} (ha : Piece (dy j) (dy k) a b) (hb : Piece (dy j) (dy k) c d)
    (hc : b ≤ c ∨ a = c ∧ b = d) :
    ∃ r s, t ≤ r ∧ s ≤ t+1 ∧ Z.Window r s a b c d := by
  obtain ⟨r,hr,hl,hu⟩ := h.stage ha
  obtain ⟨s,hs,hl',hu'⟩ := h.stage hb
  obtain ⟨hr₁,hr₂⟩ := mem_Icc.mp hr
  obtain ⟨hs₁,hs₂⟩ := mem_Icc.mp hs
  have hab := ha.bounds.2.1
  have hcd := hb.bounds.2.1
  have hrs : r ≤ s := by
    by_contra! hn
    have he := (strict_X Z.B).monotone (show s+1 ≤ r from hn)
    omega
  have hq := h.radix hs₂
  refine ⟨r,s,hr₁,hs₂,⟨hrs,by omega⟩,⟨hl,hu⟩,⟨hl',hu'⟩,
    ⟨hq.trans ha.aligned.1,hq.trans ha.aligned.2,hq.trans hb.aligned.1,
      hq.trans hb.aligned.2⟩,?_⟩
  rcases hc with g | ⟨g,g'⟩
  · exact Or.inl g
  refine Or.inr ⟨?_,g,g'⟩
  by_contra hn
  have he := (strict_X Z.B).monotone (show r+1 ≤ s by omega)
  omega
end Frame

def marks (j k t : ℕ) (Z : Lab) : Finset ℕ :=
  insert (X Z.B t) (insert (X Z.B (t+1))
    ((range (2*dy k^128+1)).image fun x => x * mesh (dy j) (dy k)))

theorem Frame.mark {a : ℕ} (h : Z.Frame j k t) (ha : mesh (dy j) (dy k) ∣ a)
    (hb : a ≤ 2 * dy j) : a ∈ Z.marks j k t := by
  obtain ⟨x,rfl⟩ := ha
  have hx : x ≤ 2*dy k^128 := by
    apply Nat.le_of_mul_le_mul_right _ h.size.mesh_pos
    rw [mul_comm x,mul_assoc,h.size.mesh_eq]
    exact hb
  exact mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr ⟨x,mem_range.mpr (by omega),mul_comm _ _⟩))

theorem marks_size : (Z.marks j k t).card ≤ 2*dy k^128+3 := by
  refine (card_insert_le _ _).trans ?_
  apply Nat.add_le_add_right
  refine (card_insert_le _ _).trans ?_
  apply Nat.add_le_add_right
  exact card_image_le.trans (card_range _).le

def Checked (Z : Lab) (j k t : ℕ) (C : Finset V) : Prop :=
  ∀ a ∈ Z.marks j k t, ∀ b ∈ Z.marks j k t, ∀ c ∈ Z.marks j k t, ∀ d ∈ Z.marks j k t,
    ∀ r s, t ≤ r → s ≤ t+1 → Z.Window r s a b c d → ∀ n,
      Z.err a b c d C n ≤ cost (dy j) (dy k)

lemma Checked.accurate {C : Finset V} (g : Z.Checked j k t C) (h : Z.Frame j k t) :
    Accurate (dy j) (dy k) (Z.f C) := by
  intro a b c d ha hb hc
  obtain ⟨r,s,hr,hs,hw⟩ := h.test ha hb hc
  exact g a (h.mark ha.aligned.1 (ha.bounds.2.1.le.trans ha.bounds.2.2))
    b (h.mark ha.aligned.2 ha.bounds.2.2)
    c (h.mark hb.aligned.1 (hb.bounds.2.1.le.trans hb.bounds.2.2))
    d (h.mark hb.aligned.2 hb.bounds.2.2) r s hr hs hw

end Lab

def TailOK (N m : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ n, conv (cut f 0 (low N m)) (cut f N (2*N)) n ≤ 11 * lg N / (m:ℝ)^8

lemma Size.tail_budget {N m : ℕ} (h : Size N m) :
    8 * unitWt N * √(lg N) * √(low N m:ℝ) + 3 * cost N m ≤ 11 * lg N / (m:ℝ)^8 := by
  have hm : (1:ℝ) ≤ m := by exact_mod_cast h.mp
  have hp := h.pm
  have hq : (m:ℝ)^8 * √(low N m:ℝ) = √(N:ℝ) := by
    rw [← sqrt_sq (show 0 ≤ (m:ℝ)^8 by positivity), ← sqrt_mul (by positivity),
      ← pow_mul,show 8*2 = 16 by rfl,h.low_real]
  have he : unitWt N * √(lg N) * √(low N m:ℝ) = lg N / (m:ℝ)^8 := by
    rw [eq_div_iff (by positivity),mul_assoc, mul_comm _ ((m:ℝ)^8),hq,mul_assoc,← mass_root,
      unit_mass h.np]
  have he' : cost N m ≤ lg N / (m:ℝ)^8 :=
    div_le_div_of_nonneg_left (lg_nn N) (by positivity) (pow_le_pow_right₀ hm (by decide))
  rw [mul_div_assoc (11:ℝ)]
  linarith only [he, he']

namespace Lab
variable {Z : Lab} {j k t : ℕ}

private lemma cut_min_max (f : ℕ → ℝ) {x y z : ℕ} (h : x ≤ y) (h' : x ≤ z) :
    cut f 0 z = cut f 0 x + cut f x (min y z) + cut f y (max y z) := by
  funext a
  simp only [Pi.add_apply,cut]
  split_ifs <;> first | omega | ring

theorem Checked.tail {C : Finset V} (g : Z.Checked j k t C) (h : Z.Frame j k t)
    (hf : ∀ n, conv (cut (Z.f C) 0 (X Z.B t)) (cut (Z.f C) (X Z.B (t+1)) (X Z.B (t+2))) n ≤
      cost (dy j) (dy k)) : TailOK (dy j) (dy k) (Z.f C) := by
  let N := dy j
  let m := dy k
  let x := X Z.B t
  let y := X Z.B (t+1)
  let H := low N m
  let P := Z.marks j k t
  have hx : x ≤ y := (strict_X _).monotone (Nat.le_succ _)
  have hy : y ≤ N := dy_le.mpr h.first
  have hx' : x ≤ H := h.lower
  have hH : H ≤ N := h.size.low_le
  have ex : x ∈ P := mem_insert_self _ _
  have ey : y ∈ P := mem_insert_of_mem (mem_insert_self _ _)
  have eH : H ∈ P := h.mark h.size.mesh_low (by omega)
  have eN : N ∈ P := h.mark h.size.mesh_dvd (by omega)
  have eN' : 2*N ∈ P := h.mark (dvd_mul_of_dvd_right h.size.mesh_dvd _) le_rfl
  have ea : min y H ∈ P := by rcases le_total y H with e|e <;> simp [e,ey,eH]
  have eb : max y H ∈ P := by rcases le_total y H with e|e <;> simp [e,ey,eH]
  have r := neighbors_succ t
  have dx : Q Z.B (t+1) ∣ x := r.dvd Z.B le_rfl
  have dy' : Q Z.B (t+1) ∣ y := r.dvd Z.B r.1
  have dN := (h.radix le_rfl).trans h.size.mesh_dvd
  have dN' := dvd_mul_of_dvd_right dN 2
  have dH : Q Z.B (t+1) ∣ H := (h.radix le_rfl).trans h.size.mesh_low
  have da : Q Z.B (t+1) ∣ min y H := by rcases le_total y H with e|e <;>
    simp [e,dy',dH]
  have db : Q Z.B (t+1) ∣ max y H := by rcases le_total y H with e|e <;>
    simp [e,dy',dH]
  have ha : Z.Window t (t+1) x (min y H) N (2*N) :=
    ⟨r,⟨le_rfl,min_le_left _ _⟩,⟨hy,h.upper⟩,⟨dx,da,dN,dN'⟩,Or.inl ((min_le_left _ _).trans hy)⟩
  have hb : Z.Window (t+1) (t+1) y (max y H) N (2*N) :=
    ⟨neighbors_refl _,⟨le_rfl,(max_le hy hH).trans ((by omega : N ≤ 2*N).trans h.upper)⟩,
      ⟨hy,h.upper⟩,⟨dy',db,dN,dN'⟩,Or.inl (max_le hy hH)⟩
  intro n
  have hfar : conv (cut (Z.f C) 0 x) (cut (Z.f C) N (2*N)) n ≤ cost N m := by
    refine le_trans ?_ (hf n)
    simp only [conv]
    refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (cut_nonneg
      (f := Z.f C) (fun b => by unfold f memWeight; split <;> norm_num) _ _ _)
    have hhi : 2*N ≤ X Z.B (t+2) := h.upper
    change cut _ _ _ _ ≤ cut _ y _ _
    unfold cut f memWeight
    split_ifs <;> first | omega | norm_num
  have e₁ := (abs_le.mp (g _ ex _ ea _ eN _ eN' _ _ le_rfl le_rfl ha n)).2
  have e₂ := (abs_le.mp (g _ ey _ eb _ eN _ eN' _ _ r.1 le_rfl hb n)).2
  have hw := ideal_tail (a := 0) (b := H) (c := N) (d := 2*N) h.size.big hH le_rfl n
  rw [cut_min_max w hx hx',conv_add_left,conv_add_left] at hw
  have hw' := conv_cut_nonneg w_nn 0 x N (2*N) n
  change conv (cut _ 0 H) (cut _ N (2*N)) n ≤ _
  rw [cut_min_max _ hx hx',conv_add_left,conv_add_left]
  apply le_trans _ h.size.tail_budget
  change _ ≤ 8 * unitWt N * √(lg N) * √(H:ℝ) + 3 * cost N m
  linarith only [hfar,e₁,e₂,hw,hw']
end Lab
end CompatibleMasks
end

noncomputable section

open Finset Real Filter Erdos66
open scoped Classical Topology
namespace CompatibleMasks

open Erdos66.Grid Erdos66.Experiment

def loss (j : ℕ) : ℝ := 1 / (j+1:ℝ) - 1 / (j+2:ℝ)

lemma loss_large {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (M : ℝ) :
    ∀ᶠ j : ℕ in atTop, M * r^j ≤ loss j := by
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one 2 hr hr').const_mul (6*M)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)),
    eventually_ge_atTop 1] with j hj hj'
  have h₁ : (1:ℝ) ≤ j := by exact_mod_cast hj'
  rw [loss,div_sub_div _ _ (by positivity) (by positivity), le_div_iff₀ (by positivity)]
  by_cases hm : 0 ≤ M
  · have hb : (j+1:ℝ) * (j+2) ≤ 6*(j:ℝ)^2 := by nlinarith
    nlinarith only [hj, mul_le_mul_of_nonneg_left hb (show 0 ≤ M*r^j by positivity)]
  have ht := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (not_le.mp hm).le (pow_nonneg hr j))
    (show 0 ≤ (j+1:ℝ)*(j+2) by positivity)
  linarith

namespace Lab
variable {Z : Lab} {j k t u : ℕ}

/- Each fixed accuracy has only finitely many tests per block. -/
def factor (k : ℕ) : ℝ := ((2*dy k^128+3:ℕ):ℝ)^4
def decay (γ : ℝ) : ℝ := exp (-(min γ 2) * log 2 / 16)

lemma Frame.decay_bound (h : Z.Frame j k t) {γ : ℝ} (hg : 0 < γ)
    {s : ℕ} (hs : t ≤ s) {v : ℝ} (hv : min γ 2 ≤ v) :
    exp (-v * L Z.B s) ≤ decay γ ^ j := by
  rw [decay,← exp_nat_mul, exp_le_exp]
  have hp : 0 < min γ 2 := by positivity
  have hn : 0 ≤ L Z.B s := log_natCast_nonneg _
  nlinarith only [mul_le_mul_of_nonneg_right hv hn,
    mul_le_mul_of_nonneg_left (h.log_lo hs) hp.le]

def control (k : ℕ) : ℝ := 1 / (dy k:ℝ)^128

lemma control_pos (k : ℕ) : 0 < control k := by
  have := dy_pos k
  unfold control
  positivity

set_option maxRecDepth 4096 in
theorem Frame.control_bound (h : Z.Frame j k t) {i : ℕ} (hi : i ≤ t+1) :
    control k * L Z.B i ≤ cost (dy j) (dy k) := by
  have hx := mul_le_mul_of_nonneg_left (h.log_hi hi) (control_pos k).le
  exact hx.trans_eq (by unfold control cost; ring)

def NotTested (Z : Lab) (j k t a b c d : ℕ) (C : Finset V) : Prop :=
  (∃ r s, t ≤ r ∧ s ≤ t+1 ∧ Z.Window r s a b c d) ∧
    ∃ n, cost (dy j) (dy k) < Z.err a b c d C n

lemma any4 {F : ℕ → ℕ → ℕ → ℕ → Finset V → Prop} (T : Finset ℕ) {b : ℝ}
    (h : ∀ x y z v, Z.risk u (F x y z v) ≤ b) :
    Z.risk u (fun C => ∃ x ∈ T, ∃ y ∈ T, ∃ z ∈ T, ∃ v ∈ T, F x y z v C)
        ≤ (T.card:ℝ)^4 * b := by
  rw [show (T.card:ℝ)^4 * b = T.card * ((T.card:ℝ) * (T.card * (T.card * b))) by ring]
  refine Z.any_le _ _ (fun x _ => ?_)
  refine Z.any_le _ _ (fun y _ => ?_)
  refine Z.any_le _ _ (fun z _ => ?_)
  exact Z.any_le _ _ (fun v _ => h x y z v)

set_option maxRecDepth 4096 in
lemma check_bound {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ a b' c d, Z.risk u (Z.NotTested j k t a b' c d) ≤ b) :
    Z.risk u (fun C => ¬ Z.Checked j k t C) ≤ factor k * b := by
  refine (Z.mono ?_).trans ((any4 (Z.marks j k t) h).trans ?_)
  · intro C hC
    unfold Checked at hC
    push Not at hC
    obtain ⟨a,ha,b,hb,c,hc,d,hd,r,s,hr,hs,hW,n,hn⟩ := hC
    exact ⟨a,ha,b,hb,c,hc,d,hd,⟨r,s,hr,hs,hW⟩,n,hn⟩
  unfold factor
  gcongr
  exact marks_size

set_option maxRecDepth 4096 in
theorem uniform_tests (Z : Lab) (k : ℕ) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ I, ∀ j t, I ≤ t → Z.Frame j k t → ∀ u > j,
      Z.risk u (fun C => ¬ Z.Checked j k t C) ≤ factor k * decay γ ^ j ∧
      Z.risk u (farEvent (control k) Z.B Z.A t) ≤ decay γ ^ j := by
  obtain ⟨γ,hg,he⟩ := Z.local_risk (control_pos k)
  obtain ⟨i,hi⟩ := eventually_atTop.mp he
  obtain ⟨i',hi'⟩ := eventually_atTop.mp
    (far pi_pos Z.timing Z.prepared (control k) (control_pos k))
  refine ⟨γ,hg,max i i',?_⟩
  intro j t ht h u hu
  have hj : t+1 ≤ j := h.index ▸ Z.band_le j
  have hd : 0 ≤ decay γ ^ j := pow_nonneg (exp_pos _).le _
  constructor
  · apply check_bound hd
    intro a b c d
    by_cases hx : ∃ r s, t ≤ r ∧ s ≤ t+1 ∧ Z.Window r s a b c d
    · obtain ⟨r,s,hr,hs,hw⟩ := hx
      refine (Z.mono ?_).trans ((hi r (by omega) s a b c d hw u (by omega)).trans
        (h.decay_bound hg (hr.trans hw.nb.1) (min_le_left _ _)))
      rintro C ⟨_,n,hn⟩
      exact ⟨n,(h.control_bound hs).trans_lt hn⟩
    have ht : Z.NotTested j k t a b c d = fun _ => False := by
      funext D
      exact propext (iff_false_intro fun H => hx H.1)
    rw [ht]
    simpa [risk,eventMass] using hd
  apply (hi' t (by omega) u (by omega)).trans
  have hx := h.decay_bound hg (Nat.le_succ t) (min_le_right γ 2)
  rw [neg_mul,exp_neg,two_mul,exp_add,← sq,L,exp_log (Nat.cast_pos.mpr (X_pos Z.B _))] at hx
  rwa [one_div]

structure Ready (Z : Lab) (j k : ℕ) : Prop where
  size : Size (dy j) (dy k)
  grid : k*128 ≤ j
  valid : bits Z.B 0 ≤ j
  band : 1 ≤ Z.band j
  divides : Q Z.B (Z.band j) ∣ period (dy j) (dy k)
  risk : ∀ u > j,
    Z.risk u (fun C => ¬ Accurate (dy j) (dy k) (Z.f C)) +
      ((dy k ^ 3:ℕ):ℝ) * Z.risk u (fun C => ¬ TailOK (dy j) (dy k) (Z.f C)) ≤ loss j

theorem ready_at (Z : Lab) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ j : ℕ in atTop, Z.Ready j k := by
  obtain ⟨γ,hg,I,H⟩ := Z.uniform_tests k
  let R := ((dy k^3:ℕ):ℝ)
  have hg' : decay γ < 1 := by
    have hp := Grid.log_two_pos
    have he : 0 < min γ 2 := by positivity
    rw [decay,exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos he) hp) (by norm_num)
  filter_upwards [Z.frames (I := I) hk,
    loss_large (exp_pos _).le hg' (factor k + R * (factor k+1))] with j hframe hl
  obtain ⟨t,ht,h⟩ := hframe
  have hq := h.radix le_rfl
  have := h.room
  refine ⟨h.size,by omega, ((strict_bits _).monotone (Nat.zero_le _)).trans h.first,
    by rw [h.index]; omega,by rw [h.index]; exact hq.trans h.size.mesh_period,?_⟩
  intro u hu
  obtain ⟨ha,hb⟩ := H _ _ ht h u hu
  have e₁ : Z.risk u (fun C => ¬ Accurate (dy j) (dy k) (Z.f C)) ≤ factor k * decay γ ^ j :=
    (Z.mono (fun _ h' g => h' (g.accurate h))).trans ha
  have e₂ : Z.risk u (fun C => ¬ TailOK (dy j) (dy k) (Z.f C)) ≤
      factor k * decay γ ^ j + decay γ ^ j := by
    refine (Z.mono ?_).trans (Z.union_le.trans (add_le_add ha hb))
    intro C hn
    by_contra! hh
    have ht' := hh.1
    exact hn (ht'.tail h fun n => (not_not.mp hh.2 n).trans (h.control_bound le_rfl))
  refine (add_le_add e₁ (mul_le_mul_of_nonneg_left e₂ (Nat.cast_nonneg _))).trans ?_
  apply le_trans _ hl
  dsimp [R,decay]
  exact le_of_eq (by ring)
end Lab
end CompatibleMasks
end

noncomputable section

open Finset Real Filter Erdos66
open scoped Classical Topology
namespace CompatibleMasks

open Erdos66.Grid Erdos66.Experiment

def layer (x : ℕ) := Nat.log 2 x

theorem layer_eq {i x : ℕ} (hx : dy i ≤ x) (hx' : x < 2*dy i) : layer x = i :=
  Nat.log_eq_of_pow_le_of_lt_pow hx (hx'.trans_eq (dy_succ i).symm)

theorem layer_low {x : ℕ} (h : 0 < x) : dy (layer x) ≤ x :=
  Nat.pow_log_le_self _ h.ne'

theorem layer_high (x : ℕ) : x < 2 * dy (layer x) := by
  rw [← dy_succ]
  exact Nat.lt_pow_succ_log_self (by decide) _

theorem layer_ge {x i : ℕ} (h : dy i ≤ x) : i ≤ layer x := by
  have hn := layer_high x
  rw [← dy_succ] at hn
  exact Nat.le_of_lt_succ (dy_lt.mp (h.trans_lt hn))

theorem layer_lt {x i : ℕ} (h : x < dy i) (hp : 0 < x) : layer x < i :=
  dy_lt.mp ((layer_low hp).trans_lt h)

/- Precision grows sufficiently slowly that all the tests at the
   requested scale are affordable. -/
structure Plan where
  lab : Lab
  start : ℕ
  level : ℕ → ℕ
  one : 1 ≤ start
  mono : Monotone level
  grow : Tendsto level atTop atTop
  valid : ∀ i, start ≤ i → lab.Ready i (level i)

theorem plan_exists : Nonempty Plan := by
  obtain ⟨Z⟩ := lab_exists
  have H : ∀ k : ℕ, ∃ n, ∀ j, n ≤ j → Z.Ready j (k+1) := by
    intro k
    exact eventually_atTop.mp (Z.ready_at (Nat.succ_pos k))
  choose a ha using H
  let g j := Nat.findGreatest (fun i => a i ≤ j) j
  have hm : Monotone g := fun _ _ h => Nat.findGreatest_mono (fun _ hi => hi.trans h) h
  refine ⟨Z,max 1 (a 0),fun i => g i+1,le_max_left _ _,fun _ _ h => Nat.succ_le_succ (hm h),?_,?_⟩
  · refine tendsto_atTop.2 fun i => ?_
    filter_upwards [eventually_ge_atTop (max i (a i))] with j hj
    have hi : i ≤ g j := Nat.le_findGreatest ((le_max_left _ _).trans hj)
      ((le_max_right _ _).trans hj)
    exact hi.trans (Nat.le_succ _)
  intro i hi
  exact ha _ _ (Nat.findGreatest_spec (P := fun r => a r ≤ i) (Nat.zero_le i)
    ((le_max_right _ _).trans hi))

/- Each cell consists of m² periods. All copies use the last period. -/
def cell (N m x : ℕ) := (x-N)*m / N
def slot (N m x : ℕ) := (x-N) / period N m
def first (N m r : ℕ) := N + r*period N m
def topSlot (m i : ℕ) := i*m^2 + (m^2-1)
def source (N m i : ℕ) := first N m (topSlot m i)
def jump (m r : ℕ) := topSlot m (r / m^2) - r
def delta (N m r : ℕ) := jump m r * period N m
def move (N m x : ℕ) := x + delta N m (slot N m x)

namespace Size
variable {N m i r x : ℕ} (h : Size N m)
include h

theorem slot_lt (hu : x < 2*N) : slot N m x < m^3 := by
  rw [slot,Nat.div_lt_iff_lt_mul h.period_pos,h.period_eq]
  have := h.np
  omega

theorem slot_mem (hl : N ≤ x) : first N m (slot N m x) ≤ x ∧ x < first N m (slot N m x) + period N m := by
  have he := Nat.mod_add_div (x-N) (period N m)
  have hu := Nat.mod_lt (x-N) h.period_pos
  rw [mul_comm (period N m)] at he
  unfold first slot
  omega

theorem eq_slot (hl : first N m r ≤ x) (hu : x < first N m r + period N m) : slot N m x = r := by
  have := h.period_pos
  apply Nat.div_eq_of_lt_le
  · unfold first at hl
    omega
  rw [Nat.succ_mul]
  unfold first at *
  omega

theorem eq_cell (x : ℕ) : cell N m x = slot N m x / m^2 := by
  unfold cell slot
  rw [Nat.div_div_eq_div_mul, mul_comm (period N m), h.periods_per_cell]
  have he := Nat.mul_div_mul_right (x-N) (cellLen N m) h.mp
  rwa [mul_comm (cellLen N m),h.cell_eq] at he

theorem group_lt (hr : r < m^3) : r / m^2 < m := by
  rw [Nat.div_lt_iff_lt_mul (pow_pos h.mp 2), ← pow_succ']
  exact hr

theorem cell_lt (hu : x < 2*N) : cell N m x < m := by
  rw [h.eq_cell]
  exact h.group_lt (h.slot_lt hu)

theorem first_bounds (hr : r < m^3) :
    N ≤ first N m r ∧ first N m r + period N m ≤ 2*N := by
  have hh := Nat.mul_le_mul_right (period N m) (show r+1 ≤ m^3 from hr)
  rw [Nat.succ_mul,h.period_eq] at hh
  unfold first
  omega

theorem top_lt (hi : i < m) : topSlot m i < m^3 := by
  have hh := Nat.mul_le_mul_right (m^2) (show i+1 ≤ m from hi)
  rw [Nat.succ_mul,← pow_succ',show 2+1 = 3 by rfl] at hh
  have := pow_pos h.mp 2
  unfold topSlot
  omega

theorem source_bounds (hi : i < m) : N ≤ source N m i ∧ source N m i + period N m ≤ 2*N :=
  h.first_bounds (h.top_lt hi)

theorem top_cell (i : ℕ) : topSlot m i / m^2 = i := by
  have := pow_pos h.mp 2
  apply Nat.div_eq_of_lt_le
  · exact Nat.le_add_right _ _
  rw [Nat.succ_mul]
  unfold topSlot
  omega

theorem top_ge (r : ℕ) : r ≤ topSlot m (r/m^2) := by
  have h₁ := Nat.mod_add_div r (m^2)
  have h₂ := Nat.mod_lt r (pow_pos h.mp 2)
  rw [mul_comm (m^2)] at h₁
  unfold topSlot
  omega

theorem jump_lt (hr : r < m^3) : jump m r < m^3 :=
  (Nat.sub_le _ _).trans_lt (h.top_lt (h.group_lt hr))

theorem first_delta (r : ℕ) :
    first N m r + delta N m r = source N m (r/m^2) := by
  unfold source first delta jump
  rw [add_assoc, ← add_mul, Nat.add_sub_of_le (h.top_ge r)]

theorem source_residue (hl : N ≤ x) : move N m x = source N m (cell N m x) + x % period N m := by
  rw [h.eq_cell,← h.first_delta]
  have hz : x % period N m = (x-N) % period N m := by
    obtain ⟨t,ht⟩ := h.period_dvd
    have hx := Nat.add_mul_mod_self_left (x-N) (period N m) t
    rwa [← ht,Nat.sub_add_cancel hl] at hx
  unfold move first slot
  rw [hz]
  have hdiv := Nat.mod_add_div (x-N) (period N m)
  rw [mul_comm (period N m)] at hdiv
  omega

theorem moved (hl : N ≤ x) (hu : x < 2*N) : N ≤ move N m x ∧ move N m x < 2*N := by
  have hs := h.source_bounds (h.cell_lt hu)
  have ht := Nat.mod_lt x h.period_pos
  rw [h.source_residue hl]
  omega

theorem same_cell (i : ℕ) {x y : ℕ} (hx : N ≤ x) (hy : N ≤ y)
    (ha : cell N m x = i) (hb : cell N m y = i) : x*m ≤ y*m+N := by
  have he : (x-N)*m < (i+1)*N :=
    (Nat.div_lt_iff_lt_mul h.np).mp (show cell N m x < i+1 by omega)
  have hf : i*N ≤ (y-N)*m := (Nat.le_div_iff_mul_le h.np).mp hb.ge
  rw [Nat.succ_mul,Nat.sub_mul] at he
  rw [Nat.sub_mul] at hf
  have := Nat.mul_le_mul_right m hx
  have := Nat.mul_le_mul_right m hy
  omega

theorem source_cell (i : ℕ) {x : ℕ} (hl : source N m i ≤ x)
    (hu : x < source N m i + period N m) : cell N m x = i := by
  rw [h.eq_cell, h.eq_slot hl hu, h.top_cell]
end Size


namespace Plan
variable (P : Plan)

def M (j : ℕ) := dy (P.level j)
def q (j : ℕ) := period (dy j) (P.M j)
def base (j r : ℕ) := first (dy j) (P.M j) r
def shift (j r : ℕ) := delta (dy j) (P.M j) r
def mapPoint (x : ℕ) := move (dy (layer x)) (P.M (layer x)) x
def points (C : Finset V) := {x | dy P.start ≤ x ∧ P.mapPoint x ∈ P.lab.pick C}
abbrev a (C : Finset V) := memWeight (P.points C)

variable {P} {i j r x : ℕ}

theorem sz (P : Plan) (hi : P.start ≤ i) : Size (dy i) (P.M i) := (P.valid i hi).size

theorem Le (P : Plan) (h : i ≤ j) : P.M i ≤ P.M j := dy_le.mpr (P.mono h)

theorem point {C : Finset V} (hi : P.start ≤ i) (hx : dy i ≤ x) (hu : x < 2*dy i) :
    x ∈ P.points C ↔ move (dy i) (P.M i) x ∈ P.lab.pick C := by
  have hl := (dy_le.mpr hi).trans hx
  simp [points,hl,mapPoint,layer_eq hx hu]

theorem source_val (C : Finset V) (hi : P.start ≤ i)
    (hx : P.base i r ≤ x) (hu : x < P.base i r + P.q i) (hr : r < P.M i ^ 3) :
    P.a C x = P.lab.f C (x + P.shift i r) := by
  have h := P.sz hi
  obtain ⟨hl,hh⟩ := h.first_bounds hr
  unfold a Lab.f memWeight
  rw [point hi (hl.trans hx) (hu.trans_le hh),move,h.eq_slot hx hu]
  rfl

theorem a_nn (P : Plan) (C : Finset V) (x : ℕ) : 0 ≤ P.a C x := by
  unfold a memWeight
  split <;> norm_num

theorem empty_low (P : Plan) (C : Finset V) (hx : x < dy P.start) : P.a C x = 0 := by
  simp [a,memWeight,points,not_le.mpr hx]

theorem lower_eq (P : Plan) {j : ℕ} (hj : P.start ≤ j) :
    low (dy j) (P.M j) = dy (j - P.level j * 16) := by
  have := (P.valid j hj).grid
  rw [low,M,dy_pow]
  exact dy_div (by omega)

theorem mesh_earlier (hj : P.start ≤ j) (hi : P.start ≤ i) (hij : i ≤ j)
    (hl : low (dy j) (P.M j) ≤ dy i) : mesh (dy j) (P.M j) ∣ P.q i := by
  have hg := (P.valid j hj).grid
  have ht := (P.valid i hi).grid
  rw [P.lower_eq hj,dy_le] at hl
  have hc := P.mono hij
  rw [mesh,q,period,M,M,dy_pow,dy_pow,dy_div (by omega : P.level j*128 ≤ j),
    dy_div (by omega : P.level i*3 ≤ i)]
  exact dy_dvd (by omega)

theorem tile (hj : P.start ≤ j) (hi : P.start ≤ i) (hij : i ≤ j)
    (hl : low (dy j) (P.M j) ≤ dy i) (hr : r < P.M i^3) :
    Piece (dy j) (P.M j) (P.base i r) (P.base i r + P.q i) := by
  obtain ⟨hu,hv⟩ := (P.sz hi).first_bounds hr
  have hq := mesh_earlier hj hi hij hl
  have hn := hq.trans (P.sz hi).period_dvd
  have hb : mesh (dy j) (P.M j) ∣ P.base i r := dvd_add hn (dvd_mul_of_dvd_right hq _)
  exact ⟨⟨hl.trans hu,Nat.lt_add_of_pos_right (P.sz hi).period_pos,
    hv.trans (Nat.mul_le_mul_left _ (dy_le.mpr hij))⟩,⟨hb,dvd_add hb hq⟩,i,hu,hv⟩

theorem tile_self (hj : P.start ≤ j) (hr : r < P.M j ^ 3) :
    Piece (dy j) (P.M j) (P.base j r) (P.base j r + P.q j) :=
  tile hj hj le_rfl (P.sz hj).low_le hr

theorem tile_source (hj : P.start ≤ j) (hi : P.start ≤ i) (hij : i ≤ j)
    (hl : low (dy j) (P.M j) ≤ dy i) (hr : r < P.M i^3) :
    Piece (dy j) (P.M j) (P.base i r + P.shift i r) (P.base i r + P.q i + P.shift i r) := by
  have h := P.sz hi
  have hu := tile hj hi hij hl (h.top_lt (h.group_lt hr))
  rw [add_right_comm _ (P.q i),base,shift,h.first_delta]
  exact hu
end Plan
end CompatibleMasks
end

noncomputable section

open Finset Real Filter Erdos66
open scoped Classical Topology
namespace CompatibleMasks

open Erdos66.Grid Erdos66.Digit Erdos66.Experiment

lemma Lab.f_nn (Z : Lab) (C : Finset V) (x : ℕ) : 0 ≤ Z.f C x := by
  unfold Lab.f memWeight
  split <;> norm_num

lemma Lab.f_mono (Z : Lab) {C D : Finset V} (h : C ⊆ D) (x : ℕ) : Z.f C x ≤ Z.f D x := by
  have hl : Z.pick C ⊆ Z.pick D := by
    rintro a ⟨j,hj,hj',hs,hc⟩
    exact ⟨j,hj,hj',hs,h hc⟩
  unfold Lab.f memWeight
  by_cases ha : x ∈ Z.pick C
  · simp [ha,hl ha]
  simp only [ite_eq_right ha]
  split <;> norm_num

lemma tail_failure (Z : Lab) (N m : ℕ) : Monotone fun C => ¬TailOK N m (Z.f C) := by
  intro C D h hC hD
  apply hC
  intro n
  apply le_trans _ (hD n)
  rw [rect_conv,rect_conv]
  exact sum_le_sum fun z _ => mul_le_mul (Z.f_mono h _) (Z.f_mono h _) (Z.f_nn _ _) (Z.f_nn _ _)

lemma same_column {x y d l r : ℕ} (hd : 0 < d) (hl : d ∣ l) (hr : d ∣ r)
    (he : y/d = x/d) (ha : l ≤ x) (hb : x < r) : l ≤ y ∧ y < r := by
  obtain ⟨s,rfl⟩ := hl
  obtain ⟨t,rfl⟩ := hr
  rw [mul_comm d s] at ha ⊢
  rw [mul_comm d t] at hb ⊢
  rw [← Nat.le_div_iff_mul_le hd] at ha ⊢
  rw [← Nat.div_lt_iff_lt_mul hd] at hb ⊢
  rw [he]
  exact ⟨ha,hb⟩

lemma encode_shift (D : Word) {b : ℕ} (hb : D.q ∣ b) (x : ℕ) :
    (x+b) % D.q = x % D.q ∧ D.encode (x+b) = D.encode x + b := by
  obtain ⟨r,rfl⟩ := hb
  have he := Nat.add_mul_mod_self_left x D.q r
  refine ⟨he,?_⟩
  have hc := (D.code_mod (x+D.q*r)).symm.trans ((congrArg _ he).trans (D.code_mod x))
  rw [Word.encode,Word.encode,hc,Nat.add_mul_div_left _ _ D.pos,mul_add,add_assoc]

namespace Plan

variable (P : Plan)

/- To bound a fixed copy of all earlier dyads, translate their labels by
   a fixed number of periods within each dyad. The current dyad is unchanged. -/
def slide (j e x : ℕ) := if layer x < j then x + e * P.q (layer x) else x
def coord (j e : ℕ) (v : V) : V := (v.1,P.slide j e v.2)
def live (j e u : ℕ) :=
  (P.lab.U u).filter fun v =>
    dy P.start ≤ v.2 ∧ v.1 = P.lab.band (layer v.2) ∧ P.slide j e v.2 < 2 * dy (layer v.2)
def sampleCopy (j e u : ℕ) := pull (P.live j e u) (P.coord j e)

variable {P} {j e u i x : ℕ}

private lemma pull_iff {W : Type} (A : Finset W) (g : W → W) (C : Finset W) (v : W) :
    v ∈ pull A g C ↔ v ∈ A ∧ g v ∈ C := mem_filter

private lemma maps_image {W : Type} {A B : Finset W} {g : W → W} (h : ∀ x ∈ A, g x ∈ B) :
    A.image g ⊆ B := image_subset_iff.mpr h

theorem slide_ge (P : Plan) (j e x : ℕ) : x ≤ P.slide j e x := by
  unfold slide
  split <;> omega

theorem slide_shift (hi : P.start ≤ i) (j e : ℕ) :
    ∃ b, (word P.lab.B P.lab.A (P.lab.band i)).q ∣ b ∧
      ∀ x, layer x = i → P.slide j e x = x+b := by
  refine ⟨if i < j then e * P.q i else 0,?_,?_⟩
  · rw [radix P.lab.prepared]
    split
    · exact dvd_mul_of_dvd_right (P.valid i hi).divides _
    exact dvd_zero _
  intro x hx
  simp only [slide,hx]
  split <;> simp

theorem coord_inj (P : Plan) (j e u : ℕ) :
    Set.InjOn (P.coord j e) (P.live j e u) := by
  have eq (v : V) (hv : v ∈ P.live j e u) :
      layer (P.coord j e v).2 = layer v.2 := by
    obtain ⟨_,hx,_,hu⟩ := mem_filter.mp hv
    exact layer_eq ((layer_low ((dy_pos _).trans_le hx)).trans (P.slide_ge _ _ _)) hu
  intro v hv w hw h
  have h' := (eq v hv).symm.trans ((congrArg (fun z : V => layer z.2) h).trans (eq w hw))
  refine Prod.ext ?_ ?_
  · exact (congrArg (fun z : V => z.1) h : (P.coord j e v).1 = (P.coord j e w).1)
  have h₂ := congrArg Prod.snd h
  simp only [coord,slide,h'] at h₂
  split at h₂ <;> omega

lemma live_maps (P : Plan) (j e u : ℕ) :
    (P.live j e u).image (P.coord j e) ⊆ P.lab.U u := by
  intro v hv
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
  obtain ⟨hU,hx,hs,hu⟩ := mem_filter.mp hw
  have hl := layer_low ((dy_pos _).trans_le hx)
  have hh := P.lab.covers (P.valid _ (layer_ge hx)).valid (hl.trans (P.slide_ge _ _ _)) hu
  rw [← hs] at hh
  exact (mem_S _).mpr ⟨((mem_S _).mp hU).1,hh⟩

theorem word_dvd (hi : P.start ≤ i) :
    (word P.lab.B P.lab.A (P.lab.band i)).q ∣ dy i := by
  rw [radix P.lab.prepared]
  exact (P.valid i hi).divides.trans (P.sz hi).period_dvd

lemma live_le (P : Plan) (j e u : ℕ) (v : V) (hv : v ∈ P.live j e u) :
    P.lab.rate (P.coord j e v) ≤ P.lab.rate v := by
  obtain ⟨_,hx,hs,_⟩ := mem_filter.mp hv
  have ha := layer_ge hx
  have hb : 2 ≤ dy (layer v.2) := dy_two (P.one.trans ha)
  have hl := layer_low ((dy_pos _).trans_le hx)
  let D := word P.lab.B P.lab.A v.1
  have hd : D.q ∣ dy (layer v.2) := by
    dsimp [D]
    rw [hs]
    exact word_dvd ha
  have h₂ : 2 ≤ rounded D.q v.2 := by
    refine hb.trans ?_
    rw [rounded,← Nat.mul_div_cancel' hd]
    exact Nat.mul_le_mul_left _ (Nat.div_le_div_right hl)
  have h₃ : rounded D.q v.2 ≤ rounded D.q (P.slide j e v.2) :=
    Nat.mul_le_mul_left _ (Nat.div_le_div_right (P.slide_ge _ _ _))
  exact div_le_div_of_nonneg_right (w_anti h₂ h₃)
    (Tile.density_pos (scale_lo P.lab.timing P.lab.prepared v.1)).le

lemma copy_risk (P : Plan) (j e u N m : ℕ) :
    P.lab.risk u (fun C => ¬ TailOK N m (P.lab.f (P.sampleCopy j e u C))) ≤
    P.lab.risk u (fun C => ¬ TailOK N m (P.lab.f C)) :=
  pull_event (P.lab.probs u) (filter_subset _ _) (maps_image (image_subset_iff.mp (P.live_maps j e u))) (P.coord_inj j e u)
    (P.live_le j e u) (tail_failure P.lab N m)


theorem read_copy (hi : P.start ≤ i) (hu : i < u) (hx : dy i ≤ x)
    (hx' : x < 2 * dy i) (hs : P.slide j e x < 2 * dy i) (C : Finset V) :
    P.lab.f (P.sampleCopy j e u C) x = P.lab.f C (P.slide j e x) := by
  let t := P.lab.band i
  let D := word P.lab.B P.lab.A t
  have hv := (P.valid i hi).valid
  have hl := layer_eq hx hx'
  obtain ⟨b,hb,he⟩ := slide_shift hi j e
  obtain ⟨hx₁,hx₂⟩ := P.lab.covers hv hx hx'
  obtain ⟨hy₁,hy₂⟩ := P.lab.covers hv (hx.trans (P.slide_ge j e x)) hs
  have hd : D.q ∣ dy i := word_dvd hi
  have hc := same_column D.pos hd (dvd_mul_of_dvd_right hd 2) (D.encode_div x) hx hx'
  have hh := layer_eq hc.1 hc.2
  have hV : (t,D.encode x) ∈ P.live j e u := by
    have hc' := P.lab.covers hv hc.1 hc.2
    apply mem_filter.mpr
    refine ⟨(mem_S _).mpr ⟨(P.lab.band_le i).trans_lt (by omega),hc'⟩,
      (dy_le.mpr hi).trans hc.1,?_,?_⟩
    · exact congrArg P.lab.band hh.symm
    dsimp only
    rw [he _ hh,hh]
    have hm : D.encode x + b = D.encode (P.slide j e x) := by
      rw [he _ hl,(encode_shift D hb x).2]
    rw [hm]
    exact (same_column D.pos hd (dvd_mul_of_dvd_right hd 2) (D.encode_div _)
      (hx.trans (P.slide_ge j e x)) hs).2
  have hei : P.coord j e (t,D.encode x) = (t,D.encode (P.slide j e x)) := by
    dsimp only [coord]
    rw [he _ hh,he _ hl,(encode_shift D hb x).2]
  have hsel : (t,D.encode x) ∈ P.sampleCopy j e u C ↔ (t,D.encode (P.slide j e x)) ∈ C := by
    rw [sampleCopy,pull_iff,hei]
    exact and_iff_right hV
  have hm : P.slide j e x % D.q = x % D.q := by rw [he _ hl,(encode_shift D hb x).1]
  have hp : x ∈ P.lab.pick (P.sampleCopy j e u C) ↔ P.slide j e x ∈ P.lab.pick C := by
    rw [Lab.pick,Lab.pick,selected_iff _ _ hx₁ hx₂,selected_iff _ _ hy₁ hy₂]
    exact and_congr (by rw [hm]) hsel
  simp only [Lab.f,memWeight,hp]

def Pass (P : Plan) (j u : ℕ) (C : Finset V) : Prop :=
  Accurate (dy j) (P.M j) (P.lab.f C) ∧
    ∀ e ∈ range (P.M j ^ 3),
      TailOK (dy j) (P.M j) (P.lab.f (P.sampleCopy j e u C))

lemma pass_risk (hj : P.start ≤ j) (hu : j < u) :
    P.lab.risk u (fun C => ¬ P.Pass j u C) ≤ loss j := by
  let E := fun e C => ¬ TailOK (dy j) (P.M j) (P.lab.f (P.sampleCopy j e u C))
  have h := P.lab.any_le (range (P.M j ^ 3)) E
    (fun e _ => P.copy_risk j e u (dy j) (P.M j))
  rw [card_range] at h
  let F := fun C => ¬ Accurate (dy j) (P.M j) (P.lab.f C)
  refine (P.lab.mono (F := fun C => F C ∨ ∃ e ∈ range (P.M j ^ 3), E e C) ?_).trans
    (P.lab.union_le.trans ((add_le_add le_rfl h).trans ((P.valid j hj).risk u hu)))
  intro C hn
  unfold Pass at hn
  by_cases ha : Accurate (dy j) (P.M j) (P.lab.f C)
  · right
    by_contra! hm
    exact hn ⟨ha,fun e he => not_not.mp (hm e he)⟩
  exact Or.inl ha

lemma total_loss (a b : ℕ) : ∑ i ∈ Ico a b, loss i < 1 := by
  by_cases h : a ≤ b
  · have g : loss = fun j => - (1 / ((j+1:ℕ)+1:ℝ)) - -(1 / (j+1:ℝ)) := by
      funext j
      unfold loss
      push_cast
      ring
    rw [g]
    simp only
    rw [sum_Ico_sub (fun i : ℕ => -(1 / (i+1:ℝ))) h]
    have ha : 1 / (a+1:ℝ) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) a]
    linarith [show 0 < 1/(b+1:ℝ) by positivity]
  simp [Ico_eq_empty_of_le (not_le.mp h).le]

theorem sample_exists (P : Plan) (u : ℕ) :
    ∃ C : Finset V, ∀ j, P.start ≤ j → j < u → P.Pass j u C := by
  let E := fun j C => ¬ P.Pass j u C
  let T := Ico P.start u
  have he := eventMass_union_bound (P.lab.nn u) T E
  have ht : P.lab.risk u (fun C => ∃ j ∈ T, E j C) < 1 :=
    he.trans_lt ((sum_le_sum (fun j hj =>
      pass_risk (P := P) (mem_Ico.mp hj).1 (mem_Ico.mp hj).2)).trans_lt (total_loss _ _))
  by_contra! h
  have hg (C : Finset V) : ∃ j ∈ T, E j C := by
    obtain ⟨j,hj,hu,hf⟩ := h C
    exact ⟨j,mem_Ico.mpr ⟨hj,hu⟩,hf⟩
  simp [Lab.risk,eventMass,hg,bernoulli_total] at ht
end Plan
end CompatibleMasks
end

noncomputable section

open Finset Real Filter Erdos66
open scoped Classical Topology
namespace CompatibleMasks

/- Recover counts on arbitrary subintervals of an aligned dyadic piece.
   Summing the self convolution suffices on aligned intervals. Only
   two intervals of mesh length are lost at the ends. -/

variable {N m a b : ℕ} {f : ℕ → ℝ}

lemma aligned_count (s : Size N m) (h : Accurate N m f) (hf : ∀ x, 0 ≤ f x)
    (p : Piece N m a b) :
    |∑ x ∈ Ico a b, f x - ∑ x ∈ Ico a b, w x| ≤ 2 * mass N / (m:ℝ)^64 := by
  have hh := single_rect p.bounds.2.2 hf (h a b a b p p (Or.inr ⟨rfl,rfl⟩))
  apply hh.trans
  have hn := mass_nn N
  have hm := s.pm
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [cost,div_pow,mul_pow,mass_sq,← pow_mul]
  exact le_of_eq (by ring)

lemma piece_upper (s : Size N m) {x : ℕ} (hx : low N m ≤ x) (hu : x < 2*N) :
    w x ≤ 2 * (m:ℝ)^8 * unitWt N := by
  have hu' := unit_nn N
  have hx' : (0:ℝ) < x := by exact_mod_cast s.low_pos.trans_le hx
  have hn := s.pn
  have hh := s.low_real.ge.trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hx) (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  rw [w_sq,mul_pow,mul_pow, unit_sq,← pow_mul,show 8*2 = 16 by rfl,← mul_div_assoc,
    div_le_div_iff₀ hx' hn]
  calc
    _ ≤ (2*lg N)*N := mul_le_mul_of_nonneg_right (log_bound s.big hu.le) hn.le
    _ ≤ (4*lg N) * ((m:ℝ)^16*x) :=
      mul_le_mul (by linarith [lg_nn N]) hh hn.le (by linarith [lg_nn N])
    _ = _ := by ring

lemma grid_bracket {p l : ℕ} (hp : 0 < p) (ha : p ∣ a) (hb : p ∣ b) (hl : a ≤ l)
    (hh : l ≤ b) : ∃ u v, a ≤ u ∧ u ≤ l ∧ l ≤ v ∧ v ≤ b ∧ v ≤ u+p ∧ p ∣ u ∧ p ∣ v := by
  let u := p * (l/p)
  have hu : a ≤ u := (Nat.mul_div_cancel' ha).symm.le.trans
    (Nat.mul_le_mul_left _ (Nat.div_le_div_right hl))
  have hd : p ∣ u := dvd_mul_right _ _
  have hr : u ≤ l ∧ l < u+p := by
    have := Nat.mod_lt l hp
    have := Nat.mod_add_div l p
    dsimp only [u]
    omega
  refine ⟨u,min (u+p) b,hu,hr.1,le_min hr.2.le hh,min_le_right _ _,min_le_left _ _,hd,?_⟩
  rcases le_total (u+p) b with h|h
  · rw [min_eq_left h]; exact dvd_add hd (dvd_refl _)
  rw [min_eq_right h]
  exact hb

lemma trim_count (s : Size N m) (h : Accurate N m f) (hf : ∀ x, 0 ≤ f x)
    (p : Piece N m a b) {l r : ℕ} (hl : a ≤ l) (hr : r ≤ b)
    (hal : mesh N m ∣ l) (har : mesh N m ∣ r) :
    |∑ x ∈ Ico l r, f x - ∑ x ∈ Ico l r, w x| ≤ 2 * mass N / (m:ℝ)^64 := by
  by_cases hlt : l < r
  · obtain ⟨k,hk,hk'⟩ := p.block
    exact aligned_count s h hf ⟨⟨p.bounds.1.trans hl,hlt,hr.trans p.bounds.2.2⟩,
      ⟨hal,har⟩,k,hk.trans hl,hr.trans hk'⟩
  rw [Ico_eq_empty_of_le (le_of_not_gt hlt),sum_empty,sum_empty,sub_zero,abs_zero]
  exact div_nonneg (mul_nonneg (by norm_num) (mass_nn N)) (by positivity)

lemma endpoint_error (s : Size N m) (p : Piece N m a b)
    {l r u v : ℕ} (hl : a ≤ l) (hr : r ≤ b) (hu : l ≤ u) (hv : v ≤ r)
    (hl' : u ≤ l + mesh N m) (hr' : r ≤ v + mesh N m) :
    (∑ x ∈ Ico l r, w x) ≤ (∑ x ∈ Ico u v, w x) + 4 * mass N / (m:ℝ)^64 := by
  have hsub : Ico u v ⊆ Ico l r := Ico_subset_Ico hu hv
  let T := Ico l r \ Ico u v
  have ht : T.card ≤ 2 * mesh N m := by
    unfold T
    rw [card_sdiff_of_subset hsub]
    simp only [Nat.card_Ico]
    omega
  have hb := (Nat.cast_le (α := ℝ)).mpr ht
  rw [Nat.cast_mul,Nat.cast_ofNat] at hb
  have hh : ∑ x ∈ T, w x ≤ T.card * (2 * (m:ℝ)^8 * unitWt N) := by
    apply sum_le_card_nsmul _ _ _ (fun x hx => ?_) |>.trans
    · rw [nsmul_eq_mul]
    obtain ⟨ha,hb⟩ := mem_Ico.mp (mem_sdiff.mp hx).1
    exact piece_upper s (p.bounds.1.trans (hl.trans ha)) (hb.trans_le (hr.trans p.bounds.2.2))
  have hp := s.pm
  have hm : (1:ℝ) ≤ m := by exact_mod_cast s.mp
  have he : (T.card:ℝ) * (2 * (m:ℝ)^8 * unitWt N) ≤ 4 * mass N / (m:ℝ)^64 := calc
    _ ≤ 2 * mesh N m * (2 * (m:ℝ)^8 * unitWt N) :=
      mul_le_mul_of_nonneg_right hb (by have := unit_nn N; positivity)
    _ = 4 * mass N / (m:ℝ)^120 := by
      rw [eq_div_iff (by positivity), mass]
      calc
        _ = 4 * ((m:ℝ)^128 * mesh N m * unitWt N) := by ring
        _ = _ := by rw [s.mesh_real]
    _ ≤ _ := div_le_div_of_nonneg_left (by have := mass_nn N; positivity)
      (by positivity) (pow_le_pow_right₀ hm (by decide))
  have he' := sum_sdiff hsub (f := w)
  change ∑ x ∈ T, w x + _ = _ at he'
  linarith

lemma sub_count (s : Size N m) (h : Accurate N m f) (hf : ∀ x, 0 ≤ f x)
    (p : Piece N m a b) {l r : ℕ} (hl : a ≤ l) (hr : r ≤ b) :
    |∑ x ∈ Ico l r, f x - ∑ x ∈ Ico l r, w x| ≤ 6 * mass N / (m:ℝ)^64 := by
  by_cases hlt : l < r
  · obtain ⟨i,k,hi,hi',hk,hk',hik,ei,ek⟩ :=
      grid_bracket s.mesh_pos p.aligned.1 p.aligned.2 hl (hlt.le.trans hr)
    obtain ⟨u,v,hu,hu',hv,hv',huv,eu,ev⟩ :=
      grid_bracket s.mesh_pos p.aligned.1 p.aligned.2 (hl.trans hlt.le) hr
    have ga := abs_le.mp (trim_count s h hf p hi hv' ei ev)
    have gb := abs_le.mp (trim_count s h hf p (hl.trans hk) (hu'.trans hr) ek eu)
    have t₁ := endpoint_error s p hi hv' hi' hv (by omega) (by omega)
    have t₂ := endpoint_error s p hl hr hk hu' (by omega) (by omega)
    have f₁ : ∑ x ∈ Ico l r, f x ≤ ∑ x ∈ Ico i v, f x :=
      sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico hi' hv) (fun x _ _ => hf x)
    have f₂ : ∑ x ∈ Ico k u, f x ≤ ∑ x ∈ Ico l r, f x :=
      sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico hk hu') (fun x _ _ => hf x)
    rw [show 6 * mass N / (m:ℝ)^64 = 2 * mass N / (m:ℝ)^64 + 4 * mass N / (m:ℝ)^64 by ring]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [Ico_eq_empty_of_le (le_of_not_gt hlt),sum_empty,sum_empty,sub_zero,abs_zero]
  exact div_nonneg (mul_nonneg (by norm_num) (mass_nn N)) (by positivity)
end CompatibleMasks
end

noncomputable section

open Finset Real Filter Erdos66
open scoped Classical Topology
namespace CompatibleMasks

open Erdos66.Experiment

def mask (A : Set ℕ) (N m i : ℕ) : Finset ℕ :=
  (range (period N m)).filter fun x => source N m i + x ∈ A

def freq (A : Set ℕ) (N m i : ℕ) : ℝ :=
  (mask A N m i).card / (period N m:ℝ)

lemma mask_subset (A : Set ℕ) (N m i : ℕ) :
    mask A N m i ⊆ range (period N m) := filter_subset _ _

lemma freq_nn (A : Set ℕ) (N m i : ℕ) : 0 ≤ freq A N m i := by unfold freq; positivity

lemma mass_period {N m : ℕ} (s : Size N m) :
    mass N = (m:ℝ)^3 * (period N m * unitWt N) := by
  rw [← mul_assoc,s.period_real,mass]

lemma period_unit {N m : ℕ} (s : Size N m) :
    (period N m:ℝ) * unitWt N ^ 2 = lg N / (m:ℝ)^3 := by
  have hp := s.pm
  rw [eq_div_iff (by positivity)]
  calc
    _ = unitWt N * ((m:ℝ)^3 * (period N m * unitWt N)) := by ring
    _ = _ := by rw [← mass_period s,unit_mass s.np]

lemma real_powers {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : 0 ≤ x)
    {a b : ℕ} (h : a ≤ b) : x / (m:ℝ)^b ≤ x / (m:ℝ)^a :=
  div_le_div_of_nonneg_left hx (by positivity)
    (pow_le_pow_right₀ (show (1:ℝ) ≤ m by exact_mod_cast hm) h)

lemma mean_period {N m : ℕ} (s : Size N m) :
    2 * mass N / (m:ℝ)^64 ≤ period N m * (2 * unitWt N / m) := by
  have hm := s.pm
  apply (real_powers s.mp (show 0 ≤ 2 * mass N from mul_nonneg (by norm_num) (mass_nn N))
    (show 4 ≤ 64 by decide)).trans
  rw [mass_period s]
  exact le_of_eq (by field_simp)

lemma mask_sum (A : Set ℕ) (N m i : ℕ) :
    (mask A N m i).card = ∑ x ∈ Ico (source N m i) (source N m i + period N m), memWeight A x := by
  rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left,mask,card_eq_sum_ones,Nat.cast_sum,sum_filter]
  simp [memWeight]

structure Row (N m : ℕ) (A : Set ℕ) : Prop where
  size : Size N m
  dyadic : ∃ j, N = dy j
  good : Accurate N m (memWeight A)

namespace Row
variable {N m i k x : ℕ} {A : Set ℕ} (h : Row N m A)
include h

lemma piece (hi : i < m) : Piece N m (source N m i) (source N m i + period N m) := by
  have s := h.size
  obtain ⟨hl,hu⟩ := s.source_bounds hi
  obtain ⟨j,hj⟩ := h.dyadic
  have hb : mesh N m ∣ source N m i :=
    dvd_add s.mesh_dvd (dvd_mul_of_dvd_right s.mesh_period _)
  exact ⟨⟨s.low_le.trans hl,Nat.lt_add_of_pos_right s.period_pos,hu⟩,⟨hb,dvd_add hb s.mesh_period⟩,
    j,hj ▸ hl,by rwa [← hj]⟩

lemma variation (hi : i < m) (hx : N ≤ x) (hc : cell N m x = i)
    {y : ℕ} (hy : y ∈ Ico (source N m i) (source N m i + period N m)) :
    |w y - w x| ≤ 2 * unitWt N / m := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hy
  have s := h.size
  have hb := (s.source_bounds hi).1.trans hl
  have hd := s.source_cell i hl hu
  exact fluctuation s.big s.mp hb hx (s.same_cell _ hb hx hd hc) (s.same_cell _ hx hb hc hd)

lemma density (hi : i < m) (hx : N ≤ x) (hc : cell N m x = i) :
    |freq A N m i - w x| ≤ 4 * unitWt N / m := by
  let u := source N m i
  let q := period N m
  let T := Ico u (u+q)
  have ht : T.card = q := by simp [T]
  have hq : (0:ℝ) < q := by exact_mod_cast h.size.period_pos
  have ha := (aligned_count h.size h.good (fun y => by unfold memWeight; split <;> norm_num)
    (h.piece hi)).trans (mean_period h.size)
  have hb : |∑ y ∈ T, w y - q * w x| ≤ q * (2 * unitWt N / m) := by
    have he := (abs_sum_le_sum_abs (fun y => w y - w x) T).trans
      (sum_le_sum (fun y hy => h.variation hi hx hc hy))
    rwa [sum_sub_distrib,sum_const,ht,nsmul_eq_mul,sum_const,ht,nsmul_eq_mul] at he
  have hs : |((mask A N m i).card:ℝ) - q * w x| ≤ q * (4 * unitWt N / m) := by
    rw [mask_sum]
    refine (abs_sub_le _ (∑ y ∈ T, w y) _).trans ((add_le_add ha hb).trans ?_)
    dsimp [q]
    exact le_of_eq (by ring)
  change |((mask A N m i).card:ℝ)/q - w x| ≤ _
  rw [div_sub' hq.ne',abs_div,abs_of_pos hq,div_le_iff₀ hq,mul_comm _ (q:ℝ)]
  exact hs

lemma freq_bound (hi : i < m) : freq A N m i ≤ 6 * unitWt N := by
  have s := h.size
  have hl := (s.source_bounds hi).1
  have hc := s.source_cell i le_rfl (Nat.lt_add_of_pos_right s.period_pos)
  have a := (abs_le.mp (h.density hi hl hc)).2
  have b : 4 * unitWt N / m ≤ 4 * unitWt N :=
    div_le_self (by have := unit_nn N; positivity) (by exact_mod_cast s.mp)
  linarith [local_upper s.big hl]

lemma profile (hx : N ≤ x) (hu : x < 2*N) :
    |freq A N m (cell N m x) - √(log (x:ℝ)/x)| ≤ 5 * unitWt N / m := by
  have s := h.size
  exact (abs_sub_le _ (w x) _).trans ((add_le_add
    (h.density (s.cell_lt hu) hx rfl) (target_close s.big s.mp hx s.main)).trans
      (le_of_eq (by ring)))
end Row

namespace Plan
variable {P : Plan} {i u x : ℕ} {C : Finset V}

lemma row (hi : P.start ≤ i) (hp : P.Pass i u C) :
    Row (dy i) (P.M i) (P.lab.pick C) := ⟨P.sz hi,⟨i,rfl⟩,hp.1⟩

lemma mask_mem (hi : P.start ≤ i) (hx : dy i ≤ x) (hu : x < 2 * dy i) :
    x ∈ P.points C ↔ x % P.q i ∈ mask (P.lab.pick C) (dy i) (P.M i) (cell (dy i) (P.M i) x) := by
  rw [point hi hx hu,(P.sz hi).source_residue hx,mask,mem_filter]
  exact (and_iff_right (mem_range.mpr (Nat.mod_lt x (P.sz hi).period_pos))).symm
end Plan
end CompatibleMasks
end

noncomputable section

open Finset Real Filter Erdos66
open scoped Classical Topology
namespace CompatibleMasks

def mate (q z x : ℕ) := (z+q-x) % q

section
variable {q z x : ℕ}

lemma mate_sum (hz : z < q) (hx : x < q) :
    x + mate q z x = z ∨ x + mate q z x = z + q := by
  unfold mate
  by_cases h : x ≤ z
  · left
    rw [Nat.mod_eq_sub_mod (by omega : z+q-x ≥ q),
      Nat.mod_eq_of_lt (by omega : z+q-x-q < q)]
    omega
  right
  rw [Nat.mod_eq_of_lt (by omega : z+q-x < q)]
  omega

lemma mate_lt (hz : z < q) (x : ℕ) : mate q z x < q := Nat.mod_lt _ (by omega)

lemma mate_unique (hz : z < q) (hx : x < q) {y : ℕ} (hy : y < q)
    (he : x + y = z ∨ x + y = z + q) : mate q z x = y := by
  have := mate_sum hz hx
  have := mate_lt hz x
  omega

lemma cyclic_sum (f : ℕ → ℝ) (a b : ℕ) (hz : z < q) :
    (∑ x ∈ range q, f (a+x) * f (b+mate q z x)) =
    conv (cut f a (a+q)) (cut f b (b+q)) (a+b+z) +
    conv (cut f a (a+q)) (cut f b (b+q)) (a+b+z+q) := by
  let T := rect a (a+q) b (b+q)
  have hd : Disjoint (T (a+b+z)) (T (a+b+z+q)) := by
    refine disjoint_left.mpr fun _ hx hy => ?_
    have := in_rect.mp hx
    have := in_rect.mp hy
    omega
  rw [rect_conv,rect_conv, ← sum_union hd]
  refine sum_bij (fun x _ => (a+x,b+mate q z x)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    have hx' := mem_range.mp hx
    have := mate_sum hz hx'
    have := mate_lt hz x
    simp only [mem_union,T,in_rect]
    omega
  · intro x _ y _ h
    exact Nat.add_left_cancel (congrArg Prod.fst h)
  · intro p hp
    simp only [mem_union,T,in_rect] at hp
    have he := mate_unique hz (by omega : p.1-a < q) (by omega : p.2-b < q)
      (by omega)
    exact ⟨p.1-a,mem_range.mpr (by omega),Prod.ext (by dsimp; omega) (by dsimp; omega)⟩

lemma cyclic_mask (A : Set ℕ) (N m i k : ℕ) (hz : z < period N m) :
    (((mask A N m i).filter (fun x => (z+period N m-x) % period N m ∈ mask A N m k)).card : ℝ) =
      ∑ x ∈ range (period N m), memWeight A (source N m i+x) *
        memWeight A (source N m k+mate (period N m) z x) := by
  rw [card_eq_sum_ones,Nat.cast_sum,sum_filter,mask,sum_filter]
  refine sum_congr rfl fun x _ => ?_
  have ht : (z+period N m-x) % period N m ∈ range (period N m) :=
    mem_range.mpr (mate_lt hz x)
  simp only [mask,mem_filter,ht,true_and,memWeight,mate,Nat.cast_one]
  split_ifs <;> simp_all
end

theorem Accurate.flip {N m a b c d : ℕ} {f : ℕ → ℝ}
    (h : Accurate N m f) (p : Piece N m a b) (p' : Piece N m c d)
    (e : b ≤ c ∨ d ≤ a ∨ a = c ∧ b = d) (n : ℕ) :
    |conv (cut f a b) (cut f c d) n - conv (cut w a b) (cut w c d) n| ≤ cost N m := by
  rcases e with e|e|e
  · exact h _ _ _ _ p p' (Or.inl e) n
  · rw [conv_comm,conv_comm (cut w _ _)]
    exact h _ _ _ _ p' p (Or.inl e) n
  exact h _ _ _ _ p p' (Or.inr e) n

namespace Row
variable {N m i k z : ℕ} {A : Set ℕ} (h : Row N m A)
include h

lemma cyclic_error (hi : i < m) (hk : k < m) (hz : z < period N m) :
    |(∑ x ∈ range (period N m), memWeight A (source N m i+x) *
        memWeight A (source N m k+mate (period N m) z x)) -
     (∑ x ∈ range (period N m), w (source N m i+x) *
        w (source N m k+mate (period N m) z x))| ≤ 2 * cost N m := by
  rw [cyclic_sum _ _ _ hz,cyclic_sum _ _ _ hz]
  let a := source N m i
  let b := source N m k
  let q := period N m
  have hd : a+q ≤ b ∨ b+q ≤ a ∨ a = b ∧ a+q = b+q := by
    rcases lt_trichotomy (topSlot m i) (topSlot m k) with e|e|e
    · left
      have ht := Nat.mul_le_mul_right q (show topSlot m i+1 ≤ topSlot m k from e)
      rw [Nat.succ_mul] at ht
      change N+topSlot m i*q+q ≤ N+topSlot m k*q
      omega
    · have he : a = b := congrArg (first N m) e
      exact Or.inr (Or.inr ⟨he,by rw [he]⟩)
    · right; left
      have ht := Nat.mul_le_mul_right q (show topSlot m k+1 ≤ topSlot m i from e)
      rw [Nat.succ_mul] at ht
      change N+topSlot m k*q+q ≤ N+topSlot m i*q
      omega
  have h₁ := h.good.flip (h.piece hi) (h.piece hk) hd (a+b+z)
  have h₂ := h.good.flip (h.piece hi) (h.piece hk) hd (a+b+z+q)
  rw [show ∀ x y z r : ℝ, x+y-(z+r) = x-z+(y-r) by intros; ring]
  exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (two_mul _).symm)

lemma source_close (hi : i < m) {x : ℕ} (hx : x < period N m) :
    |w (source N m i+x) - freq A N m i| ≤ 4 * unitWt N / m := by
  rw [abs_sub_comm]
  have hl := (h.size.source_bounds hi).1
  exact h.density hi (hl.trans (Nat.le_add_right _ x))
    (h.size.source_cell i (Nat.le_add_right _ _) (Nat.add_lt_add_left hx _))

lemma pair_weight (hi : i < m) (hk : k < m) {x y : ℕ}
    (hx : x < period N m) (hy : y < period N m) :
    |w (source N m i+x)*w (source N m k+y) - freq A N m i * freq A N m k| ≤
      32 * unitWt N ^ 2 / m := by
  have hw := local_upper h.size.big ((h.size.source_bounds hk).1.trans (Nat.le_add_right _ y))
  rw [show ∀ a b c d : ℝ, a*b-c*d = (a-c)*b+c*(b-d) by intros; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (w_nn _),abs_of_nonneg (freq_nn _ _ _ _)]
  refine (add_le_add
    (mul_le_mul (h.source_close hi hx) hw (w_nn _) (by have := unit_nn N; positivity))
    (mul_le_mul (h.freq_bound hi) (h.source_close hk hy) (abs_nonneg _)
      (by have := unit_nn N; positivity))).trans ?_
  exact le_of_eq (by ring)

theorem cyclic (hi : i < m) (hk : k < m) (hz : z < period N m) :
    |(((mask A N m i).filter (fun x => (z+period N m-x) % period N m ∈ mask A N m k)).card : ℝ) -
      period N m * freq A N m i * freq A N m k| ≤
        (34 / (m:ℝ)) * period N m * lg N / N := by
  let q := period N m
  rw [cyclic_mask _ _ _ _ _ hz]
  have ht : |(∑ x ∈ range q, w (source N m i+x) * w (source N m k+mate q z x)) -
        q * freq A N m i * freq A N m k| ≤ q * (32 * unitWt N ^ 2 / m) := by
    rw [mul_assoc, ← nsmul_eq_mul,← nsmul_eq_mul,← card_range q, ← sum_const,← sum_const, card_range,
      ← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx =>
      h.pair_weight hi hk (mem_range.mp hx) (mate_lt hz x))
  apply (abs_sub_le _ _ _).trans
  refine (add_le_add (h.cyclic_error hi hk hz) ht).trans ?_
  have hc : cost N m ≤ q * unitWt N ^ 2 / m := by
    rw [show q = period N m by rfl,period_unit h.size, div_div,← pow_succ]
    exact real_powers h.size.mp (lg_nn N) (by decide)
  refine (add_le_add (mul_le_mul_of_nonneg_left hc (show (0:ℝ) ≤ 2 by norm_num)) le_rfl).trans ?_
  rw [unit_sq]
  unfold q
  exact le_of_eq (by ring)
end Row
end CompatibleMasks
end

noncomputable section

open Finset Real Filter Erdos66
open scoped Classical Topology
namespace CompatibleMasks

open Erdos66.Experiment

namespace Plan
variable {P : Plan} {C : Finset V} {i j r s u x : ℕ}

def avg (P : Plan) (C : Finset V) (j y : ℕ) :=
  freq (P.lab.pick C) (dy j) (P.M j) (cell (dy j) (P.M j) y)

def term (P : Plan) (C : Finset V) (j : ℕ) (z : ℕ × ℕ) :=
  P.a C z.1 * (P.a C z.2 - P.avg C j z.2)

def slab (P : Plan) (i r j s n : ℕ) :=
  rect (P.base i r) (P.base i r + P.q i) (P.base j s) (P.base j s + P.q j) n

structure Pair (P : Plan) (i r j s : ℕ) : Prop where
  early : P.start ≤ i
  near : low (dy j) (P.M j) ≤ dy i
  lt : i < j
  old : r < P.M i ^ 3
  new : s < P.M j ^ 3

lemma avg_slot (hj : P.start ≤ j) (C : Finset V)
    (hl : P.base j s ≤ x) (hu : x < P.base j s + P.q j) :
    P.avg C j x = freq (P.lab.pick C) (dy j) (P.M j) (s / P.M j^2) := by
  rw [avg,(P.sz hj).eq_cell,(P.sz hj).eq_slot hl hu]

lemma avg_le (hj : P.start ≤ j) (g : P.Pass j u C) {x : ℕ} (hu : x < 2*dy j) :
    P.avg C j x ≤ 6 * unitWt (dy j) :=
  (row hj g).freq_bound ((P.sz hj).cell_lt hu)

lemma shift_close (hj : P.start ≤ j) (g : P.Pass j u C) (hs : s < P.M j ^ 3)
    (hl : P.base j s ≤ x) (hu : x < P.base j s + P.q j) :
    |w (x + P.shift j s) - freq (P.lab.pick C) (dy j) (P.M j) (s / P.M j ^ 2)| ≤
      4 * unitWt (dy j) / P.M j := by
  have h := P.sz hj
  have hi := h.group_lt hs
  have h₁ : source (dy j) (P.M j) (s / P.M j ^ 2) ≤ x + P.shift j s := by
    rw [← h.first_delta]
    exact Nat.add_le_add_right hl _
  have h₂ : x + P.shift j s < source (dy j) (P.M j) (s / P.M j ^ 2) + P.q j := by
    rw [← h.first_delta,add_right_comm]
    exact Nat.add_lt_add_right hu _
  rw [abs_sub_comm]
  exact (row hj g).density hi ((h.source_bounds hi).1.trans h₁) (h.source_cell _ h₁ h₂)

namespace Pair
variable (p : P.Pair i r j s)
include p

theorem current : P.start ≤ j := p.early.trans p.lt.le

theorem intervals :
    Piece (dy j) (P.M j) (P.base i r + P.shift i r)
      (P.base i r + P.q i + P.shift i r) ∧
    Piece (dy j) (P.M j) (P.base j s + P.shift j s)
      (P.base j s + P.q j + P.shift j s) ∧
    P.base i r + P.q i + P.shift i r ≤ P.base j s + P.shift j s := by
  refine ⟨tile_source p.current p.early p.lt.le p.near p.old,
    tile_source p.current p.current le_rfl (P.sz p.current).low_le p.new,?_⟩
  have h := P.sz p.early
  have hi := (h.source_bounds (h.group_lt p.old)).2
  have he : P.base i r + P.q i + P.shift i r ≤ 2 * dy i := by
    rw [add_right_comm,base,shift,h.first_delta]
    exact hi
  have hj : dy j ≤ P.base j s := Nat.le_add_right _ _
  exact he.trans ((dy_succ i).symm.le.trans
    ((dy_le.mpr p.lt).trans (hj.trans (Nat.le_add_right _ _))))

theorem product (g : P.Pass j u C) (n : ℕ) :
    |(∑ z ∈ P.slab i r j s n, P.a C z.1 * P.a C z.2) -
     (∑ z ∈ P.slab i r j s n, w (z.1 + P.shift i r) * w (z.2 + P.shift j s))| ≤
        cost (dy j) (P.M j) := by
  obtain ⟨ha,hb,hc⟩ := p.intervals
  have he := g.1 _ _ _ _ ha hb (Or.inl hc) (n + P.shift i r + P.shift j s)
  rw [rect_conv,rect_conv,rect_shift,rect_shift] at he
  refine le_trans (le_of_eq ?_) he
  refine congrArg abs (congrArg (fun a => a - _) (sum_congr rfl ?_))
  intro z hz
  obtain ⟨_,h₁,h₂,h₃,h₄⟩ := in_rect.mp hz
  rw [source_val C p.early h₁ h₂ p.old,source_val C p.current h₃ h₄ p.new]

theorem first_sum (g : P.Pass j u C) (n : ℕ) :
    |(∑ z ∈ P.slab i r j s n, P.a C z.1) -
     (∑ z ∈ P.slab i r j s n, w (z.1 + P.shift i r))| ≤
        6 * mass (dy j) / (P.M j:ℝ)^64 := by
  have hx : (∑ z ∈ P.slab i r j s n, P.a C z.1) =
      ∑ z ∈ P.slab i r j s n, P.lab.f C (z.1+P.shift i r) := by
    refine sum_congr rfl fun z hz => ?_
    obtain ⟨_,h₁,h₂,_⟩ := in_rect.mp hz
    exact source_val C p.early h₁ h₂ p.old
  let a := P.base i r
  let b := P.base i r + P.q i
  let c := P.base j s
  let d := P.base j s + P.q j
  let T := rect (a+P.shift i r) (b+P.shift i r) (c+P.shift j s) (d+P.shift j s)
    (n+P.shift i r+P.shift j s)
  have he (f : ℕ → ℝ) : (∑ z ∈ P.slab i r j s n, f (z.1 + P.shift i r)) =
      ∑ z ∈ T, f z.1 :=
    (rect_shift (fun z => f z.1) a b c d n (P.shift i r) (P.shift j s)).symm
  rw [hx,he,he]
  dsimp only [T]
  rw [rect_first,rect_first]
  exact sub_count (P.sz p.current) g.1 (P.lab.f_nn C) p.intervals.1
    (le_max_left _ _) (min_le_left _ _)

theorem weighted (g : P.Pass j u C) (n : ℕ) :
    |(∑ z ∈ P.slab i r j s n, w (z.1 + P.shift i r) * w (z.2 + P.shift j s)) -
     (∑ z ∈ P.slab i r j s n, w (z.1 + P.shift i r)) *
       freq (P.lab.pick C) (dy j) (P.M j) (s / P.M j ^ 2)| ≤
      (∑ z ∈ P.slab i r j s n, w z.1) * (4 * unitWt (dy j) / P.M j) := by
  rw [sum_mul,← sum_sub_distrib, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z hz => ?_)
  obtain ⟨_,h₁,_,h₃,h₄⟩ := in_rect.mp hz
  have ht : 2 ≤ z.1 := (dy_two (P.one.trans p.early)).trans
    (((P.sz p.early).first_bounds p.old).1.trans h₁)
  rw [← mul_sub,abs_mul,abs_of_nonneg (w_nn _)]
  exact mul_le_mul (w_anti ht (Nat.le_add_right _ _))
    (shift_close p.current g p.new h₃ h₄) (abs_nonneg _) (w_nn _)

theorem expand_term (C : Finset V) (n : ℕ) :
    ∑ z ∈ P.slab i r j s n, P.term C j z =
    (∑ z ∈ P.slab i r j s n, P.a C z.1 * P.a C z.2) -
    (∑ z ∈ P.slab i r j s n, P.a C z.1) *
       freq (P.lab.pick C) (dy j) (P.M j) (s / P.M j ^ 2) := by
  rw [sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun z hz => ?_
  obtain ⟨_,_,_,h₁,h₂⟩ := in_rect.mp hz
  rw [term, avg_slot p.current C h₁ h₂,mul_sub]

theorem bound (g : P.Pass j u C) (n : ℕ) :
    |∑ z ∈ P.slab i r j s n, P.term C j z| ≤
      37 * lg (dy j) / (P.M j:ℝ)^64 +
      (∑ z ∈ P.slab i r j s n, w z.1) * (4 * unitWt (dy j) / P.M j) := by
  have h := P.sz p.current
  have hw := p.weighted g n
  have ht := p.product g n
  have ha := p.first_sum g n
  let d := freq (P.lab.pick C) (dy j) (P.M j) (s / P.M j ^ 2)
  have hd : d ≤ 6 * unitWt (dy j) := (row p.current g).freq_bound (h.group_lt p.new)
  have he := mul_le_mul ha hd (freq_nn _ _ _ _) (by have := mass_nn (dy j); positivity)
  have h₁ : 6 * mass (dy j) / (P.M j:ℝ)^64 * (6 * unitWt (dy j)) =
      36 * lg (dy j) / (P.M j:ℝ)^64 := by
    rw [← unit_mass h.np]
    ring
  have h₂ : cost (dy j) (P.M j) ≤ lg (dy j) / (P.M j:ℝ)^64 :=
    real_powers h.mp (lg_nn _) (by decide)
  rw [h₁,← abs_of_nonneg (show 0 ≤ d from freq_nn _ _ _ _),← abs_mul,sub_mul] at he
  have eh := (abs_sub_comm _ _).trans_le he
  rw [p.expand_term]
  refine (abs_sub_le _ _ _).trans ((add_le_add ht
    ((abs_sub_le _ _ _).trans (add_le_add hw eh))).trans ?_)
  rw [mul_div_assoc (36:ℝ),mul_div_assoc (37:ℝ)]
  linarith
end Pair
end Plan
end CompatibleMasks
end

noncomputable section

open Finset Real Filter Erdos66
open scoped Classical Topology
namespace CompatibleMasks

open Erdos66.Experiment

/-- Sum an estimate with a fixed error per occupied class and a
    second error proportional to the total of a weight. -/
lemma group_estimate {α β : Type} [DecidableEq β] (T : Finset α) (names : Finset β)
    (key : α → β) (f g : α → ℝ) {b v : ℝ} (hb : 0 ≤ b)
    (hm : ∀ z ∈ T, key z ∈ names)
    (h : ∀ z ∈ T,
      |∑ x ∈ T with key x = key z, f x| ≤ b + (∑ x ∈ T with key x = key z, g x) * v) :
    |∑ x ∈ T, f x| ≤ names.card * b + (∑ x ∈ T, g x) * v := by
  have ht : ∀ z ∈ T, key z ∈ T.image key := fun _ hz => mem_image_of_mem key hz
  rw [← sum_fiberwise_of_maps_to ht f, ← sum_fiberwise_of_maps_to ht g]
  apply (abs_sum_le_sum_abs _ _).trans
  have h₁ : ∀ y ∈ T.image key,
      |∑ x ∈ T with key x = y, f x| ≤ b + (∑ x ∈ T with key x = y, g x) * v := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact h z hz
  apply (sum_le_sum h₁).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card (image_subset_iff.mpr hm))) hb) le_rfl

namespace Plan
variable {P : Plan} {C : Finset V} {i j r s n u : ℕ}

def cutoff (P : Plan) (j : ℕ) := max (dy P.start) (low (dy j) (P.M j))

def closePairs (P : Plan) (j n : ℕ) :=
  rect (P.cutoff j) (dy j) (dy j) (2*dy j) n

def keys (P : Plan) (j : ℕ) :=
  Ico (j-P.level j*16) j ×ˢ (range (P.M j^3) ×ˢ range (P.M j^3))

def label (P : Plan) (j : ℕ) (z : ℕ × ℕ) :=
  (layer z.1,slot (dy (layer z.1)) (P.M (layer z.1)) z.1,slot (dy j) (P.M j) z.2)

lemma count_keys (P : Plan) (j : ℕ) : (P.keys j).card ≤ P.M j^22 := by
  rw [keys,card_product,card_product,Nat.card_Ico,card_range]
  have h₁ : j - (j-P.level j*16) ≤ P.level j*16 := by omega
  have h₂ : P.level j*16 ≤ P.M j^16 := by
    rw [M,dy_pow]
    exact Nat.lt_two_pow_self.le
  exact (Nat.mul_le_mul_right _ (h₁.trans h₂)).trans_eq (by ring)

lemma close_info (hj : P.start ≤ j) {z : ℕ × ℕ} (hz : z ∈ P.closePairs j n) :
    P.Pair (layer z.1) (slot (dy (layer z.1)) (P.M (layer z.1)) z.1) j
      (slot (dy j) (P.M j) z.2) := by
  obtain ⟨_,ha,hb,_,hd⟩ := in_rect.mp hz
  obtain ⟨hx,hy⟩ := max_le_iff.mp ha
  have hi := layer_ge hx
  have hp := (dy_pos _).trans_le hx
  rw [P.lower_eq hj] at hy
  exact ⟨hi,by rw [P.lower_eq hj]; exact dy_le.mpr (layer_ge hy),layer_lt hb hp,
    (P.sz hi).slot_lt (layer_high _),(P.sz hj).slot_lt hd⟩

lemma label_mem (hj : P.start ≤ j) (z : ℕ × ℕ) (hz : z ∈ P.closePairs j n) :
    P.label j z ∈ P.keys j := by
  have h := close_info hj hz
  have hl := h.near
  rw [P.lower_eq hj,dy_le] at hl
  exact mem_product.mpr ⟨mem_Ico.mpr ⟨hl,h.lt⟩,mem_product.mpr
    ⟨mem_range.mpr (h.old.trans_le (Nat.pow_le_pow_left (P.Le h.lt.le) _)),mem_range.mpr h.new⟩⟩

lemma Pair.fiber (p : P.Pair i r j s) (n : ℕ) :
    ((P.closePairs j n).filter fun x => P.label j x = (i,r,s)) = P.slab i r j s n := by
  have ho := P.sz p.early
  have hn := P.sz p.current
  ext z
  rw [mem_filter,closePairs,slab,in_rect,in_rect]
  constructor
  · rintro ⟨⟨he,hx,hx',hy,hy'⟩,hm⟩
    simp only [label,Prod.mk.injEq] at hm
    obtain ⟨hi,hr,hs⟩ := hm
    have hl : dy i ≤ z.1 := by
      rw [← hi]
      exact layer_low ((dy_pos P.start).trans_le ((max_le_iff.mp hx).1))
    rw [hi] at hr
    obtain ⟨ha,hb⟩ := ho.slot_mem hl
    obtain ⟨hc,hd⟩ := hn.slot_mem hy
    rw [hr] at ha hb
    rw [hs] at hc hd
    exact ⟨he,ha,hb,hc,hd⟩
  rintro ⟨he,ha,hb,hc,hd⟩
  obtain ⟨ho₁,ho₂⟩ := ho.first_bounds p.old
  obtain ⟨hn₁,hn₂⟩ := hn.first_bounds p.new
  have hlt := hb.trans_le ho₂
  have h₁ := layer_eq (ho₁.trans ha) hlt
  have hh : P.cutoff j ≤ dy i := max_le (dy_le.mpr p.early) p.near
  have h₂ := hlt.trans_le ((dy_succ i).symm.le.trans (dy_le.mpr p.lt))
  refine ⟨⟨he,hh.trans (ho₁.trans ha),h₂,hn₁.trans hc,hd.trans_le hn₂⟩,?_⟩
  simp only [label,h₁,ho.eq_slot ha hb,hn.eq_slot hc hd]

lemma grouped (hj : P.start ≤ j) (g : P.Pass j u C) (n : ℕ) :
    |∑ z ∈ P.closePairs j n, P.term C j z| ≤
      (P.keys j).card * (37 * lg (dy j) / (P.M j:ℝ)^64) +
      (∑ z ∈ P.closePairs j n, w z.1) * (4 * unitWt (dy j) / P.M j) := by
  refine group_estimate _ _ (P.label j) _ (fun z => w z.1)
    (by have := lg_nn (dy j); positivity) (label_mem hj) ?_
  intro z hz
  have h := close_info hj hz
  have eq : ((P.closePairs j n).filter fun x => P.label j x = P.label j z) = _ := h.fiber n
  rw [eq]
  exact h.bound g n

theorem close_bound (hj : P.start ≤ j) (g : P.Pass j u C) (n : ℕ) :
    |∑ z ∈ P.closePairs j n, P.term C j z| ≤ 53 * lg (dy j) / P.M j := by
  have h := P.sz hj
  have hp := h.pm
  have hn := lg_nn (dy j)
  have ht : ((P.keys j).card:ℝ) ≤ (P.M j:ℝ)^22 := by exact_mod_cast P.count_keys j
  have h₁ : (P.keys j).card * (37 * lg (dy j) / (P.M j:ℝ)^64) ≤
      37 * lg (dy j) / P.M j := calc
    _ ≤ (P.M j:ℝ)^22 * (37 * lg (dy j) / (P.M j:ℝ)^64) :=
      mul_le_mul_of_nonneg_right ht (by positivity)
    _ = 37 * lg (dy j) / (P.M j:ℝ)^42 := by field_simp
    _ ≤ _ := by
      simpa only [pow_one] using real_powers h.mp (show 0 ≤ 37 * lg (dy j) by positivity)
        (show 1 ≤ 42 by decide)
  have h₂ : ∑ z ∈ P.closePairs j n, w z.1 ≤ 4 * mass (dy j) := by
    refine (rect_le_left w_nn le_rfl).trans ?_
    rw [mass_root,← mul_assoc]
    exact sum_w h.big (by omega)
  have h₃ := mul_le_mul_of_nonneg_right h₂
    (show 0 ≤ 4 * unitWt (dy j) / P.M j by have := unit_nn (dy j); positivity)
  apply (grouped hj g n).trans
  refine (add_le_add h₁ h₃).trans ?_
  rw [← unit_mass h.np]
  exact le_of_eq (by ring)
end Plan
end CompatibleMasks
end

noncomputable section

open Finset Real Filter Erdos66
open scoped Classical Topology
namespace CompatibleMasks

open Erdos66.Experiment

lemma mass_step (i : ℕ) : 30 * mass (dy i) ≤ 24 * mass (dy (i+1)) := by
  have h : (dy i:ℝ) * lg (dy i) ≤ (dy i:ℝ) * lg (dy (i+1)) := by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [dy_log,dy_log]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ i)) Grid.log_two_pos.le
  have hh := mul_nonneg (Nat.cast_nonneg (α := ℝ) (dy i)) (lg_nn (dy i))
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (mass_nn _))
  rw [mul_pow,mul_pow,mass_sq,mass_sq,dy_succ,Nat.cast_mul,Nat.cast_ofNat]
  rw [dy_succ] at h
  linarith

lemma low_mass {N m : ℕ} (s : Size N m) : mass (low N m) ≤ mass N / (m:ℝ)^8 := by
  have hs := s.pm
  have h := log_le_log (Nat.cast_pos.mpr s.low_pos) (Nat.cast_le.mpr s.low_le)
  rw [le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (mass_nn _)
  rw [mul_pow, mass_sq, mass_sq, ← pow_mul,show 8*2 = 16 by rfl]
  calc
    _ = ((m:ℝ)^16 * low N m) * lg (low N m) := by ring
    _ ≤ _ := by
      rw [s.low_real]
      exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

namespace Plan
variable {P : Plan} {C : Finset V} {i j r n u : ℕ}

theorem one_period (hi : P.start ≤ i) (g : P.Pass i u C) (hr : r < P.M i^3) :
    (∑ x ∈ Ico (P.base i r) (P.base i r + P.q i), P.a C x) ≤
    P.q i * (6 * unitWt (dy i)) := by
  have h := P.sz hi
  let b := r / P.M i^2
  have hb := (row hi g).freq_bound (h.group_lt hr)
  have hq := Nat.cast_pos (α := ℝ) |>.mpr h.period_pos
  have ht : (∑ x ∈ Ico (P.base i r) (P.base i r + P.q i), P.a C x) =
      ((mask (P.lab.pick C) (dy i) (P.M i) b).card : ℝ) := by
    rw [mask_sum,sum_Ico_eq_sum_range,sum_Ico_eq_sum_range,Nat.add_sub_cancel_left,
      Nat.add_sub_cancel_left]
    refine sum_congr rfl fun x hx => ?_
    have ht : P.base i r + x < P.base i r + P.q i := Nat.add_lt_add_left (mem_range.mp hx) _
    rw [source_val C hi (Nat.le_add_right _ _) ht hr,add_right_comm,base,shift,h.first_delta]
  rw [ht,mul_comm (P.q i:ℝ)]
  exact (div_le_iff₀ hq).mp hb

lemma layer_sum (hi : P.start ≤ i) (g : P.Pass i u C) :
    ∑ x ∈ Ico (dy i) (2*dy i), P.a C x ≤ 6 * mass (dy i) := by
  have h := P.sz hi
  have hm : ∀ x ∈ Ico (dy i) (2 * dy i), slot (dy i) (P.M i) x ∈ range (P.M i^3) :=
    fun _ hx => mem_range.mpr (h.slot_lt (mem_Ico.mp hx).2)
  rw [← sum_fiberwise_of_maps_to (g := slot (dy i) (P.M i)) hm (P.a C)]
  have hc : ∀ r ∈ range (P.M i^3),
      ∑ x ∈ Ico (dy i) (2*dy i) with slot (dy i) (P.M i) x = r, P.a C x ≤
        P.q i * (6 * unitWt (dy i)) := by
    intro r hr
    refine le_trans ?_ (one_period hi g (mem_range.mp hr))
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => P.a_nn C x)
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    rw [← hx']
    exact mem_Ico.mpr (h.slot_mem (mem_Ico.mp hx).1)
  apply (sum_le_sum hc).trans
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_pow, mass_period h]
  unfold q
  exact le_of_eq (by ring)

theorem earlier_count (P : Plan) (g : ∀ i, P.start ≤ i → i < u → P.Pass i u C) (hi : i ≤ u) :
    ∑ x ∈ range (dy i), P.a C x ≤ 24 * mass (dy i) := by
  induction i with
  | zero =>
    have he : ∀ x ∈ range (dy 0), P.a C x = 0 := fun x hx =>
      P.empty_low C ((mem_range.mp hx).trans_le (dy_le.mpr (Nat.zero_le _)))
    rw [sum_eq_zero he]
    exact mul_nonneg (by norm_num) (mass_nn _)
  | succ i ih =>
    have ht := ih (by omega)
    have hd : dy i ≤ dy (i+1) := dy_le.mpr (by omega)
    rw [← sum_range_add_sum_Ico (P.a C) hd]
    have hc : ∑ x ∈ Ico (dy i) (dy (i+1)), P.a C x ≤ 6 * mass (dy i) := by
      by_cases he : P.start ≤ i
      · rw [dy_succ]
        exact layer_sum he (g i he hi)
      rw [sum_eq_zero fun x hx =>
        P.empty_low C ((mem_Ico.mp hx).2.trans_le (dy_le.mpr (by omega : i+1 ≤ P.start)))]
      exact mul_nonneg (by norm_num) (mass_nn _)
    linarith only [ht,hc,mass_step i]

def distant (P : Plan) (j n : ℕ) := rect 0 (low (dy j) (P.M j)) (dy j) (2*dy j) n

lemma past (hj : P.start ≤ j) (hu : j < u)
    (g : ∀ i, P.start ≤ i → i < u → P.Pass i u C) (n : ℕ) :
    (∑ z ∈ P.distant j n, P.a C z.1 * P.avg C j z.2) ≤ 144 * lg (dy j) / (P.M j:ℝ)^8 := by
  have he := g j hj hu
  have h := P.sz hj
  have hf : ∑ z ∈ P.distant j n, P.a C z.1 ≤ 24 * (mass (dy j) / (P.M j:ℝ)^8) := by
    apply (rect_le_left (P.a_nn C) le_rfl).trans
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (low_mass h) (show (0:ℝ) ≤ 24 by norm_num))
    rw [P.lower_eq hj]
    exact P.earlier_count g (by omega)
  calc
    _ ≤ ∑ z ∈ P.distant j n, P.a C z.1 * (6 * unitWt (dy j)) := by
      exact sum_le_sum fun z hz => mul_le_mul_of_nonneg_left
        (avg_le hj he (in_rect.mp hz).2.2.2.2) (P.a_nn C _)
    _ ≤ _ := by
      rw [← sum_mul]
      refine (mul_le_mul_of_nonneg_right hf (by have := unit_nn (dy j); positivity)).trans ?_
      rw [← unit_mass h.np]
      exact le_of_eq (by ring)
end Plan
end CompatibleMasks
end

noncomputable section

open Finset Real Filter Erdos66
open scoped Classical Topology
namespace CompatibleMasks

open Erdos66.Experiment

namespace Plan
variable {P : Plan} {C : Finset V} {x y i j n s e u : ℕ}

def gap (P : Plan) (x : ℕ) :=
  if x < dy P.start then 0 else jump (P.M (layer x)) (slot (dy (layer x)) (P.M (layer x)) x)

def tags (P : Plan) (j : ℕ) (z : ℕ × ℕ) :=
  (P.gap z.1, slot (dy j) (P.M j) z.2)

lemma gap_lt (hj : P.start ≤ j) (hx : x < dy j) : P.gap x < P.M j ^ 3 := by
  rw [gap]
  split
  · exact pow_pos (P.sz hj).mp _
  next h =>
    have hi := layer_ge (le_of_not_gt h)
    have hp := (dy_pos _).trans_le (le_of_not_gt h)
    exact ((P.sz hi).jump_lt ((P.sz hi).slot_lt (layer_high _))).trans_le
      (Nat.pow_le_pow_left (P.Le (layer_lt hx hp).le) _)

theorem older_copy (P : Plan) (hx : x < dy j) (hu : j < u) (C : Finset V) :
    P.a C x ≤ P.lab.f (P.sampleCopy j (P.gap x) u C) x := by
  by_cases h : x < dy P.start
  · rw [P.empty_low C h]
    exact P.lab.f_nn _ _
  have hi := layer_ge (le_of_not_gt h)
  have hp := (dy_pos _).trans_le (le_of_not_gt h)
  have hj := layer_lt hx hp
  have hl := layer_low hp
  have hh := layer_high x
  have he : P.slide j (P.gap x) x = P.mapPoint x := by
    rw [slide,gap,ite_eq_right h,ite_eq_left hj]
    rfl
  have ht : P.slide j (P.gap x) x < 2 * dy (layer x) := he.trans_lt ((P.sz hi).moved hl hh).2
  rw [read_copy hi (hj.trans hu) hl hh ht,he]
  simp only [a,Lab.f,memWeight,points,Set.mem_ofPred_eq,le_of_not_gt h,true_and,le_refl]

lemma shifted_y (hj : P.start ≤ j) (hy : dy j ≤ y) (hy' : y < 2*dy j)
    (hs : slot (dy j) (P.M j) y = s) :
    dy j ≤ y + P.shift j s ∧ y + P.shift j s < 2*dy j := by
  subst s
  exact (P.sz hj).moved hy hy'

lemma newer_copy (hj : P.start ≤ j) (hu : j < u) (hy : dy j ≤ y) (hy' : y < 2*dy j)
    (hs : slot (dy j) (P.M j) y = s) (C : Finset V) (e : ℕ) :
    P.a C y = P.lab.f (P.sampleCopy j e u C) (y + P.shift j s) := by
  obtain ⟨ha,hb⟩ := shifted_y hj hy hy' hs
  have he : P.slide j e (y + P.shift j s) = y + P.shift j s := by
    simp [slide,layer_eq ha hb]
  have hc := he.trans_lt hb
  rw [read_copy hj hu ha hb hc,he]
  have h := P.sz hj
  subst s
  exact source_val C hj (h.slot_mem hy).1 (h.slot_mem hy).2 (h.slot_lt hy')

lemma renumber {T : Finset (ℕ × ℕ)} {v : ℕ} {f : ℕ → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hs : T ⊆ P.distant j n)
    (hy : ∀ z ∈ T, dy j ≤ z.2 + v ∧ z.2 + v < 2*dy j) :
    (∑ z ∈ T, f z.1 * f (z.2+v)) ≤
      conv (cut f 0 (low (dy j) (P.M j))) (cut f (dy j) (2*dy j)) (n+v) := by
  let g := fun z : ℕ × ℕ => (z.1,z.2+v)
  have hi : Set.InjOn g T := by
    intro p _ q _ h
    simp only [g,Prod.mk.injEq,Nat.add_right_cancel_iff] at h
    exact Prod.ext h.1 h.2
  have he : T.image g ⊆ P.distant j (n+v) := by
    intro p hp
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
    obtain ⟨h,h₁,h₂,_⟩ := in_rect.mp (hs hz)
    exact in_rect.mpr ⟨by simp only [g,← add_assoc,h],h₁,h₂,hy z hz⟩
  rw [rect_conv]
  have h := sum_le_sum_of_subset_of_nonneg (f := fun z : ℕ × ℕ => f z.1 * f z.2)
    he (fun z _ _ => mul_nonneg (hf z.1) (hf z.2))
  rw [sum_image hi] at h
  exact h

lemma one_copy (hj : P.start ≤ j) (hu : j < u) (g : P.Pass j u C)
    (n : ℕ) (he : e < P.M j^3) (s : ℕ) :
    |∑ z ∈ P.distant j n with P.tags j z = (e,s), P.a C z.1 * P.a C z.2| ≤
      11 * lg (dy j) / (P.M j:ℝ)^8 := by
  let T := (P.distant j n).filter fun z => P.tags j z = (e,s)
  let f := P.lab.f (P.sampleCopy j e u C)
  have hx : ∀ z ∈ T, dy j ≤ z.2+P.shift j s ∧ z.2+P.shift j s < 2*dy j := by
    intro z hz
    obtain ⟨hz,hk⟩ := mem_filter.mp hz
    obtain ⟨_,_,_,ha,hb⟩ := in_rect.mp hz
    exact shifted_y hj ha hb (congrArg Prod.snd hk)
  have hc := renumber (P := P) (T := T) (n := n) (f := f) (P.lab.f_nn _)
    (filter_subset _ _) hx
  rw [abs_of_nonneg (sum_nonneg (fun z _ => mul_nonneg (P.a_nn C z.1) (P.a_nn C z.2)))]
  refine le_trans ?_ (hc.trans (g.2 e (mem_range.mpr he) _))
  refine sum_le_sum fun z hz => ?_
  obtain ⟨hz,hk⟩ := mem_filter.mp hz
  obtain ⟨_,_,h₁,h₂,h₃⟩ := in_rect.mp hz
  simp only [tags,Prod.mk.injEq] at hk
  have ht := P.older_copy (h₁.trans_le (P.sz hj).low_le) hu C
  rw [hk.1] at ht
  rw [newer_copy hj hu h₂ h₃ hk.2 C e]
  exact mul_le_mul_of_nonneg_right ht (P.lab.f_nn _ _)

theorem distant_count (hj : P.start ≤ j) (hu : j < u) (g : P.Pass j u C) (n : ℕ) :
    (∑ z ∈ P.distant j n, P.a C z.1 * P.a C z.2) ≤ 11 * lg (dy j) / P.M j := by
  let names := range (P.M j^3) ×ˢ range (P.M j^3)
  let T := P.distant j n
  have ht (z : ℕ × ℕ) (hz : z ∈ T) : P.tags j z ∈ names := by
    obtain ⟨_,_,ha,_,hb⟩ := in_rect.mp hz
    exact mem_product.mpr ⟨mem_range.mpr (gap_lt hj (ha.trans_le (P.sz hj).low_le)),
      mem_range.mpr ((P.sz hj).slot_lt hb)⟩
  have hb : 0 ≤ 11 * lg (dy j) / (P.M j:ℝ)^8 := by have := lg_nn (dy j); positivity
  have hh := group_estimate T names (P.tags j) (fun z => P.a C z.1 * P.a C z.2)
    (fun _ => 0) (v := 0) hb ht (by
      intro z hz
      rw [mul_zero,add_zero]
      exact one_copy hj hu g n (mem_range.mp (mem_product.mp (ht z hz)).1) (P.tags j z).2)
  rw [mul_zero,add_zero] at hh
  refine (le_abs_self _).trans (hh.trans ?_)
  have hp := (P.sz hj).pm
  unfold names
  rw [card_product,card_range,Nat.cast_mul,Nat.cast_pow]
  calc
    _ = 11 * lg (dy j) / (P.M j:ℝ)^2 := by field_simp
    _ ≤ _ := by
      simpa only [pow_one] using real_powers (P.sz hj).mp
        (show 0 ≤ 11 * lg (dy j) by have := lg_nn (dy j); positivity) (show 1 ≤ 2 by decide)

theorem distant_bound (hj : P.start ≤ j) (hu : j < u)
    (g : ∀ i, P.start ≤ i → i < u → P.Pass i u C) (n : ℕ) :
    |∑ z ∈ P.distant j n, P.term C j z| ≤ 155 * lg (dy j) / P.M j := by
  have h₁ := distant_count hj hu (g j hj hu) n
  have h₂ := past hj hu g n
  have h₃ : 144 * lg (dy j) / (P.M j:ℝ)^8 ≤ 144 * lg (dy j) / P.M j := by
    simpa only [pow_one] using real_powers (P.sz hj).mp
      (show 0 ≤ 144 * lg (dy j) by have := lg_nn (dy j); positivity) (show 1 ≤ 8 by decide)
  simp only [term,mul_sub,sum_sub_distrib]
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (sum_nonneg (fun z _ => mul_nonneg (P.a_nn C z.1) (P.a_nn C z.2))),
    abs_of_nonneg (sum_nonneg (fun z _ => mul_nonneg (P.a_nn C z.1) (freq_nn _ _ _ _)))]
  refine (add_le_add h₁ (h₂.trans h₃)).trans ?_
  exact le_of_eq (by ring)
end Plan
end CompatibleMasks
end

noncomputable section

open Finset Real Filter Erdos66
open scoped Classical Topology
namespace CompatibleMasks

open Erdos66.Experiment
namespace Plan

variable {P : Plan} {C : Finset V} {j u n : ℕ}

theorem split_pairs (hj : P.start ≤ j) (C : Finset V) (n : ℕ) :
    ∑ z ∈ rect 0 (dy j) (dy j) (2*dy j) n, P.term C j z =
    (∑ z ∈ P.distant j n, P.term C j z) + (∑ z ∈ P.closePairs j n, P.term C j z) := by
  have h := (P.sz hj).low_le
  have hd : Disjoint (P.distant j n) (P.closePairs j n) := by
    refine disjoint_left.mpr fun z hz ht => ?_
    have ha := (in_rect.mp hz).2.2.1
    have hb := (max_le_iff.mp (in_rect.mp ht).2.1).2
    omega
  rw [← sum_union hd]
  symm
  refine sum_subset ?_ ?_
  · intro z hz
    simp only [distant,closePairs,cutoff,mem_union,in_rect] at hz
    exact in_rect.mpr (by omega)
  intro z hz hn
  simp only [distant,closePairs,cutoff,mem_union,in_rect] at hn hz
  rw [term,P.empty_low C (by omega : z.1 < dy P.start),zero_mul]

def tolerance (P : Plan) (j : ℕ) := 208 / (P.M j:ℝ)

theorem tol_pos (P : Plan) (j : ℕ) : 0 < P.tolerance j :=
  div_pos (by norm_num) (Nat.cast_pos.mpr (dy_pos _))

theorem tol_limit (P : Plan) : Tendsto P.tolerance atTop (𝓝 0) := by
  have hm : Tendsto P.M atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (show 1 < (2:ℕ) by decide)).comp P.grow
  exact (tendsto_natCast_atTop_atTop.comp hm).const_div_atTop (208:ℝ)

theorem pair_bound (hj : P.start ≤ j) (hu : j < u)
    (g : ∀ i, P.start ≤ i → i < u → P.Pass i u C) (n : ℕ) :
    |∑ z ∈ rect 0 (dy j) (dy j) (2*dy j) n, P.term C j z| ≤ P.tolerance j * lg (dy j) := by
  rw [split_pairs hj]
  refine (abs_add_le _ _).trans ((add_le_add (distant_bound hj hu g n)
    (close_bound hj (g j hj hu) n)).trans ?_)
  unfold tolerance
  exact le_of_eq (by ring)

def take (P : Plan) (C : Finset V) (u : ℕ) := (range (dy u)).filter fun b => b ∈ P.points C

theorem take_mem (P : Plan) (C : Finset V) {b : ℕ} (hu : j < u) (hb : b < 2 * dy j) :
    b ∈ P.take C u ↔ b ∈ P.points C :=
  mem_filter.trans (and_iff_right (mem_range.mpr (hb.trans_le
    ((dy_succ j).symm.le.trans (dy_le.mpr hu)))))

theorem row_eq (P : Plan) (C : Finset V) (hu : j < u) (n : ℕ) :
    ∑ z ∈ rect 0 (dy j) (dy j) (2*dy j) n, P.term C j z =
    ∑ b ∈ Ico (dy j) (min (2*dy j) (n+1)),
      if n-b < dy j ∧ n-b ∈ P.take C u then
        (if b ∈ P.take C u then (1:ℝ) else 0) - P.avg C j b
      else 0 := by
  let T := Ico (dy j) (min (2*dy j) (n+1))
  let F := fun b => if n-b ∈ P.take C u then
    (if b ∈ P.take C u then (1:ℝ) else 0) - P.avg C j b else 0
  trans ∑ b ∈ T with n-b < dy j, F b
  · refine sum_bij (fun z _ => z.2) ?_ ?_ ?_ ?_
    · intro z hz
      have := in_rect.mp hz
      exact mem_filter.mpr ⟨mem_Ico.mpr (by omega),by omega⟩
    · intro y hy z hz he
      have := in_rect.mp hy
      have := in_rect.mp hz
      exact Prod.ext (by omega) he
    · intro b hb
      obtain ⟨ht,hx⟩ := mem_filter.mp hb
      have := mem_Ico.mp ht
      exact ⟨(n-b,b),in_rect.mpr (by dsimp; omega),rfl⟩
    · intro z hz
      have := in_rect.mp hz
      have h₁ := P.take_mem C hu (by omega : z.1 < 2 * dy j)
      have h₂ := P.take_mem C hu (by omega : z.2 < 2 * dy j)
      simp only [term,a,memWeight,F,show n-z.2 = z.1 by omega,h₁,h₂]
      by_cases h : z.1 ∈ P.points C <;> simp [h]
  rw [sum_filter]
  refine sum_congr rfl fun b _ => ?_
  simp [F,ite_and]

theorem budget (hj : P.start ≤ j) :
    (P.M j:ℝ)^2 * P.q j ≤ P.tolerance j * dy j := by
  have h := P.sz hj
  have hp := h.pm
  unfold tolerance q
  rw [div_mul_eq_mul_div, le_div_iff₀ hp]
  calc
    _ = (P.M j:ℝ) ^ 3 * period (dy j) (P.M j) := by ring
    _ ≤ _ := by rw [h.period_real]; linarith [h.pn]

theorem layer_profile (hj : P.start ≤ j) (g : P.Pass j u C) {b : ℕ}
    (ha : dy j ≤ b) (hb : b < 2*dy j) :
    |P.avg C j b - 1 * √(log (b:ℝ)/b)| ≤ P.tolerance j * unitWt (dy j) := by
  rw [one_mul]
  apply ((row hj g).profile ha hb).trans
  rw [tolerance,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith [unit_nn (dy j)]) (Nat.cast_nonneg _)

theorem layer_cyclic (hj : P.start ≤ j) (g : P.Pass j u C) {i k z : ℕ}
    (hi : i < P.M j) (hk : k < P.M j) (hz : z < P.q j) :
    |(((mask (P.lab.pick C) (dy j) (P.M j) i).filter
        (fun x => (z + P.q j - x) % P.q j ∈ mask (P.lab.pick C) (dy j) (P.M j) k)).card : ℝ) -
      P.q j * freq (P.lab.pick C) (dy j) (P.M j) i * freq (P.lab.pick C) (dy j) (P.M j) k| ≤
        P.tolerance j * P.q j * lg (dy j) / dy j := by
  apply ((row hj g).cyclic hi hk hz).trans
  have hn := lg_nn (dy j)
  unfold tolerance q
  gcongr
  norm_num
end Plan
end CompatibleMasks
end

theorem Conjectures.Erdos.E66CompatibleMaskHorizons : (by
  classical
  exact
    let feasible := fun (r : ℝ) =>
      ∃ (j₀ : ℕ) (ε : ℕ → ℝ), 1 ≤ j₀ ∧ (∀ j, 0 < ε j) ∧
      Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ J : ℕ, j₀ ≤ J →
        ∃ A : Finset ℕ, A ⊆ Finset.range (2 ^ (J + 1)) ∧
        ∀ j : ℕ, j₀ ≤ j → j ≤ J →
          let N : ℕ := 2 ^ j
          let L := Real.log (N : ℝ)
          let W := fun a : ℕ => r * Real.sqrt (Real.log (a : ℝ) / (a : ℝ))
          ∃ (m q : ℕ) (C : ℕ → Finset ℕ),
          let cell := fun b : ℕ => (b - N) * m / N
          let d := fun i : ℕ => ((C i).card : ℝ) / (q : ℝ)
          1 ≤ m ∧ 1 ≤ q ∧ (m : ℝ) ^ 2 * (q : ℝ) ≤ ε j * (N : ℝ) ∧
          (∀ i : ℕ, i < m → C i ⊆ Finset.range q) ∧
          (∀ b ∈ Finset.Ico N (2 * N),
            (b ∈ A ↔ b % q ∈ C (cell b)) ∧
            |d (cell b) - W b| ≤ ε j * Real.sqrt (L / (N : ℝ))) ∧
          (∀ i k z : ℕ, i < m → k < m → z < q →
            |(((C i).filter (fun x => (z + q - x) % q ∈ C k)).card : ℝ) -
              (q : ℝ) * d i * d k| ≤ ε j * (q : ℝ) * L / (N : ℝ)) ∧
          (∀ n ∈ Finset.Ico N (3 * N),
            |∑ b ∈ Finset.Ico N (min (2 * N) (n + 1)),
              if n - b < N ∧ n - b ∈ A then
                (if b ∈ A then (1 : ℝ) else 0) - d (cell b)
              else 0| ≤ ε j * L)
    ∃ r : ℝ, 0 < r ∧ feasible r) := by
  classical
  obtain ⟨P⟩ := CompatibleMasks.plan_exists
  refine ⟨1,zero_lt_one,P.start,P.tolerance,P.one,P.tol_pos,P.tol_limit,?_⟩
  intro J _
  obtain ⟨C,g⟩ := P.sample_exists (J+1)
  refine ⟨P.take C (J+1),Finset.filter_subset _ _,?_⟩
  intro j hj hj'
  have hu : j < J+1 := Nat.lt_succ_of_le hj'
  have h := g j hj hu
  refine ⟨P.M j,P.q j,CompatibleMasks.mask (P.lab.pick C) (CompatibleMasks.dy j) (P.M j),
    (P.sz hj).mp,(P.sz hj).period_pos,P.budget hj,fun i _ => CompatibleMasks.mask_subset _ _ _ i,
    ?_,fun i k z hi hk hz => P.layer_cyclic hj h hi hk hz,?_⟩
  · intro b hb
    obtain ⟨ha,hb'⟩ := Finset.mem_Ico.mp hb
    exact ⟨(P.take_mem C hu hb').trans (CompatibleMasks.Plan.mask_mem hj ha hb'),
      P.layer_profile hj h ha hb'⟩
  intro n _
  have hm := P.pair_bound hj hu g n
  rw [P.row_eq C hu n] at hm
  exact hm
