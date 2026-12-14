import Mathlib

section

/-! A pair of nonnegative tables dominates a stopped descending prime sum.
After the first eight choices the same two rows are reused. -/
noncomputable section
namespace WangS3.Kernel
open Finset

def grade (l : ℕ) : ℕ := if l < 8 then l else 8 + l % 2

abbrev stop (l : ℕ) : Prop := 8 ≤ l ∧ Even l

def start (N l j : ℕ) := max ((if Even l then 2 else 1)*N) (j-N)

structure Potential (N : ℕ) (U V : ℕ → ℕ → ℝ) (G H : ℕ → ℝ) : Prop where
  pos : 1 ≤ N
  cap : N ≤ 2000
  u : ∀ l j, 0 ≤ U l j
  v : ∀ l j, 0 ≤ V l j
  g : ∀ j, 0 ≤ G j
  h : ∀ j, 0 ≤ H j
  first : ∀ l : ℕ, ∀ j ∈ Ico N (800*N),
    (if stop l then G j else 0) +
      (∑ k ∈ Ico (start N l j) (800*N), (1+1/10^6)/(k:ℝ)*U (grade (l+1)) k)
        ≤ U (grade l) j
  second : ∀ l : ℕ, ∀ j ∈ Ico N (800*N),
    (if stop l then H j else 0) +
      (∑ k ∈ Ico (start N l j) (800*N), (1+1/10^6)/((k:ℝ)+N)*V (grade (l+1)) k)
        ≤ V (grade l) j

end WangS3.Kernel

end
end

section

/-! Fixed-point upper bounds for the two alternating tail sums.
For each affine coefficient the last column is replaced by a
common inverse-square upper bound. -/
namespace WangS3.Kernel
open Finset

def scale : ℕ := 10^16

noncomputable def fee (g : List ℕ) (j : ℕ) : ℝ := (g.getD j 0 : ℝ) / scale

noncomputable def tail (T Z : ℕ) (a : ℕ → ℕ → ℕ) (l k : ℕ) : ℝ :=
  if k < T then (a l k : ℝ) else Z * ((T : ℝ) / k)^2

noncomputable def value (N T Z : ℕ) (g : List ℕ) (a : ℕ → ℕ → ℕ) (l j : ℕ) : ℝ :=
  (if l=8 then fee g j else 0) + tail T Z a l (start N l j) / scale

def succRow (l : ℕ) : ℕ := if l = 9 then 8 else l+1

def okAt (N T Z d : ℕ) (g : List ℕ) (a : ℕ → ℕ → ℕ) (l k : ℕ) : Bool :=
  let m := succRow l
  let c := 1000000*(k+d)
  let b := if k+1 < T then a l (k+1) else Z
  let z := if m = 8 then g.getD k 0 else 0
  decide (c*b+1000001*(z+a m (start N m k)) ≤ c*a l k) &&
    decide (k+N < T ∨ 2*a l k ≤ 3*Z)

def sweep (f : ℕ → Bool) (k : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => f (k+n) && sweep f k n

theorem sweep_sound {f : ℕ → Bool} {k n : ℕ} (hs : sweep f k n) :
    ∀ j ∈ Ico k (k+n), f j = true := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [sweep, Bool.and_eq_true] at hs
    intro j hj
    rw [mem_Ico] at hj
    by_cases h : j = k+n
    · exact h.symm ▸ hs.1
    · exact ih hs.2 j (mem_Ico.mpr (by omega))

theorem grade_bound (l : ℕ) : grade l < 10 := by
  unfold grade
  split <;> omega

theorem grade_succ (l : ℕ) : grade (l+1) = succRow (grade l) := by
  unfold grade succRow
  split_ifs <;> omega

theorem grade_stop (l : ℕ) : grade l = 8 ↔ stop l := by
  simp only [stop, grade, Nat.even_iff]
  split <;> omega

theorem start_grade (N l j : ℕ) : start N (grade l) j = start N l j := by
  simp only [start, grade, Nat.even_iff]
  split_ifs <;> omega

theorem start_bounds (N l j : ℕ) :
    N ≤ start N l j ∧ start N l j ≤ max (2*N) (j-N) := by
  unfold start
  split <;> omega

theorem tail_pos (T Z : ℕ) (a : ℕ → ℕ → ℕ) (l k : ℕ) : 0 ≤ tail T Z a l k := by
  unfold tail
  split <;> positivity

theorem fee_pos (g : List ℕ) (j : ℕ) : 0 ≤ fee g j := by
  unfold fee
  positivity

theorem value_pos (N T Z : ℕ) (g : List ℕ) (a : ℕ → ℕ → ℕ) (l j : ℕ) :
    0 ≤ value N T Z g a l j := by
  unfold value
  apply add_nonneg
  · split
    · exact fee_pos _ _
    · exact le_rfl
  · exact div_nonneg (tail_pos ..) (by positivity)

end WangS3.Kernel

end

section

/-! The analytic part beyond the last stored column. -/
noncomputable section
namespace WangS3.Kernel
open Finset

theorem inverse_square_step (k : ℝ) (hk : 100 ≤ k) :
    ((1+1/10^6)/k)*(19/10) * (1/k)^2 ≤ (1/k)^2 - (1/(k+1))^2 := by
  have hp : 0 < k := by linarith
  field_simp
  nlinarith [mul_nonneg (show 0 ≤ k-100 by linarith) hp.le]

theorem shift_bound {N T Z : ℕ} {a : ℕ → ℕ → ℕ} (hN : 1 ≤ N)
    (ht : 10 * N ≤ T) (m : ℕ)
    (ha : ∀ k ∈ Ico N T, T ≤ k+N → 2*a m k ≤ 3*Z)
    (k : ℕ) (hk : T ≤ k) :
    tail T Z a m (start N m k) ≤ 19/10 * tail T Z a m k := by
  have h1 : 0 < (N:ℝ) := by exact_mod_cast hN
  have h2 : 10*(N:ℝ) ≤ T := by exact_mod_cast ht
  have h3 : (T:ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < (k:ℝ) := by linarith
  have htp : 0 < (T:ℝ) := by linarith
  have hs : start N m k = k-N := by unfold start; split <;> omega
  rw [hs, tail, tail, if_neg (not_lt_of_ge hk)]
  split
  next hx =>
    have hb : 2*(a m (k-N):ℝ) ≤ 3*Z := by
      exact_mod_cast (ha (k-N) (mem_Ico.mpr (by omega)) (by omega))
    have h4 : (k:ℝ) ≤ T+(N:ℝ) := by exact_mod_cast (show k ≤ T+N by omega)
    have h5 : (9:ℝ)/10 ≤ T/(k:ℝ) := (le_div_iff₀ hp).mpr (by linarith)
    have h6 : (9/10:ℝ)^2 ≤ ((T:ℝ)/k)^2 := pow_le_pow_left₀ (by norm_num) h5 2
    nlinarith [mul_le_mul_of_nonneg_left h6 (Nat.cast_nonneg (α := ℝ) Z)]
  next hx =>
    rw [Nat.cast_sub (show N ≤ k by omega)]
    have hn : 0 < (k:ℝ)-N := by linarith
    have hc : (T:ℝ) / ((k:ℝ)-N) ≤ 6/5*(T/k:ℝ) := by
      field_simp
      nlinarith [mul_nonneg (show 0 ≤ (k:ℝ)-6*N by linarith) htp.le]
    have h6 := pow_le_pow_left₀ (by positivity) hc 2
    have h7 : ((T:ℝ) / ((k:ℝ)-N))^2 ≤ 19/10*((T:ℝ)/k)^2 := by
      rw [mul_pow] at h6
      nlinarith [sq_nonneg ((T:ℝ)/k)]
    calc
      _ ≤ Z * (19/10*((T:ℝ)/k)^2) := mul_le_mul_of_nonneg_left h7 (by positivity)
      _ = _ := by ring

theorem beyond {N T Z d : ℕ} {a : ℕ → ℕ → ℕ} (hN : 1 ≤ N) (ht : 10*N ≤ T)
    (ht' : 100 ≤ T) (l m : ℕ) (ha : ∀ k ∈ Ico N T, T ≤ k+N → 2*a m k ≤ 3*Z)
    (k : ℕ) (hk : T ≤ k) :
    (1+1/10^6)/((k:ℝ)+d) * tail T Z a m (start N m k) ≤
      tail T Z a l k - tail T Z a l (k+1) := by
  have hkp : (100:ℝ) ≤ k := by exact_mod_cast (ht'.trans hk)
  have hp : 0 < (k:ℝ) := by linarith
  have hd : (k:ℝ) ≤ (k:ℝ)+d := by simp
  refine le_trans (mul_le_mul (div_le_div_of_nonneg_left (by norm_num) hp hd)
    (shift_bound hN ht m ha k hk) (tail_pos ..) (by positivity)) ?_
  have step := mul_le_mul_of_nonneg_left (inverse_square_step k hkp)
    (show 0 ≤ (Z:ℝ)*T^2 by positivity)
  simp only [tail, if_neg (show ¬ k < T by omega), if_neg (show ¬ k+1 < T by omega),
    Nat.cast_add, Nat.cast_one]
  simp only [div_eq_mul_inv] at step ⊢
  linarith only [step]

end WangS3.Kernel
end

end

section

/-! Reduction of the majorant inequalities to bounded tests of natural numbers. -/
noncomputable section
namespace WangS3.Kernel
open Finset
variable {N T Z d : ℕ} {g : List ℕ} {a : ℕ → ℕ → ℕ}

def Valid (N T Z d : ℕ) (g : List ℕ) (a : ℕ → ℕ → ℕ) : Prop :=
  ∀ l < 10, ∀ k ∈ Ico N T, okAt N T Z d g a l k = true

theorem valid_of_sweeps
    (hs : ∀ l < 10, sweep (okAt N T Z d g a l) N (T-N) = true) :
    Valid N T Z d g a := by
  intro l hl k hk
  apply sweep_sound (hs l hl) k
  rw [mem_Ico] at hk ⊢
  omega

theorem Valid.bound (ha : Valid N T Z d g a) (m : ℕ) (hm : m < 10) :
    ∀ k ∈ Ico N T, T ≤ k+N → 2*a m k ≤ 3*Z := by
  intro k hk htk
  have h := ha m hm k hk
  simp only [okAt, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2.resolve_left (by omega)

theorem tail_next {k l : ℕ} (hk : k < T) (ht' : 100 ≤ T) :
    tail T Z a l (k+1) = ((if k+1 < T then a l (k+1) else Z : ℕ):ℝ) := by
  unfold tail
  split
  · rfl
  · have e : k+1 = T := by omega
    rw [e, div_self (by positivity : (T:ℝ) ≠ 0)]
    simp

theorem value_mul (N T Z : ℕ) (g : List ℕ) (a : ℕ → ℕ → ℕ) (m k : ℕ) :
    value N T Z g a m k * scale =
     ((if m = 8 then g.getD k 0 else 0 : ℕ):ℝ) + tail T Z a m (start N m k) := by
  unfold value fee
  have hs : (scale:ℝ) ≠ 0 := by norm_num [scale]
  split <;> simp [add_mul, div_mul_cancel₀ _ hs]

theorem Valid.before (ha : Valid N T Z d g a) (hN : 1 ≤ N)
    (ht : 10*N ≤ T) (ht' : 100 ≤ T)
    (l : ℕ) (hl : l < 10) (k : ℕ) (hk : k ∈ Ico N T) :
    (1+1/10^6)/((k:ℝ)+d) * (value N T Z g a (succRow l) k * scale) ≤
      tail T Z a l k - tail T Z a l (k+1) := by
  have h := ha l hl k hk
  simp only [okAt, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [mem_Ico] at hk
  have hst := (start_bounds N (succRow l) k).2
  have hs : start N (succRow l) k < T := by omega
  have hkp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  rw [value_mul, tail_next hk.2 ht', tail, if_pos hs, tail, if_pos hk.2]
  have hc := h.1
  have hr :
      1000000*((k:ℝ)+d)*((if k+1<T then a l (k+1) else Z : ℕ):ℝ)+
      1000001*(((if succRow l = 8 then g.getD k 0 else 0 : ℕ):ℝ) +
        a (succRow l) (start N (succRow l) k)) ≤ 1000000*((k:ℝ)+d)*a l k := by
    exact_mod_cast hc
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [hr]

theorem Valid.step (ha : Valid N T Z d g a) (hN : 1 ≤ N)
    (ht : 10*N ≤ T) (ht' : 100 ≤ T) (hg : g.length ≤ T)
    (l : ℕ) (hl : l < 10) (k : ℕ) (hk : N ≤ k) :
    (1+1/10^6)/((k:ℝ)+d) * value N T Z g a (succRow l) k ≤
      tail T Z a l k / scale - tail T Z a l (k+1) / scale := by
  have hs : (0:ℝ) < scale := by norm_num [scale]
  rw [← sub_div, le_div_iff₀ hs, mul_assoc]
  by_cases ht2 : k < T
  · exact ha.before hN ht ht' l hl k (mem_Ico.mpr ⟨hk,ht2⟩)
  have hm : succRow l < 10 := by unfold succRow; split <;> omega
  have he : g.getD k 0 = 0 := by
    simp [List.getD, List.getElem?_eq_none (show g.length ≤ k by omega)]
  rw [value_mul, he, ite_self, Nat.cast_zero, zero_add]
  exact beyond hN ht ht' l _ (ha.bound _ hm) k (by omega)

end WangS3.Kernel
end

end

section

/-! The two tables checked separately give the potential. -/
noncomputable section
namespace WangS3.Kernel
open Finset
variable {N T Z d : ℕ} {g : List ℕ} {a : ℕ → ℕ → ℕ}

theorem sum_chain {f w : ℕ → ℝ} {i j : ℕ} (h : i ≤ j)
    (hf : ∀ k, i ≤ k → f k ≤ w k - w (k+1)) :
    (∑ k ∈ Ico i j, f k) ≤ w i - w j := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    rw [sum_Ico_succ_top hj]
    linarith only [ih, hf j hj]

theorem Valid.line (ha : Valid N T Z d g a) (hN : 1 ≤ N)
    (ht : 10*N ≤ T) (ht' : 100 ≤ T) (hg : g.length ≤ T)
    (l : ℕ) (j : ℕ) (hj : j ∈ Ico N (800*N)) :
    (if stop l then fee g j else 0) +
      (∑ k ∈ Ico (start N l j) (800*N), (1+1/10^6)/((k:ℝ)+d) *
        value N T Z g a (grade (l+1)) k) ≤ value N T Z g a (grade l) j := by
  have hs := start_bounds N l j
  rw [mem_Ico] at hj
  have hst : start N l j ≤ 800*N := by omega
  rw [grade_succ, value]
  simp only [grade_stop, start_grade]
  refine add_le_add le_rfl ?_
  refine (sum_chain (w := fun k => tail T Z a (grade l) k / scale) hst
    (fun k hk => ha.step hN ht ht' hg _ (grade_bound l) k (hs.1.trans hk))).trans ?_
  exact sub_le_self _ (div_nonneg (tail_pos ..) (by positivity))

theorem of_valid {Z' : ℕ} {h : List ℕ} {b : ℕ → ℕ → ℕ} (hN : 1 ≤ N)
    (hNc : N ≤ 2000) (ht : 10*N ≤ T) (ht' : 100 ≤ T)
    (hg : g.length ≤ T) (hh : h.length ≤ T)
    (ha : Valid N T Z 0 g a) (hb : Valid N T Z' N h b) :
    Potential N (value N T Z g a) (value N T Z' h b) (fee g) (fee h) where
  pos := hN
  cap := hNc
  u := value_pos _ _ _ _ _
  v := value_pos _ _ _ _ _
  g := fee_pos _
  h := fee_pos _
  first l j hj := by
    simpa only [Nat.cast_zero, add_zero] using ha.line hN ht ht' hg l j hj
  second := hb.line hN ht ht' hh

def word (w k : ℕ) : ℕ := (w >>> (64 * (k % 64))) % 18446744073709551616

end WangS3.Kernel
end

end

section

/-! Direct indexing of the terminal fee avoids rescanning the price list for
each column. A single pass certifies that this extra table dominates the list. -/
namespace WangS3.Kernel
open Finset

def covers (f : ℕ → ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | x::xs, k => decide (x ≤ f k) && covers f xs (k+1)

theorem covers_sound {f : ℕ → ℕ} {g : List ℕ} (hg : covers f g 0) :
    ∀ i, g.getD i 0 ≤ f i := by
  have aux (xs : List ℕ) (k : ℕ) (hx : covers f xs k) (i : ℕ) :
      xs.getD i 0 ≤ f (k+i) := by
    induction xs generalizing i k with
    | nil => simp [List.getD]
    | cons x xs ih =>
      simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at hx
      cases i with
      | zero => simpa [List.getD] using hx.1
      | succ i => simpa [List.getD, Nat.add_assoc, Nat.add_comm 1 i] using ih (k+1) hx.2 i
  simpa using aux g 0 hg

def indexAt (N T Z d : ℕ) (f : ℕ → ℕ) (a : ℕ → ℕ → ℕ) (l k : ℕ) : Bool :=
  let m := succRow l
  let c := 1000000*(k+d)
  let b := if k+1 < T then a l (k+1) else Z
  let z := if m = 8 then f k else 0
  decide (c*b+1000001*(z+a m (start N m k)) ≤ c*a l k) &&
    decide (k+N < T ∨ 2*a l k ≤ 3*Z)

theorem valid_of_index {N T Z d : ℕ} {g : List ℕ} {f : ℕ → ℕ} {a : ℕ → ℕ → ℕ}
    (hg : covers f g 0) (hs : ∀ l < 10, sweep (indexAt N T Z d f a l) N (T-N)) :
    Valid N T Z d g a := by
  intro l hl k hk
  have hkk := mem_Ico.mp hk
  have h := sweep_sound (hs l hl) k (mem_Ico.mpr (by omega))
  simp only [indexAt, okAt, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  refine ⟨le_trans ?_ h.1,h.2⟩
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_right
  split
  · exact covers_sound hg _
  · exact le_rfl

end WangS3.Kernel

end
