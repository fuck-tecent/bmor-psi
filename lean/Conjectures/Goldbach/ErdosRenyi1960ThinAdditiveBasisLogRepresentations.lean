import Mathlib

/-
ErdosLog construction by Asaka Astronage and the contributors credited upstream.
SPDX-License-Identifier: Apache-2.0
https://github.com/Asaka-Astronage/erdos-logarithmic-representations/tree/1255b77afe71f5fd83797b301e6c0fa810f2e3e7
The upstream files listed below are adapted for the Goldbach toolchain and combined
in one module. The final declaration weakens Theorem L to the frozen statement.
-/

section

/- Upstream source file: LogBoundCore.lean -/

open scoped BigOperators

namespace LogBoundCore

theorem secant_exp {t x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    Real.exp (t*x) ≤ 1 + (Real.exp t-1)*x := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
    (show 0 ≤ 1-x by linarith) hx (show 1-x+x=1 by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  rw [mul_comm t x]
  linarith [show 1 - x + x * Real.exp t = 1 + (Real.exp t - 1) * x by ring]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]

 
theorem product_mgf (weight X : (i : ι) → Ω i → ℝ)
    (w0 : ∀ i a, 0 ≤ weight i a) (w1 : ∀ i, ∑ a, weight i a = 1)
    (x0 : ∀ i a, 0 ≤ X i a) (x1 : ∀ i a, X i a ≤ 1) (t : ℝ) :
    ∑ ω : (i : ι) → Ω i, (∏ i, weight i (ω i)) * Real.exp (t * ∑ i, X i (ω i))
      ≤ Real.exp ((Real.exp t-1) * ∑ i, ∑ a, weight i a * X i a) := by
  classical
  let μ (i : ι) := ∑ a, weight i a * X i a
  have row (i : ι) :
      (∑ a, weight i a * Real.exp (t * X i a)) ≤ Real.exp ((Real.exp t-1) * μ i) := by
    calc
      _ ≤ ∑ a, weight i a * (1 + (Real.exp t-1)*X i a) :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
          (secant_exp (x0 i a) (x1 i a)) (w0 i a)
      _ = 1 + (Real.exp t-1)* μ i := by
        dsimp [μ]
        calc
          _ = ∑ a, (weight i a + (Real.exp t-1) * (weight i a * X i a)) :=
            Finset.sum_congr rfl fun a _ ↦ by ring
          _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, w1 i]
      _ ≤ _ := by linarith [Real.add_one_le_exp ((Real.exp t-1)*μ i)]
  calc
    _ = ∑ ω : (i : ι) → Ω i, ∏ i, weight i (ω i) * Real.exp (t * X i (ω i)) := by
      apply Finset.sum_congr rfl
      intro ω _
      rw [Finset.mul_sum, Real.exp_sum, Finset.prod_mul_distrib]
    _ = ∏ i, ∑ a, weight i a * Real.exp (t * X i a) := (Fintype.prod_sum (fun (i : ι) (a : Ω i) ↦ weight i a * Real.exp (t * X i a))).symm
    _ ≤ ∏ i, Real.exp ((Real.exp t-1) * μ i) :=
      Finset.prod_le_prod₀ (fun i _ ↦ Finset.sum_nonneg
        fun a _ ↦ mul_nonneg (w0 i a) (Real.exp_nonneg _)) (fun i _ ↦ row i)
    _ = _ := by rw [← Real.exp_sum, Finset.mul_sum]

 
theorem product_tail (weight X : (i : ι) → Ω i → ℝ)
    (w0 : ∀ i a, 0 ≤ weight i a) (w1 : ∀ i, ∑ a, weight i a = 1)
    (x0 : ∀ i a, 0 ≤ X i a) (x1 : ∀ i a, X i a ≤ 1) {t z : ℝ} (ht : 0 ≤ t) :
    (∑ ω : (i : ι) → Ω i, if z ≤ ∑ i, X i (ω i) then ∏ i, weight i (ω i) else 0)
      ≤ Real.exp ((Real.exp t-1) * (∑ i, ∑ a, weight i a * X i a) - t*z) := by
  classical
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), Finset.sum_mul]
  apply le_trans _ (product_mgf weight X w0 w1 x0 x1 t)
  apply Finset.sum_le_sum
  intro ω _
  have hw : 0 ≤ ∏ i, weight i (ω i) := Finset.prod_nonneg fun i _ ↦ w0 i _
  split_ifs with hz
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz ht)) hw
  · exact (zero_mul _).le.trans (mul_nonneg hw (Real.exp_nonneg _))

 
theorem fiber_energy {α : Type*} [Fintype α] (m : α → ℝ) {w N : ℝ}
    (hN : (Fintype.card α : ℝ) = N) (hp : 0 < N) (hw : ∑ a, m a = w) :
    ∑ a, (m a-w/N)^2 = (∑ a, m a*(m a-1)) + w - w^2/N := by
  classical
  have term (a : α) :
      (m a-w/N)^2 = m a*(m a-1)+m a-(2*w/N)*m a+(w/N)^2 := by ring
  simp_rw [term]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hw]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
  field_simp
  ring

 
theorem line_branch {K : Type*} [Field K] (Z : Finset K) (x y dx dy c shift : K)
    (hc : c ≠ 0) (dir : dx ≠ 0 ∨ dy ≠ 0)
    (onCurve : ∀ t ∈ Z, y + dy*t = c*(x+dx*t)^2 + shift) : Z.card ≤ 2 := by
  classical
  by_contra! h
  obtain ⟨u,v,w,hu,hv,hw,huv,huw,hvw⟩ := Finset.two_lt_card_iff.mp h
  have slope {u v : K} (hu : u ∈ Z) (hv : v ∈ Z) (hne : u ≠ v) :
      dy = c*dx*(2*x + dx*(u+v)) := by
    have prod : (u-v) * (dy-c*dx*(2*x+dx*(u+v))) = 0 := by
      linear_combination onCurve u hu - onCurve v hv
    exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr hne))
  have one := slope hu hv huv
  have two := slope hu hw huw
  rcases eq_or_ne dx 0 with hd|hd
  · exact (dir.resolve_left (by simp [hd])) (by simpa [hd] using one)
  · have bad : c * dx^2 * (v-w) = 0 := by linear_combination two - one
    exact (mul_ne_zero (mul_ne_zero hc (pow_ne_zero _ hd)) (sub_ne_zero.mpr hvw)) bad

 
theorem line_branches {K : Type*} [Field K] (Z slopes : Finset K) (x y dx dy shift : K)
    (coef : ∀ c ∈ slopes, c ≠ 0) (dir : dx ≠ 0 ∨ dy ≠ 0)
    (hit : ∀ t ∈ Z, ∃ c ∈ slopes, y + dy*t = c*(x+dx*t)^2 + shift) :
    Z.card ≤ 2*slopes.card := by
  classical
  let row (c : K) := Z.filter (fun t ↦ y + dy*t = c*(x+dx*t)^2 + shift)
  have cover : Z ⊆ slopes.biUnion row := by
    intro t ht
    obtain ⟨c,hc,h⟩ := hit t ht
    exact Finset.mem_biUnion.mpr ⟨c,hc,Finset.mem_filter.mpr ⟨ht,h⟩⟩
  calc
    Z.card ≤ (slopes.biUnion row).card := Finset.card_le_card cover
    _ ≤ ∑ c ∈ slopes, (row c).card := Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ slopes, 2 := Finset.sum_le_sum fun c hc ↦
      line_branch (row c) x y dx dy c shift (coef c hc) dir
        (fun _t ht ↦ (Finset.mem_filter.mp ht).2)
    _ = _ := by simp [Nat.mul_comm]

def linePrefix {K : Type*} [Field K] {d : ℕ} (x y dx dy : Fin d → K)
    (i : Fin d) (t : K) (j : Fin i.val) : K × K :=
  let k : Fin d := ⟨j.val, lt_trans j.isLt i.isLt⟩
  (x k + dx k*t, y k + dy k*t)

theorem triangular_line_cap {K : Type*} [Field K] {d : ℕ}
    (Z slopes : Finset K) (x y dx dy : Fin d → K)
    (shift : (i : Fin d) → (Fin i.val → K × K) → K)
    (coef : ∀ c ∈ slopes, c ≠ 0) (changes : ∃ i, dx i ≠ 0 ∨ dy i ≠ 0)
    (hit : ∀ t ∈ Z, ∀ i, ∃ c ∈ slopes,
      y i + dy i*t = c*(x i+dx i*t)^2 + shift i (linePrefix x y dx dy i t)) :
    Z.card ≤ 2*slopes.card := by
  classical
  let moving := Finset.univ.filter (fun i ↦ dx i ≠ 0 ∨ dy i ≠ 0)
  have ne : moving.Nonempty := by
    obtain ⟨k,hk⟩ := changes
    exact ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩⟩
  let i := moving.min' ne
  have dir : dx i ≠ 0 ∨ dy i ≠ 0 := (Finset.mem_filter.mp (moving.min'_mem ne)).2
  have eqpref (t : K) : linePrefix x y dx dy i t = linePrefix x y dx dy i 0 := by
    funext j
    let k : Fin d := ⟨j.val,lt_trans j.isLt i.isLt⟩
    have hklt : k < i := j.isLt
    have hk : ¬(dx k ≠ 0 ∨ dy k ≠ 0) := by
      intro h
      have hk' : k ∈ moving := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
      exact (not_le_of_gt hklt) (moving.min'_le k hk')
    push Not at hk
    change (x k+dx k*t,y k+dy k*t)=(x k+dx k*0,y k+dy k*0)
    simp [hk.1,hk.2]
  apply line_branches Z slopes (x i) (y i) (dx i) (dy i) (shift i (linePrefix x y dx dy i 0)) coef dir
  intro t ht
  simpa only [eqpref t] using hit t ht i

 
theorem digit_overflow {d : ℕ} (p : ℕ) (x y : Fin d → ℕ) :
    (∑ i, x i * p^i.val) + (∑ i, y i * p^i.val) =
      (∑ i, ((x i+y i) % p)*p^i.val) + (∑ i, ((x i+y i)/p)*p^(i.val+1)) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = (x i+y i)*p^i.val := by ring
    _ = (((x i+y i) % p) + p*((x i+y i)/p))*p^i.val := by rw [Nat.mod_add_div]
    _ = _ := by ring

theorem overflow_bit {p x y : ℕ} (hp : 0 < p) (hx : x < p) (hy : y < p) :
    (x+y)/p ≤ 1 := by
  have h : (x+y)/p < 2 := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
  omega

end LogBoundCore

end

section

/- Upstream source file: Counting.lean -/

namespace LogBound

open Finset
open scoped BigOperators
noncomputable section

 
def summands {A : Type*} [AddCommGroup A] [DecidableEq A]
    (s t : Finset A) (v : A) : Finset A := s.filter (fun a ↦ v - a ∈ t)

def reps {A : Type*} [AddCommGroup A] [DecidableEq A]
    (s t : Finset A) (v : A) : ℕ := (summands s t v).card

@[simp] theorem mem_summands {A : Type*} [AddCommGroup A] [DecidableEq A]
    {s t : Finset A} {v a : A} : a ∈ summands s t v ↔ a ∈ s ∧ v - a ∈ t :=
  Finset.mem_filter

 
theorem card_le_of_fibers {A B : Type*} [DecidableEq B]
    (s : Finset A) (b : Finset B) (f : A → B) (k : ℕ)
    (maps : ∀ a ∈ s, f a ∈ b)
    (bound : ∀ z ∈ b, (s.filter fun a ↦ f a = z).card ≤ k) : s.card ≤ b.card * k := by
  classical
  calc
    s.card = ∑ z ∈ b, (s.filter fun a ↦ f a = z).card := by
      exact Finset.card_eq_sum_card_fiberwise maps
    _ ≤ ∑ _z ∈ b, k := Finset.sum_le_sum bound
    _ = _ := by simp

theorem exists_outside_bad {I Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (tests : Finset I) (bad : I → Finset Ω)
    (budget : ∑ i ∈ tests, (bad i).card < Fintype.card Ω) :
    ∃ ω : Ω, ∀ i ∈ tests, ω ∉ bad i := by
  classical
  have h : (tests.biUnion bad).card < (Finset.univ : Finset Ω).card :=
    Finset.card_biUnion_le.trans_lt (by simpa using budget)
  obtain ⟨ω, _, hω⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  exact ⟨ω, fun i hi h ↦ hω (Finset.mem_biUnion.mpr ⟨i, hi, h⟩)⟩

end
end LogBound

end

section

/- Upstream source file: TableCount.lean -/

namespace LogBound

open Finset Filter
open scoped BigOperators Topology

noncomputable section

 
def mean {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : ℝ := (∑ ω, f ω) / Fintype.card Ω

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {Ω : I → Type*} [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)]

 
theorem table_tail (Y : (i : I) → Ω i → ℝ) {b t z : ℝ} (hb : 0 < b) (ht : 0 ≤ t)
    (h0 : ∀ i a, 0 ≤ Y i a) (h1 : ∀ i a, Y i a ≤ b) :
    ((univ.filter (fun f : (i : I) → Ω i ↦ z ≤ ∑ i, Y i (f i))).card : ℝ) ≤
      Fintype.card ((i : I) → Ω i) * Real.exp
        (((Real.exp t - 1) * ∑ i, mean (Y i) - t*z)/b) := by
  classical
  let w (i : I) (_ : Ω i) : ℝ := (Fintype.card (Ω i) : ℝ)⁻¹
  let X (i : I) (a : Ω i) : ℝ := Y i a / b
  have hw (i : I) : ∑ a, w i a = 1 := by
    simp [w, ne_of_gt (Fintype.card_pos (α := Ω i))]
  have h := LogBoundCore.product_tail w X (fun _ _ ↦ by dsimp [w]; positivity) hw
    (fun i a ↦ div_nonneg (h0 i a) hb.le)
    (fun i a ↦ (div_le_one hb).mpr (h1 i a)) (z := z/b) ht
  have hprod (f : (i : I) → Ω i) : ∏ i, w i (f i) = (Fintype.card ((i : I) → Ω i) : ℝ)⁻¹ := by
    simp [w, Fintype.card_pi, Nat.cast_prod]
  have hmean (i : I) : ∑ a, w i a * X i a = mean (Y i) / b := by
    simp only [w, X, ← Finset.mul_sum, ← Finset.sum_div, mean]
    ring
  simp_rw [hprod, hmean] at h
  simp only [X, ← Finset.sum_div, div_le_div_iff_of_pos_right hb] at h
  rw [← Finset.sum_filter] at h
  simp only [Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv] at h
  have hcard : 0 < (Fintype.card ((i : I) → Ω i) : ℝ) := by positivity
  rw [div_le_iff₀ hcard] at h
  convert h using 1
  ring_nf

 
theorem choose_table {V : Type*} [Fintype V]
    (Y : V → (i : I) → Ω i → ℝ) {b t z μ : ℝ} (hb : 0 < b) (ht : 0 ≤ t)
    (h0 : ∀ v i a, 0 ≤ Y v i a) (h1 : ∀ v i a, Y v i a ≤ b)
    (hmean : ∀ v, ∑ i, mean (Y v i) ≤ μ)
    (budget : Fintype.card V * Real.exp (((Real.exp t - 1)*μ - t*z)/b) < 1) :
    ∃ f : (i : I) → Ω i, ∀ v, (∑ i, Y v i (f i)) < z := by
  classical
  let bad (v : V) := univ.filter (fun f : (i : I) → Ω i ↦ z ≤ ∑ i, Y v i (f i))
  have estimate (v : V) : ((bad v).card : ℝ) ≤
      Fintype.card ((i : I) → Ω i) * Real.exp (((Real.exp t - 1)*μ-t*z)/b) := by
    apply (table_tail (Y v) hb ht (h0 v) (h1 v)).trans
    gcongr
    · exact sub_nonneg.mpr (Real.one_le_exp_iff.mpr ht)
    · exact hmean v
  have total : ∑ v, (bad v).card < Fintype.card ((i : I) → Ω i) := by
    have H := Finset.sum_le_sum (s := (univ : Finset V)) (fun v _ ↦ estimate v)
    simp only [sum_const, card_univ, nsmul_eq_mul] at H
    have hc : 0 < (Fintype.card ((i : I) → Ω i) : ℝ) := by positivity
    have HH := mul_lt_mul_of_pos_right budget hc
    have totalR : (∑ v, ((bad v).card : ℝ)) < (Fintype.card ((i : I) → Ω i) : ℝ) :=
      H.trans_lt (by simpa only [one_mul, mul_left_comm, mul_assoc, mul_comm] using HH)
    exact_mod_cast totalR
  obtain ⟨f,hf⟩ := exists_outside_bad univ bad total
  exact ⟨f, fun v ↦ lt_of_not_ge (fun h ↦ hf v (mem_univ _) (mem_filter.mpr ⟨mem_univ _,h⟩))⟩

end
end LogBound

end

section

/- Upstream source file: Parabolas.lean -/

namespace LogBound

open Finset
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

 
private theorem avoid_sq_class (a : K) (ha : a ≠ 0) (bad : Finset K)
    (h : 2 * bad.card < Fintype.card K) : ∃ x : K, a*x^2 ∉ bad := by
  by_contra! hn
  have hh := card_le_of_fibers (univ : Finset K) bad (fun x ↦ a*x^2) 2
    (fun x _ ↦ hn x) (fun z _ ↦ by
      apply LogBoundCore.line_branch _ 0 z 1 0 a 0 ha (Or.inl one_ne_zero)
      intro t ht
      simpa using (mem_filter.mp ht).2.symm)
  simp only [card_univ] at hh
  omega

 
private theorem square_or_scaled (a : K) (ha : ¬ IsSquare a) (w : K) :
    (∃ t : K, w = t^2) ∨ ∃ t : K, w = a*t^2 := by
  by_cases hw : IsSquare w
  · obtain ⟨t, ht⟩ := hw
    exact Or.inl ⟨t, by simpa [pow_two] using ht⟩
  have a0 : a ≠ 0 := fun h ↦ ha (h ▸ IsSquare.zero)
  have w0 : w ≠ 0 := fun h ↦ hw (h ▸ IsSquare.zero)
  have hm : quadraticChar K (w/a) = 1 := by
    have h := congrArg (quadraticChar K) (div_mul_cancel₀ w a0)
    rw [map_mul, quadraticChar_neg_one_iff_not_isSquare.mpr ha,
      quadraticChar_neg_one_iff_not_isSquare.mpr hw] at h
    linarith
  obtain ⟨t,ht⟩ := (quadraticChar_one_iff_isSquare (div_ne_zero w0 a0)).mp hm
  exact Or.inr ⟨t, by rw [div_eq_iff a0] at ht; rw [ht]; ring⟩

def planeRow (s : Finset K) (k : K) : Finset (K × K) :=
  univ.filter (fun z ↦ ∃ a ∈ s, z.2 = a*z.1^2+k)

@[simp] theorem mem_planeRow {s : Finset K} {k : K} {z : K × K} :
    z ∈ planeRow s k ↔ ∃ a ∈ s, z.2 = a*z.1^2+k := by simp [planeRow]

 
structure RowBasis (s : Finset K) : Prop where
  small : s.card ≤ 3
  nonzero : ∀ a ∈ s, a ≠ 0
  pair_ne : ∀ a ∈ s, ∀ b ∈ s, a+b ≠ 0
  covers : ∀ h y : K, ∃ a ∈ s, ∃ b ∈ s, ∃ x : K, a*x^2+b*(h-x)^2 = y

 
theorem three_parabolas (p : ℕ) [Fact p.Prime] (hp : 11 ≤ p) :
    ∃ s : Finset (ZMod p), RowBasis s := by
  let K := ZMod p
  have nz (n : ℕ) (hn : 0 < n) (hn' : n < p) : (n : ZMod p) ≠ 0 := by
    intro h
    have hh := congrArg ZMod.val h
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt hn'] at hh
    omega
  have h2 : (2 : K) ≠ 0 := nz 2 (by decide) (by omega)
  have h3 : (3 : K) ≠ 0 := nz 3 (by decide) (by omega)
  have hc : ringChar K ≠ 2 := by change ringChar (ZMod p) ≠ 2; rw [ZMod.ringChar_zmod_n]; omega
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := K) hc
  have a0 : a ≠ 0 := fun h ↦ ha (h ▸ IsSquare.zero)
  let bad : Finset K := {0, -1, -3, -1/3}
  have badcard : bad.card ≤ 4 := by
    dsimp [bad]
    apply (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    apply (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    apply (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    simp
  obtain ⟨x, hx⟩ := avoid_sq_class a a0 bad (by change 2*bad.card < Fintype.card (ZMod p); rw [ZMod.card]; omega)
  let w := a*x^2
  change w ∉ bad at hx
  simp [bad] at hx
  obtain ⟨w0, wm1, wm3, wmthird⟩ := hx
  have ns : ¬IsSquare w := by
    have x0 : x ≠ 0 := fun h ↦ w0 (by simp [w,h])
    have hh : quadraticChar K w = -1 := by
      simp [w, map_mul, quadraticChar_sq_one' x0, quadraticChar_neg_one_iff_not_isSquare.mpr ha]
    exact quadraticChar_neg_one_iff_not_isSquare.mp hh
  let A := 1+w
  have A0 : A ≠ 0 := by dsimp [A]; exact fun h ↦ wm1 (by linear_combination h)
  let q := 2*w/A
  have q0 : q ≠ 0 := div_ne_zero (mul_ne_zero h2 w0) A0
  have oneq : 1+q ≠ 0 := by
    intro h
    apply wmthird
    dsimp [q] at h
    field_simp [A0] at h
    apply (eq_div_iff h3).mpr
    dsimp [A] at h
    linear_combination h
  have wq : w+q ≠ 0 := by
    intro h
    apply wm3
    dsimp [q] at h
    field_simp [A0] at h
    apply add_eq_zero_iff_eq_neg.mp
    apply (mul_eq_zero.mp (_ : w * (w+3) = 0)).resolve_left w0
    dsimp [A] at h
    linear_combination h
  refine ⟨{1,w,q}, ?_⟩
  constructor
  · exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))
  · simp [w0, q0]
  · have ww : w+w ≠ 0 := by rw [← two_mul]; exact mul_ne_zero h2 w0
    have qq : q+q ≠ 0 := by rw [← two_mul]; exact mul_ne_zero h2 q0
    have oo : (1:K)+1 ≠ 0 := by norm_num; exact h2
    have ow : 1+w ≠ 0 := A0
    simp [oo, ow, oneq, wq, ww, qq, add_comm w 1, add_comm q 1, add_comm q w]
  · intro h y
    let m := w*h^2/A
    rcases square_or_scaled w ns ((y-m)/A) with ⟨t,ht⟩ | ⟨t,ht⟩
    · refine ⟨1, by simp, w, by simp, w*h/A+t, ?_⟩
      rw [div_eq_iff A0] at ht
      have hy : y = m+t^2*A := by linear_combination ht
      rw [hy]
      dsimp [m,A]
      field_simp [show 1+w ≠ 0 from A0]
      ring
    · refine ⟨q, by simp, q, by simp, h/2+A*t/2, ?_⟩
      rw [div_eq_iff A0] at ht
      have hy : y = m+w*t^2*A := by linear_combination ht
      rw [hy]
      dsimp [m,q,A]
      field_simp [h2, show 1+w ≠ 0 from A0]
      ring

 
theorem row_reps (s : Finset K) (hs : RowBasis s) (l r : K) (v : K × K) :
    1 ≤ reps (planeRow s l) (planeRow s r) v ∧
    reps (planeRow s l) (planeRow s r) v ≤ 18 := by
  classical
  obtain ⟨h,y⟩ := v
  let S := summands (planeRow s l) (planeRow s r) (h,y)
  constructor
  · obtain ⟨a,ha,b,hb,x,hx⟩ := hs.covers h (y-l-r)
    apply Finset.card_pos.mpr
    refine ⟨(x,a*x^2+l), mem_summands.mpr ⟨mem_planeRow.mpr ⟨a,ha,rfl⟩, ?_⟩⟩
    exact mem_planeRow.mpr ⟨b,hb,by change y-(a*x^2+l)=b*(h-x)^2+r; linear_combination -hx⟩
  · let roots (a b : K) := univ.filter (fun x : K ↦ a*x^2+b*(h-x)^2 = y-l-r)
    let points (ab : K × K) := (roots ab.1 ab.2).image (fun x ↦ (x,ab.1*x^2+l))
    have sub : S ⊆ (s ×ˢ s).biUnion points := by
      rintro ⟨x,z⟩ hz
      obtain ⟨hz1,hz2⟩ := mem_summands.mp hz
      obtain ⟨a,ha,ha'⟩ := mem_planeRow.mp hz1
      obtain ⟨b,hb,hb'⟩ := mem_planeRow.mp hz2
      change z = a*x^2+l at ha'
      change y-z = b*(h-x)^2+r at hb'
      exact mem_biUnion.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,
        mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _, by change a*x^2+b*(h-x)^2 = y-l-r; linear_combination -ha' - hb'⟩,Prod.ext rfl ha'.symm⟩⟩
    have cap (ab : K × K) (hab : ab ∈ s ×ˢ s) : (points ab).card ≤ 2 := by
      apply Finset.card_image_le.trans
      obtain ⟨a,b⟩ := ab
      obtain ⟨ha,hb⟩ := mem_product.mp hab
      apply LogBoundCore.line_branch _ 0 (y-l-r-b*h^2) 1 (2*b*h) (a+b) 0
        (hs.pair_ne _ ha _ hb) (Or.inl one_ne_zero)
      intro t ht
      linear_combination -(mem_filter.mp ht).2
    change S.card ≤ 18
    calc
      _ ≤ _ := card_le_card sub
      _ ≤ _ := card_biUnion_le
      _ ≤ ∑ _ab ∈ s ×ˢ s, 2 := sum_le_sum cap
      _ ≤ 18 := by simp only [sum_const, card_product, nsmul_eq_mul]; nlinarith [hs.small, Nat.mul_self_le_mul_self hs.small]

end
end LogBound

end

section

/- Upstream source file: Triangular.lean -/

namespace LogBound

open Finset
noncomputable section

abbrev Word (K : Type*) (d : ℕ) := Fin d → K × K
abbrev Menu (K : Type*) (d : ℕ) := (i : Fin d) → Word K i.val → K

def takeWord {K : Type*} {d : ℕ} (z : Word K d) {k : ℕ} (hk : k ≤ d) : Word K k :=
  fun j ↦ z (j.castLE hk)

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

def paths {d : ℕ} (s : Finset K) (F : Menu K d) : Finset (Word K d) :=
  univ.filter fun z ↦ ∀ i, z i ∈ planeRow s (F i (takeWord z i.isLt.le))

def trimMenu {d : ℕ} (F : Menu K (d+1)) : Menu K d := fun i ↦ F i.castSucc

theorem mem_paths_succ {d : ℕ} {s : Finset K} {F : Menu K (d+1)} {z : Word K (d+1)} :
    z ∈ paths s F ↔ Fin.init z ∈ paths s (trimMenu F) ∧
      z (Fin.last d) ∈ planeRow s (F (Fin.last d) (Fin.init z)) := by
  simp only [paths, mem_filter, mem_univ, true_and, Fin.forall_fin_succ']
  rfl

omit [Fintype K] [DecidableEq K] in
private theorem init_sub {d : ℕ} (v z : Word K (d+1)) :
    Fin.init (v-z) = Fin.init v - Fin.init z := rfl

theorem triangular_reps {s : Finset K} (hs : RowBasis s) (d : ℕ)
    (F H : Menu K d) (v : Word K d) :
    1 ≤ reps (paths s F) (paths s H) v ∧ reps (paths s F) (paths s H) v ≤ 18^d := by
  classical
  induction d with
  | zero =>
    simp [reps, summands, paths, Subsingleton.elim (![] : Word K 0) default]
  | succ d ih =>
    let old := summands (paths s (trimMenu F)) (paths s (trimMenu H)) (Fin.init v)
    let now := summands (paths s F) (paths s H) v
    let lastRow (q : Word K d) := summands
      (planeRow s (F (Fin.last d) q)) (planeRow s (H (Fin.last d) (Fin.init v-q)))
      (v (Fin.last d))
    have step (z : Word K (d+1)) :
        z ∈ now ↔ Fin.init z ∈ old ∧ z (Fin.last d) ∈ lastRow (Fin.init z) := by
      dsimp only [now, old, lastRow]
      simp only [mem_summands, mem_paths_succ, init_sub, Pi.sub_apply]
      tauto
    have hr (q : Word K d) : 1 ≤ (lastRow q).card ∧ (lastRow q).card ≤ 18 := row_reps s hs _ _ _
    obtain ⟨hl,hu⟩ := ih (trimMenu F) (trimMenu H) (Fin.init v)
    change 1 ≤ old.card at hl
    change old.card ≤ _ at hu
    change 1 ≤ now.card ∧ now.card ≤ _
    constructor
    · obtain ⟨q,hq⟩ := card_pos.mp hl
      obtain ⟨z,hz⟩ := card_pos.mp (hr q).1
      apply card_pos.mpr
      refine ⟨Fin.snoc q z, (step _).mpr ?_⟩
      simpa using And.intro hq hz
    · calc
        _ ≤ old.card * 18 := by
          apply card_le_of_fibers now old Fin.init 18 (fun z hz ↦ ((step z).mp hz).1)
          intro q _
          let source := now.filter (fun z ↦ Fin.init z = q)
          calc
            source.card ≤ (lastRow q).card := by
              apply Finset.card_le_card_of_injOn (fun z ↦ z (Fin.last d))
              · intro z hz
                obtain ⟨h1,h2⟩ := mem_filter.mp hz
                simpa [← h2] using ((step z).mp h1).2
              · intro x hx y hy hxy
                have hinit : Fin.init x = Fin.init y :=
                  (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
                funext i
                refine Fin.lastCases hxy (fun j ↦ ?_) i
                exact congrFun hinit j
            _ ≤ 18 := (hr q).2
        _ ≤ _ := by rw [pow_succ]; exact Nat.mul_le_mul_right _ hu

 
theorem all_tables_basis (p : ℕ) [Fact p.Prime] (hp : 11 ≤ p) :
    ∃ s : Finset (ZMod p), RowBasis s ∧ ∀ d (F : Menu (ZMod p) d) (v : Word (ZMod p) d),
      1 ≤ reps (paths s F) (paths s F) v ∧ reps (paths s F) (paths s F) v ≤ 18^d := by
  obtain ⟨s,hs⟩ := three_parabolas p hp
  exact ⟨s,hs,fun d F v ↦ triangular_reps hs d F F v⟩

end
end LogBound

end

section

/- Upstream source file: ProjectionCount.lean -/

namespace LogBound

open Finset
open scoped BigOperators

noncomputable section
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

 
theorem count_zero {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Fintype A] [Fintype B] [DecidableEq B] (f : A →+ B) (hf : Function.Surjective f) :
    ((univ.filter (fun a : A ↦ f a = 0)).card : ℝ) / Fintype.card A =
      1 / Fintype.card B := by
  have h := AddSubgroup.card_ker_mul_card_of_surjective (f := f) hf
  classical
  have e : (↑(univ.filter (fun a : A ↦ f a = 0)) : Type _) ≃ f.ker :=
    Equiv.subtypeEquivRight fun _ ↦ by simp
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  exact_mod_cast (by simpa : (univ.filter (fun a : A ↦ f a = 0)).card * Fintype.card B =
    1 * Fintype.card A)

 
theorem prescribe_one {x : V} (hx : x ≠ 0) (w : W) : ∃ f : V →ₗ[K] W, f x = w := by
  obtain ⟨f,_,h⟩ := LinearMap.exists_extend_of_notMem (K := K)
    (0 : (⊥ : Submodule K V) →ₗ[K] W) (by simpa using hx) w
  exact ⟨f,h⟩

 
theorem prescribe_two {x y : V} (hx : x ≠ 0) (hy : y ∉ Submodule.span K {x})
    (u w : W) : ∃ f : V →ₗ[K] W, f x = u ∧ f y = w := by
  obtain ⟨g,hg⟩ := prescribe_one (K := K) hx u
  let S := Submodule.span K {x}
  obtain ⟨f,hf,hfy⟩ := LinearMap.exists_extend_of_notMem (g.comp S.subtype) hy w
  refine ⟨f,?_,hfy⟩
  exact (DFunLike.congr_fun hf (⟨x,Submodule.subset_span (Set.mem_singleton x)⟩ : S)).trans hg

variable [Fintype W] [DecidableEq W]

 
theorem projection_one [Fintype (V →ₗ[K] V)] (P : V →ₗ[K] W) (hP : Function.Surjective P)
    {x : V} (hx : x ≠ 0) :
    ((univ.filter (fun G : V →ₗ[K] V ↦ P (G x) = 0)).card : ℝ) /
      Fintype.card (V →ₗ[K] V) = 1 / Fintype.card W := by
  let ev : (V →ₗ[K] V) →+ W :=
    { toFun := fun G ↦ P (G x), map_zero' := by simp, map_add' := by simp }
  apply count_zero ev
  intro a
  obtain ⟨b,hb⟩ := hP a
  obtain ⟨g,hg⟩ := prescribe_one (K := K) hx b
  exact ⟨g,by change P (g x) = a; rw [hg,hb]⟩

theorem projection_two [Fintype (V →ₗ[K] V)] (P : V →ₗ[K] W) (hP : Function.Surjective P)
    {x y : V} (hx : x ≠ 0) (hy : y ∉ Submodule.span K {x}) :
    ((univ.filter (fun G : V →ₗ[K] V ↦ P (G x) = 0 ∧ P (G y) = 0)).card : ℝ) /
      Fintype.card (V →ₗ[K] V) = 1 / (Fintype.card W : ℝ)^2 := by
  let ev : (V →ₗ[K] V) →+ W × W :=
    { toFun := fun G ↦ (P (G x),P (G y)), map_zero' := by simp
      map_add' := by intro f g; ext <;> simp }
  have sur : Function.Surjective ev := by
    rintro ⟨a,b⟩
    obtain ⟨c,hc⟩ := hP a
    obtain ⟨d,hd⟩ := hP b
    obtain ⟨g,hc',hd'⟩ := prescribe_two (K := K) hx hy c d
    exact ⟨g,by change (P (g x),P (g y)) = (a,b); rw [hc',hd',hc,hd]⟩
  simpa [ev, Prod.ext_iff, Fintype.card_prod, pow_two] using count_zero ev sur

end
end LogBound

end

section

/- Upstream source file: Moments.lean -/

namespace LogBound
open Finset
noncomputable section

variable {Ω : Type*} [Fintype Ω]

theorem mean_sum {I : Type*} (s : Finset I) (f : I → Ω → ℝ) :
    mean (fun ω ↦ ∑ i ∈ s, f i ω) = ∑ i ∈ s, mean (f i) := by
  rw [mean, Finset.sum_comm, Finset.sum_div]
  rfl

@[simp] theorem mean_const [Nonempty Ω] (c : ℝ) : mean (fun _ : Ω ↦ c) = c := by
  simp [mean, ne_of_gt (Fintype.card_pos (α := Ω))]

theorem mean_mono {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) : mean f ≤ mean g := by
  unfold mean
  gcongr with ω
  exact h ω

theorem mean_sub (f g : Ω → ℝ) : mean (fun ω ↦ f ω - g ω) = mean f - mean g := by
  simp only [mean, Finset.sum_sub_distrib, sub_div]

theorem mean_div (f : Ω → ℝ) (c : ℝ) : mean (fun ω ↦ f ω / c) = mean f / c := by
  simp only [mean, ← Finset.sum_div]
  ring

theorem mean_indicator (P : Ω → Prop) [DecidablePred P] :
    mean (fun ω ↦ if P ω then 1 else 0) = ((univ.filter P).card : ℝ) / Fintype.card Ω := by
  simp [mean]

 
theorem simultaneous_means [Nonempty Ω] {I : Type*} [Fintype I]
    (f : I → Ω → ℝ) (c : I → ℝ) (pos : ∀ i, 0 < c i)
    (nn : ∀ i ω, 0 ≤ f i ω) (bound : ∀ i, mean (f i) ≤ c i) :
    ∃ ω, ∀ i, f i ω ≤ Fintype.card I * c i := by
  classical
  let total (ω : Ω) := ∑ i, f i ω / c i
  have h : mean total ≤ Fintype.card I := calc
    _ = ∑ i, mean (f i) / c i := by simp only [total, mean_sum, mean_div]
    _ ≤ ∑ _i : I, (1 : ℝ) :=
      sum_le_sum fun i _ ↦ (div_le_one (pos i)).mpr (bound i)
    _ = _ := by simp
  have hex : ∃ ω, total ω ≤ Fintype.card I := by
    by_contra! hbad
    have hlt := sum_lt_sum_of_nonempty (s := (univ : Finset Ω)) univ_nonempty (fun ω _ ↦ hbad ω)
    change (∑ ω, total ω) / _ ≤ _ at h
    rw [div_le_iff₀ (by positivity)] at h
    simp only [sum_const, card_univ, nsmul_eq_mul] at hlt
    linarith
  obtain ⟨ω,hω⟩ := hex
  exact ⟨ω,fun i ↦ (div_le_iff₀ (pos i)).mp <|
    (single_le_sum (f := fun j ↦ f j ω / c j)
      (fun j _ ↦ div_nonneg (nn j ω) (pos j).le) (mem_univ i)).trans hω⟩

end
end LogBound

end

section

/- Upstream source file: ProjectionMoments.lean -/

namespace LogBound
open Finset
noncomputable section

variable {A W : Type*} [DecidableEq W]

def fiber (D : Finset A) (f : A → W) (z : W) := D.filter (fun a ↦ f a = z)

def energy [Fintype W] (D : Finset A) (f : A → W) : ℝ :=
  ∑ z, (((fiber D f z).card : ℝ) - D.card / (Fintype.card W : ℝ))^2

 
theorem energy_eq [Fintype W] [Nonempty W] (D : Finset A) (f : A → W) :
    energy D f = (∑ a ∈ D, ∑ b ∈ D, if f b = f a then (1:ℝ) else 0)
      - (D.card : ℝ)^2 / Fintype.card W := by
  classical
  let m (z : W) : ℝ := (fiber D f z).card
  have hmass : ∑ z, m z = D.card := by
    dsimp only [m,fiber]
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise (f := f)
      (t := (univ : Finset W)) (s := D) (fun a _ ↦ mem_univ (f a))).symm
  have hcollision : ∑ z, m z * m z = ∑ a ∈ D, m (f a) := by
    calc
      _ = ∑ z, ∑ a ∈ D, if f a = z then m z else 0 := by
        apply sum_congr rfl
        intro z _
        rw [← sum_filter]
        simp [m, fiber]
      _ = _ := by rw [sum_comm]; simp
  have h := LogBoundCore.fiber_energy m rfl (by positivity) hmass
  change (∑ z, (m z - _ )^2) = _ 
  rw [h]
  simp_rw [mul_sub, mul_one]
  rw [sum_sub_distrib, hcollision, hmass]
  simp [m, fiber]

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [Fintype W] [Fintype (V →ₗ[K] V)]

theorem mean_energy (P : V →ₗ[K] W) (hP : Function.Surjective P) (D : Finset V) :
    mean (fun G : V →ₗ[K] V ↦ energy D (fun a ↦ P (G a))) ≤ D.card := by
  classical
  let Q : ℝ := Fintype.card W
  have pairBound (a b : V) :
      mean (fun G : V →ₗ[K] V ↦ if P (G b) = P (G a) then (1:ℝ) else 0) ≤
      (if b = a then 1 else 0) + 1 / Q := by
    by_cases h : b = a
    · simp [h, Q]
    · simp only [h, ite_false, zero_add]
      have eqp (G : V →ₗ[K] V) : P (G b) = P (G a) ↔ P (G (b-a)) = 0 := by simp [sub_eq_zero]
      simp_rw [eqp]
      exact (mean_indicator _).trans_le (projection_one P hP (sub_ne_zero.mpr h)).le
  simp_rw [energy_eq]
  rw [mean_sub, mean_const, mean_sum]
  simp_rw [mean_sum]
  apply sub_le_iff_le_add.mpr
  calc
    _ ≤ ∑ a ∈ D, ∑ b ∈ D, ((if b = a then 1 else 0) + 1 / Q) :=
      sum_le_sum fun a _ ↦ sum_le_sum fun b _ ↦ pairBound a b
    _ = _ := by simp [sum_add_distrib, Q, pow_two]; ring

 
def independentTriple (a b c : V) : Prop :=
  b ≠ a ∧ c-a ∉ Submodule.span K {b-a}

def triples (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (D : Finset V) : Finset (V × V × V) := by
  classical
  exact (D ×ˢ D ×ˢ D).filter fun u ↦ independentTriple (K := K) u.1 u.2.1 u.2.2

def tripleCount (K : Type*) {V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    (D : Finset V) (f : V → W) : ℝ := by
  classical
  exact Nat.cast ((triples K D).filter (fun u ↦ f u.2.1 = f u.1 ∧ f u.2.2 = f u.1)).card

theorem mean_triples (P : V →ₗ[K] W) (hP : Function.Surjective P) (D : Finset V) :
    mean (fun G : V →ₗ[K] V ↦ tripleCount (K := K) D (fun a ↦ P (G a))) ≤
      (D.card : ℝ)^3 / (Fintype.card W : ℝ)^2 := by
  classical
  let q : ℝ := Fintype.card W
  unfold tripleCount
  simp_rw [Finset.natCast_card_filter, mean_sum]
  have per (u : V × V × V) (hu : u ∈ triples K D) :
      mean (fun G : V →ₗ[K] V ↦ if P (G u.2.1) = P (G u.1) ∧ P (G u.2.2) = P (G u.1)
        then (1 : ℝ) else 0) = 1 / q^2 := by
    obtain ⟨hab,hc⟩ := (mem_filter.mp hu).2
    have eqp (G : V →ₗ[K] V) (x : V) : P (G x) = P (G u.1) ↔ P (G (x-u.1)) = 0 := by simp [sub_eq_zero]
    simp_rw [eqp]
    rw [mean_indicator]
    exact projection_two P hP (sub_ne_zero.mpr hab) hc
  rw [sum_congr rfl per, sum_const, nsmul_eq_mul]
  have size : (triples K D).card ≤ D.card^3 :=
    (card_filter_le ..).trans (by simp [pow_succ, mul_assoc])
  calc
    _ = ((triples K D).card : ℝ) / q^2 := by ring
    _ ≤ _ := by gcongr; exact_mod_cast size

end
end LogBound

end

section

/- Upstream source file: FiberGeometry.lean -/

namespace LogBound
open Finset
noncomputable section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def OnLine (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V] (S : Finset V) :=
  ∃ a h : V, ∀ c ∈ S, ∃ t : K, c = a + t • h

theorem onLine_of_no_triples (S : Finset V) (h : (triples K S).card = 0) : OnLine K S := by
  classical
  by_cases he : S.Nonempty
  · obtain ⟨a,ha⟩ := he
    by_cases hp : ∃ b ∈ S, b ≠ a
    · obtain ⟨b,hb,hba⟩ := hp
      refine ⟨a,b-a,fun c hc ↦ ?_⟩
      have hh : c-a ∈ Submodule.span K {b-a} := by
        by_contra hn
        have H : (a,b,c) ∈ triples K S :=
          mem_filter.mpr ⟨mem_product.mpr ⟨ha,mem_product.mpr ⟨hb,hc⟩⟩,hba,hn⟩
        rw [card_eq_zero.mp h] at H
        exact notMem_empty _ H
      obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp hh
      exact ⟨t,by rw [ht]; abel⟩
    · push Not at hp
      exact ⟨a,0,fun c hc ↦ ⟨0,by simp [hp c hc]⟩⟩
  · exact ⟨0,0,fun c hc ↦ (he ⟨c,hc⟩).elim⟩

theorem triple_lower [Fintype K] (S : Finset V) :
    S.card * (S.card-1) * (S.card-Fintype.card K) ≤ (triples K S).card := by
  classical
  let m := S.card
  let p := Fintype.card K
  have cap (a b : V) (h : b ≠ a) :
      m - p ≤ (S.filter fun c ↦ independentTriple (K := K) a b c).card := by
    let bad := S.filter fun c ↦ ¬independentTriple (K := K) a b c
    have sub : bad ⊆ univ.image (fun t : K ↦ a + t • (b-a)) := by
      intro c hc
      have hc' : c-a ∈ Submodule.span K {b-a} := by
        simpa [independentTriple, h] using (mem_filter.mp hc).2
      obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp hc'
      exact mem_image.mpr ⟨t,mem_univ _,by rw [ht]; abel⟩
    have hh : bad.card ≤ p := (card_le_card sub).trans (card_image_le.trans (by simp [p]))
    have add := card_filter_add_card_filter_not (s := S) (fun c ↦ independentTriple (K := K) a b c)
    change _ + bad.card = m at add
    omega
  have rows (a : V) (ha : a ∈ S) :
      (m-1)*(m-p) ≤ ∑ b ∈ S, (S.filter fun c ↦ independentTriple (K := K) a b c).card := by
    calc
      _ = ∑ _b ∈ S.erase a, (m-p) := by simp [m,card_erase_of_mem ha]
      _ ≤ ∑ b ∈ S.erase a, (S.filter fun c ↦ independentTriple (K := K) a b c).card :=
        sum_le_sum fun b hb ↦ cap a b (ne_of_mem_erase hb)
      _ ≤ _ := sum_le_sum_of_subset (erase_subset a S)
  calc
    _ = ∑ _a ∈ S, ((m-1)*(m-p)) := by simp [m,p,Nat.mul_assoc]
    _ ≤ _ := sum_le_sum rows
    _ = _ := by
      unfold triples
      simp only [card_filter, sum_product]

 
theorem fiber_triples_le {W : Type*} [DecidableEq W] (D : Finset V) (f : V → W) (z : W) :
    ((triples K (fiber D f z)).card : ℝ) ≤ tripleCount K D f := by
  classical
  unfold tripleCount
  apply Nat.cast_le.mpr <| card_le_card ?_
  rintro ⟨a,b,c⟩ h
  obtain ⟨hm,ht⟩ := mem_filter.mp h
  obtain ⟨ha,hbc⟩ := mem_product.mp hm
  obtain ⟨hb,hc⟩ := mem_product.mp hbc
  obtain ⟨ha,hea⟩ := mem_filter.mp ha
  obtain ⟨hb,heb⟩ := mem_filter.mp hb
  obtain ⟨hc,hec⟩ := mem_filter.mp hc
  simp only [triples, mem_filter, mem_product]
  exact ⟨⟨⟨ha,hb,hc⟩,ht⟩,heb.trans hea.symm,hec.trans hea.symm⟩

 
theorem fiber_card_of_triples [Fintype K] {W : Type*} [DecidableEq W]
    (D : Finset V) (f : V → W) (z : W) (B : ℕ) (hp : Fintype.card K ≤ B)
    (ht : tripleCount K D f ≤ (B:ℝ)^3) : (fiber D f z).card ≤ 2*B := by
  let S := fiber D f z
  by_contra! h
  change 2*B < S.card at h
  have pos := Fintype.card_pos (α := K)
  have h1 : B < S.card := by omega
  have h2 : B < S.card - 1 := by omega
  have h3 : B < S.card - Fintype.card K := by omega
  have hh : B^3 < S.card*(S.card-1)*(S.card-Fintype.card K) := by
    rw [pow_succ, pow_two]
    gcongr
  have hn := hh.trans_le (triple_lower (K := K) S)
  have hr : (B:ℝ)^3 < (triples K S).card := by exact_mod_cast hn
  exact (hr.trans_le ((fiber_triples_le D f z).trans ht)).false

end
end LogBound

end

section

/- Upstream source file: Coordinates.lean -/

namespace LogBound
open Finset
noncomputable section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def takeLinear (K : Type*) [Field K] {d k : ℕ} (hk : k ≤ d) :
    Word K d →ₗ[K] Word K k where
  toFun z := takeWord z hk
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem take_surjective {d k : ℕ} (hk : k ≤ d) : Function.Surjective (takeLinear K hk) := by
  intro w
  refine ⟨fun j ↦ if h : j.val < k then w ⟨j.val,h⟩ else 0, ?_⟩
  funext j
  change (if h : j.val < k then w ⟨j.val,h⟩ else 0) = w j
  simp [j.isLt]

@[simp] theorem word_card (p d : ℕ) [NeZero p] : Fintype.card (Word (ZMod p) d) = p^(2*d) := by
  simp [Word,Fintype.card_prod, pow_mul, pow_two]

variable [Fintype V] [DecidableEq V] [Fintype (V →ₗ[K] V)]

private theorem mean_kernel :
    mean (fun G : V →ₗ[K] V ↦ ((univ.filter fun x ↦ G x = 0).card : ℝ)) ≤ 2 := by
  classical
  simp_rw [natCast_card_filter, mean_sum]
  have h (x : V) : mean (fun G : V →ₗ[K] V ↦ if G x = 0 then 1 else 0) ≤
      (if x = 0 then 1 else 0) + 1 / (Fintype.card V : ℝ) := by
    by_cases hx : x = 0
    · simp [hx]
    · simp only [hx, ite_false, zero_add, mean_indicator]
      exact (projection_one (LinearMap.id : V →ₗ[K] V) Function.surjective_id hx).le
  apply (sum_le_sum (s := (univ : Finset V)) fun x _ ↦ h x).trans
  norm_num [sum_add_distrib, ne_of_gt (Fintype.card_pos (α := V))]

omit [Fintype (V →ₗ[K] V)] in
private theorem injective_of_small_kernel [Fintype K] (G : V →ₗ[K] V)
    (h : (univ.filter fun x ↦ G x = 0).card < Fintype.card K) : Function.Injective G := by
  classical
  intro a b hab
  by_contra hne
  have hh : Fintype.card K ≤ (univ.filter fun x ↦ G x = 0).card := by
    rw [← card_univ (α := K)]
    apply card_le_card_of_injOn (fun t : K ↦ t • (a-b))
    · intro t _
      simp [map_smul, hab]
    · exact (smul_left_injective K (sub_ne_zero.mpr hne)).injOn
  omega

theorem good_moments (p A : ℕ) [Fact p.Prime] (hp : 38 < p) (hA : 0 < A)
    (D : Finset (Word (ZMod p) 16)) (hD : D.card ≤ A*p^16) :
    ∃ G : Word (ZMod p) 16 ≃ₗ[ZMod p] Word (ZMod p) 16,
      energy D (fun a ↦ takeWord (G a) (by decide : 4 ≤ 16)) ≤ 19 * ((A:ℝ)*p^16) ∧
      ∀ i : Fin 17, tripleCount (ZMod p) D
        (fun a ↦ takeWord (G a) (show i.val ≤ 16 by omega)) ≤
          19 * ((A:ℝ)*p^16)^3 / (p:ℝ)^(4*i.val) := by
  classical
  let K := ZMod p
  let V := Word K 16
  let Ω := V →ₗ[K] V
  let : Fintype Ω := Fintype.ofInjective (fun G : Ω ↦ (G : V → V)) DFunLike.coe_injective
  let w : ℝ := (A:ℝ)*p^16
  have hw : 0 < w := by dsimp [w]; positivity
  have hd : D.card ≤ w := by dsimp [w]; exact_mod_cast hD
  let proj (i : Fin 17) := takeLinear K (show i.val ≤ 16 by omega)
  let test : Option (Option (Fin 17)) → Ω → ℝ
    | none => fun G ↦ (univ.filter fun x ↦ G x = 0).card
    | some none => fun G ↦ energy D (fun a ↦ proj 4 (G a))
    | some (some i) => fun G ↦ tripleCount K D (fun a ↦ proj i (G a))
  let budget : Option (Option (Fin 17)) → ℝ
    | none => 2
    | some none => w
    | some (some i) => w^3 / (p:ℝ)^(4*i.val)
  obtain ⟨G,hG⟩ := simultaneous_means test budget (by
    rintro (_ | (_ | i))
    · norm_num [budget]
    · exact hw
    · dsimp [budget]; positivity) (by
    rintro (_ | (_ | i)) G
    · dsimp [test]; positivity
    · exact sum_nonneg fun _ _ ↦ sq_nonneg _
    · dsimp [test,tripleCount]; positivity) (by
    rintro (_ | (_ | i))
    · exact mean_kernel
    · exact (mean_energy (proj 4) (take_surjective _) D).trans hd
    · apply (mean_triples (proj i) (take_surjective _) D).trans
      change _ / (Fintype.card (Word (ZMod p) i.val) : ℝ)^2 ≤ w^3 / (p:ℝ)^(4*i.val)
      rw [word_card, Nat.cast_pow, ← pow_mul]
      rw [show 2*i.val*2=4*i.val by omega]
      gcongr)
  have hk := hG none
  simp only [test,budget,Fintype.card_option,Fintype.card_fin] at hk
  have hk' : (univ.filter (fun x ↦ G x = 0)).card ≤ 38 := by exact_mod_cast hk
  have inj := injective_of_small_kernel G (by simpa [K] using lt_of_le_of_lt hk' hp)
  refine ⟨LinearEquiv.ofInjectiveEndo G inj, ?_, fun i ↦ ?_⟩
  · exact hG (some none)
  · calc
      _ ≤ _ := hG (some (some i))
      _ = _ := by simp [budget,w]; ring

end
end LogBound

end

section

/- Upstream source file: BlockTables.lean -/

namespace LogBound
open Finset
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

 
def through {d : ℕ} (s : Finset K) (F : Menu K d) (l : ℕ) (z : Word K d) : Prop :=
  ∀ i : Fin d, i.val < l → z i ∈ planeRow s (F i (takeWord z i.isLt.le))

def live {d : ℕ} (s : Finset K) (F : Menu K d) (l : ℕ) (W : Finset (Word K d)) :=
  W.filter (fun z ↦ ∀ i : Fin d, i.val < l → z i ∈ planeRow s (F i (takeWord z i.isLt.le)))

@[simp] theorem mem_live {d l : ℕ} {s : Finset K} {F : Menu K d} {W : Finset (Word K d)}
    {z : Word K d} : z ∈ live s F l W ↔ z ∈ W ∧ through s F l z := mem_filter

abbrev Offsets (K : Type*) (k : ℕ) := Fin k → K

def putBlock {d l k : ℕ} (F : Menu K d) (f : Word K l → Offsets K k) : Menu K d :=
  fun i q ↦ if h : l ≤ i.val ∧ i.val < l+k then
    f (takeWord q h.1) ⟨i.val-l,by omega⟩ else F i q

def blockWord {K : Type*} {d l k : ℕ} (h : l+k ≤ d) (z : Word K d) : Word K k :=
  fun j ↦ z ⟨l+j.val,by omega⟩

def accepts {k : ℕ} (s : Finset K) (b : Word K k) (a : Offsets K k) : Prop :=
  ∀ j, b j ∈ planeRow s (a j)

theorem through_block {d l k : ℕ} (h : l+k ≤ d) (s : Finset K) (F : Menu K d)
    (f : Word K l → Offsets K k) (z : Word K d) :
    through s (putBlock F f) (l+k) z ↔ through s F l z ∧
      accepts s (blockWord h z) (f (takeWord z (show l ≤ d by omega))) := by
  have old (i : Fin d) (hi : i.val < l) :
      putBlock F f i (takeWord z i.isLt.le) = F i (takeWord z i.isLt.le) := by
    simp [putBlock,not_le.mpr hi]
  have new (i : Fin d) (h1 : l ≤ i.val) (h2 : i.val < l+k) :
      putBlock F f i (takeWord z i.isLt.le) =
      f (takeWord z (show l ≤ d by omega)) ⟨i.val-l,by omega⟩ := by
    simp only [putBlock, h1, h2, and_self, dite_true]
    rfl
  constructor
  · intro hz
    refine ⟨fun i hi ↦ (old i hi) ▸ hz i (by omega), fun j ↦ ?_⟩
    let i : Fin d := ⟨l+j.val,by omega⟩
    have hi : i.val < l+k := by dsimp [i]; omega
    have hzi := hz i hi
    rw [new i (by dsimp [i]; omega) hi] at hzi
    simpa [blockWord,i] using hzi
  · rintro ⟨hold,hnew⟩ i hi
    by_cases h1 : i.val < l
    · rw [old i h1]; exact hold i h1
    · have hle : l ≤ i.val := by omega
      rw [new i hle hi]
      let j : Fin k := ⟨i.val-l,by omega⟩
      have eqi : (⟨l+j.val,by dsimp [j]; omega⟩ : Fin d) = i := Fin.ext (by dsimp [j]; omega)
      simpa only [blockWord,eqi] using hnew j

theorem row_card (s : Finset K) (c : K) : (planeRow s c).card ≤ Fintype.card K * s.card := by
  have cover : planeRow s c ⊆ ((univ : Finset K) ×ˢ s).image
      (fun u ↦ (u.1,u.2*u.1^2+c)) := by
    rintro ⟨x,y⟩ hy
    obtain ⟨a,ha,h⟩ := mem_planeRow.mp hy
    exact mem_image.mpr ⟨(x,a),mem_product.mpr ⟨mem_univ _,ha⟩,Prod.ext rfl h.symm⟩
  exact (card_le_card cover).trans (card_image_le.trans (by simp))

 
theorem accepting_offsets {k : ℕ} (s : Finset K) (b : Word K k) :
    mean (fun a : Offsets K k ↦ by classical exact if accepts s b a then 1 else 0) ≤
      ((s.card : ℝ)/Fintype.card K)^k := by
  classical
  let opts (j : Fin k) := s.image (fun c ↦ (b j).2 - c*(b j).1^2)
  have eqs : (univ.filter fun a : Offsets K k ↦ accepts s b a) = Fintype.piFinset opts := by
    ext a
    simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset,accepts,mem_planeRow,opts,mem_image]
    apply forall_congr'
    intro j
    apply exists_congr
    intro c
    constructor <;> rintro ⟨hc,h⟩ <;> exact ⟨hc,by linear_combination h⟩
  rw [mean_indicator,eqs,Fintype.card_piFinset]
  have hh : ∏ j, (opts j).card ≤ s.card^k := by
    calc
      _ ≤ ∏ _j : Fin k, s.card := Finset.prod_le_prod (fun _ _ ↦ card_image_le)
      _ = _ := by simp
  rw [div_pow]
  simp only [Offsets, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  gcongr
  exact_mod_cast hh

 
def rowHits {d l k : ℕ} (h : l+k ≤ d) (s : Finset K) (F : Menu K d)
    (W : Finset (Word K d)) (q : Word K l) (a : Offsets K k) : Finset (Word K d) := by
  classical
  exact (fiber (live s F l W) (fun z ↦ takeWord z (show l ≤ d by omega)) q).filter
    (fun z ↦ accepts s (blockWord h z) a)

theorem live_block_count {d l k : ℕ} (h : l+k ≤ d) (s : Finset K) (F : Menu K d)
    (W : Finset (Word K d)) (f : Word K l → Offsets K k) :
    (live s (putBlock F f) (l+k) W).card = ∑ q, (rowHits h s F W q (f q)).card := by
  classical
  let pref (z : Word K d) := takeWord z (show l ≤ d by omega)
  rw [card_eq_sum_card_fiberwise (f := pref) (t := univ) (fun _ _ ↦ mem_univ _)]
  apply sum_congr rfl
  intro q _
  apply congrArg Finset.card
  ext z
  simp only [rowHits,fiber,mem_filter,mem_live,through_block h,pref]
  grind

theorem row_mean {d l k : ℕ} (h : l+k ≤ d) (s : Finset K) (F : Menu K d)
    (W : Finset (Word K d)) :
    (∑ q, mean (fun a ↦ ((rowHits h s F W q a).card : ℝ))) ≤
      (live s F l W).card * ((s.card : ℝ)/Fintype.card K)^k := by
  classical
  let pref (z : Word K d) := takeWord z (show l ≤ d by omega)
  let parents (q : Word K l) := fiber (live s F l W) pref q
  have per (q : Word K l) : mean (fun a ↦ ((rowHits h s F W q a).card : ℝ)) ≤
      (parents q).card * ((s.card : ℝ)/Fintype.card K)^k := by
    unfold rowHits
    simp_rw [natCast_card_filter, mean_sum]
    calc
      _ ≤ ∑ _z ∈ parents q, ((s.card : ℝ)/Fintype.card K)^k :=
        sum_le_sum fun z _ ↦ accepting_offsets s (blockWord h z)
      _ = _ := by simp
  apply (sum_le_sum (s := univ) fun q _ ↦ per q).trans
  rw [← Finset.sum_mul]
  have hh : ∑ q, (parents q).card = (live s F l W).card :=
    (card_eq_sum_card_fiberwise (fun a _ ↦ mem_univ (pref a))).symm
  rw [← Nat.cast_sum, hh]

end
end LogBound

end

section

/- Upstream source file: GoodCoordinates.lean -/

namespace LogBound
open Finset
noncomputable section

abbrev Space (p : ℕ) := Word (ZMod p) 16

def prefixFiber {p i : ℕ} [Fact p.Prime] (hi : i ≤ 16) (D : Finset (Space p))
    (G : Space p ≃ₗ[ZMod p] Space p) (q : Word (ZMod p) i) :=
  fiber D (fun a ↦ takeWord (G a) hi) q

structure GoodCoordinates {p : ℕ} [Fact p.Prime] (D : Finset (Space p))
    (G : Space p ≃ₗ[ZMod p] Space p) (B : ℕ) : Prop where
  four : ∀ q, (prefixFiber (by decide : 4 ≤ 16) D G q).card ≤ B*p^8
  middle : ∀ i k (hi : i ≤ 16), 1 ≤ k → 48 ≤ 4*i+3*k →
    ∀ q, (prefixFiber hi D G q).card ≤ B*p^k
  terminal : ∀ q, OnLine (ZMod p) (prefixFiber (by decide : 13 ≤ 16) D G q)

 
theorem good_coordinates (p A : ℕ) [Fact p.Prime] (hp : 40*A+38 < p) (hA : 0 < A)
    (D : Finset (Space p)) (hD : D.card ≤ A*p^16) :
    ∃ G : Space p ≃ₗ[ZMod p] Space p, GoodCoordinates D G (40*A) := by
  obtain ⟨G,hen,htr⟩ := good_moments p A (by omega) hA D hD
  have p1 : 1 ≤ (p:ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
  have a1 : 1 ≤ (A:ℝ) := by exact_mod_cast hA
  have pp : 0 < (p:ℝ) := by linarith
  have coeff : 19*(A:ℝ)^3 ≤ (20*A)^3 := by nlinarith [show 0 ≤ (A:ℝ)^3 by positivity]
  refine ⟨G,?_,?_,?_⟩
  · intro q
    let m : ℝ := (prefixFiber (by decide : 4 ≤ 16) D G q).card
    have he := (single_le_sum (s := univ)
      (f := fun z ↦ (((prefixFiber (by decide : 4 ≤ 16) D G z).card : ℝ)
        - D.card / (Fintype.card (Word (ZMod p) 4) : ℝ))^2)
      (fun _ _ ↦ sq_nonneg _) (mem_univ q)).trans hen
    change (m-_)^2 ≤ _ at he
    rw [word_card] at he
    norm_num only [Nat.reduceMul,Nat.cast_pow] at he
    have dcap : (D.card : ℝ) / p^8 ≤ A*p^8 := by
      apply (div_le_iff₀ (pow_pos pp 8)).mpr
      calc
        _ ≤ (A:ℝ)*p^16 := by exact_mod_cast hD
        _ = _ := by ring
    have hsq : 19*((A:ℝ)*p^16) ≤ (20*A*p^8)^2 := by
      have h : 19*(A:ℝ) ≤ (20*A)^2 := by nlinarith [sq_nonneg ((A:ℝ)-1)]
      calc
        _ = (19*(A:ℝ))*(p:ℝ)^16 := by ring
        _ ≤ (20*(A:ℝ))^2*(p:ℝ)^16 := by gcongr
        _ = _ := by ring
    have habs := abs_le_of_sq_le_sq' (he.trans hsq) (show 0 ≤ (20:ℝ)*A*p^8 by positivity)
    have hm : m ≤ 40*A*p^8 := by linarith [le_abs_self (m-D.card/(p:ℝ)^8), show 0 ≤ (A:ℝ)*p^8 by positivity]
    dsimp only [m] at hm
    exact_mod_cast hm
  · intro i k hi hk he q
    let j : Fin 17 := ⟨i,by omega⟩
    have hb : p ≤ (20*A)*p^k := by
      calc
        p = p^1 := by simp
        _ ≤ p^k := Nat.pow_le_pow_right (by omega) hk
        _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)
    have hh : tripleCount (ZMod p) D (fun a ↦ takeWord (G a) hi) ≤ (((20*A)*p^k : ℕ):ℝ)^3 := by
      apply (htr j).trans
      apply (div_le_iff₀ (pow_pos pp _)).mpr
      push_cast
      change 19*((A:ℝ)*p^16)^3 ≤ (20*A*p^k)^3*p^(4*i)
      calc
        _ = (19*(A:ℝ)^3)*(p:ℝ)^48 := by ring
        _ ≤ (20*(A:ℝ))^3*(p:ℝ)^(4*i+3*k) := by gcongr
        _ = _ := by rw [pow_add, mul_comm 3 k, pow_mul (p:ℝ) k 3]; ring
    have H := fiber_card_of_triples D (fun a ↦ takeWord (G a) hi) q _ (by simpa using hb) hh
    simpa only [prefixFiber, ← Nat.mul_assoc, show ∀ a : ℕ, 2*(20*a)=40*a by intro; omega] using H
  · intro q
    apply onLine_of_no_triples
    have H := (fiber_triples_le (K := ZMod p) D
      (fun a ↦ takeWord (G a) (by decide : 13 ≤ 16)) q).trans (htr (13 : Fin 17))
    have ha : (20:ℝ)*A < p := by exact_mod_cast (show 20*A < p by omega)
    have csmall : 19*(A:ℝ)^3 < p^4 := calc
      _ ≤ _ := coeff
      _ < (p:ℝ)^3 := by gcongr
      _ ≤ _ := pow_le_pow_right₀ p1 (by decide)
    have ht : 19*((A:ℝ)*p^16)^3 / p^52 < 1 := by
      apply (div_lt_one (pow_pos pp _)).mpr
      calc
        _ = (19*(A:ℝ)^3)*(p:ℝ)^48 := by ring
        _ < (p:ℝ)^4*(p:ℝ)^48 := mul_lt_mul_of_pos_right csmall (pow_pos pp _)
        _ = _ := by ring
    have small := H.trans_lt ht
    have hn : (triples (ZMod p) (prefixFiber (by decide : 13 ≤ 16) D G q)).card < 1 := by
      exact_mod_cast small
    omega

end
end LogBound

end

section

/- Upstream source file: ChooseBlocks.lean -/

namespace LogBound
open Finset Real
noncomputable section

theorem choose_block {p l k : ℕ} [Fact p.Prime] (h : l+k ≤ 16) (s : Finset (ZMod p))
    (F : Menu (ZMod p) 16) (W : Space p → Finset (Space p)) {b t z μ : ℝ}
    (hb : 0 < b) (ht : 0 ≤ t)
    (cap : ∀ v q a, ((rowHits h s F (W v) q a).card : ℝ) ≤ b)
    (mass : ∀ v, (live s F l (W v)).card * ((s.card : ℝ)/p)^k ≤ μ)
    (budget : (p:ℝ)^32 * exp (((exp t-1)*μ-t*z)/b) < 1) :
    ∃ F' : Menu (ZMod p) 16, ∀ v, ((live s F' (l+k) (W v)).card : ℝ) < z := by
  classical
  let Y (v : Space p) (q : Word (ZMod p) l) (a : Offsets (ZMod p) k) : ℝ :=
    (rowHits h s F (W v) q a).card
  have meanCap (v : Space p) : ∑ q, mean (Y v q) ≤ μ := by
    apply (row_mean h s F (W v)).trans
    simpa using mass v
  obtain ⟨f,hf⟩ := choose_table (z := z) Y hb ht (fun _ _ _ ↦ Nat.cast_nonneg _) cap meanCap
    (by rw [show Fintype.card (Space p) = p^32 from word_card p 16, Nat.cast_pow]; exact budget)
  refine ⟨putBlock F f,fun v ↦ ?_⟩
  rw [live_block_count h, Nat.cast_sum]
  exact hf v

 
theorem mass_bound {p l k j C : ℕ} [Fact p.Prime] {W : Finset (Space p)}
    {s : Finset (ZMod p)} (hs : RowBasis s) {F : Menu (ZMod p) 16}
    (h : (live s F l W).card ≤ C*p^(k+j)) :
    (live s F l W).card * ((s.card:ℝ)/p)^k ≤ (C:ℝ)*3^k*(p:ℝ)^j := by
  have p0 : (p:ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  calc
    _ ≤ ((C:ℝ)*p^(k+j)) * (3/(p:ℝ))^k := by
      gcongr
      · exact_mod_cast h
      · exact_mod_cast hs.small
    _ = _ := by rw [pow_add, div_pow]; field_simp

 
theorem early_budget {p : ℕ} (hp : 4096 < p) : (p:ℝ)^32 * exp (-(p:ℝ)) < 1 := by
  have hp' : (4096:ℝ) < p := by exact_mod_cast hp
  have pp : 0 < (p:ℝ) := by positivity
  have hroot := Real.sq_sqrt pp.le
  have hs : 64 < Real.sqrt (p:ℝ) := by nlinarith [Real.sqrt_nonneg (p:ℝ)]
  have hlog := Real.log_le_self (Real.sqrt_nonneg (p:ℝ))
  rw [Real.log_sqrt pp.le] at hlog
  have hl : 32*Real.log p < p := by nlinarith [mul_lt_mul_of_pos_right hs (by positivity : 0 < Real.sqrt (p:ℝ))]
  rw [← Real.exp_log (pow_pos pp 32), ← Real.exp_add, Real.exp_lt_one_iff, Real.log_pow]
  norm_num at *
  linarith

theorem advance {p l k e B C : ℕ} [Fact p.Prime] (h : l+k ≤ 16) (hp : 4096 < p) (hB : 0 < B)
    (s : Finset (ZMod p)) (hs : RowBasis s) (F : Menu (ZMod p) 16) (W : Space p → Finset (Space p))
    (old : ∀ v, (live s F l (W v)).card ≤ C*p^(k+(e+1)))
    (parents : ∀ v q, (fiber (W v) (fun z ↦ takeWord z (show l ≤ 16 by omega)) q).card ≤ B*p^e) :
    ∃ F' : Menu (ZMod p) 16, ∀ v,
      (live s F' (l+k) (W v)).card ≤ (2*C*3^k+B)*p^(e+1) := by
  classical
  let b : ℝ := (B:ℝ)*p^e
  let m : ℝ := (C:ℝ)*3^k*(p:ℝ)^(e+1)
  let z : ℝ := (2*(C:ℝ)*3^k+B)*(p:ℝ)^(e+1)
  have bp : 0 < b := by dsimp [b]; positivity
  have cap v q a : ((rowHits h s F (W v) q a).card : ℝ) ≤ b := by
    have sub : rowHits h s F (W v) q a ⊆
        fiber (W v) (fun z ↦ takeWord z (show l ≤ 16 by omega)) q := by
      intro x hx
      obtain ⟨hh,hq⟩ := mem_filter.mp (mem_filter.mp hx).1
      exact mem_filter.mpr ⟨(mem_live.mp hh).1,hq⟩
    dsimp [b]
    exact_mod_cast (card_le_card sub).trans (parents v q)
  have budget : (p:ℝ)^32 * exp (((exp 1-1)*m-1*z)/b) < 1 := by
    apply lt_of_le_of_lt _ (early_budget hp)
    gcongr
    apply (div_le_iff₀ bp).mpr
    have hh := mul_le_mul_of_nonneg_right (show exp 1-1 ≤ 2 by linarith [exp_one_lt_three])
      (show 0 ≤ m by dsimp [m]; positivity)
    dsimp only [m,b,z] at *
    rw [pow_succ (p:ℝ) e] at *
    linarith only [hh]
  obtain ⟨F',hF'⟩ := choose_block h s F W bp (show (0:ℝ) ≤ 1 by norm_num) cap
    (fun v ↦ mass_bound hs (old v)) budget
  refine ⟨F', fun v ↦ ?_⟩
  have hh := (hF' v).le
  dsimp [z] at hh
  exact_mod_cast hh

end
end LogBound

end

section

/- Upstream source file: LiveGeometry.lean -/

namespace LogBound
open Finset
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

 
theorem paths_line {d : ℕ} (s : Finset K) (hs : RowBasis s) (F : Menu K d)
    (S : Finset (Word K d)) (line : OnLine K S) (inside : S ⊆ paths s F) : S.card ≤ 6 := by
  classical
  obtain ⟨a,h,hline⟩ := line
  by_cases h0 : h = 0
  · have sub : S ⊆ {a} := by
      intro z hz
      obtain ⟨t,ht⟩ := hline z hz
      simp [ht,h0]
    exact (card_le_card sub).trans (by simp)
  let Z := univ.filter (fun t : K ↦ a+t • h ∈ S)
  have sub : S ⊆ Z.image (fun t : K ↦ a+t • h) := by
    intro z hz
    obtain ⟨t,ht⟩ := hline z hz
    exact mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,ht ▸ hz⟩, ht.symm⟩
  have mov : ∃ i, (h i).1 ≠ 0 ∨ (h i).2 ≠ 0 := by
    by_contra! hn
    exact h0 (funext fun i ↦ Prod.ext (hn i).1 (hn i).2)
  calc
    S.card ≤ Z.card := (card_le_card sub).trans card_image_le
    _ ≤ 2*s.card := by
      apply LogBoundCore.triangular_line_cap Z s (fun i ↦ (a i).1) (fun i ↦ (a i).2)
        (fun i ↦ (h i).1) (fun i ↦ (h i).2) F hs.nonzero mov
      intro t ht i
      have hz := (mem_filter.mp (inside (mem_filter.mp ht).2)).2 i
      obtain ⟨c,hc,hc'⟩ := mem_planeRow.mp hz
      refine ⟨c,hc,?_⟩
      convert hc' using 1 <;> simp [Pi.add_apply,Pi.smul_apply,mul_comm]
      congr 2
      funext j
      apply Prod.ext <;> dsimp [takeWord]
      all_goals rw [mul_comm t]; rfl
    _ ≤ 6 := by have := hs.small; omega

def reflected {p : ℕ} [Fact p.Prime] (D : Finset (Space p))
    (G : Space p ≃ₗ[ZMod p] Space p) (v : Space p) := D.image (fun a ↦ G (v-a))

theorem reflected_fiber {p i : ℕ} [Fact p.Prime] (hi : i ≤ 16) (D : Finset (Space p))
    (G : Space p ≃ₗ[ZMod p] Space p) (v : Space p) (q : Word (ZMod p) i) :
    fiber (reflected D G v) (fun z ↦ takeWord z hi) q =
      (prefixFiber hi D G (takeWord (G v) hi - q)).image (fun a ↦ G (v-a)) := by
  classical
  have eqp (a : Space p) : takeWord (G (v-a)) hi = q ↔
      takeWord (G a) hi = takeWord (G v) hi-q := by
    rw [map_sub]
    change takeWord (G v) hi - takeWord (G a) hi = q ↔ _
    constructor <;> intro hh <;> abel_nf at * <;> linear_combination (norm := abel) -hh
  ext u
  simp only [fiber,reflected,prefixFiber,mem_filter,mem_image]
  constructor
  · rintro ⟨⟨a,ha,rfl⟩,hq⟩
    exact ⟨a,⟨ha,(eqp a).mp hq⟩,rfl⟩
  · rintro ⟨a,⟨ha,hq⟩,rfl⟩
    exact ⟨⟨a,ha,rfl⟩,(eqp a).mpr hq⟩

theorem reflected_line {p : ℕ} [Fact p.Prime] {D : Finset (Space p)}
    {G : Space p ≃ₗ[ZMod p] Space p} {B : ℕ} (good : GoodCoordinates D G B)
    (v : Space p) (q : Word (ZMod p) 13) :
    OnLine (ZMod p) (fiber (reflected D G v) (fun z ↦ takeWord z (by decide : 13 ≤ 16)) q) := by
  rw [reflected_fiber]
  obtain ⟨a,h,hline⟩ := good.terminal (takeWord (G v) (by decide : 13 ≤ 16) - q)
  refine ⟨G (v-a), -G h, ?_⟩
  intro z hz
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hz
  obtain ⟨t,rfl⟩ := hline c hc
  exact ⟨t,by simp [map_sub,map_add,map_smul]; abel⟩

theorem first_four {p : ℕ} [Fact p.Prime] {D : Finset (Space p)}
    {G : Space p ≃ₗ[ZMod p] Space p} {B : ℕ} (good : GoodCoordinates D G B)
    (s : Finset (ZMod p)) (hs : RowBasis s) (v : Space p) :
    (live s (fun _ _ ↦ 0) 4 (reflected D G v)).card ≤ 81*B*p^12 := by
  classical
  let W := reflected D G v
  let S := live s (fun _ _ ↦ 0) 4 W
  let pref (z : Space p) := takeWord z (by decide : 4 ≤ 16)
  let box : Finset (Word (ZMod p) 4) := Fintype.piFinset (fun _ ↦ planeRow s 0)
  have maps (z : Space p) (hz : z ∈ S) : pref z ∈ box := by
    apply Fintype.mem_piFinset.mpr
    intro i
    exact (mem_live.mp hz).2 ⟨i.val,by omega⟩ i.isLt
  have cap (q : Word (ZMod p) 4) : (S.filter fun z ↦ pref z = q).card ≤ B*p^8 := by
    have sub : (S.filter fun z ↦ pref z = q) ⊆ fiber W pref q :=
      fun z hz ↦ mem_filter.mpr ⟨(mem_live.mp (mem_filter.mp hz).1).1,(mem_filter.mp hz).2⟩
    apply (card_le_card sub).trans
    dsimp only [W,pref]
    rw [reflected_fiber]
    exact card_image_le.trans (good.four _)
  have size := row_card s 0
  rw [ZMod.card] at size
  calc
    S.card ≤ box.card*(B*p^8) := card_le_of_fibers S box pref _ maps (fun q _ ↦ cap q)
    _ ≤ (p*3)^4 * (B*p^8) := by
      dsimp [box]
      simp only [Fintype.card_piFinset, prod_const,card_univ,Fintype.card_fin]
      gcongr
      exact size.trans (Nat.mul_le_mul_left _ hs.small)
    _ = _ := by ring

end
end LogBound

end

section

/- Upstream source file: FiniteStage.lean -/

namespace LogBound
open Finset Real Filter
open scoped Pointwise
noncomputable section

 
def prefixConstant (B : ℕ) : ℕ :=
  let c4 := 81*B
  let c7 := 2*c4*3^3+B
  let c8 := 2*c7*3^1+B
  let c9 := 2*c8*3^1+B
  let c11 := 2*c9*3^2+B
  2*c11*3^2+B

theorem choose_prefix {p B : ℕ} [Fact p.Prime] (hp : 4096 < p) (hB : 0 < B)
    (s : Finset (ZMod p)) (hs : RowBasis s) {D : Finset (Space p)}
    {G : Space p ≃ₗ[ZMod p] Space p} (good : GoodCoordinates D G B) :
    ∃ F : Menu (ZMod p) 16, ∀ v, (live s F 13 (reflected D G v)).card ≤ prefixConstant B*p^3 := by
  let W := reflected D G
  have four v q : (fiber (W v) (fun z ↦ takeWord z (by decide : 4 ≤ 16)) q).card ≤ B*p^8 := by
    rw [show W v = reflected D G v from rfl,reflected_fiber]
    exact card_image_le.trans (good.four _)
  have middle i e (hi : i ≤ 16) (he : 1 ≤ e) (hex : 48 ≤ 4*i+3*e) v q :
      (fiber (W v) (fun z ↦ takeWord z hi) q).card ≤ B*p^e := by
    rw [show W v = reflected D G v from rfl,reflected_fiber]
    exact card_image_le.trans (good.middle i e hi he hex _)
  obtain ⟨F7,h7⟩ := advance (l := 4) (k := 3) (e := 8) (by decide) hp hB s hs
    (fun _ _ ↦ 0) W (first_four good s hs) four
  obtain ⟨F8,h8⟩ := advance (l := 7) (k := 1) (e := 7) (by decide) hp hB s hs F7 W h7
    (middle 7 7 (by decide) (by decide) (by decide))
  obtain ⟨F9,h9⟩ := advance (l := 8) (k := 1) (e := 6) (by decide) hp hB s hs F8 W h8
    (middle 8 6 (by decide) (by decide) (by decide))
  obtain ⟨F11,h11⟩ := advance (l := 9) (k := 2) (e := 4) (by decide) hp hB s hs F9 W h9
    (middle 9 4 (by decide) (by decide) (by decide))
  exact advance (l := 11) (k := 2) (e := 2) (by decide) hp hB s hs F11 W h11
    (middle 11 2 (by decide) (by decide) (by decide))

theorem terminal_cap {p B : ℕ} [Fact p.Prime] (s : Finset (ZMod p)) (hs : RowBasis s)
    {D : Finset (Space p)} {G : Space p ≃ₗ[ZMod p] Space p} (good : GoodCoordinates D G B)
    (F : Menu (ZMod p) 16) (v q a) :
    (rowHits (by decide : 13+3 ≤ 16) s F (reflected D G v) q a).card ≤ 6 := by
  classical
  let f (_ : Word (ZMod p) 13) := a
  apply paths_line s hs (putBlock F f)
  · obtain ⟨x,y,hh⟩ := reflected_line good v q
    refine ⟨x,y,fun z hz ↦ hh z ?_⟩
    obtain ⟨h1,h2⟩ := mem_filter.mp (mem_filter.mp hz).1
    exact mem_filter.mpr ⟨(mem_live.mp h1).1,h2⟩
  · intro z hz
    obtain ⟨h1,h2⟩ := mem_filter.mp hz
    have old := (mem_live.mp (mem_filter.mp h1).1).2
    have hh := (through_block (by decide : 13+3 ≤ 16) s F f z).mpr ⟨old,h2⟩
    exact mem_filter.mpr ⟨mem_univ _,fun i ↦ hh i i.isLt⟩

def finiteConstant (A : ℕ) : ℝ := (prefixConstant (40*A) : ℝ)*27+204

theorem choose_full {p A : ℕ} [Fact p.Prime] (hp : 4096 < p) (hA : 0 < A)
    (s : Finset (ZMod p)) (hs : RowBasis s) {D : Finset (Space p)}
    {G : Space p ≃ₗ[ZMod p] Space p} (good : GoodCoordinates D G (40*A)) :
    ∃ F : Menu (ZMod p) 16, ∀ v, ((live s F 16 (reflected D G v)).card : ℝ) ≤
        finiteConstant A * log p / log (log p) := by
  obtain ⟨F,hF⟩ := choose_prefix hp (by positivity) s hs good
  let μ : ℝ := (prefixConstant (40*A):ℝ)*27
  let t := log (log (p:ℝ))
  let z := finiteConstant A * log p / t
  have pp : 0 < (p:ℝ) := by positivity
  have hl : 1 < log (p:ℝ) := (Real.lt_log_iff_exp_lt pp).mpr
    (exp_one_lt_three.trans (by exact_mod_cast (show 3 < p by omega)))
  have ht : 0 < t := Real.log_pos hl
  have hμ : 0 ≤ μ := by dsimp [μ]; positivity
  have budget : (p:ℝ)^32 * exp (((exp t-1)*μ-t*z)/6) < 1 := by
    rw [show exp t = log (p:ℝ) from exp_log (by linarith)]
    have hz : t*z = (μ+204)*log p := by
      change t*(finiteConstant A * log p / t) = finiteConstant A * log p
      field_simp [ht.ne']
    rw [hz, ← exp_log (pow_pos pp 32), ← exp_add, exp_lt_one_iff, log_pow]
    norm_num
    nlinarith
  have mass v : (live s F 13 (reflected D G v)).card * ((s.card:ℝ)/p)^3 ≤ μ := by
    have hh := mass_bound (k := 3) (j := 0) hs (hF v)
    norm_num [μ] at hh ⊢
    exact hh
  obtain ⟨H,hH⟩ := choose_block (by decide : 13+3 ≤ 16) s F (reflected D G)
    (by norm_num : (0:ℝ) < 6) ht.le
    (fun v q a ↦ by exact_mod_cast terminal_cap s hs good F v q a) mass budget
  exact ⟨H,fun v ↦ (hH v).le⟩

 
def pullback {p : ℕ} [Fact p.Prime] (G : Space p ≃ₗ[ZMod p] Space p) (T : Finset (Space p)) :=
  T.map G.symm.toEmbedding

@[simp] theorem mem_pullback {p : ℕ} [Fact p.Prime] {G : Space p ≃ₗ[ZMod p] Space p}
    {T : Finset (Space p)} {a : Space p} : a ∈ pullback G T ↔ G a ∈ T := by
  simp [pullback]

theorem pullback_reps {p : ℕ} [Fact p.Prime] (G : Space p ≃ₗ[ZMod p] Space p)
    (T : Finset (Space p)) (v : Space p) : reps (pullback G T) (pullback G T) v = reps T T (G v) := by
  change (summands _ _ _).card = _
  have h : (summands (pullback G T) (pullback G T) v).map G.toEmbedding = summands T T (G v) := by
    ext z
    simp [map_sub]
  rw [← card_map G.toEmbedding, h]
  rfl

theorem mixed_count {p : ℕ} [Fact p.Prime] (s : Finset (ZMod p)) (F : Menu (ZMod p) 16)
    (G : Space p ≃ₗ[ZMod p] Space p) (D : Finset (Space p)) (v : Space p) :
    reps D (pullback G (paths s F)) v = (live s F 16 (reflected D G v)).card := by
  classical
  let f (a : Space p) := G (v-a)
  have inj : Function.Injective f := fun _ _ h ↦ sub_right_inj.mp (G.injective h)
  have eqs : (summands D (pullback G (paths s F)) v).image f = live s F 16 (reflected D G v) := by
    ext z
    simp only [mem_image,mem_summands,mem_pullback,mem_live,reflected,through,paths,mem_filter,
      mem_univ,true_and]
    constructor
    · rintro ⟨a,⟨ha,hh⟩,rfl⟩
      exact ⟨⟨a,ha,rfl⟩,fun i _ ↦ hh i⟩
    · rintro ⟨⟨a,ha,rfl⟩,hh⟩
      exact ⟨a,⟨ha,fun i ↦ hh i i.isLt⟩,rfl⟩
  rw [← eqs, card_image_of_injective _ inj]
  rfl

abbrev PairChoice (p : ℕ) [Fact p.Prime] :=
  (Space p ≃ₗ[ZMod p] Space p) × Menu (ZMod p) 16

def allPairs (p : ℕ) [Fact p.Prime] : Finset (PairChoice p) := by
  classical
  let : Fintype (Space p ≃ₗ[ZMod p] Space p) := Fintype.ofInjective
    (fun g : Space p ≃ₗ[ZMod p] Space p ↦ (g : Space p → Space p)) DFunLike.coe_injective
  exact univ

def goodPair {p : ℕ} [Fact p.Prime] (s : Finset (ZMod p)) (D : Finset (Space p))
    (z : ℝ) (gf : PairChoice p) : Prop :=
  let U := pullback gf.1 (paths s gf.2)
  ∀ v, 1 ≤ reps U U v ∧ reps U U v ≤ 18^16 ∧ (reps D U v : ℝ) ≤ z

def badPairs {p : ℕ} [Fact p.Prime] (s : Finset (ZMod p)) (D : Finset (Space p))
    (z : ℝ) : Finset (PairChoice p) := by
  classical
  exact (allPairs p).filter fun gf ↦ ¬goodPair s D z gf

 
theorem bad_pair_count (p A : ℕ) [Fact p.Prime] (hp : 4096 < p) (hpa : 40*A+38 < p)
    (hA : 0 < A) (D : Finset (Space p)) (hD : D.card ≤ A*p^16) :
    ∃ s : Finset (ZMod p), RowBasis s ∧
      (badPairs s D (finiteConstant A * log p / log (log p))).card < (allPairs p).card := by
  classical
  obtain ⟨G,good⟩ := good_coordinates p A hpa hA D hD
  obtain ⟨s,hs⟩ := three_parabolas p (by omega)
  obtain ⟨F,hF⟩ := choose_full hp hA s hs good
  refine ⟨s,hs,card_lt_card (filter_ssubset.mpr ⟨(G,F),by simp [allPairs],?_⟩)⟩
  apply not_not_intro
  intro v
  dsimp only
  rw [pullback_reps,mixed_count]
  obtain ⟨lo,hi⟩ := triangular_reps hs 16 F F (G v)
  exact ⟨lo,hi,hF v⟩

 
theorem finite_stage (C₀ : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℕ in atTop,
    ∀ [_hp : Fact p.Prime] (D : Finset (Space p)), (D.card : ℝ) ≤ C₀*(p:ℝ)^16 →
      ∃ U : Finset (Space p), U+U = univ ∧ ∀ v : Space p,
        1 ≤ reps U U v ∧ reps U U v ≤ 18^16 ∧
        (reps D U v : ℝ) ≤ C * log p / log (log p) := by
  let A := ⌈C₀⌉₊+1
  have hA : 0 < A := Nat.succ_pos _
  refine ⟨finiteConstant A, by dsimp [finiteConstant]; positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max 4097 (40*A+39))] with p hp
  intro _ D hd
  have hp1 : 4096 < p := by omega
  have hp2 : 40*A+38 < p := by omega
  have hca : C₀ ≤ (A:ℝ) := (Nat.le_ceil C₀).trans (by dsimp [A]; push_cast; linarith)
  have hD : D.card ≤ A*p^16 := by exact_mod_cast hd.trans (mul_le_mul_of_nonneg_right hca (by positivity : 0 ≤ (p:ℝ)^16))
  classical
  obtain ⟨s,_,hc⟩ := bad_pair_count p A hp1 hp2 hA D hD
  obtain ⟨gf,hmem,hg⟩ := exists_mem_notMem_of_card_lt_card hc
  have h : goodPair s D (finiteConstant A * log p / log (log p)) gf := by
    exact Classical.byContradiction (fun hn ↦ hg (mem_filter.mpr ⟨hmem,hn⟩))
  let U := pullback gf.1 (paths s gf.2)
  refine ⟨U,eq_univ_of_forall (fun v ↦ ?_),h⟩
  obtain ⟨a,ha⟩ := card_pos.mp (h v).1
  obtain ⟨ha,hb⟩ := mem_summands.mp ha
  exact mem_add.mpr ⟨a,ha,v-a,hb,by abel⟩

end
end LogBound

end

section

/- Upstream source file: Digits.lean -/

namespace LogBound
open Finset
open scoped Pointwise
noncomputable section

 
def flatten {p : ℕ} : Space p ≃+ (Fin 32 → ZMod p) where
  toFun z := Fin.addCases (m := 16) (n := 16) (fun i ↦ (z i).1) (fun i ↦ (z i).2)
  invFun f i := (f (i.castAdd 16),f (i.natAdd 16))
  left_inv z := by funext i; simp only [Fin.addCases_left, Fin.addCases_right, Prod.mk.eta]
  right_inv f := by
    funext i
    refine Fin.addCases (m := 16) (n := 16) (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp only [Fin.addCases_left, Fin.addCases_right]
  map_add' x y := by
    funext i
    refine Fin.addCases (m := 16) (n := 16) (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp only [Fin.addCases_left, Fin.addCases_right, Pi.add_apply, Prod.fst_add, Prod.snd_add]

def residueFin (p : ℕ) [NeZero p] : ZMod p ≃ Fin p where
  toFun a := ⟨a.val,a.val_lt⟩
  invFun b := b.val
  left_inv := ZMod.natCast_zmod_val
  right_inv b := Fin.ext (ZMod.val_natCast_of_lt b.isLt)

def encode (p : ℕ) [NeZero p] : Space p ≃ ZMod (p^32) :=
  flatten.toEquiv |>.trans (Equiv.piCongrRight (fun _ ↦ residueFin p))
    |>.trans finFunctionFinEquiv |>.trans (residueFin (p^32)).symm

theorem encode_formula {p : ℕ} [NeZero p] (x : Space p) :
    encode p x = ((∑ i : Fin 32, (flatten x i).val * p^i.val : ℕ) : ZMod (p^32)) := rfl

 
def overflows (p : ℕ) := (univ : Finset (Fin 32 → Fin 2)).image
  (fun e ↦ ((∑ i : Fin 32, (e i).val * p^(i.val+1) : ℕ) : ZMod (p^32)))

theorem card_overflows (p : ℕ) : (overflows p).card ≤ 2^32 :=
  card_image_le.trans (by simp)

set_option maxRecDepth 6000 in
theorem zero_overflow (p : ℕ) : 0 ∈ overflows p := by
  exact mem_image.mpr ⟨fun _ ↦ 0,mem_univ _,by simp⟩

set_option maxRecDepth 6000 in
theorem encode_add {p : ℕ} [NeZero p] (x y : Space p) :
    ∃ h ∈ overflows p, encode p x + encode p y = encode p (x+y) + h := by
  let X (i : Fin 32) := (flatten x i).val
  let Y (i : Fin 32) := (flatten y i).val
  let bits (i : Fin 32) : Fin 2 := ⟨(X i+Y i)/p,by
    have hh := LogBoundCore.overflow_bit (NeZero.pos p) (flatten x i).val_lt (flatten y i).val_lt
    dsimp only [X,Y]
    omega⟩
  refine ⟨_,mem_image.mpr ⟨bits,mem_univ _,rfl⟩,?_⟩
  simp only [encode_formula, map_add, Pi.add_apply, ZMod.val_add, ← Nat.cast_add]
  exact congrArg (fun n : ℕ ↦ (n : ZMod (p^32))) (LogBoundCore.digit_overflow p X Y)

def labels {p : ℕ} [NeZero p] (U : Finset (Space p)) :=
  U.map (encode p).toEmbedding - overflows p

set_option maxRecDepth 6000 in
theorem labels_cover {p : ℕ} [NeZero p] (U : Finset (Space p)) (hu : U+U = univ) :
    labels U + labels U = univ := by
  classical
  apply eq_univ_of_forall
  intro t
  have hv : (encode p).symm t ∈ U+U := hu ▸ mem_univ _
  obtain ⟨x,hx,y,hy,hxy⟩ := mem_add.mp hv
  obtain ⟨h,hh,hs⟩ := encode_add x y
  rw [hxy,Equiv.apply_symm_apply] at hs
  exact mem_add.mpr ⟨encode p x - 0, mem_sub.mpr
    ⟨_,mem_map.mpr ⟨x,hx,rfl⟩,_,zero_overflow _,rfl⟩,
    encode p y - h,mem_sub.mpr ⟨_,mem_map.mpr ⟨y,hy,rfl⟩,_,hh,rfl⟩,by
      linear_combination (norm := abel) hs⟩

end
end LogBound

end

section

/- Upstream source file: ModularCount.lean -/

namespace LogBound
open Finset
open scoped Pointwise
noncomputable section

 
theorem corrected_reps {A Z : Type*} [AddCommGroup A] [AddCommGroup Z]
    [DecidableEq A] [DecidableEq Z] (E : A ≃ Z) (H : Finset Z)
    (carry : ∀ x y, ∃ h ∈ H, E x + E y = E (x+y) + h)
    (D U : Finset A) (L R : Finset Z) {K : ℝ} (bound : ∀ v, (reps D U v : ℝ) ≤ K) (t : Z) :
    (reps (D.map E.toEmbedding - L) (U.map E.toEmbedding - R) t : ℝ) ≤
      (L.card*R.card*H.card : ℕ)*K := by
  classical
  let pins := L ×ˢ R ×ˢ H
  let part (b : Z × Z × Z) := (summands D U (E.symm (t+b.1+b.2.1-b.2.2))).image
    (fun x ↦ E x-b.1)
  let S := summands (D.map E.toEmbedding-L) (U.map E.toEmbedding-R) t
  have sub : S ⊆ pins.biUnion part := by
    intro a ha
    obtain ⟨h1,h2⟩ := mem_summands.mp ha
    obtain ⟨xl,hxl,l,hl,rfl⟩ := mem_sub.mp h1
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hxl
    obtain ⟨z,hz,r,hr,hzr⟩ := mem_sub.mp h2
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hz
    change E y-r = t-(E x-l) at hzr
    obtain ⟨h,hh,hxy⟩ := carry x y
    have tar : E.symm (t+l+r-h) = x+y := by
      apply E.injective
      rw [Equiv.apply_symm_apply]
      linear_combination (norm := abel) hxy - hzr
    refine mem_biUnion.mpr ⟨(l,r,h),mem_product.mpr ⟨hl,mem_product.mpr ⟨hr,hh⟩⟩,
      mem_image.mpr ⟨x,mem_summands.mpr ⟨hx,?_⟩,rfl⟩⟩
    simpa [tar] using hy
  have each (b : Z × Z × Z) : ((part b).card : ℝ) ≤ K :=
    (Nat.cast_le.mpr card_image_le).trans (bound _)
  have hn := (card_le_card sub).trans card_biUnion_le
  change (S.card : ℝ) ≤ _
  calc
    _ ≤ ∑ b ∈ pins, ((part b).card : ℝ) := by exact_mod_cast hn
    _ ≤ ∑ _b ∈ pins, K := sum_le_sum fun b _ ↦ each b
    _ = _ := by simp [pins,Nat.mul_assoc]

 
theorem size_from_self {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (U : Finset A) (H : ℕ) (h : ∀ v, reps U U v ≤ H) :
    U.card^2 ≤ Fintype.card A * H := by
  classical
  rw [pow_two, ← card_product, ← card_univ (α := A)]
  apply card_le_of_fibers (U ×ˢ U) univ (fun xy ↦ xy.1+xy.2) H (fun _ _ ↦ mem_univ _)
  intro z _
  apply le_trans _ (h z)
  apply card_le_card_of_injOn Prod.fst
  · rintro ⟨x,y⟩ hxy
    obtain ⟨hm,hs⟩ := mem_filter.mp hxy
    obtain ⟨hx,hy⟩ := mem_product.mp hm
    exact mem_summands.mpr ⟨hx,by simpa [← hs] using hy⟩
  · rintro ⟨x,y⟩ hxy ⟨a,b⟩ hab hxa
    obtain ⟨_,h1⟩ := mem_filter.mp hxy
    obtain ⟨_,h2⟩ := mem_filter.mp hab
    exact Prod.ext hxa (add_left_cancel (hxa ▸ h1.trans h2.symm))

theorem finite_size {p : ℕ} [Fact p.Prime] (U : Finset (Space p))
    (h : ∀ v, reps U U v ≤ 18^16) : U.card ≤ 18^8*p^16 := by
  have H := size_from_self U _ h
  rw [show Fintype.card (Space p) = p^32 from word_card p 16] at H
  have H' : U.card^2 ≤ (18^8*p^16)^2 := H.trans_eq (by ring)
  exact le_of_not_gt (fun hh ↦ (not_lt_of_ge H') (Nat.pow_lt_pow_left hh (by decide)))

end
end LogBound

end

section

/- Upstream source file: IntegerLift.lean -/

namespace LogBound
open Finset
open scoped Pointwise
noncomputable section

def natSummands (P T : Finset ℕ) (n : ℕ) := P.filter (fun a ↦ a ≤ n ∧ n-a ∈ T)
def natReps (P T : Finset ℕ) (n : ℕ) := (natSummands P T n).card

@[simp] theorem mem_natSummands {P T : Finset ℕ} {n a : ℕ} :
    a ∈ natSummands P T n ↔ a ∈ P ∧ a ≤ n ∧ n-a ∈ T := mem_filter

 
def liftStage {M : ℕ} (L : ℕ) (C : Finset (ZMod M)) :=
  (Icc 1 (L+1) ×ˢ C).image (fun x ↦ x.1*M+x.2.val)

theorem lift_card {M : ℕ} (L : ℕ) (C : Finset (ZMod M)) :
    (liftStage L C).card ≤ (L+1)*C.card := card_image_le.trans (by simp)

theorem mem_lift {M L n : ℕ} [NeZero M] {C : Finset (ZMod M)} :
    n ∈ liftStage L C ↔ M ≤ n ∧ n < (L+2)*M ∧ (n : ZMod M) ∈ C := by
  classical
  have hM := NeZero.pos M
  constructor
  · rintro hn
    obtain ⟨⟨q,c⟩,hh,rfl⟩ := mem_image.mp hn
    obtain ⟨hq,hc⟩ := mem_product.mp hh
    obtain ⟨hl,hu⟩ := mem_Icc.mp hq
    have hlow : 1*M ≤ q*M := Nat.mul_le_mul_right _ hl
    have hupp : q*M ≤ (L+1)*M := Nat.mul_le_mul_right _ hu
    have hv := c.val_lt
    refine ⟨by simpa using hlow.trans (Nat.le_add_right _ _),?_,?_⟩
    · change q*M+c.val < (L+2)*M
      rw [show L+2=L+1+1 by rfl, Nat.succ_mul]
      omega
    · simpa using hc
  · rintro ⟨hl,hu,hc⟩
    refine mem_image.mpr ⟨(n/M,(n:ZMod M)),mem_product.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,hc⟩,?_⟩
    · exact (Nat.le_div_iff_mul_le hM).mpr (by simpa using hl)
    · have hh := (Nat.div_lt_iff_lt_mul hM).mpr hu
      omega
    · change n/M*M+(n:ZMod M).val = n
      rw [ZMod.val_natCast, Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]

theorem lift_covers {M L : ℕ} [NeZero M] (C : Finset (ZMod M)) (hc : C+C = univ)
    (n : ℕ) (hl : 3*M ≤ n) (hu : n < (2*L+3)*M) :
    n ∈ liftStage L C + liftStage L C := by
  have hM := NeZero.pos M
  obtain ⟨a,ha,b,hb,hab⟩ := mem_add.mp (show (n:ZMod M) ∈ C+C from hc ▸ mem_univ _)
  let s := a.val+b.val
  have hs : s % M = n % M := by simpa [s,ZMod.val_add,ZMod.val_natCast] using congrArg ZMod.val hab
  have qs : s/M < 2 := (Nat.div_lt_iff_lt_mul hM).mpr (by dsimp [s]; have := a.val_lt; have := b.val_lt; omega)
  have qlo := (Nat.le_div_iff_mul_le hM).mpr hl
  have qhi := (Nat.div_lt_iff_lt_mul hM).mpr hu
  let k := n/M-s/M
  let x := min (L+1) (k-1)
  let y := k-x
  have hk : 2 ≤ k ∧ k ≤ 2*L+2 := by
    constructor
    · change 2 ≤ n/M-s/M
      omega
    · exact (Nat.sub_le (n/M) (s/M)).trans (by omega)
  have hx : x ∈ Icc 1 (L+1) := by simp only [mem_Icc]; dsimp only [x]; omega
  have hy : y ∈ Icc 1 (L+1) := by simp only [mem_Icc]; dsimp only [y,x]; omega
  have he : x+y+s/M = n/M := by have hxk : x ≤ k := (min_le_right _ _).trans (Nat.sub_le _ _); dsimp only [y]; rw [Nat.add_sub_of_le hxk]; dsimp only [k]; omega
  have hn : (x*M+a.val) + (y*M+b.val) = n := by
    have hh := congrArg (fun j ↦ j*M) he
    have h1 := Nat.mod_add_div s M
    have h2 := Nat.mod_add_div n M
    rw [← hs] at h2
    rw [Nat.add_mul,Nat.add_mul] at hh
    dsimp [s] at *
    nlinarith only [hh,h1,h2]
  exact mem_add.mpr ⟨_,mem_image.mpr ⟨(x,a),mem_product.mpr ⟨hx,ha⟩,rfl⟩,
    _,mem_image.mpr ⟨(y,b),mem_product.mpr ⟨hy,hb⟩,rfl⟩,hn⟩

 
theorem lift_reps_le {M K : ℕ} [NeZero M] (P T : Finset ℕ) (A B : Finset (ZMod M))
    (hP : ∀ a ∈ P, a < K*M ∧ (a : ZMod M) ∈ A) (hT : ∀ b ∈ T, (b : ZMod M) ∈ B) (n : ℕ) :
    natReps P T n ≤ reps A B (n : ZMod M) * K := by
  classical
  apply card_le_of_fibers (natSummands P T n) (summands A B (n:ZMod M))
    (fun a : ℕ ↦ (a:ZMod M)) K
  · intro a ha
    obtain ⟨ha,hle,hb⟩ := mem_natSummands.mp ha
    exact mem_summands.mpr ⟨(hP a ha).2,by simpa [Nat.cast_sub hle] using hT _ hb⟩
  · intro z _
    rw [← card_range K]
    apply card_le_card_of_injOn (fun a : ℕ ↦ a/M)
    · intro a ha
      exact mem_range.mpr ((Nat.div_lt_iff_lt_mul (NeZero.pos M)).mpr
        (hP a (mem_natSummands.mp (mem_filter.mp ha).1).1).1)
    · intro a ha b hb hab
      have he := congrArg ZMod.val ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
      simp only [ZMod.val_natCast] at he
      have h1 := Nat.mod_add_div a M
      have h2 := Nat.mod_add_div b M
      change a/M = b/M at hab
      rw [he,hab] at h1
      omega

 
theorem common_profile {M L : ℕ} [NeZero M] (P : Finset ℕ) (C : Finset (ZMod M)) (n : ℕ)
    (h : ∀ a ∈ P, a+M ≤ n ∧ n < a+(L+2)*M) :
    natReps P (liftStage L C) n = (P.filter (fun a : ℕ ↦ (n:ZMod M)-(a:ZMod M) ∈ C)).card := by
  unfold natReps
  apply congrArg Finset.card
  ext a
  simp only [mem_natSummands,mem_filter,mem_lift]
  by_cases ha : a ∈ P
  · obtain ⟨hl,hu⟩ := h a ha
    have hle : a ≤ n := by omega
    simp [ha,hle, show M ≤ n-a by omega, show n-a < (L+2)*M by omega,Nat.cast_sub hle]
  · simp [ha]

end
end LogBound

end

section

/- Upstream source file: IntegerStage.lean -/

namespace LogBound
open Finset Real Filter
open scoped Pointwise
noncomputable section

def height : ℕ := 16*8^32
def carrySize : ℕ := 2^32
def stageSize : ℕ := (height+1)*carrySize*18^8
def sameBound : ℕ := (height+2)*carrySize^3*18^16
def mixedFactor : ℕ := (height+2)*carrySize^2
def growth (n : ℕ) : ℝ := log n / log (log n)

structure StageSpec (p : ℕ) (P T : Finset ℕ) (C : ℝ) : Prop where
  size : T.card ≤ stageSize*p^16
  loc : ∀ a ∈ T, p^32 ≤ a ∧ a < (height+2)*p^32
  cover : ∀ n, 3*p^32 ≤ n → n < (2*height+3)*p^32 → n ∈ T+T
  same : ∀ n, natReps T T n ≤ sameBound
  mixed : ∀ n, (natReps P T n : ℝ) ≤ mixedFactor*C*growth p

 
theorem integer_stages : ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℕ in atTop,
    ∀ [_hp : Fact p.Prime] (P : Finset ℕ), P.card ≤ stageSize*p^16 →
      (∀ a ∈ P, a < (height+2)*p^32) → ∃ T, StageSpec p P T C := by
  obtain ⟨C,hC,fin⟩ := finite_stage (stageSize:ℝ)
  refine ⟨C,hC,?_⟩
  filter_upwards [fin] with p hp
  intro _ P hsize hloc
  classical
  let R := P.image (fun a : ℕ ↦ (a:ZMod (p^32)))
  let E := encode p
  let D := R.map E.symm.toEmbedding
  have hd : D.card ≤ stageSize*p^16 := by
    dsimp only [D,R]
    rw [card_map]
    exact card_image_le.trans hsize
  obtain ⟨U,cover,hU⟩ := hp D (by exact_mod_cast hd)
  let T := liftStage height (labels U)
  let H := overflows p
  have hH : H.card ≤ carrySize := card_overflows p
  have sizeU := finite_size U (fun v ↦ (hU v).2.1)
  have sizeC : (labels U).card ≤ U.card*H.card := by
    unfold labels
    exact card_sub_le.trans (by simp [H])
  have hraw : D.map E.toEmbedding = R := by ext z; simp [D]
  have hm : ∀ v, (reps D U v : ℝ) ≤ C*growth p := fun v ↦ by
    simpa [growth,mul_div_assoc] using (hU v).2.2
  have nn : 0 ≤ C*growth p := (Nat.cast_nonneg _).trans (hm 0)
  have hT (a : ℕ) (ha : a ∈ T) := (mem_lift.mp ha)
  refine ⟨T,?_,fun a ha ↦ ⟨(hT a ha).1,(hT a ha).2.1⟩,
    lift_covers _ (labels_cover U cover),?_,?_⟩
  · calc
      T.card ≤ (height+1)*(labels U).card := lift_card _ _
      _ ≤ (height+1)*((18^8*p^16)*carrySize) :=
        Nat.mul_le_mul_left _ (sizeC.trans (Nat.mul_le_mul sizeU hH))
      _ = _ := by unfold stageSize; ring
  · intro n
    have hh := corrected_reps E H encode_add U U H H
      (K := (18^16:ℕ)) (fun v ↦ by exact_mod_cast (hU v).2.1) (n : ZMod (p^32))
    change (reps (labels U) (labels U) _ : ℝ) ≤ _ at hh
    have hn : reps (labels U) (labels U) (n : ZMod (p^32)) ≤ H.card*H.card*H.card*18^16 := by
      exact_mod_cast hh
    calc
      _ ≤ _ := lift_reps_le T T (labels U) (labels U)
        (fun a ha ↦ (hT a ha).2) (fun a ha ↦ (hT a ha).2.2) n
      _ ≤ (carrySize*carrySize*carrySize*18^16)*(height+2) := by gcongr; exact hn.trans (by gcongr)
      _ = _ := by unfold sameBound; ring
  · intro n
    have hh := corrected_reps E H encode_add D U {0} H hm (n : ZMod (p^32))
    rw [hraw] at hh
    simp only [sub_singleton,sub_zero,Finset.image_id',card_singleton,one_mul] at hh
    have hb := lift_reps_le P T R (labels U)
      (fun a ha ↦ ⟨hloc a ha,mem_image.mpr ⟨a,ha,rfl⟩⟩) (fun a ha ↦ (hT a ha).2.2) n
    calc
      _ ≤ (reps R (labels U) (n:ZMod (p^32)) : ℝ)*(height+2:ℕ) := by exact_mod_cast hb
      _ ≤ (((H.card*H.card:ℕ):ℝ)*(C*growth p))*(height+2:ℕ) := by
        exact mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)
      _ ≤ (((carrySize*carrySize:ℕ):ℝ)*(C*growth p))*(height+2:ℕ) := by gcongr
      _ = _ := by unfold mixedFactor; push_cast; ring

end
end LogBound

end

section

/- Upstream source file: StageSequence.lean -/

namespace LogBound
open Finset Filter
noncomputable section

def past (T : ℕ → Finset ℕ) (k : ℕ) := (range k).biUnion T

 
private theorem scales (N : ℕ) : ∃ p : ℕ → ℕ, (∀ k, (p k).Prime ∧ N ≤ p k ∧ 64 ≤ p k) ∧
    ∀ k, 2*p k ≤ p (k+1) ∧ p (k+1) ≤ 8*p k := by
  let b := max N 64
  have hb : 0 < b := by dsimp [b]; omega
  have ex (k : ℕ) := Nat.exists_prime_lt_and_le_two_mul (b*4^k) (by positivity)
  choose p hprime hl hu using ex
  refine ⟨p,fun k ↦ ⟨hprime k,?_,?_⟩,fun k ↦ ?_⟩
  · exact (Nat.le_max_left _ _).trans ((Nat.le_mul_of_pos_right b (by positivity)).trans (hl k).le)
  · exact (Nat.le_max_right _ _).trans ((Nat.le_mul_of_pos_right b (by positivity)).trans (hl k).le)
  · have lo := hl (k+1)
    have up := hu (k+1)
    rw [pow_succ] at lo up
    constructor <;> nlinarith only [lo,up,hl k,hu k]

structure Sequence (p : ℕ → ℕ) (T : ℕ → Finset ℕ) (C : ℝ) : Prop where
  prime : ∀ k, (p k).Prime
  large : ∀ k, 64 ≤ p k
  ratio : ∀ k, 2*p k ≤ p (k+1) ∧ p (k+1) ≤ 8*p k
  stage : ∀ k, StageSpec (p k) (past T k) (T k) C

 
theorem exists_sequence : ∃ (C : ℝ) (p : ℕ → ℕ) (T : ℕ → Finset ℕ), 0 < C ∧ Sequence p T C := by
  classical
  obtain ⟨C,hC,event⟩ := integer_stages
  obtain ⟨N,hn⟩ := eventually_atTop.1 event
  obtain ⟨p,hp,ratio⟩ := scales N
  let Valid (k : ℕ) (P : Finset ℕ) := P.card ≤ stageSize*(p k)^16 ∧
    ∀ a ∈ P, a < (height+2)*(p k)^32
  let State (k : ℕ) := {P : Finset ℕ // Valid k P}
  have chooseNext (k : ℕ) (P : State k) : ∃ T, StageSpec (p k) P.val T C := by
    let : Fact (p k).Prime := ⟨(hp k).1⟩
    exact hn (p k) (hp k).2.1 P.val P.property.1 P.property.2
  choose next spec using chooseNext
  have step (k : ℕ) (P : State k) : Valid (k+1) (P.val ∪ next k P) := by
    have h := (ratio k).1
    have hmono : p k ≤ p (k+1) := by omega
    constructor
    · calc
        _ ≤ P.val.card+(next k P).card := card_union_le ..
        _ ≤ stageSize*(p k)^16 + stageSize*(p k)^16 := Nat.add_le_add P.property.1 (spec k P).size
        _ ≤ stageSize*(2*p k)^16 := by
          rw [mul_pow]
          nlinarith only [Nat.zero_le (stageSize*(p k)^16)]
        _ ≤ _ := by gcongr
    · intro a ha
      have hlt : a < (height+2)*(p k)^32 := (mem_union.mp ha).elim
        (P.property.2 a) (fun h ↦ ((spec k P).loc a h).2)
      exact hlt.trans_le (by gcongr)
  let state : (k : ℕ) → State k := Nat.rec
    (⟨∅,by simp [Valid]⟩ : State 0)
    (fun k P ↦ ⟨P.val ∪ next k P,step k P⟩)
  let T (k : ℕ) := next k (state k)
  have old (k : ℕ) : (state k).val = past T k := by
    induction k with
    | zero => simp [state,past]
    | succ k ih =>
      change (state k).val ∪ T k = _
      rw [ih]
      rw [past,past,Finset.range_add_one,Finset.biUnion_insert]
      exact union_comm _ _
  exact ⟨C,p,T,hC,fun k ↦ (hp k).1,fun k ↦ (hp k).2.2,ratio,
    fun k ↦ old k ▸ spec k (state k)⟩

end
end LogBound

end

section

/- Upstream source file: SequenceBounds.lean -/

namespace LogBound
open Finset Filter Real
open scoped Pointwise
noncomputable section

def scale (p : ℕ → ℕ) (k : ℕ) := (p k)^32
def radius := 2*(height+2)
def active (p : ℕ → ℕ) (n : ℕ) :=
  (range (n+1)).filter fun k ↦ scale p k ≤ n ∧ n < radius*scale p k

def unionStages (T : ℕ → Finset ℕ) : Set ℕ := {a | ∃ k, a ∈ T k}

variable {p : ℕ → ℕ} {T : ℕ → Finset ℕ} {C : ℝ} (seq : Sequence p T C)
include seq

theorem scale_pos (k : ℕ) : 0 < scale p k := by
  have := seq.large k
  exact pow_pos (by omega) _

theorem scale_double (k : ℕ) : 2*scale p k ≤ scale p (k+1) := by
  calc
    _ ≤ (2*p k)^32 := by rw [mul_pow]; exact Nat.mul_le_mul_right _ (by decide : 2 ≤ 2^32)
    _ ≤ _ := Nat.pow_le_pow_left (seq.ratio k).1 _

theorem scale_strict : StrictMono (scale p) := strictMono_nat_of_lt_succ (fun k ↦ by
  have := scale_double seq k
  have := scale_pos seq k
  omega)

theorem scale_upper (k : ℕ) : 3*scale p (k+1) ≤ (2*height+3)*scale p k := by
  have h := Nat.pow_le_pow_left (seq.ratio k).2 32
  rw [mul_pow] at h
  exact (Nat.mul_le_mul_left 3 h).trans (by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide : 3*8^32 ≤ 2*height+3))

theorem union_covers (n : ℕ) (hn : 3*scale p 0 ≤ n) : n ∈ unionStages T + unionStages T := by
  classical
  have ex : ∃ k, n < 3*scale p k :=
    ⟨n+1,by have hh := (scale_strict seq).id_le (n+1); change n+1 ≤ _ at hh; omega⟩
  let j := Nat.find ex
  have hj : n < 3*scale p j := Nat.find_spec ex
  have jp : j ≠ 0 := fun h ↦ (hn.not_gt (h ▸ hj))
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero jp
  have hklo : 3*scale p k ≤ n := le_of_not_gt (Nat.find_min ex (show k < j by omega))
  have hkhi : n < (2*height+3)*scale p k := (hk ▸ hj).trans_le (scale_upper seq k)
  obtain ⟨a,ha,b,hb,he⟩ := mem_add.mp ((seq.stage k).cover n hklo hkhi)
  exact Set.mem_add.mpr ⟨a,⟨k,ha⟩,b,⟨k,hb⟩,he⟩

theorem past_lt {k a : ℕ} (ha : a ∈ past T k) : a < (height+2)*scale p k := by
  obtain ⟨i,hi,hh⟩ := mem_biUnion.mp ha
  apply ((seq.stage i).loc a hh).2.trans_le
  exact Nat.mul_le_mul_left _ ((scale_strict seq).monotone (mem_range.mp hi).le)

theorem active_of_stage {k a b : ℕ} (ha : a ∈ T k) (hb : b ∈ past T k ∪ T k) :
    k ∈ active p (a+b) := by
  obtain ⟨hlo,hhi⟩ := (seq.stage k).loc a ha
  change scale p k ≤ a at hlo
  change a < (height+2)*scale p k at hhi
  have hb' : b < (height+2)*scale p k :=
    (mem_union.mp hb).elim (past_lt seq) (fun h ↦ ((seq.stage k).loc b h).2)
  have hk : k ≤ scale p k := (scale_strict seq).id_le k
  apply mem_filter.mpr
  simp only [mem_range,radius,Nat.mul_assoc]
  omega

theorem active_card (n : ℕ) : (active p n).card ≤ radius := by
  classical
  by_cases hn : (active p n).Nonempty
  · let m := (active p n).min' hn
    have hm := mem_filter.mp ((active p n).min'_mem hn)
    have shift (j : ℕ) : (j+1)*scale p m ≤ scale p (m+j) := by
      induction j with
      | zero => simp
      | succ j ih =>
        have hj := (scale_strict seq).monotone (Nat.le_add_right m j)
        calc
          _ = scale p m + (j+1)*scale p m := by ring
          _ ≤ scale p (m+j)+scale p (m+j) := Nat.add_le_add hj ih
          _ ≤ _ := by simpa [two_mul,Nat.add_assoc] using scale_double seq (m+j)
    rw [← card_range radius]
    apply card_le_card_of_injOn (fun k ↦ k-m)
    · intro k hk
      have hmk : m ≤ k := (active p n).min'_le k hk
      have hsub := shift (k-m)
      rw [Nat.add_sub_of_le hmk] at hsub
      have hlt := (hsub.trans (mem_filter.mp hk).2.1).trans_lt hm.2.2
      exact mem_range.mpr (Nat.lt_of_mul_lt_mul_right hlt).le
    · intro k hk j hj he
      have h1 : m ≤ k := (active p n).min'_le k hk
      have h2 : m ≤ j := (active p n).min'_le j hj
      change k-m = j-m at he
      omega
  · simp [not_nonempty_iff_eq_empty.mp hn]

omit seq

 
theorem growth_bounds {m n : ℕ} (hm : 64 ≤ m) (hmn : m ≤ n) :
    1 ≤ growth n ∧ growth m ≤ growth n := by
  have hm0 : 0 < (m:ℝ) := by positivity
  have hmnR : (m:ℝ) ≤ n := by exact_mod_cast hmn
  have e3 : exp 3 < (64:ℝ) := calc
    exp 3 = (exp 1)^3 := by simp
    _ < 3^3 := by gcongr; exact exp_one_lt_three
    _ < _ := by norm_num
  have hlo : exp 1 ≤ log (m:ℝ) := exp_one_lt_three.le.trans
    ((le_log_iff_exp_le hm0).mpr (e3.le.trans (by exact_mod_cast hm)))
  have hle := Real.log_le_log hm0 hmnR
  have mPos : 0 < log (m:ℝ) := (exp_pos 1).trans_le hlo
  have nPos := mPos.trans_le hle
  have logm : 0 < log (log (m:ℝ)) := log_pos ((one_lt_exp_iff.mpr (by norm_num : (0:ℝ) < 1)).trans_le hlo)
  have logn := logm.trans_le (log_le_log mPos hle)
  have hanti := log_div_self_antitoneOn hlo (hlo.trans hle) hle
  exact ⟨(one_le_div logn).mpr (log_le_self nPos.le),
    (div_le_div_iff₀ logm logn).mpr (by
      have hh := (div_le_div_iff₀ nPos mPos).mp hanti
      linarith only [hh])⟩

end
end LogBound

end

section

/- Upstream source file: TheoremL.lean -/

namespace LogBound
open Finset Filter Real
open scoped Pointwise
noncomputable section

 
def firstSummands (S : Set ℕ) (n : ℕ) : Finset ℕ := by
  classical
  exact (range (n+1)).filter (fun a ↦ a ∈ S ∧ n-a ∈ S)

 
def r (S : Set ℕ) (n : ℕ) := (firstSummands S n).card

@[simp] theorem mem_firstSummands {S : Set ℕ} {a n : ℕ} :
    a ∈ firstSummands S n ↔ a ≤ n ∧ a ∈ S ∧ n-a ∈ S := by
  classical
  simp [firstSummands]

 
theorem r_eq_orderedPairs (S : Set ℕ) (n : ℕ) [DecidablePred (· ∈ S)] :
    r S n = ((antidiagonal n).filter (fun ab ↦ ab.1 ∈ S ∧ ab.2 ∈ S)).card := by
  classical
  let f (a : ℕ) := (a,n-a)
  have inj : Function.Injective f := fun _ _ h ↦ congrArg Prod.fst h
  have he : (firstSummands S n).image f =
      (antidiagonal n).filter (fun ab ↦ ab.1 ∈ S ∧ ab.2 ∈ S) := by
    ext ⟨a,b⟩
    simp only [mem_image,mem_firstSummands,mem_filter,HasAntidiagonal.mem_antidiagonal]
    constructor
    · rintro ⟨x,⟨hle,hx,hb⟩,h⟩
      obtain rfl : x = a := congrArg Prod.fst h
      obtain rfl : n-x = b := congrArg Prod.snd h
      exact ⟨Nat.add_sub_of_le hle,hx,hb⟩
    · rintro ⟨hab,ha,hb⟩
      have heq : n-a = b := by omega
      exact ⟨a,⟨by omega,ha,heq ▸ hb⟩,Prod.ext rfl heq⟩
  rw [← he, card_image_of_injective _ inj]
  rfl

 
def stageSummands (T : ℕ → Finset ℕ) (k n : ℕ) : Finset ℕ :=
  let mixed := natSummands (past T k) (T k) n
  natSummands (T k) (T k) n ∪ mixed ∪ mixed.image (fun x ↦ n-x)

theorem stageSummands_card (T : ℕ → Finset ℕ) (k n : ℕ) :
    (stageSummands T k n).card ≤ natReps (T k) (T k) n + 2*natReps (past T k) (T k) n := by
  let self := natSummands (T k) (T k) n
  let mix := natSummands (past T k) (T k) n
  calc
    _ ≤ (self ∪ mix).card + (mix.image (fun x ↦ n-x)).card := card_union_le ..
    _ ≤ (self.card+mix.card) + mix.card := Nat.add_le_add (card_union_le ..) card_image_le
    _ = _ := by dsimp [self,mix,natReps]; omega

variable {p : ℕ → ℕ} {T : ℕ → Finset ℕ} {C : ℝ} (seq : Sequence p T C)
include seq

theorem charge (n : ℕ) : firstSummands (unionStages T) n ⊆ (active p n).biUnion (fun k ↦ stageSummands T k n) := by
  intro a ha
  obtain ⟨hle,⟨i,hi⟩,⟨j,hj⟩⟩ := mem_firstSummands.mp ha
  have add : a+(n-a) = n := Nat.add_sub_of_le hle
  have add' : n-a+a = n := Nat.sub_add_cancel hle
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hP : a ∈ past T j := mem_biUnion.mpr ⟨i,mem_range.mpr hij,hi⟩
    have hactive := active_of_stage seq hj (mem_union_left _ hP)
    rw [add'] at hactive
    exact mem_biUnion.mpr ⟨j,hactive,mem_union_left _ (mem_union_right _
      (mem_natSummands.mpr ⟨hP,hle,hj⟩))⟩
  · have hactive := active_of_stage seq hi (mem_union_right _ hj)
    rw [add] at hactive
    exact mem_biUnion.mpr ⟨i,hactive,mem_union_left _ (mem_union_left _
      (mem_natSummands.mpr ⟨hi,hle,hj⟩))⟩
  · have hP : n-a ∈ past T i := mem_biUnion.mpr ⟨j,mem_range.mpr hji,hj⟩
    have hactive := active_of_stage seq hi (mem_union_left _ hP)
    rw [add] at hactive
    have hm : n-a ∈ natSummands (past T i) (T i) n :=
      mem_natSummands.mpr ⟨hP,Nat.sub_le _ _,by simpa [Nat.sub_sub_self hle] using hi⟩
    exact mem_biUnion.mpr ⟨i,hactive,mem_union_right _ (mem_image.mpr
      ⟨n-a,hm,Nat.sub_sub_self hle⟩)⟩

def totalConstant (C : ℝ) : ℝ := (radius:ℝ)*(sameBound+2*mixedFactor*C)

theorem union_reps (hC : 0 < C) (n : ℕ) (hn : 64 ≤ n) :
    (r (unionStages T) n : ℝ) ≤ totalConstant C * growth n := by
  let K : ℝ := (sameBound:ℝ)+2*mixedFactor*C
  have gn := (growth_bounds hn (le_refl n)).1
  have bound (k : ℕ) (hk : k ∈ active p n) : ((stageSummands T k n).card : ℝ) ≤ K*growth n := by
    have hscale := (mem_filter.mp hk).2.1
    have hpn : p k ≤ n := le_trans (Nat.le_pow (by decide : 0 < 32)) hscale
    have hlog := (growth_bounds (seq.large k) hpn).2
    have hs : (natReps (T k) (T k) n : ℝ) ≤ sameBound := by exact_mod_cast (seq.stage k).same n
    have hmix := (seq.stage k).mixed n
    calc
      _ ≤ (natReps (T k) (T k) n : ℝ)+2*natReps (past T k) (T k) n := by exact_mod_cast stageSummands_card T k n
      _ ≤ (sameBound:ℝ) + 2*(mixedFactor*C*growth (p k)) := by gcongr
      _ ≤ (sameBound:ℝ)*growth n + 2*(mixedFactor*C*growth n) := by
        gcongr
        exact le_mul_of_one_le_right (Nat.cast_nonneg _) gn
      _ = K*growth n := by dsimp [K]; ring
  have hc := (card_le_card (charge seq n)).trans card_biUnion_le
  have hK : 0 ≤ K*growth n := mul_nonneg (by dsimp [K]; positivity) (by linarith)
  calc
    _ ≤ ∑ k ∈ active p n, ((stageSummands T k n).card : ℝ) := by unfold r; exact_mod_cast hc
    _ ≤ ∑ _k ∈ active p n, K*growth n := sum_le_sum bound
    _ = ((active p n).card : ℝ)*(K*growth n) := by simp
    _ ≤ (radius:ℝ)*(K*growth n) := mul_le_mul_of_nonneg_right (by exact_mod_cast active_card seq n) hK
    _ = _ := by dsimp [totalConstant,K]; ring

omit seq

 
theorem theorem_L_positive : ∃ S : Set ℕ, 0 ∉ S ∧
    (∀ᶠ n in atTop, n ∈ S + S) ∧ ∃ C : ℝ, 0 < C ∧
      ∀ᶠ n : ℕ in atTop, (r S n : ℝ) ≤ C * Real.log n / Real.log (Real.log n) := by
  obtain ⟨C,p,T,hC,seq⟩ := exists_sequence
  refine ⟨unionStages T,?_,?_,totalConstant C,?_,?_⟩
  · rintro ⟨k,hk⟩
    exact (scale_pos seq k).not_ge ((seq.stage k).loc _ hk).1
  · filter_upwards [eventually_ge_atTop (3*scale p 0)] with n hn
    exact union_covers seq n hn
  · have hr : 0 < radius := by decide
    have hs : 0 < sameBound := by decide
    unfold totalConstant
    positivity
  · filter_upwards [eventually_ge_atTop 64] with n hn
    simpa only [growth, mul_div_assoc] using union_reps seq hC n hn

 
theorem theorem_L : ∃ S : Set ℕ, (∀ᶠ n in atTop, n ∈ S + S) ∧
    ∃ C : ℝ, ∀ᶠ n in atTop, (r S n : ℝ) ≤ C * Real.log n / Real.log (Real.log n) := by
  obtain ⟨S,_,hcover,C,_,hbound⟩ := theorem_L_positive
  exact ⟨S,hcover,C,hbound⟩

end
end LogBound

end

private theorem erdosRenyi_count_eq (A : Set ℕ) (n : ℕ)
    [DecidablePred (fun a : ℕ => a ∈ A ∧ (n - a) ∈ A)] :
    ((Finset.range (n + 1)).filter (fun a => a ∈ A ∧ (n - a) ∈ A)).card =
      LogBound.r A n := by
  unfold LogBound.r
  apply congrArg Finset.card
  ext a
  simp [LogBound.firstSummands]

open scoped Pointwise in
theorem Conjectures.Goldbach.ErdosRenyi1960ThinAdditiveBasisLogRepresentations : (letI := Classical.propDecidable;
∃ A : Set ℕ, ∃ C : ℝ, C > 0 ∧ ∃ N₀ : ℕ, N₀ ≥ 2 ∧ ∀ n : ℕ, n ≥ N₀ →
  (∃ a ∈ A, ∃ b ∈ A, a + b = n) ∧
  ((((Finset.Icc 0 n).filter (fun a : ℕ => a ∈ A ∧ (n - a) ∈ A)).card : ℝ)
    ≤ C * Real.log (n : ℝ))) := by
  classical
  obtain ⟨A, _, hcover, C, hC, hbound⟩ := LogBound.theorem_L_positive
  obtain ⟨coverStart, hcover⟩ := Filter.eventually_atTop.mp hcover
  obtain ⟨boundStart, hbound⟩ := Filter.eventually_atTop.mp hbound
  let logStart : ℕ := ⌈Real.exp (Real.exp 1)⌉₊
  let cutoff := max 2 (max logStart (max coverStart boundStart))
  refine ⟨A, C, hC, cutoff, by dsimp [cutoff]; omega, ?_⟩
  intro n hn
  have hnLog : logStart ≤ n := by dsimp [cutoff] at hn; omega
  have hnCover : coverStart ≤ n := by dsimp [cutoff] at hn; omega
  have hnBound : boundStart ≤ n := by dsimp [cutoff] at hn; omega
  have hLarge : Real.exp (Real.exp 1) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hnLog)
  have hLog : Real.exp 1 ≤ Real.log (n : ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hLarge
  have hLogLog : 1 ≤ Real.log (Real.log (n : ℝ)) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hLog
  have hCount : Finset.Icc 0 n = Finset.range (n + 1) := by
    ext a
    simp only [Finset.mem_Icc, Finset.mem_range, Nat.zero_le, true_and]
    omega
  refine ⟨Set.mem_add.mp (hcover n hnCover), ?_⟩
  rw [hCount, erdosRenyi_count_eq]
  refine (hbound n hnBound).trans ?_
  exact (div_le_iff₀ (by linarith only [hLogLog])).2
    (le_mul_of_one_le_right (mul_nonneg hC.le ((Real.exp_pos _).le.trans hLog)) hLogLog)
